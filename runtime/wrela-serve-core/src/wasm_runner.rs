//! Tier 1 isolated WebAssembly execution runner (`bwrap` + `seccomp-bpf` + `wasmtime --preload`).
//!
//! Strictly `#![forbid(unsafe_code)]` and zero third-party dependencies.
//! Loads the fixed frame adapter strictly from `.cas/` via `CasStore::verify_adapter_head`,
//! binds verified application and adapter modules read-only into an unshared bubblewrap
//! sandbox with a live x86_64 seccomp-bpf allowlist, and speaks the canonical binary frame
//! wire protocol over stdin/stdout pipes with fail-closed framing, timeout, and secret isolation.

use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering, compiler_fence};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender, TryRecvError, TrySendError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use std::{env, fmt};

use wrela_admit::cas::{CasStore, RegisteredTargetKind, TargetDescriptor};
use wrela_admit::elf::EffectRecord;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_admit::sha256::Digest;

/// Exact audited SHA-256 digest of the canonical private-ABI `frame_adapter.wasm`.
pub const DEFAULT_PINNED_ADAPTER_SHA256: &str =
    "07905f28065c9649083a54be0dfcdc74cdf59043017c67f9e096bc5c7ecf66d9";

/// Canonical 4-byte little-endian frame magic (`"WRF1"` = `0x57524631`).
pub const WASM_FRAME_MAGIC: u32 = 0x5752_4631;
pub const WASM_MODE_PURE: u32 = 0;
pub const WASM_MODE_MACHINE: u32 = 1;
pub const WASM_REQ_HEADER_BYTES: usize = 16;
pub const WASM_RESP_HEADER_BYTES: usize = 20;
pub const WASM_MAX_INPUT_BYTES: usize = 1_048_576;
pub const WASM_MAX_STATE_BYTES: usize = 4_096;
pub const WASM_MAX_OUTPUT_BYTES: usize = 1_048_576;
pub const WASM_MAX_EFFECT_BYTES: usize = 16_384;
pub const WASM_EFFECT_RECORD_BYTES: usize = 32;
pub const DEFAULT_WASM_CALL_TIMEOUT: Duration = Duration::from_secs(10);
pub const WASM_SANDBOX_POLICY_LABEL: &str = "bwrap+seccomp-bpf+wasmtime-private-preload";
pub const WASM_SIMD_SANDBOX_POLICY_LABEL: &str =
    "bwrap+seccomp-bpf+wasmtime-simd128-private-preload";
const ENGINE_VERSION_PROBE_TIMEOUT: Duration = Duration::from_secs(5);
const MAX_VERSION_OUTPUT_BYTES: u64 = 4096;

static WASM_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

// Pure safe Rust Linux seccomp-bpf constants (identical encoding to Tier 0A ELF runner).
const BPF_LD_W_ABS: u16 = 0x20;
const BPF_JMP_JEQ_K: u16 = 0x15;
const BPF_JMP_JSET_K: u16 = 0x45;
const BPF_RET_K: u16 = 0x06;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
const OPENAT_FORBIDDEN_WRITE_FLAGS: u32 = 0x0040_0643;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const WASMTIME_AUDIT_ARCH: u32 = 0xc000_003e;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const WASMTIME_OPENAT_NR: u32 = 257;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
// Note: `53` (`socketpair`, AF_UNIX) is required by wasmtime 52.0.1's internal async runtime
// startup; `56` (`clone`) is pruned because glibc uses `435` (`clone3`).
const WASMTIME_SYSCALL_ALLOWLIST: &[u32] = &[
    0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 28, 35, 39, 53, 59,
    60, 61, 63, 72, 79, 89, 99, 102, 104, 107, 108, 131, 157, 158, 186, 202, 204, 218, 228, 230,
    231, 232, 233, 234, 262, 267, 270, 271, 273, 281, 290, 291, 292, 293, 302, 318, 332, 334, 435,
];

fn push_bpf(buf: &mut Vec<u8>, code: u16, jt: u8, jf: u8, k: u32) {
    buf.extend_from_slice(&code.to_le_bytes());
    buf.push(jt);
    buf.push(jf);
    buf.extend_from_slice(&k.to_le_bytes());
}

/// Builds the pure safe Rust Linux `seccomp-bpf` filter for the isolated Wasmtime sandbox.
///
/// Enforces:
/// - Exact host architecture (`AUDIT_ARCH_X86_64`)
/// - Read-only `openat` only (kills process on any write/create/trunc/append flag)
/// - Strict syscall allowlist blocking all network socket calls, filesystem writes, and ptrace
pub fn build_wasmtime_seccomp_bpf() -> Result<Vec<u8>, WasmRunnerError> {
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        Err(WasmRunnerError::UnsupportedHostArch(
            "isolated Wasmtime seccomp-bpf sandbox requires Linux x86_64".into(),
        ))
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let allow = WASMTIME_SYSCALL_ALLOWLIST;
        let mut bpf = Vec::with_capacity((allow.len() + 14) * 8);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 4);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 1, 0, WASMTIME_AUDIT_ARCH);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 0);
        // openat(257): allow read-only opens only.
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 6, WASMTIME_OPENAT_NR);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 36);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 3, 0);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 32);
        push_bpf(&mut bpf, BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        for (i, &nr) in allow.iter().enumerate() {
            let jump = u8::try_from(allow.len() - i).map_err(|_| {
                WasmRunnerError::UnsupportedHostArch(
                    "seccomp allowlist exceeds BPF jump cap".into(),
                )
            })?;
            push_bpf(&mut bpf, BPF_JMP_JEQ_K, jump, 0, nr);
        }
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        Ok(bpf)
    }
}

pub fn default_pinned_adapter_digest() -> Digest {
    Digest::from_hex(DEFAULT_PINNED_ADAPTER_SHA256)
        .expect("hardcoded pinned adapter sha256 must be valid hex")
}

/// Fail-closed launch configuration for the isolated Tier 1 Wasm runner.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmLaunchConfig {
    pub expected_adapter_sha256: Digest,
    pub wasmtime_bin: Option<PathBuf>,
    pub bwrap_bin: Option<PathBuf>,
    pub call_timeout: Duration,
    /// Host SIMD128 capability gate. When `false`, any mandatory `wasm_simd128` launch
    /// fails closed before spawning Wasmtime.
    pub host_supports_simd128: bool,
}

impl Default for WasmLaunchConfig {
    fn default() -> Self {
        Self {
            expected_adapter_sha256: default_pinned_adapter_digest(),
            wasmtime_bin: None,
            bwrap_bin: None,
            call_timeout: DEFAULT_WASM_CALL_TIMEOUT,
            host_supports_simd128: true,
        }
    }
}

/// Secret-free error surface for isolated Wasm execution (never embeds raw frame/state bytes).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WasmRunnerError {
    AdapterVerificationFailed(String),
    MissingEngine(String),
    UnsupportedFeature(String),
    UnsupportedHostArch(String),
    FrameBoundsExceeded(String),
    MalformedResponse(String),
    OversizeResponse {
        field: &'static str,
        actual: usize,
        limit: usize,
    },
    Timeout {
        timeout_ms: u64,
    },
    GuestCrashed(String),
    SandboxIo(String),
}

impl fmt::Display for WasmRunnerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AdapterVerificationFailed(m) => {
                write!(f, "verified Wasm frame adapter check failed: {m}")
            }
            Self::MissingEngine(m) => write!(f, "isolated Wasm engine unavailable: {m}"),
            Self::UnsupportedFeature(m) => write!(f, "unsupported Wasm engine feature: {m}"),
            Self::UnsupportedHostArch(m) => write!(f, "unsupported host architecture: {m}"),
            Self::FrameBoundsExceeded(m) => write!(f, "Wasm frame bounds exceeded: {m}"),
            Self::MalformedResponse(m) => write!(f, "malformed Wasm response frame: {m}"),
            Self::OversizeResponse {
                field,
                actual,
                limit,
            } => write!(
                f,
                "oversize Wasm response field '{field}': {actual} bytes exceeds limit ({limit})"
            ),
            Self::Timeout { timeout_ms } => {
                write!(f, "isolated Wasm guest timed out after {timeout_ms} ms")
            }
            Self::GuestCrashed(m) => write!(f, "isolated Wasm guest trapped or exited: {m}"),
            Self::SandboxIo(m) => write!(f, "isolated Wasm sandbox I/O failure: {m}"),
        }
    }
}

impl std::error::Error for WasmRunnerError {}

/// Decoded response frame from the isolated `frame_adapter.wasm` resident child.
#[derive(Clone, PartialEq, Eq)]
pub struct WasmFrameReply {
    pub status: i32,
    pub state_bytes: Vec<u8>,
    pub output_bytes: Vec<u8>,
    pub effect_bytes: Vec<u8>,
}

impl fmt::Debug for WasmFrameReply {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmFrameReply")
            .field("status", &self.status)
            .field("state_bytes_len", &self.state_bytes.len())
            .field("output_bytes_len", &self.output_bytes.len())
            .field("effect_bytes_len", &self.effect_bytes.len())
            .finish()
    }
}

impl Drop for WasmFrameReply {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.state_bytes);
        zeroize_bytes(&mut self.output_bytes);
        zeroize_bytes(&mut self.effect_bytes);
    }
}

/// Decoded machine-mode step result from an isolated Wasm execution.
#[derive(Clone, PartialEq, Eq)]
pub struct WasmMachineStepOutput {
    pub status: u64,
    pub reply: u64,
    pub post_state_words: Vec<u64>,
    pub effects: Vec<EffectRecord>,
}

impl fmt::Debug for WasmMachineStepOutput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("WasmMachineStepOutput")
            .field("status", &self.status)
            .field("post_state_words_len", &self.post_state_words.len())
            .field("effects_len", &self.effects.len())
            .finish()
    }
}

impl Drop for WasmMachineStepOutput {
    fn drop(&mut self) {
        zeroize_u64s(&mut self.post_state_words);
    }
}

pub(crate) fn zeroize_bytes(buf: &mut [u8]) {
    buf.fill(0);
    compiler_fence(Ordering::SeqCst);
}

pub(crate) fn zeroize_u64s(buf: &mut [u64]) {
    buf.fill(0);
    compiler_fence(Ordering::SeqCst);
}

/// RAII wrapper for secret-bearing byte buffers that unconditionally wipes every byte on drop
/// across all normal, error, and panic unwinding paths.
#[derive(Clone, Default, PartialEq, Eq)]
struct ZeroizingBytes(Vec<u8>);

impl ZeroizingBytes {
    fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }

    fn zeroed(len: usize) -> Self {
        Self(vec![0u8; len])
    }

    fn as_slice(&self) -> &[u8] {
        &self.0
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.0
    }

    fn extend_from_slice(&mut self, slice: &[u8]) {
        self.0.extend_from_slice(slice);
    }

    fn take_vec(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.0)
    }
}

impl fmt::Debug for ZeroizingBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ZeroizingBytes(<{} bytes redacted>)", self.0.len())
    }
}

impl Drop for ZeroizingBytes {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.0);
        self.0.clear();
    }
}

fn encode_request_frame_zeroizing(
    mode: u32,
    state_bytes: &[u8],
    input_bytes: &[u8],
) -> Result<ZeroizingBytes, WasmRunnerError> {
    if state_bytes.len() > WASM_MAX_STATE_BYTES {
        return Err(WasmRunnerError::FrameBoundsExceeded(format!(
            "state payload {} bytes exceeds limit ({WASM_MAX_STATE_BYTES})",
            state_bytes.len()
        )));
    }
    if input_bytes.len() > WASM_MAX_INPUT_BYTES {
        return Err(WasmRunnerError::FrameBoundsExceeded(format!(
            "input payload {} bytes exceeds limit ({WASM_MAX_INPUT_BYTES})",
            input_bytes.len()
        )));
    }
    let total = WASM_REQ_HEADER_BYTES
        .checked_add(state_bytes.len())
        .and_then(|n| n.checked_add(input_bytes.len()))
        .ok_or_else(|| {
            WasmRunnerError::FrameBoundsExceeded("request frame size overflow".into())
        })?;
    let mut frame = ZeroizingBytes::with_capacity(total);
    frame.extend_from_slice(&WASM_FRAME_MAGIC.to_le_bytes());
    frame.extend_from_slice(&mode.to_le_bytes());
    frame.extend_from_slice(&(input_bytes.len() as u32).to_le_bytes());
    frame.extend_from_slice(&(state_bytes.len() as u32).to_le_bytes());
    frame.extend_from_slice(state_bytes);
    frame.extend_from_slice(input_bytes);
    Ok(frame)
}

/// Encodes a canonical 16-byte request header plus state and input payloads.
pub fn encode_request_frame(
    mode: u32,
    state_bytes: &[u8],
    input_bytes: &[u8],
) -> Result<Vec<u8>, WasmRunnerError> {
    encode_request_frame_zeroizing(mode, state_bytes, input_bytes).map(|mut z| z.take_vec())
}

fn read_exact_checked<R: Read>(
    reader: &mut R,
    buf: &mut [u8],
    section: &'static str,
) -> Result<(), WasmRunnerError> {
    let mut off = 0usize;
    while off < buf.len() {
        match reader.read(&mut buf[off..]) {
            Ok(0) => {
                if off == 0 && section == "response header" {
                    return Err(WasmRunnerError::GuestCrashed(
                        "unexpected EOF reading response header".into(),
                    ));
                }
                return Err(WasmRunnerError::MalformedResponse(format!(
                    "truncated {section} (expected {} bytes, got {off})",
                    buf.len()
                )));
            }
            Ok(n) => off += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(WasmRunnerError::SandboxIo(format!(
                    "failed reading {section}: {e}"
                )));
            }
        }
    }
    Ok(())
}

/// Strictly reads and validates one framed response from `reader`.
pub fn read_response_frame<R: Read>(reader: &mut R) -> Result<WasmFrameReply, WasmRunnerError> {
    let mut hdr = [0u8; WASM_RESP_HEADER_BYTES];
    read_exact_checked(reader, &mut hdr, "response header")?;
    let magic = u32::from_le_bytes(hdr[0..4].try_into().unwrap());
    if magic != WASM_FRAME_MAGIC {
        return Err(WasmRunnerError::MalformedResponse(format!(
            "invalid response magic 0x{magic:08x} (expected 0x{WASM_FRAME_MAGIC:08x})"
        )));
    }
    let status = i32::from_le_bytes(hdr[4..8].try_into().unwrap());
    let out_len = u32::from_le_bytes(hdr[8..12].try_into().unwrap()) as usize;
    let state_len = u32::from_le_bytes(hdr[12..16].try_into().unwrap()) as usize;
    let eff_len = u32::from_le_bytes(hdr[16..20].try_into().unwrap()) as usize;

    if state_len > WASM_MAX_STATE_BYTES {
        return Err(WasmRunnerError::OversizeResponse {
            field: "state_len",
            actual: state_len,
            limit: WASM_MAX_STATE_BYTES,
        });
    }
    if out_len > WASM_MAX_OUTPUT_BYTES {
        return Err(WasmRunnerError::OversizeResponse {
            field: "out_len",
            actual: out_len,
            limit: WASM_MAX_OUTPUT_BYTES,
        });
    }
    if eff_len > WASM_MAX_EFFECT_BYTES {
        return Err(WasmRunnerError::OversizeResponse {
            field: "eff_len",
            actual: eff_len,
            limit: WASM_MAX_EFFECT_BYTES,
        });
    }
    if status != 0 && (state_len != 0 || out_len != 0 || eff_len != 0) {
        return Err(WasmRunnerError::MalformedResponse(format!(
            "nonzero status ({status}) carried non-empty body lengths (state={state_len}, out={out_len}, eff={eff_len})"
        )));
    }

    let mut state_bytes = ZeroizingBytes::zeroed(state_len);
    if state_len > 0 {
        read_exact_checked(reader, state_bytes.as_mut_slice(), "response state body")?;
    }
    let mut output_bytes = ZeroizingBytes::zeroed(out_len);
    if out_len > 0 {
        read_exact_checked(reader, output_bytes.as_mut_slice(), "response output body")?;
    }
    let mut effect_bytes = ZeroizingBytes::zeroed(eff_len);
    if eff_len > 0 {
        read_exact_checked(reader, effect_bytes.as_mut_slice(), "response effect body")?;
    }
    Ok(WasmFrameReply {
        status,
        state_bytes: state_bytes.take_vec(),
        output_bytes: output_bytes.take_vec(),
        effect_bytes: effect_bytes.take_vec(),
    })
}

fn find_exe_on_path(bin: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?)
        .map(|d| d.join(bin))
        .find(|p| p.is_file())
}

fn resolve_required_engine(
    override_path: Option<&Path>,
    bin_name: &str,
) -> Result<PathBuf, WasmRunnerError> {
    if let Some(p) = override_path {
        if !p.is_file() {
            return Err(WasmRunnerError::MissingEngine(format!(
                "configured '{bin_name}' binary not found at {}",
                p.display()
            )));
        }
        return Ok(fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf()));
    }
    let found = find_exe_on_path(bin_name).ok_or_else(|| {
        WasmRunnerError::MissingEngine(format!("required '{bin_name}' binary not found on PATH"))
    })?;
    Ok(fs::canonicalize(&found).unwrap_or(found))
}

/// Probes an external engine binary with `--version` using a cleared environment and bounded timeout.
pub fn probe_engine_version(bin: &Path) -> Result<String, String> {
    let mut child = Command::new(bin)
        .env_clear()
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn '{} --version': {e}", bin.display()))?;
    let stdout_pipe = child.stdout.take().unwrap();
    let stderr_pipe = child.stderr.take().unwrap();
    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stdout_pipe
            .take(MAX_VERSION_OUTPUT_BYTES)
            .read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = stderr_pipe
            .take(MAX_VERSION_OUTPUT_BYTES)
            .read_to_end(&mut buf);
        buf
    });
    let started = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if started.elapsed() >= ENGINE_VERSION_PROBE_TIMEOUT => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(format!("'{} --version' timed out", bin.display()));
            }
            Ok(None) => thread::sleep(Duration::from_millis(2)),
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(format!(
                    "failed waiting on '{} --version': {e}",
                    bin.display()
                ));
            }
        }
    };
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    if !status.success() {
        return Err(format!(
            "'{} --version' failed (code={:?}): {}",
            bin.display(),
            status.code(),
            String::from_utf8_lossy(&stderr).trim()
        ));
    }
    let first_line = String::from_utf8_lossy(&stdout)
        .lines()
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    if first_line.is_empty() {
        return Err(format!(
            "'{} --version' returned empty output",
            bin.display()
        ));
    }
    Ok(first_line)
}

/// Probes the local `qemu-riscv64` binary version string if available.
pub fn probe_qemu_version() -> Result<String, String> {
    let qemu = find_exe_on_path("qemu-riscv64")
        .ok_or_else(|| "required 'qemu-riscv64' binary not found on PATH".to_string())?;
    probe_engine_version(&qemu)
}

/// Checks whether both `bwrap` and `wasmtime` are available on the host.
pub fn local_wasm_engine_available(config: &WasmLaunchConfig) -> bool {
    resolve_required_engine(config.bwrap_bin.as_deref(), "bwrap").is_ok()
        && resolve_required_engine(config.wasmtime_bin.as_deref(), "wasmtime").is_ok()
}

fn alloc_private_temp_file(
    prefix: &str,
    suffix: &str,
    read: bool,
) -> Result<(PathBuf, File), WasmRunnerError> {
    let dir = env::temp_dir();
    for _ in 0..64 {
        let p = dir.join(format!(
            "wrela_{prefix}_{}_{}.{suffix}",
            std::process::id(),
            WASM_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut opts = OpenOptions::new();
        opts.create_new(true).read(read).write(true);
        #[cfg(unix)]
        opts.mode(0o600);
        match opts.open(&p) {
            Ok(f) => return Ok((p, f)),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(WasmRunnerError::SandboxIo(format!(
                    "failed to allocate temp {prefix} file: {e}"
                )));
            }
        }
    }
    Err(WasmRunnerError::SandboxIo(format!(
        "exhausted unique temp file attempts for {prefix}"
    )))
}

struct TempVerifiedFile {
    path: PathBuf,
}

impl TempVerifiedFile {
    fn create(prefix: &str, bytes: &[u8]) -> Result<Self, WasmRunnerError> {
        let (path, mut file) = alloc_private_temp_file(prefix, "wasm", false)?;
        if let Err(e) = file.write_all(bytes).and_then(|()| file.flush()) {
            drop(file);
            let _ = fs::remove_file(&path);
            return Err(WasmRunnerError::SandboxIo(format!(
                "failed writing verified {prefix} image: {e}"
            )));
        }
        drop(file);
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempVerifiedFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

const SANDBOX_WASMTIME_PATH: &str = "/tmp/wasmtime";
const SANDBOX_APP_WASM_PATH: &str = "/tmp/app.wasm";
const SANDBOX_ADAPTER_WASM_PATH: &str = "/tmp/adapter.wasm";

fn build_bwrap_args(
    wasmtime_bin: &Path,
    app_wasm_path: &Path,
    adapter_wasm_path: &Path,
    enable_simd128: bool,
) -> Vec<OsString> {
    let simd_flag = if enable_simd128 { "simd=y" } else { "simd=n" };
    let mut bargs: Vec<OsString> = Vec::new();
    for sys_dir in ["/usr", "/lib", "/lib64", "/bin"] {
        if Path::new(sys_dir).exists() {
            bargs.extend(["--ro-bind".into(), sys_dir.into(), sys_dir.into()]);
        }
    }
    bargs.extend([
        "--size".into(),
        "67108864".into(),
        "--tmpfs".into(),
        "/tmp".into(),
        "--dev".into(),
        "/dev".into(),
        "--proc".into(),
        "/proc".into(),
        "--clearenv".into(),
        // Bind ONLY the single verified wasmtime binary file into the sandbox tmpfs,
        // never its host parent directory (e.g. `/tmp` or `~/.local/bin`).
        "--ro-bind".into(),
        wasmtime_bin.as_os_str().to_os_string(),
        SANDBOX_WASMTIME_PATH.into(),
        "--ro-bind".into(),
        app_wasm_path.as_os_str().to_os_string(),
        SANDBOX_APP_WASM_PATH.into(),
        "--ro-bind".into(),
        adapter_wasm_path.as_os_str().to_os_string(),
        SANDBOX_ADAPTER_WASM_PATH.into(),
        "--setenv".into(),
        "PATH".into(),
        "/usr/bin:/bin".into(),
        "--unshare-all".into(),
        "--cap-drop".into(),
        "ALL".into(),
        "--hostname".into(),
        "wrela-wasm-sandbox".into(),
        "--new-session".into(),
        "--die-with-parent".into(),
        "--seccomp".into(),
        "3".into(),
        "--".into(),
        SANDBOX_WASMTIME_PATH.into(),
        "run".into(),
        "-C".into(),
        "cache=n".into(),
        "-C".into(),
        "parallel-compilation=n".into(),
        "-W".into(),
        simd_flag.into(),
        "-W".into(),
        "relaxed-simd=n".into(),
        "-W".into(),
        "threads=n".into(),
        "-W".into(),
        "shared-memory=n".into(),
        "-W".into(),
        "multi-memory=n".into(),
        "-W".into(),
        "memory64=n".into(),
        "-S".into(),
        "inherit-network=n".into(),
        "-S".into(),
        "inherit-env=n".into(),
        "-S".into(),
        "tcp=n".into(),
        "-S".into(),
        "udp=n".into(),
        "-S".into(),
        "allow-ip-name-lookup=n".into(),
        "--preload".into(),
        format!("app={SANDBOX_APP_WASM_PATH}").into(),
        SANDBOX_ADAPTER_WASM_PATH.into(),
    ]);
    bargs
}

struct ResidentWasmChild {
    child: Child,
    write_tx: Option<SyncSender<ZeroizingBytes>>,
    write_done_rx: Option<Receiver<Result<(), String>>>,
    writer_thread: Option<JoinHandle<()>>,
    rx: Option<Receiver<Result<WasmFrameReply, WasmRunnerError>>>,
    reader_thread: Option<JoinHandle<()>>,
}

impl ResidentWasmChild {
    fn is_exited(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(Some(_)) | Err(_))
    }

    fn is_healthy(&mut self) -> bool {
        if self.is_exited() {
            return false;
        }
        // Any pre-call reply (`Ok(_)`) indicates protocol desync; `Disconnected` means
        // the reader thread exited. Only `Empty` is healthy.
        let reader_ok = match self.rx.as_ref() {
            Some(rx) => matches!(rx.try_recv(), Err(TryRecvError::Empty)),
            None => false,
        };
        if !reader_ok {
            return false;
        }
        // Likewise, writer_thread must be alive with no stray unread write completion.
        let writer_ok = match self.write_done_rx.as_ref() {
            Some(wd_rx) => matches!(wd_rx.try_recv(), Err(TryRecvError::Empty)),
            None => false,
        };
        if !writer_ok {
            return false;
        }
        self.write_tx.is_some()
            && self
                .writer_thread
                .as_ref()
                .is_some_and(|h| !h.is_finished())
            && self
                .reader_thread
                .as_ref()
                .is_some_and(|h| !h.is_finished())
    }

    fn shutdown(mut self, graceful: bool) {
        // Close write_tx so writer_thread closes stdin on a healthy child, and drop both
        // bounded receivers BEFORE waiting/joining so neither helper thread can ever block
        // on `sync_channel(1)::send`.
        drop(self.write_tx.take());
        drop(self.rx.take());
        drop(self.write_done_rx.take());
        if graceful {
            let deadline = Instant::now() + Duration::from_millis(150);
            loop {
                match self.child.try_wait() {
                    Ok(Some(_)) => break,
                    Ok(None) if Instant::now() < deadline => {
                        thread::sleep(Duration::from_millis(2));
                    }
                    _ => {
                        let _ = self.child.kill();
                        let _ = self.child.wait();
                        break;
                    }
                }
            }
        } else {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
        if let Some(handle) = self.writer_thread.take() {
            let _ = handle.join();
        }
        if let Some(handle) = self.reader_thread.take() {
            let _ = handle.join();
        }
    }
}

/// Persistent warm isolated Wasm runner backed by `bwrap` + `seccomp-bpf` + `wasmtime --preload`.
pub struct WasmRunner {
    app_file: TempVerifiedFile,
    adapter_file: TempVerifiedFile,
    adapter_receipt_id: Digest,
    adapter_sha256: Digest,
    bwrap_bin: PathBuf,
    wasmtime_bin: PathBuf,
    engine_version: String,
    seccomp_bpf: Vec<u8>,
    call_timeout: Duration,
    enable_simd128: bool,
    resident: Option<ResidentWasmChild>,
    spawn_count: u64,
}

impl WasmRunner {
    /// Target-aware verified loader: enables `-W simd=y` strictly after verifying
    /// `target.validate_registered_target()?` returns `RegisteredTargetKind::WasmSimdPrivate`
    /// AND `config.host_supports_simd128 == true`. Keeps `-W simd=n` for scalar `wasm_int`,
    /// and rejects `wasm_frame_adapter`, RV64, and forged/unregistered target descriptors
    /// fail-closed before spawning Wasmtime.
    pub fn load_verified_for_target(
        app_wasm_bytes: &[u8],
        target: &TargetDescriptor,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        config: WasmLaunchConfig,
    ) -> Result<Self, WasmRunnerError> {
        let enable_simd128 = match target.validate_registered_target() {
            Ok(RegisteredTargetKind::WasmPrivate) => false,
            Ok(RegisteredTargetKind::WasmSimdPrivate) => {
                if !config.host_supports_simd128 {
                    return Err(WasmRunnerError::UnsupportedFeature(
                        "wasm_simd128 receipt requires host simd128 support (disabled fail-closed)"
                            .into(),
                    ));
                }
                true
            }
            Ok(RegisteredTargetKind::Rv64(_)) => {
                return Err(WasmRunnerError::UnsupportedFeature(format!(
                    "cannot launch WasmRunner for non-Wasm target '{}'",
                    target.isa_profile
                )));
            }
            Ok(
                RegisteredTargetKind::WasmSharedRegionsScalar
                | RegisteredTargetKind::WasmSharedRegionsSimd,
            ) => {
                return Err(WasmRunnerError::UnsupportedFeature(format!(
                    "target '{}' uses shared_regions ABI and must execute via SharedRegionsRunner (private WasmRunner rejects shared imports fail-closed)",
                    target.isa_profile
                )));
            }
            Err(msg) => {
                return Err(WasmRunnerError::UnsupportedFeature(format!(
                    "cannot launch WasmRunner for unregistered or restricted target '{}': {msg}",
                    target.isa_profile
                )));
            }
        };
        Self::load_verified_inner(
            app_wasm_bytes,
            cas,
            kernel_id,
            repo_root,
            config,
            enable_simd128,
        )
    }

    /// Verifies the pinned frame adapter in `.cas/`, validates the host sandbox & engine,
    /// materializes verified read-only module images, and warms up the sandboxed resident child
    /// strictly in scalar (`-W simd=n`) mode.
    pub fn load_verified(
        app_wasm_bytes: &[u8],
        cas: &CasStore,
        kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        config: WasmLaunchConfig,
    ) -> Result<Self, WasmRunnerError> {
        Self::load_verified_inner(app_wasm_bytes, cas, kernel_id, repo_root, config, false)
    }

    fn load_verified_inner(
        app_wasm_bytes: &[u8],
        cas: &CasStore,
        kernel_id: CoreKernelId,
        repo_root: Option<&Path>,
        config: WasmLaunchConfig,
        enable_simd128: bool,
    ) -> Result<Self, WasmRunnerError> {
        if enable_simd128 && !config.host_supports_simd128 {
            return Err(WasmRunnerError::UnsupportedFeature(
                "wasm_simd128 receipt requires host simd128 support (disabled fail-closed)".into(),
            ));
        }
        const WASM_HEADER: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        if app_wasm_bytes.len() < WASM_HEADER.len()
            || app_wasm_bytes[..WASM_HEADER.len()] != WASM_HEADER
            || app_wasm_bytes.len() > WASM_MAX_INPUT_BYTES
        {
            return Err(WasmRunnerError::FrameBoundsExceeded(format!(
                "invalid Wasm application image ({} bytes)",
                app_wasm_bytes.len()
            )));
        }

        let verified_adapter = cas
            .verify_adapter_head(config.expected_adapter_sha256, kernel_id, repo_root)
            .map_err(|e| WasmRunnerError::AdapterVerificationFailed(e.to_string()))?;

        let bwrap_bin = resolve_required_engine(config.bwrap_bin.as_deref(), "bwrap")?;
        let wasmtime_bin = resolve_required_engine(config.wasmtime_bin.as_deref(), "wasmtime")?;
        let engine_version =
            probe_engine_version(&wasmtime_bin).map_err(WasmRunnerError::MissingEngine)?;
        let seccomp_bpf = build_wasmtime_seccomp_bpf()?;

        let app_file = TempVerifiedFile::create("wasm_app", app_wasm_bytes)?;
        let adapter_file =
            TempVerifiedFile::create("wasm_adapter", &verified_adapter.artifact_bytes)?;

        let mut runner = Self {
            app_file,
            adapter_file,
            adapter_receipt_id: verified_adapter.receipt.receipt_id,
            adapter_sha256: verified_adapter.receipt.body.artifact_sha256,
            bwrap_bin,
            wasmtime_bin,
            engine_version,
            seccomp_bpf,
            call_timeout: config.call_timeout,
            enable_simd128,
            resident: None,
            spawn_count: 0,
        };
        runner.spawn_resident()?;
        Ok(runner)
    }

    pub fn adapter_receipt_id(&self) -> Digest {
        self.adapter_receipt_id
    }

    pub fn adapter_sha256(&self) -> Digest {
        self.adapter_sha256
    }

    pub fn engine_version(&self) -> &str {
        &self.engine_version
    }

    pub fn spawn_count(&self) -> u64 {
        self.spawn_count
    }

    pub fn is_simd_enabled(&self) -> bool {
        self.enable_simd128
    }

    pub fn sandbox_policy_label(&self) -> &'static str {
        if self.enable_simd128 {
            WASM_SIMD_SANDBOX_POLICY_LABEL
        } else {
            WASM_SANDBOX_POLICY_LABEL
        }
    }

    /// Returns the OS process ID of the live isolated sandboxed Wasm child, if running.
    pub fn child_pid(&self) -> Option<u32> {
        self.resident.as_ref().map(|r| r.child.id())
    }

    /// Immediately terminates and reaps the live sandboxed child process (used for
    /// deterministic crash recovery and fault-injection cleanup).
    pub fn terminate_resident(&mut self) {
        self.kill_and_reap();
    }

    fn kill_and_reap(&mut self) {
        if let Some(child) = self.resident.take() {
            child.shutdown(false);
        }
    }

    fn spawn_resident(&mut self) -> Result<(), WasmRunnerError> {
        self.kill_and_reap();

        let (bpf_path, mut bpf_file) = alloc_private_temp_file("wasm_seccomp", "bpf", true)?;
        let bpf_res = bpf_file
            .write_all(&self.seccomp_bpf)
            .and_then(|()| bpf_file.seek(SeekFrom::Start(0)));
        let _ = fs::remove_file(&bpf_path);
        bpf_res.map_err(|e| {
            WasmRunnerError::SandboxIo(format!("failed preparing seccomp-bpf fd: {e}"))
        })?;

        let bargs = build_bwrap_args(
            &self.wasmtime_bin,
            self.app_file.path(),
            self.adapter_file.path(),
            self.enable_simd128,
        );

        // Pure safe Rust fd-3 handoff for `bwrap --seccomp 3`:
        // `/bin/sh` executes a constant literal script with zero string interpolation,
        // duplicates inherited fd 2 (the unlinked seccomp-bpf file) to fd 3, redirects
        // stderr to `/dev/null` (so guest traps never leak secrets), and immediately
        // `exec`s `bwrap`, replacing the shell process before any untrusted code runs.
        let mut cmd = Command::new("/bin/sh");
        cmd.env_clear()
            .arg("-c")
            .arg("exec 3<&2 2>/dev/null; exec \"$@\"")
            .arg("--")
            .arg(self.bwrap_bin.as_os_str());
        for a in &bargs {
            cmd.arg(a.as_os_str());
        }
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::from(bpf_file))
            .spawn()
            .map_err(|e| {
                WasmRunnerError::SandboxIo(format!("failed to spawn isolated Wasm sandbox: {e}"))
            })?;

        let mut stdin = child.stdin.take().ok_or_else(|| {
            let _ = child.kill();
            let _ = child.wait();
            WasmRunnerError::SandboxIo("missing stdin pipe on isolated Wasm child".into())
        })?;
        let mut stdout = child.stdout.take().ok_or_else(|| {
            let _ = child.kill();
            let _ = child.wait();
            WasmRunnerError::SandboxIo("missing stdout pipe on isolated Wasm child".into())
        })?;

        let (write_tx, write_rx) = mpsc::sync_channel::<ZeroizingBytes>(1);
        let (write_done_tx, write_done_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        let writer_thread = thread::spawn(move || {
            while let Ok(req) = write_rx.recv() {
                let res = stdin
                    .write_all(req.as_slice())
                    .and_then(|()| stdin.flush())
                    .map_err(|e| {
                        format!("failed writing request frame to isolated Wasm child: {e}")
                    });
                let is_err = res.is_err();
                // Drop immediately so ZeroizingBytes wipes secret frame bytes right away.
                drop(req);
                if write_done_tx.send(res).is_err() || is_err {
                    break;
                }
            }
        });

        let (tx, rx) = mpsc::sync_channel(1);
        let reader_thread = thread::spawn(move || {
            loop {
                match read_response_frame(&mut stdout) {
                    Ok(reply) => {
                        if tx.send(Ok(reply)).is_err() {
                            break;
                        }
                    }
                    Err(err) => {
                        let _ = tx.send(Err(err));
                        break;
                    }
                }
            }
        });

        self.spawn_count = self.spawn_count.saturating_add(1);
        self.resident = Some(ResidentWasmChild {
            child,
            write_tx: Some(write_tx),
            write_done_rx: Some(write_done_rx),
            writer_thread: Some(writer_thread),
            rx: Some(rx),
            reader_thread: Some(reader_thread),
        });
        Ok(())
    }

    fn ensure_running(&mut self) -> Result<(), WasmRunnerError> {
        let needs_spawn = match self.resident.as_mut() {
            None => true,
            Some(res) => !res.is_healthy(),
        };
        if needs_spawn {
            self.spawn_resident()?;
        }
        Ok(())
    }

    /// Sends one variable-length binary frame to the warm isolated Wasm child and validates
    /// its framed reply within `call_timeout`. Kills and reaps the child immediately on any
    /// trap, timeout, crash, stalled write, or malformed/oversize reply.
    pub fn call_frame(
        &mut self,
        mode: u32,
        state_bytes: &[u8],
        input_bytes: &[u8],
    ) -> Result<WasmFrameReply, WasmRunnerError> {
        let req = encode_request_frame_zeroizing(mode, state_bytes, input_bytes)?;
        self.ensure_running()?;

        let timeout = self.call_timeout;
        let deadline = Instant::now() + timeout;

        let enqueue_res = {
            let res = self.resident.as_ref().expect("resident child just ensured");
            let write_tx = res.write_tx.as_ref().ok_or_else(|| {
                WasmRunnerError::SandboxIo("isolated Wasm child writer channel closed".into())
            })?;
            write_tx.try_send(req)
        };
        match enqueue_res {
            Ok(()) => {}
            Err(TrySendError::Full(req_back)) => {
                drop(req_back);
                self.kill_and_reap();
                return Err(WasmRunnerError::SandboxIo(
                    "isolated Wasm child writer queue unexpectedly full".into(),
                ));
            }
            Err(TrySendError::Disconnected(req_back)) => {
                drop(req_back);
                self.kill_and_reap();
                return Err(WasmRunnerError::GuestCrashed(
                    "isolated Wasm child writer thread disconnected".into(),
                ));
            }
        }

        let write_wait = deadline.saturating_duration_since(Instant::now());
        let write_done_res = {
            let res = self.resident.as_ref().expect("resident child active");
            let wd_rx = res.write_done_rx.as_ref().ok_or_else(|| {
                WasmRunnerError::SandboxIo("isolated Wasm child write_done channel closed".into())
            })?;
            wd_rx.recv_timeout(write_wait)
        };
        match write_done_res {
            Ok(Ok(())) => {}
            Ok(Err(msg)) => {
                self.kill_and_reap();
                return Err(WasmRunnerError::GuestCrashed(msg));
            }
            Err(RecvTimeoutError::Timeout) => {
                self.kill_and_reap();
                return Err(WasmRunnerError::Timeout {
                    timeout_ms: timeout.as_millis() as u64,
                });
            }
            Err(RecvTimeoutError::Disconnected) => {
                self.kill_and_reap();
                return Err(WasmRunnerError::GuestCrashed(
                    "isolated Wasm child writer disconnected before finishing write".into(),
                ));
            }
        }

        let reply_wait = deadline.saturating_duration_since(Instant::now());
        let recv_res = {
            let res = self.resident.as_ref().expect("resident child active");
            let rx = res.rx.as_ref().ok_or_else(|| {
                WasmRunnerError::SandboxIo("isolated Wasm child reply channel closed".into())
            })?;
            rx.recv_timeout(reply_wait)
        };
        match recv_res {
            Ok(Ok(reply)) => Ok(reply),
            Ok(Err(err)) => {
                self.kill_and_reap();
                Err(err)
            }
            Err(RecvTimeoutError::Timeout) => {
                self.kill_and_reap();
                Err(WasmRunnerError::Timeout {
                    timeout_ms: timeout.as_millis() as u64,
                })
            }
            Err(RecvTimeoutError::Disconnected) => {
                self.kill_and_reap();
                Err(WasmRunnerError::GuestCrashed(
                    "isolated Wasm child disconnected before replying".into(),
                ))
            }
        }
    }

    /// Executes one pure-mode (`mode = 0`, `state_len = 0`) variable-length binary frame.
    pub fn call_pure_frame(
        &mut self,
        input_bytes: &[u8],
    ) -> Result<WasmFrameReply, WasmRunnerError> {
        let reply = self.call_frame(WASM_MODE_PURE, &[], input_bytes)?;
        if !reply.state_bytes.is_empty() {
            self.kill_and_reap();
            return Err(WasmRunnerError::MalformedResponse(format!(
                "pure-mode reply unexpectedly carried {} state bytes",
                reply.state_bytes.len()
            )));
        }
        Ok(reply)
    }

    /// Executes one stateful machine-mode (`mode = 1`) transition over little-endian `u64`
    /// state words and `(cmd, args[0..3])`, validating post-state length, reply length, and
    /// declared effect records fail-closed while zeroizing transient secret-bearing buffers.
    pub fn call_machine_step(
        &mut self,
        state_words: &[u64],
        cmd: u64,
        args: [u64; 3],
        max_effects: usize,
    ) -> Result<WasmMachineStepOutput, WasmRunnerError> {
        let expected_state_bytes = state_words.len().checked_mul(8).ok_or_else(|| {
            WasmRunnerError::FrameBoundsExceeded("machine state byte length overflow".into())
        })?;
        if expected_state_bytes > WASM_MAX_STATE_BYTES {
            return Err(WasmRunnerError::FrameBoundsExceeded(format!(
                "machine state length {expected_state_bytes} bytes exceeds limit ({WASM_MAX_STATE_BYTES})"
            )));
        }

        let mut state_bytes = ZeroizingBytes::with_capacity(expected_state_bytes);
        for &w in state_words {
            state_bytes.extend_from_slice(&w.to_le_bytes());
        }
        let mut input_bytes = ZeroizingBytes::zeroed(32);
        let in_slice = input_bytes.as_mut_slice();
        in_slice[0..8].copy_from_slice(&cmd.to_le_bytes());
        in_slice[8..16].copy_from_slice(&args[0].to_le_bytes());
        in_slice[16..24].copy_from_slice(&args[1].to_le_bytes());
        in_slice[24..32].copy_from_slice(&args[2].to_le_bytes());

        let reply = self.call_frame(
            WASM_MODE_MACHINE,
            state_bytes.as_slice(),
            input_bytes.as_slice(),
        )?;
        drop(state_bytes);
        drop(input_bytes);

        self.decode_machine_step_reply(reply, expected_state_bytes, state_words.len(), max_effects)
    }

    /// Executes one canonical `transition` step matching `WrelaTargets.Isa.WasmTarget.TotalCorrectWasmCanon`:
    /// passes 1-indexed handler mode (`mode = cmd + 1`) and exact handler-arity argument words
    /// (`args.len() * 8` bytes, e.g. `0`, `8`, `16`, or `24` bytes) while zeroizing all
    /// transient state/input/reply buffers.
    pub fn call_canonical_machine_step(
        &mut self,
        state_words: &[u64],
        cmd: u64,
        args: &[u64],
        max_effects: usize,
    ) -> Result<WasmMachineStepOutput, WasmRunnerError> {
        let expected_state_bytes = state_words.len().checked_mul(8).ok_or_else(|| {
            WasmRunnerError::FrameBoundsExceeded("machine state byte length overflow".into())
        })?;
        if expected_state_bytes > WASM_MAX_STATE_BYTES {
            return Err(WasmRunnerError::FrameBoundsExceeded(format!(
                "machine state length {expected_state_bytes} bytes exceeds limit ({WASM_MAX_STATE_BYTES})"
            )));
        }
        let mode = cmd
            .checked_add(1)
            .and_then(|m| u32::try_from(m).ok())
            .ok_or_else(|| {
                WasmRunnerError::FrameBoundsExceeded(format!(
                    "canonical handler cmd {cmd} overflows u32 frame mode"
                ))
            })?;
        let input_len = args.len().checked_mul(8).ok_or_else(|| {
            WasmRunnerError::FrameBoundsExceeded("canonical machine input length overflow".into())
        })?;
        if input_len > WASM_MAX_INPUT_BYTES {
            return Err(WasmRunnerError::FrameBoundsExceeded(format!(
                "canonical machine input length {input_len} bytes exceeds limit ({WASM_MAX_INPUT_BYTES})"
            )));
        }

        let mut state_bytes = ZeroizingBytes::with_capacity(expected_state_bytes);
        for &w in state_words {
            state_bytes.extend_from_slice(&w.to_le_bytes());
        }
        let mut input_bytes = ZeroizingBytes::with_capacity(input_len);
        for &arg in args {
            input_bytes.extend_from_slice(&arg.to_le_bytes());
        }

        let reply = self.call_frame(mode, state_bytes.as_slice(), input_bytes.as_slice())?;
        drop(state_bytes);
        drop(input_bytes);

        self.decode_machine_step_reply(reply, expected_state_bytes, state_words.len(), max_effects)
    }

    fn decode_machine_step_reply(
        &mut self,
        reply: WasmFrameReply,
        expected_state_bytes: usize,
        state_word_count: usize,
        max_effects: usize,
    ) -> Result<WasmMachineStepOutput, WasmRunnerError> {
        if reply.status != 0 {
            if !reply.state_bytes.is_empty()
                || !reply.output_bytes.is_empty()
                || !reply.effect_bytes.is_empty()
            {
                self.kill_and_reap();
                return Err(WasmRunnerError::MalformedResponse(
                    "rejected machine reply carried non-empty payload".into(),
                ));
            }
            return Ok(WasmMachineStepOutput {
                status: (reply.status as i64) as u64,
                reply: 0,
                post_state_words: Vec::new(),
                effects: Vec::new(),
            });
        }

        if reply.state_bytes.len() != expected_state_bytes {
            self.kill_and_reap();
            return Err(WasmRunnerError::MalformedResponse(format!(
                "machine post-state length mismatch: expected {expected_state_bytes} bytes, got {}",
                reply.state_bytes.len()
            )));
        }
        let out_reply = match reply.output_bytes.len() {
            0 => 0u64,
            8 => u64::from_le_bytes(reply.output_bytes[0..8].try_into().unwrap()),
            other => {
                self.kill_and_reap();
                return Err(WasmRunnerError::MalformedResponse(format!(
                    "machine reply output length {other} bytes invalid (expected 0 or 8)"
                )));
            }
        };
        if !reply
            .effect_bytes
            .len()
            .is_multiple_of(WASM_EFFECT_RECORD_BYTES)
        {
            self.kill_and_reap();
            return Err(WasmRunnerError::MalformedResponse(format!(
                "effect buffer length {} is not a multiple of {WASM_EFFECT_RECORD_BYTES}",
                reply.effect_bytes.len()
            )));
        }
        let effect_count = reply.effect_bytes.len() / WASM_EFFECT_RECORD_BYTES;
        if effect_count > max_effects {
            self.kill_and_reap();
            return Err(WasmRunnerError::OversizeResponse {
                field: "effect_count",
                actual: effect_count,
                limit: max_effects,
            });
        }

        let mut post_state_words = Vec::with_capacity(state_word_count);
        let (state_chunks, _) = reply.state_bytes.as_chunks::<8>();
        for &chunk in state_chunks {
            post_state_words.push(u64::from_le_bytes(chunk));
        }
        let mut effects = Vec::with_capacity(effect_count);
        let (eff_chunks, _) = reply.effect_bytes.as_chunks::<WASM_EFFECT_RECORD_BYTES>();
        for chunk in eff_chunks {
            effects.push(EffectRecord {
                tag: u64::from_le_bytes(chunk[0..8].try_into().unwrap()),
                arg0: u64::from_le_bytes(chunk[8..16].try_into().unwrap()),
                arg1: u64::from_le_bytes(chunk[16..24].try_into().unwrap()),
                arg2: u64::from_le_bytes(chunk[24..32].try_into().unwrap()),
            });
        }

        Ok(WasmMachineStepOutput {
            status: 0,
            reply: out_reply,
            post_state_words,
            effects,
        })
    }
}

impl Drop for WasmRunner {
    fn drop(&mut self) {
        if let Some(child) = self.resident.take() {
            child.shutdown(true);
        }
    }
}

/// Validates a path-like override for an external engine binary (helper for CLI flags).
pub fn validate_engine_bin_path(raw: &str, label: &str) -> Result<PathBuf, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(format!("{label} path must not be empty"));
    }
    let p = PathBuf::from(trimmed);
    if !p.is_file() {
        return Err(format!(
            "{label} binary '{}' does not exist or is not a regular file",
            p.display()
        ));
    }
    Ok(p)
}

pub fn format_os_path_for_error(p: &OsStr) -> String {
    Path::new(p).display().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn seccomp_bpf_builder_emits_valid_aligned_program() {
        let bpf = build_wasmtime_seccomp_bpf().expect("x86_64 linux bpf");
        assert!(bpf.len() >= 14 * 8);
        assert_eq!(bpf.len() % 8, 0);
    }

    #[test]
    fn frame_codec_rejects_bad_magic_truncated_and_oversize_headers() {
        // 1. Bad magic
        let mut bad_magic = Vec::new();
        bad_magic.extend_from_slice(&0xDEAD_BEEFu32.to_le_bytes());
        bad_magic.extend_from_slice(&[0u8; 16]);
        let err = read_response_frame(&mut Cursor::new(bad_magic)).unwrap_err();
        assert!(matches!(err, WasmRunnerError::MalformedResponse(_)));

        // 2. Truncated header
        let err = read_response_frame(&mut Cursor::new(vec![0x31, 0x46, 0x52, 0x57])).unwrap_err();
        assert!(matches!(err, WasmRunnerError::MalformedResponse(_)));

        // 3. Oversize state_len
        let mut oversize_state = Vec::new();
        oversize_state.extend_from_slice(&WASM_FRAME_MAGIC.to_le_bytes());
        oversize_state.extend_from_slice(&0i32.to_le_bytes());
        oversize_state.extend_from_slice(&0u32.to_le_bytes());
        oversize_state.extend_from_slice(&((WASM_MAX_STATE_BYTES + 1) as u32).to_le_bytes());
        oversize_state.extend_from_slice(&0u32.to_le_bytes());
        let err = read_response_frame(&mut Cursor::new(oversize_state)).unwrap_err();
        assert!(matches!(
            err,
            WasmRunnerError::OversizeResponse {
                field: "state_len",
                ..
            }
        ));

        // 4. Oversize out_len
        let mut oversize_out = Vec::new();
        oversize_out.extend_from_slice(&WASM_FRAME_MAGIC.to_le_bytes());
        oversize_out.extend_from_slice(&0i32.to_le_bytes());
        oversize_out.extend_from_slice(&((WASM_MAX_OUTPUT_BYTES + 1) as u32).to_le_bytes());
        oversize_out.extend_from_slice(&0u32.to_le_bytes());
        oversize_out.extend_from_slice(&0u32.to_le_bytes());
        let err = read_response_frame(&mut Cursor::new(oversize_out)).unwrap_err();
        assert!(matches!(
            err,
            WasmRunnerError::OversizeResponse {
                field: "out_len",
                ..
            }
        ));

        // 5. Oversize eff_len
        let mut oversize_eff = Vec::new();
        oversize_eff.extend_from_slice(&WASM_FRAME_MAGIC.to_le_bytes());
        oversize_eff.extend_from_slice(&0i32.to_le_bytes());
        oversize_eff.extend_from_slice(&0u32.to_le_bytes());
        oversize_eff.extend_from_slice(&0u32.to_le_bytes());
        oversize_eff.extend_from_slice(&((WASM_MAX_EFFECT_BYTES + 1) as u32).to_le_bytes());
        let err = read_response_frame(&mut Cursor::new(oversize_eff)).unwrap_err();
        assert!(matches!(
            err,
            WasmRunnerError::OversizeResponse {
                field: "eff_len",
                ..
            }
        ));

        // 6. Truncated body
        let mut trunc_body = Vec::new();
        trunc_body.extend_from_slice(&WASM_FRAME_MAGIC.to_le_bytes());
        trunc_body.extend_from_slice(&0i32.to_le_bytes());
        trunc_body.extend_from_slice(&16u32.to_le_bytes());
        trunc_body.extend_from_slice(&0u32.to_le_bytes());
        trunc_body.extend_from_slice(&0u32.to_le_bytes());
        trunc_body.extend_from_slice(&[1, 2, 3, 4]);
        let err = read_response_frame(&mut Cursor::new(trunc_body)).unwrap_err();
        assert!(matches!(err, WasmRunnerError::MalformedResponse(_)));

        // 7. Nonzero status with non-empty body
        let mut bad_err_body = Vec::new();
        bad_err_body.extend_from_slice(&WASM_FRAME_MAGIC.to_le_bytes());
        bad_err_body.extend_from_slice(&(-1i32).to_le_bytes());
        bad_err_body.extend_from_slice(&8u32.to_le_bytes());
        bad_err_body.extend_from_slice(&0u32.to_le_bytes());
        bad_err_body.extend_from_slice(&0u32.to_le_bytes());
        let err = read_response_frame(&mut Cursor::new(bad_err_body)).unwrap_err();
        assert!(matches!(err, WasmRunnerError::MalformedResponse(_)));

        // 8. Request oversize rejected before send
        let err = encode_request_frame(WASM_MODE_PURE, &[0u8; WASM_MAX_STATE_BYTES + 1], &[])
            .unwrap_err();
        assert!(matches!(err, WasmRunnerError::FrameBoundsExceeded(_)));
        let err = encode_request_frame(WASM_MODE_PURE, &[], &vec![0u8; WASM_MAX_INPUT_BYTES + 1])
            .unwrap_err();
        assert!(matches!(err, WasmRunnerError::FrameBoundsExceeded(_)));
    }

    #[test]
    fn bwrap_args_bind_only_single_wasmtime_binary_never_parent_dir() {
        let app = Path::new("/tmp/wrela_app_test.wasm");
        let adapter = Path::new("/tmp/wrela_adapter_test.wasm");

        for (wasmtime_path, forbidden_parent) in [
            (Path::new("/tmp/wasmtime"), "/tmp"),
            (
                Path::new("/home/user/.local/bin/wasmtime"),
                "/home/user/.local/bin",
            ),
        ] {
            let bargs = build_bwrap_args(wasmtime_path, app, adapter, false);
            let strs: Vec<String> = bargs
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();

            // Never expose host parent directory via `--ro-bind <parent> ...`.
            for win in strs.windows(3) {
                if win[0] == "--ro-bind" {
                    assert_ne!(
                        win[1], forbidden_parent,
                        "host parent directory '{forbidden_parent}' must NEVER be bind-mounted: {strs:?}"
                    );
                }
            }

            // Locate `--tmpfs /tmp`, `--ro-bind <wasmtime> /tmp/wasmtime`, and `--ro-bind <app> /tmp/app.wasm`.
            let tmpfs_pos = strs
                .windows(2)
                .position(|w| w == ["--tmpfs", "/tmp"])
                .expect("--tmpfs /tmp must be present");
            let wasmtime_bind_pos = strs
                .windows(3)
                .position(|w| {
                    w[0] == "--ro-bind"
                        && w[1] == wasmtime_path.to_string_lossy()
                        && w[2] == SANDBOX_WASMTIME_PATH
                })
                .expect("exact single wasmtime binary must be bound to /tmp/wasmtime");
            let app_bind_pos = strs
                .windows(3)
                .position(|w| {
                    w[0] == "--ro-bind"
                        && w[1] == app.to_string_lossy()
                        && w[2] == SANDBOX_APP_WASM_PATH
                })
                .expect("app.wasm must be bound to /tmp/app.wasm");
            assert!(
                tmpfs_pos < wasmtime_bind_pos && wasmtime_bind_pos < app_bind_pos,
                "wasmtime bind must occur after --tmpfs /tmp and before app.wasm bind: {strs:?}"
            );

            // Command target after `--` must be the fixed neutral `/tmp/wasmtime`.
            let sep_pos = strs
                .iter()
                .position(|s| s == "--")
                .expect("-- separator must be present");
            assert_eq!(
                strs.get(sep_pos + 1).map(String::as_str),
                Some(SANDBOX_WASMTIME_PATH)
            );
            // Scalar mode MUST pass -W simd=n and keep all forbidden extensions disabled.
            assert!(strs.windows(2).any(|w| w == ["-W", "simd=n"]));
            assert!(!strs.windows(2).any(|w| w == ["-W", "simd=y"]));
            for forbidden in [
                "relaxed-simd=n",
                "threads=n",
                "shared-memory=n",
                "multi-memory=n",
                "memory64=n",
            ] {
                assert!(strs.windows(2).any(|w| w == ["-W", forbidden]));
            }

            // SIMD128 mode passes -W simd=y ONLY and still keeps ALL forbidden flags disabled!
            let simd_bargs = build_bwrap_args(wasmtime_path, app, adapter, true);
            let simd_strs: Vec<String> = simd_bargs
                .iter()
                .map(|a| a.to_string_lossy().into_owned())
                .collect();
            assert!(simd_strs.windows(2).any(|w| w == ["-W", "simd=y"]));
            assert!(!simd_strs.windows(2).any(|w| w == ["-W", "simd=n"]));
            for forbidden in [
                "relaxed-simd=n",
                "threads=n",
                "shared-memory=n",
                "multi-memory=n",
                "memory64=n",
            ] {
                assert!(simd_strs.windows(2).any(|w| w == ["-W", forbidden]));
            }
        }
    }

    #[test]
    fn wasm_simd128_fails_closed_when_host_simd_disabled() {
        let cas = CasStore::new(std::env::temp_dir().join("wrela_nonexistent_simd_gate"));
        let kid = CoreKernelId::new(wrela_admit::sha256::sha256(b"kid"));
        let cfg = WasmLaunchConfig {
            host_supports_simd128: false,
            ..WasmLaunchConfig::default()
        };
        let err = match WasmRunner::load_verified_for_target(
            &[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00],
            &TargetDescriptor::wasm_simd128_default(),
            &cas,
            kid,
            None,
            cfg,
        ) {
            Ok(_) => panic!("expected UnsupportedFeature error"),
            Err(e) => e,
        };
        assert!(matches!(err, WasmRunnerError::UnsupportedFeature(_)));
    }

    #[test]
    fn wasm_simd_gate_rejects_adapter_forged_descriptors_and_non_wasm_targets() {
        let cas = CasStore::new(std::env::temp_dir().join("wrela_nonexistent_simd_forge_gate"));
        let kid = CoreKernelId::new(wrela_admit::sha256::sha256(b"kid"));
        let hdr = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];

        // 1. Restricted wasm_frame_adapter profile is rejected before adapter lookup / spawn.
        let adapter_err = match WasmRunner::load_verified_for_target(
            &hdr,
            &TargetDescriptor::wasm_frame_adapter(),
            &cas,
            kid,
            None,
            WasmLaunchConfig::default(),
        ) {
            Ok(_) => panic!("wasm_frame_adapter must be rejected"),
            Err(e) => e,
        };
        assert!(matches!(
            adapter_err,
            WasmRunnerError::UnsupportedFeature(_)
        ));

        // 2. Forged SIMD TargetDescriptor (scalar wasm_int with mutated isa_profile = "wasm_simd128")
        //    cannot pass validate_registered_target and fails closed with UnsupportedFeature!
        let mut forged_simd = TargetDescriptor::wasm_int_default();
        forged_simd.isa_profile = "wasm_simd128".into();
        let forged_err = match WasmRunner::load_verified_for_target(
            &hdr,
            &forged_simd,
            &cas,
            kid,
            None,
            WasmLaunchConfig::default(),
        ) {
            Ok(_) => panic!("forged SIMD TargetDescriptor must be rejected"),
            Err(e) => e,
        };
        assert!(matches!(forged_err, WasmRunnerError::UnsupportedFeature(_)));

        // 3. Forged wasm_simd128 with tampered max_mem_bytes also fails closed!
        let mut tampered_simd = TargetDescriptor::wasm_simd128_default();
        tampered_simd.max_mem_bytes += 65_536;
        let tampered_err = match WasmRunner::load_verified_for_target(
            &hdr,
            &tampered_simd,
            &cas,
            kid,
            None,
            WasmLaunchConfig::default(),
        ) {
            Ok(_) => panic!("tampered SIMD TargetDescriptor must be rejected"),
            Err(e) => e,
        };
        assert!(matches!(
            tampered_err,
            WasmRunnerError::UnsupportedFeature(_)
        ));

        // 4. RV64 target descriptor is rejected with UnsupportedFeature.
        let rv64_err = match WasmRunner::load_verified_for_target(
            &hdr,
            &TargetDescriptor::rv64im_default(),
            &cas,
            kid,
            None,
            WasmLaunchConfig::default(),
        ) {
            Ok(_) => panic!("RV64 target must be rejected by WasmRunner"),
            Err(e) => e,
        };
        assert!(matches!(rv64_err, WasmRunnerError::UnsupportedFeature(_)));

        // 5. Scalar wasm_int with host_supports_simd128 == false proceeds past target check
        //    (fails at adapter lookup in nonexistent CAS, NEVER enables SIMD).
        let scalar_err = match WasmRunner::load_verified_for_target(
            &hdr,
            &TargetDescriptor::wasm_int_default(),
            &cas,
            kid,
            None,
            WasmLaunchConfig {
                host_supports_simd128: false,
                ..WasmLaunchConfig::default()
            },
        ) {
            Ok(_) => panic!("expected adapter missing error in nonexistent CAS"),
            Err(e) => e,
        };
        assert!(matches!(
            scalar_err,
            WasmRunnerError::AdapterVerificationFailed(_)
        ));
    }

    #[test]
    fn zeroizing_bytes_redacts_debug_and_wipes_buffer() {
        let mut buf = ZeroizingBytes::with_capacity(16);
        buf.extend_from_slice(&0xDEAD_BEEF_CAFE_BABEu64.to_le_bytes());
        let dbg = format!("{buf:?}");
        assert!(dbg.contains("redacted"));
        assert!(!dbg.contains("dead") && !dbg.contains("beef"));
        zeroize_bytes(buf.as_mut_slice());
        assert!(buf.as_slice().iter().all(|&b| b == 0));
    }

    #[test]
    fn resident_health_rejects_unsolicited_frame_and_disconnected_channels() {
        // Spawn a harmless long-lived process to test channel health logic deterministically.
        let make_child = || {
            Command::new("/bin/sh")
                .arg("-c")
                .arg("sleep 30")
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .unwrap()
        };

        // Case 1: Unexpected unsolicited frame in bounded sync_channel(1) -> unhealthy.
        {
            let (write_tx, write_rx) = mpsc::sync_channel::<ZeroizingBytes>(1);
            let (_write_done_tx, write_done_rx) = mpsc::sync_channel::<Result<(), String>>(1);
            let (tx, rx) = mpsc::sync_channel::<Result<WasmFrameReply, WasmRunnerError>>(1);
            tx.send(Ok(WasmFrameReply {
                status: 0,
                state_bytes: Vec::new(),
                output_bytes: Vec::new(),
                effect_bytes: Vec::new(),
            }))
            .unwrap();
            let writer_thread = thread::spawn(move || {
                let _ = write_rx.recv();
            });
            let (r_stop_tx, r_stop_rx) = mpsc::sync_channel::<()>(1);
            let reader_thread = thread::spawn(move || {
                let _ = r_stop_rx.recv();
                drop(tx);
            });
            let mut res = ResidentWasmChild {
                child: make_child(),
                write_tx: Some(write_tx),
                write_done_rx: Some(write_done_rx),
                writer_thread: Some(writer_thread),
                rx: Some(rx),
                reader_thread: Some(reader_thread),
            };
            assert!(
                !res.is_healthy(),
                "unsolicited buffered reply frame must mark child unhealthy"
            );
            let _ = r_stop_tx.send(());
            res.shutdown(false);
        }

        // Case 2: Disconnected reader thread -> unhealthy.
        {
            let (write_tx, write_rx) = mpsc::sync_channel::<ZeroizingBytes>(1);
            let (_write_done_tx, write_done_rx) = mpsc::sync_channel::<Result<(), String>>(1);
            let (tx, rx) = mpsc::sync_channel::<Result<WasmFrameReply, WasmRunnerError>>(1);
            drop(tx);
            let writer_thread = thread::spawn(move || {
                let _ = write_rx.recv();
            });
            let reader_thread = thread::spawn(|| {});
            let mut res = ResidentWasmChild {
                child: make_child(),
                write_tx: Some(write_tx),
                write_done_rx: Some(write_done_rx),
                writer_thread: Some(writer_thread),
                rx: Some(rx),
                reader_thread: Some(reader_thread),
            };
            assert!(
                !res.is_healthy(),
                "disconnected reader channel must mark child unhealthy"
            );
            res.shutdown(false);
        }

        // Case 3: Disconnected writer thread -> unhealthy.
        {
            let (write_tx, _write_rx) = mpsc::sync_channel::<ZeroizingBytes>(1);
            let (write_done_tx, write_done_rx) = mpsc::sync_channel::<Result<(), String>>(1);
            drop(write_done_tx);
            let (_tx, rx) = mpsc::sync_channel::<Result<WasmFrameReply, WasmRunnerError>>(1);
            let writer_thread = thread::spawn(|| {});
            let (r_stop_tx, r_stop_rx) = mpsc::sync_channel::<()>(1);
            let reader_thread = thread::spawn(move || {
                let _ = r_stop_rx.recv();
            });
            let mut res = ResidentWasmChild {
                child: make_child(),
                write_tx: Some(write_tx),
                write_done_rx: Some(write_done_rx),
                writer_thread: Some(writer_thread),
                rx: Some(rx),
                reader_thread: Some(reader_thread),
            };
            assert!(
                !res.is_healthy(),
                "disconnected writer channel must mark child unhealthy"
            );
            let _ = r_stop_tx.send(());
            res.shutdown(false);
        }
    }
}
