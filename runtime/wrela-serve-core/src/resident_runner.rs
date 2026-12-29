#![forbid(unsafe_code)]

//! Tier 1 warm resident execution runners for both `wasm_int` (`bwrap + seccomp-bpf + wasmtime`)
//! and `rv64im` (`bwrap + seccomp-bpf + qemu-riscv64`), explicit full-copy baseline execution,
//! and end-to-end `ResidentMetrics` instrumentation.
//!
//! Strictly `#![forbid(unsafe_code)]` and zero third-party dependencies.
//! Both targets speak the identical framed binary wire protocol (`WSC1`, magic `0x57534331`)
//! over stdin/stdout pipes inside unshared bubblewrap + Linux x86_64 seccomp-bpf sandboxes,
//! keeping private guest memory resident across incremental updates without full-state
//! per-call transmission or serialization.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender, TryRecvError, TrySendError};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use std::{env, fmt};

use wrela_admit::cas::{
    CasStore, HostCapabilities, MemoryMode, SelectionConstraints, VerifiedPayload,
};
use wrela_admit::json::JsonValue;
use wrela_admit::sha256::Digest;

use crate::outbox::DispatchedEffect;
use crate::resident::{
    CANONICAL_MAP_DELTA_BYTES, CompactionCrashPoint, CompactionReport, DeltaValidationError,
    MAP_DELTA_OP_PUT, MAX_RESIDENT_KV_KEYS, ResidentDeltaStore, ResidentRecoveryReport,
    ResumeBinding, decode_canonical_kv_bytes, decode_canonical_map_delta,
    encode_canonical_map_delta, read_process_cpu_time_us,
};
use crate::secret::OpaqueSecretBlob;
use crate::wasm_runner::{
    DEFAULT_WASM_CALL_TIMEOUT, build_wasmtime_seccomp_bpf, default_pinned_adapter_digest,
    zeroize_bytes,
};

/// 4-byte little-endian framed wire magic (`"WSC1"` = `0x57534331`).
pub const RESIDENT_WIRE_MAGIC: u32 = 0x5753_4331;
pub const RESIDENT_WIRE_HDR_BYTES: usize = 16;
pub const RESIDENT_WIRE_MAX_IN_BYTES: usize = 2_097_152;
pub const RESIDENT_WIRE_MAX_OUT_BYTES: usize = 2_097_152;
pub const RESIDENT_WIRE_MAX_DELTA_BYTES: usize = 64;

pub const RESIDENT_OP_REPLACE_KEY: u32 = 1;
pub const RESIDENT_OP_GET_KEY: u32 = 2;
pub const RESIDENT_OP_EXPORT_CHECKPOINT: u32 = 3;
pub const RESIDENT_OP_IMPORT_CHECKPOINT: u32 = 4;
pub const RESIDENT_OP_SET_SECRET_CANARY: u32 = 6;

const RV_RAM_BASE: u64 = 0x4000_0000;
const RV_RAM_SIZE: u64 = 0x0400_0000;
const RV_PUBLIC_IN: u32 = 0x4000_0000;
const RV_PUBLIC_OUT: u32 = 0x4020_0000;
const RV_EFFECT_DELTA: u32 = 0x4040_0000;
const RV_CHECKPOINT_BUF: u32 = 0x4144_0000;
const RV_INIT_SP: u32 = 0x43ff_fff0;
const RV_HARNESS_BASE: u64 = 0x5000_0000;
const RV_CODE_BASE: u64 = 0x8000_0000;
const RV_TRAMP_BASE: u64 = 0x8010_0000;
const RV_MAX_GUEST_BYTES: usize = 0x0010_0000;

const SANDBOX_WASMTIME_PATH: &str = "/tmp/wasmtime";
const SANDBOX_APP_WASM_PATH: &str = "/tmp/app.wasm";
const SANDBOX_ADAPTER_WASM_PATH: &str = "/tmp/adapter.wasm";
const SANDBOX_QEMU_PATH: &str = "/tmp/qemu-riscv64";
const SANDBOX_ELF_PATH: &str = "/tmp/guest.elf";

static RESIDENT_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

// Pure safe Rust Linux x86_64 seccomp-bpf constants (mirrors `tcb/wrela-admit/src/elf.rs`).
const BPF_LD_W_ABS: u16 = 0x20;
const BPF_JMP_JEQ_K: u16 = 0x15;
const BPF_JMP_JSET_K: u16 = 0x45;
const BPF_RET_K: u16 = 0x06;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
const OPENAT_FORBIDDEN_WRITE_FLAGS: u32 = 0x0040_0643;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const OPENAT_NR_X86_64: u32 = 257;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const QEMU_SYSCALL_ALLOWLIST: &[u32] = &[
    0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28, 35, 39, 59, 60, 61, 63, 89,
    99, 102, 104, 107, 108, 131, 158, 186, 202, 218, 228, 230, 231, 234, 262, 267, 273, 302, 318,
    334, 435,
];

fn push_bpf(buf: &mut Vec<u8>, code: u16, jt: u8, jf: u8, k: u32) {
    buf.extend_from_slice(&code.to_le_bytes());
    buf.push(jt);
    buf.push(jf);
    buf.extend_from_slice(&k.to_le_bytes());
}

/// Builds the pure safe Rust Linux x86_64 `seccomp-bpf` allowlist for `qemu-riscv64`.
pub fn build_qemu_seccomp_bpf() -> Result<Vec<u8>, ResidentRunnerError> {
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        Err(ResidentRunnerError::UnsupportedHostArch(
            "isolated QEMU seccomp-bpf sandbox requires Linux x86_64".into(),
        ))
    }
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let allow = QEMU_SYSCALL_ALLOWLIST;
        let mut bpf = Vec::with_capacity((allow.len() + 14) * 8);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 4);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 0);
        // openat(257): allow read-only opens only.
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 6, OPENAT_NR_X86_64);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 36);
        push_bpf(&mut bpf, BPF_JMP_JEQ_K, 0, 3, 0);
        push_bpf(&mut bpf, BPF_LD_W_ABS, 0, 0, 32);
        push_bpf(&mut bpf, BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        for (i, &nr) in allow.iter().enumerate() {
            let jump = u8::try_from(allow.len() - i).map_err(|_| {
                ResidentRunnerError::UnsupportedHostArch(
                    "QEMU seccomp allowlist exceeds BPF jump cap".into(),
                )
            })?;
            push_bpf(&mut bpf, BPF_JMP_JEQ_K, jump, 0, nr);
        }
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
        push_bpf(&mut bpf, BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
        Ok(bpf)
    }
}

/// Supported Tier 1 warm resident execution targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResidentTarget {
    Rv64Im,
    WasmInt,
}

impl ResidentTarget {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rv64Im => "rv64im",
            Self::WasmInt => "wasm_int",
        }
    }
}

/// Explicitly distinguishes the resident incremental path from the full-copy per-call baseline.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResidentExecutionMode {
    /// Warm persistent sandboxed guest + compact incremental `delta.wal`.
    ResidentIncremental,
    /// Fresh sandboxed guest per update transmitting and persisting the entire canonical state.
    FullCopyBaseline,
}

impl ResidentExecutionMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ResidentIncremental => "resident_incremental",
            Self::FullCopyBaseline => "full_copy_baseline",
        }
    }
}

/// Configuration for launching warm sandboxed `rv64im` or `wasm_int` resident runners.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentRunnerConfig {
    pub bwrap_bin: Option<PathBuf>,
    pub wasmtime_bin: Option<PathBuf>,
    pub qemu_bin: Option<PathBuf>,
    pub call_timeout: Duration,
}

impl Default for ResidentRunnerConfig {
    fn default() -> Self {
        Self {
            bwrap_bin: None,
            wasmtime_bin: None,
            qemu_bin: None,
            call_timeout: DEFAULT_WASM_CALL_TIMEOUT,
        }
    }
}

/// Secret-free error surface for warm resident guest execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResidentRunnerError {
    CasVerificationFailed(String),
    MissingEngine(String),
    UnsupportedHostArch(String),
    InvalidGuestBinary(String),
    FrameBoundsExceeded(String),
    MalformedResponse(String),
    GuestErrorStatus { op: u32, status: i32 },
    Timeout { timeout_ms: u64 },
    GuestCrashed(String),
    SandboxIo(String),
}

impl fmt::Display for ResidentRunnerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CasVerificationFailed(m) => {
                write!(f, "resident CAS verification failed: {m}")
            }
            Self::MissingEngine(m) => write!(f, "resident runner engine unavailable: {m}"),
            Self::UnsupportedHostArch(m) => write!(f, "unsupported host architecture: {m}"),
            Self::InvalidGuestBinary(m) => write!(f, "invalid resident guest binary: {m}"),
            Self::FrameBoundsExceeded(m) => write!(f, "resident frame bounds exceeded: {m}"),
            Self::MalformedResponse(m) => write!(f, "malformed resident response frame: {m}"),
            Self::GuestErrorStatus { op, status } => {
                write!(f, "resident guest rejected op {op} with status {status}")
            }
            Self::Timeout { timeout_ms } => {
                write!(f, "resident guest timed out after {timeout_ms} ms")
            }
            Self::GuestCrashed(m) => write!(f, "resident guest trapped or exited: {m}"),
            Self::SandboxIo(m) => write!(f, "resident sandbox I/O failure: {m}"),
        }
    }
}

impl std::error::Error for ResidentRunnerError {}

/// RAII zeroizing byte buffer for transient secret-bearing wire payloads.
#[derive(Clone, Default)]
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

/// Decoded wire response from a warm sandboxed `WSC1` guest.
#[derive(Clone, PartialEq, Eq)]
pub struct ResidentWireReply {
    pub status: i32,
    pub out_bytes: Vec<u8>,
    pub delta_bytes: Vec<u8>,
}

impl fmt::Debug for ResidentWireReply {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResidentWireReply")
            .field("status", &self.status)
            .field("out_len", &self.out_bytes.len())
            .field("delta_len", &self.delta_bytes.len())
            .finish()
    }
}

impl Drop for ResidentWireReply {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.out_bytes);
        zeroize_bytes(&mut self.delta_bytes);
    }
}

/// Per-call boundary byte accounting.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CallByteAccounting {
    pub request_wire_bytes: usize,
    pub response_wire_bytes: usize,
    pub elapsed_us: u64,
}

impl CallByteAccounting {
    pub const fn total_transmitted(&self) -> usize {
        self.request_wire_bytes + self.response_wire_bytes
    }
}

/// Output of one incremental `OP_REPLACE_KEY` execution on a warm resident guest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentStepResult {
    pub guest_seq: u64,
    pub touched_slots: u64,
    pub delta_bytes: Vec<u8>,
    pub accounting: CallByteAccounting,
}

// ---------------------------------------------------------------------------
// Minimal Pure Safe Rust RV64IM Assembler & Static ELF64 Trampoline Builder
// ---------------------------------------------------------------------------

enum AsmItem {
    Word(u32),
    Branch {
        f3: u32,
        rs1: u32,
        rs2: u32,
        target: &'static str,
    },
    Jal {
        rd: u32,
        target: &'static str,
    },
}

struct Rv64TrampAsm {
    items: Vec<AsmItem>,
    labels: Vec<(&'static str, usize)>,
}

impl Rv64TrampAsm {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            labels: Vec::new(),
        }
    }

    fn label(&mut self, name: &'static str) {
        debug_assert!(!self.labels.iter().any(|(n, _)| *n == name));
        self.labels.push((name, self.items.len() * 4));
    }

    fn emit(&mut self, w: u32) {
        self.items.push(AsmItem::Word(w));
    }

    fn enc_r(f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32, op: u32) -> u32 {
        ((f7 & 0x7f) << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((f3 & 7) << 12)
            | ((rd & 0x1f) << 7)
            | (op & 0x7f)
    }

    fn enc_i(imm: i32, rs1: u32, f3: u32, rd: u32, op: u32) -> u32 {
        (((imm as u32) & 0x0fff) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((f3 & 7) << 12)
            | ((rd & 0x1f) << 7)
            | (op & 0x7f)
    }

    fn enc_s(imm: i32, rs2: u32, rs1: u32, f3: u32) -> u32 {
        let u = (imm as u32) & 0x0fff;
        (((u >> 5) & 0x7f) << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((f3 & 7) << 12)
            | ((u & 0x1f) << 7)
            | 0x23
    }

    fn enc_b(imm: i32, rs2: u32, rs1: u32, f3: u32) -> u32 {
        debug_assert!(imm % 2 == 0 && (-4096..=4094).contains(&imm));
        let u = (imm as u32) & 0x1fff;
        (((u >> 12) & 1) << 31)
            | (((u >> 5) & 0x3f) << 25)
            | ((rs2 & 0x1f) << 20)
            | ((rs1 & 0x1f) << 15)
            | ((f3 & 7) << 12)
            | (((u >> 1) & 0x0f) << 8)
            | (((u >> 11) & 1) << 7)
            | 0x63
    }

    fn enc_u(imm20: u32, rd: u32, op: u32) -> u32 {
        ((imm20 & 0x000f_ffff) << 12) | ((rd & 0x1f) << 7) | (op & 0x7f)
    }

    fn enc_j(imm: i32, rd: u32) -> u32 {
        debug_assert!(imm % 2 == 0 && (-(1 << 20)..(1 << 20)).contains(&imm));
        let u = (imm as u32) & 0x001f_ffff;
        (((u >> 20) & 1) << 31)
            | (((u >> 1) & 0x3ff) << 21)
            | (((u >> 11) & 1) << 20)
            | (((u >> 12) & 0xff) << 12)
            | ((rd & 0x1f) << 7)
            | 0x6f
    }

    fn add(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.emit(Self::enc_r(0x00, rs2, rs1, 0, rd, 0x33));
    }
    fn sub(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.emit(Self::enc_r(0x20, rs2, rs1, 0, rd, 0x33));
    }
    fn and(&mut self, rd: u32, rs1: u32, rs2: u32) {
        self.emit(Self::enc_r(0x00, rs2, rs1, 7, rd, 0x33));
    }
    fn addi(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.emit(Self::enc_i(imm, rs1, 0, rd, 0x13));
    }
    fn slli(&mut self, rd: u32, rs1: u32, sh: u32) {
        self.emit(Self::enc_i((sh & 0x3f) as i32, rs1, 1, rd, 0x13));
    }
    fn srli(&mut self, rd: u32, rs1: u32, sh: u32) {
        self.emit(Self::enc_i((sh & 0x3f) as i32, rs1, 5, rd, 0x13));
    }
    fn lui(&mut self, rd: u32, imm20: u32) {
        self.emit(Self::enc_u(imm20, rd, 0x37));
    }
    fn lwu(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.emit(Self::enc_i(imm, rs1, 6, rd, 0x03));
    }
    fn ld(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.emit(Self::enc_i(imm, rs1, 3, rd, 0x03));
    }
    fn sw(&mut self, rs1: u32, rs2: u32, imm: i32) {
        self.emit(Self::enc_s(imm, rs2, rs1, 2));
    }
    fn sd(&mut self, rs1: u32, rs2: u32, imm: i32) {
        self.emit(Self::enc_s(imm, rs2, rs1, 3));
    }
    fn branch(&mut self, f3: u32, rs1: u32, rs2: u32, target: &'static str) {
        self.items.push(AsmItem::Branch {
            f3,
            rs1,
            rs2,
            target,
        });
    }
    fn beq(&mut self, rs1: u32, rs2: u32, target: &'static str) {
        self.branch(0, rs1, rs2, target);
    }
    fn bne(&mut self, rs1: u32, rs2: u32, target: &'static str) {
        self.branch(1, rs1, rs2, target);
    }
    fn blt(&mut self, rs1: u32, rs2: u32, target: &'static str) {
        self.branch(4, rs1, rs2, target);
    }
    fn bge(&mut self, rs1: u32, rs2: u32, target: &'static str) {
        self.branch(5, rs1, rs2, target);
    }
    fn bltu(&mut self, rs1: u32, rs2: u32, target: &'static str) {
        self.branch(6, rs1, rs2, target);
    }
    fn bgeu(&mut self, rs1: u32, rs2: u32, target: &'static str) {
        self.branch(7, rs1, rs2, target);
    }
    fn jal(&mut self, rd: u32, target: &'static str) {
        self.items.push(AsmItem::Jal { rd, target });
    }
    fn j(&mut self, target: &'static str) {
        self.jal(0, target);
    }
    fn jalr(&mut self, rd: u32, rs1: u32, imm: i32) {
        self.emit(Self::enc_i(imm, rs1, 0, rd, 0x67));
    }
    fn ret(&mut self) {
        self.jalr(0, 1, 0);
    }
    fn ecall(&mut self) {
        self.emit(0x0000_0073);
    }

    fn li_u32(&mut self, rd: u32, val: u32) {
        if val < 0x800 {
            self.addi(rd, 0, val as i32);
            return;
        }
        let val64 = u64::from(val);
        let hi = ((val64 + 0x800) >> 12) as u32;
        let lo = (val64 as i64) - ((hi as i64) << 12);
        self.lui(rd, hi & 0x000f_ffff);
        if lo != 0 {
            self.addi(rd, rd, lo as i32);
        }
        if val >= 0x8000_0000 {
            self.slli(rd, rd, 32);
            self.srli(rd, rd, 32);
        }
    }

    fn lookup_label(&self, target: &str) -> usize {
        self.labels
            .iter()
            .find(|(name, _)| *name == target)
            .map(|(_, off)| *off)
            .expect("trampoline label must exist")
    }

    fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.items.len() * 4);
        for (idx, item) in self.items.iter().enumerate() {
            let pc = (idx * 4) as i32;
            let w = match *item {
                AsmItem::Word(w) => w,
                AsmItem::Branch {
                    f3,
                    rs1,
                    rs2,
                    target,
                } => {
                    let off = (self.lookup_label(target) as i32) - pc;
                    Self::enc_b(off, rs2, rs1, f3)
                }
                AsmItem::Jal { rd, target } => {
                    let off = (self.lookup_label(target) as i32) - pc;
                    Self::enc_j(off, rd)
                }
            };
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }
}

fn make_static_elf64(entry: u64, segments: &[(u64, u32, &[u8], usize)]) -> Vec<u8> {
    const EHDR_SIZE: u16 = 64;
    const PHDR_SIZE: u16 = 56;
    let phnum = segments.len() as u16;
    let mut file_off: usize = 0x1000;
    let mut phdrs = Vec::with_capacity(segments.len() * (PHDR_SIZE as usize));
    let mut body = Vec::new();

    for &(vaddr, flags, data, memsz) in segments {
        debug_assert!(data.len() <= memsz);
        // QEMU forbids non-writable BSS (`p_filesz < p_memsz` on non-PF_W segments).
        let owned_padded;
        let seg_bytes: &[u8] = if (flags & 2) == 0 && data.len() < memsz {
            let mut v = Vec::with_capacity(memsz);
            v.extend_from_slice(data);
            v.resize(memsz, 0);
            owned_padded = v;
            &owned_padded
        } else {
            data
        };
        let filesz = seg_bytes.len();
        let seg_off = if filesz > 0 {
            let aligned_off = (file_off + 0xfff) & !0xfff;
            let pad = aligned_off - file_off;
            body.resize(body.len() + pad, 0);
            file_off = aligned_off;
            let start = file_off;
            body.extend_from_slice(seg_bytes);
            file_off += filesz;
            start as u64
        } else {
            0u64
        };
        phdrs.extend_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        phdrs.extend_from_slice(&flags.to_le_bytes());
        phdrs.extend_from_slice(&seg_off.to_le_bytes());
        phdrs.extend_from_slice(&vaddr.to_le_bytes());
        phdrs.extend_from_slice(&vaddr.to_le_bytes());
        phdrs.extend_from_slice(&(filesz as u64).to_le_bytes());
        phdrs.extend_from_slice(&(memsz as u64).to_le_bytes());
        phdrs.extend_from_slice(&0x1000u64.to_le_bytes());
    }

    let mut elf = Vec::with_capacity(0x1000 + body.len());
    elf.extend_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    elf.extend_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf.extend_from_slice(&243u16.to_le_bytes()); // EM_RISCV
    elf.extend_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf.extend_from_slice(&entry.to_le_bytes());
    elf.extend_from_slice(&(EHDR_SIZE as u64).to_le_bytes());
    elf.extend_from_slice(&0u64.to_le_bytes());
    elf.extend_from_slice(&0u32.to_le_bytes());
    elf.extend_from_slice(&EHDR_SIZE.to_le_bytes());
    elf.extend_from_slice(&PHDR_SIZE.to_le_bytes());
    elf.extend_from_slice(&phnum.to_le_bytes());
    elf.extend_from_slice(&0u16.to_le_bytes());
    elf.extend_from_slice(&0u16.to_le_bytes());
    elf.extend_from_slice(&0u16.to_le_bytes());
    elf.extend_from_slice(&phdrs);
    debug_assert!(elf.len() <= 0x1000);
    elf.resize(0x1000, 0);
    elf.extend_from_slice(&body);
    elf
}

/// Validates pure syscall-free RV64IM guest bytes and wraps them in a persistent warm
/// WSC1-framed static ELF64 executable matching the `scale_frame_adapter` bounds contract.
pub fn build_warm_wsc1_rv64_elf(guest_bytes: &[u8]) -> Result<Vec<u8>, ResidentRunnerError> {
    if guest_bytes.is_empty()
        || !guest_bytes.len().is_multiple_of(4)
        || guest_bytes.len() > RV_MAX_GUEST_BYTES
    {
        return Err(ResidentRunnerError::InvalidGuestBinary(format!(
            "RV64 guest binary length {} invalid (must be 4-byte aligned, 4..={RV_MAX_GUEST_BYTES})",
            guest_bytes.len()
        )));
    }
    let (chunks, _) = guest_bytes.as_chunks::<4>();
    for (idx, &w_bytes) in chunks.iter().enumerate() {
        let w = u32::from_le_bytes(w_bytes);
        if (w & 0x3) != 0x3 {
            return Err(ResidentRunnerError::InvalidGuestBinary(format!(
                "compressed RVC instruction rejected at word {idx}"
            )));
        }
        if (w & 0x7f) == 0x73 {
            return Err(ResidentRunnerError::InvalidGuestBinary(format!(
                "forbidden ECALL/SYSTEM instruction rejected at word {idx}"
            )));
        }
    }

    let mut t = Rv64TrampAsm::new();
    // Entry at RV_TRAMP_BASE
    t.li_u32(2, RV_INIT_SP);
    t.li_u32(18, RV_HARNESS_BASE as u32);
    t.li_u32(23, RV_CODE_BASE as u32);

    t.label("frame_loop");
    t.addi(10, 18, 0);
    t.addi(11, 0, 16);
    t.jal(1, "read_exact");
    t.beq(10, 0, "clean_exit");
    t.blt(10, 0, "err_exit2");

    // Verify WSC1 magic
    t.lwu(5, 18, 0);
    t.li_u32(6, RESIDENT_WIRE_MAGIC);
    t.bne(5, 6, "err_exit3");

    t.lwu(19, 18, 4); // op
    t.lwu(20, 18, 8); // in_len
    t.li_u32(6, RESIDENT_WIRE_MAX_IN_BYTES as u32);
    t.bltu(6, 20, "err_exit4");

    // Destination buffer: op == 4 -> RV_CHECKPOINT_BUF, else -> RV_PUBLIC_IN
    t.addi(5, 0, RESIDENT_OP_IMPORT_CHECKPOINT as i32);
    t.beq(19, 5, "dst_cp");
    t.li_u32(10, RV_PUBLIC_IN);
    t.j("do_read_body");
    t.label("dst_cp");
    t.li_u32(10, RV_CHECKPOINT_BUF);

    t.label("do_read_body");
    t.beq(20, 0, "call_guest");
    t.addi(11, 20, 0);
    t.jal(1, "read_exact");
    t.addi(5, 0, 1);
    t.bne(10, 5, "err_exit5");

    // Call pure RV64IM guest at RV_CODE_BASE with a0=op, a1=in_len
    t.label("call_guest");
    t.addi(2, 2, -64);
    t.sd(2, 18, 0);
    t.sd(2, 19, 8);
    t.sd(2, 20, 16);
    t.sd(2, 23, 24);
    t.addi(10, 19, 0);
    t.addi(11, 20, 0);
    t.jalr(1, 23, 0);
    t.ld(18, 2, 0);
    t.ld(19, 2, 8);
    t.ld(20, 2, 16);
    t.ld(23, 2, 24);
    t.addi(2, 2, 64);

    // Handle negative guest status
    t.bge(10, 0, "guest_ok");
    t.li_u32(6, RESIDENT_WIRE_MAGIC);
    t.sw(18, 6, 0x20);
    t.sw(18, 10, 0x24);
    t.sw(18, 0, 0x28);
    t.sw(18, 0, 0x2c);
    t.addi(10, 18, 0x20);
    t.addi(11, 0, 16);
    t.jal(1, "write_exact");
    t.addi(5, 0, 1);
    t.bne(10, 5, "err_exit6");
    t.j("frame_loop");

    t.label("guest_ok");
    // Reject any non-zero upper 32 bits in a0 (blocks RV_SECRET_BASE OOB dump)
    t.srli(6, 10, 32);
    t.bne(6, 0, "err_exit7");
    t.li_u32(6, 0x00ff_ffff);
    t.and(21, 10, 6); // out_len
    t.srli(22, 10, 24); // delta_len
    t.li_u32(6, RESIDENT_WIRE_MAX_OUT_BYTES as u32);
    t.bltu(6, 21, "err_exit7");
    t.addi(6, 0, RESIDENT_WIRE_MAX_DELTA_BYTES as i32);
    t.bltu(6, 22, "err_exit7");

    // Write 16-byte response header
    t.li_u32(6, RESIDENT_WIRE_MAGIC);
    t.sw(18, 6, 0x20);
    t.sw(18, 0, 0x24);
    t.sw(18, 21, 0x28);
    t.sw(18, 22, 0x2c);
    t.addi(10, 18, 0x20);
    t.addi(11, 0, 16);
    t.jal(1, "write_exact");
    t.addi(5, 0, 1);
    t.bne(10, 5, "err_exit8");

    // Write out_len bytes
    t.beq(21, 0, "write_delta");
    t.addi(5, 0, RESIDENT_OP_EXPORT_CHECKPOINT as i32);
    t.beq(19, 5, "src_cp");
    t.li_u32(10, RV_PUBLIC_OUT);
    t.j("do_write_out");
    t.label("src_cp");
    t.li_u32(10, RV_CHECKPOINT_BUF);
    t.label("do_write_out");
    t.addi(11, 21, 0);
    t.jal(1, "write_exact");
    t.addi(5, 0, 1);
    t.bne(10, 5, "err_exit9");

    // Write delta_len bytes from RV_EFFECT_DELTA
    t.label("write_delta");
    t.beq(22, 0, "frame_loop");
    t.li_u32(10, RV_EFFECT_DELTA);
    t.addi(11, 22, 0);
    t.jal(1, "write_exact");
    t.addi(5, 0, 1);
    t.bne(10, 5, "err_exit10");
    t.j("frame_loop");

    // read_exact(a0=dst, a1=len) -> a0 (1=ok, 0=clean EOF, -1=err)
    t.label("read_exact");
    t.addi(24, 10, 0);
    t.addi(25, 11, 0);
    t.addi(26, 0, 0);
    t.beq(25, 0, "re_ok");
    t.label("re_loop");
    t.bgeu(26, 25, "re_ok");
    t.addi(10, 0, 0); // fd = stdin
    t.add(11, 24, 26);
    t.sub(12, 25, 26);
    t.addi(17, 0, 63); // SYS_read
    t.ecall();
    t.blt(10, 0, "re_err");
    t.bne(10, 0, "re_adv");
    t.beq(26, 0, "re_eof");
    t.j("re_err");
    t.label("re_adv");
    t.add(26, 26, 10);
    t.j("re_loop");
    t.label("re_ok");
    t.addi(10, 0, 1);
    t.ret();
    t.label("re_eof");
    t.addi(10, 0, 0);
    t.ret();
    t.label("re_err");
    t.addi(10, 0, -1);
    t.ret();

    // write_exact(a0=src, a1=len) -> a0 (1=ok, -1=err)
    t.label("write_exact");
    t.addi(24, 10, 0);
    t.addi(25, 11, 0);
    t.addi(26, 0, 0);
    t.beq(25, 0, "we_ok");
    t.label("we_loop");
    t.bgeu(26, 25, "we_ok");
    t.addi(10, 0, 1); // fd = stdout
    t.add(11, 24, 26);
    t.sub(12, 25, 26);
    t.addi(17, 0, 64); // SYS_write
    t.ecall();
    t.bge(0, 10, "we_err");
    t.add(26, 26, 10);
    t.j("we_loop");
    t.label("we_ok");
    t.addi(10, 0, 1);
    t.ret();
    t.label("we_err");
    t.addi(10, 0, -1);
    t.ret();

    // Exits
    t.label("clean_exit");
    t.addi(10, 0, 0);
    t.addi(17, 0, 94); // SYS_exit_group
    t.ecall();
    for (lbl, code) in [
        ("err_exit2", 2),
        ("err_exit3", 3),
        ("err_exit4", 4),
        ("err_exit5", 5),
        ("err_exit6", 6),
        ("err_exit7", 7),
        ("err_exit8", 8),
        ("err_exit9", 9),
        ("err_exit10", 10),
    ] {
        t.label(lbl);
        t.addi(10, 0, code);
        t.addi(17, 0, 94);
        t.ecall();
    }

    let tramp_bytes = t.to_bytes();
    let code_memsz = guest_bytes.len().max(0x2000);
    let tramp_memsz = tramp_bytes.len().max(0x1000);
    Ok(make_static_elf64(
        RV_TRAMP_BASE,
        &[
            (RV_RAM_BASE, 6, &[], RV_RAM_SIZE as usize),
            (RV_HARNESS_BASE, 6, &[], 0x1000),
            (RV_CODE_BASE, 5, guest_bytes, code_memsz),
            (RV_TRAMP_BASE, 5, &tramp_bytes, tramp_memsz),
        ],
    ))
}

// ---------------------------------------------------------------------------
// Wire Codec & Hardened Sandbox Child Process
// ---------------------------------------------------------------------------

fn encode_wsc1_request(op: u32, payload: &[u8]) -> Result<ZeroizingBytes, ResidentRunnerError> {
    if payload.len() > RESIDENT_WIRE_MAX_IN_BYTES {
        return Err(ResidentRunnerError::FrameBoundsExceeded(format!(
            "request payload {} bytes exceeds limit ({RESIDENT_WIRE_MAX_IN_BYTES})",
            payload.len()
        )));
    }
    let mut frame = ZeroizingBytes::with_capacity(RESIDENT_WIRE_HDR_BYTES + payload.len());
    frame.extend_from_slice(&RESIDENT_WIRE_MAGIC.to_le_bytes());
    frame.extend_from_slice(&op.to_le_bytes());
    frame.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    frame.extend_from_slice(&0u32.to_le_bytes());
    frame.extend_from_slice(payload);
    Ok(frame)
}

fn read_exact_checked<R: Read>(
    reader: &mut R,
    buf: &mut [u8],
    section: &'static str,
) -> Result<(), ResidentRunnerError> {
    let mut off = 0usize;
    while off < buf.len() {
        match reader.read(&mut buf[off..]) {
            Ok(0) => {
                if off == 0 && section == "response header" {
                    return Err(ResidentRunnerError::GuestCrashed(
                        "unexpected EOF reading WSC1 response header".into(),
                    ));
                }
                return Err(ResidentRunnerError::MalformedResponse(format!(
                    "truncated {section} (expected {} bytes, got {off})",
                    buf.len()
                )));
            }
            Ok(n) => off += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(ResidentRunnerError::SandboxIo(format!(
                    "failed reading {section}: {e}"
                )));
            }
        }
    }
    Ok(())
}

fn read_wsc1_response<R: Read>(reader: &mut R) -> Result<ResidentWireReply, ResidentRunnerError> {
    let mut hdr = [0u8; RESIDENT_WIRE_HDR_BYTES];
    read_exact_checked(reader, &mut hdr, "response header")?;
    let magic = u32::from_le_bytes(hdr[0..4].try_into().unwrap());
    if magic != RESIDENT_WIRE_MAGIC {
        return Err(ResidentRunnerError::MalformedResponse(format!(
            "invalid WSC1 magic 0x{magic:08x}"
        )));
    }
    let status = i32::from_le_bytes(hdr[4..8].try_into().unwrap());
    let out_len = u32::from_le_bytes(hdr[8..12].try_into().unwrap()) as usize;
    let delta_len = u32::from_le_bytes(hdr[12..16].try_into().unwrap()) as usize;
    if out_len > RESIDENT_WIRE_MAX_OUT_BYTES {
        return Err(ResidentRunnerError::FrameBoundsExceeded(format!(
            "response out_len {out_len} exceeds limit ({RESIDENT_WIRE_MAX_OUT_BYTES})"
        )));
    }
    if delta_len > RESIDENT_WIRE_MAX_DELTA_BYTES {
        return Err(ResidentRunnerError::FrameBoundsExceeded(format!(
            "response delta_len {delta_len} exceeds limit ({RESIDENT_WIRE_MAX_DELTA_BYTES})"
        )));
    }
    if status < 0 && (out_len != 0 || delta_len != 0) {
        return Err(ResidentRunnerError::MalformedResponse(format!(
            "error status {status} carried non-empty body (out={out_len}, delta={delta_len})"
        )));
    }
    let mut out_bytes = ZeroizingBytes::zeroed(out_len);
    if out_len > 0 {
        read_exact_checked(reader, out_bytes.as_mut_slice(), "response output body")?;
    }
    let mut delta_bytes = ZeroizingBytes::zeroed(delta_len);
    if delta_len > 0 {
        read_exact_checked(reader, delta_bytes.as_mut_slice(), "response delta body")?;
    }
    Ok(ResidentWireReply {
        status,
        out_bytes: out_bytes.take_vec(),
        delta_bytes: delta_bytes.take_vec(),
    })
}

fn find_exe_on_path(bin: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?)
        .map(|d| d.join(bin))
        .find(|p| p.is_file())
}

fn resolve_engine(
    override_path: Option<&Path>,
    bin_name: &str,
) -> Result<PathBuf, ResidentRunnerError> {
    if let Some(p) = override_path {
        if !p.is_file() {
            return Err(ResidentRunnerError::MissingEngine(format!(
                "configured '{bin_name}' binary not found at {}",
                p.display()
            )));
        }
        return Ok(fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf()));
    }
    let found = find_exe_on_path(bin_name).ok_or_else(|| {
        ResidentRunnerError::MissingEngine(format!(
            "required '{bin_name}' binary not found on PATH"
        ))
    })?;
    Ok(fs::canonicalize(&found).unwrap_or(found))
}

fn alloc_private_temp_file(
    prefix: &str,
    suffix: &str,
    read: bool,
    executable: bool,
) -> Result<(PathBuf, File), ResidentRunnerError> {
    let dir = env::temp_dir();
    for _ in 0..64 {
        let p = dir.join(format!(
            "wrela_{prefix}_{}_{}.{suffix}",
            std::process::id(),
            RESIDENT_TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut opts = OpenOptions::new();
        opts.create_new(true).read(read).write(true);
        #[cfg(unix)]
        opts.mode(if executable { 0o700 } else { 0o600 });
        match opts.open(&p) {
            Ok(f) => return Ok((p, f)),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(ResidentRunnerError::SandboxIo(format!(
                    "failed allocating temp {prefix} file: {e}"
                )));
            }
        }
    }
    Err(ResidentRunnerError::SandboxIo(format!(
        "exhausted temp file attempts for {prefix}"
    )))
}

struct TempArtifactFile {
    path: PathBuf,
}

impl TempArtifactFile {
    fn create(
        prefix: &str,
        suffix: &str,
        bytes: &[u8],
        executable: bool,
    ) -> Result<Self, ResidentRunnerError> {
        let (path, mut file) = alloc_private_temp_file(prefix, suffix, false, executable)?;
        if let Err(e) = file.write_all(bytes).and_then(|()| file.flush()) {
            drop(file);
            let _ = fs::remove_file(&path);
            return Err(ResidentRunnerError::SandboxIo(format!(
                "failed writing {prefix} artifact: {e}"
            )));
        }
        drop(file);
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempArtifactFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

struct FramedSandboxChild {
    child: Child,
    write_tx: Option<SyncSender<ZeroizingBytes>>,
    write_done_rx: Option<Receiver<Result<(), String>>>,
    writer_thread: Option<JoinHandle<()>>,
    rx: Option<Receiver<Result<ResidentWireReply, ResidentRunnerError>>>,
    reader_thread: Option<JoinHandle<()>>,
}

impl FramedSandboxChild {
    fn is_exited(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(Some(_)) | Err(_))
    }

    fn is_healthy(&mut self) -> bool {
        if self.is_exited() {
            return false;
        }
        let reader_ok = match self.rx.as_ref() {
            Some(rx) => matches!(rx.try_recv(), Err(TryRecvError::Empty)),
            None => false,
        };
        if !reader_ok {
            return false;
        }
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
        if let Some(h) = self.writer_thread.take() {
            let _ = h.join();
        }
        if let Some(h) = self.reader_thread.take() {
            let _ = h.join();
        }
    }
}

enum ResidentBackendFiles {
    Wasm {
        wasmtime_bin: PathBuf,
        app_file: TempArtifactFile,
        adapter_file: TempArtifactFile,
    },
    Rv64 {
        qemu_bin: PathBuf,
        elf_file: TempArtifactFile,
    },
}

/// Persistent warm sandboxed resident execution runner supporting both `rv64im` and `wasm_int`.
pub struct WarmResidentRunner {
    target: ResidentTarget,
    bwrap_bin: PathBuf,
    seccomp_bpf: Vec<u8>,
    backend: ResidentBackendFiles,
    call_timeout: Duration,
    child: Option<FramedSandboxChild>,
    spawn_count: u64,
}

impl WarmResidentRunner {
    /// Fail-closed production constructor loading a 6-kernel `.cas/`-verified resident guest
    /// (verifying SHA-256, `InstallRecord` chain, `sandboxed == true`, 6-kernel quorum,
    /// `core_kernel_id`, `target_cone_id`, `behavior_id`, `target_id`, `receipt_id`, and for
    /// `wasm_int` also `cas.verify_adapter_head(...)`) before spawning the isolated sandbox.
    pub fn load_verified_from_cas(
        cas: &CasStore,
        binding: &ResumeBinding,
        expected_adapter_sha256: Option<Digest>,
        repo_root: Option<&Path>,
        config: ResidentRunnerConfig,
    ) -> Result<Self, ResidentRunnerError> {
        let constraints = SelectionConstraints {
            target_id: Some(binding.target_id),
            memory_mode: Some(MemoryMode::Private.as_str().into()),
            pinned_receipt_id: Some(binding.receipt_id),
            ..SelectionConstraints::default()
        };
        let host_caps = HostCapabilities::rv64_and_wasm_default();
        let verified = cas
            .select_and_load_verified_executable(
                binding.behavior_id,
                &constraints,
                Some(&host_caps),
                binding.core_kernel_id,
                repo_root,
            )
            .map_err(|e| ResidentRunnerError::CasVerificationFailed(e.to_string()))?;

        // Defense-in-depth binding & admission assertions matching Tier 1 contract.
        if !verified.receipt.body.sandboxed {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified receipt {} is not marked sandboxed",
                verified.receipt.receipt_id
            )));
        }
        if verified.receipt.body.kernels_ok < 6 {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified receipt {} lacks 6-kernel quorum (got {})",
                verified.receipt.receipt_id, verified.receipt.body.kernels_ok
            )));
        }
        if verified.receipt.body.behavior_id != Some(binding.behavior_id) {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified receipt behavior_id ({:?}) != binding behavior_id ({})",
                verified.receipt.body.behavior_id, binding.behavior_id
            )));
        }
        if verified.receipt.receipt_id != binding.receipt_id {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified receipt_id ({}) != binding receipt_id ({})",
                verified.receipt.receipt_id, binding.receipt_id
            )));
        }
        if verified.receipt.body.target_id != Some(binding.target_id)
            || verified.target.target_id() != binding.target_id
        {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified target_id ({:?}) != binding target_id ({})",
                verified.receipt.body.target_id, binding.target_id
            )));
        }
        if verified.receipt.body.core_kernel_id != binding.core_kernel_id {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified core_kernel_id ({}) != binding core_kernel_id ({})",
                verified.receipt.body.core_kernel_id, binding.core_kernel_id
            )));
        }
        if verified.receipt.body.memory_mode != MemoryMode::Private
            || !verified.execution_plan.is_supported_serial()
        {
            return Err(ResidentRunnerError::CasVerificationFailed(format!(
                "verified receipt {} uses unsupported runtime contract (memory_mode='{}', plan_kind='{}')",
                verified.receipt.receipt_id,
                verified.receipt.body.memory_mode,
                verified.execution_plan.kind
            )));
        }

        match &verified.payload {
            VerifiedPayload::Wasm { raw_bytes } => {
                let adapter_sha =
                    expected_adapter_sha256.unwrap_or_else(default_pinned_adapter_digest);
                let verified_adapter = cas
                    .verify_adapter_head(adapter_sha, binding.core_kernel_id, repo_root)
                    .map_err(|e| ResidentRunnerError::CasVerificationFailed(e.to_string()))?;
                if !verified_adapter.receipt.body.sandboxed
                    || verified_adapter.receipt.body.kernels_ok < 6
                    || verified_adapter.receipt.body.core_kernel_id != binding.core_kernel_id
                    || verified_adapter.receipt.body.artifact_sha256 != adapter_sha
                {
                    return Err(ResidentRunnerError::CasVerificationFailed(
                        "verified Wasm frame adapter failed Tier 1 binding checks".into(),
                    ));
                }
                Self::spawn_wasm_internal(raw_bytes, &verified_adapter.artifact_bytes, config)
            }
            VerifiedPayload::Rv64 { .. } => {
                Self::spawn_rv64_internal(&verified.artifact_bytes, config)
            }
        }
    }

    /// Unverified raw-byte test/harness helper spawning a warm sandboxed `wasm_int` resident
    /// runner (`bwrap + seccomp-bpf + wasmtime --preload`). Production callers MUST use
    /// `WarmResidentRunner::load_verified_from_cas`.
    #[doc(hidden)]
    pub fn spawn_wasm_unverified_harness(
        app_wasm_bytes: &[u8],
        adapter_wasm_bytes: &[u8],
        config: ResidentRunnerConfig,
    ) -> Result<Self, ResidentRunnerError> {
        Self::spawn_wasm_internal(app_wasm_bytes, adapter_wasm_bytes, config)
    }

    fn spawn_wasm_internal(
        app_wasm_bytes: &[u8],
        adapter_wasm_bytes: &[u8],
        config: ResidentRunnerConfig,
    ) -> Result<Self, ResidentRunnerError> {
        const WASM_HEADER: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
        if app_wasm_bytes.len() < WASM_HEADER.len() || app_wasm_bytes[..8] != WASM_HEADER {
            return Err(ResidentRunnerError::InvalidGuestBinary(
                "invalid Wasm application header".into(),
            ));
        }
        if adapter_wasm_bytes.len() < WASM_HEADER.len() || adapter_wasm_bytes[..8] != WASM_HEADER {
            return Err(ResidentRunnerError::InvalidGuestBinary(
                "invalid Wasm adapter header".into(),
            ));
        }
        let bwrap_bin = resolve_engine(config.bwrap_bin.as_deref(), "bwrap")?;
        let wasmtime_bin = resolve_engine(config.wasmtime_bin.as_deref(), "wasmtime")?;
        let seccomp_bpf = build_wasmtime_seccomp_bpf()
            .map_err(|e| ResidentRunnerError::UnsupportedHostArch(e.to_string()))?;
        let app_file = TempArtifactFile::create("res_app", "wasm", app_wasm_bytes, false)?;
        let adapter_file = TempArtifactFile::create("res_adp", "wasm", adapter_wasm_bytes, false)?;

        let mut runner = Self {
            target: ResidentTarget::WasmInt,
            bwrap_bin,
            seccomp_bpf,
            backend: ResidentBackendFiles::Wasm {
                wasmtime_bin,
                app_file,
                adapter_file,
            },
            call_timeout: config.call_timeout,
            child: None,
            spawn_count: 0,
        };
        runner.spawn_child()?;
        Ok(runner)
    }

    /// Unverified raw-byte test/harness helper spawning a warm sandboxed `rv64im` resident
    /// runner (`bwrap + seccomp-bpf + qemu-riscv64`). Production callers MUST use
    /// `WarmResidentRunner::load_verified_from_cas`.
    #[doc(hidden)]
    pub fn spawn_rv64_unverified_harness(
        guest_rv64_bytes: &[u8],
        config: ResidentRunnerConfig,
    ) -> Result<Self, ResidentRunnerError> {
        Self::spawn_rv64_internal(guest_rv64_bytes, config)
    }

    fn spawn_rv64_internal(
        guest_rv64_bytes: &[u8],
        config: ResidentRunnerConfig,
    ) -> Result<Self, ResidentRunnerError> {
        let elf_bytes = build_warm_wsc1_rv64_elf(guest_rv64_bytes)?;
        let bwrap_bin = resolve_engine(config.bwrap_bin.as_deref(), "bwrap")?;
        let qemu_bin = resolve_engine(config.qemu_bin.as_deref(), "qemu-riscv64")?;
        let seccomp_bpf = build_qemu_seccomp_bpf()?;
        let elf_file = TempArtifactFile::create("res_rv64", "elf", &elf_bytes, true)?;

        let mut runner = Self {
            target: ResidentTarget::Rv64Im,
            bwrap_bin,
            seccomp_bpf,
            backend: ResidentBackendFiles::Rv64 { qemu_bin, elf_file },
            call_timeout: config.call_timeout,
            child: None,
            spawn_count: 0,
        };
        runner.spawn_child()?;
        Ok(runner)
    }

    pub fn target(&self) -> ResidentTarget {
        self.target
    }

    pub fn spawn_count(&self) -> u64 {
        self.spawn_count
    }

    /// Kills and reaps the active warm guest process without respawning.
    pub fn kill_and_reap(&mut self) {
        if let Some(child) = self.child.take() {
            child.shutdown(false);
        }
    }

    /// Kills any existing warm guest process and launches a fresh isolated guest process.
    pub fn restart_fresh(&mut self) -> Result<(), ResidentRunnerError> {
        self.spawn_child()
    }

    fn build_bwrap_args(&self) -> Vec<OsString> {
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
            "--setenv".into(),
            "PATH".into(),
            "/usr/bin:/bin".into(),
            "--unshare-all".into(),
            "--cap-drop".into(),
            "ALL".into(),
            "--hostname".into(),
            "wrela-resident-sandbox".into(),
            "--new-session".into(),
            "--die-with-parent".into(),
            "--seccomp".into(),
            "3".into(),
        ]);

        match &self.backend {
            ResidentBackendFiles::Wasm {
                wasmtime_bin,
                app_file,
                adapter_file,
            } => {
                bargs.extend([
                    "--ro-bind".into(),
                    wasmtime_bin.as_os_str().to_os_string(),
                    SANDBOX_WASMTIME_PATH.into(),
                    "--ro-bind".into(),
                    app_file.path().as_os_str().to_os_string(),
                    SANDBOX_APP_WASM_PATH.into(),
                    "--ro-bind".into(),
                    adapter_file.path().as_os_str().to_os_string(),
                    SANDBOX_ADAPTER_WASM_PATH.into(),
                    "--".into(),
                    SANDBOX_WASMTIME_PATH.into(),
                    "run".into(),
                    "-C".into(),
                    "cache=n".into(),
                    "-C".into(),
                    "parallel-compilation=n".into(),
                    "-W".into(),
                    "simd=n".into(),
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
            }
            ResidentBackendFiles::Rv64 { qemu_bin, elf_file } => {
                bargs.extend([
                    "--ro-bind".into(),
                    qemu_bin.as_os_str().to_os_string(),
                    SANDBOX_QEMU_PATH.into(),
                    "--ro-bind".into(),
                    elf_file.path().as_os_str().to_os_string(),
                    SANDBOX_ELF_PATH.into(),
                    "--".into(),
                    SANDBOX_QEMU_PATH.into(),
                    "-cpu".into(),
                    "rv64,c=false,f=false,d=false,zfa=false,zbb=false".into(),
                    SANDBOX_ELF_PATH.into(),
                ]);
            }
        }
        bargs
    }

    fn spawn_child(&mut self) -> Result<(), ResidentRunnerError> {
        self.kill_and_reap();

        let (bpf_path, mut bpf_file) = alloc_private_temp_file("res_seccomp", "bpf", true, false)?;
        let bpf_res = bpf_file
            .write_all(&self.seccomp_bpf)
            .and_then(|()| bpf_file.seek(SeekFrom::Start(0)));
        let _ = fs::remove_file(&bpf_path);
        bpf_res.map_err(|e| {
            ResidentRunnerError::SandboxIo(format!("failed preparing seccomp-bpf fd: {e}"))
        })?;

        let bargs = self.build_bwrap_args();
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
                ResidentRunnerError::SandboxIo(format!("failed spawning resident sandbox: {e}"))
            })?;

        let mut stdin = child.stdin.take().ok_or_else(|| {
            let _ = child.kill();
            let _ = child.wait();
            ResidentRunnerError::SandboxIo("missing stdin pipe on resident sandbox child".into())
        })?;
        let mut stdout = child.stdout.take().ok_or_else(|| {
            let _ = child.kill();
            let _ = child.wait();
            ResidentRunnerError::SandboxIo("missing stdout pipe on resident sandbox child".into())
        })?;

        let (write_tx, write_rx) = mpsc::sync_channel::<ZeroizingBytes>(1);
        let (write_done_tx, write_done_rx) = mpsc::sync_channel::<Result<(), String>>(1);
        let writer_thread = thread::spawn(move || {
            while let Ok(req) = write_rx.recv() {
                let res = stdin
                    .write_all(req.as_slice())
                    .and_then(|()| stdin.flush())
                    .map_err(|e| format!("failed writing WSC1 frame to resident child: {e}"));
                let is_err = res.is_err();
                drop(req);
                if write_done_tx.send(res).is_err() || is_err {
                    break;
                }
            }
        });

        let (tx, rx) = mpsc::sync_channel(1);
        let reader_thread = thread::spawn(move || {
            loop {
                match read_wsc1_response(&mut stdout) {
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
        self.child = Some(FramedSandboxChild {
            child,
            write_tx: Some(write_tx),
            write_done_rx: Some(write_done_rx),
            writer_thread: Some(writer_thread),
            rx: Some(rx),
            reader_thread: Some(reader_thread),
        });
        Ok(())
    }

    fn ensure_running(&mut self) -> Result<(), ResidentRunnerError> {
        let healthy = match self.child.as_mut() {
            None => false,
            Some(c) => c.is_healthy(),
        };
        if !healthy {
            self.kill_and_reap();
            return Err(ResidentRunnerError::GuestCrashed(
                "resident guest is not running; explicit restart_and_recover() required".into(),
            ));
        }
        Ok(())
    }

    /// Sends one framed `WSC1` request to the active warm sandboxed guest and returns the
    /// validated reply together with exact wire byte accounting and wall-clock latency.
    pub fn call_raw(
        &mut self,
        op: u32,
        payload: &[u8],
    ) -> Result<(ResidentWireReply, CallByteAccounting), ResidentRunnerError> {
        let req = encode_wsc1_request(op, payload)?;
        let request_wire_bytes = req.as_slice().len();
        self.ensure_running()?;

        let t0 = Instant::now();
        let timeout = self.call_timeout;
        let deadline = t0 + timeout;

        let enqueue_res = {
            let c = self.child.as_ref().expect("resident child ensured");
            let write_tx = c.write_tx.as_ref().ok_or_else(|| {
                ResidentRunnerError::SandboxIo("resident child writer channel closed".into())
            })?;
            write_tx.try_send(req)
        };
        match enqueue_res {
            Ok(()) => {}
            Err(TrySendError::Full(req_back)) => {
                drop(req_back);
                self.kill_and_reap();
                return Err(ResidentRunnerError::SandboxIo(
                    "resident child writer queue unexpectedly full".into(),
                ));
            }
            Err(TrySendError::Disconnected(req_back)) => {
                drop(req_back);
                self.kill_and_reap();
                return Err(ResidentRunnerError::GuestCrashed(
                    "resident child writer disconnected".into(),
                ));
            }
        }

        let write_wait = deadline.saturating_duration_since(Instant::now());
        let write_done = {
            let c = self.child.as_ref().expect("resident child active");
            let wd_rx = c.write_done_rx.as_ref().ok_or_else(|| {
                ResidentRunnerError::SandboxIo("resident child write_done channel closed".into())
            })?;
            wd_rx.recv_timeout(write_wait)
        };
        match write_done {
            Ok(Ok(())) => {}
            Ok(Err(msg)) => {
                self.kill_and_reap();
                return Err(ResidentRunnerError::GuestCrashed(msg));
            }
            Err(RecvTimeoutError::Timeout) => {
                self.kill_and_reap();
                return Err(ResidentRunnerError::Timeout {
                    timeout_ms: timeout.as_millis() as u64,
                });
            }
            Err(RecvTimeoutError::Disconnected) => {
                self.kill_and_reap();
                return Err(ResidentRunnerError::GuestCrashed(
                    "resident child writer disconnected before completing write".into(),
                ));
            }
        }

        let reply_wait = deadline.saturating_duration_since(Instant::now());
        let recv_res = {
            let c = self.child.as_ref().expect("resident child active");
            let rx = c.rx.as_ref().ok_or_else(|| {
                ResidentRunnerError::SandboxIo("resident child reply channel closed".into())
            })?;
            rx.recv_timeout(reply_wait)
        };
        match recv_res {
            Ok(Ok(reply)) => {
                let response_wire_bytes =
                    RESIDENT_WIRE_HDR_BYTES + reply.out_bytes.len() + reply.delta_bytes.len();
                let accounting = CallByteAccounting {
                    request_wire_bytes,
                    response_wire_bytes,
                    elapsed_us: t0.elapsed().as_micros() as u64,
                };
                Ok((reply, accounting))
            }
            Ok(Err(err)) => {
                self.kill_and_reap();
                Err(err)
            }
            Err(RecvTimeoutError::Timeout) => {
                self.kill_and_reap();
                Err(ResidentRunnerError::Timeout {
                    timeout_ms: timeout.as_millis() as u64,
                })
            }
            Err(RecvTimeoutError::Disconnected) => {
                self.kill_and_reap();
                Err(ResidentRunnerError::GuestCrashed(
                    "resident child disconnected before replying".into(),
                ))
            }
        }
    }

    /// Executes one `O(1)` incremental single-key replacement (`op == 1`) on the warm guest.
    pub fn replace_key(
        &mut self,
        key: u64,
        val: u64,
    ) -> Result<ResidentStepResult, ResidentRunnerError> {
        let mut payload = [0u8; 16];
        payload[0..8].copy_from_slice(&key.to_le_bytes());
        payload[8..16].copy_from_slice(&val.to_le_bytes());
        let (reply, accounting) = self.call_raw(RESIDENT_OP_REPLACE_KEY, &payload)?;
        if reply.status != 0 {
            return Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_REPLACE_KEY,
                status: reply.status,
            });
        }
        if reply.out_bytes.len() != 16 || reply.delta_bytes.len() != CANONICAL_MAP_DELTA_BYTES {
            self.kill_and_reap();
            return Err(ResidentRunnerError::MalformedResponse(format!(
                "replace_key expected 16 B out + {CANONICAL_MAP_DELTA_BYTES} B delta, got {} + {}",
                reply.out_bytes.len(),
                reply.delta_bytes.len()
            )));
        }
        let guest_seq = u64::from_le_bytes(reply.out_bytes[0..8].try_into().unwrap());
        let touched_slots = u64::from_le_bytes(reply.out_bytes[8..16].try_into().unwrap());
        Ok(ResidentStepResult {
            guest_seq,
            touched_slots,
            delta_bytes: reply.delta_bytes.clone(),
            accounting,
        })
    }

    /// Executes one `O(1)` single-key lookup (`op == 2`) on the warm guest.
    pub fn get_key(
        &mut self,
        key: u64,
    ) -> Result<(bool, u64, CallByteAccounting), ResidentRunnerError> {
        let payload = key.to_le_bytes();
        let (reply, accounting) = self.call_raw(RESIDENT_OP_GET_KEY, &payload)?;
        if reply.status != 0 {
            return Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_GET_KEY,
                status: reply.status,
            });
        }
        if reply.out_bytes.len() != 16 {
            self.kill_and_reap();
            return Err(ResidentRunnerError::MalformedResponse(format!(
                "get_key expected 16 B out, got {}",
                reply.out_bytes.len()
            )));
        }
        let present = u64::from_le_bytes(reply.out_bytes[0..8].try_into().unwrap()) != 0;
        let val = u64::from_le_bytes(reply.out_bytes[8..16].try_into().unwrap());
        Ok((present, val, accounting))
    }

    /// Exports canonical sorted `[count:u32, (k:u64, v:u64)*]` bytes (`op == 3`) from the guest.
    pub fn export_canonical_bytes(
        &mut self,
    ) -> Result<(Vec<u8>, CallByteAccounting), ResidentRunnerError> {
        let (reply, accounting) = self.call_raw(RESIDENT_OP_EXPORT_CHECKPOINT, &[])?;
        if reply.status != 0 {
            return Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_EXPORT_CHECKPOINT,
                status: reply.status,
            });
        }
        Ok((reply.out_bytes.clone(), accounting))
    }

    /// Imports canonical sorted `[count:u32, (k:u64, v:u64)*]` bytes (`op == 4`) into the guest.
    pub fn import_canonical_bytes(
        &mut self,
        canonical_kv_bytes: &[u8],
    ) -> Result<CallByteAccounting, ResidentRunnerError> {
        let (reply, accounting) =
            self.call_raw(RESIDENT_OP_IMPORT_CHECKPOINT, canonical_kv_bytes)?;
        if reply.status != 0 {
            return Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_IMPORT_CHECKPOINT,
                status: reply.status,
            });
        }
        Ok(accounting)
    }

    /// Installs an 8-byte secret word into the guest's isolated `SECRET_BASE` region (`op == 6`)
    /// using zeroizing transient buffers; never exposed to `PUBLIC_OUT`, `EFFECT_DELTA`, or checkpoints.
    pub fn set_secret_canary(&mut self, canary: u64) -> Result<(), ResidentRunnerError> {
        let mut buf = ZeroizingBytes::zeroed(8);
        buf.as_mut_slice().copy_from_slice(&canary.to_le_bytes());
        let (reply, _) = self.call_raw(RESIDENT_OP_SET_SECRET_CANARY, buf.as_slice())?;
        drop(buf);
        if reply.status != 0 {
            return Err(ResidentRunnerError::GuestErrorStatus {
                op: RESIDENT_OP_SET_SECRET_CANARY,
                status: reply.status,
            });
        }
        Ok(())
    }
}

impl Drop for WarmResidentRunner {
    fn drop(&mut self) {
        if let Some(child) = self.child.take() {
            child.shutdown(true);
        }
    }
}

/// Comprehensive Tier 1 instrumentation for comparing `ResidentIncremental` vs `FullCopyBaseline`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentMetrics {
    pub target: ResidentTarget,
    pub mode: ResidentExecutionMode,
    pub updates_completed: u64,
    pub guest_spawns: u64,
    pub bytes_read: u64,
    pub bytes_transmitted: u64,
    pub bytes_encoded: u64,
    pub bytes_persisted: u64,
    pub cpu_time_us: u64,
    pub wall_time_us: u64,
    pub latencies_us: Vec<u64>,
    pub compaction_count: u64,
    pub compaction_time_us: u64,
    pub recovery_count: u64,
    pub recovery_time_us: u64,
}

impl ResidentMetrics {
    pub fn new(target: ResidentTarget, mode: ResidentExecutionMode) -> Self {
        Self {
            target,
            mode,
            updates_completed: 0,
            guest_spawns: 0,
            bytes_read: 0,
            bytes_transmitted: 0,
            bytes_encoded: 0,
            bytes_persisted: 0,
            cpu_time_us: 0,
            wall_time_us: 0,
            latencies_us: Vec::new(),
            compaction_count: 0,
            compaction_time_us: 0,
            recovery_count: 0,
            recovery_time_us: 0,
        }
    }

    fn percentile(&self, pct: f64) -> u64 {
        if self.latencies_us.is_empty() {
            return 0;
        }
        let mut sorted = self.latencies_us.clone();
        sorted.sort_unstable();
        let idx = ((pct / 100.0) * (sorted.len() as f64))
            .floor()
            .clamp(0.0, (sorted.len() - 1) as f64) as usize;
        sorted[idx]
    }

    pub fn latency_p50_us(&self) -> u64 {
        self.percentile(50.0)
    }

    pub fn latency_p95_us(&self) -> u64 {
        self.percentile(95.0)
    }

    pub fn latency_p99_us(&self) -> u64 {
        self.percentile(99.0)
    }

    pub fn avg_bytes_transmitted_per_update(&self) -> u64 {
        self.bytes_transmitted
            .checked_div(self.updates_completed)
            .unwrap_or(0)
    }

    pub fn avg_bytes_persisted_per_update(&self) -> u64 {
        self.bytes_persisted
            .checked_div(self.updates_completed)
            .unwrap_or(0)
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("target", JsonValue::from(self.target.as_str())),
            ("mode", JsonValue::from(self.mode.as_str())),
            ("updates_completed", JsonValue::Uint(self.updates_completed)),
            ("guest_spawns", JsonValue::Uint(self.guest_spawns)),
            ("bytes_read", JsonValue::Uint(self.bytes_read)),
            ("bytes_transmitted", JsonValue::Uint(self.bytes_transmitted)),
            ("bytes_encoded", JsonValue::Uint(self.bytes_encoded)),
            ("bytes_persisted", JsonValue::Uint(self.bytes_persisted)),
            (
                "avg_bytes_transmitted_per_update",
                JsonValue::Uint(self.avg_bytes_transmitted_per_update()),
            ),
            (
                "avg_bytes_persisted_per_update",
                JsonValue::Uint(self.avg_bytes_persisted_per_update()),
            ),
            ("cpu_time_us", JsonValue::Uint(self.cpu_time_us)),
            ("wall_time_us", JsonValue::Uint(self.wall_time_us)),
            ("latency_p50_us", JsonValue::Uint(self.latency_p50_us())),
            ("latency_p95_us", JsonValue::Uint(self.latency_p95_us())),
            ("latency_p99_us", JsonValue::Uint(self.latency_p99_us())),
            ("compaction_count", JsonValue::Uint(self.compaction_count)),
            (
                "compaction_time_us",
                JsonValue::Uint(self.compaction_time_us),
            ),
            ("recovery_count", JsonValue::Uint(self.recovery_count)),
            ("recovery_time_us", JsonValue::Uint(self.recovery_time_us)),
        ])
    }
}

/// Outcome of a single keyed update executed through `ResidentServiceSession`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidentPutOutcome {
    pub durable_seq: u64,
    pub guest_seq: u64,
    pub touched_slots: u64,
    pub delta_bytes_encoded: usize,
    pub bytes_transmitted: usize,
    pub bytes_persisted: usize,
    pub latency_us: u64,
}

/// End-to-end Tier 1 resident execution session coupling a warm sandboxed guest runner
/// (`rv64im` or `wasm_int`) with a durable `ResidentDeltaStore` and honest `ResidentMetrics`.
pub struct ResidentServiceSession {
    runner: WarmResidentRunner,
    store: Option<ResidentDeltaStore>,
    mode: ResidentExecutionMode,
    cas_root: PathBuf,
    store_base: PathBuf,
    binding: ResumeBinding,
    max_keys: u64,
    secret_keys: BTreeSet<u64>,
    expected_guest_seq: u64,
    metrics: ResidentMetrics,
}

impl ResidentServiceSession {
    /// Fail-closed production constructor loading a `.cas/`-verified resident guest via
    /// `WarmResidentRunner::load_verified_from_cas`, opening/creating the bound
    /// `ResidentDeltaStore`, and hydrating canonical state + any isolated `0600` secret canary.
    #[allow(clippy::too_many_arguments)]
    pub fn open_verified(
        cas: &CasStore,
        store_base: &Path,
        binding: &ResumeBinding,
        expected_adapter_sha256: Option<Digest>,
        repo_root: Option<&Path>,
        config: ResidentRunnerConfig,
        mode: ResidentExecutionMode,
    ) -> Result<Self, String> {
        let runner = WarmResidentRunner::load_verified_from_cas(
            cas,
            binding,
            expected_adapter_sha256,
            repo_root,
            config,
        )
        .map_err(|e| e.to_string())?;
        let store = ResidentDeltaStore::create_or_open(
            store_base,
            cas.root(),
            binding.clone(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
        .map_err(|e| e.to_string())?;
        Self::attach_internal(
            runner,
            store,
            mode,
            cas.root().to_path_buf(),
            MAX_RESIDENT_KV_KEYS,
            BTreeSet::new(),
        )
    }

    /// Unverified test/harness helper attaching an already-opened `ResidentDeltaStore` and
    /// `WarmResidentRunner`. Production callers MUST use `ResidentServiceSession::open_verified`.
    #[doc(hidden)]
    pub fn attach_unverified_harness(
        runner: WarmResidentRunner,
        store: ResidentDeltaStore,
        mode: ResidentExecutionMode,
        cas_root: PathBuf,
        max_keys: u64,
        secret_keys: BTreeSet<u64>,
    ) -> Result<Self, String> {
        Self::attach_internal(runner, store, mode, cas_root, max_keys, secret_keys)
    }

    fn attach_internal(
        mut runner: WarmResidentRunner,
        store: ResidentDeltaStore,
        mode: ResidentExecutionMode,
        cas_root: PathBuf,
        max_keys: u64,
        secret_keys: BTreeSet<u64>,
    ) -> Result<Self, String> {
        let binding = store.binding().clone();
        let store_base = store.store_base().to_path_buf();
        let mut metrics = ResidentMetrics::new(runner.target(), mode);

        let rec = store.recovery_report();
        metrics.bytes_read = metrics
            .bytes_read
            .saturating_add((rec.snapshot_bytes_read + rec.wal_bytes_read) as u64);

        // Hydrate the warm resident guest from the recovered canonical state if non-empty.
        if !store.entries().is_empty() {
            let kv_bytes = store.canonical_kv_bytes()?;
            let acct = runner
                .import_canonical_bytes(&kv_bytes)
                .map_err(|e| e.to_string())?;
            metrics.bytes_encoded = metrics.bytes_encoded.saturating_add(kv_bytes.len() as u64);
            metrics.bytes_transmitted = metrics
                .bytes_transmitted
                .saturating_add(acct.total_transmitted() as u64);
            metrics.bytes_read = metrics
                .bytes_read
                .saturating_add(acct.response_wire_bytes as u64);
        }
        if let Some(blob) = store.load_secret_blob()?
            && blob.byte_len() >= 8
        {
            let canary = u64::from_le_bytes(blob.raw_bytes()[0..8].try_into().unwrap());
            runner
                .set_secret_canary(canary)
                .map_err(|e| e.to_string())?;
        }
        metrics.guest_spawns = runner.spawn_count();

        Ok(Self {
            runner,
            store: Some(store),
            mode,
            cas_root,
            store_base,
            binding,
            max_keys,
            secret_keys,
            expected_guest_seq: 0,
            metrics,
        })
    }

    pub fn store(&self) -> &ResidentDeltaStore {
        self.store.as_ref().expect("session store active")
    }

    pub fn store_mut(&mut self) -> &mut ResidentDeltaStore {
        self.store.as_mut().expect("session store active")
    }

    pub fn runner(&self) -> &WarmResidentRunner {
        &self.runner
    }

    pub fn runner_mut(&mut self) -> &mut WarmResidentRunner {
        &mut self.runner
    }

    pub fn metrics(&self) -> &ResidentMetrics {
        &self.metrics
    }

    /// Resets per-update counters after warm-up while keeping current resident guest state intact.
    pub fn reset_measurement_metrics(&mut self) {
        self.metrics = ResidentMetrics::new(self.runner.target(), self.mode);
        self.metrics.guest_spawns = self.runner.spawn_count();
    }

    /// Installs a secret blob into the `0600` isolated disk store AND the guest's `SECRET_BASE`.
    pub fn set_secret_canary(&mut self, canary: u64) -> Result<(), String> {
        let blob = OpaqueSecretBlob::from_secret_words(&[canary]);
        self.store().update_secret_blob(&blob)?;
        self.runner
            .set_secret_canary(canary)
            .map_err(|e| e.to_string())
    }

    /// Executes one single-key update in either `ResidentIncremental` or `FullCopyBaseline` mode.
    pub fn put_key(
        &mut self,
        key: u64,
        val: u64,
        effects: Vec<DispatchedEffect>,
    ) -> Result<ResidentPutOutcome, String> {
        if self.secret_keys.contains(&key) {
            return Err(
                DeltaValidationError::SecretMutationForbiddenInPublicWal { key }.to_string(),
            );
        }
        let t0 = Instant::now();
        let cpu0 = read_process_cpu_time_us();

        match self.mode {
            ResidentExecutionMode::ResidentIncremental => {
                let epoch_u32 = u32::try_from(self.binding.epoch).map_err(|_| {
                    format!(
                        "resident binding epoch {} exceeds u32 wire limit",
                        self.binding.epoch
                    )
                })?;
                let next_store_seq = self
                    .store()
                    .active_seq()
                    .checked_add(1)
                    .ok_or_else(|| "resident store sequence overflow".to_string())?;
                let next_store_seq_u32 = u32::try_from(next_store_seq).map_err(|_| {
                    format!("resident store seq {next_store_seq} exceeds u32 wire limit")
                })?;

                let step = self
                    .runner
                    .replace_key(key, val)
                    .map_err(|e| e.to_string())?;
                let next_guest_seq = self.expected_guest_seq + 1;
                let decoded = match decode_canonical_map_delta(&step.delta_bytes) {
                    Ok(d) => d,
                    Err(e) => {
                        self.runner.kill_and_reap();
                        return Err(e.to_string());
                    }
                };
                if decoded.schema_version != self.binding.schema_version
                    || decoded.op_tag != MAP_DELTA_OP_PUT
                    || u64::from(decoded.seq) != next_guest_seq
                    || decoded.key != key
                    || decoded.val != Some(val)
                    || step.guest_seq != next_guest_seq
                {
                    self.runner.kill_and_reap();
                    return Err(format!(
                        "guest delta validation failed: expected (schema={}, seq={next_guest_seq}, key={key}, val={val}), got {decoded:?}",
                        self.binding.schema_version
                    ));
                }

                let durable_delta_bytes = encode_canonical_map_delta(
                    self.binding.schema_version,
                    epoch_u32,
                    next_store_seq_u32,
                    key,
                    val,
                )
                .to_vec();
                let store = self.store.as_mut().expect("session store active");
                let old_val = store.get(key);
                let append =
                    match store.append_delta(key, Some(val), old_val, durable_delta_bytes, effects)
                    {
                        Ok(rep) => rep,
                        Err(e) => {
                            // Guest memory was already mutated by `replace_key`; kill immediately
                            // and refuse to advance `expected_guest_seq` so guest/store can never diverge!
                            self.runner.kill_and_reap();
                            return Err(e.to_string());
                        }
                    };
                self.expected_guest_seq = next_guest_seq;

                let elapsed_us = t0.elapsed().as_micros() as u64;
                let cpu_delta = read_process_cpu_time_us().saturating_sub(cpu0);
                let bytes_transmitted = step.accounting.total_transmitted();
                let bytes_persisted = append.wal_bytes_persisted + append.outbox_bytes_persisted;

                self.metrics.updates_completed += 1;
                self.metrics.guest_spawns = self.runner.spawn_count();
                self.metrics.bytes_read = self
                    .metrics
                    .bytes_read
                    .saturating_add(step.accounting.response_wire_bytes as u64);
                self.metrics.bytes_transmitted = self
                    .metrics
                    .bytes_transmitted
                    .saturating_add(bytes_transmitted as u64);
                self.metrics.bytes_encoded = self
                    .metrics
                    .bytes_encoded
                    .saturating_add(append.encoded_delta_bytes as u64);
                self.metrics.bytes_persisted = self
                    .metrics
                    .bytes_persisted
                    .saturating_add(bytes_persisted as u64);
                self.metrics.cpu_time_us = self.metrics.cpu_time_us.saturating_add(cpu_delta);
                self.metrics.wall_time_us = self.metrics.wall_time_us.saturating_add(elapsed_us);
                self.metrics.latencies_us.push(elapsed_us);

                Ok(ResidentPutOutcome {
                    durable_seq: append.seq,
                    guest_seq: step.guest_seq,
                    touched_slots: step.touched_slots,
                    delta_bytes_encoded: append.encoded_delta_bytes,
                    bytes_transmitted,
                    bytes_persisted,
                    latency_us: elapsed_us,
                })
            }
            ResidentExecutionMode::FullCopyBaseline => {
                // Honest full-copy baseline: fresh sandboxed process + full state import +
                // secret canary re-installation + single-key update + full state export +
                // full snapshot atomic disk write (+ effects + delta.wal reset)!
                let pre_kv_bytes = self.store().canonical_kv_bytes()?;
                let secret_canary = self.store().load_secret_blob()?.and_then(|blob| {
                    (blob.byte_len() >= 8)
                        .then(|| u64::from_le_bytes(blob.raw_bytes()[0..8].try_into().unwrap()))
                });
                self.runner.restart_fresh().map_err(|e| e.to_string())?;
                let imp_acct = self
                    .runner
                    .import_canonical_bytes(&pre_kv_bytes)
                    .map_err(|e| e.to_string())?;
                if let Some(canary) = secret_canary {
                    self.runner
                        .set_secret_canary(canary)
                        .map_err(|e| e.to_string())?;
                }
                let step = self
                    .runner
                    .replace_key(key, val)
                    .map_err(|e| e.to_string())?;
                let (post_kv_bytes, exp_acct) = match self.runner.export_canonical_bytes() {
                    Ok(v) => v,
                    Err(e) => {
                        self.runner.kill_and_reap();
                        return Err(e.to_string());
                    }
                };
                let decoded_map = match decode_canonical_kv_bytes(&post_kv_bytes, self.max_keys) {
                    Ok(m) => m,
                    Err(e) => {
                        self.runner.kill_and_reap();
                        return Err(e.to_string());
                    }
                };
                if decoded_map.get(&key).copied() != Some(val) {
                    self.runner.kill_and_reap();
                    return Err(format!(
                        "full-copy baseline guest export mismatch for key {key}"
                    ));
                }

                let store = self.store.as_mut().expect("session store active");
                let (seq, snap_bytes_written) =
                    match store.persist_full_snapshot_baseline(key, Some(val), effects) {
                        Ok(res) => res,
                        Err(e) => {
                            self.runner.kill_and_reap();
                            return Err(e.to_string());
                        }
                    };
                self.expected_guest_seq = step.guest_seq;

                let elapsed_us = t0.elapsed().as_micros() as u64;
                let cpu_delta = read_process_cpu_time_us().saturating_sub(cpu0);
                let bytes_transmitted = imp_acct.total_transmitted()
                    + step.accounting.total_transmitted()
                    + exp_acct.total_transmitted();
                let bytes_read = imp_acct.response_wire_bytes
                    + step.accounting.response_wire_bytes
                    + exp_acct.response_wire_bytes;
                let bytes_encoded = pre_kv_bytes.len() + post_kv_bytes.len();

                self.metrics.updates_completed += 1;
                self.metrics.guest_spawns = self.runner.spawn_count();
                self.metrics.bytes_read = self.metrics.bytes_read.saturating_add(bytes_read as u64);
                self.metrics.bytes_transmitted = self
                    .metrics
                    .bytes_transmitted
                    .saturating_add(bytes_transmitted as u64);
                self.metrics.bytes_encoded = self
                    .metrics
                    .bytes_encoded
                    .saturating_add(bytes_encoded as u64);
                self.metrics.bytes_persisted = self
                    .metrics
                    .bytes_persisted
                    .saturating_add(snap_bytes_written as u64);
                self.metrics.cpu_time_us = self.metrics.cpu_time_us.saturating_add(cpu_delta);
                self.metrics.wall_time_us = self.metrics.wall_time_us.saturating_add(elapsed_us);
                self.metrics.latencies_us.push(elapsed_us);

                Ok(ResidentPutOutcome {
                    durable_seq: seq,
                    guest_seq: step.guest_seq,
                    touched_slots: step.touched_slots,
                    delta_bytes_encoded: bytes_encoded,
                    bytes_transmitted,
                    bytes_persisted: snap_bytes_written,
                    latency_us: elapsed_us,
                })
            }
        }
    }

    /// Runs atomic compaction on the backing `ResidentDeltaStore` and records compaction metrics.
    pub fn compact_with_crash_point(
        &mut self,
        crash_point: CompactionCrashPoint,
    ) -> Result<CompactionReport, DeltaValidationError> {
        let store = self.store.as_mut().expect("session store active");
        let rep = store.compact_with_crash_point(crash_point)?;
        self.metrics.compaction_count += 1;
        self.metrics.compaction_time_us = self
            .metrics
            .compaction_time_us
            .saturating_add(rep.compaction_time_us);
        self.metrics.bytes_persisted = self
            .metrics
            .bytes_persisted
            .saturating_add(rep.snapshot_bytes_written as u64);
        Ok(rep)
    }

    /// Simulates an abrupt process restart: kills the warm sandboxed guest, releases the store
    /// lock, re-opens and recovers the `ResidentDeltaStore` from disk, spawns a fresh warm
    /// guest process, re-establishes the resident state via canonical import, and re-installs
    /// any `0600` secret canary!
    pub fn restart_and_recover(&mut self) -> Result<ResidentRecoveryReport, String> {
        let t0 = Instant::now();
        self.runner.kill_and_reap();
        drop(self.store.take());

        let reopened = ResidentDeltaStore::open_existing(
            &self.store_base,
            &self.cas_root,
            self.binding.clone(),
            self.max_keys,
            self.secret_keys.clone(),
        )
        .map_err(|e| e.to_string())?;

        let mut report = reopened.recovery_report().clone();
        self.runner.restart_fresh().map_err(|e| e.to_string())?;
        let kv_bytes = reopened.canonical_kv_bytes()?;
        let imp_acct = self
            .runner
            .import_canonical_bytes(&kv_bytes)
            .map_err(|e| e.to_string())?;
        if let Some(blob) = reopened.load_secret_blob()?
            && blob.byte_len() >= 8
        {
            let canary = u64::from_le_bytes(blob.raw_bytes()[0..8].try_into().unwrap());
            self.runner
                .set_secret_canary(canary)
                .map_err(|e| e.to_string())?;
        }

        let total_recovery_us = t0.elapsed().as_micros() as u64;
        report.recovery_time_us = total_recovery_us;

        self.expected_guest_seq = 0;
        self.metrics.guest_spawns = self.runner.spawn_count();
        self.metrics.recovery_count += 1;
        self.metrics.recovery_time_us = self
            .metrics
            .recovery_time_us
            .saturating_add(total_recovery_us);
        self.metrics.bytes_read = self.metrics.bytes_read.saturating_add(
            (report.snapshot_bytes_read + report.wal_bytes_read + imp_acct.response_wire_bytes)
                as u64,
        );
        self.metrics.bytes_transmitted = self
            .metrics
            .bytes_transmitted
            .saturating_add(imp_acct.total_transmitted() as u64);

        self.store = Some(reopened);
        Ok(report)
    }

    /// Exports the live guest's canonical state and asserts 100% key-for-key equality
    /// with the durable `ResidentDeltaStore` (base snapshot + validated deltas).
    pub fn verify_guest_store_parity(&mut self) -> Result<usize, String> {
        let (guest_bytes, _) = self
            .runner
            .export_canonical_bytes()
            .map_err(|e| e.to_string())?;
        let guest_map =
            decode_canonical_kv_bytes(&guest_bytes, self.max_keys).map_err(|e| e.to_string())?;
        let store_map = self.store().entries();
        if &guest_map != store_map {
            return Err(format!(
                "resident guest/store parity mismatch: guest has {} entries, store has {} entries",
                guest_map.len(),
                store_map.len()
            ));
        }
        Ok(guest_map.len())
    }
}

/// Checks whether both `bwrap` and `qemu-riscv64` are available on the host.
pub fn local_rv64_resident_engine_available(config: &ResidentRunnerConfig) -> bool {
    resolve_engine(config.bwrap_bin.as_deref(), "bwrap").is_ok()
        && resolve_engine(config.qemu_bin.as_deref(), "qemu-riscv64").is_ok()
}

/// Checks whether both `bwrap` and `wasmtime` are available on the host.
pub fn local_wasm_resident_engine_available(config: &ResidentRunnerConfig) -> bool {
    resolve_engine(config.bwrap_bin.as_deref(), "bwrap").is_ok()
        && resolve_engine(config.wasmtime_bin.as_deref(), "wasmtime").is_ok()
}

/// Convenience helper returning `MAX_RESIDENT_KV_KEYS` for external callers.
pub const fn default_max_resident_keys() -> u64 {
    MAX_RESIDENT_KV_KEYS
}
