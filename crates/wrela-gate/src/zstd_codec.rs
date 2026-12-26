//! Zero-dependency Zstandard compression/decompression helper backed by `zstd`
//! (resolved via `PATH`, falling back to `/usr/bin/zstd` or `/bin/zstd`).
//!
//! Uses scoped threads to write stdin concurrently with reading bounded stdout/stderr
//! under a wall-clock timeout and cleared environment so large NDJSON export cones never
//! deadlock and decompression bombs can never exhaust host memory.

use std::fmt;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

/// Standard Zstandard frame magic bytes (`0xFD2FB528` little-endian).
pub const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];

/// Default Zstandard compression level used for stored export cones and caches.
pub const DEFAULT_ZSTD_LEVEL: &str = "-3";

/// Hard upper bound on bytes read from `zstd` stdout (256 MiB) to block decompression bombs.
pub const MAX_ZSTD_OUTPUT_BYTES: usize = 256 * 1024 * 1024;

/// Hard upper bound on bytes captured from `zstd` stderr (64 KiB).
const MAX_ZSTD_STDERR_BYTES: usize = 64 * 1024;

/// Wall-clock timeout for a single `zstd` compression/decompression invocation.
pub const DEFAULT_ZSTD_TIMEOUT: Duration = Duration::from_secs(30);

/// Error returned when invoking `zstd` fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZstdError {
    MissingBinary(String),
    Io(String),
    Failed { exit_code: Option<i32>, stderr: String },
    Timeout { timeout_ms: u64 },
    OutputLimitExceeded { limit: usize },
}

impl fmt::Display for ZstdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingBinary(m) => write!(f, "zstd binary unavailable: {m}"),
            Self::Io(m) => write!(f, "zstd I/O error: {m}"),
            Self::Failed { exit_code, stderr } => {
                write!(f, "zstd failed (exit={exit_code:?}): {stderr}")
            }
            Self::Timeout { timeout_ms } => {
                write!(f, "zstd timed out after {timeout_ms} ms")
            }
            Self::OutputLimitExceeded { limit } => {
                write!(
                    f,
                    "zstd output exceeded maximum allowed byte cap ({limit} bytes)"
                )
            }
        }
    }
}

impl std::error::Error for ZstdError {}

/// Resolves the `zstd` executable via `PATH` first, then standard system fallbacks.
pub fn find_zstd_bin() -> Result<PathBuf, ZstdError> {
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("zstd");
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    for fallback in ["/usr/bin/zstd", "/bin/zstd", "/usr/local/bin/zstd"] {
        let p = Path::new(fallback);
        if p.is_file() {
            return Ok(p.to_path_buf());
        }
    }
    Err(ZstdError::MissingBinary(
        "could not locate `zstd` on PATH or at /usr/bin/zstd".to_string(),
    ))
}

/// Returns `true` when `bytes` begins with the Zstandard frame magic `0x28 0xB5 0x2F 0xFD`.
pub fn is_zstd_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && bytes[..4] == ZSTD_MAGIC
}

fn run_zstd_pipe_bounded(
    args: &[&str],
    input: &[u8],
    max_output_bytes: usize,
    timeout: Duration,
) -> Result<Vec<u8>, ZstdError> {
    let bin = find_zstd_bin()?;
    let mut child = Command::new(&bin)
        .env_clear()
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ZstdError::Io(format!("failed to spawn '{}': {e}", bin.display())))?;

    let mut stdin_pipe = child
        .stdin
        .take()
        .ok_or_else(|| ZstdError::Io("missing zstd stdin pipe".to_string()))?;
    let mut stdout_pipe = child
        .stdout
        .take()
        .ok_or_else(|| ZstdError::Io("missing zstd stdout pipe".to_string()))?;
    let mut stderr_pipe = child
        .stderr
        .take()
        .ok_or_else(|| ZstdError::Io("missing zstd stderr pipe".to_string()))?;

    let limit_exceeded = Arc::new(AtomicBool::new(false));
    let abort_signal = Arc::new(AtomicBool::new(false));

    let (write_res, out_res, err_res, wait_res) = thread::scope(|scope| {
        let abort_w = Arc::clone(&abort_signal);
        let writer = scope.spawn(move || {
            let mut offset = 0usize;
            while offset < input.len() {
                if abort_w.load(Ordering::Relaxed) {
                    break;
                }
                let end = (offset + 64 * 1024).min(input.len());
                match stdin_pipe.write(&input[offset..end]) {
                    Ok(0) => {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::WriteZero,
                            "short write to zstd stdin",
                        ));
                    }
                    Ok(n) => offset += n,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            drop(stdin_pipe);
            Ok(())
        });

        let lim_flag = Arc::clone(&limit_exceeded);
        let abort_o = Arc::clone(&abort_signal);
        let out_reader = scope.spawn(move || -> std::io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            let mut chunk = [0u8; 8192];
            loop {
                match stdout_pipe.read(&mut chunk) {
                    Ok(0) => break,
                    Ok(n) => {
                        if buf.len().saturating_add(n) > max_output_bytes {
                            lim_flag.store(true, Ordering::Release);
                            abort_o.store(true, Ordering::Release);
                            drop(stdout_pipe);
                            return Ok(buf);
                        }
                        buf.extend_from_slice(&chunk[..n]);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(buf)
        });

        let err_reader = scope.spawn(move || -> std::io::Result<Vec<u8>> {
            let mut buf = Vec::new();
            let mut chunk = [0u8; 4096];
            loop {
                match stderr_pipe.read(&mut chunk) {
                    Ok(0) => break,
                    Ok(n) => {
                        let remaining = MAX_ZSTD_STDERR_BYTES.saturating_sub(buf.len());
                        if remaining > 0 {
                            buf.extend_from_slice(&chunk[..n.min(remaining)]);
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(buf)
        });

        let start = Instant::now();
        let wait_res = loop {
            if limit_exceeded.load(Ordering::Acquire) {
                let _ = child.kill();
                let _ = child.wait();
                break Err(ZstdError::OutputLimitExceeded {
                    limit: max_output_bytes,
                });
            }
            match child.try_wait() {
                Ok(Some(st)) => break Ok(st),
                Ok(None) => {
                    if start.elapsed() >= timeout {
                        abort_signal.store(true, Ordering::Release);
                        let _ = child.kill();
                        let _ = child.wait();
                        break Err(ZstdError::Timeout {
                            timeout_ms: timeout.as_millis() as u64,
                        });
                    }
                    thread::sleep(Duration::from_millis(2));
                }
                Err(e) => {
                    abort_signal.store(true, Ordering::Release);
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err(ZstdError::Io(format!("failed waiting on zstd: {e}")));
                }
            }
        };

        let write_res = writer
            .join()
            .unwrap_or_else(|_| Err(std::io::Error::other("zstd stdin writer thread panicked")));
        let out_res = out_reader
            .join()
            .unwrap_or_else(|_| Err(std::io::Error::other("zstd stdout reader thread panicked")));
        let err_res = err_reader
            .join()
            .unwrap_or_else(|_| Err(std::io::Error::other("zstd stderr reader thread panicked")));
        (write_res, out_res, err_res, wait_res)
    });

    if limit_exceeded.load(Ordering::Acquire) {
        return Err(ZstdError::OutputLimitExceeded {
            limit: max_output_bytes,
        });
    }
    let status = wait_res?;
    let stderr_bytes = err_res.unwrap_or_default();

    if !status.success() {
        return Err(ZstdError::Failed {
            exit_code: status.code(),
            stderr: String::from_utf8_lossy(&stderr_bytes).trim().to_string(),
        });
    }
    if let Err(e) = write_res
        && e.kind() != std::io::ErrorKind::BrokenPipe
    {
        return Err(ZstdError::Io(format!("failed writing zstd stdin: {e}")));
    }
    out_res.map_err(|e| ZstdError::Io(format!("failed reading zstd stdout: {e}")))
}

/// Compresses `raw` bytes using `zstd -q -3 -c` with cleared env, timeout, and output cap.
pub fn zstd_compress(raw: &[u8]) -> Result<Vec<u8>, ZstdError> {
    run_zstd_pipe_bounded(
        &["-q", DEFAULT_ZSTD_LEVEL, "-c"],
        raw,
        MAX_ZSTD_OUTPUT_BYTES,
        DEFAULT_ZSTD_TIMEOUT,
    )
}

/// Decompresses Zstandard-compressed `compressed` bytes with an explicit maximum byte cap
/// (defending against decompression bombs).
pub fn zstd_decompress_bounded(
    compressed: &[u8],
    max_output_bytes: usize,
) -> Result<Vec<u8>, ZstdError> {
    run_zstd_pipe_bounded(
        &["-q", "-d", "-c"],
        compressed,
        max_output_bytes,
        DEFAULT_ZSTD_TIMEOUT,
    )
}

/// Decompresses Zstandard-compressed `compressed` bytes using `zstd -q -d -c`, capped at
/// `MAX_ZSTD_OUTPUT_BYTES` (256 MiB) and `DEFAULT_ZSTD_TIMEOUT` (30s).
pub fn zstd_decompress(compressed: &[u8]) -> Result<Vec<u8>, ZstdError> {
    zstd_decompress_bounded(compressed, MAX_ZSTD_OUTPUT_BYTES)
}

/// Transparently decompresses `bytes` iff it begins with `ZSTD_MAGIC` (`0x28 0xB5 0x2F 0xFD`);
/// otherwise returns `bytes.to_vec()` unchanged.
pub fn maybe_decompress_zstd(bytes: &[u8]) -> Result<Vec<u8>, ZstdError> {
    if is_zstd_bytes(bytes) {
        zstd_decompress(bytes)
    } else {
        Ok(bytes.to_vec())
    }
}
