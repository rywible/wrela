//! Zero-dependency Zstandard compression/decompression helper backed by `/usr/bin/zstd`.
//!
//! Uses scoped threads to write stdin concurrently with reading stdout/stderr so large
//! NDJSON export cones (> 64 KiB pipe buffer) never deadlock.

use std::fmt;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;

/// Standard Zstandard frame magic bytes (`0xFD2FB528` little-endian).
pub const ZSTD_MAGIC: [u8; 4] = [0x28, 0xB5, 0x2F, 0xFD];

/// Default Zstandard compression level used for stored export cones and caches.
pub const DEFAULT_ZSTD_LEVEL: &str = "-3";

/// Error returned when invoking `/usr/bin/zstd` fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ZstdError {
    MissingBinary(String),
    Io(String),
    Failed { exit_code: Option<i32>, stderr: String },
}

impl fmt::Display for ZstdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingBinary(m) => write!(f, "zstd binary unavailable: {m}"),
            Self::Io(m) => write!(f, "zstd I/O error: {m}"),
            Self::Failed { exit_code, stderr } => {
                write!(f, "zstd failed (exit={exit_code:?}): {stderr}")
            }
        }
    }
}

impl std::error::Error for ZstdError {}

/// Returns `true` when `bytes` begins with the Zstandard frame magic `0x28 0xB5 0x2F 0xFD`.
pub fn is_zstd_bytes(bytes: &[u8]) -> bool {
    bytes.len() >= 4 && bytes[..4] == ZSTD_MAGIC
}

fn find_zstd_bin() -> Result<&'static str, ZstdError> {
    if Path::new("/usr/bin/zstd").is_file() {
        return Ok("/usr/bin/zstd");
    }
    if Path::new("/bin/zstd").is_file() {
        return Ok("/bin/zstd");
    }
    Err(ZstdError::MissingBinary(
        "expected /usr/bin/zstd to be installed".to_string(),
    ))
}

fn run_zstd_pipe(args: &[&str], input: &[u8]) -> Result<Vec<u8>, ZstdError> {
    let bin = find_zstd_bin()?;
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| ZstdError::Io(format!("failed to spawn {bin}: {e}")))?;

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

    let (write_res, out_res, err_res) = thread::scope(|scope| {
        let writer = scope.spawn(move || {
            let res = stdin_pipe.write_all(input);
            drop(stdin_pipe);
            res
        });
        let err_reader = scope.spawn(move || {
            let mut buf = Vec::new();
            let res = stderr_pipe.read_to_end(&mut buf);
            res.map(|_| buf)
        });
        let mut out_buf = Vec::new();
        let out_res = stdout_pipe.read_to_end(&mut out_buf).map(|_| out_buf);
        let write_res = writer.join().unwrap_or_else(|_| {
            Err(std::io::Error::other("zstd stdin writer thread panicked"))
        });
        let err_res = err_reader.join().unwrap_or_else(|_| {
            Err(std::io::Error::other("zstd stderr reader thread panicked"))
        });
        (write_res, out_res, err_res)
    });

    let status = child
        .wait()
        .map_err(|e| ZstdError::Io(format!("failed waiting on zstd: {e}")))?;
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

/// Compresses `raw` bytes using `/usr/bin/zstd -q -3`.
pub fn zstd_compress(raw: &[u8]) -> Result<Vec<u8>, ZstdError> {
    run_zstd_pipe(&["-q", DEFAULT_ZSTD_LEVEL, "-c"], raw)
}

/// Decompresses Zstandard-compressed `compressed` bytes using `/usr/bin/zstd -q -d`.
pub fn zstd_decompress(compressed: &[u8]) -> Result<Vec<u8>, ZstdError> {
    run_zstd_pipe(&["-q", "-d", "-c"], compressed)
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
