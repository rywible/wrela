//! Zstandard compression/decompression helper re-exported from `wrela_admit::cas` plus
//! bounded-output decompression for policy/tooling callers.

use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

pub use wrela_admit::cas::{
    DEFAULT_ZSTD_TIMEOUT, MAX_ZSTD_OUTPUT_BYTES, ZSTD_MAGIC, find_zstd_bin, is_zstd_bytes,
    maybe_decompress_zstd, zstd_compress, zstd_decompress,
};

pub const DEFAULT_ZSTD_LEVEL: &str = "-3";

/// Decompresses Zstandard-compressed bytes with an explicit maximum output cap.
pub fn zstd_decompress_bounded(compressed: &[u8], max_output_bytes: usize) -> Result<Vec<u8>, String> {
    let bin = find_zstd_bin()?;
    let mut child = Command::new(&bin)
        .env_clear()
        .args(["-q", "-d", "-c"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn '{}': {e}", bin.display()))?;
    let mut sin = child.stdin.take().ok_or("missing zstd stdin")?;
    let mut sout = child.stdout.take().ok_or("missing zstd stdout")?;
    let serr = child.stderr.take().ok_or("missing zstd stderr")?;
    let (lim, abort) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicBool::new(false)));
    let (wr, or, er, sr) = thread::scope(|s| {
        let ab = Arc::clone(&abort);
        let w = s.spawn(move || -> std::io::Result<()> {
            let mut off = 0usize;
            while off < compressed.len() && !ab.load(Ordering::Relaxed) {
                match sin.write(&compressed[off..(off + 65536).min(compressed.len())]) {
                    Ok(0) => return Err(std::io::Error::new(std::io::ErrorKind::WriteZero, "short write")),
                    Ok(n) => off += n,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(())
        });
        let (lo, ao) = (Arc::clone(&lim), Arc::clone(&abort));
        let o = s.spawn(move || -> std::io::Result<Vec<u8>> {
            let (mut buf, mut ch) = (Vec::new(), [0u8; 8192]);
            loop {
                match sout.read(&mut ch) {
                    Ok(0) => break,
                    Ok(n) => {
                        if buf.len().saturating_add(n) > max_output_bytes {
                            lo.store(true, Ordering::Release);
                            ao.store(true, Ordering::Release);
                            return Ok(buf);
                        }
                        buf.extend_from_slice(&ch[..n]);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(buf)
        });
        let e = s.spawn(move || { let mut b = Vec::new(); let _ = serr.take(65536).read_to_end(&mut b); b });
        let start = Instant::now();
        let st = loop {
            if lim.load(Ordering::Acquire) {
                let _ = child.kill(); let _ = child.wait();
                break Err(format!("zstd output exceeded maximum allowed byte cap ({max_output_bytes} bytes)"));
            }
            match child.try_wait() {
                Ok(Some(st)) => break Ok(st),
                Ok(None) if start.elapsed() >= DEFAULT_ZSTD_TIMEOUT => {
                    abort.store(true, Ordering::Release);
                    let _ = child.kill(); let _ = child.wait();
                    break Err("zstd timed out".into());
                }
                Ok(None) => thread::sleep(Duration::from_millis(2)),
                Err(err) => {
                    abort.store(true, Ordering::Release);
                    let _ = child.kill(); let _ = child.wait();
                    break Err(err.to_string());
                }
            }
        };
        (w.join().unwrap_or(Ok(())), o.join().unwrap_or(Ok(Vec::new())), e.join().unwrap_or_default(), st)
    });
    if lim.load(Ordering::Acquire) {
        return Err(format!("zstd output exceeded maximum allowed byte cap ({max_output_bytes} bytes)"));
    }
    let st = sr?;
    if !st.success() {
        return Err(format!("zstd failed ({:?}): {}", st.code(), String::from_utf8_lossy(&er).trim()));
    }
    if let Err(err) = wr && err.kind() != std::io::ErrorKind::BrokenPipe {
        return Err(format!("zstd write failed: {err}"));
    }
    or.map_err(|e| format!("zstd read failed: {e}"))
}
