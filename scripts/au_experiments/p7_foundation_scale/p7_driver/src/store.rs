//! Compact safe-Rust `EvidenceStore` implementations, load-counting wrapper,
//! `/proc/self/status` memory sampler, and nearest-rank ceiling percentile helpers.

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use wrela_admit::evidence::{EvidenceObject, EvidenceStore, GraphLimits, encode_object};
use wrela_admit::sha256::{Digest, sha256};

/// Contiguous byte-slab in-memory evidence store (zero per-object Vec allocation overhead).
#[derive(Default)]
pub struct SlabEvidenceStore {
    bytes: Vec<u8>,
    index: HashMap<Digest, (u64, u32)>,
}

impl SlabEvidenceStore {
    pub fn with_capacity(est_bytes: usize, est_objects: usize) -> Self {
        Self {
            bytes: Vec::with_capacity(est_bytes),
            index: HashMap::with_capacity(est_objects),
        }
    }

    pub fn insert_raw(&mut self, id: Digest, raw: &[u8]) {
        if self.index.contains_key(&id) {
            return;
        }
        let off = self.bytes.len() as u64;
        let len = raw.len() as u32;
        self.bytes.extend_from_slice(raw);
        self.index.insert(id, (off, len));
    }

    pub fn put_object(&mut self, obj: &EvidenceObject, limits: &GraphLimits) -> Digest {
        let raw = encode_object(obj, limits).expect("canonical evidence object encode");
        let id = sha256(&raw);
        self.insert_raw(id, &raw);
        id
    }

    pub fn storage_bytes(&self) -> usize {
        self.bytes.len()
    }

    pub fn object_count(&self) -> usize {
        self.index.len()
    }

    /// Persist this slab to a compact binary file on disk:
    /// `[u64 count][entry: 32-byte digest + u32 len + payload bytes]...`
    pub fn write_to_file(&self, path: &Path) -> Result<usize, String> {
        let f = File::create(path).map_err(|e| format!("create {}: {e}", path.display()))?;
        let mut w = BufWriter::with_capacity(1 << 20, f);
        let count = self.index.len() as u64;
        w.write_all(&count.to_le_bytes())
            .map_err(|e| format!("write count: {e}"))?;
        let mut written = 8usize;
        for (dig, &(off, len)) in &self.index {
            let start = off as usize;
            let end = start + len as usize;
            w.write_all(dig.as_bytes())
                .map_err(|e| format!("write digest: {e}"))?;
            w.write_all(&len.to_le_bytes())
                .map_err(|e| format!("write len: {e}"))?;
            w.write_all(&self.bytes[start..end])
                .map_err(|e| format!("write payload: {e}"))?;
            written += 36 + len as usize;
        }
        w.flush().map_err(|e| format!("flush: {e}"))?;
        Ok(written)
    }

    /// Load a binary slab file from disk into a fresh `SlabEvidenceStore`.
    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        let raw = fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        if raw.len() < 8 {
            return Err("truncated slab header".into());
        }
        let count = u64::from_le_bytes(raw[0..8].try_into().unwrap()) as usize;
        let mut store = Self::with_capacity(raw.len().saturating_sub(count * 36), count);
        let mut pos = 8usize;
        for _ in 0..count {
            if pos + 36 > raw.len() {
                return Err("truncated slab entry header".into());
            }
            let dig = Digest(raw[pos..pos + 32].try_into().unwrap());
            let len = u32::from_le_bytes(raw[pos + 32..pos + 36].try_into().unwrap()) as usize;
            pos += 36;
            if pos + len > raw.len() {
                return Err("truncated slab entry payload".into());
            }
            store.insert_raw(dig, &raw[pos..pos + len]);
            pos += len;
        }
        Ok(store)
    }
}

impl EvidenceStore for SlabEvidenceStore {
    fn load_object(&self, id: Digest) -> Result<Option<Cow<'_, [u8]>>, String> {
        Ok(self.index.get(&id).map(|&(off, len)| {
            let s = off as usize;
            Cow::Borrowed(&self.bytes[s..s + len as usize])
        }))
    }
}

/// Overlay store checking a shard slab first, then a shared library slab.
pub struct LayeredSlabStore<'a> {
    pub primary: &'a SlabEvidenceStore,
    pub shared: &'a SlabEvidenceStore,
}

impl EvidenceStore for LayeredSlabStore<'_> {
    fn load_object(&self, id: Digest) -> Result<Option<Cow<'_, [u8]>>, String> {
        if let Some(hit) = self.primary.load_object(id)? {
            return Ok(Some(hit));
        }
        self.shared.load_object(id)
    }
}

/// Store wrapper that hides specific revoked digests (for testing pure prooflib/supplier
/// revocation against Tier 0A forward closure validation without mutating the base slab).
pub struct RevokingStore<'a, S: EvidenceStore> {
    pub inner: &'a S,
    pub revoked: BTreeSet<Digest>,
}

impl<S: EvidenceStore> EvidenceStore for RevokingStore<'_, S> {
    fn load_object(&self, id: Digest) -> Result<Option<Cow<'_, [u8]>>, String> {
        if self.revoked.contains(&id) {
            return Ok(None);
        }
        self.inner.load_object(id)
    }
}

/// Instrumented `EvidenceStore` wrapper counting exact `load_object` calls and bytes served.
/// Used to verify oversized closures halt BEFORE uncontrolled store work.
pub struct CountingStore<'a, S: EvidenceStore> {
    pub inner: &'a S,
    pub calls: AtomicUsize,
    pub bytes_read: AtomicUsize,
}

impl<'a, S: EvidenceStore> CountingStore<'a, S> {
    pub fn new(inner: &'a S) -> Self {
        Self {
            inner,
            calls: AtomicUsize::new(0),
            bytes_read: AtomicUsize::new(0),
        }
    }

    pub fn load_calls(&self) -> usize {
        self.calls.load(Ordering::Relaxed)
    }

    pub fn total_bytes_read(&self) -> usize {
        self.bytes_read.load(Ordering::Relaxed)
    }
}

impl<S: EvidenceStore> EvidenceStore for CountingStore<'_, S> {
    fn load_object(&self, id: Digest) -> Result<Option<Cow<'_, [u8]>>, String> {
        self.calls.fetch_add(1, Ordering::Relaxed);
        let res = self.inner.load_object(id)?;
        if let Some(ref b) = res {
            self.bytes_read.fetch_add(b.len(), Ordering::Relaxed);
        }
        Ok(res)
    }
}

/// Read current `VmRSS` and peak `VmHWM` in MiB from `/proc/self/status`.
pub fn sample_proc_mem_mib() -> (f64, f64) {
    let Ok(txt) = fs::read_to_string("/proc/self/status") else {
        return (0.0, 0.0);
    };
    let mut rss_kib = 0.0f64;
    let mut hwm_kib = 0.0f64;
    for line in txt.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:")
            && let Some(tok) = rest.split_whitespace().next()
        {
            rss_kib = tok.parse::<f64>().unwrap_or(0.0);
        } else if let Some(rest) = line.strip_prefix("VmHWM:")
            && let Some(tok) = rest.split_whitespace().next()
        {
            hwm_kib = tok.parse::<f64>().unwrap_or(0.0);
        }
    }
    (rss_kib / 1024.0, hwm_kib / 1024.0)
}

/// Exact nearest-rank ceiling percentile (`ceil(p * N) - 1`, 0-indexed).
pub fn nearest_rank_percentile_u64(sorted: &[u64], pct: f64) -> u64 {
    if sorted.is_empty() {
        return 0;
    }
    let n = sorted.len() as f64;
    let rank = (pct * n).ceil() as usize;
    let idx = rank.saturating_sub(1).min(sorted.len() - 1);
    sorted[idx]
}

/// Summary latency stats in microseconds (nearest-rank ceiling p50/p95/p99).
#[derive(Debug, Clone)]
pub struct LatencySummaryUs {
    pub count: usize,
    pub min_us: u64,
    pub median_us: u64,
    pub p95_us: u64,
    pub p99_us: u64,
    pub max_us: u64,
    pub mean_us: f64,
}

pub fn summarize_latencies_us(samples: &mut [u64]) -> LatencySummaryUs {
    samples.sort_unstable();
    let count = samples.len();
    if count == 0 {
        return LatencySummaryUs {
            count: 0,
            min_us: 0,
            median_us: 0,
            p95_us: 0,
            p99_us: 0,
            max_us: 0,
            mean_us: 0.0,
        };
    }
    let sum: u128 = samples.iter().map(|&x| u128::from(x)).sum();
    LatencySummaryUs {
        count,
        min_us: samples[0],
        median_us: nearest_rank_percentile_u64(samples, 0.50),
        p95_us: nearest_rank_percentile_u64(samples, 0.95),
        p99_us: nearest_rank_percentile_u64(samples, 0.99),
        max_us: samples[count - 1],
        mean_us: (sum as f64) / (count as f64),
    }
}
