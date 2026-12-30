//! Bounded public supersedable command/frame generation sink for Tier 1 (`wrela-serve-core`).
//! Complete initialization, disjoint regions, cancellation safety, out-of-order completions,
//! monotonic generations, atomic supersede, secret-free bytes, and explicit telemetry.

use crate::profiles::registry::{ObservableProfileLaw, ProfileKind, VisibilityClass};
use crate::secret::SecretMask;
use std::sync::atomic::{Ordering, compiler_fence};
use wrela_admit::sha256::{Digest, Hasher, sha256};

pub const SUPERSEDABLE_FRAME_DOMAIN: &str = "wrela.interaction.supersedable.frame.v1";

macro_rules! closed_err { ($n:ident { $($v:ident = $t:expr),+ }) => { #[derive(Debug, Clone, Copy, PartialEq, Eq)] #[repr(u8)] pub enum $n { $($v = $t),+ } }; }
closed_err!(SupersedableError { InvalidLaw = 1, CapabilityDenied = 2, LifetimeExpired = 3, InvalidPartition = 4, WorkerOutOfRange = 5, DuplicateSlice = 6, MissingSlice = 7, RegionMismatch = 8, UninitializedOrPadding = 9, SecretBytesForbidden = 10, JoinCancelled = 11, NonMonotonicGeneration = 12, PayloadExceedsBound = 13, NoActiveGeneration = 14 });
use SupersedableError as SErr;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ByteSliceRegion {
    pub start: usize,
    pub end: usize,
}
impl ByteSliceRegion {
    pub const fn len(self) -> usize {
        self.end.saturating_sub(self.start)
    }
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
    pub const fn disjoint(self, o: Self) -> bool {
        self.is_empty() || o.is_empty() || self.end <= o.start || o.end <= self.start
    }
}
pub fn split_balanced_regions(total: usize, workers: usize) -> Result<Vec<ByteSliceRegion>, SErr> {
    if total == 0 || workers == 0 {
        return Err(SErr::InvalidPartition);
    }
    let (base, rem, mut cur) = (total / workers, total % workers, 0usize);
    Ok((0..workers)
        .map(|i| {
            let end = cur + base + usize::from(i < rem);
            let r = ByteSliceRegion { start: cur, end };
            cur = end;
            r
        })
        .collect())
}
pub fn validate_disjoint_cover(total: usize, regions: &[ByteSliceRegion]) -> Result<(), SErr> {
    let mut cur = 0usize;
    for &r in regions {
        if r.start != cur || r.start > r.end || r.end > total {
            return Err(SErr::InvalidPartition);
        }
        cur = r.end;
    }
    (total > 0 && cur == total)
        .then_some(())
        .ok_or(SErr::InvalidPartition)
}
pub fn scrub_public_words_le(words: &[u64], mask: &SecretMask) -> Vec<u8> {
    let f = |(i, &w)| (if mask.is_secret_word(i) { 0u64 } else { w }).to_le_bytes();
    words.iter().enumerate().flat_map(f).collect()
}
fn has_secret_bytes(buf: &[u8], forbidden: &[u64]) -> bool {
    let hit = |&w: &u64| {
        w != 0
            && buf
                .windows(8)
                .any(|x| x == w.to_le_bytes() || x == w.to_be_bytes())
    };
    forbidden.iter().any(hit)
}
fn zeroize_vec(buf: &mut Vec<u8>) {
    buf.fill(0);
    compiler_fence(Ordering::SeqCst);
    buf.clear();
}
fn inc(slot: &mut u64, cond: bool) {
    *slot = slot.saturating_add(u64::from(cond));
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WorkerSliceCompletion {
    pub worker_idx: usize,
    pub generation: u64,
    pub region: ByteSliceRegion,
    pub initialized: bool,
    pub bytes: Vec<u8>,
    pub secret_present: bool,
    pub cancelled: bool,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublishedFrame {
    pub generation: u64,
    pub port_name: String,
    pub payload: Vec<u8>,
    pub payload_sha256: Digest,
    pub frame_digest: Digest,
    pub lifetime_epoch: u64,
    pub copy_bytes: u64,
}
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SupersedableTelemetry {
    pub published_count: u64,
    pub presented_count: u64,
    pub superseded_count: u64,
    pub rejected_count: u64,
    pub cancelled_joins: u64,
    pub stale_slices_ignored: u64,
    pub out_of_order_slices: u64,
    pub copy_bytes_total: u64,
    pub last_published_gen: u64,
    pub has_pending_unpresented: bool,
}
#[derive(Debug, Clone)]
struct InFlightGen {
    gen_id: u64,
    lifetime: (u64, Option<u64>),
    regions: Vec<ByteSliceRegion>,
    slots: Vec<Option<Vec<u8>>>,
}
impl Drop for InFlightGen {
    fn drop(&mut self) {
        self.slots.iter_mut().flatten().for_each(zeroize_vec);
    }
}

#[derive(Debug, Clone)]
pub struct SupersedableFrameSink {
    port: String,
    max_bytes: u64,
    highest_gen: u64,
    active: Option<InFlightGen>,
    last_published: Option<PublishedFrame>,
    pending: Option<PublishedFrame>,
    tel: SupersedableTelemetry,
}
impl SupersedableFrameSink {
    pub fn new(port: &str, law: ObservableProfileLaw) -> Result<Self, SErr> {
        if port.is_empty()
            || law.validate().is_err()
            || law.profile_kind != ProfileKind::Supersedable
            || law.visibility == VisibilityClass::ScopedSecretIsolated
        {
            return Err(SErr::InvalidLaw);
        }
        Ok(Self {
            port: port.into(),
            max_bytes: law.max_payload_bytes,
            highest_gen: 0,
            active: None,
            last_published: None,
            pending: None,
            tel: SupersedableTelemetry::default(),
        })
    }
    fn reject<T>(&mut self, e: SErr) -> Result<T, SErr> {
        inc(&mut self.tel.rejected_count, true);
        Err(e)
    }
    pub fn begin_generation(
        &mut self,
        gen_id: u64,
        total: usize,
        regions: Vec<ByteSliceRegion>,
        cap: bool,
        lifetime: (u64, Option<u64>),
    ) -> Result<(), SErr> {
        let e = if !cap {
            SErr::CapabilityDenied
        } else if gen_id == 0 || gen_id <= self.highest_gen {
            SErr::NonMonotonicGeneration
        } else if total == 0 || (total as u64) > self.max_bytes {
            SErr::PayloadExceedsBound
        } else if let Err(e) = validate_disjoint_cover(total, &regions) {
            e
        } else {
            inc(&mut self.tel.cancelled_joins, self.active.take().is_some());
            self.highest_gen = gen_id;
            self.active = Some(InFlightGen {
                gen_id,
                lifetime,
                slots: vec![None; regions.len()],
                regions,
            });
            return Ok(());
        };
        self.reject(e)
    }
    pub fn submit_slice(&mut self, mut s: WorkerSliceCompletion) -> Result<bool, SErr> {
        let Some(act) = self.active.as_mut().filter(|a| a.gen_id == s.generation) else {
            inc(&mut self.tel.stale_slices_ignored, true);
            zeroize_vec(&mut s.bytes);
            return Ok(false);
        };
        let exp = act.regions.get(s.worker_idx).copied();
        let err = if s.cancelled {
            inc(&mut self.tel.cancelled_joins, true);
            Some(SErr::JoinCancelled)
        } else if exp.is_none() {
            Some(SErr::WorkerOutOfRange)
        } else if act.slots[s.worker_idx].is_some() {
            Some(SErr::DuplicateSlice)
        } else if exp != Some(s.region) {
            Some(SErr::RegionMismatch)
        } else if !s.initialized || s.bytes.len() != s.region.len() {
            Some(SErr::UninitializedOrPadding)
        } else if s.secret_present {
            Some(SErr::SecretBytesForbidden)
        } else {
            None
        };
        if let Some(e) = err {
            zeroize_vec(&mut s.bytes);
            if matches!(e, SErr::JoinCancelled | SErr::SecretBytesForbidden) {
                self.active = None;
            }
            return self.reject(e);
        }
        let ooo = act.slots[..s.worker_idx].iter().any(Option::is_none);
        inc(&mut self.tel.out_of_order_slices, ooo);
        act.slots[s.worker_idx] = Some(s.bytes);
        Ok(act.slots.iter().all(Option::is_some))
    }
    pub fn cancel_active_generation(&mut self) -> bool {
        let had = self.active.take().is_some();
        inc(&mut self.tel.cancelled_joins, had);
        had
    }
    pub fn try_commit_generation(
        &mut self,
        epoch: u64,
        tick: u64,
        forbidden: &[u64],
    ) -> Result<PublishedFrame, SErr> {
        let Some(mut act) = self.active.take() else {
            return self.reject(SErr::NoActiveGeneration);
        };
        if !act.slots.iter().all(Option::is_some) {
            self.active = Some(act);
            return self.reject(SErr::MissingSlice);
        }
        if epoch != act.lifetime.0 || act.lifetime.1.is_some_and(|dl| tick > dl) {
            return self.reject(SErr::LifetimeExpired);
        }
        let total = act.regions.last().map_or(0, |r| r.end);
        let mut payload = Vec::with_capacity(total);
        for mut b in act.slots.iter_mut().filter_map(Option::take) {
            payload.extend_from_slice(&b);
            zeroize_vec(&mut b);
        }
        if has_secret_bytes(&payload, forbidden) {
            zeroize_vec(&mut payload);
            return self.reject(SErr::SecretBytesForbidden);
        }
        let payload_sha256 = sha256(&payload);
        let mut h = Hasher::new();
        h.update_domain(SUPERSEDABLE_FRAME_DOMAIN);
        h.update_len_prefixed(self.port.as_bytes());
        h.update_len_prefixed(&act.gen_id.to_be_bytes());
        h.update_len_prefixed(&epoch.to_be_bytes());
        h.update_len_prefixed(payload_sha256.as_bytes());
        let copy_bytes = (payload.len() as u64).saturating_mul(2);
        let frame = PublishedFrame {
            generation: act.gen_id,
            port_name: self.port.clone(),
            payload,
            payload_sha256,
            frame_digest: h.finalize(),
            lifetime_epoch: epoch,
            copy_bytes,
        };
        let sup = self.pending.replace(frame.clone()).is_some();
        inc(&mut self.tel.superseded_count, sup);
        inc(&mut self.tel.published_count, true);
        self.tel.last_published_gen = frame.generation;
        self.tel.has_pending_unpresented = true;
        self.tel.copy_bytes_total = self.tel.copy_bytes_total.saturating_add(copy_bytes);
        self.last_published = Some(frame.clone());
        Ok(frame)
    }
    pub fn take_pending_for_present(&mut self) -> Option<PublishedFrame> {
        let f = self.pending.take()?;
        inc(&mut self.tel.presented_count, true);
        self.tel.has_pending_unpresented = false;
        Some(f)
    }
    pub fn last_published(&self) -> Option<&PublishedFrame> {
        self.last_published.as_ref()
    }
    pub fn active_generation(&self) -> Option<u64> {
        self.active.as_ref().map(|a| a.gen_id)
    }
    pub fn telemetry(&self) -> SupersedableTelemetry {
        self.tel
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn telemetry_counters_saturate_at_u64_max_without_panic() {
        let law = ObservableProfileLaw::canonical(ProfileKind::Supersedable);
        let mut sink = SupersedableFrameSink::new("sat_frame", law).unwrap();
        sink.tel = SupersedableTelemetry {
            published_count: u64::MAX,
            presented_count: u64::MAX,
            superseded_count: u64::MAX,
            rejected_count: u64::MAX,
            cancelled_joins: u64::MAX,
            stale_slices_ignored: u64::MAX,
            out_of_order_slices: u64::MAX,
            copy_bytes_total: u64::MAX,
            last_published_gen: 0,
            has_pending_unpresented: false,
        };
        let regs = split_balanced_regions(16, 2).unwrap();
        assert_eq!(
            sink.begin_generation(0, 16, regs.clone(), true, (1, None)),
            Err(SErr::NonMonotonicGeneration)
        );
        sink.begin_generation(1, 16, regs.clone(), true, (1, None))
            .unwrap();
        assert!(sink.cancel_active_generation());
        sink.begin_generation(2, 16, regs.clone(), true, (1, None))
            .unwrap();
        assert!(
            !sink
                .submit_slice(WorkerSliceCompletion {
                    worker_idx: 0,
                    generation: 1,
                    region: regs[0],
                    initialized: true,
                    bytes: vec![1; 8],
                    secret_present: false,
                    cancelled: false,
                })
                .unwrap()
        );
        // Out-of-order slice (worker 1 before worker 0) then worker 0
        sink.submit_slice(WorkerSliceCompletion {
            worker_idx: 1,
            generation: 2,
            region: regs[1],
            initialized: true,
            bytes: vec![2; 8],
            secret_present: false,
            cancelled: false,
        })
        .unwrap();
        sink.submit_slice(WorkerSliceCompletion {
            worker_idx: 0,
            generation: 2,
            region: regs[0],
            initialized: true,
            bytes: vec![1; 8],
            secret_present: false,
            cancelled: false,
        })
        .unwrap();
        let _ = sink.try_commit_generation(1, 1, &[]).unwrap();
        // Supersede pending gen 2 with gen 3
        sink.begin_generation(3, 16, regs.clone(), true, (1, None))
            .unwrap();
        sink.submit_slice(WorkerSliceCompletion {
            worker_idx: 0,
            generation: 3,
            region: regs[0],
            initialized: true,
            bytes: vec![3; 8],
            secret_present: false,
            cancelled: false,
        })
        .unwrap();
        sink.submit_slice(WorkerSliceCompletion {
            worker_idx: 1,
            generation: 3,
            region: regs[1],
            initialized: true,
            bytes: vec![4; 8],
            secret_present: false,
            cancelled: false,
        })
        .unwrap();
        let _ = sink.try_commit_generation(1, 2, &[]).unwrap();
        assert!(sink.take_pending_for_present().is_some());

        let tel = sink.telemetry();
        assert_eq!(tel.published_count, u64::MAX);
        assert_eq!(tel.presented_count, u64::MAX);
        assert_eq!(tel.superseded_count, u64::MAX);
        assert_eq!(tel.rejected_count, u64::MAX);
        assert_eq!(tel.cancelled_joins, u64::MAX);
        assert_eq!(tel.stale_slices_ignored, u64::MAX);
        assert_eq!(tel.out_of_order_slices, u64::MAX);
        assert_eq!(tel.copy_bytes_total, u64::MAX);
    }
}
