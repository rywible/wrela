//! Nonblocking bounded best-effort observation sample ring for Tier 1 (`wrela-serve-core`).
//! Guarantees explicit drop accounting under overflow/pause, strict `PublicOnly` secret
//! stripping/redaction, and zero backpressure onto primary durable transitions.

use crate::profiles::registry::{ObservableProfileLaw, ProfileKind, VisibilityClass};
use crate::secret::SecretMask;
use std::collections::VecDeque;

macro_rules! be_enum { ($n:ident { $($v:ident $(($($t:ty),+))? $(= $d:expr)?),+ }) => { #[derive(Debug, Clone, Copy, PartialEq, Eq)] pub enum $n { $($v $(($($t),+))? $(= $d)?),+ } }; }
be_enum!(BestEffortError { InvalidLaw = 1, ZeroCapacity = 2 });
be_enum!(SampleEmitStatus { Enqueued(u64, usize), DroppedOverflow(u64), DroppedPaused(u64), DroppedInvalid(u64), DroppedSecretViolation(u64) });

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicSample {
    pub sample_seq: u64,
    pub port_name: String,
    pub event_seq: u64,
    pub handler_cmd: u64,
    pub public_words: Vec<u64>,
    pub redacted_indices: Vec<usize>,
    pub latency_us: u64,
}
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BestEffortTelemetry {
    pub enqueued_count: u64,
    pub drained_count: u64,
    pub dropped_overflow: u64,
    pub dropped_paused: u64,
    pub dropped_invalid: u64,
    pub dropped_secret: u64,
    pub copied_bytes: u64,
    pub queue_len: usize,
    pub max_queue_len: usize,
    pub capacity: usize,
    pub paused: bool,
}
impl BestEffortTelemetry {
    pub const fn total_dropped(&self) -> u64 {
        self.dropped_overflow + self.dropped_paused + self.dropped_invalid + self.dropped_secret
    }
}
#[derive(Debug, Clone, Copy)]
pub struct SampleInput<'a> {
    pub event_seq: u64,
    pub handler_cmd: u64,
    pub state_words: &'a [u64],
    pub capability_granted: bool,
    pub raw_secret_present: bool,
    pub latency_us: u64,
}
#[derive(Debug, Clone)]
pub struct BestEffortSampleRing {
    port: String,
    max_bytes: u64,
    ring: VecDeque<PublicSample>,
    tel: BestEffortTelemetry,
}
fn bump_drop(slot: &mut u64, f: fn(u64) -> SampleEmitStatus) -> SampleEmitStatus {
    *slot += 1;
    f(*slot)
}
impl BestEffortSampleRing {
    pub fn new(port: &str, law: ObservableProfileLaw, cap: usize) -> Result<Self, BestEffortError> {
        if cap == 0 {
            return Err(BestEffortError::ZeroCapacity);
        } else if port.is_empty()
            || law.validate().is_err()
            || law.profile_kind != ProfileKind::BestEffort
            || law.visibility != VisibilityClass::PublicOnly
        {
            return Err(BestEffortError::InvalidLaw);
        }
        let tel = BestEffortTelemetry {
            capacity: cap,
            ..Default::default()
        };
        Ok(Self {
            port: port.into(),
            max_bytes: law.max_payload_bytes,
            ring: VecDeque::with_capacity(cap),
            tel,
        })
    }
    pub fn set_paused(&mut self, paused: bool) {
        self.tel.paused = paused;
    }
    pub fn try_push_public(
        &mut self,
        inp: SampleInput<'_>,
        mask: &SecretMask,
        forbidden: &[u64],
    ) -> SampleEmitStatus {
        use SampleEmitStatus as S;
        let t = &mut self.tel;
        let (mut public_words, mut redacted_indices, mut leaked) =
            (Vec::new(), Vec::new(), inp.raw_secret_present);
        for (i, &w) in inp.state_words.iter().enumerate() {
            if mask.is_secret_word(i) {
                redacted_indices.push(i);
            } else if w != 0 && forbidden.contains(&w) {
                leaked = true;
            } else {
                public_words.push(w);
            }
        }
        let bytes = (public_words.len() as u64).saturating_mul(8);
        if !inp.capability_granted {
            return bump_drop(&mut t.dropped_invalid, S::DroppedInvalid);
        } else if leaked {
            return bump_drop(&mut t.dropped_secret, S::DroppedSecretViolation);
        } else if bytes > self.max_bytes {
            return bump_drop(&mut t.dropped_invalid, S::DroppedInvalid);
        } else if t.paused {
            return bump_drop(&mut t.dropped_paused, S::DroppedPaused);
        } else if self.ring.len() >= t.capacity {
            return bump_drop(&mut t.dropped_overflow, S::DroppedOverflow);
        }
        t.enqueued_count += 1;
        let (sample_seq, port_name) = (t.enqueued_count, self.port.clone());
        self.ring.push_back(PublicSample {
            sample_seq,
            port_name,
            event_seq: inp.event_seq,
            handler_cmd: inp.handler_cmd,
            public_words,
            redacted_indices,
            latency_us: inp.latency_us,
        });
        t.copied_bytes = t.copied_bytes.saturating_add(bytes);
        t.queue_len = self.ring.len();
        t.max_queue_len = t.max_queue_len.max(t.queue_len);
        S::Enqueued(sample_seq, t.queue_len)
    }
    pub fn try_pop(&mut self) -> Option<PublicSample> {
        let item = (!self.tel.paused)
            .then(|| self.ring.pop_front())
            .flatten()?;
        self.tel.drained_count += 1;
        self.tel.queue_len = self.ring.len();
        Some(item)
    }
    pub fn drain_up_to(&mut self, max: usize) -> Vec<PublicSample> {
        (0..max).map_while(|_| self.try_pop()).collect()
    }
    pub fn telemetry(&self) -> BestEffortTelemetry {
        self.tel
    }
}
