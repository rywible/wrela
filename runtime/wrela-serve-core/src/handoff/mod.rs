//! Tier 1 secret-free bounded handoff cut descriptor & replayable decision record (AU-H1).
use std::collections::BTreeSet;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, Hasher};

pub const HANDOFF_CUT_FORMAT: &str = "wrela.handoff.cut.v1";
pub const HANDOFF_DECISION_FORMAT: &str = "wrela.handoff.decision.v1";
pub const HANDOFF_CUT_DOMAIN: &str = "wrela.handoff.cut.digest.v1";
pub const HANDOFF_DECISION_DOMAIN: &str = "wrela.handoff.decision.digest.v1";
pub const MAX_OBLIGATION_KINDS: usize = 16;
pub const MAX_REASON_BYTES: usize = 256;
const ZERO: Digest = Digest([0u8; 32]);
const SECRET_KEYS: &str = "secret_payload secret_words raw_secret private_state secret_bytes";
const DEC_KEYS: &str =
    "format cut_digest cut_class owner_epoch owner_seq status max_steps reason record_digest";

trait JVal: Sized {
    fn to_j(&self) -> JsonValue;
    fn from_j(v: &JsonValue, k: &str) -> Result<Self, String>;
}
macro_rules! jval_impl {
    ($($t:ty => |$s:ident| $to:expr, |$v:ident, $k:ident| $fr:expr);+ $(;)?) => {
        $(impl JVal for $t {
            fn to_j(&self) -> JsonValue { let $s = self; $to }
            fn from_j($v: &JsonValue, $k: &str) -> Result<Self, String> { $fr }
        })+
    };
}
jval_impl!(
    Digest => |s| JsonValue::Str(s.to_hex()),
        |v, k| Digest::from_hex(v.req_str(k)?).map_err(|e| format!("invalid digest '{k}': {e}"));
    u64 => |s| JsonValue::Uint(*s), |v, k| v.req_u64(k);
    u32 => |s| JsonValue::Uint((*s).into()),
        |v, k| u32::try_from(v.req_u64(k)?).map_err(|_| format!("u32 overflow '{k}'"));
    bool => |s| JsonValue::Bool(*s), |v, k| v.req_bool(k);
    Vec<String> => |s| { let mut c = s.clone(); c.sort(); JsonValue::Array(c.into_iter().map(JsonValue::Str).collect()) },
        |v, k| { let a = v.req_array(k)?; deny(a.len() > MAX_OBLIGATION_KINDS, "too many obligation kinds")?;
            a.iter().map(|x| x.as_str().map(str::to_string).ok_or_else(|| format!("'{k}' str"))).collect() };
);
impl<T: JVal> JVal for Option<T> {
    fn to_j(&self) -> JsonValue {
        self.as_ref().map_or(JsonValue::Null, JVal::to_j)
    }
    fn from_j(v: &JsonValue, k: &str) -> Result<Self, String> {
        match v.get(k) {
            None => Err(format!("missing field '{k}'")),
            Some(JsonValue::Null) => Ok(None),
            Some(_) => T::from_j(v, k).map(Some),
        }
    }
}
macro_rules! str_enum {
    ($n:ident { $($v:ident => $s:literal),+ $(,)? }) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $n { $($v),+ }
        impl $n {
            pub const fn as_str(self) -> &'static str { match self { $(Self::$v => $s),+ } }
            pub fn parse(s: &str) -> Result<Self, String> {
                match s { $($s => Ok(Self::$v),)+ _ => Err(format!("unknown {} '{s}'", stringify!($n))) }
            }
        }
        impl JVal for $n {
            fn to_j(&self) -> JsonValue { self.as_str().into() }
            fn from_j(v: &JsonValue, k: &str) -> Result<Self, String> { Self::parse(v.req_str(k)?) }
        }
    };
}
str_enum!(CutClass {
    Stateless => "stateless", Quiescent => "quiescent", Checkpoint => "checkpoint",
    ReprChanging => "repr_changing", OutstandingEffect => "outstanding_effect",
    LeaseConcurrent => "lease_concurrent", ProbabilisticSecret => "probabilistic_secret",
    Distributed => "distributed",
});
str_enum!(TransferMode {
    CodeOnly => "code_only", Direct => "direct", Canonical => "canonical", Incremental => "incremental",
});
impl CutClass {
    pub const fn support_status(self, mode: TransferMode) -> Result<(), &'static str> {
        match (self, mode) {
            (Self::Distributed, _) => Err("distributed consensus cuts are unsupported"),
            (Self::Stateless | Self::Quiescent | Self::Checkpoint, _) => Ok(()),
            (_, TransferMode::CodeOnly) => Err("cut class requires explicit transfer proof"),
            _ => Ok(()),
        }
    }
}
macro_rules! pub_structs {
    ($($n:ident { $($f:ident : $t:ty),+ $(,)? });+ $(;)?) => {
        $(#[derive(Debug, Clone, PartialEq, Eq)] pub struct $n { $(pub $f: $t,)+ })+
    };
}
macro_rules! json_cut_struct {
    ($name:ident, $fmt:expr, $dom:expr, { $($f:ident : $t:ty),+ $(,)? }) => {
        pub_structs!($name { $($f: $t,)+ });
        impl $name {
            pub fn to_json(&self) -> JsonValue {
                JsonValue::object(vec![("format", $fmt.into()), $((stringify!($f), self.$f.to_j()),)+])
            }
            pub fn to_canonical_bytes(&self) -> Vec<u8> { self.to_json().to_canonical_string().into_bytes() }
            pub fn canonical_digest(&self) -> Digest { hash_dom($dom, &self.to_canonical_bytes()) }
            pub fn from_json(v: &JsonValue) -> Result<Self, String> {
                check_obj(v, &["format", $(stringify!($f),)+], $fmt)?;
                Ok(Self { $($f: <$t as JVal>::from_j(v, stringify!($f))?,)+ })
            }
        }
    };
}
json_cut_struct!(CutDescriptor, HANDOFF_CUT_FORMAT, HANDOFF_CUT_DOMAIN, {
    old_realization: Digest, new_realization: Digest, old_root: Digest, new_root: Digest,
    cut_class: CutClass, transfer_mode: TransferMode, schema_digest: Digest,
    public_snapshot_digest: Digest, owner_epoch: u64, owner_seq: u64, owner_fenced: bool,
    pending_calls: u32, pending_outbox: u32, obligations_digest: Digest,
    obligation_kinds: Vec<String>, remaining_deadline_ticks: Option<u64>,
    clock_entropy_policy_digest: Digest, secret_blob_hash: Option<Digest>,
});
pub_structs!(
    CutValidationPolicy {
        known_schema_digests: Vec<Digest>, required_obligation_kinds: Vec<String>,
        min_owner_epoch: u64, allow_pending_drain: bool, max_drain_steps: u32,
        min_remaining_deadline_ticks: u64, secret_canaries: Vec<u64>,
    };
    HandoffDecisionRecord {
        cut_digest: Digest, cut_class: CutClass, owner_epoch: u64, owner_seq: u64,
        decision: HandoffDecision, record_digest: Digest,
    };
);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HandoffDecision {
    Eligible,
    DrainRequired { max_steps: u32 },
    Refused { reason: String },
}
impl HandoffDecisionRecord {
    fn body(&self, dig: Option<Digest>) -> JsonValue {
        use HandoffDecision::*;
        let (st, k2) = match &self.decision {
            Eligible => ("eligible", None),
            DrainRequired { max_steps: m } => ("drain_required", Some(("max_steps", m.to_j()))),
            Refused { reason: r } => ("refused", Some(("reason", r.as_str().into()))),
        };
        let mut f = vec![
            ("format", HANDOFF_DECISION_FORMAT.into()),
            ("cut_digest", self.cut_digest.to_j()),
            ("cut_class", self.cut_class.to_j()),
            ("owner_epoch", self.owner_epoch.to_j()),
            ("owner_seq", self.owner_seq.to_j()),
            ("status", st.into()),
        ];
        f.extend(
            k2.into_iter()
                .chain(dig.map(|d| ("record_digest", d.to_j()))),
        );
        JsonValue::object(f)
    }
    pub fn compute_digest(&self) -> Digest {
        let s = self.body(None).to_canonical_string();
        hash_dom(HANDOFF_DECISION_DOMAIN, s.as_bytes())
    }
    pub fn to_json(&self) -> JsonValue {
        self.body(Some(self.record_digest))
    }
    pub fn to_canonical_bytes(&self) -> Vec<u8> {
        self.to_json().to_canonical_string().into_bytes()
    }
    pub fn from_json(v: &JsonValue) -> Result<Self, String> {
        use HandoffDecision::*;
        let ks: Vec<&str> = DEC_KEYS.split_whitespace().collect();
        check_obj(v, &ks, HANDOFF_DECISION_FORMAT)?;
        let (hm, hr) = (v.get("max_steps").is_some(), v.get("reason").is_some());
        let decision = match v.req_str("status")? {
            "eligible" if !hm && !hr => Eligible,
            "drain_required" if !hr => {
                let m = u32::from_j(v, "max_steps")?;
                deny(m == 0, "zero max_steps")?;
                DrainRequired { max_steps: m }
            }
            "refused" if !hm => {
                let s = v.req_str("reason")?;
                deny(s.is_empty() || s.len() > MAX_REASON_BYTES, "invalid reason")?;
                Refused { reason: s.into() }
            }
            s => return Err(format!("invalid status/fields '{s}'")),
        };
        let r = Self {
            cut_digest: Digest::from_j(v, "cut_digest")?,
            cut_class: CutClass::from_j(v, "cut_class")?,
            owner_epoch: u64::from_j(v, "owner_epoch")?,
            owner_seq: u64::from_j(v, "owner_seq")?,
            decision,
            record_digest: Digest::from_j(v, "record_digest")?,
        };
        deny(r.cut_digest == ZERO, "zero cut_digest")?;
        deny(r.record_digest != r.compute_digest(), "digest mismatch")?;
        Ok(r)
    }
    pub fn parse_verified(raw: &str, canaries: &[u64]) -> Result<Self, String> {
        assert_secret_canary_free(raw.as_bytes(), canaries)?;
        let rec = Self::from_json(&parse_json(raw).map_err(|e| e.to_string())?)?;
        assert_secret_canary_free(&rec.to_canonical_bytes(), canaries)?;
        Ok(rec)
    }
}

pub fn validate_cut_descriptor(
    d: &CutDescriptor,
    p: &CutValidationPolicy,
) -> HandoffDecisionRecord {
    let dec = eval_cut(d, p).unwrap_or_else(|reason| HandoffDecision::Refused { reason });
    let mut r = HandoffDecisionRecord {
        cut_digest: d.canonical_digest(),
        cut_class: d.cut_class,
        owner_epoch: d.owner_epoch,
        owner_seq: d.owner_seq,
        decision: dec,
        record_digest: ZERO,
    };
    r.record_digest = r.compute_digest();
    r
}
fn eval_cut(d: &CutDescriptor, p: &CutValidationPolicy) -> Result<HandoffDecision, String> {
    use {CutClass::*, HandoffDecision::*};
    let sc = assert_secret_canary_free(&d.to_canonical_bytes(), &p.secret_canaries);
    sc.map_err(|_| "confidential_data_forbidden".to_string())?;
    let (mut seen, ks) = (BTreeSet::new(), &d.obligation_kinds);
    let mut bad_k = ks.len() > MAX_OBLIGATION_KINDS;
    for k in ks {
        bad_k |= k.is_empty() || k.len() > 64 || !k.is_ascii() || !seen.insert(k.as_str());
    }
    deny(bad_k, "invalid_obligation_kinds")?;
    let z = |x| x == ZERO;
    let z1 = z(d.old_realization) || z(d.new_realization) || z(d.old_root) || z(d.new_root);
    let z2 = z(d.schema_digest) || z(d.public_snapshot_digest) || z(d.clock_entropy_policy_digest);
    deny(z1 || z2, "zero_mandatory_digest")?;
    let sup = d.cut_class.support_status(d.transfer_mode);
    sup.map_err(|m| format!("unsupported_cut_class: {m}"))?;
    let sch = &p.known_schema_digests;
    deny(
        sch.is_empty() || !sch.contains(&d.schema_digest),
        "unknown_schema",
    )?;
    deny(!d.owner_fenced, "unfenced_owner")?;
    deny(d.owner_epoch < p.min_owner_epoch, "epoch_regression")?;
    for req in &p.required_obligation_kinds {
        if !seen.contains(req.as_str()) {
            return Err(format!("missing_required_obligation: {req}"));
        }
    }
    let (c, m) = (d.cut_class, d.transfer_mode);
    let (rem, sec) = (d.remaining_deadline_ticks, d.secret_blob_hash);
    let psum = d.pending_calls.checked_add(d.pending_outbox);
    let pend = psum.ok_or("pending_count_overflow")?;
    let need_out = c == OutstandingEffect || pend > 0;
    let need_l = c == LeaseConcurrent || seen.contains("lease_deadline") || rem.is_some();
    let need_s = c == ProbabilisticSecret || seen.contains("secret_blob_hash") || sec.is_some();
    let bad_m = m == TransferMode::CodeOnly && (need_out || need_l || need_s);
    let no_dig = (need_out || need_l || need_s || !ks.is_empty()) && z(d.obligations_digest);
    let no_out = need_out && !seen.contains("pending_outbox");
    let low_t = rem.is_some_and(|r| r == 0 || r < p.min_remaining_deadline_ticks);
    deny(bad_m, "unsupported_cut_class: explicit transfer required")?;
    deny(no_dig, "missing_obligations_digest")?;
    deny(no_out, "missing_required_obligation: pending_outbox")?;
    deny(need_s && sec.is_none_or(z), "missing_secret_commitment")?;
    deny(need_l && rem.is_none(), "missing_lease_deadline")?;
    deny(low_t, "deadline_exhausted_or_below_minimum")?;
    match pend {
        0 => Ok(Eligible),
        n if p.allow_pending_drain && n <= p.max_drain_steps => Ok(DrainRequired { max_steps: n }),
        _ => Err("pending_obligations_exceed_drain_policy".into()),
    }
}

pub fn assert_secret_canary_free(bytes: &[u8], canaries: &[u64]) -> Result<(), String> {
    let txt = std::str::from_utf8(bytes).map_err(|_| "non-UTF8 handoff record")?;
    let lo = txt.to_ascii_lowercase();
    let bad = SECRET_KEYS.split_whitespace().any(|k| lo.contains(k));
    deny(bad, "forbidden secret field")?;
    let hit = |&c| crate::checkpoint::contains_forbidden_u64_canary(txt, c);
    deny(canaries.iter().any(hit), "raw secret canary detected")
}
fn check_obj(v: &JsonValue, allowed: &[&str], fmt: &str) -> Result<(), String> {
    for (k, _) in v.as_object().ok_or("expected JSON object")? {
        let kl = k.to_ascii_lowercase();
        let sec = SECRET_KEYS.split_whitespace().any(|s| s == kl);
        deny(sec, "forbidden secret key")?;
        deny(!allowed.contains(&k.as_str()), "unknown key")?;
    }
    deny(v.req_str("format")? != fmt, "unsupported format")
}
fn deny(cond: bool, msg: &str) -> Result<(), String> {
    if cond { Err(msg.into()) } else { Ok(()) }
}
fn hash_dom(dom: &str, body: &[u8]) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(dom);
    h.update_len_prefixed(body);
    h.finalize()
}
