//! Durable interaction profile (`Observe -> Transition -> Commit -> Interact`) composing G4
//! `ServeCoreRuntime`, `OutboxWal`, `0600` secrets, and `ResidentDeltaStore`.
use super::registry::*;
use crate::resident::*;
use crate::{CapabilityManifest as Caps, EffectDispatcher, outbox::DispatchedEffect};
use std::sync::{Arc, Mutex};
use wrela_admit::elf::EffectRecord;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};
use {
    BoundaryObs as Obs, BoundaryPhase as Bp, MixedDecisionOutcome as Mdo,
    MixedTransitionRequest as Mtr, ObservableProfileLaw as Law, ProfileKind as Pk,
};
pub const DURABLE_EFFECT_ID_DOMAIN: &str = "wrela.interaction.durable.effect_id.v1";
pub const DURABLE_DEDUP_KEY_DOMAIN: &str = "wrela.interaction.durable.dedup_key.v1";
pub const DURABLE_PAYLOAD_DIGEST_DOMAIN: &str = "wrela.interaction.durable.payload.v1";
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReceiverOutcome {
    Applied,
    DuplicateAcked,
    Ambiguous,
    Unavailable,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DedupAssumption {
    UniqueEffectId,
    UniquePayloadArg(String, usize),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DurableEffectIdentity {
    pub commit_seq: u64,
    pub effect_index: usize,
    pub payload_digest: Digest,
    pub effect_id: Digest,
    pub dedup_key: Digest,
}
/// Correlated delivery record: `(identity, outcome, acked_in_outbox)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeliveryRecord(pub DurableEffectIdentity, pub ReceiverOutcome, pub bool);
pub type DurableIds = Vec<DurableEffectIdentity>;
pub type Deliveries = Vec<DeliveryRecord>;
pub type ResidentTx = (u64, u64, Vec<ProposedEffect>, bool);
type Store = ResidentDeltaStore;
type Drops = Vec<DroppedOptionalEffect>;
type MixOk = (u64, Vec<ProposedEffect>, Drops, &'static [Bp]);
type MixErr = (u64, String, &'static [Bp]);
type ResOut = Result<ResidentDeltaOutcome, String>;
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResidentDeltaOutcome {
    Committed(DeltaAppendReport, DurableIds, Drops, &'static [Bp]),
    Rejected(u64, String, &'static [Bp]),
}
pub trait DurableReceiver: Send {
    fn has_port(&self, port: &str) -> bool;
    fn deliver(&mut self, id: &DurableEffectIdentity, eff: &DispatchedEffect) -> ReceiverOutcome;
}
fn hdom(dom: &str, lp: &[u8], raw: &[&[u8]], words: &[u64]) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(dom);
    raw.iter().for_each(|b| h.update(b));
    (!lp.is_empty()).then(|| h.update_len_prefixed(lp));
    words.iter().for_each(|w| h.update(&w.to_be_bytes()));
    h.finalize()
}
fn dur_law(r: &ProfileRegistry, p: &str) -> Option<Law> {
    r.get(p)
        .and_then(|d| (d.law.profile_kind == Pk::Durable).then_some(d.law))
}
impl DurableEffectIdentity {
    pub fn derive(bid: BehaviorId, eff: &DispatchedEffect, dedup: &DedupAssumption) -> Self {
        let r = eff.redacted_public_copy(0);
        let (b, a, m) = (bid.0.as_bytes(), &r.args, r.secret_arg_mask);
        let (tb, lb) = (r.tag.to_be_bytes(), (a.len() as u64).to_be_bytes());
        let pd = hdom(DURABLE_PAYLOAD_DIGEST_DOMAIN, &[], &[&[m], &tb, &lb], a);
        let (d2, d3) = (DURABLE_EFFECT_ID_DOMAIN, DURABLE_DEDUP_KEY_DOMAIN);
        let p = r.port.as_bytes();
        let eid = hdom(d2, p, &[b, pd.as_bytes()], &[r.seq, r.index as u64, r.tag]);
        let pub_a = |i: usize| i < a.len() && (i >= 8 || ((m >> i) & 1) == 0);
        let dk = match dedup {
            DedupAssumption::UniquePayloadArg(pt, i) if *pt == r.port && pub_a(*i) => {
                hdom(d3, p, &[b], &[*i as u64, a[*i]])
            }
            _ => eid,
        };
        Self {
            commit_seq: r.seq,
            effect_index: r.index,
            payload_digest: pd,
            effect_id: eid,
            dedup_key: dk,
        }
    }
}
/// Bridges G4 `ServeCoreRuntime` (`EffectDispatcher`) and `ResidentDeltaStore` to
/// `profiles::registry` validation and idempotent receiver correlation without a second authority.
pub struct DurableProfileDispatcher<R: DurableReceiver> {
    pub behavior_id: BehaviorId,
    pub owner_epoch: u64,
    pub registry: ProfileRegistry,
    pub dedup: DedupAssumption,
    pub obs: Arc<Mutex<Obs>>,
    pub deliveries: Arc<Mutex<Deliveries>>,
    pub receiver: R,
}
impl<R: DurableReceiver> DurableProfileDispatcher<R> {
    fn mix(&self, c: &Caps, x: (u64, u64, bool), e: Vec<ProposedEffect>) -> Result<MixOk, MixErr> {
        let obs = self.obs.lock().ok().map(|g| *g).filter(|o| {
            o.authority_valid && o.owner_epoch == self.owner_epoch && o.owner_epoch == x.0
        });
        let Some(obs) = obs else {
            return Err((x.1, "invalid authority/epoch".into(), &[Bp::Observe]));
        };
        let req = Mtr {
            pre_state: vec![],
            prev_seq: x.1,
            obs,
            business_accepted: true,
            candidate_post_state: vec![],
            proposed_effects: e,
            optional_sink_ready: x.2,
        };
        let (q, em, dr, ph) = match validate_mixed_transition(&self.registry, c, &req) {
            Mdo::AtomicRejected {
                commit_seq: q,
                reason: r,
                phases: p,
                ..
            } => return Err((q, r, p)),
            Mdo::Committed {
                commit_seq: q,
                emitted_effects: e,
                dropped_optional: d,
                phases: p,
                ..
            } => (q, e, d, p),
        };
        let no_rx = |p: &str| dur_law(&self.registry, p).is_some() && !self.receiver.has_port(p);
        if let Some(m) = em.iter().find(|e| no_rx(&e.port_name)) {
            let r = format!("missing receiver '{}'", m.port_name);
            return Err((x.1, r, &[Bp::Observe, Bp::Transition]));
        }
        Ok((q, em, dr, ph))
    }
    fn send_one(&mut self, bid: BehaviorId, eff: &DispatchedEffect) -> DeliveryRecord {
        use ReceiverOutcome as Ro;
        let r = eff.redacted_public_copy(0);
        let id = DurableEffectIdentity::derive(bid, &r, &self.dedup);
        let out = self.receiver.deliver(&id, &r);
        let rec = DeliveryRecord(id, out, matches!(out, Ro::Applied | Ro::DuplicateAcked));
        if let Ok(mut g) = self.deliveries.lock() {
            g.push(rec.clone());
        }
        rec
    }
    pub fn commit_resident_delta(&self, s: &mut Store, c: &Caps, tx: ResidentTx) -> ResOut {
        let (b, (k, v, effs, opt)) = (s.binding().clone(), tx);
        let (seq, em, dr, ph) = match self.mix(c, (b.epoch, s.active_seq(), opt), effs) {
            Ok(ok) => ok,
            Err((q, r, p)) => return Ok(ResidentDeltaOutcome::Rejected(q, r, p)),
        };
        let (mut durs, mut ids, bid) = (Vec::new(), Vec::new(), b.behavior_id);
        for e in em {
            if dur_law(&self.registry, &e.port_name).is_none() {
                continue;
            }
            let a = [e.record.arg0, e.record.arg1, e.record.arg2];
            let args = a[..((e.payload_bytes as usize) / 8).min(3)].to_vec();
            let de = DispatchedEffect {
                seq,
                index: durs.len(),
                tag: e.record.tag,
                port: e.port_name,
                args,
                secret_arg_mask: 0,
            };
            ids.push(DurableEffectIdentity::derive(bid, &de, &self.dedup));
            durs.push(de);
        }
        let ep = u32::try_from(b.epoch).map_err(|_| "epoch u32 overflow")?;
        let sq = u32::try_from(seq).map_err(|_| "seq u32 overflow")?;
        let d = encode_canonical_map_delta(b.schema_version, ep, sq, k, v).to_vec();
        let res = s.append_delta(k, Some(v), s.get(k), d, durs);
        let rep = res.map_err(|e| e.to_string())?;
        Ok(ResidentDeltaOutcome::Committed(rep, ids, dr, ph))
    }
    pub fn dispatch_resident_outbox(&mut self, s: &mut Store) -> Result<Deliveries, String> {
        let (bid, mut out) = (s.binding().behavior_id, Vec::new());
        for entry in s.pending_outbox().to_vec() {
            for e in &entry.effects {
                out.push(self.send_one(bid, e));
                if !out.last().is_some_and(|r| r.2) {
                    return Ok(out);
                }
            }
            s.ack_outbox_seq(entry.seq).map_err(|e| e.to_string())?;
        }
        Ok(out)
    }
}
impl<R: DurableReceiver> EffectDispatcher for DurableProfileDispatcher<R> {
    fn is_empty(&self) -> bool {
        false
    }
    fn has_adapter_for_port(&self, p: &str) -> bool {
        dur_law(&self.registry, p).is_some() && self.receiver.has_port(p)
    }
    fn preflight_all(&self, effs: &[DispatchedEffect], c: &Caps) -> Result<(), (String, String)> {
        let dur = Law::canonical(Pk::Durable);
        let vis = |p: &str| dur_law(&self.registry, p).map_or(dur.visibility, |l| l.visibility);
        let mut prop = Vec::with_capacity(effs.len());
        for (i, e) in effs.iter().enumerate() {
            let (r, mut exp) = (e.redacted_public_copy(0), dur);
            let a = |k| r.args.get(k).copied().unwrap_or(0);
            exp.visibility = if r.secret_arg_mask == 0 {
                vis(&r.port)
            } else {
                dur.visibility
            };
            let record = EffectRecord {
                tag: r.tag,
                arg0: a(0),
                arg1: a(1),
                arg2: a(2),
            };
            prop.push(ProposedEffect {
                effect_id: i as u64,
                port_name: r.port,
                record,
                payload_bytes: (r.args.len() * 8) as u64,
                initialized: true,
                epoch_deadline: None,
                secret_present: false,
                expected_law: Some(exp),
            });
        }
        let prev = effs.first().map_or(0, |e| e.seq.saturating_sub(1));
        let p = effs.first().map_or("__durable__", |e| &e.port);
        self.mix(c, (self.owner_epoch, prev, true), prop)
            .map_err(|(_, r, _)| (p.into(), r))?;
        Ok(())
    }
    fn dispatch_single(&mut self, effect: &DispatchedEffect) -> Result<(), String> {
        let r = self.send_one(self.behavior_id, effect);
        r.2.then_some(())
            .ok_or_else(|| format!("durable {:?} {}", r.1, r.0.effect_id))
    }
}
