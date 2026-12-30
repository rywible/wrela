//! Durable interaction profile (`Observe -> Transition -> Commit -> Interact`) over G4 Tier 1.
use super::registry::{
    BoundaryObs as Obs, BoundaryPhase as Bp, MixedDecisionOutcome as Mdo,
    MixedTransitionRequest as Mtr, ObservableProfileLaw as Law, ProfileKind as Pk, *,
};
use crate::{CapabilityManifest as Caps, EffectDispatcher, outbox::DispatchedEffect, resident::*};
use std::sync::{Arc, Mutex};
use wrela_admit::elf::EffectRecord;
use wrela_admit::sha256::{BehaviorId, Digest, Hasher};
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
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeliveryRecord(pub DurableEffectIdentity, pub ReceiverOutcome, pub bool);
pub type DurableIds = Vec<DurableEffectIdentity>;
pub type Deliveries = Vec<DeliveryRecord>;
pub type ResidentTx = (u64, u64, Vec<ProposedEffect>, bool);
type Store = ResidentDeltaStore;
type Drops = Vec<DroppedOptionalEffect>;
type Pe = ProposedEffect;
type MixOk = (u64, Vec<Pe>, Drops, &'static [Bp]);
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
    let l = r.get(p)?.law;
    (l.profile_kind == Pk::Durable).then_some(l)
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
    fn auth(&self, bid: BehaviorId, ep: u64) -> Result<Obs, String> {
        let o = *self.obs.lock().map_err(|_| "invalid authority/epoch")?;
        let ok = bid == self.behavior_id && o.authority_valid && o.owner_epoch == ep;
        (ok && ep == self.owner_epoch)
            .then_some(o)
            .ok_or_else(|| "invalid authority/epoch/behavior".into())
    }
    fn mix(&self, c: &Caps, x: (BehaviorId, u64, u64, bool), e: Vec<Pe>) -> Result<MixOk, MixErr> {
        let e_obs = |r| (x.2, r, &[Bp::Observe][..]);
        let obs = self.auth(x.0, x.1).map_err(e_obs)?;
        let req = Mtr {
            pre_state: vec![],
            prev_seq: x.2,
            obs,
            business_accepted: true,
            candidate_post_state: vec![],
            proposed_effects: e,
            optional_sink_ready: x.3,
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
        let bad = |e: &Pe| e.secret_present || !self.has_adapter_for_port(&e.port_name);
        if let Some(e) = em.iter().find(|e| bad(e)) {
            let k = ["missing durable", "secret"][usize::from(e.secret_present)];
            let r = format!("{k} '{}'", e.port_name);
            return Err((x.2, r, &[Bp::Observe, Bp::Transition]));
        }
        Ok((q, em, dr, ph))
    }
    fn send_one(&mut self, bid: BehaviorId, eff: &DispatchedEffect) -> DeliveryRecord {
        use ReceiverOutcome as Ro;
        let r = eff.redacted_public_copy(0);
        let id = DurableEffectIdentity::derive(bid, &r, &self.dedup);
        let out = self.receiver.deliver(&id, &r);
        let rec = DeliveryRecord(id, out, matches!(out, Ro::Applied | Ro::DuplicateAcked));
        let _ = self.deliveries.lock().map(|mut g| g.push(rec.clone()));
        rec
    }
    pub fn commit_resident_delta(&self, s: &mut Store, c: &Caps, tx: ResidentTx) -> ResOut {
        let (b, prev, (k, v, effs, _opt)) = (s.binding().clone(), s.active_seq(), tx);
        let (seq, em, dr, ph) = match self.mix(c, (b.behavior_id, b.epoch, prev, false), effs) {
            Ok(ok) => ok,
            Err((q, r, p)) => return Ok(ResidentDeltaOutcome::Rejected(q, r, p)),
        };
        let (mut durs, mut ids, bid) = (Vec::new(), Vec::new(), b.behavior_id);
        for (index, e) in em.into_iter().enumerate() {
            let a = [e.record.arg0, e.record.arg1, e.record.arg2];
            let args = a[..(e.payload_bytes as usize).div_ceil(8).min(3)].to_vec();
            let de = DispatchedEffect {
                seq,
                index,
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
        let rep = s.append_delta(k, Some(v), s.get(k), d, durs);
        let rep = rep.map_err(|e| e.to_string())?;
        Ok(ResidentDeltaOutcome::Committed(rep, ids, dr, ph))
    }
    pub fn dispatch_resident_outbox(&mut self, s: &mut Store) -> Result<Deliveries, String> {
        let (b, active, mut out) = (s.binding().clone(), s.active_seq(), Vec::new());
        self.auth(b.behavior_id, b.epoch)?;
        for entry in s.pending_outbox().to_vec() {
            let bad = |e: &DispatchedEffect| !self.has_adapter_for_port(&e.port);
            if entry.seq > active || entry.effects.iter().any(bad) {
                return Err(format!("uncommitted/unregistered seq {}", entry.seq));
            }
            for e in &entry.effects {
                out.push(self.send_one(b.behavior_id, e));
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
        let (dur, mut prop) = (Law::canonical(Pk::Durable), Vec::with_capacity(effs.len()));
        let mut non = dur;
        non.max_payload_bytes = 1;
        for (i, e) in effs.iter().enumerate() {
            let r = e.redacted_public_copy(0);
            let mut exp = dur_law(&self.registry, &r.port).unwrap_or(non);
            exp.visibility = [exp.visibility, dur.visibility][usize::from(r.secret_arg_mask != 0)];
            let a = |k| r.args.get(k).copied().unwrap_or(0);
            prop.push(ProposedEffect {
                effect_id: i as u64,
                port_name: r.port,
                record: EffectRecord {
                    tag: r.tag,
                    arg0: a(0),
                    arg1: a(1),
                    arg2: a(2),
                },
                payload_bytes: (r.args.len() * 8) as u64,
                initialized: true,
                epoch_deadline: None,
                secret_present: false,
                expected_law: Some(exp),
            });
        }
        let f = effs.first();
        let (prev, p0) = f.map_or((0, "__durable__"), |e| (e.seq.saturating_sub(1), &e.port));
        let err = |(_, r, _): MixErr| {
            let p = effs.iter().find(|e| r.contains(&format!("'{}'", e.port)));
            (p.map_or(p0, |e| &e.port).into(), r)
        };
        let x = (self.behavior_id, self.owner_epoch, prev, true);
        self.mix(c, x, prop).map(|_| ()).map_err(err)
    }
    fn dispatch_single(&mut self, e: &DispatchedEffect) -> Result<(), String> {
        self.auth(self.behavior_id, self.owner_epoch)?;
        let ok = self.has_adapter_for_port(&e.port);
        let r = ok.then(|| self.send_one(self.behavior_id, e));
        let r = r.ok_or("unregistered durable port")?;
        r.2.then_some(())
            .ok_or_else(|| format!("durable {:?} {}", r.1, r.0.effect_id))
    }
}
