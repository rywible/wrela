#![forbid(unsafe_code)]

//! Live AU-H1 integration & adversarial test suite for Tier 1 handoff cut descriptors
//! and replayable decision records (`runtime/wrela-serve-core/src/handoff/mod.rs`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, sha256};
use wrela_serve_core::handoff::{
    CutClass, CutDescriptor, CutValidationPolicy, HANDOFF_DECISION_FORMAT, HandoffDecision,
    HandoffDecisionRecord, TransferMode, assert_secret_canary_free, validate_cut_descriptor,
};

const CANARY_A: u64 = 0xDEAD_BEEF_CAFE_BABEu64;
const CANARY_B: u64 = 0x5EED_C0DE_1337_BEEFu64;

fn fixture_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("cas_seed/handoff/h1_cuts.json")
}

fn parse_policy(v: &JsonValue, canaries: &[u64]) -> CutValidationPolicy {
    let known_schema_digests = v
        .req_array("known_schema_digests")
        .unwrap()
        .iter()
        .map(|x| Digest::from_hex(x.as_str().unwrap()).unwrap())
        .collect();
    let required_obligation_kinds = v
        .req_array("required_obligation_kinds")
        .unwrap()
        .iter()
        .map(|x| x.as_str().unwrap().to_string())
        .collect();
    CutValidationPolicy {
        known_schema_digests,
        required_obligation_kinds,
        min_owner_epoch: v.req_u64("min_owner_epoch").unwrap(),
        allow_pending_drain: v.req_bool("allow_pending_drain").unwrap(),
        max_drain_steps: u32::try_from(v.req_u64("max_drain_steps").unwrap()).unwrap(),
        min_remaining_deadline_ticks: v.req_u64("min_remaining_deadline_ticks").unwrap(),
        secret_canaries: canaries.to_vec(),
    }
}

#[test]
fn live_h1_cuts_fixture_enumeration_and_equal_snapshot_divergence() {
    let raw = fs::read_to_string(fixture_path()).expect("read cas_seed/handoff/h1_cuts.json");
    let root = parse_json(&raw).expect("parse h1_cuts.json");
    assert_eq!(
        root.req_str("schema_version").unwrap(),
        "wrela.au.handoff_h1_cuts.v1"
    );
    let canaries: Vec<u64> = root
        .req_array("secret_canaries_u64")
        .unwrap()
        .iter()
        .map(|x| x.as_u64().unwrap())
        .collect();
    assert_eq!(canaries, vec![CANARY_A, CANARY_B]);

    let services = root.req_object("services").unwrap().as_object().unwrap();
    let mut policies = BTreeMap::new();
    let mut by_id: BTreeMap<String, (CutDescriptor, HandoffDecisionRecord)> = BTreeMap::new();

    for (svc_name, svc_val) in services {
        let pol = parse_policy(svc_val.req_object("policy").unwrap(), &canaries);
        policies.insert(svc_name.clone(), pol.clone());

        for cut_entry in svc_val.req_array("cuts").unwrap() {
            let id = cut_entry.req_str("id").unwrap().to_string();
            let desc = CutDescriptor::from_json(cut_entry.req_object("descriptor").unwrap())
                .unwrap_or_else(|e| panic!("cut '{id}' failed to parse: {e}"));
            // Canonical JSON round-trip and digest stability
            let canon_bytes = desc.to_canonical_bytes();
            assert_secret_canary_free(&canon_bytes, &canaries)
                .unwrap_or_else(|e| panic!("cut '{id}' leaked secret canary: {e}"));
            let reparsed = CutDescriptor::from_json(
                &parse_json(std::str::from_utf8(&canon_bytes).unwrap()).unwrap(),
            )
            .unwrap();
            assert_eq!(desc.canonical_digest(), reparsed.canonical_digest());

            // Validate descriptor and verify replayable decision record round-trip
            let rec = validate_cut_descriptor(&desc, &pol);
            let rec_bytes = rec.to_canonical_bytes();
            let rec_str = std::str::from_utf8(&rec_bytes).unwrap();
            let rec_roundtrip = HandoffDecisionRecord::parse_verified(rec_str, &canaries)
                .unwrap_or_else(|e| panic!("decision record '{id}' failed verification: {e}"));
            assert_eq!(rec, rec_roundtrip);
            assert_eq!(rec.cut_digest, desc.canonical_digest());

            match cut_entry.req_str("expected_status").unwrap() {
                "eligible" => assert_eq!(
                    rec.decision,
                    HandoffDecision::Eligible,
                    "cut '{id}' expected Eligible"
                ),
                "drain_required" => {
                    let want =
                        u32::try_from(cut_entry.req_u64("expected_max_steps").unwrap()).unwrap();
                    assert_eq!(
                        rec.decision,
                        HandoffDecision::DrainRequired { max_steps: want },
                        "cut '{id}' expected DrainRequired({want})"
                    );
                }
                "refused" => match &rec.decision {
                    HandoffDecision::Refused { reason } => {
                        let sub = cut_entry.req_str("expected_reason_substr").unwrap();
                        assert!(
                            reason.contains(sub),
                            "cut '{id}' refused reason '{reason}' missing '{sub}'"
                        );
                    }
                    other => panic!("cut '{id}' expected Refused, got {other:?}"),
                },
                other => panic!("unexpected expected_status '{other}'"),
            }
            by_id.insert(id, (desc, rec));
        }
    }

    // Core AU-H1 witness 1: funded booking equal public snapshot with vs without pending receipt
    let (bk_clean, bk_clean_rec) = &by_id["booking_quiescent_clean"];
    let (bk_pend, bk_pend_rec) = &by_id["booking_committed_pending_receipt"];
    assert_eq!(
        bk_clean.public_snapshot_digest, bk_pend.public_snapshot_digest,
        "funded booking cuts MUST share identical public snapshot digest"
    );
    assert_ne!(
        bk_clean_rec.decision, bk_pend_rec.decision,
        "equal public snapshots with different pending effects MUST produce distinct handoff decisions"
    );
    assert_eq!(bk_clean_rec.decision, HandoffDecision::Eligible);
    assert_eq!(
        bk_pend_rec.decision,
        HandoffDecision::DrainRequired { max_steps: 1 }
    );

    // Core AU-H1 witness 2: idempotent worker equal public snapshot with vs without pending ACK
    let (wk_clean, wk_clean_rec) = &by_id["worker_quiescent_clean"];
    let (wk_ack, wk_ack_rec) = &by_id["worker_post_commit_pending_ack"];
    assert_eq!(
        wk_clean.public_snapshot_digest,
        wk_ack.public_snapshot_digest
    );
    assert_ne!(wk_clean_rec.decision, wk_ack_rec.decision);

    // Core AU-H1 witness 3: 5-tick lease equal public snapshot at tick 4/5 vs tick 5/5
    let (l4, l4_rec) = &by_id["lease_tick_4_of_5_one_remaining"];
    let (l5, l5_rec) = &by_id["lease_tick_5_of_5_zero_remaining"];
    assert_eq!(
        l4.public_snapshot_digest, l5.public_snapshot_digest,
        "5-tick lease cuts MUST share identical public snapshot digest"
    );
    assert_ne!(
        l4_rec.decision, l5_rec.decision,
        "equal public snapshots with different elapsed lease ticks MUST produce distinct handoff decisions"
    );
    assert_eq!(l4_rec.decision, HandoffDecision::Eligible);
    assert!(matches!(l5_rec.decision, HandoffDecision::Refused { .. }));

    // Negative cuts from fixture MUST all fail closed with expected reason substring
    for neg in root.req_array("negative_cuts").unwrap() {
        let id = neg.req_str("id").unwrap();
        let svc = neg.req_str("service").unwrap();
        let sub = neg.req_str("expected_reason_substr").unwrap();
        let desc = CutDescriptor::from_json(neg.req_object("descriptor").unwrap())
            .unwrap_or_else(|e| panic!("negative cut '{id}' parse error: {e}"));
        let rec = validate_cut_descriptor(&desc, &policies[svc]);
        match &rec.decision {
            HandoffDecision::Refused { reason } => assert!(
                reason.contains(sub),
                "negative cut '{id}' reason '{reason}' missing expected '{sub}'"
            ),
            other => panic!("negative cut '{id}' MUST fail closed, got {other:?}"),
        }
    }
}

#[test]
fn all_eight_cut_classes_and_four_modes_support_matrix() {
    let classes = [
        CutClass::Stateless,
        CutClass::Quiescent,
        CutClass::Checkpoint,
        CutClass::ReprChanging,
        CutClass::OutstandingEffect,
        CutClass::LeaseConcurrent,
        CutClass::ProbabilisticSecret,
        CutClass::Distributed,
    ];
    let modes = [
        TransferMode::CodeOnly,
        TransferMode::Direct,
        TransferMode::Canonical,
        TransferMode::Incremental,
    ];
    for c in classes {
        assert_eq!(CutClass::parse(c.as_str()).unwrap(), c);
        for m in modes {
            assert_eq!(TransferMode::parse(m.as_str()).unwrap(), m);
            let res = c.support_status(m);
            match (c, m) {
                (CutClass::Distributed, _) => assert!(res.is_err()),
                (
                    CutClass::ReprChanging
                    | CutClass::OutstandingEffect
                    | CutClass::LeaseConcurrent
                    | CutClass::ProbabilisticSecret,
                    TransferMode::CodeOnly,
                ) => assert!(res.is_err()),
                _ => assert!(res.is_ok()),
            }
        }
    }
}

#[test]
fn adversarial_fail_closed_unknown_schema_never_empty_and_missing_obligations() {
    let schema = sha256(b"schema:test:v1");
    let unknown_schema = sha256(b"schema:unknown:v99");
    let base = CutDescriptor {
        old_realization: sha256(b"real:old"),
        new_realization: sha256(b"real:new"),
        old_root: sha256(b"root:old"),
        new_root: sha256(b"root:new"),
        cut_class: CutClass::Quiescent,
        transfer_mode: TransferMode::Canonical,
        schema_digest: schema,
        public_snapshot_digest: sha256(b"snap:v1"),
        owner_epoch: 2,
        owner_seq: 10,
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: sha256(b"obl:empty"),
        obligation_kinds: vec!["pending_outbox".into(), "dedup_cursor".into()],
        remaining_deadline_ticks: None,
        clock_entropy_policy_digest: sha256(b"clk:v1"),
        secret_blob_hash: None,
    };
    let policy = CutValidationPolicy {
        known_schema_digests: vec![schema],
        required_obligation_kinds: vec!["pending_outbox".into(), "dedup_cursor".into()],
        min_owner_epoch: 2,
        allow_pending_drain: true,
        max_drain_steps: 2,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };

    // Baseline passes
    assert_eq!(
        validate_cut_descriptor(&base, &policy).decision,
        HandoffDecision::Eligible
    );

    // 1. Unknown schema MUST fail closed (NOT treated as empty!)
    let mut unk = base.clone();
    unk.schema_digest = unknown_schema;
    let r_unk = validate_cut_descriptor(&unk, &policy);
    assert!(matches!(
        &r_unk.decision,
        HandoffDecision::Refused { reason } if reason.contains("unknown_schema")
    ));

    // Empty schema registry MUST also fail closed
    let mut empty_reg = policy.clone();
    empty_reg.known_schema_digests.clear();
    let r_ereg = validate_cut_descriptor(&base, &empty_reg);
    assert!(matches!(
        &r_ereg.decision,
        HandoffDecision::Refused { reason } if reason.contains("unknown_schema")
    ));

    // Zero schema digest fails closed even if someone placed ZERO into known_schema_digests
    let mut zero_sch = base.clone();
    zero_sch.schema_digest = Digest([0u8; 32]);
    let mut bad_pol = policy.clone();
    bad_pol.known_schema_digests.push(Digest([0u8; 32]));
    let r_zero = validate_cut_descriptor(&zero_sch, &bad_pol);
    assert!(matches!(
        &r_zero.decision,
        HandoffDecision::Refused { reason } if reason.contains("zero_mandatory_digest")
    ));

    // Empty schema string in raw JSON fails closed at parser boundary
    let empty_schema_json = String::from_utf8(base.to_canonical_bytes())
        .unwrap()
        .replace(&schema.to_hex(), "");
    assert!(
        CutDescriptor::from_json(&parse_json(&empty_schema_json).unwrap()).is_err(),
        "empty schema_digest JSON string must fail closed"
    );

    // 2. Omitting a required pending obligation fails closed
    let mut omitted = base.clone();
    omitted.obligation_kinds = vec!["dedup_cursor".into()];
    let r_omit = validate_cut_descriptor(&omitted, &policy);
    assert!(matches!(
        &r_omit.decision,
        HandoffDecision::Refused { reason } if reason.contains("missing_required_obligation: pending_outbox")
    ));

    // 3. Distributed cut classification fails closed
    let mut dist = base.clone();
    dist.cut_class = CutClass::Distributed;
    let r_dist = validate_cut_descriptor(&dist, &policy);
    assert!(matches!(
        &r_dist.decision,
        HandoffDecision::Refused { reason } if reason.contains("unsupported_cut_class")
    ));

    // 4. Epoch regression fails closed
    let mut stale = base.clone();
    stale.owner_epoch = 1;
    let r_stale = validate_cut_descriptor(&stale, &policy);
    assert!(matches!(
        &r_stale.decision,
        HandoffDecision::Refused { reason } if reason.contains("epoch_regression")
    ));
}

#[test]
fn adversarial_fail_closed_secret_payload_and_canary_in_decision_record() {
    let schema = sha256(b"schema:auction:v1");
    let desc = CutDescriptor {
        old_realization: sha256(b"real:auction:old"),
        new_realization: sha256(b"real:auction:new"),
        old_root: sha256(b"root:auction:old"),
        new_root: sha256(b"root:auction:new"),
        cut_class: CutClass::ProbabilisticSecret,
        transfer_mode: TransferMode::Canonical,
        schema_digest: schema,
        public_snapshot_digest: sha256(b"auction:pub:open"),
        owner_epoch: 1,
        owner_seq: 3,
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: sha256(b"obl:auction"),
        obligation_kinds: vec!["secret_blob_hash".into()],
        remaining_deadline_ticks: None,
        clock_entropy_policy_digest: sha256(b"clk:ent:v1"),
        secret_blob_hash: Some(sha256(b"opaque_secret_blob_not_raw_words")),
    };
    let pol = CutValidationPolicy {
        known_schema_digests: vec![schema],
        required_obligation_kinds: vec!["secret_blob_hash".into()],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };

    let rec = validate_cut_descriptor(&desc, &pol);
    assert_eq!(rec.decision, HandoffDecision::Eligible);
    let rec_json = String::from_utf8(rec.to_canonical_bytes()).unwrap();
    assert!(HandoffDecisionRecord::parse_verified(&rec_json, &[CANARY_A, CANARY_B]).is_ok());

    // 4a. Reject decision record JSON with embedded `"secret_payload"` field
    let injected_field = rec_json.replacen(
        &format!("\"format\":\"{HANDOFF_DECISION_FORMAT}\""),
        &format!(
            "\"format\":\"{HANDOFF_DECISION_FORMAT}\",\"secret_payload\":\"deadbeefcafebabe\""
        ),
        1,
    );
    let err_field = HandoffDecisionRecord::parse_verified(&injected_field, &[CANARY_A, CANARY_B])
        .expect_err("decision record with secret_payload key MUST be rejected");
    assert!(err_field.contains("secret"));

    // 4b. Reject decision record whose refusal reason embeds a raw secret canary (hex OR decimal!)
    let mut forged = HandoffDecisionRecord {
        cut_digest: desc.canonical_digest(),
        cut_class: desc.cut_class,
        owner_epoch: desc.owner_epoch,
        owner_seq: desc.owner_seq,
        decision: HandoffDecision::Refused {
            reason: format!("leaked_bid={CANARY_A:x}"),
        },
        record_digest: Digest([0u8; 32]),
    };
    forged.record_digest = forged.compute_digest();
    let forged_json = String::from_utf8(forged.to_canonical_bytes()).unwrap();
    let err_hex = HandoffDecisionRecord::parse_verified(&forged_json, &[CANARY_A, CANARY_B])
        .expect_err("decision record embedding hex secret canary MUST be rejected");
    assert!(err_hex.contains("canary"));

    forged.decision = HandoffDecision::Refused {
        reason: format!("leaked_dec={CANARY_B}"),
    };
    forged.record_digest = forged.compute_digest();
    let forged_dec = String::from_utf8(forged.to_canonical_bytes()).unwrap();
    let err_dec = HandoffDecisionRecord::parse_verified(&forged_dec, &[CANARY_A, CANARY_B])
        .expect_err("decision record embedding decimal secret canary MUST be rejected");
    assert!(err_dec.contains("canary"));

    // 4c. Reject tampered record_digest even without secrets
    let tampered = rec_json.replace(&rec.record_digest.to_hex(), &sha256(b"tampered").to_hex());
    let err_tamper = HandoffDecisionRecord::parse_verified(&tampered, &[CANARY_A, CANARY_B])
        .expect_err("tampered record_digest MUST be rejected");
    assert!(err_tamper.contains("mismatch"));

    // 4d. Reject cut descriptor smuggling raw secret canary in obligation_kinds
    //     AND verify the emitted secret-refusal record round-trips cleanly through parse_verified!
    let mut smuggled = desc.clone();
    smuggled.obligation_kinds.push(format!("tag_{CANARY_A:x}"));
    let r_smug = validate_cut_descriptor(&smuggled, &pol);
    assert_eq!(
        r_smug.decision,
        HandoffDecision::Refused {
            reason: "confidential_data_forbidden".into(),
        }
    );
    let r_smug_str = String::from_utf8(r_smug.to_canonical_bytes()).unwrap();
    assert_eq!(
        HandoffDecisionRecord::parse_verified(&r_smug_str, &[CANARY_A, CANARY_B]).unwrap(),
        r_smug
    );

    // 4e. Reject extra status fields smuggled into Eligible decision JSON
    let smuggled_status = rec_json.replacen(
        "\"status\":\"eligible\"",
        "\"status\":\"eligible\",\"reason\":\"smuggled\"",
        1,
    );
    assert!(
        HandoffDecisionRecord::parse_verified(&smuggled_status, &[CANARY_A, CANARY_B]).is_err()
    );
}

#[test]
fn regression_r1_secret_refusals_are_sanitized_and_replayable() {
    let schema = sha256(b"schema:r1:v1");
    let base = CutDescriptor {
        old_realization: sha256(b"real:r1:old"),
        new_realization: sha256(b"real:r1:new"),
        old_root: sha256(b"root:r1:old"),
        new_root: sha256(b"root:r1:new"),
        cut_class: CutClass::ProbabilisticSecret,
        transfer_mode: TransferMode::Canonical,
        schema_digest: schema,
        public_snapshot_digest: sha256(b"snap:r1"),
        owner_epoch: 1,
        owner_seq: 1,
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: sha256(b"obl:r1"),
        obligation_kinds: vec!["secret_blob_hash".into()],
        remaining_deadline_ticks: None,
        clock_entropy_policy_digest: sha256(b"clk:r1"),
        secret_blob_hash: Some(sha256(b"opaque:r1")),
    };
    let pol = CutValidationPolicy {
        known_schema_digests: vec![schema],
        required_obligation_kinds: vec!["secret_blob_hash".into()],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };

    let forbidden_tokens = [
        "secret_payload".to_string(),
        "secret_words".to_string(),
        "raw_secret".to_string(),
        "private_state".to_string(),
        "secret_bytes".to_string(),
        "Secret_Payload".to_string(),
        format!("hex_{CANARY_A:x}"),
        format!("dec_{CANARY_B}"),
    ];
    for tok in &forbidden_tokens {
        let mut d = base.clone();
        d.obligation_kinds.push(tok.clone());
        let rec = validate_cut_descriptor(&d, &pol);
        assert_eq!(
            rec.decision,
            HandoffDecision::Refused {
                reason: "confidential_data_forbidden".into(),
            },
            "token '{tok}' must yield clean sanitized refusal reason"
        );
        let rec_str = String::from_utf8(rec.to_canonical_bytes()).unwrap();
        let parsed = HandoffDecisionRecord::parse_verified(&rec_str, &[CANARY_A, CANARY_B])
            .unwrap_or_else(|e| {
                panic!("secret refusal record for '{tok}' MUST round-trip parse_verified: {e}")
            });
        assert_eq!(parsed, rec);
    }
}

#[test]
fn regression_r2_r3_r4_cut_class_spoofing_and_missing_keys_fail_closed() {
    let lease_schema = sha256(b"schema:lease:r2");
    let lease_pol = CutValidationPolicy {
        known_schema_digests: vec![lease_schema],
        required_obligation_kinds: vec!["lease_deadline".into()],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };
    let lease_base = CutDescriptor {
        old_realization: sha256(b"real:l:old"),
        new_realization: sha256(b"real:l:new"),
        old_root: sha256(b"root:l:old"),
        new_root: sha256(b"root:l:new"),
        cut_class: CutClass::LeaseConcurrent,
        transfer_mode: TransferMode::Canonical,
        schema_digest: lease_schema,
        public_snapshot_digest: sha256(b"snap:lease"),
        owner_epoch: 1,
        owner_seq: 4,
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: sha256(b"obl:lease"),
        obligation_kinds: vec!["lease_deadline".into()],
        remaining_deadline_ticks: Some(1),
        clock_entropy_policy_digest: sha256(b"clk:lease"),
        secret_blob_hash: None,
    };
    assert_eq!(
        validate_cut_descriptor(&lease_base, &lease_pol).decision,
        HandoffDecision::Eligible
    );

    // R2a: lease_5tick spoof cut_class=quiescent + remaining_deadline_ticks=None -> refused
    let mut lease_spoof = lease_base.clone();
    lease_spoof.cut_class = CutClass::Quiescent;
    lease_spoof.remaining_deadline_ticks = None;
    assert!(matches!(
        &validate_cut_descriptor(&lease_spoof, &lease_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("missing_lease_deadline")
    ));

    // R2b: lease_5tick spoof cut_class=quiescent + transfer_mode=code_only -> refused
    let mut lease_code_only = lease_base.clone();
    lease_code_only.cut_class = CutClass::Quiescent;
    lease_code_only.transfer_mode = TransferMode::CodeOnly;
    assert!(matches!(
        &validate_cut_descriptor(&lease_code_only, &lease_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("unsupported_cut_class")
    ));

    // R2c: omitting optional JSON key "remaining_deadline_ticks" fails closed at parse time
    let raw_lease = String::from_utf8(lease_base.to_canonical_bytes()).unwrap();
    let missing_lease_key = raw_lease.replace(",\"remaining_deadline_ticks\":1", "");
    assert!(
        CutDescriptor::from_json(&parse_json(&missing_lease_key).unwrap()).is_err(),
        "missing remaining_deadline_ticks JSON key MUST fail closed"
    );

    // R3: secret_auction spoof cut_class=quiescent with None / ZERO / code_only
    let sec_schema = sha256(b"schema:sec:r3");
    let sec_pol = CutValidationPolicy {
        known_schema_digests: vec![sec_schema],
        required_obligation_kinds: vec!["secret_blob_hash".into()],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };
    let mut sec_base = lease_base.clone();
    sec_base.cut_class = CutClass::ProbabilisticSecret;
    sec_base.schema_digest = sec_schema;
    sec_base.obligation_kinds = vec!["secret_blob_hash".into()];
    sec_base.remaining_deadline_ticks = None;
    sec_base.secret_blob_hash = Some(sha256(b"opaque:sec:r3"));
    assert_eq!(
        validate_cut_descriptor(&sec_base, &sec_pol).decision,
        HandoffDecision::Eligible
    );

    let mut sec_spoof_none = sec_base.clone();
    sec_spoof_none.cut_class = CutClass::Quiescent;
    sec_spoof_none.secret_blob_hash = None;
    assert!(matches!(
        &validate_cut_descriptor(&sec_spoof_none, &sec_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("missing_secret_commitment")
    ));

    let mut sec_spoof_zero = sec_base.clone();
    sec_spoof_zero.cut_class = CutClass::Quiescent;
    sec_spoof_zero.secret_blob_hash = Some(Digest([0u8; 32]));
    assert!(matches!(
        &validate_cut_descriptor(&sec_spoof_zero, &sec_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("missing_secret_commitment")
    ));

    let mut sec_spoof_code_only = sec_base.clone();
    sec_spoof_code_only.cut_class = CutClass::Quiescent;
    sec_spoof_code_only.transfer_mode = TransferMode::CodeOnly;
    assert!(matches!(
        &validate_cut_descriptor(&sec_spoof_code_only, &sec_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("unsupported_cut_class")
    ));

    // Omitting optional JSON key "secret_blob_hash" fails closed at parse time
    let raw_sec = String::from_utf8(sec_base.to_canonical_bytes()).unwrap();
    let missing_sec_key = raw_sec.replace(
        &format!(
            ",\"secret_blob_hash\":\"{}\"",
            sha256(b"opaque:sec:r3").to_hex()
        ),
        "",
    );
    assert!(
        CutDescriptor::from_json(&parse_json(&missing_sec_key).unwrap()).is_err(),
        "missing secret_blob_hash JSON key MUST fail closed"
    );

    // R4: outbox / pending_calls + code_only spoof & omitted pending_outbox tag
    let out_schema = sha256(b"schema:out:r4");
    let out_pol = CutValidationPolicy {
        known_schema_digests: vec![out_schema],
        required_obligation_kinds: vec![],
        min_owner_epoch: 1,
        allow_pending_drain: true,
        max_drain_steps: 4,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };
    let mut out_spoof_code = lease_base.clone();
    out_spoof_code.schema_digest = out_schema;
    out_spoof_code.cut_class = CutClass::Quiescent;
    out_spoof_code.transfer_mode = TransferMode::CodeOnly;
    out_spoof_code.pending_outbox = 1;
    out_spoof_code.obligation_kinds = vec!["pending_outbox".into()];
    out_spoof_code.remaining_deadline_ticks = None;
    assert!(matches!(
        &validate_cut_descriptor(&out_spoof_code, &out_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("unsupported_cut_class")
    ));

    let mut out_spoof_tag = out_spoof_code.clone();
    out_spoof_tag.transfer_mode = TransferMode::Canonical;
    out_spoof_tag.obligation_kinds.clear();
    assert!(matches!(
        &validate_cut_descriptor(&out_spoof_tag, &out_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("missing_required_obligation: pending_outbox")
    ));
}

#[test]
fn regression_r5_zero_digests_bounds_and_overflow_hardening() {
    let lease_schema = sha256(b"schema:lease:r5");
    let lease_pol = CutValidationPolicy {
        known_schema_digests: vec![lease_schema],
        required_obligation_kinds: vec!["lease_deadline".into()],
        min_owner_epoch: 1,
        allow_pending_drain: true,
        max_drain_steps: u32::MAX,
        min_remaining_deadline_ticks: 1,
        secret_canaries: vec![CANARY_A, CANARY_B],
    };
    let base = CutDescriptor {
        old_realization: sha256(b"real:r5:old"),
        new_realization: sha256(b"real:r5:new"),
        old_root: sha256(b"root:r5:old"),
        new_root: sha256(b"root:r5:new"),
        cut_class: CutClass::LeaseConcurrent,
        transfer_mode: TransferMode::Canonical,
        schema_digest: lease_schema,
        public_snapshot_digest: sha256(b"snap:r5"),
        owner_epoch: 1,
        owner_seq: 1,
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: Digest([0u8; 32]),
        obligation_kinds: vec!["lease_deadline".into()],
        remaining_deadline_ticks: Some(2),
        clock_entropy_policy_digest: sha256(b"clk:r5"),
        secret_blob_hash: None,
    };

    // R5a: ZERO obligations_digest on lease (even with pending==0) MUST fail closed
    assert!(matches!(
        &validate_cut_descriptor(&base, &lease_pol).decision,
        HandoffDecision::Refused { reason } if reason.contains("missing_obligations_digest")
    ));

    // Parse-time MAX_OBLIGATION_KINDS enforcement in CutDescriptor::from_json
    let mut too_many = base.clone();
    too_many.obligations_digest = sha256(b"obl:r5");
    too_many.obligation_kinds = (0..17).map(|i| format!("k{i}")).collect();
    let too_many_json = String::from_utf8(too_many.to_canonical_bytes()).unwrap();
    assert!(
        CutDescriptor::from_json(&parse_json(&too_many_json).unwrap()).is_err(),
        "CutDescriptor::from_json MUST reject > MAX_OBLIGATION_KINDS at parse time"
    );

    // R5b: HandoffDecisionRecord::from_json rejects ZERO cut_digest, DrainRequired{0}, empty/oversize reason
    let check_forged_rejected = |mut rec: HandoffDecisionRecord, label: &str| {
        rec.record_digest = rec.compute_digest();
        let raw = String::from_utf8(rec.to_canonical_bytes()).unwrap();
        assert!(
            HandoffDecisionRecord::parse_verified(&raw, &[CANARY_A, CANARY_B]).is_err(),
            "forged record ({label}) MUST be rejected"
        );
    };
    let good_digest = base.canonical_digest();
    check_forged_rejected(
        HandoffDecisionRecord {
            cut_digest: Digest([0u8; 32]),
            cut_class: CutClass::Quiescent,
            owner_epoch: 1,
            owner_seq: 1,
            decision: HandoffDecision::Eligible,
            record_digest: Digest([0u8; 32]),
        },
        "zero cut_digest",
    );
    check_forged_rejected(
        HandoffDecisionRecord {
            cut_digest: good_digest,
            cut_class: CutClass::OutstandingEffect,
            owner_epoch: 1,
            owner_seq: 1,
            decision: HandoffDecision::DrainRequired { max_steps: 0 },
            record_digest: Digest([0u8; 32]),
        },
        "DrainRequired max_steps=0",
    );
    check_forged_rejected(
        HandoffDecisionRecord {
            cut_digest: good_digest,
            cut_class: CutClass::Quiescent,
            owner_epoch: 1,
            owner_seq: 1,
            decision: HandoffDecision::Refused {
                reason: String::new(),
            },
            record_digest: Digest([0u8; 32]),
        },
        "empty refusal reason",
    );
    check_forged_rejected(
        HandoffDecisionRecord {
            cut_digest: good_digest,
            cut_class: CutClass::Quiescent,
            owner_epoch: 1,
            owner_seq: 1,
            decision: HandoffDecision::Refused {
                reason: "x".repeat(257),
            },
            record_digest: Digest([0u8; 32]),
        },
        "oversize refusal reason",
    );

    // R5c: pending_calls + pending_outbox u32 overflow MUST fail closed (NOT saturate!)
    let mut overflow = base.clone();
    overflow.obligations_digest = sha256(b"obl:r5:ovf");
    overflow.cut_class = CutClass::OutstandingEffect;
    overflow.obligation_kinds = vec!["lease_deadline".into(), "pending_outbox".into()];
    overflow.pending_calls = u32::MAX;
    overflow.pending_outbox = 1;
    let rec_ovf = validate_cut_descriptor(&overflow, &lease_pol);
    assert!(matches!(
        &rec_ovf.decision,
        HandoffDecision::Refused { reason } if reason.contains("pending_count_overflow")
    ));
    let rec_ovf_str = String::from_utf8(rec_ovf.to_canonical_bytes()).unwrap();
    assert_eq!(
        HandoffDecisionRecord::parse_verified(&rec_ovf_str, &[CANARY_A, CANARY_B]).unwrap(),
        rec_ovf
    );
}
