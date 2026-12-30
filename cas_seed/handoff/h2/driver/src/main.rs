#![forbid(unsafe_code)]
#![deny(warnings)]

//! AU-H2 Live Cross-Target Transfer, Effectful Handoff, Schema Migration,
//! and Fault-Injection Driver (Tier 3 harness calling real Tier 1 `wrela-serve-core`).
//!
//! Zero mocks: every RV64IM and Wasm execution runs inside real `bwrap` + `seccomp-bpf` +
//! `qemu-riscv64` / `wasmtime` (`frame_adapter.wasm`) backed by `.cas/` 6/6 receipts,
//! `CanonicalCheckpoint`, `ResidentDeltaStore`, `OutboxWal`, `DurableProfileDispatcher`,
//! and `handoff::validate_cut_descriptor`.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
    HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
    TargetId, atomic_write, classify_rv64_niche, classify_wasm_adapter_niche, classify_wasm_niche,
};
use wrela_admit::elf::EffectRecord;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

use wrela_serve_core::handoff::{
    CutClass, CutDescriptor, CutValidationPolicy, HandoffDecision, HandoffDecisionRecord,
    TransferMode, validate_cut_descriptor,
};
use wrela_serve_core::profiles::durable::{
    DedupAssumption, DurableEffectIdentity, DurableProfileDispatcher, DurableReceiver,
    ReceiverOutcome, ResidentDeltaOutcome,
};
use wrela_serve_core::profiles::registry::{
    BoundaryObs, DeploymentBinding, ObservableProfileLaw, PortDescriptor, ProfileKind,
    ProfileRegistry, ProposedEffect,
};
use wrela_serve_core::*;

// ---------------------------------------------------------------------------
// 1. Minimal pure-Rust Wasm binary builder for 5th seats realization:
//    `SplitMaskWasm` — 36-page import-free private-ABI Wasm module storing
//    64 seats across TWO distinct durable 32-bit half-masks `[lo: u64, hi: u64]`
//    at `CANON_STATE_BASE (0x001000)` and `CANON_STATE_BASE + 8 (0x001008)`.
// ---------------------------------------------------------------------------

fn push_uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_sleb32(out: &mut Vec<u8>, mut v: i32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
}

fn push_sleb64(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        let done = (v == 0 && (b & 0x40) == 0) || (v == -1 && (b & 0x40) != 0);
        if !done {
            b |= 0x80;
        }
        out.push(b);
        if done {
            break;
        }
    }
}

fn push_section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    push_uleb(out, payload.len() as u32);
    out.extend_from_slice(payload);
}

fn push_i32_const(b: &mut Vec<u8>, v: i32) {
    b.push(0x41);
    push_sleb32(b, v);
}

fn push_i64_const(b: &mut Vec<u8>, v: i64) {
    b.push(0x42);
    push_sleb64(b, v);
}

fn push_local_get(b: &mut Vec<u8>, idx: u32) {
    b.push(0x20);
    push_uleb(b, idx);
}

fn push_local_set(b: &mut Vec<u8>, idx: u32) {
    b.push(0x21);
    push_uleb(b, idx);
}

fn push_memop(b: &mut Vec<u8>, op: u8, align: u32, offset: u32) {
    b.push(op);
    push_uleb(b, align);
    push_uleb(b, offset);
}

/// Builds the 5th seats realization (`SplitMaskWasm`):
/// - Exports `memory` (36 pages) and `handle_frame : (i32, i32) -> i32`.
/// - State layout (`state_word_count = 2`):
///   `state[0]` at `0x001000` = `lo` (low 32 seats `0..31`, upper 32 bits must be 0)
///   `state[1]` at `0x001008` = `hi` (high 32 seats `32..63`, upper 32 bits must be 0)
/// - `mode == 1` (`reserve`, `in_len == 0`): picks smallest free bit in `lo` then `hi`,
///   sets bit, stores `[lo, hi]` and reply at `0x104000`, returns `8` (or `-1` if full).
/// - `mode == 2` (`release`, `in_len == 8`): loads `seat` at `0x002000`; rejects if
///   `seat >= 64`; clears bit in `lo` or `hi`, stores `[lo, hi]` and reply `0`, returns `8`.
fn build_split_mask_wasm() -> Vec<u8> {
    const STATE_LO: u32 = 0x001000;
    const STATE_LO_UPPER: u32 = 0x001004;
    const STATE_HI: u32 = 0x001008;
    const STATE_HI_UPPER: u32 = 0x00100C;
    const INPUT_BASE: u32 = 0x002000;
    const OUTPUT_BASE: u32 = 0x104000;

    let mut wasm = vec![0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];

    // Section 1: Type [(i32, i32) -> i32]
    push_section(&mut wasm, 1, &[0x01, 0x60, 0x02, 0x7f, 0x7f, 0x01, 0x7f]);
    // Section 3: Function [type 0]
    push_section(&mut wasm, 3, &[0x01, 0x00]);
    // Section 5: Memory (min=36, max=36)
    push_section(&mut wasm, 5, &[0x01, 0x01, 0x24, 0x24]);
    // Section 7: Exports ("memory" -> mem 0, "handle_frame" -> func 0)
    let mut exp = vec![0x02];
    exp.push(6);
    exp.extend_from_slice(b"memory");
    exp.extend_from_slice(&[0x02, 0x00]);
    exp.push(12);
    exp.extend_from_slice(b"handle_frame");
    exp.extend_from_slice(&[0x00, 0x00]);
    push_section(&mut wasm, 7, &exp);

    // Section 10: Code
    // Locals: 0=mode(i32), 1=in_len(i32), 2=lo(i32), 3=hi(i32), 4=seat(i32), 5=seat64(i64)
    let mut body = vec![0x02, 0x03, 0x7f, 0x01, 0x7e];

    // Validate upper 32 bits of both durable words are zero (live split-mask invariant!)
    push_i32_const(&mut body, 0);
    push_memop(&mut body, 0x28, 2, STATE_LO_UPPER); // i32.load
    push_i32_const(&mut body, 0);
    body.push(0x47); // i32.ne
    body.extend_from_slice(&[0x04, 0x40]); // if
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x0f, 0x0b]); // return; end

    push_i32_const(&mut body, 0);
    push_memop(&mut body, 0x28, 2, STATE_HI_UPPER);
    push_i32_const(&mut body, 0);
    body.push(0x47); // i32.ne
    body.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x0f, 0x0b]);

    // Load lo -> local 2, hi -> local 3
    push_i32_const(&mut body, 0);
    push_memop(&mut body, 0x28, 2, STATE_LO);
    push_local_set(&mut body, 2);

    push_i32_const(&mut body, 0);
    push_memop(&mut body, 0x28, 2, STATE_HI);
    push_local_set(&mut body, 3);

    // if (mode == 1) { // reserve
    push_local_get(&mut body, 0);
    push_i32_const(&mut body, 1);
    body.push(0x46); // i32.eq
    body.extend_from_slice(&[0x04, 0x40]);

    //   if (in_len != 0) return -1;
    push_local_get(&mut body, 1);
    push_i32_const(&mut body, 0);
    body.push(0x47);
    body.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x0f, 0x0b]);

    //   if (lo != -1) {
    push_local_get(&mut body, 2);
    push_i32_const(&mut body, -1);
    body.push(0x47);
    body.extend_from_slice(&[0x04, 0x40]);
    //     seat = i32.ctz(lo ^ -1)
    push_local_get(&mut body, 2);
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x73, 0x68]); // xor, ctz
    push_local_set(&mut body, 4);
    //     lo = lo | (1 << seat)
    push_local_get(&mut body, 2);
    push_i32_const(&mut body, 1);
    push_local_get(&mut body, 4);
    body.extend_from_slice(&[0x74, 0x72]); // shl, or
    push_local_set(&mut body, 2);
    //     store lo, hi, reply=seat
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 2);
    body.push(0xad); // i64.extend_i32_u
    push_memop(&mut body, 0x37, 3, STATE_LO);
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 3);
    body.push(0xad);
    push_memop(&mut body, 0x37, 3, STATE_HI);
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 4);
    body.push(0xad);
    push_memop(&mut body, 0x37, 3, OUTPUT_BASE);
    push_i32_const(&mut body, 8);
    body.extend_from_slice(&[0x0f, 0x0b]); // return 8; end

    //   if (hi != -1) {
    push_local_get(&mut body, 3);
    push_i32_const(&mut body, -1);
    body.push(0x47);
    body.extend_from_slice(&[0x04, 0x40]);
    //     seat = i32.ctz(hi ^ -1)
    push_local_get(&mut body, 3);
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x73, 0x68]);
    push_local_set(&mut body, 4);
    //     hi = hi | (1 << seat)
    push_local_get(&mut body, 3);
    push_i32_const(&mut body, 1);
    push_local_get(&mut body, 4);
    body.extend_from_slice(&[0x74, 0x72]);
    push_local_set(&mut body, 3);
    //     store lo, hi, reply=(seat + 32)
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 2);
    body.push(0xad);
    push_memop(&mut body, 0x37, 3, STATE_LO);
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 3);
    body.push(0xad);
    push_memop(&mut body, 0x37, 3, STATE_HI);
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 4);
    push_i32_const(&mut body, 32);
    body.extend_from_slice(&[0x6a, 0xad]); // i32.add, i64.extend_i32_u
    push_memop(&mut body, 0x37, 3, OUTPUT_BASE);
    push_i32_const(&mut body, 8);
    body.extend_from_slice(&[0x0f, 0x0b]); // return 8; end

    //   return -1 (full!)
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x0f, 0x0b]); // return; end (mode == 1)

    // if (mode == 2) { // release
    push_local_get(&mut body, 0);
    push_i32_const(&mut body, 2);
    body.push(0x46);
    body.extend_from_slice(&[0x04, 0x40]);

    //   if (in_len != 8) return -1;
    push_local_get(&mut body, 1);
    push_i32_const(&mut body, 8);
    body.push(0x47);
    body.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x0f, 0x0b]);

    //   seat64 = i64.load(INPUT_BASE)
    push_i32_const(&mut body, 0);
    push_memop(&mut body, 0x29, 3, INPUT_BASE);
    push_local_set(&mut body, 5);

    //   if (seat64 >=u 64) return -1;
    push_local_get(&mut body, 5);
    push_i64_const(&mut body, 64);
    body.push(0x5a); // i64.ge_u
    body.extend_from_slice(&[0x04, 0x40]);
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x0f, 0x0b]);

    //   seat = i32.wrap_i64(seat64)
    push_local_get(&mut body, 5);
    body.push(0xa7);
    push_local_set(&mut body, 4);

    //   if (seat <u 32) { lo &= ~(1 << seat) } else { hi &= ~(1 << (seat - 32)) }
    push_local_get(&mut body, 4);
    push_i32_const(&mut body, 32);
    body.push(0x49); // i32.lt_u
    body.extend_from_slice(&[0x04, 0x40]);
    push_local_get(&mut body, 2);
    push_i32_const(&mut body, 1);
    push_local_get(&mut body, 4);
    body.push(0x74); // shl
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x73, 0x71]); // xor, and
    push_local_set(&mut body, 2);
    body.push(0x05); // else
    push_local_get(&mut body, 3);
    push_i32_const(&mut body, 1);
    push_local_get(&mut body, 4);
    push_i32_const(&mut body, 32);
    body.extend_from_slice(&[0x6b, 0x74]); // sub, shl
    push_i32_const(&mut body, -1);
    body.extend_from_slice(&[0x73, 0x71]); // xor, and
    push_local_set(&mut body, 3);
    body.push(0x0b); // end if

    //   store lo, hi, reply = 0
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 2);
    body.push(0xad);
    push_memop(&mut body, 0x37, 3, STATE_LO);
    push_i32_const(&mut body, 0);
    push_local_get(&mut body, 3);
    body.push(0xad);
    push_memop(&mut body, 0x37, 3, STATE_HI);
    push_i32_const(&mut body, 0);
    push_i64_const(&mut body, 0);
    push_memop(&mut body, 0x37, 3, OUTPUT_BASE);
    push_i32_const(&mut body, 8);
    body.extend_from_slice(&[0x0f, 0x0b]); // return 8; end (mode == 2)

    // Default: unknown mode -> -1
    push_i32_const(&mut body, -1);
    body.push(0x0b); // end func

    let mut code = vec![0x01];
    push_uleb(&mut code, body.len() as u32);
    code.extend_from_slice(&body);
    push_section(&mut wasm, 10, &code);
    wasm
}

// ---------------------------------------------------------------------------
// 2. Custom RepresentationCodec for 5th seats implementation (`SplitMaskWasm`)
//    plus versioned schema v2 codec (`SeatsV2Codec`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct SplitMaskCodec;

impl RepresentationCodec for SplitMaskCodec {
    fn repr_name(&self) -> &str {
        "split_mask"
    }

    fn export_public(
        &self,
        public_durable_words: &[u64],
    ) -> Result<Vec<CanonicalStateField>, String> {
        if public_durable_words.len() != 2 {
            return Err(format!(
                "split_mask requires exactly 2 durable words [lo, hi], got {}",
                public_durable_words.len()
            ));
        }
        let lo = public_durable_words[0];
        let hi = public_durable_words[1];
        if lo > u32::MAX as u64 || hi > u32::MAX as u64 {
            return Err(format!(
                "split_mask half-mask out of u32 range: lo={lo:#x}, hi={hi:#x}"
            ));
        }
        let mask = lo | (hi << 32);
        let mut elems = Vec::new();
        for bit in 0..64u64 {
            if ((mask >> bit) & 1) != 0 {
                elems.push(bit);
            }
        }
        Ok(vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(elems),
        }])
    }

    fn import_public(
        &self,
        fields: &[CanonicalStateField],
        expected_public_words: usize,
    ) -> Result<Vec<u64>, String> {
        if expected_public_words != 2 {
            return Err(format!(
                "split_mask expects 2 public durable words, got {expected_public_words}"
            ));
        }
        let taken = fields
            .iter()
            .find(|f| f.name == "taken")
            .ok_or("missing 'taken' set in canonical_state for split_mask")?;
        let CanonicalValue::SetU64(elems) = &taken.value else {
            return Err("'taken' must have kind 'set_u64'".into());
        };
        let mut lo: u32 = 0;
        let mut hi: u32 = 0;
        let mut prev: Option<u64> = None;
        for &s in elems {
            if s >= 64 {
                return Err(format!("split_mask seat element {s} out of range (>= 64)"));
            }
            if let Some(p) = prev
                && s <= p
            {
                return Err(format!("split_mask set not strictly ascending ({p}, {s})"));
            }
            if s < 32 {
                lo |= 1u32 << (s as u32);
            } else {
                hi |= 1u32 << ((s - 32) as u32);
            }
            prev = Some(s);
        }
        Ok(vec![lo as u64, hi as u64])
    }
}

/// Reversible versioned schema v2 codec (`taken_v2: Set<Seat>` + `count_v2: U64`).
#[derive(Debug, Clone, Copy)]
struct SeatsV2Codec;

impl RepresentationCodec for SeatsV2Codec {
    fn repr_name(&self) -> &str {
        "bitset_v2"
    }

    fn export_public(
        &self,
        public_durable_words: &[u64],
    ) -> Result<Vec<CanonicalStateField>, String> {
        let v1 = BuiltinReprCodec::Bitset64.export_public(public_durable_words)?;
        let CanonicalValue::SetU64(elems) = &v1[0].value else {
            return Err("unexpected v1 value".into());
        };
        Ok(vec![
            CanonicalStateField {
                name: "taken_v2".into(),
                value: CanonicalValue::SetU64(elems.clone()),
            },
            CanonicalStateField {
                name: "count_v2".into(),
                value: CanonicalValue::Scalar(elems.len() as u64),
            },
        ])
    }

    fn import_public(
        &self,
        fields: &[CanonicalStateField],
        expected_public_words: usize,
    ) -> Result<Vec<u64>, String> {
        let taken = fields
            .iter()
            .find(|f| f.name == "taken_v2")
            .ok_or("missing 'taken_v2' field")?;
        let count = fields
            .iter()
            .find(|f| f.name == "count_v2")
            .ok_or("missing 'count_v2' field")?;
        let CanonicalValue::SetU64(elems) = &taken.value else {
            return Err("'taken_v2' must be set_u64".into());
        };
        let CanonicalValue::Scalar(c) = count.value else {
            return Err("'count_v2' must be scalar".into());
        };
        if c != elems.len() as u64 {
            return Err(format!(
                "v2 count mismatch: count_v2={c} != len(taken_v2)={}",
                elems.len()
            ));
        }
        BuiltinReprCodec::Bitset64.import_public(
            &[CanonicalStateField {
                name: "taken".into(),
                value: CanonicalValue::SetU64(elems.clone()),
            }],
            expected_public_words,
        )
    }
}

// ---------------------------------------------------------------------------
// 3. `.cas/` installation helpers (exact 6/6 receipt & head verification)
// ---------------------------------------------------------------------------

fn kernel_names_6() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

fn wasm_target_modules() -> Vec<String> {
    vec![
        "WrelaTargets.Isa.Wasm".into(),
        "WrelaTargets.Isa.WasmTarget".into(),
    ]
}

fn write_cas_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

fn write_cas_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target_digest: Digest,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) {
    let prev = cas.read_head(slot).unwrap().map(|h| h.record_digest);
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = write_cas_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
}

fn install_verified_adapter(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    adapter_bytes: &[u8],
) -> Digest {
    assert_eq!(
        sha256(adapter_bytes).to_hex(),
        DEFAULT_PINNED_ADAPTER_SHA256
    );
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let ch_d = write_cas_obj(cas, b"au_h2_adapter_challenge");
    let pr_d = write_cas_obj(cas, b"au_h2_adapter_proof");
    let bin_d = write_cas_obj(cas, adapter_bytes);
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            bin_d,
            adapter_bytes.len() as u64,
            0,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            None,
            Some(ch_d),
            Some(pr_d),
            None,
            Vec::new(),
            CostBound::from_linear(0, 1, 0, 0, 0, 0, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_adapter_niche(adapter_bytes),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    write_cas_head(
        cas,
        &HeadSlot::Adapter(bin_d),
        receipt.receipt_id,
        kid,
        cone,
        "install verified frame adapter",
    );
    receipt.receipt_id
}

fn install_candidate(
    cas: &CasStore,
    bid: BehaviorId,
    kid: CoreKernelId,
    cone: TargetConeId,
    receipt: &AdmissionReceipt,
    bin_bytes: &[u8],
) -> Digest {
    write_cas_obj(cas, bin_bytes);
    write_cas_obj(cas, b"au_h2_fixture_spec");
    write_cas_obj(cas, &receipt.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(receipt.receipt_id),
        receipt.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();

    let lock = cas.lock_exclusive().unwrap();
    let mut arch = cas
        .read_archive_with_lock(&lock, bid)
        .unwrap()
        .map(|(_, a)| a)
        .unwrap_or_default();
    drop(lock);
    arch.record(
        receipt.body.niche,
        receipt.body.to_candidate_metrics(receipt.receipt_id),
    );
    let ab = write_cas_obj(cas, &arch.to_json().to_canonical_string().into_bytes());
    write_cas_head(cas, &HeadSlot::Archive(bid), ab, kid, cone, "archive");

    let mut idx = cas
        .read_candidate_index(bid)
        .unwrap()
        .map(|(_, _, i)| i)
        .unwrap_or_else(|| CandidateIndex::new(bid));
    let entry = receipt
        .body
        .to_candidate_index_entry(receipt.receipt_id)
        .unwrap();
    idx.insert_candidate(entry.clone());
    idx.set_active(&entry);
    let ib = write_cas_obj(cas, &idx.to_json().to_canonical_string().into_bytes());
    write_cas_head(cas, &HeadSlot::Candidates(bid), ib, kid, cone, "candidate");
    receipt.receipt_id
}

fn read_rv64_words(path: &Path) -> Vec<u32> {
    let raw = fs::read(path).unwrap_or_else(|e| panic!("failed reading {}: {e}", path.display()));
    assert!(!raw.is_empty() && raw.len() % 4 == 0);
    raw.as_chunks::<4>()
        .0
        .iter()
        .map(|c| u32::from_le_bytes(*c))
        .collect()
}

fn install_rv64_candidate(
    cas: &CasStore,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    words: &[u32],
    max_effects: u64,
) -> Digest {
    let bin: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::rv64im_default(),
            sha256(&bin),
            bin.len() as u64,
            max_effects,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(sha256(b"au_h2_fixture_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 4096, 0, 512, 0, 1024, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(words, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    install_candidate(cas, bid, kid, TargetConeId::empty(), &receipt, &bin)
}

fn install_wasm_candidate(
    cas: &CasStore,
    root: &Path,
    bid: BehaviorId,
    did: DeployId,
    kid: CoreKernelId,
    wasm_bytes: &[u8],
    max_effects: u64,
) -> Digest {
    let mods = wasm_target_modules();
    let cone = target_cone_identity_digest(root, &mods).unwrap();
    let receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did),
            TargetDescriptor::wasm_int_default(),
            sha256(wasm_bytes),
            wasm_bytes.len() as u64,
            max_effects,
            kid,
            cone,
            mods,
            "root".into(),
            true,
            Some(sha256(b"au_h2_fixture_spec")),
            None,
            None,
            None,
            Vec::new(),
            CostBound::from_linear(0, 32768, 0, 4096, 0, 4096, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_niche(wasm_bytes, false, CompositionStyle::Standalone),
            6,
            6,
            kernel_names_6(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    install_candidate(cas, bid, kid, cone, &receipt, wasm_bytes)
}

// ---------------------------------------------------------------------------
// 4. Domain metadata, cut descriptor helpers, and durable receiver
// ---------------------------------------------------------------------------

fn dom_digest(tag: &str) -> Digest {
    let mut h = Hasher::new();
    h.update_domain("wrela.au.h2");
    h.update(tag.as_bytes());
    h.finalize()
}

fn seats_schema_v1() -> Vec<CheckpointFieldSchema> {
    vec![CheckpointFieldSchema {
        name: "taken".into(),
        ty: "Set<Seat>".into(),
        word_count: 1,
        durability: CheckpointFieldDurability::Durable,
    }]
}

fn seats_schema_v2() -> Vec<CheckpointFieldSchema> {
    vec![
        CheckpointFieldSchema {
            name: "taken_v2".into(),
            ty: "Set<Seat>".into(),
            word_count: 1,
            durability: CheckpointFieldDurability::Durable,
        },
        CheckpointFieldSchema {
            name: "count_v2".into(),
            ty: "U64".into(),
            word_count: 1,
            durability: CheckpointFieldDurability::Durable,
        },
    ]
}

fn seats_schema_oneway_agg() -> Vec<CheckpointFieldSchema> {
    vec![CheckpointFieldSchema {
        name: "occupied_count".into(),
        ty: "U64".into(),
        word_count: 1,
        durability: CheckpointFieldDurability::Durable,
    }]
}

fn seats_meta_1w(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    MachineRuntimeMeta {
        spec_name: "seats".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 1,
        durable_word_indices: vec![0],
        default_init_words: vec![0],
        abi_secret_indices: vec![],
        secret_mask: SecretMask::new(),
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "reserve".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "release".into(),
                arg_count: 1,
            },
        ],
        effects: vec![],
        max_effects: 0,
        allow_zkr: false,
        canonical_handler_abi: true,
        schema_fields: Some(seats_schema_v1()),
    }
}

fn seats_meta_split_mask(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    MachineRuntimeMeta {
        spec_name: "seats".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 2,
        durable_word_indices: vec![0, 1],
        default_init_words: vec![0, 0],
        abi_secret_indices: vec![],
        secret_mask: SecretMask::new(),
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "reserve".into(),
                arg_count: 0,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "release".into(),
                arg_count: 1,
            },
        ],
        effects: vec![],
        max_effects: 0,
        allow_zkr: false,
        canonical_handler_abi: true,
        schema_fields: Some(seats_schema_v1()),
    }
}

fn funded_ledger_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    MachineRuntimeMeta {
        spec_name: "funded_ledger".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 8,
        durable_word_indices: vec![0, 1, 2, 3, 4, 5, 6, 7],
        default_init_words: vec![1000, 500, 250, 100, 50, 50, 25, 25],
        abi_secret_indices: vec![],
        secret_mask: SecretMask::new(),
        handlers: vec![HandlerDesc {
            cmd_id: 0,
            name: "transfer".into(),
            arg_count: 3,
        }],
        effects: vec![EffectDesc {
            tag: 0,
            name: "transferred".into(),
            arity: 3,
        }],
        max_effects: 1,
        allow_zkr: false,
        canonical_handler_abi: true,
        schema_fields: None,
    }
}

fn rmq_pg_worker_meta(bid: BehaviorId, did: DeployId) -> MachineRuntimeMeta {
    MachineRuntimeMeta {
        spec_name: "rmq_pg_worker".into(),
        behavior_id: bid,
        deploy_id: did,
        state_word_count: 9,
        durable_word_indices: vec![0, 1, 2, 3, 4],
        default_init_words: vec![0; 9],
        abi_secret_indices: vec![],
        secret_mask: SecretMask::new(),
        handlers: vec![
            HandlerDesc {
                cmd_id: 0,
                name: "rmq_deliver".into(),
                arg_count: 3,
            },
            HandlerDesc {
                cmd_id: 1,
                name: "ack_duplicate".into(),
                arg_count: 2,
            },
            HandlerDesc {
                cmd_id: 2,
                name: "pg_commit_committed".into(),
                arg_count: 1,
            },
            HandlerDesc {
                cmd_id: 3,
                name: "drain_outbox_ack".into(),
                arg_count: 1,
            },
            HandlerDesc {
                cmd_id: 4,
                name: "pg_commit_deadlocked".into(),
                arg_count: 1,
            },
            HandlerDesc {
                cmd_id: 5,
                name: "pg_commit_timeout_ambiguous".into(),
                arg_count: 1,
            },
        ],
        effects: vec![
            EffectDesc {
                tag: 0,
                name: "worker_eff_0".into(),
                arity: 3,
            },
            EffectDesc {
                tag: 1,
                name: "worker_eff_1".into(),
                arity: 3,
            },
            EffectDesc {
                tag: 2,
                name: "worker_eff_2".into(),
                arity: 3,
            },
        ],
        max_effects: 4,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: None,
    }
}

#[derive(Clone)]
struct SeatImplInfo {
    name: &'static str,
    target_name: &'static str,
    repr_name: &'static str,
    receipt_id: Digest,
    meta: MachineRuntimeMeta,
    is_split_mask: bool,
}

impl SeatImplInfo {
    fn codec(&self) -> Box<dyn RepresentationCodec> {
        if self.is_split_mask {
            Box::new(SplitMaskCodec)
        } else {
            match self.repr_name {
                "bitset" => Box::new(BuiltinReprCodec::Bitset64),
                "sorted_set" => Box::new(BuiltinReprCodec::SortedSet64),
                other => panic!("unexpected repr {other}"),
            }
        }
    }

    fn full_init_state(&self) -> Vec<u64> {
        if self.is_split_mask {
            vec![u32::MAX as u64, u32::MAX as u64]
        } else {
            vec![u64::MAX]
        }
    }

    fn abstract_mask(&self, state: &[u64]) -> u64 {
        if self.is_split_mask {
            assert_eq!(state.len(), 2);
            assert!(state[0] <= u32::MAX as u64 && state[1] <= u32::MAX as u64);
            state[0] | (state[1] << 32)
        } else {
            assert_eq!(state.len(), 1);
            state[0]
        }
    }

    fn direct_bytes(&self) -> usize {
        if self.is_split_mask { 16 } else { 8 }
    }
}

fn ev_reserve() -> JsonValue {
    parse_json(r#"{"handler":"reserve","args":[]}"#).unwrap()
}

fn ev_release(seat: u64) -> JsonValue {
    parse_json(&format!(r#"{{"handler":"release","args":[{seat}]}}"#)).unwrap()
}

fn expect_ok_reply(out: EventOutcome, expected_reply: u64) {
    match out {
        EventOutcome::Accepted { reply, .. } => {
            assert_eq!(
                reply, expected_reply,
                "expected reply {expected_reply}, got {reply}"
            );
        }
        other => panic!("expected EventOutcome::Accepted(reply={expected_reply}), got {other:?}"),
    }
}

fn expect_rejected(out: EventOutcome) {
    match out {
        EventOutcome::Rejected { .. } => {}
        other => panic!("expected EventOutcome::Rejected, got {other:?}"),
    }
}

#[allow(clippy::too_many_arguments)]
fn make_seats_cut_descriptor(
    src: &SeatImplInfo,
    dst: &SeatImplInfo,
    cut_class: CutClass,
    transfer_mode: TransferMode,
    schema_digest: Digest,
    snapshot_digest: Digest,
    epoch: u64,
    seq: u64,
) -> CutDescriptor {
    CutDescriptor {
        old_realization: src.receipt_id,
        new_realization: dst.receipt_id,
        old_root: dom_digest(&format!("root_{}", src.name)),
        new_root: dom_digest(&format!("root_{}", dst.name)),
        cut_class,
        transfer_mode,
        schema_digest,
        public_snapshot_digest: snapshot_digest,
        owner_epoch: epoch,
        owner_seq: seq,
        owner_fenced: true,
        pending_calls: 0,
        pending_outbox: 0,
        obligations_digest: Digest::from_bytes([0u8; 32]),
        obligation_kinds: Vec::new(),
        remaining_deadline_ticks: None,
        clock_entropy_policy_digest: dom_digest("clock_entropy_policy_v1"),
        secret_blob_hash: None,
    }
}

/// Live idempotent durable receiver tracking seen `dedup_key`s and logical apply count.
struct LiveDedupReceiver {
    ports: BTreeSet<String>,
    fail_unavailable: Arc<Mutex<bool>>,
    seen_dedup_keys: Arc<Mutex<BTreeSet<Digest>>>,
    applied_identities: Arc<Mutex<Vec<DurableEffectIdentity>>>,
    duplicate_identities: Arc<Mutex<Vec<DurableEffectIdentity>>>,
}

impl DurableReceiver for LiveDedupReceiver {
    fn has_port(&self, port: &str) -> bool {
        self.ports.contains(port)
    }

    fn deliver(&mut self, id: &DurableEffectIdentity, _eff: &DispatchedEffect) -> ReceiverOutcome {
        if *self.fail_unavailable.lock().unwrap() {
            return ReceiverOutcome::Unavailable;
        }
        let mut seen = self.seen_dedup_keys.lock().unwrap();
        if seen.insert(id.dedup_key) {
            self.applied_identities.lock().unwrap().push(id.clone());
            ReceiverOutcome::Applied
        } else {
            self.duplicate_identities.lock().unwrap().push(id.clone());
            ReceiverOutcome::DuplicateAcked
        }
    }
}

fn reg_durable_port(reg: &mut ProfileRegistry, port: &str) {
    let law = ObservableProfileLaw::canonical(ProfileKind::Durable);
    reg.register(PortDescriptor {
        port_name: port.into(),
        law,
        deployment: DeploymentBinding {
            label: format!("durable-{port}"),
            endpoint: format!("memory://dedup-receiver/{port}"),
            buffer_capacity: 64,
            physical_sla_ticks: 100,
        },
    })
    .unwrap();
}

// ---------------------------------------------------------------------------
// 5. Suite 1 & 2: Live ordered-pair seats transfer executor (all 12 + 8 = 20)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn run_live_seats_pair(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    work_dir: &Path,
    src: &SeatImplInfo,
    dst: &SeatImplInfo,
    schema_v1_digest: Digest,
    is_fifth_pair: bool,
) -> JsonValue {
    let pair_tag = format!("{}_to_{}", src.name, dst.name);
    let pair_dir = work_dir.join(&pair_tag);
    fs::create_dir_all(&pair_dir).unwrap();

    let empty_caps = CapabilityManifest {
        allowed_effects: vec![],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };
    let schema = seats_schema_v1();
    let src_codec = src.codec();
    let dst_codec = dst.codec();
    let same_repr = src.repr_name == dst.repr_name;
    let cut_class = if same_repr {
        CutClass::Checkpoint
    } else {
        CutClass::ReprChanging
    };
    let policy = CutValidationPolicy {
        known_schema_digests: vec![schema_v1_digest],
        required_obligation_kinds: vec![],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 0,
        secret_canaries: vec![],
    };

    // For cross-representation pairs, verify CodeOnly is REFUSED fail-closed by Tier 1 handoff!
    let mut code_only_refused_reason: Option<String> = None;
    if !same_repr {
        let bad_cut = make_seats_cut_descriptor(
            src,
            dst,
            CutClass::ReprChanging,
            TransferMode::CodeOnly,
            schema_v1_digest,
            dom_digest("snap_partial"),
            1,
            5,
        );
        let rec = validate_cut_descriptor(&bad_cut, &policy);
        match rec.decision {
            HandoffDecision::Refused { ref reason } => {
                code_only_refused_reason = Some(reason.clone());
            }
            other => panic!("{pair_tag}: expected CodeOnly refusal, got {other:?}"),
        }
    }

    // ---- Cut A: Empty (count = 0) + rejected release(99) + idempotent release(0) ----
    let empty_state_file = pair_dir.join("empty_state.json");
    let canonical_bytes_empty: usize;
    {
        let mut rt_src = ServeCoreRuntime::load(
            src.meta.clone(),
            empty_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(empty_state_file.clone()),
                target_name: Some(src.target_name.into()),
                receipt_id: Some(src.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        // Releasing untaken low & high seats on empty cut is idempotent (mask stays 0)
        expect_ok_reply(rt_src.process_event(&ev_release(0)).unwrap(), 0);
        expect_ok_reply(rt_src.process_event(&ev_release(63)).unwrap(), 0);
        assert_eq!(src.abstract_mask(rt_src.state()), 0);
        let cp = rt_src
            .export_checkpoint(src_codec.as_ref(), schema.clone(), 0, None)
            .unwrap();
        let cp_json = cp.to_json().to_canonical_string();
        canonical_bytes_empty = cp_json.len();
        let cp_path = pair_dir.join("empty.checkpoint.json");
        cp.save_atomic(&cp_path, cas.root()).unwrap();

        let cut = make_seats_cut_descriptor(
            src,
            dst,
            cut_class,
            TransferMode::Canonical,
            schema_v1_digest,
            cp.checkpoint_sha256,
            1,
            cp.sequence_num,
        );
        let dec = validate_cut_descriptor(&cut, &policy);
        assert_eq!(dec.decision, HandoffDecision::Eligible);
        let _ = HandoffDecisionRecord::parse_verified(&dec.to_json().to_canonical_string(), &[])
            .unwrap();
    }
    {
        let cp =
            CanonicalCheckpoint::load_and_verify(&pair_dir.join("empty.checkpoint.json")).unwrap();
        let rep = import_checkpoint_atomic(
            &cp,
            &CheckpointImportRequest {
                state_file: &empty_state_file,
                target_meta: &dst.meta,
                expected_schema: &schema,
                target_codec: dst_codec.as_ref(),
                cas,
                kernel_id: kid,
                repo_root: Some(root),
                target_name: Some(dst.target_name),
                target_id: None,
                pinned_receipt_id: Some(dst.receipt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: false,
                secret_handoff_file: None,
                crash_point: SwapCrashPoint::None,
            },
            |_| Ok(()),
        )
        .unwrap();
        assert_eq!(rep.target_receipt_id, dst.receipt_id);

        let mut rt_dst = ServeCoreRuntime::load(
            dst.meta.clone(),
            empty_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(empty_state_file.clone()),
                target_name: Some(dst.target_name.into()),
                receipt_id: Some(dst.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(dst.abstract_mask(rt_dst.state()), 0);
        expect_ok_reply(rt_dst.process_event(&ev_reserve()).unwrap(), 0);
        assert_eq!(dst.abstract_mask(rt_dst.state()), 1u64);
    }

    // ---- Cut B: Partly full with holes & legal ties ({0, 2, 3} + high bit for 5th impl) ----
    let partial_state_file = pair_dir.join("partial_state.json");
    let canonical_bytes_partial: usize;
    let export_us: u64;
    let import_us: u64;
    let boot_and_step_us: u64;
    let expected_post_cut_mask: u64;
    let expected_src_continuation: Vec<(u64, u64)>;
    {
        let mut rt_src = ServeCoreRuntime::load(
            src.meta.clone(),
            empty_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(partial_state_file.clone()),
                target_name: Some(src.target_name.into()),
                receipt_id: Some(src.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        // Reserve 0, 1, 2, 3 then release 1 -> hole at seat 1 -> taken = {0, 2, 3} (0b1101 = 13)
        expect_ok_reply(rt_src.process_event(&ev_reserve()).unwrap(), 0);
        expect_ok_reply(rt_src.process_event(&ev_reserve()).unwrap(), 1);
        expect_ok_reply(rt_src.process_event(&ev_reserve()).unwrap(), 2);
        expect_ok_reply(rt_src.process_event(&ev_reserve()).unwrap(), 3);
        expect_ok_reply(rt_src.process_event(&ev_release(1)).unwrap(), 0);
        // Idempotent release of already-free seat 1 and untaken high seat 63 preserves mask
        expect_ok_reply(rt_src.process_event(&ev_release(1)).unwrap(), 0);
        expect_ok_reply(rt_src.process_event(&ev_release(63)).unwrap(), 0);
        expected_post_cut_mask = src.abstract_mask(rt_src.state());
        assert_eq!(expected_post_cut_mask, 0b1101u64);

        let t_exp = Instant::now();
        let cp = rt_src
            .export_checkpoint(src_codec.as_ref(), schema.clone(), 0, None)
            .unwrap();
        export_us = t_exp.elapsed().as_micros() as u64;
        canonical_bytes_partial = cp.to_json().to_canonical_string().len();
        cp.save_atomic(&pair_dir.join("partial.checkpoint.json"), cas.root())
            .unwrap();

        let cut = make_seats_cut_descriptor(
            src,
            dst,
            cut_class,
            TransferMode::Canonical,
            schema_v1_digest,
            cp.checkpoint_sha256,
            1,
            cp.sequence_num,
        );
        let dec = validate_cut_descriptor(&cut, &policy);
        assert_eq!(dec.decision, HandoffDecision::Eligible);

        // Continue on source (without swap) to establish ground-truth continuation trace!
        let mut trace = Vec::new();
        for ev in [ev_reserve(), ev_reserve(), ev_release(2), ev_reserve()] {
            let out = rt_src.process_event(&ev).unwrap();
            let reply = match out {
                EventOutcome::Accepted { reply, .. } => reply,
                other => panic!("unexpected {other:?}"),
            };
            trace.push((reply, src.abstract_mask(rt_src.state())));
        }
        expected_src_continuation = trace;
    }
    // Import onto a clean destination state path at the exact exported cut
    let dst_partial_state_file = pair_dir.join("dst_partial_state.json");
    {
        let cp = CanonicalCheckpoint::load_and_verify(&pair_dir.join("partial.checkpoint.json"))
            .unwrap();
        let t_imp = Instant::now();
        let rep = import_checkpoint_atomic(
            &cp,
            &CheckpointImportRequest {
                state_file: &dst_partial_state_file,
                target_meta: &dst.meta,
                expected_schema: &schema,
                target_codec: dst_codec.as_ref(),
                cas,
                kernel_id: kid,
                repo_root: Some(root),
                target_name: Some(dst.target_name),
                target_id: None,
                pinned_receipt_id: Some(dst.receipt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: false,
                secret_handoff_file: None,
                crash_point: SwapCrashPoint::None,
            },
            |_| Ok(()),
        )
        .unwrap();
        import_us = t_imp.elapsed().as_micros() as u64;
        assert_eq!(rep.target_receipt_id, dst.receipt_id);

        let t_boot = Instant::now();
        let mut rt_dst = ServeCoreRuntime::load(
            dst.meta.clone(),
            empty_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(dst_partial_state_file.clone()),
                target_name: Some(dst.target_name.into()),
                receipt_id: Some(dst.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(dst.abstract_mask(rt_dst.state()), expected_post_cut_mask);

        // Execute exact same continuation on dst and verify bit-exact trace parity!
        let mut dst_trace = Vec::new();
        for ev in [ev_reserve(), ev_reserve(), ev_release(2), ev_reserve()] {
            let out = rt_dst.process_event(&ev).unwrap();
            let reply = match out {
                EventOutcome::Accepted { reply, .. } => reply,
                other => panic!("unexpected {other:?}"),
            };
            dst_trace.push((reply, dst.abstract_mask(rt_dst.state())));
        }
        boot_and_step_us = t_boot.elapsed().as_micros() as u64;
        assert_eq!(
            dst_trace, expected_src_continuation,
            "{pair_tag}: post-handoff continuation diverged from source continuation!"
        );
        assert_eq!(dst_trace[0].0, 1, "must fill smallest-free hole seat 1");
        assert_eq!(dst_trace[1].0, 4, "must pick next smallest-free seat 4");
        assert_eq!(dst_trace[2].0, 0, "release(2) returns 0");
        assert_eq!(dst_trace[3].0, 2, "must reclaim released seat 2");
        expect_ok_reply(rt_dst.process_event(&ev_release(63)).unwrap(), 0);
    }

    // ---- Cut C: Full (count = 64) + rejected reserve + release(37) + reclaim(37) ----
    let full_state_file = pair_dir.join("full_state.json");
    let canonical_bytes_full: usize;
    {
        let mut rt_src = ServeCoreRuntime::load(
            src.meta.clone(),
            empty_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(full_state_file.clone()),
                init_state: Some(src.full_init_state()),
                target_name: Some(src.target_name.into()),
                receipt_id: Some(src.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(src.abstract_mask(rt_src.state()), u64::MAX);
        // Full-capacity reserve MUST reject without changing state or seq
        expect_rejected(rt_src.process_event(&ev_reserve()).unwrap());
        assert_eq!(rt_src.durable_seq(), 0);
        let cp = rt_src
            .export_checkpoint(src_codec.as_ref(), schema.clone(), 0, None)
            .unwrap();
        canonical_bytes_full = cp.to_json().to_canonical_string().len();
        cp.save_atomic(&pair_dir.join("full.checkpoint.json"), cas.root())
            .unwrap();
    }
    {
        let cp =
            CanonicalCheckpoint::load_and_verify(&pair_dir.join("full.checkpoint.json")).unwrap();
        let _ = import_checkpoint_atomic(
            &cp,
            &CheckpointImportRequest {
                state_file: &full_state_file,
                target_meta: &dst.meta,
                expected_schema: &schema,
                target_codec: dst_codec.as_ref(),
                cas,
                kernel_id: kid,
                repo_root: Some(root),
                target_name: Some(dst.target_name),
                target_id: None,
                pinned_receipt_id: Some(dst.receipt_id),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: false,
                secret_handoff_file: None,
                crash_point: SwapCrashPoint::None,
            },
            |_| Ok(()),
        )
        .unwrap();
        let mut rt_dst = ServeCoreRuntime::load(
            dst.meta.clone(),
            empty_caps,
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(full_state_file.clone()),
                target_name: Some(dst.target_name.into()),
                receipt_id: Some(dst.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(dst.abstract_mask(rt_dst.state()), u64::MAX);
        expect_rejected(rt_dst.process_event(&ev_reserve()).unwrap());
        // Release seat 37 (exercises hi-half bit 5 on SplitMaskWasm too!) and reclaim it
        expect_ok_reply(rt_dst.process_event(&ev_release(37)).unwrap(), 0);
        assert_eq!(dst.abstract_mask(rt_dst.state()), u64::MAX ^ (1u64 << 37));
        expect_ok_reply(rt_dst.process_event(&ev_reserve()).unwrap(), 37);
        assert_eq!(dst.abstract_mask(rt_dst.state()), u64::MAX);
        expect_rejected(rt_dst.process_event(&ev_reserve()).unwrap());
    }

    // ---- Private ResidentDeltaStore restart/recovery work measurement for this pair ----
    let res_base = pair_dir.join("resident_store");
    let src_binding = ResumeBinding {
        behavior_id: src.meta.behavior_id,
        target_id: TargetId::new(dom_digest(src.target_name)),
        receipt_id: src.receipt_id,
        repr_id: src.repr_name.into(),
        core_kernel_id: kid,
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch: 1,
    };
    let mut rstore = ResidentDeltaStore::create_or_open(
        &res_base,
        cas.root(),
        src_binding.clone(),
        64,
        BTreeSet::new(),
    )
    .unwrap();
    // Append 4 private seat deltas (keys 0, 1, 2, 3 -> taken, then clear 1)
    for (idx, (k, v)) in [
        (0u64, Some(1u64)),
        (1, Some(1)),
        (2, Some(1)),
        (3, Some(1)),
        (1, None),
    ]
    .into_iter()
    .enumerate()
    {
        let seq = (idx + 1) as u32;
        let payload =
            encode_canonical_map_delta(RESIDENT_DEFAULT_SCHEMA_VERSION, 1, seq, k, v.unwrap_or(0))
                .to_vec();
        let prev = rstore.get(k);
        rstore.append_delta(k, v, prev, payload, vec![]).unwrap();
    }
    drop(rstore);
    let reopened =
        ResidentDeltaStore::open_existing(&res_base, cas.root(), src_binding, 64, BTreeSet::new())
            .unwrap();
    let rec_rep = reopened.recovery_report().clone();
    assert_eq!(rec_rep.replayed_deltas, 5);
    assert_eq!(reopened.entries().len(), 3); // keys {0, 2, 3}
    let res_cp = reopened
        .export_canonical_checkpoint(src.target_name, None, None)
        .unwrap();
    let dst_res_base = pair_dir.join("dst_resident_store");
    let dst_binding = ResumeBinding {
        behavior_id: dst.meta.behavior_id,
        target_id: TargetId::new(dom_digest(dst.target_name)),
        receipt_id: dst.receipt_id,
        repr_id: dst.repr_name.into(),
        core_kernel_id: kid,
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch: 2,
    };
    let dst_rstore = ResidentDeltaStore::import_canonical_checkpoint(
        &dst_res_base,
        cas.root(),
        dst_binding,
        &res_cp,
        None,
        64,
        BTreeSet::new(),
    )
    .unwrap();
    assert_eq!(dst_rstore.entries(), reopened.entries());

    let direct_bytes = if same_repr {
        Some(src.direct_bytes())
    } else {
        None
    };

    JsonValue::object(vec![
        ("pair", JsonValue::from(pair_tag.as_str())),
        ("src", JsonValue::from(src.name)),
        ("dst", JsonValue::from(dst.name)),
        ("src_target", JsonValue::from(src.target_name)),
        ("dst_target", JsonValue::from(dst.target_name)),
        ("src_repr", JsonValue::from(src.repr_name)),
        ("dst_repr", JsonValue::from(dst.repr_name)),
        ("is_fifth_impl_pair", JsonValue::Bool(is_fifth_pair)),
        ("cut_class", JsonValue::from(cut_class.as_str())),
        ("same_repr", JsonValue::Bool(same_repr)),
        (
            "direct_transfer_bytes",
            direct_bytes.map_or(JsonValue::Null, JsonValue::from),
        ),
        (
            "canonical_bytes_empty",
            JsonValue::from(canonical_bytes_empty),
        ),
        (
            "canonical_bytes_partial",
            JsonValue::from(canonical_bytes_partial),
        ),
        (
            "canonical_bytes_full",
            JsonValue::from(canonical_bytes_full),
        ),
        (
            "resident_snapshot_bytes_read",
            JsonValue::from(rec_rep.snapshot_bytes_read),
        ),
        (
            "resident_wal_bytes_read",
            JsonValue::from(rec_rep.wal_bytes_read),
        ),
        (
            "resident_replayed_deltas",
            JsonValue::from(rec_rep.replayed_deltas),
        ),
        (
            "resident_recovery_time_us",
            JsonValue::Uint(rec_rep.recovery_time_us),
        ),
        ("checkpoint_export_us", JsonValue::Uint(export_us)),
        ("checkpoint_import_us", JsonValue::Uint(import_us)),
        ("dst_boot_and_4step_us", JsonValue::Uint(boot_and_step_us)),
        (
            "code_only_refused_reason",
            code_only_refused_reason.map_or(JsonValue::Null, JsonValue::Str),
        ),
        (
            "cuts_verified",
            JsonValue::from("empty,partial_hole_tie,full"),
        ),
        ("passed", JsonValue::Bool(true)),
    ])
}

// ---------------------------------------------------------------------------
// 6. Suite 3: Specialized Direct Transfer & Byte-Cost Comparison
// ---------------------------------------------------------------------------

fn run_direct_vs_canonical_suite(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    work_dir: &Path,
    bitset_rv64: &SeatImplInfo,
    bitset_wasm: &SeatImplInfo,
    schema_v1_digest: Digest,
) -> JsonValue {
    let dir = work_dir.join("direct_transfer");
    fs::create_dir_all(&dir).unwrap();
    let empty_caps = CapabilityManifest {
        allowed_effects: vec![],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };
    let policy = CutValidationPolicy {
        known_schema_digests: vec![schema_v1_digest],
        required_obligation_kinds: vec![],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 0,
        secret_canaries: vec![],
    };

    // Execute live on BitsetRv64 to mask = 0b1011 (seats {0, 1, 3})
    let rv_state_file = dir.join("rv_state.json");
    let raw_mask_bytes: [u8; 8];
    let canonical_bytes: usize;
    {
        let mut rt = ServeCoreRuntime::load(
            bitset_rv64.meta.clone(),
            empty_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(rv_state_file.clone()),
                target_name: Some("rv64im".into()),
                receipt_id: Some(bitset_rv64.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        expect_ok_reply(rt.process_event(&ev_reserve()).unwrap(), 0);
        expect_ok_reply(rt.process_event(&ev_reserve()).unwrap(), 1);
        expect_ok_reply(rt.process_event(&ev_reserve()).unwrap(), 2);
        expect_ok_reply(rt.process_event(&ev_reserve()).unwrap(), 3);
        expect_ok_reply(rt.process_event(&ev_release(2)).unwrap(), 0);
        let word = rt.state()[0];
        assert_eq!(word, 0b1011u64);
        raw_mask_bytes = word.to_le_bytes();

        let cp = rt
            .export_checkpoint(&BuiltinReprCodec::Bitset64, seats_schema_v1(), 0, None)
            .unwrap();
        canonical_bytes = cp.to_json().to_canonical_string().len();
    }

    // Validate Direct transfer cut descriptor (BitsetRv64 -> BitsetWasm)
    let snap_digest = sha256(&raw_mask_bytes);
    let direct_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::Checkpoint,
        TransferMode::Direct,
        schema_v1_digest,
        snap_digest,
        1,
        5,
    );
    assert_eq!(
        validate_cut_descriptor(&direct_cut, &policy).decision,
        HandoffDecision::Eligible
    );

    // Boot BitsetWasm directly from the exact 8-byte raw word transfer!
    let transferred_word = u64::from_le_bytes(raw_mask_bytes);
    let mut rt_wasm = ServeCoreRuntime::load(
        bitset_wasm.meta.clone(),
        empty_caps.clone(),
        cas,
        kid,
        ServeCoreConfig {
            init_state: Some(vec![transferred_word]),
            target_name: Some("wasm_int".into()),
            receipt_id: Some(bitset_wasm.receipt_id),
            repo_root: Some(root.to_path_buf()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    expect_ok_reply(rt_wasm.process_event(&ev_reserve()).unwrap(), 2);
    assert_eq!(rt_wasm.state()[0], 0b1111u64);

    // Reverse Direct transfer (BitsetWasm -> BitsetRv64)
    let rev_bytes = rt_wasm.state()[0].to_le_bytes();
    let rev_cut = make_seats_cut_descriptor(
        bitset_wasm,
        bitset_rv64,
        CutClass::Checkpoint,
        TransferMode::Direct,
        schema_v1_digest,
        sha256(&rev_bytes),
        2,
        6,
    );
    assert_eq!(
        validate_cut_descriptor(&rev_cut, &policy).decision,
        HandoffDecision::Eligible
    );
    let mut rt_rv2 = ServeCoreRuntime::load(
        bitset_rv64.meta.clone(),
        empty_caps,
        cas,
        kid,
        ServeCoreConfig {
            init_state: Some(vec![u64::from_le_bytes(rev_bytes)]),
            target_name: Some("rv64im".into()),
            receipt_id: Some(bitset_rv64.receipt_id),
            repo_root: Some(root.to_path_buf()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    expect_ok_reply(rt_rv2.process_event(&ev_reserve()).unwrap(), 4);
    assert_eq!(rt_rv2.state()[0], 0b1_1111u64);

    // Validate CodeOnly cut on Checkpoint (same-repr/compatible-ABI) -> 0 transfer bytes
    let code_only_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::Checkpoint,
        TransferMode::CodeOnly,
        schema_v1_digest,
        snap_digest,
        3,
        7,
    );
    assert_eq!(
        validate_cut_descriptor(&code_only_cut, &policy).decision,
        HandoffDecision::Eligible
    );

    assert!(!raw_mask_bytes.is_empty() && raw_mask_bytes.len() < canonical_bytes);

    JsonValue::object(vec![
        ("code_only_bytes", JsonValue::Uint(0)),
        (
            "direct_transfer_bytes",
            JsonValue::from(raw_mask_bytes.len()),
        ),
        (
            "canonical_checkpoint_bytes",
            JsonValue::from(canonical_bytes),
        ),
        (
            "canonical_to_direct_ratio_x100",
            JsonValue::from((canonical_bytes * 100) / raw_mask_bytes.len()),
        ),
        ("bidirectional_direct_parity", JsonValue::Bool(true)),
        ("passed", JsonValue::Bool(true)),
    ])
}

// ---------------------------------------------------------------------------
// 7. Suite 4: Live Effectful Ledger (`funded_ledger`) & Worker (`rmq_pg_worker`)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn run_effectful_ledger_and_worker_suite(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    work_dir: &Path,
    ledger_meta: &MachineRuntimeMeta,
    ledger_rv64_rid: Digest,
    ledger_wasm_rid: Digest,
    worker_meta: &MachineRuntimeMeta,
    worker_rv64_rid: Digest,
    worker_wasm_rid: Digest,
) -> JsonValue {
    let dir = work_dir.join("effectful_handoff");
    fs::create_dir_all(&dir).unwrap();

    // ---- 4a. funded_ledger RV64 -> Wasm -> RV64 with pending outbox & DurableEffectIdentity ----
    let ledger_schema = CheckpointFieldSchema::default_from_meta(ledger_meta);
    let ledger_schema_digest = dom_digest("funded_ledger_schema_v1");
    let ledger_caps = CapabilityManifest {
        allowed_effects: vec!["transferred".into()],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };

    let fail_flag = Arc::new(Mutex::new(true));
    let seen_keys = Arc::new(Mutex::new(BTreeSet::new()));
    let applied_ids = Arc::new(Mutex::new(Vec::new()));
    let dup_ids = Arc::new(Mutex::new(Vec::new()));
    let obs = Arc::new(Mutex::new(BoundaryObs {
        owner_epoch: 1,
        clock_epoch: 1,
        clock_tick: 10,
        authority_valid: true,
    }));

    let mk_dispatcher = |epoch: u64| {
        let mut reg = ProfileRegistry::default();
        reg_durable_port(&mut reg, "transferred");
        let mut ports = BTreeSet::new();
        ports.insert("transferred".to_string());
        obs.lock().unwrap().owner_epoch = epoch;
        Box::new(DurableProfileDispatcher {
            behavior_id: ledger_meta.behavior_id,
            owner_epoch: epoch,
            registry: reg,
            dedup: DedupAssumption::UniqueEffectId,
            obs: Arc::clone(&obs),
            deliveries: Arc::new(Mutex::new(Vec::new())),
            receiver: LiveDedupReceiver {
                ports,
                fail_unavailable: Arc::clone(&fail_flag),
                seen_dedup_keys: Arc::clone(&seen_keys),
                applied_identities: Arc::clone(&applied_ids),
                duplicate_identities: Arc::clone(&dup_ids),
            },
        })
    };

    let state_file = dir.join("ledger_state.json");
    let out_log = dir.join("ledger_out.ndjson");
    let pre_handoff_id: DurableEffectIdentity;
    let pending_eff_copy: DispatchedEffect;
    let ledger_cp_bytes: usize;

    {
        let mut rt_rv = ServeCoreRuntime::load(
            ledger_meta.clone(),
            ledger_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some("rv64im".into()),
                receipt_id: Some(ledger_rv64_rid),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        rt_rv.set_effect_dispatcher(mk_dispatcher(1));

        // Transfer 200 from account 0 -> account 1 while receiver is unavailable -> pending outbox!
        let out = rt_rv
            .process_event(&parse_json(r#"{"handler":"transfer","args":[0,1,200]}"#).unwrap())
            .unwrap();
        assert!(matches!(
            out,
            EventOutcome::CommittedOutboxPending {
                durable_seq: 1,
                pending_outbox_entries: 1,
                ..
            }
        ));
        assert_eq!(rt_rv.state(), &[800, 700, 250, 100, 50, 50, 25, 25]);
        assert_eq!(rt_rv.state().iter().sum::<u64>(), 2000);

        // Rejected overdraft transfer(7, 0, 999) leaves state & pending outbox untouched
        expect_rejected(
            rt_rv
                .process_event(&parse_json(r#"{"handler":"transfer","args":[7,0,999]}"#).unwrap())
                .unwrap(),
        );
        assert_eq!(rt_rv.durable_seq(), 1);
        assert_eq!(rt_rv.pending_outbox_entries().len(), 1);
        pending_eff_copy = rt_rv.pending_outbox_entries()[0].effects[0].clone();
        pre_handoff_id = DurableEffectIdentity::derive(
            ledger_meta.behavior_id,
            &pending_eff_copy,
            &DedupAssumption::UniqueEffectId,
        );

        let cp = rt_rv
            .export_checkpoint(&BuiltinReprCodec::Direct, ledger_schema.clone(), 1, None)
            .unwrap();
        assert_eq!(cp.pending_outbox.len(), 1);
        let cp_eff_id = DurableEffectIdentity::derive(
            ledger_meta.behavior_id,
            &cp.pending_outbox[0].effects[0],
            &DedupAssumption::UniqueEffectId,
        );
        assert_eq!(cp_eff_id, pre_handoff_id);
        ledger_cp_bytes = cp.to_json().to_canonical_string().len();
        cp.save_atomic(&dir.join("ledger_rv_to_wasm.cp.json"), cas.root())
            .unwrap();

        // Validate CutDescriptor for OutstandingEffect cut (DrainRequired + CodeOnly refused!)
        let eff_policy = CutValidationPolicy {
            known_schema_digests: vec![ledger_schema_digest],
            required_obligation_kinds: vec!["pending_outbox".into()],
            min_owner_epoch: 1,
            allow_pending_drain: true,
            max_drain_steps: 4,
            min_remaining_deadline_ticks: 0,
            secret_canaries: vec![],
        };
        let eff_cut = CutDescriptor {
            old_realization: ledger_rv64_rid,
            new_realization: ledger_wasm_rid,
            old_root: dom_digest("ledger_rv64_root"),
            new_root: dom_digest("ledger_wasm_root"),
            cut_class: CutClass::OutstandingEffect,
            transfer_mode: TransferMode::Canonical,
            schema_digest: ledger_schema_digest,
            public_snapshot_digest: cp.checkpoint_sha256,
            owner_epoch: 1,
            owner_seq: 1,
            owner_fenced: true,
            pending_calls: 0,
            pending_outbox: 1,
            obligations_digest: pre_handoff_id.effect_id,
            obligation_kinds: vec!["pending_outbox".into()],
            remaining_deadline_ticks: None,
            clock_entropy_policy_digest: dom_digest("clock_policy_v1"),
            secret_blob_hash: None,
        };
        assert_eq!(
            validate_cut_descriptor(&eff_cut, &eff_policy).decision,
            HandoffDecision::DrainRequired { max_steps: 1 }
        );
        let mut bad_eff_cut = eff_cut;
        bad_eff_cut.transfer_mode = TransferMode::CodeOnly;
        assert!(matches!(
            validate_cut_descriptor(&bad_eff_cut, &eff_policy).decision,
            HandoffDecision::Refused { .. }
        ));
    }

    // Import onto Wasm, boot Wasm, drain carried-over pending outbox, verify exact receipt ID + dedup!
    let cp = CanonicalCheckpoint::load_and_verify(&dir.join("ledger_rv_to_wasm.cp.json")).unwrap();
    let imp_rep = import_checkpoint_atomic(
        &cp,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: ledger_meta,
            expected_schema: &ledger_schema,
            target_codec: &BuiltinReprCodec::Direct,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(ledger_wasm_rid),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();
    assert_eq!(imp_rep.pending_outbox_entries, 1);

    let post_handoff_id: DurableEffectIdentity;
    {
        *fail_flag.lock().unwrap() = false; // downstream receiver healthy on Wasm
        let mut rt_wasm = ServeCoreRuntime::load(
            ledger_meta.clone(),
            ledger_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log.clone()),
                target_name: Some("wasm_int".into()),
                receipt_id: Some(ledger_wasm_rid),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        assert_eq!(rt_wasm.state(), &[800, 700, 250, 100, 50, 50, 25, 25]);
        assert_eq!(rt_wasm.pending_outbox_entries().len(), 1);
        post_handoff_id = DurableEffectIdentity::derive(
            ledger_meta.behavior_id,
            &rt_wasm.pending_outbox_entries()[0].effects[0],
            &DedupAssumption::UniqueEffectId,
        );
        assert_eq!(
            post_handoff_id, pre_handoff_id,
            "DurableEffectIdentity must be bit-identical across RV64 -> Wasm handoff!"
        );

        let mut disp = mk_dispatcher(2);
        rt_wasm.set_effect_dispatcher(mk_dispatcher(2));
        let drained = rt_wasm.drain_outbox().unwrap();
        assert_eq!(drained, 1);
        assert!(rt_wasm.pending_outbox_entries().is_empty());
        assert_eq!(applied_ids.lock().unwrap().len(), 1);
        assert_eq!(applied_ids.lock().unwrap()[0], pre_handoff_id);

        // Replay exact same effect -> Receiver MUST return DuplicateAcked and NOT double-apply!
        disp.dispatch_single(&pending_eff_copy).unwrap();
        assert_eq!(applied_ids.lock().unwrap().len(), 1);
        assert_eq!(dup_ids.lock().unwrap().len(), 1);
        assert_eq!(dup_ids.lock().unwrap()[0], pre_handoff_id);

        // Execute transfer(1, 2, 150) on Wasm -> [800, 550, 400, 100, 50, 50, 25, 25]
        let out2 = rt_wasm
            .process_event(&parse_json(r#"{"handler":"transfer","args":[1,2,150]}"#).unwrap())
            .unwrap();
        assert!(matches!(out2, EventOutcome::Accepted { reply: 150, .. }));
        assert_eq!(rt_wasm.state(), &[800, 550, 400, 100, 50, 50, 25, 25]);
        assert_eq!(rt_wasm.state().iter().sum::<u64>(), 2000);

        let cp_back = rt_wasm
            .export_checkpoint(&BuiltinReprCodec::Direct, ledger_schema.clone(), 2, None)
            .unwrap();
        cp_back
            .save_atomic(&dir.join("ledger_wasm_to_rv.cp.json"), cas.root())
            .unwrap();
    }

    // Swap BACK Wasm -> RV64 and verify final transfer + conservation!
    let cp_back =
        CanonicalCheckpoint::load_and_verify(&dir.join("ledger_wasm_to_rv.cp.json")).unwrap();
    let _ = import_checkpoint_atomic(
        &cp_back,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: ledger_meta,
            expected_schema: &ledger_schema,
            target_codec: &BuiltinReprCodec::Direct,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: Some(ledger_rv64_rid),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();
    {
        let mut rt_rv2 = ServeCoreRuntime::load(
            ledger_meta.clone(),
            ledger_caps,
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(state_file.clone()),
                out_log: Some(out_log),
                target_name: Some("rv64im".into()),
                receipt_id: Some(ledger_rv64_rid),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        rt_rv2.set_effect_dispatcher(mk_dispatcher(3));
        assert_eq!(rt_rv2.state(), &[800, 550, 400, 100, 50, 50, 25, 25]);
        let out3 = rt_rv2
            .process_event(&parse_json(r#"{"handler":"transfer","args":[2,3,50]}"#).unwrap())
            .unwrap();
        assert!(matches!(out3, EventOutcome::Accepted { reply: 50, .. }));
        assert_eq!(rt_rv2.state(), &[800, 550, 350, 150, 50, 50, 25, 25]);
        assert_eq!(rt_rv2.state().iter().sum::<u64>(), 2000);
    }

    // ---- 4b. rmq_pg_worker RV64 -> Wasm preserving pending_ack receipt + dedup mask ----
    let worker_schema = CheckpointFieldSchema::default_from_meta(worker_meta);
    let worker_caps = CapabilityManifest {
        allowed_effects: vec![
            "worker_eff_0".into(),
            "worker_eff_1".into(),
            "worker_eff_2".into(),
        ],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };
    let worker_state_file = dir.join("worker_state.json");
    let worker_out_log = dir.join("worker_out.ndjson");
    let worker_cp_bytes: usize;
    {
        let mut rt_w_rv = ServeCoreRuntime::load(
            worker_meta.clone(),
            worker_caps.clone(),
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(worker_state_file.clone()),
                out_log: Some(worker_out_log.clone()),
                target_name: Some("rv64im".into()),
                receipt_id: Some(worker_rv64_rid),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        // Deliver msg 7 (tag 101, payload 42) and commit Postgres tx -> pending_ack_tag = 101!
        expect_ok_reply(
            rt_w_rv
                .process_event(
                    &parse_json(r#"{"handler":"rmq_deliver","args":[101,7,42]}"#).unwrap(),
                )
                .unwrap(),
            101,
        );
        expect_ok_reply(
            rt_w_rv
                .process_event(
                    &parse_json(r#"{"handler":"pg_commit_committed","args":[101]}"#).unwrap(),
                )
                .unwrap(),
            101,
        );
        // State durable words: processed_mask=1<<7, committed_count=1, has_pending_ack=1, tag=101, msg=7
        assert_eq!(rt_w_rv.state()[0], 1u64 << 7);
        assert_eq!(rt_w_rv.state()[1], 1);
        assert_eq!(rt_w_rv.state()[2], 1);
        assert_eq!(rt_w_rv.state()[3], 101);
        assert_eq!(rt_w_rv.state()[4], 7);

        let cp = rt_w_rv
            .export_checkpoint(&BuiltinReprCodec::Direct, worker_schema.clone(), 0, None)
            .unwrap();
        worker_cp_bytes = cp.to_json().to_canonical_string().len();
        cp.save_atomic(&dir.join("worker_rv_to_wasm.cp.json"), cas.root())
            .unwrap();
    }
    {
        let cp =
            CanonicalCheckpoint::load_and_verify(&dir.join("worker_rv_to_wasm.cp.json")).unwrap();
        let _ = import_checkpoint_atomic(
            &cp,
            &CheckpointImportRequest {
                state_file: &worker_state_file,
                target_meta: worker_meta,
                expected_schema: &worker_schema,
                target_codec: &BuiltinReprCodec::Direct,
                cas,
                kernel_id: kid,
                repo_root: Some(root),
                target_name: Some("wasm_int"),
                target_id: None,
                pinned_receipt_id: Some(worker_wasm_rid),
                memory_mode: None,
                execution_plan_id: None,
                host_capabilities: None,
                allow_budget_mismatch: false,
                secret_handoff_file: None,
                crash_point: SwapCrashPoint::None,
            },
            |_| Ok(()),
        )
        .unwrap();
        let mut rt_w_wa = ServeCoreRuntime::load(
            worker_meta.clone(),
            worker_caps,
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(worker_state_file),
                out_log: Some(worker_out_log),
                target_name: Some("wasm_int".into()),
                receipt_id: Some(worker_wasm_rid),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        // Pending ACK survived RV64 -> Wasm handoff: drain_outbox_ack(101) succeeds!
        expect_ok_reply(
            rt_w_wa
                .process_event(
                    &parse_json(r#"{"handler":"drain_outbox_ack","args":[101]}"#).unwrap(),
                )
                .unwrap(),
            101,
        );
        assert_eq!(rt_w_wa.state()[2], 0); // has_pending_ack cleared
        // Duplicate delivery of msg 7 with fresh delivery tag 202 -> ack_duplicate succeeds, count stays 1!
        expect_ok_reply(
            rt_w_wa
                .process_event(
                    &parse_json(r#"{"handler":"ack_duplicate","args":[202,7]}"#).unwrap(),
                )
                .unwrap(),
            202,
        );
        assert_eq!(rt_w_wa.state()[1], 1);
        // Re-delivering already-processed msg 7 via rmq_deliver MUST be rejected (dedup preserved)!
        expect_rejected(
            rt_w_wa
                .process_event(
                    &parse_json(r#"{"handler":"rmq_deliver","args":[203,7,42]}"#).unwrap(),
                )
                .unwrap(),
        );
        assert_eq!(rt_w_wa.state()[1], 1);
    }

    let (dedup_logical_apply_count, total_distinct_transfers_applied) = {
        let guard = applied_ids.lock().unwrap();
        let replayed = guard.iter().filter(|id| *id == &pre_handoff_id).count();
        (replayed, guard.len())
    };
    let dedup_duplicate_acked_count = dup_ids.lock().unwrap().len();

    JsonValue::object(vec![
        ("funded_ledger_bidir_rv64_wasm_rv64", JsonValue::Bool(true)),
        ("supply_conserved_2000", JsonValue::Bool(true)),
        (
            "pre_handoff_effect_id",
            JsonValue::Str(pre_handoff_id.effect_id.to_hex()),
        ),
        (
            "post_handoff_effect_id",
            JsonValue::Str(post_handoff_id.effect_id.to_hex()),
        ),
        (
            "effect_id_preserved_exact",
            JsonValue::Bool(pre_handoff_id == post_handoff_id),
        ),
        (
            "dedup_logical_apply_count",
            JsonValue::from(dedup_logical_apply_count),
        ),
        (
            "total_distinct_transfers_applied",
            JsonValue::from(total_distinct_transfers_applied),
        ),
        (
            "dedup_duplicate_acked_count",
            JsonValue::from(dedup_duplicate_acked_count),
        ),
        ("ledger_checkpoint_bytes", JsonValue::from(ledger_cp_bytes)),
        ("rmq_pg_worker_rv64_to_wasm", JsonValue::Bool(true)),
        ("worker_pending_ack_preserved", JsonValue::Bool(true)),
        ("worker_dedup_preserved", JsonValue::Bool(true)),
        ("worker_checkpoint_bytes", JsonValue::from(worker_cp_bytes)),
        ("passed", JsonValue::Bool(true)),
    ])
}

// ---------------------------------------------------------------------------
// 8. Suite 5: Versioned Schema Migration (Reversible v1 <-> v2 + One-Way Refusal)
// ---------------------------------------------------------------------------

fn run_schema_migration_suite(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    work_dir: &Path,
    bitset_rv64: &SeatImplInfo,
    bitset_wasm: &SeatImplInfo,
) -> JsonValue {
    let dir = work_dir.join("schema_migration");
    fs::create_dir_all(&dir).unwrap();
    let empty_caps = CapabilityManifest {
        allowed_effects: vec![],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };

    let schema_v1 = seats_schema_v1();
    let schema_v2 = seats_schema_v2();
    let schema_oneway = seats_schema_oneway_agg();
    let v1_dig = dom_digest("seats_schema_v1");
    let v2_dig = dom_digest("seats_schema_v2");
    let oneway_rev_dig = dom_digest("seats_oneway_reverse_forbidden");

    // 5a. Reversible bijective migration: v1 (RV64) -> v2 (Wasm) -> v1 (RV64)
    let state_file = dir.join("mig_state.json");
    let mut rt_v1 = ServeCoreRuntime::load(
        bitset_rv64.meta.clone(),
        empty_caps.clone(),
        cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            target_name: Some("rv64im".into()),
            receipt_id: Some(bitset_rv64.receipt_id),
            repo_root: Some(root.to_path_buf()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    expect_ok_reply(rt_v1.process_event(&ev_reserve()).unwrap(), 0);
    expect_ok_reply(rt_v1.process_event(&ev_reserve()).unwrap(), 1);
    expect_ok_reply(rt_v1.process_event(&ev_reserve()).unwrap(), 2);
    expect_ok_reply(rt_v1.process_event(&ev_release(1)).unwrap(), 0);
    assert_eq!(rt_v1.state(), &[0b101u64]);

    let cp_v1 = rt_v1
        .export_checkpoint(&BuiltinReprCodec::Bitset64, schema_v1.clone(), 0, None)
        .unwrap();
    drop(rt_v1);

    // Forward lift v1 -> v2 (adds redundant count_v2 = len(taken_v2))
    let CanonicalValue::SetU64(ref elems) = cp_v1.canonical_state[0].value else {
        panic!("expected set_u64");
    };
    let cp_v2 = CanonicalCheckpoint::build(
        cp_v1.behavior_id,
        cp_v1.source_receipt_id,
        cp_v1.source_target.clone(),
        "bitset_v2".into(),
        schema_v2.clone(),
        vec![
            CanonicalStateField {
                name: "taken_v2".into(),
                value: CanonicalValue::SetU64(elems.clone()),
            },
            CanonicalStateField {
                name: "count_v2".into(),
                value: CanonicalValue::Scalar(elems.len() as u64),
            },
        ],
        cp_v1.epoch,
        cp_v1.sequence_num,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();

    // Validate reversible v1 -> v2 cut via Tier 1 handoff
    let mig_policy = CutValidationPolicy {
        known_schema_digests: vec![v1_dig, v2_dig],
        required_obligation_kinds: vec![],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 0,
        secret_canaries: vec![],
    };
    let fwd_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::ReprChanging,
        TransferMode::Canonical,
        v2_dig,
        cp_v2.checkpoint_sha256,
        1,
        cp_v2.sequence_num,
    );
    assert_eq!(
        validate_cut_descriptor(&fwd_cut, &mig_policy).decision,
        HandoffDecision::Eligible
    );

    // Import v2 onto Wasm via SeatsV2Codec
    let _ = import_checkpoint_atomic(
        &cp_v2,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: &bitset_wasm.meta,
            expected_schema: &schema_v2,
            target_codec: &SeatsV2Codec,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(bitset_wasm.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();

    // Boot Wasm, execute reserve() -> 1, export v2, project BACK v2 -> v1, import onto RV64!
    let mut rt_v2 = ServeCoreRuntime::load(
        bitset_wasm.meta.clone(),
        empty_caps.clone(),
        cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            target_name: Some("wasm_int".into()),
            receipt_id: Some(bitset_wasm.receipt_id),
            repo_root: Some(root.to_path_buf()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(rt_v2.state(), &[0b101u64]);
    expect_ok_reply(rt_v2.process_event(&ev_reserve()).unwrap(), 1);
    assert_eq!(rt_v2.state(), &[0b111u64]);
    let cp_v2_post = rt_v2
        .export_checkpoint(&SeatsV2Codec, schema_v2, 1, None)
        .unwrap();
    drop(rt_v2);

    // Reverse project v2 -> v1
    let CanonicalValue::SetU64(ref elems2) = cp_v2_post.canonical_state[0].value else {
        panic!("expected taken_v2");
    };
    let cp_back_v1 = CanonicalCheckpoint::build(
        cp_v2_post.behavior_id,
        cp_v2_post.source_receipt_id,
        cp_v2_post.source_target.clone(),
        "bitset".into(),
        schema_v1.clone(),
        vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(elems2.clone()),
        }],
        cp_v2_post.epoch,
        cp_v2_post.sequence_num,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();
    let rev_cut = make_seats_cut_descriptor(
        bitset_wasm,
        bitset_rv64,
        CutClass::ReprChanging,
        TransferMode::Canonical,
        v1_dig,
        cp_back_v1.checkpoint_sha256,
        2,
        cp_back_v1.sequence_num,
    );
    assert_eq!(
        validate_cut_descriptor(&rev_cut, &mig_policy).decision,
        HandoffDecision::Eligible
    );
    let _ = import_checkpoint_atomic(
        &cp_back_v1,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: &bitset_rv64.meta,
            expected_schema: &schema_v1,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: Some(bitset_rv64.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();
    let mut rt_v1_back = ServeCoreRuntime::load(
        bitset_rv64.meta.clone(),
        empty_caps,
        cas,
        kid,
        ServeCoreConfig {
            state_file: Some(state_file.clone()),
            target_name: Some("rv64im".into()),
            receipt_id: Some(bitset_rv64.receipt_id),
            repo_root: Some(root.to_path_buf()),
            ..ServeCoreConfig::default()
        },
    )
    .unwrap();
    assert_eq!(rt_v1_back.state(), &[0b111u64]);
    expect_ok_reply(rt_v1_back.process_event(&ev_reserve()).unwrap(), 3);
    drop(rt_v1_back);

    // 5b. Labeled one-way irreversible schema migration (`DetailedSeatsV1 -> AggregateCountV2`):
    //     Two distinct detailed states `{0}` (mask 1) and `{1}` (mask 2) collide to `occupied_count = 1`.
    let agg_from_seat0 = 1u64.count_ones() as u64;
    let agg_from_seat1 = 2u64.count_ones() as u64;
    assert_eq!(agg_from_seat0, 1);
    assert_eq!(agg_from_seat1, 1);

    let cp_oneway = CanonicalCheckpoint::build(
        bitset_rv64.meta.behavior_id,
        bitset_rv64.receipt_id,
        "rv64im".into(),
        "aggregate_count_oneway".into(),
        schema_oneway,
        vec![CanonicalStateField {
            name: "occupied_count".into(),
            value: CanonicalValue::Scalar(1),
        }],
        3,
        10,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();

    // Reverse rollback refusal #1: Tier 1 handoff descriptor validation refuses unknown/unregistered reverse schema
    let bad_rev_cut = make_seats_cut_descriptor(
        bitset_wasm,
        bitset_rv64,
        CutClass::ReprChanging,
        TransferMode::Canonical,
        oneway_rev_dig,
        cp_oneway.checkpoint_sha256,
        3,
        10,
    );
    let rev_handoff_dec = validate_cut_descriptor(&bad_rev_cut, &mig_policy);
    let handoff_refusal = match rev_handoff_dec.decision {
        HandoffDecision::Refused { reason } => reason,
        other => panic!("expected one-way reverse handoff refusal, got {other:?}"),
    };
    assert_eq!(handoff_refusal, "unknown_schema");

    // Reverse rollback refusal #2: import_checkpoint_atomic refuses incompatible schema (`occupied_count` != `taken`)
    let imp_err = import_checkpoint_atomic(
        &cp_oneway,
        &CheckpointImportRequest {
            state_file: &state_file,
            target_meta: &bitset_rv64.meta,
            expected_schema: &schema_v1,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: Some(bitset_rv64.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(
        imp_err.contains("incompatible checkpoint schema"),
        "{imp_err}"
    );

    // Reverse rollback refusal #3: destination codec refuses missing detailed `taken` set
    let codec_err = BuiltinReprCodec::Bitset64
        .import_public(&cp_oneway.canonical_state, 1)
        .unwrap_err();
    assert!(codec_err.contains("missing 'taken'"), "{codec_err}");

    JsonValue::object(vec![
        ("reversible_v1_v2_v1_live_passed", JsonValue::Bool(true)),
        (
            "one_way_collision_witness_1_and_2_eq_1",
            JsonValue::Bool(true),
        ),
        (
            "one_way_reverse_handoff_refusal",
            JsonValue::Str(handoff_refusal),
        ),
        ("one_way_reverse_import_refusal", JsonValue::Str(imp_err)),
        ("one_way_reverse_codec_refusal", JsonValue::Str(codec_err)),
        ("passed", JsonValue::Bool(true)),
    ])
}

// ---------------------------------------------------------------------------
// 9. Suite 6: All 6 Mandatory Live Fault & Negative Tests + Equal-Bytes Check
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn run_fault_and_negative_suite(
    cas: &CasStore,
    root: &Path,
    kid: CoreKernelId,
    work_dir: &Path,
    bitset_rv64: &SeatImplInfo,
    bitset_wasm: &SeatImplInfo,
    sorted_wasm: &SeatImplInfo,
    ledger_meta: &MachineRuntimeMeta,
    ledger_rv64_rid: Digest,
) -> JsonValue {
    let dir = work_dir.join("faults_and_negatives");
    fs::create_dir_all(&dir).unwrap();
    let seats_schema = seats_schema_v1();
    let ledger_schema = CheckpointFieldSchema::default_from_meta(ledger_meta);
    let schema_v1_dig = dom_digest("seats_schema_v1");
    let empty_caps = CapabilityManifest {
        allowed_effects: vec![],
        allow_tcp_send: false,
        max_timer_delay_ms: None,
        tcp_bind: None,
    };

    // ---- Fault/Neg 1: Incompatible schemas ----
    let seats_cp_sample = CanonicalCheckpoint::build(
        bitset_rv64.meta.behavior_id,
        bitset_rv64.receipt_id,
        "rv64im".into(),
        "bitset".into(),
        seats_schema.clone(),
        vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(vec![0, 2]),
        }],
        1,
        2,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();

    // 1a. Cross-behavior seats -> funded_ledger rejected
    let neg1a_state = dir.join("neg1a_ledger_state.json");
    let neg1a_err = import_checkpoint_atomic(
        &seats_cp_sample,
        &CheckpointImportRequest {
            state_file: &neg1a_state,
            target_meta: ledger_meta,
            expected_schema: &ledger_schema,
            target_codec: &BuiltinReprCodec::Direct,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: Some(ledger_rv64_rid),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(neg1a_err.contains("behavior_id"), "{neg1a_err}");
    assert!(!neg1a_state.exists());

    // 1b. Same-behavior incompatible schema_fields rejected
    let neg1b_state = dir.join("neg1b_seats_state.json");
    let bad_schema = vec![CheckpointFieldSchema {
        name: "taken".into(),
        ty: "Map<U64,U64>".into(),
        word_count: 1,
        durability: CheckpointFieldDurability::Durable,
    }];
    let neg1b_err = import_checkpoint_atomic(
        &seats_cp_sample,
        &CheckpointImportRequest {
            state_file: &neg1b_state,
            target_meta: &bitset_wasm.meta,
            expected_schema: &bad_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(bitset_wasm.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(
        neg1b_err.contains("incompatible checkpoint schema"),
        "{neg1b_err}"
    );
    assert!(!neg1b_state.exists());

    // 1c. Handoff descriptor validation rejects unknown schema digest
    let neg1c_pol = CutValidationPolicy {
        known_schema_digests: vec![schema_v1_dig],
        required_obligation_kinds: vec![],
        min_owner_epoch: 1,
        allow_pending_drain: false,
        max_drain_steps: 0,
        min_remaining_deadline_ticks: 0,
        secret_canaries: vec![],
    };
    let neg1c_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::ReprChanging,
        TransferMode::Canonical,
        dom_digest("unknown_incompatible_schema"),
        seats_cp_sample.checkpoint_sha256,
        1,
        2,
    );
    assert_eq!(
        validate_cut_descriptor(&neg1c_cut, &neg1c_pol).decision,
        HandoffDecision::Refused {
            reason: "unknown_schema".into()
        }
    );

    // ---- Fault/Neg 2: Stale private resume images (epoch/receipt/target/repr + unfenced owner) ----
    let stale_store_base = dir.join("stale_private_store");
    let orig_binding = ResumeBinding {
        behavior_id: bitset_rv64.meta.behavior_id,
        target_id: TargetId::new(dom_digest("rv64im")),
        receipt_id: bitset_rv64.receipt_id,
        repr_id: "bitset".into(),
        core_kernel_id: kid,
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch: 5,
    };
    {
        let mut store = ResidentDeltaStore::create_or_open(
            &stale_store_base,
            cas.root(),
            orig_binding.clone(),
            64,
            BTreeSet::new(),
        )
        .unwrap();
        let d = encode_canonical_map_delta(RESIDENT_DEFAULT_SCHEMA_VERSION, 5, 1, 0, 1).to_vec();
        store.append_delta(0, Some(1), None, d, vec![]).unwrap();
    }
    let mut wrong_epoch = orig_binding.clone();
    wrong_epoch.epoch = 4;
    let err_epoch = ResidentDeltaStore::open_existing(
        &stale_store_base,
        cas.root(),
        wrong_epoch,
        64,
        BTreeSet::new(),
    )
    .err()
    .unwrap();
    assert!(matches!(
        err_epoch,
        DeltaValidationError::StaleOrFutureEpoch { .. }
    ));

    let mut wrong_receipt = orig_binding.clone();
    wrong_receipt.receipt_id = bitset_wasm.receipt_id;
    let err_receipt = ResidentDeltaStore::open_existing(
        &stale_store_base,
        cas.root(),
        wrong_receipt,
        64,
        BTreeSet::new(),
    )
    .err()
    .unwrap();
    assert!(matches!(
        err_receipt,
        DeltaValidationError::ReceiptBindingMismatch { .. }
    ));

    let mut wrong_target = orig_binding.clone();
    wrong_target.target_id = TargetId::new(dom_digest("wasm_int"));
    let err_target = ResidentDeltaStore::open_existing(
        &stale_store_base,
        cas.root(),
        wrong_target,
        64,
        BTreeSet::new(),
    )
    .err()
    .unwrap();
    assert!(matches!(
        err_target,
        DeltaValidationError::TargetBindingMismatch { .. }
    ));

    let mut wrong_repr = orig_binding;
    wrong_repr.repr_id = "sorted_set".into();
    let err_repr = ResidentDeltaStore::open_existing(
        &stale_store_base,
        cas.root(),
        wrong_repr,
        64,
        BTreeSet::new(),
    )
    .err()
    .unwrap();
    assert!(matches!(
        err_repr,
        DeltaValidationError::ReprBindingMismatch { .. }
    ));

    // Stale checkpoint epoch/seq replay rejected by import_checkpoint_atomic
    let stale_cp_state = dir.join("stale_cp_state.json");
    let fresh_cp = CanonicalCheckpoint::build(
        bitset_rv64.meta.behavior_id,
        bitset_rv64.receipt_id,
        "rv64im".into(),
        "bitset".into(),
        seats_schema.clone(),
        vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(vec![0, 1, 2]),
        }],
        5,
        10,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();
    let _ = import_checkpoint_atomic(
        &fresh_cp,
        &CheckpointImportRequest {
            state_file: &stale_cp_state,
            target_meta: &bitset_wasm.meta,
            expected_schema: &seats_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(bitset_wasm.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap();
    // Active epoch is now 6, active seq is 10 -> replaying epoch=1, seq=2 MUST fail!
    let stale_cp_err = import_checkpoint_atomic(
        &seats_cp_sample,
        &CheckpointImportRequest {
            state_file: &stale_cp_state,
            target_meta: &bitset_rv64.meta,
            expected_schema: &seats_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: Some(bitset_rv64.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(
        stale_cp_err.contains("stale checkpoint rejected"),
        "{stale_cp_err}"
    );

    // Unfenced owner & epoch regression rejected by handoff::validate_cut_descriptor
    let mut unfenced_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::Checkpoint,
        TransferMode::Canonical,
        schema_v1_dig,
        fresh_cp.checkpoint_sha256,
        5,
        10,
    );
    unfenced_cut.owner_fenced = false;
    assert_eq!(
        validate_cut_descriptor(&unfenced_cut, &neg1c_pol).decision,
        HandoffDecision::Refused {
            reason: "unfenced_owner".into()
        }
    );
    let reg_pol = CutValidationPolicy {
        min_owner_epoch: 6,
        ..neg1c_pol.clone()
    };
    unfenced_cut.owner_fenced = true;
    assert_eq!(
        validate_cut_descriptor(&unfenced_cut, &reg_pol).decision,
        HandoffDecision::Refused {
            reason: "epoch_regression".into()
        }
    );

    // ---- Fault/Neg 3 & 4: Interrupted Compaction across ALL 3 CompactionCrashPoints
    //      with live pending DurableProfileDispatcher outbox receipt + post-recovery handoff! ----
    let mut compaction_crash_results = Vec::new();
    let crash_points = [
        ("AfterTempSnapshot", CompactionCrashPoint::AfterTempSnapshot),
        (
            "AfterJournalBeforeSwap",
            CompactionCrashPoint::AfterJournalBeforeSwap,
        ),
        (
            "AfterSnapshotSwapBeforeWalReset",
            CompactionCrashPoint::AfterSnapshotSwapBeforeWalReset,
        ),
    ];
    for (cp_idx, (cp_name, crash_pt)) in crash_points.into_iter().enumerate() {
        let store_path = dir.join(format!("compact_crash_{cp_name}"));
        let binding = ResumeBinding {
            behavior_id: ledger_meta.behavior_id,
            target_id: TargetId::new(dom_digest("rv64im")),
            receipt_id: ledger_rv64_rid,
            repr_id: "resident_kv".into(),
            core_kernel_id: kid,
            schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
            epoch: (cp_idx as u64) + 1,
        };
        let mut store = ResidentDeltaStore::create_or_open(
            &store_path,
            cas.root(),
            binding.clone(),
            64,
            BTreeSet::new(),
        )
        .unwrap();

        let fail_flag = Arc::new(Mutex::new(false));
        let seen = Arc::new(Mutex::new(BTreeSet::new()));
        let applied = Arc::new(Mutex::new(Vec::new()));
        let dups = Arc::new(Mutex::new(Vec::new()));
        let mut reg = ProfileRegistry::default();
        reg_durable_port(&mut reg, "transferred");
        let mut ports = BTreeSet::new();
        ports.insert("transferred".into());
        let mut disp = DurableProfileDispatcher {
            behavior_id: ledger_meta.behavior_id,
            owner_epoch: binding.epoch,
            registry: reg,
            dedup: DedupAssumption::UniqueEffectId,
            obs: Arc::new(Mutex::new(BoundaryObs {
                owner_epoch: binding.epoch,
                clock_epoch: 1,
                clock_tick: 10,
                authority_valid: true,
            })),
            deliveries: Arc::new(Mutex::new(Vec::new())),
            receiver: LiveDedupReceiver {
                ports,
                fail_unavailable: Arc::clone(&fail_flag),
                seen_dedup_keys: Arc::clone(&seen),
                applied_identities: Arc::clone(&applied),
                duplicate_identities: Arc::clone(&dups),
            },
        };
        let caps = CapabilityManifest {
            allowed_effects: vec!["transferred".into()],
            allow_tcp_send: false,
            max_timer_delay_ms: None,
            tcp_bind: None,
        };

        // Commit 3 durable deltas (delta #2 carries a pending durable receipt!)
        let mut committed_id: Option<DurableEffectIdentity> = None;
        for (k, v, with_eff) in [(1u64, 100u64, false), (2, 200, true), (3, 300, false)] {
            let effs = if with_eff {
                vec![ProposedEffect {
                    effect_id: 0,
                    port_name: "transferred".into(),
                    record: EffectRecord {
                        tag: 0,
                        arg0: 0,
                        arg1: k,
                        arg2: v,
                    },
                    payload_bytes: 24,
                    initialized: true,
                    epoch_deadline: None,
                    secret_present: false,
                    expected_law: Some(ObservableProfileLaw::canonical(ProfileKind::Durable)),
                }]
            } else {
                vec![]
            };
            match disp
                .commit_resident_delta(&mut store, &caps, (k, v, effs, true))
                .unwrap()
            {
                ResidentDeltaOutcome::Committed(_, ids, _, _) => {
                    if with_eff {
                        committed_id = Some(ids[0].clone());
                    }
                }
                other => panic!("expected Committed, got {other:?}"),
            }
        }
        let expected_id = committed_id.unwrap();
        assert_eq!(store.active_seq(), 3);
        assert_eq!(store.pending_outbox().len(), 1);

        // Inject crash MID-COMPACTION!
        let crash_err = store.compact_with_crash_point(crash_pt).unwrap_err();
        assert_eq!(
            crash_err,
            DeltaValidationError::CompactionAbortedAtCrashPoint(crash_pt)
        );
        drop(store);

        // Reopen & recover cleanly — zero lost deltas, zero lost pending receipts!
        let recovered = ResidentDeltaStore::open_existing(
            &store_path,
            cas.root(),
            binding.clone(),
            64,
            BTreeSet::new(),
        )
        .unwrap();
        let action_str = match recovered.recovery_report().compaction_action {
            CompactionRecoveryAction::RemovedOrphanTempSnapshot => "removed_orphan_temp_snapshot",
            CompactionRecoveryAction::RolledBackPreparedCompaction { .. } => {
                "rolled_back_prepared_compaction"
            }
            CompactionRecoveryAction::RolledForwardSwappedCompaction { .. } => {
                "rolled_forward_swapped_compaction"
            }
            ref other => panic!("unexpected recovery action for {cp_name}: {other:?}"),
        };
        assert_eq!(recovered.active_seq(), 3);
        assert_eq!(recovered.get(1), Some(100));
        assert_eq!(recovered.get(2), Some(200));
        assert_eq!(recovered.get(3), Some(300));
        assert_eq!(recovered.pending_outbox().len(), 1);
        let recovered_id = DurableEffectIdentity::derive(
            ledger_meta.behavior_id,
            &recovered.pending_outbox()[0].effects[0],
            &DedupAssumption::UniqueEffectId,
        );
        assert_eq!(recovered_id, expected_id);

        // Export canonical checkpoint after crash recovery -> import on destination target -> dispatch + dedup!
        let cp = recovered
            .export_canonical_checkpoint("rv64im", None, None)
            .unwrap();
        let dst_path = dir.join(format!("compact_post_handoff_{cp_name}"));
        let dst_binding = ResumeBinding {
            target_id: TargetId::new(dom_digest("wasm_int")),
            epoch: binding.epoch + 1,
            ..binding
        };
        let mut dst_store = ResidentDeltaStore::import_canonical_checkpoint(
            &dst_path,
            cas.root(),
            dst_binding.clone(),
            &cp,
            None,
            64,
            BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(dst_store.entries(), recovered.entries());
        assert_eq!(dst_store.pending_outbox().len(), 1);
        let dst_eff = dst_store.pending_outbox()[0].effects[0].clone();
        disp.owner_epoch = dst_binding.epoch;
        disp.obs.lock().unwrap().owner_epoch = dst_binding.epoch;
        let deliveries = disp.dispatch_resident_outbox(&mut dst_store).unwrap();
        assert_eq!(deliveries.len(), 1);
        assert_eq!(deliveries[0].0, expected_id);
        assert_eq!(deliveries[0].1, ReceiverOutcome::Applied);
        assert!(dst_store.pending_outbox().is_empty());

        // Replay exact same effect -> DuplicateAcked, logical_apply_count stays 1!
        disp.dispatch_single(&dst_eff).unwrap();
        assert_eq!(applied.lock().unwrap().len(), 1);
        assert_eq!(dups.lock().unwrap().len(), 1);

        compaction_crash_results.push(JsonValue::object(vec![
            ("crash_point", JsonValue::from(cp_name)),
            ("recovery_action", JsonValue::from(action_str)),
            ("deltas_preserved", JsonValue::Bool(true)),
            ("receipt_id_preserved", JsonValue::Bool(true)),
            ("post_recovery_handoff_and_dedup", JsonValue::Bool(true)),
        ]));
    }

    // Also verify interrupted checkpoint replacement rollback (`SwapCrashPoint::AfterStateBeforeOutbox`)
    let swap_crash_state = dir.join("swap_crash_state.json");
    {
        let mut rt = ServeCoreRuntime::load(
            bitset_rv64.meta.clone(),
            empty_caps,
            cas,
            kid,
            ServeCoreConfig {
                state_file: Some(swap_crash_state.clone()),
                target_name: Some("rv64im".into()),
                receipt_id: Some(bitset_rv64.receipt_id),
                repo_root: Some(root.to_path_buf()),
                ..ServeCoreConfig::default()
            },
        )
        .unwrap();
        expect_ok_reply(rt.process_event(&ev_reserve()).unwrap(), 0);
        assert_eq!(rt.state(), &[1u64]);
    }
    let swap_cp = CanonicalCheckpoint::build(
        bitset_rv64.meta.behavior_id,
        bitset_rv64.receipt_id,
        "rv64im".into(),
        "bitset".into(),
        seats_schema.clone(),
        vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(vec![0, 1, 2, 3]),
        }],
        1,
        4,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();
    let swap_err = import_checkpoint_atomic(
        &swap_cp,
        &CheckpointImportRequest {
            state_file: &swap_crash_state,
            target_meta: &bitset_wasm.meta,
            expected_schema: &seats_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(bitset_wasm.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::AfterStateBeforeOutbox,
        },
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(
        swap_err.contains("simulated crash during replacement"),
        "{swap_err}"
    );
    let swap_rec = recover_interrupted_replacement(&swap_crash_state, cas.root()).unwrap();
    assert!(matches!(
        swap_rec,
        SwapRecoveryOutcome::RolledBackInterruptedSwap {
            restored_seq: 1,
            ..
        }
    ));
    let restored_file =
        DurableStateFile::load_and_verify(&swap_crash_state, bitset_rv64.meta.behavior_id).unwrap();
    assert_eq!(restored_file.seq, 1);
    assert_eq!(restored_file.durable_words, vec![1u64]);

    // ---- Fault/Neg 5: Insufficient destination size / out-of-domain import ----
    // 5a. SortedSet64 destination buffer of 10 words rejecting 12 seats
    let twelve_seats = vec![CanonicalStateField {
        name: "taken".into(),
        value: CanonicalValue::SetU64((0..12u64).collect()),
    }];
    let cap_sorted_err = BuiltinReprCodec::SortedSet64
        .import_public(&twelve_seats, 10)
        .unwrap_err();
    assert!(
        cap_sorted_err.contains("cannot hold 12 elements"),
        "{cap_sorted_err}"
    );

    // 5b. Bitset64 & SplitMaskCodec rejecting out-of-range seat index 64
    let oob_seat = vec![CanonicalStateField {
        name: "taken".into(),
        value: CanonicalValue::SetU64(vec![0, 64]),
    }];
    let oob_bitset_err = BuiltinReprCodec::Bitset64
        .import_public(&oob_seat, 1)
        .unwrap_err();
    assert!(oob_bitset_err.contains("out of range"), "{oob_bitset_err}");
    let oob_split_err = SplitMaskCodec.import_public(&oob_seat, 2).unwrap_err();
    assert!(oob_split_err.contains("out of range"), "{oob_split_err}");

    // 5c. ResidentDeltaStore::import_canonical_checkpoint rejecting max_keys=8 for 12 keys
    let big_base = dir.join("big_kv_store");
    let big_bind = ResumeBinding {
        behavior_id: bitset_rv64.meta.behavior_id,
        target_id: TargetId::new(dom_digest("rv64im")),
        receipt_id: bitset_rv64.receipt_id,
        repr_id: "resident_kv".into(),
        core_kernel_id: kid,
        schema_version: RESIDENT_DEFAULT_SCHEMA_VERSION,
        epoch: 1,
    };
    let mut big_store = ResidentDeltaStore::create_or_open(
        &big_base,
        cas.root(),
        big_bind.clone(),
        64,
        BTreeSet::new(),
    )
    .unwrap();
    for k in 0..12u64 {
        let v = k * 10;
        let payload =
            encode_canonical_map_delta(RESIDENT_DEFAULT_SCHEMA_VERSION, 1, (k + 1) as u32, k, v)
                .to_vec();
        big_store
            .append_delta(k, Some(v), None, payload, vec![])
            .unwrap();
    }
    let big_cp = big_store
        .export_canonical_checkpoint("rv64im", None, None)
        .unwrap();
    let small_dst_err = ResidentDeltaStore::import_canonical_checkpoint(
        &dir.join("small_kv_dst"),
        cas.root(),
        ResumeBinding {
            epoch: 2,
            ..big_bind
        },
        &big_cp,
        None,
        8, // max_keys = 8 < 12 exported keys!
        BTreeSet::new(),
    )
    .err()
    .unwrap();
    assert!(small_dst_err.contains("max 8"), "{small_dst_err}");

    // 5d. Capacity-32 destination validator inside import_checkpoint_atomic rejecting seat 40
    let seat40_cp = CanonicalCheckpoint::build(
        bitset_rv64.meta.behavior_id,
        bitset_rv64.receipt_id,
        "rv64im".into(),
        "bitset".into(),
        seats_schema.clone(),
        vec![CanonicalStateField {
            name: "taken".into(),
            value: CanonicalValue::SetU64(vec![0, 40]),
        }],
        1,
        2,
        vec![],
        SecretHandoffMeta::default(),
    )
    .unwrap();
    let cap32_state = dir.join("cap32_state.json");
    let cap32_err = import_checkpoint_atomic(
        &seat40_cp,
        &CheckpointImportRequest {
            state_file: &cap32_state,
            target_meta: &bitset_wasm.meta,
            expected_schema: &seats_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(bitset_wasm.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |words| {
            if (words[0] >> 32) != 0 {
                Err(
                    "out-of-domain import: destination capacity is 32 seats (upper bits non-zero)"
                        .into(),
                )
            } else {
                Ok(())
            }
        },
    )
    .unwrap_err();
    assert!(cap32_err.contains("capacity is 32"), "{cap32_err}");
    assert!(!cap32_state.exists());

    // ---- Fault/Neg 7 (Bonus): Equal raw bytes with different live invariants -> CodeOnly refused! ----
    let raw_word: u64 = 0b11; // exact same 8 bytes [3, 0, 0, 0, 0, 0, 0, 0]
    let taken_mask_next_seat = (!raw_word).trailing_zeros() as u64; // seat 2
    let free_mask_next_seat = raw_word.trailing_zeros() as u64; // seat 0
    assert_ne!(taken_mask_next_seat, free_mask_next_seat);
    let eq_bytes_cut = make_seats_cut_descriptor(
        bitset_rv64,
        sorted_wasm,
        CutClass::ReprChanging,
        TransferMode::CodeOnly,
        schema_v1_dig,
        sha256(&raw_word.to_le_bytes()),
        1,
        2,
    );
    let eq_bytes_dec = validate_cut_descriptor(&eq_bytes_cut, &neg1c_pol);
    let eq_bytes_refusal = match eq_bytes_dec.decision {
        HandoffDecision::Refused { reason } => reason,
        other => panic!(
            "expected CodeOnly refusal on equal-bytes different-invariant cut, got {other:?}"
        ),
    };

    // ---- Fault/Neg 8: Secret leak rejection (cut descriptor canary/key, decision parser, secret commitment) ----
    let secret_canary: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let sec_pol = CutValidationPolicy {
        secret_canaries: vec![secret_canary],
        ..neg1c_pol.clone()
    };
    let mut canary_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::Checkpoint,
        TransferMode::Canonical,
        schema_v1_dig,
        seats_cp_sample.checkpoint_sha256,
        1,
        2,
    );
    canary_cut
        .obligation_kinds
        .push(format!("obs_{secret_canary:x}"));
    let canary_dec = validate_cut_descriptor(&canary_cut, &sec_pol);
    assert_eq!(
        canary_dec.decision,
        HandoffDecision::Refused {
            reason: "confidential_data_forbidden".into()
        }
    );
    // Refusal record must itself be canary-free and replayable via parse_verified
    let _ = HandoffDecisionRecord::parse_verified(
        &canary_dec.to_json().to_canonical_string(),
        &[secret_canary],
    )
    .unwrap();

    let mut key_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::Checkpoint,
        TransferMode::Canonical,
        schema_v1_dig,
        seats_cp_sample.checkpoint_sha256,
        1,
        2,
    );
    key_cut.obligation_kinds.push("secret_payload".into());
    let key_dec = validate_cut_descriptor(&key_cut, &sec_pol);
    assert_eq!(
        key_dec.decision,
        HandoffDecision::Refused {
            reason: "confidential_data_forbidden".into()
        }
    );
    let smuggled_dec_err = HandoffDecisionRecord::parse_verified(
        &format!(
            r#"{{"format":"wrela.handoff.decision.v1","secret_payload":"{secret_canary:x}"}}"#
        ),
        &[secret_canary],
    )
    .unwrap_err();
    let mut missing_sec_cut = make_seats_cut_descriptor(
        bitset_rv64,
        bitset_wasm,
        CutClass::ProbabilisticSecret,
        TransferMode::Canonical,
        schema_v1_dig,
        seats_cp_sample.checkpoint_sha256,
        1,
        2,
    );
    missing_sec_cut.obligations_digest = dom_digest("prob_sec_obls");
    let missing_sec_dec = validate_cut_descriptor(&missing_sec_cut, &sec_pol);
    assert_eq!(
        missing_sec_dec.decision,
        HandoffDecision::Refused {
            reason: "missing_secret_commitment".into()
        }
    );

    // ---- Fault/Neg 9: Corrupted / tampered / truncated checkpoint rejected fail-closed ----
    let corrupt_cp_path = dir.join("corrupted.checkpoint.json");
    seats_cp_sample
        .save_atomic(&corrupt_cp_path, cas.root())
        .unwrap();
    let orig_cp_txt = fs::read_to_string(&corrupt_cp_path).unwrap();
    let tampered_cp_txt = orig_cp_txt.replacen("\"sequence_num\": 2", "\"sequence_num\": 99", 1);
    assert_ne!(orig_cp_txt, tampered_cp_txt);
    fs::write(&corrupt_cp_path, &tampered_cp_txt).unwrap();
    let corrupt_checksum_err = CanonicalCheckpoint::load_and_verify(&corrupt_cp_path).unwrap_err();
    assert!(
        corrupt_checksum_err.contains("sha256")
            || corrupt_checksum_err.contains("digest")
            || corrupt_checksum_err.contains("mismatch")
            || corrupt_checksum_err.contains("corrupt"),
        "{corrupt_checksum_err}"
    );
    let trunc_cp_path = dir.join("truncated.checkpoint.json");
    fs::write(&trunc_cp_path, &orig_cp_txt[..orig_cp_txt.len() / 2]).unwrap();
    let trunc_cp_err = CanonicalCheckpoint::load_and_verify(&trunc_cp_path).unwrap_err();
    let mut bad_mem_cp = seats_cp_sample.clone();
    bad_mem_cp.sequence_num += 1; // breaks checkpoint_sha256 integrity
    let corrupt_import_state = dir.join("corrupt_import_state.json");
    let corrupt_import_err = import_checkpoint_atomic(
        &bad_mem_cp,
        &CheckpointImportRequest {
            state_file: &corrupt_import_state,
            target_meta: &bitset_wasm.meta,
            expected_schema: &seats_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas,
            kernel_id: kid,
            repo_root: Some(root),
            target_name: Some("wasm_int"),
            target_id: None,
            pinned_receipt_id: Some(bitset_wasm.receipt_id),
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        },
        |_| Ok(()),
    )
    .unwrap_err();
    assert!(!corrupt_import_state.exists());

    // ---- Fault/Neg 10: Unsupported cut combinations refused fail-closed ----
    let mut dist_refusals = Vec::new();
    for mode in [
        TransferMode::CodeOnly,
        TransferMode::Direct,
        TransferMode::Canonical,
        TransferMode::Incremental,
    ] {
        let dist_cut = make_seats_cut_descriptor(
            bitset_rv64,
            bitset_wasm,
            CutClass::Distributed,
            mode,
            schema_v1_dig,
            seats_cp_sample.checkpoint_sha256,
            1,
            2,
        );
        match validate_cut_descriptor(&dist_cut, &neg1c_pol).decision {
            HandoffDecision::Refused { reason } => {
                assert!(reason.contains("unsupported_cut_class"), "{reason}");
                dist_refusals.push(JsonValue::Str(format!("{}:{reason}", mode.as_str())));
            }
            other => panic!("expected Distributed/{mode:?} refusal, got {other:?}"),
        }
    }
    let mut code_only_class_refusals = Vec::new();
    for cls in [
        CutClass::ReprChanging,
        CutClass::OutstandingEffect,
        CutClass::LeaseConcurrent,
        CutClass::ProbabilisticSecret,
    ] {
        let bad_cut = make_seats_cut_descriptor(
            bitset_rv64,
            bitset_wasm,
            cls,
            TransferMode::CodeOnly,
            schema_v1_dig,
            seats_cp_sample.checkpoint_sha256,
            1,
            2,
        );
        match validate_cut_descriptor(&bad_cut, &neg1c_pol).decision {
            HandoffDecision::Refused { reason } => {
                assert!(reason.contains("unsupported_cut_class"), "{reason}");
                code_only_class_refusals.push(JsonValue::Str(format!("{}:{reason}", cls.as_str())));
            }
            other => panic!("expected {cls:?}/CodeOnly refusal, got {other:?}"),
        }
    }

    JsonValue::object(vec![
        (
            "fault_1_incompatible_schemas",
            JsonValue::object(vec![
                ("cross_behavior_err", JsonValue::Str(neg1a_err)),
                ("same_behavior_schema_err", JsonValue::Str(neg1b_err)),
                ("handoff_unknown_schema", JsonValue::Bool(true)),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_2_stale_private_resume",
            JsonValue::object(vec![
                ("stale_epoch_rejected", JsonValue::Bool(true)),
                ("wrong_receipt_rejected", JsonValue::Bool(true)),
                ("wrong_target_rejected", JsonValue::Bool(true)),
                ("wrong_repr_rejected", JsonValue::Bool(true)),
                ("stale_checkpoint_err", JsonValue::Str(stale_cp_err)),
                (
                    "unfenced_owner_and_epoch_regression_refused",
                    JsonValue::Bool(true),
                ),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_3_outstanding_receipt_preserved_and_dedup",
            JsonValue::Bool(true),
        ),
        (
            "fault_4_interrupted_compaction_and_swap",
            JsonValue::object(vec![
                (
                    "compaction_crash_points",
                    JsonValue::Array(compaction_crash_results),
                ),
                ("interrupted_swap_rollback_verified", JsonValue::Bool(true)),
                ("passed", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_5_insufficient_destination_size",
            JsonValue::object(vec![
                (
                    "sorted_set_10w_for_12_seats_err",
                    JsonValue::Str(cap_sorted_err),
                ),
                ("bitset_oob_seat64_err", JsonValue::Str(oob_bitset_err)),
                ("split_mask_oob_seat64_err", JsonValue::Str(oob_split_err)),
                (
                    "resident_max_keys_8_for_12_err",
                    JsonValue::Str(small_dst_err),
                ),
                ("cap32_validator_err", JsonValue::Str(cap32_err)),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_6_forbidden_reverse_one_way_migration",
            JsonValue::Bool(true),
        ),
        (
            "fault_7_equal_bytes_different_invariants_code_only",
            JsonValue::object(vec![
                ("raw_word_u64", JsonValue::Uint(raw_word)),
                (
                    "taken_mask_next_seat",
                    JsonValue::Uint(taken_mask_next_seat),
                ),
                ("free_mask_next_seat", JsonValue::Uint(free_mask_next_seat)),
                ("code_only_refusal", JsonValue::Str(eq_bytes_refusal)),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_8_secret_leak_rejected",
            JsonValue::object(vec![
                ("canary_smuggle_sanitized_refusal", JsonValue::Bool(true)),
                (
                    "secret_key_smuggle_sanitized_refusal",
                    JsonValue::Bool(true),
                ),
                (
                    "decision_parser_smuggle_err",
                    JsonValue::Str(smuggled_dec_err),
                ),
                ("missing_secret_commitment_refused", JsonValue::Bool(true)),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_9_corrupted_checkpoint_rejected",
            JsonValue::object(vec![
                (
                    "tampered_checksum_err",
                    JsonValue::Str(corrupt_checksum_err),
                ),
                ("truncated_json_err", JsonValue::Str(trunc_cp_err)),
                (
                    "in_memory_tamper_import_err",
                    JsonValue::Str(corrupt_import_err),
                ),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        (
            "fault_10_unsupported_cut_rejected",
            JsonValue::object(vec![
                (
                    "distributed_all_modes_refused",
                    JsonValue::Array(dist_refusals),
                ),
                (
                    "code_only_disallowed_classes_refused",
                    JsonValue::Array(code_only_class_refusals),
                ),
                ("rejected", JsonValue::Bool(true)),
            ]),
        ),
        ("passed", JsonValue::Bool(true)),
    ])
}

// ---------------------------------------------------------------------------
// 10. Main entrypoint
// ---------------------------------------------------------------------------

fn parse_arg(args: &[String], flag: &str) -> PathBuf {
    let pos = args
        .iter()
        .position(|a| a == flag)
        .unwrap_or_else(|| panic!("missing required argument {flag}"));
    PathBuf::from(&args[pos + 1])
}

fn main() {
    let t_total = Instant::now();
    let args: Vec<String> = env::args().collect();
    let repo_root = parse_arg(&args, "--repo-root");
    let bins_dir = parse_arg(&args, "--bins-dir");
    let work_dir = parse_arg(&args, "--work-dir");
    fs::create_dir_all(&work_dir).unwrap();

    let cas_dir = work_dir.join(".cas");
    let cas = CasStore::new(cas_dir);
    let kid = core_kernel_identity_digest(&repo_root).unwrap();

    // Install verified frame_adapter.wasm into .cas/
    let adapter_path = repo_root
        .join("cas_seed")
        .join("targets")
        .join("wasm")
        .join("adapter")
        .join("frame_adapter.wasm");
    let adapter_bytes = fs::read(&adapter_path).unwrap();
    let adapter_rid = install_verified_adapter(&cas, &repo_root, kid, &adapter_bytes);

    // Load 4 base seats binaries + assemble 5th seats realization (`SplitMaskWasm`)
    let seats_bid = BehaviorId::new(dom_digest("au_h2_seats_behavior"));
    let seats_did = DeployId::new(dom_digest("au_h2_seats_deploy"));

    let bitset_rv64_words = read_rv64_words(&bins_dir.join("rv64_seats_bitset.bin"));
    let sorted_rv64_words = read_rv64_words(&bins_dir.join("rv64_seats_sorted_set.bin"));
    let bitset_wasm_bytes = fs::read(bins_dir.join("wasm_seats_bitset.wasm")).unwrap();
    let sorted_wasm_bytes = fs::read(bins_dir.join("wasm_seats_sorted_set.wasm")).unwrap();
    let split_mask_wasm_bytes = build_split_mask_wasm();

    let bitset_rv64_rid =
        install_rv64_candidate(&cas, seats_bid, seats_did, kid, &bitset_rv64_words, 0);
    let sorted_rv64_rid =
        install_rv64_candidate(&cas, seats_bid, seats_did, kid, &sorted_rv64_words, 0);
    let bitset_wasm_rid = install_wasm_candidate(
        &cas,
        &repo_root,
        seats_bid,
        seats_did,
        kid,
        &bitset_wasm_bytes,
        0,
    );
    let sorted_wasm_rid = install_wasm_candidate(
        &cas,
        &repo_root,
        seats_bid,
        seats_did,
        kid,
        &sorted_wasm_bytes,
        0,
    );
    let split_mask_wasm_rid = install_wasm_candidate(
        &cas,
        &repo_root,
        seats_bid,
        seats_did,
        kid,
        &split_mask_wasm_bytes,
        0,
    );

    let meta_1w = seats_meta_1w(seats_bid, seats_did);
    let meta_split = seats_meta_split_mask(seats_bid, seats_did);

    let base_impls = [
        SeatImplInfo {
            name: "BitsetRv64",
            target_name: "rv64im",
            repr_name: "bitset",
            receipt_id: bitset_rv64_rid,
            meta: meta_1w.clone(),
            is_split_mask: false,
        },
        SeatImplInfo {
            name: "BitsetWasm",
            target_name: "wasm_int",
            repr_name: "bitset",
            receipt_id: bitset_wasm_rid,
            meta: meta_1w.clone(),
            is_split_mask: false,
        },
        SeatImplInfo {
            name: "SortedSetRv64",
            target_name: "rv64im",
            repr_name: "sorted_set",
            receipt_id: sorted_rv64_rid,
            meta: meta_1w.clone(),
            is_split_mask: false,
        },
        SeatImplInfo {
            name: "SortedSetWasm",
            target_name: "wasm_int",
            repr_name: "sorted_set",
            receipt_id: sorted_wasm_rid,
            meta: meta_1w,
            is_split_mask: false,
        },
    ];
    let fifth_impl = SeatImplInfo {
        name: "SplitMaskWasm",
        target_name: "wasm_int",
        repr_name: "split_mask",
        receipt_id: split_mask_wasm_rid,
        meta: meta_split,
        is_split_mask: true,
    };

    let schema_v1_digest = dom_digest("seats_schema_v1");

    // Suite 1: ALL 12 ordered non-identity pairs of the 4 base seats realizations
    let mut base_12_pairs = Vec::new();
    for (i, src) in base_impls.iter().enumerate() {
        for (j, dst) in base_impls.iter().enumerate() {
            if i != j {
                base_12_pairs.push(run_live_seats_pair(
                    &cas,
                    &repo_root,
                    kid,
                    &work_dir,
                    src,
                    dst,
                    schema_v1_digest,
                    false,
                ));
            }
        }
    }
    assert_eq!(base_12_pairs.len(), 12);

    // Suite 2: ALL 8 new ordered pairs for the 5th seats realization (`SplitMaskWasm`)
    let mut fifth_8_pairs = Vec::new();
    for other in &base_impls {
        fifth_8_pairs.push(run_live_seats_pair(
            &cas,
            &repo_root,
            kid,
            &work_dir,
            &fifth_impl,
            other,
            schema_v1_digest,
            true,
        ));
        fifth_8_pairs.push(run_live_seats_pair(
            &cas,
            &repo_root,
            kid,
            &work_dir,
            other,
            &fifth_impl,
            schema_v1_digest,
            true,
        ));
    }
    assert_eq!(fifth_8_pairs.len(), 8);

    // Suite 3: Specialized Direct transfer (`BitsetRv64 <-> BitsetWasm`) & byte-cost comparison
    let direct_suite = run_direct_vs_canonical_suite(
        &cas,
        &repo_root,
        kid,
        &work_dir,
        &base_impls[0],
        &base_impls[1],
        schema_v1_digest,
    );

    // Install funded_ledger (RV64 & Wasm) and rmq_pg_worker (RV64 & Wasm)
    let ledger_bid = BehaviorId::new(dom_digest("au_h2_ledger_behavior"));
    let ledger_did = DeployId::new(dom_digest("au_h2_ledger_deploy"));
    let ledger_rv64_words = read_rv64_words(&bins_dir.join("rv64_funded_ledger.bin"));
    let ledger_wasm_bytes = fs::read(bins_dir.join("wasm_funded_ledger.wasm")).unwrap();
    let ledger_rv64_rid =
        install_rv64_candidate(&cas, ledger_bid, ledger_did, kid, &ledger_rv64_words, 1);
    let ledger_wasm_rid = install_wasm_candidate(
        &cas,
        &repo_root,
        ledger_bid,
        ledger_did,
        kid,
        &ledger_wasm_bytes,
        1,
    );
    let ledger_meta = funded_ledger_meta(ledger_bid, ledger_did);

    let worker_bid = BehaviorId::new(dom_digest("au_h2_worker_behavior"));
    let worker_did = DeployId::new(dom_digest("au_h2_worker_deploy"));
    let worker_dir = repo_root
        .join("cas_seed")
        .join("machines")
        .join("rmq_pg_worker");
    let worker_rv64_words = read_rv64_words(&worker_dir.join("rmq_pg_worker_rv64.bin"));
    let worker_wasm_bytes = fs::read(worker_dir.join("rmq_pg_worker.wasm")).unwrap();
    let worker_rv64_rid =
        install_rv64_candidate(&cas, worker_bid, worker_did, kid, &worker_rv64_words, 4);
    let worker_wasm_rid = install_wasm_candidate(
        &cas,
        &repo_root,
        worker_bid,
        worker_did,
        kid,
        &worker_wasm_bytes,
        4,
    );
    let worker_meta = rmq_pg_worker_meta(worker_bid, worker_did);

    // Suite 4: Live effectful ledger + worker cross-target handoff
    let effectful_suite = run_effectful_ledger_and_worker_suite(
        &cas,
        &repo_root,
        kid,
        &work_dir,
        &ledger_meta,
        ledger_rv64_rid,
        ledger_wasm_rid,
        &worker_meta,
        worker_rv64_rid,
        worker_wasm_rid,
    );

    // Suite 5: Versioned schema migration (reversible v1 <-> v2 + one-way rollback refusal)
    let schema_suite = run_schema_migration_suite(
        &cas,
        &repo_root,
        kid,
        &work_dir,
        &base_impls[0],
        &base_impls[1],
    );

    // Suite 6: All 6 mandatory live fault & negative tests + equal-bytes CodeOnly check
    let fault_suite = run_fault_and_negative_suite(
        &cas,
        &repo_root,
        kid,
        &work_dir,
        &base_impls[0],
        &base_impls[1],
        &base_impls[3],
        &ledger_meta,
        ledger_rv64_rid,
    );

    let report = JsonValue::object(vec![
        ("suite", JsonValue::from("AU-H2-live-cross-target-transfer")),
        ("core_kernel_id", JsonValue::Str(kid.to_hex())),
        ("adapter_receipt_id", JsonValue::Str(adapter_rid.to_hex())),
        (
            "split_mask_wasm_sha256",
            JsonValue::Str(sha256(&split_mask_wasm_bytes).to_hex()),
        ),
        (
            "split_mask_wasm_bytes",
            JsonValue::from(split_mask_wasm_bytes.len()),
        ),
        (
            "base_seats_pairs_count",
            JsonValue::from(base_12_pairs.len()),
        ),
        (
            "fifth_impl_pairs_count",
            JsonValue::from(fifth_8_pairs.len()),
        ),
        (
            "total_ordered_seats_pairs",
            JsonValue::from(base_12_pairs.len() + fifth_8_pairs.len()),
        ),
        ("base_12_pairs", JsonValue::Array(base_12_pairs)),
        ("fifth_8_pairs", JsonValue::Array(fifth_8_pairs)),
        ("direct_vs_canonical", direct_suite),
        ("effectful_ledger_and_worker", effectful_suite),
        ("schema_migration", schema_suite),
        ("faults_and_negatives", fault_suite),
        (
            "elapsed_ms",
            JsonValue::Uint(t_total.elapsed().as_millis() as u64),
        ),
        ("all_passed", JsonValue::Bool(true)),
    ]);
    println!("{}", report.to_pretty_string());
}
