#![forbid(unsafe_code)]

//! Public CLI subcommand `wrela checkpoint <export|import|verify|recover>` for canonical
//! cross-target & cross-representation checkpoint interchange and crash-safe replacement.

use std::fs;
use std::path::Path;

use wrela_admit::cas::{ExecutionPlanId, TargetId};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::core_kernel_identity_digest;
use wrela_admit::sha256::Digest as AdmitDigest;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_serve_core::{
    BuiltinReprCodec, CanonicalCheckpoint, CheckpointFieldDurability, CheckpointFieldSchema,
    CheckpointImportRequest, EffectDesc, HandlerDesc, MachineRuntimeMeta, OpaqueSecretBlob,
    SecretMask, SwapCrashPoint, export_checkpoint_from_disk, import_checkpoint_atomic,
    parse_secret_fields_csv, recover_interrupted_replacement, secret_handoff_path,
};
use wrela_sidecars::{default_init_state, validate_state_domain};
use wrela_spec::{Durability, LoweredSpec};

use crate::canonical_transition_to_machine_meta;
use crate::cli::{
    ParsedFlags, load_and_check_spec, parse_u64_token, read_defaults_bytes,
    reject_path_overlapping_any_cas, resolve_cas_store, resolve_repo_root,
};

struct LoadedCheckpointSpec {
    meta: MachineRuntimeMeta,
    schema: Vec<CheckpointFieldSchema>,
    lowered_for_validation: Option<LoweredSpec>,
}

fn load_spec_for_checkpoint(
    spec_path: &Path,
    root: &Path,
    extra_secret_fields: &[usize],
) -> Result<LoadedCheckpointSpec, String> {
    let raw_spec = fs::read(spec_path)
        .map_err(|e| format!("failed to read spec {}: {e}", spec_path.display()))?;
    if wrela_spec::canonical::is_canonical_source(&raw_spec) {
        let defaults_bytes = read_defaults_bytes(root)?;
        let checked = wrela_spec::canonical::check_canonical_bytes(&raw_spec, &defaults_bytes, &[])
            .map_err(|e| format!("canonical check failed for {}: {e}", spec_path.display()))?;
        let wrela_spec::canonical::CanonBehavior::Transition(ref tr) = checked.bundle.behavior
        else {
            return Err(format!(
                "`wrela checkpoint` requires a stateful `transition` or `machine` spec; '{}' is '{}'",
                checked.name(),
                checked.kind_str()
            ));
        };
        let mut meta = canonical_transition_to_machine_meta(
            tr,
            to_admit_behavior_id(checked.behavior_id),
            to_admit_deploy_id(checked.deploy_id),
            checked.max_effects(),
        )?;
        for &idx in extra_secret_fields {
            meta.secret_mask.word_indices.insert(idx);
        }
        let schema = meta.checkpoint_schema_fields();
        meta.schema_fields = Some(schema.clone());
        return Ok(LoadedCheckpointSpec {
            meta,
            schema,
            lowered_for_validation: None,
        });
    }

    let (_, checked) = load_and_check_spec(spec_path, root)?;
    if matches!(checked.lowered, LoweredSpec::Pure(_)) {
        return Err(format!(
            "`wrela checkpoint` requires a stateful `machine` or `compose` spec; '{}' is pure",
            checked.name()
        ));
    }
    let fields = checked.state_fields();
    let state_word_count = checked.lowered.state_word_count();
    let default_init_words = default_init_state(fields);
    let mut durable_word_indices = Vec::new();
    let mut abi_secret_indices = Vec::new();
    let mut secret_mask = SecretMask::new();
    let mut schema = Vec::with_capacity(fields.len());

    for field in fields {
        let is_secret = checked
            .spec_meta
            .secret_fields
            .iter()
            .any(|s| s == &field.name)
            || (field.offset..field.offset + field.word_count)
                .any(|idx| extra_secret_fields.contains(&idx));
        let durability = if is_secret {
            CheckpointFieldDurability::Secret
        } else if field.durability == Durability::Durable {
            CheckpointFieldDurability::Durable
        } else {
            CheckpointFieldDurability::Ephemeral
        };
        for idx in field.offset..field.offset + field.word_count {
            if durability == CheckpointFieldDurability::Durable
                || durability == CheckpointFieldDurability::Secret
            {
                durable_word_indices.push(idx);
            }
            if is_secret {
                abi_secret_indices.push(idx);
                secret_mask.word_indices.insert(idx);
            }
        }
        schema.push(CheckpointFieldSchema {
            name: field.name.clone(),
            ty: format!("{:?}", field.ty),
            word_count: field.word_count,
            durability,
        });
    }
    for &idx in extra_secret_fields {
        secret_mask.word_indices.insert(idx);
    }

    let handlers = checked
        .handlers()
        .iter()
        .map(|h| HandlerDesc {
            cmd_id: h.cmd_id,
            name: h.name.clone(),
            arg_count: h.arg_count,
        })
        .collect();
    let effects = checked
        .effect_decls()
        .iter()
        .map(|e| EffectDesc {
            tag: e.tag,
            name: e.name.clone(),
            arity: e.arity,
        })
        .collect();
    let meta = MachineRuntimeMeta {
        spec_name: checked.name().to_string(),
        behavior_id: to_admit_behavior_id(checked.behavior_id),
        deploy_id: to_admit_deploy_id(checked.deploy_id),
        state_word_count,
        durable_word_indices,
        default_init_words,
        abi_secret_indices,
        secret_mask,
        handlers,
        effects,
        max_effects: checked.max_effects() as usize,
        allow_zkr: false,
        canonical_handler_abi: false,
        schema_fields: Some(schema.clone()),
    };
    Ok(LoadedCheckpointSpec {
        meta,
        schema,
        lowered_for_validation: Some(checked.lowered),
    })
}

pub fn cmd_checkpoint(args: &[String]) -> Result<(), String> {
    let Some(action) = args.first().map(String::as_str) else {
        return Err("usage: wrela checkpoint <export|import|verify|recover> [OPTIONS]".to_string());
    };
    let rest = &args[1..];
    match action {
        "export" => cmd_checkpoint_export(rest),
        "import" => cmd_checkpoint_import(rest),
        "verify" => cmd_checkpoint_verify(rest),
        "recover" => cmd_checkpoint_recover(rest),
        other => Err(format!(
            "unknown `wrela checkpoint` action '{other}' (expected export|import|verify|recover)"
        )),
    }
}

fn cmd_checkpoint_export(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--state-file",
            "--out",
            "--receipt",
            "--target",
            "--repr",
            "--epoch",
            "--secret-handoff",
            "--secret-fields",
            "--cas",
            "--root",
        ],
        &["--json"],
    )?;
    f.ensure_no_positionals("checkpoint export")?;

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let spec_path = Path::new(f.req_str("--spec")?);
    let state_file = Path::new(f.req_str("--state-file")?);
    let out_path = Path::new(f.req_str("--out")?);
    let _ = reject_path_overlapping_any_cas(state_file, "--state-file", cas.root(), &root, false)?;
    let _ = reject_path_overlapping_any_cas(out_path, "--out", cas.root(), &root, false)?;

    let extra_sec = match f.flag_str("--secret-fields") {
        Some(csv) => parse_secret_fields_csv(csv)?,
        None => Vec::new(),
    };
    let loaded = load_spec_for_checkpoint(spec_path, &root, &extra_sec)?;
    let codec = match f.flag_str("--repr") {
        Some(r) => BuiltinReprCodec::parse(r)?,
        None => BuiltinReprCodec::Direct,
    };
    let receipt_id = f
        .flag_str("--receipt")
        .map(|h| AdmitDigest::from_hex(h).map_err(|e| format!("invalid --receipt '{h}': {e}")))
        .transpose()?;
    let epoch = f.flag_str("--epoch").map(parse_u64_token).transpose()?;

    let default_handoff = secret_handoff_path(out_path);
    let handoff_out = if loaded.meta.secret_mask.secret_word_indices().is_empty() {
        None
    } else {
        let p = f
            .flag_str("--secret-handoff")
            .map(Path::new)
            .unwrap_or(default_handoff.as_path());
        let _ = reject_path_overlapping_any_cas(p, "--secret-handoff", cas.root(), &root, false)?;
        Some(p)
    };

    let cp = export_checkpoint_from_disk(
        state_file,
        &loaded.meta,
        loaded.schema,
        &codec,
        &cas,
        kernel_id,
        Some(&root),
        receipt_id,
        f.flag_str("--target"),
        epoch,
        handoff_out,
    )?;
    cp.save_atomic(out_path, cas.root())?;

    if f.flag_bool("--json") {
        let mut fields = vec![
            ("action", JsonValue::from("checkpoint_export")),
            ("out_path", JsonValue::from(out_path.display().to_string())),
            ("checkpoint", cp.to_json()),
        ];
        if let Some(hp) = handoff_out {
            fields.push((
                "secret_handoff_path",
                JsonValue::from(hp.display().to_string()),
            ));
        }
        println!("{}", JsonValue::object(fields).to_pretty_string());
    } else {
        println!(
            "Exported canonical checkpoint {} (behavior={}, source_target={}, source_repr={}, epoch={}, seq={}, pending_outbox={}, sha256={})",
            out_path.display(),
            cp.behavior_id,
            cp.source_target,
            cp.source_repr,
            cp.epoch,
            cp.sequence_num,
            cp.pending_outbox.len(),
            cp.checkpoint_sha256
        );
    }
    Ok(())
}

fn cmd_checkpoint_import(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &[
            "--spec",
            "--checkpoint",
            "--state-file",
            "--target",
            "--receipt",
            "--memory-mode",
            "--execution-plan-id",
            "--repr",
            "--secret-handoff",
            "--secret-fields",
            "--cas",
            "--root",
        ],
        &["--allow-budget-mismatch", "--json"],
    )?;
    f.ensure_no_positionals("checkpoint import")?;

    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let kernel_id = core_kernel_identity_digest(&root).map_err(|e| e.to_string())?;
    let spec_path = Path::new(f.req_str("--spec")?);
    let cp_path = Path::new(f.req_str("--checkpoint")?);
    let state_file = Path::new(f.req_str("--state-file")?);
    let _ = reject_path_overlapping_any_cas(state_file, "--state-file", cas.root(), &root, false)?;

    let extra_sec = match f.flag_str("--secret-fields") {
        Some(csv) => parse_secret_fields_csv(csv)?,
        None => Vec::new(),
    };
    let loaded = load_spec_for_checkpoint(spec_path, &root, &extra_sec)?;
    let codec = match f.flag_str("--repr") {
        Some(r) => BuiltinReprCodec::parse(r)?,
        None => BuiltinReprCodec::Direct,
    };
    let cp = CanonicalCheckpoint::load_and_verify(cp_path)?;

    let (target_name, target_id) = match f.flag_str("--target") {
        Some(t) => {
            if let Ok(tid) = TargetId::from_hex(t) {
                (None, Some(tid))
            } else {
                (Some(t), None)
            }
        }
        None => (None, None),
    };
    let pinned_receipt_id = f
        .flag_str("--receipt")
        .map(|h| AdmitDigest::from_hex(h).map_err(|e| format!("invalid --receipt '{h}': {e}")))
        .transpose()?;
    let execution_plan_id = f
        .flag_str("--execution-plan-id")
        .map(|h| {
            ExecutionPlanId::from_hex(h)
                .map_err(|e| format!("invalid --execution-plan-id '{h}': {e}"))
        })
        .transpose()?;

    let default_handoff = secret_handoff_path(cp_path);
    let secret_handoff_file = match f.flag_str("--secret-handoff") {
        Some(p) => Some(Path::new(p)),
        None if cp.secret_handoff.has_secret_fields && default_handoff.exists() => {
            Some(default_handoff.as_path())
        }
        None => None,
    };

    let req = CheckpointImportRequest {
        state_file,
        target_meta: &loaded.meta,
        expected_schema: &loaded.schema,
        target_codec: &codec,
        cas: &cas,
        kernel_id,
        repo_root: Some(&root),
        target_name,
        target_id,
        pinned_receipt_id,
        memory_mode: f.flag_str("--memory-mode"),
        execution_plan_id,
        host_capabilities: None,
        allow_budget_mismatch: f.flag_bool("--allow-budget-mismatch"),
        secret_handoff_file,
        crash_point: SwapCrashPoint::None,
    };
    let report = import_checkpoint_atomic(&cp, &req, |state| {
        if let Some(ref lowered) = loaded.lowered_for_validation {
            validate_state_domain(lowered, state)?;
        }
        Ok(())
    })?;

    if f.flag_bool("--json") {
        println!("{}", report.to_json().to_pretty_string());
    } else {
        println!(
            "Imported canonical checkpoint {} -> {} ({} [{}] -> {} [{}], epoch={}, seq={}, pending_outbox={}, receipt={})",
            cp_path.display(),
            state_file.display(),
            report.source_target,
            report.source_repr,
            report.target_isa,
            report.target_repr,
            report.new_epoch,
            report.sequence_num,
            report.pending_outbox_entries,
            report.target_receipt_id
        );
    }
    Ok(())
}

fn cmd_checkpoint_verify(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(
        args,
        &["--checkpoint", "--spec", "--secret-handoff", "--root"],
        &["--json"],
    )?;
    f.ensure_no_positionals("checkpoint verify")?;
    let cp_path = Path::new(f.req_str("--checkpoint")?);
    let cp = CanonicalCheckpoint::load_and_verify(cp_path)?;

    if let Some(spec_arg) = f.flag_str("--spec") {
        let root = resolve_repo_root(f.flag_str("--root"));
        let loaded = load_spec_for_checkpoint(Path::new(spec_arg), &root, &[])?;
        if cp.behavior_id != loaded.meta.behavior_id {
            return Err(format!(
                "checkpoint behavior_id ({}) != spec '{}' behavior_id ({})",
                cp.behavior_id, loaded.meta.spec_name, loaded.meta.behavior_id
            ));
        }
        if cp.schema_fields != loaded.schema {
            return Err(format!(
                "checkpoint schema_fields do not match spec '{}'",
                loaded.meta.spec_name
            ));
        }
    }

    let mut secret_verified = false;
    if cp.secret_handoff.has_secret_fields {
        let default_handoff = secret_handoff_path(cp_path);
        let hp = f
            .flag_str("--secret-handoff")
            .map(Path::new)
            .unwrap_or(default_handoff.as_path());
        let blob = OpaqueSecretBlob::load_private_0600(hp, cp.secret_handoff.secret_word_count)?;
        let expected = cp
            .secret_handoff
            .secret_blob_sha256
            .ok_or("checkpoint missing secret_blob_sha256")?;
        let actual = blob.sha256();
        drop(blob);
        if actual != expected {
            return Err(format!(
                "secret handoff digest mismatch ({actual} != {expected})"
            ));
        }
        secret_verified = true;
    }

    if f.flag_bool("--json") {
        let out = JsonValue::object(vec![
            ("verified", JsonValue::Bool(true)),
            ("behavior_id", JsonValue::Str(cp.behavior_id.to_hex())),
            (
                "source_receipt_id",
                JsonValue::Str(cp.source_receipt_id.to_hex()),
            ),
            ("source_target", JsonValue::from(cp.source_target.as_str())),
            ("source_repr", JsonValue::from(cp.source_repr.as_str())),
            ("epoch", JsonValue::Uint(cp.epoch)),
            ("sequence_num", JsonValue::Uint(cp.sequence_num)),
            (
                "pending_outbox_entries",
                JsonValue::from(cp.pending_outbox.len()),
            ),
            ("secret_handoff_verified", JsonValue::Bool(secret_verified)),
            (
                "checkpoint_sha256",
                JsonValue::Str(cp.checkpoint_sha256.to_hex()),
            ),
        ]);
        println!("{}", out.to_pretty_string());
    } else {
        println!(
            "CHECKPOINT VERIFIED {} (behavior={}, source={} [{}], epoch={}, seq={}, pending_outbox={}, sha256={})",
            cp_path.display(),
            cp.behavior_id,
            cp.source_target,
            cp.source_repr,
            cp.epoch,
            cp.sequence_num,
            cp.pending_outbox.len(),
            cp.checkpoint_sha256
        );
    }
    Ok(())
}

fn cmd_checkpoint_recover(args: &[String]) -> Result<(), String> {
    let f = ParsedFlags::parse(args, &["--state-file", "--cas", "--root"], &["--json"])?;
    f.ensure_no_positionals("checkpoint recover")?;
    let root = resolve_repo_root(f.flag_str("--root"));
    let cas = resolve_cas_store(f.flag_str("--cas"), f.flag_str("--root"));
    let state_file = Path::new(f.req_str("--state-file")?);
    let _ = reject_path_overlapping_any_cas(state_file, "--state-file", cas.root(), &root, false)?;

    let outcome = recover_interrupted_replacement(state_file, cas.root())?;
    if f.flag_bool("--json") {
        println!("{}", outcome.to_json().to_pretty_string());
    } else {
        println!(
            "checkpoint recover {}: {}",
            state_file.display(),
            outcome.to_json().to_canonical_string()
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};
    use wrela_admit::cas::{
        AdmissionReceipt, CandidateIndex, CasStore, ChecksummedHead, CompositionStyle, CostBound,
        HeadSlot, InstallRecord, ReceiptBody, ReceiptKind, ReceiptTelemetry, TargetDescriptor,
        atomic_write, classify_rv64_niche,
    };
    use wrela_admit::elf::encode_program_bytes;
    use wrela_admit::kernel_id::TargetConeId;
    use wrela_admit::sha256::sha256;
    use wrela_serve_core::DurableStateFile;

    static CLI_CP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn cli_checkpoint_export_verify_import_recover_roundtrip() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf();
        let seq = CLI_CP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("wrela_cli_checkpoint_{}_{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let cas = CasStore::new(dir.join(".cas"));
        let kid = core_kernel_identity_digest(&root).unwrap();
        let spec_path = root.join("specs/machines/seats_bitset.wrela");
        let loaded = load_spec_for_checkpoint(&spec_path, &root, &[]).unwrap();

        // Install a verified RV64 receipt for seats_bitset in temp .cas/
        let words = vec![0x0000_0513u32, 0x0000_0593, 0x0000_0613, 0x0000_8067];
        let bin = encode_program_bytes(&words);
        let put = |b: &[u8]| {
            let d = sha256(b);
            atomic_write(&cas.object_path(d), b).unwrap();
            d
        };
        let bin_d = put(&bin);
        let spec_d = put(&fs::read(&spec_path).unwrap());
        let rcpt = AdmissionReceipt::new(
            ReceiptBody::executable_rv64(
                ReceiptKind::AppAdmission,
                Some(loaded.meta.behavior_id),
                Some(loaded.meta.deploy_id),
                TargetDescriptor::rv64im_default(),
                bin_d,
                bin.len() as u64,
                1,
                kid,
                TargetConeId::empty(),
                Vec::new(),
                "root".into(),
                true,
                Some(spec_d),
                None,
                None,
                None,
                Vec::new(),
                CostBound::from_linear(0, 64, 0, 8, 0, 4, 0, 0),
                1,
                1,
                CompositionStyle::Standalone,
                classify_rv64_niche(&words, false, CompositionStyle::Standalone),
                6,
                6,
                vec![
                    "Lean default".into(),
                    "Lean paranoid".into(),
                    "lean4lean".into(),
                    "nanoda".into(),
                    "con-leche".into(),
                    "con-ron".into(),
                ],
                None,
                None,
                None,
            ),
            ReceiptTelemetry::now(1),
        );
        put(&rcpt.body.canonical_json_bytes());
        atomic_write(
            &cas.receipt_path(rcpt.receipt_id),
            rcpt.to_json().to_pretty_string().as_bytes(),
        )
        .unwrap();
        use wrela_admit::cas::MapElitesArchive;
        let mut arch = MapElitesArchive::new();
        arch.record(
            rcpt.body.niche,
            rcpt.body.to_candidate_metrics(rcpt.receipt_id),
        );
        let ab = put(&arch.to_json().to_canonical_string().into_bytes());
        let arch_slot = HeadSlot::Archive(loaded.meta.behavior_id);
        let air = InstallRecord {
            schema_version: 1,
            kind: arch_slot.kind(),
            slot: arch_slot.canonical_slot_key(),
            target_digest: ab,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "test install archive".into(),
        };
        let aird = put(&air.to_json().to_canonical_string().into_bytes());
        atomic_write(
            &cas.head_path(&arch_slot),
            ChecksummedHead::new(&arch_slot.canonical_slot_key(), aird)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();

        let mut idx = CandidateIndex::new(loaded.meta.behavior_id);
        let entry = rcpt.body.to_candidate_index_entry(rcpt.receipt_id).unwrap();
        idx.insert_candidate(entry.clone());
        idx.set_active(&entry);
        let ib = put(&idx.to_json().to_canonical_string().into_bytes());
        let slot = HeadSlot::Candidates(loaded.meta.behavior_id);
        let ir = InstallRecord {
            schema_version: 1,
            kind: slot.kind(),
            slot: slot.canonical_slot_key(),
            target_digest: ib,
            prev_record_digest: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            reason: "test install".into(),
        };
        let ird = put(&ir.to_json().to_canonical_string().into_bytes());
        atomic_write(
            &cas.head_path(&slot),
            ChecksummedHead::new(&slot.canonical_slot_key(), ird)
                .to_json()
                .to_pretty_string()
                .as_bytes(),
        )
        .unwrap();

        let state_a = dir.join("state_a.json");
        let state_b = dir.join("state_b.json");
        let cp_path = dir.join("seats.checkpoint.json");
        DurableStateFile {
            schema_version: 1,
            behavior_id: loaded.meta.behavior_id,
            seq: 3,
            durable_words: vec![0b1011, 3, 64],
        }
        .save_atomic(&state_a)
        .unwrap();

        let s = |v: &[&str]| v.iter().map(|x| (*x).to_string()).collect::<Vec<_>>();
        cmd_checkpoint(&s(&[
            "export",
            "--spec",
            spec_path.to_str().unwrap(),
            "--state-file",
            state_a.to_str().unwrap(),
            "--out",
            cp_path.to_str().unwrap(),
            "--repr",
            "bitset",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ]))
        .expect("wrela checkpoint export");

        cmd_checkpoint(&s(&[
            "verify",
            "--checkpoint",
            cp_path.to_str().unwrap(),
            "--spec",
            spec_path.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ]))
        .expect("wrela checkpoint verify");

        cmd_checkpoint(&s(&[
            "import",
            "--spec",
            spec_path.to_str().unwrap(),
            "--checkpoint",
            cp_path.to_str().unwrap(),
            "--state-file",
            state_b.to_str().unwrap(),
            "--target",
            "rv64im",
            "--repr",
            "bitset",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ]))
        .expect("wrela checkpoint import");

        let imported =
            DurableStateFile::load_and_verify(&state_b, loaded.meta.behavior_id).unwrap();
        assert_eq!(imported.seq, 3);
        assert_eq!(imported.durable_words, vec![0b1011, 3, 64]);

        cmd_checkpoint(&s(&[
            "recover",
            "--state-file",
            state_b.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ]))
        .expect("wrela checkpoint recover");

        // Cross-tool `schema_fields` parity: serialize `MachineRuntimeMeta` via
        // `machine_meta_to_json` (the exact JSON written for `wrela-serve-core --meta`),
        // reload via `MachineRuntimeMeta::from_file`, and verify BOTH:
        // 1. `wrela checkpoint export` -> `wrela-serve-core` import succeeds with matching schema!
        // 2. `wrela-serve-core` export -> `wrela checkpoint verify` + `wrela checkpoint import` succeeds!
        let meta_json_path = dir.join("serve_core_meta.json");
        fs::write(
            &meta_json_path,
            wrela_sidecars::machine_meta_to_json(&loaded.meta).to_pretty_string(),
        )
        .unwrap();
        let serve_core_meta = MachineRuntimeMeta::from_file(&meta_json_path).unwrap();
        let serve_core_schema = serve_core_meta.checkpoint_schema_fields();
        assert_eq!(serve_core_schema, loaded.schema);

        // Direction 1: `wrela checkpoint export` -> `wrela-serve-core` import path
        let state_core = dir.join("state_serve_core.json");
        let cp_from_cli = CanonicalCheckpoint::load_and_verify(&cp_path).unwrap();
        let core_req = CheckpointImportRequest {
            state_file: &state_core,
            target_meta: &serve_core_meta,
            expected_schema: &serve_core_schema,
            target_codec: &BuiltinReprCodec::Bitset64,
            cas: &cas,
            kernel_id: kid,
            repo_root: Some(&root),
            target_name: Some("rv64im"),
            target_id: None,
            pinned_receipt_id: None,
            memory_mode: None,
            execution_plan_id: None,
            host_capabilities: None,
            allow_budget_mismatch: false,
            secret_handoff_file: None,
            crash_point: SwapCrashPoint::None,
        };
        import_checkpoint_atomic(&cp_from_cli, &core_req, |_| Ok(()))
            .expect("wrela-serve-core must cleanly import checkpoint exported by wrela checkpoint");

        // Direction 2: `wrela-serve-core` export path -> `wrela checkpoint verify` + `import`
        let cp_from_core_path = dir.join("from_serve_core.checkpoint.json");
        let cp_from_core = export_checkpoint_from_disk(
            &state_core,
            &serve_core_meta,
            serve_core_schema,
            &BuiltinReprCodec::Bitset64,
            &cas,
            kid,
            Some(&root),
            None,
            Some("rv64im"),
            None,
            None,
        )
        .unwrap();
        cp_from_core
            .save_atomic(&cp_from_core_path, cas.root())
            .unwrap();

        cmd_checkpoint(&s(&[
            "verify",
            "--checkpoint",
            cp_from_core_path.to_str().unwrap(),
            "--spec",
            spec_path.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ]))
        .expect("wrela checkpoint verify must accept checkpoint exported by wrela-serve-core");

        let state_roundtrip = dir.join("state_roundtrip.json");
        cmd_checkpoint(&s(&[
            "import",
            "--spec",
            spec_path.to_str().unwrap(),
            "--checkpoint",
            cp_from_core_path.to_str().unwrap(),
            "--state-file",
            state_roundtrip.to_str().unwrap(),
            "--target",
            "rv64im",
            "--repr",
            "bitset",
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ]))
        .expect("wrela checkpoint import must accept checkpoint exported by wrela-serve-core");

        let rt_loaded =
            DurableStateFile::load_and_verify(&state_roundtrip, loaded.meta.behavior_id).unwrap();
        assert_eq!(rt_loaded.seq, 3);
        assert_eq!(rt_loaded.durable_words, vec![0b1011, 3, 64]);

        // Verify `wrela checkpoint verify` validates secret handoff via `OpaqueSecretBlob::sha256()`
        // and rejects non-0600 or symlink handoff files fail-closed!
        #[cfg(unix)]
        {
            use std::os::unix::fs::{PermissionsExt, symlink};
            let sec_cp_path = dir.join("sec_verify.checkpoint.json");
            let sec_ho_path = secret_handoff_path(&sec_cp_path);
            let blob = OpaqueSecretBlob::from_secret_words(&[0xCAFE_BABE_u64]);
            blob.save_private_0600(&sec_ho_path).unwrap();
            let mut sec_schema = loaded.schema.clone();
            sec_schema[0].durability = CheckpointFieldDurability::Secret;
            let sec_cp = CanonicalCheckpoint::build(
                loaded.meta.behavior_id,
                rcpt.receipt_id,
                "rv64im".into(),
                "bitset".into(),
                sec_schema,
                cp_from_cli.canonical_state.clone(),
                0,
                3,
                Vec::new(),
                wrela_serve_core::SecretHandoffMeta {
                    has_secret_fields: true,
                    secret_word_count: 1,
                    secret_blob_sha256: Some(blob.sha256()),
                },
            )
            .unwrap();
            sec_cp.save_atomic(&sec_cp_path, cas.root()).unwrap();

            cmd_checkpoint(&s(&[
                "verify",
                "--checkpoint",
                sec_cp_path.to_str().unwrap(),
                "--json",
            ]))
            .expect("valid 0600 secret handoff must verify cleanly");

            fs::set_permissions(&sec_ho_path, fs::Permissions::from_mode(0o644)).unwrap();
            let err = cmd_checkpoint(&s(&[
                "verify",
                "--checkpoint",
                sec_cp_path.to_str().unwrap(),
            ]))
            .unwrap_err();
            assert!(err.contains("0600"), "unexpected err: {err}");

            let decoy = dir.join("decoy_ho.secret");
            blob.save_private_0600(&decoy).unwrap();
            fs::remove_file(&sec_ho_path).unwrap();
            symlink(&decoy, &sec_ho_path).unwrap();
            let sym_err = cmd_checkpoint(&s(&[
                "verify",
                "--checkpoint",
                sec_cp_path.to_str().unwrap(),
            ]))
            .unwrap_err();
            assert!(sym_err.contains("symlink"), "unexpected err: {sym_err}");
        }

        let _ = fs::remove_dir_all(&dir);
    }
}
