#![forbid(unsafe_code)]

//! Public CLI subcommand `wrela resident <inspect|compact|recover>` for inspecting,
//! compacting, and crash-recovering Tier 1 resident delta stores.

use std::collections::BTreeSet;
use std::path::Path;

use wrela_admit::json::JsonValue;
use wrela_serve_core::{
    MAX_RESIDENT_KV_KEYS, ResidentDeltaStore, inspect_resident_snapshot, recover_resident_store,
};

use crate::cli::{
    ParsedFlags, parse_u64_token, reject_path_overlapping_any_cas, resolve_cas_store,
    resolve_repo_root,
};

fn parse_max_keys(flags: &ParsedFlags) -> Result<u64, String> {
    match flags.flag_str("--max-keys") {
        Some(raw) => {
            let v = parse_u64_token(raw)?;
            if v == 0 || v > MAX_RESIDENT_KV_KEYS {
                return Err(format!(
                    "--max-keys must be in 1..={MAX_RESIDENT_KV_KEYS}, got {v}"
                ));
            }
            Ok(v)
        }
        None => Ok(MAX_RESIDENT_KV_KEYS),
    }
}

pub fn cmd_resident(args: &[String]) -> Result<(), String> {
    let Some(action) = args.first().map(String::as_str) else {
        return Err(
            "usage: wrela resident <inspect|compact|recover> --state-file <path> [--max-keys <n>] [--cas <dir>] [--root <dir>] [--json]"
                .into(),
        );
    };
    let flags = ParsedFlags::parse(
        &args[1..],
        &["--state-file", "--max-keys", "--cas", "--root"],
        &["--json"],
    )?;
    flags.ensure_no_positionals(&format!("resident {action}"))?;

    let state_file = Path::new(flags.req_str("--state-file")?);
    let root_flag = flags.flag_str("--root");
    let root = resolve_repo_root(root_flag);
    let cas = resolve_cas_store(flags.flag_str("--cas"), root_flag);
    reject_path_overlapping_any_cas(state_file, "resident store", cas.root(), &root, false)?;
    let max_keys = parse_max_keys(&flags)?;
    let json_out = flags.flag_bool("--json");

    match action {
        "inspect" => {
            let snap = inspect_resident_snapshot(state_file, max_keys)
                .map_err(|e| format!("resident inspect failed: {e}"))?;
            let out = JsonValue::object(vec![
                ("action", JsonValue::from("inspect")),
                (
                    "state_file",
                    JsonValue::from(state_file.display().to_string()),
                ),
                ("binding", snap.binding.to_json()),
                (
                    "binding_digest",
                    JsonValue::Str(snap.binding.binding_digest().to_hex()),
                ),
                ("base_seq", JsonValue::Uint(snap.base_seq)),
                ("entries_count", JsonValue::from(snap.entries.len())),
                (
                    "pending_outbox_entries",
                    JsonValue::from(snap.pending_outbox.len()),
                ),
                ("kv_sha256", JsonValue::Str(snap.kv_sha256.to_hex())),
                (
                    "snapshot_sha256",
                    JsonValue::Str(snap.snapshot_sha256.to_hex()),
                ),
            ]);
            if json_out {
                println!("{}", out.to_pretty_string());
            } else {
                println!(
                    "resident store {}: base_seq={} entries={} epoch={} repr={} receipt={}",
                    state_file.display(),
                    snap.base_seq,
                    snap.entries.len(),
                    snap.binding.epoch,
                    snap.binding.repr_id,
                    snap.binding.receipt_id
                );
            }
            Ok(())
        }
        "recover" => {
            let (binding, report) = recover_resident_store(state_file, cas.root(), max_keys)
                .map_err(|e| format!("resident recover failed: {e}"))?;
            let out = JsonValue::object(vec![
                ("action", JsonValue::from("recover")),
                (
                    "state_file",
                    JsonValue::from(state_file.display().to_string()),
                ),
                ("binding", binding.to_json()),
                ("recovery", report.to_json()),
            ]);
            if json_out {
                println!("{}", out.to_pretty_string());
            } else {
                println!(
                    "recovered resident store {}: base_seq={} active_seq={} replayed_deltas={} truncated_tail_bytes={}",
                    state_file.display(),
                    report.base_seq,
                    report.active_seq,
                    report.replayed_deltas,
                    report.truncated_tail_bytes
                );
            }
            Ok(())
        }
        "compact" => {
            let (binding, recovery) = recover_resident_store(state_file, cas.root(), max_keys)
                .map_err(|e| format!("resident pre-compaction recovery failed: {e}"))?;
            let mut store = ResidentDeltaStore::open_existing(
                state_file,
                cas.root(),
                binding.clone(),
                max_keys,
                BTreeSet::new(),
            )
            .map_err(|e| format!("failed opening resident store for compaction: {e}"))?;
            let compact_report = store
                .compact()
                .map_err(|e| format!("resident compaction failed: {e}"))?;
            let out = JsonValue::object(vec![
                ("action", JsonValue::from("compact")),
                (
                    "state_file",
                    JsonValue::from(state_file.display().to_string()),
                ),
                ("binding", binding.to_json()),
                ("pre_recovery", recovery.to_json()),
                ("compaction", compact_report.to_json()),
            ]);
            if json_out {
                println!("{}", out.to_pretty_string());
            } else {
                println!(
                    "compacted resident store {}: seq {} -> {} ({} deltas, {} bytes, {} us)",
                    state_file.display(),
                    compact_report.old_base_seq,
                    compact_report.new_base_seq,
                    compact_report.compacted_deltas,
                    compact_report.snapshot_bytes_written,
                    compact_report.compaction_time_us
                );
            }
            Ok(())
        }
        other => Err(format!(
            "unknown `wrela resident` action '{other}' (expected inspect|compact|recover)"
        )),
    }
}
