#![forbid(unsafe_code)]

//! Public CLI subcommand `wrela time-monitor <inspect|verify>` for inspecting
//! persisted Tier 1 clock/epoch state and bounded temporal monitor verdicts.
//!
//! Explicitly separates all 5 non-satisfied verdict axes in both text and JSON output:
//! `missing_clock`, `failed_environment_assumption`, `pending_response`,
//! `violated_guarantee`, and `operational_fault` (plus `satisfied`).

use std::path::Path;

use wrela_admit::json::JsonValue;
use wrela_serve_core::{ClockMonitorSnapshot, TemporalMonitor, clock_monitor_path};

use crate::cli::{
    ParsedFlags, reject_path_overlapping_any_cas, resolve_cas_store, resolve_repo_root,
};

pub fn cmd_time_monitor(args: &[String]) -> Result<(), String> {
    let Some(action) = args.first().map(String::as_str) else {
        return Err(
            "usage: wrela time-monitor <inspect|verify> (--state-file <path> | --snapshot <path>) [--cas <dir>] [--root <dir>] [--json]"
                .into(),
        );
    };
    let flags = ParsedFlags::parse(
        &args[1..],
        &["--state-file", "--snapshot", "--cas", "--root"],
        &["--json"],
    )?;
    flags.ensure_no_positionals(&format!("time-monitor {action}"))?;

    let root_flag = flags.flag_str("--root");
    let root = resolve_repo_root(root_flag);
    let cas = resolve_cas_store(flags.flag_str("--cas"), root_flag);
    let json_out = flags.flag_bool("--json");

    let snap_path = match (flags.flag_str("--snapshot"), flags.flag_str("--state-file")) {
        (Some(_), Some(_)) => {
            return Err("specify either --snapshot or --state-file, not both".into());
        }
        (Some(p), None) => Path::new(p).to_path_buf(),
        (None, Some(sf)) => clock_monitor_path(Path::new(sf)),
        (None, None) => {
            return Err(
                "missing required --state-file <path> or --snapshot <path> for `wrela time-monitor`"
                    .into(),
            );
        }
    };
    reject_path_overlapping_any_cas(
        &snap_path,
        "clock monitor snapshot",
        cas.root(),
        &root,
        false,
    )?;

    match action {
        "inspect" | "verify" => {
            let snap = ClockMonitorSnapshot::load_and_verify(&snap_path)
                .map_err(|e| format!("clock monitor snapshot verification failed: {e}"))?;
            let mon = TemporalMonitor::from_snapshot(&snap)?;
            let diag = mon.diagnostics();
            let out = JsonValue::object(vec![
                ("action", JsonValue::from(action)),
                (
                    "snapshot_path",
                    JsonValue::from(snap_path.display().to_string()),
                ),
                ("behavior_id", JsonValue::Str(snap.behavior_id.to_hex())),
                (
                    "snapshot_sha256",
                    JsonValue::Str(snap.snapshot_sha256.to_hex()),
                ),
                ("policy", snap.policy.to_json()),
                ("clock", snap.clock.to_json()),
                ("verdict", JsonValue::from(diag.outcome.kind_str())),
                ("temporal_monitor", diag.to_json()),
            ]);
            if json_out {
                println!("{}", out.to_pretty_string());
            } else {
                println!(
                    "time-monitor {}: verdict={} epoch={} tick={} authority_valid={} active={} resolved={} dups_ignored={} unrelated_ignored={} ooo={} mem_bytes={} sha256={}",
                    snap_path.display(),
                    diag.outcome.kind_str(),
                    diag.clock_epoch,
                    diag.last_tick,
                    diag.authority_valid,
                    diag.active_obligations,
                    diag.resolved_count,
                    diag.duplicate_replies_ignored,
                    diag.unrelated_replies_ignored,
                    diag.out_of_order_replies,
                    diag.estimated_memory_bytes,
                    snap.snapshot_sha256
                );
            }
            Ok(())
        }
        other => Err(format!(
            "unknown `wrela time-monitor` action '{other}' (expected inspect|verify)"
        )),
    }
}
