#![forbid(unsafe_code)]

//! Standalone Tier 1 `wrela-serve-core` execution micro-runner binary.

use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use wrela_admit::cas::{CasStore, ExecutionPlanId, TargetId, reject_path_overlapping_cas};
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_admit::sha256::Digest;
use wrela_serve_core::{
    BuiltinReprCodec, CanonicalCheckpoint, CapabilityManifest, CheckpointImportRequest,
    ClockPolicy, ClockPolicyMode, DurableClockState, MachineRuntimeMeta, MemoryModePolicy,
    NonBlockingTcpSink, ReplacementMeta, ServeCoreConfig, ServeCoreRuntime, SwapCrashPoint,
    WasmLaunchConfig, WorkerCountPolicy, import_checkpoint_atomic, parse_secret_fields_csv,
    secret_handoff_path, swap_meta_path,
};
#[cfg(unix)]
use wrela_serve_core::{NonBlockingPipeSink, NonBlockingUnixSink};

fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
    let t = raw.trim();
    if t.is_empty() {
        return Ok(Vec::new());
    }
    t.split(',')
        .map(|p| {
            let s = p.trim();
            if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex U64 '{s}': {e}"))
            } else {
                s.parse::<u64>()
                    .map_err(|e| format!("invalid U64 '{s}': {e}"))
            }
        })
        .collect()
}

fn run(args: &[String]) -> Result<(), String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        eprintln!(
            "usage: wrela-serve-core --meta <meta.json> --caps <caps.json> [--cas <dir>] [--root <dir>] [--kernel-id <hex>] [--receipt <hex>] [--target <name>] [--target-id <hex>] [--memory-mode <mode>] [--execution-plan-id <hex>] [--workers <1|N|auto>] [--no-simd128] [--adapter-sha256 <hex>] [--wasmtime-bin <path>] [--wasm-timeout-ms <ms>] [--state-file <json>] [--init-state <csv>] [--import-checkpoint <json>] [--export-checkpoint <json>] [--secret-handoff <path>] [--repr <direct|bitset|sorted_set>] [--out-log <ndjson>] [--secret-fields <csv>] [--sidecar-tcp <addr>]... [--sidecar-unix <path>]... [--sidecar-pipe <path>]... (--events <ndjson> | --tcp <127.0.0.1:port>) [--max-events <n>] [--allow-budget-mismatch] [--json]"
        );
        return Ok(());
    }
    let (mut meta_path, mut caps_path, mut cas_dir, mut root_dir) = (None, None, None, None);
    let (mut kid_hex, mut receipt_hex, mut state_file, mut init_csv) = (None, None, None, None);
    let (mut import_checkpoint, mut export_checkpoint, mut secret_handoff, mut repr_name) =
        (None, None, None, None);
    let (mut target_name, mut target_id_hex, mut memory_mode, mut execution_plan_id_hex) =
        (None, None, None, None);
    let mut workers = WorkerCountPolicy::One;
    let mut no_simd128 = false;
    let (mut adapter_sha_hex, mut wasmtime_bin, mut wasm_timeout_ms) = (None, None, None);
    let (mut clock_policy_mode, mut clock_epoch, mut clock_tick) = (None, None, None);
    let (mut clock_max_step, mut clock_max_stall, mut clock_max_skew) = (None, None, None);
    let (mut clock_max_pending, mut clock_default_deadline, mut clock_host_id) = (None, None, None);
    let mut require_clock_flag = false;
    let (mut out_log, mut events_path, mut tcp_addr, mut max_events) = (None, None, None, None);
    let (mut s_tcps, mut s_unixs, mut s_pipes, mut sec_fields) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut allow_bm, mut json_out, mut i) = (false, false, 0usize);

    while i < args.len() {
        let (flag, inline) = match args[i].split_once('=') {
            Some((k, v)) if k.starts_with("--") => (k, Some(v)),
            _ => (args[i].as_str(), None),
        };
        let val = |idx: &mut usize| -> Result<String, String> {
            if let Some(v) = inline {
                *idx += 1;
                Ok(v.into())
            } else {
                let v = args
                    .get(*idx + 1)
                    .ok_or_else(|| format!("flag '{flag}' requires a value"))?;
                *idx += 2;
                Ok(v.clone())
            }
        };
        match flag {
            "--meta" => meta_path = Some(PathBuf::from(val(&mut i)?)),
            "--caps" => caps_path = Some(PathBuf::from(val(&mut i)?)),
            "--cas" => cas_dir = Some(PathBuf::from(val(&mut i)?)),
            "--root" => root_dir = Some(PathBuf::from(val(&mut i)?)),
            "--kernel-id" => kid_hex = Some(val(&mut i)?),
            "--receipt" => receipt_hex = Some(val(&mut i)?),
            "--target" => target_name = Some(val(&mut i)?),
            "--target-id" => target_id_hex = Some(val(&mut i)?),
            "--memory-mode" => {
                let raw = val(&mut i)?;
                let parsed = MemoryModePolicy::parse(&raw)?;
                memory_mode = Some(parsed.as_str().to_string());
            }
            "--execution-plan-id" => execution_plan_id_hex = Some(val(&mut i)?),
            "--workers" => workers = WorkerCountPolicy::parse(&val(&mut i)?)?,
            "--no-simd128" => {
                no_simd128 = true;
                i += 1;
            }
            "--adapter-sha256" => adapter_sha_hex = Some(val(&mut i)?),
            "--clock-policy" => clock_policy_mode = Some(ClockPolicyMode::parse(&val(&mut i)?)?),
            "--clock-epoch" => {
                clock_epoch = Some(
                    val(&mut i)?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --clock-epoch: {e}"))?,
                );
            }
            "--clock-tick" => {
                clock_tick = Some(
                    val(&mut i)?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --clock-tick: {e}"))?,
                );
            }
            "--clock-max-step" => {
                clock_max_step = Some(
                    val(&mut i)?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --clock-max-step: {e}"))?,
                );
            }
            "--clock-max-stall" => {
                clock_max_stall = Some(
                    val(&mut i)?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --clock-max-stall: {e}"))?,
                );
            }
            "--clock-max-skew" => {
                clock_max_skew = Some(
                    val(&mut i)?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --clock-max-skew: {e}"))?,
                );
            }
            "--clock-max-pending" => {
                clock_max_pending = Some(
                    val(&mut i)?
                        .parse::<usize>()
                        .map_err(|e| format!("invalid --clock-max-pending: {e}"))?,
                );
            }
            "--clock-default-deadline" => {
                clock_default_deadline = Some(
                    val(&mut i)?
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --clock-default-deadline: {e}"))?,
                );
            }
            "--clock-host-id" => clock_host_id = Some(val(&mut i)?),
            "--require-clock" => {
                require_clock_flag = true;
                i += 1;
            }
            "--wasmtime-bin" => wasmtime_bin = Some(PathBuf::from(val(&mut i)?)),
            "--wasm-timeout-ms" => {
                let ms = val(&mut i)?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --wasm-timeout-ms: {e}"))?;
                if ms == 0 {
                    return Err("--wasm-timeout-ms must be >= 1".into());
                }
                wasm_timeout_ms = Some(ms);
            }
            "--state-file" => state_file = Some(PathBuf::from(val(&mut i)?)),
            "--init-state" => init_csv = Some(val(&mut i)?),
            "--import-checkpoint" => import_checkpoint = Some(PathBuf::from(val(&mut i)?)),
            "--export-checkpoint" => export_checkpoint = Some(PathBuf::from(val(&mut i)?)),
            "--secret-handoff" => secret_handoff = Some(PathBuf::from(val(&mut i)?)),
            "--repr" => repr_name = Some(val(&mut i)?),
            "--out-log" => out_log = Some(PathBuf::from(val(&mut i)?)),
            "--events" => events_path = Some(PathBuf::from(val(&mut i)?)),
            "--tcp" => tcp_addr = Some(val(&mut i)?),
            "--max-events" => {
                let n = val(&mut i)?
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --max-events: {e}"))?;
                if n == 0 {
                    return Err("--max-events must be >= 1".into());
                }
                max_events = Some(n);
            }
            "--secret-fields" => sec_fields.extend(parse_secret_fields_csv(&val(&mut i)?)?),
            "--sidecar-tcp" => s_tcps.push(val(&mut i)?),
            "--sidecar-unix" => s_unixs.push(PathBuf::from(val(&mut i)?)),
            "--sidecar-pipe" => s_pipes.push(PathBuf::from(val(&mut i)?)),
            "--allow-budget-mismatch" => {
                allow_bm = true;
                i += 1;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
    }

    if events_path.is_some() == tcp_addr.is_some() {
        return Err("specify exactly one of --events <ndjson> or --tcp <127.0.0.1:port>".into());
    }
    let mut meta =
        MachineRuntimeMeta::from_file(&meta_path.ok_or("missing required --meta <meta.json>")?)?;
    for idx in sec_fields {
        meta.secret_mask.word_indices.insert(idx);
    }
    let manifest =
        CapabilityManifest::from_file(&caps_path.ok_or("missing required --caps <caps.json>")?)?;
    let root =
        root_dir.unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
    let cas = CasStore::new(cas_dir.unwrap_or_else(|| root.join(".cas")));
    let default_cas = root.join(".cas");
    for p in &s_unixs {
        if p.as_os_str().is_empty() {
            return Err("invalid empty --sidecar-unix path".into());
        }
        let _ = reject_path_overlapping_cas(p, "--sidecar-unix", cas.root(), false)?;
        let _ = reject_path_overlapping_cas(p, "--sidecar-unix", &default_cas, false)?;
    }
    for p in &s_pipes {
        if p.as_os_str().is_empty() {
            return Err("invalid empty --sidecar-pipe path".into());
        }
        let _ = reject_path_overlapping_cas(p, "--sidecar-pipe", cas.root(), false)?;
        let _ = reject_path_overlapping_cas(p, "--sidecar-pipe", &default_cas, false)?;
    }
    let kernel_id = match kid_hex {
        Some(h) => CoreKernelId::from_hex(&h).map_err(|e| format!("invalid --kernel-id: {e}"))?,
        None => core_kernel_identity_digest(&root).map_err(|e| e.to_string())?,
    };
    let receipt_id = receipt_hex
        .as_deref()
        .map(|h| Digest::from_hex(h).map_err(|e| format!("invalid --receipt: {e}")))
        .transpose()?;
    let target_id = target_id_hex
        .as_deref()
        .map(|h| TargetId::from_hex(h).map_err(|e| format!("invalid --target-id: {e}")))
        .transpose()?;
    let execution_plan_id = execution_plan_id_hex
        .as_deref()
        .map(|h| {
            ExecutionPlanId::from_hex(h).map_err(|e| format!("invalid --execution-plan-id: {e}"))
        })
        .transpose()?;
    let init_state = init_csv.as_deref().map(parse_u64_csv).transpose()?;

    let mut wasm_policy = WasmLaunchConfig::default();
    if let Some(hex) = adapter_sha_hex {
        wasm_policy.expected_adapter_sha256 =
            Digest::from_hex(&hex).map_err(|e| format!("invalid --adapter-sha256: {e}"))?;
    }
    if let Some(bin) = wasmtime_bin {
        wasm_policy.wasmtime_bin = Some(bin);
    }
    if let Some(ms) = wasm_timeout_ms {
        wasm_policy.call_timeout = Duration::from_millis(ms);
    }
    if no_simd128 {
        wasm_policy.host_supports_simd128 = false;
    }

    let codec = match repr_name.as_deref() {
        Some(r) => BuiltinReprCodec::parse(r)?,
        None => BuiltinReprCodec::Direct,
    };
    let schema_fields = meta.checkpoint_schema_fields();
    if let Some(ref cp_path) = import_checkpoint {
        let sf = state_file
            .as_ref()
            .ok_or("--import-checkpoint requires --state-file <json>")?;
        let cp = CanonicalCheckpoint::load_and_verify(cp_path)?;
        let handoff_fallback = secret_handoff_path(cp_path);
        let handoff_ref = secret_handoff.as_deref().or_else(|| {
            cp.secret_handoff
                .has_secret_fields
                .then_some(handoff_fallback.as_path())
        });
        let req = CheckpointImportRequest {
            state_file: sf,
            target_meta: &meta,
            expected_schema: &schema_fields,
            target_codec: &codec,
            cas: &cas,
            kernel_id,
            repo_root: Some(&root),
            target_name: target_name.as_deref(),
            target_id,
            pinned_receipt_id: receipt_id,
            memory_mode: memory_mode.as_deref(),
            execution_plan_id,
            host_capabilities: None,
            allow_budget_mismatch: allow_bm,
            secret_handoff_file: handoff_ref,
            crash_point: SwapCrashPoint::None,
        };
        let _ = import_checkpoint_atomic(&cp, &req, |_| Ok(()))?;
    }

    let (clock_policy, initial_clock) = if clock_policy_mode.is_some()
        || clock_epoch.is_some()
        || clock_tick.is_some()
        || clock_max_step.is_some()
        || clock_max_stall.is_some()
        || clock_max_skew.is_some()
        || clock_max_pending.is_some()
        || clock_default_deadline.is_some()
        || clock_host_id.is_some()
        || require_clock_flag
    {
        let mut policy = match clock_policy_mode.unwrap_or(ClockPolicyMode::AuthoritativeEpochClock)
        {
            ClockPolicyMode::LogicalTick => ClockPolicy::logical_default(),
            ClockPolicyMode::AuthoritativeEpochClock => ClockPolicy::authoritative_default(),
        };
        if let Some(v) = clock_max_step {
            policy.max_step_delta = v;
        }
        if let Some(v) = clock_max_stall {
            policy.max_stall_ticks = v;
        }
        if let Some(v) = clock_max_skew {
            policy.max_skew_ticks = v;
        }
        if let Some(v) = clock_max_pending {
            policy.max_pending_deadlines = v;
        }
        if let Some(v) = clock_default_deadline {
            policy.default_deadline_ticks = v;
        }
        if require_clock_flag {
            policy.require_clock = true;
        }
        let host = clock_host_id.unwrap_or_else(|| "local".to_string());
        let init_clk =
            DurableClockState::init(clock_epoch.unwrap_or(0), clock_tick.unwrap_or(0), host);
        (Some(policy), Some(init_clk))
    } else {
        (None, None)
    };

    let mut rt = ServeCoreRuntime::load(
        meta,
        manifest.clone(),
        &cas,
        kernel_id,
        ServeCoreConfig {
            state_file: state_file.clone(),
            init_state,
            out_log,
            secret_base_fallback: None,
            allow_budget_mismatch: allow_bm,
            receipt_id,
            target_name,
            target_id,
            memory_mode,
            execution_plan_id,
            repo_root: Some(root),
            host_capabilities: None,
            wasm_policy,
            workers,
        },
    )?;
    if let (Some(policy), Some(init_clk)) = (clock_policy, initial_clock) {
        rt.attach_clock_monitor(policy, init_clk)?;
    }
    for a in &s_tcps {
        rt.add_sidecar_sink(Box::new(NonBlockingTcpSink::connect_loopback(a)?));
    }
    #[cfg(unix)]
    for p in &s_unixs {
        rt.add_sidecar_sink(Box::new(NonBlockingUnixSink::connect_unix(p)?));
    }
    #[cfg(unix)]
    for p in &s_pipes {
        rt.add_sidecar_sink(Box::new(NonBlockingPipeSink::open_fifo(p)?));
    }
    #[cfg(not(unix))]
    if !s_unixs.is_empty() || !s_pipes.is_empty() {
        return Err("--sidecar-unix and --sidecar-pipe require Unix".into());
    }

    let bind_addr = tcp_addr
        .as_deref()
        .map(|tcp| manifest.validate_tcp_bind(tcp))
        .transpose()?;

    rt.emit_run_start();
    if let Some(ev_path) = events_path {
        let run_res = rt.run_events_file(Path::new(&ev_path), max_events);
        rt.emit_run_end();
        let resps = run_res?;
        if let Some(ref export_path) = export_checkpoint {
            let epoch = state_file
                .as_ref()
                .and_then(|sf| {
                    ReplacementMeta::load_opt(&swap_meta_path(sf))
                        .ok()
                        .flatten()
                })
                .map_or(0, |m| m.epoch);
            let handoff_default = secret_handoff_path(export_path);
            let handoff_out = if rt.meta().secret_mask.secret_word_indices().is_empty() {
                None
            } else {
                Some(secret_handoff.as_deref().unwrap_or(&handoff_default))
            };
            let cp = rt.export_checkpoint(&codec, schema_fields, epoch, handoff_out)?;
            cp.save_atomic(export_path, cas.root())?;
        }
        let s = rt.summary();
        if json_out {
            println!("{}", s.to_json(Some(&resps)).to_pretty_string());
        } else {
            println!(
                "serve-core '{}' complete: total={} accepted={} rejected={} capability_denials={} effects_dispatched={} durable_seq={} sidecar_emitted={} sidecar_dropped={}",
                s.spec_name,
                s.total_events,
                s.accepted_events,
                s.rejected_events,
                s.capability_denials,
                s.effects_dispatched,
                s.durable_seq,
                s.sidecar_emitted_frames,
                s.sidecar_dropped_frames
            );
        }
    } else if let Some(bind_addr) = bind_addr {
        let run_res = rt.run_tcp_server(bind_addr, max_events, |local_addr| {
            println!("LISTENING {local_addr}");
            std::io::stdout()
                .flush()
                .map_err(|e| format!("failed to flush stdout: {e}"))
        });
        rt.emit_run_end();
        run_res?;
        if let Some(ref export_path) = export_checkpoint {
            let epoch = state_file
                .as_ref()
                .and_then(|sf| {
                    ReplacementMeta::load_opt(&swap_meta_path(sf))
                        .ok()
                        .flatten()
                })
                .map_or(0, |m| m.epoch);
            let handoff_default = secret_handoff_path(export_path);
            let handoff_out = if rt.meta().secret_mask.secret_word_indices().is_empty() {
                None
            } else {
                Some(secret_handoff.as_deref().unwrap_or(&handoff_default))
            };
            let cp = rt.export_checkpoint(&codec, schema_fields, epoch, handoff_out)?;
            cp.save_atomic(export_path, cas.root())?;
        }
        if json_out {
            println!("{}", rt.summary().to_json(None).to_pretty_string());
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}
