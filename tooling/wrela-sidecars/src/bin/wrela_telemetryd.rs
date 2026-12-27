#![forbid(unsafe_code)]

//! Unprivileged Tier 2A `wrela-telemetryd` daemon consuming unidirectional `SidecarFrame`
//! streams from `wrela-serve-core` and writing bounded zstd telemetry (`runs/`, `metrics.zst`,
//! `events.zst`, `replays/`) strictly outside `.cas/`.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_admit::json::JsonValue;
use wrela_serve_core::{SidecarFrame, SidecarRunMeta, parse_secret_fields_csv};
use wrela_sidecars::telemetry::{
    CostHeadroom, HandlerOutcomeKind, PrimaryTelemetryMeta, ReplayCapturePolicy,
    TelemetryInitConfig, TelemetryPolicy, TelemetrySink, TelemetryWriter, UNKNOWN_HANDLER_BUCKET,
    UNKNOWN_HANDLER_CMD_ID, unix_now_secs,
};
use wrela_sidecars::{
    SecretScrubber, SidecarInputSource, TopologyBinding, derive_deterministic_seed,
    run_sidecar_input_loop, validate_sidecar_input_source,
};
use wrela_spec::{BehaviorId, DeployId, Digest};

fn run(args: &[String]) -> Result<(), String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        eprintln!(
            "usage: wrela-telemetryd --telemetry-dir <dir> [--cas <dir>] [--listen-tcp <127.0.0.1:port> | --listen-unix <path> | --pipe <path> | --stdin] [--retention-secs <n>] [--max-bytes <n>] [--replays <policy>] [--sink <sink>] [--allow-tcp-send] [--topology <file>] [--secret-fields <csv>]"
        );
        return Ok(());
    }
    let (mut tel_dir, mut cas_dir, mut topo_path) = (None, None, None);
    let mut source = SidecarInputSource::Stdin;
    let mut policy = TelemetryPolicy::default();
    let mut allow_tcp_send = false;
    let mut scrubber = SecretScrubber::new();
    let mut i = 0usize;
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
            "--telemetry-dir" => tel_dir = Some(PathBuf::from(val(&mut i)?)),
            "--cas" => cas_dir = Some(PathBuf::from(val(&mut i)?)),
            "--listen-tcp" => source = SidecarInputSource::ListenTcp(val(&mut i)?),
            #[cfg(unix)]
            "--listen-unix" => source = SidecarInputSource::ListenUnix(PathBuf::from(val(&mut i)?)),
            "--pipe" => source = SidecarInputSource::Pipe(PathBuf::from(val(&mut i)?)),
            "--stdin" => {
                source = SidecarInputSource::Stdin;
                i += 1;
            }
            "--retention-secs" => {
                policy.retention_secs = val(&mut i)?
                    .parse()
                    .map_err(|e| format!("invalid --retention-secs: {e}"))?
            }
            "--max-bytes" => {
                policy.max_size_bytes = val(&mut i)?
                    .parse()
                    .map_err(|e| format!("invalid --max-bytes: {e}"))?
            }
            "--replays" => policy.replays = ReplayCapturePolicy::parse(&val(&mut i)?)?,
            "--sink" => policy.sink = TelemetrySink::parse(&val(&mut i)?)?,
            "--allow-tcp-send" => {
                allow_tcp_send = true;
                i += 1;
            }
            "--topology" => topo_path = Some(PathBuf::from(val(&mut i)?)),
            "--secret-fields" => scrubber.add_word_indices(parse_secret_fields_csv(&val(&mut i)?)?),
            other => return Err(format!("unknown argument '{other}'")),
        }
    }
    let tel_dir = tel_dir.ok_or("missing required --telemetry-dir <dir>")?;
    validate_sidecar_input_source(&source, cas_dir.as_deref())?;
    let topo = topo_path
        .as_deref()
        .map(TopologyBinding::from_file)
        .transpose()?;
    policy.validate_with_telemetry_dir(cas_dir.as_deref(), Some(&tel_dir))?;
    policy.validate_collector_capability(allow_tcp_send)?;

    let mut writer: Option<TelemetryWriter> = None;
    let mut headroom = CostHeadroom::compute(
        wrela_spec::CostVec::default(),
        wrela_spec::CostBound::from_linear(0, 1, 0, 1, 0, 1, 0, 1),
        1,
        wrela_spec::BudgetExpr::zero(),
    );

    let init_writer = |meta: &SidecarRunMeta,
                       scrubber: &SecretScrubber,
                       headroom: &mut CostHeadroom|
     -> Result<TelemetryWriter, String> {
        let now_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0);
        let run_id = format!("telemetryd_{now_secs}_{}", std::process::id());
        let rc = wrela_spec::CostVec {
            alu: meta.representative_cost.alu,
            mem: meta.representative_cost.mem,
            branch: meta.representative_cost.branch,
            mul_div: meta.representative_cost.mul_div,
        };
        let ax = |a: wrela_admit::cas::AxisBound| wrela_spec::AxisBound {
            lin_num: a.lin_num,
            lin_den: a.lin_den,
            log_mul: a.log_mul,
            quad_mul: a.quad_mul,
            const_val: a.const_val,
        };
        let cb = wrela_spec::CostBound {
            alu: ax(meta.cost_bound.alu),
            mem: ax(meta.cost_bound.mem),
            branch: ax(meta.cost_bound.branch),
            mul_div: ax(meta.cost_bound.mul_div),
        };
        *headroom = CostHeadroom::compute(rc, cb, 1, wrela_spec::BudgetExpr::zero());
        TelemetryWriter::initialize(TelemetryInitConfig {
            dir: tel_dir.clone(),
            cas_root: cas_dir.as_deref(),
            allow_collector_tcp: allow_tcp_send,
            run_id,
            started_unix_secs: now_secs,
            policy: policy.clone(),
            scrubber: scrubber.clone(),
            primary: PrimaryTelemetryMeta {
                spec_name: meta.spec_name.clone(),
                kernel_id: meta.kernel_id,
                behavior_id: BehaviorId::new(Digest::from_bytes(
                    *meta.behavior_id.digest().as_bytes(),
                )),
                deploy_id: DeployId::new(Digest::from_bytes(*meta.deploy_id.digest().as_bytes())),
                receipt_id: Digest::from_bytes(*meta.receipt_id.as_bytes()),
                bin_digest: Digest::from_bytes(*meta.bin_digest.as_bytes()),
                headroom: *headroom,
            },
            shadows_meta: &[],
            topology: topo.as_ref(),
        })
    };

    let _frames = run_sidecar_input_loop(&source, |frame| {
        match frame {
            SidecarFrame::RunStart(meta) => {
                writer = Some(init_writer(&meta, &scrubber, &mut headroom)?);
            }
            SidecarFrame::Event(ev) => {
                for &idx in &ev.redacted_word_indices {
                    scrubber.add_word_index(idx);
                }
                if writer.is_none() {
                    let meta = SidecarRunMeta {
                        spec_name: ev.spec_name.clone(),
                        behavior_id: ev.behavior_id,
                        deploy_id: ev.deploy_id,
                        receipt_id: ev.receipt_id,
                        bin_digest: ev.receipt_id,
                        kernel_id: ev.kernel_id,
                        state_word_count: ev.public_post_state.len(),
                        representative_cost: wrela_admit::cas::CostVec::default(),
                        cost_bound: wrela_admit::cas::CostBound::from_linear(
                            0, 1, 0, 1, 0, 1, 0, 1,
                        ),
                    };
                    writer = Some(init_writer(&meta, &scrubber, &mut headroom)?);
                }
                let tel = writer.as_mut().unwrap();
                let kind = match ev.decision.as_str() {
                    "reject" => HandlerOutcomeKind::Reject,
                    "capability_denied" => HandlerOutcomeKind::CapabilityDenied,
                    _ => HandlerOutcomeKind::Ok,
                };
                let mcmd = if ev.handler_name == UNKNOWN_HANDLER_BUCKET {
                    UNKNOWN_HANDLER_CMD_ID
                } else {
                    ev.cmd
                };
                tel.record_handler_event(
                    mcmd,
                    &ev.handler_name,
                    kind,
                    ev.total_latency_us,
                    ev.fsync_us,
                    ev.effects.len() as u64,
                );

                let mut replay_dig: Option<String> = None;
                let rejected_or_denied = !matches!(kind, HandlerOutcomeKind::Ok);
                if tel
                    .policy()
                    .replays
                    .should_capture(false, rejected_or_denied)
                {
                    let bid =
                        BehaviorId::new(Digest::from_bytes(*ev.behavior_id.digest().as_bytes()));
                    let seed = ev
                        .explicit_entropy_seed
                        .unwrap_or_else(|| derive_deterministic_seed(bid, ev.cmd, ev.public_args));
                    let scrubbed_args = JsonValue::Array(
                        (0..ev.handler_arity.min(3))
                            .map(|i| {
                                if ev.redacted_arg_indices.contains(&i) {
                                    JsonValue::from(wrela_serve_core::REDACTED_SECRET_MARKER)
                                } else {
                                    JsonValue::Uint(ev.public_args[i])
                                }
                            })
                            .collect(),
                    );
                    let reply_val = if ev.reply_redacted {
                        JsonValue::from(wrela_serve_core::REDACTED_SECRET_MARKER)
                    } else {
                        JsonValue::Uint(ev.reply)
                    };
                    let effs: Vec<JsonValue> = ev.effects.iter().map(|e| e.to_json()).collect();
                    let primary_out = JsonValue::object(vec![
                        ("decision", JsonValue::from(ev.decision.as_str())),
                        ("status", JsonValue::Uint(ev.status)),
                        ("reply", reply_val),
                        ("durable_seq", JsonValue::Uint(ev.durable_seq)),
                        ("effects", JsonValue::Array(effs)),
                        (
                            "post_state",
                            scrubber.scrub_state_slice(&ev.public_post_state),
                        ),
                    ]);
                    let slice = JsonValue::object(vec![
                        ("schema_version", JsonValue::Uint(1)),
                        ("spec_name", JsonValue::from(ev.spec_name.as_str())),
                        ("behavior_id", JsonValue::Str(ev.behavior_id.to_hex())),
                        ("receipt_id", JsonValue::Str(ev.receipt_id.to_hex())),
                        ("deploy_id", JsonValue::Str(ev.deploy_id.to_hex())),
                        ("kernel_id", JsonValue::Str(ev.kernel_id.to_hex())),
                        ("entropy_seed", JsonValue::Uint(seed)),
                        ("steps", JsonValue::Uint(1)),
                        (
                            "pre_state",
                            scrubber.scrub_state_slice(&ev.public_pre_state),
                        ),
                        (
                            "events",
                            JsonValue::Array(vec![JsonValue::object(vec![
                                ("cmd", JsonValue::Uint(ev.cmd)),
                                ("handler", JsonValue::from(ev.handler_name.as_str())),
                                ("args", scrubbed_args),
                                ("recorded", primary_out.clone()),
                            ])]),
                        ),
                        ("primary_outcome", primary_out),
                        ("shadow_outcomes", JsonValue::Array(Vec::new())),
                        ("diverged", JsonValue::Bool(false)),
                        (
                            "redacted_word_indices",
                            JsonValue::Array(
                                ev.redacted_word_indices
                                    .iter()
                                    .copied()
                                    .map(JsonValue::from)
                                    .collect(),
                            ),
                        ),
                        (
                            "redacted_arg_indices",
                            JsonValue::Array(
                                ev.redacted_arg_indices
                                    .iter()
                                    .copied()
                                    .map(JsonValue::from)
                                    .collect(),
                            ),
                        ),
                    ]);
                    replay_dig = Some(tel.write_replay_slice(&slice)?.to_hex());
                }
                let reply_val = if ev.reply_redacted {
                    JsonValue::from(wrela_serve_core::REDACTED_SECRET_MARKER)
                } else {
                    JsonValue::Uint(ev.reply)
                };
                let rec = JsonValue::object(vec![
                    ("schema_version", JsonValue::Uint(1)),
                    ("run_id", JsonValue::from(tel.run_id())),
                    ("event_seq", JsonValue::Uint(ev.event_seq)),
                    ("timestamp_unix_secs", JsonValue::Uint(unix_now_secs())),
                    ("spec", JsonValue::from(ev.spec_name.as_str())),
                    ("behavior_id", JsonValue::Str(ev.behavior_id.to_hex())),
                    ("deploy_id", JsonValue::Str(ev.deploy_id.to_hex())),
                    ("cmd", JsonValue::Uint(ev.cmd)),
                    ("handler", JsonValue::from(ev.handler_name.as_str())),
                    ("decision", JsonValue::from(ev.decision.as_str())),
                    ("status", JsonValue::Uint(ev.status)),
                    ("reply", reply_val),
                    ("durable_seq", JsonValue::Uint(ev.durable_seq)),
                    (
                        "effects",
                        JsonValue::Array(ev.effects.iter().map(|e| e.to_json()).collect()),
                    ),
                    (
                        "post_state",
                        scrubber.scrub_state_slice(&ev.public_post_state),
                    ),
                    ("latency_us", JsonValue::Uint(ev.total_latency_us)),
                    ("fsync_us", JsonValue::Uint(ev.fsync_us)),
                    ("cost_headroom", headroom.to_json()),
                    (
                        "replay_digest",
                        replay_dig
                            .as_deref()
                            .map_or(JsonValue::Null, JsonValue::from),
                    ),
                ]);
                tel.record_run_event(&rec);
                let _ = tel.maybe_flush_batch()?;
            }
            SidecarFrame::RunEnd { .. } => {
                if let Some(ref mut tel) = writer {
                    let _ = tel.flush()?;
                }
            }
        }
        Ok(())
    })?;
    if let Some(ref mut tel) = writer {
        let _ = tel.flush()?;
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
