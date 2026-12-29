#![forbid(unsafe_code)]

//! Unprivileged Tier 2A `wrela-shadowd` daemon consuming unidirectional `SidecarFrame` streams
//! from `wrela-serve-core` and executing N zero-capability `CAPTURE_ONLY` verified shadows.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_admit::cas::CasStore;
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::{CoreKernelId, core_kernel_identity_digest};
use wrela_serve_core::{SidecarFrame, parse_secret_fields_csv};
use wrela_sidecars::shadow::{
    CapturedEffect, PrimaryExecutionSnapshot, ShadowArg, ShadowInstance, ShadowRuntime,
    ShadowTarget,
};
use wrela_sidecars::telemetry::{
    CostHeadroom, PrimaryTelemetryMeta, TelemetryInitConfig, TelemetryPolicy, TelemetryWriter,
};
use wrela_sidecars::{
    SecretScrubber, SidecarInputSource, build_content_addressed_replay_slice,
    run_sidecar_input_loop, validate_sidecar_input_source,
};
use wrela_spec::{CheckedSpec, Digest, check_bytes};

fn load_spec(path: &Path, root: &Path) -> Result<(String, CheckedSpec), String> {
    let defs = fs::read(root.join("wrela").join("defaults.wrela"))
        .map_err(|e| format!("failed to read defaults.wrela: {e}"))?;
    let bytes =
        fs::read(path).map_err(|e| format!("failed to read spec {}: {e}", path.display()))?;
    let checked = check_bytes(&bytes, &defs)
        .map_err(|e| format!("spec check failed {}: {e}", path.display()))?;
    Ok((String::from_utf8_lossy(&bytes).into_owned(), checked))
}

fn run(args: &[String]) -> Result<(), String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        eprintln!(
            "usage: wrela-shadowd --primary-spec <spec.wrela> --shadow <spec>[@<receipt>]... [--cas <dir>] [--root <dir>] [--kernel-id <hex>] [--telemetry-dir <dir>] [--secret-fields <csv>] [--allow-budget-mismatch] [--listen-tcp <127.0.0.1:port> | --listen-unix <path> | --pipe <path> | --stdin]"
        );
        return Ok(());
    }
    let (mut primary_spec, mut cas_dir, mut root_dir, mut kid_hex, mut tel_dir) =
        (None, None, None, None, None);
    let (mut shadow_args, mut secret_fields, mut allow_bm) = (Vec::new(), Vec::new(), false);
    let mut source = SidecarInputSource::Stdin;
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
            "--primary-spec" => primary_spec = Some(PathBuf::from(val(&mut i)?)),
            "--shadow" => shadow_args.push(ShadowArg::parse(&val(&mut i)?)?),
            "--cas" => cas_dir = Some(PathBuf::from(val(&mut i)?)),
            "--root" => root_dir = Some(PathBuf::from(val(&mut i)?)),
            "--kernel-id" => kid_hex = Some(val(&mut i)?),
            "--telemetry-dir" => tel_dir = Some(PathBuf::from(val(&mut i)?)),
            "--secret-fields" => secret_fields.extend(parse_secret_fields_csv(&val(&mut i)?)?),
            "--allow-budget-mismatch" => {
                allow_bm = true;
                i += 1;
            }
            "--listen-tcp" => source = SidecarInputSource::ListenTcp(val(&mut i)?),
            #[cfg(unix)]
            "--listen-unix" => source = SidecarInputSource::ListenUnix(PathBuf::from(val(&mut i)?)),
            "--pipe" => source = SidecarInputSource::Pipe(PathBuf::from(val(&mut i)?)),
            "--stdin" => {
                source = SidecarInputSource::Stdin;
                i += 1;
            }
            other => return Err(format!("unknown argument '{other}'")),
        }
    }
    let root =
        root_dir.unwrap_or_else(|| env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
    let cas = CasStore::new(cas_dir.unwrap_or_else(|| root.join(".cas")));
    validate_sidecar_input_source(&source, Some(cas.root()))?;
    validate_sidecar_input_source(&source, Some(&root.join(".cas")))?;
    let kernel_id = match kid_hex {
        Some(h) => CoreKernelId::from_hex(&h).map_err(|e| format!("invalid --kernel-id: {e}"))?,
        None => core_kernel_identity_digest(&root).map_err(|e| e.to_string())?,
    };
    let (_, primary_checked) = load_spec(
        &primary_spec.ok_or("missing required --primary-spec")?,
        &root,
    )?;
    let mut primary_scrubber = SecretScrubber::from_checked_spec(&primary_checked, None);
    primary_scrubber.add_word_indices(secret_fields.iter().copied());

    let mut shadows = ShadowRuntime::new();
    for (idx, sarg) in shadow_args.iter().enumerate() {
        let (src, s_checked) = load_spec(&sarg.spec_path, &root)?;
        let mut s_scrub = SecretScrubber::from_checked_spec(&s_checked, None);
        s_scrub.add_word_indices(secret_fields.iter().copied());
        let mut target = ShadowTarget::new(s_checked)
            .with_source(src)
            .with_secret_scrubber(s_scrub)
            .with_allow_budget_mismatch(allow_bm);
        if let Some(rid) = sarg.receipt_id {
            target = target.with_receipt_id(rid);
        }
        let inst = ShadowInstance::load_with_repo_root(idx, target, &cas, kernel_id, Some(&root))?;
        shadows.attach_loaded(inst)?;
    }

    let mut tel_writer: Option<TelemetryWriter> = None;
    let mut headroom = CostHeadroom::compute(
        wrela_spec::CostVec::default(),
        wrela_spec::CostBound::from_linear(0, 1, 0, 1, 0, 1, 0, 1),
        primary_checked.representative_n(),
        primary_checked.budget_expr(),
    );
    let run_id = format!(
        "shadowd_{}_{}",
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0),
        std::process::id()
    );

    let compute_headroom =
        |rep: &wrela_admit::cas::CostVec, bound: &wrela_admit::cas::CostBound| -> CostHeadroom {
            let rc = wrela_spec::CostVec {
                alu: rep.alu,
                mem: rep.mem,
                branch: rep.branch,
                mul_div: rep.mul_div,
            };
            let ax = |a: wrela_admit::cas::AxisBound| wrela_spec::AxisBound {
                lin_num: a.lin_num,
                lin_den: a.lin_den,
                log_mul: a.log_mul,
                quad_mul: a.quad_mul,
                const_val: a.const_val,
            };
            let cb = wrela_spec::CostBound {
                alu: ax(bound.alu),
                mem: ax(bound.mem),
                branch: ax(bound.branch),
                mul_div: ax(bound.mul_div),
            };
            CostHeadroom::compute(
                rc,
                cb,
                primary_checked.representative_n(),
                primary_checked.budget_expr(),
            )
        };

    let init_tel_writer = |tdir: &Path,
                           receipt_id: Digest,
                           bin_digest: Digest,
                           headroom: CostHeadroom,
                           scrubber: &SecretScrubber,
                           shadows: &ShadowRuntime|
     -> Result<TelemetryWriter, String> {
        let shadows_meta = shadows.manifests_json();
        TelemetryWriter::initialize(TelemetryInitConfig {
            dir: tdir.to_path_buf(),
            cas_root: Some(cas.root()),
            allow_collector_tcp: false,
            run_id: run_id.clone(),
            started_unix_secs: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0),
            policy: TelemetryPolicy::default(),
            scrubber: scrubber.clone(),
            primary: PrimaryTelemetryMeta {
                spec_name: primary_checked.name().to_string(),
                kernel_id,
                behavior_id: primary_checked.behavior_id,
                deploy_id: primary_checked.deploy_id,
                receipt_id,
                bin_digest,
                headroom,
            },
            shadows_meta: &shadows_meta,
            topology: None,
        })
    };

    let _frames = run_sidecar_input_loop(&source, |frame| {
        match frame {
            SidecarFrame::RunStart(meta) => {
                headroom = compute_headroom(&meta.representative_cost, &meta.cost_bound);
                if let Some(ref tdir) = tel_dir {
                    tel_writer = Some(init_tel_writer(
                        tdir,
                        Digest::from_bytes(*meta.receipt_id.as_bytes()),
                        Digest::from_bytes(*meta.bin_digest.as_bytes()),
                        headroom,
                        &primary_scrubber,
                        &shadows,
                    )?);
                }
            }
            SidecarFrame::Event(ev) => {
                for &idx in &ev.redacted_word_indices {
                    primary_scrubber.add_word_index(idx);
                }
                let receipt_id = Digest::from_bytes(*ev.receipt_id.as_bytes());
                if tel_writer.is_none()
                    && let Some(ref tdir) = tel_dir
                {
                    let admit_rid =
                        wrela_admit::sha256::Digest::from_bytes(*ev.receipt_id.as_bytes());
                    let fallback_bin_digest = match cas.get_verified_receipt(admit_rid) {
                        Ok(rcpt) => {
                            headroom = compute_headroom(
                                &rcpt.body.representative_cost,
                                &rcpt.body.cost_bound,
                            );
                            Digest::from_bytes(*rcpt.body.artifact_sha256.as_bytes())
                        }
                        Err(_) => receipt_id,
                    };
                    tel_writer = Some(init_tel_writer(
                        tdir,
                        receipt_id,
                        fallback_bin_digest,
                        headroom,
                        &primary_scrubber,
                        &shadows,
                    )?);
                }
                let captured: Vec<CapturedEffect> = ev
                    .effects
                    .iter()
                    .map(|e| CapturedEffect {
                        index: e.index,
                        tag: e.tag,
                        port: e.port.clone(),
                        args: e.args.clone(),
                        raw: wrela_admit::elf::EffectRecord {
                            tag: e.tag,
                            arg0: e.args.first().copied().unwrap_or(0),
                            arg1: e.args.get(1).copied().unwrap_or(0),
                            arg2: e.args.get(2).copied().unwrap_or(0),
                        },
                    })
                    .collect();
                let snap = PrimaryExecutionSnapshot {
                    run_id: &run_id,
                    event_seq: ev.event_seq,
                    handler_name: &ev.handler_name,
                    handler_by_name: ev.handler_by_name.as_deref(),
                    cmd: ev.cmd,
                    args: ev.public_args,
                    primary_checked: &primary_checked,
                    primary_receipt_id: receipt_id,
                    primary_decision: &ev.decision,
                    primary_status: ev.status,
                    primary_reply: ev.reply,
                    primary_post_state: &ev.public_post_state,
                    primary_effects: captured.clone(),
                    primary_latency_us: ev.primary_exec_us,
                    primary_headroom: headroom,
                    primary_scrubber: &primary_scrubber,
                };
                let mut out = shadows.run_step(&snap);
                let mut union_scrubber = primary_scrubber.clone();
                for inst in shadows.instances() {
                    union_scrubber = union_scrubber.merge(inst.scrubber());
                }
                if let Some(ref mut tel) = tel_writer {
                    if tel
                        .policy()
                        .replays
                        .should_capture(out.any_diverged, ev.decision != "ok")
                    {
                        let slice = build_content_addressed_replay_slice(
                            &primary_checked,
                            receipt_id,
                            kernel_id,
                            ev.durable_seq,
                            &ev.public_post_state,
                            &ev.public_pre_state,
                            ev.cmd,
                            &ev.handler_name,
                            ev.handler_arity,
                            ev.public_args,
                            ev.explicit_entropy_seed,
                            &ev.decision,
                            ev.status,
                            ev.reply,
                            &captured,
                            &out.scrubbed_outcomes,
                            out.any_diverged,
                            &union_scrubber,
                        );
                        let dig = tel.write_replay_slice(&slice)?.to_hex();
                        for d in &mut out.diffs {
                            d.replay_digest = Some(dig.clone());
                        }
                    }
                    let jsons: Vec<JsonValue> = out
                        .diffs
                        .iter()
                        .map(|d| d.to_json(&union_scrubber))
                        .collect();
                    tel.record_shadow_diffs(&jsons);
                    let _ = tel.maybe_flush_batch()?;
                }
            }
            SidecarFrame::RunEnd { .. } => {
                if let Some(ref mut tel) = tel_writer {
                    let _ = tel.flush()?;
                }
            }
        }
        Ok(())
    })?;
    if let Some(ref mut tel) = tel_writer {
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
