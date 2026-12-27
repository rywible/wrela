#![forbid(unsafe_code)]

//! Unprivileged Tier 2A `wrela-adapterd` daemon consuming unidirectional `SidecarFrame` streams
//! from `wrela-serve-core` and dispatching authorized outbound effects via `AdapterRegistry`.

use std::env;
use std::fs::OpenOptions;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::PathBuf;
use std::process::ExitCode;

use wrela_admit::cas::reject_path_overlapping_cas;
use wrela_serve_core::{CapabilityManifest, SidecarFrame, reject_symlink_or_non_regular};
use wrela_sidecars::adapters::{
    AdapterRegistry, ExternAdapter, LoopbackTcpAdapter, PostgresAdapter, RabbitMqAdapter,
};
use wrela_sidecars::{SidecarInputSource, run_sidecar_input_loop, validate_sidecar_input_source};

fn run(args: &[String]) -> Result<(), String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        eprintln!(
            "usage: wrela-adapterd --caps <caps.json> [--cas <dir>] [--pg-log <path>] [--rmq-log <path>] [--tcp-target <port=127.0.0.1:port>]... [--receipt-log <path>] [--listen-tcp <127.0.0.1:port> | --listen-unix <path> | --pipe <path> | --stdin]"
        );
        return Ok(());
    }
    let (mut caps_path, mut cas_dir, mut pg_log, mut rmq_log, mut receipt_log) =
        (None, None, None, None, None);
    let mut tcp_targets: Vec<(String, String)> = Vec::new();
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
            "--caps" => caps_path = Some(PathBuf::from(val(&mut i)?)),
            "--cas" => cas_dir = Some(PathBuf::from(val(&mut i)?)),
            "--pg-log" => pg_log = Some(PathBuf::from(val(&mut i)?)),
            "--rmq-log" => rmq_log = Some(PathBuf::from(val(&mut i)?)),
            "--receipt-log" => receipt_log = Some(PathBuf::from(val(&mut i)?)),
            "--tcp-target" => {
                let raw = val(&mut i)?;
                let (port, addr) = raw.split_once('=').ok_or_else(|| {
                    format!("--tcp-target '{raw}' must be <port>=<127.0.0.1:port>")
                })?;
                tcp_targets.push((port.to_string(), addr.to_string()));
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
    let manifest =
        CapabilityManifest::from_file(&caps_path.ok_or("missing required --caps <caps.json>")?)?;
    let cas_root = cas_dir.unwrap_or_else(|| PathBuf::from(".cas"));
    validate_sidecar_input_source(&source, Some(&cas_root))?;
    let mut registry = AdapterRegistry::new();

    if let Some(p) = pg_log {
        let adp = PostgresAdapter::new(p);
        adp.validate_manifest(&manifest)?;
        registry.register(Box::new(adp), &cas_root)?;
    }
    if let Some(p) = rmq_log {
        let adp = RabbitMqAdapter::new(p);
        adp.validate_manifest(&manifest)?;
        registry.register(Box::new(adp), &cas_root)?;
    }
    for (port, addr_s) in tcp_targets {
        let adp = LoopbackTcpAdapter::new(&addr_s)?.with_ports(vec![port]);
        adp.validate_manifest(&manifest)?;
        registry.register(Box::new(adp), &cas_root)?;
    }

    let mut receipt_file = match receipt_log {
        Some(ref p) => {
            let _ = reject_symlink_or_non_regular(p, "--receipt-log")?;
            let _ = reject_path_overlapping_cas(p, "--receipt-log", &cas_root, false)?;
            if let Some(par) = p.parent().filter(|d| !d.as_os_str().is_empty()) {
                std::fs::create_dir_all(par)
                    .map_err(|e| format!("failed to create receipt log dir: {e}"))?;
            }
            let mut opts = OpenOptions::new();
            opts.create(true).append(true);
            #[cfg(unix)]
            opts.mode(0o600);
            let f = opts
                .open(p)
                .map_err(|e| format!("failed to open receipt log {}: {e}", p.display()))?;
            #[cfg(unix)]
            let _ = f.set_permissions(std::fs::Permissions::from_mode(0o600));
            Some(f)
        }
        None => None,
    };

    let _frames = run_sidecar_input_loop(&source, |frame| {
        if let SidecarFrame::Event(ev) = frame
            && (ev.decision == "ok" || ev.decision == "committed_outbox_pending")
        {
            registry
                .preflight_all(&ev.effects, &manifest)
                .map_err(|(p, r)| format!("adapter preflight denied '{p}': {r}"))?;
            for eff in &ev.effects {
                if let Some(rcpt) = registry.dispatch_single(eff)?
                    && let Some(ref mut rf) = receipt_file
                {
                    writeln!(rf, "{}", rcpt.to_json().to_canonical_string())
                        .map_err(|e| format!("receipt write failed: {e}"))?;
                    rf.sync_all()
                        .map_err(|e| format!("receipt fsync failed: {e}"))?;
                }
            }
        }
        Ok(())
    })?;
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
