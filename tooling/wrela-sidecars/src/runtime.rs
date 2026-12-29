//! Tier 2A `ServeRuntime` orchestrator built strictly ON TOP of Tier 1 `ServeCoreRuntime`.
//!
//! Zero duplicated Tier 1 logic: ALL `.cas/` verification, sandboxed RV64 execution, capability
//! allowlist checks, `OutboxWal` + `DurableStateFile` persistence, `0600` `SECRET_STATE_BASE`
//! isolation, and framed loopback TCP serving execute inside `wrela_serve_core::ServeCoreRuntime`.
//! Telemetry, `CAPTURE_ONLY` shadows, and external adapters consume `SidecarFrame`s / dispatch
//! hooks strictly outside Tier 1.

use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

use wrela_admit::cas::{CasStore, ExecutionPlanId, TargetId, reject_path_overlapping_cas};
use wrela_admit::json::JsonValue;
use wrela_admit::kernel_id::CoreKernelId;
use wrela_serve_core::{
    CapabilityManifest, DispatchedEffect, EffectDispatcher, EventOutcome, OutboxEntry,
    RuntimeEvidence, ServeCoreConfig, ServeCoreRuntime, ServeRunRegions, SidecarEventFrame,
    SidecarFrame, SidecarSink, WasmLaunchConfig, parse_secret_fields_csv,
};
use wrela_spec::{BehaviorId, CheckedSpec, Digest, LoweredSpec};

use crate::adapters::{AdapterReceipt, AdapterRegistry, ExternAdapter};
use crate::domain::{
    SecretScrubber, ShadowStateFile, admit_to_spec_cost_bound, admit_to_spec_cost_vec,
    admit_to_spec_digest, derive_deterministic_seed, machine_meta_from_checked, shadow_state_path,
    spec_to_admit_digest, validate_state_domain_with_scrubber,
};
use crate::shadow::{
    AsyncShadowWorker, CapturedEffect, CompletedShadowJob, OwnedShadowStepJob,
    SHADOW_QUEUE_CAPACITY, ShadowArg, ShadowCritic, ShadowDiffRecord, ShadowInstance,
    ShadowRuntime, ShadowTarget,
};
use crate::telemetry::{
    CostHeadroom, HandlerOutcomeKind, MAX_IN_MEMORY_TELEMETRY_RECORDS, PrimaryTelemetryMeta,
    ReplayCapturePolicy, TelemetryInitConfig, TelemetryPolicy, TelemetryPruneReport, TelemetrySink,
    TelemetryWriter, UNKNOWN_HANDLER_BUCKET, UNKNOWN_HANDLER_CMD_ID,
    enforce_telemetry_bounds_at_with_cas, unix_now_secs, validate_telemetry_tree,
};
use crate::topology::TopologyBinding;

/// Default runtime telemetry directory relative to repository root (strictly outside `.cas/`).
pub const DEFAULT_TELEMETRY_DIR: &str = ".wrela-runtime/telemetry";

static SERVE_RUN_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn default_telemetry_dir(repo_root: &Path) -> PathBuf {
    repo_root.join(DEFAULT_TELEMETRY_DIR)
}

#[derive(Debug, Clone)]
pub struct ServeConfig {
    pub state_file: Option<PathBuf>,
    pub init_state: Option<Vec<u64>>,
    pub out_log: Option<PathBuf>,
    pub telemetry_dir: Option<PathBuf>,
    pub allow_budget_mismatch: bool,
}

#[derive(Debug, Clone)]
pub struct ServeOptions {
    pub serve: ServeConfig,
    pub primary_source: Option<String>,
    pub primary_receipt_id: Option<Digest>,
    pub target_name: Option<String>,
    pub target_id: Option<TargetId>,
    pub memory_mode: Option<String>,
    pub execution_plan_id: Option<ExecutionPlanId>,
    pub wasm_policy: WasmLaunchConfig,
    pub workers: wrela_serve_core::WorkerCountPolicy,
    pub shadows: Vec<ShadowTarget>,
    pub telemetry_policy: TelemetryPolicy,
    pub secret_scrubber: SecretScrubber,
    pub topology: Option<TopologyBinding>,
    pub repo_root: Option<PathBuf>,
}

impl ServeOptions {
    pub fn from_config(serve: ServeConfig) -> Self {
        Self {
            serve,
            primary_source: None,
            primary_receipt_id: None,
            target_name: None,
            target_id: None,
            memory_mode: None,
            execution_plan_id: None,
            wasm_policy: WasmLaunchConfig::default(),
            workers: wrela_serve_core::WorkerCountPolicy::One,
            shadows: Vec::new(),
            telemetry_policy: TelemetryPolicy::default(),
            secret_scrubber: SecretScrubber::new(),
            topology: None,
            repo_root: None,
        }
    }
    pub fn with_repo_root(mut self, repo_root: impl Into<PathBuf>) -> Self {
        self.repo_root = Some(repo_root.into());
        self
    }
    pub fn with_primary_source(mut self, source: impl Into<String>) -> Self {
        self.primary_source = Some(source.into());
        self
    }
    pub fn with_primary_receipt_id(mut self, receipt_id: Digest) -> Self {
        self.primary_receipt_id = Some(receipt_id);
        self
    }
    pub fn with_target_name(mut self, target_name: impl Into<String>) -> Self {
        self.target_name = Some(target_name.into());
        self
    }
    pub fn with_target_id(mut self, target_id: TargetId) -> Self {
        self.target_id = Some(target_id);
        self
    }
    pub fn with_memory_mode(mut self, memory_mode: impl Into<String>) -> Self {
        self.memory_mode = Some(memory_mode.into());
        self
    }
    pub fn with_execution_plan_id(mut self, execution_plan_id: ExecutionPlanId) -> Self {
        self.execution_plan_id = Some(execution_plan_id);
        self
    }
    pub fn with_wasm_policy(mut self, wasm_policy: WasmLaunchConfig) -> Self {
        self.wasm_policy = wasm_policy;
        self
    }
    pub fn with_workers(mut self, workers: wrela_serve_core::WorkerCountPolicy) -> Self {
        self.workers = workers;
        self
    }
    pub fn with_shadow(mut self, shadow: ShadowTarget) -> Self {
        self.shadows.push(shadow);
        self
    }
    pub fn with_shadows(mut self, shadows: Vec<ShadowTarget>) -> Self {
        self.shadows.extend(shadows);
        self
    }
    pub fn with_telemetry_policy(mut self, policy: TelemetryPolicy) -> Self {
        self.telemetry_policy = policy;
        self
    }
    pub fn with_secret_scrubber(mut self, scrubber: SecretScrubber) -> Self {
        self.secret_scrubber = scrubber;
        self
    }
    pub fn with_topology(mut self, topology: TopologyBinding) -> Self {
        self.topology = Some(topology);
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ServeCliExtFlags {
    pub shadows: Vec<ShadowArg>,
    pub secret_fields: Vec<usize>,
    pub telemetry_policy: TelemetryPolicy,
    pub topology_path: Option<PathBuf>,
}

impl ServeCliExtFlags {
    pub fn parse(args: &[String]) -> Result<Self, String> {
        let mut out = Self::default();
        let mut i = 0usize;
        while i < args.len() {
            let (flag, inline_val) = match args[i].split_once('=') {
                Some((k, v)) if k.starts_with("--") => (k, Some(v)),
                _ => (args[i].as_str(), None),
            };
            let take_val = |idx: &mut usize| -> Result<String, String> {
                if let Some(v) = inline_val {
                    *idx += 1;
                    Ok(v.to_string())
                } else {
                    let v = args
                        .get(*idx + 1)
                        .ok_or_else(|| format!("flag '{flag}' requires a value"))?;
                    *idx += 2;
                    Ok(v.clone())
                }
            };
            match flag {
                "--shadow" => out.shadows.push(ShadowArg::parse(&take_val(&mut i)?)?),
                "--secret-fields" => {
                    for idx in parse_secret_fields_csv(&take_val(&mut i)?)? {
                        if !out.secret_fields.contains(&idx) {
                            out.secret_fields.push(idx);
                        }
                    }
                    out.secret_fields.sort_unstable();
                }
                "--telemetry-retention-secs" => {
                    let raw = take_val(&mut i)?;
                    out.telemetry_policy.retention_secs = raw
                        .trim()
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --telemetry-retention-secs '{raw}': {e}"))?;
                }
                "--telemetry-max-bytes" => {
                    let raw = take_val(&mut i)?;
                    out.telemetry_policy.max_size_bytes = raw
                        .trim()
                        .parse::<u64>()
                        .map_err(|e| format!("invalid --telemetry-max-bytes '{raw}': {e}"))?;
                }
                "--telemetry-replays" => {
                    out.telemetry_policy.replays = ReplayCapturePolicy::parse(&take_val(&mut i)?)?
                }
                "--telemetry-sink" => {
                    out.telemetry_policy.sink = TelemetrySink::parse(&take_val(&mut i)?)?
                }
                "--topology" => {
                    let raw = take_val(&mut i)?;
                    if raw.trim().is_empty() {
                        return Err("--topology path must not be empty".into());
                    }
                    out.topology_path = Some(PathBuf::from(raw));
                }
                other => return Err(format!("unknown serve extension flag '{other}'")),
            }
        }
        Ok(out)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServeSummary {
    pub spec_name: String,
    pub behavior_id: BehaviorId,
    pub receipt_id: Digest,
    pub kernel_id: CoreKernelId,
    pub runtime_evidence: RuntimeEvidence,
    pub total_events: u64,
    pub accepted_events: u64,
    pub rejected_events: u64,
    pub capability_denials: u64,
    pub effects_dispatched: u64,
    pub durable_seq: u64,
    pub final_state: Vec<u64>,
    pub telemetry_dir: Option<PathBuf>,
    scrubber: SecretScrubber,
}

impl ServeSummary {
    fn append_runtime_evidence_fields(&self, fields: &mut Vec<(&'static str, JsonValue)>) {
        fields.push((
            "target_id",
            JsonValue::Str(self.runtime_evidence.target_id.to_hex()),
        ));
        fields.push((
            "target_arch",
            JsonValue::from(self.runtime_evidence.target_arch.as_str()),
        ));
        fields.push((
            "isa_profile",
            JsonValue::from(self.runtime_evidence.isa_profile.as_str()),
        ));
        fields.push((
            "mem_profile",
            JsonValue::from(self.runtime_evidence.mem_profile.as_str()),
        ));
        fields.push((
            "execution_plan_id",
            JsonValue::Str(self.runtime_evidence.execution_plan_id.to_hex()),
        ));
        fields.push((
            "memory_mode",
            JsonValue::from(self.runtime_evidence.memory_mode.as_str()),
        ));
        fields.push((
            "engine_name",
            JsonValue::from(self.runtime_evidence.engine_name.as_str()),
        ));
        fields.push((
            "engine_version",
            JsonValue::from(self.runtime_evidence.engine_version.as_str()),
        ));
        fields.push((
            "runtime_id",
            self.runtime_evidence
                .runtime_id
                .map_or(JsonValue::Null, |rid| JsonValue::Str(rid.to_hex())),
        ));
        if let Some(adp_rid) = self.runtime_evidence.adapter_receipt_id {
            fields.push(("adapter_receipt_id", JsonValue::Str(adp_rid.to_hex())));
        }
        fields.push(("runtime_evidence", self.runtime_evidence.to_json()));
    }

    pub fn to_json(&self, responses: Option<&[JsonValue]>) -> JsonValue {
        if self.scrubber.is_empty() {
            let mut fields = vec![
                ("spec", JsonValue::from(self.spec_name.as_str())),
                ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
                ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
                ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
                ("verified", JsonValue::Bool(true)),
                ("total_events", JsonValue::Uint(self.total_events)),
                ("accepted_events", JsonValue::Uint(self.accepted_events)),
                ("rejected_events", JsonValue::Uint(self.rejected_events)),
                (
                    "capability_denials",
                    JsonValue::Uint(self.capability_denials),
                ),
                (
                    "effects_dispatched",
                    JsonValue::Uint(self.effects_dispatched),
                ),
                ("durable_seq", JsonValue::Uint(self.durable_seq)),
                (
                    "final_state",
                    JsonValue::Array(
                        self.final_state
                            .iter()
                            .copied()
                            .map(JsonValue::Uint)
                            .collect(),
                    ),
                ),
                (
                    "telemetry_dir",
                    self.telemetry_dir
                        .as_ref()
                        .map_or(JsonValue::Null, |p| JsonValue::Str(p.display().to_string())),
                ),
            ];
            self.append_runtime_evidence_fields(&mut fields);
            if let Some(resps) = responses {
                fields.push(("responses", JsonValue::Array(resps.to_vec())));
            }
            return JsonValue::object(fields);
        }
        self.to_json_with_responses_scrubbed(responses, &self.scrubber)
    }

    pub fn to_json_scrubbed(&self, scrubber: &SecretScrubber) -> JsonValue {
        self.to_json_with_responses_scrubbed(None, scrubber)
    }

    pub fn to_json_with_responses_scrubbed(
        &self,
        responses: Option<&[JsonValue]>,
        scrubber: &SecretScrubber,
    ) -> JsonValue {
        let effective = self.scrubber.merge(scrubber);
        let mut fields = vec![
            ("spec", JsonValue::from(self.spec_name.as_str())),
            ("behavior_id", JsonValue::Str(self.behavior_id.to_hex())),
            ("receipt_id", JsonValue::Str(self.receipt_id.to_hex())),
            ("kernel_id", JsonValue::Str(self.kernel_id.to_hex())),
            ("verified", JsonValue::Bool(true)),
            ("total_events", JsonValue::Uint(self.total_events)),
            ("accepted_events", JsonValue::Uint(self.accepted_events)),
            ("rejected_events", JsonValue::Uint(self.rejected_events)),
            (
                "capability_denials",
                JsonValue::Uint(self.capability_denials),
            ),
            (
                "effects_dispatched",
                JsonValue::Uint(self.effects_dispatched),
            ),
            ("durable_seq", JsonValue::Uint(self.durable_seq)),
            (
                "final_state",
                effective.scrub_state_slice(&self.final_state),
            ),
            (
                "telemetry_dir",
                self.telemetry_dir
                    .as_ref()
                    .map_or(JsonValue::Null, |p| JsonValue::Str(p.display().to_string())),
            ),
        ];
        self.append_runtime_evidence_fields(&mut fields);
        if let Some(resps) = responses {
            fields.push(("responses", JsonValue::Array(resps.to_vec())));
        }
        JsonValue::object(fields)
    }
}

struct SharedAdapterState {
    registry: AdapterRegistry,
    last_receipts: Vec<AdapterReceipt>,
    all_receipts: Vec<AdapterReceipt>,
}

struct SharedAdapterDispatcher {
    state: Arc<Mutex<SharedAdapterState>>,
}

impl EffectDispatcher for SharedAdapterDispatcher {
    fn is_empty(&self) -> bool {
        self.state.lock().map_or(true, |s| s.registry.is_empty())
    }
    fn has_adapter_for_port(&self, port: &str) -> bool {
        self.state
            .lock()
            .is_ok_and(|s| s.registry.has_adapter_for_port(port))
    }
    fn preflight_all(
        &self,
        effects: &[DispatchedEffect],
        manifest: &CapabilityManifest,
    ) -> Result<(), (String, String)> {
        let guard = self
            .state
            .lock()
            .map_err(|_| ("adapter".to_string(), "adapter lock poisoned".to_string()))?;
        guard.registry.preflight_all(effects, manifest)
    }
    fn dispatch_single(&mut self, effect: &DispatchedEffect) -> Result<(), String> {
        let mut guard = self
            .state
            .lock()
            .map_err(|_| "adapter lock poisoned".to_string())?;
        if let Some(receipt) = guard.registry.dispatch_single(effect)? {
            guard.all_receipts.push(receipt.clone());
            guard.last_receipts.push(receipt);
            if guard.all_receipts.len() > MAX_IN_MEMORY_TELEMETRY_RECORDS {
                let excess = guard.all_receipts.len() - MAX_IN_MEMORY_TELEMETRY_RECORDS;
                guard.all_receipts.drain(0..excess);
            }
        }
        Ok(())
    }
}

struct SidecarBridgeState {
    checked: Arc<CheckedSpec>,
    receipt_id: Digest,
    kernel_id: CoreKernelId,
    headroom: CostHeadroom,
    scrubber: SecretScrubber,
    telemetry: Option<TelemetryWriter>,
    telemetry_policy: TelemetryPolicy,
    telemetry_errors: u64,
    last_telemetry_error: Option<String>,
    shadows: ShadowRuntime,
    shadow_worker: Option<AsyncShadowWorker>,
    shadow_queue_capacity: usize,
    shadow_state_file_path: Option<PathBuf>,
    last_shadow_diffs: Vec<ShadowDiffRecord>,
    all_shadow_diffs: Vec<ShadowDiffRecord>,
    topology: Option<TopologyBinding>,
    last_durable_seq: u64,
}

impl SidecarBridgeState {
    fn record_telemetry_error(&mut self, err: String) {
        eprintln!("wrela serve telemetry warning (transaction committed): {err}");
        self.telemetry_errors = self.telemetry_errors.saturating_add(1);
        self.last_telemetry_error = Some(err);
    }

    fn drain_ready_shadows(&mut self) {
        let ready = match self.shadow_worker.as_ref() {
            Some(worker) => worker.drain_ready(),
            None => return,
        };
        for item in ready {
            if let Err(e) = self.apply_completed_shadow_job(item) {
                self.record_telemetry_error(e);
            }
        }
    }

    fn apply_completed_shadow_job(&mut self, completed: CompletedShadowJob) -> Result<(), String> {
        let CompletedShadowJob {
            job,
            mut output,
            mirrors,
        } = completed;
        self.shadows.apply_mirrors(mirrors);
        let mut union_scrubber = job.primary_scrubber.clone();
        for inst in self.shadows.instances() {
            union_scrubber = union_scrubber.merge(inst.scrubber());
        }
        let mut replay_digest_hex: Option<String> = None;
        if let Some(ref mut tel) = self.telemetry {
            let rejected_or_denied = !matches!(job.outcome_kind, HandlerOutcomeKind::Ok);
            if tel
                .policy()
                .replays
                .should_capture(output.any_diverged, rejected_or_denied)
            {
                let slice = build_content_addressed_replay_slice(
                    &job.primary_checked,
                    job.primary_receipt_id,
                    self.kernel_id,
                    job.primary_durable_seq,
                    &job.primary_post_state,
                    &job.primary_pre_state,
                    job.cmd,
                    &job.handler_name,
                    job.handler_arity,
                    job.args,
                    job.explicit_entropy_seed,
                    &job.primary_decision,
                    job.primary_status,
                    job.primary_reply,
                    &job.primary_effects,
                    &output.scrubbed_outcomes,
                    output.any_diverged,
                    &union_scrubber,
                );
                let dig = tel.write_replay_slice(&slice)?;
                replay_digest_hex = Some(dig.to_hex());
            }
        }
        if let Some(ref dig_hex) = replay_digest_hex {
            for diff in &mut output.diffs {
                diff.replay_digest = Some(dig_hex.clone());
            }
        }
        self.last_shadow_diffs = output.diffs.clone();
        self.all_shadow_diffs.extend(output.diffs.iter().cloned());
        if self.all_shadow_diffs.len() > MAX_IN_MEMORY_TELEMETRY_RECORDS {
            let excess = self.all_shadow_diffs.len() - MAX_IN_MEMORY_TELEMETRY_RECORDS;
            self.all_shadow_diffs.drain(0..excess);
        }
        if let Some(ref mut tel) = self.telemetry {
            let diff_jsons: Vec<JsonValue> = output
                .diffs
                .iter()
                .map(|d| d.to_json(&union_scrubber))
                .collect();
            tel.record_shadow_diffs(&diff_jsons);
            let _ = tel.maybe_flush_batch()?;
        }
        Ok(())
    }

    fn persist_shadow_states_if_configured(&self) -> Result<(), String> {
        if self.shadows.is_empty() {
            return Ok(());
        }
        let Some(ref sp) = self.shadow_state_file_path else {
            return Ok(());
        };
        let mut sf = ShadowStateFile::default();
        for (sid, pst) in self.shadows.persisted_states(self.last_durable_seq) {
            sf.shadows.insert(sid, pst);
        }
        sf.save_atomic(sp)
    }

    fn flush_shadows(&mut self) -> Result<(), String> {
        let Some(ref worker) = self.shadow_worker else {
            return Ok(());
        };
        let (completed, mirrors) = worker.flush();
        self.shadows.apply_mirrors(mirrors);
        let mut first_err: Option<String> = None;
        for item in completed {
            if let Err(e) = self.apply_completed_shadow_job(item)
                && first_err.is_none()
            {
                first_err = Some(e);
            }
        }
        self.persist_shadow_states_if_configured()?;
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(())
    }

    fn on_event_frame(&mut self, ev: &SidecarEventFrame) {
        self.last_durable_seq = ev.durable_seq;
        self.last_shadow_diffs.clear();
        if let Err(err) = self.on_event_frame_inner(ev) {
            self.record_telemetry_error(err);
        }
    }

    fn on_event_frame_inner(&mut self, ev: &SidecarEventFrame) -> Result<(), String> {
        let run_id_owned = self
            .telemetry
            .as_ref()
            .map_or_else(|| "no_telemetry".to_string(), |t| t.run_id().to_string());
        let outcome_kind = match ev.decision.as_str() {
            "reject" => HandlerOutcomeKind::Reject,
            "capability_denied" => HandlerOutcomeKind::CapabilityDenied,
            _ => HandlerOutcomeKind::Ok,
        };
        let metric_cmd_id = if ev.handler_name == UNKNOWN_HANDLER_BUCKET {
            UNKNOWN_HANDLER_CMD_ID
        } else {
            ev.cmd
        };
        let captured_effects: Vec<CapturedEffect> = ev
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
        let has_shadows = self.shadow_worker.is_some();
        if has_shadows {
            self.drain_ready_shadows();
            let job = OwnedShadowStepJob {
                run_id: run_id_owned.clone(),
                event_seq: ev.event_seq,
                handler_name: ev.handler_name.clone(),
                handler_by_name: ev.handler_by_name.clone(),
                handler_arity: ev.handler_arity,
                cmd: ev.cmd,
                args: ev.public_args,
                explicit_entropy_seed: ev.explicit_entropy_seed,
                primary_checked: Arc::clone(&self.checked),
                primary_receipt_id: self.receipt_id,
                primary_decision: ev.decision.clone(),
                primary_status: ev.status,
                primary_reply: ev.reply,
                primary_durable_seq: ev.durable_seq,
                primary_pre_state: ev.public_pre_state.clone(),
                primary_post_state: ev.public_post_state.clone(),
                primary_effects: captured_effects.clone(),
                primary_latency_us: ev.primary_exec_us,
                primary_headroom: self.headroom,
                primary_scrubber: self.scrubber.clone(),
                outcome_kind,
            };
            if let Some(ref worker) = self.shadow_worker {
                let _ = worker.try_enqueue(job);
            }
        }

        let Some(ref mut tel) = self.telemetry else {
            return Ok(());
        };
        tel.record_handler_event(
            metric_cmd_id,
            &ev.handler_name,
            outcome_kind,
            ev.total_latency_us,
            ev.fsync_us,
            ev.effects.len() as u64,
        );

        let mut captured_replay_hex: Option<String> = None;
        if !has_shadows {
            let rejected_or_denied = !matches!(outcome_kind, HandlerOutcomeKind::Ok);
            if tel
                .policy()
                .replays
                .should_capture(false, rejected_or_denied)
            {
                let slice = build_content_addressed_replay_slice(
                    &self.checked,
                    self.receipt_id,
                    self.kernel_id,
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
                    &captured_effects,
                    &[],
                    false,
                    &self.scrubber,
                );
                let dig = tel.write_replay_slice(&slice)?;
                captured_replay_hex = Some(dig.to_hex());
            }
        }
        let rec = build_per_event_record(
            &run_id_owned,
            ev.event_seq,
            &self.checked,
            ev.cmd,
            &ev.handler_name,
            &ev.decision,
            ev.status,
            ev.reply,
            ev.durable_seq,
            &captured_effects,
            &ev.public_post_state,
            ev.total_latency_us,
            ev.fsync_us,
            &self.headroom,
            captured_replay_hex.as_deref(),
            &self.scrubber,
        );
        tel.record_run_event(&rec);
        let _ = tel.maybe_flush_batch()?;
        Ok(())
    }

    fn refresh_run_manifest(&self) -> Result<(), String> {
        if let Some(ref tel) = self.telemetry {
            let shadows_meta = self.shadows.manifests_json();
            let _ = tel.write_run_manifest(&shadows_meta, self.topology.as_ref())?;
        }
        Ok(())
    }
}

struct InProcessSidecarSink {
    bridge: Arc<Mutex<SidecarBridgeState>>,
    emitted: u64,
    dropped: u64,
}

impl SidecarSink for InProcessSidecarSink {
    fn try_emit(&mut self, frame: &SidecarFrame) -> bool {
        if let SidecarFrame::Event(ev) = frame {
            if let Ok(mut guard) = self.bridge.lock() {
                guard.on_event_frame(ev);
                self.emitted += 1;
                return true;
            }
            self.dropped += 1;
            return false;
        }
        self.emitted += 1;
        true
    }
    fn emitted_count(&self) -> u64 {
        self.emitted
    }
    fn dropped_count(&self) -> u64 {
        self.dropped
    }
}

/// Full Tier 2A runtime orchestrator wrapping Tier 1 `ServeCoreRuntime` with bounded telemetry,
/// `CAPTURE_ONLY` shadows, external adapters, and `deploy topology` validation.
pub struct ServeRuntime {
    core: ServeCoreRuntime,
    checked: Arc<CheckedSpec>,
    repo_root: Option<PathBuf>,
    telemetry_dir: Option<PathBuf>,
    adapter_state: Arc<Mutex<SharedAdapterState>>,
    bridge: Arc<Mutex<SidecarBridgeState>>,
    cached_scrubber: SecretScrubber,
    cached_telemetry_policy: TelemetryPolicy,
    cached_topology: Option<TopologyBinding>,
    cached_shadows: ShadowRuntime,
    cached_last_shadow_diffs: Vec<ShadowDiffRecord>,
    cached_all_shadow_diffs: Vec<ShadowDiffRecord>,
    cached_last_adapter_receipts: Vec<AdapterReceipt>,
    cached_all_adapter_receipts: Vec<AdapterReceipt>,
    cached_last_telemetry_error: Option<String>,
    cached_replay_digests: Vec<Digest>,
    cached_run_id: Option<String>,
}

impl ServeRuntime {
    pub fn load(
        checked: CheckedSpec,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        config: ServeConfig,
    ) -> Result<Self, String> {
        Self::load_with_options(
            checked,
            manifest,
            cas,
            kernel_id,
            ServeOptions::from_config(config),
        )
    }

    pub fn load_with_options(
        checked: CheckedSpec,
        manifest: CapabilityManifest,
        cas: &CasStore,
        kernel_id: CoreKernelId,
        options: ServeOptions,
    ) -> Result<Self, String> {
        let config = options.serve;
        if matches!(checked.lowered, LoweredSpec::Pure(_)) {
            return Err(format!(
                "`wrela serve` requires a stateful `machine` or `compose` specification; '{}' is a pure `spec`",
                checked.name()
            ));
        }
        if let Some(ref topo) = options.topology {
            topo.validate()?;
            if let Some(ref dt) = checked.spec_meta.deploy_topology {
                topo.validate_against_deploy_topology(dt)?;
            }
            if topo.requires_durable_wal(checked.name()) && config.state_file.is_none() {
                return Err(format!(
                    "topology placement requires durable_wal=true for '{}', but --state-file was not configured",
                    checked.name()
                ));
            }
        }
        let cas_root = cas.root();
        options
            .telemetry_policy
            .validate_with_telemetry_dir(Some(cas_root), config.telemetry_dir.as_deref())?;
        options
            .telemetry_policy
            .validate_collector_capability(manifest.allow_tcp_send)?;
        if let Some(ref tdir) = config.telemetry_dir {
            if tdir.as_os_str().is_empty() {
                return Err("invalid empty --telemetry-dir path".into());
            }
            validate_telemetry_tree(tdir, Some(cas_root))?;
            let _ = reject_path_overlapping_cas(tdir, "--telemetry-dir", cas_root, true)?;
        }
        let shadow_state_file_path = match config.state_file.as_ref() {
            Some(sf) => {
                let p = shadow_state_path(sf);
                let _ =
                    wrela_serve_core::reject_symlink_or_non_regular(&p, "shadow state sidecar")?;
                let _ = reject_path_overlapping_cas(&p, "shadow state sidecar", cas_root, false)?;
                Some(p)
            }
            None => None,
        };

        let mut scrubber = options.secret_scrubber;
        scrubber.add_from_checked_spec(&checked, None);
        let meta = machine_meta_from_checked(&checked, &scrubber);

        let core_cfg = ServeCoreConfig {
            state_file: config.state_file.clone(),
            init_state: config.init_state,
            out_log: config.out_log.clone(),
            secret_base_fallback: config.telemetry_dir.clone(),
            allow_budget_mismatch: config.allow_budget_mismatch,
            receipt_id: options.primary_receipt_id.map(spec_to_admit_digest),
            target_name: options.target_name.clone(),
            target_id: options.target_id,
            memory_mode: options.memory_mode.clone(),
            execution_plan_id: options.execution_plan_id,
            repo_root: options.repo_root.clone(),
            host_capabilities: None,
            wasm_policy: options.wasm_policy.clone(),
            workers: options.workers,
        };
        let mut core = ServeCoreRuntime::load_with_validator(
            meta,
            manifest.clone(),
            cas,
            kernel_id,
            core_cfg,
            |st| validate_state_domain_with_scrubber(&checked.lowered, st, &scrubber),
        )?;

        let restarted = core.restarted_from_state_file();
        let saved_shadows = match (restarted, shadow_state_file_path.as_ref()) {
            (true, Some(sp)) => ShadowStateFile::load_or_empty(sp)?,
            _ => ShadowStateFile::default(),
        };
        let mut shadows = ShadowRuntime::new();
        for target in options.shadows {
            let had_init = target.init_state.is_some();
            let idx = shadows.len();
            let mut inst = ShadowInstance::load_with_repo_root(
                idx,
                target,
                cas,
                kernel_id,
                options.repo_root.as_deref(),
            )?;
            if restarted && !had_init {
                if let Some(saved) = saved_shadows.shadows.get(inst.id())
                    && saved.behavior_id == inst.behavior_id()
                {
                    let _ = inst.restore_durable_state(&saved.durable_words);
                } else {
                    inst.try_sync_state_from_primary(core.state());
                }
            }
            shadows.push_loaded_instance(inst)?;
        }

        let headroom = CostHeadroom::compute(
            admit_to_spec_cost_vec(core.representative_cost()),
            admit_to_spec_cost_bound(core.cost_bound()),
            checked.representative_n(),
            checked.budget_expr(),
        );
        let receipt_id = admit_to_spec_digest(core.receipt_id());
        let bin_digest = admit_to_spec_digest(core.bin_digest());

        let telemetry = if let Some(ref tdir) = config.telemetry_dir {
            let now_secs = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_secs())
                .unwrap_or(0);
            let run_id = format!(
                "run_{now_secs}_{}_{}",
                std::process::id(),
                SERVE_RUN_SEQ.fetch_add(1, Ordering::Relaxed)
            );
            let shadows_meta = shadows.manifests_json();
            Some(TelemetryWriter::initialize(TelemetryInitConfig {
                dir: tdir.clone(),
                cas_root: Some(cas_root),
                allow_collector_tcp: manifest.allow_tcp_send,
                run_id,
                started_unix_secs: now_secs,
                policy: options.telemetry_policy.clone(),
                scrubber: scrubber.clone(),
                primary: PrimaryTelemetryMeta {
                    spec_name: checked.name().to_string(),
                    kernel_id,
                    behavior_id: checked.behavior_id,
                    deploy_id: checked.deploy_id,
                    receipt_id,
                    bin_digest,
                    headroom,
                },
                shadows_meta: &shadows_meta,
                topology: options.topology.as_ref(),
            })?)
        } else {
            None
        };
        let cached_run_id = telemetry.as_ref().map(|t| t.run_id().to_string());
        let shadow_worker = (!shadows.is_empty())
            .then(|| AsyncShadowWorker::spawn(shadows.instances().to_vec(), SHADOW_QUEUE_CAPACITY));

        let mut adapters = AdapterRegistry::new();
        adapters.set_scrubber(scrubber.clone());
        let adapter_state = Arc::new(Mutex::new(SharedAdapterState {
            registry: adapters,
            last_receipts: Vec::new(),
            all_receipts: Vec::new(),
        }));
        core.set_effect_dispatcher(Box::new(SharedAdapterDispatcher {
            state: Arc::clone(&adapter_state),
        }));

        let checked_arc = Arc::new(checked);
        let mut cached_shadows = ShadowRuntime::new();
        for inst in shadows.instances().iter().cloned() {
            let _ = cached_shadows.push_loaded_instance(inst);
        }

        let bridge = Arc::new(Mutex::new(SidecarBridgeState {
            checked: Arc::clone(&checked_arc),
            receipt_id,
            kernel_id,
            headroom,
            scrubber: scrubber.clone(),
            telemetry,
            telemetry_policy: options.telemetry_policy.clone(),
            telemetry_errors: 0,
            last_telemetry_error: None,
            shadows,
            shadow_worker,
            shadow_queue_capacity: SHADOW_QUEUE_CAPACITY,
            shadow_state_file_path,
            last_shadow_diffs: Vec::new(),
            all_shadow_diffs: Vec::new(),
            topology: options.topology.clone(),
            last_durable_seq: core.durable_seq(),
        }));
        core.add_sidecar_sink(Box::new(InProcessSidecarSink {
            bridge: Arc::clone(&bridge),
            emitted: 0,
            dropped: 0,
        }));

        Ok(Self {
            core,
            checked: checked_arc,
            repo_root: options.repo_root,
            telemetry_dir: config.telemetry_dir,
            adapter_state,
            bridge,
            cached_scrubber: scrubber,
            cached_telemetry_policy: options.telemetry_policy,
            cached_topology: options.topology,
            cached_shadows,
            cached_last_shadow_diffs: Vec::new(),
            cached_all_shadow_diffs: Vec::new(),
            cached_last_adapter_receipts: Vec::new(),
            cached_all_adapter_receipts: Vec::new(),
            cached_last_telemetry_error: None,
            cached_replay_digests: Vec::new(),
            cached_run_id,
        })
    }

    fn sync_caches(&mut self) {
        if let Ok(b) = self.bridge.lock() {
            let mut copy = ShadowRuntime::new();
            for inst in b.shadows.instances().iter().cloned() {
                let _ = copy.push_loaded_instance(inst);
            }
            self.cached_shadows = copy;
            self.cached_last_shadow_diffs = b.last_shadow_diffs.clone();
            self.cached_all_shadow_diffs = b.all_shadow_diffs.clone();
            self.cached_last_telemetry_error = b.last_telemetry_error.clone();
            self.cached_replay_digests = b
                .telemetry
                .as_ref()
                .map_or_else(Vec::new, |t| t.replay_digests().to_vec());
        }
        if let Ok(a) = self.adapter_state.lock() {
            self.cached_last_adapter_receipts = a.last_receipts.clone();
            self.cached_all_adapter_receipts = a.all_receipts.clone();
        }
    }

    pub fn add_sidecar_sink(&mut self, sink: Box<dyn SidecarSink>) {
        self.core.add_sidecar_sink(sink);
    }
    pub fn emit_run_start(&mut self) {
        self.core.emit_run_start();
    }
    pub fn emit_run_end(&mut self) {
        self.core.emit_run_end();
    }
    pub fn core(&self) -> &ServeCoreRuntime {
        &self.core
    }
    pub fn state(&self) -> &[u64] {
        self.core.state()
    }
    pub fn durable_seq(&self) -> u64 {
        self.core.durable_seq()
    }
    pub fn telemetry_dir(&self) -> Option<&Path> {
        self.telemetry_dir.as_deref()
    }
    pub fn run_id(&self) -> Option<&str> {
        self.cached_run_id.as_deref()
    }
    pub fn telemetry_policy(&self) -> &TelemetryPolicy {
        &self.cached_telemetry_policy
    }
    pub fn secret_scrubber(&self) -> &SecretScrubber {
        &self.cached_scrubber
    }
    pub fn regions(&self) -> &ServeRunRegions {
        self.core.regions()
    }
    pub fn secret_state_file(&self) -> Option<&Path> {
        self.core.secret_state_file()
    }
    pub fn shadow_runtime(&self) -> &ShadowRuntime {
        &self.cached_shadows
    }
    pub fn shadow_dropped_events(&self) -> u64 {
        self.bridge
            .lock()
            .ok()
            .and_then(|b| {
                b.shadow_worker
                    .as_ref()
                    .map(AsyncShadowWorker::dropped_events)
            })
            .unwrap_or(0)
    }
    pub fn telemetry_errors(&self) -> u64 {
        self.bridge.lock().map_or(0, |b| b.telemetry_errors)
    }
    pub fn last_telemetry_error(&self) -> Option<&str> {
        self.cached_last_telemetry_error.as_deref()
    }
    pub fn pending_outbox_entries(&self) -> &[OutboxEntry] {
        self.core.pending_outbox_entries()
    }
    pub fn outbox_wal_path(&self) -> Option<&Path> {
        self.core.outbox_wal_path()
    }
    pub fn last_shadow_diffs(&self) -> &[ShadowDiffRecord] {
        &self.cached_last_shadow_diffs
    }
    pub fn all_shadow_diffs(&self) -> &[ShadowDiffRecord] {
        &self.cached_all_shadow_diffs
    }
    pub fn last_adapter_receipts(&self) -> &[AdapterReceipt] {
        &self.cached_last_adapter_receipts
    }
    pub fn all_adapter_receipts(&self) -> &[AdapterReceipt] {
        &self.cached_all_adapter_receipts
    }
    pub fn topology(&self) -> Option<&TopologyBinding> {
        self.cached_topology.as_ref()
    }
    pub fn last_replay_digest(&self) -> Option<Digest> {
        self.cached_replay_digests.last().copied()
    }
    pub fn replay_digests(&self) -> &[Digest] {
        &self.cached_replay_digests
    }
    pub fn telemetry_zstd_flush_count(&self) -> u64 {
        self.bridge
            .lock()
            .ok()
            .and_then(|b| b.telemetry.as_ref().map(TelemetryWriter::zstd_flush_count))
            .unwrap_or(0)
    }
    pub fn telemetry_handler_count(&self) -> usize {
        self.bridge
            .lock()
            .ok()
            .and_then(|b| b.telemetry.as_ref().map(TelemetryWriter::handler_count))
            .unwrap_or(0)
    }

    pub fn set_telemetry_flush_batch_size(&mut self, batch_size: usize) {
        if let Ok(mut b) = self.bridge.lock()
            && let Some(ref mut tel) = b.telemetry
        {
            tel.set_flush_batch_size(batch_size);
        }
    }

    pub fn set_shadow_queue_capacity(&mut self, capacity: usize) -> Result<(), String> {
        self.flush_shadows()?;
        if let Ok(mut b) = self.bridge.lock() {
            b.shadow_queue_capacity = capacity.max(1);
            if !b.shadows.is_empty() {
                b.shadow_worker = Some(AsyncShadowWorker::spawn(
                    b.shadows.instances().to_vec(),
                    b.shadow_queue_capacity,
                ));
            }
        }
        Ok(())
    }

    pub fn drain_outbox(&mut self) -> Result<usize, String> {
        let res = self.core.drain_outbox();
        self.sync_caches();
        res
    }

    pub fn attach_shadow(&mut self, target: ShadowTarget, cas: &CasStore) -> Result<(), String> {
        self.flush_shadows()?;
        let res = {
            let mut b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
            let idx = b.shadows.len();
            let inst = ShadowInstance::load_with_repo_root(
                idx,
                target,
                cas,
                self.core.kernel_id(),
                self.repo_root.as_deref(),
            )?;
            let inst_clone = inst.clone();
            b.shadows.push_loaded_instance(inst)?;
            if let Some(ref worker) = b.shadow_worker {
                worker.attach_instance(inst_clone);
            } else {
                b.shadow_worker = Some(AsyncShadowWorker::spawn(
                    b.shadows.instances().to_vec(),
                    b.shadow_queue_capacity,
                ));
            }
            b.refresh_run_manifest()
        };
        self.sync_caches();
        res
    }

    pub fn set_critic(&mut self, critic: Box<dyn ShadowCritic>) {
        if let Ok(mut b) = self.bridge.lock() {
            if let Some(ref worker) = b.shadow_worker {
                worker.set_critic(critic);
            } else {
                b.shadows.set_critic(critic);
            }
        }
    }

    pub fn set_telemetry_policy(&mut self, policy: TelemetryPolicy) -> Result<(), String> {
        policy.validate_with_telemetry_dir(
            Some(self.core.cas_root()),
            self.telemetry_dir.as_deref(),
        )?;
        policy.validate_collector_capability(self.core.manifest().allow_tcp_send)?;
        let _ = self.flush_shadows();
        let has_dirty = self.bridge.lock().ok().is_some_and(|b| {
            b.telemetry
                .as_ref()
                .is_some_and(TelemetryWriter::has_dirty_events)
        });
        if has_dirty {
            let _ = self.flush_telemetry();
        }
        self.cached_telemetry_policy = policy.clone();
        let res = {
            let mut b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
            b.telemetry_policy = policy.clone();
            if let Some(ref mut tel) = b.telemetry {
                tel.set_policy(policy);
            }
            b.refresh_run_manifest()
        };
        self.sync_caches();
        res
    }

    pub fn set_secret_scrubber(&mut self, scrubber: SecretScrubber) -> Result<(), String> {
        self.core
            .set_secret_mask(scrubber.as_mask().clone(), self.telemetry_dir.as_deref())?;
        self.cached_scrubber = scrubber.clone();
        if let Ok(mut a) = self.adapter_state.lock() {
            a.registry.set_scrubber(scrubber.clone());
        }
        let res = {
            let mut b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
            b.scrubber = scrubber.clone();
            if let Some(ref mut tel) = b.telemetry {
                tel.set_scrubber(scrubber);
            }
            b.refresh_run_manifest()
        };
        self.sync_caches();
        res
    }

    pub fn set_topology(&mut self, topology: TopologyBinding) -> Result<(), String> {
        topology.validate()?;
        if let Some(ref dt) = self.checked.spec_meta.deploy_topology {
            topology.validate_against_deploy_topology(dt)?;
        }
        if topology.requires_durable_wal(self.checked.name())
            && self.core.outbox_wal_path().is_none()
        {
            return Err(format!(
                "topology placement requires durable_wal=true for '{}', but --state-file was not configured",
                self.checked.name()
            ));
        }
        self.cached_topology = Some(topology.clone());
        let mut b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
        b.topology = Some(topology);
        b.refresh_run_manifest()
    }

    pub fn register_adapter(&mut self, adapter: Box<dyn ExternAdapter>) -> Result<(), String> {
        adapter.validate_manifest(self.core.manifest())?;
        {
            let mut a = self
                .adapter_state
                .lock()
                .map_err(|_| "adapter lock poisoned")?;
            a.registry.register(adapter, self.core.cas_root())?;
        }
        let _ = self.drain_outbox()?;
        self.sync_caches();
        Ok(())
    }

    pub fn flush_shadows(&mut self) -> Result<(), String> {
        let res = self
            .bridge
            .lock()
            .map_err(|_| "bridge lock poisoned".to_string())?
            .flush_shadows();
        self.sync_caches();
        res
    }

    pub fn flush_telemetry(&mut self) -> Result<Option<TelemetryPruneReport>, String> {
        self.flush_shadows()?;
        let res = {
            let mut b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
            match b.telemetry {
                Some(ref mut tel) => Ok(Some(tel.flush()?)),
                None => Ok(None),
            }
        };
        self.sync_caches();
        res
    }

    pub fn flush_telemetry_at(
        &mut self,
        now: SystemTime,
    ) -> Result<Option<TelemetryPruneReport>, String> {
        self.flush_shadows()?;
        let res = {
            let mut b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
            match b.telemetry {
                Some(ref mut tel) => Ok(Some(tel.flush_at(now)?)),
                None => Ok(None),
            }
        };
        self.sync_caches();
        res
    }

    pub fn enforce_telemetry_bounds_now(&self) -> Result<Option<TelemetryPruneReport>, String> {
        let b = self.bridge.lock().map_err(|_| "bridge lock poisoned")?;
        let Some(ref tel) = b.telemetry else {
            return Ok(None);
        };
        Ok(Some(enforce_telemetry_bounds_at_with_cas(
            tel.dir(),
            &b.telemetry_policy,
            SystemTime::now(),
            Some(tel.run_id()),
            Some(self.core.cas_root()),
        )?))
    }

    pub fn summary(&self) -> ServeSummary {
        let cs = self.core.summary();
        ServeSummary {
            spec_name: cs.spec_name,
            behavior_id: self.checked.behavior_id,
            receipt_id: admit_to_spec_digest(cs.receipt_id),
            kernel_id: cs.kernel_id,
            runtime_evidence: cs.evidence,
            total_events: cs.total_events,
            accepted_events: cs.accepted_events,
            rejected_events: cs.rejected_events,
            capability_denials: cs.capability_denials,
            effects_dispatched: cs.effects_dispatched,
            durable_seq: cs.durable_seq,
            final_state: cs.final_state,
            telemetry_dir: self.telemetry_dir.clone(),
            scrubber: self.cached_scrubber.clone(),
        }
    }

    pub fn process_event(&mut self, event_json: &JsonValue) -> Result<EventOutcome, String> {
        if let Ok(mut a) = self.adapter_state.lock() {
            a.last_receipts.clear();
        }
        let res = self.core.process_event(event_json);
        self.sync_caches();
        res
    }

    pub fn process_command(&mut self, cmd: u64, args: [u64; 3]) -> Result<EventOutcome, String> {
        if let Ok(mut a) = self.adapter_state.lock() {
            a.last_receipts.clear();
        }
        let res = self.core.process_command(cmd, args);
        self.sync_caches();
        res
    }

    pub fn run_events_file(
        &mut self,
        events_path: &Path,
        max_events: Option<u64>,
    ) -> Result<Vec<JsonValue>, String> {
        let res = self.core.run_events_file(events_path, max_events)?;
        if let Err(err) = self.flush_shadows()
            && let Ok(mut b) = self.bridge.lock()
        {
            b.record_telemetry_error(err);
        }
        self.sync_caches();
        Ok(res)
    }

    pub fn run_tcp_server<F: FnOnce(SocketAddr) -> Result<(), String>>(
        &mut self,
        bind_addr: SocketAddr,
        max_events: Option<u64>,
        on_listening: F,
    ) -> Result<(), String> {
        self.core
            .run_tcp_server(bind_addr, max_events, on_listening)?;
        if let Err(err) = self.flush_shadows()
            && let Ok(mut b) = self.bridge.lock()
        {
            b.record_telemetry_error(err);
        }
        self.sync_caches();
        Ok(())
    }
}

impl Drop for ServeRuntime {
    fn drop(&mut self) {
        if let Ok(mut b) = self.bridge.lock() {
            let _ = b.flush_shadows();
            if b.telemetry
                .as_ref()
                .is_some_and(TelemetryWriter::has_dirty_events)
                && let Some(ref mut tel) = b.telemetry
            {
                let _ = tel.flush();
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub fn build_content_addressed_replay_slice(
    checked: &CheckedSpec,
    receipt_id: Digest,
    kernel_id: CoreKernelId,
    durable_seq: u64,
    post_state: &[u64],
    pre_state: &[u64],
    cmd: u64,
    handler_name: &str,
    handler_arity: usize,
    args: [u64; 3],
    explicit_entropy_seed: Option<u64>,
    primary_decision: &str,
    primary_status: u64,
    primary_reply: u64,
    primary_effects: &[CapturedEffect],
    shadow_outcomes: &[JsonValue],
    any_diverged: bool,
    scrubber: &SecretScrubber,
) -> JsonValue {
    let mut scrubbed_seed_args = args;
    for (idx, slot) in scrubbed_seed_args.iter_mut().enumerate() {
        if scrubber.is_secret_handler_arg_for(cmd, handler_name, idx) {
            *slot = 0;
        }
    }
    let entropy_seed = explicit_entropy_seed
        .unwrap_or_else(|| derive_deterministic_seed(checked.behavior_id, cmd, scrubbed_seed_args));
    let redacted_word_indices: Vec<JsonValue> = (0..pre_state.len())
        .filter(|&idx| scrubber.is_secret_word(idx))
        .map(JsonValue::from)
        .collect();
    let redacted_arg_indices: Vec<JsonValue> = scrubber
        .redacted_arg_indices_for_handler(cmd, handler_name, handler_arity)
        .into_iter()
        .map(JsonValue::from)
        .collect();
    let scrubbed_args =
        scrubber.scrub_event_args_for_handler(cmd, handler_name, &args, handler_arity);
    let primary_outcome = JsonValue::object(vec![
        ("decision", JsonValue::from(primary_decision)),
        ("status", JsonValue::Uint(primary_status)),
        (
            "reply",
            scrubber.scrub_reply(cmd, handler_name, primary_reply),
        ),
        ("durable_seq", JsonValue::Uint(durable_seq)),
        (
            "effects",
            JsonValue::Array(
                primary_effects
                    .iter()
                    .map(|e| e.to_json_scrubbed(scrubber))
                    .collect(),
            ),
        ),
        ("post_state", scrubber.scrub_state_slice(post_state)),
    ]);
    JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("spec_name", JsonValue::from(checked.name())),
        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
        ("receipt_id", JsonValue::Str(receipt_id.to_hex())),
        ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
        ("kernel_id", JsonValue::Str(kernel_id.to_hex())),
        ("entropy_seed", JsonValue::Uint(entropy_seed)),
        ("steps", JsonValue::Uint(1)),
        ("pre_state", scrubber.scrub_state_slice(pre_state)),
        (
            "events",
            JsonValue::Array(vec![JsonValue::object(vec![
                ("cmd", JsonValue::Uint(cmd)),
                ("handler", JsonValue::from(handler_name)),
                ("args", scrubbed_args),
                ("recorded", primary_outcome.clone()),
            ])]),
        ),
        ("primary_outcome", primary_outcome),
        (
            "shadow_outcomes",
            JsonValue::Array(shadow_outcomes.to_vec()),
        ),
        ("diverged", JsonValue::Bool(any_diverged)),
        (
            "redacted_word_indices",
            JsonValue::Array(redacted_word_indices),
        ),
        (
            "redacted_arg_indices",
            JsonValue::Array(redacted_arg_indices),
        ),
    ])
}

#[allow(clippy::too_many_arguments)]
pub fn build_per_event_record(
    run_id: &str,
    event_seq: u64,
    checked: &CheckedSpec,
    cmd: u64,
    handler_name: &str,
    decision: &str,
    status: u64,
    reply: u64,
    durable_seq: u64,
    effects: &[CapturedEffect],
    post_state: &[u64],
    latency_us: u64,
    fsync_us: u64,
    headroom: &CostHeadroom,
    replay_digest: Option<&str>,
    scrubber: &SecretScrubber,
) -> JsonValue {
    JsonValue::object(vec![
        ("schema_version", JsonValue::Uint(1)),
        ("run_id", JsonValue::from(run_id)),
        ("event_seq", JsonValue::Uint(event_seq)),
        ("timestamp_unix_secs", JsonValue::Uint(unix_now_secs())),
        ("spec", JsonValue::from(checked.name())),
        ("behavior_id", JsonValue::Str(checked.behavior_id.to_hex())),
        ("deploy_id", JsonValue::Str(checked.deploy_id.to_hex())),
        ("cmd", JsonValue::Uint(cmd)),
        ("handler", JsonValue::from(handler_name)),
        ("decision", JsonValue::from(decision)),
        ("status", JsonValue::Uint(status)),
        ("reply", scrubber.scrub_reply(cmd, handler_name, reply)),
        ("durable_seq", JsonValue::Uint(durable_seq)),
        (
            "effects",
            JsonValue::Array(
                effects
                    .iter()
                    .map(|e| e.to_json_scrubbed(scrubber))
                    .collect(),
            ),
        ),
        ("post_state", scrubber.scrub_state_slice(post_state)),
        ("latency_us", JsonValue::Uint(latency_us)),
        ("fsync_us", JsonValue::Uint(fsync_us)),
        ("cost_headroom", headroom.to_json()),
        (
            "replay_digest",
            replay_digest.map_or(JsonValue::Null, JsonValue::from),
        ),
    ])
}
