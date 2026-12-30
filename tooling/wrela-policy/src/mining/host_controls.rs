//! Real Linux host OS enforcement controls strictly outside candidate child processes (`AU-M1`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`, zero third-party crates):
//! - Primary backend (`CgroupV2Systemd`): allocates a runtime systemd user slice
//!   (`systemctl --user set-property --runtime`) enforcing the aggregate envelope
//!   (`CPUQuota`, `CPUQuotaPeriodSec`, `MemoryMax`, `MemorySwapMax=0`, `TasksMax`),
//!   and launches each supervised job inside a delegated child `.scope` via
//!   `systemd-run --user --scope` + `prlimit`, configuring `memory.oom.group=1` and
//!   optional `cpu.max.burst`.
//! - Direct kernel controls on delegated scopes: atomic `cgroup.freeze` (`1`/`0`) for
//!   pause/resume and `cgroup.kill` (`1`) for fork-bomb-proof process-tree termination.
//! - Direct kernel counter reads: `cpu.stat`, `cpu.max`, `memory.current`, `memory.peak`,
//!   `memory.events`, `pids.current`, `pids.peak`, `cgroup.events`, `cgroup.procs`.
//! - Cross-check & ceiling-only fallback (`ProcessGroupMetered`): walks `/proc/<pid>/stat`,
//!   `/proc/<pid>/task/*/stat`, `/proc/<pid>/status` (`VmRSS`), and `/proc/<pid>/io` across
//!   the ENTIRE descendant process tree (including nested child/meta-search/admission workers)
//!   and delivers real `SIGSTOP`/`SIGCONT`/`SIGTERM`/`SIGKILL` via `/usr/bin/kill` (or `kill`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use wrela_admit::json::JsonValue;

use crate::mining::MiningError;
use crate::mining::policy::{AllocationKind, EnforcementBackend, HostControlCapabilities};

static SLICE_SEQ: AtomicU64 = AtomicU64::new(1);
static JOB_UNIT_SEQ: AtomicU64 = AtomicU64::new(1);

/// Hardware facts probed from the local host.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostHardwareSnapshot {
    pub advertised_vcpus: u32,
    pub total_memory_bytes: u64,
    pub available_memory_bytes: u64,
    pub clk_tck_hz: u64,
}

/// Real kernel cgroup v2 counters read directly from `/sys/fs/cgroup/...`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct CgroupCounters {
    pub cpu_usage_us: u64,
    pub cpu_user_us: u64,
    pub cpu_system_us: u64,
    pub nr_periods: u64,
    pub nr_throttled: u64,
    pub throttled_us: u64,
    pub nr_bursts: u64,
    pub burst_us: u64,
    pub cpu_quota_us: Option<u64>,
    pub cpu_period_us: Option<u64>,
    pub memory_current_bytes: u64,
    pub memory_peak_bytes: u64,
    pub memory_max_bytes: Option<u64>,
    pub memory_oom_events: u64,
    pub memory_oom_kill_events: u64,
    pub pids_current: u64,
    pub pids_peak: u64,
    pub pids_max: Option<u64>,
    pub frozen: bool,
    pub populated: bool,
}

impl CgroupCounters {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object(vec![
            ("cpu_usage_us", JsonValue::Uint(self.cpu_usage_us)),
            ("cpu_user_us", JsonValue::Uint(self.cpu_user_us)),
            ("cpu_system_us", JsonValue::Uint(self.cpu_system_us)),
            ("nr_periods", JsonValue::Uint(self.nr_periods)),
            ("nr_throttled", JsonValue::Uint(self.nr_throttled)),
            ("throttled_us", JsonValue::Uint(self.throttled_us)),
            ("nr_bursts", JsonValue::Uint(self.nr_bursts)),
            ("burst_us", JsonValue::Uint(self.burst_us)),
            (
                "memory_current_bytes",
                JsonValue::Uint(self.memory_current_bytes),
            ),
            ("memory_peak_bytes", JsonValue::Uint(self.memory_peak_bytes)),
            ("memory_oom_events", JsonValue::Uint(self.memory_oom_events)),
            (
                "memory_oom_kill_events",
                JsonValue::Uint(self.memory_oom_kill_events),
            ),
            ("pids_current", JsonValue::Uint(self.pids_current)),
            ("pids_peak", JsonValue::Uint(self.pids_peak)),
            ("frozen", JsonValue::Bool(self.frozen)),
            ("populated", JsonValue::Bool(self.populated)),
        ])
    }
}

/// Descendant process-tree counters read from `/proc/<pid>/stat`, `/proc/<pid>/task/*/stat`,
/// `/proc/<pid>/status`, and `/proc/<pid>/io`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProcTreeMetrics {
    pub pids: Vec<u32>,
    pub process_count: usize,
    pub thread_count: usize,
    pub cpu_time_us: u64,
    pub rss_bytes: u64,
    pub io_read_bytes: u64,
    pub io_write_bytes: u64,
}

/// Latency measurements for supervisor enforcement actions (in microseconds).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EnforcementLatencyRecord {
    pub pause_latency_us: Option<u64>,
    pub resume_latency_us: Option<u64>,
    pub drain_latency_us: Option<u64>,
    pub kill_latency_us: Option<u64>,
}

/// Process specification for a real OS child job supervised outside candidate control.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostCommandSpec {
    pub program: String,
    pub args: Vec<String>,
    pub working_dir: Option<PathBuf>,
    /// Explicit environment entries (child environment is cleared first via `env_clear()`
    /// plus minimal safe PATH/LANG unless explicitly supplied).
    pub env_vars: BTreeMap<String, String>,
    pub preserve_default_path: bool,
}

impl HostCommandSpec {
    pub fn new(program: impl Into<String>, args: Vec<String>) -> Self {
        Self {
            program: program.into(),
            args,
            working_dir: None,
            env_vars: BTreeMap::new(),
            preserve_default_path: true,
        }
    }
}

/// Status of a live supervised OS job handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HostJobStatus {
    Running,
    Frozen,
    Exited {
        exit_code: Option<i32>,
        signal: Option<i32>,
    },
}

/// Final report returned when a supervised OS process tree terminates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminationReport {
    pub graceful: bool,
    pub escalated_to_kill: bool,
    pub oom_killed: bool,
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub drain_elapsed_us: u64,
    pub final_cpu_us: u64,
    pub proc_tree_peak_cpu_us: u64,
    pub peak_memory_bytes: u64,
    pub peak_pids: u64,
    pub io_read_bytes: u64,
    pub io_write_bytes: u64,
    pub nr_periods: u64,
    pub nr_throttled: u64,
    pub throttled_us: u64,
    pub burst_us: u64,
    pub latencies: EnforcementLatencyRecord,
}

/// Probes real host hardware (`vcpus`, memory, `CLK_TCK`).
pub fn probe_host_hardware() -> HostHardwareSnapshot {
    let advertised_vcpus = std::thread::available_parallelism()
        .map(|n| u32::try_from(n.get()).unwrap_or(u32::MAX))
        .unwrap_or(1);
    let (total_memory_bytes, available_memory_bytes) = read_meminfo_bytes().unwrap_or((0, 0));
    let clk_tck_hz = probe_clk_tck_hz();
    HostHardwareSnapshot {
        advertised_vcpus,
        total_memory_bytes,
        available_memory_bytes,
        clk_tck_hz,
    }
}

fn probe_clk_tck_hz() -> u64 {
    if let Ok(out) = Command::new("getconf").arg("CLK_TCK").output()
        && out.status.success()
        && let Ok(s) = std::str::from_utf8(&out.stdout)
        && let Ok(hz) = s.trim().parse::<u64>()
        && hz > 0
    {
        return hz;
    }
    100
}

fn read_meminfo_bytes() -> Option<(u64, u64)> {
    let raw = fs::read_to_string("/proc/meminfo").ok()?;
    let mut total_kib = None;
    let mut avail_kib = None;
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            total_kib = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<u64>().ok());
        } else if let Some(rest) = line.strip_prefix("MemAvailable:") {
            avail_kib = rest
                .split_whitespace()
                .next()
                .and_then(|v| v.parse::<u64>().ok());
        }
    }
    let total = total_kib?.saturating_mul(1024);
    let avail = avail_kib.unwrap_or(0).saturating_mul(1024);
    Some((total, avail))
}

fn read_self_uid() -> Option<u32> {
    let raw = fs::read_to_string("/proc/self/status").ok()?;
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix("Uid:") {
            return rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse::<u32>().ok());
        }
    }
    None
}

fn command_exists(bin: &str) -> bool {
    Command::new("sh")
        .args(["-c", &format!("command -v {bin} >/dev/null 2>&1")])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Probes real Linux OS enforcement controls live on the host.
pub fn probe_host_capabilities() -> HostControlCapabilities {
    if !cfg!(target_os = "linux") {
        return HostControlCapabilities::unsupported();
    }
    let procfs_available =
        Path::new("/proc/self/stat").exists() && Path::new("/proc/self/status").exists();
    let cgroup_v2_available = Path::new("/sys/fs/cgroup/cgroup.controllers").exists();
    let prlimit_available = command_exists("prlimit");
    let signal_control_available = command_exists("kill");
    let has_systemd_run = command_exists("systemd-run") && command_exists("systemctl");

    let mut cgroup_cpu_controller = false;
    let mut cgroup_memory_controller = false;
    let mut cgroup_pids_controller = false;
    let mut cgroup_freeze_supported = false;
    let mut cgroup_kill_supported = false;
    let mut systemd_user_scope_available = false;

    if cgroup_v2_available && has_systemd_run {
        let probe_script = concat!(
            "CG=$(awk -F: '/^0::/{print $3}' /proc/self/cgroup); ",
            "if [ -n \"$CG\" ] && [ -d \"/sys/fs/cgroup$CG\" ]; then ",
            "  echo \"CTRLS:$(cat /sys/fs/cgroup$CG/cgroup.controllers 2>/dev/null)\"; ",
            "  test -w \"/sys/fs/cgroup$CG/cgroup.freeze\" && echo \"FREEZE:yes\"; ",
            "  test -w \"/sys/fs/cgroup$CG/cgroup.kill\" && echo \"KILL:yes\"; ",
            "fi"
        );
        if let Ok(out) = Command::new("systemd-run")
            .args([
                "--user",
                "--scope",
                "--quiet",
                "--collect",
                "-p",
                "Delegate=yes",
                "-p",
                "CPUQuota=10%",
                "-p",
                "CPUQuotaPeriodSec=100ms",
                "-p",
                "MemoryMax=32M",
                "-p",
                "MemorySwapMax=0",
                "-p",
                "TasksMax=16",
                "--",
                "sh",
                "-c",
                probe_script,
            ])
            .output()
            && out.status.success()
        {
            systemd_user_scope_available = true;
            let text = String::from_utf8_lossy(&out.stdout);
            for line in text.lines() {
                if let Some(ctrls) = line.strip_prefix("CTRLS:") {
                    let tokens: BTreeSet<&str> = ctrls.split_whitespace().collect();
                    cgroup_cpu_controller = tokens.contains("cpu");
                    cgroup_memory_controller = tokens.contains("memory");
                    cgroup_pids_controller = tokens.contains("pids");
                } else if line.trim() == "FREEZE:yes" {
                    cgroup_freeze_supported = true;
                } else if line.trim() == "KILL:yes" {
                    cgroup_kill_supported = true;
                }
            }
        }
    }

    HostControlCapabilities {
        os_is_linux: true,
        cgroup_v2_available,
        cgroup_cpu_controller,
        cgroup_memory_controller,
        cgroup_pids_controller,
        cgroup_freeze_supported,
        cgroup_kill_supported,
        systemd_user_scope_available,
        prlimit_available,
        procfs_available,
        signal_control_available,
    }
}

/// Formats `(quota_us, period_us)` as a systemd `CPUQuota=<whole>.<hundredths>%` string
/// using exact integer floor division (`u128`), never rounding up above the requested ceiling
/// (with a `0.01%` floor when `quota_us > 0` as required by systemd).
pub(crate) fn format_systemd_cpu_quota_pct(quota_us: u64, period_us: u64) -> String {
    if quota_us == 0 || period_us == 0 {
        return "0.01%".to_string();
    }
    let hundredths = ((u128::from(quota_us) * 10_000) / u128::from(period_us)).max(1);
    let whole = hundredths / 100;
    let frac = hundredths % 100;
    format!("{whole}.{frac:02}%")
}

/// Sanitizes an arbitrary identifier into a flat systemd unit component (`[a-zA-Z0-9_]`)
/// avoiding `-` so systemd does not create unintended nested slice hierarchies.
fn sanitize_unit_component(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len().min(32));
    for ch in raw.chars().take(32) {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        out.push_str("default");
    }
    out
}

/// Runtime parent systemd user slice enforcing the aggregate CPU, memory, and PID envelope
/// across ALL simultaneous mining jobs and nested descendants.
#[derive(Debug)]
pub struct ParentCgroupSlice {
    slice_name: String,
    cgroup_dir: PathBuf,
    cpu_quota_us: u64,
    cpu_period_us: u64,
    memory_max_bytes: u64,
    max_pids: u32,
    allocation_kind: AllocationKind,
    active: bool,
}

impl ParentCgroupSlice {
    /// Creates and configures an isolated runtime systemd user slice with exact kernel limits.
    pub fn create(
        owner_id: &str,
        allocation_kind: AllocationKind,
        cpu_quota_us: u64,
        cpu_period_us: u64,
        memory_max_bytes: u64,
        max_pids: u32,
    ) -> Result<Self, MiningError> {
        let uid = read_self_uid().ok_or_else(|| {
            MiningError::ProcessControlFailed("failed to determine current UID from /proc".into())
        })?;
        let seq = SLICE_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let clean = sanitize_unit_component(owner_id);
        let slice_name = format!("wrelamine_{clean}_{pid}_{seq}.slice");

        let start_out = Command::new("systemctl")
            .args(["--user", "start", &slice_name])
            .output()
            .map_err(|e| {
                MiningError::ProcessControlFailed(format!("failed to invoke systemctl start: {e}"))
            })?;
        if !start_out.status.success() {
            return Err(MiningError::ProcessControlFailed(format!(
                "systemctl --user start {slice_name} failed: {}",
                String::from_utf8_lossy(&start_out.stderr).trim()
            )));
        }

        let quota_pct = format_systemd_cpu_quota_pct(cpu_quota_us, cpu_period_us);
        let cpu_weight = match allocation_kind {
            AllocationKind::OpportunisticCeiling => "1",
            AllocationKind::DedicatedReservation | AllocationKind::Disabled => "50",
        };
        let prop_out = Command::new("systemctl")
            .args([
                "--user",
                "set-property",
                "--runtime",
                &slice_name,
                &format!("CPUQuota={quota_pct}"),
                &format!("CPUQuotaPeriodSec={cpu_period_us}us"),
                &format!("CPUWeight={cpu_weight}"),
                &format!("MemoryMax={memory_max_bytes}"),
                "MemorySwapMax=0",
                &format!("TasksMax={max_pids}"),
            ])
            .output()
            .map_err(|e| {
                MiningError::ProcessControlFailed(format!(
                    "failed to invoke systemctl set-property: {e}"
                ))
            })?;
        if !prop_out.status.success() {
            let _ = Command::new("systemctl")
                .args(["--user", "stop", &slice_name])
                .output();
            return Err(MiningError::ProcessControlFailed(format!(
                "systemctl --user set-property {slice_name} failed: {}",
                String::from_utf8_lossy(&prop_out.stderr).trim()
            )));
        }

        let cgroup_dir = PathBuf::from(format!(
            "/sys/fs/cgroup/user.slice/user-{uid}.slice/user@{uid}.service/{slice_name}"
        ));

        Ok(Self {
            slice_name,
            cgroup_dir,
            cpu_quota_us,
            cpu_period_us,
            memory_max_bytes,
            max_pids,
            allocation_kind,
            active: true,
        })
    }

    pub fn slice_name(&self) -> &str {
        &self.slice_name
    }

    pub fn cgroup_dir(&self) -> &Path {
        &self.cgroup_dir
    }

    pub const fn cpu_quota_us(&self) -> u64 {
        self.cpu_quota_us
    }

    pub const fn cpu_period_us(&self) -> u64 {
        self.cpu_period_us
    }

    pub const fn memory_max_bytes(&self) -> u64 {
        self.memory_max_bytes
    }

    pub const fn max_pids(&self) -> u32 {
        self.max_pids
    }

    pub const fn allocation_kind(&self) -> AllocationKind {
        self.allocation_kind
    }

    /// Reads live kernel aggregate counters across ALL child scopes in this parent slice.
    pub fn read_aggregate_counters(&self) -> Result<CgroupCounters, MiningError> {
        read_cgroup_counters(&self.cgroup_dir)
    }

    /// Cleanly tears down the runtime systemd slice.
    pub fn teardown(&mut self) {
        if !self.active {
            return;
        }
        self.active = false;
        let _ = Command::new("systemctl")
            .args(["--user", "stop", &self.slice_name])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        let _ = Command::new("systemctl")
            .args(["--user", "reset-failed", &self.slice_name])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

impl Drop for ParentCgroupSlice {
    fn drop(&mut self) {
        self.teardown();
    }
}

/// Active OS-level handle for a single supervised job process tree.
#[derive(Debug)]
pub struct HostJobHandle {
    pub job_id: String,
    pub backend: EnforcementBackend,
    child: Child,
    reaped_status: Option<ExitStatus>,
    root_pid: u32,
    unit_name: Option<String>,
    cgroup_dir: Option<PathBuf>,
    parent_cgroup_dir: Option<PathBuf>,
    parent_oom_baseline: (u64, u64),
    clk_tck_hz: u64,
    memory_limit_bytes: u64,
    frozen: bool,
    unit_cleaned: bool,
    last_cgroup: CgroupCounters,
    peak_proc_cpu_us: u64,
    peak_proc_rss_bytes: u64,
    peak_pids: u64,
    peak_io_read_bytes: u64,
    peak_io_write_bytes: u64,
    tracked_pgrps: BTreeSet<u32>,
    tracked_sids: BTreeSet<u32>,
    systemd_oom_killed: bool,
    parent_oom_delta: bool,
    latencies: EnforcementLatencyRecord,
}

/// Parameters bounding one OS job process tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HostJobLaunchLimits {
    pub cpu_quota_us: u64,
    pub cpu_period_us: u64,
    pub burst_cap_us: u64,
    pub memory_limit_bytes: u64,
    pub storage_limit_bytes: u64,
    pub max_pids: u32,
    pub allocation_kind: AllocationKind,
}

impl HostJobHandle {
    /// Launches a real OS process tree bounded by `limits` strictly outside candidate control.
    pub fn spawn(
        job_id: impl Into<String>,
        backend: EnforcementBackend,
        parent_slice: Option<&ParentCgroupSlice>,
        limits: HostJobLaunchLimits,
        cmd_spec: &HostCommandSpec,
    ) -> Result<Self, MiningError> {
        let job_id = job_id.into();
        let clk_tck_hz = probe_clk_tck_hz();

        match backend {
            EnforcementBackend::CgroupV2Systemd => {
                let slice = parent_slice.ok_or_else(|| {
                    MiningError::ProcessControlFailed(
                        "CgroupV2Systemd launch requires an active ParentCgroupSlice".into(),
                    )
                })?;
                let seq = JOB_UNIT_SEQ.fetch_add(1, Ordering::Relaxed);
                let pid = std::process::id();
                let clean = sanitize_unit_component(&job_id);
                let unit_name = format!("wrelajob_{clean}_{pid}_{seq}.scope");
                let quota_pct =
                    format_systemd_cpu_quota_pct(limits.cpu_quota_us, limits.cpu_period_us);
                let cpu_weight = match limits.allocation_kind {
                    AllocationKind::OpportunisticCeiling => "1",
                    AllocationKind::DedicatedReservation | AllocationKind::Disabled => "50",
                };
                let fsize_limit = limits.storage_limit_bytes.max(1024 * 1024);

                let parent_cgroup_dir = slice.cgroup_dir().to_path_buf();
                let parent_oom_baseline = read_cgroup_counters(&parent_cgroup_dir)
                    .map(|c| (c.memory_oom_events, c.memory_oom_kill_events))
                    .unwrap_or((0, 0));

                // Omit `--collect` and set `OOMPolicy=kill` so kernel OOM kills arm
                // `memory.oom.group=1` pre-exec and systemd retains `Result=oom-kill` +
                // `CPUUsageNSec` until our explicit `cleanup_unit()` tears down the unit.
                let mut cmd = Command::new("systemd-run");
                cmd.args([
                    "--user",
                    "--scope",
                    "--quiet",
                    &format!("--slice={}", slice.slice_name()),
                    &format!("--unit={unit_name}"),
                    "-p",
                    "Delegate=yes",
                    "-p",
                    "OOMPolicy=kill",
                    "-p",
                    &format!("CPUQuota={quota_pct}"),
                    "-p",
                    &format!("CPUQuotaPeriodSec={}us", limits.cpu_period_us),
                    "-p",
                    &format!("CPUWeight={cpu_weight}"),
                    "-p",
                    &format!("MemoryMax={}", limits.memory_limit_bytes),
                    "-p",
                    "MemorySwapMax=0",
                    "-p",
                    &format!("TasksMax={}", limits.max_pids.max(2)),
                    "--",
                    "prlimit",
                    "--nofile=256",
                    &format!("--fsize={fsize_limit}"),
                    "--",
                    &cmd_spec.program,
                ]);
                cmd.args(&cmd_spec.args);
                configure_child_env(&mut cmd, cmd_spec);

                let mut child = cmd.spawn().map_err(|e| {
                    MiningError::ProcessControlFailed(format!(
                        "failed to spawn systemd-run scope for job '{job_id}': {e}"
                    ))
                })?;
                let root_pid = child.id();
                let cgroup_dir = parent_cgroup_dir.join(&unit_name);

                // Wait briefly for the delegated scope directory to materialize (stopping
                // immediately if the child already exited or was OOM-killed fast) so we can
                // confirm `memory.oom.group=1` and optional burst cap.
                let mut reaped_status = None;
                let wait_start = Instant::now();
                while !cgroup_dir.exists() && wait_start.elapsed() < Duration::from_millis(400) {
                    if let Ok(Some(st)) = child.try_wait() {
                        reaped_status = Some(st);
                        break;
                    }
                    thread::sleep(Duration::from_millis(2));
                }
                if cgroup_dir.exists() {
                    let _ = fs::write(cgroup_dir.join("memory.oom.group"), b"1\n");
                    if limits.burst_cap_us > 0 {
                        let clamped_burst = limits.burst_cap_us.min(limits.cpu_quota_us);
                        let _ = fs::write(
                            cgroup_dir.join("cpu.max.burst"),
                            format!("{clamped_burst}\n").as_bytes(),
                        );
                    }
                }

                let mut handle = Self {
                    job_id,
                    backend,
                    child,
                    reaped_status,
                    root_pid,
                    unit_name: Some(unit_name),
                    cgroup_dir: Some(cgroup_dir),
                    parent_cgroup_dir: Some(parent_cgroup_dir),
                    parent_oom_baseline,
                    clk_tck_hz,
                    memory_limit_bytes: limits.memory_limit_bytes,
                    frozen: false,
                    unit_cleaned: false,
                    last_cgroup: CgroupCounters::default(),
                    peak_proc_cpu_us: 0,
                    peak_proc_rss_bytes: 0,
                    peak_pids: 1,
                    peak_io_read_bytes: 0,
                    peak_io_write_bytes: 0,
                    tracked_pgrps: BTreeSet::new(),
                    tracked_sids: BTreeSet::new(),
                    systemd_oom_killed: false,
                    parent_oom_delta: false,
                    latencies: EnforcementLatencyRecord::default(),
                };
                let _ = handle.sample_metrics();
                Ok(handle)
            }
            EnforcementBackend::ProcessGroupMetered => {
                let fsize_limit = limits.storage_limit_bytes.max(1024 * 1024);
                let mut cmd = if command_exists("setsid") {
                    let mut c = Command::new("setsid");
                    c.args([
                        "--wait",
                        "prlimit",
                        "--nofile=256",
                        &format!("--fsize={fsize_limit}"),
                        "--",
                        &cmd_spec.program,
                    ]);
                    c
                } else {
                    let mut c = Command::new("prlimit");
                    c.args([
                        "--nofile=256",
                        &format!("--fsize={fsize_limit}"),
                        "--",
                        &cmd_spec.program,
                    ]);
                    c
                };
                cmd.args(&cmd_spec.args);
                configure_child_env(&mut cmd, cmd_spec);

                let child = cmd.spawn().map_err(|e| {
                    MiningError::ProcessControlFailed(format!(
                        "failed to spawn metered process group for job '{job_id}': {e}"
                    ))
                })?;
                let root_pid = child.id();
                let mut handle = Self {
                    job_id,
                    backend,
                    child,
                    reaped_status: None,
                    root_pid,
                    unit_name: None,
                    cgroup_dir: None,
                    parent_cgroup_dir: None,
                    parent_oom_baseline: (0, 0),
                    clk_tck_hz,
                    memory_limit_bytes: limits.memory_limit_bytes,
                    frozen: false,
                    unit_cleaned: true,
                    last_cgroup: CgroupCounters::default(),
                    peak_proc_cpu_us: 0,
                    peak_proc_rss_bytes: 0,
                    peak_pids: 1,
                    peak_io_read_bytes: 0,
                    peak_io_write_bytes: 0,
                    tracked_pgrps: BTreeSet::new(),
                    tracked_sids: BTreeSet::new(),
                    systemd_oom_killed: false,
                    parent_oom_delta: false,
                    latencies: EnforcementLatencyRecord::default(),
                };
                let _ = handle.sample_metrics();
                Ok(handle)
            }
        }
    }

    pub fn root_pid(&self) -> u32 {
        self.root_pid
    }

    pub fn cgroup_dir(&self) -> Option<&Path> {
        self.cgroup_dir.as_deref()
    }

    pub fn unit_name(&self) -> Option<&str> {
        self.unit_name.as_deref()
    }

    pub fn is_frozen(&self) -> bool {
        self.frozen
    }

    pub fn last_cgroup_counters(&self) -> CgroupCounters {
        self.last_cgroup
    }

    pub fn latencies(&self) -> EnforcementLatencyRecord {
        self.latencies
    }

    /// Samples both kernel cgroup v2 counters and `/proc` descendant tree counters,
    /// monotonically updating high-water marks.
    pub fn sample_metrics(&mut self) -> (Option<CgroupCounters>, ProcTreeMetrics) {
        let mut extra_pids = Vec::new();
        let cg_sample = if let Some(dir) = &self.cgroup_dir {
            if let Ok(procs_raw) = fs::read_to_string(dir.join("cgroup.procs")) {
                for line in procs_raw.lines() {
                    if let Ok(pid) = line.trim().parse::<u32>() {
                        extra_pids.push(pid);
                    }
                }
            }
            if let Ok(c) = read_cgroup_counters(dir) {
                self.last_cgroup.cpu_usage_us = self.last_cgroup.cpu_usage_us.max(c.cpu_usage_us);
                self.last_cgroup.cpu_user_us = self.last_cgroup.cpu_user_us.max(c.cpu_user_us);
                self.last_cgroup.cpu_system_us =
                    self.last_cgroup.cpu_system_us.max(c.cpu_system_us);
                self.last_cgroup.nr_periods = self.last_cgroup.nr_periods.max(c.nr_periods);
                self.last_cgroup.nr_throttled = self.last_cgroup.nr_throttled.max(c.nr_throttled);
                self.last_cgroup.throttled_us = self.last_cgroup.throttled_us.max(c.throttled_us);
                self.last_cgroup.nr_bursts = self.last_cgroup.nr_bursts.max(c.nr_bursts);
                self.last_cgroup.burst_us = self.last_cgroup.burst_us.max(c.burst_us);
                self.last_cgroup.cpu_quota_us = c.cpu_quota_us.or(self.last_cgroup.cpu_quota_us);
                self.last_cgroup.cpu_period_us = c.cpu_period_us.or(self.last_cgroup.cpu_period_us);
                self.last_cgroup.memory_current_bytes = c.memory_current_bytes;
                self.last_cgroup.memory_peak_bytes = self
                    .last_cgroup
                    .memory_peak_bytes
                    .max(c.memory_peak_bytes)
                    .max(c.memory_current_bytes);
                self.last_cgroup.memory_max_bytes =
                    c.memory_max_bytes.or(self.last_cgroup.memory_max_bytes);
                self.last_cgroup.memory_oom_events =
                    self.last_cgroup.memory_oom_events.max(c.memory_oom_events);
                self.last_cgroup.memory_oom_kill_events = self
                    .last_cgroup
                    .memory_oom_kill_events
                    .max(c.memory_oom_kill_events);
                self.last_cgroup.pids_current = c.pids_current;
                self.last_cgroup.pids_peak = self
                    .last_cgroup
                    .pids_peak
                    .max(c.pids_peak)
                    .max(c.pids_current);
                self.last_cgroup.pids_max = c.pids_max.or(self.last_cgroup.pids_max);
                self.last_cgroup.frozen = c.frozen;
                self.last_cgroup.populated = c.populated;

                self.peak_pids = self.peak_pids.max(self.last_cgroup.pids_peak);
                Some(c)
            } else {
                None
            }
        } else {
            None
        };

        let (proc_tree, discovered_pgrps, discovered_sids) = sample_descendant_tree_proc_internal(
            self.root_pid,
            &extra_pids,
            &self.tracked_pgrps,
            &self.tracked_sids,
            self.clk_tck_hz,
        );
        self.tracked_pgrps.extend(discovered_pgrps);
        self.tracked_sids.extend(discovered_sids);
        self.peak_proc_cpu_us = self.peak_proc_cpu_us.max(proc_tree.cpu_time_us);
        self.peak_proc_rss_bytes = self.peak_proc_rss_bytes.max(proc_tree.rss_bytes);
        self.peak_pids = self.peak_pids.max(proc_tree.process_count as u64);
        self.peak_io_read_bytes = self.peak_io_read_bytes.max(proc_tree.io_read_bytes);
        self.peak_io_write_bytes = self.peak_io_write_bytes.max(proc_tree.io_write_bytes);
        (cg_sample, proc_tree)
    }

    /// Best-available aggregate CPU microseconds across the entire job tree.
    pub fn observed_cpu_us(&self) -> u64 {
        self.last_cgroup.cpu_usage_us.max(self.peak_proc_cpu_us)
    }

    /// Memory bytes compared against `token.memory_limit_bytes` for defense-in-depth OOM kills.
    ///
    /// Under `CgroupV2Systemd`, compares strictly kernel cgroup `memory.current`/`memory.peak`
    /// (NOT `/proc` `VmRSS`, which overcounts shared binary/library pages).
    pub fn observed_enforced_memory_bytes(&self) -> u64 {
        match self.backend {
            EnforcementBackend::CgroupV2Systemd => self
                .last_cgroup
                .memory_peak_bytes
                .max(self.last_cgroup.memory_current_bytes),
            EnforcementBackend::ProcessGroupMetered => self.peak_proc_rss_bytes,
        }
    }

    /// Best-available peak memory bytes reported for telemetry & accounting.
    pub fn observed_peak_memory_bytes(&self) -> u64 {
        match self.backend {
            EnforcementBackend::CgroupV2Systemd => {
                if self.last_cgroup.memory_peak_bytes > 0 {
                    self.last_cgroup.memory_peak_bytes
                } else {
                    self.peak_proc_rss_bytes
                }
            }
            EnforcementBackend::ProcessGroupMetered => self.peak_proc_rss_bytes,
        }
    }

    /// Nonblocking status check.
    pub fn try_status(&mut self) -> Result<HostJobStatus, MiningError> {
        let _ = self.sample_metrics();
        if let Some(status) = self.reaped_status {
            return Ok(HostJobStatus::Exited {
                exit_code: status.code(),
                signal: exit_signal(status),
            });
        }
        match self.child.try_wait() {
            Ok(Some(status)) => {
                self.reaped_status = Some(status);
                Ok(HostJobStatus::Exited {
                    exit_code: status.code(),
                    signal: exit_signal(status),
                })
            }
            Ok(None) => Ok(if self.frozen {
                HostJobStatus::Frozen
            } else {
                HostJobStatus::Running
            }),
            Err(e) => Err(MiningError::ProcessControlFailed(format!(
                "try_wait failed for job '{}': {e}",
                self.job_id
            ))),
        }
    }

    fn wait_child_once(&mut self) -> Result<ExitStatus, MiningError> {
        if let Some(st) = self.reaped_status {
            return Ok(st);
        }
        let st = self.child.wait().map_err(|e| {
            MiningError::ProcessControlFailed(format!("wait failed for job '{}': {e}", self.job_id))
        })?;
        self.reaped_status = Some(st);
        Ok(st)
    }

    fn read_cgroup_procs(&self) -> Vec<u32> {
        self.cgroup_dir
            .as_ref()
            .and_then(|d| fs::read_to_string(d.join("cgroup.procs")).ok())
            .map(|raw| {
                raw.lines()
                    .filter_map(|l| l.trim().parse::<u32>().ok())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default()
    }

    /// Returns `true` if the job's cgroup is still `populated` / has live `cgroup.procs` OR
    /// any live non-zombie process remains in its descendant tree / tracked process groups.
    pub fn has_live_descendants_or_populated(&self) -> bool {
        let mut extra_pids = Vec::new();
        if let Some(dir) = &self.cgroup_dir
            && dir.exists()
        {
            extra_pids = self.read_cgroup_procs();
            if !extra_pids.is_empty() {
                return true;
            }
            if let Ok(c) = read_cgroup_counters(dir)
                && (c.populated || c.pids_current > 0)
            {
                return true;
            }
        }
        let (protected, _, _) = self_and_ancestor_pids();
        let (live_pids, _, _) = live_descendant_pids_internal(
            self.root_pid,
            &extra_pids,
            &self.tracked_pgrps,
            &self.tracked_sids,
        );
        live_pids
            .into_iter()
            .any(|p| p > 1 && !protected.contains(&p))
    }

    /// Freezes/stops EVERY descendant process in the job tree and measures intervention latency.
    pub fn pause(&mut self) -> Result<u64, MiningError> {
        let start = Instant::now();
        let mut froze_via_cgroup = false;
        if let Some(dir) = &self.cgroup_dir
            && dir.join("cgroup.freeze").exists()
            && fs::write(dir.join("cgroup.freeze"), b"1\n").is_ok()
        {
            froze_via_cgroup = true;
            let wait_deadline = Instant::now() + Duration::from_millis(250);
            while Instant::now() < wait_deadline {
                if let Ok(c) = read_cgroup_counters(dir)
                    && (c.frozen || !c.populated)
                {
                    break;
                }
                thread::sleep(Duration::from_millis(1));
            }
        }
        if !froze_via_cgroup {
            let (_, tree) = self.sample_metrics();
            signal_pids(
                &tree.pids,
                self.root_pid,
                &self.tracked_pgrps,
                "STOP",
                self.backend == EnforcementBackend::ProcessGroupMetered,
            );
        }
        self.frozen = true;
        let elapsed_us = u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX);
        self.latencies.pause_latency_us = Some(elapsed_us);
        Ok(elapsed_us)
    }

    /// Resumes/thaws EVERY descendant process in the job tree and measures latency.
    pub fn resume(&mut self) -> Result<u64, MiningError> {
        let start = Instant::now();
        let mut thawed_via_cgroup = false;
        if let Some(dir) = &self.cgroup_dir
            && dir.join("cgroup.freeze").exists()
            && fs::write(dir.join("cgroup.freeze"), b"0\n").is_ok()
        {
            thawed_via_cgroup = true;
            let wait_deadline = Instant::now() + Duration::from_millis(250);
            while Instant::now() < wait_deadline {
                if let Ok(c) = read_cgroup_counters(dir)
                    && !c.frozen
                {
                    break;
                }
                thread::sleep(Duration::from_millis(1));
            }
        }
        if !thawed_via_cgroup {
            let (_, tree) = self.sample_metrics();
            signal_pids(
                &tree.pids,
                self.root_pid,
                &self.tracked_pgrps,
                "CONT",
                self.backend == EnforcementBackend::ProcessGroupMetered,
            );
        }
        self.frozen = false;
        let elapsed_us = u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX);
        self.latencies.resume_latency_us = Some(elapsed_us);
        Ok(elapsed_us)
    }

    /// Immediately force-kills the ENTIRE descendant tree (`cgroup.kill=1` + `SIGKILL`),
    /// waits until `populated == 0`, re-samples final counters, cleans up the `.scope` unit,
    /// and returns a complete [`TerminationReport`].
    pub fn force_kill(&mut self) -> Result<TerminationReport, MiningError> {
        self.force_kill_inner(false)
    }

    /// Immediately force-kills the ENTIRE descendant tree due to supervisor-enforced memory
    /// limit exhaustion, consistently marking `TerminationReport::oom_killed = true`.
    pub fn force_kill_oom(&mut self) -> Result<TerminationReport, MiningError> {
        self.force_kill_inner(true)
    }

    fn force_kill_inner(&mut self, forced_oom: bool) -> Result<TerminationReport, MiningError> {
        let start = Instant::now();
        let _ = self.sample_metrics();
        if self.frozen {
            let _ = self.resume();
        }
        self.deliver_hard_kill();
        let status = self.wait_child_once()?;
        let _ = self.ensure_tree_dead_and_finalize(false);
        let elapsed_us = u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX);
        self.latencies.kill_latency_us = Some(elapsed_us);
        self.latencies.drain_latency_us = Some(elapsed_us);
        Ok(self.build_termination_report(status, false, true, forced_oom, elapsed_us))
    }

    /// Sends `SIGTERM` to the entire process tree, waits up to `max_drain_ms` for BOTH the root
    /// process AND every descendant / cgroup member to exit, and escalates to atomic
    /// `cgroup.kill=1` / `SIGKILL` if any descendant remains alive.
    pub fn terminate_graceful(
        &mut self,
        max_drain_ms: u64,
    ) -> Result<TerminationReport, MiningError> {
        let start = Instant::now();
        let _ = self.sample_metrics();
        if self.frozen {
            let _ = self.resume();
        }
        let (_, tree) = self.sample_metrics();
        signal_pids(
            &tree.pids,
            self.root_pid,
            &self.tracked_pgrps,
            "TERM",
            self.backend == EnforcementBackend::ProcessGroupMetered,
        );

        let deadline = Instant::now() + Duration::from_millis(max_drain_ms.max(1));
        let mut escalated = false;
        let status = loop {
            let _ = self.sample_metrics();
            if self.reaped_status.is_none() {
                match self.child.try_wait() {
                    Ok(Some(st)) => self.reaped_status = Some(st),
                    Ok(None) => {}
                    Err(e) => {
                        return Err(MiningError::ProcessControlFailed(format!(
                            "try_wait during graceful drain failed for job '{}': {e}",
                            self.job_id
                        )));
                    }
                }
            }
            if let Some(st) = self.reaped_status
                && !self.has_live_descendants_or_populated()
            {
                break st;
            }
            if Instant::now() >= deadline {
                let kill_start = Instant::now();
                self.deliver_hard_kill();
                escalated = true;
                let st = self.wait_child_once()?;
                let _ = self.ensure_tree_dead_and_finalize(false);
                let kill_us = u64::try_from(kill_start.elapsed().as_micros()).unwrap_or(u64::MAX);
                self.latencies.kill_latency_us = Some(kill_us);
                break st;
            }
            thread::sleep(Duration::from_millis(5));
        };
        if !escalated {
            let had_lingering = self.ensure_tree_dead_and_finalize(true);
            if had_lingering {
                escalated = true;
            }
        }
        let elapsed_us = u64::try_from(start.elapsed().as_micros()).unwrap_or(u64::MAX);
        self.latencies.drain_latency_us = Some(elapsed_us);
        Ok(self.build_termination_report(status, !escalated, escalated, false, elapsed_us))
    }

    /// Reaps an exited root child, unconditionally hard-killing any surviving descendants or
    /// still-populated cgroup before re-sampling final counters and cleaning up the `.scope` unit.
    pub fn finish_reaped(&mut self) -> Result<TerminationReport, MiningError> {
        let _ = self.sample_metrics();
        let status = self.wait_child_once()?;
        let kill_start = Instant::now();
        let had_lingering = self.ensure_tree_dead_and_finalize(true);
        let drain_us = if had_lingering {
            let us = u64::try_from(kill_start.elapsed().as_micros()).unwrap_or(u64::MAX);
            self.latencies.kill_latency_us = Some(us);
            self.latencies.drain_latency_us = Some(us);
            us
        } else {
            0
        };
        Ok(self.build_termination_report(status, !had_lingering, had_lingering, false, drain_us))
    }

    /// Guarantees ZERO surviving descendants and `populated == 0`, reads final cgroup / systemd /
    /// parent-slice telemetry before teardown, and explicitly cleans up the `.scope` unit.
    ///
    /// Returns `true` if surviving descendants or a populated cgroup required hard-kill cleanup.
    fn ensure_tree_dead_and_finalize(&mut self, brief_settle_check: bool) -> bool {
        let mut had_lingering = false;
        if self.has_live_descendants_or_populated() {
            if brief_settle_check {
                thread::sleep(Duration::from_millis(2));
            }
            if self.has_live_descendants_or_populated() {
                had_lingering = true;
                if self.frozen {
                    let _ = self.resume();
                }
                let _ = self.sample_metrics();
                let kill_deadline = Instant::now() + Duration::from_secs(2);
                while self.has_live_descendants_or_populated() && Instant::now() < kill_deadline {
                    self.deliver_hard_kill();
                    let step_deadline = Instant::now() + Duration::from_millis(40);
                    while self.has_live_descendants_or_populated() && Instant::now() < step_deadline
                    {
                        thread::sleep(Duration::from_millis(3));
                    }
                }
            }
        }
        // Re-sample final counters & systemd/parent OOM telemetry BEFORE cleaning up the unit!
        let _ = self.sample_metrics();
        self.collect_final_systemd_and_parent_telemetry();
        self.cleanup_unit();
        had_lingering
    }

    fn collect_final_systemd_and_parent_telemetry(&mut self) {
        if let Some(unit) = &self.unit_name
            && let Ok(out) = Command::new("systemctl")
                .args([
                    "--user",
                    "show",
                    unit,
                    "-p",
                    "Result",
                    "-p",
                    "CPUUsageNSec",
                    "-p",
                    "MemoryPeak",
                ])
                .output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout);
            for line in text.lines() {
                if let Some(val) = line.strip_prefix("Result=") {
                    if val.trim() == "oom-kill" {
                        self.systemd_oom_killed = true;
                    }
                } else if let Some(val) = line.strip_prefix("CPUUsageNSec=") {
                    if let Ok(ns) = val.trim().parse::<u64>()
                        && ns < u64::MAX
                    {
                        self.last_cgroup.cpu_usage_us =
                            self.last_cgroup.cpu_usage_us.max(ns / 1_000);
                    }
                } else if let Some(val) = line.strip_prefix("MemoryPeak=")
                    && let Ok(bytes) = val.trim().parse::<u64>()
                    && bytes < u64::MAX
                {
                    self.last_cgroup.memory_peak_bytes =
                        self.last_cgroup.memory_peak_bytes.max(bytes);
                }
            }
        }

        if let Some(pdir) = &self.parent_cgroup_dir
            && let Ok(pc) = read_cgroup_counters(pdir)
        {
            if pc.memory_oom_events > self.parent_oom_baseline.0
                || pc.memory_oom_kill_events > self.parent_oom_baseline.1
            {
                self.parent_oom_delta = true;
            }
            if (self.systemd_oom_killed || self.parent_oom_delta) && pc.memory_peak_bytes > 0 {
                self.last_cgroup.memory_peak_bytes = self
                    .last_cgroup
                    .memory_peak_bytes
                    .max(pc.memory_peak_bytes.min(self.memory_limit_bytes));
            }
        }
    }

    fn cleanup_unit(&mut self) {
        if self.unit_cleaned {
            return;
        }
        self.unit_cleaned = true;
        if let Some(unit) = &self.unit_name {
            let _ = Command::new("systemctl")
                .args(["--user", "stop", unit])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
            let _ = Command::new("systemctl")
                .args(["--user", "reset-failed", unit])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }

    fn deliver_hard_kill(&self) {
        if let Some(dir) = &self.cgroup_dir
            && dir.join("cgroup.kill").exists()
        {
            let _ = fs::write(dir.join("cgroup.kill"), b"1\n");
        }
        let extra = self.read_cgroup_procs();
        let (tree, _, _) = sample_descendant_tree_proc_internal(
            self.root_pid,
            &extra,
            &self.tracked_pgrps,
            &self.tracked_sids,
            self.clk_tck_hz,
        );
        signal_pids(&tree.pids, self.root_pid, &self.tracked_pgrps, "KILL", true);
        if let Some(unit) = &self.unit_name {
            let _ = Command::new("systemctl")
                .args(["--user", "kill", "--signal=SIGKILL", unit])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }

    fn build_termination_report(
        &self,
        status: ExitStatus,
        graceful: bool,
        escalated_to_kill: bool,
        forced_oom: bool,
        drain_elapsed_us: u64,
    ) -> TerminationReport {
        let exit_code = status.code();
        let signal = exit_signal(status);
        let killed_by_sigkill = signal == Some(9) || exit_code == Some(137);
        let peak_mem = self.observed_peak_memory_bytes();
        let near_mem_limit = self.memory_limit_bytes > 0
            && peak_mem.saturating_mul(100) >= self.memory_limit_bytes.saturating_mul(75);
        let oom_killed = forced_oom
            || self.systemd_oom_killed
            || self.last_cgroup.memory_oom_kill_events > 0
            || self.last_cgroup.memory_oom_events > 0
            || (!escalated_to_kill
                && killed_by_sigkill
                && (self.parent_oom_delta || near_mem_limit));

        TerminationReport {
            graceful,
            escalated_to_kill,
            oom_killed,
            exit_code,
            signal,
            drain_elapsed_us,
            final_cpu_us: self.observed_cpu_us(),
            proc_tree_peak_cpu_us: self.peak_proc_cpu_us,
            peak_memory_bytes: peak_mem,
            peak_pids: self.peak_pids,
            io_read_bytes: self.peak_io_read_bytes,
            io_write_bytes: self.peak_io_write_bytes,
            nr_periods: self.last_cgroup.nr_periods,
            nr_throttled: self.last_cgroup.nr_throttled,
            throttled_us: self.last_cgroup.throttled_us,
            burst_us: self.last_cgroup.burst_us,
            latencies: self.latencies,
        }
    }
}

impl Drop for HostJobHandle {
    fn drop(&mut self) {
        if self.reaped_status.is_none()
            && let Ok(Some(st)) = self.child.try_wait()
        {
            self.reaped_status = Some(st);
        }
        if self.reaped_status.is_none() || self.has_live_descendants_or_populated() {
            if self.frozen {
                let _ = self.resume();
            }
            self.deliver_hard_kill();
            if self.reaped_status.is_none()
                && let Ok(st) = self.child.wait()
            {
                self.reaped_status = Some(st);
            }
            let _ = self.ensure_tree_dead_and_finalize(false);
        } else {
            self.cleanup_unit();
        }
    }
}

fn configure_child_env(cmd: &mut Command, spec: &HostCommandSpec) {
    cmd.env_clear();
    // Preserve systemd user D-Bus session variables only for systemd-run invocation context.
    for key in [
        "XDG_RUNTIME_DIR",
        "DBUS_SESSION_BUS_ADDRESS",
        "HOME",
        "USER",
    ] {
        if let Ok(val) = std::env::var(key) {
            cmd.env(key, val);
        }
    }
    if spec.preserve_default_path {
        let path_val =
            std::env::var("PATH").unwrap_or_else(|_| "/usr/local/bin:/usr/bin:/bin".to_string());
        cmd.env("PATH", path_val);
    }
    for (k, v) in &spec.env_vars {
        cmd.env(k, v);
    }
    if let Some(dir) = &spec.working_dir {
        cmd.current_dir(dir);
    }
    cmd.stdin(Stdio::null());
    cmd.stdout(Stdio::null());
    cmd.stderr(Stdio::null());
}

#[cfg(unix)]
fn exit_signal(status: ExitStatus) -> Option<i32> {
    use std::os::unix::process::ExitStatusExt;
    status.signal()
}

#[cfg(not(unix))]
fn exit_signal(_status: ExitStatus) -> Option<i32> {
    None
}

fn self_and_ancestor_pids() -> (BTreeSet<u32>, Option<u32>, Option<u32>) {
    let mut protected = BTreeSet::new();
    let self_pid = std::process::id();
    let mut cur = self_pid;
    let mut self_pgrp = None;
    let mut self_sid = None;
    for _ in 0..64 {
        if cur <= 1 || !protected.insert(cur) {
            break;
        }
        let Ok(raw) = fs::read_to_string(format!("/proc/{cur}/stat")) else {
            break;
        };
        let Some(row) = parse_proc_stat(&raw) else {
            break;
        };
        if cur == self_pid {
            self_pgrp = Some(row.pgrp);
            self_sid = Some(row.sid);
        }
        cur = row.ppid;
    }
    (protected, self_pgrp, self_sid)
}

fn signal_pids(
    pids: &[u32],
    root_pid: u32,
    tracked_pgrps: &BTreeSet<u32>,
    signal_name: &str,
    allow_pgrp_signal: bool,
) {
    let (protected, self_pgrp, _) = self_and_ancestor_pids();
    let mut targets: BTreeSet<u32> = pids
        .iter()
        .copied()
        .filter(|&p| p > 1 && !protected.contains(&p))
        .collect();
    if root_pid > 1 && !protected.contains(&root_pid) {
        targets.insert(root_pid);
    }

    // Deliver process-group signals ONLY to strictly isolated process groups distinct from
    // the supervisor's own process group / ancestors, ALWAYS using `--` before negative PGIDs.
    if allow_pgrp_signal {
        let mut pgrps_to_signal: BTreeSet<u32> = tracked_pgrps
            .iter()
            .copied()
            .filter(|&pg| pg > 1 && Some(pg) != self_pgrp && !protected.contains(&pg))
            .collect();
        if root_pid > 1
            && !protected.contains(&root_pid)
            && let Ok(raw) = fs::read_to_string(format!("/proc/{root_pid}/stat"))
            && let Some(row) = parse_proc_stat(&raw)
            && row.pgrp == root_pid
            && self_pgrp != Some(root_pid)
        {
            pgrps_to_signal.insert(root_pid);
        }
        for pg in pgrps_to_signal {
            let _ = Command::new("kill")
                .args(["-s", signal_name, "--", &format!("-{pg}")])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status();
        }
    }

    if !targets.is_empty() {
        let mut args = Vec::with_capacity(targets.len() + 3);
        args.push("-s".to_string());
        args.push(signal_name.to_string());
        args.push("--".to_string());
        for pid in targets {
            args.push(pid.to_string());
        }
        let _ = Command::new("kill")
            .args(&args)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

/// Reads real cgroup v2 counters from `cgroup_dir`.
pub fn read_cgroup_counters(cgroup_dir: &Path) -> Result<CgroupCounters, MiningError> {
    if !cgroup_dir.exists() {
        return Err(MiningError::ProcessControlFailed(format!(
            "cgroup directory '{}' does not exist",
            cgroup_dir.display()
        )));
    }
    let mut out = CgroupCounters::default();

    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("cpu.stat")) {
        for line in raw.lines() {
            let mut parts = line.split_whitespace();
            if let (Some(k), Some(v)) = (parts.next(), parts.next())
                && let Ok(n) = v.parse::<u64>()
            {
                match k {
                    "usage_usec" => out.cpu_usage_us = n,
                    "user_usec" => out.cpu_user_us = n,
                    "system_usec" => out.cpu_system_us = n,
                    "nr_periods" => out.nr_periods = n,
                    "nr_throttled" => out.nr_throttled = n,
                    "throttled_usec" => out.throttled_us = n,
                    "nr_bursts" => out.nr_bursts = n,
                    "burst_usec" => out.burst_us = n,
                    _ => {}
                }
            }
        }
    }

    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("cpu.max")) {
        let mut parts = raw.split_whitespace();
        if let (Some(q), Some(p)) = (parts.next(), parts.next()) {
            out.cpu_quota_us = q.parse::<u64>().ok();
            out.cpu_period_us = p.parse::<u64>().ok();
        }
    }

    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("memory.current")) {
        out.memory_current_bytes = raw.trim().parse::<u64>().unwrap_or(0);
    }
    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("memory.peak")) {
        out.memory_peak_bytes = raw
            .trim()
            .parse::<u64>()
            .unwrap_or(out.memory_current_bytes);
    } else {
        out.memory_peak_bytes = out.memory_current_bytes;
    }
    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("memory.max")) {
        out.memory_max_bytes = raw.trim().parse::<u64>().ok();
    }
    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("memory.events")) {
        for line in raw.lines() {
            let mut parts = line.split_whitespace();
            if let (Some(k), Some(v)) = (parts.next(), parts.next())
                && let Ok(n) = v.parse::<u64>()
            {
                match k {
                    "oom" => out.memory_oom_events = n,
                    "oom_kill" => out.memory_oom_kill_events = n,
                    _ => {}
                }
            }
        }
    }

    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("pids.current")) {
        out.pids_current = raw.trim().parse::<u64>().unwrap_or(0);
    }
    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("pids.peak")) {
        out.pids_peak = raw.trim().parse::<u64>().unwrap_or(out.pids_current);
    } else {
        out.pids_peak = out.pids_current;
    }
    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("pids.max")) {
        out.pids_max = raw.trim().parse::<u64>().ok();
    }

    if let Ok(raw) = fs::read_to_string(cgroup_dir.join("cgroup.events")) {
        for line in raw.lines() {
            let mut parts = line.split_whitespace();
            if let (Some(k), Some(v)) = (parts.next(), parts.next()) {
                match k {
                    "frozen" => out.frozen = v == "1",
                    "populated" => out.populated = v == "1",
                    _ => {}
                }
            }
        }
    }

    Ok(out)
}

#[derive(Debug, Clone, Copy)]
struct ProcStatRow {
    state: char,
    ppid: u32,
    pgrp: u32,
    sid: u32,
    utime_ticks: u64,
    stime_ticks: u64,
    cutime_ticks: u64,
    cstime_ticks: u64,
}

fn parse_proc_stat(raw: &str) -> Option<ProcStatRow> {
    let rparen = raw.rfind(')')?;
    let after = raw.get(rparen + 2..)?;
    let fields: Vec<&str> = after.split_whitespace().collect();
    // After ") ", field[0] is state (field 3), field[1] is ppid (field 4),
    // field[2] is pgrp (field 5), field[3] is session/sid (field 6),
    // field[11] is utime (field 14), field[12] is stime (field 15),
    // field[13] is cutime (field 16), field[14] is cstime (field 17).
    if fields.len() < 15 {
        return None;
    }
    Some(ProcStatRow {
        state: fields[0].chars().next().unwrap_or('?'),
        ppid: fields[1].parse().ok()?,
        pgrp: fields[2].parse().ok()?,
        sid: fields[3].parse().ok()?,
        utime_ticks: fields[11].parse().ok()?,
        stime_ticks: fields[12].parse().ok()?,
        cutime_ticks: fields[13].parse().ok()?,
        cstime_ticks: fields[14].parse().ok()?,
    })
}

fn scan_proc_table() -> (BTreeMap<u32, ProcStatRow>, BTreeMap<u32, Vec<u32>>) {
    let mut rows: BTreeMap<u32, ProcStatRow> = BTreeMap::new();
    let mut children_by_ppid: BTreeMap<u32, Vec<u32>> = BTreeMap::new();

    if let Ok(entries) = fs::read_dir("/proc") {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            let Ok(pid) = name_str.parse::<u32>() else {
                continue;
            };
            let stat_path = entry.path().join("stat");
            if let Ok(raw) = fs::read_to_string(&stat_path)
                && let Some(row) = parse_proc_stat(&raw)
            {
                children_by_ppid.entry(row.ppid).or_default().push(pid);
                rows.insert(pid, row);
            }
        }
    }
    (rows, children_by_ppid)
}

fn collect_tree_pids(
    rows: &BTreeMap<u32, ProcStatRow>,
    children_by_ppid: &BTreeMap<u32, Vec<u32>>,
    root_pid: u32,
    extra_pids: &[u32],
    tracked_pgrps: &BTreeSet<u32>,
    tracked_sids: &BTreeSet<u32>,
) -> (BTreeSet<u32>, BTreeSet<u32>, BTreeSet<u32>) {
    let (protected, self_pgrp, self_sid) = self_and_ancestor_pids();
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<u32> = Vec::new();
    if rows.contains_key(&root_pid) {
        stack.push(root_pid);
    }
    for &p in extra_pids {
        if rows.contains_key(&p) {
            stack.push(p);
        }
    }
    // Include any peers sharing root_pid's process group when root_pid is its own pgrp leader,
    // or any PIDs matching isolated tracked pgrps/sids from previously spawned children.
    if let Some(root_row) = rows.get(&root_pid)
        && root_row.pgrp == root_pid
        && Some(root_pid) != self_pgrp
    {
        for (&pid, row) in rows {
            if row.pgrp == root_pid {
                stack.push(pid);
            }
        }
    }
    if !tracked_pgrps.is_empty() || !tracked_sids.is_empty() {
        for (&pid, row) in rows {
            if (tracked_pgrps.contains(&row.pgrp) || tracked_sids.contains(&row.sid))
                && !protected.contains(&pid)
            {
                stack.push(pid);
            }
        }
    }

    while let Some(pid) = stack.pop() {
        if visited.insert(pid)
            && let Some(kids) = children_by_ppid.get(&pid)
        {
            for &kid in kids {
                stack.push(kid);
            }
        }
    }

    let mut discovered_pgrps = BTreeSet::new();
    let mut discovered_sids = BTreeSet::new();
    for &pid in &visited {
        if let Some(row) = rows.get(&pid) {
            if row.pgrp > 1 && Some(row.pgrp) != self_pgrp && !protected.contains(&row.pgrp) {
                discovered_pgrps.insert(row.pgrp);
            }
            if row.sid > 1 && Some(row.sid) != self_sid && !protected.contains(&row.sid) {
                discovered_sids.insert(row.sid);
            }
        }
    }
    (visited, discovered_pgrps, discovered_sids)
}

fn live_descendant_pids_internal(
    root_pid: u32,
    extra_pids: &[u32],
    tracked_pgrps: &BTreeSet<u32>,
    tracked_sids: &BTreeSet<u32>,
) -> (Vec<u32>, BTreeSet<u32>, BTreeSet<u32>) {
    let (rows, children_by_ppid) = scan_proc_table();
    let (visited, pgrps, sids) = collect_tree_pids(
        &rows,
        &children_by_ppid,
        root_pid,
        extra_pids,
        tracked_pgrps,
        tracked_sids,
    );
    let live = visited
        .into_iter()
        .filter(|pid| {
            rows.get(pid)
                .is_some_and(|r| !matches!(r.state, 'Z' | 'X' | 'x'))
        })
        .collect();
    (live, pgrps, sids)
}

/// Samples `/proc/<pid>/stat`, `/proc/<pid>/task/*/stat`, `/proc/<pid>/status` (`VmRSS`),
/// and `/proc/<pid>/io` across the entire process tree rooted at `root_pid` (plus `extra_pids`).
pub fn sample_descendant_tree_proc(
    root_pid: u32,
    extra_pids: &[u32],
    clk_tck_hz: u64,
) -> ProcTreeMetrics {
    let empty = BTreeSet::new();
    sample_descendant_tree_proc_internal(root_pid, extra_pids, &empty, &empty, clk_tck_hz).0
}

fn sample_descendant_tree_proc_internal(
    root_pid: u32,
    extra_pids: &[u32],
    tracked_pgrps: &BTreeSet<u32>,
    tracked_sids: &BTreeSet<u32>,
    clk_tck_hz: u64,
) -> (ProcTreeMetrics, BTreeSet<u32>, BTreeSet<u32>) {
    let clk_tck = clk_tck_hz.max(1);
    let (rows, children_by_ppid) = scan_proc_table();
    let (visited, discovered_pgrps, discovered_sids) = collect_tree_pids(
        &rows,
        &children_by_ppid,
        root_pid,
        extra_pids,
        tracked_pgrps,
        tracked_sids,
    );

    let mut total_ticks: u128 = 0;
    let mut thread_count: usize = 0;
    let mut rss_bytes: u64 = 0;
    let mut io_read_bytes: u64 = 0;
    let mut io_write_bytes: u64 = 0;

    for &pid in &visited {
        // Sum per-thread `/proc/<pid>/task/*/stat` for exact multi-threaded CPU metering.
        let task_dir = PathBuf::from(format!("/proc/{pid}/task"));
        let mut saw_task = false;
        if let Ok(tasks) = fs::read_dir(&task_dir) {
            for t in tasks.flatten() {
                if let Ok(raw) = fs::read_to_string(t.path().join("stat"))
                    && let Some(trow) = parse_proc_stat(&raw)
                {
                    saw_task = true;
                    thread_count += 1;
                    total_ticks = total_ticks
                        .saturating_add(u128::from(trow.utime_ticks))
                        .saturating_add(u128::from(trow.stime_ticks));
                }
            }
        }
        if let Some(row) = rows.get(&pid) {
            if !saw_task {
                thread_count += 1;
                total_ticks = total_ticks
                    .saturating_add(u128::from(row.utime_ticks))
                    .saturating_add(u128::from(row.stime_ticks));
            }
            // Add reaped child CPU ticks so short-lived exited descendants are never dropped.
            total_ticks = total_ticks
                .saturating_add(u128::from(row.cutime_ticks))
                .saturating_add(u128::from(row.cstime_ticks));
        }

        if let Ok(status_raw) = fs::read_to_string(format!("/proc/{pid}/status")) {
            for line in status_raw.lines() {
                if let Some(rest) = line.strip_prefix("VmRSS:")
                    && let Some(kib) = rest
                        .split_whitespace()
                        .next()
                        .and_then(|s| s.parse::<u64>().ok())
                {
                    rss_bytes = rss_bytes.saturating_add(kib.saturating_mul(1024));
                }
            }
        }

        if let Ok(io_raw) = fs::read_to_string(format!("/proc/{pid}/io")) {
            for line in io_raw.lines() {
                if let Some(rest) = line.strip_prefix("read_bytes:")
                    && let Ok(v) = rest.trim().parse::<u64>()
                {
                    io_read_bytes = io_read_bytes.saturating_add(v);
                } else if let Some(rest) = line.strip_prefix("write_bytes:")
                    && let Ok(v) = rest.trim().parse::<u64>()
                {
                    io_write_bytes = io_write_bytes.saturating_add(v);
                }
            }
        }
    }

    let cpu_time_us = u64::try_from((total_ticks.saturating_mul(1_000_000)) / u128::from(clk_tck))
        .unwrap_or(u64::MAX);

    (
        ProcTreeMetrics {
            process_count: visited.len(),
            pids: visited.into_iter().collect(),
            thread_count,
            cpu_time_us,
            rss_bytes,
            io_read_bytes,
            io_write_bytes,
        },
        discovered_pgrps,
        discovered_sids,
    )
}

#[cfg(test)]
mod tests {
    use super::format_systemd_cpu_quota_pct;

    #[test]
    fn systemd_cpu_quota_pct_floor_rounds_never_above_ceiling() {
        assert_eq!(format_systemd_cpu_quota_pct(40_000, 100_000), "40.00%");
        assert_eq!(format_systemd_cpu_quota_pct(3_333, 100_000), "3.33%");
        assert_eq!(format_systemd_cpu_quota_pct(3_339, 100_000), "3.33%");
        assert_eq!(format_systemd_cpu_quota_pct(1, 10_000_000), "0.01%");
        assert_eq!(format_systemd_cpu_quota_pct(0, 100_000), "0.01%");
    }
}
