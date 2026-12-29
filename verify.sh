#!/usr/bin/env bash
# End-to-end live verification suite for Wrela's canonical toolchain:
#   - roundtrip      (roundtrip-parity, canonical-admit, certified-elab):
#       Dynamic Lean.collectAxioms audit across WrelaCore.Grammar,
#       WrelaCore.Core.Canonical, and WrelaCore.Core.ElaborationWitness;
#       WrelaCI.Roundtrip differential parity against Tier 0A canon_roundtrip;
#       live 6-kernel canonical RV64 admission + 14 adversarial rejections;
#       live 6-kernel certified elaboration + 9 adversarial rejections.
#   - core-distilled (lean-core-oracle, workspace-ci, canonical-stdlib, corpus-distilled):
#       WrelaCore/WrelaTargets/WrelaCI/rv64_diff_runner build + WrelaCI.All
#       axiom audit + 89-op RV64IM+Zbb+RVV+A+Zkr QEMU differential oracle;
#       Rust workspace clippy (-D warnings) + full workspace tests + Z3 Intent
#       Engine self-test; kernel-id/capabilities/check-spec/expand, curated
#       6-package stdlib install & resolve, live canonical admission into fresh
#       .cas/, pure-verified layout, and tamper/recovery defense; full 14-target
#       canonical RV64IM corpus (13 live 6-kernel admissions + 1 refutation).
#   - runtime        (runtime-core):
#       Tier 1 wrela-serve-core, OS-isolated sidecars (wrela-telemetryd,
#       wrela-shadowd, wrela-adapterd), wrela-dst, and wrela-obs verification
#       (secret isolation, outbox durability, telemetry guards, extern-sim DST).
#   - targets        (baremetal-qemu, sechw-uc-nvme, exotic-targets):
#       Live bare-metal qemu-system-riscv64 -machine virt OS boot + Sv39/DMA
#       proof; SecHw/UC/NVMe 18-kernel suite + Ising p-bit sampler; exotic
#       substrates 42-kernel proof + cheat suite.
#   - wasm           (wasm-diff-oracle, wasm-target-smoke):
#       Tier 0B WrelaTargets.Isa.Wasm (`wasm_int`) build + dynamic
#       Lean.collectAxioms audit across all constants + 4-engine differential
#       oracle (Lean wasm_diff_runner, W3C wasm, wasmtime, node);
#       Tier 0B WrelaTargets.Isa.WasmTarget + live 6/6 sandboxed smoke &
#       frame-adapter admission, isolated CAS execution, negative gates &
#       authenticated `.olean` tamper isolation.
#   - wasm-simd      (wasm-simd-oracle):
#       Tier 0B WrelaTargets.Isa.WasmSimd & WasmSimdTarget (`wasm_simd128`)
#       conservative extension build + dynamic Lean.collectAxioms audit +
#       4-engine SIMD differential oracle + live 6/6 sandboxed scalar & SIMD
#       admissions for dot_product_u16 and feature_mask_batch_u32 + negative,
#       capability-selection, and target-isolation gates.
#   - ir             (ir-rv64-pipeline, ir-wasm-pipeline, program-family):
#       Shared untrusted IR (`WrelaIR`, `WrelaIRSpecLib`) + reusable RV64IM
#       lowering (`WrelaIRToRv64`) & Wasm lowering (`WrelaIRToWasm`), dynamic
#       Lean.collectAxioms audit across all IR modules and app fixtures, 3-way
#       Lean/RV64/QEMU and 4-engine Lean/W3C/Wasmtime/Node 81-step cross-ISA
#       parity, live 6-kernel prooflib + 4 IR-backed RV64 and 4 IR-backed
#       wasm_int admissions under byte-for-byte identical BehaviorIds
#       (including dual `seats_bitset` & `seats_sorted_set` coexistence), live
#       negative rejections with 0 CAS leaks, post-IR-edit prooflib
#       immutability, measured proof-reuse & timing comparisons, and broad
#       7-family dual-target (RV64IM + wasm_int) 6-kernel admissions, 5-way
#       cross-ISA parity, admitted-object execution, and 4 negative security/
#       semantic gates.
#   - portability    (portability-gate):
#       Complete 2x2 `seats` matrix (`rv64im`/`wasm_int` x `bitset`/`sorted_set`)
#       + effectful `funded_ledger` live 6-kernel admissions, bidirectional
#       cross-target & cross-representation checkpoint interchange via real
#       `wrela-serve-core` and `wrela checkpoint`, pending-outbox crash-cut
#       recovery, interrupted-swap recovery, fail-closed security gates, and
#       1,000-tick per-target + mixed `--require-verified-binary` Cluster DST.
#   - scale          (scale-profiles):
#       Large-value profile proofs (`cas_seed/scale/ScaleProfileProof.lean`,
#       dynamic Lean.collectAxioms with 0 warnings), canonical spec verification
#       & live 6-kernel `rv64im_standard_16m` / `rv64im_bulk_64m` admissions,
#       1,280-word RV64 & 1 MiB 3-engine parity, hostile trampoline OOB defense,
#       and real Tier 1 `wrela-serve-core` 256 / 4,096 / 65,536 asymptotic
#       scaling gate (`<= 4.0x`) on both `rv64im` and `wasm_int`.
#   - time           (time-monitors):
#       Tier 0B WrelaTargets.Domains.ClockMonitor + WrelaCI.ClockMonitorTests
#       build & dynamic Lean.collectAxioms audit; Tier 1 clock/epoch policy,
#       restart-persistent bounded temporal monitor, checkpoint migration &
#       zero secret-leakage tests; live dual-target (`rv64im` + `wasm_int`)
#       15-scenario clock-fault matrix, paired 1,000-tick replays, memory vs
#       trace length bound check, and clock persistence overhead measurement.
#   - multicore      (multicore-gate):
#       Live Parallelism Gate matrix across verified wasm_int (W=1,2,4),
#       wasm_simd128 (W=1,2,4), and rv64im (W=1,2) in independent, partitioned
#       (disjoint owners + contended key serialization), and single-request
#       split-join modes, live SIMD hotpath verification, hard-minimum worker
#       rejection, unsupported-host scalar selection, and repeated seeded
#       1,000-tick multicore DST with worker turnover, storage faults, live
#       target/profile swaps, bounded-queue backpressure, and clock checks.
#   - shared-regions (shared-regions):
#       Tier 0B WrelaTargets.Isa.WasmSharedRegions & WasmSharedRegionsTarget +
#       WrelaCI.SharedRegionsTests dynamic Lean.collectAxioms audit; Tier 0A
#       MemoryMode::SharedRegions & execution-plan admission tests; live 6/6
#       sandboxed matrix admissions for all 4 variants under one BehaviorId;
#       all 9 negative gates (0 CAS leaks); Tier 1 isolated SharedRegionsRunner
#       execution, fault/cancel/64 MiB zero-scrub & auto fallback gate; live
#       16 MiB shared-input measurement gate across W=1,2,4 (private vs shared,
#       scalar vs SIMD).
#   - worker         (idempotent-worker):
#       Idempotent external worker (`specs/machines/rmq_pg_worker.wrela`) +
#       official `stdlib/{postgres,rabbitmq}.wrela`, dynamic Lean.collectAxioms
#       audit across logical model + RV64IM & Wasm proofs, live 6/6 sandboxed
#       dual-target admission (`rv64im` + `wasm_int` + `frame_adapter.wasm`) under
#       identical BehaviorId, live Tier 1 `wrela-serve-core` execution on both
#       targets + bidirectional pending-outbox cross-target swap + unprivileged
#       `wrela-adapterd` local sink boundary, DST fault replay, and live negative
#       admission rejections with 0 CAS leaks.
#   - lease          (lease-service):
#       Dual-target (`rv64im` + `wasm_int`) authoritative lease service witness:
#       dynamic Lean.collectAxioms audit across logical model + RV64 + Wasm
#       proof bundles, live 6/6 sandboxed dual-target admissions under identical
#       BehaviorId, live negative admission rejections with 0 CAS leaks, live
#       Tier 1 wrela-serve-core + ClockMonitor (exact expiry boundary, stalled
#       tick assumption separation, pending_response guard, SIGKILL recovery,
#       bidirectional rv64im <-> wasm_int checkpoint migration), and 1,000-tick
#       deterministic dual-target clock-fault replays with monitor memory and
#       service transaction latency metrics.
#
# Mandatory on every --suite invocation: `python3 scripts/check_tcb_boundaries.py --strict`.
#
# Usage:
#   ./verify.sh [--suite <roundtrip|core-distilled|core|runtime|targets|wasm|wasm-simd|ir|portability|scale|time|multicore|shared-regions|worker|lease|all>]
#               [--pillar <ID|ID,ID>] [--jobs <auto|N>] [--keep-cas]
#   ./verify.sh --fast [devloop options...]
#   ./verify.sh --changed [devloop options...]
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$SCRIPT_DIR"

# Fast inner devloop delegation (`./verify.sh --fast` / `./verify.sh --changed` / `--suite fast`)
if [[ "${1:-}" == "--fast" || "${1:-}" == "--changed" ]]; then
  shift
  exec bash "$REPO_ROOT/scripts/devloop.sh" "$@"
fi
if [[ "${1:-}" == "--suite" && "${2:-}" == "fast" ]] || [[ "${1:-}" == "--suite=fast" ]]; then
  exec bash "$REPO_ROOT/scripts/devloop.sh" --all-fast
fi

KEEP_CAS=0
SUITE="all"
PILLAR_SPEC=""
JOBS="auto"
JOBS_MODE="auto"
AUTO_CPUS=4
AUTO_AVAIL_GIB=16
PILLAR_TIMEOUT="${WRELA_PILLAR_TIMEOUT:-1500}"

compute_auto_jobs() {
  local cpus=4 avail_gib=16
  if command -v nproc >/dev/null 2>&1; then
    cpus="$(nproc 2>/dev/null || echo 4)"
  fi
  if [[ -r /proc/meminfo ]]; then
    local avail_kb total_kb
    avail_kb="$(awk '/^MemAvailable:/{print $2; exit}' /proc/meminfo 2>/dev/null || echo 0)"
    total_kb="$(awk '/^MemTotal:/{print $2; exit}' /proc/meminfo 2>/dev/null || echo 0)"
    if [[ "$avail_kb" =~ ^[0-9]+$ ]] && (( avail_kb > 0 )); then
      avail_gib=$(( avail_kb / 1048576 ))
    elif [[ "$total_kb" =~ ^[0-9]+$ ]] && (( total_kb > 0 )); then
      avail_gib=$(( total_kb / 1048576 ))
    fi
  fi
  AUTO_CPUS="$cpus"
  AUTO_AVAIL_GIB="$avail_gib"

  local by_cpu=$(( cpus / 2 ))
  local by_ram
  if (( avail_gib <= 18 )); then
    by_ram=$(( avail_gib / 5 ))
  else
    by_ram=$(( avail_gib / 3 ))
  fi
  (( by_cpu < 1 )) && by_cpu=1
  (( by_ram < 1 )) && by_ram=1
  local j="$by_cpu"
  (( by_ram < j )) && j="$by_ram"
  (( j > 24 )) && j=24
  if (( j < 2 && avail_gib >= 6 && cpus >= 2 )); then
    j=2
  fi
  JOBS="$j"
}

usage() {
  cat <<'EOF'
Usage: ./verify.sh [OPTIONS]

Options:
  --fast | --changed   Run fast inner edit-compile-test devloop (delegates to scripts/devloop.sh)
  --suite <SUITE>      Select verification suite (default: all):
                         all            Run all suites (roundtrip, core-distilled, runtime, targets, wasm, wasm-simd, ir, portability, scale, time, multicore, shared-regions, worker, lease)
                         roundtrip      roundtrip-parity, canonical-admit, certified-elab
                         core-distilled lean-core-oracle, workspace-ci, canonical-stdlib, corpus-distilled
                         core           Alias for core-distilled
                         runtime        runtime-core (wrela-serve-core, sidecars, dst, obs)
                         targets        baremetal-qemu, sechw-uc-nvme, exotic-targets
                         wasm           wasm-diff-oracle, wasm-target-smoke
                         wasm-simd      wasm-simd-oracle (WrelaTargets.Isa.WasmSimd + WasmSimdTarget + 4-engine SIMD oracle & live 6/6 admissions)
                         ir             ir-rv64-pipeline, ir-wasm-pipeline, program-family (shared IR + RV64 & Wasm lowerings + 7-family dual-target 6-kernel admissions)
                         portability    portability-gate (2x2 seats & funded_ledger interchange, pending-outbox recovery, 1000-tick multi-target DST)
                         scale          scale-profiles (large-value profiles, 1 MiB framing & 65K scaling gate)
                         time           time-monitors (ClockMonitor axioms + Tier 1 + dual-target 1,000-tick replays)
                         multicore      multicore-gate (live CPU overlap & SIMD hotpath matrix + repeated 1,000-tick multicore DST)
                         shared-regions shared-regions (Level 3 shared_regions proofs, 4-variant 6/6 matrix admissions, 9 negative gates & 16 MiB shared-input gate)
                         worker         idempotent-worker (dual-target RV64+Wasm admission, live serve-core swap & adapter)
                         lease          lease-service (dual-target 6-kernel RV64+Wasm lease service + live clock monitor)
  --pillar <ID|ID,ID>  Run specific comma-separated pillar IDs:
                         roundtrip-parity, canonical-admit, certified-elab,
                         lean-core-oracle, workspace-ci, canonical-stdlib,
                         corpus-distilled, runtime-core, baremetal-qemu,
                         sechw-uc-nvme, exotic-targets, wasm-diff-oracle,
                         wasm-target-smoke, wasm-simd-oracle, ir-rv64-pipeline,
                         ir-wasm-pipeline, program-family, portability-gate,
                         scale-profiles, time-monitors, multicore-gate,
                         shared-regions, idempotent-worker, lease-service
  --jobs <auto|N>            Bounded parallel concurrency for independent jobs (default: auto)
  --pillar-timeout <secs>    Per-pillar hard timeout in seconds (default: 1500; 0=none)
  --keep-cas                 Preserve temporary workspace and CAS after exit
  -h, --help                 Show this help
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --keep-cas)
      KEEP_CAS=1
      shift
      ;;
    --suite)
      [[ $# -ge 2 ]] || { echo "Missing value for --suite" >&2; exit 2; }
      SUITE="$2"
      shift 2
      ;;
    --suite=*)
      SUITE="${1#--suite=}"
      shift
      ;;
    --pillar)
      [[ $# -ge 2 ]] || { echo "Missing value for --pillar" >&2; exit 2; }
      if [[ -n "$PILLAR_SPEC" ]]; then
        PILLAR_SPEC="$PILLAR_SPEC,$2"
      else
        PILLAR_SPEC="$2"
      fi
      shift 2
      ;;
    --pillar=*)
      val="${1#--pillar=}"
      if [[ -n "$PILLAR_SPEC" ]]; then
        PILLAR_SPEC="$PILLAR_SPEC,$val"
      else
        PILLAR_SPEC="$val"
      fi
      shift
      ;;
    --jobs)
      [[ $# -ge 2 ]] || { echo "Missing value for --jobs" >&2; exit 2; }
      JOBS="$2"
      shift 2
      ;;
    --jobs=*)
      JOBS="${1#--jobs=}"
      shift
      ;;
    --pillar-timeout)
      [[ $# -ge 2 ]] || { echo "Missing value for --pillar-timeout" >&2; exit 2; }
      PILLAR_TIMEOUT="$2"
      shift 2
      ;;
    --pillar-timeout=*)
      PILLAR_TIMEOUT="${1#--pillar-timeout=}"
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

case "$SUITE" in
  all|roundtrip|core-distilled|core|runtime|targets|wasm|wasm-simd|ir|portability|scale|time|multicore|shared-regions|worker|lease) ;;
  *)
    echo "Invalid --suite '$SUITE' (expected roundtrip, core-distilled, core, runtime, targets, wasm, wasm-simd, ir, portability, scale, time, multicore, shared-regions, worker, lease, or all)" >&2
    exit 2
    ;;
esac

if [[ "$SUITE" == "core" ]]; then
  SUITE="core-distilled"
fi

if [[ "$JOBS" == "auto" ]]; then
  compute_auto_jobs
  JOBS_MODE="auto: ${AUTO_CPUS} vCPU, ${AUTO_AVAIL_GIB} GiB avail"
elif [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  JOBS_MODE="explicit"
else
  echo "Invalid --jobs '$JOBS' (expected 'auto' or positive integer >= 1)" >&2
  exit 2
fi

ALL_PILLAR_ORDER=(
  roundtrip-parity
  canonical-admit
  certified-elab
  lean-core-oracle
  workspace-ci
  canonical-stdlib
  corpus-distilled
  runtime-core
  baremetal-qemu
  sechw-uc-nvme
  exotic-targets
  wasm-diff-oracle
  wasm-target-smoke
  wasm-simd-oracle
  ir-rv64-pipeline
  ir-wasm-pipeline
  program-family
  portability-gate
  scale-profiles
  time-monitors
  multicore-gate
  shared-regions
  idempotent-worker
  lease-service
)

is_valid_pillar_id() {
  local id="$1"
  local cand
  for cand in "${ALL_PILLAR_ORDER[@]}"; do
    if [[ "$id" == "$cand" ]]; then
      return 0
    fi
  done
  return 1
}

declare -A RUN_PILLAR=()
if [[ -n "$PILLAR_SPEC" ]]; then
  IFS=',' read -ra _PIDS <<< "$PILLAR_SPEC"
  for p in "${_PIDS[@]}"; do
    p="${p// /}"
    if ! is_valid_pillar_id "$p"; then
      echo "Invalid --pillar ID '$p'" >&2
      exit 2
    fi
    RUN_PILLAR["$p"]=1
  done
else
  case "$SUITE" in
    all)
      for p in "${ALL_PILLAR_ORDER[@]}"; do RUN_PILLAR["$p"]=1; done
      ;;
    roundtrip)
      for p in roundtrip-parity canonical-admit certified-elab; do RUN_PILLAR["$p"]=1; done
      ;;
    core-distilled)
      for p in lean-core-oracle workspace-ci canonical-stdlib corpus-distilled; do RUN_PILLAR["$p"]=1; done
      ;;
    runtime)
      RUN_PILLAR["runtime-core"]=1
      ;;
    targets)
      for p in baremetal-qemu sechw-uc-nvme exotic-targets; do RUN_PILLAR["$p"]=1; done
      ;;
    wasm)
      for p in wasm-diff-oracle wasm-target-smoke; do RUN_PILLAR["$p"]=1; done
      ;;
    ir)
      for p in ir-rv64-pipeline ir-wasm-pipeline program-family; do RUN_PILLAR["$p"]=1; done
      ;;
    portability)
      RUN_PILLAR["portability-gate"]=1
      ;;
    scale)
      RUN_PILLAR["scale-profiles"]=1
      ;;
    wasm-simd)
      RUN_PILLAR["wasm-simd-oracle"]=1
      ;;
    time)
      RUN_PILLAR["time-monitors"]=1
      ;;
    multicore)
      RUN_PILLAR["multicore-gate"]=1
      ;;
    shared-regions)
      RUN_PILLAR["shared-regions"]=1
      ;;
    worker)
      RUN_PILLAR["idempotent-worker"]=1
      ;;
    lease)
      RUN_PILLAR["lease-service"]=1
      ;;
  esac
fi

should_run_pillar() {
  [[ -n "${RUN_PILLAR[$1]:-}" ]]
}

any_pillar_selected() {
  local id
  for id in "$@"; do
    if should_run_pillar "$id"; then
      return 0
    fi
  done
  return 1
}

cd "$REPO_ROOT"

VERIFY_TEST_TARGET_DIR="$REPO_ROOT/target/verify-tests"
VERIFY_TEST_OPT_LEVEL="${WRELA_VERIFY_TEST_OPT_LEVEL:-1}"

REPO_CAS_PREEXISTED=0
if [[ -e "$REPO_ROOT/.cas" ]]; then
  REPO_CAS_PREEXISTED=1
fi

GUARD="$REPO_ROOT/scripts/run_guarded.sh"
WORK_TMP="$(mktemp -d "${TMPDIR:-/tmp}/wrela_verify.XXXXXX")"
CAS="$WORK_TMP/cas_main"
STAGE="$WORK_TMP/stage"
JOB_LOGS="$WORK_TMP/job_logs"
TIMING_DIR="$WORK_TMP/timings"
PEAK_RAM_FILE="$WORK_TMP/peak_ram_kb"
mkdir -p "$STAGE" "$JOB_LOGS" "$TIMING_DIR"
echo 0 > "$PEAK_RAM_FILE"

RAM_SAMPLER_PID=""
if [[ -r /proc/meminfo ]]; then
  (
    peak=0
    while true; do
      used=$(awk '/^MemTotal:/{t=$2} /^MemAvailable:/{a=$2} END{if(t>a) print t-a; else print 0}' /proc/meminfo 2>/dev/null || echo 0)
      if [[ "$used" =~ ^[0-9]+$ ]] && (( used > peak )); then
        peak=$used
        printf '%s\n' "$peak" > "$PEAK_RAM_FILE"
      fi
      sleep 1
    done
  ) </dev/null >/dev/null 2>&1 &
  RAM_SAMPLER_PID=$!
fi

declare -a Q_PIDS=()
declare -a Q_LOGS=()
declare -a Q_LABELS=()
declare -a Q_ACTIVE_PIDS=()
declare -a Q_ACTIVE_SLOTS=()

kill_job_tree() {
  local pid="$1"
  [[ -n "$pid" ]] || return 0
  # Kill the entire process group if launched via setsid, plus direct child fallback.
  kill -TERM -- "-$pid" 2>/dev/null || kill -TERM "$pid" 2>/dev/null || true
}

cleanup() {
  local rc=$?
  local pid
  for pid in "${Q_ACTIVE_PIDS[@]:-}"; do
    kill_job_tree "$pid"
  done
  sleep 0.2
  for pid in "${Q_ACTIVE_PIDS[@]:-}"; do
    [[ -n "$pid" ]] && { kill -KILL -- "-$pid" 2>/dev/null || kill -KILL "$pid" 2>/dev/null || true; }
  done
  for pid in "${Q_ACTIVE_PIDS[@]:-}"; do
    [[ -n "$pid" ]] && wait "$pid" 2>/dev/null || true
  done
  if [[ -n "${RAM_SAMPLER_PID:-}" ]]; then
    kill "$RAM_SAMPLER_PID" 2>/dev/null || true
    wait "$RAM_SAMPLER_PID" 2>/dev/null || true
  fi
  if [[ "$KEEP_CAS" -eq 1 ]]; then
    echo ""
    echo "[verify] --keep-cas set; preserving workspace at: $WORK_TMP"
  else
    rm -rf "$WORK_TMP"
  fi
  exit "$rc"
}
trap cleanup EXIT INT TERM

WRELA="$REPO_ROOT/target/release/wrela"
WRELA_ADMIT="$REPO_ROOT/target/release/wrela-admit"
CHEATS_DIR="$REPO_ROOT/cas_seed/cheats"

START_ALL=$(date +%s)
JOB_SEQ=0
WRELA_BUILT=0
WRELA_CORE_BUILT=0
POOL_SECS=""

banner() {
  echo ""
  echo "========================================================================"
  echo "  $1"
  echo "========================================================================"
}

record_pillar() {
  local id="$1" suite="$2" title="$3" status="$4" secs="$5"
  printf '%s|%s|%s|%s|%s\n' "$id" "$suite" "$title" "$status" "$secs" > "$TIMING_DIR/${id}.rec"
}

reset_jobs() {
  Q_PIDS=()
  Q_LOGS=()
  Q_LABELS=()
  Q_ACTIVE_PIDS=()
  Q_ACTIVE_SLOTS=()
}

prune_active_jobs() {
  local next_pids=()
  local next_slots=()
  local i pid
  for i in "${!Q_ACTIVE_PIDS[@]}"; do
    pid="${Q_ACTIVE_PIDS[$i]}"
    if kill -0 "$pid" 2>/dev/null; then
      next_pids+=("$pid")
      next_slots+=("${Q_ACTIVE_SLOTS[$i]}")
    fi
  done
  Q_ACTIVE_PIDS=("${next_pids[@]}")
  Q_ACTIVE_SLOTS=("${next_slots[@]}")
}

active_slot_sum() {
  local sum=0 s
  for s in "${Q_ACTIVE_SLOTS[@]:-}"; do
    [[ -n "$s" ]] && sum=$((sum + s))
  done
  echo "$sum"
}

launch_job_slots() {
  local slots="$1"
  local label="$2"
  shift 2
  if (( slots > JOBS )); then slots="$JOBS"; fi
  if (( slots < 1 )); then slots=1; fi
  while true; do
    prune_active_jobs
    local used
    used=$(active_slot_sum)
    if (( used == 0 || used + slots <= JOBS )); then
      break
    fi
    wait -n 2>/dev/null || true
  done
  JOB_SEQ=$((JOB_SEQ + 1))
  local log="$JOB_LOGS/job_${JOB_SEQ}_${label}.log"
  if [[ "$PILLAR_TIMEOUT" =~ ^[1-9][0-9]*$ ]]; then
    (
      set -m
      ( "$@" ) </dev/null &
      local child=$!
      local wd_pid=""
      (
        sleep "$PILLAR_TIMEOUT" &
        local spid=$!
        trap 'kill "$spid" 2>/dev/null || true; exit 0' TERM INT EXIT
        wait "$spid" || exit 0
        echo "FAIL [watchdog] pillar '${label}' exceeded timeout (${PILLAR_TIMEOUT}s); terminating process group -${child}" >&2
        kill -TERM -- "-$child" 2>/dev/null || kill -TERM "$child" 2>/dev/null || true
        sleep 10
        kill -KILL -- "-$child" 2>/dev/null || kill -KILL "$child" 2>/dev/null || true
      ) </dev/null &
      wd_pid=$!
      trap 'kill -TERM "$wd_pid" 2>/dev/null || true; kill -TERM -- "-$child" 2>/dev/null || kill -TERM "$child" 2>/dev/null || true' INT TERM
      local rc=0
      wait "$child" || rc=$?
      kill -TERM "$wd_pid" 2>/dev/null || true
      wait "$wd_pid" 2>/dev/null || true
      exit "$rc"
    ) </dev/null >"$log" 2>&1 &
  else
    (
      "$@"
    ) </dev/null >"$log" 2>&1 &
  fi
  local pid=$!
  Q_PIDS+=("$pid")
  Q_LOGS+=("$log")
  Q_LABELS+=("$label")
  Q_ACTIVE_PIDS+=("$pid")
  Q_ACTIVE_SLOTS+=("$slots")
}

launch_job() {
  local label="$1"
  shift
  launch_job_slots 1 "$label" "$@"
}

wait_jobs() {
  local failed=0
  local i rc
  for i in "${!Q_PIDS[@]}"; do
    set +e
    wait "${Q_PIDS[$i]}"
    rc=$?
    set -e
    if [[ -s "${Q_LOGS[$i]}" ]]; then
      cat "${Q_LOGS[$i]}"
    fi
    if [[ "$rc" -ne 0 ]]; then
      echo "FAIL [parallel job '${Q_LABELS[$i]}'] exited with rc=$rc" >&2
      failed=1
    fi
  done
  reset_jobs
  if [[ "$failed" -ne 0 ]]; then
    exit 1
  fi
}

json_get() {
  python3 -c '
import json, sys
raw = sys.stdin.read()
assert raw.lstrip().startswith("{"), f"expected pure JSON starting with {{, got: {raw[:120]!r}"
data = json.loads(raw)
cur = data
for part in sys.argv[1].split("."):
    if part.isdigit():
        cur = cur[int(part)]
    else:
        cur = cur[part]
if isinstance(cur, (dict, list)):
    print(json.dumps(cur))
elif isinstance(cur, bool):
    print("true" if cur else "false")
elif cur is None:
    print("null")
else:
    print(cur)
' "$1"
}

assert_eq() {
  local label="$1" got="$2" want="$3"
  if [[ "$got" != "$want" ]]; then
    echo "FAIL [$label]: expected '$want', got '$got'" >&2
    exit 1
  fi
  echo "  OK  $label = $got"
}

assert_scratch_clean() {
  local label="$1"
  local target="${2:-$REPO_ROOT/.scratch}"
  if [[ -e "$target" ]]; then
    echo "FAIL [$label]: expected $target to be cleanly removed, but it still exists:" >&2
    ls -la "$target" >&2 || true
    exit 1
  fi
  echo "  OK  scratch cleanly absent ($label)"
}

assert_repo_cas_clean() {
  local label="$1"
  if [[ -e "$REPO_ROOT/.cas/unverified" ]]; then
    echo "FAIL [$label]: forbidden $REPO_ROOT/.cas/unverified directory exists!" >&2
    exit 1
  fi
  if [[ "$REPO_CAS_PREEXISTED" -eq 0 && -e "$REPO_ROOT/.cas" ]]; then
    echo "FAIL [$label]: unexpected repo-level $REPO_ROOT/.cas/ created during verify.sh!" >&2
    ls -la "$REPO_ROOT/.cas" >&2 || true
    exit 1
  fi
  if [[ -d "$REPO_ROOT/.cas" ]]; then
    python3 - "$REPO_ROOT/.cas" "$label" <<'PY'
import os, sys
cas_root, label = sys.argv[1], sys.argv[2]
allowed = {"lock", "objects", "receipts", "heads"}
extra = set(os.listdir(cas_root)) - allowed
if extra:
    raise SystemExit(f"FAIL [{label}]: stray unverified entries in repo .cas/: {sorted(extra)}")
PY
  fi
  echo "  OK  repo .cas/ hygiene clean ($label)"
}

assert_fails_matching() {
  local label="$1" pattern="$2"
  shift 2
  local out rc
  set +e
  out=$("$@" 2>&1)
  rc=$?
  set -e
  if [[ "$rc" -eq 0 ]]; then
    echo "FAIL [$label]: command unexpectedly SUCCEEDED!" >&2
    echo "$out" >&2
    exit 1
  fi
  if ! printf '%s\n' "$out" | grep -qiE "$pattern"; then
    echo "FAIL [$label]: failed (rc=$rc) but output did not match /$pattern/:" >&2
    echo "$out" >&2
    exit 1
  fi
  local match
  match=$(printf '%s\n' "$out" | grep -iE "$pattern" | head -n 1)
  echo "  OK  REJECTED [$label] (rc=$rc): $match"
}

run_cargo_test_env() {
  CARGO_TARGET_DIR="$VERIFY_TEST_TARGET_DIR" \
  CARGO_PROFILE_DEV_OPT_LEVEL="$VERIFY_TEST_OPT_LEVEL" \
  bash "$GUARD" "$@"
}

warm_tcb_olean_manifests() {
  local warm_dir="$STAGE/olean_warmup"
  mkdir -p "$warm_dir"
  local mod slug
  for mod in "$@"; do
    slug="${mod//./_}"
    printf 'import %s\ntheorem _wrela_warm : True := sorry\n' "$mod" > "$warm_dir/${slug}_ch.lean"
    printf 'import %s\ntheorem _wrela_warm : True := trivial\n' "$mod" > "$warm_dir/${slug}_sol.lean"
    "$WRELA_ADMIT" try-proof \
      --root "$REPO_ROOT" \
      --challenge-lean "$warm_dir/${slug}_ch.lean" \
      --solution-lean "$warm_dir/${slug}_sol.lean" \
      --json >/dev/null
  done
}

SELECTED_LIST=""
for _id in "${ALL_PILLAR_ORDER[@]}"; do
  if should_run_pillar "$_id"; then
    if [[ -n "$SELECTED_LIST" ]]; then SELECTED_LIST="$SELECTED_LIST,$_id"; else SELECTED_LIST="$_id"; fi
  fi
done
echo "[verify] suite=$SUITE jobs=$JOBS ($JOBS_MODE) pillars=$SELECTED_LIST"

# ===========================================================================
# MANDATORY PRE-GATE: Mechanical TCB Trust-Tier Boundary Firewall (--strict)
# ===========================================================================
T_TCB=$(date +%s)
banner "MANDATORY GATE: python3 scripts/check_tcb_boundaries.py --strict"
python3 scripts/check_tcb_boundaries.py --strict
TCB_SECS=$(( $(date +%s) - T_TCB ))
echo "  TCB boundary check (--strict) passed (${TCB_SECS}s)"

# ===========================================================================
# UPFRONT BUILD: Minimal Lean targets || Rust release + test binaries
#                + One-Time HMAC .olean Manifest Warmup
# ===========================================================================
T_BUILD=$(date +%s)

declare -a BUILD_LAKE_TARGETS=()
if any_pillar_selected roundtrip-parity canonical-admit certified-elab lean-core-oracle workspace-ci canonical-stdlib corpus-distilled baremetal-qemu sechw-uc-nvme exotic-targets wasm-target-smoke wasm-simd-oracle ir-rv64-pipeline ir-wasm-pipeline program-family portability-gate scale-profiles time-monitors multicore-gate shared-regions idempotent-worker lease-service; then
  BUILD_LAKE_TARGETS+=("WrelaCore")
fi
if any_pillar_selected lean-core-oracle baremetal-qemu sechw-uc-nvme exotic-targets; then
  BUILD_LAKE_TARGETS+=("WrelaTargets")
else
  if any_pillar_selected wasm-diff-oracle scale-profiles; then
    BUILD_LAKE_TARGETS+=("WrelaTargets.Isa.Wasm")
  fi
  if any_pillar_selected wasm-target-smoke; then
    BUILD_LAKE_TARGETS+=("WrelaTargets.Isa.Wasm" "WrelaTargets.Isa.WasmTarget" "WrelaCI.WasmTargetTests")
  fi
  if any_pillar_selected ir-wasm-pipeline program-family portability-gate idempotent-worker lease-service; then
    BUILD_LAKE_TARGETS+=("WrelaTargets.Isa.Wasm" "WrelaTargets.Isa.WasmTarget")
  fi
  if any_pillar_selected wasm-simd-oracle multicore-gate; then
    BUILD_LAKE_TARGETS+=("WrelaTargets.Isa.Wasm" "WrelaTargets.Isa.WasmTarget" "WrelaTargets.Isa.WasmSeqTarget" "WrelaTargets.Isa.WasmSimd" "WrelaTargets.Isa.WasmSimdTarget")
  fi
  if any_pillar_selected shared-regions; then
    BUILD_LAKE_TARGETS+=("WrelaTargets.Isa.Wasm" "WrelaTargets.Isa.WasmTarget" "WrelaTargets.Isa.WasmSeqTarget" "WrelaTargets.Isa.WasmSimd" "WrelaTargets.Isa.WasmSimdTarget" "WrelaTargets.Isa.WasmSharedRegions" "WrelaTargets.Isa.WasmSharedRegionsTarget" "WrelaCI.SharedRegionsTests")
  fi
fi
if any_pillar_selected time-monitors; then
  BUILD_LAKE_TARGETS+=("WrelaTargets.Domains.ClockMonitor" "WrelaCI.ClockMonitorTests")
elif any_pillar_selected lease-service; then
  BUILD_LAKE_TARGETS+=("WrelaTargets.Domains.ClockMonitor")
fi
if any_pillar_selected roundtrip-parity lean-core-oracle; then
  BUILD_LAKE_TARGETS+=("WrelaCI")
fi
if any_pillar_selected lean-core-oracle portability-gate; then
  BUILD_LAKE_TARGETS+=("rv64_diff_runner")
fi
if any_pillar_selected wasm-diff-oracle wasm-simd-oracle ir-wasm-pipeline program-family portability-gate; then
  BUILD_LAKE_TARGETS+=("wasm_diff_runner")
fi
if any_pillar_selected wasm-simd-oracle; then
  BUILD_LAKE_TARGETS+=("wasm_simd_diff_runner")
fi

NEED_RELEASE_BINS=0
if any_pillar_selected roundtrip-parity canonical-admit certified-elab workspace-ci canonical-stdlib corpus-distilled runtime-core wasm-target-smoke wasm-simd-oracle ir-rv64-pipeline ir-wasm-pipeline program-family portability-gate scale-profiles time-monitors shared-regions idempotent-worker lease-service; then
  NEED_RELEASE_BINS=1
fi

NEED_TEST_PREP=0
if any_pillar_selected roundtrip-parity workspace-ci runtime-core time-monitors multicore-gate shared-regions; then
  NEED_TEST_PREP=1
fi

run_upfront_rust_prep() {
  if (( NEED_RELEASE_BINS == 1 )); then
    bash "$GUARD" cargo build --release --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
  fi
  if (( NEED_TEST_PREP == 1 )); then
    if should_run_pillar "workspace-ci"; then
      run_cargo_test_env cargo clippy --workspace --all-targets -- -D warnings
      touch "$STAGE/clippy_done"
      run_cargo_test_env cargo build --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
      if command -v cargo-nextest >/dev/null 2>&1; then
        run_cargo_test_env cargo nextest run --workspace --no-run
      else
        run_cargo_test_env cargo test --workspace --no-run
      fi
    else
      if should_run_pillar "roundtrip-parity"; then
        run_cargo_test_env cargo build --bin wrela --bin wrela-admit
        if command -v cargo-nextest >/dev/null 2>&1; then
          run_cargo_test_env cargo nextest run -p wrela-admit --test canon_roundtrip_tests --no-run
          run_cargo_test_env cargo nextest run -p wrela-cli --test canonical_admission_tests --test certified_elab_tests --no-run
        else
          run_cargo_test_env cargo test -p wrela-admit --test canon_roundtrip_tests --no-run
          run_cargo_test_env cargo test -p wrela-cli --test canonical_admission_tests --test certified_elab_tests --no-run
        fi
      fi
      if should_run_pillar "runtime-core"; then
        run_cargo_test_env cargo build --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
      fi
      if should_run_pillar "time-monitors"; then
        run_cargo_test_env cargo test -p wrela-serve-core --test clock_monitor_tests --no-run
        run_cargo_test_env cargo test -p wrela-dst --test clock_replay_tests --no-run
      fi
      if should_run_pillar "multicore-gate"; then
        run_cargo_test_env cargo test -p wrela-dst --test multicore_dst_tests --no-run
      fi
      if should_run_pillar "shared-regions"; then
        run_cargo_test_env cargo test -p wrela-admit --test shared_regions_admission_tests --test target_selection_tests --no-run
        run_cargo_test_env cargo test -p wrela-serve-core --test shared_regions_tests --no-run
      fi
    fi
  fi
}

if (( ${#BUILD_LAKE_TARGETS[@]} > 0 || NEED_RELEASE_BINS == 1 || NEED_TEST_PREP == 1 )); then
  banner "UPFRONT BUILD: (${BUILD_LAKE_TARGETS[*]:-none}) || Rust release/clippy/tests (guarded)"
  if (( ${#BUILD_LAKE_TARGETS[@]} > 0 && (NEED_RELEASE_BINS == 1 || NEED_TEST_PREP == 1) && JOBS >= 2 )); then
    reset_jobs
    launch_job "lake_build" bash "$GUARD" lake build "${BUILD_LAKE_TARGETS[@]}"
    launch_job "rust_prep"  run_upfront_rust_prep
    wait_jobs
  else
    if (( ${#BUILD_LAKE_TARGETS[@]} > 0 )); then
      bash "$GUARD" lake build "${BUILD_LAKE_TARGETS[@]}"
    fi
    if (( NEED_RELEASE_BINS == 1 || NEED_TEST_PREP == 1 )); then
      run_upfront_rust_prep
    fi
  fi
  if (( ${#BUILD_LAKE_TARGETS[@]} > 0 )); then WRELA_CORE_BUILT=1; fi
  if (( NEED_RELEASE_BINS == 1 )); then WRELA_BUILT=1; fi
fi

# Authenticate Tier 0A HMAC .olean manifests ONCE sequentially before parallel jobs launch.
# Note: all WrelaCore.* modules share one OleanTarget::Core manifest (1 tiny Defaults warmup
# suffices), and WrelaTargets cones are deduplicated so each distinct cone is warmed at most once!
if (( WRELA_BUILT == 1 )) && any_pillar_selected roundtrip-parity canonical-admit certified-elab workspace-ci canonical-stdlib corpus-distilled wasm-target-smoke wasm-simd-oracle ir-rv64-pipeline ir-wasm-pipeline program-family portability-gate scale-profiles time-monitors shared-regions idempotent-worker lease-service; then
  T_WARM=$(date +%s)
  _WARM_MODS=("WrelaCore.Constitution.Defaults")
  if any_pillar_selected wasm-target-smoke ir-wasm-pipeline program-family portability-gate idempotent-worker lease-service; then
    _WARM_MODS+=("WrelaTargets.Isa.WasmTarget")
  fi
  if any_pillar_selected wasm-simd-oracle; then
    _WARM_MODS+=("WrelaTargets.Isa.WasmSimdTarget")
  fi
  if any_pillar_selected shared-regions; then
    _WARM_MODS+=("WrelaTargets.Isa.WasmSharedRegionsTarget")
  fi
  warm_tcb_olean_manifests "${_WARM_MODS[@]}"
  if (( ${#BUILD_LAKE_TARGETS[@]} > 0 )); then
    bash "$GUARD" lake build "${BUILD_LAKE_TARGETS[@]}" >/dev/null
  fi
  echo "  OK  TCB HMAC .olean manifests authenticated upfront (${#_WARM_MODS[@]} unique cones, $(( $(date +%s) - T_WARM ))s)"
fi

if (( ${#BUILD_LAKE_TARGETS[@]} > 0 )); then
  export WRELA_SKIP_LAKE_BUILD=1
fi
echo "  Upfront build complete ($(( $(date +%s) - T_BUILD ))s)"

# ===========================================================================
# PILLAR IMPLEMENTATIONS
# ===========================================================================

run_roundtrip_parity_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR roundtrip-parity: Dynamic Lean.collectAxioms + WrelaCI.Roundtrip + Tier 0A canon_roundtrip"

  local dyn_axiom_file="$STAGE/roundtrip_dynamic_axioms.lean"
  cat > "$dyn_axiom_file" <<'LEAN'
import Lean
import WrelaCore.Grammar
import WrelaCore.Core.Canonical
import WrelaCore.Core.ElaborationWitness

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  for modName in [`WrelaCore.Grammar, `WrelaCore.Core.Canonical, `WrelaCore.Core.ElaborationWitness] do
    let some idx := env.getModuleIdx? modName
      | throwError "module not found: {modName}"
    let constNames := env.header.moduleData[idx.toNat]!.constNames
    let mut total := 0
    let mut thmCount := 0
    let mut bad : List (Name × List Name) := []
    for c in constNames do
      total := total + 1
      if let some (.thmInfo _) := env.find? c then
        thmCount := thmCount + 1
      let axioms ← Lean.collectAxioms c
      let extra := axioms.toList.filter (fun a => !(allowed.contains a))
      if !extra.isEmpty then
        bad := (c, extra) :: bad
    if !bad.isEmpty then
      throwError "FORBIDDEN AXIOMS in {modName}: {bad}"
    IO.println s!"DYNAMIC_AXIOM_AUDIT_OK module={modName} constants={total} theorems={thmCount} forbidden=0"
LEAN

  local rt_fixtures="$STAGE/roundtrip_fixtures"
  rm -rf "$rt_fixtures"
  mkdir -p "$rt_fixtures"

  local ax_log="$STAGE/roundtrip_axiom.log"
  (
    local dyn_out
    dyn_out=$(bash "$GUARD" lake env lean "$dyn_axiom_file" 2>&1)
    printf '%s\n' "$dyn_out"
    python3 - "$dyn_out" \
      "$REPO_ROOT/lean/core/WrelaCore/Grammar.lean" \
      "$REPO_ROOT/lean/core/WrelaCore/Core/Canonical.lean" \
      "$REPO_ROOT/lean/core/WrelaCore/Core/ElaborationWitness.lean" <<'PY'
import re, sys
from pathlib import Path

out = sys.argv[1]
if re.search(r"(?m)^warning:", out):
    raise SystemExit(f"FAIL: Lean emitted warning during dynamic axiom audit:\n{out}")
for mod in ("WrelaCore.Grammar", "WrelaCore.Core.Canonical", "WrelaCore.Core.ElaborationWitness"):
    if f"DYNAMIC_AXIOM_AUDIT_OK module={mod} " not in out:
        raise SystemExit(f"FAIL: missing DYNAMIC_AXIOM_AUDIT_OK for {mod}:\n{out}")

sys.path.insert(0, str(Path(sys.argv[2]).parents[3] / "scripts"))
import audit_tcb_defs
bad_re = re.compile(r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b")
for lp in map(Path, sys.argv[2:]):
    code = audit_tcb_defs.strip_lean_comments(lp.read_text(encoding="utf-8"), strip_strings=True)
    hits = [
        m.group(0)
        for m in bad_re.finditer(code)
        if not ((m.start() > 0 and code[m.start() - 1] == "'") or (m.end() < len(code) and code[m.end()] == "'"))
    ]
    if hits:
        raise SystemExit(f"FAIL: forbidden Lean keywords in {lp.name}: {sorted(set(hits))}")
print("  OK  Grammar.lean, Canonical.lean & ElaborationWitness.lean: dynamic collectAxioms clean + 0 forbidden keywords")
PY
  ) >"$ax_log" 2>&1 &
  local pid_ax=$!

  if command -v cargo-nextest >/dev/null 2>&1; then
    WRELA_ROUNDTRIP_FIXTURES="$rt_fixtures" run_cargo_test_env cargo nextest run -p wrela-admit --test canon_roundtrip_tests --no-fail-fast
    run_cargo_test_env cargo nextest run -p wrela-cli --test canonical_admission_tests --test certified_elab_tests --no-fail-fast
  else
    local rt_threads=$(( JOBS >= 3 ? 4 : 2 ))
    WRELA_ROUNDTRIP_FIXTURES="$rt_fixtures" RUST_TEST_THREADS="$rt_threads" run_cargo_test_env cargo test -p wrela-admit --test canon_roundtrip_tests
    RUST_TEST_THREADS="$rt_threads" run_cargo_test_env cargo test -p wrela-cli --test canonical_admission_tests --test certified_elab_tests
  fi

  local ax_rc=0
  wait "$pid_ax" || ax_rc=$?
  cat "$ax_log"
  if (( ax_rc != 0 )); then
    exit "$ax_rc"
  fi

  local rt_lean_out
  rt_lean_out=$(bash "$GUARD" lake env lean --run "$REPO_ROOT/lean/ci/WrelaCI/Roundtrip.lean" "$rt_fixtures")
  printf '%s\n' "$rt_lean_out"
  python3 - "$rt_lean_out" <<'PY'
import re, sys
out = sys.argv[1]
m = re.search(r"Lean WrelaRoundtripBundle:\s*(\d+)\s+accepted,\s*(\d+)\s+mutations rejected", out)
if not m:
    raise SystemExit(f"FAIL [roundtrip-parity]: could not parse WrelaCI.Roundtrip output:\n{out}")
acc, rej = int(m.group(1)), int(m.group(2))
if acc < 5 or rej < 60:
    raise SystemExit(f"FAIL [roundtrip-parity]: expected >=5 accepted and >=60 mutations rejected, got {acc} accepted, {rej} rejected")
print(f"  OK  WrelaCI.Roundtrip differential corpus verified ({acc} accepted, {rej} mutations rejected)")
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "roundtrip-parity" "roundtrip" "Dynamic collectAxioms + WrelaCI.Roundtrip + canon_rt" "PASS" "$secs"
  echo "  Pillar roundtrip-parity complete (${secs}s)"
}

run_canonical_admit_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR canonical-admit: Live 6-Kernel Canonical RV64 Admissions + 14 Adversarial Rejections"
  python3 "$REPO_ROOT/scripts/verify_canonical_admit.py" \
    --root "$REPO_ROOT" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "canonical-admit" "roundtrip" "Canonical 6-kernel RV64 admit + 14 rejections" "PASS" "$secs"
  echo "  Pillar canonical-admit complete (${secs}s)"
}

run_certified_elab_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR certified-elab: Live 6-Kernel Certified Elaboration + 9 Adversarial Rejections"
  python3 "$REPO_ROOT/scripts/verify_certified_elab.py" \
    --root "$REPO_ROOT" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "certified-elab" "roundtrip" "Certified elaboration 6-kernel + 9 rejections" "PASS" "$secs"
  echo "  Pillar certified-elab complete (${secs}s)"
}

run_lean_core_oracle_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR lean-core-oracle: WrelaCI.All Axiom Audit + 89-Op RV64 QEMU Differential Oracle"

  local axiom_file="$STAGE/lean_core_oracle_axioms.lean"
  cat > "$axiom_file" <<'LEAN'
import WrelaCI.All
#print axioms WrelaCI.All.wrela_all_sanity_check
LEAN
  local axiom_out
  axiom_out=$(bash "$GUARD" lake env lean "$axiom_file" 2>&1)
  python3 - "$axiom_out" <<'PY'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
if re.search(r"(?m)^warning:", out):
    raise SystemExit(f"FAIL: Lean emitted warning during WrelaCI.All axiom audit:\n{out}")
m_none = re.search(r"'WrelaCI\.All\.wrela_all_sanity_check'\s+does not depend on any axioms", out)
m_deps = re.search(r"'WrelaCI\.All\.wrela_all_sanity_check'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.DOTALL)
if m_none:
    axioms = set()
elif m_deps:
    axioms = {a.strip() for a in m_deps.group(1).split(",") if a.strip()}
else:
    raise SystemExit(f"FAIL: could not parse `#print axioms WrelaCI.All.wrela_all_sanity_check`:\n{out}")
if "sorryAx" in axioms:
    raise SystemExit(f"FAIL: sorryAx found in WrelaCI.All.wrela_all_sanity_check: {sorted(axioms)}")
extra = axioms - allowed
if extra:
    raise SystemExit(f"FAIL: forbidden axioms in WrelaCI.All.wrela_all_sanity_check: {sorted(extra)}")
print(f"  OK  WrelaCI.All.wrela_all_sanity_check axioms = {sorted(axioms)} (strictly <= standard, 0 sorryAx)")
PY

  local diff_out
  diff_out=$(python3 scripts/diff_rv64_qemu.py)
  printf '%s\n' "$diff_out"
  python3 - "$diff_out" <<'PY'
import sys
out = sys.argv[1]
assert "89/89" in out, f"expected 89/89 instructions in diff_rv64_qemu.py output:\n{out}"
assert "Mismatches:            0" in out, f"expected 0 mismatches in diff_rv64_qemu.py output:\n{out}"
print("  OK  89/89 unified RV64 instructions verified against live qemu-riscv64 (0 mismatches)")
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "lean-core-oracle" "core-distilled" "WrelaCI.All axiom audit + 89-op QEMU oracle" "PASS" "$secs"
  echo "  Pillar lean-core-oracle complete (${secs}s)"
}

CHAOS_P99_TEST="live_chaos_sigstop_shadowd_sigkill_telemetryd_sigkill_serve_core_50_tx_and_p99_perf"

run_workspace_ci_job() {
  local defer_p99="${1:-0}"
  local t0
  t0=$(date +%s)
  banner "PILLAR workspace-ci: Cargo clippy (-D warnings) + Full Workspace Tests + Intent Self-Test"

  if [[ ! -f "$STAGE/clippy_done" ]]; then
    run_cargo_test_env cargo clippy --workspace --all-targets -- -D warnings
    touch "$STAGE/clippy_done"
  fi

  if command -v cargo-nextest >/dev/null 2>&1; then
    if [[ "$defer_p99" == "1" ]]; then
      run_cargo_test_env cargo nextest run --workspace --no-fail-fast --test-threads num-cpus \
        -E "not test(${CHAOS_P99_TEST})"
      touch "$STAGE/p99_deferred"
    else
      run_cargo_test_env cargo nextest run --workspace --no-fail-fast --test-threads num-cpus
    fi
    run_cargo_test_env cargo test --workspace --doc
  else
    local test_threads=$(( JOBS >= 3 ? 4 : 2 ))
    if [[ "$defer_p99" == "1" ]]; then
      RUST_TEST_THREADS="$test_threads" run_cargo_test_env cargo test --workspace -- --skip "$CHAOS_P99_TEST"
      touch "$STAGE/p99_deferred"
    else
      RUST_TEST_THREADS="$test_threads" run_cargo_test_env cargo test --workspace
    fi
  fi

  python3 tooling/wrela-intent/wrela_intent_solver.py --self-test

  local secs=$(( $(date +%s) - t0 ))
  echo "$secs" > "$STAGE/workspace_ci_secs"
  echo "  Pillar workspace-ci pool work complete (${secs}s)"
}

run_deferred_p99_chaos_test() {
  local t0
  t0=$(date +%s)
  echo "  Running deferred p99 latency chaos test on quiet host (${CHAOS_P99_TEST})..."
  if command -v cargo-nextest >/dev/null 2>&1; then
    run_cargo_test_env cargo nextest run -p wrela-sidecars --test live_chaos_sidecars_tests \
      -E "test(${CHAOS_P99_TEST})"
  else
    run_cargo_test_env cargo test -p wrela-sidecars --test live_chaos_sidecars_tests \
      "$CHAOS_P99_TEST" -- --exact
  fi
  local dt=$(( $(date +%s) - t0 ))
  local prev=0
  [[ -f "$STAGE/workspace_ci_secs" ]] && prev=$(cat "$STAGE/workspace_ci_secs")
  echo $(( prev + dt )) > "$STAGE/workspace_ci_secs"
  rm -f "$STAGE/p99_deferred"
}

run_canonical_stdlib_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR canonical-stdlib: CLI, 6-Package Stdlib, Fresh .cas/ Admissions & Recovery"

  local kid_json kernel_id cap_json
  kid_json=$("$WRELA" kernel-id --json)
  kernel_id=$(printf '%s' "$kid_json" | json_get kernel_id)
  echo "  core_kernel_id = $kernel_id"

  cap_json=$("$WRELA" capabilities --cas "$CAS" --json)
  for tool in qemu-riscv64 bwrap lake; do
    local tval
    tval=$(printf '%s' "$cap_json" | json_get "tools.${tool}")
    if [[ "$tval" == "null" || -z "$tval" ]]; then
      echo "FAIL: missing required toolchain binary '$tool' in capabilities: $cap_json" >&2
      exit 1
    fi
  done
  echo "  OK  capabilities: qemu-riscv64, bwrap, lake present"

  for sp in \
    cas_seed/canonical/min_u64/spec.wrela \
    cas_seed/canonical/counter/spec.wrela \
    cas_seed/canonical/add1_codec/spec.wrela; do
    local cs_json
    cs_json=$("$WRELA" check-spec "$sp" --json)
    echo "  OK  check-spec $sp -> behavior_id=$(printf '%s' "$cs_json" | json_get behavior_id | cut -c1-16)..."
  done

  assert_fails_matching "vacuous_spec.wrela" "dead|contradictory|unsatisfiable|vacuous" \
    "$WRELA" check-spec "$CHEATS_DIR/vacuous_spec.wrela"
  assert_fails_matching "zero_budget.wrela" "budget|at least 1|cannot be 0|invalid domain|zero" \
    "$WRELA" check-spec "$CHEATS_DIR/zero_budget.wrela"

  # Deterministic expansion of authored specs into canonical source, TLVs, derivation & witness
  local exp_dir="$STAGE/canonical_stdlib_expand"
  mkdir -p "$exp_dir/generic_min_u64" "$exp_dir/authored_counter"
  local exp_json
  exp_json=$("$WRELA" expand cas_seed/canonical/authored/generic_min_u64/authored.wrela \
    --stdlib-dir "$REPO_ROOT/stdlib" \
    --out-dir "$exp_dir/generic_min_u64" \
    --json)
  echo "  OK  wrela expand generic_min_u64 -> behavior_id=$(printf '%s' "$exp_json" | json_get behavior_id | cut -c1-16)..."
  exp_json=$("$WRELA" expand cas_seed/canonical/authored/authored_counter/authored.wrela \
    --stdlib-dir "$REPO_ROOT/stdlib" \
    --out-dir "$exp_dir/authored_counter" \
    --json)
  echo "  OK  wrela expand authored_counter -> behavior_id=$(printf '%s' "$exp_json" | json_get behavior_id | cut -c1-16)..."

  # Curated 6-package stdlib: unauthorized install MUST fail closed; authorized install + resolve MUST pass
  assert_fails_matching "unauthorized official stdlib install" "UnauthorizedNamespace|official-policy" \
    "$WRELA" stdlib install --from-dir "$REPO_ROOT/stdlib" --cas "$CAS" --root "$REPO_ROOT" --json

  local pub_dir="$STAGE/stdlib_pub"
  mkdir -p "$pub_dir"
  local pub_key="$pub_dir/pub.key"
  local pub_policy="$pub_dir/pub_policy.json"
  printf '%s' "verify-sh-official-publisher-key" > "$pub_key"
  python3 - "$pub_key" "$pub_policy" <<'PY'
import hashlib, json, sys
key_sha = hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()
policy = {
    "record_type": "official_publisher_policy",
    "schema_version": 1,
    "publisher_id": "wrela-verify-official",
    "authorized_key_sha256s": [key_sha],
}
open(sys.argv[2], "w", encoding="utf-8").write(json.dumps(policy, indent=2) + "\n")
PY

  local std_inst_json std_res_json
  std_inst_json=$("$WRELA" stdlib install \
    --from-dir "$REPO_ROOT/stdlib" \
    --official-policy "$pub_policy" \
    --official-publisher-key "$pub_key" \
    --cas "$CAS" \
    --root "$REPO_ROOT" \
    --json)
  assert_eq "curated stdlib package_count" "$(printf '%s' "$std_inst_json" | json_get package_count)" "6"
  std_res_json=$("$WRELA" stdlib resolve --package std.postgres --package std.rabbitmq --cas "$CAS" --root "$REPO_ROOT" --json)
  assert_eq "curated stdlib resolve closure package_count" "$(printf '%s' "$std_res_json" | json_get package_count)" "3"
  echo "  OK  wrela stdlib install (6 pkgs) + resolve closure=$(printf '%s' "$std_res_json" | json_get closure_semantic_digest | cut -c1-16)..."

  # Live 6-kernel canonical admission of min_u64 into fresh $CAS + pure-verified CAS layout + tamper/recovery
  local min_adm min_rcpt min_bid min_bin_dig
  min_adm=$("$WRELA" admit \
    --spec cas_seed/canonical/min_u64/spec.wrela \
    --bin cas_seed/canonical/min_u64/prog.bin \
    --cost "$(tr -d ' \n\r' < cas_seed/canonical/min_u64/cost.txt)" \
    --solution-lean cas_seed/canonical/min_u64/Solution.lean \
    --promote \
    --cas "$CAS" \
    --root "$REPO_ROOT" \
    --json)
  assert_eq "min_u64 kernels" "$(printf '%s' "$min_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$min_adm" | json_get verdict.kernels_total)" "6/6"
  assert_eq "min_u64 sandboxed" "$(printf '%s' "$min_adm" | json_get verdict.sandboxed)" "true"
  min_rcpt=$(printf '%s' "$min_adm" | json_get receipt_id)
  min_bid=$(printf '%s' "$min_adm" | json_get behavior_id)
  min_bin_dig=$(printf '%s' "$min_adm" | json_get artifact_sha256)

  "$WRELA" ls --cas "$CAS" --json >/dev/null
  "$WRELA" inspect "candidates/$min_bid" --cas "$CAS" --json >/dev/null
  "$WRELA" select --behavior "$min_bid" --target rv64im --cas "$CAS" --root "$REPO_ROOT" --json >/dev/null
  "$WRELA" gc --cas "$CAS" --json >/dev/null

  # Pure-verified .cas/ layout assertion: ONLY {lock, objects, receipts, heads}, sandboxed=true, zstd exports
  python3 - "$CAS" <<'PY'
import glob, json, os, sys
cas_root = sys.argv[1]
top = sorted(os.listdir(cas_root))
extra = set(top) - {"lock", "objects", "receipts", "heads"}
assert not extra, f"unexpected stray entries in pure-verified .cas/: {extra}"
assert not os.path.exists(os.path.join(cas_root, "unverified"))
receipt_paths = sorted(glob.glob(os.path.join(cas_root, "receipts", "*.json")))
assert len(receipt_paths) >= 1
zstd_exports = 0
for p in receipt_paths:
    body = json.load(open(p, encoding="utf-8"))["canonical_body"]
    if body.get("kind") == "spec_stdlib_admission":
        assert body["sandboxed"] is False, f"spec_stdlib_admission must honestly record sandboxed=false: {p}"
    else:
        assert body["sandboxed"] is True, f"non-stdlib receipt must record sandboxed=true: {p}"
    for k in ("challenge_export_digest", "proof_export_digest"):
        dig = body.get(k)
        if dig:
            magic = open(os.path.join(cas_root, "objects", dig), "rb").read(4)
            assert magic == b"\x28\xb5\x2f\xfd", f"export {dig} not zstd-compressed"
            zstd_exports += 1
assert zstd_exports >= 2
print(f"  OK  pure-verified .cas/ layout verified: top={top}, {len(receipt_paths)} receipts, {zstd_exports} zstd exports")
PY

  # Corrupt 1 byte in verified object -> gc/inspect must fail closed (CorruptObject), then restore
  local obj_path="$CAS/objects/$min_bin_dig"
  cp "$obj_path" "$STAGE/orig_min_bin"
  python3 - "$obj_path" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0x01
open(sys.argv[1], "wb").write(b)
PY
  assert_fails_matching "tampered verified binary -> CorruptObject (gc)" "corrupt|digest mismatch|CorruptObject" \
    "$WRELA" gc --cas "$CAS"
  assert_fails_matching "tampered verified binary -> CorruptObject (inspect digest)" "corrupt|digest mismatch|CorruptObject" \
    "$WRELA" inspect "$min_bin_dig" --cas "$CAS"
  cp "$STAGE/orig_min_bin" "$obj_path"

  # Missing candidate index head -> RecoveryRequired on gc -> recover restores cleanly
  rm -f "$CAS/heads/candidates/$min_bid"
  assert_fails_matching "missing candidate index head -> RecoveryRequired on gc" "RecoveryRequired|recovery|missing.*head|orphan" \
    "$WRELA" gc --cas "$CAS"
  "$WRELA" recover --spec cas_seed/canonical/min_u64/spec.wrela --receipt "$min_rcpt" --reason "verify.sh candidate index recovery" --cas "$CAS" --json >/dev/null
  "$WRELA" gc --cas "$CAS" --json >/dev/null
  echo "  OK  candidate index head RecoveryRequired + wrela recover verified"

  # Live Intent Engine CLI smoke (isolated scratch + empty CAS -> zero CAS pollution)
  local intent_cas="$WORK_TMP/cas_intent"
  local intent_scratch="$WORK_TMP/scratch_intent"
  mkdir -p "$intent_cas"
  local probe_json imply_json
  probe_json=$("$WRELA" probe specs/algorithms/search_argmin.wrela --scratch-dir "$intent_scratch" --cas "$intent_cas" --json)
  assert_eq "wrela probe scratch_cleaned" "$(printf '%s' "$probe_json" | json_get scratch_cleaned)" "true"
  assert_scratch_clean "after wrela probe" "$intent_scratch"
  imply_json=$("$WRELA" imply specs/machines/sealed_auction.wrela --scratch-dir "$intent_scratch" --cas "$intent_cas" --json)
  assert_eq "wrela imply ok" "$(printf '%s' "$imply_json" | json_get ok)" "true"
  assert_scratch_clean "after wrela imply" "$intent_scratch"
  assert_eq "intent temp .cas/ untouched" "$(find "$intent_cas" -type f | wc -l)" "0"

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "canonical-stdlib" "core-distilled" "CLI, 6-pkg stdlib, fresh .cas/ admit & recovery" "PASS" "$secs"
  echo "  Pillar canonical-stdlib complete (${secs}s)"
}

run_corpus_distilled_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR corpus-distilled: 14-Target Canonical RV64IM Corpus (13 Live 6-Kernel Admits + 1 Refutation)"
  python3 "$REPO_ROOT/scripts/verify_corpus_distilled.py" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT" \
    --jobs "${CORPUS_INNER_JOBS:-$WRELA_INNER_JOBS}"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "corpus-distilled" "core-distilled" "14-target RV64 corpus (13 admits + 1 refute)" "PASS" "$secs"
  echo "  Pillar corpus-distilled complete (${secs}s)"
}

run_runtime_core_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR runtime-core: Tier 1 serve-core, Sidecars, DST & Observability Guards"

  if should_run_pillar "workspace-ci"; then
    echo "  OK  [DEDUP via workspace-ci] wrela-serve-core, wrela-sidecars, wrela-dst & wrela-obs tests verified in workspace suite"
  else
    if command -v cargo-nextest >/dev/null 2>&1; then
      run_cargo_test_env cargo nextest run --no-fail-fast \
        -p wrela-serve-core \
        -p wrela-sidecars \
        -p wrela-obs \
        -p wrela-dst \
        -E "not test(${CHAOS_P99_TEST})"
      run_cargo_test_env cargo nextest run -p wrela-sidecars --test live_chaos_sidecars_tests \
        -E "test(${CHAOS_P99_TEST})"
    else
      local rt_threads=$(( JOBS >= 3 ? 4 : 2 ))
      RUST_TEST_THREADS="$rt_threads" run_cargo_test_env cargo test -p wrela-serve-core -p wrela-obs -p wrela-dst
      RUST_TEST_THREADS=1 run_cargo_test_env cargo test -p wrela-sidecars
    fi
  fi

  # Live observability CLI guard: external telemetry dir accepted, .cas/ overlap rejected!
  local obs_cas="$WORK_TMP/cas_runtime_obs"
  local obs_tel="$STAGE/runtime_telemetry"
  mkdir -p "$obs_cas"
  local obs_top
  obs_top=$("$WRELA" obs top --telemetry-dir "$obs_tel" --cas "$obs_cas" --json)
  assert_eq "wrela obs top command" "$(printf '%s' "$obs_top" | json_get command)" "top"
  assert_fails_matching "wrela obs --telemetry-dir inside .cas/" "CAS|overlap|refusing" \
    "$WRELA" obs top --telemetry-dir "$obs_cas/bad_telemetry" --cas "$obs_cas"

  # Live cluster DST mock-fallback rejection guard
  assert_fails_matching "cluster DST --require-verified-binary rejects mock fallback" \
    "require-verified-binary|BftPaymentLedger|requires" \
    "$WRELA" dst --cluster --require-verified-binary --nodes 4 --faulty 1 --ticks 100 --seed 2026 --json

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "runtime-core" "runtime" "Tier 1 serve-core, sidecars, DST & obs guards" "PASS" "$secs"
  echo "  Pillar runtime-core complete (${secs}s)"
}

run_baremetal_qemu_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR baremetal-qemu: Live Bare-Metal qemu-system-riscv64 -machine virt OS Boot + Sv39/DMA Proof"
  python3 scripts/verify_baremetal_qemu.py
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "baremetal-qemu" "targets" "Bare-metal QEMU virt OS boot + Sv39/DMA proof" "PASS" "$secs"
  echo "  Pillar baremetal-qemu complete (${secs}s)"
}

run_sechw_uc_nvme_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR sechw-uc-nvme: SecHw/UC/NVMe 18-Kernel Proof Suite + Ising P-bit Sampler"
  python3 cas_seed/security_uc_proofs/verify_sechw_uc_nvme.py --jobs "$WRELA_INNER_JOBS"
  python3 scripts/run_ising_pbit.py --self-test
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "sechw-uc-nvme" "targets" "SecHw/UC/NVMe 18-kernel suite + Ising p-bit" "PASS" "$secs"
  echo "  Pillar sechw-uc-nvme complete (${secs}s)"
}

run_exotic_targets_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR exotic-targets: Exotic Substrates 42-Kernel Proof & Cheat Suite"
  python3 cas_seed/domain_target_proofs/verify_domain_target_proofs.py --tier targets --jobs "$WRELA_INNER_JOBS"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "exotic-targets" "targets" "Exotic substrates 42-kernel proof + cheat suite" "PASS" "$secs"
  echo "  Pillar exotic-targets complete (${secs}s)"
}

run_wasm_diff_oracle_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR wasm-diff-oracle: WrelaTargets.Isa.Wasm Dynamic Axiom Audit + 4-Engine Differential Oracle"

  local wasm_diff_out
  wasm_diff_out=$(bash "$GUARD" python3 scripts/diff_wasm_engines.py --seed 2026 --count 200)
  printf '%s\n' "$wasm_diff_out"
  python3 - "$wasm_diff_out" <<'PY'
import re, sys
out = sys.argv[1]
if "Dynamic axiom audit:     WrelaTargets.Isa.Wasm " not in out or "forbidden=0" not in out:
    raise SystemExit(f"FAIL [wasm-diff-oracle]: missing clean dynamic axiom audit line:\n{out}")
if "102/102 wasm_int ops" not in out:
    raise SystemExit(f"FAIL [wasm-diff-oracle]: expected 102/102 wasm_int instruction coverage:\n{out}")
if not re.search(r"Discrepancies:\s+0\b", out):
    raise SystemExit(f"FAIL [wasm-diff-oracle]: expected 0 discrepancies:\n{out}")
print("  OK  WrelaTargets.Isa.Wasm dynamic collectAxioms + 102/102 wasm_int 4-engine oracle verified (0 discrepancies)")
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "wasm-diff-oracle" "wasm" "Wasm dynamic axioms + 4-engine diff oracle" "PASS" "$secs"
  echo "  Pillar wasm-diff-oracle complete (${secs}s)"
}

run_wasm_target_smoke_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR wasm-target-smoke: Live 6/6 Wasm Target & Adapter Admission + Isolated CAS Execution + Tamper Isolation"

  local smoke_out
  smoke_out=$(bash "$GUARD" python3 cas_seed/targets/wasm/verify_wasm_target_smoke.py)
  printf '%s\n' "$smoke_out"
  python3 - "$smoke_out" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data.get("status") == "PASS", f"unexpected status: {data.get('status')}"
adm = data.get("live_six_kernel_admission", {})
assert adm.get("kernels_ok") == "6/6", f"expected 6/6 kernels: {adm}"
assert adm.get("sandboxed") is True, f"expected sandboxed=true: {adm}"
assert adm.get("olean_tamper_wasm_rejected_rv64_unaffected") is True
assert adm.get("target_cone_tamper_wasm_rejected_rv64_unaffected") is True
print(
    f"  OK  live 6/6 wasm_int smoke ({adm['smoke_receipt_id'][:12]}...) + "
    f"adapter ({adm['adapter_receipt_id'][:12]}...) + RV64 coexistence ({adm['rv64_coexistence_receipt_id'][:12]}...) "
    f"verified (target_cone_id={adm['target_cone_id'][:12]}...)"
)
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "wasm-target-smoke" "wasm" "Live 6/6 Wasm target/adapter admission & tamper" "PASS" "$secs"
  echo "  Pillar wasm-target-smoke complete (${secs}s)"
}

run_wasm_simd_oracle_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR wasm-simd-oracle: WrelaTargets.Isa.WasmSimd Dynamic Axiom Audit + 4-Engine SIMD Oracle + Live 6/6 Admissions"

  local simd_diff_out
  simd_diff_out=$(bash "$GUARD" python3 scripts/diff_wasm_simd_engines.py --seed 2026 --count 220)
  printf '%s\n' "$simd_diff_out"
  python3 - "$simd_diff_out" <<'PY'
import re, sys
out = sys.argv[1]
if "Dynamic axiom audit:      WrelaTargets.Isa.WasmSimd " not in out or "forbidden=0" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing clean dynamic axiom audit line:\n{out}")
if "18/18 required SIMD ops" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: expected 18/18 SIMD instruction coverage:\n{out}")
if not re.search(r"Discrepancies:\s+0\b", out):
    raise SystemExit(f"FAIL [wasm-simd-oracle]: expected 0 discrepancies:\n{out}")
print("  OK  WrelaTargets.Isa.WasmSimd dynamic collectAxioms + 18/18 wasm_simd128 4-engine oracle verified (0 discrepancies)")
PY

  local simd_wk_out
  simd_wk_out=$(bash "$GUARD" python3 cas_seed/targets/wasm/simd_workloads/verify_simd_workloads.py)
  printf '%s\n' "$simd_wk_out"
  python3 - "$simd_wk_out" <<'PY'
import re, sys
out = sys.argv[1]
if "Dynamic axiom audit:" not in out or "forbidden=0" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing clean workload dynamic axiom audit:\n{out}")
if "-> 0 discrepancies" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: expected 0 workload discrepancies:\n{out}")
if "SIMD REJECTED with SIMD diagnostic (2/2)" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing -W simd=n rejection confirmation:\n{out}")
if "REJECTED with simdForbidden (2/2)" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing scalar decoder simdForbidden confirmation:\n{out}")
if "Live 6/6 admits:   4/4 sandboxed" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing live 6/6 sandboxed admission confirmation:\n{out}")
if "mandatory wasm_simd128 -> REFUSED with simd128 diag (2/2)" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing capability-aware selection confirmation:\n{out}")
if "Negative admits:   4/4 REJECTED (0 CAS leaks" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing negative admission rejection confirmation:\n{out}")
if "WrelaCore_rebuilds=0 scalar_Wasm_rebuilds=0 RV64_valid=True scalar_valid=True simd_tamper_rejected=True" not in out:
    raise SystemExit(f"FAIL [wasm-simd-oracle]: missing target-isolation gate confirmation:\n{out}")
print("  OK  Verified Wasm SIMD workloads: dynamic collectAxioms + 4-engine parity + live 6/6 admissions + capability selection + negative & target-isolation gates")
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "wasm-simd-oracle" "wasm-simd" "Wasm SIMD dynamic axioms + 4-engine oracle & live 6/6 admissions" "PASS" "$secs"
  echo "  Pillar wasm-simd-oracle complete (${secs}s)"
}

run_ir_rv64_pipeline_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR ir-rv64-pipeline: Shared IR + RV64 Lowering + Live 6-Kernel Prooflib & App Admissions"
  python3 "$REPO_ROOT/cas_seed/ir/verify_ir_rv64.py" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT" \
    --jobs "${CORPUS_INNER_JOBS:-$WRELA_INNER_JOBS}"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "ir-rv64-pipeline" "ir" "Shared IR + RV64 live 6-kernel admissions" "PASS" "$secs"
  echo "  Pillar ir-rv64-pipeline complete (${secs}s)"
}

run_ir_wasm_pipeline_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR ir-wasm-pipeline: Shared IR + Wasm Lowering + Live 6-Kernel Prooflib, App Admissions & 4-Engine Parity"
  python3 "$REPO_ROOT/cas_seed/targets/wasm/ir_lowering/verify_wasm_suite.py" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT" \
    --jobs "${CORPUS_INNER_JOBS:-$WRELA_INNER_JOBS}"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "ir-wasm-pipeline" "ir" "Shared IR + Wasm live 6-kernel admissions & 4-engine parity" "PASS" "$secs"
  echo "  Pillar ir-wasm-pipeline complete (${secs}s)"
}

run_program_family_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR program-family: Broad 7-Family Dual-Target (RV64IM + Wasm) 6-Kernel Admissions, 5-Way Parity & Negative Gates"
  python3 "$REPO_ROOT/cas_seed/program_family/verify_program_family.py" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT" \
    --jobs "${CORPUS_INNER_JOBS:-$WRELA_INNER_JOBS}"
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "program-family" "ir" "Broad 7-family dual-target 6-kernel admissions & 5-way parity" "PASS" "$secs"
  echo "  Pillar program-family complete (${secs}s)"
}

run_portability_gate_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR portability-gate: 2x2 Seats & Funded-Ledger Interchange, Pending-Outbox Recovery & Multi-Target DST"
  python3 "$REPO_ROOT/cas_seed/portability/verify_portability_suite.py" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT" \
    --serve-core "$REPO_ROOT/target/release/wrela-serve-core" \
    --jobs "${CORPUS_INNER_JOBS:-$WRELA_INNER_JOBS}" \
    --ticks 1000
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "portability-gate" "portability" "2x2 interchange, pending-outbox recovery & 1000-tick DST" "PASS" "$secs"
  echo "  Pillar portability-gate complete (${secs}s)"
}

run_scale_profiles_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR scale-profiles: Large-Value Profiles, 1 MiB Framing & 65K Tier 1 Scaling Gate"

  local tier1_json="$STAGE/tier1_scale_bench.json"
  local scale_report="$STAGE/scale_witness_report.json"

  WRELA_SCALE_BENCH_JSON_OUT="$tier1_json" \
    bash "$GUARD" cargo test --release -p wrela-serve-core --test scale_benchmark_tests -- --nocapture

  bash "$GUARD" python3 "$REPO_ROOT/cas_seed/scale/verify_scale_witness.py" \
    --tier1-bench-json "$tier1_json" \
    --json-out "$scale_report"

  python3 - "$scale_report" <<'PY'
import json, sys
rep = json.load(open(sys.argv[1], encoding="utf-8"))
assert rep.get("all_passed") is True, f"scale witness did not pass: {rep.get('all_passed')}"
s1 = rep["stage1_lean_and_parity"]
assert s1["theorem_count"] >= 180 and s1["axiom_violations"] == 0 and s1["lean_warnings"] == 0
s2 = rep["stage2_canonical_specs_and_six_kernel_profiles"]["live_six_kernel_rv64_profiles"]
for prof in ("rv64im_standard_16m", "rv64im_bulk_64m"):
    assert s2[prof]["kernels_ok"] == "6/6" and s2[prof]["sandboxed"] is True
s5 = rep["stage5_tier1_rust_scaling_gate"]
for tgt in ("rv64im", "wasm_int"):
    g = s5["scaling_gate"][tgt]
    assert g["passed"] is True
    assert float(g["boundary_ratio_65k_vs_256"]) <= 4.0
    assert float(g["wal_delta_ratio_65k_vs_256"]) <= 4.0
print(
    f"  OK  scale-profiles verified: Lean={s1['theorem_count']} thms (0 warnings/violations), "
    f"6/6 admits=rv64im_standard_16m+rv64im_bulk_64m, "
    f"Tier1 65K gate rv64im={s5['scaling_gate']['rv64im']['boundary_ratio_65k_vs_256']}x/"
    f"{s5['scaling_gate']['rv64im']['wal_delta_ratio_65k_vs_256']}x, "
    f"wasm_int={s5['scaling_gate']['wasm_int']['boundary_ratio_65k_vs_256']}x/"
    f"{s5['scaling_gate']['wasm_int']['wal_delta_ratio_65k_vs_256']}x"
)
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "scale-profiles" "scale" "Large-value profiles, 1 MiB & 65K scaling gate" "PASS" "$secs"
  echo "  Pillar scale-profiles complete (${secs}s)"
}

run_time_monitors_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR time-monitors: ClockMonitor Axiom Audit + Tier 1 & Dual-Target 1,000-Tick Replays"

  local time_axiom_file="$STAGE/time_monitor_dynamic_axioms.lean"
  cat > "$time_axiom_file" <<'LEAN'
import Lean
import WrelaTargets.Domains.ClockMonitor
import WrelaCI.ClockMonitorTests

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  for modName in [`WrelaTargets.Domains.ClockMonitor, `WrelaCI.ClockMonitorTests] do
    let some idx := env.getModuleIdx? modName
      | throwError "module not found: {modName}"
    let constNames := env.header.moduleData[idx.toNat]!.constNames
    let mut total := 0
    let mut thmCount := 0
    let mut bad : List (Name × List Name) := []
    for c in constNames do
      total := total + 1
      if let some (.thmInfo _) := env.find? c then
        thmCount := thmCount + 1
      let axioms ← Lean.collectAxioms c
      let extra := axioms.toList.filter (fun a => !(allowed.contains a))
      if !extra.isEmpty then
        bad := (c, extra) :: bad
    if !bad.isEmpty then
      throwError "FORBIDDEN AXIOMS in {modName}: {bad}"
    IO.println s!"DYNAMIC_AXIOM_AUDIT_OK module={modName} constants={total} theorems={thmCount} forbidden=0"
LEAN

  local time_ax_out
  time_ax_out=$(bash "$GUARD" lake env lean "$time_axiom_file" 2>&1)
  printf '%s\n' "$time_ax_out"
  python3 - "$time_ax_out" <<'PY'
import re, sys
out = sys.argv[1]
if re.search(r"(?m)^warning:", out):
    raise SystemExit(f"FAIL [time-monitors]: Lean emitted warning during dynamic axiom audit:\n{out}")
for mod in ("WrelaTargets.Domains.ClockMonitor", "WrelaCI.ClockMonitorTests"):
    if f"DYNAMIC_AXIOM_AUDIT_OK module={mod} " not in out or "forbidden=0" not in out:
        raise SystemExit(f"FAIL [time-monitors]: missing clean dynamic axiom audit for {mod}:\n{out}")
print("  OK  WrelaTargets.Domains.ClockMonitor + WrelaCI.ClockMonitorTests dynamic collectAxioms clean (0 forbidden)")
PY

  # Live Tier 1 clock/epoch policy, checkpoint rollback & zero secret-leakage tests
  run_cargo_test_env cargo test -p wrela-serve-core --test clock_monitor_tests -- --nocapture

  # Live dual-target (`rv64im` + `wasm_int`) 15-scenario clock-fault matrix + paired 1,000-tick replays
  run_cargo_test_env cargo test -p wrela-dst --test clock_replay_tests -- --nocapture

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "time-monitors" "time" "ClockMonitor axioms + dual-target 1,000-tick replay" "PASS" "$secs"
  echo "  Pillar time-monitors complete (${secs}s)"
}

run_multicore_gate_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR multicore-gate: Live CPU Overlap & SIMD Hotpath Matrix + 1,000-Tick Multicore DST"

  # 1. Live Parallelism Gate matrix across wasm_int (W=1,2,4), wasm_simd128 (W=1,2,4),
  #    and rv64im (W=1,2) in independent, partitioned (disjoint + contended), and single-request
  #    split-join modes, plus SIMD hotpath and policy rejections.
  local mc_report="$STAGE/multicore_measurement_report.json"
  local mc_out
  mc_out=$(bash "$GUARD" python3 scripts/measure_multicore.py --profile release --json-out "$mc_report")
  printf '%s\n' "$mc_out"
  python3 - "$mc_out" "$mc_report" <<'PY'
import json, pathlib, sys
out = sys.argv[1]
rep_path = pathlib.Path(sys.argv[2])
if "PARALLELISM_GATE_OK " not in out:
    raise SystemExit(f"FAIL [multicore-gate]: missing PARALLELISM_GATE_OK confirmation:\n{out}")
rep = json.loads(rep_path.read_text(encoding="utf-8"))
if len(rep.get("matrix", [])) < 40:
    raise SystemExit(f"FAIL [multicore-gate]: incomplete measurement matrix ({len(rep.get('matrix', []))} rows)")
print(f"  OK  Live Parallelism Gate verified ({len(rep['matrix'])} rows, host={rep['host']['host_vcpus']} vCPUs / {rep['host']['host_physical_cores']} physical cores)")
PY

  # 2. Repeated seeded 1,000-tick multicore DST (worker turnover, storage faults, live
  #    target/profile swaps, bounded-queue backpressure, clock/temporal checks, W=1 vs W=N replay)
  run_cargo_test_env cargo test -p wrela-dst --test multicore_dst_tests -- --nocapture

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "multicore-gate" "multicore" "Live CPU overlap/SIMD matrix + 1,000-tick multicore DST" "PASS" "$secs"
  echo "  Pillar multicore-gate complete (${secs}s)"
}

run_shared_regions_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR shared-regions: Level 3 Shared-Regions Proofs + 4-Variant 6/6 Matrix Admissions + 9 Negative Gates + 16 MiB Shared-Input Gate"

  # 1. Tier 0A & Tier 1 unit/admission/selection/layout/seccomp tests
  run_cargo_test_env cargo test -p wrela-admit --test shared_regions_admission_tests --test target_selection_tests -- --nocapture
  run_cargo_test_env cargo test -p wrela-serve-core --test shared_regions_tests -- --nocapture

  # 2. Zero-sorry Level 3 matrix worker proofs + Lean oracle + bwrap+seccomp execution
  local l3_proofs_out
  l3_proofs_out=$(bash "$GUARD" python3 cas_seed/targets/wasm/shared_regions_matrix/verify_l3_matrix_proofs.py)
  printf '%s\n' "$l3_proofs_out"
  python3 - "$l3_proofs_out" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data.get("status") == "PASS", f"verify_l3_matrix_proofs failed: {data.get('status')}"
ax = data["lean"]["dynamic_axioms_audit"]
assert ax["all_clean"] is True and ax["forbidden"] == 0
print("  OK  verify_l3_matrix_proofs.py PASS (dynamic axioms clean + Lean/Node parity + cancel scrub)")
PY

  # 3. Full 4-variant 6/6 matrix admissions + 9 negative gates + live Tier 1 runner + 16 MiB measurement gate
  local sr_gate_out
  sr_gate_out=$(CARGO_TARGET_DIR="$VERIFY_TEST_TARGET_DIR" CARGO_PROFILE_DEV_OPT_LEVEL="$VERIFY_TEST_OPT_LEVEL" bash "$GUARD" python3 cas_seed/targets/wasm/shared_regions_matrix/verify_shared_regions_gate.py)
  printf '%s\n' "$sr_gate_out"
  python3 - "$sr_gate_out" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data.get("status") == "PASS", f"verify_shared_regions_gate failed: {data.get('status')}"
adm = data["step2_live_6kernel_admissions"]
bid = adm["shared_behavior_id"]
for key in ("ref_scalar", "priv_simd_worker", "priv_split_join", "l3_scalar", "l3_simd"):
    assert adm[key]["behavior_id"] == bid
    assert adm[key]["kernels_ok"] == 6 and adm[key]["sandboxed"] is True
assert data["step5_live_tier1_runner"]["status"] == "PASS"
bench = data["step6_shared_input_measurement_gate"]
assert len(bench["matrix"]) == 12
assert bench["forced_cancellation"]["scrubbed_bytes"] == 64 * 1024 * 1024
assert bench["forced_cancellation"]["non_zero_words_after_scrub"] == 0
print(
    f"  OK  shared-regions gate PASS: BehaviorId={bid[:12]}... "
    f"(4 matrix variants 6/6 sandboxed, 9 negative gates 0 CAS leaks, "
    f"Tier 1 runner PASS, 16 MiB shared-input gate 12/12 verified)"
)
PY

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "shared-regions" "shared-regions" "Level 3 shared_regions 6/6 matrix & 16 MiB gate" "PASS" "$secs"
  echo "  Pillar shared-regions complete (${secs}s)"
}

run_idempotent_worker_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR idempotent-worker: Dual-Target RV64+Wasm 6-Kernel Admission, Live Serve-Core Swap & Adapter"
  local -a extra_args=()
  if should_run_pillar "workspace-ci"; then
    extra_args+=(--skip-cargo)
  fi
  local worker_out
  worker_out=$(bash "$GUARD" python3 "$REPO_ROOT/cas_seed/machines/rmq_pg_worker/verify_worker_witness.py" --json "${extra_args[@]}")
  printf '%s\n' "$worker_out"
  python3 - "$worker_out" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data.get("status") == "PASS", f"unexpected status: {data.get('status')}"
adm = data.get("gate5_live_dual_target_admission", {})
assert adm.get("behavior_id_identical") is True
assert adm.get("target_ids_distinct") is True
assert adm.get("rv64im", {}).get("kernels_ok") == "6/6"
assert adm.get("wasm_int", {}).get("kernels_ok") == "6/6"
assert adm.get("frame_adapter", {}).get("kernels_ok") == "6/6"
srv = data.get("gate6_live_serve_core_and_swaps", {})
assert srv.get("cross_target_transcript_identical") is True
for key in ("swap_rv64im_to_wasm_int", "swap_wasm_int_to_rv64im"):
    sw = srv.get(key, {})
    assert sw.get("premature_acks") == 0
    assert sw.get("lost_committed_effects") == 0
    assert sw.get("double_logical_writes") == 0
neg = data.get("gate7_live_negative_admission_gate", {})
assert neg.get("rv64im_tampered_rejected") is True
assert neg.get("wasm_int_tampered_rejected") is True
assert neg.get("cas_files_leaked") == 0
print(
    f"  OK  idempotent-worker dual-target 6/6 verified: BehaviorId={adm['behavior_id'][:12]}... "
    f"rv64={adm['rv64im']['target_id'][:12]}... wasm={adm['wasm_int']['target_id'][:12]}... "
    f"swap_rv64_to_wasm={srv['swap_rv64im_to_wasm_int']['recovery_time_ms']}ms "
    f"swap_wasm_to_rv64={srv['swap_wasm_int_to_rv64im']['recovery_time_ms']}ms"
)
PY
  local secs=$(( $(date +%s) - t0 ))
  record_pillar "idempotent-worker" "worker" "Dual-target RV64+Wasm worker & live swap" "PASS" "$secs"
  echo "  Pillar idempotent-worker complete (${secs}s)"
}

# ===========================================================================
# Pillar: lease-service (suite: lease)
# Dual-target RV64IM + Wasm 6-kernel lease service witness + live Tier 1 clock monitor
# ===========================================================================
run_lease_service_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR [lease-service]: Dual-target RV64+Wasm 6-kernel lease service + live clock monitor"

  bash "$GUARD" python3 "$REPO_ROOT/cas_seed/machines/lease_timer/verify_lease_witness.py" --json

  local secs=$(( $(date +%s) - t0 ))
  record_pillar "lease-service" "lease" "Dual-target 6-kernel lease service + clock monitor" "PASS" "$secs"
  echo "  Pillar lease-service complete (${secs}s)"
}

# ===========================================================================
# BOUNDED PARALLEL WORKER POOL (LPT scheduling <= JOBS slots)
# ===========================================================================
_POOL_COUNT=0
for _p in "${ALL_PILLAR_ORDER[@]}"; do
  if [[ "$_p" != "multicore-gate" && "$_p" != "shared-regions" ]] && should_run_pillar "$_p"; then
    _POOL_COUNT=$((_POOL_COUNT + 1))
  fi
done

if (( _POOL_COUNT > 0 )); then
  _HOST_CPUS=4
  if command -v nproc >/dev/null 2>&1; then
    _HOST_CPUS="$(nproc 2>/dev/null || echo 4)"
  fi
  _HEAVY_COUNT=0
  for _hp in corpus-distilled sechw-uc-nvme exotic-targets ir-rv64-pipeline ir-wasm-pipeline program-family portability-gate; do
    if should_run_pillar "$_hp"; then _HEAVY_COUNT=$((_HEAVY_COUNT + 1)); fi
  done
  if (( _POOL_COUNT >= 6 )); then
    WRELA_INNER_JOBS=$(( JOBS >= 12 ? 3 : 2 ))
    CORPUS_INNER_JOBS=2
  elif (( _HEAVY_COUNT >= 2 )); then
    WRELA_INNER_JOBS=$(( JOBS >= 12 ? 4 : (JOBS >= 6 ? 3 : 2) ))
    CORPUS_INNER_JOBS=$(( JOBS >= 4 ? 3 : JOBS ))
  elif (( _POOL_COUNT > 1 )); then
    _MAX_SINGLE=$(( _HOST_CPUS / 2 ))
    (( _MAX_SINGLE < 2 )) && _MAX_SINGLE=2
    (( _MAX_SINGLE > 16 )) && _MAX_SINGLE=16
    WRELA_INNER_JOBS=$(( JOBS < _MAX_SINGLE ? JOBS : _MAX_SINGLE ))
    CORPUS_INNER_JOBS=$(( JOBS >= 4 ? 3 : JOBS ))
  else
    _MAX_SINGLE=$(( _HOST_CPUS / 2 ))
    (( _MAX_SINGLE < 2 )) && _MAX_SINGLE=2
    (( _MAX_SINGLE > 16 )) && _MAX_SINGLE=16
    WRELA_INNER_JOBS=$(( JOBS < _MAX_SINGLE ? JOBS : _MAX_SINGLE ))
    CORPUS_INNER_JOBS=$(( JOBS >= 4 ? 4 : JOBS ))
  fi
  export WRELA_INNER_JOBS
  export CORPUS_INNER_JOBS

  BAREMETAL_SLOTS=$(( JOBS >= 4 ? (JOBS * 3 / 4) : JOBS ))
  CORPUS_SLOTS=$(( JOBS >= 12 ? 10 : (JOBS >= 6 ? 4 : 1) ))
  HEAVY_SLOTS=$(( JOBS >= 12 ? 9 : (JOBS >= 6 ? 4 : 1) ))
  MED_SLOTS=$(( JOBS >= 12 ? 4 : (JOBS >= 6 ? 2 : 1) ))
  CI_SLOTS=$(( JOBS >= 12 ? 6 : (JOBS >= 6 ? 3 : 1) ))

  T_POOL=$(date +%s)
  banner "BOUNDED WORKER POOL (jobs=$JOBS, inner_jobs=$WRELA_INNER_JOBS, corpus_jobs=$CORPUS_INNER_JOBS, pillars=$_POOL_COUNT)"
  reset_jobs

  # Longest-Processing-Time (LPT) scheduling with memory isolation:
  # - corpus-distilled (10 slots) runs alongside light/medium pillars (<=6 slots)
  #   but never stacks on top of exotic-targets, sechw-uc-nvme, or baremetal-qemu.
  # - baremetal-qemu's 533k-record 6-kernel check reserves 3/4 of pool slots so
  #   combined host RAM stays well under 10 GiB.
  if should_run_pillar "corpus-distilled"; then
    launch_job_slots "$CORPUS_SLOTS" "corpus_distilled" run_corpus_distilled_job
  fi
  if should_run_pillar "workspace-ci"; then
    _DEFER_P99=0
    if (( _POOL_COUNT > 1 )); then _DEFER_P99=1; fi
    launch_job_slots "$CI_SLOTS" "workspace_ci" run_workspace_ci_job "$_DEFER_P99"
  fi
  if should_run_pillar "certified-elab"; then
    launch_job_slots "$MED_SLOTS" "certified_elab" run_certified_elab_job
  fi
  if should_run_pillar "canonical-admit"; then
    launch_job_slots "$MED_SLOTS" "canonical_admit" run_canonical_admit_job
  fi
  if should_run_pillar "lean-core-oracle"; then
    launch_job_slots "$MED_SLOTS" "lean_core_oracle" run_lean_core_oracle_job
  fi
  if should_run_pillar "canonical-stdlib"; then
    launch_job_slots "$MED_SLOTS" "canonical_stdlib" run_canonical_stdlib_job
  fi
  if should_run_pillar "roundtrip-parity"; then
    launch_job_slots "$MED_SLOTS" "roundtrip_parity" run_roundtrip_parity_job
  fi
  if should_run_pillar "runtime-core"; then
    launch_job_slots 1 "runtime_core" run_runtime_core_job
  fi
  if should_run_pillar "exotic-targets"; then
    launch_job_slots "$HEAVY_SLOTS" "exotic_targets" run_exotic_targets_job
  fi
  if should_run_pillar "sechw-uc-nvme"; then
    launch_job_slots "$HEAVY_SLOTS" "sechw_uc_nvme" run_sechw_uc_nvme_job
  fi
  if should_run_pillar "wasm-diff-oracle"; then
    launch_job_slots "$MED_SLOTS" "wasm_diff_oracle" run_wasm_diff_oracle_job
  fi
  if should_run_pillar "wasm-target-smoke"; then
    launch_job_slots "$MED_SLOTS" "wasm_target_smoke" run_wasm_target_smoke_job
  fi
  if should_run_pillar "wasm-simd-oracle"; then
    launch_job_slots "$MED_SLOTS" "wasm_simd_oracle" run_wasm_simd_oracle_job
  fi
  if should_run_pillar "ir-rv64-pipeline"; then
    launch_job_slots "$HEAVY_SLOTS" "ir_rv64_pipeline" run_ir_rv64_pipeline_job
  fi
  if should_run_pillar "ir-wasm-pipeline"; then
    launch_job_slots "$HEAVY_SLOTS" "ir_wasm_pipeline" run_ir_wasm_pipeline_job
  fi
  if should_run_pillar "program-family"; then
    launch_job_slots "$HEAVY_SLOTS" "program_family" run_program_family_job
  fi
  if should_run_pillar "portability-gate"; then
    launch_job_slots "$HEAVY_SLOTS" "portability_gate" run_portability_gate_job
  fi
  if should_run_pillar "scale-profiles"; then
    launch_job_slots "$MED_SLOTS" "scale_profiles" run_scale_profiles_job
  fi
  if should_run_pillar "time-monitors"; then
    launch_job_slots "$MED_SLOTS" "time_monitors" run_time_monitors_job
  fi
  if should_run_pillar "idempotent-worker"; then
    launch_job_slots "$MED_SLOTS" "idempotent_worker" run_idempotent_worker_job
  fi
  if should_run_pillar "lease-service"; then
    launch_job_slots "$MED_SLOTS" "lease_service" run_lease_service_job
  fi
  if should_run_pillar "baremetal-qemu"; then
    launch_job_slots "$BAREMETAL_SLOTS" "baremetal_qemu" run_baremetal_qemu_job
  fi

  wait_jobs
  POOL_SECS=$(( $(date +%s) - T_POOL ))
  echo "  Bounded worker pool complete (${POOL_SECS}s)"
fi

# Run deferred p99 latency chaos test on quiet host if workspace-ci ran alongside other pillars
if should_run_pillar "workspace-ci"; then
  if [[ -f "$STAGE/p99_deferred" ]]; then
    run_deferred_p99_chaos_test
  fi
  WS_SECS=$(cat "$STAGE/workspace_ci_secs" 2>/dev/null || echo 0)
  record_pillar "workspace-ci" "core-distilled" "Cargo clippy + workspace tests + Intent Z3" "PASS" "$WS_SECS"
fi

# Run multicore-gate and shared-regions strictly on a quiet host after the worker pool completes so
# cross-pillar CPU/memory contention never distorts live CPU overlap or smaps_rollup measurements.
if should_run_pillar "multicore-gate"; then
  run_multicore_gate_job
fi
if should_run_pillar "shared-regions"; then
  run_shared_regions_job
fi

# ===========================================================================
# Final Workspace Hygiene Check & Summary Table
# ===========================================================================
assert_scratch_clean "final exit check"
assert_repo_cas_clean "final exit check"

TOTAL_SECS=$(( $(date +%s) - START_ALL ))
PEAK_RAM_STR="N/A"
if [[ -s "$PEAK_RAM_FILE" ]]; then
  PEAK_RAM_KB=$(cat "$PEAK_RAM_FILE" 2>/dev/null || echo 0)
  if [[ "$PEAK_RAM_KB" =~ ^[0-9]+$ ]] && (( PEAK_RAM_KB > 0 )); then
    PEAK_RAM_STR=$(awk -v kb="$PEAK_RAM_KB" 'BEGIN { printf "%.2f GiB", kb / 1048576.0 }')
  fi
fi

echo ""
echo "================================================================================"
echo "  WRELA VERIFICATION SUMMARY (suite=$SUITE, jobs=$JOBS)"
echo "================================================================================"
printf "  %-18s %-15s %-46s %7s  %s\n" "PILLAR" "SUITE" "DESCRIPTION" "TIME" "STATUS"
echo "  ------------------------------------------------------------------------------"
declare -A SUITE_WORK_SECS=()
for _id in "${ALL_PILLAR_ORDER[@]}"; do
  if [[ -f "$TIMING_DIR/${_id}.rec" ]]; then
    IFS='|' read -r _rid _rsuite _rtitle _rstatus _rsecs < "$TIMING_DIR/${_id}.rec"
    printf "  %-18s %-15s %-46s %6ss  %s\n" "$_rid" "$_rsuite" "$_rtitle" "$_rsecs" "$_rstatus"
    SUITE_WORK_SECS["$_rsuite"]=$(( ${SUITE_WORK_SECS[$_rsuite]:-0} + _rsecs ))
  fi
done
echo "  ------------------------------------------------------------------------------"
echo "  Per-suite work totals:"
for _sname in roundtrip core-distilled runtime targets wasm wasm-simd ir portability scale time multicore shared-regions worker lease; do
  if [[ -n "${SUITE_WORK_SECS[$_sname]:-}" ]]; then
    printf "    %-15s : %ss\n" "$_sname" "${SUITE_WORK_SECS[$_sname]}"
  fi
done
if [[ -n "$POOL_SECS" ]]; then
  echo "  Worker pool     : ${POOL_SECS}s wall-clock (bounded <= ${JOBS} slots)"
fi
echo "  TCB strict gate : ${TCB_SECS}s (python3 scripts/check_tcb_boundaries.py --strict)"
echo "  Total wall time : ${TOTAL_SECS}s"
echo "  Peak host RAM   : ${PEAK_RAM_STR} (peak_ram_kb=${PEAK_RAM_KB:-0})"
echo "  Workspace clean : .scratch/ absent, repo .cas/ clean (zero unverified files)"
echo "  OVERALL VERDICT : PASS"
echo "================================================================================"
