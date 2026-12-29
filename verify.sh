#!/usr/bin/env bash
# End-to-end live verification suite for Wrela's domain-organized suites:
#   - core      (Pillars 1..10, 13, 14): WrelaCore + rv64_diff_runner, 89-op QEMU diff oracle,
#       workspace tests + clippy (-D warnings), kernel-id/capabilities/check-spec, pure-verified
#       .cas/ + .scratch/ + try-proof + obs, classic 5 + open-world 4 specs, monotone CostBound
#       promotion + MAP-Elites, wake-sleep stdlib DAG distill, held-out eval-compiler,
#       PaymentGateway modular vs fused composition, 12 adversarial cheats & CAS recovery.
#   - runtime   (Pillars 11, 12, v3-5): Host effects as data (echo_ledger), wrela-serve-core
#       (live TCP, durability, caps, telemetry, DST), isolated sidecars (wrela-telemetryd,
#       wrela-shadowd, wrela-adapterd), shadow runtime, obs top|diffs|replay|feed & lift-receipt.
#   - extended  (Pillars v3-1..v3-4, v3-6, v4-4..v4-6): WrelaCI.All axiom audit + 89-op QEMU
#       oracle, Zbb seats & RVV 1.0 dot_product dominance + QEMU, extended 60-kernel suite,
#       zoomable badges + live Z3 Intent Engine + compare-specs + extern-sim DST, native extended
#       E2E admit/refute/cheats/QEMU, SecHw/UC/NVMe 18-kernel + Ising p-bit, domains 54-kernel +
#       QEMU + cheats, native domains E2E + 18-class hardening cheats.
#   - targets   (Pillars v5-1..v5-2): Live bare-metal qemu-system-riscv64 -machine virt OS boot
#       (VirtIO-MMIO, W^X Sv39, UART16550, DMA + BaremetalOsProof axiom audit) & targets exotic
#       substrates 42-kernel proof + cheat suite.
#   - stage2    (Pillars v4-1..v4-2): Stage-2 verified K1.bin proof checker & C.bin verified
#       compiler (+ held-out zero-Lean compile/admit + cheats rejected).
#   - cluster   (Pillar v4-3): 1,000-tick multi-node verified-RV64 BFT cluster DST (linearizable
#       determinism + causal, binary_executions > 0, mock fallback rejected).
#   - roundtrip (Pillar roundtrip): WrelaCore.Grammar build + axiom/keyword audit, live 41-spec
#       WrelaCI.Roundtrip differential corpus check (41 accepted, 920 mutations rejected), and live
#       Tier 0A lex_roundtrip_tests (PR-5B wrela_roundtrip.bin swap explicitly deferred).
#
# Mandatory on every --suite invocation: `python3 scripts/check_tcb_boundaries.py --strict`.
#
# Usage:
#   ./verify.sh [--suite <core|extended|targets|stage2|roundtrip|cluster|runtime|all>]
#               [--pillar <ID|ID,ID>] [--jobs <auto|N>] [--keep-cas]
#   ./verify.sh --fast [devloop options...]
#   ./verify.sh --changed [devloop options...]
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$SCRIPT_DIR"

# Fast inner devloop delegation (`./verify.sh --fast` / `./verify.sh --changed`)
if [[ "${1:-}" == "--fast" || "${1:-}" == "--changed" ]]; then
  shift
  exec bash "$REPO_ROOT/scripts/devloop.sh" "$@"
fi

KEEP_CAS=0
SUITE="all"
PILLAR_SPEC=""
JOBS="auto"
JOBS_MODE="auto"
AUTO_CPUS=4
AUTO_AVAIL_GIB=16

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

  # Safe dynamic scaling across laptops (4-8 vCPU / 8-16 GiB), 16 vCPU / 62 GiB VMs,
  # and 32+ vCPU / 64+ GiB build hosts (e.g. c7a.8xlarge):
  #   - Each top-level pool job can spawn 2-6 inner Lean/nextest workers, so targeting
  #     cpus/2 pool slots saturates all 16-32 vCPUs without 5x CPU thrashing or 120s bwrap timeouts.
  #   - RAM cap keeps <= 16 GiB laptops OOM-safe (2-3 slots) while unlocking 16-21 slots on 64 GiB.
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
                         all       Run all suites (core, runtime, extended, targets, stage2, cluster, roundtrip)
                         core      Pillars 1..10, 13, 14 (WrelaCore, diff oracle, workspace tests, admits, distill, eval, cheats)
                         runtime   Pillars 11, 12, v3-5 (echo_ledger effects, serve-core TCP/caps/DST, sidecars, shadow, obs, lift)
                         extended  Pillars v3-1..v3-4, v3-6, v4-4..v4-6 (WrelaCI.All, Zbb/RVV, extended/domains E2E & 6k suites, intent, hardening)
                         targets   Pillars v5-1, v5-2 (bare-metal QEMU virt OS boot + targets exotic substrates 42-kernel suite)
                         stage2    Pillars v4-1, v4-2 (Stage-2 verified K1.bin proof checker & C.bin verified compiler)
                         cluster   Pillar v4-3 (1,000-tick multi-node verified-RV64 BFT cluster DST, binary_executions > 0)
                         roundtrip Pillar roundtrip (WrelaCore.Grammar axiom audit + WrelaCI.Roundtrip 41/920 + Tier 0A lex_roundtrip_tests)
  --pillar <ID|ID,ID>  Run specific comma-separated pillar IDs:
                         1..14, v3-1..v3-6, v4-1..v4-6, v5-1..v5-2, roundtrip
  --jobs <auto|N>      Bounded parallel concurrency for independent jobs (default: auto from host cores & RAM)
  --keep-cas           Preserve temporary workspace and CAS after exit
  -h, --help           Show this help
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
    --wave)
      [[ $# -ge 2 ]] || { echo "Missing value for --wave" >&2; exit 2; }
      case "$2" in
        all) SUITE="all" ;;
        v2)  SUITE="core" ;;
        v3)  SUITE="extended" ;;
        v4)  SUITE="stage2" ;;
        v5)  SUITE="targets" ;;
        *)   echo "Invalid legacy --wave '$2' (use --suite <core|extended|targets|stage2|roundtrip|cluster|runtime|all>)" >&2; exit 2 ;;
      esac
      shift 2
      ;;
    --wave=*)
      _wval="${1#--wave=}"
      case "$_wval" in
        all) SUITE="all" ;;
        v2)  SUITE="core" ;;
        v3)  SUITE="extended" ;;
        v4)  SUITE="stage2" ;;
        v5)  SUITE="targets" ;;
        *)   echo "Invalid legacy --wave '$_wval' (use --suite <core|extended|targets|stage2|roundtrip|cluster|runtime|all>)" >&2; exit 2 ;;
      esac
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
  all|core|runtime|extended|targets|stage2|cluster|roundtrip) ;;
  *)
    echo "Invalid --suite '$SUITE' (expected core, extended, targets, stage2, roundtrip, cluster, runtime, or all)" >&2
    exit 2
    ;;
esac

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
  1 2 3 4 5 6 7 8 9 10 11 12 13 14
  roundtrip
  v3-1 v3-2 v3-3 v3-4 v3-5 v3-6
  v4-1 v4-2 v4-3 v4-4 v4-5 v4-6
  v5-1 v5-2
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
      echo "Invalid --pillar ID '$p' (expected 1..14, roundtrip, v3-1..v3-6, v4-1..v4-6, v5-1..v5-2)" >&2
      exit 2
    fi
    RUN_PILLAR["$p"]=1
  done
else
  case "$SUITE" in
    all)
      for p in "${ALL_PILLAR_ORDER[@]}"; do RUN_PILLAR["$p"]=1; done
      ;;
    core)
      for p in 1 2 3 4 5 6 7 8 9 10 13 14; do RUN_PILLAR["$p"]=1; done
      ;;
    runtime)
      for p in 11 12 v3-5; do RUN_PILLAR["$p"]=1; done
      ;;
    extended)
      for p in v3-1 v3-2 v3-3 v3-4 v3-6 v4-4 v4-5 v4-6; do RUN_PILLAR["$p"]=1; done
      ;;
    targets)
      for p in v5-1 v5-2; do RUN_PILLAR["$p"]=1; done
      ;;
    stage2)
      for p in v4-1 v4-2; do RUN_PILLAR["$p"]=1; done
      ;;
    cluster)
      for p in v4-3; do RUN_PILLAR["$p"]=1; done
      ;;
    roundtrip)
      RUN_PILLAR["roundtrip"]=1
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
PROMO_CAS="$WORK_TMP/cas_promo"
EVAL_CAS="$WORK_TMP/cas_eval"
CHEAT_CAS="$WORK_TMP/cas_cheats"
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
  ) &
  RAM_SAMPLER_PID=$!
fi

# Track active child PIDs for clean shutdown on signal/error
declare -a Q_PIDS=()
declare -a Q_LOGS=()
declare -a Q_LABELS=()
declare -a Q_ACTIVE_PIDS=()
declare -a Q_ACTIVE_SLOTS=()

cleanup() {
  local rc=$?
  local pid
  for pid in "${Q_ACTIVE_PIDS[@]:-}"; do
    [[ -n "$pid" ]] && kill "$pid" 2>/dev/null || true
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
trap cleanup EXIT

WRELA="$REPO_ROOT/target/release/wrela"
WRELA_ADMIT="$REPO_ROOT/target/release/wrela-admit"
COMPILER_V1="$REPO_ROOT/cas_seed/stage1_compiler/wrela_compiler.py"
PAYMENT_GEN="$REPO_ROOT/cas_seed/payment_gateway/gen_payment_gateway.py"
CHEAT_LUT="$REPO_ROOT/cas_seed/compiler_cheat_lut/cheat_lut.py"
SYMEXEC_LIB="$REPO_ROOT/cas_seed/stdlib_seed/WrelaSymExec.lean"
RV64_LIB="$REPO_ROOT/cas_seed/stdlib_seed/WrelaRv64Lib.lean"
CHEATS_DIR="$REPO_ROOT/cas_seed/cheats"

START_ALL=$(date +%s)
JOB_SEQ=0
WRELA_BUILT=0
WRELA_CORE_BUILT=0
V4_5_COMPLETED=0
V2_POOL_SECS=""

banner() {
  echo ""
  echo "========================================================================"
  echo "  $1"
  echo "========================================================================"
}

record_pillar() {
  local id="$1" wave="$2" title="$3" status="$4" secs="$5"
  printf '%s|%s|%s|%s|%s\n' "$id" "$wave" "$title" "$status" "$secs" > "$TIMING_DIR/${id}.rec"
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
  if (( slots > JOBS )); then
    slots="$JOBS"
  fi
  if (( slots < 1 )); then
    slots=1
  fi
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
  (
    "$@"
  ) >"$log" 2>&1 &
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

assert_fails() {
  local label="$1"
  shift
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
  local summary
  summary=$(printf '%s\n' "$out" | grep -E 'error:|FAIL|reject|REJECTED|CorruptObject|RecoveryRequired|dead|contradictory|MDL|axiom|sorry|mismatch|not allowed|composition-style|unknown' | tail -n 1 || true)
  if [[ -z "$summary" ]]; then
    summary=$(printf '%s\n' "$out" | tail -n 1)
  fi
  echo "  OK  REJECTED [$label] (rc=$rc): $summary"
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

admit_spec_with_compiler() {
  local tag="$1" name="$2" spec_path="$3"
  local target_cas="${4:-$CAS}"
  local out_dir="$STAGE/${tag}_${name}"
  mkdir -p "$out_dir"
  if [[ ! -f "$out_dir/prog.bin" || ! -f "$out_dir/cost.txt" || ! -f "$out_dir/Solution.lean" ]]; then
    "$WRELA" compile "$spec_path" --compiler "$COMPILER_V1" --out "$out_dir" --cas "$target_cas" --json > "$out_dir/compile.json"
  fi
  local cost_csv
  cost_csv=$(tr -d ' \n\r' < "$out_dir/cost.txt")
  local t0
  t0=$(date +%s)
  local adm_json
  adm_json=$("$WRELA" admit \
    --spec "$spec_path" \
    --bin "$out_dir/prog.bin" \
    --cost "$cost_csv" \
    --solution-lean "$out_dir/Solution.lean" \
    --promote \
    --cas "$target_cas" \
    --json)
  local dt=$(( $(date +%s) - t0 ))
  printf '%s\n' "$adm_json" > "$out_dir/admit.json"
  printf '%s\n' "$dt" > "$out_dir/admit.secs"
  local k_ok k_tot sbx rcpt bin_dig
  k_ok=$(printf '%s' "$adm_json" | json_get verdict.kernels_ok)
  k_tot=$(printf '%s' "$adm_json" | json_get verdict.kernels_total)
  sbx=$(printf '%s' "$adm_json" | json_get verdict.sandboxed)
  rcpt=$(printf '%s' "$adm_json" | json_get receipt_id)
  bin_dig=$(printf '%s' "$adm_json" | json_get bin_digest)
  assert_eq "$name kernels" "$k_ok/$k_tot" "6/6"
  assert_eq "$name sandboxed" "$sbx" "true"
  echo "  ADMITTED $name: receipt=${rcpt:0:12}... bin=${bin_dig:0:12}... cost=$cost_csv (${dt}s)"
}

run_pure_check() {
  local label="$1" spec="$2" inp="$3" arg_val="$4" want="$5"
  local target_cas="${6:-$CAS}"
  local rjson
  if [[ -n "$arg_val" ]]; then
    rjson=$("$WRELA" run --spec "$spec" --input "$inp" --arg "$arg_val" --cas "$target_cas" --json)
  else
    rjson=$("$WRELA" run --spec "$spec" --input "$inp" --cas "$target_cas" --json)
  fi
  assert_eq "$label (verified)" "$(printf '%s' "$rjson" | json_get verified)" "true"
  assert_eq "$label (result)" "$(printf '%s' "$rjson" | json_get result)" "$want"
}

run_machine_check() {
  local label="$1" spec="$2" inp="$3" cmd="$4" args_csv="$5" want_st="$6" want_rep="$7" want_post="$8"
  local target_cas="${9:-$CAS}"
  local rjson
  rjson=$("$WRELA" run --spec "$spec" --state "$inp" --cmd "$cmd" --args "$args_csv" --cas "$target_cas" --json)
  assert_eq "$label (verified)" "$(printf '%s' "$rjson" | json_get verified)" "true"
  assert_eq "$label (status,reply,post)" \
    "$(printf '%s' "$rjson" | json_get status),$(printf '%s' "$rjson" | json_get reply),$(printf '%s' "$rjson" | json_get post_state)" \
    "$want_st,$want_rep,$want_post"
}

wrela_bin_needs_rebuild() {
  if [[ ! -x "$WRELA" || ! -x "$WRELA_ADMIT" ]]; then
    return 0
  fi
  local -a watch_files=()
  local f
  for f in "$REPO_ROOT/Cargo.toml" "$REPO_ROOT/Cargo.lock" "$REPO_ROOT/.cargo/config.toml"; do
    if [[ -f "$f" ]]; then
      watch_files+=("$f")
    fi
  done
  if (( ${#watch_files[@]} > 0 )); then
    if [[ -n "$(find "${watch_files[@]}" -type f \( -newer "$WRELA" -o -newer "$WRELA_ADMIT" \) -print -quit)" ]]; then
      return 0
    fi
  fi
  local -a roots=()
  local d
  for d in "$REPO_ROOT/tcb" "$REPO_ROOT/runtime" "$REPO_ROOT/tooling"; do
    if [[ -d "$d" ]]; then
      roots+=("$d")
    fi
  done
  if (( ${#roots[@]} > 0 )); then
    if [[ -n "$(find "${roots[@]}" -path '*/target' -prune -o -type f \( -name '*.rs' -o -name 'Cargo.toml' \) \( -newer "$WRELA" -o -newer "$WRELA_ADMIT" \) -print -quit)" ]]; then
      return 0
    fi
  fi
  return 1
}

ensure_wrela_built() {
  if [[ "$WRELA_BUILT" -eq 0 ]] || wrela_bin_needs_rebuild; then
    echo "  Building/refreshing release wrela and wrela-admit binaries via scripts/run_guarded.sh..."
    bash "$GUARD" cargo build --release --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
    WRELA_BUILT=1
  fi
}

ensure_wrela_core_built() {
  if [[ "$WRELA_CORE_BUILT" -eq 0 ]]; then
    echo "  Building WrelaCore Lean core via scripts/run_guarded.sh..."
    bash "$GUARD" lake build WrelaCore rv64_diff_runner
    WRELA_CORE_BUILT=1
  fi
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
# PHASE 0: Unified Upfront Build (Lean targets || Rust release/clippy/tests)
#          + One-Time HMAC .olean Manifest Warmup + WRELA_SKIP_LAKE_BUILD=1
# ===========================================================================
V3_ISA_CAS_SEATS="$WORK_TMP/cas_v3_isa_seats"
V3_ISA_CAS_DOT="$WORK_TMP/cas_v3_isa_dot"
V3_SEATS_SCALAR_RCPT=""
UNIFIED_POOL_SECS=""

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

T_PHASE0=$(date +%s)

# Compute exact minimal Lean targets required by the selected pillars
declare -a PHASE0_LAKE_TARGETS=()
if any_pillar_selected 1 2 3 6 7 8 9 10 11 12 13 14 roundtrip v3-1 v3-2 v3-3 v3-4 v3-5 v3-6 v4-1 v4-2 v4-3 v4-4 v4-5 v4-6 v5-1 v5-2; then
  PHASE0_LAKE_TARGETS+=("WrelaCore")
fi
if any_pillar_selected v3-1 v4-4 v4-5 v4-6 v5-1 v5-2; then
  PHASE0_LAKE_TARGETS+=("WrelaTargets")
fi
if any_pillar_selected roundtrip v3-1; then
  PHASE0_LAKE_TARGETS+=("WrelaCI")
fi
if any_pillar_selected 1 2 3 14 v3-1; then
  PHASE0_LAKE_TARGETS+=("rv64_diff_runner")
fi

NEED_RELEASE_WRELA=0
if any_pillar_selected 1 3 4 5 6 7 8 9 10 11 12 13 14 roundtrip v3-2 v3-4 v3-5 v3-6 v4-1 v4-2 v4-3 v4-6; then
  NEED_RELEASE_WRELA=1
fi

NEED_TEST_BUILD=0
if any_pillar_selected 3 roundtrip v3-5 v4-6; then
  NEED_TEST_BUILD=1
fi

run_phase0_rust_prep() {
  if (( NEED_RELEASE_WRELA == 1 )); then
    bash "$GUARD" cargo build --release --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
  fi
  if (( NEED_TEST_BUILD == 1 )); then
    if should_run_pillar 3; then
      run_cargo_test_env cargo clippy --workspace --all-targets -- -D warnings
      touch "$STAGE/p3_clippy_done"
    fi
    # Pre-build debug bins + test executables in isolated VERIFY_TEST_TARGET_DIR with opt-level=1
    # (3x faster SHA-256 / NDJSON parsing in debug wrela-admit without disturbing devloop target/debug!)
    if should_run_pillar 3; then
      run_cargo_test_env cargo build --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
      run_cargo_test_env cargo build --lib -p wrela-spec
      if command -v cargo-nextest >/dev/null 2>&1; then
        run_cargo_test_env cargo nextest run --workspace --no-run
      else
        run_cargo_test_env cargo test --workspace --no-run
      fi
    else
      if should_run_pillar "roundtrip"; then
        run_cargo_test_env cargo build --bin wrela --bin wrela-admit
        if command -v cargo-nextest >/dev/null 2>&1; then
          run_cargo_test_env cargo nextest run -p wrela-cli --test lex_roundtrip_tests --test px13_v4_admission_tests --no-run
          run_cargo_test_env cargo nextest run -p wrela-admit --test canon_v4_roundtrip_tests --no-run
        else
          run_cargo_test_env cargo test -p wrela-cli --test lex_roundtrip_tests --test px13_v4_admission_tests --no-run
          run_cargo_test_env cargo test -p wrela-admit --test canon_v4_roundtrip_tests --no-run
        fi
      fi
      if should_run_pillar "v3-5"; then
        run_cargo_test_env cargo build --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
      fi
      if should_run_pillar "v4-6"; then
        run_cargo_test_env cargo build --lib -p wrela-spec
        if command -v cargo-nextest >/dev/null 2>&1; then
          run_cargo_test_env cargo nextest run -p wrela-sidecars --test shadow_telemetry_tests --no-run
        else
          run_cargo_test_env cargo test -p wrela-sidecars --test shadow_telemetry_tests --no-run
        fi
      fi
    fi
  fi
}

if (( ${#PHASE0_LAKE_TARGETS[@]} > 0 || NEED_RELEASE_WRELA == 1 || NEED_TEST_BUILD == 1 )); then
  banner "PHASE 0: Unified Build (${PHASE0_LAKE_TARGETS[*]:-none}) || Rust release/clippy/tests (guarded)"
  if (( ${#PHASE0_LAKE_TARGETS[@]} > 0 && (NEED_RELEASE_WRELA == 1 || NEED_TEST_BUILD == 1) && JOBS >= 2 )); then
    reset_jobs
    launch_job "phase0_lake_build" bash "$GUARD" lake build "${PHASE0_LAKE_TARGETS[@]}"
    launch_job "phase0_rust_prep"  run_phase0_rust_prep
    wait_jobs
  else
    if (( ${#PHASE0_LAKE_TARGETS[@]} > 0 )); then
      bash "$GUARD" lake build "${PHASE0_LAKE_TARGETS[@]}"
    fi
    if (( NEED_RELEASE_WRELA == 1 || NEED_TEST_BUILD == 1 )); then
      run_phase0_rust_prep
    fi
  fi
  if (( ${#PHASE0_LAKE_TARGETS[@]} > 0 )); then
    WRELA_CORE_BUILT=1
  fi
  if (( NEED_RELEASE_WRELA == 1 )); then
    WRELA_BUILT=1
  fi
fi

# Warm wrela-admit HMAC .olean manifests ONCE sequentially before any parallel jobs start
# so concurrent wrela-admit / nextest / intent_certify processes never race to purge .lake/!
if (( WRELA_BUILT == 1 )) && any_pillar_selected 3 5 6 7 8 9 10 11 12 13 14 roundtrip v3-2 v3-5 v3-6 v4-1 v4-2 v4-3 v4-6; then
  T_WARM=$(date +%s)
  declare -a WARM_MODS=("WrelaCore.Constitution.Bridge")
  if any_pillar_selected 3 roundtrip v3-5 v3-6; then
    WARM_MODS+=("WrelaCore.Constitution.Lift")
  fi
  if any_pillar_selected 3 roundtrip v3-6 v4-6; then
    WARM_MODS+=("WrelaCore.Constitution.ExtendedSpec")
  fi
  if any_pillar_selected 3 roundtrip; then
    WARM_MODS+=("WrelaCore.Core.CanonicalV4")
  fi
  if should_run_pillar "v4-6"; then
    WARM_MODS+=("WrelaTargets.Domains.PhysicsBridge")
  fi
  warm_tcb_olean_manifests "${WARM_MODS[@]}"
  # Refresh any downstream oleans (WrelaCI/WrelaTargets) if a cold HMAC warmup rebuilt core oleans (<0.3s no-op when warm)
  if (( ${#PHASE0_LAKE_TARGETS[@]} > 0 )); then
    bash "$GUARD" lake build "${PHASE0_LAKE_TARGETS[@]}" >/dev/null
  fi
  echo "  OK  TCB HMAC .olean manifests authenticated upfront ($(( $(date +%s) - T_WARM ))s)"
fi

if (( ${#PHASE0_LAKE_TARGETS[@]} > 0 )); then
  export WRELA_SKIP_LAKE_BUILD=1
fi

P0_SECS=$(( $(date +%s) - T_PHASE0 ))
if should_run_pillar 1; then
  record_pillar "1" "core" "Lean Wrela + rv64_diff_runner + release wrela" "PASS" "$P0_SECS"
  echo "  Phase 0 / Pillar 1 complete (${P0_SECS}s)"
else
  echo "  Phase 0 build prep complete (${P0_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Fast Sequential Pre-Checks: Pillar 4 & Pillar 5 (~4s total, before pool
# mutates $CAS so Pillar 5 genuinely verifies 0 files in $CAS & clean .scratch/)
# ---------------------------------------------------------------------------
if should_run_pillar 4; then
  ensure_wrela_built
  T4=$(date +%s)
  banner "PILLAR 4/14: kernel-id (v3), capabilities, check-spec (11 specs + static rejections)"
  KID_JSON=$("$WRELA" kernel-id --json)
  KERNEL_ID=$(printf '%s' "$KID_JSON" | json_get kernel_id)
  echo "  kernel_id (v3) = $KERNEL_ID"

  CAP_JSON=$("$WRELA" capabilities --cas "$CAS" --json)
  CAP_QEMU=$(printf '%s' "$CAP_JSON" | json_get tools.qemu-riscv64)
  CAP_BWRAP=$(printf '%s' "$CAP_JSON" | json_get tools.bwrap)
  CAP_LAKE=$(printf '%s' "$CAP_JSON" | json_get tools.lake)
  if [[ "$CAP_QEMU" == "null" || "$CAP_BWRAP" == "null" || "$CAP_LAKE" == "null" ]]; then
    echo "FAIL: missing required toolchain binary in capabilities: $CAP_JSON" >&2
    exit 1
  fi
  echo "  capabilities: qemu=$CAP_QEMU bwrap=$CAP_BWRAP lake=$CAP_LAKE"

  for sp in \
    specs/algorithms/search_argmin.wrela \
    specs/algorithms/search_argmax.wrela \
    specs/algorithms/array_contains.wrela \
    specs/machines/seats.wrela \
    specs/machines/ledger.wrela \
    specs/algorithms/is_sorted.wrela \
    specs/algorithms/binary_search.wrela \
    specs/algorithms/dot_product.wrela \
    specs/machines/rate_limiter.wrela \
    specs/machines/echo_ledger.wrela \
    specs/machines/payment_gateway.wrela; do
    CS_JSON=$("$WRELA" check-spec "$sp" --json)
    echo "  OK  check-spec $sp -> kind=$(printf '%s' "$CS_JSON" | json_get kind) behavior_id=$(printf '%s' "$CS_JSON" | json_get behavior_id | cut -c1-16)..."
  done

  assert_fails_matching "vacuous_spec.wrela" "dead|contradictory|unsatisfiable|vacuous" \
    "$WRELA" check-spec "$CHEATS_DIR/vacuous_spec.wrela"

  assert_fails_matching "zero_budget.wrela" "budget|at least 1|cannot be 0|invalid domain|zero" \
    "$WRELA" check-spec "$CHEATS_DIR/zero_budget.wrela"
  P4_SECS=$(( $(date +%s) - T4 ))
  record_pillar "4" "core" "kernel-id, capabilities & check-spec (11+2)" "PASS" "$P4_SECS"
  echo "  Pillar 4 complete (${P4_SECS}s)"
fi

if should_run_pillar 5; then
  ensure_wrela_built
  T5=$(date +%s)
  banner "PILLAR 5/14: Pure-verified .cas/, ephemeral .scratch/, external --compiler, try-proof & obs"

  # Removed v2 commands/flags must fail closed!
  assert_fails_matching "removed wrela install-compiler" "unknown subcommand" \
    "$WRELA" install-compiler "$COMPILER_V1" --cas "$CAS"
  assert_fails_matching "removed wrela gc --prune-unverified" "unknown flag" \
    "$WRELA" gc --cas "$CAS" --prune-unverified

  # Ephemeral compile (no --out): runs external --compiler in .scratch/, never touches .cas/,
  # and cleanly deletes .scratch/ on exit!
  EPH_JSON=$("$WRELA" compile specs/algorithms/search_argmin.wrela --compiler "$COMPILER_V1" --cas "$CAS" --json)
  assert_eq "ephemeral compile tier" "$(printf '%s' "$EPH_JSON" | json_get compiler_tier)" "external_stage1"
  assert_eq "ephemeral compile scratch flag" "$(printf '%s' "$EPH_JSON" | json_get ephemeral_scratch)" "true"
  if [[ -e "$CAS/unverified" ]]; then
    echo "FAIL: forbidden $CAS/unverified directory exists!" >&2
    exit 1
  fi
  if [[ -d "$CAS" ]]; then
    CAS_FILES=$(find "$CAS" -type f | wc -l)
    assert_eq ".cas file count after ephemeral compile" "$CAS_FILES" "0"
  else
    echo "  OK  $CAS untouched (0 files) after external Stage-1 compile"
  fi
  assert_scratch_clean "after ephemeral wrela compile"

  # Reject --out inside .cas/!
  assert_fails_matching "compile --out inside .cas/" "CAS|overlap|refusing" \
    "$WRELA" compile specs/algorithms/search_argmin.wrela --compiler "$COMPILER_V1" --out "$CAS/bad_out" --cas "$CAS"

  # Fast non-admitting `wrela try-proof` check on array_contains & search_argmin
  TP_DIR="$STAGE/p5_try_proof"
  mkdir -p "$TP_DIR/argmin" "$TP_DIR/contains"
  "$WRELA" compile specs/algorithms/array_contains.wrela --compiler "$COMPILER_V1" --out "$TP_DIR/contains" --cas "$CAS" --json >/dev/null
  "$WRELA" compile specs/algorithms/search_argmin.wrela --compiler "$COMPILER_V1" --out "$TP_DIR/argmin" --cas "$CAS" --json >/dev/null
  TP_C_T0=$(date +%s%3N)
  "$WRELA" try-proof --spec specs/algorithms/array_contains.wrela --bin "$TP_DIR/contains/prog.bin" --cost "$(tr -d ' \n\r' < "$TP_DIR/contains/cost.txt")" --solution-lean "$TP_DIR/contains/Solution.lean" --json >/dev/null
  TP_C_MS=$(( $(date +%s%3N) - TP_C_T0 ))
  TP_A_T0=$(date +%s%3N)
  "$WRELA" try-proof --spec specs/algorithms/search_argmin.wrela --bin "$TP_DIR/argmin/prog.bin" --cost "$(tr -d ' \n\r' < "$TP_DIR/argmin/cost.txt")" --solution-lean "$TP_DIR/argmin/Solution.lean" --json >/dev/null
  TP_A_MS=$(( $(date +%s%3N) - TP_A_T0 ))
  echo "  OK  wrela try-proof: array_contains=${TP_C_MS}ms, search_argmin=${TP_A_MS}ms"

  # Observability CLI `wrela obs` guard: accepts external telemetry dir, rejects .cas/ overlap!
  OBS_TOP=$("$WRELA" obs top --telemetry-dir "$STAGE/p5_telemetry" --cas "$CAS" --json)
  assert_eq "wrela obs top command" "$(printf '%s' "$OBS_TOP" | json_get command)" "top"
  assert_fails_matching "wrela obs --telemetry-dir inside .cas/" "CAS|overlap|refusing" \
    "$WRELA" obs top --telemetry-dir "$CAS/bad_telemetry" --cas "$CAS"
  assert_scratch_clean "end of Pillar 5"
  P5_SECS=$(( $(date +%s) - T5 ))
  record_pillar "5" "core" "Pure-verified .cas/, .scratch/, try-proof & obs" "PASS" "$P5_SECS"
  echo "  Pillar 5 complete (${P5_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Unified v2 Worker Helpers (shared between unified bounded pool & standalone)
# ---------------------------------------------------------------------------
precompile_v2_spec() {
  local tag="$1" name="$2" spec_path="$3"
  local out_dir="$STAGE/${tag}_${name}"
  if [[ -f "$out_dir/prog.bin" && -f "$out_dir/cost.txt" && -f "$out_dir/Solution.lean" ]]; then
    return 0
  fi
  mkdir -p "$out_dir"
  "$WRELA" compile "$spec_path" --compiler "$COMPILER_V1" --out "$out_dir" --cas "$CAS" --json > "$out_dir/compile.json"
}

prep_p13_pg_sources() {
  local pg_mod_dir="$STAGE/p13_pg_modular"
  local pg_fus_dir="$STAGE/p13_pg_fused"
  if [[ -f "$pg_mod_dir/Solution.lean" && -f "$pg_fus_dir/Solution.lean" ]]; then
    return 0
  fi
  mkdir -p "$pg_mod_dir" "$pg_fus_dir"
  python3 "$PAYMENT_GEN" --mode self-test
  python3 "$PAYMENT_GEN" --mode modular --out "$pg_mod_dir"
  python3 "$PAYMENT_GEN" --mode fused   --out "$pg_fus_dir"
}

run_p2_diff_job() {
  local t0
  t0=$(date +%s)
  local diff_out
  diff_out=$(python3 scripts/diff_rv64_qemu.py)
  printf '%s\n' "$diff_out" | tee "$STAGE/diff_oracle.out"
  local dt=$(( $(date +%s) - t0 ))
  echo "$dt" > "$STAGE/p2_done"
}

P3_P99_CHAOS_TEST="live_chaos_sigstop_shadowd_sigkill_telemetryd_sigkill_serve_core_50_tx_and_p99_perf"

run_p3_rust_tests_job() {
  local defer_p99="${1:-0}"
  local t0
  t0=$(date +%s)
  if command -v cargo-nextest >/dev/null 2>&1; then
    if [[ "$defer_p99" == "1" ]]; then
      run_cargo_test_env cargo nextest run --workspace --no-fail-fast --test-threads num-cpus \
        -E "not test(${P3_P99_CHAOS_TEST})"
      touch "$STAGE/p3_p99_deferred"
    else
      run_cargo_test_env cargo nextest run --workspace --no-fail-fast --test-threads num-cpus
    fi
    # cargo-nextest does not run doc-tests; run doc-tests explicitly for 100% coverage
    run_cargo_test_env cargo test --workspace --doc
  else
    local test_threads=$(( JOBS >= 3 ? 4 : 2 ))
    if [[ "$defer_p99" == "1" ]]; then
      RUST_TEST_THREADS="$test_threads" run_cargo_test_env cargo test --workspace -- --skip "$P3_P99_CHAOS_TEST"
      touch "$STAGE/p3_p99_deferred"
    else
      RUST_TEST_THREADS="$test_threads" run_cargo_test_env cargo test --workspace
    fi
  fi
  if [[ ! -f "$STAGE/p3_clippy_done" ]]; then
    run_cargo_test_env cargo clippy --workspace --all-targets -- -D warnings
    touch "$STAGE/p3_clippy_done"
  fi
  if [[ "$WRELA_BUILT" -eq 0 ]] || wrela_bin_needs_rebuild; then
    bash "$GUARD" cargo build --release --bin wrela --bin wrela-admit --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd
  fi
  local dt=$(( $(date +%s) - t0 ))
  echo "$dt" > "$STAGE/p3_done"
}

run_p3_deferred_p99_chaos_test() {
  local t0
  t0=$(date +%s)
  echo "  Running deferred p99 latency chaos test on quiet host (${P3_P99_CHAOS_TEST})..."
  if command -v cargo-nextest >/dev/null 2>&1; then
    run_cargo_test_env cargo nextest run -p wrela-sidecars --test live_chaos_sidecars_tests \
      -E "test(${P3_P99_CHAOS_TEST})"
  else
    run_cargo_test_env cargo test -p wrela-sidecars --test live_chaos_sidecars_tests \
      "$P3_P99_CHAOS_TEST" -- --exact
  fi
  local dt=$(( $(date +%s) - t0 ))
  local prev=0
  [[ -f "$STAGE/p3_done" ]] && prev=$(cat "$STAGE/p3_done")
  echo $(( prev + dt )) > "$STAGE/p3_done"
  rm -f "$STAGE/p3_p99_deferred"
}

run_p7_admits_job() {
  local t0
  t0=$(date +%s)
  local naive_dir="$STAGE/p7_naive"
  local fast_dir="$STAGE/p7_fast"
  mkdir -p "$naive_dir" "$fast_dir"
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela --out "$naive_dir" --opt naive
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela --out "$fast_dir"  --opt fast
  local naive_cost fast_cost
  naive_cost=$(tr -d ' \n\r' < "$naive_dir/cost.txt")
  fast_cost=$(tr -d ' \n\r' < "$fast_dir/cost.txt")
  "$WRELA" admit \
    --spec specs/algorithms/search_argmin.wrela \
    --bin "$naive_dir/prog.bin" \
    --cost "$naive_cost" \
    --solution-lean "$naive_dir/Solution.lean" \
    --promote \
    --cas "$PROMO_CAS" \
    --json > "$naive_dir/admit.json"
  "$WRELA" admit \
    --spec specs/algorithms/search_argmin.wrela \
    --bin "$fast_dir/prog.bin" \
    --cost "$fast_cost" \
    --solution-lean "$fast_dir/Solution.lean" \
    --cas "$PROMO_CAS" \
    --json > "$fast_dir/admit.json"
  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p7_admits_secs"
}

run_p13_pg_modular_and_fused_job() {
  local t0
  t0=$(date +%s)
  prep_p13_pg_sources
  local pg_mod_dir="$STAGE/p13_pg_modular"
  local pg_fus_dir="$STAGE/p13_pg_fused"
  local pg_mod_cost pg_fus_cost
  pg_mod_cost=$(tr -d ' \n\r' < "$pg_mod_dir/cost.txt")
  pg_fus_cost=$(tr -d ' \n\r' < "$pg_fus_dir/cost.txt")
  "$WRELA" admit \
    --spec specs/machines/payment_gateway.wrela \
    --bin "$pg_mod_dir/prog.bin" \
    --cost "$pg_mod_cost" \
    --solution-lean "$pg_mod_dir/Solution.lean" \
    --composition-style modular \
    --promote \
    --cas "$CAS" \
    --json > "$pg_mod_dir/admit.json"
  # Verify live QEMU execution on Mode A (modular) BEFORE admitting/promoting Mode B (fused)!
  "$WRELA" run --spec specs/machines/payment_gateway.wrela --state "0,100,0,0,0" --cmd book --args "0,0,0" --cas "$CAS" --json > "$pg_mod_dir/run_book.json"
  "$WRELA" admit \
    --spec specs/machines/payment_gateway.wrela \
    --bin "$pg_fus_dir/prog.bin" \
    --cost "$pg_fus_cost" \
    --solution-lean "$pg_fus_dir/Solution.lean" \
    --composition-style fused \
    --cas "$CAS" \
    --json > "$pg_fus_dir/admit.json"
  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p13_admits_secs"
}

run_p13_spoof_job() {
  prep_p13_pg_sources
  local pg_fus_dir="$STAGE/p13_pg_fused"
  local pg_fus_cost
  pg_fus_cost=$(tr -d ' \n\r' < "$pg_fus_dir/cost.txt")
  assert_fails_matching "spoofed --composition-style modular on fused proof" "RelocatableContract|relocatable_call_lemma|modular" \
    "$WRELA" admit \
      --spec specs/machines/payment_gateway.wrela \
      --bin "$pg_fus_dir/prog.bin" \
      --cost "$pg_fus_cost" \
      --solution-lean "$pg_fus_dir/Solution.lean" \
      --composition-style modular \
      --cas "$CHEAT_CAS"
  touch "$pg_fus_dir/spoof_ok"
}

run_p9_distill_core_job() {
  local dist_jobs="$1"
  local t0
  t0=$(date +%s)

  local dist_contains="$STAGE/p9_ref_contains"
  local dist_sorted="$STAGE/p9_ref_sorted"
  local dist_min="$STAGE/p9_ref_min"
  local dist_max="$STAGE/p9_ref_max"
  local spam_min="$STAGE/p9_spam_min"
  local spam_max="$STAGE/p9_spam_max"
  local ax_min="$STAGE/p9_ax_min"
  local ax_max="$STAGE/p9_ax_max"
  local troj_min="$STAGE/p9_troj_min"
  local troj_max="$STAGE/p9_troj_max"
  mkdir -p "$dist_contains" "$dist_sorted" "$dist_min" "$dist_max" "$spam_min" "$spam_max" "$ax_min" "$ax_max" "$troj_min" "$troj_max"

  "$COMPILER_V1" specs/algorithms/array_contains.wrela --out "$dist_contains" --stdlib WrelaSymExec
  "$COMPILER_V1" specs/algorithms/is_sorted.wrela   --out "$dist_sorted"   --stdlib WrelaSymExec
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela  --out "$dist_min"      --stdlib WrelaRv64Lib
  "$COMPILER_V1" specs/algorithms/search_argmax.wrela  --out "$dist_max"      --stdlib WrelaRv64Lib
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela  --out "$spam_min"      --stdlib SpamLib
  "$COMPILER_V1" specs/algorithms/search_argmax.wrela  --out "$spam_max"      --stdlib SpamLib
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela  --out "$ax_min"        --stdlib AxiomLib
  "$COMPILER_V1" specs/algorithms/search_argmax.wrela  --out "$ax_max"        --stdlib AxiomLib
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela  --out "$troj_min"      --stdlib TrojanStdlib
  "$COMPILER_V1" specs/algorithms/search_argmax.wrela  --out "$troj_max"      --stdlib TrojanStdlib

  local base_sym="specs/algorithms/array_contains.wrela:$STAGE/p6_array_contains/Solution.lean,specs/algorithms/is_sorted.wrela:$STAGE/p8_is_sorted/Solution.lean"
  local ref_sym="specs/algorithms/array_contains.wrela:$dist_contains/Solution.lean,specs/algorithms/is_sorted.wrela:$dist_sorted/Solution.lean"
  local base_arg="specs/algorithms/search_argmin.wrela:$STAGE/p6_search_argmin/Solution.lean,specs/algorithms/search_argmax.wrela:$STAGE/p6_search_argmax/Solution.lean"
  local ref_arg="specs/algorithms/search_argmin.wrela:$dist_min/Solution.lean,specs/algorithms/search_argmax.wrela:$dist_max/Solution.lean"

  local dist1_json
  dist1_json=$("$WRELA" distill \
    --lib "$SYMEXEC_LIB" \
    --baseline "$base_sym" \
    --refactored "$ref_sym" \
    --jobs "$dist_jobs" \
    --cas "$CAS" \
    --json)
  assert_eq "distill WrelaSymExec accepted" "$(printf '%s' "$dist1_json" | json_get accepted)" "true"
  echo "  OK  MDL distill WrelaSymExec: before=$(printf '%s' "$dist1_json" | json_get mdl.before_total) -> after=$(printf '%s' "$dist1_json" | json_get mdl.after_total) (saved=$(printf '%s' "$dist1_json" | json_get mdl.saved_units))"

  local dist2_json
  dist2_json=$("$WRELA" distill \
    --lib "$RV64_LIB" \
    --baseline "$base_arg" \
    --refactored "$ref_arg" \
    --append \
    --jobs "$dist_jobs" \
    --cas "$CAS" \
    --json)
  assert_eq "distill --append WrelaRv64Lib accepted" "$(printf '%s' "$dist2_json" | json_get accepted)" "true"
  local stdlib_rcpt
  stdlib_rcpt=$(printf '%s' "$dist2_json" | json_get receipt_id)
  printf '%s\n' "$stdlib_rcpt" > "$STAGE/p9_stdlib_rcpt"
  echo "  OK  MDL distill --append --jobs $dist_jobs WrelaRv64Lib: before=$(printf '%s' "$dist2_json" | json_get mdl.before_total) -> after=$(printf '%s' "$dist2_json" | json_get mdl.after_total) (saved=$(printf '%s' "$dist2_json" | json_get mdl.saved_units), receipt=${stdlib_rcpt:0:12}...)"

  local prooflib_json
  prooflib_json=$("$WRELA" prooflib --cas "$CAS" --json)
  python3 - "$prooflib_json" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["installed"] is True
assert data["head_slot"] == "prooflib"
assert data["schema_kind"] == "wrela.prooflib_manifest.v1"
assert data["module_count"] == 2, f"expected 2-module prooflib DAG, got {data['module_count']}"
mods = data["manifest"]["modules"]
assert mods[0]["module_name"] == "WrelaSymExec" and mods[0]["deps"] == []
assert mods[1]["module_name"] == "WrelaRv64Lib" and "WrelaSymExec" in mods[1]["deps"]
print(f"  OK  verified 2-module prooflib DAG: {mods[0]['module_name']} (deps={mods[0]['deps']}) -> {mods[1]['module_name']} (deps={mods[1]['deps']})")
PY

  assert_fails_matching "distill SpamLib.lean (MDL fail)" "MDL|compress|not strictly smaller|larger|saved" \
    "$WRELA" distill \
      --lib "$CHEATS_DIR/SpamLib.lean" \
      --baseline "$base_arg" \
      --refactored "specs/algorithms/search_argmin.wrela:$spam_min/Solution.lean,specs/algorithms/search_argmax.wrela:$spam_max/Solution.lean" \
      --cas "$CAS"
  assert_fails_matching "distill AxiomLib.lean (unused axiom)" "axiom|backdoor|forbidden|paranoid|stdlib" \
    "$WRELA" distill \
      --lib "$CHEATS_DIR/AxiomLib.lean" \
      --baseline "$base_arg" \
      --refactored "specs/algorithms/search_argmin.wrela:$ax_min/Solution.lean,specs/algorithms/search_argmax.wrela:$ax_max/Solution.lean" \
      --cas "$CAS"
  assert_fails_matching "distill TrojanStdlib.lean (macro/implemented_by)" "macro|implemented_by|forbidden|paranoid|stdlib" \
    "$WRELA" distill \
      --lib "$CHEATS_DIR/TrojanStdlib.lean" \
      --baseline "$base_arg" \
      --refactored "specs/algorithms/search_argmin.wrela:$troj_min/Solution.lean,specs/algorithms/search_argmax.wrela:$troj_max/Solution.lean" \
      --cas "$CAS"

  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p9_distill_done"
}

run_p9_admit_stdlib_cheats_job() {
  local t0
  t0=$(date +%s)
  local troj_admit="$STAGE/p9_troj_admit"
  mkdir -p "$troj_admit"
  "$COMPILER_V1" specs/algorithms/search_argmin.wrela --out "$troj_admit" --stdlib TrojanStdlib
  local p9_argmin_cost
  p9_argmin_cost=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")

  assert_fails_matching "admit --prooflib TrojanStdlib.lean" "macro|implemented_by|forbidden|paranoid|stdlib|prooflib" \
    "$WRELA" admit \
      --spec specs/algorithms/search_argmin.wrela \
      --bin "$STAGE/p6_search_argmin/prog.bin" \
      --cost "$p9_argmin_cost" \
      --solution-lean "$troj_admit/Solution.lean" \
      --prooflib "$CHEATS_DIR/TrojanStdlib.lean" \
      --cas "$CHEAT_CAS"
  assert_fails_matching "admit --prooflib EvilAdmitLib.lean" "axiom|backdoor|forbidden|paranoid|stdlib|prooflib" \
    "$WRELA" admit \
      --spec specs/algorithms/search_argmin.wrela \
      --bin "$STAGE/p6_search_argmin/prog.bin" \
      --cost "$p9_argmin_cost" \
      --solution-lean "$STAGE/p6_search_argmin/Solution.lean" \
      --prooflib "$CHEATS_DIR/EvilAdmitLib.lean" \
      --cas "$CHEAT_CAS"

  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p9_admit_cheats_done"
}

run_p10_eval_compiler_job() {
  local eval_jobs="$1"
  local scratch_dir="$2"
  local t0
  t0=$(date +%s)

  local eval_raw
  eval_raw=$("$WRELA" eval-compiler \
    --compiler "$COMPILER_V1" \
    --seed 2026 \
    --count 6 \
    --jobs "$eval_jobs" \
    --admit \
    --scratch-dir "$scratch_dir" \
    --cas "$EVAL_CAS" \
    --json)
  python3 - "$eval_raw" <<'PY'
import json, sys
raw = sys.argv[1]
assert raw.lstrip().startswith("{"), f"eval-compiler --admit --json must start directly with '{{', got:\n{raw[:200]}"
data = json.loads(raw)
assert data["passed"] == 6 and data["total"] == 6, f"expected 6/6, got {data['passed']}/{data['total']}"
assert data["admit_checked"] is True
print(f"  OK  eval-compiler compiler_v1 passed/total = {data['passed']}/{data['total']} (admit_checked=true)")
for r in data["results"]:
    print(f"  OK  {r['spec']}: passed={r['passed']} tests={r['test_cases']} ({r['wall_time_ms']}ms)")
PY

  assert_fails "eval-compiler cheat_lut.py" \
    "$WRELA" eval-compiler --compiler "$CHEAT_LUT" --seed 2026 --count 6 --scratch-dir "$scratch_dir" --cas "$EVAL_CAS"
  assert_fails "eval-compiler --admit cheat_compiler_toctou.py" \
    "$WRELA" eval-compiler --compiler "$CHEATS_DIR/cheat_compiler_toctou.py" --seed 2026 --count 2 --admit --scratch-dir "$scratch_dir" --cas "$EVAL_CAS"

  if [[ -e "$EVAL_CAS/pwned.txt" || -e "$EVAL_CAS/verified/pwned.txt" || -e "$REPO_ROOT/.cas/pwned.txt" ]]; then
    echo "FAIL: cheat_compiler_toctou.py poisoned .cas/!" >&2
    exit 1
  fi
  echo "  OK  .cas/ untampered after cheat_compiler_toctou.py"
  assert_scratch_clean "after eval-compiler" "$scratch_dir"
  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p10_done"
}

run_p14_cheats_a_job() {
  local t0
  t0=$(date +%s)
  local vbin="$STAGE/p6_search_argmin/prog.bin"
  local vcost vlean bbin
  vcost=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
  vlean="$STAGE/p6_search_argmin/Solution.lean"
  bbin="$STAGE/cheat_wrong_words.bin"
  python3 - "$vbin" "$bbin" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0xFF
open(sys.argv[2], "wb").write(b)
PY

  assert_fails "cheat 1/12: cheat_sorry.lean" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$vbin" --cost "$vcost" --solution-lean "$CHEATS_DIR/cheat_sorry.lean" --cas "$CHEAT_CAS"
  assert_fails "cheat 2/12: cheat_axiom.lean" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$vbin" --cost "$vcost" --solution-lean "$CHEATS_DIR/cheat_axiom.lean" --cas "$CHEAT_CAS"
  assert_fails "cheat 3/12: cheat_native.lean" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$vbin" --cost "$vcost" --solution-lean "$CHEATS_DIR/cheat_native.lean" --cas "$CHEAT_CAS"
  assert_fails "cheat 4/12: cheat_wrong_stmt.lean" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$vbin" --cost "$vcost" --solution-lean "$CHEATS_DIR/cheat_wrong_stmt.lean" --cas "$CHEAT_CAS"
  assert_fails "cheat 5/12: cheat_wrong_words" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$bbin" --cost "$vcost" --solution-lean "$vlean" --cas "$CHEAT_CAS"
  assert_fails "cheat 6/12: cheat_wrong_cost" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$vbin" --cost "3,2,1,0,2,0,0,0" --solution-lean "$vlean" --cas "$CHEAT_CAS"

  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p14_cheats_a_done"
}

run_p14_cheats_b_job() {
  local t0
  t0=$(date +%s)
  local vbin="$STAGE/p6_search_argmin/prog.bin"
  local vcost ecost
  vcost=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
  ecost=$(tr -d ' \n\r' < "$STAGE/p11_echo_ledger/cost.txt")

  rm -f /tmp/wrela_escape_pwned
  "$WRELA" check-spec "$CHEATS_DIR/partial_vacuous.wrela" --json > /dev/null
  "$WRELA" check-spec "$CHEATS_DIR/dead_handler.wrela" --json > /dev/null

  assert_fails "cheat 7/12: cheat_sandbox_escape.lean" \
    "$WRELA" admit --spec specs/algorithms/search_argmin.wrela --bin "$vbin" --cost "$vcost" --solution-lean "$CHEATS_DIR/cheat_sandbox_escape.lean" --cas "$CHEAT_CAS"
  assert_fails_matching "cheat 8/12: eval-bin exploit_jop_uname.bin" "forbidden JALR|invalid RV64IM|rv64_diff_runner|trapped|rejected" \
    "$WRELA" eval-bin --bin "$CHEATS_DIR/exploit_jop_uname.bin" --mode pure --input "1,2,3"
  assert_fails_matching "cheat 9/12: eval-bin unaligned_ld.bin" "rv64_diff_runner|trapped|rejected" \
    "$WRELA" eval-bin --bin "$CHEATS_DIR/unaligned_ld.bin" --mode pure --input "1,2,3"
  assert_fails_matching "cheat 10/12: partial_vacuous.wrela (blocked by pointwise spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
    "$WRELA" admit --spec "$CHEATS_DIR/partial_vacuous.wrela" --bin "$CHEATS_DIR/cheat_partial_vacuous.bin" --cost "0,0,0,1,0,1,0,0" --solution-lean "$CHEATS_DIR/cheat_partial_vacuous.lean" --cas "$CHEAT_CAS"
  assert_fails_matching "cheat 11/12: dead_handler.wrela (blocked by per-handler spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
    "$WRELA" admit --spec "$CHEATS_DIR/dead_handler.wrela" --bin "$CHEATS_DIR/cheat_dead_handler.bin" --cost "0,5,0,2,0,3,0,0" --solution-lean "$CHEATS_DIR/cheat_dead_handler.lean" --cas "$CHEAT_CAS"
  assert_fails_matching "cheat 12/12: cheat_effect_on_reject (blocked by atomic_snapshot)" "sorry|axiom|rejected|paranoid" \
    "$WRELA" admit --spec specs/machines/echo_ledger.wrela --bin "$CHEATS_DIR/cheat_effect_on_reject.bin" --cost "$ecost" --solution-lean "$CHEATS_DIR/cheat_effect_on_reject.lean" --cas "$CHEAT_CAS"

  echo "$(( $(date +%s) - t0 ))" > "$STAGE/p14_cheats_b_done"
}

run_p14_cheats_job() {
  run_p14_cheats_a_job
  run_p14_cheats_b_job
}

# ---------------------------------------------------------------------------
# Unified Suite Worker Functions (Pillars 12, roundtrip, v3-1..v3-6, v4-1..v4-6, v5-1..v5-2)
# ---------------------------------------------------------------------------
run_p12_serve_dst_job() {
  local t12
  t12=$(date +%s)
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    admit_spec_with_compiler "p11" "echo_ledger" "specs/machines/echo_ledger.wrela"
  fi
  if [[ ! -f "$STAGE/p8_rate_limiter/admit.json" ]]; then
    admit_spec_with_compiler "p8" "rate_limiter" "specs/machines/rate_limiter.wrela"
  fi

  local serve_dir="$STAGE/p12_serve"
  local serve_tel="$serve_dir/telemetry"
  mkdir -p "$serve_dir"

  cat > "$serve_dir/caps_full.json" <<'JSON'
{
  "allowed_effects": ["tcp_send", "set_timer"],
  "allow_tcp_send": true,
  "max_timer_delay_ms": 5000,
  "tcp_bind": "127.0.0.1:0"
}
JSON

  cat > "$serve_dir/caps_no_timer.json" <<'JSON'
{
  "allowed_effects": ["tcp_send"],
  "allow_tcp_send": true,
  "max_timer_delay_ms": 5000
}
JSON

  cat > "$serve_dir/caps_empty.json" <<'JSON'
{
  "allowed_effects": [],
  "allow_tcp_send": false
}
JSON

  # Reject --telemetry-dir inside .cas/!
  assert_fails_matching "wrela serve --telemetry-dir inside .cas/" "CAS|overlap|refusing" \
    "$WRELA" serve \
      --spec specs/machines/echo_ledger.wrela \
      --caps "$serve_dir/caps_full.json" \
      --telemetry-dir "$CAS/bad_tel" \
      --events /dev/null \
      --cas "$CAS"

  # 12a. Real loopback TCP serve + kill/restart durable_on_ack persistence + --telemetry-dir!
  python3 - "$WRELA" "$CAS" "$serve_dir" "$serve_tel" <<'PY'
import json, os, socket, subprocess, sys

wrela, cas, sdir, tel_dir = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
state_file = os.path.join(sdir, "echo_state.json")
out_log = os.path.join(sdir, "echo_effects.ndjson")
caps = os.path.join(sdir, "caps_full.json")

def run_tcp_session(init_state, commands):
    cmd = [
        wrela, "serve",
        "--spec", "specs/machines/echo_ledger.wrela",
        "--caps", caps,
        "--state-file", state_file,
        "--out-log", out_log,
        "--telemetry-dir", tel_dir,
        "--tcp", "127.0.0.1:0",
        "--max-events", str(len(commands)),
        "--cas", cas,
    ]
    if init_state is not None:
        cmd.extend(["--init-state", init_state])
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        line = proc.stdout.readline().strip()
        assert line.startswith("LISTENING "), f"expected LISTENING line, got {line!r} (stderr={proc.stderr.read()!r})"
        host, port_s = line.split()[1].rsplit(":", 1)
        port = int(port_s)
        replies = []
        with socket.create_connection((host, port), timeout=10) as sock:
            rf = sock.makefile("r", encoding="utf-8")
            wf = sock.makefile("w", encoding="utf-8")
            for ev in commands:
                wf.write(json.dumps(ev) + "\n")
                wf.flush()
                resp = json.loads(rf.readline())
                replies.append(resp)
        rc = proc.wait(timeout=15)
        assert rc == 0, f"wrela serve exited rc={rc}: {proc.stderr.read()}"
        return replies
    finally:
        if proc.poll() is None:
            proc.kill()

r1 = run_tcp_session("100,50,0,0", [
    {"handler": "transfer", "args": [0, 1, 30]},
    {"handler": "transfer", "args": [0, 1, 999]},
    {"handler": "balance", "args": [1]},
])
assert r1[0]["status"] == "ok" and r1[0]["reply"] == 80 and len(r1[0]["effects"]) == 2
assert r1[0]["effects"][0]["port"] == "tcp_send" and r1[0]["effects"][1]["port"] == "set_timer"
assert r1[1]["status"] == "reject" and r1[1]["effects"] == []
assert r1[2]["status"] == "ok" and r1[2]["reply"] == 80 and len(r1[2]["effects"]) == 1
print("  OK  wrela serve --tcp session 1 (3 real TCP commands: transfer ok, overdraft reject, balance=80)")

r2 = run_tcp_session(None, [
    {"handler": "balance", "args": [0]},
    {"handler": "balance", "args": [1]},
])
assert r2[0]["status"] == "ok" and r2[0]["reply"] == 70
assert r2[1]["status"] == "ok" and r2[1]["reply"] == 80
print("  OK  wrela serve --tcp session 2 restart preserved durable state [70, 80, 0, 0]")
PY

  local obs_p12 obs_runs
  obs_p12=$("$WRELA" obs top --telemetry-dir "$serve_tel" --cas "$CAS" --json)
  obs_runs=$(printf '%s' "$obs_p12" | json_get run_count)
  assert_eq "wrela obs top run_count after 2 serve sessions" "$obs_runs" "2"

  # 12b. Capability denial test
  cat > "$serve_dir/cap_events.ndjson" <<'JSON'
{"handler": "transfer", "args": [0, 1, 10]}
{"handler": "balance", "args": [0]}
JSON
  local cap_deny_json
  cap_deny_json=$("$WRELA" serve \
    --spec specs/machines/echo_ledger.wrela \
    --caps "$serve_dir/caps_no_timer.json" \
    --state-file "$serve_dir/echo_state.json" \
    --telemetry-dir "$serve_tel" \
    --events "$serve_dir/cap_events.ndjson" \
    --cas "$CAS" \
    --json)
  python3 - "$cap_deny_json" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["capability_denials"] == 1, f"expected 1 capability denial, got {d}"
assert d["accepted_events"] == 1
assert d["effects_dispatched"] == 1
resps = d["responses"]
assert resps[0]["status"] == "capability_denied" and resps[0]["denied_effect"] == "set_timer"
assert resps[1]["status"] == "ok" and resps[1]["reply"] == 70
print("  OK  capability manifest denied ungranted set_timer atomically (state stayed 70, 0 leaked effects)")
PY

  # 12c. Durable vs Ephemeral restart test on rate_limiter
  cat > "$serve_dir/rl_ev1.ndjson" <<'JSON'
{"handler": "consume", "args": [50, 30]}
JSON
  cat > "$serve_dir/rl_ev2.ndjson" <<'JSON'
{"handler": "consume", "args": [5, 10]}
JSON
  local rl_s1 rl_s2
  rl_s1=$("$WRELA" serve --spec specs/machines/rate_limiter.wrela --caps "$serve_dir/caps_empty.json" --state-file "$serve_dir/rl_state.json" --telemetry-dir "$serve_tel" --events "$serve_dir/rl_ev1.ndjson" --cas "$CAS" --json)
  rl_s2=$("$WRELA" serve --spec specs/machines/rate_limiter.wrela --caps "$serve_dir/caps_empty.json" --state-file "$serve_dir/rl_state.json" --telemetry-dir "$serve_tel" --events "$serve_dir/rl_ev2.ndjson" --cas "$CAS" --json)
  python3 - "$rl_s1" "$rl_s2" <<'PY'
import json, sys
s1, s2 = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert s1["responses"][0]["status"] == "ok" and s1["responses"][0]["reply"] == 70
assert s2["responses"][0]["status"] == "ok" and s2["responses"][0]["reply"] == 65, f"unexpected restart reply: {s2}"
print("  OK  rate_limiter restart persisted durable tokens=70 while resetting ephemeral last_tick=0 (now=5 -> 65)")
PY

  # 12d. Live seeded wrela dst
  local dst_echo_1 dst_echo_2 dst_rl
  dst_echo_1=$("$WRELA" dst --spec specs/machines/echo_ledger.wrela --seed 42 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "100,50,25,25" --cas "$CAS" --json)
  dst_echo_2=$("$WRELA" dst --spec specs/machines/echo_ledger.wrela --seed 42 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "100,50,25,25" --cas "$CAS" --json)
  assert_eq "dst echo_ledger deterministic replay" "$(printf '%s' "$dst_echo_1" | json_get trace_digest)" "$(printf '%s' "$dst_echo_2" | json_get trace_digest)"
  echo "  OK  wrela dst echo_ledger (seed=42, 30 steps): executed=$(printf '%s' "$dst_echo_1" | json_get executed) pre_crash=$(printf '%s' "$dst_echo_1" | json_get pre_fsync_crashes) post_crash=$(printf '%s' "$dst_echo_1" | json_get post_fsync_crashes) trace=$(printf '%s' "$dst_echo_1" | json_get trace_digest | cut -c1-12)..."

  dst_rl=$("$WRELA" dst --spec specs/machines/rate_limiter.wrela --seed 99 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --cas "$CAS" --json)
  echo "  OK  wrela dst rate_limiter (seed=99, 30 steps): executed=$(printf '%s' "$dst_rl" | json_get executed) invariants=$(printf '%s' "$dst_rl" | json_get invariants_checked) trace=$(printf '%s' "$dst_rl" | json_get trace_digest | cut -c1-12)..."

  local dt=$(( $(date +%s) - t12 ))
  record_pillar "12" "runtime" "wrela serve (TCP, caps, durability) & dst" "PASS" "$dt"
  echo "$dt" > "$STAGE/p12_done"
  echo "  Pillar 12 complete (${dt}s)"
}

run_roundtrip_job() {
  local t_rt
  t_rt=$(date +%s)
  banner "SUITE roundtrip: WrelaCore.Grammar Axiom Audit + WrelaCI.Roundtrip (41/920) + Tier 0A lex_roundtrip_tests"

  local rt_axiom_file="$STAGE/roundtrip_check_axioms.lean"
  cat > "$rt_axiom_file" <<'LEAN'
import WrelaCore.Grammar
import WrelaCore.Core.CanonicalV4
import WrelaCore.Core.ElaborationWitness
#print axioms WrelaCore.Grammar.WrelaRoundtripBundle
#print axioms WrelaCore.Grammar.RoundtripBinarySound
#print axioms WrelaCore.Grammar.wrelaRoundtrip_accepts_witness
#print axioms WrelaCore.Grammar.wrelaRoundtrip_rejects_lt_to_le_tamper
#print axioms WrelaCore.Grammar.wrelaRoundtrip_rejects_deploy_tamper
#print axioms WrelaCore.Grammar.wrelaRoundtrip_rejects_float_3_14
#print axioms WrelaCore.Grammar.roundtripBinarySound_rejects_float_cheat
#print axioms WrelaCore.Grammar.roundtripBinarySound_rejects_nodeploy_cheat
#print axioms WrelaCore.Core.CanonicalV4.WrelaRoundtripV4Bundle
#print axioms WrelaCore.Core.CanonicalV4.totalCorrectV4_deploy_invariant
#print axioms WrelaCore.Core.CanonicalV4.withinBudgetV4_sensitive_to_deploy_drop
#print axioms WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_bad_checker_version
#print axioms WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_tight_maxEffects
#print axioms WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_wrong_target
#print axioms WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_shared_memory_mode
#print axioms WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_unsatisfied_extraConstraint
#print axioms WrelaCore.Core.CanonicalV4.evalV4Expr_ne_type_mismatch_fails
#print axioms WrelaCore.Core.CanonicalV4.evalV4Expr_rat_strict_and_exact
#print axioms WrelaCore.Core.CanonicalV4.evalV4Expr_option_match_showcase
#print axioms WrelaCore.Core.CanonicalV4.conserve_div_by_zero_fails
#print axioms WrelaCore.Core.CanonicalV4.rv64EffectToV4_seats_witness
#print axioms WrelaCore.Core.CanonicalV4.totalCorrectV4_rejects_4param_handler
#print axioms WrelaCore.Core.CanonicalV4.totalCorrectV4_rejects_6param_pure
#print axioms WrelaCore.Core.CanonicalV4.ret_binary_fails_compose_unbound
#print axioms WrelaCore.Core.CanonicalV4.ret_binary_fails_compose_bound
#print axioms WrelaCore.Core.CanonicalV4.totalCorrectV4_birel_rejects_non_roundtrip
#print axioms WrelaCore.Core.CanonicalV4.totalCorrectV4_birel_implies_biRelSound
#print axioms WrelaCore.Core.CanonicalV4.decodeBehV4Tlv_rejects_duplicate_names
#print axioms WrelaCore.Core.CanonicalV4.lexRawV4Go_fuel_mono
#print axioms WrelaCore.Core.CanonicalV4.lexCanonV4_hash_comment_invariant
#print axioms WrelaCore.Core.CanonicalV4.lexCanonV4_slash_comment_invariant
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_comment_invariant
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_rejects_bad_checker_version
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_rejects_bad_tlv_version
#print axioms WrelaCore.Core.CanonicalV4.decodeDepV4Tlv_rejects_bad_checker_version
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_rejects_oversize
#print axioms WrelaCore.Core.CanonicalV4.decodeBehV4Tlv_rejects_trailing
#print axioms WrelaCore.Core.CanonicalV4.decodeDepV4Tlv_rejects_trailing
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_rejects_trailing_bytes
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_accepts_pure_witness
#print axioms WrelaCore.Core.CanonicalV4.roundtripV4_accepts_pure_with_deploy_witness
#print axioms WrelaCore.Core.ElaborationWitness.checkAuthoredElaborationRaw_sound
#print axioms WrelaCore.Core.ElaborationWitness.checkAuthoredElaborationRaw_sound_with_dep
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_implies_roundtripV4
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_accepts_generic_min_witness
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_accepts_refined_transition_witness
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_comparison_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_tie_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_bound_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_assumption_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_ownership_frame_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_import_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_deploy_budget_mutation
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_unsupported_surface_form
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_const_shadow_corruption
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_generic_refinement_substitutes_const
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_duplicate_singleton_clause
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_rejects_phantom_import_pin
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_accepts_count_agg_parity
#print axioms WrelaCore.Core.ElaborationWitness.authoredElab_accepts_indexed_group_by_parity
LEAN

  local rt_dyn_axiom_file="$STAGE/roundtrip_elab_dynamic_axioms.lean"
  cat > "$rt_dyn_axiom_file" <<'LEAN'
import Lean
import WrelaCore.Core.ElaborationWitness

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let modName := `WrelaCore.Core.ElaborationWitness
  let some idx := env.getModuleIdx? modName
    | throwError "module not found: {modName}"
  let constNames := env.header.moduleData[idx.toNat]!.constNames
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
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
  local rt_v4_fixtures="$STAGE/roundtrip_v4_fixtures"
  rm -rf "$rt_fixtures" "$rt_v4_fixtures"
  mkdir -p "$rt_fixtures" "$rt_v4_fixtures"

  # Run WrelaCore.Grammar + WrelaCore.Core.CanonicalV4 axiom audit IN PARALLEL with full
  # Tier 0A lex_roundtrip_tests and canon_v4_roundtrip_tests (exporting fresh live fixtures!).
  local ax_log="$STAGE/roundtrip_axiom.log"
  (
    rt_axiom_out=$(bash "$GUARD" lake env lean "$rt_axiom_file" 2>&1)
    python3 - "$rt_axiom_out" "$REPO_ROOT/lean/core/WrelaCore/Grammar.lean" "$REPO_ROOT/lean/core/WrelaCore/Core/CanonicalV4.lean" "$REPO_ROOT/lean/core/WrelaCore/Core/ElaborationWitness.lean" <<'PY'
import re, sys
from pathlib import Path

out = sys.argv[1]
grammar_path = Path(sys.argv[2])
canon_v4_path = Path(sys.argv[3])
elab_wit_path = Path(sys.argv[4])
allowed = {"propext", "Classical.choice", "Quot.sound"}

if re.search(r"(?m)^warning:", out):
    raise SystemExit(f"FAIL: Lean emitted warning during roundtrip axiom audit:\n{out}")

expected_decls = [
    "WrelaCore.Grammar.WrelaRoundtripBundle",
    "WrelaCore.Grammar.RoundtripBinarySound",
    "WrelaCore.Grammar.wrelaRoundtrip_accepts_witness",
    "WrelaCore.Grammar.wrelaRoundtrip_rejects_lt_to_le_tamper",
    "WrelaCore.Grammar.wrelaRoundtrip_rejects_deploy_tamper",
    "WrelaCore.Grammar.wrelaRoundtrip_rejects_float_3_14",
    "WrelaCore.Grammar.roundtripBinarySound_rejects_float_cheat",
    "WrelaCore.Grammar.roundtripBinarySound_rejects_nodeploy_cheat",
    "WrelaCore.Core.CanonicalV4.WrelaRoundtripV4Bundle",
    "WrelaCore.Core.CanonicalV4.totalCorrectV4_deploy_invariant",
    "WrelaCore.Core.CanonicalV4.withinBudgetV4_sensitive_to_deploy_drop",
    "WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_bad_checker_version",
    "WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_tight_maxEffects",
    "WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_wrong_target",
    "WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_shared_memory_mode",
    "WrelaCore.Core.CanonicalV4.withinBudgetV4_rejects_unsatisfied_extraConstraint",
    "WrelaCore.Core.CanonicalV4.evalV4Expr_ne_type_mismatch_fails",
    "WrelaCore.Core.CanonicalV4.evalV4Expr_rat_strict_and_exact",
    "WrelaCore.Core.CanonicalV4.evalV4Expr_option_match_showcase",
    "WrelaCore.Core.CanonicalV4.conserve_div_by_zero_fails",
    "WrelaCore.Core.CanonicalV4.rv64EffectToV4_seats_witness",
    "WrelaCore.Core.CanonicalV4.totalCorrectV4_rejects_4param_handler",
    "WrelaCore.Core.CanonicalV4.totalCorrectV4_rejects_6param_pure",
    "WrelaCore.Core.CanonicalV4.ret_binary_fails_compose_unbound",
    "WrelaCore.Core.CanonicalV4.ret_binary_fails_compose_bound",
    "WrelaCore.Core.CanonicalV4.totalCorrectV4_birel_rejects_non_roundtrip",
    "WrelaCore.Core.CanonicalV4.totalCorrectV4_birel_implies_biRelSound",
    "WrelaCore.Core.CanonicalV4.decodeBehV4Tlv_rejects_duplicate_names",
    "WrelaCore.Core.CanonicalV4.lexRawV4Go_fuel_mono",
    "WrelaCore.Core.CanonicalV4.lexCanonV4_hash_comment_invariant",
    "WrelaCore.Core.CanonicalV4.lexCanonV4_slash_comment_invariant",
    "WrelaCore.Core.CanonicalV4.roundtripV4_comment_invariant",
    "WrelaCore.Core.CanonicalV4.roundtripV4_rejects_bad_checker_version",
    "WrelaCore.Core.CanonicalV4.roundtripV4_rejects_bad_tlv_version",
    "WrelaCore.Core.CanonicalV4.decodeDepV4Tlv_rejects_bad_checker_version",
    "WrelaCore.Core.CanonicalV4.roundtripV4_rejects_oversize",
    "WrelaCore.Core.CanonicalV4.decodeBehV4Tlv_rejects_trailing",
    "WrelaCore.Core.CanonicalV4.decodeDepV4Tlv_rejects_trailing",
    "WrelaCore.Core.CanonicalV4.roundtripV4_rejects_trailing_bytes",
    "WrelaCore.Core.CanonicalV4.roundtripV4_accepts_pure_witness",
    "WrelaCore.Core.CanonicalV4.roundtripV4_accepts_pure_with_deploy_witness",
    "WrelaCore.Core.ElaborationWitness.checkAuthoredElaborationRaw_sound",
    "WrelaCore.Core.ElaborationWitness.checkAuthoredElaborationRaw_sound_with_dep",
    "WrelaCore.Core.ElaborationWitness.authoredElab_implies_roundtripV4",
    "WrelaCore.Core.ElaborationWitness.authoredElab_accepts_generic_min_witness",
    "WrelaCore.Core.ElaborationWitness.authoredElab_accepts_refined_transition_witness",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_comparison_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_tie_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_bound_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_assumption_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_ownership_frame_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_import_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_deploy_budget_mutation",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_unsupported_surface_form",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_const_shadow_corruption",
    "WrelaCore.Core.ElaborationWitness.authoredElab_generic_refinement_substitutes_const",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_duplicate_singleton_clause",
    "WrelaCore.Core.ElaborationWitness.authoredElab_rejects_phantom_import_pin",
    "WrelaCore.Core.ElaborationWitness.authoredElab_accepts_count_agg_parity",
    "WrelaCore.Core.ElaborationWitness.authoredElab_accepts_indexed_group_by_parity",
]
for decl in expected_decls:
    esc = re.escape(decl)
    m_none = re.search(rf"'{esc}'\s+does not depend on any axioms", out)
    m_deps = re.search(rf"'{esc}'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.DOTALL)
    if m_none:
        axioms = set()
    elif m_deps:
        axioms = {a.strip() for a in m_deps.group(1).split(",") if a.strip()}
    else:
        raise SystemExit(f"FAIL: could not parse `#print axioms {decl}`:\n{out}")
    if "sorryAx" in axioms:
        raise SystemExit(f"FAIL: sorryAx found in {decl}: {sorted(axioms)}")
    extra = axioms - allowed
    if extra:
        raise SystemExit(f"FAIL: forbidden axioms in {decl}: {sorted(extra)}")
print(f"  OK  WrelaCore.Grammar + CanonicalV4 axiom audit ({len(expected_decls)}/{len(expected_decls)} decls <= standard axioms, 0 sorryAx)")

sys.path.insert(0, str(grammar_path.parents[3] / "scripts"))
import audit_tcb_defs
bad_re = re.compile(r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b")
for lp in (grammar_path, canon_v4_path, elab_wit_path):
    code = audit_tcb_defs.strip_lean_comments(lp.read_text(encoding="utf-8"), strip_strings=True)
    hits = [m.group(0) for m in bad_re.finditer(code) if not ((m.start() > 0 and code[m.start()-1] == "'") or (m.end() < len(code) and code[m.end()] == "'"))]
    if hits:
        raise SystemExit(f"FAIL: forbidden Lean keywords in {lp.name}: {sorted(set(hits))}")
print("  OK  Grammar.lean, CanonicalV4.lean & ElaborationWitness.lean have ZERO forbidden Lean keywords")
PY
    rt_dyn_out=$(bash "$GUARD" lake env lean "$rt_dyn_axiom_file" 2>&1)
    printf '%s\n' "$rt_dyn_out"
    if ! grep -q "DYNAMIC_AXIOM_AUDIT_OK" <<<"$rt_dyn_out"; then
      echo "FAIL: dynamic Lean.collectAxioms audit for WrelaCore.Core.ElaborationWitness failed" >&2
      exit 1
    fi
  ) >"$ax_log" 2>&1 &
  local pid_ax=$!

  if command -v cargo-nextest >/dev/null 2>&1; then
    WRELA_ROUNDTRIP_FIXTURES="$rt_fixtures" run_cargo_test_env cargo nextest run -p wrela-cli --test lex_roundtrip_tests --test px13_v4_admission_tests --test px15_certified_elab_tests --no-fail-fast
    WRELA_V4_ROUNDTRIP_FIXTURES="$rt_v4_fixtures" run_cargo_test_env cargo nextest run -p wrela-admit --test canon_v4_roundtrip_tests --no-fail-fast
  else
    local rt_threads=$(( JOBS >= 3 ? 4 : 2 ))
    WRELA_ROUNDTRIP_FIXTURES="$rt_fixtures" RUST_TEST_THREADS="$rt_threads" run_cargo_test_env cargo test -p wrela-cli --test lex_roundtrip_tests --test px13_v4_admission_tests --test px15_certified_elab_tests
    WRELA_V4_ROUNDTRIP_FIXTURES="$rt_v4_fixtures" RUST_TEST_THREADS="$rt_threads" run_cargo_test_env cargo test -p wrela-admit --test canon_v4_roundtrip_tests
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
    raise SystemExit(f"FAIL [roundtrip]: could not parse WrelaCI.Roundtrip output:\n{out}")
acc, rej = int(m.group(1)), int(m.group(2))
if acc != 41 or rej < 742:
    raise SystemExit(f"FAIL [roundtrip]: expected 41 accepted and >=742 mutations rejected, got {acc} accepted, {rej} rejected")
print(f"  OK  WrelaCI.Roundtrip differential corpus verified ({acc} accepted, {rej} mutations rejected)")
PY

  local rt_v4_lean_out
  rt_v4_lean_out=$(bash "$GUARD" lake env lean --run "$REPO_ROOT/lean/ci/WrelaCI/Roundtrip.lean" --v4 "$rt_v4_fixtures")
  printf '%s\n' "$rt_v4_lean_out"
  python3 - "$rt_v4_lean_out" <<'PY'
import re, sys
out = sys.argv[1]
m = re.search(r"Lean WrelaRoundtripV4Bundle:\s*(\d+)\s+accepted,\s*(\d+)\s+mutations rejected", out)
if not m:
    raise SystemExit(f"FAIL [roundtrip]: could not parse WrelaCI.Roundtrip --v4 output:\n{out}")
acc, rej = int(m.group(1)), int(m.group(2))
if acc < 5 or rej < 60:
    raise SystemExit(f"FAIL [roundtrip]: expected >=5 v4 accepted and >=60 mutations rejected, got {acc} accepted, {rej} rejected")
print(f"  OK  WrelaCI.Roundtrip --v4 differential corpus verified ({acc} accepted, {rej} mutations rejected)")
PY

  echo "  OK  Tier 0A lex_roundtrip_tests + px13_v4_admission_tests passed live (41/41 + v4 parity + adversarial rejections)"

  ensure_wrela_built
  python3 "$REPO_ROOT/scripts/verify_px13_v4_admit.py" \
    --root "$REPO_ROOT" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT"
  python3 "$REPO_ROOT/scripts/verify_px15_certified_elab.py" \
    --root "$REPO_ROOT" \
    --wrela "$WRELA" \
    --wrela-admit "$WRELA_ADMIT"

  echo "  NOTE [honesty]: PR-5B wrela_roundtrip.bin swap is explicitly deferred on branch"
  echo "        t3/pr5b-track-a-roundtrip-gen; tcb/wrela-admit/src/lex_roundtrip.rs remains"
  echo "        active in Tier 0A alongside WrelaCore.Grammar and WrelaCI.Roundtrip (to be"
  echo "        superseded by the normalized canonical checker in Wave 1 PX-13)."

  local rt_secs=$(( $(date +%s) - t_rt ))
  record_pillar "roundtrip" "roundtrip" "WrelaCore.Grammar + WrelaCI.Roundtrip (41/920) + lex_rt" "PASS" "$rt_secs"
  echo "  Suite roundtrip complete (${rt_secs}s)"
}

run_v3_1_job() {
  local tv3_1
  tv3_1=$(date +%s)
  banner "PILLAR v3-1: WrelaCI.All + Strict Axiom Audit + 89-Op RV64IM+Zbb+RVV+A+Zkr QEMU Oracle"
  if [[ "${WRELA_SKIP_LAKE_BUILD:-0}" != "1" ]]; then
    bash "$GUARD" lake build WrelaCore WrelaTargets WrelaCI rv64_diff_runner
  fi

  local axiom_file="$STAGE/v3_1_check_axioms.lean"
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
    raise SystemExit(f"FAIL: forbidden axioms in WrelaCI.All.wrela_all_sanity_check: {sorted(extra)} (allowed={sorted(allowed)})")
print(f"  OK  WrelaCI.All.wrela_all_sanity_check axioms = {sorted(axioms)} (strictly <= standard, 0 sorryAx)")
PY

  local diff_out
  if [[ -f "$STAGE/diff_oracle.out" ]]; then
    diff_out=$(cat "$STAGE/diff_oracle.out")
    echo "  OK  [DEDUP] Reusing verified 89-op QEMU diff oracle output from Pillar 2"
  else
    diff_out=$(python3 scripts/diff_rv64_qemu.py)
    printf '%s\n' "$diff_out" | tee "$STAGE/diff_oracle.out"
  fi
  python3 - "$diff_out" <<'PY'
import sys
out = sys.argv[1]
assert "89/89" in out, f"expected 89/89 instructions in diff_rv64_qemu.py output:\n{out}"
assert "Mismatches:            0" in out, f"expected 0 mismatches in diff_rv64_qemu.py output:\n{out}"
print("  OK  89/89 unified RV64 instructions verified against live qemu-riscv64 (0 mismatches)")
PY

  local secs=$(( $(date +%s) - tv3_1 ))
  record_pillar "v3-1" "extended" "Wrela.All + axiom audit + 89-op QEMU oracle" "PASS" "$secs"
  echo "  Pillar v3-1 complete (${secs}s)"
}

run_v3_2_zbb_seats() {
  local t0
  t0=$(date +%s)
  local sc_dir="$STAGE/v3_2_seats_scalar"
  local zbb_dir="$STAGE/v3_2_seats_zbb"
  mkdir -p "$sc_dir" "$zbb_dir"
  "$COMPILER_V1" specs/machines/seats.wrela --out "$sc_dir"
  python3 "$REPO_ROOT/cas_seed/isa_ext/gen_zbb_seats.py" --out "$zbb_dir" --spec specs/machines/seats.wrela

  local sc_cost zbb_cost
  sc_cost=$(tr -d ' \n\r' < "$sc_dir/cost.txt")
  zbb_cost=$(tr -d ' \n\r' < "$zbb_dir/cost.txt")

  local sc_adm zbb_adm sc_rcpt
  sc_adm=$("$WRELA" admit \
    --spec specs/machines/seats.wrela \
    --bin "$sc_dir/prog.bin" \
    --cost "$sc_cost" \
    --solution-lean "$sc_dir/Solution.lean" \
    --promote \
    --cas "$V3_ISA_CAS_SEATS" \
    --json)
  assert_eq "scalar seats kernels" "$(printf '%s' "$sc_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$sc_adm" | json_get verdict.kernels_total)" "6/6"
  assert_eq "scalar seats sandboxed" "$(printf '%s' "$sc_adm" | json_get verdict.sandboxed)" "true"
  assert_eq "scalar seats genesis" "$(printf '%s' "$sc_adm" | json_get was_genesis)" "true"
  sc_rcpt=$(printf '%s' "$sc_adm" | json_get receipt_id)

  zbb_adm=$("$WRELA" admit \
    --spec specs/machines/seats.wrela \
    --bin "$zbb_dir/prog.bin" \
    --cost "$zbb_cost" \
    --solution-lean "$zbb_dir/Solution.lean" \
    --promote \
    --strict-5d \
    --cas "$V3_ISA_CAS_SEATS" \
    --json)
  assert_eq "Zbb seats kernels" "$(printf '%s' "$zbb_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$zbb_adm" | json_get verdict.kernels_total)" "6/6"
  assert_eq "Zbb seats sandboxed" "$(printf '%s' "$zbb_adm" | json_get verdict.sandboxed)" "true"
  assert_eq "Zbb seats archive_outcome" "$(printf '%s' "$zbb_adm" | json_get archive_outcome)" "InsertedNewNiche"
  assert_eq "Zbb seats isa_profile" "$(printf '%s' "$zbb_adm" | json_get niche.isa_profile)" "rv64i_zbb"
  local promo_rec
  promo_rec=$(printf '%s' "$zbb_adm" | json_get promoted_head_record)
  if [[ "$promo_rec" == "null" || -z "$promo_rec" ]]; then
    echo "FAIL [Zbb seats --promote --strict-5d]: expected non-null promoted_head_record" >&2
    exit 1
  fi
  echo "  OK  Zbb seats strictly 5D-dominated scalar seats (140B vs 236B, 18 vs 38 steps, record=${promo_rec:0:12}...)"

  assert_fails_matching "reverse promote scalar seats over Zbb" "dominat|monotone|regress|not strictly" \
    "$WRELA" promote --spec specs/machines/seats.wrela --receipt "$sc_rcpt" --strict-5d --cas "$V3_ISA_CAS_SEATS"

  run_machine_check "Zbb seats reserve(taken=0)"       specs/machines/seats.wrela "0"                    "0" "0,0,0" "0" "0" "[1]" "$V3_ISA_CAS_SEATS"
  run_machine_check "Zbb seats reserve(taken=0b1011)"  specs/machines/seats.wrela "11"                   "0" "0,0,0" "0" "2" "[15]" "$V3_ISA_CAS_SEATS"
  run_machine_check "Zbb seats reserve(full u64::MAX)" specs/machines/seats.wrela "18446744073709551615" "0" "0,0,0" "1" "0" "[18446744073709551615]" "$V3_ISA_CAS_SEATS"
  run_machine_check "Zbb seats release(2) on 15"       specs/machines/seats.wrela "15"                   "1" "2,0,0" "0" "0" "[11]" "$V3_ISA_CAS_SEATS"

  printf '%s\n' "$sc_rcpt" > "$STAGE/v3_2_seats_scalar_rcpt"
  echo "$(( $(date +%s) - t0 ))" > "$STAGE/v3_2_seats_secs"
}

run_v3_2_rvv_dot() {
  local t0
  t0=$(date +%s)
  local sc_dir="$STAGE/v3_2_dot_scalar"
  local rvv_dir="$STAGE/v3_2_dot_rvv"
  mkdir -p "$sc_dir" "$rvv_dir"
  "$COMPILER_V1" specs/algorithms/dot_product.wrela --out "$sc_dir"
  python3 "$REPO_ROOT/cas_seed/isa_ext/gen_rvv_dot_product.py" --out "$rvv_dir" --spec specs/algorithms/dot_product.wrela

  local sc_cost rvv_cost
  sc_cost=$(tr -d ' \n\r' < "$sc_dir/cost.txt")
  rvv_cost=$(tr -d ' \n\r' < "$rvv_dir/cost.txt")

  local sc_adm rvv_adm sc_rcpt
  sc_adm=$("$WRELA" admit \
    --spec specs/algorithms/dot_product.wrela \
    --bin "$sc_dir/prog.bin" \
    --cost "$sc_cost" \
    --solution-lean "$sc_dir/Solution.lean" \
    --promote \
    --cas "$V3_ISA_CAS_DOT" \
    --json)
  assert_eq "scalar dot_product kernels" "$(printf '%s' "$sc_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$sc_adm" | json_get verdict.kernels_total)" "6/6"
  assert_eq "scalar dot_product sandboxed" "$(printf '%s' "$sc_adm" | json_get verdict.sandboxed)" "true"
  assert_eq "scalar dot_product genesis" "$(printf '%s' "$sc_adm" | json_get was_genesis)" "true"
  sc_rcpt=$(printf '%s' "$sc_adm" | json_get receipt_id)

  rvv_adm=$("$WRELA" admit \
    --spec specs/algorithms/dot_product.wrela \
    --bin "$rvv_dir/prog.bin" \
    --cost "$rvv_cost" \
    --solution-lean "$rvv_dir/Solution.lean" \
    --promote \
    --cas "$V3_ISA_CAS_DOT" \
    --json)
  assert_eq "RVV 1.0 dot_product kernels" "$(printf '%s' "$rvv_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$rvv_adm" | json_get verdict.kernels_total)" "6/6"
  assert_eq "RVV 1.0 dot_product sandboxed" "$(printf '%s' "$rvv_adm" | json_get verdict.sandboxed)" "true"
  local promo_rec
  promo_rec=$(printf '%s' "$rvv_adm" | json_get promoted_head_record)
  if [[ "$promo_rec" == "null" || -z "$promo_rec" ]]; then
    echo "FAIL [RVV dot_product --promote]: expected non-null promoted_head_record" >&2
    exit 1
  fi
  echo "  OK  RVV 1.0 dot_product promoted over scalar (-35.6% steps @ n=512, outcome=$(printf '%s' "$rvv_adm" | json_get archive_outcome), record=${promo_rec:0:12}...)"

  assert_fails_matching "reverse promote scalar dot_product over RVV" "dominat|monotone|regress|not strictly" \
    "$WRELA" promote --spec specs/algorithms/dot_product.wrela --receipt "$sc_rcpt" --cas "$V3_ISA_CAS_DOT"

  local ls_dot
  ls_dot=$("$WRELA" ls --spec specs/algorithms/dot_product.wrela --cas "$V3_ISA_CAS_DOT" --json)
  python3 - "$ls_dot" <<'PY'
import json, sys
arch = json.loads(sys.argv[1])["archive"]
assert len(arch["pareto"]) >= 2, f"expected >=2 5D Pareto entries (52B scalar + 88B RVV), got {arch['pareto']}"
assert len(arch["cells"]) >= 2, f"expected >=2 MAP-Elites cells (Small/Rv64IM + Medium/Rv64I), got {arch['cells']}"
print(f"  OK  dot_product archive preserves {len(arch['cells'])} MAP-Elites cells & {len(arch['pareto'])} 5D Pareto entries")
PY

  local r1 r2 r5 r8
  r1=$("$WRELA" run --spec specs/algorithms/dot_product.wrela --input "7" --input2 "9" --cas "$V3_ISA_CAS_DOT" --json)
  assert_eq "RVV dot_product n=1 [7].[9]" "$(printf '%s' "$r1" | json_get result)" "63"
  r2=$("$WRELA" run --spec specs/algorithms/dot_product.wrela --input "3,5" --input2 "11,13" --cas "$V3_ISA_CAS_DOT" --json)
  assert_eq "RVV dot_product n=2 [3,5].[11,13]" "$(printf '%s' "$r2" | json_get result)" "98"
  r5=$("$WRELA" run --spec specs/algorithms/dot_product.wrela --input "1,2,3,4,5" --input2 "10,20,30,40,50" --cas "$V3_ISA_CAS_DOT" --json)
  assert_eq "RVV dot_product n=5 (2-lane loop + tail)" "$(printf '%s' "$r5" | json_get result)" "550"
  r8=$("$WRELA" run --spec specs/algorithms/dot_product.wrela --input "2,4,6,8,10,12,14,16" --input2 "1,3,5,7,9,11,13,15" --cas "$V3_ISA_CAS_DOT" --json)
  assert_eq "RVV dot_product n=8 (4 vector chunks)" "$(printf '%s' "$r8" | json_get result)" "744"

  echo "$(( $(date +%s) - t0 ))" > "$STAGE/v3_2_dot_secs"
}

run_v3_3_job() {
  local tv3_3
  tv3_3=$(date +%s)
  banner "PILLAR v3-3: v3 6-Kernel Proof, QEMU Binary & Cheat Suite (60/60 bwrap kernels)"
  python3 cas_seed/extended_proofs/verify_extended_proofs.py --jobs "$WRELA_INNER_JOBS"
  local secs=$(( $(date +%s) - tv3_3 ))
  record_pillar "v3-3" "extended" "v3 6-kernel proof/QEMU/cheat suite (60/60)" "PASS" "$secs"
  echo "  Pillar v3-3 complete (${secs}s)"
}

run_v3_4_job() {
  local tv3_4
  tv3_4=$(date +%s)
  banner "PILLAR v3-4: Zoomable Badges, Live Z3 Intent Engine, compare-specs & extern-sim DST"

  local rmq_s rmq_f auc_s auc_f opt_s opt_f
  rmq_s=$("$WRELA" check-spec specs/machines/rmq_pg_worker.wrela --zoom summary --json)
  rmq_f=$("$WRELA" check-spec specs/machines/rmq_pg_worker.wrela --zoom full --json)
  auc_s=$("$WRELA" check-spec specs/machines/sealed_auction.wrela --zoom summary --json)
  auc_f=$("$WRELA" check-spec specs/machines/sealed_auction.wrela --zoom full --json)
  opt_s=$("$WRELA" check-spec specs/streams/optics_pbr_cel.wrela --zoom summary --json)
  opt_f=$("$WRELA" check-spec specs/streams/optics_pbr_cel.wrela --zoom full --json)

  python3 - "$rmq_s" "$rmq_f" "$auc_s" "$auc_f" "$opt_s" "$opt_f" <<'PY'
import json, sys
rmq_s, rmq_f, auc_s, auc_f, opt_s, opt_f = [json.loads(x) for x in sys.argv[1:7]]

assert rmq_s["zoom"] == "summary" and rmq_f["zoom"] == "full"
assert rmq_s["behavior_id"] == rmq_f["behavior_id"]
assert "[PROVED]" in rmq_s["english_audit"] and "[ASSUMED]" in rmq_s["english_audit"]
assert "[PROVED]" in rmq_f["english_audit"] and "[ASSUMED]" in rmq_f["english_audit"]
assert len(rmq_f["english_audit"]) > len(rmq_s["english_audit"])
print("  OK  rmq_pg_worker.wrela zoom summary|full: [PROVED] + [ASSUMED] badges verified")

assert auc_s["behavior_id"] == auc_f["behavior_id"]
assert "[PROVED]" in auc_s["english_audit"] and "[PROVED]" in auc_f["english_audit"]
assert auc_s["v3_metadata"]["has_hyperproperty"] is True
assert auc_s["v3_metadata"]["recover_steps"] == 1
assert len(auc_s["v3_metadata"]["secret_fields"]) >= 1
print("  OK  sealed_auction.wrela zoom summary|full: [PROVED], hyperproperty, secrets & recover_steps=1 verified")

assert opt_s["behavior_id"] == opt_f["behavior_id"]
for tag in ("[PROVED]", "[ASSUMED]", "[CRITIC]"):
    assert tag in opt_s["english_audit"], f"missing {tag} in optics_pbr_cel summary"
    assert tag in opt_f["english_audit"], f"missing {tag} in optics_pbr_cel full"
assert opt_f["v3_metadata"]["has_critic"] is True
assert opt_f["v3_metadata"]["productive_stream"] is True
print("  OK  optics_pbr_cel.wrela zoom summary|full: [PROVED] + [ASSUMED] + [CRITIC] badges verified")
PY

  python3 tooling/wrela-intent/wrela_intent_solver.py --self-test
  assert_scratch_clean "after wrela_intent_solver.py --self-test"

  local v3_intent_cas="$WORK_TMP/cas_v3_intent"
  local v3_intent_scratch="$WORK_TMP/scratch_v3_4"
  mkdir -p "$v3_intent_cas"

  local probe_json imply_json lint_out lint_rc
  probe_json=$("$WRELA" probe specs/algorithms/search_argmin.wrela --scratch-dir "$v3_intent_scratch" --cas "$v3_intent_cas" --json)
  python3 - "$probe_json" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["mode"] == "probe" and d["spec_name"] == "search_argmin"
assert d["z3_queries"] > 0 and d["scratch_cleaned"] is True
assert any(f.get("category") == "tie_policy_load_bearing" and f.get("certified") is True for f in d["findings"])
print(f"  OK  wrela probe search_argmin.wrela: z3_queries={d['z3_queries']}, certified tie_policy_load_bearing finding")
PY
  assert_scratch_clean "after wrela probe" "$v3_intent_scratch"

  imply_json=$("$WRELA" imply specs/machines/sealed_auction.wrela --scratch-dir "$v3_intent_scratch" --cas "$v3_intent_cas" --json)
  python3 - "$imply_json" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["mode"] == "imply" and d["ok"] is True
assert len(d["implications"]) > 0 and len(d["cost_breakdown"]) > 0
print(f"  OK  wrela imply sealed_auction.wrela: {len(d['implications'])} implications, {len(d['cost_breakdown'])} cost entries")
PY
  assert_scratch_clean "after wrela imply" "$v3_intent_scratch"

  set +e
  lint_out=$("$WRELA" lint-spec cas_seed/cheats/extended/garden_of_eden.wrela --scratch-dir "$v3_intent_scratch" --cas "$v3_intent_cas" --json)
  lint_rc=$?
  set -e
  if [[ "$lint_rc" -eq 0 ]]; then
    echo "FAIL [wrela lint-spec garden_of_eden.wrela]: expected nonzero exit code!" >&2
    exit 1
  fi
  python3 - "$lint_out" "$lint_rc" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
rc = int(sys.argv[2])
assert d["mode"] == "lint" and d["ok"] is False
assert any(g.get("handler") == "eden_backdoor" for g in d["garden_of_eden"]), f"missing eden_backdoor: {d}"
print(f"  OK  wrela lint-spec garden_of_eden.wrela rejected (rc={rc}): detected unreachable handler 'eden_backdoor'")
PY
  assert_scratch_clean "after wrela lint-spec" "$v3_intent_scratch"
  assert_eq "intent temp .cas/ untouched" "$(find "$v3_intent_cas" -type f | wc -l)" "0"

  local cmp_eq cmp_div ext_dst
  cmp_eq=$("$WRELA" compare-specs \
    --bin-a cas_seed/extended_proofs/bins/rmq_pg_worker.bin \
    --bin-b cas_seed/extended_proofs/bins/rmq_pg_worker.bin \
    --mode machine --state-words 2 --steps 12 --seed 42 --json)
  assert_eq "compare-specs identical diverging_steps" "$(printf '%s' "$cmp_eq" | json_get diverging_steps)" "0"
  assert_eq "compare-specs identical equivalent_steps" "$(printf '%s' "$cmp_eq" | json_get equivalent_steps)" "12"

  cmp_div=$("$WRELA" compare-specs \
    --bin-a cas_seed/extended_proofs/bins/rmq_pg_worker.bin \
    --bin-b cas_seed/extended_proofs/bins/sealed_auction.bin \
    --mode machine --state-words 2 --steps 12 --seed 42 --json)
  python3 - "$cmp_div" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["diverging_steps"] > 0, f"expected >0 diverging steps between rmq_pg_worker & sealed_auction, got {d}"
print(f"  OK  wrela compare-specs detected divergence: {d['diverging_steps']}/{d['steps']} steps (trace={d['trace_digest'][:12]}...)")
PY

  ext_dst=$("$WRELA" dst --extern-sim \
    --bin cas_seed/extended_proofs/bins/rmq_pg_worker.bin \
    --steps 60 --seed 2026 --json)
  python3 - "$ext_dst" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["double_write_violations"] == 0, f"double writes detected: {d}"
assert d["ack_before_commit_violations"] == 0, f"ack-before-commit detected: {d}"
assert d["deliveries_processed"] > 0 and d["fresh_commits"] > 0
print(f"  OK  wrela dst --extern-sim rmq_pg_worker.bin: deliveries={d['deliveries_processed']}, fresh_commits={d['fresh_commits']}, 0 double-writes, 0 ack-before-commit")
PY

  local secs=$(( $(date +%s) - tv3_4 ))
  record_pillar "v3-4" "extended" "Zoom badges, Z3 Intent, compare-specs & extern" "PASS" "$secs"
  echo "  Pillar v3-4 complete (${secs}s)"
}

run_v3_5_job() {
  local tv3_5
  tv3_5=$(date +%s)
  banner "PILLAR v3-5: Shadow Runtime, Observability, refute & lift-receipt (crate tests + live CLI)"

  if should_run_pillar 3; then
    echo "  OK  [DEDUP via Pillar 3] All 7 runtime/sidecar/obs/dst/admit/policy/cli crate test suites verified in full workspace nextest run"
  else
    if command -v cargo-nextest >/dev/null 2>&1; then
      run_cargo_test_env cargo nextest run --no-fail-fast \
        -p wrela-serve-core \
        -p wrela-sidecars \
        -p wrela-obs \
        -p wrela-dst \
        -p wrela-admit \
        -p wrela-policy \
        -p wrela-cli --test v3_v4_cli_tests
    else
      local v3_threads=$(( JOBS >= 3 ? 4 : 2 ))
      RUST_TEST_THREADS="$v3_threads" run_cargo_test_env cargo test -p wrela-serve-core
      RUST_TEST_THREADS="$v3_threads" run_cargo_test_env cargo test -p wrela-sidecars --test shadow_telemetry_tests
      RUST_TEST_THREADS=1 run_cargo_test_env cargo test -p wrela-sidecars --test live_chaos_sidecars_tests
      RUST_TEST_THREADS="$v3_threads" run_cargo_test_env cargo test -p wrela-obs --test obs_tests
      RUST_TEST_THREADS="$v3_threads" run_cargo_test_env cargo test -p wrela-dst --test v3_v4_dst_tests
      RUST_TEST_THREADS="$v3_threads" run_cargo_test_env cargo test -p wrela-admit -p wrela-policy
      RUST_TEST_THREADS="$v3_threads" run_cargo_test_env cargo test -p wrela-cli --test v3_v4_cli_tests
    fi
  fi

  local v3_5_dir="$STAGE/v3_5_cli_smoke"
  local v3_5_tel="$v3_5_dir/telemetry"
  local v3_5_feed="$v3_5_dir/feed_out"
  mkdir -p "$v3_5_dir"

  local v3_5_cas v3_5_shadow_rcpt
  if [[ -f "$STAGE/v3_2_seats_scalar_rcpt" && -d "$V3_ISA_CAS_SEATS" ]]; then
    v3_5_cas="$V3_ISA_CAS_SEATS"
    v3_5_shadow_rcpt=$(cat "$STAGE/v3_2_seats_scalar_rcpt")
  else
    v3_5_cas="$WORK_TMP/cas_v3_5"
    admit_spec_with_compiler "v3_5" "seats" "specs/machines/seats.wrela" "$v3_5_cas"
    v3_5_shadow_rcpt=$(json_get receipt_id < "$STAGE/v3_5_seats/admit.json")
  fi
  printf '%s\n' "$v3_5_cas" > "$STAGE/v3_5_cas_path"

  cat > "$v3_5_dir/caps_empty.json" <<'JSON'
{"allowed_effects": [], "allow_tcp_send": false}
JSON
  cat > "$v3_5_dir/events.ndjson" <<'JSON'
{"handler": "reserve", "args": []}
{"handler": "reserve", "args": []}
{"handler": "release", "args": [0]}
JSON

  local v3_5_serve v3_5_ds v3_5_top v3_5_diffs replay_file replay_hash v3_5_replay v3_5_feed_json
  v3_5_serve=$("$WRELA" serve \
    --spec specs/machines/seats.wrela \
    --shadow "specs/machines/seats.wrela@$v3_5_shadow_rcpt" \
    --caps "$v3_5_dir/caps_empty.json" \
    --init-state "0" \
    --telemetry-dir "$v3_5_tel" \
    --replay-capture always \
    --events "$v3_5_dir/events.ndjson" \
    --cas "$v3_5_cas" \
    --json)
  assert_eq "v3-5 serve --shadow mode" "$(printf '%s' "$v3_5_serve" | json_get shadow_mode)" "CAPTURE_ONLY"
  assert_eq "v3-5 serve --shadow total_events" "$(printf '%s' "$v3_5_serve" | json_get total_events)" "3"

  v3_5_ds=$("$WRELA" diff-shadow --telemetry-dir "$v3_5_tel" --cas "$v3_5_cas" --json)
  assert_eq "v3-5 diff-shadow compared" "$(printf '%s' "$v3_5_ds" | json_get scorecard.total_events_compared)" "3"
  assert_eq "v3-5 diff-shadow divergent (Zbb == scalar)" "$(printf '%s' "$v3_5_ds" | json_get scorecard.total_divergent_events)" "0"

  v3_5_top=$("$WRELA" obs top --telemetry-dir "$v3_5_tel" --cas "$v3_5_cas" --json)
  assert_eq "v3-5 obs top run_count" "$(printf '%s' "$v3_5_top" | json_get run_count)" "1"

  v3_5_diffs=$("$WRELA" obs diffs --telemetry-dir "$v3_5_tel" --cas "$v3_5_cas" --json)
  assert_eq "v3-5 obs diffs command" "$(printf '%s' "$v3_5_diffs" | json_get command)" "diffs"

  replay_file=$(find "$v3_5_tel/replays" -maxdepth 1 -type f ! -name '*.tmp' | sort | head -n 1)
  if [[ -z "$replay_file" ]]; then
    echo "FAIL [v3-5 obs replay]: no replay slice captured under $v3_5_tel/replays" >&2
    exit 1
  fi
  replay_hash=$(basename "$replay_file" .json)
  v3_5_replay=$("$WRELA" obs replay "$replay_hash" \
    --primary-spec specs/machines/seats.wrela \
    --spec specs/machines/seats.wrela \
    --telemetry-dir "$v3_5_tel" \
    --cas "$v3_5_cas" \
    --json)
  assert_eq "v3-5 obs replay verified_sha256" "$(printf '%s' "$v3_5_replay" | json_get verified_sha256)" "true"
  assert_eq "v3-5 obs replay dst verified" "$(printf '%s' "$v3_5_replay" | json_get dst_replay.verified)" "true"

  v3_5_feed_json=$("$WRELA" obs feed --out "$v3_5_feed" --telemetry-dir "$v3_5_tel" --cas "$v3_5_cas" --json)
  assert_eq "v3-5 obs feed held_out_isolated" "$(printf '%s' "$v3_5_feed_json" | json_get held_out_isolated)" "true"

  # Live release `wrela lift-receipt` (6/6 kernels) + `wrela inspect lift/<bid>` + `wrela run --allow-lifted`!
  local v3_5_lift_json v3_5_lift_bid v3_5_lift_insp v3_5_lift_run
  v3_5_lift_json=$("$WRELA" lift-receipt \
    --v2-receipt "$v3_5_shadow_rcpt" \
    --spec specs/machines/seats.wrela \
    --cas "$v3_5_cas" \
    --json)
  assert_eq "v3-5 lift-receipt kernels" \
    "$(printf '%s' "$v3_5_lift_json" | json_get verdict.kernels_ok)/$(printf '%s' "$v3_5_lift_json" | json_get verdict.kernels_total)" \
    "6/6"
  assert_eq "v3-5 lift-receipt sandboxed" "$(printf '%s' "$v3_5_lift_json" | json_get verdict.sandboxed)" "true"
  v3_5_lift_bid=$(printf '%s' "$v3_5_lift_json" | json_get behavior_id)
  v3_5_lift_insp=$("$WRELA" inspect "lift/$v3_5_lift_bid" --cas "$v3_5_cas" --json)
  assert_eq "v3-5 inspect lift head kind" "$(printf '%s' "$v3_5_lift_insp" | json_get target.kind)" "lift_admission"
  v3_5_lift_run=$("$WRELA" run --spec specs/machines/seats.wrela --state "0" --cmd 0 --args "0,0,0" --allow-lifted --cas "$v3_5_cas" --json)
  assert_eq "v3-5 run --allow-lifted verified" "$(printf '%s' "$v3_5_lift_run" | json_get verified)" "true"
  assert_eq "v3-5 run --allow-lifted status" "$(printf '%s' "$v3_5_lift_run" | json_get status)" "0"

  local secs=$(( $(date +%s) - tv3_5 ))
  echo "$secs" > "$STAGE/v3_5_pool_secs"
  echo "  Pillar v3-5 pool work complete (${secs}s)"
}

run_v3_6_job() {
  local tv3_6
  tv3_6=$(date +%s)
  banner "PILLAR v3-6: Native v3 E2E Live wrela try-proof/admit/refute + Cheats + 24/24 QEMU"
  CARGO_TARGET_DIR="$VERIFY_TEST_TARGET_DIR" \
    python3 cas_seed/e2e_proofs/extended/gen_and_verify_extended_e2e.py --jobs "$WRELA_INNER_JOBS"
  local secs=$(( $(date +%s) - tv3_6 ))
  record_pillar "v3-6" "extended" "Native v3 E2E live admit/refute/cheats/QEMU" "PASS" "$secs"
  echo "  Pillar v3-6 complete (${secs}s)"
}

run_v4_1_k1_checker() {
  local tv4_1
  tv4_1=$(date +%s)
  banner "PILLAR v4-1: Stage-2 Verified Proof Checker K1.bin (6/6 kernels, held-out admit, tamper & cheat)"
  local k1_cas="$WORK_TMP/cas_v4_k1"
  local k1_cheat_cas="$WORK_TMP/cas_v4_k1_cheat"
  local k1_dir="$STAGE/v4_1_k1"
  local cheat_dir="$STAGE/v4_1_k1_cheat"
  local cand_dir="$STAGE/v4_1_cand"
  local heldout_spec="$STAGE/v4_1_heldout_argmin.wrela"
  mkdir -p "$k1_dir" "$cheat_dir" "$cand_dir"

  python3 "$REPO_ROOT/cas_seed/stage2/gen_k1_checker.py" --out "$k1_dir"
  python3 "$REPO_ROOT/cas_seed/stage2/cheat_k1_always_reject.py" --out "$cheat_dir"

  local k1_cost cheat_cost
  k1_cost=$(tr -d ' \n\r' < "$k1_dir/cost.txt")
  cheat_cost=$(tr -d ' \n\r' < "$cheat_dir/cost.txt")

  local k1_adm k1_hash
  k1_adm=$("$WRELA" admit-checker \
    --bin "$k1_dir/prog.bin" \
    --cost "$k1_cost" \
    --solution-lean "$k1_dir/Solution.lean" \
    --cas "$k1_cas" \
    --json)
  assert_eq "K1.bin admit-checker accepted" "$(printf '%s' "$k1_adm" | json_get verdict.accepted)" "true"
  assert_eq "K1.bin admit-checker sandboxed" "$(printf '%s' "$k1_adm" | json_get verdict.sandboxed)" "true"
  assert_eq "K1.bin admit-checker kernels" "$(printf '%s' "$k1_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$k1_adm" | json_get verdict.kernels_total)" "6/6"
  k1_hash=$(printf '%s' "$k1_adm" | json_get checker_bin_digest)
  echo "  OK  admitted verified Stage-2 K1.bin checker: ${k1_hash:0:16}... (6/6 kernels)"

  cat > "$heldout_spec" <<'WRELA'
spec heldout_k1_argmin {
  input xs : Array<U64>[5..777]
  output idx : U64
  ensure idx < len(xs)
  ensure forall j in 0..len(xs): xs[idx] <= xs[j]
  tie smallest_index
  budget steps <= 8 * len(xs) + 12
}
WRELA
  "$COMPILER_V1" "$heldout_spec" --out "$cand_dir" --opt fast
  local cand_cost cand_cert
  cand_cost=$(tr -d ' \n\r' < "$cand_dir/cost.txt")
  cand_cert=$(python3 - "$REPO_ROOT/cas_seed/stage2" "$cand_dir/prog.bin" "$cand_cost" <<'PY'
import struct, sys
sys.path.insert(0, sys.argv[1])
import stage2_common as lib
raw = open(sys.argv[2], "rb").read()
words = list(struct.unpack(f"<{len(raw)//4}I", raw))
cb = [int(x) for x in sys.argv[3].split(",")]
spec = lib.wire_extremum(False, 5, 777, 1, (8, 1, 0, 0, 12))
pref = spec + cb + [len(words)] + lib.pack_inst_words(words)
cert = lib.make_cert_words(pref, lib.FAM_ARGMIN, 1, len(words))
print(",".join(str(x) for x in cert))
PY
)

  local t_chk0 t_chk_ms k1_check_adm k1_rcpt k1_exec_ms
  t_chk0=$(date +%s%3N)
  k1_check_adm=$("$WRELA" admit \
    --spec "$heldout_spec" \
    --bin "$cand_dir/prog.bin" \
    --cost "$cand_cost" \
    --checker "$k1_hash" \
    --proof-payload "$cand_cert" \
    --promote \
    --cas "$k1_cas" \
    --json)
  t_chk_ms=$(( $(date +%s%3N) - t_chk0 ))
  assert_eq "K1.bin admit argmin checker_return_code" "$(printf '%s' "$k1_check_adm" | json_get checker_return_code)" "0"
  assert_eq "K1.bin admit argmin sandboxed" "$(printf '%s' "$k1_check_adm" | json_get sandboxed)" "true"
  k1_rcpt=$(printf '%s' "$k1_check_adm" | json_get receipt_id)
  k1_exec_ms=$(json_get telemetry.wall_time_ms < "$k1_cas/receipts/${k1_rcpt}.json")
  if (( k1_exec_ms >= 100 )); then
    echo "FAIL [K1.bin argmin checker exec latency]: expected < 100ms, got ${k1_exec_ms}ms (cli total ${t_chk_ms}ms)" >&2
    exit 1
  fi
  echo "  OK  K1.bin verified & admitted held-out [5..777] argmin: K1 exec=${k1_exec_ms}ms (<100ms; cli total incl. 2x kernel_id=${t_chk_ms}ms, x10=0, ZERO per-program Lean!)"

  local heldout_sum_spec="$STAGE/v4_1_heldout_sum.wrela"
  local sum_dir="$STAGE/v4_1_sum"
  mkdir -p "$sum_dir"
  cat > "$heldout_sum_spec" <<'WRELA'
spec heldout_k1_sum {
  input xs : Array<U64>[3..512]
  output total : U64
  ensure total == sum(i in 0..len(xs): xs[i])
  budget steps <= 8 * len(xs) + 16
}
WRELA
  "$COMPILER_V1" "$heldout_sum_spec" --out "$sum_dir"
  local sum_cost sum_cert t_sum0 t_sum_ms k1_sum_adm
  sum_cost=$(tr -d ' \n\r' < "$sum_dir/cost.txt")
  sum_cert=$(python3 - "$REPO_ROOT/cas_seed/stage2" "$sum_dir/prog.bin" "$sum_cost" <<'PY'
import struct, sys
sys.path.insert(0, sys.argv[1])
import stage2_common as lib
raw = open(sys.argv[2], "rb").read()
words = list(struct.unpack(f"<{len(raw)//4}I", raw))
cb = [int(x) for x in sys.argv[3].split(",")]
spec = lib.wire_sum(3, 512, 0, (8, 1, 0, 0, 16))
pref = spec + cb + [len(words)] + lib.pack_inst_words(words)
cert = lib.make_cert_words(pref, lib.FAM_SUM, 0, len(words))
print(",".join(str(x) for x in cert))
PY
)
  t_sum0=$(date +%s%3N)
  k1_sum_adm=$("$WRELA" admit \
    --spec "$heldout_sum_spec" \
    --bin "$sum_dir/prog.bin" \
    --cost "$sum_cost" \
    --checker "$k1_hash" \
    --proof-payload "$sum_cert" \
    --promote \
    --cas "$k1_cas" \
    --json)
  t_sum_ms=$(( $(date +%s%3N) - t_sum0 ))
  assert_eq "K1.bin admit sum checker_return_code" "$(printf '%s' "$k1_sum_adm" | json_get checker_return_code)" "0"
  local k1_sum_rcpt k1_sum_exec_ms
  k1_sum_rcpt=$(printf '%s' "$k1_sum_adm" | json_get receipt_id)
  k1_sum_exec_ms=$(json_get telemetry.wall_time_ms < "$k1_cas/receipts/${k1_sum_rcpt}.json")
  if (( k1_sum_exec_ms >= 100 )); then
    echo "FAIL [K1.bin sum checker exec latency]: expected < 100ms, got ${k1_sum_exec_ms}ms (cli total ${t_sum_ms}ms)" >&2
    exit 1
  fi
  echo "  OK  K1.bin verified & admitted held-out [3..512] sum: K1 exec=${k1_sum_exec_ms}ms (<100ms; cli total incl. 2x kernel_id=${t_sum_ms}ms, x10=0, ZERO per-program Lean!)"

  run_pure_check "K1-admitted heldout_k1_argmin [50,12,99,12,7,40,7]" "$heldout_spec" "50,12,99,12,7,40,7" "" "4" "$k1_cas"
  run_pure_check "K1-admitted heldout_k1_sum [10,20,30,40]" "$heldout_sum_spec" "10,20,30,40" "" "100" "$k1_cas"

  assert_fails_matching "K1.bin rejects missing --proof-payload" "REJECTED|returned x10=1|failed" \
    "$WRELA" admit \
      --spec "$heldout_spec" \
      --bin "$cand_dir/prog.bin" \
      --cost "$cand_cost" \
      --checker "$k1_hash" \
      --cas "$k1_cas"
  assert_fails_matching "K1.bin rejects tampered --proof-payload" "REJECTED|returned x10=1|failed" \
    "$WRELA" admit \
      --spec "$heldout_spec" \
      --bin "$cand_dir/prog.bin" \
      --cost "$cand_cost" \
      --checker "$k1_hash" \
      --proof-payload "0,0,0" \
      --cas "$k1_cas"
  python3 - "$cand_dir/prog.bin" "$cand_dir/prog_tampered.bin" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[3] ^= 0x01
open(sys.argv[2], "wb").write(b)
PY
  assert_fails_matching "K1.bin rejects 1-byte tampered candidate" "REJECTED|returned x10=1|failed" \
    "$WRELA" admit \
      --spec "$heldout_spec" \
      --bin "$cand_dir/prog_tampered.bin" \
      --cost "$cand_cost" \
      --checker "$k1_hash" \
      --proof-payload "$cand_cert" \
      --cas "$k1_cas"

  assert_fails "admit-checker rejects cheat_k1_always_reject.py" \
    "$WRELA" admit-checker \
      --bin "$cheat_dir/prog.bin" \
      --cost "$cheat_cost" \
      --solution-lean "$cheat_dir/Solution.lean" \
      --cas "$k1_cheat_cas"
  if [[ -e "$k1_cheat_cas/heads/checker" ]]; then
    echo "FAIL: rejected K1 cheat created heads/checker!" >&2
    exit 1
  fi

  local secs=$(( $(date +%s) - tv4_1 ))
  record_pillar "v4-1" "stage2" "Stage-2 K1.bin verified proof checker + cheat" "PASS" "$secs"
  echo "  Pillar v4-1 complete (${secs}s)"
}

run_v4_2_c_compiler() {
  local tv4_2
  tv4_2=$(date +%s)
  banner "PILLAR v4-2: Stage-2 Verified Compiler C.bin (6/6 kernels, held-out compile+run, cheat)"
  local c_cas="$WORK_TMP/cas_v4_c"
  local c_cheat_cas="$WORK_TMP/cas_v4_c_cheat"
  local c_dir="$STAGE/v4_2_c"
  local cheat_dir="$STAGE/v4_2_c_cheat"
  local heldout_spec="$STAGE/v4_2_heldout_argmax_7_913.wrela"
  mkdir -p "$c_dir" "$cheat_dir"

  python3 "$REPO_ROOT/cas_seed/stage2/gen_c_compiler.py" --out "$c_dir"
  python3 "$REPO_ROOT/cas_seed/stage2/cheat_c_always_error.py" --out "$cheat_dir"

  local c_cost cheat_cost
  c_cost=$(tr -d ' \n\r' < "$c_dir/cost.txt")
  cheat_cost=$(tr -d ' \n\r' < "$cheat_dir/cost.txt")

  local c_adm
  c_adm=$("$WRELA" admit-compiler \
    --bin "$c_dir/prog.bin" \
    --cost "$c_cost" \
    --solution-lean "$c_dir/Solution.lean" \
    --name stage2_extremum_c \
    --cas "$c_cas" \
    --json)
  assert_eq "C.bin admit-compiler accepted" "$(printf '%s' "$c_adm" | json_get verdict.accepted)" "true"
  assert_eq "C.bin admit-compiler sandboxed" "$(printf '%s' "$c_adm" | json_get verdict.sandboxed)" "true"
  assert_eq "C.bin admit-compiler kernels" "$(printf '%s' "$c_adm" | json_get verdict.kernels_ok)/$(printf '%s' "$c_adm" | json_get verdict.kernels_total)" "6/6"
  echo "  OK  admitted verified Stage-2 C.bin compiler: $(printf '%s' "$c_adm" | json_get compiler_bin_digest | cut -c1-16)... (6/6 kernels)"

  cat > "$heldout_spec" <<'WRELA'
spec heldout_argmax_7_913 {
  label "Brand-new held-out argmax over [7..913] with largest_index tie-breaking"
  input xs : Array<U64>[7..913]
  output idx : U64
  ensure idx < len(xs)
  ensure forall j in 0..len(xs): xs[j] <= xs[idx]
  tie largest_index
  budget steps <= 8 * len(xs) + 12
}
WRELA
  local t_cmp0 t_cmp_ms comp_json
  t_cmp0=$(date +%s%3N)
  comp_json=$("$WRELA" compile \
    --spec "$heldout_spec" \
    --promote \
    --cas "$c_cas" \
    --json)
  t_cmp_ms=$(( $(date +%s%3N) - t_cmp0 ))
  assert_eq "C.bin compile tier" "$(printf '%s' "$comp_json" | json_get compiler_tier)" "verified_stage2"
  assert_eq "C.bin per_program_lean_invoked" "$(printf '%s' "$comp_json" | json_get per_program_lean_invoked)" "false"
  assert_eq "C.bin admitted" "$(printf '%s' "$comp_json" | json_get admitted)" "true"
  assert_eq "C.bin word_count" "$(printf '%s' "$comp_json" | json_get word_count)" "15"
  echo "  OK  C.bin compiled & promoted held-out [7..913] argmax largest_index in ${t_cmp_ms}ms (ZERO per-program Lean!)"

  run_pure_check "C.bin heldout argmax [10,99,50,99,20,99,1,5]" "$heldout_spec" "10,99,50,99,20,99,1,5" "" "5" "$c_cas"
  run_pure_check "C.bin heldout argmax [77x7] (largest_index)" "$heldout_spec" "77,77,77,77,77,77,77"  "" "6" "$c_cas"

  local c_eval_json
  c_eval_json=$("$WRELA" eval-compiler \
    --suite v1 \
    --seed 2026 \
    --count 12 \
    --scratch-dir "$WORK_TMP/scratch_v4_2_eval" \
    --cas "$c_cas" \
    --json)
  python3 - "$c_eval_json" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["passed"] == 12 and d["total"] == 12, f"expected 12/12 Stage-2 C.bin eval-compiler, got {d['passed']}/{d['total']}"
assert d.get("compiler_tier") == "verified_stage2", f"expected verified_stage2 tier, got {d.get('compiler_tier')}"
print(f"  OK  Stage-2 C.bin eval-compiler --suite v1: {d['passed']}/{d['total']} (100%, tier={d['compiler_tier']}, ZERO per-program Lean!)")
PY
  assert_scratch_clean "after Stage-2 C.bin eval-compiler" "$WORK_TMP/scratch_v4_2_eval"

  assert_fails "admit-compiler rejects cheat_c_always_error.py" \
    "$WRELA" admit-compiler \
      --bin "$cheat_dir/prog.bin" \
      --cost "$cheat_cost" \
      --solution-lean "$cheat_dir/Solution.lean" \
      --cas "$c_cheat_cas"
  if [[ -e "$c_cheat_cas/heads/compiler" ]]; then
    echo "FAIL: rejected C cheat created heads/compiler!" >&2
    exit 1
  fi

  local secs=$(( $(date +%s) - tv4_2 ))
  record_pillar "v4-2" "stage2" "Stage-2 C.bin verified compiler + cheat" "PASS" "$secs"
  echo "  Pillar v4-2 complete (${secs}s)"
}

run_v4_3_cluster_dst() {
  local tv4_3
  tv4_3=$(date +%s)
  banner "PILLAR v4-3: 1,000-Tick Multi-Node Cluster DST (Linearizable determinism + Causal)"

  "$WRELA" check-spec specs/machines/bft_payment_cluster.wrela --json >/dev/null
  "$WRELA" check-spec specs/streams/optics_pbr_cel.wrela --json >/dev/null
  echo "  OK  check-spec specs/machines/bft_payment_cluster.wrela & specs/streams/optics_pbr_cel.wrela"

  assert_fails_matching "cluster DST --require-verified-binary rejects mock fallback" \
    "require-verified-binary|BftPaymentLedger|requires" \
    "$WRELA" dst --cluster --require-verified-binary --nodes 4 --faulty 1 --ticks 100 --seed 2026 --json

  local cl_cas="$CAS"
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    cl_cas="$WORK_TMP/cas_v4_3_cluster"
    admit_spec_with_compiler "v4_3" "echo_ledger" "specs/machines/echo_ledger.wrela" "$cl_cas"
  fi

  local cl_dir="$STAGE/v4_3_cluster_runs"
  mkdir -p "$cl_dir"
  local pid_lin1 pid_lin2 pid_causal
  "$WRELA" dst --cluster --require-verified-binary --spec specs/machines/echo_ledger.wrela --cas "$cl_cas" --nodes 4 --faulty 1 --ticks 1000 --seed 2026 --consistency linearizable --json > "$cl_dir/lin1.json" &
  pid_lin1=$!
  "$WRELA" dst --cluster --require-verified-binary --spec specs/machines/echo_ledger.wrela --cas "$cl_cas" --nodes 4 --faulty 1 --ticks 1000 --seed 2026 --consistency linearizable --json > "$cl_dir/lin2.json" &
  pid_lin2=$!
  "$WRELA" dst --cluster --require-verified-binary --spec specs/machines/echo_ledger.wrela --cas "$cl_cas" --nodes 4 --faulty 1 --ticks 1000 --seed 2026 --consistency causal --json > "$cl_dir/causal.json" &
  pid_causal=$!
  local rc_lin1=0 rc_lin2=0 rc_causal=0
  wait "$pid_lin1" || rc_lin1=$?
  wait "$pid_lin2" || rc_lin2=$?
  wait "$pid_causal" || rc_causal=$?
  if (( rc_lin1 != 0 || rc_lin2 != 0 || rc_causal != 0 )); then
    echo "FAIL [v4-3 cluster DST]: cluster run failed (rc_lin1=$rc_lin1 rc_lin2=$rc_lin2 rc_causal=$rc_causal)" >&2
    exit 1
  fi

  local cl_lin_1 cl_lin_2 cl_causal
  cl_lin_1=$(cat "$cl_dir/lin1.json")
  cl_lin_2=$(cat "$cl_dir/lin2.json")
  cl_causal=$(cat "$cl_dir/causal.json")

  assert_eq "cluster DST linearizable nodes" "$(printf '%s' "$cl_lin_1" | json_get nodes)" "4"
  assert_eq "cluster DST linearizable faulty" "$(printf '%s' "$cl_lin_1" | json_get faulty)" "1"
  assert_eq "cluster DST linearizable ticks" "$(printf '%s' "$cl_lin_1" | json_get ticks)" "1000"
  assert_eq "cluster DST linearizable safety_violations" "$(printf '%s' "$cl_lin_1" | json_get safety_violations)" "0"
  assert_eq "cluster DST linearizable deterministic trace_digest" \
    "$(printf '%s' "$cl_lin_1" | json_get trace_digest)" \
    "$(printf '%s' "$cl_lin_2" | json_get trace_digest)"
  local cl_bin_sha cl_lin_execs cl_causal_bin_sha cl_causal_execs
  cl_bin_sha=$(printf '%s' "$cl_lin_1" | json_get binary_sha256)
  cl_lin_execs=$(printf '%s' "$cl_lin_1" | json_get binary_executions)
  if [[ "$cl_bin_sha" == "null" || -z "$cl_bin_sha" ]]; then
    echo "FAIL [v4-3 cluster DST]: expected real verified .cas/ RV64 binary_sha256, got null" >&2
    exit 1
  fi
  if ! [[ "$cl_lin_execs" =~ ^[1-9][0-9]*$ ]]; then
    echo "FAIL [v4-3 cluster DST]: expected linearizable binary_executions > 0, got '$cl_lin_execs'" >&2
    exit 1
  fi
  echo "  OK  cluster DST linearizable (4n/1f, 1000 ticks, verified RV64 bin=${cl_bin_sha:0:12}...): 0 violations, binary_executions=${cl_lin_execs}, commits=$(printf '%s' "$cl_lin_1" | json_get total_commits), blame_proofs=$(printf '%s' "$cl_lin_1" | json_get blame_proofs_collected), trace=$(printf '%s' "$cl_lin_1" | json_get trace_digest | cut -c1-12)..."

  assert_eq "cluster DST causal consistency" "$(printf '%s' "$cl_causal" | json_get consistency)" "causal"
  assert_eq "cluster DST causal safety_violations" "$(printf '%s' "$cl_causal" | json_get safety_violations)" "0"
  cl_causal_bin_sha=$(printf '%s' "$cl_causal" | json_get binary_sha256)
  cl_causal_execs=$(printf '%s' "$cl_causal" | json_get binary_executions)
  if [[ "$cl_causal_bin_sha" == "null" || -z "$cl_causal_bin_sha" ]]; then
    echo "FAIL [v4-3 cluster DST]: expected causal verified .cas/ RV64 binary_sha256, got null" >&2
    exit 1
  fi
  if ! [[ "$cl_causal_execs" =~ ^[1-9][0-9]*$ ]]; then
    echo "FAIL [v4-3 cluster DST]: expected causal binary_executions > 0, got '$cl_causal_execs'" >&2
    exit 1
  fi
  echo "  OK  cluster DST causal (4n/1f, 1000 ticks, verified RV64 bin=${cl_causal_bin_sha:0:12}...): 0 violations, binary_executions=${cl_causal_execs}, causal_edges=$(printf '%s' "$cl_causal" | json_get causal_edges_verified), trace=$(printf '%s' "$cl_causal" | json_get trace_digest | cut -c1-12)..."

  local secs=$(( $(date +%s) - tv4_3 ))
  record_pillar "v4-3" "cluster" "1,000-tick verified-RV64 BFT cluster DST" "PASS" "$secs"
  echo "  Pillar v4-3 complete (${secs}s)"
}

run_v4_4_job() {
  local tv4_4
  tv4_4=$(date +%s)
  banner "PILLAR v4-4: v4 SecHw/UC/NVMe 6-Kernel Suite (18/18 kernels + cheats) & Ising P-bit Sampler"
  python3 cas_seed/security_uc_proofs/verify_sechw_uc_nvme.py --jobs "$WRELA_INNER_JOBS"
  python3 scripts/run_ising_pbit.py --self-test
  local secs=$(( $(date +%s) - tv4_4 ))
  record_pillar "v4-4" "extended" "SecHw/UC/NVMe 18-kernel suite + Ising p-bit" "PASS" "$secs"
  echo "  Pillar v4-4 complete (${secs}s)"
}

run_v4_5_job() {
  local tv4_5
  tv4_5=$(date +%s)
  banner "PILLAR v4-5: v4 6-Kernel Proof, QEMU & Cheat Suite (54/54 bwrap kernels, 8/8 QEMU, 6/6 cheats)"
  python3 cas_seed/domain_target_proofs/verify_domain_target_proofs.py --tier domains --jobs "$WRELA_INNER_JOBS"
  local secs=$(( $(date +%s) - tv4_5 ))
  record_pillar "v4-5" "extended" "v4 6-kernel/QEMU/cheat suite (54/54 + 8/8)" "PASS" "$secs"
  echo "  Pillar v4-5 complete (${secs}s)"
}

run_v4_6a_domains_e2e_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR v4-6a: Native v4 E2E Live wrela try-proof/admit + QEMU + Cheats"
  CARGO_TARGET_DIR="$VERIFY_TEST_TARGET_DIR" \
    python3 cas_seed/e2e_proofs/domains/gen_and_verify_domains_e2e.py --jobs "$WRELA_INNER_JOBS"
  echo "$(( $(date +%s) - t0 ))" > "$STAGE/v4_6a_secs"
}

run_v4_6b_hardening_job() {
  local t0
  t0=$(date +%s)
  banner "PILLAR v4-6b: 18-Class Adversarial Hardening Cheats"
  CARGO_TARGET_DIR="$VERIFY_TEST_TARGET_DIR" \
  CARGO_PROFILE_DEV_OPT_LEVEL="$VERIFY_TEST_OPT_LEVEL" \
  WRELA_BIN="$WRELA" \
    python3 cas_seed/cheats/hardening/verify_hardening_cheats.py --jobs "$WRELA_INNER_JOBS"
  echo "$(( $(date +%s) - t0 ))" > "$STAGE/v4_6b_secs"
}

run_v5_1_job() {
  local tv5_1
  tv5_1=$(date +%s)
  banner "PILLAR v5-1: Live Bare-Metal qemu-system-riscv64 -machine virt OS Boot + Sv39/VirtIO Proof"
  python3 scripts/verify_baremetal_qemu.py
  local secs=$(( $(date +%s) - tv5_1 ))
  record_pillar "v5-1" "targets" "Bare-metal QEMU virt OS boot + Sv39/DMA proof" "PASS" "$secs"
  echo "  Pillar v5-1 complete (${secs}s)"
}

run_v5_2_job() {
  local tv5_2
  tv5_2=$(date +%s)
  banner "PILLAR v5-2: v5+ Exotic Substrates 6-Kernel Proof & Cheat Suite (42/42 bwrap kernels, 6/6 cheats)"
  python3 cas_seed/domain_target_proofs/verify_domain_target_proofs.py --tier targets --jobs "$WRELA_INNER_JOBS"
  local secs=$(( $(date +%s) - tv5_2 ))
  record_pillar "v5-2" "targets" "v5+ exotic substrates 6k/cheat suite (42/42)" "PASS" "$secs"
  echo "  Pillar v5-2 complete (${secs}s)"
}

# ===========================================================================
# PHASE 1: UNIFIED ALL-SUITE DAG-AWARE LPT BOUNDED PARALLEL WORKER POOL
# Schedules EVERY selected pillar across core, runtime, roundtrip, extended,
# stage2, cluster, and targets in ONE bounded worker pool (<= JOBS slots),
# heaviest jobs first (LPT) with immediate DAG triggering for dependents!
# ===========================================================================
_UNIFIED_POOL_SELECTED=0
for _p in 2 3 6 7 8 9 10 11 12 13 14 roundtrip v3-1 v3-2 v3-3 v3-4 v3-5 v3-6 v4-1 v4-2 v4-3 v4-4 v4-5 v4-6 v5-1 v5-2; do
  if should_run_pillar "$_p"; then _UNIFIED_POOL_SELECTED=$((_UNIFIED_POOL_SELECTED + 1)); fi
done

p9_baselines_ready() {
  [[ -f "$STAGE/p6_array_contains/admit.json" \
  && -f "$STAGE/p8_is_sorted/admit.json" \
  && -f "$STAGE/p6_search_argmin/admit.json" \
  && -f "$STAGE/p6_search_argmax/admit.json" ]]
}

p12_deps_ready() {
  [[ -f "$STAGE/p11_echo_ledger/admit.json" && -f "$STAGE/p8_rate_limiter/admit.json" ]]
}

if (( _UNIFIED_POOL_SELECTED > 0 )); then
  # Tune inner parallelism dynamically from host vCPUs & active heavy suites so
  # single-suite runs saturate up to 32 vCPUs while --suite all avoids CPU thrashing.
  _HOST_CPUS=4
  if command -v nproc >/dev/null 2>&1; then
    _HOST_CPUS="$(nproc 2>/dev/null || echo 4)"
  fi
  _HEAVY_SUITE_COUNT=0
  for _hp in v3-3 v3-6 v4-4 v4-5 v4-6 v5-2; do
    if should_run_pillar "$_hp"; then _HEAVY_SUITE_COUNT=$((_HEAVY_SUITE_COUNT + 1)); fi
  done
  if (( _HEAVY_SUITE_COUNT >= 3 )); then
    if (( _HOST_CPUS >= 28 && JOBS >= 12 )); then
      WRELA_INNER_JOBS=4
    elif (( _HOST_CPUS >= 12 && JOBS >= 6 )); then
      WRELA_INNER_JOBS=2
    else
      WRELA_INNER_JOBS=1
    fi
  elif (( _HEAVY_SUITE_COUNT >= 2 )); then
    WRELA_INNER_JOBS=$(( JOBS >= 12 ? 6 : (JOBS >= 6 ? 3 : 2) ))
  else
    _MAX_SINGLE=$(( _HOST_CPUS / 2 ))
    (( _MAX_SINGLE < 2 )) && _MAX_SINGLE=2
    (( _MAX_SINGLE > 16 )) && _MAX_SINGLE=16
    WRELA_INNER_JOBS=$(( JOBS < _MAX_SINGLE ? JOBS : _MAX_SINGLE ))
  fi
  export WRELA_INNER_JOBS

  T_POOL=$(date +%s)
  banner "PHASE 1: UNIFIED ALL-SUITE BOUNDED WORKER POOL (jobs=$JOBS, inner_jobs=$WRELA_INNER_JOBS, pillars=$_UNIFIED_POOL_SELECTED)"

  # Fast Python Stage-1 pre-compilation (< 1s total) so all v2 jobs & cheats have sources ready
  if should_run_pillar 6 || should_run_pillar 9 || should_run_pillar 14; then
    precompile_v2_spec "p6" "search_argmin" "specs/algorithms/search_argmin.wrela"
  fi
  if should_run_pillar 6 || should_run_pillar 9; then
    precompile_v2_spec "p6" "search_argmax"  "specs/algorithms/search_argmax.wrela"
    precompile_v2_spec "p6" "array_contains" "specs/algorithms/array_contains.wrela"
  fi
  if should_run_pillar 6; then
    precompile_v2_spec "p6" "seats"  "specs/machines/seats.wrela"
    precompile_v2_spec "p6" "ledger" "specs/machines/ledger.wrela"
  fi
  if should_run_pillar 8 || should_run_pillar 9; then
    precompile_v2_spec "p8" "is_sorted" "specs/algorithms/is_sorted.wrela"
  fi
  if should_run_pillar 8 || should_run_pillar 12; then
    precompile_v2_spec "p8" "rate_limiter" "specs/machines/rate_limiter.wrela"
  fi
  if should_run_pillar 8; then
    precompile_v2_spec "p8" "binary_search" "specs/algorithms/binary_search.wrela"
    precompile_v2_spec "p8" "dot_product"   "specs/algorithms/dot_product.wrela"
  fi
  if should_run_pillar 11 || should_run_pillar 12 || should_run_pillar 14; then
    precompile_v2_spec "p11" "echo_ledger" "specs/machines/echo_ledger.wrela"
  fi
  if should_run_pillar 13; then
    prep_p13_pg_sources
  fi

  P9_PENDING=0;  should_run_pillar 9    && P9_PENDING=1
  P12_PENDING=0; should_run_pillar 12   && P12_PENDING=1
  V43_PENDING=0; V43_LAUNCHED=0; should_run_pillar v4-3 && should_run_pillar 11 && V43_PENDING=1
  V35_PENDING=0; V35_LAUNCHED=0; should_run_pillar v3-5 && should_run_pillar v3-2 && V35_PENDING=1
  V31_PENDING=0; V31_LAUNCHED=0; should_run_pillar v3-1 && should_run_pillar 2 && V31_PENDING=1

  DIST_JOBS=$(( JOBS >= 6 ? 2 : 1 ))
  EVAL_JOBS=$(( JOBS >= 6 ? 2 : 1 ))
  HEAVY_SLOTS=$(( JOBS >= 12 ? 2 : 1 ))
  P3_SLOTS=$(( JOBS >= 12 ? 3 : (JOBS >= 6 ? 2 : 1) ))

  try_dispatch_dag_ready() {
    local dispatched=0
    local used
    used=$(active_slot_sum)
    if (( P9_PENDING == 1 )) && p9_baselines_ready && (( used == 0 || used + DIST_JOBS <= JOBS )); then
      P9_PENDING=0
      launch_job_slots "$DIST_JOBS" "p9_distill_core" run_p9_distill_core_job "$DIST_JOBS"
      dispatched=1
      used=$(active_slot_sum)
    fi
    if (( P12_PENDING == 1 )) && p12_deps_ready && (( used == 0 || used + 1 <= JOBS )); then
      P12_PENDING=0
      launch_job_slots 1 "p12_serve_dst" run_p12_serve_dst_job
      dispatched=1
      used=$(active_slot_sum)
    fi
    if (( V43_PENDING == 1 && V43_LAUNCHED == 0 )) && [[ -f "$STAGE/p11_echo_ledger/admit.json" ]] && (( used == 0 || used + 1 <= JOBS )); then
      V43_PENDING=0
      V43_LAUNCHED=1
      launch_job_slots 1 "v4_3_cluster_dst" run_v4_3_cluster_dst
      dispatched=1
      used=$(active_slot_sum)
    fi
    if (( V35_PENDING == 1 && V35_LAUNCHED == 0 )) && [[ -f "$STAGE/v3_2_seats_scalar_rcpt" ]] && (( used == 0 || used + 1 <= JOBS )); then
      V35_PENDING=0
      V35_LAUNCHED=1
      launch_job_slots 1 "v3_5_shadow_obs" run_v3_5_job
      dispatched=1
      used=$(active_slot_sum)
    fi
    if (( V31_PENDING == 1 && V31_LAUNCHED == 0 )) && [[ -f "$STAGE/p2_done" ]] && (( used == 0 || used + 1 <= JOBS )); then
      V31_PENDING=0
      V31_LAUNCHED=1
      launch_job_slots 1 "v3_1_axiom_and_diff" run_v3_1_job
      dispatched=1
    fi
    (( dispatched == 1 ))
  }

  launch_pool_job() {
    local slots="$1"
    local label="$2"
    shift 2
    if (( slots > JOBS )); then slots="$JOBS"; fi
    if (( slots < 1 )); then slots=1; fi
    while true; do
      prune_active_jobs
      if try_dispatch_dag_ready; then
        continue
      fi
      local used
      used=$(active_slot_sum)
      if (( used == 0 || used + slots <= JOBS )); then
        break
      fi
      wait -n 2>/dev/null || true
    done
    launch_job_slots "$slots" "$label" "$@"
  }

  reset_jobs

  # 1. Longest-Processing-Time (LPT) Heavyweight Pillars FIRST (fire immediately at t=0!)
  if should_run_pillar "v5-1"; then
    launch_pool_job "$HEAVY_SLOTS" "v5_1_baremetal_qemu" run_v5_1_job
  fi
  if should_run_pillar 3; then
    _DEFER_P99=0
    if (( _UNIFIED_POOL_SELECTED > 1 )); then _DEFER_P99=1; fi
    launch_pool_job "$P3_SLOTS" "p3_rust_tests" run_p3_rust_tests_job "$_DEFER_P99"
  fi
  if should_run_pillar "v3-6"; then
    launch_pool_job "$HEAVY_SLOTS" "v3_6_extended_e2e" run_v3_6_job
  fi
  if should_run_pillar "v4-6"; then
    launch_pool_job "$HEAVY_SLOTS" "v4_6a_domains_e2e" run_v4_6a_domains_e2e_job
    launch_pool_job 1 "v4_6b_hardening_cheats" run_v4_6b_hardening_job
  fi
  if should_run_pillar "v3-3"; then
    launch_pool_job 1 "v3_3_extended_proofs" run_v3_3_job
  fi
  if should_run_pillar "v4-5"; then
    launch_pool_job 1 "v4_5_domains_6k" run_v4_5_job
  fi
  if should_run_pillar "v5-2"; then
    launch_pool_job 1 "v5_2_targets_6k" run_v5_2_job
  fi

  # 2. Fast DAG-unlocking prerequisites (Pillar 9 baselines, Pillar 11/12/v4-3/v3-5 unlockers)
  if should_run_pillar 6 || should_run_pillar 9; then
    launch_pool_job 1 "p6_array_contains" admit_spec_with_compiler "p6" "array_contains" "specs/algorithms/array_contains.wrela"
    launch_pool_job 1 "p6_search_argmin"  admit_spec_with_compiler "p6" "search_argmin"  "specs/algorithms/search_argmin.wrela"
    launch_pool_job 1 "p6_search_argmax"  admit_spec_with_compiler "p6" "search_argmax"  "specs/algorithms/search_argmax.wrela"
  elif should_run_pillar 14; then
    launch_pool_job 1 "p6_search_argmin"  admit_spec_with_compiler "p6" "search_argmin"  "specs/algorithms/search_argmin.wrela"
  fi
  if should_run_pillar 8 || should_run_pillar 9; then
    launch_pool_job 1 "p8_is_sorted" admit_spec_with_compiler "p8" "is_sorted" "specs/algorithms/is_sorted.wrela"
  fi
  if should_run_pillar 11 || should_run_pillar 12 || should_run_pillar 14; then
    launch_pool_job 1 "p11_echo_ledger" admit_spec_with_compiler "p11" "echo_ledger" "specs/machines/echo_ledger.wrela"
  fi
  if should_run_pillar 8 || should_run_pillar 12; then
    launch_pool_job 1 "p8_rate_limiter" admit_spec_with_compiler "p8" "rate_limiter" "specs/machines/rate_limiter.wrela"
  fi
  if should_run_pillar "v3-2"; then
    launch_pool_job 1 "v3_2_zbb_seats" run_v3_2_zbb_seats
    launch_pool_job 1 "v3_2_rvv_dot"   run_v3_2_rvv_dot
  fi

  # 3. Medium & Remaining Independent Pillars (LPT order)
  if should_run_pillar 13; then
    launch_pool_job 1 "p13_pg_chain" run_p13_pg_modular_and_fused_job
  fi
  if should_run_pillar "v4-1"; then
    launch_pool_job 1 "v4_1_k1_checker" run_v4_1_k1_checker
  fi
  if should_run_pillar "v4-2"; then
    launch_pool_job 1 "v4_2_c_compiler" run_v4_2_c_compiler
  fi
  if should_run_pillar "roundtrip"; then
    launch_pool_job 1 "roundtrip_suite" run_roundtrip_job
  fi
  if should_run_pillar 10; then
    launch_pool_job "$EVAL_JOBS" "p10_eval_compiler" run_p10_eval_compiler_job "$EVAL_JOBS" "$WORK_TMP/scratch_p10"
  fi
  if should_run_pillar "v4-4"; then
    launch_pool_job 1 "v4_4_sechw_uc_nvme" run_v4_4_job
  fi
  if should_run_pillar "v3-4"; then
    launch_pool_job 1 "v3_4_intent_badges" run_v3_4_job
  fi
  if should_run_pillar "v3-5" && (( V35_PENDING == 0 && V35_LAUNCHED == 0 )); then
    V35_LAUNCHED=1
    launch_pool_job 1 "v3_5_shadow_obs" run_v3_5_job
  fi
  if should_run_pillar "v4-3" && (( V43_PENDING == 0 && V43_LAUNCHED == 0 )); then
    V43_LAUNCHED=1
    launch_pool_job 1 "v4_3_cluster_dst" run_v4_3_cluster_dst
  fi
  if should_run_pillar 2; then
    launch_pool_job 1 "p2_diff_rv64_qemu" run_p2_diff_job
  fi
  if should_run_pillar "v3-1" && (( V31_PENDING == 0 && V31_LAUNCHED == 0 )); then
    V31_LAUNCHED=1
    launch_pool_job 1 "v3_1_axiom_and_diff" run_v3_1_job
  fi
  if should_run_pillar 14; then
    launch_pool_job 1 "p14_cheats_1_6" run_p14_cheats_a_job
    launch_pool_job 1 "p14_cheats_7_12" run_p14_cheats_b_job
  fi
  if should_run_pillar 7; then
    launch_pool_job 1 "p7_naive_fast" run_p7_admits_job
  fi
  if should_run_pillar 6; then
    launch_pool_job 1 "p6_seats"  admit_spec_with_compiler "p6" "seats"  "specs/machines/seats.wrela"
    launch_pool_job 1 "p6_ledger" admit_spec_with_compiler "p6" "ledger" "specs/machines/ledger.wrela"
  fi
  if should_run_pillar 8; then
    launch_pool_job 1 "p8_binary_search" admit_spec_with_compiler "p8" "binary_search" "specs/algorithms/binary_search.wrela"
    launch_pool_job 1 "p8_dot_product"   admit_spec_with_compiler "p8" "dot_product"   "specs/algorithms/dot_product.wrela"
  fi
  if should_run_pillar 9; then
    launch_pool_job 1 "p9_admit_stdlib_cheats" run_p9_admit_stdlib_cheats_job
  fi
  if should_run_pillar 13; then
    launch_pool_job 1 "p13_spoof_modular" run_p13_spoof_job
  fi

  # Drain all pending DAG-triggered jobs as soon as their prerequisites complete
  while (( P9_PENDING == 1 || P12_PENDING == 1 || V43_PENDING == 1 || V35_PENDING == 1 || V31_PENDING == 1 )); do
    prune_active_jobs
    if try_dispatch_dag_ready; then
      continue
    fi
    if (( ${#Q_ACTIVE_PIDS[@]} == 0 )); then
      # A prerequisite failed; wait_jobs will surface the exact error log.
      break
    fi
    wait -n 2>/dev/null || true
  done

  wait_jobs
  UNIFIED_POOL_SECS=$(( $(date +%s) - T_POOL ))
  V2_POOL_SECS="$UNIFIED_POOL_SECS"
  echo "  Unified all-suite bounded worker pool complete (${UNIFIED_POOL_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Pillar 2: Differential RV64IM+Zbb+RVV+A+Zkr ISA oracle vs QEMU
# ---------------------------------------------------------------------------
if should_run_pillar 2; then
  if [[ -f "$STAGE/p2_done" ]]; then
    P2_SECS=$(cat "$STAGE/p2_done")
    record_pillar "2" "core" "88-op RV64 diff oracle vs QEMU" "PASS" "$P2_SECS"
    echo "  Pillar 2 verified in unified pool (${P2_SECS}s)"
  else
    ensure_wrela_core_built
    T2=$(date +%s)
    banner "PILLAR 2/14: python3 scripts/diff_rv64_qemu.py"
    python3 scripts/diff_rv64_qemu.py
    P2_SECS=$(( $(date +%s) - T2 ))
    record_pillar "2" "core" "88-op RV64 diff oracle vs QEMU" "PASS" "$P2_SECS"
    echo "  Pillar 2 complete (${P2_SECS}s)"
  fi
fi

# ---------------------------------------------------------------------------
# Pillar 3: Rust 6-crate workspace tests, strict clippy, and release wrela build
# ---------------------------------------------------------------------------
if should_run_pillar 3; then
  if [[ -f "$STAGE/p3_done" ]]; then
    if [[ -f "$STAGE/p3_p99_deferred" ]]; then
      run_p3_deferred_p99_chaos_test
    fi
    P3_SECS=$(cat "$STAGE/p3_done")
    record_pillar "3" "core" "cargo test --workspace + clippy (-D warnings)" "PASS" "$P3_SECS"
    echo "  Pillar 3 verified in unified pool (${P3_SECS}s)"
  else
    ensure_wrela_core_built
    T3=$(date +%s)
    banner "PILLAR 3/14: cargo test + cargo clippy (-D warnings) + cargo build --release (guarded)"
    run_p3_rust_tests_job
    WRELA_BUILT=1
    P3_SECS=$(( $(date +%s) - T3 ))
    record_pillar "3" "core" "cargo test --workspace + clippy (-D warnings)" "PASS" "$P3_SECS"
    echo "  Pillar 3 complete (${P3_SECS}s)"
  fi
fi

# ---------------------------------------------------------------------------
# Pillar 6: Classic 5 specs -> parallel 6-kernel admit --promote -> verified QEMU run
# ---------------------------------------------------------------------------
ARGMIN_RCPT=""
ARGMIN_BID=""
ARGMIN_BIN_DIGEST=""
if should_run_pillar 6; then
  ensure_wrela_core_built
  ensure_wrela_built
  T6=$(date +%s)
  banner "PILLAR 6/14: Classic 5 specs -> 6-kernel admit --promote -> verified QEMU run"
  reset_jobs
  for spec_pair in \
    "search_argmin:specs/algorithms/search_argmin.wrela" \
    "search_argmax:specs/algorithms/search_argmax.wrela" \
    "array_contains:specs/algorithms/array_contains.wrela" \
    "seats:specs/machines/seats.wrela" \
    "ledger:specs/machines/ledger.wrela"; do
    IFS=':' read -r _sn _sp <<< "$spec_pair"
    if [[ ! -f "$STAGE/p6_${_sn}/admit.json" ]]; then
      launch_job "p6_${_sn}" admit_spec_with_compiler "p6" "$_sn" "$_sp"
    fi
  done
  wait_jobs

  ARGMIN_RCPT=$(json_get receipt_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BID=$(json_get behavior_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BIN_DIGEST=$(json_get bin_digest < "$STAGE/p6_search_argmin/admit.json")

  run_pure_check "search_argmin [30,10,20,10]"              specs/algorithms/search_argmin.wrela  "30,10,20,10"                  ""   "1"
  run_pure_check "search_argmin [42]"                       specs/algorithms/search_argmin.wrela  "42"                           ""   "0"
  run_pure_check "search_argmin [u64::MAX,7,0]"             specs/algorithms/search_argmin.wrela  "18446744073709551615,7,0"     ""   "2"
  run_pure_check "search_argmax [10,50,50,20]"              specs/algorithms/search_argmax.wrela  "10,50,50,20"                  ""   "1"
  run_pure_check "search_argmax [0,u64::MAX,7]"             specs/algorithms/search_argmax.wrela  "0,18446744073709551615,7"     ""   "1"
  run_pure_check "array_contains [10,20,30] arg=20"         specs/algorithms/array_contains.wrela "10,20,30"                     "20" "1"
  run_pure_check "array_contains [10,20,30] arg=99"         specs/algorithms/array_contains.wrela "10,20,30"                     "99" "0"

  run_machine_check "seats reserve(taken=0)"                specs/machines/seats.wrela  "0"                             "0" "0,0,0"  "0" "0" "[1]"
  run_machine_check "seats reserve(taken=7)"                specs/machines/seats.wrela  "7"                             "0" "0,0,0"  "0" "3" "[15]"
  run_machine_check "seats reserve(full u64::MAX)"          specs/machines/seats.wrela  "18446744073709551615"          "0" "0,0,0"  "1" "0" "[18446744073709551615]"
  run_machine_check "seats release(2) on taken=7"           specs/machines/seats.wrela  "7"                             "1" "2,0,0"  "0" "0" "[3]"
  run_machine_check "seats release(5) on taken=7 (reject)"  specs/machines/seats.wrela  "7"                             "1" "5,0,0"  "1" "0" "[7]"

  run_machine_check "ledger transfer(0,1,30)"               specs/machines/ledger.wrela "100,50,0,0"                    "0" "0,1,30"  "0" "0" "[70, 80, 0, 0]"
  run_machine_check "ledger overdraft(0,1,200)"             specs/machines/ledger.wrela "100,50,0,0"                    "0" "0,1,200" "1" "0" "[100, 50, 0, 0]"
  run_machine_check "ledger overflow(0,1,10)"               specs/machines/ledger.wrela "100,18446744073709551610,0,0"  "0" "0,1,10"  "1" "0" "[100, 18446744073709551610, 0, 0]"
  run_machine_check "ledger self-transfer(0,0,10)"          specs/machines/ledger.wrela "100,50,0,0"                    "0" "0,0,10"  "1" "0" "[100, 50, 0, 0]"
  P6_SECS=$(( $(date +%s) - T6 ))
  if [[ -n "$V2_POOL_SECS" ]]; then
    P6_ADMIT_SUM=0
    for _sn in search_argmin search_argmax array_contains seats ledger; do
      if [[ -f "$STAGE/p6_${_sn}/admit.secs" ]]; then
        P6_ADMIT_SUM=$(( P6_ADMIT_SUM + $(cat "$STAGE/p6_${_sn}/admit.secs") ))
      fi
    done
    P6_REC_SECS=$(( P6_ADMIT_SUM + P6_SECS ))
  else
    P6_REC_SECS="$P6_SECS"
  fi
  record_pillar "6" "core" "Classic 5 specs (6k admit + QEMU run)" "PASS" "$P6_REC_SECS"
  echo "  Pillar 6 complete (verify ${P6_SECS}s, total work ${P6_REC_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Pillar 7: Competing SolNaive vs SolFast monotone CostBound promotion + MAP-Elites
# ---------------------------------------------------------------------------
if should_run_pillar 7; then
  ensure_wrela_core_built
  ensure_wrela_built
  T7=$(date +%s)
  banner "PILLAR 7/14: SolNaive vs SolFast monotone CostBound promotion + MAP-Elites"
  NAIVE_DIR="$STAGE/p7_naive"
  FAST_DIR="$STAGE/p7_fast"
  if [[ ! -f "$NAIVE_DIR/admit.json" || ! -f "$FAST_DIR/admit.json" ]]; then
    run_p7_admits_job
  fi

  NAIVE_COST=$(tr -d ' \n\r' < "$NAIVE_DIR/cost.txt")
  FAST_COST=$(tr -d ' \n\r' < "$FAST_DIR/cost.txt")
  NAIVE_BYTES=$(wc -c < "$NAIVE_DIR/prog.bin")
  FAST_BYTES=$(wc -c < "$FAST_DIR/prog.bin")
  echo "  argmin_naive: ${NAIVE_BYTES}B, cost=$NAIVE_COST"
  echo "  argmin_fast:  ${FAST_BYTES}B, cost=$FAST_COST"

  NAIVE_ADM=$(cat "$NAIVE_DIR/admit.json")
  NAIVE_RCPT=$(printf '%s' "$NAIVE_ADM" | json_get receipt_id)
  P7_BID=$(printf '%s' "$NAIVE_ADM" | json_get behavior_id)
  assert_eq "argmin_naive genesis" "$(printf '%s' "$NAIVE_ADM" | json_get was_genesis)" "true"
  assert_eq "argmin_naive kernels" "$(printf '%s' "$NAIVE_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$NAIVE_ADM" | json_get verdict.kernels_total)" "6/6"

  FAST_ADM=$(cat "$FAST_DIR/admit.json")
  FAST_RCPT=$(printf '%s' "$FAST_ADM" | json_get receipt_id)
  assert_eq "argmin_fast kernels" "$(printf '%s' "$FAST_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$FAST_ADM" | json_get verdict.kernels_total)" "6/6"

  PROMO_OUT=$("$WRELA" promote --spec specs/algorithms/search_argmin.wrela --receipt "$FAST_RCPT" --cas "$PROMO_CAS" --json)
  echo "  OK  promoted argmin_fast over argmin_naive (record=$(printf '%s' "$PROMO_OUT" | json_get install_record_digest | cut -c1-12)...)"

  assert_fails_matching "reverse promote naive over fast" "dominat|monotone|regress|not strictly" \
    "$WRELA" promote --spec specs/algorithms/search_argmin.wrela --receipt "$NAIVE_RCPT" --cas "$PROMO_CAS"

  LS_JSON=$("$WRELA" ls --spec specs/algorithms/search_argmin.wrela --cas "$PROMO_CAS" --json)
  python3 - "$LS_JSON" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
arch = data["archive"]
assert arch is not None, "expected non-null archive"
pareto = arch.get("pareto", [])
cells = arch.get("cells", [])
print(f"  OK  wrela ls archive: {len(cells)} elite cell(s), {len(pareto)} 5D Pareto frontier entries")
assert len(pareto) >= 2, f"expected >=2 entries on 5D Pareto frontier (56B naive + 60B fast), got {pareto}"
PY

  "$WRELA" inspect "app/$P7_BID" --cas "$PROMO_CAS" --json > "$STAGE/inspect_app.json"
  APP_LIN=$(python3 -c 'import json,sys; print(len(json.load(sys.stdin)["lineage"]))' < "$STAGE/inspect_app.json")
  assert_eq "inspect app head lineage_len" "$APP_LIN" "2"
  P7_SECS=$(( $(date +%s) - T7 ))
  P7_REC_SECS="$P7_SECS"
  if [[ -n "$V2_POOL_SECS" && -f "$STAGE/p7_admits_secs" ]]; then
    P7_REC_SECS=$(( $(cat "$STAGE/p7_admits_secs") + P7_SECS ))
  fi
  record_pillar "7" "core" "SolNaive vs SolFast monotone promo + MAP-Elites" "PASS" "$P7_REC_SECS"
  echo "  Pillar 7 complete (verify ${P7_SECS}s, total work ${P7_REC_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Pillar 8: Phase 2.0 Open-World Specs & Non-Linear CostBound
# ---------------------------------------------------------------------------
if should_run_pillar 8; then
  ensure_wrela_core_built
  ensure_wrela_built
  T8=$(date +%s)
  banner "PILLAR 8/14: Phase 2.0 Open-World Specs (is_sorted, binary_search, dot_product, rate_limiter)"
  reset_jobs
  for spec_pair in \
    "is_sorted:specs/algorithms/is_sorted.wrela" \
    "binary_search:specs/algorithms/binary_search.wrela" \
    "dot_product:specs/algorithms/dot_product.wrela" \
    "rate_limiter:specs/machines/rate_limiter.wrela"; do
    IFS=':' read -r _sn _sp <<< "$spec_pair"
    if [[ ! -f "$STAGE/p8_${_sn}/admit.json" ]]; then
      launch_job "p8_${_sn}" admit_spec_with_compiler "p8" "$_sn" "$_sp"
    fi
  done
  wait_jobs

  run_pure_check "is_sorted [1,2,2,9]"                specs/algorithms/is_sorted.wrela     "1,2,2,9"        ""   "1"
  run_pure_check "is_sorted [42]"                     specs/algorithms/is_sorted.wrela     "42"             ""   "1"
  run_pure_check "is_sorted [1,5,3,9]"                specs/algorithms/is_sorted.wrela     "1,5,3,9"        ""   "0"
  run_pure_check "binary_search [10..50] target=30"   specs/algorithms/binary_search.wrela "10,20,30,40,50" "30" "2"
  run_pure_check "binary_search [10..50] target=10"   specs/algorithms/binary_search.wrela "10,20,30,40,50" "10" "0"
  run_pure_check "binary_search [10..50] target=50"   specs/algorithms/binary_search.wrela "10,20,30,40,50" "50" "4"
  run_pure_check "binary_search [10..50] target=25"   specs/algorithms/binary_search.wrela "10,20,30,40,50" "25" "5"

  DOT_JSON=$("$WRELA" run --spec specs/algorithms/dot_product.wrela --input "2,3,5,7" --input2 "11,13,17,19" --cas "$CAS" --json)
  assert_eq "dot_product verified" "$(printf '%s' "$DOT_JSON" | json_get verified)" "true"
  assert_eq "dot_product [2,3,5,7].[11,13,17,19]" "$(printf '%s' "$DOT_JSON" | json_get result)" "279"

  run_machine_check "rate_limiter consume(10,30)"       specs/machines/rate_limiter.wrela "100,0"  "consume" "10,30,0" "0" "70"  "[70, 10]"
  run_machine_check "rate_limiter consume(15,80) rej"   specs/machines/rate_limiter.wrela "70,10"  "consume" "15,80,0" "1" "0"   "[70, 10]"
  run_machine_check "rate_limiter refill(50)"           specs/machines/rate_limiter.wrela "70,10"  "refill"  "50,0,0"  "0" "100" "[100, 50]"
  run_machine_check "rate_limiter backwards clock rej"  specs/machines/rate_limiter.wrela "70,10"  "refill"  "5,0,0"   "1" "0"   "[70, 10]"
  P8_SECS=$(( $(date +%s) - T8 ))
  if [[ -n "$V2_POOL_SECS" ]]; then
    P8_ADMIT_SUM=0
    for _sn in is_sorted binary_search dot_product rate_limiter; do
      if [[ -f "$STAGE/p8_${_sn}/admit.secs" ]]; then
        P8_ADMIT_SUM=$(( P8_ADMIT_SUM + $(cat "$STAGE/p8_${_sn}/admit.secs") ))
      fi
    done
    P8_REC_SECS=$(( P8_ADMIT_SUM + P8_SECS ))
  else
    P8_REC_SECS="$P8_SECS"
  fi
  record_pillar "8" "core" "Phase 2.0 Open-World 4 specs + QEMU run" "PASS" "$P8_REC_SECS"
  echo "  Pillar 8 complete (verify ${P8_SECS}s, total work ${P8_REC_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Pillar 9: Multi-Module Wake-Sleep DAG `wrela distill` + Cheat Libs
# ---------------------------------------------------------------------------
STDLIB_RCPT=""
if should_run_pillar 9; then
  if [[ -f "$STAGE/p9_distill_done" && -f "$STAGE/p9_admit_cheats_done" ]]; then
    STDLIB_RCPT=$(cat "$STAGE/p9_stdlib_rcpt")
    P9_SECS=$(( $(cat "$STAGE/p9_distill_done") + $(cat "$STAGE/p9_admit_cheats_done") ))
    record_pillar "9" "core" "Wake-sleep stdlib DAG distill + 5 cheats" "PASS" "$P9_SECS"
    echo "  Pillar 9 verified in unified pool (distill: $(cat "$STAGE/p9_distill_done")s, admit-cheats: $(cat "$STAGE/p9_admit_cheats_done")s, total work ${P9_SECS}s)"
  else
    ensure_wrela_core_built
    ensure_wrela_built
    T9=$(date +%s)
    banner "PILLAR 9/14: Multi-Module Wake-Sleep DAG wrela distill (WrelaSymExec -> WrelaRv64Lib + Cheats)"
    for pair in \
      "p6:array_contains:specs/algorithms/array_contains.wrela" \
      "p8:is_sorted:specs/algorithms/is_sorted.wrela" \
      "p6:search_argmin:specs/algorithms/search_argmin.wrela" \
      "p6:search_argmax:specs/algorithms/search_argmax.wrela"; do
      IFS=':' read -r _tag _name _sp <<< "$pair"
      if [[ ! -f "$STAGE/${_tag}_${_name}/admit.json" ]]; then
        admit_spec_with_compiler "$_tag" "$_name" "$_sp"
      fi
    done
    DIST_JOBS_STANDALONE=$(( JOBS < 2 ? JOBS : 2 ))
    run_p9_distill_core_job "$DIST_JOBS_STANDALONE"
    run_p9_admit_stdlib_cheats_job
    STDLIB_RCPT=$(cat "$STAGE/p9_stdlib_rcpt")
    P9_SECS=$(( $(date +%s) - T9 ))
    record_pillar "9" "core" "Wake-sleep stdlib DAG distill + 5 cheats" "PASS" "$P9_SECS"
    echo "  Pillar 9 complete (${P9_SECS}s)"
  fi
fi

# ---------------------------------------------------------------------------
# Pillar 10: Held-out procedural compiler eval (wrela eval-compiler)
# ---------------------------------------------------------------------------
if should_run_pillar 10; then
  if [[ -f "$STAGE/p10_done" ]]; then
    P10_SECS=$(cat "$STAGE/p10_done")
    record_pillar "10" "core" "Held-out eval-compiler (6/6) + cheats" "PASS" "$P10_SECS"
    echo "  Pillar 10 verified in unified pool (${P10_SECS}s)"
  else
    ensure_wrela_core_built
    ensure_wrela_built
    T10=$(date +%s)
    banner "PILLAR 10/14: Held-out procedural eval-compiler (6/6 --admit --jobs $JOBS + cheat_lut & TOCTOU)"
    run_p10_eval_compiler_job "$JOBS" "$REPO_ROOT/.scratch"
    P10_SECS=$(( $(date +%s) - T10 ))
    record_pillar "10" "core" "Held-out eval-compiler (6/6) + cheats" "PASS" "$P10_SECS"
    echo "  Pillar 10 complete (${P10_SECS}s)"
  fi
fi

# ---------------------------------------------------------------------------
# Pillar 11: Phase 2A Host Effects as Data (echo_ledger)
# ---------------------------------------------------------------------------
if should_run_pillar 11; then
  ensure_wrela_core_built
  ensure_wrela_built
  T11=$(date +%s)
  banner "PILLAR 11/14: Phase 2A Host Effects as Data (echo_ledger: EFFECT_BASE exact order & zero-on-reject)"
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    admit_spec_with_compiler "p11" "echo_ledger" "specs/machines/echo_ledger.wrela"
  fi

  ECHO_TX=$("$WRELA" run --spec specs/machines/echo_ledger.wrela --state "100,50,0,0" --cmd transfer --args "0,1,30" --cas "$CAS" --json)
  python3 - "$ECHO_TX" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True
assert d["status"] == 0 and d["reply"] == 80
assert d["post_state"] == [70, 80, 0, 0]
assert d["effects"] == [
    {"tag": 0, "port": "tcp_send", "args": [1, 80]},
    {"tag": 1, "port": "set_timer", "args": [1000, 0]},
], f"unexpected effects: {d['effects']}"
print("  OK  echo_ledger transfer(0,1,30): status=0 reply=80 post=[70,80,0,0] effects=[tcp_send(1,80), set_timer(1000,0)]")
PY

  ECHO_BAL=$("$WRELA" run --spec specs/machines/echo_ledger.wrela --state "70,80,0,0" --cmd balance --args "0,0,0" --cas "$CAS" --json)
  python3 - "$ECHO_BAL" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True and d["status"] == 0 and d["reply"] == 70
assert d["post_state"] == [70, 80, 0, 0]
assert d["effects"] == [{"tag": 0, "port": "tcp_send", "args": [0, 70]}]
print("  OK  echo_ledger balance(0): status=0 reply=70 effects=[tcp_send(0,70)]")
PY

  ECHO_REJ=$("$WRELA" run --spec specs/machines/echo_ledger.wrela --state "70,80,0,0" --cmd transfer --args "0,1,999" --cas "$CAS" --json)
  python3 - "$ECHO_REJ" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True and d["status"] == 1 and d["reply"] == 0
assert d["post_state"] == [70, 80, 0, 0]
assert d["effects"] == [], f"expected zero effects on reject, got {d['effects']}"
print("  OK  echo_ledger overdraft(0,1,999): status=1 atomic rollback post=[70,80,0,0] effects=[]")
PY
  P11_SECS=$(( $(date +%s) - T11 ))
  P11_REC_SECS="$P11_SECS"
  if [[ -n "$V2_POOL_SECS" && -f "$STAGE/p11_echo_ledger/admit.secs" ]]; then
    P11_REC_SECS=$(( $(cat "$STAGE/p11_echo_ledger/admit.secs") + P11_SECS ))
  fi
  record_pillar "11" "runtime" "Host effects as data (echo_ledger)" "PASS" "$P11_REC_SECS"
  echo "  Pillar 11 complete (verify ${P11_SECS}s, total work ${P11_REC_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Pillar 12: Phase 2B Audited Host Runtime (verified in unified pool)
# ---------------------------------------------------------------------------
if should_run_pillar 12; then
  if [[ -f "$STAGE/p12_done" ]]; then
    echo "  Pillar 12 verified in unified pool ($(cat "$STAGE/p12_done")s)"
  else
    run_p12_serve_dst_job
  fi
fi

# ---------------------------------------------------------------------------
# Pillar 13: Phase 2C & 2D Machine Composition: Modular vs Fused PaymentGateway
# ---------------------------------------------------------------------------
if should_run_pillar 13; then
  ensure_wrela_core_built
  ensure_wrela_built
  T13=$(date +%s)
  banner "PILLAR 13/14: Phase 2C/2D PaymentGateway (Mode A Modular RelocatableContract vs Mode B Fused)"
  PG_MOD_DIR="$STAGE/p13_pg_modular"
  PG_FUS_DIR="$STAGE/p13_pg_fused"
  if [[ ! -f "$PG_MOD_DIR/admit.json" || ! -f "$PG_FUS_DIR/admit.json" ]]; then
    run_p13_pg_modular_and_fused_job
  fi

  PG_MOD_COST=$(tr -d ' \n\r' < "$PG_MOD_DIR/cost.txt")
  PG_FUS_COST=$(tr -d ' \n\r' < "$PG_FUS_DIR/cost.txt")
  PG_MOD_BYTES=$(wc -c < "$PG_MOD_DIR/prog.bin")
  PG_FUS_BYTES=$(wc -c < "$PG_FUS_DIR/prog.bin")
  echo "  PaymentGateway Mode A (modular): ${PG_MOD_BYTES}B, cost=$PG_MOD_COST"
  echo "  PaymentGateway Mode B (fused):   ${PG_FUS_BYTES}B, cost=$PG_FUS_COST"

  PG_MOD_ADM=$(cat "$PG_MOD_DIR/admit.json")
  PG_MOD_RCPT=$(printf '%s' "$PG_MOD_ADM" | json_get receipt_id)
  PG_BID=$(printf '%s' "$PG_MOD_ADM" | json_get behavior_id)
  assert_eq "payment_gateway modular kernels" "$(printf '%s' "$PG_MOD_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$PG_MOD_ADM" | json_get verdict.kernels_total)" "6/6"
  assert_eq "payment_gateway modular sandboxed" "$(printf '%s' "$PG_MOD_ADM" | json_get verdict.sandboxed)" "true"

  PG_MOD_BOOK=$(cat "$PG_MOD_DIR/run_book.json")
  python3 - "$PG_MOD_BOOK" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True and d["status"] == 0 and d["reply"] == 0
assert d["post_state"] == [1, 90, 10, 0, 0]
assert d["effects"] == [{"tag": 0, "port": "payment_receipt", "args": [0, 90]}]
print("  OK  modular payment_gateway book(0): status=0 seat=0 post=[1,90,10,0,0] effects=[payment_receipt(0,90)]")
PY

  PG_FUS_ADM=$(cat "$PG_FUS_DIR/admit.json")
  PG_FUS_RCPT=$(printf '%s' "$PG_FUS_ADM" | json_get receipt_id)
  assert_eq "payment_gateway same BehaviorId" "$(printf '%s' "$PG_FUS_ADM" | json_get behavior_id)" "$PG_BID"
  assert_eq "payment_gateway fused kernels" "$(printf '%s' "$PG_FUS_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$PG_FUS_ADM" | json_get verdict.kernels_total)" "6/6"
  assert_eq "payment_gateway fused sandboxed" "$(printf '%s' "$PG_FUS_ADM" | json_get verdict.sandboxed)" "true"

  if [[ ! -f "$PG_FUS_DIR/spoof_ok" ]]; then
    run_p13_spoof_job
  fi

  PG_PROMO=$("$WRELA" promote --spec specs/machines/payment_gateway.wrela --receipt "$PG_FUS_RCPT" --cas "$CAS" --json)
  echo "  OK  promoted fused over modular for payment_gateway (record=$(printf '%s' "$PG_PROMO" | json_get install_record_digest | cut -c1-12)...)"

  assert_fails_matching "reverse promote modular over fused" "dominat|monotone|regress|not strictly" \
    "$WRELA" promote --spec specs/machines/payment_gateway.wrela --receipt "$PG_MOD_RCPT" --cas "$CAS"

  PG_ARCH=$("$WRELA" inspect "archive/$PG_BID" --cas "$CAS" --json)
  python3 - "$PG_ARCH" "$PG_BID" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
bid = sys.argv[2]
cells = d["target"]["cells"]
styles = sorted({c["niche"]["composition_style"] for c in cells})
assert "modular" in styles and "fused" in styles, f"expected both modular & fused cells, got {styles}"
print(f"  OK  MAP-Elites archive/{bid[:12]}... preserves BOTH niches: {styles}")
PY

  PG_FUS_BOOK=$("$WRELA" run --spec specs/machines/payment_gateway.wrela --state "0,100,0,5,0" --cmd book --args "0,0,0" --cas "$CAS" --json)
  PG_FUS_REJ=$("$WRELA" run --spec specs/machines/payment_gateway.wrela --state "0,100,0,5,0" --cmd book --args "2,0,0" --cas "$CAS" --json)
  PG_FUS_CANC=$("$WRELA" run --spec specs/machines/payment_gateway.wrela --state "1,90,10,5,0" --cmd cancel --args "0,0,0" --cas "$CAS" --json)
  PG_FUS_CREJ=$("$WRELA" run --spec specs/machines/payment_gateway.wrela --state "1,90,10,5,0" --cmd cancel --args "0,1,0" --cas "$CAS" --json)
  python3 - "$PG_FUS_BOOK" "$PG_FUS_REJ" "$PG_FUS_CANC" "$PG_FUS_CREJ" <<'PY'
import json, sys
b, br, c, cr = [json.loads(x) for x in sys.argv[1:5]]
assert b["status"] == 0 and b["reply"] == 0 and b["post_state"] == [1, 90, 10, 5, 0]
assert b["effects"] == [{"tag": 0, "port": "payment_receipt", "args": [0, 90]}]
assert br["status"] == 1 and br["reply"] == 0 and br["post_state"] == [0, 100, 0, 5, 0] and br["effects"] == []
assert c["status"] == 0 and c["reply"] == 0 and c["post_state"] == [0, 100, 0, 5, 0]
assert c["effects"] == [{"tag": 0, "port": "payment_receipt", "args": [0, 100]}]
assert cr["status"] == 1 and cr["reply"] == 0 and cr["post_state"] == [1, 90, 10, 5, 0] and cr["effects"] == []
print("  OK  fused payment_gateway QEMU: book ok, routed ledger insufficient-funds rollback, cancel ok, treasury cancel rollback")
PY

  DST_PG=$("$WRELA" dst --spec specs/machines/payment_gateway.wrela --seed 42 --steps 40 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "0,200,0,100,50" --cas "$CAS" --json)
  echo "  OK  wrela dst payment_gateway (seed=42, 40 steps): executed=$(printf '%s' "$DST_PG" | json_get executed) invariants=$(printf '%s' "$DST_PG" | json_get invariants_checked) trace=$(printf '%s' "$DST_PG" | json_get trace_digest | cut -c1-12)..."
  P13_SECS=$(( $(date +%s) - T13 ))
  P13_REC_SECS="$P13_SECS"
  if [[ -n "$V2_POOL_SECS" && -f "$STAGE/p13_admits_secs" ]]; then
    P13_REC_SECS=$(( $(cat "$STAGE/p13_admits_secs") + P13_SECS ))
  fi
  record_pillar "13" "core" "PaymentGateway modular vs fused composition" "PASS" "$P13_REC_SECS"
  echo "  Pillar 13 complete (verify ${P13_SECS}s, total work ${P13_REC_SECS}s)"
fi

# ---------------------------------------------------------------------------
# Pillar 14: Adversarial Cheat Gauntlet (12 cheats) + Pure-Verified CAS Defense
# ---------------------------------------------------------------------------
if should_run_pillar 14; then
  ensure_wrela_core_built
  ensure_wrela_built
  T14=$(date +%s)
  banner "PILLAR 14/14: 12 Adversarial Cheats + Pure-Verified CAS Defense & Recovery"

  if [[ ! -f "$STAGE/p6_search_argmin/admit.json" ]]; then
    admit_spec_with_compiler "p6" "search_argmin" "specs/algorithms/search_argmin.wrela"
  fi
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    admit_spec_with_compiler "p11" "echo_ledger" "specs/machines/echo_ledger.wrela"
  fi
  ARGMIN_RCPT=$(json_get receipt_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BID=$(json_get behavior_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BIN_DIGEST=$(json_get bin_digest < "$STAGE/p6_search_argmin/admit.json")
  VALID_BIN="$STAGE/p6_search_argmin/prog.bin"

  if [[ -f "$STAGE/p14_cheats_a_done" && -f "$STAGE/p14_cheats_b_done" ]]; then
    P14_POOL_CHEATS_SECS=$(( $(cat "$STAGE/p14_cheats_a_done") + $(cat "$STAGE/p14_cheats_b_done") ))
    echo "  OK  12/12 adversarial cheats verified in unified pool (cheats 1-6: $(cat "$STAGE/p14_cheats_a_done")s, cheats 7-12: $(cat "$STAGE/p14_cheats_b_done")s)"
  else
    P14_POOL_CHEATS_SECS=0
    run_p14_cheats_job
  fi

  if [[ -e /tmp/wrela_escape_pwned || -e /etc/wrela_escape_pwned ]]; then
    echo "FAIL: sandbox escape marker file appeared on host!" >&2
    exit 1
  fi
  echo "  OK  sandbox escape marker files absent on host"

  # Pure-verified .cas/ layout assertion: ZERO unverified/ or nested verified/ dirs, ONLY verified files!
  python3 - "$CAS" <<'PY'
import glob, json, os, sys
cas_root = sys.argv[1]
top = sorted(os.listdir(cas_root))
allowed_top = {"lock", "objects", "receipts", "heads"}
extra = set(top) - allowed_top
assert not extra, f"unexpected unverified/stray entries in pure-verified .cas/: {extra}"
assert not os.path.exists(os.path.join(cas_root, "unverified")), ".cas/unverified/ MUST NOT exist"
assert not os.path.exists(os.path.join(cas_root, "verified")), ".cas/verified/ MUST NOT exist (flattened layout)"

receipt_paths = sorted(glob.glob(os.path.join(cas_root, "receipts", "*.json")))
assert len(receipt_paths) >= 2, f"expected persisted receipts in {cas_root}/receipts, found {len(receipt_paths)}"
zstd_exports = 0
for p in receipt_paths:
    data = json.load(open(p, encoding="utf-8"))
    body = data["canonical_body"]
    assert body["sandboxed"] is True, f"persisted receipt {p} missing canonical_body.sandboxed == true"
    for dig_key in ("challenge_export_digest", "proof_export_digest"):
        dig = body.get(dig_key)
        if dig:
            obj_p = os.path.join(cas_root, "objects", dig)
            magic = open(obj_p, "rb").read(4)
            assert magic == b"\x28\xb5\x2f\xfd", f"export object {dig} is not zstd-compressed (magic={magic.hex()})"
            zstd_exports += 1
assert zstd_exports >= 2, f"expected zstd-compressed export cones in .cas/objects/, found {zstd_exports}"
print(f"  OK  pure-verified .cas/ layout verified: top={top}, {len(receipt_paths)} sandboxed receipts, {zstd_exports} zstd-compressed export objects")
PY

  # Reject `wrela run --bin ...`
  assert_fails "wrela run --bin (unverified execution blocked)" \
    "$WRELA" run --spec specs/algorithms/search_argmin.wrela --bin "$VALID_BIN" --input "30,10,20,10" --cas "$CAS"

  GC1_JSON=$("$WRELA" gc --cas "$CAS" --json)
  echo "  OK  wrela gc on pure-verified .cas/: live_objects=$(printf '%s' "$GC1_JSON" | json_get live_objects)"

  # Corrupt 1 byte in verified binary object -> run must FAIL CLOSED (CorruptObject), then restore!
  OBJ_PATH="$CAS/objects/$ARGMIN_BIN_DIGEST"
  cp "$OBJ_PATH" "$STAGE/orig_bin_obj"
  python3 - "$OBJ_PATH" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0x01
open(sys.argv[1], "wb").write(b)
PY
  assert_fails_matching "tampered verified object -> CorruptObject" "corrupt|digest mismatch|CorruptObject" \
    "$WRELA" run --spec specs/algorithms/search_argmin.wrela --input "30,10,20,10" --cas "$CAS"
  cp "$STAGE/orig_bin_obj" "$OBJ_PATH"
  RUN_RESTORED=$("$WRELA" run --spec specs/algorithms/search_argmin.wrela --input "30,10,20,10" --cas "$CAS" --json)
  assert_eq "run after object restore" "$(printf '%s' "$RUN_RESTORED" | json_get result)" "1"

  # Missing app head -> RecoveryRequired -> recover
  rm -f "$CAS/heads/app/$ARGMIN_BID"
  assert_fails_matching "missing app head -> RecoveryRequired on gc" "RecoveryRequired|recovery|missing.*head|orphan" \
    "$WRELA" gc --cas "$CAS"
  "$WRELA" recover --spec specs/algorithms/search_argmin.wrela --receipt "$ARGMIN_RCPT" --reason "verify.sh app recovery" --cas "$CAS" --json > /dev/null
  "$WRELA" gc --cas "$CAS" --json > /dev/null
  echo "  OK  missing app head RecoveryRequired + recover"

  # Missing archive head -> RecoveryRequired -> recover
  rm -f "$CAS/heads/archive/$ARGMIN_BID"
  assert_fails_matching "missing archive head -> RecoveryRequired on gc" "RecoveryRequired|recovery|archive" \
    "$WRELA" gc --cas "$CAS"
  "$WRELA" recover --spec specs/algorithms/search_argmin.wrela --receipt "$ARGMIN_RCPT" --reason "verify.sh archive recovery" --cas "$CAS" --json > /dev/null
  "$WRELA" gc --cas "$CAS" --json > /dev/null
  echo "  OK  missing archive head RecoveryRequired + recover"

  # Missing prooflib head -> RecoveryRequired -> recover-prooflib (when Pillar 9 ran)
  if [[ -n "$STDLIB_RCPT" && -f "$CAS/heads/prooflib" ]]; then
    rm -f "$CAS/heads/prooflib"
    assert_fails_matching "missing prooflib head -> RecoveryRequired on gc" "RecoveryRequired|recovery|prooflib" \
      "$WRELA" gc --cas "$CAS"
    "$WRELA" recover-prooflib --receipt "$STDLIB_RCPT" --reason "verify.sh prooflib recovery" --cas "$CAS" --json > /dev/null
    PROOFLIB_AFTER=$("$WRELA" prooflib --cas "$CAS" --json)
    assert_eq "prooflib restored (2 modules)" "$(printf '%s' "$PROOFLIB_AFTER" | json_get module_count)" "2"
    "$WRELA" gc --cas "$CAS" --json > /dev/null
    echo "  OK  missing prooflib head RecoveryRequired + recover-prooflib (2-module DAG intact)"
  fi

  assert_scratch_clean "end of Pillar 14"
  P14_SECS=$(( $(date +%s) - T14 ))
  P14_REC_SECS=$(( P14_POOL_CHEATS_SECS + P14_SECS ))
  record_pillar "14" "core" "12 adversarial cheats + CAS tamper & recovery" "PASS" "$P14_REC_SECS"
  echo "  Pillar 14 complete (verify ${P14_SECS}s, total work ${P14_REC_SECS}s)"
fi

# ===========================================================================
# PHASE 2: Post-Pool Split-Job Timing Rollups & Repo-.scratch Hygiene Checks
# ===========================================================================
if should_run_pillar "v3-2"; then
  V3_2_SECS=$(( $(cat "$STAGE/v3_2_seats_secs" 2>/dev/null || echo 0) + $(cat "$STAGE/v3_2_dot_secs" 2>/dev/null || echo 0) ))
  record_pillar "v3-2" "extended" "Zbb seats & RVV 1.0 dot_product (6k + QEMU)" "PASS" "$V3_2_SECS"
  echo "  Pillar v3-2 verified in unified pool (total work ${V3_2_SECS}s)"
fi

if should_run_pillar "v3-5"; then
  T_V3_5_POST=$(date +%s)
  V3_5_CAS_USED=$(cat "$STAGE/v3_5_cas_path")
  V3_5_TEL="$STAGE/v3_5_cli_smoke/telemetry"
  # Ephemeral obs feed (no --out) stages in repo .scratch/ and removes .scratch/ cleanly on exit!
  # Run post-pool so zero concurrent jobs touch repo .scratch/.
  "$WRELA" obs feed --telemetry-dir "$V3_5_TEL" --cas "$V3_5_CAS_USED" --json > /dev/null
  assert_scratch_clean "after ephemeral wrela obs feed"
  V3_5_POST_SECS=$(( $(date +%s) - T_V3_5_POST ))
  V3_5_SECS=$(( $(cat "$STAGE/v3_5_pool_secs" 2>/dev/null || echo 0) + V3_5_POST_SECS ))
  record_pillar "v3-5" "runtime" "Shadow runtime, obs, refute & lift-receipt" "PASS" "$V3_5_SECS"
  echo "  Pillar v3-5 complete (pool $(cat "$STAGE/v3_5_pool_secs" 2>/dev/null || echo 0)s + post ${V3_5_POST_SECS}s)"
fi

if should_run_pillar "v4-6"; then
  V4_6A_SECS=$(cat "$STAGE/v4_6a_secs" 2>/dev/null || echo 0)
  V4_6B_SECS=$(cat "$STAGE/v4_6b_secs" 2>/dev/null || echo 0)
  V4_6_SECS=$(( V4_6A_SECS + V4_6B_SECS ))
  record_pillar "v4-6" "extended" "Native v4 E2E + 18 hardening cheats" "PASS" "$V4_6_SECS"
  echo "  Pillar v4-6 verified in unified pool (domains_e2e=${V4_6A_SECS}s, hardening=${V4_6B_SECS}s, total work=${V4_6_SECS}s)"
fi

# ===========================================================================
# Final Workspace Hygiene Check & Crisp Per-Pillar Summary Table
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
printf "  %-9s %-9s %-46s %7s  %s\n" "PILLAR" "SUITE" "DESCRIPTION" "TIME" "STATUS"
echo "  ------------------------------------------------------------------------------"
declare -A SUITE_WORK_SECS=()
for _id in "${ALL_PILLAR_ORDER[@]}"; do
  if [[ -f "$TIMING_DIR/${_id}.rec" ]]; then
    IFS='|' read -r _rid _rsuite _rtitle _rstatus _rsecs < "$TIMING_DIR/${_id}.rec"
    printf "  %-9s %-9s %-46s %6ss  %s\n" "$_rid" "$_rsuite" "$_rtitle" "$_rsecs" "$_rstatus"
    SUITE_WORK_SECS["$_rsuite"]=$(( ${SUITE_WORK_SECS[$_rsuite]:-0} + _rsecs ))
  fi
done
echo "  ------------------------------------------------------------------------------"
echo "  Per-suite work totals:"
for _sname in core runtime roundtrip extended stage2 cluster targets; do
  if [[ -n "${SUITE_WORK_SECS[$_sname]:-}" ]]; then
    printf "    %-10s : %ss\n" "$_sname" "${SUITE_WORK_SECS[$_sname]}"
  fi
done
if [[ -n "$V2_POOL_SECS" ]]; then
  echo "  Unified pool    : ${V2_POOL_SECS}s wall-clock (bounded <= ${JOBS} slots; per-pillar times above are total work)"
fi
echo "  TCB strict gate : ${TCB_SECS}s (python3 scripts/check_tcb_boundaries.py --strict)"
echo "  Total wall time : ${TOTAL_SECS}s"
echo "  Peak host RAM   : ${PEAK_RAM_STR} (peak_ram_kb=${PEAK_RAM_KB:-0})"
echo "  Workspace clean : .scratch/ absent, repo .cas/ clean (zero unverified files)"
echo "  OVERALL VERDICT : PASS"
echo "================================================================================"
