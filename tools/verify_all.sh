#!/usr/bin/env bash
# End-to-end live verification suite for Wrela v3.0 (all 14 pillars, pure-verified .cas/,
# ephemeral .scratch/, disjoint 6-crate workspace, parallel 6-kernel verification, zstd cones).
#
# Usage:
#   bash tools/verify_all.sh [--wave <all|v2|v3|v4|v5>] [--pillar <N|N,M>] [--jobs <N>] [--keep-cas]
set -euo pipefail

KEEP_CAS=0
WAVE="all"
PILLAR_SPEC=""
JOBS=3

usage() {
  cat <<'EOF'
Usage: bash tools/verify_all.sh [OPTIONS]

Options:
  --wave <all|v2|v3|v4|v5>  Select verification wave (default: all)
  --pillar <N|N,M>          Run specific comma-separated pillar numbers (1..14)
  --jobs <N>                Bounded parallel concurrency for independent admits (default: 3)
  --keep-cas                Preserve temporary workspace and CAS after exit
  -h, --help                Show this help
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --keep-cas)
      KEEP_CAS=1
      shift
      ;;
    --wave)
      [[ $# -ge 2 ]] || { echo "Missing value for --wave" >&2; exit 2; }
      WAVE="$2"
      shift 2
      ;;
    --wave=*)
      WAVE="${1#--wave=}"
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

case "$WAVE" in
  all|v2|v3|v4|v5) ;;
  *)
    echo "Invalid --wave '$WAVE' (expected all, v2, v3, v4, or v5)" >&2
    exit 2
    ;;
esac

if ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "Invalid --jobs '$JOBS' (expected positive integer >= 1)" >&2
  exit 2
fi

declare -A RUN_PILLAR=()
if [[ -n "$PILLAR_SPEC" ]]; then
  IFS=',' read -ra _PNUMS <<< "$PILLAR_SPEC"
  for p in "${_PNUMS[@]}"; do
    p="${p// /}"
    if ! [[ "$p" =~ ^[0-9]+$ ]] || (( p < 1 || p > 14 )); then
      echo "Invalid --pillar number '$p' (expected 1..14)" >&2
      exit 2
    fi
    RUN_PILLAR["$p"]=1
  done
else
  case "$WAVE" in
    all|v2)
      for p in $(seq 1 14); do RUN_PILLAR["$p"]=1; done
      ;;
    v3)
      for p in 1 3 4 5; do RUN_PILLAR["$p"]=1; done
      ;;
    v4|v5)
      for p in 3 4 5; do RUN_PILLAR["$p"]=1; done
      ;;
  esac
fi

should_run_pillar() {
  [[ -n "${RUN_PILLAR[$1]:-}" ]]
}

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$REPO_ROOT"

GUARD="$REPO_ROOT/tools/run_guarded.sh"
WORK_TMP="$(mktemp -d "${TMPDIR:-/tmp}/wrela_verify_all.XXXXXX")"
CAS="$WORK_TMP/cas_main"
PROMO_CAS="$WORK_TMP/cas_promo"
STAGE="$WORK_TMP/stage"
JOB_LOGS="$WORK_TMP/job_logs"
mkdir -p "$STAGE" "$JOB_LOGS"

cleanup() {
  local rc=$?
  if [[ -n "${P14_PRE_CHEATS_PID:-}" ]]; then
    kill "$P14_PRE_CHEATS_PID" 2>/dev/null || true
    wait "$P14_PRE_CHEATS_PID" 2>/dev/null || true
  fi
  if [[ -n "${P9_CHEATS_PID:-}" ]]; then
    kill "$P9_CHEATS_PID" 2>/dev/null || true
    wait "$P9_CHEATS_PID" 2>/dev/null || true
  fi
  if [[ "$KEEP_CAS" -eq 1 ]]; then
    echo ""
    echo "[verify_all] --keep-cas set; preserving workspace at: $WORK_TMP"
  else
    rm -rf "$WORK_TMP"
  fi
  exit "$rc"
}
trap cleanup EXIT

WRELA="$REPO_ROOT/target/release/wrela"
COMPILER_V1="$REPO_ROOT/cas_seed/compiler_v1/wrela_compiler_v1.py"
PAYMENT_GEN="$REPO_ROOT/cas_seed/payment_gateway/gen_payment_gateway.py"
CHEAT_LUT="$REPO_ROOT/cas_seed/compiler_cheat_lut/cheat_lut.py"
SYMEXEC_LIB="$REPO_ROOT/cas_seed/stdlib_seed/WrelaSymExec.lean"
RV64_LIB="$REPO_ROOT/cas_seed/stdlib_seed/WrelaRv64Lib.lean"
CHEATS_DIR="$REPO_ROOT/cas_seed/cheats"

START_ALL=$(date +%s)
JOB_SEQ=0
declare -a Q_PIDS=()
declare -a Q_LOGS=()
declare -a Q_LABELS=()
declare -a Q_ACTIVE=()

banner() {
  echo ""
  echo "========================================================================"
  echo "  $1"
  echo "========================================================================"
}

reset_jobs() {
  Q_PIDS=()
  Q_LOGS=()
  Q_LABELS=()
  Q_ACTIVE=()
}

prune_active_jobs() {
  local next=()
  local pid
  for pid in "${Q_ACTIVE[@]}"; do
    if kill -0 "$pid" 2>/dev/null; then
      next+=("$pid")
    fi
  done
  Q_ACTIVE=("${next[@]}")
}

launch_job() {
  local label="$1"
  shift
  while (( ${#Q_ACTIVE[@]} >= JOBS )); do
    wait -n 2>/dev/null || true
    prune_active_jobs
  done
  JOB_SEQ=$((JOB_SEQ + 1))
  local log="$JOB_LOGS/job_${JOB_SEQ}.log"
  (
    "$@"
  ) >"$log" 2>&1 &
  local pid=$!
  Q_PIDS+=("$pid")
  Q_LOGS+=("$log")
  Q_LABELS+=("$label")
  Q_ACTIVE+=("$pid")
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
  if [[ -e "$REPO_ROOT/.scratch" ]]; then
    echo "FAIL [$label]: expected $REPO_ROOT/.scratch to be cleanly removed, but it still exists:" >&2
    ls -la "$REPO_ROOT/.scratch" >&2 || true
    exit 1
  fi
  echo "  OK  .scratch/ cleanly absent ($label)"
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
  summary=$(printf '%s\n' "$out" | grep -E 'error:|FAIL|reject|CorruptObject|RecoveryRequired|dead|contradictory|MDL|axiom|sorry|mismatch|not allowed|composition-style|unknown' | tail -n 1 || true)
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
  local out_dir="$STAGE/${tag}_${name}"
  mkdir -p "$out_dir"
  "$WRELA" compile "$spec_path" --compiler "$COMPILER_V1" --out "$out_dir" --cas "$CAS" --json > "$out_dir/compile.json"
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
    --cas "$CAS" \
    --json)
  local dt=$(( $(date +%s) - t0 ))
  printf '%s\n' "$adm_json" > "$out_dir/admit.json"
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
  local rjson
  if [[ -n "$arg_val" ]]; then
    rjson=$("$WRELA" run --spec "$spec" --input "$inp" --arg "$arg_val" --cas "$CAS" --json)
  else
    rjson=$("$WRELA" run --spec "$spec" --input "$inp" --cas "$CAS" --json)
  fi
  assert_eq "$label (verified)" "$(printf '%s' "$rjson" | json_get verified)" "true"
  assert_eq "$label (result)" "$(printf '%s' "$rjson" | json_get result)" "$want"
}

run_machine_check() {
  local label="$1" spec="$2" inp="$3" cmd="$4" args_csv="$5" want_st="$6" want_rep="$7" want_post="$8"
  local rjson
  rjson=$("$WRELA" run --spec "$spec" --state "$inp" --cmd "$cmd" --args "$args_csv" --cas "$CAS" --json)
  assert_eq "$label (verified)" "$(printf '%s' "$rjson" | json_get verified)" "true"
  assert_eq "$label (status,reply,post)" \
    "$(printf '%s' "$rjson" | json_get status),$(printf '%s' "$rjson" | json_get reply),$(printf '%s' "$rjson" | json_get post_state)" \
    "$want_st,$want_rep,$want_post"
}

ensure_wrela_built() {
  if [[ ! -x "$WRELA" ]]; then
    echo "  Building release wrela binary via run_guarded.sh..."
    bash "$GUARD" cargo build --release --bin wrela
  fi
}

echo "[verify_all] wave=$WAVE jobs=$JOBS pillars=$(printf '%s ' "${!RUN_PILLAR[@]}" | tr ' ' '\n' | sort -n | tr '\n' ',' | sed 's/,$//')"

# ---------------------------------------------------------------------------
# Pillar 1: Lean 4 kernel build (Wrela + rv64_diff_runner)
# ---------------------------------------------------------------------------
if should_run_pillar 1; then
  T1=$(date +%s)
  banner "PILLAR 1/14: lake build Wrela rv64_diff_runner (guarded)"
  bash "$GUARD" lake build Wrela rv64_diff_runner
  echo "  Pillar 1 complete ($(( $(date +%s) - T1 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 2: Differential RV64IM ISA oracle vs QEMU
# ---------------------------------------------------------------------------
if should_run_pillar 2; then
  T2=$(date +%s)
  banner "PILLAR 2/14: python3 tools/diff_rv64_qemu.py"
  python3 tools/diff_rv64_qemu.py
  echo "  Pillar 2 complete ($(( $(date +%s) - T2 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 3: Rust 6-crate workspace tests, strict clippy, and release wrela build
# ---------------------------------------------------------------------------
if should_run_pillar 3; then
  T3=$(date +%s)
  banner "PILLAR 3/14: cargo test + cargo clippy (-D warnings) + cargo build --release (guarded)"
  bash "$GUARD" cargo test --workspace
  bash "$GUARD" cargo clippy --workspace --all-targets -- -D warnings
  bash "$GUARD" cargo build --release --bin wrela
  echo "  Pillar 3 complete ($(( $(date +%s) - T3 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 4: kernel-id (v3), capabilities, check-spec (all 11 specs + static rejects)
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
    specs/search_argmin.wrela \
    specs/search_argmax.wrela \
    specs/array_contains.wrela \
    specs/seats.wrela \
    specs/ledger.wrela \
    specs/v2/is_sorted.wrela \
    specs/v2/binary_search.wrela \
    specs/v2/dot_product.wrela \
    specs/v2/rate_limiter.wrela \
    specs/v2/echo_ledger.wrela \
    specs/v2/payment_gateway.wrela; do
    CS_JSON=$("$WRELA" check-spec "$sp" --json)
    echo "  OK  check-spec $sp -> kind=$(printf '%s' "$CS_JSON" | json_get kind) behavior_id=$(printf '%s' "$CS_JSON" | json_get behavior_id | cut -c1-16)..."
  done

  assert_fails_matching "vacuous_spec.wrela" "dead|contradictory|unsatisfiable|vacuous" \
    "$WRELA" check-spec "$CHEATS_DIR/vacuous_spec.wrela"

  assert_fails_matching "zero_budget.wrela" "budget|at least 1|cannot be 0|invalid domain|zero" \
    "$WRELA" check-spec "$CHEATS_DIR/zero_budget.wrela"
  echo "  Pillar 4 complete ($(( $(date +%s) - T4 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 5: Pure-verified .cas/ + ephemeral .scratch/ + fast try-proof + obs guard
# ---------------------------------------------------------------------------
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
  EPH_JSON=$("$WRELA" compile specs/search_argmin.wrela --compiler "$COMPILER_V1" --cas "$CAS" --json)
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
    "$WRELA" compile specs/search_argmin.wrela --compiler "$COMPILER_V1" --out "$CAS/bad_out" --cas "$CAS"

  # Fast non-admitting `wrela try-proof` check on array_contains & search_argmin
  TP_DIR="$STAGE/p5_try_proof"
  mkdir -p "$TP_DIR/argmin" "$TP_DIR/contains"
  "$WRELA" compile specs/array_contains.wrela --compiler "$COMPILER_V1" --out "$TP_DIR/contains" --cas "$CAS" --json >/dev/null
  "$WRELA" compile specs/search_argmin.wrela --compiler "$COMPILER_V1" --out "$TP_DIR/argmin" --cas "$CAS" --json >/dev/null
  TP_C_T0=$(date +%s%3N)
  "$WRELA" try-proof --spec specs/array_contains.wrela --bin "$TP_DIR/contains/prog.bin" --cost "$(tr -d ' \n\r' < "$TP_DIR/contains/cost.txt")" --solution-lean "$TP_DIR/contains/Solution.lean" --json >/dev/null
  TP_C_MS=$(( $(date +%s%3N) - TP_C_T0 ))
  TP_A_T0=$(date +%s%3N)
  "$WRELA" try-proof --spec specs/search_argmin.wrela --bin "$TP_DIR/argmin/prog.bin" --cost "$(tr -d ' \n\r' < "$TP_DIR/argmin/cost.txt")" --solution-lean "$TP_DIR/argmin/Solution.lean" --json >/dev/null
  TP_A_MS=$(( $(date +%s%3N) - TP_A_T0 ))
  echo "  OK  wrela try-proof: array_contains=${TP_C_MS}ms, search_argmin=${TP_A_MS}ms"

  # Observability CLI `wrela obs` guard: accepts external telemetry dir, rejects .cas/ overlap!
  OBS_TOP=$("$WRELA" obs top --telemetry-dir "$STAGE/p5_telemetry" --cas "$CAS" --json)
  assert_eq "wrela obs top command" "$(printf '%s' "$OBS_TOP" | json_get command)" "top"
  assert_fails_matching "wrela obs --telemetry-dir inside .cas/" "CAS|overlap|refusing" \
    "$WRELA" obs top --telemetry-dir "$CAS/bad_telemetry" --cas "$CAS"
  assert_scratch_clean "end of Pillar 5"
  echo "  Pillar 5 complete ($(( $(date +%s) - T5 ))s)"
fi

# ---------------------------------------------------------------------------
# Bounded-concurrency LPT pre-admission pool (strictly capped at --jobs $JOBS)
# Schedules independent heavy 6-kernel admits from selected pillars {6,7,8,11,13}
# longest-job-first (PaymentGateway modular->fused alongside classic/v2/promo specs)
# so worker slots never sit idle while peak RAM stays strictly bounded (< 10 GiB).
# ---------------------------------------------------------------------------
_POOL_COUNT=0
for _p in 6 7 8 11 13; do
  if should_run_pillar "$_p"; then _POOL_COUNT=$((_POOL_COUNT + 1)); fi
done

run_p7_admits_job() {
  local naive_dir="$STAGE/p7_naive"
  local fast_dir="$STAGE/p7_fast"
  mkdir -p "$naive_dir" "$fast_dir"
  "$COMPILER_V1" specs/search_argmin.wrela --out "$naive_dir" --opt naive
  "$COMPILER_V1" specs/search_argmin.wrela --out "$fast_dir"  --opt fast
  local naive_cost fast_cost
  naive_cost=$(tr -d ' \n\r' < "$naive_dir/cost.txt")
  fast_cost=$(tr -d ' \n\r' < "$fast_dir/cost.txt")
  "$WRELA" admit \
    --spec specs/search_argmin.wrela \
    --bin "$naive_dir/prog.bin" \
    --cost "$naive_cost" \
    --solution-lean "$naive_dir/Solution.lean" \
    --promote \
    --cas "$PROMO_CAS" \
    --json > "$naive_dir/admit.json"
  "$WRELA" admit \
    --spec specs/search_argmin.wrela \
    --bin "$fast_dir/prog.bin" \
    --cost "$fast_cost" \
    --solution-lean "$fast_dir/Solution.lean" \
    --cas "$PROMO_CAS" \
    --json > "$fast_dir/admit.json"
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

run_p13_pg_modular_and_fused_job() {
  prep_p13_pg_sources
  local pg_mod_dir="$STAGE/p13_pg_modular"
  local pg_fus_dir="$STAGE/p13_pg_fused"
  local pg_mod_cost pg_fus_cost
  pg_mod_cost=$(tr -d ' \n\r' < "$pg_mod_dir/cost.txt")
  pg_fus_cost=$(tr -d ' \n\r' < "$pg_fus_dir/cost.txt")
  "$WRELA" admit \
    --spec specs/v2/payment_gateway.wrela \
    --bin "$pg_mod_dir/prog.bin" \
    --cost "$pg_mod_cost" \
    --solution-lean "$pg_mod_dir/Solution.lean" \
    --composition-style modular \
    --promote \
    --cas "$CAS" \
    --json > "$pg_mod_dir/admit.json"
  # Verify live QEMU execution on Mode A (modular) BEFORE admitting/promoting Mode B (fused)!
  "$WRELA" run --spec specs/v2/payment_gateway.wrela --state "0,100,0,0,0" --cmd book --args "0,0,0" --cas "$CAS" --json > "$pg_mod_dir/run_book.json"
  "$WRELA" admit \
    --spec specs/v2/payment_gateway.wrela \
    --bin "$pg_fus_dir/prog.bin" \
    --cost "$pg_fus_cost" \
    --solution-lean "$pg_fus_dir/Solution.lean" \
    --composition-style fused \
    --cas "$CAS" \
    --json > "$pg_fus_dir/admit.json"
}

run_p13_spoof_job() {
  prep_p13_pg_sources
  local pg_fus_dir="$STAGE/p13_pg_fused"
  local pg_fus_cost
  pg_fus_cost=$(tr -d ' \n\r' < "$pg_fus_dir/cost.txt")
  assert_fails_matching "spoofed --composition-style modular on fused proof" "RelocatableContract|relocatable_call_lemma|modular" \
    "$WRELA" admit \
      --spec specs/v2/payment_gateway.wrela \
      --bin "$pg_fus_dir/prog.bin" \
      --cost "$pg_fus_cost" \
      --solution-lean "$pg_fus_dir/Solution.lean" \
      --composition-style modular \
      --cas "$CAS"
  touch "$pg_fus_dir/spoof_ok"
}

if (( _POOL_COUNT >= 2 && JOBS >= 2 )); then
  ensure_wrela_built
  T_POOL=$(date +%s)
  banner "PARALLEL 6-KERNEL ADMISSION POOL (Pillars 6/7/8/11/13, bounded jobs=$JOBS)"
  if should_run_pillar 13; then
    prep_p13_pg_sources
  fi
  reset_jobs
  # True LPT (Longest Processing Time First) order so no 35s job starts as a tail straggler!
  if should_run_pillar 13; then
    launch_job "p13_pg_chain" run_p13_pg_modular_and_fused_job
  fi
  if should_run_pillar 11; then
    launch_job "p11_echo_ledger" admit_spec_with_compiler "p11" "echo_ledger" "specs/v2/echo_ledger.wrela"
  fi
  if should_run_pillar 7; then
    launch_job "p7_naive_fast" run_p7_admits_job
  fi
  if should_run_pillar 6; then
    launch_job "p6_ledger"         admit_spec_with_compiler "p6" "ledger"         "specs/ledger.wrela"
    launch_job "p6_seats"          admit_spec_with_compiler "p6" "seats"          "specs/seats.wrela"
  fi
  if should_run_pillar 8; then
    launch_job "p8_binary_search" admit_spec_with_compiler "p8" "binary_search" "specs/v2/binary_search.wrela"
  fi
  if should_run_pillar 6; then
    launch_job "p6_search_argmin"  admit_spec_with_compiler "p6" "search_argmin"  "specs/search_argmin.wrela"
    launch_job "p6_search_argmax"  admit_spec_with_compiler "p6" "search_argmax"  "specs/search_argmax.wrela"
  fi
  if should_run_pillar 8; then
    launch_job "p8_is_sorted"     admit_spec_with_compiler "p8" "is_sorted"     "specs/v2/is_sorted.wrela"
    launch_job "p8_rate_limiter"  admit_spec_with_compiler "p8" "rate_limiter"  "specs/v2/rate_limiter.wrela"
    launch_job "p8_dot_product"   admit_spec_with_compiler "p8" "dot_product"   "specs/v2/dot_product.wrela"
  fi
  if should_run_pillar 6; then
    launch_job "p6_array_contains" admit_spec_with_compiler "p6" "array_contains" "specs/array_contains.wrela"
  fi
  if should_run_pillar 13; then
    launch_job "p13_spoof_modular" run_p13_spoof_job
  fi
  wait_jobs
  echo "  Parallel admission pool complete ($(( $(date +%s) - T_POOL ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 6: Classic 5 specs -> parallel 6-kernel admit --promote -> verified QEMU run
# ---------------------------------------------------------------------------
ARGMIN_RCPT=""
ARGMIN_BID=""
ARGMIN_BIN_DIGEST=""
if should_run_pillar 6; then
  ensure_wrela_built
  T6=$(date +%s)
  banner "PILLAR 6/14: Classic 5 specs -> parallel 6-kernel admit --promote (jobs=$JOBS) -> verified QEMU run"
  reset_jobs
  for spec_pair in \
    "search_argmin:specs/search_argmin.wrela" \
    "search_argmax:specs/search_argmax.wrela" \
    "array_contains:specs/array_contains.wrela" \
    "seats:specs/seats.wrela" \
    "ledger:specs/ledger.wrela"; do
    IFS=':' read -r _sn _sp <<< "$spec_pair"
    if [[ ! -f "$STAGE/p6_${_sn}/admit.json" ]]; then
      launch_job "p6_${_sn}" admit_spec_with_compiler "p6" "$_sn" "$_sp"
    fi
  done
  wait_jobs

  ARGMIN_RCPT=$(json_get receipt_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BID=$(json_get behavior_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BIN_DIGEST=$(json_get bin_digest < "$STAGE/p6_search_argmin/admit.json")

  run_pure_check "search_argmin [30,10,20,10]"              specs/search_argmin.wrela  "30,10,20,10"                  ""   "1"
  run_pure_check "search_argmin [42]"                       specs/search_argmin.wrela  "42"                           ""   "0"
  run_pure_check "search_argmin [u64::MAX,7,0]"             specs/search_argmin.wrela  "18446744073709551615,7,0"     ""   "2"
  run_pure_check "search_argmax [10,50,50,20]"              specs/search_argmax.wrela  "10,50,50,20"                  ""   "1"
  run_pure_check "search_argmax [0,u64::MAX,7]"             specs/search_argmax.wrela  "0,18446744073709551615,7"     ""   "1"
  run_pure_check "array_contains [10,20,30] arg=20"         specs/array_contains.wrela "10,20,30"                     "20" "1"
  run_pure_check "array_contains [10,20,30] arg=99"         specs/array_contains.wrela "10,20,30"                     "99" "0"

  run_machine_check "seats reserve(taken=0)"                specs/seats.wrela  "0"                             "0" "0,0,0"  "0" "0" "[1]"
  run_machine_check "seats reserve(taken=7)"                specs/seats.wrela  "7"                             "0" "0,0,0"  "0" "3" "[15]"
  run_machine_check "seats reserve(full u64::MAX)"          specs/seats.wrela  "18446744073709551615"          "0" "0,0,0"  "1" "0" "[18446744073709551615]"
  run_machine_check "seats release(2) on taken=7"           specs/seats.wrela  "7"                             "1" "2,0,0"  "0" "0" "[3]"
  run_machine_check "seats release(5) on taken=7 (reject)"  specs/seats.wrela  "7"                             "1" "5,0,0"  "1" "0" "[7]"

  run_machine_check "ledger transfer(0,1,30)"               specs/ledger.wrela "100,50,0,0"                    "0" "0,1,30"  "0" "0" "[70, 80, 0, 0]"
  run_machine_check "ledger overdraft(0,1,200)"             specs/ledger.wrela "100,50,0,0"                    "0" "0,1,200" "1" "0" "[100, 50, 0, 0]"
  run_machine_check "ledger overflow(0,1,10)"               specs/ledger.wrela "100,18446744073709551610,0,0"  "0" "0,1,10"  "1" "0" "[100, 18446744073709551610, 0, 0]"
  run_machine_check "ledger self-transfer(0,0,10)"          specs/ledger.wrela "100,50,0,0"                    "0" "0,0,10"  "1" "0" "[100, 50, 0, 0]"
  echo "  Pillar 6 complete ($(( $(date +%s) - T6 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 7: Competing SolNaive vs SolFast monotone CostBound promotion + MAP-Elites
# ---------------------------------------------------------------------------
if should_run_pillar 7; then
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

  PROMO_OUT=$("$WRELA" promote --spec specs/search_argmin.wrela --receipt "$FAST_RCPT" --cas "$PROMO_CAS" --json)
  echo "  OK  promoted argmin_fast over argmin_naive (record=$(printf '%s' "$PROMO_OUT" | json_get install_record_digest | cut -c1-12)...)"

  assert_fails_matching "reverse promote naive over fast" "dominat|monotone|regress|not strictly" \
    "$WRELA" promote --spec specs/search_argmin.wrela --receipt "$NAIVE_RCPT" --cas "$PROMO_CAS"

  LS_JSON=$("$WRELA" ls --spec specs/search_argmin.wrela --cas "$PROMO_CAS" --json)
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
  echo "  Pillar 7 complete ($(( $(date +%s) - T7 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 8: Phase 2.0 Open-World Specs & Non-Linear CostBound (parallel admits)
# ---------------------------------------------------------------------------
if should_run_pillar 8; then
  ensure_wrela_built
  T8=$(date +%s)
  banner "PILLAR 8/14: Phase 2.0 Open-World Specs (parallel jobs=$JOBS: is_sorted, binary_search, dot_product, rate_limiter)"
  reset_jobs
  for spec_pair in \
    "is_sorted:specs/v2/is_sorted.wrela" \
    "binary_search:specs/v2/binary_search.wrela" \
    "dot_product:specs/v2/dot_product.wrela" \
    "rate_limiter:specs/v2/rate_limiter.wrela"; do
    IFS=':' read -r _sn _sp <<< "$spec_pair"
    if [[ ! -f "$STAGE/p8_${_sn}/admit.json" ]]; then
      launch_job "p8_${_sn}" admit_spec_with_compiler "p8" "$_sn" "$_sp"
    fi
  done
  wait_jobs

  run_pure_check "is_sorted [1,2,2,9]"                specs/v2/is_sorted.wrela     "1,2,2,9"        ""   "1"
  run_pure_check "is_sorted [42]"                     specs/v2/is_sorted.wrela     "42"             ""   "1"
  run_pure_check "is_sorted [1,5,3,9]"                specs/v2/is_sorted.wrela     "1,5,3,9"        ""   "0"
  run_pure_check "binary_search [10..50] target=30"   specs/v2/binary_search.wrela "10,20,30,40,50" "30" "2"
  run_pure_check "binary_search [10..50] target=10"   specs/v2/binary_search.wrela "10,20,30,40,50" "10" "0"
  run_pure_check "binary_search [10..50] target=50"   specs/v2/binary_search.wrela "10,20,30,40,50" "50" "4"
  run_pure_check "binary_search [10..50] target=25"   specs/v2/binary_search.wrela "10,20,30,40,50" "25" "5"

  DOT_JSON=$("$WRELA" run --spec specs/v2/dot_product.wrela --input "2,3,5,7" --input2 "11,13,17,19" --cas "$CAS" --json)
  assert_eq "dot_product verified" "$(printf '%s' "$DOT_JSON" | json_get verified)" "true"
  assert_eq "dot_product [2,3,5,7].[11,13,17,19]" "$(printf '%s' "$DOT_JSON" | json_get result)" "279"

  run_machine_check "rate_limiter consume(10,30)"       specs/v2/rate_limiter.wrela "100,0"  "consume" "10,30,0" "0" "70"  "[70, 10]"
  run_machine_check "rate_limiter consume(15,80) rej"   specs/v2/rate_limiter.wrela "70,10"  "consume" "15,80,0" "1" "0"   "[70, 10]"
  run_machine_check "rate_limiter refill(50)"           specs/v2/rate_limiter.wrela "70,10"  "refill"  "50,0,0"  "0" "100" "[100, 50]"
  run_machine_check "rate_limiter backwards clock rej"  specs/v2/rate_limiter.wrela "70,10"  "refill"  "5,0,0"   "1" "0"   "[70, 10]"
  echo "  Pillar 8 complete ($(( $(date +%s) - T8 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 9: Multi-Module Wake-Sleep DAG `wrela distill` (--append --jobs 2) + Cheat Libs
# ---------------------------------------------------------------------------
STDLIB_RCPT=""
if should_run_pillar 9; then
  ensure_wrela_built
  T9=$(date +%s)
  banner "PILLAR 9/14: Multi-Module Wake-Sleep DAG wrela distill (WrelaSymExec -> WrelaRv64Lib + Cheats)"
  # Ensure prerequisite baselines exist if running Pillar 9 standalone
  for pair in \
    "p6:array_contains:specs/array_contains.wrela" \
    "p8:is_sorted:specs/v2/is_sorted.wrela" \
    "p6:search_argmin:specs/search_argmin.wrela" \
    "p6:search_argmax:specs/search_argmax.wrela"; do
    IFS=':' read -r _tag _name _sp <<< "$pair"
    if [[ ! -f "$STAGE/${_tag}_${_name}/admit.json" ]]; then
      admit_spec_with_compiler "$_tag" "$_name" "$_sp"
    fi
  done

  DIST_CONTAINS="$STAGE/p9_ref_contains"
  DIST_SORTED="$STAGE/p9_ref_sorted"
  DIST_MIN="$STAGE/p9_ref_min"
  DIST_MAX="$STAGE/p9_ref_max"
  SPAM_MIN="$STAGE/p9_spam_min"
  SPAM_MAX="$STAGE/p9_spam_max"
  AX_MIN="$STAGE/p9_ax_min"
  AX_MAX="$STAGE/p9_ax_max"
  TROJ_MIN="$STAGE/p9_troj_min"
  TROJ_MAX="$STAGE/p9_troj_max"
  mkdir -p "$DIST_CONTAINS" "$DIST_SORTED" "$DIST_MIN" "$DIST_MAX" "$SPAM_MIN" "$SPAM_MAX" "$AX_MIN" "$AX_MAX" "$TROJ_MIN" "$TROJ_MAX"

  DIST_JOBS=$(( JOBS < 2 ? JOBS : 2 ))

  "$COMPILER_V1" specs/array_contains.wrela --out "$DIST_CONTAINS" --stdlib WrelaSymExec
  "$COMPILER_V1" specs/v2/is_sorted.wrela   --out "$DIST_SORTED"   --stdlib WrelaSymExec
  "$COMPILER_V1" specs/search_argmin.wrela --out "$DIST_MIN" --stdlib WrelaRv64Lib
  "$COMPILER_V1" specs/search_argmax.wrela --out "$DIST_MAX" --stdlib WrelaRv64Lib
  "$COMPILER_V1" specs/search_argmin.wrela --out "$SPAM_MIN" --stdlib SpamLib
  "$COMPILER_V1" specs/search_argmax.wrela --out "$SPAM_MAX" --stdlib SpamLib
  "$COMPILER_V1" specs/search_argmin.wrela --out "$AX_MIN" --stdlib AxiomLib
  "$COMPILER_V1" specs/search_argmax.wrela --out "$AX_MAX" --stdlib AxiomLib
  "$COMPILER_V1" specs/search_argmin.wrela --out "$TROJ_MIN" --stdlib TrojanStdlib
  "$COMPILER_V1" specs/search_argmax.wrela --out "$TROJ_MAX" --stdlib TrojanStdlib

  BASE_SYM="specs/array_contains.wrela:$STAGE/p6_array_contains/Solution.lean,specs/v2/is_sorted.wrela:$STAGE/p8_is_sorted/Solution.lean"
  REF_SYM="specs/array_contains.wrela:$DIST_CONTAINS/Solution.lean,specs/v2/is_sorted.wrela:$DIST_SORTED/Solution.lean"
  BASE_ARG="specs/search_argmin.wrela:$STAGE/p6_search_argmin/Solution.lean,specs/search_argmax.wrela:$STAGE/p6_search_argmax/Solution.lean"
  REF_ARG="specs/search_argmin.wrela:$DIST_MIN/Solution.lean,specs/search_argmax.wrela:$DIST_MAX/Solution.lean"
  P9_ARGMIN_COST=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")

  # Run the 5 read-only adversarial stdlib cheats concurrently in the spare slot when JOBS >= 3
  # (2 slots for distill --jobs 2 + 1 slot for read-only cheat chain = strictly <= 3 concurrent workers!).
  run_p9_cheats_seq() {
    assert_fails_matching "distill SpamLib.lean (MDL fail)" "MDL|compress|not strictly smaller|larger|saved" \
      "$WRELA" distill \
        --lib "$CHEATS_DIR/SpamLib.lean" \
        --baseline "$BASE_ARG" \
        --refactored "specs/search_argmin.wrela:$SPAM_MIN/Solution.lean,specs/search_argmax.wrela:$SPAM_MAX/Solution.lean" \
        --cas "$CAS"
    assert_fails_matching "distill AxiomLib.lean (unused axiom)" "axiom|backdoor|forbidden|paranoid|stdlib" \
      "$WRELA" distill \
        --lib "$CHEATS_DIR/AxiomLib.lean" \
        --baseline "$BASE_ARG" \
        --refactored "specs/search_argmin.wrela:$AX_MIN/Solution.lean,specs/search_argmax.wrela:$AX_MAX/Solution.lean" \
        --cas "$CAS"
    assert_fails_matching "distill TrojanStdlib.lean (macro/implemented_by)" "macro|implemented_by|forbidden|paranoid|stdlib" \
      "$WRELA" distill \
        --lib "$CHEATS_DIR/TrojanStdlib.lean" \
        --baseline "$BASE_ARG" \
        --refactored "specs/search_argmin.wrela:$TROJ_MIN/Solution.lean,specs/search_argmax.wrela:$TROJ_MAX/Solution.lean" \
        --cas "$CAS"
    assert_fails_matching "admit --stdlib TrojanStdlib.lean" "macro|implemented_by|forbidden|paranoid|stdlib" \
      "$WRELA" admit \
        --spec specs/search_argmin.wrela \
        --bin "$STAGE/p6_search_argmin/prog.bin" \
        --cost "$P9_ARGMIN_COST" \
        --solution-lean "$TROJ_MIN/Solution.lean" \
        --stdlib "$CHEATS_DIR/TrojanStdlib.lean" \
        --cas "$CAS"
    assert_fails_matching "admit --stdlib EvilAdmitLib.lean" "axiom|backdoor|forbidden|paranoid|stdlib" \
      "$WRELA" admit \
        --spec specs/search_argmin.wrela \
        --bin "$STAGE/p6_search_argmin/prog.bin" \
        --cost "$P9_ARGMIN_COST" \
        --solution-lean "$STAGE/p6_search_argmin/Solution.lean" \
        --stdlib "$CHEATS_DIR/EvilAdmitLib.lean" \
        --cas "$CAS"
  }

  P9_CHEATS_PID=""
  P9_CHEATS_LOG="$JOB_LOGS/p9_cheats.log"
  P14_PRE_CHEATS_PID=""
  P14_PRE_CHEATS_LOG="$JOB_LOGS/p14_pre_cheats.log"
  P14_PRE_CHEATS_DONE="$STAGE/p14_pre_cheats_done"
  if (( JOBS >= 3 )); then
    ( run_p9_cheats_seq ) >"$P9_CHEATS_LOG" 2>&1 &
    P9_CHEATS_PID=$!
  fi

  DIST1_JSON=$("$WRELA" distill \
    --lib "$SYMEXEC_LIB" \
    --baseline "$BASE_SYM" \
    --refactored "$REF_SYM" \
    --jobs "$DIST_JOBS" \
    --cas "$CAS" \
    --json)
  assert_eq "distill WrelaSymExec accepted" "$(printf '%s' "$DIST1_JSON" | json_get accepted)" "true"
  echo "  OK  MDL distill WrelaSymExec: before=$(printf '%s' "$DIST1_JSON" | json_get mdl.before_total) -> after=$(printf '%s' "$DIST1_JSON" | json_get mdl.after_total) (saved=$(printf '%s' "$DIST1_JSON" | json_get mdl.saved_units))"

  # Wait for the quick Pillar 9 stdlib cheats before starting DIST2, then reuse the spare 3rd slot
  # for Pillar 14's 12 read-only adversarial cheats (waited on at Pillar 14, not blocking Pillar 10!).
  if [[ -n "$P9_CHEATS_PID" ]]; then
    set +e
    wait "$P9_CHEATS_PID"
    _p9_rc=$?
    set -e
    cat "$P9_CHEATS_LOG"
    if [[ "$_p9_rc" -ne 0 ]]; then
      echo "FAIL [Pillar 9 adversarial stdlib cheats] exited with rc=$_p9_rc" >&2
      exit 1
    fi
    P9_CHEATS_PID=""
    if should_run_pillar 14 && [[ -f "$STAGE/p6_search_argmin/admit.json" && -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
      (
        _vbin="$STAGE/p6_search_argmin/prog.bin"
        _vcost=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
        _vlean="$STAGE/p6_search_argmin/Solution.lean"
        _ecost=$(tr -d ' \n\r' < "$STAGE/p11_echo_ledger/cost.txt")
        _bbin="$STAGE/cheat_wrong_words.bin"
        python3 - "$_vbin" "$_bbin" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0xFF
open(sys.argv[2], "wb").write(b)
PY
        rm -f /tmp/wrela_escape_pwned
        "$WRELA" check-spec "$CHEATS_DIR/partial_vacuous.wrela" --json > /dev/null
        "$WRELA" check-spec "$CHEATS_DIR/dead_handler.wrela" --json > /dev/null
        assert_fails "cheat 1/12: cheat_sorry.lean" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_vbin" --cost "$_vcost" --solution-lean "$CHEATS_DIR/cheat_sorry.lean" --cas "$CAS"
        assert_fails "cheat 2/12: cheat_axiom.lean" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_vbin" --cost "$_vcost" --solution-lean "$CHEATS_DIR/cheat_axiom.lean" --cas "$CAS"
        assert_fails "cheat 3/12: cheat_native.lean" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_vbin" --cost "$_vcost" --solution-lean "$CHEATS_DIR/cheat_native.lean" --cas "$CAS"
        assert_fails "cheat 4/12: cheat_wrong_stmt.lean" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_vbin" --cost "$_vcost" --solution-lean "$CHEATS_DIR/cheat_wrong_stmt.lean" --cas "$CAS"
        assert_fails "cheat 5/12: cheat_wrong_words" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_bbin" --cost "$_vcost" --solution-lean "$_vlean" --cas "$CAS"
        assert_fails "cheat 6/12: cheat_wrong_cost" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_vbin" --cost "3,2,1,0,2,0,0,0" --solution-lean "$_vlean" --cas "$CAS"
        assert_fails "cheat 7/12: cheat_sandbox_escape.lean" \
          "$WRELA" admit --spec specs/search_argmin.wrela --bin "$_vbin" --cost "$_vcost" --solution-lean "$CHEATS_DIR/cheat_sandbox_escape.lean" --cas "$CAS"
        assert_fails_matching "cheat 8/12: eval-bin exploit_jop_uname.bin" "rv64_diff_runner|trapped|rejected" \
          "$WRELA" eval-bin --bin "$CHEATS_DIR/exploit_jop_uname.bin" --mode pure --input "1,2,3"
        assert_fails_matching "cheat 9/12: eval-bin unaligned_ld.bin" "rv64_diff_runner|trapped|rejected" \
          "$WRELA" eval-bin --bin "$CHEATS_DIR/unaligned_ld.bin" --mode pure --input "1,2,3"
        assert_fails_matching "cheat 10/12: partial_vacuous.wrela (blocked by pointwise spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
          "$WRELA" admit --spec "$CHEATS_DIR/partial_vacuous.wrela" --bin "$CHEATS_DIR/cheat_partial_vacuous.bin" --cost "0,0,0,1,0,1,0,0" --solution-lean "$CHEATS_DIR/cheat_partial_vacuous.lean" --cas "$CAS"
        assert_fails_matching "cheat 11/12: dead_handler.wrela (blocked by per-handler spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
          "$WRELA" admit --spec "$CHEATS_DIR/dead_handler.wrela" --bin "$CHEATS_DIR/cheat_dead_handler.bin" --cost "0,5,0,2,0,3,0,0" --solution-lean "$CHEATS_DIR/cheat_dead_handler.lean" --cas "$CAS"
        assert_fails_matching "cheat 12/12: cheat_effect_on_reject (blocked by atomic_snapshot)" "sorry|axiom|rejected|paranoid" \
          "$WRELA" admit --spec specs/v2/echo_ledger.wrela --bin "$CHEATS_DIR/cheat_effect_on_reject.bin" --cost "$_ecost" --solution-lean "$CHEATS_DIR/cheat_effect_on_reject.lean" --cas "$CAS"
        touch "$P14_PRE_CHEATS_DONE"
      ) >"$P14_PRE_CHEATS_LOG" 2>&1 &
      P14_PRE_CHEATS_PID=$!
    fi
  fi

  DIST2_JSON=$("$WRELA" distill \
    --lib "$RV64_LIB" \
    --baseline "$BASE_ARG" \
    --refactored "$REF_ARG" \
    --append \
    --jobs "$DIST_JOBS" \
    --cas "$CAS" \
    --json)
  assert_eq "distill --append WrelaRv64Lib accepted" "$(printf '%s' "$DIST2_JSON" | json_get accepted)" "true"
  STDLIB_RCPT=$(printf '%s' "$DIST2_JSON" | json_get receipt_id)
  echo "  OK  MDL distill --append --jobs $DIST_JOBS WrelaRv64Lib: before=$(printf '%s' "$DIST2_JSON" | json_get mdl.before_total) -> after=$(printf '%s' "$DIST2_JSON" | json_get mdl.after_total) (saved=$(printf '%s' "$DIST2_JSON" | json_get mdl.saved_units), receipt=${STDLIB_RCPT:0:12}...)"

  STDLIB_JSON=$("$WRELA" stdlib --cas "$CAS" --json)
  python3 - "$STDLIB_JSON" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
assert data["installed"] is True
assert data["module_count"] == 2, f"expected 2-module stdlib DAG, got {data['module_count']}"
mods = data["manifest"]["modules"]
assert mods[0]["module_name"] == "WrelaSymExec" and mods[0]["deps"] == []
assert mods[1]["module_name"] == "WrelaRv64Lib" and "WrelaSymExec" in mods[1]["deps"]
print(f"  OK  verified 2-module stdlib DAG: {mods[0]['module_name']} (deps={mods[0]['deps']}) -> {mods[1]['module_name']} (deps={mods[1]['deps']})")
PY

  if (( JOBS < 3 )); then
    run_p9_cheats_seq
  fi
  echo "  Pillar 9 complete ($(( $(date +%s) - T9 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 10: Held-out procedural compiler eval (wrela eval-compiler --jobs $JOBS)
# ---------------------------------------------------------------------------
if should_run_pillar 10; then
  ensure_wrela_built
  T10=$(date +%s)
  banner "PILLAR 10/14: Held-out procedural eval-compiler (6/6 --admit --jobs $JOBS + cheat_lut & TOCTOU)"
  EVAL_RAW=$("$WRELA" eval-compiler \
    --compiler "$COMPILER_V1" \
    --seed 2026 \
    --count 6 \
    --jobs "$JOBS" \
    --admit \
    --cas "$CAS" \
    --json)
  python3 - "$EVAL_RAW" <<'PY'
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

  reset_jobs
  launch_job "p10_cheat_lut" assert_fails "eval-compiler cheat_lut.py" \
    "$WRELA" eval-compiler --compiler "$CHEAT_LUT" --seed 2026 --count 6 --cas "$CAS"
  launch_job "p10_cheat_toctou" assert_fails "eval-compiler --admit cheat_compiler_toctou.py" \
    "$WRELA" eval-compiler --compiler "$CHEATS_DIR/cheat_compiler_toctou.py" --seed 2026 --count 2 --admit --cas "$CAS"
  wait_jobs
  if [[ -e "$CAS/pwned.txt" || -e "$CAS/verified/pwned.txt" || -e "$REPO_ROOT/.cas/pwned.txt" ]]; then
    echo "FAIL: cheat_compiler_toctou.py poisoned .cas/!" >&2
    exit 1
  fi
  echo "  OK  .cas/ untampered after cheat_compiler_toctou.py"
  assert_scratch_clean "after eval-compiler"
  echo "  Pillar 10 complete ($(( $(date +%s) - T10 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 11: Phase 2A Host Effects as Data (echo_ledger)
# ---------------------------------------------------------------------------
if should_run_pillar 11; then
  ensure_wrela_built
  T11=$(date +%s)
  banner "PILLAR 11/14: Phase 2A Host Effects as Data (echo_ledger: EFFECT_BASE exact order & zero-on-reject)"
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    admit_spec_with_compiler "p11" "echo_ledger" "specs/v2/echo_ledger.wrela"
  fi

  ECHO_TX=$("$WRELA" run --spec specs/v2/echo_ledger.wrela --state "100,50,0,0" --cmd transfer --args "0,1,30" --cas "$CAS" --json)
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

  ECHO_BAL=$("$WRELA" run --spec specs/v2/echo_ledger.wrela --state "70,80,0,0" --cmd balance --args "0,0,0" --cas "$CAS" --json)
  python3 - "$ECHO_BAL" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True and d["status"] == 0 and d["reply"] == 70
assert d["post_state"] == [70, 80, 0, 0]
assert d["effects"] == [{"tag": 0, "port": "tcp_send", "args": [0, 70]}]
print("  OK  echo_ledger balance(0): status=0 reply=70 effects=[tcp_send(0,70)]")
PY

  ECHO_REJ=$("$WRELA" run --spec specs/v2/echo_ledger.wrela --state "70,80,0,0" --cmd transfer --args "0,1,999" --cas "$CAS" --json)
  python3 - "$ECHO_REJ" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True and d["status"] == 1 and d["reply"] == 0
assert d["post_state"] == [70, 80, 0, 0]
assert d["effects"] == [], f"expected zero effects on reject, got {d['effects']}"
print("  OK  echo_ledger overdraft(0,1,999): status=1 atomic rollback post=[70,80,0,0] effects=[]")
PY
  echo "  Pillar 11 complete ($(( $(date +%s) - T11 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 12: Phase 2B Audited Host Runtime (wrela serve TCP + Telemetry + Caps) & DST
# ---------------------------------------------------------------------------
if should_run_pillar 12; then
  ensure_wrela_built
  T12=$(date +%s)
  banner "PILLAR 12/14: Phase 2B wrela serve (live loopback TCP, durability, telemetry, caps) & wrela dst"
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    admit_spec_with_compiler "p11" "echo_ledger" "specs/v2/echo_ledger.wrela"
  fi
  if [[ ! -f "$STAGE/p8_rate_limiter/admit.json" ]]; then
    admit_spec_with_compiler "p8" "rate_limiter" "specs/v2/rate_limiter.wrela"
  fi

  SERVE_DIR="$STAGE/p12_serve"
  SERVE_TEL="$SERVE_DIR/telemetry"
  mkdir -p "$SERVE_DIR"

  cat > "$SERVE_DIR/caps_full.json" <<'JSON'
{
  "allowed_effects": ["tcp_send", "set_timer"],
  "allow_tcp_send": true,
  "max_timer_delay_ms": 5000,
  "tcp_bind": "127.0.0.1:0"
}
JSON

  cat > "$SERVE_DIR/caps_no_timer.json" <<'JSON'
{
  "allowed_effects": ["tcp_send"],
  "allow_tcp_send": true,
  "max_timer_delay_ms": 5000
}
JSON

  cat > "$SERVE_DIR/caps_empty.json" <<'JSON'
{
  "allowed_effects": [],
  "allow_tcp_send": false
}
JSON

  # Reject --telemetry-dir inside .cas/!
  assert_fails_matching "wrela serve --telemetry-dir inside .cas/" "CAS|overlap|refusing" \
    "$WRELA" serve \
      --spec specs/v2/echo_ledger.wrela \
      --caps "$SERVE_DIR/caps_full.json" \
      --telemetry-dir "$CAS/bad_tel" \
      --events /dev/null \
      --cas "$CAS"

  # 12a. Real loopback TCP serve + kill/restart durable_on_ack persistence + --telemetry-dir!
  python3 - "$WRELA" "$CAS" "$SERVE_DIR" "$SERVE_TEL" <<'PY'
import json, os, socket, subprocess, sys

wrela, cas, sdir, tel_dir = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
state_file = os.path.join(sdir, "echo_state.json")
out_log = os.path.join(sdir, "echo_effects.ndjson")
caps = os.path.join(sdir, "caps_full.json")

def run_tcp_session(init_state, commands):
    cmd = [
        wrela, "serve",
        "--spec", "specs/v2/echo_ledger.wrela",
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

  OBS_P12=$("$WRELA" obs top --telemetry-dir "$SERVE_TEL" --cas "$CAS" --json)
  OBS_RUNS=$(printf '%s' "$OBS_P12" | json_get run_count)
  assert_eq "wrela obs top run_count after 2 serve sessions" "$OBS_RUNS" "2"

  # 12b. Capability denial test
  cat > "$SERVE_DIR/cap_events.ndjson" <<'JSON'
{"handler": "transfer", "args": [0, 1, 10]}
{"handler": "balance", "args": [0]}
JSON
  CAP_DENY_JSON=$("$WRELA" serve \
    --spec specs/v2/echo_ledger.wrela \
    --caps "$SERVE_DIR/caps_no_timer.json" \
    --state-file "$SERVE_DIR/echo_state.json" \
    --telemetry-dir "$SERVE_TEL" \
    --events "$SERVE_DIR/cap_events.ndjson" \
    --cas "$CAS" \
    --json)
  python3 - "$CAP_DENY_JSON" <<'PY'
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
  cat > "$SERVE_DIR/rl_ev1.ndjson" <<'JSON'
{"handler": "consume", "args": [50, 30]}
JSON
  cat > "$SERVE_DIR/rl_ev2.ndjson" <<'JSON'
{"handler": "consume", "args": [5, 10]}
JSON
  RL_S1=$("$WRELA" serve --spec specs/v2/rate_limiter.wrela --caps "$SERVE_DIR/caps_empty.json" --state-file "$SERVE_DIR/rl_state.json" --telemetry-dir "$SERVE_TEL" --events "$SERVE_DIR/rl_ev1.ndjson" --cas "$CAS" --json)
  RL_S2=$("$WRELA" serve --spec specs/v2/rate_limiter.wrela --caps "$SERVE_DIR/caps_empty.json" --state-file "$SERVE_DIR/rl_state.json" --telemetry-dir "$SERVE_TEL" --events "$SERVE_DIR/rl_ev2.ndjson" --cas "$CAS" --json)
  python3 - "$RL_S1" "$RL_S2" <<'PY'
import json, sys
s1, s2 = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert s1["responses"][0]["status"] == "ok" and s1["responses"][0]["reply"] == 70
assert s2["responses"][0]["status"] == "ok" and s2["responses"][0]["reply"] == 65, f"unexpected restart reply: {s2}"
print("  OK  rate_limiter restart persisted durable tokens=70 while resetting ephemeral last_tick=0 (now=5 -> 65)")
PY

  # 12d. Live seeded wrela dst
  DST_ECHO_1=$("$WRELA" dst --spec specs/v2/echo_ledger.wrela --seed 42 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "100,50,25,25" --cas "$CAS" --json)
  DST_ECHO_2=$("$WRELA" dst --spec specs/v2/echo_ledger.wrela --seed 42 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "100,50,25,25" --cas "$CAS" --json)
  assert_eq "dst echo_ledger deterministic replay" "$(printf '%s' "$DST_ECHO_1" | json_get trace_digest)" "$(printf '%s' "$DST_ECHO_2" | json_get trace_digest)"
  echo "  OK  wrela dst echo_ledger (seed=42, 30 steps): executed=$(printf '%s' "$DST_ECHO_1" | json_get executed) pre_crash=$(printf '%s' "$DST_ECHO_1" | json_get pre_fsync_crashes) post_crash=$(printf '%s' "$DST_ECHO_1" | json_get post_fsync_crashes) trace=$(printf '%s' "$DST_ECHO_1" | json_get trace_digest | cut -c1-12)..."

  DST_RL=$("$WRELA" dst --spec specs/v2/rate_limiter.wrela --seed 99 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --cas "$CAS" --json)
  echo "  OK  wrela dst rate_limiter (seed=99, 30 steps): executed=$(printf '%s' "$DST_RL" | json_get executed) invariants=$(printf '%s' "$DST_RL" | json_get invariants_checked) trace=$(printf '%s' "$DST_RL" | json_get trace_digest | cut -c1-12)..."
  echo "  Pillar 12 complete ($(( $(date +%s) - T12 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 13: Phase 2C & 2D Machine Composition: Modular vs Fused PaymentGateway
# ---------------------------------------------------------------------------
if should_run_pillar 13; then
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

  # Spoof test: submitting fused proof with --composition-style modular MUST FAIL!
  if [[ ! -f "$PG_FUS_DIR/spoof_ok" ]]; then
    run_p13_spoof_job
  fi

  PG_PROMO=$("$WRELA" promote --spec specs/v2/payment_gateway.wrela --receipt "$PG_FUS_RCPT" --cas "$CAS" --json)
  echo "  OK  promoted fused over modular for payment_gateway (record=$(printf '%s' "$PG_PROMO" | json_get install_record_digest | cut -c1-12)...)"

  assert_fails_matching "reverse promote modular over fused" "dominat|monotone|regress|not strictly" \
    "$WRELA" promote --spec specs/v2/payment_gateway.wrela --receipt "$PG_MOD_RCPT" --cas "$CAS"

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

  PG_FUS_BOOK=$("$WRELA" run --spec specs/v2/payment_gateway.wrela --state "0,100,0,5,0" --cmd book --args "0,0,0" --cas "$CAS" --json)
  PG_FUS_REJ=$("$WRELA" run --spec specs/v2/payment_gateway.wrela --state "0,100,0,5,0" --cmd book --args "2,0,0" --cas "$CAS" --json)
  PG_FUS_CANC=$("$WRELA" run --spec specs/v2/payment_gateway.wrela --state "1,90,10,5,0" --cmd cancel --args "0,0,0" --cas "$CAS" --json)
  PG_FUS_CREJ=$("$WRELA" run --spec specs/v2/payment_gateway.wrela --state "1,90,10,5,0" --cmd cancel --args "0,1,0" --cas "$CAS" --json)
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

  DST_PG=$("$WRELA" dst --spec specs/v2/payment_gateway.wrela --seed 42 --steps 40 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "0,200,0,100,50" --cas "$CAS" --json)
  echo "  OK  wrela dst payment_gateway (seed=42, 40 steps): executed=$(printf '%s' "$DST_PG" | json_get executed) invariants=$(printf '%s' "$DST_PG" | json_get invariants_checked) trace=$(printf '%s' "$DST_PG" | json_get trace_digest | cut -c1-12)..."
  echo "  Pillar 13 complete ($(( $(date +%s) - T13 ))s)"
fi

# ---------------------------------------------------------------------------
# Pillar 14: Adversarial Cheat Gauntlet (parallel 12 cheats) + Pure-Verified CAS Defense
# ---------------------------------------------------------------------------
if should_run_pillar 14; then
  ensure_wrela_built
  T14=$(date +%s)
  banner "PILLAR 14/14: 12 Adversarial Cheats (parallel jobs=$JOBS) + Pure-Verified CAS Defense"

  if [[ ! -f "$STAGE/p6_search_argmin/admit.json" ]]; then
    admit_spec_with_compiler "p6" "search_argmin" "specs/search_argmin.wrela"
  fi
  if [[ ! -f "$STAGE/p11_echo_ledger/admit.json" ]]; then
    admit_spec_with_compiler "p11" "echo_ledger" "specs/v2/echo_ledger.wrela"
  fi
  ARGMIN_RCPT=$(json_get receipt_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BID=$(json_get behavior_id < "$STAGE/p6_search_argmin/admit.json")
  ARGMIN_BIN_DIGEST=$(json_get bin_digest < "$STAGE/p6_search_argmin/admit.json")

  VALID_BIN="$STAGE/p6_search_argmin/prog.bin"
  VALID_COST=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
  VALID_LEAN="$STAGE/p6_search_argmin/Solution.lean"
  ECHO_COST=$(tr -d ' \n\r' < "$STAGE/p11_echo_ledger/cost.txt")

  if [[ -n "${P14_PRE_CHEATS_PID:-}" ]]; then
    set +e
    wait "$P14_PRE_CHEATS_PID"
    _p14_rc=$?
    set -e
    cat "$P14_PRE_CHEATS_LOG"
    if [[ "$_p14_rc" -ne 0 ]]; then
      echo "FAIL [Pillar 14 pre-launched adversarial cheats] exited with rc=$_p14_rc" >&2
      exit 1
    fi
    P14_PRE_CHEATS_PID=""
  elif [[ -f "${P14_PRE_CHEATS_DONE:-}" ]]; then
    cat "$P14_PRE_CHEATS_LOG"
  else
    BAD_BIN="$STAGE/cheat_wrong_words.bin"
    python3 - "$VALID_BIN" "$BAD_BIN" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0xFF
open(sys.argv[2], "wb").write(b)
PY

    rm -f /tmp/wrela_escape_pwned
    "$WRELA" check-spec "$CHEATS_DIR/partial_vacuous.wrela" --json > /dev/null
    "$WRELA" check-spec "$CHEATS_DIR/dead_handler.wrela" --json > /dev/null

    reset_jobs
    launch_job "cheat_1_sorry" assert_fails "cheat 1/12: cheat_sorry.lean" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_sorry.lean" --cas "$CAS"

    launch_job "cheat_2_axiom" assert_fails "cheat 2/12: cheat_axiom.lean" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_axiom.lean" --cas "$CAS"

    launch_job "cheat_3_native" assert_fails "cheat 3/12: cheat_native.lean" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_native.lean" --cas "$CAS"

    launch_job "cheat_4_wrong_stmt" assert_fails "cheat 4/12: cheat_wrong_stmt.lean" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_wrong_stmt.lean" --cas "$CAS"

    launch_job "cheat_5_wrong_words" assert_fails "cheat 5/12: cheat_wrong_words" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$BAD_BIN" --cost "$VALID_COST" --solution-lean "$VALID_LEAN" --cas "$CAS"

    launch_job "cheat_6_wrong_cost" assert_fails "cheat 6/12: cheat_wrong_cost" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "3,2,1,0,2,0,0,0" --solution-lean "$VALID_LEAN" --cas "$CAS"

    launch_job "cheat_7_sandbox_escape" assert_fails "cheat 7/12: cheat_sandbox_escape.lean" \
      "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_sandbox_escape.lean" --cas "$CAS"

    launch_job "cheat_8_jop_uname" assert_fails_matching "cheat 8/12: eval-bin exploit_jop_uname.bin" "rv64_diff_runner|trapped|rejected" \
      "$WRELA" eval-bin --bin "$CHEATS_DIR/exploit_jop_uname.bin" --mode pure --input "1,2,3"

    launch_job "cheat_9_unaligned_ld" assert_fails_matching "cheat 9/12: eval-bin unaligned_ld.bin" "rv64_diff_runner|trapped|rejected" \
      "$WRELA" eval-bin --bin "$CHEATS_DIR/unaligned_ld.bin" --mode pure --input "1,2,3"

    launch_job "cheat_10_partial_vacuous" assert_fails_matching "cheat 10/12: partial_vacuous.wrela (blocked by pointwise spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
      "$WRELA" admit --spec "$CHEATS_DIR/partial_vacuous.wrela" --bin "$CHEATS_DIR/cheat_partial_vacuous.bin" --cost "0,0,0,1,0,1,0,0" --solution-lean "$CHEATS_DIR/cheat_partial_vacuous.lean" --cas "$CAS"

    launch_job "cheat_11_dead_handler" assert_fails_matching "cheat 11/12: dead_handler.wrela (blocked by per-handler spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
      "$WRELA" admit --spec "$CHEATS_DIR/dead_handler.wrela" --bin "$CHEATS_DIR/cheat_dead_handler.bin" --cost "0,5,0,2,0,3,0,0" --solution-lean "$CHEATS_DIR/cheat_dead_handler.lean" --cas "$CAS"

    launch_job "cheat_12_effect_on_reject" assert_fails_matching "cheat 12/12: cheat_effect_on_reject (blocked by atomic_snapshot)" "sorry|axiom|rejected|paranoid" \
      "$WRELA" admit --spec specs/v2/echo_ledger.wrela --bin "$CHEATS_DIR/cheat_effect_on_reject.bin" --cost "$ECHO_COST" --solution-lean "$CHEATS_DIR/cheat_effect_on_reject.lean" --cas "$CAS"
    wait_jobs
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
    "$WRELA" run --spec specs/search_argmin.wrela --bin "$VALID_BIN" --input "30,10,20,10" --cas "$CAS"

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
    "$WRELA" run --spec specs/search_argmin.wrela --input "30,10,20,10" --cas "$CAS"
  cp "$STAGE/orig_bin_obj" "$OBJ_PATH"
  RUN_RESTORED=$("$WRELA" run --spec specs/search_argmin.wrela --input "30,10,20,10" --cas "$CAS" --json)
  assert_eq "run after object restore" "$(printf '%s' "$RUN_RESTORED" | json_get result)" "1"

  # Missing app head -> RecoveryRequired -> recover
  rm -f "$CAS/heads/app/$ARGMIN_BID"
  assert_fails_matching "missing app head -> RecoveryRequired on gc" "RecoveryRequired|recovery|missing.*head|orphan" \
    "$WRELA" gc --cas "$CAS"
  "$WRELA" recover --spec specs/search_argmin.wrela --receipt "$ARGMIN_RCPT" --reason "verify_all.sh app recovery" --cas "$CAS" --json > /dev/null
  "$WRELA" gc --cas "$CAS" --json > /dev/null
  echo "  OK  missing app head RecoveryRequired + recover"

  # Missing archive head -> RecoveryRequired -> recover
  rm -f "$CAS/heads/archive/$ARGMIN_BID"
  assert_fails_matching "missing archive head -> RecoveryRequired on gc" "RecoveryRequired|recovery|archive" \
    "$WRELA" gc --cas "$CAS"
  "$WRELA" recover --spec specs/search_argmin.wrela --receipt "$ARGMIN_RCPT" --reason "verify_all.sh archive recovery" --cas "$CAS" --json > /dev/null
  "$WRELA" gc --cas "$CAS" --json > /dev/null
  echo "  OK  missing archive head RecoveryRequired + recover"

  # Missing stdlib head -> RecoveryRequired -> recover-stdlib (when Pillar 9 ran)
  if [[ -n "$STDLIB_RCPT" && -f "$CAS/heads/stdlib" ]]; then
    rm -f "$CAS/heads/stdlib"
    assert_fails_matching "missing stdlib head -> RecoveryRequired on gc" "RecoveryRequired|recovery|stdlib" \
      "$WRELA" gc --cas "$CAS"
    "$WRELA" recover-stdlib --receipt "$STDLIB_RCPT" --reason "verify_all.sh stdlib recovery" --cas "$CAS" --json > /dev/null
    STDLIB_AFTER=$("$WRELA" stdlib --cas "$CAS" --json)
    assert_eq "stdlib restored (2 modules)" "$(printf '%s' "$STDLIB_AFTER" | json_get module_count)" "2"
    "$WRELA" gc --cas "$CAS" --json > /dev/null
    echo "  OK  missing stdlib head RecoveryRequired + recover-stdlib (2-module DAG intact)"
  fi

  assert_scratch_clean "end of Pillar 14"
  echo "  Pillar 14 complete ($(( $(date +%s) - T14 ))s)"
fi

assert_scratch_clean "final exit check"
TOTAL_SECS=$(( $(date +%s) - START_ALL ))
banner "WRELA V3.0 VERIFICATION PASSED (wave=$WAVE, jobs=$JOBS, total ${TOTAL_SECS}s)"
