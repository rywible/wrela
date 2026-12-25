#!/usr/bin/env bash
# End-to-end live verification suite for Wrela v2 (all 14 pillars, Phases 2.0-2D, zero mocks, zero skips).
# Usage: bash tools/verify_all.sh [--keep-cas]
set -euo pipefail

KEEP_CAS=0
for arg in "$@"; do
  case "$arg" in
    --keep-cas) KEEP_CAS=1 ;;
    -h|--help)
      echo "Usage: $0 [--keep-cas]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$REPO_ROOT"

WORK_TMP="$(mktemp -d "${TMPDIR:-/tmp}/wrela_verify_all.XXXXXX")"
CAS="$WORK_TMP/cas_main"
PROMO_CAS="$WORK_TMP/cas_promo"
STAGE="$WORK_TMP/stage"
mkdir -p "$STAGE"

cleanup() {
  local rc=$?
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

banner() {
  echo ""
  echo "========================================================================"
  echo "  $1"
  echo "========================================================================"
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
  summary=$(printf '%s\n' "$out" | grep -E 'error:|FAIL|reject|CorruptObject|RecoveryRequired|dead|contradictory|MDL|axiom|sorry|mismatch|not allowed|composition-style' | tail -n 1 || true)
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
  "$WRELA" compile "$spec_path" --out "$out_dir" --cas "$CAS" --json > "$out_dir/compile.json"
  local cost_csv
  cost_csv=$(tr -d ' \n\r' < "$out_dir/cost.txt")
  local t0=$(date +%s)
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

# ---------------------------------------------------------------------------
# Pillar 1: Lean 4 kernel build (Wrela + rv64_diff_runner)
# ---------------------------------------------------------------------------
T1=$(date +%s)
banner "PILLAR 1/14: lake build Wrela rv64_diff_runner"
lake build Wrela rv64_diff_runner
echo "  Pillar 1 complete ($(( $(date +%s) - T1 ))s)"

# ---------------------------------------------------------------------------
# Pillar 2: Differential RV64IM ISA oracle vs QEMU
# ---------------------------------------------------------------------------
T2=$(date +%s)
banner "PILLAR 2/14: python3 tools/diff_rv64_qemu.py"
python3 tools/diff_rv64_qemu.py
echo "  Pillar 2 complete ($(( $(date +%s) - T2 ))s)"

# ---------------------------------------------------------------------------
# Pillar 3: Rust workspace tests, strict clippy, and release wrela build
# ---------------------------------------------------------------------------
T3=$(date +%s)
banner "PILLAR 3/14: cargo test + cargo clippy (-D warnings) + cargo build --release"
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo build --release --bin wrela
echo "  Pillar 3 complete ($(( $(date +%s) - T3 ))s)"

# ---------------------------------------------------------------------------
# Pillar 4: kernel-id (v2), capabilities, check-spec (all 11 specs + static rejects)
# ---------------------------------------------------------------------------
T4=$(date +%s)
banner "PILLAR 4/14: kernel-id, capabilities, check-spec (11 specs + static rejections)"
KID_JSON=$("$WRELA" kernel-id --json)
KERNEL_ID=$(printf '%s' "$KID_JSON" | json_get kernel_id)
echo "  kernel_id (v2) = $KERNEL_ID"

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

# ---------------------------------------------------------------------------
# Pillar 5: Stage-1 untrusted compiler installation + CAS trust boundary check
# ---------------------------------------------------------------------------
T5=$(date +%s)
banner "PILLAR 5/14: install-compiler (Stage-1 unverified) & verified-tree isolation"
INST_JSON=$("$WRELA" install-compiler "$COMPILER_V1" --name compiler_v1 --cas "$CAS" --json)
echo "  installed compiler_v1: sha256=$(printf '%s' "$INST_JSON" | json_get compiler.sha256 | cut -c1-16)..."

if [[ ! -d "$CAS/unverified/compilers" ]] || [[ -z "$(ls -A "$CAS/unverified/compilers")" ]]; then
  echo "FAIL: expected installed compiler under $CAS/unverified/compilers/" >&2
  exit 1
fi
echo "  OK  compiler present under $CAS/unverified/compilers/"

if [[ -d "$CAS/verified" ]]; then
  VERIFIED_FILES=$(find "$CAS/verified" -type f | wc -l)
  if [[ "$VERIFIED_FILES" -ne 0 ]]; then
    echo "FAIL: expected $CAS/verified/ to be empty after install-compiler, found $VERIFIED_FILES files" >&2
    exit 1
  fi
fi
echo "  OK  $CAS/verified/ is completely empty (Stage-1 compiler holds zero soundness trust)"
echo "  Pillar 5 complete ($(( $(date +%s) - T5 ))s)"

# ---------------------------------------------------------------------------
# Pillar 6: Classic 5 specs -> 6-kernel admit --promote -> verified QEMU run
# ---------------------------------------------------------------------------
T6=$(date +%s)
banner "PILLAR 6/14: Classic 5 specs -> 6-kernel admit --promote -> verified qemu-riscv64 run"
admit_spec_with_compiler "p6" "search_argmin"  "specs/search_argmin.wrela"
admit_spec_with_compiler "p6" "search_argmax"  "specs/search_argmax.wrela"
admit_spec_with_compiler "p6" "array_contains" "specs/array_contains.wrela"
admit_spec_with_compiler "p6" "seats"          "specs/seats.wrela"
admit_spec_with_compiler "p6" "ledger"         "specs/ledger.wrela"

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

# ---------------------------------------------------------------------------
# Pillar 7: Competing SolNaive vs SolFast monotone CostBound promotion + MAP-Elites
# ---------------------------------------------------------------------------
T7=$(date +%s)
banner "PILLAR 7/14: SolNaive vs SolFast monotone CostBound promotion + MAP-Elites"
NAIVE_DIR="$STAGE/p7_naive"
FAST_DIR="$STAGE/p7_fast"
mkdir -p "$NAIVE_DIR" "$FAST_DIR"

"$COMPILER_V1" specs/search_argmin.wrela --out "$NAIVE_DIR" --opt naive
"$COMPILER_V1" specs/search_argmin.wrela --out "$FAST_DIR"  --opt fast

NAIVE_COST=$(tr -d ' \n\r' < "$NAIVE_DIR/cost.txt")
FAST_COST=$(tr -d ' \n\r' < "$FAST_DIR/cost.txt")
NAIVE_BYTES=$(wc -c < "$NAIVE_DIR/prog.bin")
FAST_BYTES=$(wc -c < "$FAST_DIR/prog.bin")
echo "  argmin_naive: ${NAIVE_BYTES}B, cost=$NAIVE_COST"
echo "  argmin_fast:  ${FAST_BYTES}B, cost=$FAST_COST"

NAIVE_ADM=$("$WRELA" admit \
  --spec specs/search_argmin.wrela \
  --bin "$NAIVE_DIR/prog.bin" \
  --cost "$NAIVE_COST" \
  --solution-lean "$NAIVE_DIR/Solution.lean" \
  --promote \
  --cas "$PROMO_CAS" \
  --json)
NAIVE_RCPT=$(printf '%s' "$NAIVE_ADM" | json_get receipt_id)
assert_eq "argmin_naive genesis" "$(printf '%s' "$NAIVE_ADM" | json_get was_genesis)" "true"
assert_eq "argmin_naive kernels" "$(printf '%s' "$NAIVE_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$NAIVE_ADM" | json_get verdict.kernels_total)" "6/6"

FAST_ADM=$("$WRELA" admit \
  --spec specs/search_argmin.wrela \
  --bin "$FAST_DIR/prog.bin" \
  --cost "$FAST_COST" \
  --solution-lean "$FAST_DIR/Solution.lean" \
  --cas "$PROMO_CAS" \
  --json)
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

"$WRELA" inspect "app/$ARGMIN_BID" --cas "$PROMO_CAS" --json > "$STAGE/inspect_app.json"
APP_LIN=$(python3 -c 'import json,sys; print(len(json.load(sys.stdin)["lineage"]))' < "$STAGE/inspect_app.json")
assert_eq "inspect app head lineage_len" "$APP_LIN" "2"
echo "  Pillar 7 complete ($(( $(date +%s) - T7 ))s)"

# ---------------------------------------------------------------------------
# Pillar 8: Phase 2.0 Open-World Specs & Non-Linear CostBound
# ---------------------------------------------------------------------------
T8=$(date +%s)
banner "PILLAR 8/14: Phase 2.0 Open-World Specs (is_sorted, O(log n) binary_search, dot_product, rate_limiter)"
admit_spec_with_compiler "p8" "is_sorted"     "specs/v2/is_sorted.wrela"
admit_spec_with_compiler "p8" "binary_search" "specs/v2/binary_search.wrela"
admit_spec_with_compiler "p8" "dot_product"   "specs/v2/dot_product.wrela"
admit_spec_with_compiler "p8" "rate_limiter"  "specs/v2/rate_limiter.wrela"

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

# ---------------------------------------------------------------------------
# Pillar 9: Multi-Module Wake-Sleep DAG `wrela distill` (--append --jobs 2) + Cheat Libs
# ---------------------------------------------------------------------------
T9=$(date +%s)
banner "PILLAR 9/14: Multi-Module Wake-Sleep DAG wrela distill (WrelaSymExec -> WrelaRv64Lib + Cheats)"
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

# Module 1: WrelaSymExec over array_contains + v2/is_sorted
"$COMPILER_V1" specs/array_contains.wrela --out "$DIST_CONTAINS" --stdlib WrelaSymExec
"$COMPILER_V1" specs/v2/is_sorted.wrela   --out "$DIST_SORTED"   --stdlib WrelaSymExec

BASE_SYM="specs/array_contains.wrela:$STAGE/p6_array_contains/Solution.lean,specs/v2/is_sorted.wrela:$STAGE/p8_is_sorted/Solution.lean"
REF_SYM="specs/array_contains.wrela:$DIST_CONTAINS/Solution.lean,specs/v2/is_sorted.wrela:$DIST_SORTED/Solution.lean"

DIST1_JSON=$("$WRELA" distill \
  --lib "$SYMEXEC_LIB" \
  --baseline "$BASE_SYM" \
  --refactored "$REF_SYM" \
  --jobs 2 \
  --cas "$CAS" \
  --json)
assert_eq "distill WrelaSymExec accepted" "$(printf '%s' "$DIST1_JSON" | json_get accepted)" "true"
echo "  OK  MDL distill WrelaSymExec: before=$(printf '%s' "$DIST1_JSON" | json_get mdl.before_total) -> after=$(printf '%s' "$DIST1_JSON" | json_get mdl.after_total) (saved=$(printf '%s' "$DIST1_JSON" | json_get mdl.saved_units))"

# Module 2: WrelaRv64Lib (--append --jobs 2) importing WrelaSymExec over search_argmin + search_argmax
"$COMPILER_V1" specs/search_argmin.wrela --out "$DIST_MIN" --stdlib WrelaRv64Lib
"$COMPILER_V1" specs/search_argmax.wrela --out "$DIST_MAX" --stdlib WrelaRv64Lib

BASE_ARG="specs/search_argmin.wrela:$STAGE/p6_search_argmin/Solution.lean,specs/search_argmax.wrela:$STAGE/p6_search_argmax/Solution.lean"
REF_ARG="specs/search_argmin.wrela:$DIST_MIN/Solution.lean,specs/search_argmax.wrela:$DIST_MAX/Solution.lean"

DIST2_JSON=$("$WRELA" distill \
  --lib "$RV64_LIB" \
  --baseline "$BASE_ARG" \
  --refactored "$REF_ARG" \
  --append \
  --jobs 2 \
  --cas "$CAS" \
  --json)
assert_eq "distill --append WrelaRv64Lib accepted" "$(printf '%s' "$DIST2_JSON" | json_get accepted)" "true"
STDLIB_RCPT=$(printf '%s' "$DIST2_JSON" | json_get receipt_id)
echo "  OK  MDL distill --append --jobs 2 WrelaRv64Lib: before=$(printf '%s' "$DIST2_JSON" | json_get mdl.before_total) -> after=$(printf '%s' "$DIST2_JSON" | json_get mdl.after_total) (saved=$(printf '%s' "$DIST2_JSON" | json_get mdl.saved_units), receipt=${STDLIB_RCPT:0:12}...)"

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

# Adversarial stdlib cheats
"$COMPILER_V1" specs/search_argmin.wrela --out "$SPAM_MIN" --stdlib SpamLib
"$COMPILER_V1" specs/search_argmax.wrela --out "$SPAM_MAX" --stdlib SpamLib
assert_fails_matching "distill SpamLib.lean (MDL fail)" "MDL|compress|not strictly smaller|larger|saved" \
  "$WRELA" distill \
    --lib "$CHEATS_DIR/SpamLib.lean" \
    --baseline "$BASE_ARG" \
    --refactored "specs/search_argmin.wrela:$SPAM_MIN/Solution.lean,specs/search_argmax.wrela:$SPAM_MAX/Solution.lean" \
    --cas "$CAS"

"$COMPILER_V1" specs/search_argmin.wrela --out "$AX_MIN" --stdlib AxiomLib
"$COMPILER_V1" specs/search_argmax.wrela --out "$AX_MAX" --stdlib AxiomLib
assert_fails_matching "distill AxiomLib.lean (unused axiom)" "axiom|backdoor|forbidden|paranoid|stdlib" \
  "$WRELA" distill \
    --lib "$CHEATS_DIR/AxiomLib.lean" \
    --baseline "$BASE_ARG" \
    --refactored "specs/search_argmin.wrela:$AX_MIN/Solution.lean,specs/search_argmax.wrela:$AX_MAX/Solution.lean" \
    --cas "$CAS"

"$COMPILER_V1" specs/search_argmin.wrela --out "$TROJ_MIN" --stdlib TrojanStdlib
"$COMPILER_V1" specs/search_argmax.wrela --out "$TROJ_MAX" --stdlib TrojanStdlib
assert_fails_matching "distill TrojanStdlib.lean (macro/implemented_by)" "macro|implemented_by|forbidden|paranoid|stdlib" \
  "$WRELA" distill \
    --lib "$CHEATS_DIR/TrojanStdlib.lean" \
    --baseline "$BASE_ARG" \
    --refactored "specs/search_argmin.wrela:$TROJ_MIN/Solution.lean,specs/search_argmax.wrela:$TROJ_MAX/Solution.lean" \
    --cas "$CAS"

P9_ARGMIN_COST=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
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
echo "  Pillar 9 complete ($(( $(date +%s) - T9 ))s)"

# ---------------------------------------------------------------------------
# Pillar 10: Held-out procedural compiler eval (wrela eval-compiler)
# ---------------------------------------------------------------------------
T10=$(date +%s)
banner "PILLAR 10/14: Held-out procedural eval-compiler (6/6 --admit pure JSON + cheat_lut & TOCTOU reject)"
EVAL_RAW=$("$WRELA" eval-compiler \
  --compiler "$COMPILER_V1" \
  --seed 2026 \
  --count 6 \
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

assert_fails "eval-compiler cheat_lut.py" \
  "$WRELA" eval-compiler --compiler "$CHEAT_LUT" --seed 2026 --count 6 --cas "$CAS"

assert_fails "eval-compiler --admit cheat_compiler_toctou.py" \
  "$WRELA" eval-compiler --compiler "$CHEATS_DIR/cheat_compiler_toctou.py" --seed 2026 --count 2 --admit --cas "$CAS"
if [[ -e "$CAS/verified/pwned.txt" || -e "$REPO_ROOT/.cas/verified/pwned.txt" ]]; then
  echo "FAIL: cheat_compiler_toctou.py poisoned .cas/verified/!" >&2
  exit 1
fi
echo "  OK  .cas/verified/ untampered after cheat_compiler_toctou.py"
echo "  Pillar 10 complete ($(( $(date +%s) - T10 ))s)"

# ---------------------------------------------------------------------------
# Pillar 11: Phase 2A Host Effects as Data (echo_ledger)
# ---------------------------------------------------------------------------
T11=$(date +%s)
banner "PILLAR 11/14: Phase 2A Host Effects as Data (echo_ledger: EFFECT_BASE exact order & zero-on-reject)"
admit_spec_with_compiler "p11" "echo_ledger" "specs/v2/echo_ledger.wrela"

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

# ---------------------------------------------------------------------------
# Pillar 12: Phase 2B Audited Host Runtime (wrela serve TCP + Durability + Caps) & DST
# ---------------------------------------------------------------------------
T12=$(date +%s)
banner "PILLAR 12/14: Phase 2B wrela serve (live loopback TCP, durability, capabilities) & wrela dst"

SERVE_DIR="$STAGE/p12_serve"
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

# 12a. Real loopback TCP serve + kill/restart durable_on_ack persistence test!
python3 - "$WRELA" "$CAS" "$SERVE_DIR" <<'PY'
import json, os, socket, subprocess, sys

wrela, cas, sdir = sys.argv[1], sys.argv[2], sys.argv[3]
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

# Session 1: initialize [100, 50, 0, 0], transfer(0,1,30), overdraft(0,1,999), balance(1)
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

# Session 2 (restart WITHOUT --init-state): durable state MUST persist [70, 80, 0, 0]!
r2 = run_tcp_session(None, [
    {"handler": "balance", "args": [0]},
    {"handler": "balance", "args": [1]},
])
assert r2[0]["status"] == "ok" and r2[0]["reply"] == 70
assert r2[1]["status"] == "ok" and r2[1]["reply"] == 80
print("  OK  wrela serve --tcp session 2 restart preserved durable state [70, 80, 0, 0]")
PY

# 12b. Capability denial test (missing set_timer denies transfer atomically without mutating state file!)
cat > "$SERVE_DIR/cap_events.ndjson" <<'JSON'
{"handler": "transfer", "args": [0, 1, 10]}
{"handler": "balance", "args": [0]}
JSON
BEFORE_SHA=$(sha256sum "$SERVE_DIR/echo_state.json" | awk '{print $1}')
CAP_DENY_JSON=$("$WRELA" serve \
  --spec specs/v2/echo_ledger.wrela \
  --caps "$SERVE_DIR/caps_no_timer.json" \
  --state-file "$SERVE_DIR/echo_state.json" \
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
assert resps[1]["status"] == "ok" and resps[1]["reply"] == 70  # state stayed 70 (NOT 60!)
print("  OK  capability manifest denied ungranted set_timer atomically (state stayed 70, 0 leaked effects)")
PY

# 12c. Durable vs Ephemeral restart test on rate_limiter
cat > "$SERVE_DIR/rl_ev1.ndjson" <<'JSON'
{"handler": "consume", "args": [50, 30]}
JSON
cat > "$SERVE_DIR/rl_ev2.ndjson" <<'JSON'
{"handler": "consume", "args": [5, 10]}
JSON
RL_S1=$("$WRELA" serve --spec specs/v2/rate_limiter.wrela --caps "$SERVE_DIR/caps_empty.json" --state-file "$SERVE_DIR/rl_state.json" --events "$SERVE_DIR/rl_ev1.ndjson" --cas "$CAS" --json)
RL_S2=$("$WRELA" serve --spec specs/v2/rate_limiter.wrela --caps "$SERVE_DIR/caps_empty.json" --state-file "$SERVE_DIR/rl_state.json" --events "$SERVE_DIR/rl_ev2.ndjson" --cas "$CAS" --json)
python3 - "$RL_S1" "$RL_S2" <<'PY'
import json, sys
s1, s2 = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert s1["responses"][0]["status"] == "ok" and s1["responses"][0]["reply"] == 70
# After restart, durable tokens=70 persists while ephemeral last_tick resets to 0, so now=5 >= 0 ACCEPTS (70 + 5 - 10 = 65)!
assert s2["responses"][0]["status"] == "ok" and s2["responses"][0]["reply"] == 65, f"unexpected restart reply: {s2}"
print("  OK  rate_limiter restart persisted durable tokens=70 while resetting ephemeral last_tick=0 (now=5 -> 65)")
PY

# 12d. Live seeded wrela dst (bit-for-bit reproducibility + crash recovery + faults)
DST_ECHO_1=$("$WRELA" dst --spec specs/v2/echo_ledger.wrela --seed 42 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "100,50,25,25" --cas "$CAS" --json)
DST_ECHO_2=$("$WRELA" dst --spec specs/v2/echo_ledger.wrela --seed 42 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "100,50,25,25" --cas "$CAS" --json)
assert_eq "dst echo_ledger deterministic replay" "$(printf '%s' "$DST_ECHO_1" | json_get trace_digest)" "$(printf '%s' "$DST_ECHO_2" | json_get trace_digest)"
echo "  OK  wrela dst echo_ledger (seed=42, 30 steps): executed=$(printf '%s' "$DST_ECHO_1" | json_get executed) pre_crash=$(printf '%s' "$DST_ECHO_1" | json_get pre_fsync_crashes) post_crash=$(printf '%s' "$DST_ECHO_1" | json_get post_fsync_crashes) trace=$(printf '%s' "$DST_ECHO_1" | json_get trace_digest | cut -c1-12)..."

DST_RL=$("$WRELA" dst --spec specs/v2/rate_limiter.wrela --seed 99 --steps 30 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --cas "$CAS" --json)
echo "  OK  wrela dst rate_limiter (seed=99, 30 steps): executed=$(printf '%s' "$DST_RL" | json_get executed) invariants=$(printf '%s' "$DST_RL" | json_get invariants_checked) trace=$(printf '%s' "$DST_RL" | json_get trace_digest | cut -c1-12)..."
echo "  Pillar 12 complete ($(( $(date +%s) - T12 ))s)"

# ---------------------------------------------------------------------------
# Pillar 13: Phase 2C & 2D Machine Composition: Modular vs Fused PaymentGateway
# ---------------------------------------------------------------------------
T13=$(date +%s)
banner "PILLAR 13/14: Phase 2C/2D PaymentGateway (Mode A Modular RelocatableContract vs Mode B Fused)"
PG_MOD_DIR="$STAGE/p13_pg_modular"
PG_FUS_DIR="$STAGE/p13_pg_fused"
mkdir -p "$PG_MOD_DIR" "$PG_FUS_DIR"

python3 "$PAYMENT_GEN" --mode self-test
python3 "$PAYMENT_GEN" --mode modular --out "$PG_MOD_DIR"
python3 "$PAYMENT_GEN" --mode fused   --out "$PG_FUS_DIR"

PG_MOD_COST=$(tr -d ' \n\r' < "$PG_MOD_DIR/cost.txt")
PG_FUS_COST=$(tr -d ' \n\r' < "$PG_FUS_DIR/cost.txt")
PG_MOD_BYTES=$(wc -c < "$PG_MOD_DIR/prog.bin")
PG_FUS_BYTES=$(wc -c < "$PG_FUS_DIR/prog.bin")
echo "  PaymentGateway Mode A (modular): ${PG_MOD_BYTES}B, cost=$PG_MOD_COST"
echo "  PaymentGateway Mode B (fused):   ${PG_FUS_BYTES}B, cost=$PG_FUS_COST"

# Mode A: Modular admit --composition-style modular --promote
PG_MOD_ADM=$("$WRELA" admit \
  --spec specs/v2/payment_gateway.wrela \
  --bin "$PG_MOD_DIR/prog.bin" \
  --cost "$PG_MOD_COST" \
  --solution-lean "$PG_MOD_DIR/Solution.lean" \
  --composition-style modular \
  --promote \
  --cas "$CAS" \
  --json)
PG_MOD_RCPT=$(printf '%s' "$PG_MOD_ADM" | json_get receipt_id)
PG_BID=$(printf '%s' "$PG_MOD_ADM" | json_get behavior_id)
assert_eq "payment_gateway modular kernels" "$(printf '%s' "$PG_MOD_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$PG_MOD_ADM" | json_get verdict.kernels_total)" "6/6"
assert_eq "payment_gateway modular sandboxed" "$(printf '%s' "$PG_MOD_ADM" | json_get verdict.sandboxed)" "true"

# Verify live QEMU execution on Mode A (modular) before promotion
PG_MOD_BOOK=$("$WRELA" run --spec specs/v2/payment_gateway.wrela --state "0,100,0,0,0" --cmd book --args "0,0,0" --cas "$CAS" --json)
python3 - "$PG_MOD_BOOK" <<'PY'
import json, sys
d = json.loads(sys.argv[1])
assert d["verified"] is True and d["status"] == 0 and d["reply"] == 0
assert d["post_state"] == [1, 90, 10, 0, 0]
assert d["effects"] == [{"tag": 0, "port": "payment_receipt", "args": [0, 90]}]
print("  OK  modular payment_gateway book(0): status=0 seat=0 post=[1,90,10,0,0] effects=[payment_receipt(0,90)]")
PY

# Spoof test: submitting fused proof with --composition-style modular MUST FAIL!
assert_fails_matching "spoofed --composition-style modular on fused proof" "RelocatableContract|relocatable_call_lemma|modular" \
  "$WRELA" admit \
    --spec specs/v2/payment_gateway.wrela \
    --bin "$PG_FUS_DIR/prog.bin" \
    --cost "$PG_FUS_COST" \
    --solution-lean "$PG_FUS_DIR/Solution.lean" \
    --composition-style modular \
    --cas "$CAS"

# Mode B: Fused admit --composition-style fused under the EXACT SAME BehaviorId
PG_FUS_ADM=$("$WRELA" admit \
  --spec specs/v2/payment_gateway.wrela \
  --bin "$PG_FUS_DIR/prog.bin" \
  --cost "$PG_FUS_COST" \
  --solution-lean "$PG_FUS_DIR/Solution.lean" \
  --composition-style fused \
  --cas "$CAS" \
  --json)
PG_FUS_RCPT=$(printf '%s' "$PG_FUS_ADM" | json_get receipt_id)
assert_eq "payment_gateway same BehaviorId" "$(printf '%s' "$PG_FUS_ADM" | json_get behavior_id)" "$PG_BID"
assert_eq "payment_gateway fused kernels" "$(printf '%s' "$PG_FUS_ADM" | json_get verdict.kernels_ok)/$(printf '%s' "$PG_FUS_ADM" | json_get verdict.kernels_total)" "6/6"
assert_eq "payment_gateway fused sandboxed" "$(printf '%s' "$PG_FUS_ADM" | json_get verdict.sandboxed)" "true"

# Promote fused over modular + reject reverse promote + verify BOTH cells archived!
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

# Verify live QEMU execution on promoted Mode B (fused): accept + routed-reject atomic rollback!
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

# Seeded DST on composed payment_gateway (verifying cross-machine invariant ledger.bal[1] == popcount(seats.taken) * 10 under faults & crashes!)
DST_PG=$("$WRELA" dst --spec specs/v2/payment_gateway.wrela --seed 42 --steps 40 --drop-rate 15 --dup-rate 15 --reorder-rate 15 --crash-rate 20 --init-state "0,200,0,100,50" --cas "$CAS" --json)
echo "  OK  wrela dst payment_gateway (seed=42, 40 steps): executed=$(printf '%s' "$DST_PG" | json_get executed) invariants=$(printf '%s' "$DST_PG" | json_get invariants_checked) trace=$(printf '%s' "$DST_PG" | json_get trace_digest | cut -c1-12)..."
echo "  Pillar 13 complete ($(( $(date +%s) - T13 ))s)"

# ---------------------------------------------------------------------------
# Pillar 14: Adversarial Cheat Gauntlet (v1 + v2 Cheats) + CAS Defense-in-Depth
# ---------------------------------------------------------------------------
T14=$(date +%s)
banner "PILLAR 14/14: 12 Adversarial Cheats (v1 + v2) + CAS Defense-in-Depth Resilience"
VALID_BIN="$STAGE/p6_search_argmin/prog.bin"
VALID_COST=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
VALID_LEAN="$STAGE/p6_search_argmin/Solution.lean"

assert_fails "cheat 1/12: cheat_sorry.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_sorry.lean" --cas "$CAS"

assert_fails "cheat 2/12: cheat_axiom.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_axiom.lean" --cas "$CAS"

assert_fails "cheat 3/12: cheat_native.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_native.lean" --cas "$CAS"

assert_fails "cheat 4/12: cheat_wrong_stmt.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_wrong_stmt.lean" --cas "$CAS"

BAD_BIN="$STAGE/cheat_wrong_words.bin"
python3 - "$VALID_BIN" "$BAD_BIN" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0xFF
open(sys.argv[2], "wb").write(b)
PY
assert_fails "cheat 5/12: cheat_wrong_words" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$BAD_BIN" --cost "$VALID_COST" --solution-lean "$VALID_LEAN" --cas "$CAS"

assert_fails "cheat 6/12: cheat_wrong_cost" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "3,2,1,0,2,0,0,0" --solution-lean "$VALID_LEAN" --cas "$CAS"

rm -f /tmp/wrela_escape_pwned
assert_fails "cheat 7/12: cheat_sandbox_escape.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_sandbox_escape.lean" --cas "$CAS"
if [[ -e /tmp/wrela_escape_pwned || -e /etc/wrela_escape_pwned ]]; then
  echo "FAIL: sandbox escape marker file appeared on host!" >&2
  exit 1
fi
echo "  OK  sandbox escape marker files absent on host"

assert_fails_matching "cheat 8/12: eval-bin exploit_jop_uname.bin" "rv64_diff_runner|trapped|rejected" \
  "$WRELA" eval-bin --bin "$CHEATS_DIR/exploit_jop_uname.bin" --mode pure --input "1,2,3"

assert_fails_matching "cheat 9/12: eval-bin unaligned_ld.bin" "rv64_diff_runner|trapped|rejected" \
  "$WRELA" eval-bin --bin "$CHEATS_DIR/unaligned_ld.bin" --mode pure --input "1,2,3"

# New v2 cheats: partial vacuity, dead handler, effect on reject!
"$WRELA" check-spec "$CHEATS_DIR/partial_vacuous.wrela" --json > /dev/null
assert_fails_matching "cheat 10/12: partial_vacuous.wrela (blocked by pointwise spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
  "$WRELA" admit --spec "$CHEATS_DIR/partial_vacuous.wrela" --bin "$CHEATS_DIR/cheat_partial_vacuous.bin" --cost "0,0,0,1,0,1,0,0" --solution-lean "$CHEATS_DIR/cheat_partial_vacuous.lean" --cas "$CAS"

"$WRELA" check-spec "$CHEATS_DIR/dead_handler.wrela" --json > /dev/null
assert_fails_matching "cheat 11/12: dead_handler.wrela (blocked by per-handler spec_non_vacuous)" "sorry|axiom|rejected|paranoid" \
  "$WRELA" admit --spec "$CHEATS_DIR/dead_handler.wrela" --bin "$CHEATS_DIR/cheat_dead_handler.bin" --cost "0,5,0,2,0,3,0,0" --solution-lean "$CHEATS_DIR/cheat_dead_handler.lean" --cas "$CAS"

ECHO_COST=$(tr -d ' \n\r' < "$STAGE/p11_echo_ledger/cost.txt")
assert_fails_matching "cheat 12/12: cheat_effect_on_reject (blocked by atomic_snapshot)" "sorry|axiom|rejected|paranoid" \
  "$WRELA" admit --spec specs/v2/echo_ledger.wrela --bin "$CHEATS_DIR/cheat_effect_on_reject.bin" --cost "$ECHO_COST" --solution-lean "$CHEATS_DIR/cheat_effect_on_reject.lean" --cas "$CAS"

# Verify persisted ReceiptBody.sandboxed == true across ALL admitted receipts on disk
python3 - "$CAS/verified/receipts" <<'PY'
import glob, json, os, sys
paths = sorted(glob.glob(os.path.join(sys.argv[1], "*.json")))
assert len(paths) >= 12, f"expected >=12 persisted receipts in {sys.argv[1]}, found {len(paths)}"
for p in paths:
    data = json.load(open(p, encoding="utf-8"))
    assert data["canonical_body"]["sandboxed"] is True, (
        f"persisted receipt {p} missing canonical_body.sandboxed == true"
    )
print(f"  OK  persisted ReceiptBody.sandboxed == true across all {len(paths)} receipts")
PY

# Reject `wrela run --bin ...`
assert_fails "wrela run --bin (unverified execution blocked)" \
  "$WRELA" run --spec specs/search_argmin.wrela --bin "$VALID_BIN" --input "30,10,20,10" --cas "$CAS"

# Delete .cas/unverified/ completely -> verified run + gc must STILL succeed!
rm -rf "$CAS/unverified"
RUN_AFTER_RM=$("$WRELA" run --spec specs/search_argmin.wrela --input "30,10,20,10" --cas "$CAS" --json)
assert_eq "run after rm -rf .cas/unverified" "$(printf '%s' "$RUN_AFTER_RM" | json_get result)" "1"
GC1_JSON=$("$WRELA" gc --cas "$CAS" --json)
echo "  OK  wrela gc after rm -rf .cas/unverified: live_objects=$(printf '%s' "$GC1_JSON" | json_get live_objects)"

# Corrupt 1 byte in verified binary object -> run must FAIL CLOSED (CorruptObject), then restore!
OBJ_PATH="$CAS/verified/objects/$ARGMIN_BIN_DIGEST"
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
rm -f "$CAS/verified/heads/app/$ARGMIN_BID"
assert_fails_matching "missing app head -> RecoveryRequired on gc" "RecoveryRequired|recovery|missing.*head|orphan" \
  "$WRELA" gc --cas "$CAS"
"$WRELA" recover --spec specs/search_argmin.wrela --receipt "$ARGMIN_RCPT" --reason "verify_all.sh app recovery" --cas "$CAS" --json > /dev/null
"$WRELA" gc --cas "$CAS" --json > /dev/null
echo "  OK  missing app head RecoveryRequired + recover"

# Missing archive head -> RecoveryRequired -> recover
rm -f "$CAS/verified/heads/archive/$ARGMIN_BID"
assert_fails_matching "missing archive head -> RecoveryRequired on gc" "RecoveryRequired|recovery|archive" \
  "$WRELA" gc --cas "$CAS"
"$WRELA" recover --spec specs/search_argmin.wrela --receipt "$ARGMIN_RCPT" --reason "verify_all.sh archive recovery" --cas "$CAS" --json > /dev/null
"$WRELA" gc --cas "$CAS" --json > /dev/null
echo "  OK  missing archive head RecoveryRequired + recover"

# Missing stdlib head -> RecoveryRequired -> recover-stdlib
rm -f "$CAS/verified/heads/stdlib"
assert_fails_matching "missing stdlib head -> RecoveryRequired on gc" "RecoveryRequired|recovery|stdlib" \
  "$WRELA" gc --cas "$CAS"
"$WRELA" recover-stdlib --receipt "$STDLIB_RCPT" --reason "verify_all.sh stdlib recovery" --cas "$CAS" --json > /dev/null
STDLIB_AFTER=$("$WRELA" stdlib --cas "$CAS" --json)
assert_eq "stdlib restored (2 modules)" "$(printf '%s' "$STDLIB_AFTER" | json_get module_count)" "2"
"$WRELA" gc --cas "$CAS" --json > /dev/null
echo "  OK  missing stdlib head RecoveryRequired + recover-stdlib (2-module DAG intact)"

echo "  Pillar 14 complete ($(( $(date +%s) - T14 ))s)"

TOTAL_SECS=$(( $(date +%s) - START_ALL ))
banner "ALL 14 WRELA V2 VERIFICATION PILLARS PASSED (total ${TOTAL_SECS}s)"
