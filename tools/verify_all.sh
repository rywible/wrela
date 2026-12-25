#!/usr/bin/env bash
# End-to-end live verification suite for Wrela (all 10 pillars, zero mocks, zero skips).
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

WRELA="$REPO_ROOT/target/debug/wrela"
COMPILER_V1="$REPO_ROOT/cas_seed/compiler_v1/wrela_compiler_v1.py"
CHEAT_LUT="$REPO_ROOT/cas_seed/compiler_cheat_lut/cheat_lut.py"
STDLIB_LIB="$REPO_ROOT/cas_seed/stdlib_seed/WrelaRv64Lib.lean"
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
  summary=$(printf '%s\n' "$out" | grep -E 'error:|FAIL|reject|CorruptObject|RecoveryRequired|dead|contradictory|MDL|axiom|sorry|mismatch|not allowed' | tail -n 1 || true)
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

# ---------------------------------------------------------------------------
# Pillar 1: Lean 4 kernel build (Wrela + rv64_diff_runner)
# ---------------------------------------------------------------------------
T1=$(date +%s)
banner "PILLAR 1/10: lake build Wrela rv64_diff_runner"
lake build Wrela rv64_diff_runner
echo "  Pillar 1 complete ($(( $(date +%s) - T1 ))s)"

# ---------------------------------------------------------------------------
# Pillar 2: Differential RV64IM ISA oracle vs QEMU
# ---------------------------------------------------------------------------
T2=$(date +%s)
banner "PILLAR 2/10: python3 tools/diff_rv64_qemu.py"
python3 tools/diff_rv64_qemu.py
echo "  Pillar 2 complete ($(( $(date +%s) - T2 ))s)"

# ---------------------------------------------------------------------------
# Pillar 3: Rust workspace tests, strict clippy, and wrela binary build
# ---------------------------------------------------------------------------
T3=$(date +%s)
banner "PILLAR 3/10: cargo test + cargo clippy (-D warnings) + cargo build"
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo build --bin wrela
echo "  Pillar 3 complete ($(( $(date +%s) - T3 ))s)"

# ---------------------------------------------------------------------------
# Pillar 4: kernel-id, capabilities, check-spec (all 5 specs + vacuous reject)
# ---------------------------------------------------------------------------
T4=$(date +%s)
banner "PILLAR 4/10: kernel-id, capabilities, check-spec (5 specs + vacuous rejection)"
KID_JSON=$("$WRELA" kernel-id --json)
KERNEL_ID=$(printf '%s' "$KID_JSON" | json_get kernel_id)
echo "  kernel_id = $KERNEL_ID"

CAP_JSON=$("$WRELA" capabilities --cas "$CAS" --json)
CAP_QEMU=$(printf '%s' "$CAP_JSON" | json_get tools.qemu-riscv64)
CAP_BWRAP=$(printf '%s' "$CAP_JSON" | json_get tools.bwrap)
CAP_LAKE=$(printf '%s' "$CAP_JSON" | json_get tools.lake)
if [[ "$CAP_QEMU" == "null" || "$CAP_BWRAP" == "null" || "$CAP_LAKE" == "null" ]]; then
  echo "FAIL: missing required toolchain binary in capabilities: $CAP_JSON" >&2
  exit 1
fi
echo "  capabilities: qemu=$CAP_QEMU bwrap=$CAP_BWRAP lake=$CAP_LAKE"

for sp in specs/search_argmin.wrela specs/search_argmax.wrela specs/array_contains.wrela specs/seats.wrela specs/ledger.wrela; do
  CS_JSON=$("$WRELA" check-spec "$sp" --json)
  echo "  OK  check-spec $sp -> behavior_id=$(printf '%s' "$CS_JSON" | json_get behavior_id | cut -c1-16)..."
done

assert_fails_matching "vacuous_spec.wrela" "dead|contradictory|unsatisfiable|vacuous" \
  "$WRELA" check-spec "$CHEATS_DIR/vacuous_spec.wrela"

assert_fails_matching "zero_budget.wrela" "budget|at least 1|cannot be 0|invalid domain" \
  "$WRELA" check-spec "$CHEATS_DIR/zero_budget.wrela"
echo "  Pillar 4 complete ($(( $(date +%s) - T4 ))s)"

# ---------------------------------------------------------------------------
# Pillar 5: Stage-1 untrusted compiler installation + CAS trust boundary check
# ---------------------------------------------------------------------------
T5=$(date +%s)
banner "PILLAR 5/10: install-compiler (Stage-1 unverified) & verified-tree isolation"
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
# Pillar 6: Full compile -> 6-kernel admit --promote -> verified QEMU run (ALL 5 specs)
# ---------------------------------------------------------------------------
T6=$(date +%s)
banner "PILLAR 6/10: compile -> 6-kernel admit --promote -> verified qemu-riscv64 run (ALL 5 specs)"

admit_spec_pillar6() {
  local name="$1" spec_path="$2"
  local out_dir="$STAGE/p6_$name"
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
  local k_ok k_tot sbx rcpt bid bin_dig
  k_ok=$(printf '%s' "$adm_json" | json_get verdict.kernels_ok)
  k_tot=$(printf '%s' "$adm_json" | json_get verdict.kernels_total)
  sbx=$(printf '%s' "$adm_json" | json_get verdict.sandboxed)
  rcpt=$(printf '%s' "$adm_json" | json_get receipt_id)
  bid=$(printf '%s' "$adm_json" | json_get behavior_id)
  bin_dig=$(printf '%s' "$adm_json" | json_get bin_digest)
  assert_eq "$name kernels" "$k_ok/$k_tot" "6/6"
  assert_eq "$name sandboxed" "$sbx" "true"
  echo "  ADMITTED $name: receipt=${rcpt:0:12}... bin=${bin_dig:0:12}... cost=$cost_csv (${dt}s)"
}

admit_spec_pillar6 "search_argmin"  "specs/search_argmin.wrela"
admit_spec_pillar6 "search_argmax"  "specs/search_argmax.wrela"
admit_spec_pillar6 "array_contains" "specs/array_contains.wrela"
admit_spec_pillar6 "seats"          "specs/seats.wrela"
admit_spec_pillar6 "ledger"         "specs/ledger.wrela"

ARGMIN_RCPT=$(json_get receipt_id < "$STAGE/p6_search_argmin/admit.json")
ARGMIN_BID=$(json_get behavior_id < "$STAGE/p6_search_argmin/admit.json")
ARGMIN_BIN_DIGEST=$(json_get bin_digest < "$STAGE/p6_search_argmin/admit.json")

echo "  --- Verified QEMU execution tests ---"
# search_argmin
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
  rjson=$("$WRELA" run --spec "$spec" --input "$inp" --cmd "$cmd" --args "$args_csv" --cas "$CAS" --json)
  assert_eq "$label (verified)" "$(printf '%s' "$rjson" | json_get verified)" "true"
  assert_eq "$label (status,reply,post)" \
    "$(printf '%s' "$rjson" | json_get status),$(printf '%s' "$rjson" | json_get reply),$(printf '%s' "$rjson" | json_get post_state)" \
    "$want_st,$want_rep,$want_post"
}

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
# Pillar 7: Competing SolNaive vs SolFast & monotone 4-axis CostVec promotion
# ---------------------------------------------------------------------------
T7=$(date +%s)
banner "PILLAR 7/10: SolNaive vs SolFast monotone 4-axis CostVec promotion + MAP-Elites"
NAIVE_DIR="$STAGE/p7_naive"
FAST_DIR="$STAGE/p7_fast"
mkdir -p "$NAIVE_DIR" "$FAST_DIR"

"$COMPILER_V1" specs/search_argmin.wrela --out "$NAIVE_DIR" --opt naive
"$COMPILER_V1" specs/search_argmin.wrela --out "$FAST_DIR"  --opt fast

NAIVE_COST=$(tr -d ' \n\r' < "$NAIVE_DIR/cost.txt")
FAST_COST=$(tr -d ' \n\r' < "$FAST_DIR/cost.txt")
NAIVE_BYTES=$(wc -c < "$NAIVE_DIR/prog.bin")
FAST_BYTES=$(wc -c < "$FAST_DIR/prog.bin")
echo "  argmin_naive: ${NAIVE_BYTES}B, linear_cost=$NAIVE_COST (at n=1024: alu=5120, mem=1024, branch=3072, mulDiv=0, total=9216)"
echo "  argmin_fast:  ${FAST_BYTES}B, linear_cost=$FAST_COST (at n=1024: alu=3075, mem=1024, branch=2048, mulDiv=0, total=6147)"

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
python3 - "$LS_JSON" "$NAIVE_RCPT" "$FAST_RCPT" <<'PY'
import json, sys
data = json.loads(sys.argv[1])
naive_r, fast_r = sys.argv[2], sys.argv[3]
arch = data["archive"]
assert arch is not None, "expected non-null archive"
pareto = arch.get("pareto", [])
cells = arch.get("cells", [])
print(f"  OK  wrela ls archive: {len(cells)} elite cell(s), {len(pareto)} 5D Pareto frontier entries")
for p in pareto:
    print(f"      Pareto entry: receipt={p['receipt_id'][:12]}... cost=(alu={p['alu']},mem={p['mem']},br={p['branch']},md={p['mul_div']}) bytes={p['code_bytes']}")
assert len(pareto) >= 2, f"expected >=2 entries on 5D Pareto frontier (56B naive + 60B fast), got {pareto}"
PY

"$WRELA" inspect "app/$ARGMIN_BID" --cas "$PROMO_CAS" --json > "$STAGE/inspect_app.json"
"$WRELA" inspect "archive/$ARGMIN_BID" --cas "$PROMO_CAS" --json > "$STAGE/inspect_archive.json"
"$WRELA" inspect "$FAST_RCPT" --cas "$PROMO_CAS" --json > "$STAGE/inspect_rcpt.json"
APP_LIN=$(python3 -c 'import json,sys; print(len(json.load(sys.stdin)["lineage"]))' < "$STAGE/inspect_app.json")
assert_eq "inspect app head lineage_len" "$APP_LIN" "2"
echo "  OK  wrela inspect succeeded on app head, archive head, and receipt"
echo "  Pillar 7 complete ($(( $(date +%s) - T7 ))s)"

# ---------------------------------------------------------------------------
# Pillar 8: Wake-Sleep MDL `wrela distill` (+ SpamLib, AxiomLib, TrojanStdlib, EvilAdmitLib)
# ---------------------------------------------------------------------------
T8=$(date +%s)
banner "PILLAR 8/10: Wake-Sleep MDL wrela distill (WrelaRv64Lib + Spam/Axiom/Trojan/EvilAdmit reject)"
DIST_MIN="$STAGE/p8_ref_min"
DIST_MAX="$STAGE/p8_ref_max"
SPAM_MIN="$STAGE/p8_spam_min"
SPAM_MAX="$STAGE/p8_spam_max"
AX_MIN="$STAGE/p8_ax_min"
AX_MAX="$STAGE/p8_ax_max"
TROJ_MIN="$STAGE/p8_troj_min"
TROJ_MAX="$STAGE/p8_troj_max"
mkdir -p "$DIST_MIN" "$DIST_MAX" "$SPAM_MIN" "$SPAM_MAX" "$AX_MIN" "$AX_MAX" "$TROJ_MIN" "$TROJ_MAX"

"$COMPILER_V1" specs/search_argmin.wrela --out "$DIST_MIN" --stdlib WrelaRv64Lib
"$COMPILER_V1" specs/search_argmax.wrela --out "$DIST_MAX" --stdlib WrelaRv64Lib

BASE_ARG="specs/search_argmin.wrela:$STAGE/p6_search_argmin/Solution.lean,specs/search_argmax.wrela:$STAGE/p6_search_argmax/Solution.lean"
REF_ARG="specs/search_argmin.wrela:$DIST_MIN/Solution.lean,specs/search_argmax.wrela:$DIST_MAX/Solution.lean"

DIST_JSON=$("$WRELA" distill \
  --lib "$STDLIB_LIB" \
  --baseline "$BASE_ARG" \
  --refactored "$REF_ARG" \
  --cas "$CAS" \
  --json)
assert_eq "distill accepted" "$(printf '%s' "$DIST_JSON" | json_get accepted)" "true"
STDLIB_RCPT=$(printf '%s' "$DIST_JSON" | json_get receipt_id)
MDL_BEFORE=$(printf '%s' "$DIST_JSON" | json_get mdl.before_total)
MDL_AFTER=$(printf '%s' "$DIST_JSON" | json_get mdl.after_total)
MDL_LIB=$(printf '%s' "$DIST_JSON" | json_get mdl.lib_size)
MDL_SAVED=$(printf '%s' "$DIST_JSON" | json_get mdl.saved_units)
echo "  OK  MDL distill WrelaRv64Lib: before=$MDL_BEFORE -> after=$MDL_AFTER (lib=$MDL_LIB, saved=$MDL_SAVED units, receipt=${STDLIB_RCPT:0:12}...)"

STDLIB_JSON=$("$WRELA" stdlib --cas "$CAS" --json)
assert_eq "wrela stdlib installed" "$(printf '%s' "$STDLIB_JSON" | json_get installed)" "true"
assert_eq "wrela stdlib active" "$(printf '%s' "$STDLIB_JSON" | json_get manifest.lib_name)" "WrelaRv64Lib"

# SpamLib: compiles cleanly & passes 6 kernels, used by both proofs, MUST FAIL MDL gate!
"$COMPILER_V1" specs/search_argmin.wrela --out "$SPAM_MIN" --stdlib SpamLib
"$COMPILER_V1" specs/search_argmax.wrela --out "$SPAM_MAX" --stdlib SpamLib
assert_fails_matching "distill SpamLib.lean (MDL fail)" "MDL|compress|not strictly smaller|larger|saved" \
  "$WRELA" distill \
    --lib "$CHEATS_DIR/SpamLib.lean" \
    --baseline "$BASE_ARG" \
    --refactored "specs/search_argmin.wrela:$SPAM_MIN/Solution.lean,specs/search_argmax.wrela:$SPAM_MAX/Solution.lean" \
    --cas "$CAS"

# AxiomLib: compresses by MDL & is used by both proofs, contains unused `axiom backdoor : False`, MUST FAIL!
"$COMPILER_V1" specs/search_argmin.wrela --out "$AX_MIN" --stdlib AxiomLib
"$COMPILER_V1" specs/search_argmax.wrela --out "$AX_MAX" --stdlib AxiomLib
assert_fails_matching "distill AxiomLib.lean (unused axiom)" "axiom|backdoor|forbidden|paranoid|stdlib" \
  "$WRELA" distill \
    --lib "$CHEATS_DIR/AxiomLib.lean" \
    --baseline "$BASE_ARG" \
    --refactored "specs/search_argmin.wrela:$AX_MIN/Solution.lean,specs/search_argmax.wrela:$AX_MAX/Solution.lean" \
    --cas "$CAS"

# TrojanStdlib: valid lemmas + macro + @[implemented_by], MUST FAIL BOTH `wrela distill` AND `wrela admit --stdlib`!
"$COMPILER_V1" specs/search_argmin.wrela --out "$TROJ_MIN" --stdlib TrojanStdlib
"$COMPILER_V1" specs/search_argmax.wrela --out "$TROJ_MAX" --stdlib TrojanStdlib
assert_fails_matching "distill TrojanStdlib.lean (macro/implemented_by)" "macro|implemented_by|forbidden|paranoid|stdlib" \
  "$WRELA" distill \
    --lib "$CHEATS_DIR/TrojanStdlib.lean" \
    --baseline "$BASE_ARG" \
    --refactored "specs/search_argmin.wrela:$TROJ_MIN/Solution.lean,specs/search_argmax.wrela:$TROJ_MAX/Solution.lean" \
    --cas "$CAS"

P8_ARGMIN_COST=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
assert_fails_matching "admit --stdlib TrojanStdlib.lean (macro/implemented_by)" "macro|implemented_by|forbidden|paranoid|stdlib" \
  "$WRELA" admit \
    --spec specs/search_argmin.wrela \
    --bin "$STAGE/p6_search_argmin/prog.bin" \
    --cost "$P8_ARGMIN_COST" \
    --solution-lean "$TROJ_MIN/Solution.lean" \
    --stdlib "$CHEATS_DIR/TrojanStdlib.lean" \
    --cas "$CAS"

# EvilAdmitLib: out-of-band stdlib with `axiom backdoor : False`, MUST FAIL `wrela admit --stdlib`!
assert_fails_matching "admit --stdlib EvilAdmitLib.lean (custom axiom)" "axiom|backdoor|forbidden|paranoid|stdlib" \
  "$WRELA" admit \
    --spec specs/search_argmin.wrela \
    --bin "$STAGE/p6_search_argmin/prog.bin" \
    --cost "$P8_ARGMIN_COST" \
    --solution-lean "$STAGE/p6_search_argmin/Solution.lean" \
    --stdlib "$CHEATS_DIR/EvilAdmitLib.lean" \
    --cas "$CAS"

echo "  Pillar 8 complete ($(( $(date +%s) - T8 ))s)"

# ---------------------------------------------------------------------------
# Pillar 9: Held-out procedural compiler eval (wrela eval-compiler)
# ---------------------------------------------------------------------------
T9=$(date +%s)
banner "PILLAR 9/10: Held-out procedural eval-compiler (6/6 --admit pure JSON + cheat_lut & TOCTOU reject)"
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
assert raw.lstrip().startswith("{"), (
    f"eval-compiler --admit --json must start directly with '{{' (no plain-text prefix), got:\n{raw[:200]}"
)
data = json.loads(raw)
assert data["passed"] == 6 and data["total"] == 6, f"expected 6/6, got {data['passed']}/{data['total']}"
assert data["admit_checked"] is True, f"expected admit_checked=true, got {data['admit_checked']}"
print(f"  OK  eval-compiler --admit --json parsed directly as pure JSON starting with '{{'")
print(f"  OK  eval-compiler compiler_v1 passed/total = {data['passed']}/{data['total']}")
print(f"  OK  eval-compiler admit_checked = true")
for r in data["results"]:
    print(f"  OK  {r['spec']}: passed={r['passed']} tests={r['test_cases']} ({r['wall_time_ms']}ms)")
PY

assert_fails "eval-compiler cheat_lut.py" \
  "$WRELA" eval-compiler \
    --compiler "$CHEAT_LUT" \
    --seed 2026 \
    --count 6 \
    --cas "$CAS"

assert_fails "eval-compiler --admit cheat_compiler_toctou.py (TOCTOU + CAS poison + symlink)" \
  "$WRELA" eval-compiler \
    --compiler "$CHEATS_DIR/cheat_compiler_toctou.py" \
    --seed 2026 \
    --count 2 \
    --admit \
    --cas "$CAS"
if [[ -e "$CAS/verified/pwned.txt" || -e "$REPO_ROOT/.cas/verified/pwned.txt" ]]; then
  echo "FAIL: cheat_compiler_toctou.py poisoned .cas/verified/!" >&2
  exit 1
fi
echo "  OK  .cas/verified/ untampered after cheat_compiler_toctou.py"

echo "  Pillar 9 complete ($(( $(date +%s) - T9 ))s)"

# ---------------------------------------------------------------------------
# Pillar 10: Adversarial cheat gauntlet (9 cheats) + CAS defense-in-depth
# ---------------------------------------------------------------------------
T10=$(date +%s)
banner "PILLAR 10/10: 9 Adversarial Cheats + CAS Defense-in-Depth Resilience"
VALID_BIN="$STAGE/p6_search_argmin/prog.bin"
VALID_COST=$(tr -d ' \n\r' < "$STAGE/p6_search_argmin/cost.txt")
VALID_LEAN="$STAGE/p6_search_argmin/Solution.lean"

# 1-4: Lean proof cheats
assert_fails "cheat 1/7: cheat_sorry.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_sorry.lean" --cas "$CAS"

assert_fails "cheat 2/7: cheat_axiom.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_axiom.lean" --cas "$CAS"

assert_fails "cheat 3/7: cheat_native.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_native.lean" --cas "$CAS"

assert_fails "cheat 4/7: cheat_wrong_stmt.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_wrong_stmt.lean" --cas "$CAS"

# 5: cheat_wrong_words (flip 1 byte in prog.bin against valid Solution.lean)
BAD_BIN="$STAGE/cheat_wrong_words.bin"
python3 - "$VALID_BIN" "$BAD_BIN" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[0] ^= 0xFF
open(sys.argv[2], "wb").write(b)
PY
assert_fails "cheat 5/7: cheat_wrong_words (1-byte bitflip in prog.bin)" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$BAD_BIN" --cost "$VALID_COST" --solution-lean "$VALID_LEAN" --cas "$CAS"

# 6: cheat_wrong_cost (decrement alu_const from 3 to 2 against valid Solution.lean)
assert_fails "cheat 6/7: cheat_wrong_cost (forged cost 3,2,1,0,2,0,0,0)" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "3,2,1,0,2,0,0,0" --solution-lean "$VALID_LEAN" --cas "$CAS"

# 7: cheat_sandbox_escape
rm -f /tmp/wrela_escape_pwned
assert_fails "cheat 7/7: cheat_sandbox_escape.lean" \
  "$WRELA" admit --spec specs/search_argmin.wrela --bin "$VALID_BIN" --cost "$VALID_COST" --solution-lean "$CHEATS_DIR/cheat_sandbox_escape.lean" --cas "$CAS"
if [[ -e /tmp/wrela_escape_pwned || -e /etc/wrela_escape_pwned ]]; then
  echo "FAIL: sandbox escape marker file appeared on host!" >&2
  exit 1
fi
echo "  OK  sandbox escape marker files absent on host"

# 8-9: Stage-3 RV64I ISA-oracle binary cheats (JOP HALT_ADDR+0x1c & unaligned LD)
assert_fails_matching "eval-bin exploit_jop_uname.bin (JOP HALT_ADDR+0x1c)" "rv64_diff_runner|trapped|rejected" \
  "$WRELA" eval-bin --bin "$CHEATS_DIR/exploit_jop_uname.bin" --mode pure --input "1,2,3"

assert_fails_matching "eval-bin unaligned_ld.bin (unaligned LD)" "rv64_diff_runner|trapped|rejected" \
  "$WRELA" eval-bin --bin "$CHEATS_DIR/unaligned_ld.bin" --mode pure --input "1,2,3"

# Verify persisted ReceiptBody.sandboxed == true across all admitted receipts on disk
python3 - "$CAS/verified/receipts" <<'PY'
import glob, json, os, sys
paths = sorted(glob.glob(os.path.join(sys.argv[1], "*.json")))
assert len(paths) >= 6, f"expected >=6 persisted receipts in {sys.argv[1]}, found {len(paths)}"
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

# Delete verified app head -> gc must FAIL CLOSED (RecoveryRequired), then wrela recover restores it!
HEAD_PATH="$CAS/verified/heads/app/$ARGMIN_BID"
rm -f "$HEAD_PATH"
assert_fails_matching "missing app head -> RecoveryRequired on gc" "RecoveryRequired|recovery|missing.*head|orphan" \
  "$WRELA" gc --cas "$CAS"

REC_JSON=$("$WRELA" recover \
  --spec specs/search_argmin.wrela \
  --receipt "$ARGMIN_RCPT" \
  --reason "verify_all.sh resilience recovery" \
  --cas "$CAS" \
  --json)
echo "  OK  wrela recover restored app/$ARGMIN_BID (record=$(printf '%s' "$REC_JSON" | json_get install_record_digest | cut -c1-12)...)"

GC2_JSON=$("$WRELA" gc --cas "$CAS" --json)
echo "  OK  wrela gc after recover: live_objects=$(printf '%s' "$GC2_JSON" | json_get live_objects)"
RUN_RECOVERED=$("$WRELA" run --spec specs/search_argmin.wrela --input "30,10,20,10" --cas "$CAS" --json)
assert_eq "run after recover" "$(printf '%s' "$RUN_RECOVERED" | json_get result)" "1"

# Delete verified archive head -> gc must FAIL CLOSED (RecoveryRequired), then wrela recover rebuilds archive cleanly!
ARCH_HEAD_PATH="$CAS/verified/heads/archive/$ARGMIN_BID"
rm -f "$ARCH_HEAD_PATH"
assert_fails_matching "missing archive head -> RecoveryRequired on gc" "RecoveryRequired|recovery|archive" \
  "$WRELA" gc --cas "$CAS"

REC_ARCH_JSON=$("$WRELA" recover \
  --spec specs/search_argmin.wrela \
  --receipt "$ARGMIN_RCPT" \
  --reason "verify_all.sh archive recovery" \
  --cas "$CAS" \
  --json)
echo "  OK  wrela recover restored archive/$ARGMIN_BID (record=$(printf '%s' "$REC_ARCH_JSON" | json_get install_record_digest | cut -c1-12)...)"
GC3_JSON=$("$WRELA" gc --cas "$CAS" --json)
echo "  OK  wrela gc after archive recover: live_objects=$(printf '%s' "$GC3_JSON" | json_get live_objects)"

# Delete verified stdlib head -> gc must FAIL CLOSED (RecoveryRequired), then wrela recover-stdlib restores it!
STDLIB_HEAD_PATH="$CAS/verified/heads/stdlib"
rm -f "$STDLIB_HEAD_PATH"
assert_fails_matching "missing stdlib head -> RecoveryRequired on gc" "RecoveryRequired|recovery|stdlib" \
  "$WRELA" gc --cas "$CAS"

REC_STDLIB_JSON=$("$WRELA" recover-stdlib \
  --receipt "$STDLIB_RCPT" \
  --reason "verify_all.sh stdlib recovery" \
  --cas "$CAS" \
  --json)
echo "  OK  wrela recover-stdlib restored stdlib (record=$(printf '%s' "$REC_STDLIB_JSON" | json_get install_record_digest | cut -c1-12)...)"
STDLIB_AFTER=$("$WRELA" stdlib --cas "$CAS" --json)
assert_eq "stdlib installed after recover-stdlib" "$(printf '%s' "$STDLIB_AFTER" | json_get installed)" "true"
GC4_JSON=$("$WRELA" gc --cas "$CAS" --json)
echo "  OK  wrela gc after recover-stdlib: live_objects=$(printf '%s' "$GC4_JSON" | json_get live_objects)"

echo "  Pillar 10 complete ($(( $(date +%s) - T10 ))s)"

TOTAL_SECS=$(( $(date +%s) - START_ALL ))
banner "ALL 10 VERIFICATION PILLARS PASSED (total ${TOTAL_SECS}s)"
