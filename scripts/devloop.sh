#!/usr/bin/env bash
# Fast inner edit-compile-test devloop for Wrela (targets 1-5 seconds!).
#
# Automatically detects modified Rust crates and Lean modules via git status/diff
# and runs only the affected clippy/nextest/lake checks + formatting + TCB boundary
# checks, with sccache + mold + opt-level=1 + hard per-step hang timeouts.
# Full 6-kernel / QEMU verification still lives in `./verify.sh`.
#
# Usage:
#   scripts/devloop.sh [OPTIONS]
#   ./verify.sh --fast [OPTIONS]
#   ./verify.sh --changed [OPTIONS]
#
# Options:
#   --base <ref>       Compare working tree against <ref> instead of HEAD
#   --all-fast         Run fast profile checks across the entire workspace
#   --crate <name>     Explicitly check/test a Rust crate (repeatable)
#   --lean <Module>    Explicitly build/audit a Lean module (repeatable)
#   --lean-check       Typecheck changed .lean files via `lake env lean` (1-3s, no cascade)
#   --rust-only        Skip Lean checks
#   --lean-only        Skip Rust checks
#   --test-only        Skip clippy when iterating rapidly on tests
#   --full-tests       Run default nextest profile (all tests) instead of fast profile
#   --timeout <secs>   Per-step wall-clock timeout (default: 120s fast, 600s full; 0=none)
#   --no-fmt           Skip `cargo fmt --all -- --check`
#   --no-tcb           Skip `scripts/check_tcb_boundaries.py`
#   -h, --help         Show this help
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$REPO_ROOT"

BASE_REF="HEAD"
ALL_FAST=0
FULL_TESTS=0
LEAN_CHECK_ONLY=0
RUST_ONLY=0
LEAN_ONLY=0
TEST_ONLY=0
RUN_FMT=1
RUN_TCB=1
STEP_TIMEOUT=""
declare -a EXPLICIT_CRATES=()
declare -a EXPLICIT_LEAN=()

usage() {
  sed -n '2,28p' "$0" | sed 's/^# \{0,1\}//'
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --base)
      [[ $# -ge 2 ]] || { echo "Missing value for --base" >&2; exit 2; }
      BASE_REF="$2"
      shift 2
      ;;
    --base=*)
      BASE_REF="${1#--base=}"
      shift
      ;;
    --all-fast)
      ALL_FAST=1
      shift
      ;;
    --crate)
      [[ $# -ge 2 ]] || { echo "Missing value for --crate" >&2; exit 2; }
      EXPLICIT_CRATES+=("$2")
      shift 2
      ;;
    --crate=*)
      EXPLICIT_CRATES+=("${1#--crate=}")
      shift
      ;;
    --lean)
      [[ $# -ge 2 ]] || { echo "Missing value for --lean" >&2; exit 2; }
      EXPLICIT_LEAN+=("$2")
      shift 2
      ;;
    --lean=*)
      EXPLICIT_LEAN+=("${1#--lean=}")
      shift
      ;;
    --lean-check)
      LEAN_CHECK_ONLY=1
      shift
      ;;
    --rust-only)
      RUST_ONLY=1
      shift
      ;;
    --lean-only)
      LEAN_ONLY=1
      shift
      ;;
    --test-only)
      TEST_ONLY=1
      shift
      ;;
    --full-tests)
      FULL_TESTS=1
      shift
      ;;
    --timeout)
      [[ $# -ge 2 ]] || { echo "Missing value for --timeout" >&2; exit 2; }
      STEP_TIMEOUT="$2"
      shift 2
      ;;
    --timeout=*)
      STEP_TIMEOUT="${1#--timeout=}"
      shift
      ;;
    --no-fmt)
      RUN_FMT=0
      shift
      ;;
    --no-tcb)
      RUN_TCB=0
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown devloop option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [[ -z "$STEP_TIMEOUT" ]]; then
  if [[ "$FULL_TESTS" -eq 1 ]]; then
    STEP_TIMEOUT="${WRELA_DEVLOOP_TIMEOUT:-600}"
  else
    STEP_TIMEOUT="${WRELA_DEVLOOP_TIMEOUT:-120}"
  fi
fi

T_START_MS=$(date +%s%3N)

# Saturate host vCPUs cleanly while capping on memory-constrained laptops.
DEVLOOP_CPUS=4
if command -v nproc >/dev/null 2>&1; then
  DEVLOOP_CPUS="$(nproc 2>/dev/null || echo 4)"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-$DEVLOOP_CPUS}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-$DEVLOOP_CPUS}"
# opt-level=1 keeps compile times near-debug while running tests 5-10x faster and
# sharing build artifacts with verify.sh's test target!
export CARGO_PROFILE_DEV_OPT_LEVEL="${CARGO_PROFILE_DEV_OPT_LEVEL:-1}"

# Unlock sccache cross-worktree hits (sccache skips caching when CARGO_INCREMENTAL=1).
if [[ "${WRELA_NO_SCCACHE:-0}" != "1" ]] && [[ -z "${RUSTC_WRAPPER:-}" ]]; then
  if SCCACHE_BIN="$(command -v sccache 2>/dev/null)"; then
    export RUSTC_WRAPPER="$SCCACHE_BIN"
    export CARGO_INCREMENTAL="${CARGO_INCREMENTAL:-0}"
  fi
fi

# Auto-detect fast host linkers (clang + mold) when available and not overridden.
if [[ "${WRELA_NO_MOLD:-0}" != "1" ]] && [[ -z "${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS:-}" ]]; then
  if [[ "$(uname -s 2>/dev/null || true)" == "Linux" ]] && [[ "$(uname -m 2>/dev/null || true)" == "x86_64" ]]; then
    if command -v mold >/dev/null 2>&1; then
      if command -v clang >/dev/null 2>&1; then
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-clang}"
      else
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-cc}"
      fi
      export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C link-arg=-fuse-ld=mold"
    fi
  fi
fi

run_timed() {
  if [[ "$STEP_TIMEOUT" =~ ^[1-9][0-9]*$ ]] && command -v timeout >/dev/null 2>&1; then
    timeout --foreground --kill-after=10 "${STEP_TIMEOUT}s" "$@"
  else
    "$@"
  fi
}

# Collect changed files from git (unstaged + staged + untracked + diff vs BASE_REF).
declare -A SEEN_FILES=()
declare -a CHANGED_FILES=()

add_changed_file() {
  local f="$1"
  [[ -n "$f" ]] || return 0
  if [[ -z "${SEEN_FILES[$f]:-}" ]]; then
    SEEN_FILES["$f"]=1
    CHANGED_FILES+=("$f")
  fi
}

if [[ "$ALL_FAST" -eq 0 && "${#EXPLICIT_CRATES[@]}" -eq 0 && "${#EXPLICIT_LEAN[@]}" -eq 0 ]]; then
  if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    while IFS= read -r f; do
      add_changed_file "$f"
    done < <(git diff --name-only "$BASE_REF" 2>/dev/null || true)
    while IFS= read -r f; do
      add_changed_file "$f"
    done < <(git ls-files --others --exclude-standard 2>/dev/null || true)
  fi
fi

# Map changed files to touched Rust crates, Lean modules, and Python scripts.
declare -A CRATE_SET=()
declare -A LEAN_MOD_SET=()
declare -a LEAN_FILES=()
TOUCHED_INTENT=0
TOUCHED_TCB_SCRIPTS=0

for c in "${EXPLICIT_CRATES[@]}"; do
  CRATE_SET["$c"]=1
done
for m in "${EXPLICIT_LEAN[@]}"; do
  LEAN_MOD_SET["$m"]=1
done

map_lean_path_to_mod() {
  local rel="$1"
  local stripped=""
  case "$rel" in
    lean/core/*.lean)    stripped="${rel#lean/core/}" ;;
    lean/targets/*.lean) stripped="${rel#lean/targets/}" ;;
    lean/ci/*.lean)      stripped="${rel#lean/ci/}" ;;
    *) return 0 ;;
  esac
  stripped="${stripped%.lean}"
  echo "${stripped//\//.}"
}

for f in "${CHANGED_FILES[@]}"; do
  case "$f" in
    tcb/wrela-admit/*)           CRATE_SET["wrela-admit"]=1 ;;
    runtime/wrela-serve-core/*)  CRATE_SET["wrela-serve-core"]=1 ;;
    tooling/wrela-spec/*)        CRATE_SET["wrela-spec"]=1 ;;
    tooling/wrela-sidecars/*)    CRATE_SET["wrela-sidecars"]=1 ;;
    tooling/wrela-policy/*)      CRATE_SET["wrela-policy"]=1 ;;
    tooling/wrela-dst/*)         CRATE_SET["wrela-dst"]=1 ;;
    tooling/wrela-obs/*)         CRATE_SET["wrela-obs"]=1 ;;
    tooling/wrela-cli/*)         CRATE_SET["wrela-cli"]=1 ;;
    Cargo.toml|Cargo.lock)       ALL_FAST=1 ;;
    lean/core/*.lean|lean/targets/*.lean|lean/ci/*.lean)
      if [[ -f "$f" ]]; then
        mod="$(map_lean_path_to_mod "$f")"
        [[ -n "$mod" ]] && LEAN_MOD_SET["$mod"]=1
        LEAN_FILES+=("$f")
      fi
      ;;
    tooling/wrela-intent/*)
      TOUCHED_INTENT=1
      ;;
    scripts/check_tcb_boundaries.py|scripts/audit_tcb_defs.py)
      TOUCHED_TCB_SCRIPTS=1
      ;;
  esac
done

declare -a TOUCHED_CRATES=()
if [[ "$LEAN_ONLY" -eq 0 ]]; then
  for c in "${!CRATE_SET[@]}"; do
    TOUCHED_CRATES+=("$c")
  done
  if (( ${#TOUCHED_CRATES[@]} > 0 )); then
    mapfile -t TOUCHED_CRATES < <(printf '%s\n' "${TOUCHED_CRATES[@]}" | sort)
  fi
fi

declare -a TOUCHED_LEAN=()
if [[ "$RUST_ONLY" -eq 0 ]]; then
  for m in "${!LEAN_MOD_SET[@]}"; do
    TOUCHED_LEAN+=("$m")
  done
  if (( ${#TOUCHED_LEAN[@]} > 0 )); then
    mapfile -t TOUCHED_LEAN < <(printf '%s\n' "${TOUCHED_LEAN[@]}" | sort)
  fi
fi

echo "[devloop] changed_files=${#CHANGED_FILES[@]} crates=(${TOUCHED_CRATES[*]:-none}) lean=(${TOUCHED_LEAN[*]:-none}) all_fast=$ALL_FAST timeout=${STEP_TIMEOUT}s opt=${CARGO_PROFILE_DEV_OPT_LEVEL}"

# Overlap read-only hygiene checks (fmt + TCB firewall) with Rust clippy/tests for 1-5s devloop!
DEV_TMP="$(mktemp -d "${TMPDIR:-/tmp}/wrela_devloop.XXXXXX")"
FMT_PID=""
TCB_PID=""
cleanup() {
  local rc=$?
  [[ -n "${FMT_PID:-}" ]] && kill "$FMT_PID" 2>/dev/null || true
  [[ -n "${TCB_PID:-}" ]] && kill "$TCB_PID" 2>/dev/null || true
  [[ -n "${FMT_PID:-}" ]] && wait "$FMT_PID" 2>/dev/null || true
  [[ -n "${TCB_PID:-}" ]] && wait "$TCB_PID" 2>/dev/null || true
  rm -rf "$DEV_TMP"
  exit "$rc"
}
trap cleanup EXIT INT TERM

if [[ "$RUN_FMT" -eq 1 && "$LEAN_ONLY" -eq 0 ]]; then
  (
    t0=$(date +%s%3N)
    run_timed cargo fmt --all -- --check
    echo "$(( $(date +%s%3N) - t0 ))" > "$DEV_TMP/fmt.ms"
  ) </dev/null >"$DEV_TMP/fmt.log" 2>&1 &
  FMT_PID=$!
fi

if [[ "$RUN_TCB" -eq 1 ]]; then
  (
    t0=$(date +%s%3N)
    if [[ "$RUN_FMT" -eq 1 && "$LEAN_ONLY" -eq 0 ]]; then
      run_timed python3 scripts/check_tcb_boundaries.py --strict --skip-fmt
    else
      run_timed python3 scripts/check_tcb_boundaries.py --strict
    fi
    if [[ "$TOUCHED_TCB_SCRIPTS" -eq 1 ]]; then
      run_timed python3 scripts/check_tcb_boundaries.py --self-test >/dev/null
    fi
    echo "$(( $(date +%s%3N) - t0 ))" > "$DEV_TMP/tcb.ms"
  ) </dev/null >"$DEV_TMP/tcb.log" 2>&1 &
  TCB_PID=$!
fi

# 3. Touched Rust crates (or --all-fast): clippy + fast nextest (or cargo test fallback)
RUST_MS=0
if [[ "$LEAN_ONLY" -eq 0 ]] && [[ "$ALL_FAST" -eq 1 || "${#TOUCHED_CRATES[@]}" -gt 0 ]]; then
  t0=$(date +%s%3N)
  declare -a PKG_ARGS=()
  if [[ "$ALL_FAST" -eq 1 ]]; then
    PKG_ARGS=(--workspace)
  else
    for c in "${TOUCHED_CRATES[@]}"; do
      PKG_ARGS+=(-p "$c")
    done
  fi

  if [[ "$TEST_ONLY" -eq 0 ]]; then
    run_timed cargo clippy "${PKG_ARGS[@]}" --all-targets -- -D warnings
  fi

  # Ensure adjacent binaries exist when testing CLI/sidecar crates
  if [[ "$ALL_FAST" -eq 1 ]] || [[ -n "${CRATE_SET[wrela-cli]:-}" ]]; then
    run_timed cargo build --bin wrela --bin wrela-admit >/dev/null
  fi
  if [[ "$ALL_FAST" -eq 1 ]] || [[ -n "${CRATE_SET[wrela-sidecars]:-}" ]]; then
    run_timed cargo build --bin wrela-serve-core --bin wrela-telemetryd --bin wrela-shadowd --bin wrela-adapterd >/dev/null
  fi

  if command -v cargo-nextest >/dev/null 2>&1; then
    if [[ "$FULL_TESTS" -eq 1 ]]; then
      run_timed cargo nextest run --profile ci "${PKG_ARGS[@]}" --no-fail-fast --test-threads num-cpus
    else
      run_timed cargo nextest run --profile fast "${PKG_ARGS[@]}" --test-threads num-cpus
    fi
  else
    if [[ "$FULL_TESTS" -eq 1 ]]; then
      run_timed cargo test "${PKG_ARGS[@]}"
    else
      run_timed cargo test "${PKG_ARGS[@]}" --lib --bins
    fi
  fi
  RUST_MS=$(( $(date +%s%3N) - t0 ))
  echo "  [PASS] Rust $( [[ "$TEST_ONLY" -eq 1 ]] && echo 'tests' || echo 'clippy + tests' ) (${PKG_ARGS[*]}) (${RUST_MS}ms)"
fi

# Join parallel fmt + TCB checks
FMT_MS=0
TCB_MS=0
HYGIENE_FAIL=0
if [[ -n "$FMT_PID" ]]; then
  set +e; wait "$FMT_PID"; fmt_rc=$?; set -e
  FMT_PID=""
  [[ -s "$DEV_TMP/fmt.log" ]] && cat "$DEV_TMP/fmt.log"
  if [[ "$fmt_rc" -ne 0 ]]; then
    echo "  [FAIL] cargo fmt --all -- --check (rc=$fmt_rc)" >&2
    HYGIENE_FAIL=1
  else
    FMT_MS=$(cat "$DEV_TMP/fmt.ms" 2>/dev/null || echo 0)
    echo "  [PASS] cargo fmt --all -- --check (${FMT_MS}ms)"
  fi
fi
if [[ -n "$TCB_PID" ]]; then
  set +e; wait "$TCB_PID"; tcb_rc=$?; set -e
  TCB_PID=""
  [[ -s "$DEV_TMP/tcb.log" ]] && cat "$DEV_TMP/tcb.log"
  if [[ "$tcb_rc" -ne 0 ]]; then
    echo "  [FAIL] check_tcb_boundaries --strict (rc=$tcb_rc)" >&2
    HYGIENE_FAIL=1
  else
    TCB_MS=$(cat "$DEV_TMP/tcb.ms" 2>/dev/null || echo 0)
    echo "  [PASS] check_tcb_boundaries --strict (${TCB_MS}ms)"
  fi
fi
if [[ "$HYGIENE_FAIL" -ne 0 ]]; then
  exit 1
fi

# 4. Touched Lean modules: single-file `lake env lean` (--lean-check) OR targeted `lake build`
LEAN_MS=0
if [[ "$RUST_ONLY" -eq 0 ]] && (( ${#TOUCHED_LEAN[@]} > 0 )); then
  t0=$(date +%s%3N)
  if (( ${#LEAN_FILES[@]} > 0 )); then
    python3 - "$REPO_ROOT" "${LEAN_FILES[@]}" <<'PY'
import re, sys
from pathlib import Path
repo = Path(sys.argv[1])
sys.path.insert(0, str(repo / "scripts"))
import audit_tcb_defs
bad_re = re.compile(r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b")
for rel in sys.argv[2:]:
    p = repo / rel
    if not p.is_file():
        continue
    code = audit_tcb_defs.strip_lean_comments(p.read_text(encoding="utf-8"), strip_strings=True)
    hits = [m.group(0) for m in bad_re.finditer(code) if not ((m.start() > 0 and code[m.start()-1] == "'") or (m.end() < len(code) and code[m.end()] == "'"))]
    if hits:
        raise SystemExit(f"FAIL [devloop]: forbidden Lean keywords in {rel}: {sorted(set(hits))}")
PY
  fi
  if [[ "$LEAN_CHECK_ONLY" -eq 1 && "${#LEAN_FILES[@]}" -gt 0 ]]; then
    for lf in "${LEAN_FILES[@]}"; do
      run_timed bash scripts/run_guarded.sh --timeout "$STEP_TIMEOUT" lake env lean "$lf"
    done
    LEAN_MS=$(( $(date +%s%3N) - t0 ))
    echo "  [PASS] Lean fast check (${LEAN_FILES[*]}) (${LEAN_MS}ms)"
  else
    run_timed bash scripts/run_guarded.sh --timeout "$STEP_TIMEOUT" lake build "${TOUCHED_LEAN[@]}"
    LEAN_MS=$(( $(date +%s%3N) - t0 ))
    echo "  [PASS] Lean build (${TOUCHED_LEAN[*]}) (${LEAN_MS}ms)"
  fi
fi

# 5. Touched Intent Engine self-test
if [[ "$TOUCHED_INTENT" -eq 1 ]]; then
  t0=$(date +%s%3N)
  run_timed python3 tooling/wrela-intent/wrela_intent_solver.py --self-test >/dev/null
  echo "  [PASS] wrela_intent_solver.py --self-test ($(( $(date +%s%3N) - t0 ))ms)"
fi

TOTAL_MS=$(( $(date +%s%3N) - T_START_MS ))
echo "[devloop] PASS total=${TOTAL_MS}ms (fmt=${FMT_MS}ms tcb=${TCB_MS}ms rust=${RUST_MS}ms lean=${LEAN_MS}ms)"
