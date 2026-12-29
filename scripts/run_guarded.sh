#!/usr/bin/env bash
# Host-safe execution wrapper for heavy Wrela cargo/lake/lean tasks.
# Enforces:
#   - max N concurrent heavy builders (via per-user flock slot pool, O_APPEND lock open)
#   - per-task memory cap via systemd-run --user --scope (with warning + ulimit fallback)
#   - nice -n 10 + ionice -c 2 -n 6
#   - bounded CARGO_BUILD_JOBS / LEAN_NUM_THREADS / RAYON_NUM_THREADS
#   - optional auto-detection of local sccache and mold when installed on the host
#
# Usage:
#   bash scripts/run_guarded.sh [--mem 3500M] [--slots 3] [--timeout 600] -- <command> [args...]
#   bash scripts/run_guarded.sh <command> [args...]
set -euo pipefail

# Auto-scale safe defaults dynamically from host cores & RAM (scales from 4-core laptops
# to 16/32+ vCPU / 64+ GiB build hosts without hardcoded 10/12 caps) when not overridden.
_auto_host_defaults() {
  local cpus=4 mem_gib=16
  if command -v nproc >/dev/null 2>&1; then
    cpus="$(nproc 2>/dev/null || echo 4)"
  fi
  if [[ -r /proc/meminfo ]]; then
    local mem_kb
    mem_kb="$(awk '/^MemTotal:/{print $2; exit}' /proc/meminfo 2>/dev/null || echo 0)"
    if [[ "$mem_kb" =~ ^[0-9]+$ ]] && (( mem_kb > 0 )); then
      mem_gib=$(( mem_kb / 1048576 ))
    fi
  fi
  if (( mem_gib >= 48 && cpus >= 12 )); then
    local ram_slots=$(( mem_gib / 3 ))
    _DEF_SLOTS="$cpus"
    (( ram_slots < _DEF_SLOTS )) && _DEF_SLOTS="$ram_slots"
    (( _DEF_SLOTS > 24 )) && _DEF_SLOTS=24
    (( _DEF_SLOTS < 8 )) && _DEF_SLOTS=8
    if (( cpus >= 24 )); then
      _DEF_MEM="12G"
    else
      _DEF_MEM="10G"
    fi
    _DEF_CARGO_JOBS="$cpus"
    _DEF_LEAN_THREADS=4
    _DEF_RAYON_THREADS="$cpus"
  elif (( mem_gib >= 28 && cpus >= 8 )); then
    _DEF_SLOTS=6
    _DEF_MEM="6G"
    _DEF_CARGO_JOBS="$cpus"
    _DEF_LEAN_THREADS=3
    _DEF_RAYON_THREADS="$cpus"
  elif (( mem_gib >= 14 && cpus >= 4 )); then
    _DEF_SLOTS=3
    _DEF_MEM="3500M"
    _DEF_CARGO_JOBS=3
    _DEF_LEAN_THREADS=2
    _DEF_RAYON_THREADS=3
  else
    _DEF_SLOTS=2
    _DEF_MEM="2500M"
    _DEF_CARGO_JOBS=2
    _DEF_LEAN_THREADS=2
    _DEF_RAYON_THREADS=2
  fi
}

_auto_host_defaults
MEM_CAP="${WRELA_GUARD_MEM:-$_DEF_MEM}"
MAX_SLOTS="${WRELA_GUARD_SLOTS:-$_DEF_SLOTS}"
TIMEOUT_SECS="${WRELA_GUARD_TIMEOUT:-0}"
USER_UID="$(id -u)"
SLOT_DIR="${WRELA_GUARD_SLOT_DIR:-${XDG_RUNTIME_DIR:-/tmp}/wrela_builder_slots_${USER_UID}}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mem)
      if [[ $# -lt 2 ]]; then
        echo "run_guarded.sh: --mem requires an argument" >&2
        exit 2
      fi
      MEM_CAP="$2"
      shift 2
      ;;
    --slots)
      if [[ $# -lt 2 ]]; then
        echo "run_guarded.sh: --slots requires an argument" >&2
        exit 2
      fi
      MAX_SLOTS="$2"
      shift 2
      ;;
    --timeout)
      if [[ $# -lt 2 ]]; then
        echo "run_guarded.sh: --timeout requires an argument" >&2
        exit 2
      fi
      TIMEOUT_SECS="$2"
      shift 2
      ;;
    --)
      shift
      break
      ;;
    *)
      break
      ;;
  esac
done

if [[ $# -eq 0 ]]; then
  echo "Usage: $0 [--mem 3500M] [--slots 3] [--timeout 600] [--] <command> [args...]" >&2
  exit 2
fi

if ! [[ "$TIMEOUT_SECS" =~ ^[0-9]+$ ]]; then
  echo "run_guarded.sh: --timeout must be a non-negative integer (seconds), got '${TIMEOUT_SECS}'" >&2
  exit 2
fi

if ! [[ "$MAX_SLOTS" =~ ^[0-9]+$ ]] || (( MAX_SLOTS < 1 )); then
  echo "run_guarded.sh: --slots must be a positive integer (>= 1), got '${MAX_SLOTS}'" >&2
  exit 2
fi

parse_mem_to_kib() {
  local raw="$1"
  local num unit
  if [[ "$raw" =~ ^([0-9]+)([KkMmGgTt]?)[Bb]?$ ]]; then
    num="${BASH_REMATCH[1]}"
    unit="${BASH_REMATCH[2]}"
  else
    return 1
  fi
  if (( num < 1 )); then
    return 1
  fi
  case "$unit" in
    ""|K|k) echo "$num" ;;
    M|m)    echo $(( num * 1024 )) ;;
    G|g)    echo $(( num * 1024 * 1024 )) ;;
    T|t)    echo $(( num * 1024 * 1024 * 1024 )) ;;
    *)      return 1 ;;
  esac
}

MEM_KIB="$(parse_mem_to_kib "$MEM_CAP" || true)"
if [[ -z "$MEM_KIB" ]]; then
  echo "run_guarded.sh: invalid --mem value '${MEM_CAP}' (expected e.g. 3500M, 12G)" >&2
  exit 2
fi

mkdir -p -m 0700 "$SLOT_DIR"

# Acquire one of MAX_SLOTS advisory flock slots so at most MAX_SLOTS heavy builders run at once.
# Open with O_APPEND (`>>`) BEFORE flock so we NEVER truncate an active holder's lockfile.
LOCK_FD=""
acquire_slot() {
  while true; do
    for ((i = 0; i < MAX_SLOTS; i++)); do
      local lock_file="$SLOT_DIR/slot_${i}.lock"
      exec {fd}>>"$lock_file"
      if flock -n "$fd"; then
        LOCK_FD="$fd"
        if command -v truncate >/dev/null 2>&1; then
          truncate -s 0 "$lock_file" 2>/dev/null || true
        fi
        printf '%s\n' "$$" >&"$fd"
        return 0
      fi
      exec {fd}>&-
    done
    sleep 0.25
  done
}

release_slot() {
  if [[ -n "$LOCK_FD" ]]; then
    exec {LOCK_FD}>&- || true
    LOCK_FD=""
  fi
}
trap release_slot EXIT

acquire_slot

export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-$_DEF_CARGO_JOBS}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$_DEF_LEAN_THREADS}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-$_DEF_RAYON_THREADS}"

# Optional host-local Rust build acceleration (only enabled when installed).
# Disable Cargo incremental compilation when sccache is active so sccache hits across worktrees!
if [[ "${WRELA_NO_SCCACHE:-0}" != "1" ]] && [[ -z "${RUSTC_WRAPPER:-}" ]]; then
  if SCCACHE_BIN="$(command -v sccache 2>/dev/null)"; then
    export RUSTC_WRAPPER="$SCCACHE_BIN"
    export CARGO_INCREMENTAL="${CARGO_INCREMENTAL:-0}"
  fi
fi

if [[ "${WRELA_NO_MOLD:-0}" != "1" ]] && [[ -z "${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS:-}" ]]; then
  if [[ "$(uname -s 2>/dev/null || true)" == "Linux" ]] && [[ "$(uname -m 2>/dev/null || true)" == "x86_64" ]]; then
    MOLD_LIBEXEC=""
    for candidate in "${HOME}/.local/mold/libexec/mold" "/usr/libexec/mold" "/usr/local/libexec/mold"; do
      if [[ -x "${candidate}/ld" ]]; then
        MOLD_LIBEXEC="$candidate"
        break
      fi
    done
    if [[ -n "$MOLD_LIBEXEC" ]]; then
      if command -v clang >/dev/null 2>&1; then
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-clang}"
      else
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-cc}"
      fi
      export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C link-arg=-B${MOLD_LIBEXEC}"
    elif command -v mold >/dev/null 2>&1; then
      if command -v clang >/dev/null 2>&1; then
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-clang}"
      else
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER="${CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER:-cc}"
      fi
      export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C link-arg=-fuse-ld=mold"
    fi
  fi
fi

CMD=("$@")
if (( TIMEOUT_SECS > 0 )) && command -v timeout >/dev/null 2>&1; then
  CMD=(timeout --kill-after=15 "${TIMEOUT_SECS}s" "${CMD[@]}")
fi
if command -v ionice >/dev/null 2>&1; then
  CMD=(ionice -c 2 -n 6 "${CMD[@]}")
fi
if command -v nice >/dev/null 2>&1; then
  CMD=(nice -n 10 "${CMD[@]}")
fi

if [[ "${WRELA_GUARD_NO_SYSTEMD:-0}" != "1" ]] && command -v systemd-run >/dev/null 2>&1; then
  if systemd-run --user --scope -p "MemoryMax=${MEM_CAP}" --quiet true 2>/dev/null; then
    exec systemd-run --user --scope -p "MemoryMax=${MEM_CAP}" --quiet -- "${CMD[@]}"
  fi
fi

echo "run_guarded.sh: warning: systemd-run --user unavailable; applying ulimit -v ${MEM_KIB} KiB memory guard (${MEM_CAP})" >&2
ulimit -v "$MEM_KIB" 2>/dev/null || echo "run_guarded.sh: warning: ulimit -v ${MEM_KIB} could not be raised above hard limit" >&2
exec "${CMD[@]}"
