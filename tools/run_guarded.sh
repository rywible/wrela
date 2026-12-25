#!/usr/bin/env bash
# Host-safe execution wrapper for heavy Wrela cargo/lake/lean tasks on 12-thread / 13 GiB workstations.
# Enforces:
#   - max 3 concurrent heavy builders (via flock slot pool in /tmp/wrela_builder_slots)
#   - 3.5 GiB per-task memory cap via systemd-run --user --scope (when available)
#   - nice -n 10 + ionice -c 2 -n 6
#   - bounded CARGO_BUILD_JOBS=3 and LEAN_NUM_THREADS=2
#
# Usage:
#   bash tools/run_guarded.sh [--mem 3500M] [--slots 3] -- <command> [args...]
#   bash tools/run_guarded.sh <command> [args...]
set -euo pipefail

MEM_CAP="${WRELA_GUARD_MEM:-3500M}"
MAX_SLOTS="${WRELA_GUARD_SLOTS:-3}"
SLOT_DIR="${WRELA_GUARD_SLOT_DIR:-/tmp/wrela_builder_slots}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mem)
      MEM_CAP="$2"
      shift 2
      ;;
    --slots)
      MAX_SLOTS="$2"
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
  echo "Usage: $0 [--mem 3500M] [--slots 3] [--] <command> [args...]" >&2
  exit 2
fi

mkdir -p "$SLOT_DIR"

# Acquire one of MAX_SLOTS advisory flock slots so at most MAX_SLOTS heavy builders run at once.
LOCK_FD=""
acquire_slot() {
  while true; do
    for ((i = 0; i < MAX_SLOTS; i++)); do
      local lock_file="$SLOT_DIR/slot_${i}.lock"
      exec {fd}>"$lock_file"
      if flock -n "$fd"; then
        LOCK_FD="$fd"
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

export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-3}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-3}"

CMD=("$@")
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

exec "${CMD[@]}"
