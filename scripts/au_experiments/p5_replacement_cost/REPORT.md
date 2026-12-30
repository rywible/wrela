# AU-P5 (`EXP-5`): Which Replacements Are Practical?

- **Arm:** `g4` (F4 extension hook ready for `AU-Y2` via `--arm f4`)
- **Protocol SHA-256:** `71602a93f2bc55ed52c2fe2361dd486d086adf36852878fd7232eab83e880b7b`
- **Core Kernel ID (unchanged):** `3c2f1cb7884ef75103a1154879ea8914ac6800812657db6dedc9be24615504ee`
- **Seed / Total Seeded Transitions:** `20260505` / **3600** (`1200` per witness across 3 witnesses)
- **Host:** `ip-172-31-3-39 (m7i.8xlarge)` (32 vCPUs, 123.8 GiB RAM)
- **Qualification Verdict:** `QUALIFIED_WITH_MODE_BOUNDS` (blocked capabilities: `0`, mode-level pause/dirty-rate disqualifications with safe lower levels retained: `10`)

## 1. Real Tier 1 Validator Parity & 8×4 `(CutClass × TransferMode)` Matrix

Every cut in `cas_seed/handoff/h1_cuts.json` (7 positive, 5 negative, 3 equal-public-snapshot divergences) passed 1-to-1 against the compiled `runtime/wrela-serve-core/src/handoff/mod.rs` validator (`parity_ok=True`).

| Cut Class | `code_only` | `direct` | `canonical` | `incremental` |
|---|---|---|---|---|
| `stateless` | `eligible` | `eligible` | `eligible` | `eligible` |
| `quiescent` | `eligible` | `eligible` | `eligible` | `eligible` |
| `checkpoint` | `eligible` | `eligible` | `eligible` | `eligible` |
| `repr_changing` | REFUSED (unsupported) | `eligible` | `eligible` | `eligible` |
| `outstanding_effect` | REFUSED (unsupported) | `drain_required (max=1)` | `drain_required (max=1)` | `drain_required (max=1)` |
| `lease_concurrent` | REFUSED (unsupported) | `eligible` | `eligible` | `eligible` |
| `probabilistic_secret` | REFUSED (unsupported) | `eligible` | `eligible` | `eligible` |
| `distributed` | REFUSED (unsupported) | REFUSED (unsupported) | REFUSED (unsupported) | REFUSED (unsupported) |

## 2. Live Sandboxed RV64IM ↔ Wasm Replacement Anchor

- **RV64IM Sandbox:** `bwrap+seccomp-bpf+qemu-riscv64` (`p50=4.321 ms`, `p99=4.659 ms` over 24 live ops)
- **Wasm Sandbox:** `bwrap+seccomp-bpf+wasmtime` (`p50=4.289 ms`, `p99=4.587 ms` over 24 live ops)
- **Initial Live Resident State:** `1024` keys (`transferred_bytes=33638`, `wire_bytes_per_delta=93 B`)
- **RV64IM → Wasm Canonical Handoff Blackout:** `43.153 ms`
- **Wasm → RV64IM Reverse Code Rollback Blackout (against updated state):** `39.516 ms`
- **Guest Parity & Mixed-History Contract Preserved:** `True` / `True`

## 3. Seeded Transition Sweeps (Separate Transfer vs. Correct-Refusal Accounting)

| Witness | Total | Eligible | Transfers OK | Drain+Transfer OK | Refusal Expected | Correct Refusals | False Accepts | Obligation Violations | Secret Leaks | Rollback Eligible | One-Way Refused |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `durable_payment_lease` | 1200 | 705 | 555 | 150 | 495 | 495 | 0 | 0 | 0 | 705 | 75 |
| `stateful_collection` | 1200 | 935 | 935 | 0 | 265 | 265 | 0 | 0 | 0 | 935 | 22 |
| `stateless_transform` | 1200 | 960 | 960 | 0 | 240 | 240 | 0 | 0 | 0 | 960 | 0 |

### Durable Payment / Lease / Secret Witness Invariants (`durable_payment_lease`)

- **Exact-once outbox receipts:** `1200/1200` (`exact_once_outbox_verified=True`)
- **G4 5-tick lease tick-4-of-5 exact 1-tick preservation:** `45` live handoffs verified
- **G4 5-tick lease tick-5-of-5 expired cuts refused:** `45` correct refusals
- **Adversarial secret canary leaks blocked & sanitized:** `75` (all emitted replayable `confidential_data_forbidden`, `secret_leaks=0`)
- **Named one-way migration rollback refusals:** `75`

### Per-Witness & Per-Mode Live Pause / Byte Breakdown

| Witness | Mode | Eligible OK | Refused OK | Avg Bytes | Pause p50 (ms) | Blackout p99 (ms) |
|---|---|---:|---:|---:|---:|---:|
| `durable_payment_lease` | `canonical` | 315 | 397 | 2214 | 0.215 | 14.073 |
| `durable_payment_lease` | `code_only` | 38 | 75 | 2434 | 0.229 | 13.542 |
| `durable_payment_lease` | `direct` | 175 | 12 | 2237 | 0.217 | 13.855 |
| `durable_payment_lease` | `incremental` | 177 | 11 | 2241 | 0.218 | 14.323 |
| `stateful_collection` | `canonical` | 267 | 33 | 814 | 0.07 | 7.361 |
| `stateful_collection` | `code_only` | 134 | 188 | 940 | 0.029 | 0.054 |
| `stateful_collection` | `direct` | 267 | 22 | 209 | 0.023 | 7.07 |
| `stateful_collection` | `incremental` | 267 | 22 | 77 | 0.023 | 7.027 |
| `stateless_transform` | `canonical` | 240 | 60 | 534 | 0.041 | 0.071 |
| `stateless_transform` | `code_only` | 240 | 60 | 297 | 0.025 | 10.159 |
| `stateless_transform` | `direct` | 240 | 60 | 48 | 0.022 | 0.066 |
| `stateless_transform` | `incremental` | 240 | 60 | 302 | 0.026 | 0.049 |

## 4. Certificate Count Scaling (`O(N)` Class Factorization vs. `O(N(N-1))` Direct Pairwise)

- **Crossover:** `N = 4` (For N < 4 (specifically N=2: canonical=5 vs direct=2), bespoke pairwise direct requires fewer certificates than class factorization; canonical wins strictly for all N >= 4.)

| Realizations `N` | Directed Pairs `N(N-1)` | `code_only` (`N+1`) | `canonical` (`2N+1`) | `incremental` (`2N+1`) | `direct` (`N(N-1)`) | Direct / Canonical Ratio |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 3 | 5 | 5 | 2 | 0.40× |
| 4 | 12 | 5 | 9 | 9 | 12 | 1.33× |
| 8 | 56 | 9 | 17 | 17 | 56 | 3.29× |
| 16 | 240 | 17 | 33 | 33 | 240 | 7.27× |
| 32 | 992 | 33 | 65 | 65 | 992 | 15.26× |

## 5. Live State-Size Scaling & Pause-Bound Disqualification (Interactive Pause Bound = `35.0 ms`)

| State Keys `K` | Logical Bytes | `code_only` p99 (ms) / B | `direct` p99 (ms) / B | `canonical` p99 (ms) / B | `incremental` (d=8) p99 (ms) / B | Retained Safe Levels |
|---:|---:|---|---|---|---|---|
| 64 | 1024 | 6.656 ms / 289 B (OK) | 6.404 ms / 1625 B (OK) | 28.287 ms / 2827 B (OK) | 22.988 ms / 3145 B (OK) | `quiescent`, `code_only_same_repr`, `direct`, `canonical`, `incremental_low_dirty` |
| 512 | 8192 | 6.231 ms / 289 B (OK) | 6.366 ms / 8793 B (OK) | 28.545 ms / 17128 B (OK) | 29.333 ms / 10313 B (OK) | `quiescent`, `code_only_same_repr`, `direct`, `canonical`, `incremental_low_dirty` |
| 4096 | 65536 | 14.461 ms / 289 B (OK) | 18.878 ms / 66137 B (OK) | 91.81 ms / 134913 B (**DISQUALIFIED**) | 61.41 ms / 67657 B (**DISQUALIFIED**) | `quiescent`, `code_only_same_repr`, `direct` |
| 16384 | 262144 | 14.965 ms / 289 B (OK) | 22.801 ms / 262745 B (OK) | 103.438 ms / 550328 B (**DISQUALIFIED**) | 37.407 ms / 264265 B (**DISQUALIFIED**) | `quiescent`, `code_only_same_repr`, `direct` |
| 65536 | 1048576 | 10.412 ms / 289 B (OK) | 37.58 ms / 1049177 B (**DISQUALIFIED**) | 160.757 ms / 2270648 B (**DISQUALIFIED**) | 38.578 ms / 1050697 B (**DISQUALIFIED**) | `quiescent`, `code_only_same_repr` |

## 6. Live Dirty-Rate Convergence Sweep (`K = 4,096`, Drain Budget = `16384 B/tick`, Max Rounds = `4`)

| Dirty Mutations/Tick | Dirty Rate (B/tick) | Rounds Used | Remaining Lag (B) | Final Catch-Up Blackout (ms) | `incremental` Status | Retained Safe Lower Levels |
|---:|---:|---:|---:|---:|---|---|
| 1 | 190 | 1/4 | 0 | 4.379 | QUALIFIED | `quiescent`, `code_only_if_same_repr`, `direct_if_certified` |
| 8 | 1520 | 1/4 | 0 | 32.364 | QUALIFIED | `quiescent`, `code_only_if_same_repr`, `direct_if_certified` |
| 64 | 12160 | 1/4 | 0 | 295.439 | **DISQUALIFIED** | `quiescent`, `code_only_if_same_repr`, `direct_if_certified` |
| 512 | 97280 | 4/4 | 420864 | 9174.53 | **DISQUALIFIED** | `quiescent`, `code_only_if_same_repr`, `direct_if_certified` |
| 4096 | 778240 | 4/4 | 3825664 | 83217.955 | **DISQUALIFIED** | `quiescent`, `code_only_if_same_repr`, `direct_if_certified` |

## 7. Honest Losing Ranges & Disqualified Regimes

- **stateful_collection@K=4096 / `canonical`**: `exceeded_interactive_pause_bound` — safe lower levels retained: `quiescent`, `code_only_same_repr`, `direct`
- **stateful_collection@K=4096 / `incremental`**: `exceeded_interactive_pause_bound_in_catchup` — safe lower levels retained: `quiescent`, `code_only_same_repr`, `direct`
- **stateful_collection@K=16384 / `canonical`**: `exceeded_interactive_pause_bound` — safe lower levels retained: `quiescent`, `code_only_same_repr`, `direct`
- **stateful_collection@K=16384 / `incremental`**: `exceeded_interactive_pause_bound_in_catchup` — safe lower levels retained: `quiescent`, `code_only_same_repr`, `direct`
- **stateful_collection@K=65536 / `direct`**: `exceeded_interactive_pause_bound` — safe lower levels retained: `quiescent`, `code_only_same_repr`
- **stateful_collection@K=65536 / `canonical`**: `exceeded_interactive_pause_bound` — safe lower levels retained: `quiescent`, `code_only_same_repr`
- **stateful_collection@K=65536 / `incremental`**: `exceeded_interactive_pause_bound_in_catchup` — safe lower levels retained: `quiescent`, `code_only_same_repr`
- **stateful_collection@K=4096,dirty=64/tick / `incremental`**: `incremental_final_catchup_exceeded_pause_bound` — safe lower levels retained: `quiescent`, `code_only_if_same_repr`, `direct_if_certified`
- **stateful_collection@K=4096,dirty=512/tick / `incremental`**: `dirty_rate_lag_failed_to_converge` — safe lower levels retained: `quiescent`, `code_only_if_same_repr`, `direct_if_certified`
- **stateful_collection@K=4096,dirty=4096/tick / `incremental`**: `dirty_rate_lag_failed_to_converge` — safe lower levels retained: `quiescent`, `code_only_if_same_repr`, `direct_if_certified`

## 8. Deterministic Interruption Boundaries (24 / 24 Real Crash-Recovery Tests)

All **24/24** interruption boundary tests across all 3 witnesses passed with `single_authoritative_owner=true`, `missed_obligations=0`, `duplicate_logical_effects=0`, and `secret_leaks=0`.

| Witness | Boundary | Recovery Outcome | Recovery (ms) | Passed |
|---|---|---|---:|---|
| `stateless_transform` | `pre_preflight` | `aborted_pre_preflight_old_owner_intact` | 0.124 | `True` |
| `stateless_transform` | `pre_fence` | `refused_unfenced_old_owner_intact` | 0.19 | `True` |
| `stateless_transform` | `mid_capture` | `partial_capture_rejected_old_owner_intact` | 8.368 | `True` |
| `stateless_transform` | `mid_stage` | `rolled_back_after_journal_prepared` | 108.311 | `True` |
| `stateless_transform` | `pre_commit` | `rolled_back_after_state_before_outbox` | 120.43 | `True` |
| `stateless_transform` | `post_commit_pre_enable` | `finalized_committed_swap_new_owner_enabled` | 131.293 | `True` |
| `stateless_transform` | `mid_drain` | `resumed_mid_drain_exact_once_preserved` | 9.675 | `True` |
| `stateless_transform` | `mid_rollback` | `idempotent_rollback_verified` | 122.774 | `True` |
| `stateful_collection` | `pre_preflight` | `aborted_pre_preflight_old_owner_intact` | 0.11 | `True` |
| `stateful_collection` | `pre_fence` | `refused_unfenced_old_owner_intact` | 0.197 | `True` |
| `stateful_collection` | `mid_capture` | `partial_capture_rejected_old_owner_intact` | 6.011 | `True` |
| `stateful_collection` | `mid_stage` | `rolled_back_after_journal_prepared` | 229.734 | `True` |
| `stateful_collection` | `pre_commit` | `rolled_back_after_state_before_outbox` | 128.645 | `True` |
| `stateful_collection` | `post_commit_pre_enable` | `finalized_committed_swap_new_owner_enabled` | 132.344 | `True` |
| `stateful_collection` | `mid_drain` | `resumed_mid_drain_exact_once_preserved` | 10.011 | `True` |
| `stateful_collection` | `mid_rollback` | `idempotent_rollback_verified` | 129.804 | `True` |
| `durable_payment_lease` | `pre_preflight` | `aborted_pre_preflight_old_owner_intact` | 0.124 | `True` |
| `durable_payment_lease` | `pre_fence` | `refused_unfenced_old_owner_intact` | 1.663 | `True` |
| `durable_payment_lease` | `mid_capture` | `partial_capture_rejected_old_owner_intact` | 5.526 | `True` |
| `durable_payment_lease` | `mid_stage` | `rolled_back_after_journal_prepared` | 137.525 | `True` |
| `durable_payment_lease` | `pre_commit` | `rolled_back_after_state_before_outbox` | 158.486 | `True` |
| `durable_payment_lease` | `post_commit_pre_enable` | `finalized_committed_swap_new_owner_enabled` | 153.614 | `True` |
| `durable_payment_lease` | `mid_drain` | `resumed_mid_drain_exact_once_preserved` | 21.653 | `True` |
| `durable_payment_lease` | `mid_rollback` | `idempotent_rollback_verified` | 150.271 | `True` |

## 9. Progress Under 100 Successive Replacement Proposals

- Proposals received: `100`, authorized switches: `50`, dwell-deferred: `50`
- Foreground requests accepted/completed: `250/250`
- Max service gap: `12.765 ms` (bound: `50.0 ms`) → `progress_preserved=True`

## 10. Pre-Registered F4 Extension Hook (`AU-Y2`)

When `AU-H2`..`AU-H5` and `AU-X4` land, `AU-Y2` invokes:
```sh
python3 scripts/au_experiments/p5_replacement_cost/run_p5.py --arm f4 --f4-adapter <f4_adapter_bin> --run --json
```
The F4 arm reuses the exact pre-registered `protocol_p5.json` witnesses, pause/p99/progress bounds, refusal-separation accounting, and fail-closed qualification rules without altering a single baseline criterion.
