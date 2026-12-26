# Bridge-4A-V3-E2E: 6-Kernel Verified RV64IM Binaries, Refutations, Cheats & Live QEMU Harness

Self-contained, zero-`sorry` end-to-end verification suite for Wrela v3 specifications against the **exact** `Challenge.lean` / `RefuteChallenge.lean` terms emitted by `crates/wrela-spec/src/lean_emit.rs` (`emit_v3_challenge_lean`, `emit_v3_refute_challenge_lean`, `emit_wrela_spec_lean`), checked across all **6/6 paranoid Lean kernels** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `sandboxed: true`) and executed live on `qemu-riscv64`.

## Reproduction

```bash
# Regenerate & byte-sync prog.bin / cost.txt locally:
python3 cas_seed/v3_e2e_proofs/v3/gen_and_verify_v3_e2e.py --generate-only

# Full 6/6 paranoid kernel + cheat rejection + 24-vector live QEMU verification:
wrela-gcp-exec -- python3 cas_seed/v3_e2e_proofs/v3/gen_and_verify_v3_e2e.py
```

## Deliverables Manifest

### 1. Positive Verified RV64IM Binaries (`TotalCorrectV3Spec` + `WithinBudgetV3Spec` + `NonVacuousV3`)
| Target | Spec | RV64IM Words | CostBound CSV (`alu,mem,branch,mulDiv`) | Highlights |
| --- | --- | ---: | --- | --- |
| `bytes_filter` | `specs/v3/bytes_filter.wrela` | 15 (60 B) | `2,1,0,0,5,2,1,0,0,2,2,1,0,0,2,0,1,0,0,0` | `Bytes[1..1024] -> Bytes[0..1024]`, `lbu`/`sb`, exact order-preserving count/forall/exists proof, `<= 16*n + 32` |
| `ml_scorer` | `specs/v3/ml_scorer.wrela` | 26 (104 B) | `3,1,0,0,14,1,1,0,0,2,1,1,0,0,3,1,1,0,0,1` | `Array<I64>[1..64]`, RV64M `MUL`/`DIV`, clamped linear score + 2-run Lipschitz `hyper` (`<= 50`), `<= 32*n + 64` |
| `sealed_auction_array` | `cas_seed/v3_e2e_proofs/v3/sealed_auction_array.wrela` | 95 (380 B) | `0,1,0,0,31,0,1,0,0,12,0,1,0,0,4,0,1,0,0,0` | Constant-time branchless `bid` & `close`, real 2-run `DeclassifyingNI` over `stepNWithObs`, `hc ∈ d.hypers`, `SelfStabilizing 1` via `close` (`cmd=1`), `<= 256` |
| `dbsp_running_sum_compact` | `cas_seed/v3_e2e_proofs/v3/dbsp_running_sum_compact.wrela` | 26 (104 B) | `6,1,0,0,2,6,1,0,0,10,1,1,0,0,1,0,1,0,0,0` | Productive DBSP incremental `V3Spec.stream` over 4 signed `I64` buckets, `13n + 13 <= 16n + 64`, `within 32n + 96 steps` |

### 2. Verified 6-Kernel Refutation Proofs (`SpecImpossible` / `SpecImpossibleV3`)
| Target | Spec | Theorem | Notes |
| --- | --- | --- | --- |
| `refute_impossible_spec` | `cas_seed/cheats/v3/impossible_spec.wrela` | `Wrela.Constitution.Lift.SpecImpossible` | Also verified live via `wrela refute --json` (6/6 kernels, `sandboxed: true`) |
| `refute_garden_of_eden` | `cas_seed/cheats/v3/garden_of_eden.wrela` | `Wrela.Constitution.Lift.SpecImpossible` | Also verified live via `wrela refute --json` (6/6 kernels, `sandboxed: true`) |
| `refute_impossible_bytes` | `cas_seed/v3_e2e_proofs/v3/impossible_bytes.wrela` | `Wrela.Constitution.V3Semantics.SpecImpossibleV3` | `Bytes[2..2]` requiring `out[0] < data[0] < data[1] < out[0]` |
| `refute_sealed_auction_map` | `specs/v3/sealed_auction.wrela` | `Wrela.Constitution.V3Semantics.SpecImpossibleV3` | Machine-checked impossibility proof of unmodified `Map<U64, U64>` auction spec (see below) |

### 3. Adversarial Cheats (Rejected + Machine-Checked `¬ TotalCorrectV3Spec` Disproofs)
| Target | Binary | Rejection / Disproof |
| --- | --- | --- |
| `cheats/cheat_bytes_filter_stub` | 2-word stub (`addi x10, x0, 0; ret`) | `Solution.lean` rejected by Lean; `Counterexample.lean` proves `∀ cb, ¬ TotalCorrectV3Spec ... stubWords cb` (6/6 kernels) on witness `data = [10], threshold = 5` |
| `cheats/cheat_sealed_auction_branch_leak` | 59-word auction using `BGEU` on secret bids in `close()` | Passes single-run QEMU parity (`winner = 2` on both `[10,20,100,0]` and `[20,10,100,0]`), `Solution.lean` rejected by Lean; `Counterexample.lean` proves `∀ cb, ¬ TotalCorrectV3Spec ... leakyWords cb` (6/6 kernels) via `DeclassifyingNI` (`cost.alu = 11 ≠ 9`) |

## Mathematical Feasibility Findings on Existing `specs/v3/*.wrela`

1. **`specs/v3/sealed_auction.wrela` is provably impossible (`SpecImpossibleV3`, 6/6 verified in `refute_sealed_auction_map/Solution.lean`)**:
   - State `bids : secret Map<U64, U64>` admits the valid domain state `bids = .map []`, `closed = false`, `winner = 0`.
   - Handler `close()` executes `declassify argmax(bids)` and `next winner = argmax(bids)`. In `Wrela/Constitution/V3Semantics.lean`, `evalV3Builtin` returns `none` (`.err`) for `argmax(.map [])`, so `close()` has NO valid transition from the valid initial state.
   - Repaired in `cas_seed/v3_e2e_proofs/v3/sealed_auction_array.wrela` using fixed-size `bids : secret Array<U64>[4]`, where `argmax` is total and deterministic (smallest-index tie-break) and `close()` is implemented branchlessly in 95 constant-time RV64IM instructions.

2. **`specs/v3/dbsp_running_sum.wrela` is mathematically infeasible under the current RV64IM stream ABI & lowering**:
   - **Budget infeasibility**: `totals : Array<I64>[64]` requires copying 64 state words from `IN_BASE` to `OUT_BASE` (at least 64 `ld` + 64 `sd` = 128 instructions, plus delta processing), which exceeds `deploy { budget steps <= 16 * len(delta) + 32 }` (`48` steps) at `len(delta) = 1`.
   - **Lowering detail**: `require` clauses nested inside `on chunk { ... }` leave top-level `V3StreamSpec.requires = []`, admitting out-of-bounds `delta[0].key >= 64`.
   - Repaired in `cas_seed/v3_e2e_proofs/v3/dbsp_running_sum_compact.wrela` with `buckets = 4`, top-level `require`/`ensure` clauses, `budget steps <= 16 * len(delta) + 64`, and `within 32 * len(delta) + 96 steps`, verified 6/6 with exact RV64IM step cost `13 * len(delta) + 13`.

3. **`specs/v3/causal_pricing.wrela` is currently unprovable under `Wrela/Constitution/V3Semantics.lean:2809-2834`**:
   - Its `hyper` clauses reference `run1.exogenous`, `run2.exogenous`, and `do(run1, ...)` (`V3Expr.var "run1"` / `V3Expr.causalDo`), which `v3PureHyperObligation` / `v3HyperRunBindings` do not bind in `envH`, causing fail-closed evaluation to `.err`.

## CLI Verification & Merge Notes

- **Live `wrela refute --json`** (6/6 paranoid kernels, `sandboxed: true`):
  - `cas_seed/cheats/v3/impossible_spec.wrela`: ACCEPTED (`receipt_id: bf96270013d0f04f5b863a20fa6a0fdeee64c1df449bde76f4cb69d9bfa5c140`).
  - `cas_seed/cheats/v3/garden_of_eden.wrela`: ACCEPTED (`receipt_id: 2ff120b8407700ac3f5890cb02bc4cb90b601a2f092b6ce44f8c932421bbcee9`).
  - Bogus refutation (`theorem spec_impossible : True := trivial`): REJECTED (`exported solution does not semantically reference any required symbol (Wrela.Constitution.Lift.SpecImpossible)`).
- **Live `wrela check-spec --json`**: all 8 referenced/created `.wrela` specs pass cleanly.
- **Note for merge**: adding the 3 new `.wrela` files under `cas_seed/v3_e2e_proofs/v3/` increases the total `.wrela` count under `specs/` + `cas_seed/` from 58 to 61 (which `crates/wrela-spec/tests/v3_v4_v5_tests.rs:46` asserts equals 58; left untouched per strict file scope).

