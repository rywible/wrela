# Bridge-4A-V3-E2E: Live `wrela` CLI 6-Kernel Verified RV64IM Binaries, Refutations, Cheats & Live QEMU Harness

Self-contained, zero-`sorry` end-to-end verification suite for Wrela v3 specifications running **LIVE** through `target/release/wrela try-proof`, `target/release/wrela admit --promote --cas <tmp>`, `target/release/wrela refute --cas <tmp>`, and `target/release/wrela inspect` across all **6/6 paranoid Lean kernels** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `sandboxed: true`), plus `bwrap`-sandboxed 6/6-kernel adversarial counterexamples and 24/24 live `qemu-riscv64` execution checks.

## Reproduction

```bash
# 1. Build release `wrela` CLI:
wrela-gcp-exec -- bash tools/run_guarded.sh cargo build --release --bin wrela

# 2. Regenerate & byte-sync prog.bin / cost.txt locally (optional):
PYTHONDONTWRITEBYTECODE=1 python3 cas_seed/e2e_proofs/extended/gen_and_verify_extended_e2e.py --generate-only

# 3. Full LIVE `wrela` CLI (4 admit --promote + 4 refute + 2 cheat rejections + 2 bwrap counterexamples) + 24/24 QEMU:
wrela-gcp-exec -- env PYTHONDONTWRITEBYTECODE=1 python3 cas_seed/e2e_proofs/extended/gen_and_verify_extended_e2e.py
```

## Deliverables Manifest

### 1. Positive Verified RV64IM Binaries (LIVE `wrela try-proof` + `wrela admit --promote` + `wrela inspect`, 6/6 Kernels)
| Target | Spec | RV64IM Words | CostBound CSV (`alu,mem,branch,mulDiv`) | Highlights |
| --- | --- | ---: | --- | --- |
| `bytes_filter` | `specs/algorithms/bytes_filter.wrela` | 15 (60 B) | `2,1,0,0,5,2,1,0,0,2,2,1,0,0,2,0,1,0,0,0` | `Bytes[1..1024] -> Bytes[0..1024]`, `lbu`/`sb`, exact order-preserving count/forall/exists proof, `<= 16*n + 32` |
| `ml_scorer` | `specs/algorithms/ml_scorer.wrela` | 26 (104 B) | `3,1,0,0,14,1,1,0,0,2,1,1,0,0,3,1,1,0,0,1` | `Array<I64>[1..64]`, RV64M `MUL`/`DIV`, clamped linear score + 2-run Lipschitz `hyper` (`<= 50`), `<= 32*n + 64` |
| `sealed_auction_array` | `cas_seed/e2e_proofs/extended/sealed_auction_array.wrela` | 95 (380 B) | `0,1,0,0,31,0,1,0,0,12,0,1,0,0,4,0,1,0,0,0` | Constant-time branchless `bid` & `close`, real 2-run `DeclassifyingNI` over `stepNWithObs`, `hc ∈ d.hypers`, `SelfStabilizing 1` via `close` (`cmd=1`), `<= 256` |
| `dbsp_running_sum_compact` | `cas_seed/e2e_proofs/extended/dbsp_running_sum_compact.wrela` | 26 (104 B) | `6,1,0,0,2,6,1,0,0,10,1,1,0,0,1,0,1,0,0,0` | Productive DBSP incremental `ExtSpec.stream` over 4 signed `I64` buckets, `13n + 13 <= 16n + 64`, `within 32n + 96 steps` |

### 2. Verified 6-Kernel Refutation Proofs (LIVE `wrela refute` + `wrela inspect`, 6/6 Kernels)
| Target | Spec | Theorem | Notes |
| --- | --- | --- | --- |
| `refute_impossible_spec` | `cas_seed/cheats/extended/impossible_spec.wrela` | `WrelaCore.Constitution.Lift.SpecImpossible` | Live `wrela refute` -> `.cas/heads/refutation/<bid>` (6/6 kernels, `sandboxed: true`) |
| `refute_garden_of_eden` | `cas_seed/cheats/extended/garden_of_eden.wrela` | `WrelaCore.Constitution.Lift.SpecImpossible` | Live `wrela refute` -> `.cas/heads/refutation/<bid>` (6/6 kernels, `sandboxed: true`) |
| `refute_impossible_bytes` | `cas_seed/e2e_proofs/extended/impossible_bytes.wrela` | `WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt` | `Bytes[2..2]` requiring `out[0] < data[0] < data[1] < out[0]`; live `wrela refute` (6/6) |
| `refute_sealed_auction_map` | `cas_seed/e2e_proofs/extended/impossible_sealed_auction_map.wrela` | `WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt` | Impossible `Map<U64, U64>` auction spec (`closed -> winner >= 4` contradicting canonical 4-slot map `argmax`); live `wrela refute` (6/6) |

### 3. Adversarial Cheats (LIVE `wrela admit --promote` Rejection + Zero `.cas/` Pollution + `bwrap` 6/6 Counterexamples)
| Target | Binary | Rejection / Disproof |
| --- | --- | --- |
| `cheats/cheat_bytes_filter_stub` | 2-word stub (`addi x10, x0, 0; ret`) | `Solution.lean` REJECTED by live `wrela admit --promote` with zero `.cas/` files created; `Counterexample.lean` proves `∀ cb, ¬ TotalCorrectExtSpec ... stubWords cb` (`bwrap` + 6/6 kernels) on witness `data = [10], threshold = 5` |
| `cheats/cheat_sealed_auction_branch_leak` | 59-word auction using `BGEU` on secret bids in `close()` | Passes single-run QEMU parity (`winner = 2` on both `[10,20,100,0]` and `[20,10,100,0]`), `Solution.lean` REJECTED by live `wrela admit --promote` with zero `.cas/` files created; `Counterexample.lean` proves `∀ cb, ¬ TotalCorrectExtSpec ... leakyWords cb` (`bwrap` + 6/6 kernels) via `DeclassifyingNI` (`cost.alu = 11 ≠ 9`) |

## Schema & Semantics Notes (Post-Audit-J1 / Audit-J2 on `main`)

1. **Universal Zkr entropy-tape quantification (`*_of_noSeed`)**: All 4 positive proofs lift their RV64IM proofs via `WrelaCore.Constitution.ExtendedSpec`'s `totalCorrectExtSpec_pure_of_noSeed`, `totalCorrectExtMachine_of_noSeed`, `totalCorrectExtSpec_stream_of_noSeed`, `extMachineHyperObligation_of_noSeed`, and `extMachineRecoverObligation_of_noSeed` using O(n) seed-free instruction proofs (`candidateWords_noSeed`).
2. **Audit-J1 C4 (`Map<U64, U64>` canonical 4-slot invariant)**: `ExtVal.hasTypeBool` now enforces canonical 4-slot key layout `[0#64, 1#64, 2#64, 3#64]` on `Map<U64, U64>`, making `specs/machines/sealed_auction.wrela` satisfiable (previously `.map []` caused `argmax(.map []) = .err`). The `refute_sealed_auction_map` target therefore refutes `cas_seed/e2e_proofs/extended/impossible_sealed_auction_map.wrela` (which adds `invariant closed -> (winner >= 4)` contradicting `argmax` returning a canonical slot key `< 4`).
3. **`specs/streams/dbsp_running_sum.wrela` vs `dbsp_running_sum_compact.wrela`**: `dbsp_running_sum_compact.wrela` uses `buckets = 4`, top-level `require`/`ensure` clauses, `budget steps <= 16 * len(delta) + 64`, and `within 32 * len(delta) + 96 steps`, verified 6/6 with exact RV64IM step cost `13 * len(delta) + 13`.
