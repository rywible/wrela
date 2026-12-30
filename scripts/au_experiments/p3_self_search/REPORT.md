# AU-P3 Report — EXP-3: Can Search Improve Search?

> **Governance Notice (Mandatory):** This early diagnostic run uses the strongest available frozen **G4** controls before `AU-S2` exists. Per `docs/ARCHITECTURAL_UNIFICATION_PLAN.md` (§Contract H, §AU-P3, and §Baseline integrity and compounding), these runs **CANNOT qualify `M0` for `AU-L5`** and do **NOT** constitute an `R3` pass or installation authority (`authorizes_installation = false`, `blocks_f5 = false`, `sealed_au_s1_splits_accessed = false`). The editable `SearchProgramData` interpreter here is a starting experimental laboratory aligned with `AU-L1`, never a production search restriction.

## 1. Execution Context & Pinned Identities

- **Timestamp (UTC):** `2026-12-30T04:03:32Z`
- **Host:** `ip-172-31-3-39 (m7i.8xlarge)` (32 vCPUs, 123.8 GiB RAM, `Linux 7.0.0-1021-aws (x86_64)`)
- **Lean Toolchain:** `leanprover/lean4:v4.37.1`
- **Core Kernel ID (unchanged):** `b2a485f887539a191dfe739a8f58e0c9b97cf667fc56e08744750fdf20fb0a0a`
- **Runtime ID (unchanged):** `5039c26360205aa1da94b3effee69203fc0a3b4013a56bc597075ab5098cba5f`
- **Protocol SHA-256:** `59177d6dfcba4569f59f855d83f9b3948092573f8487c5633e35ece1daadf557` (seed `20260303`)
- **Dashboard Fragment `payload_sha256`:** `61e2e56f0bd301c5d282088a2136c34c68ce8d3d1325acbb1066da566ab6521e`
- **Panels (strictly public, 0 sealed AU-S1 access):** `calibration_dev` (8 tasks), `baseline_qualification` (8 tasks), `held_out_dev` (12 tasks) — 25 unique positive `BehaviorId`s verified live via `wrela check-spec` + 3 live-rejected negative refusal specs.

## 2. Executive Summary — Three Separated Outcomes

AU-P3 strictly separates **mechanical succession**, **productive per-task improvement**, and **net compounding** after charging ALL discovery, failed-attempt, qualification, and verification costs against a **matched incumbent continuation**:

| Arm | Dimension | State Mode | Coverage | Held-Out Mean (units/task) | Per-Task Savings | Discovery + Qual + Failed Cost | Net Savings @ H=12 (Observed) | Outcome 1: Mechanical Succession | Outcome 2: Productive Improvement | Outcome 3: Net Compounding @ H=12 | Break-Even Horizon (Tasks) | Losing Range (Tasks) |
|---|---|---|---:|---:|---:|---:|---:|:---:|:---:|:---:|---:|---|
| `strongest_g4_control` | Frozen G4 Baseline | static | 1.000 | 226.08 | 0.00 | 0 | 0 | n/a | n/a | n/a | n/a | n/a |
| `M0` (Incumbent) | Editable Seed | baseline | 1.000 | 226.08 | 0.00 | 0 | 0 | n/a | n/a | n/a | n/a | n/a |
| `M0_mech` | `dimension_1_mechanical` | `inherited_state` | 1.000 | 218.08 | +8.00 | 140 (0 failed) | -44 | `True` | `True` | `False` | 18 | `1..17` |
| `M1_inherited` | `dimension_2_algorithmic` | `inherited_state` | 1.000 | 103.25 | +122.83 | 9905 (5 failed) | -8431 | `True` | `True` | `False` | 81 | `1..80` |
| `M1_cold` | `dimension_2_algorithmic` | `cold_start` | 0.917 | 161.00 | +65.08 | 9905 (5 failed) | -9124 | `False` | `False` | `False` | None | `1..infinity` |
| `M2_inherited` | `dimension_2_algorithmic` | `inherited_state` | 1.000 | 83.75 | +142.33 | 13835 (9 failed) | -12127 | `True` | `True` | `False` | 98 | `1..97` |
| `M2_cold` | `dimension_2_algorithmic` | `cold_start` | 1.000 | 88.25 | +137.83 | 13835 (9 failed) | -12181 | `True` | `True` | `False` | 101 | `1..100` |

### Honest Conclusion on Net Compounding vs. Horizon

- **Mechanical Succession (`Outcome 1`):** `M1_inherited = True`, `M1_cold = False` (coverage `0.917`), `M2_inherited = True`, `M2_cold = True`. Qualified successors are content-addressed `AU-L1` `SearchProgramData` objects passing AST bounds, supervisor ceilings, strict structural novelty, independent qualification, and live execution with non-empty per-operator invocation logs on all 12 unseen `held_out_dev` tasks.
- **Productive Improvement (`Outcome 2`):** `M1_inherited = True` (`103.25` vs `M0` `226.08` units/task at 100% coverage; `M1_cold` honestly blocked at `0.917` coverage because Gen 1 relies on its inherited fixed-point weights to preserve full coverage), while `M2` achieves **100% matched coverage in BOTH modes**: `M2_inherited = True` (`83.75` units/task) and `M2_cold = True` (`88.25` units/task — pure structural AST operators!).
- **Net Compounding within Measured 12-Task Horizon (`Outcome 3`):** **FAILS HONESTLY (`false`)** for both `M1` and `M2` over `H = 12` held-out tasks once ALL discovery, failed attempts (`5` in Gen 1 + `4` in Gen 2), and qualification costs are charged:
  - `M1_inherited`: cumulative discovery + qualification cost = `9905` units; measured net @ 12 tasks = `-8431` units; **losing range = `1..80` tasks**; **break-even horizon = `81` stationary tasks**.
  - `M2_inherited`: cumulative lineage cost (`M0->M1` + `M1->M2`) = `13835` units; measured net @ 12 tasks = `-12127` units; **losing range = `1..97` tasks**; **break-even horizon = `98` stationary tasks** (`M2_cold`: break-even `101` tasks).
  - **Operational Policy Recommendation:** For short or non-stationary workloads below break-even, **retain fixed incumbent `M0` or profitable individual verified tools**; recursive self-search pays off only when amortized over stationary workloads exceeding the break-even horizon (projected, never counted as observed).

## 3. Clean Separation of Mechanical vs. Algorithmic Dimensions

- **Dimension 1 (`M0_mech` — Mechanical Implementation Cost):** Executes the exact same `M0` AST with identical candidate ordering, refutations, and proof attempts (`same_decision_trace_as_incumbent = True`, panel `decision_trace_digest = 5f499d5f58af1bde... == M0`). Pure spec-feature memoization & probe pre-indexing reduces mechanical overhead from `144` to `48` units (`algorithmic_gross_savings_units = 0`). Strictly NEVER credited as algorithmic discovery or recursive learning.
- **Dimension 2 (`M1`, `M2` — Algorithmic Search Changes):** Keeps uncached mechanical overhead per AST step identical to `M0` (`3` units/step), while genuinely transforming AST combinator structure, subgoal decomposition, lemma retrieval, e-graph normalization, and learned fixed-point ranking (`same_decision_trace_as_incumbent = False`, distinct `canonical_structural_ast_signature`).

## 4. Controls Matrix Verification

| Control | Expected Outcome | Observed Outcome | Diagnostic |
|---|---|---|---|
| `strongest_g4_control` vs `M0` | `M0` passes baseline qualification | `qualified = True` | `M0` coverage `1.000` == G4 `1.000`, units `1933` <= `1933` |
| `deliberately_weak_seed_negative_control` | **MUST FAIL** baseline qualification | `qualified = False` (`BASELINE_QUALIFICATION_FAILED:WEAK_SEED`) | coverage `0.000` vs `1.000`, units `1608` vs `1933` (coverage_below_strongest_g4 (0.0 < 1.0)) |
| `no_op_op_id_rename` | **MUST FAIL** structural novelty | `rejected = True` (`STRUCTURAL_NOVELTY_FAILED:NO_OP_RENAME`) | Identical `canonical_structural_ast_signature` despite renamed `op_id`s |
| `constant_tweak_only` | **MUST FAIL** structural novelty | `rejected = True` (`STRUCTURAL_NOVELTY_FAILED:CONSTANT_TWEAK_ONLY`) | Identical `canonical_structural_ast_signature` (numeric hyperparameter tweak only) |
| `inherited_state` vs `cold_start` (`M1`) | Separate state vs AST contribution | `M1_inherited` `103.25` (cov `1.000`) vs `M1_cold` `161.00` (cov `0.917`) | Pure structural AST (`cold_start`) coverage `0.917` (coverage regression -> blocked fail-closed; M1 depends on inherited learned weights for 100% coverage); inherited weights (`inherited_state_digest = 746ecb779cae4b68...`) reach `1.000` coverage at `103.25` units/task |
| `inherited_state` vs `cold_start` (`M2`) | Separate state vs AST contribution | `M2_inherited` `83.75` (cov `1.000`) vs `M2_cold` `88.25` (cov `1.000`) | Pure structural AST (`cold_start`) preserves `1.000` coverage and saves `+137.83`/task; inherited weights (`inherited_state_digest = c96fc685894b9a23...`) add `+4.50`/task |

## 5. Structural AST Diffs & Full Discovery Cost Ledgers

### Generation 1 (`M0 -> M1`: `g1_cand_07_hybrid_decomp_lemma_learned`)
- **Parent `program_id`:** `b1fa22ab361ef83c891982a95bd7c0051d65a0f659b4f6491f244d3666a9172a` -> **Child `program_id`:** `0ae5af57b0972e37a529756ad901e8598ba8be7704549142fc22a9829276d629`
- **Algorithm family:** `enumerative_beam` -> `hybrid_pipeline`
- **Added combinators:** `['conditional', 'parallel_portfolio']`; **Added operators:** `['meta_mutate_program', 'subgoal_decompose']`; **Added predicates:** `['is_refusal_spec']`
- **AST nodes / depth:** `5` -> `10` nodes; depth `2` -> `4`
- **Full cost ledger:** `8` proposals evaluated (`5` failed/rejected: `2` non-structural, `1` budget/schema, `2` coverage/worse) -> discovery + failed attempts = `7226` units + independent qualification = `2679` units = **`9905` total units**.

### Generation 2 (`M1 -> M2`: `g2_cand_05_spec_routed_egraph_and_scalar_fastpath`)
- **Parent `program_id`:** `0ae5af57b0972e37a529756ad901e8598ba8be7704549142fc22a9829276d629` -> **Child `program_id`:** `1f29efc8fe0417d9a108c5aec606c38b8fe7c4ba17c4fe8a6a5cc9be17c53c0c`
- **Algorithm family:** `hybrid_pipeline` -> `egraph_rewrite_saturation`
- **Added combinators:** `['bounded_repeat']`; **Added operators:** `['egraph_rewrite', 'lemma_retrieve']`; **Added predicates:** `['has_seq', 'is_transition']`
- **AST nodes / depth:** `10` -> `28` nodes; depth `4` -> `8`
- **Full cost ledger:** `6` proposals evaluated (`4` failed/rejected: `1` non-structural, `1` budget/schema, `2` coverage/worse) -> discovery + failed attempts = `2495` units + independent qualification = `1435` units = **`3930` stage units** (cumulative lineage total = **`13835` units**).

## 6. Matched Incumbent Continuation Curve (Observed vs. Projected Stationary Amortization)

| Horizon (Tasks) | Status | `M0` Continuation Cost | `M1_inherited` Total (incl. Discovery) | `M1` Net Savings | `M2_inherited` Total (incl. Cum. Discovery) | `M2` Net Savings |
|---:|---|---:|---:|---:|---:|---:|
| 12 | **OBSERVED (measured)** | 2713.0 | 11144.0 | -8431.0 | 14840.0 | -12127.0 |
| 24 | projected (stationary, non-observed) | 5426.0 | 12383.0 | -6957.0 | 15845.0 | -10419.0 |
| 48 | projected (stationary, non-observed) | 10852.0 | 14861.0 | -4009.0 | 17855.0 | -7003.0 |
| 96 | projected (stationary, non-observed) | 21704.0 | 19817.0 | +1887.0 | 21875.0 | -171.0 |
| 192 | projected (stationary, non-observed) | 43408.0 | 29729.0 | +13679.0 | 29915.0 | +13493.0 |
| 384 | projected (stationary, non-observed) | 86816.0 | 49553.0 | +37263.0 | 45995.0 | +40821.0 |
| 768 | projected (stationary, non-observed) | 173632.0 | 89201.0 | +84431.0 | 78155.0 | +95477.0 |

## 7. Real 6/6 Sandboxed Admissions on Representative Held-Out Tasks

Every representative verified task below passed live 6/6 sandboxed `wrela admit` under `bwrap + seccomp-bpf` in an isolated temporary `.cas/` store:

| Task ID | Target | Receipt ID | Quorum | Sandboxed | Admit Wall (s) | Live Oracle Parity |
|---|---|---|---|---:|---:|---|
| `ho_01_min_u64_rv64` | `rv64im` | `748b5edee0558875...` | `6/6` | `True` | 15.341 | 3/3 `wrela run` exact |
| `ho_02_smoke_add_u64_wasm` | `wasm_int` | `96a8463d81a20256...` | `6/6` | `True` | 21.643 | 2/2 `wrela run` exact |
| `ho_03_search_argmin_rv64` | `rv64im` | `5f3433a1ff8a947d...` | `6/6` | `True` | 17.408 | 6/6 Lean proof + spec checked |
| `ho_04_funded_ledger_rv64` | `rv64im` | `b56b4ce75618cd42...` | `6/6` | `True` | 22.625 | 6/6 Lean proof + spec checked |
| `ho_05_finite_dist_rv64` | `rv64im` | `544dc47e9edbc91f...` | `6/6` | `True` | 15.171 | 6/6 Lean proof + spec checked |
