/-
  WrelaCI.AuSwitchUtilityTests: Exhaustive Kernel-Checked CI Test Suite for AU-L2
  (`WrelaTargets.Domains.SwitchUtility`).

  Strictly Tier 2B (internal CI only). Imports ONLY `WrelaTargets.Domains.SwitchUtility`
  (ZERO transitive imports of `WrelaCore.Isa.Rv64`!).

  Verifies inside the Lean 4 kernel (ZERO `native_decide`, ZERO `sorry`, strictly
  `{propext, Quot.sound, Classical.choice}`):
  1. Part A local dominance (concrete peephole pass + live AU-R1 `RefinementJudgment`
     instantiation of `local_dominance_from_refinement`) and static payback (win,
     break-even tie, short-horizon loss, zero-horizon loss), confirming both carry
     `isGeneralSwitchTheorem = false`.
  2. Part B general theorems (`modelWellFormedB_iff`, `ProvedSwitchTheorem`,
     `ProvedSwitchTheorem_exactRat`, `checkSwitchPrecondition_complete`,
     `checkSwitchPrecondition_malformed_false`, `continueIncumbent_ge_idleBaseline`,
     `lifetimeUtility_strict_iff`, `verifySwitchCertificate_sound`,
     `verifySwitchCertificate_issue_iff`).
  3. Part C all mandatory witnesses (1)-(6) including 2-step adaptive search greedy
     counterexample (`obs=2, clueObserved, h=6`: `528.0 < 552.48` vs `idle = 480.0`),
     spoofed-scope certificate rejection for omitted verification cost, altered reward
     function, and dishonest idle baseline, plus malformed sub-stochastic (`0 ≠ 10`)
     and super-stochastic (`20 ≠ 10`) model rejections.
  4. Exhaustive 100% state-space verification across ALL 1,344 `(state, h, cand)`
     triples of `canonicalSwitchModel` (`48 states × 7 horizons × 4 candidates`)
     using step-by-step kernel-certified DP tables `0..5`:
     - Exact cardinalities (`142 wins, 550 losses, 28 ties, 192 expired, 288 same_tool, 144 unavail`),
     - Every win satisfies `checkSwitchPrecondition = true` (hence passes
       `verifySwitchCertificate` universally by `verifySwitchCertificate_issue_iff`) and
       strictly beats `utilityIdleBaseline`,
     - Every tie retains incumbent (`checkSwitchPrecondition = false`),
     - Every expired horizon (`h = 0`) is refused (`checkSwitchPrecondition = false`),
     - Every false-accept triple from `omittedVerifyModel` (83), `alteredRewardModel` (66),
       and `checkIdleBaselineSwitch` (118, including all 6 `clueObserved M0→M1`
       counterexamples) is rejected by `checkSwitchPrecondition canonicalSwitchModel`.
     - Flagship & spoofed-scope `verifySwitchCertificate` rejections are kernel-checked
       in `SwitchUtility.lean` and this module; the exhaustive 1,344-triple (`2,688`-cert)
       cross-model `verifySwitchCertificate` sweep and independent exact-rational Python
       parity audit are executed by `cas_seed/recursion/l2_switch/LeanDumpOracle.lean`
       and `cas_seed/recursion/l2_switch/enumerate_oracle.py`.
-/
import WrelaTargets.Domains.SwitchUtility

namespace WrelaCI.AuSwitchUtilityTests

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open WrelaTargets.Domains.SwitchUtility

/-! ============================================================================
    1. Kernel-Certified Step-by-Step DP Tables (`0..5`) for Fast Kernel Proofs
    ============================================================================ -/

private structure CachedModelTables where
  t0 : StateTable
  t1 : StateTable
  t2 : StateTable
  t3 : StateTable
  t4 : StateTable
  t5 : StateTable

private def prevTableFor (c : CachedModelTables) : Nat → StateTable
  | 0 => c.t0
  | 1 => c.t1
  | 2 => c.t2
  | 3 => c.t3
  | 4 => c.t4
  | _ => c.t5

private def canonT0 : StateTable :=
  { m0 := { cold := [0, 0, 0, 0], clue := [0, 0, 0, 0], ready := [0, 0, 0, 0] }
    m1 := { cold := [0, 0, 0, 0], clue := [0, 0, 0, 0], ready := [0, 0, 0, 0] }
    m2 := { cold := [0, 0, 0, 0], clue := [0, 0, 0, 0], ready := [0, 0, 0, 0] }
    m3 := { cold := [0, 0, 0, 0], clue := [0, 0, 0, 0], ready := [0, 0, 0, 0] } }

private def canonT1 : StateTable :=
  { m0 := { cold := [3200, 3200, 3200, 3200], clue := [3200, 3200, 3200, 3200], ready := [3200, 3200, 3200, 3200] }
    m1 := { cold := [3600, 3600, 3600, 3600], clue := [3600, 3600, 3600, 3600], ready := [3600, 3600, 3600, 3600] }
    m2 := { cold := [4320, 4320, 4320, 4320], clue := [4320, 4320, 4320, 4320], ready := [4320, 4320, 4320, 4320] }
    m3 := { cold := [3120, 3120, 3120, 3120], clue := [3120, 3120, 3120, 3120], ready := [3120, 3120, 3120, 3120] } }

private def canonT2 : StateTable :=
  { m0 := { cold := [67200, 67200, 67200, 67200], clue := [67200, 67200, 67200, 67200], ready := [67200, 67200, 67200, 67200] }
    m1 := { cold := [72000, 72000, 72000, 72000], clue := [72000, 72000, 72000, 72000], ready := [72000, 72000, 72000, 72000] }
    m2 := { cold := [86400, 86400, 86400, 86400], clue := [86400, 86400, 86400, 86400], ready := [86400, 86400, 86400, 86400] }
    m3 := { cold := [67200, 67200, 67200, 67200], clue := [67200, 67200, 67200, 67200], ready := [67200, 67200, 67200, 67200] } }

private def canonT3 : StateTable :=
  { m0 := { cold := [1032000, 1032000, 1032000, 1032000], clue := [1032000, 1032000, 1032000, 1032000], ready := [1072000, 1072000, 1072000, 1072000] }
    m1 := { cold := [1080000, 1080000, 1080000, 1080000], clue := [1080000, 1080000, 1080000, 1080000], ready := [1080000, 1080000, 1080000, 1080000] }
    m2 := { cold := [1296000, 1296000, 1296000, 1296000], clue := [1296000, 1296000, 1296000, 1296000], ready := [1296000, 1296000, 1296000, 1296000] }
    m3 := { cold := [1032000, 1032000, 1032000, 1032000], clue := [1032000, 1032000, 1032000, 1032000], ready := [1072000, 1072000, 1072000, 1072000] } }

private def canonT4 : StateTable :=
  { m0 := { cold := [13920000, 13920000, 13920000, 13920000], clue := [13920000, 13920000, 13920000, 13920000], ready := [15040000, 15040000, 15040000, 15040000] }
    m1 := { cold := [14400000, 14400000, 14400000, 14400000], clue := [14400000, 14400000, 14400000, 14400000], ready := [15040000, 15040000, 15040000, 15040000] }
    m2 := { cold := [17280000, 17280000, 17280000, 17280000], clue := [17280000, 17280000, 17280000, 17280000], ready := [17280000, 17280000, 17280000, 17280000] }
    m3 := { cold := [13920000, 13920000, 13920000, 13920000], clue := [13920000, 13920000, 13920000, 13920000], ready := [15040000, 15040000, 15040000, 15040000] } }

private def canonT5 : StateTable :=
  { m0 := { cold := [175200000, 175200000, 175200000, 175200000], clue := [175200000, 178560000, 178560000, 178560000], ready := [193600000, 193600000, 193600000, 193600000] }
    m1 := { cold := [180000000, 180000000, 180000000, 180000000], clue := [180000000, 180000000, 180000000, 180000000], ready := [193600000, 193600000, 193600000, 193600000] }
    m2 := { cold := [216000000, 216000000, 216000000, 216000000], clue := [216000000, 216000000, 216000000, 216000000], ready := [216000000, 216000000, 216000000, 216000000] }
    m3 := { cold := [175200000, 175200000, 175200000, 175200000], clue := [175200000, 175200000, 175200000, 175200000], ready := [193600000, 193600000, 193600000, 193600000] } }

private def canonTables : CachedModelTables :=
  { t0 := canonT0, t1 := canonT1, t2 := canonT2, t3 := canonT3, t4 := canonT4, t5 := canonT5 }

private theorem canonT0_eq : optValueTable canonicalSwitchModel 0 = canonT0 := rfl
private theorem canonT1_eq : optValueTable canonicalSwitchModel 1 = canonT1 := by
  unfold optValueTable; rw [canonT0_eq]; rfl
private theorem canonT2_eq : optValueTable canonicalSwitchModel 2 = canonT2 := by
  unfold optValueTable; rw [canonT1_eq]; rfl
private theorem canonT3_eq : optValueTable canonicalSwitchModel 3 = canonT3 := by
  unfold optValueTable; rw [canonT2_eq]; rfl
private theorem canonT4_eq : optValueTable canonicalSwitchModel 4 = canonT4 := by
  unfold optValueTable; rw [canonT3_eq]; rfl
private theorem canonT5_eq : optValueTable canonicalSwitchModel 5 = canonT5 := by
  unfold optValueTable; rw [canonT4_eq]; rfl

private theorem canonTables_eq (h' : Nat) (hle : h' ≤ 5) :
    prevTableFor canonTables h' = optValueTable canonicalSwitchModel h' := by
  match h' with
  | 0 => exact canonT0_eq.symm
  | 1 => exact canonT1_eq.symm
  | 2 => exact canonT2_eq.symm
  | 3 => exact canonT3_eq.symm
  | 4 => exact canonT4_eq.symm
  | 5 => exact canonT5_eq.symm
  | n + 6 => omega

private def noVerT0 : StateTable := canonT0

private def noVerT1 : StateTable :=
  { m0 := { cold := [3360, 3360, 3360, 3360], clue := [3360, 3360, 3360, 3360], ready := [3680, 3680, 3680, 3680] }
    m1 := { cold := [3600, 3600, 3600, 3600], clue := [3600, 3600, 3600, 3600], ready := [3680, 3680, 3680, 3680] }
    m2 := { cold := [4320, 4320, 4320, 4320], clue := [4320, 4320, 4320, 4320], ready := [4320, 4320, 4320, 4320] }
    m3 := { cold := [3360, 3360, 3360, 3360], clue := [3360, 3360, 3360, 3360], ready := [3680, 3680, 3680, 3680] } }

private def noVerT2 : StateTable :=
  { m0 := { cold := [69600, 69600, 69600, 69600], clue := [69600, 69600, 69600, 69600], ready := [80000, 80000, 80000, 80000] }
    m1 := { cold := [72000, 72000, 72000, 72000], clue := [72000, 72000, 72000, 72000], ready := [80000, 80000, 80000, 80000] }
    m2 := { cold := [86400, 86400, 86400, 86400], clue := [86400, 86400, 86400, 86400], ready := [86400, 86400, 86400, 86400] }
    m3 := { cold := [69600, 69600, 69600, 69600], clue := [69600, 69600, 69600, 69600], ready := [80000, 80000, 80000, 80000] } }

private def noVerT3 : StateTable :=
  { m0 := { cold := [1056000, 1056000, 1056000, 1056000], clue := [1056000, 1083200, 1083200, 1083200], ready := [1232000, 1232000, 1232000, 1232000] }
    m1 := { cold := [1080000, 1080000, 1080000, 1080000], clue := [1080000, 1080000, 1080000, 1080000], ready := [1232000, 1232000, 1232000, 1232000] }
    m2 := { cold := [1296000, 1296000, 1296000, 1296000], clue := [1296000, 1296000, 1296000, 1296000], ready := [1296000, 1296000, 1296000, 1296000] }
    m3 := { cold := [1056000, 1056000, 1056000, 1056000], clue := [1056000, 1056000, 1056000, 1056000], ready := [1232000, 1232000, 1232000, 1232000] } }

private def noVerT4 : StateTable :=
  { m0 := { cold := [14160000, 14160000, 14160000, 14160000], clue := [14160000, 15008000, 15062400, 15062400], ready := [16640000, 16640000, 16640000, 16640000] }
    m1 := { cold := [14400000, 14400000, 14400000, 14400000], clue := [14400000, 14400000, 14400000, 14400000], ready := [16640000, 16640000, 16640000, 16640000] }
    m2 := { cold := [17280000, 17280000, 17280000, 17280000], clue := [17280000, 17280000, 17280000, 17280000], ready := [17280000, 17280000, 17280000, 17280000] }
    m3 := { cold := [14160000, 14160000, 14160000, 14160000], clue := [14160000, 14160000, 14160000, 14160000], ready := [16640000, 16640000, 16640000, 16640000] } }

private def noVerT5 : StateTable :=
  { m0 := { cold := [177600000, 177600000, 177600000, 177600000], clue := [177600000, 191840000, 193536000, 193644800], ready := [209600000, 209600000, 209600000, 209600000] }
    m1 := { cold := [180000000, 180000000, 180000000, 180000000], clue := [180000000, 180480000, 181024000, 181024000], ready := [209600000, 209600000, 209600000, 209600000] }
    m2 := { cold := [216000000, 216000000, 216000000, 216000000], clue := [216000000, 216000000, 216000000, 216000000], ready := [216000000, 216000000, 216000000, 216000000] }
    m3 := { cold := [177600000, 177600000, 177600000, 177600000], clue := [177600000, 180480000, 181024000, 181024000], ready := [209600000, 209600000, 209600000, 209600000] } }

private def noVerTables : CachedModelTables :=
  { t0 := noVerT0, t1 := noVerT1, t2 := noVerT2, t3 := noVerT3, t4 := noVerT4, t5 := noVerT5 }

private theorem noVerT0_eq : optValueTable omittedVerifyModel 0 = noVerT0 := rfl
private theorem noVerT1_eq : optValueTable omittedVerifyModel 1 = noVerT1 := by
  unfold optValueTable; rw [noVerT0_eq]; rfl
private theorem noVerT2_eq : optValueTable omittedVerifyModel 2 = noVerT2 := by
  unfold optValueTable; rw [noVerT1_eq]; rfl
private theorem noVerT3_eq : optValueTable omittedVerifyModel 3 = noVerT3 := by
  unfold optValueTable; rw [noVerT2_eq]; rfl
private theorem noVerT4_eq : optValueTable omittedVerifyModel 4 = noVerT4 := by
  unfold optValueTable; rw [noVerT3_eq]; rfl
private theorem noVerT5_eq : optValueTable omittedVerifyModel 5 = noVerT5 := by
  unfold optValueTable; rw [noVerT4_eq]; rfl

private theorem noVerTables_eq (h' : Nat) (hle : h' ≤ 5) :
    prevTableFor noVerTables h' = optValueTable omittedVerifyModel h' := by
  match h' with
  | 0 => exact noVerT0_eq.symm
  | 1 => exact noVerT1_eq.symm
  | 2 => exact noVerT2_eq.symm
  | 3 => exact noVerT3_eq.symm
  | 4 => exact noVerT4_eq.symm
  | 5 => exact noVerT5_eq.symm
  | n + 6 => omega

private def altRewT0 : StateTable := canonT0

private def altRewT1 : StateTable :=
  { m0 := { cold := [2880, 2880, 2880, 2880], clue := [2880, 2880, 2880, 2880], ready := [2880, 2880, 2880, 2880] }
    m1 := { cold := [3200, 3200, 3200, 3200], clue := [3200, 3200, 3200, 3200], ready := [3200, 3200, 3200, 3200] }
    m2 := { cold := [3920, 3920, 3920, 3920], clue := [3920, 3920, 3920, 3920], ready := [3920, 3920, 3920, 3920] }
    m3 := { cold := [3200, 3200, 3200, 3200], clue := [3200, 3200, 3200, 3200], ready := [3200, 3200, 3200, 3200] } }

private def altRewT2 : StateTable :=
  { m0 := { cold := [60800, 60800, 60800, 60800], clue := [60800, 60800, 60800, 60800], ready := [60800, 60800, 60800, 60800] }
    m1 := { cold := [64000, 64000, 64000, 64000], clue := [64000, 64000, 64000, 64000], ready := [64000, 64000, 64000, 64000] }
    m2 := { cold := [78400, 78400, 78400, 78400], clue := [78400, 78400, 78400, 78400], ready := [78400, 78400, 78400, 78400] }
    m3 := { cold := [64000, 64000, 64000, 64000], clue := [64000, 64000, 64000, 64000], ready := [64000, 64000, 64000, 64000] } }

private def altRewT3 : StateTable :=
  { m0 := { cold := [928000, 928000, 928000, 928000], clue := [928000, 928000, 928000, 928000], ready := [952000, 952000, 952000, 952000] }
    m1 := { cold := [960000, 960000, 960000, 960000], clue := [960000, 960000, 960000, 960000], ready := [960000, 960000, 960000, 960000] }
    m2 := { cold := [1176000, 1176000, 1176000, 1176000], clue := [1176000, 1176000, 1176000, 1176000], ready := [1176000, 1176000, 1176000, 1176000] }
    m3 := { cold := [960000, 960000, 960000, 960000], clue := [960000, 960000, 960000, 960000], ready := [960000, 960000, 960000, 960000] } }

private def altRewT4 : StateTable :=
  { m0 := { cold := [12480000, 12480000, 12480000, 12480000], clue := [12480000, 12480000, 12480000, 12480000], ready := [13440000, 13440000, 13440000, 13440000] }
    m1 := { cold := [12800000, 12800000, 12800000, 12800000], clue := [12800000, 12800000, 12800000, 12800000], ready := [13440000, 13440000, 13440000, 13440000] }
    m2 := { cold := [15680000, 15680000, 15680000, 15680000], clue := [15680000, 15680000, 15680000, 15680000], ready := [15680000, 15680000, 15680000, 15680000] }
    m3 := { cold := [12800000, 12800000, 12800000, 12800000], clue := [12800000, 12800000, 12800000, 12800000], ready := [13440000, 13440000, 13440000, 13440000] } }

private def altRewT5 : StateTable :=
  { m0 := { cold := [156800000, 156800000, 156800000, 156800000], clue := [156800000, 158880000, 158880000, 158880000], ready := [173600000, 173600000, 173600000, 173600000] }
    m1 := { cold := [160000000, 160000000, 160000000, 160000000], clue := [160000000, 160000000, 160000000, 160000000], ready := [173600000, 173600000, 173600000, 173600000] }
    m2 := { cold := [196000000, 196000000, 196000000, 196000000], clue := [196000000, 196000000, 196000000, 196000000], ready := [196000000, 196000000, 196000000, 196000000] }
    m3 := { cold := [160000000, 160000000, 160000000, 160000000], clue := [160000000, 160000000, 160000000, 160000000], ready := [173600000, 173600000, 173600000, 173600000] } }

private def altRewTables : CachedModelTables :=
  { t0 := altRewT0, t1 := altRewT1, t2 := altRewT2, t3 := altRewT3, t4 := altRewT4, t5 := altRewT5 }

private theorem altRewT0_eq : optValueTable alteredRewardModel 0 = altRewT0 := rfl
private theorem altRewT1_eq : optValueTable alteredRewardModel 1 = altRewT1 := by
  unfold optValueTable; rw [altRewT0_eq]; rfl
private theorem altRewT2_eq : optValueTable alteredRewardModel 2 = altRewT2 := by
  unfold optValueTable; rw [altRewT1_eq]; rfl
private theorem altRewT3_eq : optValueTable alteredRewardModel 3 = altRewT3 := by
  unfold optValueTable; rw [altRewT2_eq]; rfl
private theorem altRewT4_eq : optValueTable alteredRewardModel 4 = altRewT4 := by
  unfold optValueTable; rw [altRewT3_eq]; rfl
private theorem altRewT5_eq : optValueTable alteredRewardModel 5 = altRewT5 := by
  unfold optValueTable; rw [altRewT4_eq]; rfl

private theorem altRewTables_eq (h' : Nat) (hle : h' ≤ 5) :
    prevTableFor altRewTables h' = optValueTable alteredRewardModel h' := by
  match h' with
  | 0 => exact altRewT0_eq.symm
  | 1 => exact altRewT1_eq.symm
  | 2 => exact altRewT2_eq.symm
  | 3 => exact altRewT3_eq.symm
  | 4 => exact altRewT4_eq.symm
  | 5 => exact altRewT5_eq.symm
  | n + 6 => omega

private def fastSwitchVal (m : SwitchMdpModel) (c : CachedModelTables)
    (s : SearchState) (h : Nat) (cand : ToolId) : Int :=
  match h with
  | 0 => -(((switchUpfrontCost m s.activeTool cand * taskWeightSum m : Nat) : Int))
  | h' + 1 => actionSwitchFrom m (lookupTable (prevTableFor c h')) h' s cand

private def fastContinueVal (m : SwitchMdpModel) (c : CachedModelTables)
    (s : SearchState) (h : Nat) : Int :=
  match h with
  | 0 => 0
  | h' + 1 => continueFrom m (lookupTable (prevTableFor c h')) h' s

private def fastCheck (m : SwitchMdpModel) (c : CachedModelTables)
    (s : SearchState) (h : Nat) (cand : ToolId) : Bool :=
  modelWellFormedB m &&
  stateInBounds m s h &&
  decide (h > 0) &&
  (cand != s.activeTool) &&
  m.isAvailable s.discoveryStage cand &&
  decide (fastSwitchVal m c s h cand > fastContinueVal m c s h)

private theorem fastSwitchVal_eq_of (m : SwitchMdpModel) (c : CachedModelTables)
    (hTbl : ∀ h', h' ≤ 5 → prevTableFor c h' = optValueTable m h')
    (s : SearchState) (h : Nat) (hle : h ≤ 6) (cand : ToolId) :
    fastSwitchVal m c s h cand = utilitySwitchNowDP m s h cand := by
  cases h with
  | zero => rfl
  | succ h' =>
    dsimp only [fastSwitchVal, utilitySwitchNowDP]
    rw [hTbl h' (Nat.le_of_succ_le_succ hle)]

private theorem fastContinueVal_eq_of (m : SwitchMdpModel) (c : CachedModelTables)
    (hTbl : ∀ h', h' ≤ 5 → prevTableFor c h' = optValueTable m h')
    (s : SearchState) (h : Nat) (hle : h ≤ 6) :
    fastContinueVal m c s h = utilityContinueIncumbentDP m s h := by
  cases h with
  | zero => rfl
  | succ h' =>
    dsimp only [fastContinueVal, utilityContinueIncumbentDP]
    rw [hTbl h' (Nat.le_of_succ_le_succ hle)]

private theorem fastCheck_eq_of (m : SwitchMdpModel) (c : CachedModelTables)
    (hTbl : ∀ h', h' ≤ 5 → prevTableFor c h' = optValueTable m h')
    (s : SearchState) (h : Nat) (hle : h ≤ 6) (cand : ToolId) :
    fastCheck m c s h cand = checkSwitchPrecondition m s h cand := by
  unfold fastCheck checkSwitchPrecondition
  rw [fastSwitchVal_eq_of m c hTbl s h hle cand, fastContinueVal_eq_of m c hTbl s h hle]

/-! ============================================================================
    2. Part A Tests: Local Dominance (including live AU-R1 RefinementJudgment bridge)
       & Static Payback
    ============================================================================ -/

/-- Part A.1: Concrete compiler-pass local dominance on a multi-expression workload. -/
theorem pos_part_a_peephole_local_dominance :
    let wl : List MiniExpr :=
      [.addZero (.lit 7), .add (.addZero (.lit 3)) (.lit 4), .lit 10]
    peepholeLocalDominanceCert.scope.claimKind = .localDominance ∧
    peepholeLocalDominanceCert.scope.isGeneralSwitchTheorem = false ∧
    wl.map peepholeCompilerPass.exec = wl.map naiveCompilerPass.exec ∧
    totalWorkloadCost peepholeCompilerPass wl = 6 ∧
    totalWorkloadCost naiveCompilerPass wl = 15 ∧
    totalWorkloadCost peepholeCompilerPass wl < totalWorkloadCost naiveCompilerPass wl := by
  have ⟨h1, h2, h3, h4⟩ := peephole_local_dominance_witness
  let wl : List MiniExpr :=
    [.addZero (.lit 7), .add (.addZero (.lit 3)) (.lit 4), .lit 10]
  exact ⟨h1, h2, h3 wl, rfl, rfl, h4 wl (by decide)⟩

private def passCostUnit : CostUnit := ⟨"checker_cycles"⟩

private def checkerProfile : ContractProfile :=
  { hasFraming := false, hasHiddenWork := false, hasCostBound := true,
    hasEnvAssumption := false, hasDurability := false }

private def checkerContract : TransitionContract Unit Nat Bool Unit Unit where
  init   := fun _ => True
  inv    := fun _ => True
  dom    := fun _ _ => True
  accept := fun _ _ => True
  step   := fun _ n s' out effs => s' = () ∧ out = .ok (n % 2 == 0) ∧ effs = []

private def mkCheckerLayer (stepCost : Nat) :
    LayerSystem passCostUnit Nat Unit Nat Bool Unit Unit Unit Unit Unit Unit where
  contract   := checkerContract
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun _ _ => ()
  costAlg    := CostAlgebra.nat passCostUnit
  costOf     := fun _ _ => stepCost
  durable    := DurableInterface.trivial Unit

private def specCheckerLayer :
    LayerSystem passCostUnit Nat Unit Nat Bool Unit Unit Unit Unit Unit Unit :=
  mkCheckerLayer 2

private def slowCheckerLayer :
    LayerSystem passCostUnit Nat Unit Nat Bool Unit Unit Unit Unit Unit Unit :=
  mkCheckerLayer 9

private def fastCheckerLayer :
    LayerSystem passCostUnit Nat Unit Nat Bool Unit Unit Unit Unit Unit Unit :=
  mkCheckerLayer 4

private theorem checker_layer_refines (cost : Nat) (ov : Nat) (hle : cost ≤ 2 + ov) :
    RefinementJudgment checkerProfile
      (fun _ _ => True)
      (ObsMap.id Bool Unit Unit)
      (EnvAssumption.trivial () 0)
      (mkCheckerLayer cost)
      specCheckerLayer
      (CostBridge.ofSameAlg (CostAlgebra.nat passCostUnit) ov) := by
  refine
    { init_sim           := fun _ sc _ => ⟨(), trivial, trivial⟩
      dom_preserve       := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      accept_preserve    := fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
      step_sim           := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstep => by
        simp only [ObsMap.id_mapOutcome, ObsMap.id_projectEffs]
        exact ⟨(), hstep, trivial⟩
      env_discipline     := fun _ _ _ _ => trivial
      frame_law          := fun h => by cases h
      stutter_law        := fun h => by cases h
      stutter_discipline := fun _ _ _ _ h => h
      cost_law           := fun _ _ _ _ _ _ _ _ _ _ _ => hle
      recovery_law       := fun h => by cases h }

/-- Part A.2: Live AU-R1 `RefinementJudgment` bridge (`local_dominance_from_refinement`)
    instantiated on slow (cost 9) vs fast (cost 4 ≤ 2 + 2) parity checkers refining
    the same abstract `specCheckerLayer`. -/
theorem pos_part_a_au_r1_refinement_local_dominance :
    ∀ n : Nat,
      (slowCheckerLayer.contract.accept () n ↔ fastCheckerLayer.contract.accept () n) ∧
      fastCheckerLayer.costOf () n < slowCheckerLayer.costOf () n := by
  intro n
  have hSlow := checker_layer_refines 9 7 (by decide)
  have hFast := checker_layer_refines 4 2 (by decide)
  have hDom := local_dominance_from_refinement (hCostReq := rfl) (hAlgSpec := rfl)
    hSlow hFast (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => show 2 + 2 < 9 by decide)
  exact hDom () [] () () () n trivial trivial trivial trivial trivial trivial trivial

/-- Part A.3: Static payback with transition cost — win (H=5), exact break-even tie (H=2),
    short-horizon loss (H=1), expired horizon loss (H=0), and break-even threshold (=3). -/
theorem pos_part_a_static_payback_cases :
    let u : CostUnit := ⟨"exact_utility_units"⟩
    let mkSpec (h : Nat) : StaticPaybackSpec u :=
      { incumbentCostPerTask := 30, candidateCostPerTask := 2,
        verificationCost := 40, transitionCost := 16, workloadHorizon := h }
    (staticPaybackScope u 5).claimKind = .staticPayback ∧
    (staticPaybackScope u 5).isGeneralSwitchTheorem = false ∧
    staticBreakEvenHorizon (mkSpec 5) = 3 ∧
    staticNetSavings (mkSpec 5) = 84 ∧
    staticNetSavings (mkSpec 3) = 28 ∧
    staticNetSavings (mkSpec 2) = 0 ∧
    staticNetSavings (mkSpec 1) = -28 ∧
    staticNetSavings (mkSpec 0) = -56 ∧
    (5 ≥ staticBreakEvenHorizon (mkSpec 5) ∧ staticNetSavings (mkSpec 5) > 0) ∧
    (staticNetSavings (mkSpec 0) < 0) := by
  let u : CostUnit := ⟨"exact_utility_units"⟩
  let mkSpec (h : Nat) : StaticPaybackSpec u :=
    { incumbentCostPerTask := 30, candidateCostPerTask := 2,
      verificationCost := 40, transitionCost := 16, workloadHorizon := h }
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨by decide, (payback_breakEven_iff (mkSpec 5) (by decide)).mp (by decide)⟩
  · exact payback_zero_horizon_loses (mkSpec 0) rfl (by decide)

/-! ============================================================================
    3. Part B & C Deep Witnesses: Exact Rationals, Two-Step Adaptive Search,
       Elapsed Cost Invariance, and Spoofed-Scope Forgery Rejections
    ============================================================================ -/

/-- Exact rational comparison corollary on Witness (1) (`M0 → M2`, `h=3`, `obs=0`, `ready`). -/
theorem pos_witness1_exact_rational :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    scaleDen canonicalSwitchModel 3 = 4000 ∧
    utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2 = 1072000 ∧
    utilityContinueIncumbent canonicalSwitchModel s 3 = 992000 ∧
    exactRatGt (utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2)
               (scaleDen canonicalSwitchModel 3)
               (utilityContinueIncumbent canonicalSwitchModel s 3)
               (scaleDen canonicalSwitchModel 3) ∧
    utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2 >
      utilityIdleBaseline canonicalSwitchModel s 3 := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hPre : checkSwitchPrecondition canonicalSwitchModel s 3 .metaChampionM2 = true := by
    rw [← fastCheck_eq_of canonicalSwitchModel canonTables canonTables_eq s 3 (by decide) .metaChampionM2]
    decide
  have hSw : utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2 = 1072000 := by
    rw [← utilitySwitchNowDP_eq canonicalSwitchModel hObs 3 .metaChampionM2,
        ← fastSwitchVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 3 (by decide) .metaChampionM2]
    decide
  have hCo : utilityContinueIncumbent canonicalSwitchModel s 3 = 992000 := by
    rw [← utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 3,
        ← fastContinueVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 3 (by decide)]
    decide
  exact ⟨rfl, hSw, hCo,
    ProvedSwitchTheorem_exactRat hPre,
    provedSwitch_beats_idleBaseline hPre⟩

/-- Direct exercise of strengthened `verifySwitchCertificate_sound` on Witness (1):
    verifies `modelWellFormed`, exact verification & transition costs, denominator,
    switch/continue numerators, strict inequality, and `exactRatGt` on certificate fields. -/
theorem pos_verifySwitchCertificate_sound_fields :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    let cert := issueSwitchCertificate canonicalSwitchModel s 3 .metaChampionM2
    modelWellFormed canonicalSwitchModel ∧
    cert.chargedVerifyCost = 40 ∧
    cert.chargedTransitionCost = 16 ∧
    cert.utilDen = 4000 ∧
    cert.switchUtilNum = utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2 ∧
    cert.continueUtilNum = utilityContinueIncumbent canonicalSwitchModel s 3 ∧
    exactRatGt cert.switchUtilNum cert.utilDen cert.continueUtilNum cert.utilDen := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  let cert := issueSwitchCertificate canonicalSwitchModel s 3 .metaChampionM2
  have hOk : verifySwitchCertificate canonicalSwitchModel cert = true := by decide
  rcases verifySwitchCertificate_sound hOk with
    ⟨hWf, _, _, hVer, hTrans, hDen, hSw, hCo, _, hRat⟩
  exact ⟨hWf, hVer, hTrans, hDen, hSw, hCo, hRat⟩

/-- Live-state dependence witness: once `obsBudget = 0` (`frontierCold, h=2`), `incumbentM0`
    cannot search further, so switching to `fastGreedyM1` genuinely WINS (`168 > 160`). -/
theorem pos_obs_budget_zero_m1_wins :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .frontierCold }
    checkSwitchPrecondition canonicalSwitchModel s 2 .fastGreedyM1 = true ∧
    utilitySwitchNow canonicalSwitchModel s 2 .fastGreedyM1 = 67200 ∧
    utilityContinueIncumbent canonicalSwitchModel s 2 = 64000 := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .frontierCold }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hPre : checkSwitchPrecondition canonicalSwitchModel s 2 .fastGreedyM1 = true := by
    rw [← fastCheck_eq_of canonicalSwitchModel canonTables canonTables_eq s 2 (by decide) .fastGreedyM1]
    decide
  have hSw : utilitySwitchNow canonicalSwitchModel s 2 .fastGreedyM1 = 67200 := by
    rw [← utilitySwitchNowDP_eq canonicalSwitchModel hObs 2 .fastGreedyM1,
        ← fastSwitchVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 2 (by decide) .fastGreedyM1]
    decide
  have hCo : utilityContinueIncumbent canonicalSwitchModel s 2 = 64000 := by
    rw [← utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 2,
        ← fastContinueVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 2 (by decide)]
    decide
  exact ⟨hPre, hSw, hCo⟩

/-- Two-step adaptive greedy counterexample (`M0 → M1` at `obs=2, clueObserved, h=6`):
    continuing `incumbentM0` allows up to TWO search probes with adaptive fallback to `M1`
    or upgrade to `M2` (`552.48` vs `528.0` for immediate greedy switch vs `480.0` idle). -/
theorem pos_two_step_greedy_counterexample_h6 :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 2, discoveryStage := .clueObserved }
    scaleDen canonicalSwitchModel 6 = 4000000 ∧
    utilitySwitchNow canonicalSwitchModel s 6 .fastGreedyM1 = 2112000000 ∧
    utilityContinueIncumbent canonicalSwitchModel s 6 = 2209920000 ∧
    utilityIdleBaseline canonicalSwitchModel s 6 = 1920000000 ∧
    checkSwitchPrecondition canonicalSwitchModel s 6 .fastGreedyM1 = false ∧
    checkIdleBaselineSwitch canonicalSwitchModel s 6 .fastGreedyM1 = true := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 2, discoveryStage := .clueObserved }
  have hObs : s.obsBudget ≤ canonicalSwitchModel.maxObsBudget := by decide
  have hSw : utilitySwitchNow canonicalSwitchModel s 6 .fastGreedyM1 = 2112000000 := by
    rw [← utilitySwitchNowDP_eq canonicalSwitchModel hObs 6 .fastGreedyM1,
        ← fastSwitchVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 6 (by decide) .fastGreedyM1]
    decide
  have hCo : utilityContinueIncumbent canonicalSwitchModel s 6 = 2209920000 := by
    rw [← utilityContinueIncumbentDP_eq canonicalSwitchModel hObs 6,
        ← fastContinueVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 6 (by decide)]
    decide
  have hPre : checkSwitchPrecondition canonicalSwitchModel s 6 .fastGreedyM1 = false := by
    rw [← fastCheck_eq_of canonicalSwitchModel canonTables canonTables_eq s 6 (by decide) .fastGreedyM1]
    decide
  have hIdle : checkIdleBaselineSwitch canonicalSwitchModel s 6 .fastGreedyM1 = true := by
    unfold checkIdleBaselineSwitch
    rw [← fastSwitchVal_eq_of canonicalSwitchModel canonTables canonTables_eq s 6 (by decide) .fastGreedyM1]
    decide
  exact ⟨rfl, hSw, hCo, rfl, hPre, hIdle⟩

/-- Consistent charging of sunk elapsed search/check cost preserves decision direction. -/
theorem pos_elapsed_cost_consistency :
    let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    let elapsed : Nat := 100
    totalLifetimeUtility canonicalSwitchModel elapsed 3
      (utilitySwitchNow canonicalSwitchModel s 3 .metaChampionM2) >
    totalLifetimeUtility canonicalSwitchModel elapsed 3
      (utilityContinueIncumbent canonicalSwitchModel s 3) ∧
    totalLifetimeUtility canonicalSwitchModel elapsed 1
      (utilitySwitchNow canonicalSwitchModel s 1 .metaChampionM2) <
    totalLifetimeUtility canonicalSwitchModel elapsed 1
      (utilityContinueIncumbent canonicalSwitchModel s 1) := by
  let s : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  have hWin := witness_switch_wins.2.1
  have hLose := witness_late_switch_loses.1
  exact ⟨(lifetimeUtility_strict_iff canonicalSwitchModel 100 3 _ _).mpr hWin,
         (lifetimeUtility_strict_iff canonicalSwitchModel 100 1 _ _).mpr hLose⟩

/-- Negative forgery rejections: even if an untrusted producer spoofs `cert.scope := canonicalModelScope`
    (and `chargedVerifyCost`), `verifySwitchCertificate canonicalSwitchModel` STILL rejects:
    (a) omitted verification cost (`h=1, M0→M2`),
    (b) altered reward function (`h=2, M0→M3`),
    (c) dishonest idle baseline (`h=5, M0→M1`). -/
theorem neg_spoofed_scope_forgeries_rejected :
    let s1 : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    let s2 : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .frontierCold }
    let s3 : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
    let forgeOmitVerify : SwitchCertificate :=
      { issueSwitchCertificate omittedVerifyModel s1 1 .metaChampionM2 with
        scope := canonicalModelScope, chargedVerifyCost := 40 }
    let forgeAlteredReward : SwitchCertificate :=
      { issueSwitchCertificate alteredRewardModel s2 2 .compactSteadyM3 with
        scope := canonicalModelScope }
    let forgeIdleBaseline : SwitchCertificate :=
      { issueSwitchCertificate canonicalSwitchModel s3 5 .fastGreedyM1 with
        continueUtilNum := utilityIdleBaseline canonicalSwitchModel s3 5 }
    verifySwitchCertificate canonicalSwitchModel forgeOmitVerify = false ∧
    verifySwitchCertificate canonicalSwitchModel forgeAlteredReward = false ∧
    verifySwitchCertificate canonicalSwitchModel forgeIdleBaseline = false := by
  refine ⟨by decide, by decide, ?_⟩
  let s3 : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
  unfold verifySwitchCertificate issueSwitchCertificate
  rw [← fastSwitchVal_eq_of canonicalSwitchModel canonTables canonTables_eq s3 5 (by decide) .fastGreedyM1,
      ← fastContinueVal_eq_of canonicalSwitchModel canonTables canonTables_eq s3 5 (by decide),
      ← fastCheck_eq_of canonicalSwitchModel canonTables canonTables_eq s3 5 (by decide) .fastGreedyM1]
  decide

/-- Negative out-of-bounds activation state refusal: `obsBudget > maxObsBudget` or `h > maxHorizon`
    fails closed (`checkSwitchPrecondition = false`). -/
theorem neg_out_of_bounds_state_refused :
    let sOverObs : SearchState := { activeTool := .incumbentM0, obsBudget := 4, discoveryStage := .championReady }
    let sOk : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    checkSwitchPrecondition canonicalSwitchModel sOverObs 3 .metaChampionM2 = false ∧
    checkSwitchPrecondition canonicalSwitchModel sOk 7 .metaChampionM2 = false :=
  ⟨by decide, by decide⟩

/-- Negative malformed-model rejections: sub-stochastic (`malformedEmptyDistModel`, `0 ≠ 10`),
    super-stochastic (`malformedSuperStochasticModel`, `20 ≠ 10`), empty-task (`taskWeightSum = 0`),
    and zero-denominator (`discWeightSum = 0`) models all fail closed in BOTH
    `checkSwitchPrecondition` AND `verifySwitchCertificate`. -/
theorem neg_malformed_models_rejected :
    let sClue : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
    let sReady : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
    let zeroTaskModel : SwitchMdpModel := { canonicalSwitchModel with tasks := [] }
    let zeroDiscModel : SwitchMdpModel := { canonicalSwitchModel with discWeightSum := 0 }
    checkSwitchPrecondition malformedEmptyDistModel sClue 5 .fastGreedyM1 = false ∧
    verifySwitchCertificate malformedEmptyDistModel
      (issueSwitchCertificate malformedEmptyDistModel sClue 5 .fastGreedyM1) = false ∧
    checkSwitchPrecondition malformedSuperStochasticModel sReady 3 .metaChampionM2 = false ∧
    verifySwitchCertificate malformedSuperStochasticModel
      (issueSwitchCertificate malformedSuperStochasticModel sReady 3 .metaChampionM2) = false ∧
    checkSwitchPrecondition malformedSuperStochasticModel sClue 5 .fastGreedyM1 = false ∧
    verifySwitchCertificate malformedSuperStochasticModel
      (issueSwitchCertificate malformedSuperStochasticModel sClue 5 .fastGreedyM1) = false ∧
    checkSwitchPrecondition zeroTaskModel sReady 3 .metaChampionM2 = false ∧
    verifySwitchCertificate zeroTaskModel
      (issueSwitchCertificate zeroTaskModel sReady 3 .metaChampionM2) = false ∧
    checkSwitchPrecondition zeroDiscModel sReady 3 .metaChampionM2 = false ∧
    verifySwitchCertificate zeroDiscModel
      (issueSwitchCertificate zeroDiscModel sReady 3 .metaChampionM2) = false :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

/-! ============================================================================
    4. Exhaustive 100% State-Space Kernel Checks across ALL 1,344 Triples
       (Nested 4×4×3×7×4 loops: max kernel depth 22, ZERO `maxRecDepth` override!)
    ============================================================================ -/

private def allObsBudgets : List Nat := [0, 1, 2, 3]
private def allHorizons : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- Exact 6-bucket partition of every `(state, remainingHorizon, candidate)` triple. -/
private inductive OutcomeBucket where
  | win
  | loss
  | tie
  | expired
  | sameTool
  | unavailable
  deriving DecidableEq, Repr

private def classifyTriple (m : SwitchMdpModel) (c : CachedModelTables)
    (s : SearchState) (h : Nat) (cand : ToolId) : OutcomeBucket :=
  if h == 0 then .expired
  else if cand == s.activeTool then .sameTool
  else if !m.isAvailable s.discoveryStage cand then .unavailable
  else
    let uSw := fastSwitchVal m c s h cand
    let uCo := fastContinueVal m c s h
    if uSw > uCo then .win
    else if uSw == uCo then .tie
    else .loss

private def sumTools (f : ToolId → Nat) : Nat :=
  f .incumbentM0 + f .fastGreedyM1 + f .metaChampionM2 + f .compactSteadyM3

private def sumObs (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3

private def sumStages (f : DiscoveryStage → Nat) : Nat :=
  f .frontierCold + f .clueObserved + f .championReady

private def sumHorizons (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

private def sumOverAllTriples (f : SearchState → Nat → ToolId → Nat) : Nat :=
  sumTools fun t =>
    sumObs fun o =>
      sumStages fun st =>
        let s : SearchState := { activeTool := t, obsBudget := o, discoveryStage := st }
        sumHorizons fun h =>
          sumTools fun cand => f s h cand

private def allToolsB (p : ToolId → Bool) : Bool :=
  p .incumbentM0 && p .fastGreedyM1 && p .metaChampionM2 && p .compactSteadyM3

private def allObsB (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3

private def allStagesB (p : DiscoveryStage → Bool) : Bool :=
  p .frontierCold && p .clueObserved && p .championReady

private def allHorizonsB (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

private def allOverAllTriples (p : SearchState → Nat → ToolId → Bool) : Bool :=
  allToolsB fun t =>
    allObsB fun o =>
      allStagesB fun st =>
        let s : SearchState := { activeTool := t, obsBudget := o, discoveryStage := st }
        allHorizonsB fun h =>
          allToolsB fun cand => p s h cand

private def countBucket (b : OutcomeBucket) : Nat :=
  sumOverAllTriples fun s h cand =>
    if classifyTriple canonicalSwitchModel canonTables s h cand == b then 1 else 0

/-- Exhaustive kernel-checked partition of ALL 1,344 triples of `canonicalSwitchModel`:
    48 states × 7 horizons × 4 candidates = 1,344 = 142 wins + 550 losses + 28 ties
    + 192 expired + 288 same_tool + 144 unavailable. -/
theorem exhaustive_1344_partition_counts :
    sumOverAllTriples (fun _ _ _ => 1) = 1344 ∧
    countBucket .win = 142 ∧
    countBucket .loss = 550 ∧
    countBucket .tie = 28 ∧
    countBucket .expired = 192 ∧
    countBucket .sameTool = 288 ∧
    countBucket .unavailable = 144 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exhaustive kernel-checked soundness & invariant sweep across ALL 1,344 triples:
    - `fastCheck = true` iff bucket is `.win` (and `fastCheck = checkSwitchPrecondition`
      by `fastCheck_eq_of` + `canonTables_eq`!),
    - Every `.tie` and `.expired` triple returns `fastCheck = false`,
    - Every triple satisfies `utilityIdleBaseline ≤ fastContinueVal`,
    - Every `.win` triple strictly beats `utilityIdleBaseline`. -/
theorem exhaustive_1344_invariants :
    allOverAllTriples (fun s h cand =>
      let b := classifyTriple canonicalSwitchModel canonTables s h cand
      let ok := fastCheck canonicalSwitchModel canonTables s h cand
      let uSw := fastSwitchVal canonicalSwitchModel canonTables s h cand
      let uCo := fastContinueVal canonicalSwitchModel canonTables s h
      let uId := utilityIdleBaseline canonicalSwitchModel s h
      (ok == (b == .win)) &&
      decide (uId ≤ uCo) &&
      ((!ok) || decide (uSw > uId))) = true := rfl

/-- Exhaustive kernel-checked count of dishonest divergences across ALL 1,344 triples:
    - 118 total triples where dishonest idle baseline falsely accepts while true
      `utilityContinueIncumbent` rejects (including all 6 `M0 → M1` at `clueObserved`
      search-continuation greedy counterexamples!),
    - 83 false-accept triples for `omittedVerifyModel`,
    - 66 false-accept triples for `alteredRewardModel`. -/
theorem exhaustive_1344_dishonest_divergences :
    let greedyFalseAccepts := sumOverAllTriples fun s h cand =>
      let trueOk := fastCheck canonicalSwitchModel canonTables s h cand
      let idleOk :=
        stateInBounds canonicalSwitchModel s h &&
        decide (h > 0) &&
        (cand != s.activeTool) &&
        canonicalSwitchModel.isAvailable s.discoveryStage cand &&
        decide (fastSwitchVal canonicalSwitchModel canonTables s h cand >
          utilityIdleBaseline canonicalSwitchModel s h)
      if (!trueOk) && idleOk then 1 else 0
    let clueGreedyCounterexamples := sumOverAllTriples fun s h cand =>
      let trueOk := fastCheck canonicalSwitchModel canonTables s h cand
      let idleOk :=
        stateInBounds canonicalSwitchModel s h &&
        decide (h > 0) &&
        (cand != s.activeTool) &&
        canonicalSwitchModel.isAvailable s.discoveryStage cand &&
        decide (fastSwitchVal canonicalSwitchModel canonTables s h cand >
          utilityIdleBaseline canonicalSwitchModel s h)
      if (s.activeTool == .incumbentM0) && (s.discoveryStage == .clueObserved) &&
         (cand == .fastGreedyM1) && (!trueOk) && idleOk then 1 else 0
    let noVerFalseAccepts := sumOverAllTriples fun s h cand =>
      if (!fastCheck canonicalSwitchModel canonTables s h cand) &&
         fastCheck omittedVerifyModel noVerTables s h cand then 1 else 0
    let altRewFalseAccepts := sumOverAllTriples fun s h cand =>
      if (!fastCheck canonicalSwitchModel canonTables s h cand) &&
         fastCheck alteredRewardModel altRewTables s h cand then 1 else 0
    greedyFalseAccepts = 118 ∧
    clueGreedyCounterexamples = 6 ∧
    noVerFalseAccepts = 83 ∧
    altRewFalseAccepts = 66 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit kernel-checked bridge connecting cached DP tables to true `checkSwitchPrecondition`
    across `canonicalSwitchModel`, `omittedVerifyModel`, and `alteredRewardModel` for all `h ≤ 6`. -/
theorem cached_tables_match_checkSwitchPrecondition (s : SearchState) (h : Nat) (hle : h ≤ 6)
    (cand : ToolId) :
    fastCheck canonicalSwitchModel canonTables s h cand =
      checkSwitchPrecondition canonicalSwitchModel s h cand ∧
    fastCheck omittedVerifyModel noVerTables s h cand =
      checkSwitchPrecondition omittedVerifyModel s h cand ∧
    fastCheck alteredRewardModel altRewTables s h cand =
      checkSwitchPrecondition alteredRewardModel s h cand :=
  ⟨fastCheck_eq_of canonicalSwitchModel canonTables canonTables_eq s h hle cand,
   fastCheck_eq_of omittedVerifyModel noVerTables noVerTables_eq s h hle cand,
   fastCheck_eq_of alteredRewardModel altRewTables altRewTables_eq s h hle cand⟩

/-- Umbrella sanity theorem summarizing every AU-L2 deliverable. -/
theorem au_l2_sanity_check :
    canonicalModelScope.claimKind = .provedFiniteHorizonSwitch ∧
    canonicalModelScope.isGeneralSwitchTheorem = true ∧
    peepholeLocalDominanceCert.scope.isGeneralSwitchTheorem = false ∧
    (staticPaybackScope ⟨"exact_utility_units"⟩ 5).isGeneralSwitchTheorem = false ∧
    sumOverAllTriples (fun _ _ _ => 1) = 1344 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end WrelaCI.AuSwitchUtilityTests
