/-
  cas_seed/recursion/l2_switch/LeanDumpOracle.lean

  Executable Lean 4 dumper for AU-L2 exhaustive state-space cross-verification.
  Imports ONLY `WrelaTargets.Domains.SwitchUtility` and emits deterministic JSON
  covering 100% of the frozen canonical state space (48 states × 7 horizons × 4 candidates
  = 1,344 triples) for:
    - `canonicalSwitchModel` (true full-continuation model),
    - `omittedVerifyModel` (dishonest omitted verification cost),
    - `alteredRewardModel` (dishonest altered reward function),
    - `checkIdleBaselineSwitch` (dishonest idle baseline forced to stop searching),
  plus exact timing of `checkSwitchPrecondition` and `verifySwitchCertificate`.
-/
import WrelaTargets.Domains.SwitchUtility

open WrelaTargets.Domains.SwitchUtility

private def toolName : ToolId → String
  | .incumbentM0     => "incumbentM0"
  | .fastGreedyM1    => "fastGreedyM1"
  | .metaChampionM2  => "metaChampionM2"
  | .compactSteadyM3 => "compactSteadyM3"

private def stageName : DiscoveryStage → String
  | .frontierCold  => "frontierCold"
  | .clueObserved  => "clueObserved"
  | .championReady => "championReady"

private def boolJson (b : Bool) : String :=
  if b then "true" else "false"

private def escapeJson (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

private def claimKindStr : SwitchClaimKind → String
  | .localDominance            => "localDominance"
  | .staticPayback             => "staticPayback"
  | .provedFiniteHorizonSwitch => "provedFiniteHorizonSwitch"

private def scopeJson (sc : ModelScope) : String :=
  "{" ++
  s!"\"model_id\":\"{escapeJson sc.modelId}\"," ++
  s!"\"claim_kind\":\"{claimKindStr sc.claimKind}\"," ++
  s!"\"cost_unit\":\"{escapeJson sc.costUnit.tag}\"," ++
  s!"\"max_horizon\":{sc.maxHorizon}," ++
  s!"\"is_general_switch_theorem\":{boolJson sc.isGeneralSwitchTheorem}," ++
  s!"\"scope_note\":\"{escapeJson sc.scopeNote}\"" ++
  "}"

def main : IO Unit := do
  let obsList : List Nat := [0, 1, 2, 3]
  let horizons : List Nat := [0, 1, 2, 3, 4, 5, 6]

  -- Measure uncached per-decision wall time across all 1,344 triples directly via
  -- `checkSwitchPrecondition canonicalSwitchModel s h cand`.
  let t0 ← IO.monoNanosNow
  let mut rows : Array String := Array.mkEmpty 1344
  let mut trueWins : Nat := 0
  let mut certChecksPassed : Nat := 0
  for t in allTools do
    for o in obsList do
      for st in allStages do
        let s : SearchState := { activeTool := t, obsBudget := o, discoveryStage := st }
        for h in horizons do
          let den := scaleDen canonicalSwitchModel h
          let uCo := utilityContinueIncumbentDP canonicalSwitchModel s h
          let uId := utilityIdleBaseline canonicalSwitchModel s h
          let uCoNoVer := utilityContinueIncumbentDP omittedVerifyModel s h
          let uCoAltRew := utilityContinueIncumbentDP alteredRewardModel s h
          let denAltRew := scaleDen alteredRewardModel h
          for cand in allTools do
            let uSw := utilitySwitchNowDP canonicalSwitchModel s h cand
            let pre := checkSwitchPrecondition canonicalSwitchModel s h cand
            let cert := issueSwitchCertificate canonicalSwitchModel s h cand
            let certOk := verifySwitchCertificate canonicalSwitchModel cert
            let idleOk := checkIdleBaselineSwitch canonicalSwitchModel s h cand
            let uSwNoVer := utilitySwitchNowDP omittedVerifyModel s h cand
            let preNoVer := checkSwitchPrecondition omittedVerifyModel s h cand
            let certNoVerRejected :=
              !(verifySwitchCertificate canonicalSwitchModel
                (issueSwitchCertificate omittedVerifyModel s h cand))
            let uSwAltRew := utilitySwitchNowDP alteredRewardModel s h cand
            let preAltRew := checkSwitchPrecondition alteredRewardModel s h cand
            let certAltRewRejected :=
              !(verifySwitchCertificate canonicalSwitchModel
                (issueSwitchCertificate alteredRewardModel s h cand))
            if pre then
              trueWins := trueWins + 1
            if certOk then
              certChecksPassed := certChecksPassed + 1
            let row :=
              "{" ++
              s!"\"active_tool\":\"{toolName t}\"," ++
              s!"\"obs_budget\":{o}," ++
              s!"\"discovery_stage\":\"{stageName st}\"," ++
              s!"\"remaining_horizon\":{h}," ++
              s!"\"candidate\":\"{toolName cand}\"," ++
              s!"\"scale_den\":{den}," ++
              s!"\"switch_util\":{uSw}," ++
              s!"\"continue_util\":{uCo}," ++
              s!"\"idle_util\":{uId}," ++
              s!"\"check_precondition\":{boolJson pre}," ++
              s!"\"cert_verified\":{boolJson certOk}," ++
              s!"\"idle_baseline_accept\":{boolJson idleOk}," ++
              s!"\"no_verify_switch_util\":{uSwNoVer}," ++
              s!"\"no_verify_continue_util\":{uCoNoVer}," ++
              s!"\"no_verify_accept\":{boolJson preNoVer}," ++
              s!"\"no_verify_cert_rejected\":{boolJson certNoVerRejected}," ++
              s!"\"altered_reward_den\":{denAltRew}," ++
              s!"\"altered_reward_switch_util\":{uSwAltRew}," ++
              s!"\"altered_reward_continue_util\":{uCoAltRew}," ++
              s!"\"altered_reward_accept\":{boolJson preAltRew}," ++
              s!"\"altered_reward_cert_rejected\":{boolJson certAltRewRejected}" ++
              "}"
            rows := rows.push row
  let t1 ← IO.monoNanosNow
  let elapsedNs := t1 - t0

  -- Also measure pure decision-only latency of `checkSwitchPrecondition` alone across all 1,344 triples
  let d0 ← IO.monoNanosNow
  let mut decisionTrueCount : Nat := 0
  for t in allTools do
    for o in obsList do
      for st in allStages do
        let s : SearchState := { activeTool := t, obsBudget := o, discoveryStage := st }
        for h in horizons do
          for cand in allTools do
            if checkSwitchPrecondition canonicalSwitchModel s h cand then
              decisionTrueCount := decisionTrueCount + 1
  let d1 ← IO.monoNanosNow
  let decisionNs := d1 - d0

  -- Live malformed-model fail-closed checks (sub-stochastic 0 != 10 and super-stochastic 20 != 10)
  let sClue : SearchState := { activeTool := .incumbentM0, obsBudget := 1, discoveryStage := .clueObserved }
  let sReady : SearchState := { activeTool := .incumbentM0, obsBudget := 0, discoveryStage := .championReady }
  let emptyPre := checkSwitchPrecondition malformedEmptyDistModel sClue 5 .fastGreedyM1
  let emptyCert := verifySwitchCertificate malformedEmptyDistModel
    (issueSwitchCertificate malformedEmptyDistModel sClue 5 .fastGreedyM1)
  let superReadyPre := checkSwitchPrecondition malformedSuperStochasticModel sReady 3 .metaChampionM2
  let superReadyCert := verifySwitchCertificate malformedSuperStochasticModel
    (issueSwitchCertificate malformedSuperStochasticModel sReady 3 .metaChampionM2)
  let superCluePre := checkSwitchPrecondition malformedSuperStochasticModel sClue 5 .fastGreedyM1
  let superClueCert := verifySwitchCertificate malformedSuperStochasticModel
    (issueSwitchCertificate malformedSuperStochasticModel sClue 5 .fastGreedyM1)

  let paybackScope := staticPaybackScope ⟨"exact_utility_units"⟩ 5
  IO.println "{"
  IO.println s!"  \"model_scope\": {scopeJson canonicalModelScope},"
  IO.println s!"  \"local_dominance_scope\": {scopeJson peepholeLocalDominanceCert.scope},"
  IO.println s!"  \"static_payback_scope\": {scopeJson paybackScope},"
  IO.println "  \"malformed_model_checks\": {"
  IO.println s!"    \"empty_dist_h5_m1_precondition\": {boolJson emptyPre},"
  IO.println s!"    \"empty_dist_h5_m1_cert_verified\": {boolJson emptyCert},"
  IO.println s!"    \"super_stochastic_h3_m2_precondition\": {boolJson superReadyPre},"
  IO.println s!"    \"super_stochastic_h3_m2_cert_verified\": {boolJson superReadyCert},"
  IO.println s!"    \"super_stochastic_h5_m1_precondition\": {boolJson superCluePre},"
  IO.println s!"    \"super_stochastic_h5_m1_cert_verified\": {boolJson superClueCert}"
  IO.println "  },"
  IO.println s!"  \"state_count\": 48,"
  IO.println s!"  \"horizon_count\": 7,"
  IO.println s!"  \"candidate_count\": 4,"
  IO.println s!"  \"triple_count\": {rows.size},"
  IO.println s!"  \"true_wins\": {trueWins},"
  IO.println s!"  \"cert_checks_passed\": {certChecksPassed},"
  IO.println s!"  \"decision_true_count\": {decisionTrueCount},"
  IO.println s!"  \"full_dump_elapsed_ns\": {elapsedNs},"
  IO.println s!"  \"decision_only_elapsed_ns\": {decisionNs},"
  IO.println "  \"rows\": ["
  let n := rows.size
  for i in [:n] do
    let comma := if i + 1 < n then "," else ""
    IO.println s!"    {rows[i]!}{comma}"
  IO.println "  ]"
  IO.println "}"
