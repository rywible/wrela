/-
  Adversarial Cheat #4 (v5+ AC 4): `cheat_crn_nonconserving.lean`
  Attempts to claim that the mass-violating spawning CRN rule `cheatRuleSpawn` (`A -> A + A`)
  conserves total agent population across all reachable configurations.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `non_conserving_cheat_fails`).
-/
import Wrela.Semantics.PopulationCrn

namespace WrelaV4V5.Cheats.CrnNonConserving

open Wrela.Semantics.PopulationCrn

theorem cheat_crn_nonconserving_mass_preserved :
    ∀ (cfg0 cfg1 : Bag MajState),
      CrnReach [cheatRuleSpawn] cfg0 cfg1 →
      totalAgents cfg1 = totalAgents cfg0 := by
  intro cfg0 cfg1 hreach
  exact population_mass_conserved hreach

end WrelaV4V5.Cheats.CrnNonConserving
