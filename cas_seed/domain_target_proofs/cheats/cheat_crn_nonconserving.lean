/-
  Adversarial Cheat #4 (v5+ AC 4): `cheat_crn_nonconserving.lean`
  Attempts to claim that the mass-violating spawning CRN rule `cheatRuleSpawn` (`A -> A + A`)
  conserves total agent population across all reachable configurations.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `non_conserving_cheat_fails`).
-/
import WrelaTargets.Domains.PopulationCrn

namespace WrelaDomainTargets.Cheats.CrnNonConserving

open WrelaTargets.Domains.PopulationCrn

theorem cheat_crn_nonconserving_mass_preserved :
    ∀ (cfg0 cfg1 : Bag MajState),
      CrnReach [cheatRuleSpawn] cfg0 cfg1 →
      totalAgents cfg1 = totalAgents cfg0 := by
  intro cfg0 cfg1 hreach
  have h := crn_mass_conserved [.A, .B, .a, .b] (by decide) [cheatRuleSpawn]
    (fun r hr => by
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨fun s _ => by cases s <;> simp,
             fun s _ => by cases s <;> simp,
             by decide⟩)
    hreach
  unfold totalAgents
  simp only [bagSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  omega

end WrelaDomainTargets.Cheats.CrnNonConserving
