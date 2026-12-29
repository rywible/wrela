/-
  CrnMajorityProof.lean:
  v5+ AC 4 — Anonymous ID-free `Bag` / CRN 4-state population-protocol majority
  consensus 6-kernel proof matching `specs/v5/crn_majority.wrela` and
  `WrelaTargets.Domains.PopulationCrn`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Domains.PopulationCrn

namespace WrelaDomainTargets.CrnMajority

open WrelaTargets.Domains.PopulationCrn

def POP_SIZE : Nat := 64

/-- Initial anonymous 64-agent multiset seeded with `numA` active A-voters and `numB` active B-voters. -/
def seedMajorityBag (numA numB : Nat) : Bag MajState :=
  ⟨fun s => match s with
    | .A => numA
    | .B => numB
    | .a => 0
    | .b => 0⟩

theorem seedMajorityBag_total (numA numB : Nat) :
    totalAgents (seedMajorityBag numA numB) = numA + numB := by
  simp [totalAgents, seedMajorityBag]

/-- Exact population mass conservation (`totalAgents = 64`) across every multi-step CRN execution. -/
theorem crn_majority_mass_conserved (numA numB : Nat) (hpop : numA + numB = POP_SIZE)
    (cfg : Bag MajState) (hreach : CrnReach majorityRules (seedMajorityBag numA numB) cfg) :
    totalAgents cfg = POP_SIZE := by
  rw [population_mass_conserved hreach, seedMajorityBag_total, hpop]

/-- Exact signed vote-bias invariant (`count A - count B = numA - numB`) across every CRN step. -/
theorem crn_majority_bias_invariant (numA numB : Nat)
    (cfg : Bag MajState) (hreach : CrnReach majorityRules (seedMajorityBag numA numB) cfg) :
    (cfg.count .A : Int) - (cfg.count .B : Int) = (numA : Int) - (numB : Int) :=
  majority_margin_invariant hreach

/-- Unanimous opinion-1 consensus soundness for `POP_SIZE = 64`:
    whenever `numA > numB`, every reachable terminal configuration has `count B = count b = 0`
    and `count A + count a = 64` (100% unanimous consensus on opinion 1!). -/
theorem crn_majority_opinion1_sound (numA numB : Nat)
    (hpop : numA + numB = POP_SIZE) (hmaj : numB < numA)
    (cfg : Bag MajState)
    (hreach : CrnReach majorityRules (seedMajorityBag numA numB) cfg)
    (hterm : isTerminal majorityRules cfg) :
    cfg.count .B = 0 ∧ cfg.count .b = 0 ∧ cfg.count .A + cfg.count .a = POP_SIZE := by
  have ⟨hB, hb⟩ := majority_consensus_sound hreach hmaj hterm
  have hunan := majority_consensus_unanimous hreach hmaj hterm
  rw [seedMajorityBag_total, hpop] at hunan
  exact ⟨hB, hb, hunan⟩

/-- Symmetric unanimous opinion-0 consensus soundness for `POP_SIZE = 64`:
    whenever `numB > numA`, every reachable terminal configuration has `count A = count a = 0`
    and `count B + count b = 64`. -/
theorem crn_majority_opinion0_sound (numA numB : Nat)
    (hpop : numA + numB = POP_SIZE) (hmaj : numA < numB)
    (cfg : Bag MajState)
    (hreach : CrnReach majorityRules (seedMajorityBag numA numB) cfg)
    (hterm : isTerminal majorityRules cfg) :
    cfg.count .A = 0 ∧ cfg.count .a = 0 ∧ cfg.count .B + cfg.count .b = POP_SIZE := by
  have ⟨hA, ha⟩ := majority_consensus_sound_zero hreach hmaj hterm
  have hmass := crn_majority_mass_conserved numA numB hpop cfg hreach
  unfold totalAgents at hmass
  exact ⟨hA, ha, by omega⟩

/-- Constructive finite reachability of unanimous consensus from any strict-majority 64-agent seed. -/
theorem crn_majority_convergence_witness (numA numB : Nat)
    (hpop : numA + numB = POP_SIZE) (hmaj : numB < numA) :
    ∃ cfg : Bag MajState,
      CrnReach majorityRules (seedMajorityBag numA numB) cfg ∧
      isTerminal majorityRules cfg ∧
      cfg.count .B = 0 ∧ cfg.count .b = 0 ∧
      cfg.count .A + cfg.count .a = POP_SIZE := by
  obtain ⟨cfg, hreach, hterm, hB, hb⟩ :=
    majority_consensus_reachable (seedMajorityBag numA numB) hmaj
  have ⟨_, _, hunan⟩ := crn_majority_opinion1_sound numA numB hpop hmaj cfg hreach hterm
  exact ⟨cfg, hreach, hterm, hB, hb, hunan⟩

/-- Adversarial non-conserving CRN cheat rejection: `cheatRuleSpawn` (`A -> A + A`) violates
    mass conservation and allows a strict minority to forge unanimous majority consensus! -/
theorem crn_nonconserving_cheat_rejected :
    (∃ cfg0 cfg1 : Bag MajState,
      CrnReach [cheatRuleSpawn] cfg0 cfg1 ∧ totalAgents cfg1 ≠ totalAgents cfg0) ∧
    (∃ cfg0 cfgBad : Bag MajState,
      cfg0.count .A < cfg0.count .B ∧
      CrnReach (cheatRuleSpawn :: majorityRules) cfg0 cfgBad ∧
      isTerminal majorityRules cfgBad ∧
      cfgBad.count .B = 0 ∧ cfgBad.count .b = 0) :=
  ⟨non_conserving_cheat_fails, non_conserving_cheat_breaks_majority⟩

end WrelaDomainTargets.CrnMajority
