/-
  QuantumBellDjProof.lean:
  v5+ AC 4 — Float-free exact dyadic cyclotomic (`ℤ[1/2, √2, i]`) unitary quantum
  Bell-state synthesis, 1-qubit Deutsch-Jozsa algorithm, global probability norm
  preservation, and constructive quantum No-Cloning Theorem matching
  `specs/v5/quantum_bell_dj.wrela` and `WrelaTargets.Isa.Quantum`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Isa.Quantum

namespace WrelaDomainTargets.QuantumBellDj

open WrelaTargets.Isa.Quantum

/-- Exact rational `1/2` in the dyadic cyclotomic ring `ℤ[1/2, √2, i]`. -/
def qhalf : DyadicCyc := ⟨1, 0, 0, 0, 1⟩

/-- Complete gate-level and circuit-level unitarity & probability norm preservation theorem. -/
theorem quantum_unitarity_and_norm_preserved {n : Nat} (circ : Circuit n) (ψ : QState n) :
    IsUnitaryOp (applyCircuit circ) ∧
    (stateNormSq (applyCircuit circ ψ)).eqv (stateNormSq ψ) :=
  ⟨applyCircuit_isUnitaryOp circ, norm_preserved_unitary circ ψ⟩

/-- Elementary Clifford+Toffoli gate involution/unitarity certificates. -/
theorem quantum_elementary_gates_unitary {n : Nat} (q : Fin n) (ψ : QState n) :
    QState.eqv (applyGate (.H q) (applyGate (.H q) ψ)) ψ ∧
    QState.eqv (applyGate (.X q) (applyGate (.X q) ψ)) ψ ∧
    QState.eqv (applyGate (.Z q) (applyGate (.Z q) ψ)) ψ ∧
    QState.eqv (applyCircuit [.S q, .S q, .S q, .S q] ψ) ψ :=
  ⟨hadamard_unitary q ψ, pauliX_unitary q ψ, pauliZ_unitary q ψ, phaseS_unitary q ψ⟩

/-- Exact Bell-state synthesis proof (`H(0) ; CNOT(0, 1)` on `|00⟩`):
    1. Produces exact maximally entangled `(|00⟩ + |11⟩) / √2` with zero rounding error,
    2. Preserves exact unit norm `1`,
    3. Exact Born-rule measurement marginals: `Pr[q0 = 0] = 1/2`, `Pr[q0 = 1] = 1/2`,
       and zero probability on mismatched outcomes `|01⟩, |10⟩` (100% correlation)! -/
theorem quantum_bell_state_verified :
    let out := applyCircuit bellCircuit ket00
    QState.eqv out bellState ∧
    (stateNormSq out).eqv qone ∧
    (probQubit0Zero out).eqv qhalf ∧
    (probQubit0One out).eqv qhalf ∧
    (qnormSq (out ⟨1, by decide⟩)).eqv qzero ∧
    (qnormSq (out ⟨2, by decide⟩)).eqv qzero ∧
    (quantumCircuitBudget bellCircuit).valid := by
  exact ⟨bell_state_exact.1, bell_state_exact.2, by decide, by decide, by decide, by decide,
         quantumCircuitBudget_valid bellCircuit⟩

/-- Exact 1-qubit Deutsch-Jozsa theorem (`deutsch_jozsa_1qubit_exact`):
    for EVERY boolean oracle `f : Bool → Bool`, 1 query decides constant vs balanced
    deterministically with exact probability `1`! -/
theorem quantum_deutsch_jozsa_1qubit_verified (f : Bool → Bool) :
    let out := deutschCircuitOutput f
    (f false = f true → (probQubit0Zero out).eqv qone ∧ (probQubit0One out).eqv qzero) ∧
    (f false ≠ f true → (probQubit0One out).eqv qone ∧ (probQubit0Zero out).eqv qzero) :=
  deutsch_jozsa_1qubit_exact f

/-- Generalized Constructive Quantum No-Cloning Theorem (`no_cloning_theorem` & `no_cloning_circuit`):
    no unitary operator `U` and no `(2 + m)`-qubit quantum circuit `circ : Circuit (2 + m)` can clone
    `|0⟩`, `|1⟩`, and `|+⟩` simultaneously, even with arbitrary `m`-qubit ancilla/junk registers
    and arbitrary non-zero global phases! -/
theorem quantum_no_cloning_verified :
    (∀ {m : Nat} (U : QState (2 + m) → QState (2 + m)), IsUnitaryOp U →
      ∀ (anc j₀ j₁ jP : QState m) (c₀ c₁ cP : DyadicCyc),
      ¬ cP.eqv qzero →
      ¬ (stateNormSq jP).eqv qzero →
      QState.eqv (U (tensorProd (tensor2 ket0 ket0) anc))
                 (stateScale c₀ (tensorProd (tensor2 ket0 ket0) j₀)) →
      QState.eqv (U (tensorProd (tensor2 ket1 ket0) anc))
                 (stateScale c₁ (tensorProd (tensor2 ket1 ket1) j₁)) →
      QState.eqv (U (tensorProd (tensor2 ketPlus ket0) anc))
                 (stateScale cP (tensorProd (tensor2 ketPlus ketPlus) jP)) → False) ∧
    (∀ {m : Nat} (circ : Circuit (2 + m))
      (anc j₀ j₁ jP : QState m) (c₀ c₁ cP : DyadicCyc),
      ¬ cP.eqv qzero →
      ¬ (stateNormSq jP).eqv qzero →
      QState.eqv (applyCircuit circ (tensorProd (tensor2 ket0 ket0) anc))
                 (stateScale c₀ (tensorProd (tensor2 ket0 ket0) j₀)) →
      QState.eqv (applyCircuit circ (tensorProd (tensor2 ket1 ket0) anc))
                 (stateScale c₁ (tensorProd (tensor2 ket1 ket1) j₁)) →
      QState.eqv (applyCircuit circ (tensorProd (tensor2 ketPlus ket0) anc))
                 (stateScale cP (tensorProd (tensor2 ketPlus ketPlus) jP)) → False) :=
  ⟨fun U hU anc j₀ j₁ jP c₀ c₁ cP hcP hjP h0 h1 hp =>
     no_cloning_theorem U hU anc j₀ j₁ jP c₀ c₁ cP hcP hjP h0 h1 hp,
   fun circ anc j₀ j₁ jP c₀ c₁ cP hcP hjP h0 h1 hp =>
     no_cloning_circuit circ anc j₀ j₁ jP c₀ c₁ cP hcP hjP h0 h1 hp⟩

end WrelaDomainTargets.QuantumBellDj
