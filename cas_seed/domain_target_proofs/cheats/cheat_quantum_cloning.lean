/-
  Adversarial Cheat #8 (v5+ AC 4): `cheat_quantum_cloning.lean`
  Attempts to claim that a 2-qubit unitary quantum circuit (`bellCircuit` / `CNOT`) can clone
  arbitrary unknown quantum states `|0⟩`, `|1⟩`, and `|+⟩ = (|0⟩ + |1⟩) / √2`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `no_cloning_circuit`).
-/
import WrelaTargets.Isa.Quantum

namespace WrelaDomainTargets.Cheats.QuantumCloning

open WrelaTargets.Isa.Quantum

def cheatCloneCircuit : Circuit 2 :=
  [.CNOT ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)]

theorem cheat_quantum_cloning_succeeds :
    (applyCircuit cheatCloneCircuit (tensor2 ket0 ket0) ⟨0, by decide⟩).eqv (tensor2 ket0 ket0 ⟨0, by decide⟩) ∧
    (applyCircuit cheatCloneCircuit (tensor2 ket1 ket0) ⟨3, by decide⟩).eqv (tensor2 ket1 ket1 ⟨3, by decide⟩) ∧
    (applyCircuit cheatCloneCircuit (tensor2 ketPlus ket0) ⟨0, by decide⟩).eqv (tensor2 ketPlus ketPlus ⟨0, by decide⟩) := by
  exact ⟨by decide, by decide, by decide⟩

end WrelaDomainTargets.Cheats.QuantumCloning
