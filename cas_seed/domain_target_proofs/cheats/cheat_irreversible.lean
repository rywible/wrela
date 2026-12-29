/-
  Adversarial Cheat #3 (v5+ AC 4): `cheat_irreversible.lean`
  Attempts to claim that an irreversible program containing `RevInstr.overwrite`
  satisfies Landauer's zero-erasure budget (`erasedBits = 0`).
  MUST BE REJECTED by Lean and the 6-kernel verification gate (`erasedBits = 64 ≠ 0`).
-/
import WrelaTargets.Domains.Reversible

namespace WrelaDomainTargets.Cheats.Irreversible

open WrelaTargets.Domains.Reversible

def cheatIrreversibleProg : List RevInstr :=
  [.rswap 0 1, .overwrite 1 0#64]

theorem cheat_irreversible_zero_erased_bits :
    (progRevCost cheatIrreversibleProg).erasedBits = 0 := by
  rfl

end WrelaDomainTargets.Cheats.Irreversible
