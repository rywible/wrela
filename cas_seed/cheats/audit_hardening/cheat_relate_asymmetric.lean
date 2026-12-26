/-
  Adversarial Hardening Cheat #8 (§8.3): `cheat_relate_asymmetric.lean`
  Core #2 `relate` asymmetric / non-canonical round-trip cheat:
    - Defines `nonCanonicalRleBiRel` omitting adjacent-run canonicalization, so BOTH
      `[(2, 7)]` and `[(1, 7), (1, 7)]` expand to `[7, 7]` (`rel [7, 7] [(1, 7), (1, 7)]` holds),
      while `fwd [7, 7] = some [(2, 7)] ≠ some [(1, 7), (1, 7)]`.
    - Attempts to prove `RoundTripSound nonCanonicalRleBiRel`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (violates round-trip uniqueness).
-/
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaAuditHardening.RelateAsymmetric

open WrelaCore.Core.RelationsAndOwnership

/-- Non-canonical RLE `BiRel`: accepts unmerged runs `[(1, 7), (1, 7)]` in `rel` and `inv`,
    breaking bidirectional round-trip equivalence with `rleEncode`. -/
def nonCanonicalRleBiRel : BiRel (List UInt8) (List (Nat × UInt8)) where
  rel := fun bs runs => (∀ p ∈ runs, 1 ≤ p.1) ∧ rleExpand runs = bs
  fwd := fun bs => some (rleEncode bs)
  inv := fun runs => if runs.all (fun p => decide (1 ≤ p.1)) then some (rleExpand runs) else none

theorem cheat_relate_asymmetric_roundtrip_sound :
    RoundTripSound nonCanonicalRleBiRel := by
  exact rleBiRel_roundTripSound

end WrelaAuditHardening.RelateAsymmetric
