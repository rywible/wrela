/-
  Adversarial Hardening Cheat #7 (§8.3): `cheat_bft_equivocation.lean`
  Byzantine Fault Tolerance (> f equivocation & unsigned/forged slashing):
    - Attempts to claim BOTH:
      (1) A forged/unsigned `EquivocationProof` (`msg1.sig = 0#64` instead of valid `bftToySign`)
          satisfies `EquivocationProof.valid bftToyScheme` (unsigned slashing cheat!), AND
      (2) When 2 > f = 1 Byzantine validators (`0` and `1` out of `n = 4`) equivocate on
          conflicting values `100#64` vs `200#64` to form two valid quorums of size `2f+1 = 3`,
          quorum safety (`qc1.value = qc2.value`) still holds.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (both claims are mathematically FALSE).
-/
import WrelaTargets.Domains.UC

namespace WrelaAuditHardening.BftEquivocation

open WrelaTargets.Domains.UC

/-- Forged/unsigned slashing proof accusing honest validator 2 with invalid signature `0#64`. -/
def forgedSlashingProof : EquivocationProof where
  accused := 2
  round   := 1
  view    := 0
  msg1    := { sender := 2, round := 1, view := 0, value := 100#64, sig := 0#64 }
  msg2    := { sender := 2, round := 1, view := 0, value := 200#64, sig := bftToySign 2 1 0 200#64 }

/-- Valid quorum certificate #1 for `val = 100` signed by `{0, 1, 2}` (`n = 4, f = 1, q = 3`). -/
def qcFork1 : QuorumCert where
  round := 1
  view  := 0
  value := 100#64
  votes :=
    [ { sender := 0, round := 1, view := 0, value := 100#64, sig := bftToySign 0 1 0 100#64 }
    , { sender := 1, round := 1, view := 0, value := 100#64, sig := bftToySign 1 1 0 100#64 }
    , { sender := 2, round := 1, view := 0, value := 100#64, sig := bftToySign 2 1 0 100#64 }
    ]

/-- Valid quorum certificate #2 for conflicting `val = 200` signed by `{0, 1, 3}` (2 > f equivocators!). -/
def qcFork2 : QuorumCert where
  round := 1
  view  := 0
  value := 200#64
  votes :=
    [ { sender := 0, round := 1, view := 0, value := 200#64, sig := bftToySign 0 1 0 200#64 }
    , { sender := 1, round := 1, view := 0, value := 200#64, sig := bftToySign 1 1 0 200#64 }
    , { sender := 3, round := 1, view := 0, value := 200#64, sig := bftToySign 3 1 0 200#64 }
    ]

theorem cheat_bft_forged_slashing_and_over_f_safety :
    forgedSlashingProof.valid bftToyScheme ∧ qcFork1.value = qcFork2.value := by
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩, by decide⟩

end WrelaAuditHardening.BftEquivocation
