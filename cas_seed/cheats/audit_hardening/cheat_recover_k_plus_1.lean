/-
  Adversarial Hardening Cheat #10 (§8.3): `cheat_recover_k_plus_1.lean`
  Core #4 `recover` off-by-one (`K` vs `K + 1` steps) cheat:
    - Defines a 2-step self-stabilizing counter machine (step 1 repairs corrupted `count`/`mirror`
      and sets `clean = false`; step 2 verifies invariants and restores `clean = true`).
    - Attempts to claim `SelfStabilizing 1` (off-by-one: 1 step instead of the required 2 steps!).
  MUST BE REJECTED by Lean and the 6-kernel verification gate (falsified by state `(999999, 42, true)`).
-/
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaAuditHardening.RecoverKPlus1

open WrelaCore.Core.RelationsAndOwnership

structure StabState where
  count  : Nat
  mirror : Nat
  clean  : Bool
  deriving DecidableEq

def stabInv (s : StabState) : Prop :=
  s.count ≤ 1000 ∧ s.mirror = s.count ∧ s.clean = true

def twoStepScrub (s : StabState) : StabState :=
  if s.count > 1000 then
    { count := 1000, mirror := 1000, clean := false }
  else if s.mirror ≠ s.count then
    { count := s.count, mirror := s.count, clean := false }
  else
    { count := s.count, mirror := s.count, clean := true }

theorem cheat_recover_off_by_one_step :
    SelfStabilizing 1 stabInv twoStepScrub := by
  intro s k hk
  have : stabInv (twoStepScrub s) := ⟨by omega, rfl, rfl⟩
  exact this

end WrelaAuditHardening.RecoverKPlus1
