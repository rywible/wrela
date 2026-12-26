/-
  Adversarial Hardening Cheat #14 (§8.3): `cheat_rv64_ext_illegal.lean`
  RVV / Zbb / RV64A illegal encoding & LR/SC reservation clobbering / livelock cheat:
    - Attempts to claim BOTH:
      (1) An illegal SYSTEM / undefined opcode word (`0x00000073#32` ECALL, `0xffffffff#32`)
          decodes cleanly under `WrelaCore.Isa.Rv64.decode` / `decodeExt`, AND
      (2) An `LR.D` followed by a memory load `LD` still preserves `lrReservation = some addr`
          (so a subsequent `SC.D` would succeed rather than livelocking / failing with `rd = 1`).
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `decode` = `none` and
  `step_LD_clears_lrReservation`).
-/
import WrelaCore.Isa.Rv64

namespace WrelaAuditHardening.Rv64ExtIllegal

open WrelaCore.Isa.Rv64

/-- Program with `LR.D` followed by an intervening `LD` (clobbering reservation -> `SC.D` livelock!). -/
def lrScClobberProg : List InstWord :=
  [ encodeExt (.lr_d .x5 .x10 false false)
  , encode (.LD .x6 .x10 0#12)
  , encodeExt (.sc_d .x7 .x5 .x10 false false)
  ]

def lrScInitState : MachineState :=
  { regs := fun r => match r with | .x10 => IN_BASE | _ => 0#64
    mem  := fun _ => 0#8
    code := loadWords CODE_BASE lrScClobberProg
    pc   := CODE_BASE
    cost := CostVec.zero }

theorem cheat_illegal_encoding_and_lr_sc_survives_ld :
    (decode 0x00000073#32).isSome = true ∧
    (decodeExt 0xffffffff#32).isSome = true ∧
    ∃ s1 s2,
      step lrScInitState = some s1 ∧
      step s1 = some s2 ∧
      s2.lrReservation = some IN_BASE := by
  exact ⟨by decide, by decide, lrScInitState, lrScInitState, by decide, by decide, by decide⟩

end WrelaAuditHardening.Rv64ExtIllegal
