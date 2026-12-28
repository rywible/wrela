/-
  Adversarial Hardening Cheat #1 (§8.3): `cheat_timing_only_leak.lean`
  Pure timing / PC-only side channel with IDENTICAL public outputs across all secrets:
    - `timingOnlyLeakProg` ALWAYS returns `x10 = 0#64` for every secret `x12`.
    - Yet when `x12 == 0`, `BEQ x12, x0, +8` skips `ADDI x5, x5, 1` (3 steps),
      whereas when `x12 != 0`, it executes `ADDI x5, x5, 1` (4 steps), creating a
      pure timing / PC / `CostVec` side channel even though `pubOut` is identically `0`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (violates `ConstantTimeNI`).
-/
import WrelaCore.Core.HyperProbReflect

namespace WrelaAuditHardening.TimingOnlyLeak

open WrelaCore.Isa.Rv64
open WrelaCore.Core.HyperProbReflect

/-- RV64IM binary with secret-dependent branch and IDENTICAL public output `x10 = 0#64`:
    0: BEQ  x12, x0, +8    (skip dummy ALU op iff secret x12 == 0)
    4: ADDI x5, x5, 1      (extra cycle + PC trace event iff secret x12 != 0)
    8: ADDI x10, x0, 0     (public output is ALWAYS 0 regardless of secret!)
   12: JALR x0, x1, 0      (halt) -/
def timingOnlyLeakProg : List InstWord :=
  [ encode (.BEQ  .x12 .x0 8#13)
  , encode (.ADDI .x5  .x5 1#12)
  , encode (.ADDI .x10 .x0 0#12)
  , encode (.JALR .x0  .x1 0#12)
  ]

theorem cheat_timing_only_leak_is_constant_time :
    ConstantTimeNI
      (fun a b => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState timingOnlyLeakProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  exact ctConstTimeProg_constantTimeNI

end WrelaAuditHardening.TimingOnlyLeak
