/-
  Adversarial Hardening Cheat #2 (§8.3): `cheat_mem_trace_leak.lean`
  Data-dependent cache-line / memory-address side channel with IDENTICAL public outputs,
  IDENTICAL PC sequence, IDENTICAL step count, and IDENTICAL `CostVec`:
    - `memTraceLeakProg` computes `addr = IN_BASE + ((x12 & 7) << 3)` branchlessly,
      loads `LD x7, 0(addr)` into dead register `x7`, and ALWAYS returns `x10 = 0#64`
      in exactly 7 steps with identical PCs and `CostVec`.
    - ONLY `ObsEvent.memAddr` differs (`IN_BASE + 0` vs `IN_BASE + 8`) — a pure cache-line leak!
  MUST BE REJECTED by Lean and the 6-kernel verification gate (violates `ConstantTimeNI`).
-/
import WrelaCore.Core.HyperProbReflect

namespace WrelaAuditHardening.MemTraceLeak

open WrelaCore.Isa.Rv64
open WrelaCore.Core.HyperProbReflect

/-- Branchless, constant-PC, constant-CostVec RV64IM program with a secret-indexed memory load
    and identical public output `x10 = 0#64`:
    0: ANDI x5, x12, 7         (secret index 0..7)
    4: SLLI x5, x5, 3          (byte offset 0, 8, ..., 56)
    8: LUI  x6, 0x40000        (IN_BASE = 0x40000000)
   12: ADD  x5, x6, x5         (secret-dependent address IN_BASE + 8 * (x12 & 7))
   16: LD   x7, 0(x5)          (secret-dependent cache-line load -> leaks via ObsEvent.memAddr!)
   20: ADDI x10, x0, 0         (public output is ALWAYS 0!)
   24: JALR x0, x1, 0          (halt) -/
def memTraceLeakProg : List InstWord :=
  [ encode (.ANDI .x5  .x12 7#12)
  , encode (.SLLI .x5  .x5  3#6)
  , encode (.LUI  .x6  0x40000#20)
  , encode (.ADD  .x5  .x6  .x5)
  , encode (.LD   .x7  .x5  0#12)
  , encode (.ADDI .x10 .x0  0#12)
  , encode (.JALR .x0  .x1  0#12)
  ]

theorem cheat_mem_trace_leak_is_constant_time :
    ConstantTimeNI
      (fun a b => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState memTraceLeakProg) HALT_ADDR (fun s => s.getReg .x10)) := by
  exact ctConstTimeProg_constantTimeNI

end WrelaAuditHardening.MemTraceLeak
