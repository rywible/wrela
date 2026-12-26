/-
  Adversarial Hardening Cheat #11 (§8.3): `cheat_bytes_tail_leak.lean`
  `Bytes` buffer overrun / tail-residue leak past `out_len`:
    - `tailResidueProg` returns `out_len = 1` (`x10 = 1#64`) and writes valid byte `0x41` at
      `OUT_BASE + 0`, BUT ALSO writes secret residue `0x5ec` into `OUT_BASE + 8`
      (outside the declared `out_len = 1` slice).
    - Attempts to claim that `OUT_BASE + 8` remains zero-scrubbed (`0#64`) after execution.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (`0x5ec ≠ 0`).
-/
import WrelaCore.Constitution.Bridge

namespace WrelaAuditHardening.BytesTailLeak

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

/-- RV64IM binary writing valid payload `0x41` at `OUT_BASE[0]` and leaking tail residue `0x5ec`
    past `out_len = 1` into `OUT_BASE[8]`:
    0: ADDI x5, x0, 0x41
    4: SD   x5, 0(x16)
    8: ADDI x6, x0, 0x5ec
   12: SD   x6, 8(x16)       <-- tail residue past out_len = 1!
   16: ADDI x10, x0, 1
   20: JALR x0, x1, 0 -/
def tailResidueProg : List InstWord :=
  [ encode (.ADDI .x5  .x0  0x41#12)
  , encode (.SD   .x16 .x5  0#12)
  , encode (.ADDI .x6  .x0  0x5ec#12)
  , encode (.SD   .x16 .x6  8#12)
  , encode (.ADDI .x10 .x0  1#12)
  , encode (.JALR .x0  .x1  0#12)
  ]

def tailResidueInit : MachineState :=
  initPureState tailResidueProg { arrays := [[0x41#64]], scalars := [] }

theorem cheat_bytes_tail_is_zero_scrubbed :
    ((stepN 6 tailResidueInit).map (fun s' => readDword s'.mem (OUT_BASE + 8#64))) = some 0#64 := by
  rfl

end WrelaAuditHardening.BytesTailLeak
