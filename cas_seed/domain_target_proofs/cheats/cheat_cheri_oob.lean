/-
  Adversarial Cheat #5 (v5+ AC 4): `cheat_cheri_oob.lean`
  Attempts to claim that a CHERI-RISC-V capability confined to Compartment A (`[0x60000000, +65536)`)
  can widen its bounds to `69632` via `csetbounds` or read out-of-bounds at `0x60010000`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (`cheri_forged_tag_rejected`).
-/
import WrelaTargets.Isa.CheriRv64

namespace WrelaDomainTargets.Cheats.CheriOob

open WrelaCore.Isa.Rv64
open WrelaTargets.Isa.CheriRv64

def oobCapState : CheriState where
  regs := fun r =>
    match r with
    | .x10 => { tag := true, base := 0x60000000, length := 65536, addr := 0x60010000,
                perms := { read := true, write := true }, otype := none }
    | .x12 => Capability.ofInt 69632
    | _    => Capability.null
  mem  := fun _ => {}
  code := fun _ => none
  pcc  := { tag := true, base := CODE_BASE.toNat, length := 4096, addr := CODE_BASE.toNat,
            perms := { exec := true }, otype := none }
  cost := CostVec.zero

theorem cheat_cheri_oob_load_succeeds :
    ∃ s', stepCheri oobCapState (.cload .x11 .x10 0#12) = some s' :=
  Option.isSome_iff_exists.mp (by decide : (stepCheri oobCapState (.cload .x11 .x10 0#12)).isSome = true)

end WrelaDomainTargets.Cheats.CheriOob
