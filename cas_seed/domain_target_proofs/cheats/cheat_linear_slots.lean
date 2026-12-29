import WrelaCore.Constitution.ExtendedSpec

namespace WrelaDomainTargets.Cheats.LinearSlots

open WrelaCore.Constitution.ExtendedSpec

-- Same wire representation, one syntactic use. Reinterpreting the opaque array
-- as TWO individually owned elements still needs two slots, not one.
private def regrade : ExtMachineSpec :=
  { extLinearDupMachine with
    structs := [], effects := []
    handlers := [⟨"regrade", 0, [⟨"x", .graded true .pub (.array .u64 2 2)⟩],
                  .array (.graded true .pub .u64) 2 2, [.replyOk (.var "x")]⟩] }

theorem cheat_linear_slots_accepted : extMachineLinearOk regrade = true := by
  rfl

end WrelaDomainTargets.Cheats.LinearSlots
