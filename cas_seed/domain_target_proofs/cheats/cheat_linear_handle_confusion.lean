import WrelaCore.Constitution.ExtendedSpec

namespace WrelaDomainTargets.Cheats.LinearHandleConfusion

open WrelaCore.Constitution.ExtendedSpec

-- A foreign linear struct sharing the field name `"slot"` must not be accepted as
-- a valid destructor for a free-slot pool allocating a different handle struct.
private def handleA : ExtType := .named "HandleA"
private def handleB : ExtType := .named "HandleB"

private def confusedPool : ExtMachineSpec :=
  { extLinearDupMachine with
    structs := [⟨"HandleA", true, [("slot", .u64)]⟩, ⟨"HandleB", true, [("slot", .u64)]⟩]
    states := [⟨"busy", .durable, .bitset 8, none⟩]
    effects := [⟨"release", 0, [⟨"slot", .u64⟩]⟩]
    handlers :=
      [ ⟨"take", 0, [⟨"i", .u64⟩], handleA,
         [.req (.binOp .lt (.var "i") (.u64Lit 8#64)),
          .req (.unOp .not (.call "bit" [.var "busy", .var "i"])),
          .nextAssign (.var "busy") (.call "set_bit" [.var "busy", .var "i"]),
          .replyOk (.structLit "HandleA" [("slot", .var "i")])]⟩
      , ⟨"release", 1, [⟨"h", handleB⟩], .unit,
         [.req (.call "bit" [.var "busy", .field (.var "h") "slot"]),
          .nextAssign (.var "busy") (.call "clear_bit" [.var "busy", .field (.var "h") "slot"]),
          .emitEff "release" 0 [.field (.var "h") "slot"],
          .replyOk .unitLit]⟩ ] }

theorem cheat_linear_handle_confusion_accepted : extMachineLinearOk confusedPool = true := by
  rfl

end WrelaDomainTargets.Cheats.LinearHandleConfusion
