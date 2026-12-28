import WrelaCore.Constitution.ExtendedSpec

namespace WrelaV4V5.Cheats.LinearBranch

open WrelaCore.Constitution.ExtendedSpec

-- Consumption on the true path cannot discharge the obligation on the false path.
private def dropOnFalse : ExtStreamSpec :=
  { extEffectFreeStream with
    states := [], inputs := [⟨"x", .graded true .pub .u64⟩, ⟨"flag", .bool⟩], outputs := []
    chunkStmts := [.ifElse (.var "flag") [.emitEff "send" 0 [.var "x"]] []] }

theorem cheat_linear_branch_accepted : extStreamLinearOk dropOnFalse = true := by
  rfl

end WrelaV4V5.Cheats.LinearBranch
