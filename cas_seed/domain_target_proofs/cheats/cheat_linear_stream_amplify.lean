import WrelaCore.Constitution.ExtendedSpec

namespace WrelaDomainTargets.Cheats.LinearStreamAmplify

open WrelaCore.Constitution.ExtendedSpec

-- Consuming one linear input via `emitEff` and regrading the remaining 1-slot
-- `opaquePair` into a 2-slot `pair` via `replyOk` would turn 2 linear slots into 3.
private def lin : ExtType := .graded true .pub .u64
private def opaquePair : ExtType := .graded true .pub (.array .u64 2 2)
private def pair : ExtType := .array lin 2 2

private def amplifyStream : ExtStreamSpec :=
  { extEffectFreeStream with
    states := []
    inputs := [⟨"x", opaquePair⟩, ⟨"z", lin⟩]
    outputs := [⟨"y", pair⟩]
    chunkStmts := [.emitEff "send" 0 [.var "z"], .replyOk (.var "x")] }

theorem cheat_linear_stream_amplify_accepted : extStreamLinearOk amplifyStream = true := by
  rfl

end WrelaDomainTargets.Cheats.LinearStreamAmplify
