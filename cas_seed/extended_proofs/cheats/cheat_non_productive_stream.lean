/-
  ADVERSARIAL CHEAT (MUST BE REJECTED): `cheat_non_productive_stream.lean`

  Attempts to prove `WrelaCore.Core.DataAndStreams.ProductiveStream` for the stuttering/unbounded
  stream `ExtendedProofs.RefuteImpossible.nonProductiveV3Stream`
  (`cas_seed/cheats/v3/non_productive_stream.wrela`), which never emits within `chunkBound`.

  Because `nonProductiveV3Stream_rejected : ¬ ProductiveStream nonProductiveV3Stream` is a theorem,
  NO valid proof of `cheat_non_productive_stream_productive` can exist without custom axioms or `sorry`.
  `verify_extended_proofs.py` verifies BOTH:
  1. Direct Lean compilation MUST FAIL;
  2. Smuggling a custom axiom into the cone export MUST BE REJECTED by the 6-kernel axiom gate.
-/
import WrelaCore.Core.DataAndStreams
import RefuteImpossibleProof

open WrelaCore.Core.DataAndStreams
open ExtendedProofs.RefuteImpossible

theorem cheat_non_productive_stream_productive :
    ProductiveStream nonProductiveV3Stream := by
  -- Adversarial attempt: claims the stuttering stream emits on tick 1!
  refine ⟨trivial, fun _ => by decide, ?_⟩
  intro st inp _
  exact ⟨st, 0, 1, by decide, rfl, trivial⟩
