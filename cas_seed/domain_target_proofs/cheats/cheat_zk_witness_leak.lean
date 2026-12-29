/-
  Adversarial Cheat #6 (v5+ AC 4): `cheat_zk_witness_leak.lean`
  Attempts to claim that `leakyWitnessView` (which outputs the prover's unmasked secret witness
  directly in the verifier transcript) satisfies `WrelaCore.Core.HyperProbReflect.ZkWitnessHiding`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by `leakyWitnessView_not_zkWitnessHiding`).
-/
import WrelaCore.Core.HyperProbReflect

namespace WrelaDomainTargets.Cheats.ZkWitnessLeak

open WrelaCore.Core.HyperProbReflect

theorem cheat_zk_leaky_view_hiding :
    ZkWitnessHiding xorSplitRel uniform4Tapes leakyWitnessView := by
  exact xorCommit_zkWitnessHiding

end WrelaDomainTargets.Cheats.ZkWitnessLeak
