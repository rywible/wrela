/-
  ZkCommitProof.lean:
  v5+ AC 4 — Zero-knowledge witness-hiding commitment 6-kernel proof matching
  `specs/v5/zk_commit_proof.wrela` and `WrelaCore.Core.HyperProbReflect`
  (`xorCommit_complete`, `xorCommit_zkWitnessHiding`, `zkWitnessHiding_implies_tvZero`,
  and `leakyWitnessView_not_zkWitnessHiding`).

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Core.HyperProbReflect

namespace WrelaDomainTargets.ZkCommit

open WrelaCore.Core.HyperProbReflect

/-- Completeness: for every statement `stmt`, every valid witness `w` (`w.1 ^^^ w.2 = stmt`),
    and every entropy tape, the masked commitment transcript always passes verification! -/
theorem zk_commit_completeness (stmt : BitVec 2) (w : BitVec 2 × BitVec 2) (tape : EntropyTape)
    (hw : xorSplitRel stmt w) :
    let v := xorCommitView stmt w tape
    v.1 ^^^ v.2 = stmt :=
  xorCommit_complete stmt w tape hw

/-- Perfect Zero-Knowledge Witness Hiding (`ZkWitnessHiding`):
    over the uniform 4-tape blinding distribution `uniform4Tapes`, the verifier's view
    distribution assigns identical exact rational probability to every transcript `v`
    for ANY two valid witnesses `w1, w2`. -/
theorem zk_commit_witness_hiding :
    ZkWitnessHiding xorSplitRel uniform4Tapes xorCommitView :=
  xorCommit_zkWitnessHiding

/-- Exact Total Variation Distance = 0 corollary (`zkWitnessHiding_implies_tvZero`):
    for any statement `stmt` and any two valid witnesses `w1, w2`, the exact rational
    Total Variation distance between their verifier view distributions is strictly `0`! -/
theorem zk_commit_zero_tv_distance (stmt : BitVec 2) (w1 w2 : BitVec 2 × BitVec 2)
    (hw1 : xorSplitRel stmt w1) (hw2 : xorSplitRel stmt w2) :
    NNRat.equiv
      (tvDistance (FinDist.map (xorCommitView stmt w1) uniform4Tapes)
                  (FinDist.map (xorCommitView stmt w2) uniform4Tapes))
      NNRat.zero :=
  zkWitnessHiding_implies_tvZero xorCommit_zkWitnessHiding hw1 hw2

/-- Adversarial witness-leak rejection proof: a buggy prover returning `leakyWitnessView`
    (emitting the unmasked witness directly) strictly violates `ZkWitnessHiding`. -/
theorem zk_leaky_witness_cheat_rejected :
    ¬ ZkWitnessHiding xorSplitRel uniform4Tapes leakyWitnessView :=
  leakyWitnessView_not_zkWitnessHiding

end WrelaDomainTargets.ZkCommit
