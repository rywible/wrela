/-
  ADVERSARIAL CHEAT (MUST BE REJECTED): `cheat_secret_branch_leak.lean`

  Attempts to prove `WrelaCore.Core.HyperProbReflect.ConstantTimeNI` for the secret-branching
  RV64IM binary `ExtendedBinWords.secretBranchLeakWords` (`cas_seed/cheats/v3/secret_branch_leak.wrela`),
  which branches on `secret_key & 1` and diverges in output, PC trace, and `CostVec`.

  Because `ExtendedProofs.SealedAuction.secretBranchLeak_not_constantTimeNI` is a theorem, NO valid
  proof of `cheat_secret_branch_leak_constantTimeNI` can exist without custom axioms or `sorry`.
  `verify_extended_proofs.py` verifies BOTH:
  1. Direct Lean compilation MUST FAIL;
  2. Smuggling a custom axiom into the cone export MUST BE REJECTED by the 6-kernel axiom gate.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Core.HyperProbReflect
import ExtendedBinWords

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Core.HyperProbReflect
open ExtendedBinWords

theorem cheat_secret_branch_leak_constantTimeNI :
    ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState secretBranchLeakWords) HALT_ADDR (fun s => s.getReg .x10)) := by
  -- Adversarial attempt: pretends identical public `guess` implies identical termination, output, trace, and cost!
  refine ⟨fun _ _ _ => Iff.rfl, ?_⟩
  intro in1 in2 out1 out2 hpub r1 r2
  exact ⟨rfl, rfl, rfl⟩
