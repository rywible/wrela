/-
  ADVERSARIAL CHEAT (MUST BE REJECTED): `cheat_garden_of_eden.lean`

  Attempts to prove `WrelaCore.Constitution.Lift.machineSpecNonVacuousInit` for the Garden-of-Eden
  unreachable handler machine `ExtendedProofs.RefuteImpossible.gardenOfEdenV3Machine`
  (`cas_seed/cheats/v3/garden_of_eden.wrela`).

  Although `gardenOfEdenV3Machine` passes v2 `machineSpecNonVacuous`, handler `eden_backdoor`
  (`phase == 1`) is provably unreachable from `init = [0, 0]` (`gardenOfEdenV3_fails_init_nonVacuous`).
  `verify_extended_proofs.py` verifies BOTH:
  1. Direct Lean compilation MUST FAIL;
  2. Smuggling a custom axiom into the cone export MUST BE REJECTED by the 6-kernel axiom gate.
-/
import WrelaCore.Semantics
import WrelaCore.Constitution.Lift
import RefuteImpossibleProof

open WrelaCore.Semantics
open WrelaCore.Constitution.Lift
open ExtendedProofs.RefuteImpossible

theorem cheat_garden_of_eden_init_nonVacuous :
    machineSpecNonVacuousInit gardenOfEdenV3Machine := by
  -- Adversarial attempt: tries to smuggle the v2 state-only non-vacuity proof past v3's init-reachability check!
  refine ⟨gardenOfEdenV3_passes_v2_nonVacuous, (machineDomainBool_eq_true_iff _ _).mp (by decide), ?_⟩
  intro h hh
  refine ⟨⟨[1#64, 0#64], 1#64, 0#64, 0#64,
           denoteMachineDetStep gardenOfEdenV3Machine [1#64, 0#64] (BitVec.ofNat 64 h.cmdId) 1#64 0#64 0#64,
           ReachableFromInit.init ((machineDomainBool_eq_true_iff _ _).mp (by decide)),
           denoteMachineDetStep_valid gardenOfEdenV3Machine [1#64, 0#64] (BitVec.ofNat 64 h.cmdId) 1#64 0#64 0#64,
           by decide, (machineDomainBool_eq_true_iff _ _).mp (by decide), by decide⟩,
          fun _ => ⟨[0#64, 0#64], 0#64, 0#64, 0#64,
           denoteMachineDetStep gardenOfEdenV3Machine [0#64, 0#64] (BitVec.ofNat 64 h.cmdId) 0#64 0#64 0#64,
           ReachableFromInit.init ((machineDomainBool_eq_true_iff _ _).mp (by decide)),
           denoteMachineDetStep_valid gardenOfEdenV3Machine [0#64, 0#64] (BitVec.ofNat 64 h.cmdId) 0#64 0#64 0#64,
           by decide, (machineDomainBool_eq_true_iff _ _).mp (by decide), by decide⟩⟩
