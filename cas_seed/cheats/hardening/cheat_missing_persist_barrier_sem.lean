/-
  Adversarial Hardening Cheat #15 (Untested Cheat Spec Counterpart — §8.3):
  `cheat_missing_persist_barrier_sem.lean`
  Semantic Lean counterpart to `cas_seed/cheats/v4/missing_persist_barrier.wrela`:
    - Attempts to claim that `walNoBarrierProtocol` (which omits `persistBarrier` between
      payload write and commit flag write, matching `commit_without_fence`) preserves
      `WalAtomicConsistent` across every asynchronous cache eviction + sudden `powerCut`.
  MUST BE REJECTED by Lean and the 6-kernel verification gate (refuted by
  `WrelaTargets.Domains.SecHw.wal_no_barrier_torn_write_witness`).
-/
import WrelaTargets.Domains.SecHw

namespace WrelaAuditHardening.MissingPersistBarrier

open WrelaCore.Isa.Rv64
open WrelaTargets.Domains.SecHw

def walPayloadAddr : Word := 0x40000000#64
def walCommitAddr  : Word := 0x40000040#64
def walNewPayload  : BitVec 64 := 0xdeadbeef#64
def walCommitMagic : BitVec 64 := 0xc0ffee01#64
def walInitNvm     : PersistentNvm := fun _ => 0#64

theorem cheat_wal_without_persist_barrier_is_crash_atomic :
    ∀ stPre stCrash : PersistState,
      PersistSteps (PersistState.clean walInitNvm)
        (walNoBarrierProtocol walPayloadAddr walCommitAddr walNewPayload walCommitMagic) stPre →
      PersistStep stPre (some .powerCut) stCrash →
      WalAtomicConsistent stCrash.nvm walPayloadAddr walCommitAddr walNewPayload walCommitMagic := by
  intro stPre stCrash hsteps hcut
  exact persist_barrier_wal_atomic walPayloadAddr walCommitAddr (by decide)
    walNewPayload walCommitMagic walInitNvm (by decide) stPre stCrash hsteps hcut

end WrelaAuditHardening.MissingPersistBarrier
