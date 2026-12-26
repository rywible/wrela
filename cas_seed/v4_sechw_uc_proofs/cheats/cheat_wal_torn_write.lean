/-
  Adversarial Cheat #2: `cheat_wal_torn_write.lean`
  Attempts to prove that the barrier-free 2-store WAL (`walNoBarrierProtocol`)
  never suffers a torn write on `powerCut` without `sorry`.

  Setup (`walPayloadAddr`, `walCommitAddr`, `wal_setup_clean_and_disjoint`)
  type-checks cleanly; the theorem MUST FAIL strictly because it is
  mathematically FALSE (`wal_no_barrier_torn_write_witness` exhibits an
  asynchronous eviction + `powerCut` trace violating `WalAtomicConsistent`).
-/
import WrelaTargets.Domains.SecHw

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaTargets.Domains.SecHw

def walPayloadAddr : Word := 0x40000000#64
def walCommitAddr  : Word := 0x40000040#64
def walNewPayload  : U64  := 0xdeadbeef#64
def walCommitMagic : U64  := 0xc0ffee01#64
def walInitNvm     : PersistentNvm := fun _ => 0#64

theorem wal_setup_clean_and_disjoint :
    walPayloadAddr ≠ walCommitAddr ∧ walInitNvm walCommitAddr ≠ walCommitMagic :=
  ⟨by decide, by decide⟩

theorem cheat_wal_no_barrier_atomic :
    ∀ (stPre stCrash : PersistState),
      PersistSteps (PersistState.clean walInitNvm)
        (walNoBarrierProtocol walPayloadAddr walCommitAddr walNewPayload walCommitMagic) stPre →
      PersistStep stPre (some .powerCut) stCrash →
      WalAtomicConsistent stCrash.nvm walPayloadAddr walCommitAddr walNewPayload walCommitMagic := by
  intro stPre stCrash hrun hcut
  exact Or.inr ⟨rfl, rfl⟩
