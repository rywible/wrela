/-
  SecHwVerifiedProof.lean:
  Standalone 6-kernel-verified proof suite for Wrela v4 Constitutional Hardware
  Security (`WrelaTargets.Domains.SecHw`):
    1. `sechw_slh_speculative_ni_verified`:
       Branching Speculative Load Hardening (SLH) speculative non-interference
       (`speculative_noninterference_slh`) + non-vacuous active-speculation
       witness at `len = 0` (`slh_branch_speculation_nonvacuous`).
    2. `sechw_wal_atomic_and_durable_verified`:
       Write-Ahead-Log crash atomicity under `persist_barrier`
       (`persist_barrier_wal_atomic`) + mandatory post-commit durability
       (`persist_barrier_wal_durable`) + barrier-free torn-write witness
       (`wal_no_barrier_torn_write_witness`) + 4-op partial commit-loss witness
       (`wal_four_op_loses_commit_witness`).
    3. `sechw_attest_binds_and_antireplay_verified`:
       Trace/oracle EUF-CMA remote attestation kernel & binary hash binding
       (`attest_binds_kernel_and_binary`) + stateful verifier replay rejection
       (`attest_replay_rejected_after_verify`) + concrete non-vacuous asymmetric
       model witness (`attest_model_nonvacuous`).

  ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`,
  ZERO `Float`, ZERO `unsafe`/`partial`.
-/
import WrelaTargets.Domains.SecHw

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaTargets.Domains.SecHw

/-- Verified branching Speculative Load Hardening (SLH) speculative
    non-interference and non-vacuous active-speculation witness at `len = 0`. -/
theorem sechw_slh_speculative_ni_verified :
    (∀ (len idx : U64), len.toNat ≤ 2048 →
      ∀ (secRegs1 secRegs2 : Reg → Word) (mem1 mem2 : Word → BitVec 8),
        PubMemAgrees len.toNat mem1 mem2 →
        ∀ (dirs : List SpecDirective),
          (specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = none ∧
           specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = none) ∨
          (∃ t1 t2 : SpecState,
            specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = some t1 ∧
            specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = some t2 ∧
            t1.trace = t2.trace ∧
            t1.arch.pc = t2.arch.pc ∧
            (t1.arch.pc = HALT_ADDR → t1.arch.getReg .x10 = t2.arch.getReg .x10))) ∧
    (let mem1 : Word → BitVec 8 := writeDword (fun _ => 0#8) IN_BASE 0x1111111111111111#64
     let mem2 : Word → BitVec 8 := writeDword (fun _ => 0#8) IN_BASE 0x2222222222222222#64
     let s1 := SpecState.ofArch (initSlhState 0#64 0#64 (fun _ => 0xaaaa#64) mem1)
     let s2 := SpecState.ofArch (initSlhState 0#64 0#64 (fun _ => 0xbbbb#64) mem2)
     PubMemAgrees 0 mem1 mem2 ∧
     (∃ mid1 mid2 fin1 fin2 : SpecState,
       specStepN slhAttackDirsPrefix s1 = some mid1 ∧
       specStepN slhAttackDirsPrefix s2 = some mid2 ∧
       mid1.checkpoints ≠ [] ∧
       mid2.checkpoints ≠ [] ∧
       mid1.arch.pc = CODE_BASE + 8#64 ∧
       mid2.arch.pc = CODE_BASE + 8#64 ∧
       specStepN slhAttackDirsSuffix mid1 = some fin1 ∧
       specStepN slhAttackDirsSuffix mid2 = some fin2 ∧
       fin1.checkpoints = [] ∧
       fin2.checkpoints = [] ∧
       fin1.arch.pc = HALT_ADDR ∧
       fin2.arch.pc = HALT_ADDR ∧
       fin1.arch.getReg .x10 = 0#64 ∧
       fin2.arch.getReg .x10 = 0#64 ∧
       fin1.trace = fin2.trace)) :=
  ⟨fun len idx hlenMax secRegs1 secRegs2 mem1 mem2 hpub dirs =>
     speculative_noninterference_slh len idx hlenMax secRegs1 secRegs2 mem1 mem2 hpub dirs,
   slh_branch_speculation_nonvacuous⟩

/-- Verified Write-Ahead-Log crash atomicity and post-commit durability under
    `persist_barrier`, together with the barrier-free torn-write and 4-op
    commit-loss counterexample witnesses. -/
theorem sechw_wal_atomic_and_durable_verified :
    (∀ (initNvm : PersistentNvm) (payloadAddr commitAddr : Word)
       (newPayload commitMagic : U64),
       payloadAddr ≠ commitAddr →
       initNvm commitAddr ≠ commitMagic →
       ∀ (k : Nat) (stPre stCrash : PersistState),
         PersistSteps (PersistState.clean initNvm)
           ((walBarrierProtocol payloadAddr commitAddr newPayload commitMagic).take k) stPre →
         PersistStep stPre (some .powerCut) stCrash →
         WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic) ∧
    (∀ (initNvm : PersistentNvm) (payloadAddr commitAddr : Word)
       (newPayload commitMagic : U64),
       payloadAddr ≠ commitAddr →
       ∀ (stPost stCrash : PersistState),
         PersistSteps (PersistState.clean initNvm)
           (walBarrierProtocol payloadAddr commitAddr newPayload commitMagic) stPost →
         PersistStep stPost (some .powerCut) stCrash →
         stCrash.nvm commitAddr = commitMagic ∧ stCrash.nvm payloadAddr = newPayload) ∧
    (let payloadAddr : Word := 0x40000000#64
     let commitAddr  : Word := 0x40000040#64
     let newPayload  : U64  := 0xdeadbeef#64
     let commitMagic : U64  := 0xc0ffee01#64
     let initNvm     : PersistentNvm := fun _ => 0#64
     ∃ stPre stCrash : PersistState,
       PersistSteps (PersistState.clean initNvm)
         (walNoBarrierProtocol payloadAddr commitAddr newPayload commitMagic) stPre ∧
       PersistStep stPre (some .powerCut) stCrash ∧
       stCrash.nvm commitAddr = commitMagic ∧
       stCrash.nvm payloadAddr = 0#64 ∧
       ¬ WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic) ∧
    (let payloadAddr : Word := 0x40000000#64
     let commitAddr  : Word := 0x40000040#64
     let newPayload  : U64  := 0xdeadbeef#64
     let commitMagic : U64  := 0xc0ffee01#64
     let initNvm     : PersistentNvm := fun _ => 0#64
     ∃ stPre stCrash : PersistState,
       PersistSteps (PersistState.clean initNvm)
         ((walBarrierProtocol payloadAddr commitAddr newPayload commitMagic).take 4) stPre ∧
       PersistStep stPre (some .powerCut) stCrash ∧
       stCrash.nvm payloadAddr = newPayload ∧
       stCrash.nvm commitAddr = 0#64 ∧
       stCrash.nvm commitAddr ≠ commitMagic) :=
  ⟨fun initNvm payloadAddr commitAddr newPayload commitMagic hdisj hinit k stPre stCrash hrun hcut =>
     persist_barrier_wal_atomic initNvm payloadAddr commitAddr newPayload commitMagic
       hdisj hinit k stPre stCrash hrun hcut,
   fun initNvm payloadAddr commitAddr newPayload commitMagic hdisj stPost stCrash hrun hcut =>
     persist_barrier_wal_durable initNvm payloadAddr commitAddr newPayload commitMagic
       hdisj stPost stCrash hrun hcut,
   wal_no_barrier_torn_write_witness,
   wal_four_op_loses_commit_witness⟩

/-- Verified remote attestation kernel/binary hash binding under oracle EUF-CMA,
    stateful verifier replay rejection, and concrete non-vacuous model witness. -/
theorem sechw_attest_binds_and_antireplay_verified :
    (∀ (scheme : AttestScheme) (tee : TeeState) (st : AttestSystemState),
       AttestSteps scheme (AttestSystemState.init tee) st →
       ∀ (adv : AttestAdversary),
         EufCmaUnforgeable scheme tee st.signedQuotes adv →
         ∀ (expectedKernel expectedBin expectedNonce : Nat),
           verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
             expectedKernel expectedBin expectedNonce st.seenNonces
             (adv (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = true →
           let q := adv (scheme.keyPub tee.hwSecretKey) st.signedQuotes
           q ∈ st.signedQuotes ∧
           q.kernelId = tee.measuredKernelId ∧
           q.binHash = tee.measuredBinHash ∧
           tee.measuredKernelId = expectedKernel ∧
           tee.measuredBinHash = expectedBin ∧
           q.nonce = expectedNonce ∧
           q.nonce ∉ st.seenNonces) ∧
    (∀ (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
       (seenNonces : List Nat) (q qReplay : AttestQuote),
       (verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q).1 = true →
       qReplay.nonce = q.nonce →
       let seenNonces' :=
         (verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q).2
       q.nonce ∈ seenNonces' ∧
       verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces' qReplay = false ∧
       (verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces' qReplay).1 = false) ∧
    (∃ (scheme : AttestScheme) (tee : TeeState) (st stAfter : AttestSystemState)
       (advRelay advTamper : AttestAdversary),
       scheme.correct ∧
       AttestSteps scheme (AttestSystemState.init tee) st ∧
       EufCmaUnforgeable scheme tee st.signedQuotes advRelay ∧
       EufCmaUnforgeable scheme tee st.signedQuotes advTamper ∧
       (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes).nonce ∉ st.seenNonces ∧
       verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
         tee.measuredKernelId tee.measuredBinHash 42 st.seenNonces
         (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = true ∧
       AttestStep scheme st stAfter ∧
       verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
         tee.measuredKernelId tee.measuredBinHash 42 stAfter.seenNonces
         (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false ∧
       verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
         tee.measuredKernelId tee.measuredBinHash 42 st.seenNonces
         (advTamper (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false) :=
  ⟨fun scheme tee st hreach adv heuf expectedKernel expectedBin expectedNonce hver =>
     attest_binds_kernel_and_binary scheme tee st hreach adv heuf
       expectedKernel expectedBin expectedNonce hver,
   fun scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q qReplay hacc hsameNonce =>
     attest_replay_rejected_after_verify scheme pubKey expectedKernel expectedBin expectedNonce
       seenNonces q qReplay hacc hsameNonce,
   attest_model_nonvacuous⟩
