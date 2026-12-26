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
    4. `sechw_dlog_nonce_commit_and_key_recovery_verified`:
       Per-signature nonce-commitment `dlogAttestScheme` backed by standard NIST
       FIPS 180-4 SHA-256 with Davies-Meyer feed-forward over proved-injective
       canonical length-prefixed byte framing (`natToBytesBE`, `encodeVarint`,
       `attestEncode`, `dlogEncode`) in the 62-bit safe-prime Schnorr algebraic
       verification model (production deployment requires >= 256-bit prime-order
       groups for computational DLOG hardness):
         - NIST FIPS 180-4 SHA-256 KATs (`""`, `"abc"`, 56-byte and 64-byte
           2-block inputs),
         - universal signing correctness and canonical encoding injectivity /
           domain separation over ALL `Nat`,
         - `+4` tamper, `2^64` limb-XOR, `>= 2^128` truncation, N1 1-round
           rate-inversion (`badBin`/`forgedNonce` and `bA`/`bB`), tampered
           `commitR`, invalid-subgroup, and rogue-commitment rejections,
         - fixed-challenge algebraic response equivocation (ROM SHVZK structure),
           restricted-class 1-query extractor impossibility proofs, nonce-reuse
           contrast law, deterministic relay-only game soundness
           (`eufCmaGame_relay_class_secure`), and hardcoded-key non-tautology
           witness (`key_leaking_adversary_wins_eufCmaGame`).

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

/-! ### NIST FIPS 180-4 SHA-256 KATs & Concrete Forgery-Rejection Witnesses (6-Kernel Verified) -/

/-- NIST FIPS 180-4 SHA-256 Known-Answer Tests: `""`, `"abc"`, the standard
    56-byte 2-block NIST test message, and a 64-byte (`0x00..0x3f`) 2-block input. -/
theorem sha256_nist_kats_verified :
    sha256Nat [] =
      0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 ∧
    sha256Nat [0x61, 0x62, 0x63] =
      0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad ∧
    sha256Nat
      [ 0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65
      , 0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67
      , 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69
      , 0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b
      , 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d
      , 0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f
      , 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71 ] =
      0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 ∧
    sha256Nat ((List.range 64).map UInt8.ofNat) =
      0xfdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem w_pk5 : dlogAttestScheme.keyPub 5 = 1024 := rfl
private theorem w_R0 : modPow ATTEST_GEN_G 0x1337beef ATTEST_PRIME_P = 3904054509322869135 := rfl
private theorem w_altR : modPow ATTEST_GEN_G (0x1337beef + 1) ATTEST_PRIME_P = 1781159982009344523 := rfl
private theorem w_D_7_100_42 :
    attestDigest256 7 100 42 =
      0xcebeac9d8d902d1bdf6628ef31cd27a2b7fa83534f8825e7dcc70fa995f533de#256 := rfl
private theorem w_H_R0_100 :
    dlogAttestHashWithCommit 3904054509322869135 7 100 42 =
      64704198112458389410922710705239325142917184358163852858263503313894556702298 := rfl
private theorem w_H_R0_104 :
    dlogAttestHashWithCommit 3904054509322869135 7 104 42 =
      106240490328353061363592221117500962025538961244417032954526921909142709900013 := rfl
private theorem w_H_altR_100 :
    dlogAttestHashWithCommit 1781159982009344523 7 100 42 =
      63095198922804795988049897542652032191265179225203233737597754367881284940927 := rfl
private theorem w_sig0 :
    dlogAttestScheme.sign 5 0x1337beef 7 100 42 =
      { commitR := 3904054509322869135, respS := 1774272673610807437 } := by
  unfold dlogAttestScheme dlogAttestChallenge
  dsimp only
  have hrm : 0x1337beef % ATTEST_ORDER_Q = 0x1337beef := rfl
  rw [hrm, w_R0, w_H_R0_100]
  rfl
private theorem w_gs0 :
    modPow ATTEST_GEN_G 1774272673610807437 ATTEST_PRIME_P = 545400896629533160 := by decide

/-- Explicit `+4` tamper rejection under FIPS 180-4 SHA-256 `dlogAttestScheme`. -/
theorem dlog_plus4_tamper_rejected :
    let tee : TeeState := { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }
    let q0 := attest dlogAttestScheme tee 0x1337beef 42
    let qPlus4 := { q0 with binHash := q0.binHash + 4 }
    dlogAttestHashWithCommit q0.signature.commitR 7 100 42 ≠
      dlogAttestHashWithCommit q0.signature.commitR 7 104 42 ∧
    dlogAttestScheme.verify (dlogAttestScheme.keyPub tee.hwSecretKey)
      qPlus4.kernelId qPlus4.binHash qPlus4.nonce qPlus4.signature = false ∧
    verifyAttestation dlogAttestScheme (dlogAttestScheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId qPlus4.binHash 42 [] qPlus4 = false := by
  dsimp only [attest]
  rw [w_sig0, w_pk5]
  dsimp only
  have hver :
      dlogAttestScheme.verify 1024 7 (100 + 4) 42
        { commitR := 3904054509322869135, respS := 1774272673610807437 } = false := by
    apply dlog_verify_false_of_group_ne
    dsimp only
    unfold dlogAttestChallenge
    rw [w_gs0, show (100 + 4 : Nat) = 104 from rfl, w_H_R0_104]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (106240490328353061363592221117500962025538961244417032954526921909142709900013 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 2289374282161473065 := by decide
    rw [hrhs]
    decide
  refine ⟨?_, hver, ?_⟩
  · rw [w_H_R0_100, w_H_R0_104]
    decide
  · unfold verifyAttestation
    dsimp only
    rw [hver]
    rfl

/-- High-limb XOR (`+ 2^64`) cancellation forgery rejection. -/
theorem dlog_limb_xor_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
    attestDigest256 7 100 42 ≠ attestDigest256 7 (100 + 2 ^ 64) (42 + 2 ^ 64) ∧
    dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
      dlogAttestHashWithCommit sig0.commitR 7 (100 + 2 ^ 64) (42 + 2 ^ 64) ∧
    dlogAttestScheme.verify pk 7 (100 + 2 ^ 64) (42 + 2 ^ 64) sig0 = false := by
  have hH :
      dlogAttestHashWithCommit 3904054509322869135 7 (100 + 2 ^ 64) (42 + 2 ^ 64) =
        23875025980110009320605697543019709519597778278914329714659510478070337467438 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hD :
        attestDigest256 7 (100 + 2 ^ 64) (42 + 2 ^ 64) =
          0xb42257f1bed69da5cc4ab35ba9da4821eefe40545450d3cfc70cc7a549c99423#256 := rfl
    rw [w_D_7_100_42, hD]
    decide
  · rw [w_sig0]
    dsimp only
    rw [w_H_R0_100, hH]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [w_sig0, w_pk5]
    dsimp only
    unfold dlogAttestChallenge
    rw [w_gs0, hH]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (23875025980110009320605697543019709519597778278914329714659510478070337467438 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 1697296866700000270 := by decide
    rw [hrhs]
    decide

/-- `binHash >= 2^128` truncation forgery rejection. -/
theorem dlog_binhash_hi128_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
    attestDigest256 7 100 42 ≠ attestDigest256 7 (100 + 2 ^ 128) 42 ∧
    dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
      dlogAttestHashWithCommit sig0.commitR 7 (100 + 2 ^ 128) 42 ∧
    dlogAttestScheme.verify pk 7 (100 + 2 ^ 128) 42 sig0 = false := by
  have hH :
      dlogAttestHashWithCommit 3904054509322869135 7 (100 + 2 ^ 128) 42 =
        68794570101454513221649699520912049596883972777170402219796780165927216282251 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hD :
        attestDigest256 7 (100 + 2 ^ 128) 42 =
          0x66f71158684215cae190b7f018804ad48113c70fddea4043124c85c491814b46#256 := rfl
    rw [w_D_7_100_42, hD]
    decide
  · rw [w_sig0]
    dsimp only
    rw [w_H_R0_100, hH]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [w_sig0, w_pk5]
    dsimp only
    unfold dlogAttestChallenge
    rw [w_gs0, hH]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (68794570101454513221649699520912049596883972777170402219796780165927216282251 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 1070506824199535179 := by decide
    rw [hrhs]
    decide

/-- `kernelId >= 2^128` truncation forgery rejection. -/
theorem dlog_kernelid_hi128_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
    attestDigest256 7 100 42 ≠ attestDigest256 (7 + 2 ^ 128) 100 42 ∧
    dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
      dlogAttestHashWithCommit sig0.commitR (7 + 2 ^ 128) 100 42 ∧
    dlogAttestScheme.verify pk (7 + 2 ^ 128) 100 42 sig0 = false := by
  have hH :
      dlogAttestHashWithCommit 3904054509322869135 (7 + 2 ^ 128) 100 42 =
        48469989682899140619734544304086524763405966288016730720260699636217527265509 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hD :
        attestDigest256 (7 + 2 ^ 128) 100 42 =
          0xa935215f87b42ff767e8627176c6cc9132eaa4e1808c539613036cdf02cea958#256 := rfl
    rw [w_D_7_100_42, hD]
    decide
  · rw [w_sig0]
    dsimp only
    rw [w_H_R0_100, hH]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [w_sig0, w_pk5]
    dsimp only
    unfold dlogAttestChallenge
    rw [w_gs0, hH]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (48469989682899140619734544304086524763405966288016730720260699636217527265509 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 2604905953515357237 := by decide
    rw [hrhs]
    decide

/-- Regression theorem closing Defect N1 (1-round Feistel-sponge rate-inversion
    forgeries):
    1. `(badBin, forgedNonce)` — an exact zero-key closed-form collision against
       honest `(7, 100 + 2^64, 42)` under the prior 1-round sponge — now yields
       strictly distinct `attestDigest256` and `dlogAttestHashWithCommit` under
       NIST FIPS 180-4 SHA-256 and is unconditionally rejected by
       `dlogAttestScheme.verify`.
    2. `(bA, bB)` — an exact 5-limb universal all-nonce collision pair under the
       prior 1-round sponge — now yields strictly distinct digests and challenges
       and is unconditionally rejected by `dlogAttestScheme.verify`. -/
theorem dlog_rate_inversion_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let bHonest : Nat := 18446744073709551716
    let badBin : Nat := 144200817050176583998433244248314740840
    let forgedNonce : Nat := 6204873119360138110
    let sigN1 := dlogAttestScheme.sign 5 0x1337beef 7 bHonest 42
    let bA : Nat := 463168356949264781713115245240911673705267871666027132333082598323981868073060
    let bB : Nat := 1219949460225368438080321015214165803363614916031960833315949868760528037197188847811082288365672
    let sigA := dlogAttestScheme.sign 5 0x1337beef 7 bA 42
    attestDigest256 7 bHonest 42 ≠ attestDigest256 7 badBin forgedNonce ∧
    dlogAttestHashWithCommit sigN1.commitR 7 bHonest 42 ≠
      dlogAttestHashWithCommit sigN1.commitR 7 badBin forgedNonce ∧
    dlogAttestScheme.verify pk 7 badBin forgedNonce sigN1 = false ∧
    attestDigest256 7 bA 42 ≠ attestDigest256 7 bB 42 ∧
    dlogAttestHashWithCommit sigA.commitR 7 bA 42 ≠
      dlogAttestHashWithCommit sigA.commitR 7 bB 42 ∧
    dlogAttestScheme.verify pk 7 bB 42 sigA = false := by
  dsimp only
  have hHn1Hon :
      dlogAttestHashWithCommit 3904054509322869135 7 18446744073709551716 42 =
        1839923622477605910739057953109479211594197334341819657088475960307210187983 := rfl
  have hHn1Bad :
      dlogAttestHashWithCommit 3904054509322869135 7 144200817050176583998433244248314740840 6204873119360138110 =
        45384138936549548710087710012139056376638139517952882902400358741380624477138 := rfl
  have hSigN1 :
      dlogAttestScheme.sign 5 0x1337beef 7 18446744073709551716 42 =
        { commitR := 3904054509322869135, respS := 1635526001087937570 } := by
    unfold dlogAttestScheme dlogAttestChallenge
    dsimp only
    have hrm : 0x1337beef % ATTEST_ORDER_Q = 0x1337beef := rfl
    rw [hrm, w_R0, hHn1Hon]
    rfl
  have hHbA :
      dlogAttestHashWithCommit 3904054509322869135 7
        463168356949264781713115245240911673705267871666027132333082598323981868073060 42 =
        49072796609774826406593915221138476167981519022285503352354597385116096156881 := rfl
  have hHbB :
      dlogAttestHashWithCommit 3904054509322869135 7
        1219949460225368438080321015214165803363614916031960833315949868760528037197188847811082288365672 42 =
        5542392286113544598014265259905950400159775491296038909970566910869302564035 := rfl
  have hSigA :
      dlogAttestScheme.sign 5 0x1337beef 7
        463168356949264781713115245240911673705267871666027132333082598323981868073060 42 =
        { commitR := 3904054509322869135, respS := 1178988662337968107 } := by
    unfold dlogAttestScheme dlogAttestChallenge
    dsimp only
    have hrm : 0x1337beef % ATTEST_ORDER_Q = 0x1337beef := rfl
    rw [hrm, w_R0, hHbA]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD1 :
        attestDigest256 7 18446744073709551716 42 =
          0x2bb3fabf1336b8c8729aab64023840c9cc8a9335039fca4aa1355e60a1a82ed5#256 := rfl
    have hD2 :
        attestDigest256 7 144200817050176583998433244248314740840 6204873119360138110 =
          0x9455e03df4615af35918646e319537f8d73987825f0d1b6876aa7bd4de5f4400#256 := rfl
    rw [hD1, hD2]
    decide
  · rw [hSigN1]
    dsimp only
    rw [hHn1Hon, hHn1Bad]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [hSigN1, w_pk5]
    dsimp only
    unfold dlogAttestChallenge
    rw [hHn1Bad]
    have hlhs : modPow ATTEST_GEN_G 1635526001087937570 ATTEST_PRIME_P = 1406844600928833902 := by decide
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (45384138936549548710087710012139056376638139517952882902400358741380624477138 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 2953336302570503911 := by decide
    rw [hlhs, hrhs]
    decide
  · have hDA :
        attestDigest256 7
          463168356949264781713115245240911673705267871666027132333082598323981868073060 42 =
          0xd6cf1bf8710a62975913fa2158f5d637429183cc23b290961d3a1b7acec9374d#256 := rfl
    have hDB :
        attestDigest256 7
          1219949460225368438080321015214165803363614916031960833315949868760528037197188847811082288365672 42 =
          0x1b0a041de3c4d20fb6ca1c7f4aaa0b0e586733bd8e3691328a4879966f70e634#256 := rfl
    rw [hDA, hDB]
    decide
  · rw [hSigA]
    dsimp only
    rw [hHbA, hHbB]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [hSigA, w_pk5]
    dsimp only
    unfold dlogAttestChallenge
    rw [hHbB]
    have hlhs : modPow ATTEST_GEN_G 1178988662337968107 ATTEST_PRIME_P = 3997383462718652292 := by decide
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (5542392286113544598014265259905950400159775491296038909970566910869302564035 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 2584741000639973144 := by decide
    rw [hlhs, hrhs]
    decide

/-- Tampered `commitR` (both valid alternate subgroup element and non-canonical
    `R + p`) rejection. -/
theorem dlog_tampered_commitR_rejected :
    let tee : TeeState := { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }
    let pk := dlogAttestScheme.keyPub tee.hwSecretKey
    let sig0 := dlogAttestScheme.sign tee.hwSecretKey 0x1337beef 7 100 42
    let altR := modPow ATTEST_GEN_G (0x1337beef + 1) ATTEST_PRIME_P
    let sigAltR : AttestSig := { commitR := altR, respS := sig0.respS }
    let sigNonCanon : AttestSig := { commitR := sig0.commitR + ATTEST_PRIME_P, respS := sig0.respS }
    dlogAttestChallenge sig0.commitR 7 100 42 ≠ dlogAttestChallenge altR 7 100 42 ∧
    dlogAttestScheme.verify pk 7 100 42 sigAltR = false ∧
    dlogAttestScheme.verify pk 7 100 42 sigNonCanon = false := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [w_sig0, w_altR]
    dsimp only
    unfold dlogAttestChallenge
    rw [w_H_R0_100, w_H_altR_100]
    decide
  · apply dlog_verify_false_of_group_ne
    dsimp only
    rw [w_sig0, w_pk5, w_altR]
    dsimp only
    unfold dlogAttestChallenge
    rw [w_gs0, w_H_altR_100]
    have hrhs :
        (1781159982009344523 *
          modPow 1024
            (63095198922804795988049897542652032191265179225203233737597754367881284940927 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 814389965592667332 := by decide
    rw [hrhs]
    decide
  · exact dlog_invalid_subgroup_R_rejected _ _ _ _ _ _ (Or.inr (Or.inl (Nat.le_add_left _ _)))

/-- Rogue-commitment forgery rejection (`R_rogue = g^s * pk^(q - e0) mod p`). -/
theorem dlog_rogue_commitment_blocked :
    let pk := dlogAttestScheme.keyPub 5
    let s := 100
    let e0 := 15
    let rogueR :=
      (modPow ATTEST_GEN_G s ATTEST_PRIME_P *
        modPow pk (ATTEST_ORDER_Q - e0) ATTEST_PRIME_P) % ATTEST_PRIME_P
    rogueR < ATTEST_PRIME_P ∧
    rogueR ≠ 0 ∧
    modPow rogueR ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
    modPow ATTEST_GEN_G s ATTEST_PRIME_P =
      (rogueR * modPow pk e0 ATTEST_PRIME_P) % ATTEST_PRIME_P ∧
    dlogAttestChallenge rogueR 7 100 42 ≠ e0 ∧
    dlogAttestScheme.verify pk 7 100 42 { commitR := rogueR, respS := s } = false := by
  dsimp only
  have hR :
      (modPow ATTEST_GEN_G 100 ATTEST_PRIME_P *
        modPow (dlogAttestScheme.keyPub 5) (ATTEST_ORDER_Q - 15) ATTEST_PRIME_P) % ATTEST_PRIME_P =
      1125899906842624 := by decide
  have he25 : dlogAttestChallenge 1125899906842624 7 100 42 = 504028423500891526 := rfl
  rw [hR]
  refine ⟨by decide, by decide, by decide, by decide, by rw [he25]; decide, ?_⟩
  apply dlog_verify_false_of_group_ne
  dsimp only
  rw [w_pk5, he25]
  have hlhs : modPow ATTEST_GEN_G 100 ATTEST_PRIME_P = 19320948525056000 := by decide
  have hrhs :
      (1125899906842624 * modPow 1024 504028423500891526 ATTEST_PRIME_P) % ATTEST_PRIME_P =
        2054044850222406852 := by decide
  rw [hlhs, hrhs]
  decide

/-! ### Extended Cryptographic Theorems (6-Kernel Verified in `bwrap`) -/

theorem hmacSha256AttestScheme_correct (sk : U64) (k b n : Nat) :
    hmacSha256AttestScheme.verify sk k b n
      (hmacSha256AttestScheme.mac sk (hmacSha256AttestScheme.digest k b n)) = true := by
  simp [hmacSha256AttestScheme]

private theorem attest_neg_one_not_in_subgroup :
    modPow (ATTEST_PRIME_P - 1) ATTEST_ORDER_Q ATTEST_PRIME_P ≠ 1 := by decide

private theorem attest_two_not_in_subgroup :
    modPow 2 ATTEST_ORDER_Q ATTEST_PRIME_P ≠ 1 := by decide

/-- Concrete universal subgroup-attack rejections: `R = 0`, out-of-range `R = p`,
    order-2 small-subgroup element `R = p - 1`, and order-`2q` quadratic non-residue
    `R = 2` are ALL rejected for EVERY `(pk, k, b, n, s)`. -/
theorem dlog_invalid_subgroup_witnesses_rejected (pk k b n s : Nat) :
    dlogAttestScheme.verify pk k b n { commitR := 0, respS := s } = false ∧
    dlogAttestScheme.verify pk k b n { commitR := ATTEST_PRIME_P, respS := s } = false ∧
    dlogAttestScheme.verify pk k b n { commitR := ATTEST_PRIME_P - 1, respS := s } = false ∧
    dlogAttestScheme.verify pk k b n { commitR := 2, respS := s } = false :=
  ⟨ dlog_invalid_subgroup_R_rejected pk k b n 0 s (Or.inl rfl)
  , dlog_invalid_subgroup_R_rejected pk k b n ATTEST_PRIME_P s (Or.inr (Or.inl (Nat.le_refl _)))
  , dlog_invalid_subgroup_R_rejected pk k b n (ATTEST_PRIME_P - 1) s (Or.inr (Or.inr attest_neg_one_not_in_subgroup))
  , dlog_invalid_subgroup_R_rejected pk k b n 2 s (Or.inr (Or.inr attest_two_not_in_subgroup))
  ⟩

/-- **Exact Failure Characterization of Fixed-Nonce Linear Key Recovery
    (`dlog_fixed_nonce_attack_iff`)**:
    For ANY secret key `sk`, ANY per-signature nonce `r`, ANY message `(k, b, n)`,
    ANY fixed guessed nonce `rGuess` (including the legacy `rGuess = 1`), and ANY
    modular inverse `eInv` of `e = dlogAttestChallenge sig.commitR k b n`,
    `legacyLinearKeyRecovery rGuess sig.respS eInv = sk % ATTEST_ORDER_Q` holds
    **IF AND ONLY IF** `r % ATTEST_ORDER_Q = rGuess % ATTEST_ORDER_Q`. -/
theorem dlog_fixed_nonce_attack_iff (sk r k b n rGuess eInv : Nat)
    (hinv : (dlogAttestChallenge (dlogAttestScheme.sign sk r k b n).commitR k b n * eInv) %
      ATTEST_ORDER_Q = 1) :
    legacyLinearKeyRecovery rGuess (dlogAttestScheme.sign sk r k b n).respS eInv =
      sk % ATTEST_ORDER_Q ↔ r % ATTEST_ORDER_Q = rGuess % ATTEST_ORDER_Q := by
  let q := ATTEST_ORDER_Q
  let rM := r % q
  let gM := rGuess % q
  let skM := sk % q
  let e := dlogAttestChallenge (dlogAttestScheme.sign sk r k b n).commitR k b n
  have hq : 0 < q := attest_order_q_pos
  have hrLt : rM < q := Nat.mod_lt r hq
  have hgLt : gM < q := Nat.mod_lt rGuess hq
  have hskLt : skM < q := Nat.mod_lt sk hq
  have hsEq : (dlogAttestScheme.sign sk r k b n).respS = (rM + skM * e) % q := rfl
  have hsLt : (rM + skM * e) % q < q := Nat.mod_lt _ hq
  have hskMul : ((skM * e) * eInv) % q = skM := by
    rw [Nat.mul_assoc, Nat.mul_mod skM (e * eInv), hinv, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt hskLt]
  change (((dlogAttestScheme.sign sk r k b n).respS + q - gM) * eInv) % q = skM ↔ rM = gM
  rw [hsEq]
  constructor
  · intro hrec
    have heqMul : (((rM + skM * e) % q + q - gM) * eInv) % q = ((skM * e) * eInv) % q := by
      rw [hskMul]; exact hrec
    have hdiff : ((rM + skM * e) % q + q - gM) % q = (skM * e) % q :=
      mod_mul_cancel_unit hinv heqMul
    have hadd : (rM + skM * e) % q = (gM + skM * e) % q := by
      have hlhs : (((rM + skM * e) % q + q - gM) % q + gM) % q = (rM + skM * e) % q := by
        have := mod_sub_add_cancel (s := (rM + skM * e) % q) (b := gM) hq hsLt
        simpa [Nat.mod_eq_of_lt hgLt] using this
      have hrhs : (((rM + skM * e) % q + q - gM) % q + gM) % q = (gM + skM * e) % q := by
        rw [hdiff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
      rw [← hlhs, hrhs]
    exact mod_add_cancel_right hq hrLt hgLt hadd
  · intro hreq
    have hdiff : ((rM + skM * e) % q + q - gM) % q = (skM * e) % q := by
      apply mod_add_cancel_right (c := gM) hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      have hlhs : (((rM + skM * e) % q + q - gM) % q + gM) % q = (rM + skM * e) % q := by
        have := mod_sub_add_cancel (s := (rM + skM * e) % q) (b := gM) hq hsLt
        simpa [Nat.mod_eq_of_lt hgLt] using this
      have hrhs : ((skM * e) % q + gM) % q = (rM + skM * e) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm, hreq]
      rw [hlhs, hrhs]
    calc
      (((rM + skM * e) % q + q - gM) * eInv) % q
          = ((((rM + skM * e) % q + q - gM) % q) * eInv) % q := (mul_mod_left _ _ _).symm
      _ = (((skM * e) % q) * eInv) % q := by rw [hdiff]
      _ = ((skM * e) * eInv) % q := mul_mod_left _ _ _
      _ = skM := hskMul

/-- **1-Query Fixed-`r = 1` Key-Recovery Attack Fails (`dlog_fixed_r1_attack_fails`)**:
    For EVERY secret key `sk`, EVERY message `(k, b, n)`, EVERY fresh nonce `r`
    with `r % ATTEST_ORDER_Q ≠ 1` (`q - 1` out of `q` nonces), and EVERY modular
    inverse `eInv` of the challenge, the old fixed-`r = 1` linear recovery formula
    STRICTLY FAILS to recover `sk % ATTEST_ORDER_Q`! -/
theorem dlog_fixed_r1_attack_fails (sk r k b n eInv : Nat)
    (hinv : (dlogAttestChallenge (dlogAttestScheme.sign sk r k b n).commitR k b n * eInv) %
      ATTEST_ORDER_Q = 1)
    (hne1 : r % ATTEST_ORDER_Q ≠ 1) :
    legacyLinearKeyRecovery 1 (dlogAttestScheme.sign sk r k b n).respS eInv ≠
      sk % ATTEST_ORDER_Q := by
  intro hrec
  have h1mod : 1 % ATTEST_ORDER_Q = 1 := by decide
  have heq := (dlog_fixed_nonce_attack_iff sk r k b n 1 eInv hinv).mp hrec
  rw [h1mod] at heq
  exact hne1 heq

/-- **1-Query Fixed-Challenge Algebraic Response Equivocation
    (`dlog_response_equivocation_1query`)**:
    For ANY signature `sig = dlogAttestScheme.sign sk1 r1 k b n` produced under
    `(sk1, r1)` with fixed challenge `e = dlogAttestChallenge sig.commitR k b n`,
    and EVERY candidate secret key `sk2`, there exists a UNIQUE `r2 < q`
    satisfying the modular response equation `r2 + (sk2 % q) * e ≡ sig.respS (mod q)`
    whose matching subgroup commitment `R2 = g^r2 mod p` satisfies the Schnorr
    group equation `g^s ≡ R2 * pk2^e (mod p)` for that *fixed* challenge `e`.
    Furthermore, whenever `sk1 % q ≠ sk2 % q` and `e` is invertible mod `q`,
    `r2 ≠ r1 % q`.

    **Model-scope note:** This is fixed-challenge algebraic response equivocation;
    it does NOT claim `(R2, sig.respS)` verifies under the concrete hash
    `dlogAttestChallenge R2 k b n` in the standard model (where `R2` generally
    induces a different challenge `e' ≠ e`). In the Random Oracle Model (ROM),
    programming `H(R2, k, b, n) := e` yields SHVZK transcript simulation; in the
    standard model with concrete `R` fixed, `sk mod q` is information-theoretically
    determined by the discrete log `pk = g^(sk % q) mod p` (and computable in
    this 62-bit verification model group). -/
theorem dlog_response_equivocation_1query (sk1 r1 sk2 k b n : Nat) :
    let sig := dlogAttestScheme.sign sk1 r1 k b n
    let e   := dlogAttestChallenge sig.commitR k b n
    let pk2 := dlogAttestScheme.keyPub sk2
    ∃ r2 < ATTEST_ORDER_Q,
      (r2 + (sk2 % ATTEST_ORDER_Q) * e) % ATTEST_ORDER_Q = sig.respS ∧
      (∀ r2' < ATTEST_ORDER_Q,
        (r2' + (sk2 % ATTEST_ORDER_Q) * e) % ATTEST_ORDER_Q = sig.respS → r2' = r2) ∧
      (let R2 := modPow ATTEST_GEN_G r2 ATTEST_PRIME_P
       R2 < ATTEST_PRIME_P ∧ R2 ≠ 0 ∧ modPow R2 ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
       modPow ATTEST_GEN_G sig.respS ATTEST_PRIME_P =
         (R2 * modPow pk2 e ATTEST_PRIME_P) % ATTEST_PRIME_P) ∧
      (∀ eInv, (e * eInv) % ATTEST_ORDER_Q = 1 →
        sk1 % ATTEST_ORDER_Q ≠ sk2 % ATTEST_ORDER_Q → r2 ≠ r1 % ATTEST_ORDER_Q) := by
  dsimp only
  let q := ATTEST_ORDER_Q
  let sig := dlogAttestScheme.sign sk1 r1 k b n
  let e := dlogAttestChallenge sig.commitR k b n
  have hq : 0 < q := attest_order_q_pos
  have heLt : e < q := Nat.mod_lt _ hq
  have hsLt : sig.respS < q := Nat.mod_lt _ hq
  let r2 := (sig.respS + q - ((sk2 % q) * e) % q) % q
  have hr2Lt : r2 < q := Nat.mod_lt _ hq
  have hrel : (r2 + (sk2 % q) * e) % q = sig.respS :=
    mod_sub_add_cancel hq hsLt
  obtain ⟨hR2lt, hR2ne, hR2ord⟩ := attest_gen_pow_in_subgroup r2 hr2Lt
  have hgrp := attest_schnorr_group_eq sk2 r2 e sig.respS hr2Lt heLt hsLt hrel
  refine ⟨r2, hr2Lt, hrel, ?_, ⟨hR2lt, hR2ne, hR2ord, hgrp⟩, ?_⟩
  · intro r2' hr2'Lt hrel'
    exact mod_add_cancel_right hq hr2'Lt hr2Lt (hrel'.trans hrel.symm)
  · intro eInv hinv hneSk hr2Eq
    have hs1 : (r1 % q + (sk1 % q) * e) % q = sig.respS := rfl
    have hs2 : (r1 % q + (sk2 % q) * e) % q = sig.respS := by rw [← hr2Eq]; exact hrel
    have hmulEq : ((sk1 % q) * e) % q = ((sk2 % q) * e) % q := by
      apply mod_add_cancel_right (c := r1 % q) hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      have hL : ((sk1 % q * e) % q + r1 % q) % q = (r1 % q + sk1 % q * e) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
      have hR : ((sk2 % q * e) % q + r1 % q) % q = (r1 % q + sk2 % q * e) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
      rw [hL, hR, hs1, hs2]
    have hskEq : sk1 % q = sk2 % q := by
      have h1 : (((sk1 % q) * e) * eInv) % q = (((sk2 % q) * e) * eInv) % q := by
        rw [← mul_mod_left, hmulEq, mul_mod_left]
      rw [Nat.mul_assoc, Nat.mul_mod (sk1 % q) (e * eInv), hinv, Nat.mul_one,
          Nat.mul_assoc, Nat.mul_mod (sk2 % q) (e * eInv), hinv, Nat.mul_one,
          Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, Nat.mod_mod] at h1
      exact h1
    exact hneSk hskEq

/-- **No 1-Query Response-Only Key Extractor (`dlog_no_1query_response_extractor`)**:
    Rules out any deterministic extractor `extract : Nat → Nat → Nat → Nat → Nat`
    that inspects ONLY `(k, b, n, sig.respS)` — without observing `sig.commitR`
    (or `pk`) — from recovering `sk % q` across all `(sk, r)` pairs: for
    `e0 = dlogAttestChallenge (g^0 mod p) 7 100 42`, keys `sk1 = 0` (with
    `r1 = e0`) and `sk2 = 1` (with `r2 = 0`) produce the identical response
    `respS = e0`.

    **Model-scope note:** This does NOT rule out unbounded extractors given
    `sig.commitR` (or `pk`), which can information-theoretically solve discrete
    logarithms in this 62-bit verification model group. -/
theorem dlog_no_1query_response_extractor :
    ¬ ∃ (extract : Nat → Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        extract k b n (dlogAttestScheme.sign sk r k b n).respS = sk % ATTEST_ORDER_Q := by
  rintro ⟨extract, hex⟩
  let q := ATTEST_ORDER_Q
  let e0 := dlogAttestChallenge (modPow ATTEST_GEN_G 0 ATTEST_PRIME_P) 7 100 42
  have he0Lt : e0 < q := Nat.mod_lt _ attest_order_q_pos
  have h1lt : 1 < q := by decide
  have hs1 : (dlogAttestScheme.sign 0 e0 7 100 42).respS = e0 := by
    dsimp only [dlogAttestScheme]
    rw [Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt he0Lt]
  have hs2 : (dlogAttestScheme.sign 1 0 7 100 42).respS = e0 := by
    dsimp only [dlogAttestScheme]
    rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt h1lt, Nat.one_mul, Nat.mod_eq_of_lt he0Lt]
  have hne : (0 % q) ≠ (1 % q) := by decide
  have h1 := hex 0 e0 7 100 42
  have h2 := hex 1 0 7 100 42
  rw [hs1] at h1
  rw [hs2] at h2
  exact hne (h1.symm.trans h2)

/-- **No 1-Query `R`-Independent-Offset Affine Key Extractor
    (`dlog_no_1query_affine_extractor`)**:
    Rules out the exact algebraic extractor class
    `(a(k, b, n, R) * s + c(k, b, n)) % q`, where the slope `a` may depend
    arbitrarily on `(k, b, n, R)` while the additive offset `c(k, b, n)` does NOT
    depend on `R`. (Does not rule out an extractor whose additive offset depends
    on `R`, e.g., computing `-dlog_g(R) * e^(-1) mod q`.) -/
theorem dlog_no_1query_affine_extractor :
    ¬ ∃ (a : Nat → Nat → Nat → Nat → Nat) (c : Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        let sig := dlogAttestScheme.sign sk r k b n
        (a k b n sig.commitR * sig.respS + c k b n) % ATTEST_ORDER_Q = sk % ATTEST_ORDER_Q := by
  rintro ⟨a, c, hex⟩
  let q := ATTEST_ORDER_Q
  let c0 := c 7 100 42
  have hrel : ∀ r : Nat, r < q →
      (r + c0 * dlogAttestChallenge (modPow ATTEST_GEN_G r ATTEST_PRIME_P) 7 100 42) % q = 0 := by
    intro r hr
    let R := modPow ATTEST_GEN_G r ATTEST_PRIME_P
    let e := dlogAttestChallenge R 7 100 42
    let aR := a 7 100 42 R
    have h0 : (aR * r + c0) % q = 0 := by
      have hx := hex 0 r 7 100 42
      dsimp only [dlogAttestScheme] at hx
      rw [Nat.mod_eq_of_lt hr, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hr] at hx
      exact hx
    have h1 : (aR * ((r + e) % q) + c0) % q = 1 := by
      have h1lt : 1 < q := by decide
      have hx := hex 1 r 7 100 42
      dsimp only [dlogAttestScheme] at hx
      rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h1lt, Nat.one_mul] at hx
      exact hx
    have hunit : (e * aR) % q = 1 := by
      have hstep : (aR * ((r + e) % q) + c0) % q = (e * aR) % q := by
        calc
          (aR * ((r + e) % q) + c0) % q
              = ((aR * ((r + e) % q)) % q + c0 % q) % q := by rw [Nat.add_mod]
          _ = ((aR * (r + e)) % q + c0 % q) % q := by
                rw [Nat.mul_mod aR ((r + e) % q), Nat.mod_mod, ← Nat.mul_mod]
          _ = (aR * (r + e) + c0) % q := by rw [← Nat.add_mod]
          _ = ((aR * r + c0) + aR * e) % q := by
                rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (aR * e) c0, ← Nat.add_assoc]
          _ = ((aR * r + c0) % q + (aR * e) % q) % q := by rw [Nat.add_mod]
          _ = (0 + (aR * e) % q) % q := by rw [h0]
          _ = (e * aR) % q := by rw [Nat.zero_add, Nat.mod_mod, Nat.mul_comm]
      rw [← hstep, h1]
    calc
      (r + c0 * e) % q
          = (1 * r + c0 * e) % q := by rw [Nat.one_mul]
      _ = (((e * aR) % q) * r + c0 * e) % q := by rw [hunit]
      _ = ((((e * aR) % q) * r) % q + (c0 * e) % q) % q := by rw [Nat.add_mod]
      _ = (((e * aR) * r) % q + (c0 * e) % q) % q := by
            rw [Nat.mul_mod ((e * aR) % q) r, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((e * aR) * r + c0 * e) % q := by rw [← Nat.add_mod]
      _ = ((aR * r + c0) * e) % q := by
            rw [Nat.add_mul, Nat.mul_assoc e aR r, Nat.mul_comm e (aR * r)]
      _ = (((aR * r + c0) % q) * e) % q := (mul_mod_left _ _ _).symm
      _ = (0 * e) % q := by rw [h0]
      _ = 0 := by rw [Nat.zero_mul, Nat.zero_mod]
  have hc0 : c0 % q = 0 := by
    have hx := hex 0 0 7 100 42
    dsimp only [dlogAttestScheme] at hx
    rw [Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.zero_add] at hx
    exact hx
  let e1 := dlogAttestChallenge (modPow ATTEST_GEN_G 1 ATTEST_PRIME_P) 7 100 42
  have hr1 : (1 + c0 * e1) % q = 0 := hrel 1 (by decide)
  have hzero : 1 % q = 0 := by
    calc
      1 % q = (1 % q + 0) % q := by rw [Nat.add_zero, Nat.mod_mod]
      _ = (1 % q + (0 * e1) % q) % q := by rw [Nat.zero_mul, Nat.zero_mod]
      _ = (1 % q + ((c0 % q) * e1) % q) % q := by rw [hc0]
      _ = (1 % q + (c0 * e1) % q) % q := by rw [mul_mod_left]
      _ = (1 + c0 * e1) % q := by rw [← Nat.add_mod]
      _ = 0 := hr1
  have h1ne0 : 1 % q ≠ 0 := by decide
  exact h1ne0 hzero

/-- **Two-Message Fixed-Challenge Algebraic Response Equivocation
    (`dlog_two_message_fresh_nonces_underdetermined`)**:
    Extends `dlog_response_equivocation_1query` to two messages under fixed
    challenges `e1 = dlogAttestChallenge R1 k1 b1 n1` and
    `e2 = dlogAttestChallenge R2 k2 b2 n2`. -/
theorem dlog_two_message_fresh_nonces_underdetermined
    (sk1 sk2 k1 b1 n1 k2 b2 n2 R1 R2 s1 s2 : Nat)
    (hs1 : s1 < ATTEST_ORDER_Q) (hs2 : s2 < ATTEST_ORDER_Q) :
    let e1 := dlogAttestChallenge R1 k1 b1 n1
    let e2 := dlogAttestChallenge R2 k2 b2 n2
    let pk2 := dlogAttestScheme.keyPub sk2
    (∃ r1 < ATTEST_ORDER_Q, ∃ r2 < ATTEST_ORDER_Q,
      (r1 + (sk2 % ATTEST_ORDER_Q) * e1) % ATTEST_ORDER_Q = s1 ∧
      (r2 + (sk2 % ATTEST_ORDER_Q) * e2) % ATTEST_ORDER_Q = s2 ∧
      let R1' := modPow ATTEST_GEN_G r1 ATTEST_PRIME_P
      let R2' := modPow ATTEST_GEN_G r2 ATTEST_PRIME_P
      R1' < ATTEST_PRIME_P ∧ R1' ≠ 0 ∧ modPow R1' ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
      R2' < ATTEST_PRIME_P ∧ R2' ≠ 0 ∧ modPow R2' ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
      modPow ATTEST_GEN_G s1 ATTEST_PRIME_P =
        (R1' * modPow pk2 e1 ATTEST_PRIME_P) % ATTEST_PRIME_P ∧
      modPow ATTEST_GEN_G s2 ATTEST_PRIME_P =
        (R2' * modPow pk2 e2 ATTEST_PRIME_P) % ATTEST_PRIME_P ∧
      (∀ r1' < ATTEST_ORDER_Q, (r1' + (sk2 % ATTEST_ORDER_Q) * e1) % ATTEST_ORDER_Q = s1 → r1' = r1) ∧
      (∀ r2' < ATTEST_ORDER_Q, (r2' + (sk2 % ATTEST_ORDER_Q) * e2) % ATTEST_ORDER_Q = s2 → r2' = r2)) ∧
    (∀ r1Orig r2Orig : Nat,
      let sig1 := dlogAttestScheme.sign sk1 r1Orig k1 b1 n1
      let sig2 := dlogAttestScheme.sign sk1 r2Orig k2 b2 n2
      let e1Orig := dlogAttestChallenge sig1.commitR k1 b1 n1
      let e2Orig := dlogAttestChallenge sig2.commitR k2 b2 n2
      ∃ r1' < ATTEST_ORDER_Q, ∃ r2' < ATTEST_ORDER_Q,
        (r1' + (sk2 % ATTEST_ORDER_Q) * e1Orig) % ATTEST_ORDER_Q = sig1.respS ∧
        (r2' + (sk2 % ATTEST_ORDER_Q) * e2Orig) % ATTEST_ORDER_Q = sig2.respS) := by
  dsimp only
  let q := ATTEST_ORDER_Q
  have hq : 0 < q := attest_order_q_pos
  constructor
  · let e1 := dlogAttestChallenge R1 k1 b1 n1
    let e2 := dlogAttestChallenge R2 k2 b2 n2
    have he1Lt : e1 < q := Nat.mod_lt _ hq
    have he2Lt : e2 < q := Nat.mod_lt _ hq
    let r1 := (s1 + q - ((sk2 % q) * e1) % q) % q
    let r2 := (s2 + q - ((sk2 % q) * e2) % q) % q
    have hr1Lt : r1 < q := Nat.mod_lt _ hq
    have hr2Lt : r2 < q := Nat.mod_lt _ hq
    have hrel1 : (r1 + (sk2 % q) * e1) % q = s1 := mod_sub_add_cancel hq hs1
    have hrel2 : (r2 + (sk2 % q) * e2) % q = s2 := mod_sub_add_cancel hq hs2
    obtain ⟨hR1lt, hR1ne, hR1ord⟩ := attest_gen_pow_in_subgroup r1 hr1Lt
    obtain ⟨hR2lt, hR2ne, hR2ord⟩ := attest_gen_pow_in_subgroup r2 hr2Lt
    have hgrp1 := attest_schnorr_group_eq sk2 r1 e1 s1 hr1Lt he1Lt hs1 hrel1
    have hgrp2 := attest_schnorr_group_eq sk2 r2 e2 s2 hr2Lt he2Lt hs2 hrel2
    exact ⟨r1, hr1Lt, r2, hr2Lt, hrel1, hrel2,
      hR1lt, hR1ne, hR1ord, hR2lt, hR2ne, hR2ord, hgrp1, hgrp2,
      fun r1' hr1' h => mod_add_cancel_right hq hr1' hr1Lt (h.trans hrel1.symm),
      fun r2' hr2' h => mod_add_cancel_right hq hr2' hr2Lt (h.trans hrel2.symm)⟩
  · intro r1Orig r2Orig
    obtain ⟨r1', hr1'Lt, hrel1', _, _, _⟩ :=
      dlog_response_equivocation_1query sk1 r1Orig sk2 k1 b1 n1
    obtain ⟨r2', hr2'Lt, hrel2', _, _, _⟩ :=
      dlog_response_equivocation_1query sk1 r2Orig sk2 k2 b2 n2
    exact ⟨r1', hr1'Lt, r2', hr2'Lt, hrel1', hrel2'⟩

/-- **Contrast — Nonce-Reuse Key-Leakage Law (`dlog_nonce_reuse_leaks_key`)**:
    Demonstrates why per-signature nonce freshness is strictly mandatory:
    if a signer reuses the same nonce (`r1 % q = r2 % q`) across two signatures
    whose challenges differ invertibly (`(((e1 + q - e2) % q) * deInv) % q = 1`),
    then the classical Schnorr difference formula recovers `sk % q` exactly. -/
theorem dlog_nonce_reuse_leaks_key (sk r1 r2 k1 b1 n1 k2 b2 n2 deInv : Nat)
    (hreuse : r1 % ATTEST_ORDER_Q = r2 % ATTEST_ORDER_Q)
    (hinv : let e1 := dlogAttestChallenge (dlogAttestScheme.sign sk r1 k1 b1 n1).commitR k1 b1 n1
            let e2 := dlogAttestChallenge (dlogAttestScheme.sign sk r2 k2 b2 n2).commitR k2 b2 n2
            (((e1 + ATTEST_ORDER_Q - e2) % ATTEST_ORDER_Q) * deInv) % ATTEST_ORDER_Q = 1) :
    let sig1 := dlogAttestScheme.sign sk r1 k1 b1 n1
    let sig2 := dlogAttestScheme.sign sk r2 k2 b2 n2
    (((sig1.respS + ATTEST_ORDER_Q - sig2.respS) % ATTEST_ORDER_Q) * deInv) % ATTEST_ORDER_Q =
      sk % ATTEST_ORDER_Q := by
  dsimp only at hinv ⊢
  let q := ATTEST_ORDER_Q
  let rM := r1 % q
  let skM := sk % q
  let e1 := dlogAttestChallenge (dlogAttestScheme.sign sk r1 k1 b1 n1).commitR k1 b1 n1
  let e2 := dlogAttestChallenge (dlogAttestScheme.sign sk r2 k2 b2 n2).commitR k2 b2 n2
  let s1 := (dlogAttestScheme.sign sk r1 k1 b1 n1).respS
  let s2 := (dlogAttestScheme.sign sk r2 k2 b2 n2).respS
  have hq : 0 < q := attest_order_q_pos
  have he2Lt : e2 < q := Nat.mod_lt _ hq
  have hs1Lt : s1 < q := Nat.mod_lt _ hq
  have hs2Lt : s2 < q := Nat.mod_lt _ hq
  have hskLt : skM < q := Nat.mod_lt _ hq
  have hs1Def : s1 = (rM + skM * e1) % q := rfl
  have hs2Def : s2 = (rM + skM * e2) % q := by
    change (r2 % q + skM * e2) % q = (rM + skM * e2) % q
    rw [← hreuse]
  have hdiff : (s1 + q - s2) % q = (skM * ((e1 + q - e2) % q)) % q := by
    apply mod_add_cancel_right (c := s2) hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
    have hlhs : ((s1 + q - s2) % q + s2) % q = s1 := by
      have := mod_sub_add_cancel (s := s1) (b := s2) hq hs1Lt
      simpa [Nat.mod_eq_of_lt hs2Lt] using this
    have hrhs : ((skM * ((e1 + q - e2) % q)) % q + s2) % q = s1 := by
      calc
        ((skM * ((e1 + q - e2) % q)) % q + s2) % q
            = ((skM * (e1 + q - e2)) % q + (rM + skM * e2) % q) % q := by
              rw [mul_mod_right, hs2Def]
        _ = (skM * (e1 + q - e2) + (rM + skM * e2)) % q := by rw [← Nat.add_mod]
        _ = (rM + skM * ((e1 + q - e2) + e2)) % q := by
              rw [Nat.mul_add, Nat.add_comm rM (skM * e2), ← Nat.add_assoc,
                  Nat.add_comm (skM * (e1 + q - e2) + skM * e2) rM]
        _ = (rM + skM * (e1 + q)) % q := by
              have hsum : e1 + q - e2 + e2 = e1 + q := by omega
              rw [hsum]
        _ = ((rM + skM * e1) + skM * q) % q := by
              rw [Nat.mul_add, Nat.add_assoc]
        _ = (rM + skM * e1) % q := by rw [Nat.add_mul_mod_self_right]
        _ = s1 := hs1Def.symm
    rw [hlhs, hrhs]
  calc
    (((s1 + q - s2) % q) * deInv) % q
        = (((skM * ((e1 + q - e2) % q)) % q) * deInv) % q := by rw [hdiff]
    _ = ((skM * ((e1 + q - e2) % q)) * deInv) % q := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (skM * (((e1 + q - e2) % q) * deInv)) % q := by rw [Nat.mul_assoc]
    _ = (skM % q * ((((e1 + q - e2) % q) * deInv) % q)) % q := by rw [Nat.mul_mod]
    _ = (skM % q * 1) % q := by rw [hinv]
    _ = skM := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hskLt]

/-- **Non-Tautology & Quantifier-Scope Witness (`key_leaking_adversary_wins_eufCmaGame`)**:
    A deterministic adversary with access to (or hardcoding) `tee.hwSecretKey`
    makes ZERO oracle queries (`queryCount = 0`, `oracleLog = []`) and forges a
    valid verifying quote winning `AdvWins`, proving BOTH that `EufCmaGameSecure`
    is non-tautological AND that worst-case `∀ tee sigNonces` deterministic
    soundness cannot hold for arbitrary unbounded/hardcoded-key adversaries. -/
theorem key_leaking_adversary_wins_eufCmaGame (tee : TeeState)
    (sigNonces : Nat → Nat) (forgeSigNonce fakeBin nonce : Nat) :
    let keyLeakingAdv : BoundedAttestAdversary :=
      { queryCount := 0
        queries    := fun _ => []
        forge      := fun _ _ =>
          { kernelId  := tee.measuredKernelId
            binHash   := fakeBin
            nonce     := nonce
            signature := dlogAttestScheme.sign tee.hwSecretKey forgeSigNonce
                           tee.measuredKernelId fakeBin nonce } }
    let res := runEufCmaGame dlogAttestScheme tee sigNonces keyLeakingAdv
    res.1 = [] ∧ AdvWins dlogAttestScheme tee res.1 res.2 := by
  refine ⟨rfl, ?_, by simp [runEufCmaGame, runAttestQueries]⟩
  exact dlogAttestScheme_correct tee.hwSecretKey forgeSigNonce tee.measuredKernelId fakeBin nonce

/-- Verified per-signature nonce-commitment Schnorr attestation scheme backed by
    standard NIST FIPS 180-4 SHA-256 over proved-injective canonical byte
    framing (62-bit safe-prime algebraic verification model; production
    deployment requires >= 256-bit prime-order groups for computational DLOG
    hardness): NIST SHA-256 KATs, universal signing correctness, canonical
    encoding injectivity & domain separation over ALL `Nat`, `+4` tamper,
    `2^64` limb-XOR, `>= 2^128` truncation, N1 1-round rate-inversion
    (`badBin`/`forgedNonce` and `bA`/`bB`), tampered `commitR`, invalid-subgroup,
    and rogue-commitment rejections, fixed-challenge algebraic response
    equivocation (ROM SHVZK structure), restricted-class 1-query extractor
    impossibility proofs, nonce-reuse contrast law, deterministic relay-only game
    soundness (`eufCmaGame_relay_class_secure`), and hardcoded-key non-tautology
    witness (`key_leaking_adversary_wins_eufCmaGame`). -/
theorem sechw_dlog_nonce_commit_and_key_recovery_verified :
    (sha256Nat [] =
       0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 ∧
     sha256Nat [0x61, 0x62, 0x63] =
       0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad ∧
     sha256Nat
       [ 0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65
       , 0x63, 0x64, 0x65, 0x66, 0x64, 0x65, 0x66, 0x67
       , 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69
       , 0x67, 0x68, 0x69, 0x6a, 0x68, 0x69, 0x6a, 0x6b
       , 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d
       , 0x6b, 0x6c, 0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f
       , 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71 ] =
       0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1 ∧
     sha256Nat ((List.range 64).map UInt8.ofNat) =
       0xfdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108) ∧
    dlogAttestScheme.correct ∧
    (∀ x y, natToBytesBE x = natToBytesBE y → x = y) ∧
    (∀ k1 b1 n1 k2 b2 n2, attestEncode k1 b1 n1 = attestEncode k2 b2 n2 →
      k1 = k2 ∧ b1 = b2 ∧ n1 = n2) ∧
    (∀ R1 k1 b1 n1 R2 k2 b2 n2, dlogEncode R1 k1 b1 n1 = dlogEncode R2 k2 b2 n2 →
      R1 = R2 ∧ k1 = k2 ∧ b1 = b2 ∧ n1 = n2) ∧
    (∀ k1 b1 n1 R2 k2 b2 n2, attestEncode k1 b1 n1 ≠ dlogEncode R2 k2 b2 n2) ∧
    (let tee : TeeState := { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }
     let q0 := attest dlogAttestScheme tee 0x1337beef 42
     let qPlus4 := { q0 with binHash := q0.binHash + 4 }
     dlogAttestHashWithCommit q0.signature.commitR 7 100 42 ≠
       dlogAttestHashWithCommit q0.signature.commitR 7 104 42 ∧
     dlogAttestScheme.verify (dlogAttestScheme.keyPub tee.hwSecretKey)
       qPlus4.kernelId qPlus4.binHash qPlus4.nonce qPlus4.signature = false ∧
     verifyAttestation dlogAttestScheme (dlogAttestScheme.keyPub tee.hwSecretKey)
       tee.measuredKernelId qPlus4.binHash 42 [] qPlus4 = false) ∧
    (let pk := dlogAttestScheme.keyPub 5
     let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
     attestDigest256 7 100 42 ≠ attestDigest256 7 (100 + 2 ^ 64) (42 + 2 ^ 64) ∧
     dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
       dlogAttestHashWithCommit sig0.commitR 7 (100 + 2 ^ 64) (42 + 2 ^ 64) ∧
     dlogAttestScheme.verify pk 7 (100 + 2 ^ 64) (42 + 2 ^ 64) sig0 = false) ∧
    (let pk := dlogAttestScheme.keyPub 5
     let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
     attestDigest256 7 100 42 ≠ attestDigest256 7 (100 + 2 ^ 128) 42 ∧
     dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
       dlogAttestHashWithCommit sig0.commitR 7 (100 + 2 ^ 128) 42 ∧
     dlogAttestScheme.verify pk 7 (100 + 2 ^ 128) 42 sig0 = false) ∧
    (let pk := dlogAttestScheme.keyPub 5
     let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
     attestDigest256 7 100 42 ≠ attestDigest256 (7 + 2 ^ 128) 100 42 ∧
     dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
       dlogAttestHashWithCommit sig0.commitR (7 + 2 ^ 128) 100 42 ∧
     dlogAttestScheme.verify pk (7 + 2 ^ 128) 100 42 sig0 = false) ∧
    (let pk := dlogAttestScheme.keyPub 5
     let bHonest : Nat := 18446744073709551716
     let badBin : Nat := 144200817050176583998433244248314740840
     let forgedNonce : Nat := 6204873119360138110
     let sigN1 := dlogAttestScheme.sign 5 0x1337beef 7 bHonest 42
     let bA : Nat := 463168356949264781713115245240911673705267871666027132333082598323981868073060
     let bB : Nat := 1219949460225368438080321015214165803363614916031960833315949868760528037197188847811082288365672
     let sigA := dlogAttestScheme.sign 5 0x1337beef 7 bA 42
     attestDigest256 7 bHonest 42 ≠ attestDigest256 7 badBin forgedNonce ∧
     dlogAttestHashWithCommit sigN1.commitR 7 bHonest 42 ≠
       dlogAttestHashWithCommit sigN1.commitR 7 badBin forgedNonce ∧
     dlogAttestScheme.verify pk 7 badBin forgedNonce sigN1 = false ∧
     attestDigest256 7 bA 42 ≠ attestDigest256 7 bB 42 ∧
     dlogAttestHashWithCommit sigA.commitR 7 bA 42 ≠
       dlogAttestHashWithCommit sigA.commitR 7 bB 42 ∧
     dlogAttestScheme.verify pk 7 bB 42 sigA = false) ∧
    (let tee : TeeState := { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }
     let pk := dlogAttestScheme.keyPub tee.hwSecretKey
     let sig0 := dlogAttestScheme.sign tee.hwSecretKey 0x1337beef 7 100 42
     let altR := modPow ATTEST_GEN_G (0x1337beef + 1) ATTEST_PRIME_P
     let sigAltR : AttestSig := { commitR := altR, respS := sig0.respS }
     let sigNonCanon : AttestSig := { commitR := sig0.commitR + ATTEST_PRIME_P, respS := sig0.respS }
     dlogAttestChallenge sig0.commitR 7 100 42 ≠ dlogAttestChallenge altR 7 100 42 ∧
     dlogAttestScheme.verify pk 7 100 42 sigAltR = false ∧
     dlogAttestScheme.verify pk 7 100 42 sigNonCanon = false) ∧
    (∀ pk k b n R s,
      (R = 0 ∨ ATTEST_PRIME_P ≤ R ∨ modPow R ATTEST_ORDER_Q ATTEST_PRIME_P ≠ 1) →
      dlogAttestScheme.verify pk k b n { commitR := R, respS := s } = false) ∧
    (∀ pk k b n s,
      dlogAttestScheme.verify pk k b n { commitR := 0, respS := s } = false ∧
      dlogAttestScheme.verify pk k b n { commitR := ATTEST_PRIME_P, respS := s } = false ∧
      dlogAttestScheme.verify pk k b n { commitR := ATTEST_PRIME_P - 1, respS := s } = false ∧
      dlogAttestScheme.verify pk k b n { commitR := 2, respS := s } = false) ∧
    (let pk := dlogAttestScheme.keyPub 5
     let s := 100
     let e0 := 15
     let rogueR :=
       (modPow ATTEST_GEN_G s ATTEST_PRIME_P *
         modPow pk (ATTEST_ORDER_Q - e0) ATTEST_PRIME_P) % ATTEST_PRIME_P
     rogueR < ATTEST_PRIME_P ∧
     rogueR ≠ 0 ∧
     modPow rogueR ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
     modPow ATTEST_GEN_G s ATTEST_PRIME_P =
       (rogueR * modPow pk e0 ATTEST_PRIME_P) % ATTEST_PRIME_P ∧
     dlogAttestChallenge rogueR 7 100 42 ≠ e0 ∧
     dlogAttestScheme.verify pk 7 100 42 { commitR := rogueR, respS := s } = false) ∧
    (∀ sk r k b n eInv,
      (dlogAttestChallenge (dlogAttestScheme.sign sk r k b n).commitR k b n * eInv) %
        ATTEST_ORDER_Q = 1 →
      r % ATTEST_ORDER_Q ≠ 1 →
      legacyLinearKeyRecovery 1 (dlogAttestScheme.sign sk r k b n).respS eInv ≠
        sk % ATTEST_ORDER_Q) ∧
    (∀ sk1 r1 sk2 k b n,
      let sig := dlogAttestScheme.sign sk1 r1 k b n
      let e   := dlogAttestChallenge sig.commitR k b n
      let pk2 := dlogAttestScheme.keyPub sk2
      ∃ r2 < ATTEST_ORDER_Q,
        (r2 + (sk2 % ATTEST_ORDER_Q) * e) % ATTEST_ORDER_Q = sig.respS ∧
        (∀ r2' < ATTEST_ORDER_Q,
          (r2' + (sk2 % ATTEST_ORDER_Q) * e) % ATTEST_ORDER_Q = sig.respS → r2' = r2) ∧
        (let R2 := modPow ATTEST_GEN_G r2 ATTEST_PRIME_P
         R2 < ATTEST_PRIME_P ∧ R2 ≠ 0 ∧ modPow R2 ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
         modPow ATTEST_GEN_G sig.respS ATTEST_PRIME_P =
           (R2 * modPow pk2 e ATTEST_PRIME_P) % ATTEST_PRIME_P) ∧
        (∀ eInv, (e * eInv) % ATTEST_ORDER_Q = 1 →
          sk1 % ATTEST_ORDER_Q ≠ sk2 % ATTEST_ORDER_Q → r2 ≠ r1 % ATTEST_ORDER_Q)) ∧
    (¬ ∃ (extract : Nat → Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        extract k b n (dlogAttestScheme.sign sk r k b n).respS = sk % ATTEST_ORDER_Q) ∧
    (¬ ∃ (a : Nat → Nat → Nat → Nat → Nat) (rGuess : Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        let sig := dlogAttestScheme.sign sk r k b n
        (a k b n sig.commitR *
          (sig.respS + ATTEST_ORDER_Q - rGuess k b n % ATTEST_ORDER_Q)) % ATTEST_ORDER_Q =
          sk % ATTEST_ORDER_Q) ∧
    (¬ ∃ (a : Nat → Nat → Nat → Nat → Nat) (c : Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        let sig := dlogAttestScheme.sign sk r k b n
        (a k b n sig.commitR * sig.respS + c k b n) % ATTEST_ORDER_Q = sk % ATTEST_ORDER_Q) ∧
    (∀ sk1 sk2 k1 b1 n1 k2 b2 n2 R1 R2 s1 s2,
      s1 < ATTEST_ORDER_Q → s2 < ATTEST_ORDER_Q →
      let e1 := dlogAttestChallenge R1 k1 b1 n1
      let e2 := dlogAttestChallenge R2 k2 b2 n2
      let pk2 := dlogAttestScheme.keyPub sk2
      (∃ r1 < ATTEST_ORDER_Q, ∃ r2 < ATTEST_ORDER_Q,
        (r1 + (sk2 % ATTEST_ORDER_Q) * e1) % ATTEST_ORDER_Q = s1 ∧
        (r2 + (sk2 % ATTEST_ORDER_Q) * e2) % ATTEST_ORDER_Q = s2 ∧
        let R1' := modPow ATTEST_GEN_G r1 ATTEST_PRIME_P
        let R2' := modPow ATTEST_GEN_G r2 ATTEST_PRIME_P
        R1' < ATTEST_PRIME_P ∧ R1' ≠ 0 ∧ modPow R1' ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
        R2' < ATTEST_PRIME_P ∧ R2' ≠ 0 ∧ modPow R2' ATTEST_ORDER_Q ATTEST_PRIME_P = 1 ∧
        modPow ATTEST_GEN_G s1 ATTEST_PRIME_P =
          (R1' * modPow pk2 e1 ATTEST_PRIME_P) % ATTEST_PRIME_P ∧
        modPow ATTEST_GEN_G s2 ATTEST_PRIME_P =
          (R2' * modPow pk2 e2 ATTEST_PRIME_P) % ATTEST_PRIME_P ∧
        (∀ r1' < ATTEST_ORDER_Q, (r1' + (sk2 % ATTEST_ORDER_Q) * e1) % ATTEST_ORDER_Q = s1 → r1' = r1) ∧
        (∀ r2' < ATTEST_ORDER_Q, (r2' + (sk2 % ATTEST_ORDER_Q) * e2) % ATTEST_ORDER_Q = s2 → r2' = r2)) ∧
      (∀ r1Orig r2Orig : Nat,
        let sig1 := dlogAttestScheme.sign sk1 r1Orig k1 b1 n1
        let sig2 := dlogAttestScheme.sign sk1 r2Orig k2 b2 n2
        let e1Orig := dlogAttestChallenge sig1.commitR k1 b1 n1
        let e2Orig := dlogAttestChallenge sig2.commitR k2 b2 n2
        ∃ r1' < ATTEST_ORDER_Q, ∃ r2' < ATTEST_ORDER_Q,
          (r1' + (sk2 % ATTEST_ORDER_Q) * e1Orig) % ATTEST_ORDER_Q = sig1.respS ∧
          (r2' + (sk2 % ATTEST_ORDER_Q) * e2Orig) % ATTEST_ORDER_Q = sig2.respS)) ∧
    (∀ sk r1 r2 k1 b1 n1 k2 b2 n2 deInv,
      r1 % ATTEST_ORDER_Q = r2 % ATTEST_ORDER_Q →
      (let e1 := dlogAttestChallenge (dlogAttestScheme.sign sk r1 k1 b1 n1).commitR k1 b1 n1
       let e2 := dlogAttestChallenge (dlogAttestScheme.sign sk r2 k2 b2 n2).commitR k2 b2 n2
       (((e1 + ATTEST_ORDER_Q - e2) % ATTEST_ORDER_Q) * deInv) % ATTEST_ORDER_Q = 1) →
      let sig1 := dlogAttestScheme.sign sk r1 k1 b1 n1
      let sig2 := dlogAttestScheme.sign sk r2 k2 b2 n2
      (((sig1.respS + ATTEST_ORDER_Q - sig2.respS) % ATTEST_ORDER_Q) * deInv) % ATTEST_ORDER_Q =
        sk % ATTEST_ORDER_Q) ∧
    (∀ sk k b n,
      hmacSha256AttestScheme.verify sk k b n
        (hmacSha256AttestScheme.mac sk (hmacSha256AttestScheme.digest k b n)) = true) ∧
    (∀ Q, EufCmaGameSecure dlogAttestScheme Q RelayOnlyAdvClass) ∧
    (∀ tee sigNonces forgeSigNonce fakeBin nonce,
      let keyLeakingAdv : BoundedAttestAdversary :=
        { queryCount := 0
          queries    := fun _ => []
          forge      := fun _ _ =>
            { kernelId  := tee.measuredKernelId
              binHash   := fakeBin
              nonce     := nonce
              signature := dlogAttestScheme.sign tee.hwSecretKey forgeSigNonce
                             tee.measuredKernelId fakeBin nonce } }
      let res := runEufCmaGame dlogAttestScheme tee sigNonces keyLeakingAdv
      res.1 = [] ∧ AdvWins dlogAttestScheme tee res.1 res.2) :=
  ⟨ sha256_nist_kats_verified
  , dlogAttestScheme_correct
  , natToBytesBE_injective
  , attestEncode_injective
  , dlogEncode_injective
  , attestEncode_ne_dlogEncode
  , dlog_plus4_tamper_rejected
  , dlog_limb_xor_forgery_rejected
  , dlog_binhash_hi128_forgery_rejected
  , dlog_kernelid_hi128_forgery_rejected
  , dlog_rate_inversion_forgery_rejected
  , dlog_tampered_commitR_rejected
  , fun pk k b n R s hbad => dlog_invalid_subgroup_R_rejected pk k b n R s hbad
  , dlog_invalid_subgroup_witnesses_rejected
  , dlog_rogue_commitment_blocked
  , fun sk r k b n eInv hinv hne1 => dlog_fixed_r1_attack_fails sk r k b n eInv hinv hne1
  , dlog_response_equivocation_1query
  , dlog_no_1query_response_extractor
  , dlog_no_1query_linear_extractor
  , dlog_no_1query_affine_extractor
  , fun sk1 sk2 k1 b1 n1 k2 b2 n2 R1 R2 s1 s2 hs1 hs2 =>
      dlog_two_message_fresh_nonces_underdetermined sk1 sk2 k1 b1 n1 k2 b2 n2 R1 R2 s1 s2 hs1 hs2
  , fun sk r1 r2 k1 b1 n1 k2 b2 n2 deInv hreuse hinv =>
      dlog_nonce_reuse_leaks_key sk r1 r2 k1 b1 n1 k2 b2 n2 deInv hreuse hinv
  , hmacSha256AttestScheme_correct
  , eufCmaGame_relay_class_secure
  , key_leaking_adversary_wins_eufCmaGame
  ⟩
