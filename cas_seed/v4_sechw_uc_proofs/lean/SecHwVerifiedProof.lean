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
       Per-signature nonce-commitment `dlogAttestScheme` (62-bit safe-prime
       Schnorr algebraic model; production requires >= 256-bit prime-order
       groups for computational DLOG hardness): universal signing correctness,
       canonical arbitrary-width limb encoding & 4-lane sponge permutation
       injectivity, `+4` / high-limb XOR (`2^64`) / `>= 2^128` truncation /
       subgroup / rogue-commitment rejections, fixed-challenge algebraic
       response equivocation (ROM SHVZK structure), restricted-class 1-query
       extractor impossibility proofs (response-only, and linear/affine with
       `R`-independent nonce guess / offset), nonce-reuse contrast law,
       deterministic relay-only game soundness (`eufCmaGame_relay_class_secure`),
       and hardcoded-key non-tautology witness (`key_leaking_adversary_wins_eufCmaGame`).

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

/-- Verified per-signature nonce-commitment Schnorr attestation scheme
    (62-bit safe-prime algebraic verification model; production deployment
    requires >= 256-bit prime-order groups for computational DLOG hardness):
    universal signing correctness over all `(sk, sigNonce, k, b, n)`, canonical
    limb & sponge permutation injectivity, `+4` tamper, `2^64` limb-XOR and
    `>= 2^128` truncation forgery rejections, invalid-subgroup and
    rogue-commitment rejections, fixed-challenge algebraic response equivocation
    (ROM SHVZK structure, not standard-model concrete-hash forgery),
    restricted-class 1-query extractor impossibility proofs (response-only, and
    linear/affine with `R`-independent nonce guess / offset), nonce-reuse
    contrast law, deterministic soundness against bounded relay-only adversaries
    (`eufCmaGame_relay_class_secure`), and hardcoded-key non-tautology witness
    (`key_leaking_adversary_wins_eufCmaGame`). -/
theorem sechw_dlog_nonce_commit_and_key_recovery_verified :
    dlogAttestScheme.correct ∧
    (∀ st1 st2, spongeStep st1 = spongeStep st2 → st1 = st2) ∧
    (∀ x y, natLimbs64 x = natLimbs64 y → x = y) ∧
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
  ⟨ dlogAttestScheme_correct
  , spongeStep_injective
  , natLimbs64_injective
  , dlog_plus4_tamper_rejected
  , dlog_limb_xor_forgery_rejected
  , dlog_binhash_hi128_forgery_rejected
  , dlog_kernelid_hi128_forgery_rejected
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
  , eufCmaGame_relay_class_secure
  , key_leaking_adversary_wins_eufCmaGame
  ⟩
