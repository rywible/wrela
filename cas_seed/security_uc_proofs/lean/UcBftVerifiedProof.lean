/-
  UcBftVerifiedProof.lean:
  Standalone 6-kernel-verified proof suite for Wrela v4 Distributed Universal
  Composability, Byzantine Fault Tolerance & Game-Theoretic Incentives
  (`WrelaTargets.Domains.UC`):
    1. `uc_bft_quorum_safety_and_blame_verified`:
       BFT quorum intersection or cryptographic blame (`bft_quorum_intersection_or_blame`) +
       linearizable BFT safety under `atMostFaulty f (3f + 1)`
       (`bft_linearizable_safety_under_threshold`) + forensic blame on forks
       (`bft_fork_implies_forensic_blame`) + concrete non-vacuous BFT model witness
       (`bft_model_nonvacuous`).
    2. `uc_two_layer_composition_verified`:
       Universal Composability composition theorem (`uc_compose_sound`) +
       multi-session UC soundness (`uc_multisession_sound`) + concrete 2-layer
       composed RPC realization (`composedRpc_uc_realizes_idealRpc`) + active
       tampering witness (`composedRpc_active_tamper_witness`).
    3. `uc_vickrey_incentive_compatible_verified`:
       Vickrey second-price auction DSIC (`vickrey_incentive_compatible`) +
       truthful Nash equilibrium (`vickrey_truthful_nash`) + allocative
       efficiency (`vickrey_efficient`).

  ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`,
  ZERO `Float`, ZERO `unsafe`/`partial`.
-/
import WrelaTargets.Domains.UC

open WrelaCore.Semantics
open WrelaTargets.Domains.UC

/-- Verified BFT quorum intersection/blame, linearizable safety under the
    `3f + 1` threshold, forensic blame on forks, and non-vacuous BFT model witness. -/
theorem uc_bft_quorum_safety_and_blame_verified :
    (∀ (scheme : SigScheme) (f : Nat) (isByz : PrincipalId → Bool)
       (qc1 qc2 : QuorumCert),
       qc1.valid scheme (3 * f + 1) (2 * f + 1) →
       qc2.valid scheme (3 * f + 1) (2 * f + 1) →
       qc1.round = qc2.round →
       qc1.view = qc2.view →
       qc1.value = qc2.value ∨
       (∃ h : PrincipalId, h < 3 * f + 1 ∧ isByz h = false ∧
         h ∈ qc1.votes.map (·.sender) ∧ h ∈ qc2.votes.map (·.sender)) ∨
       (∃ proofs : List EquivocationProof,
         f < proofs.length ∧
         NoDup (proofs.map (·.accused)) ∧
         ∀ ep, ep ∈ proofs →
           ep.valid scheme ∧
           ep.accused < 3 * f + 1 ∧
           ep.round = qc1.round ∧
           ep.view = qc1.view ∧
           isByz ep.accused = true)) ∧
    (∀ (scheme : SigScheme) (f : Nat) (isByz : PrincipalId → Bool)
       (M : List SignedMsg),
       atMostFaulty f (3 * f + 1) isByz →
       TraceHonestSingleVote M isByz →
       ∀ (qc1 qc2 : QuorumCert),
         qc1.valid scheme (3 * f + 1) (2 * f + 1) →
         qc2.valid scheme (3 * f + 1) (2 * f + 1) →
         HonestVotesInTrace scheme M isByz (qc1.votes ++ qc2.votes) →
         qc1.round = qc2.round →
         qc1.view = qc2.view →
         qc1.value = qc2.value) ∧
    (∀ (scheme : SigScheme) (f : Nat) (qc1 qc2 : QuorumCert),
       qc1.valid scheme (3 * f + 1) (2 * f + 1) →
       qc2.valid scheme (3 * f + 1) (2 * f + 1) →
       qc1.round = qc2.round →
       qc1.view = qc2.view →
       qc1.value ≠ qc2.value →
       ∃ proofs : List EquivocationProof,
         f < proofs.length ∧
         NoDup (proofs.map (·.accused)) ∧
         ∀ ep, ep ∈ proofs →
           ep.valid scheme ∧
           ep.accused < 3 * f + 1 ∧
           ep.round = qc1.round ∧
           ep.view = qc1.view) ∧
    (∃ (scheme : SigScheme) (isByz : PrincipalId → Bool) (M : List SignedMsg)
       (qc1 qc2 : QuorumCert),
       (∀ p r v val, ∃ sig, scheme.verify p r v val sig = true) ∧
       atMostFaulty 1 4 isByz ∧
       TraceHonestSingleVote M isByz ∧
       qc1.valid scheme 4 3 ∧
       qc2.valid scheme 4 3 ∧
       HonestVotesInTrace scheme M isByz (qc1.votes ++ qc2.votes) ∧
       qc1.round = qc2.round ∧
       qc1.view = qc2.view ∧
       qc1.value = qc2.value) :=
  ⟨fun scheme f isByz qc1 qc2 hv1 hv2 hround hview =>
     bft_quorum_intersection_or_blame scheme f isByz qc1 qc2 hv1 hv2 hround hview,
   fun scheme f isByz M hbound hhonest qc1 qc2 hv1 hv2 hlog hround hview =>
     bft_linearizable_safety_under_threshold scheme f isByz M hbound hhonest
       qc1 qc2 hv1 hv2 hlog hround hview,
   fun scheme f qc1 qc2 hv1 hv2 hround hview hfork =>
     bft_fork_implies_forensic_blame scheme f qc1 qc2 hv1 hv2 hround hview hfork,
   bft_model_nonvacuous⟩

/-- Verified Universal Composability composition theorem, multi-session UC
    soundness, concrete 2-layer composed RPC protocol realization, and active
    tampering witness. -/
theorem uc_two_layer_composition_verified :
    (∀ {OuterIo SubIo OuterAdv OuterSched SubReal SubIdeal SubRealSched SubIdealSched GAdv GSched : PortSig}
       (Pi : UcSystem SubIo SubReal SubRealSched)
       (F : UcSystem SubIo SubIdeal SubIdealSched)
       (G : UcSystem OuterIo GAdv GSched)
       (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
       (SimPi : UcAdversary SubReal SubIdeal SubRealSched SubIdealSched)
       (SimP : UcAdversary (PortSig.sum OuterAdv SubIdeal) GAdv (PortSig.sum OuterSched SubIdealSched) GSched),
       UcRealizes Pi F SimPi →
       UcRealizes (P.plug F) G SimP →
       UcRealizes (P.plug Pi) G (SimPi.liftRight.comp SimP)) ∧
    (∀ (SessionId : Type) [DecidableEq SessionId]
       {Io RealAdv IdealAdv RealSched IdealSched : PortSig}
       (Pi : UcSystem Io RealAdv RealSched)
       (F : UcSystem Io IdealAdv IdealSched)
       (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched),
       UcRealizes Pi F Sim →
       UcRealizes (Pi.multiSession SessionId)
                  (F.multiSession SessionId)
                  (Sim.multiSession SessionId)) ∧
    UcRealizes (rpcHybrid.plug realAuthProto) idealRpcFunc
      (simAuth.liftRight.comp
        (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                           (PortSig.sum rpcOuterSchedPort authIdealSchedPort))) ∧
    (let Z : UcEnv rpcIoPort (PortSig.sum rpcOuterAdvPort authRealAdvPort) PortSig.empty
        (Option U64 × Nat × Nat) :=
      { State   := Unit
        init    := ()
        onSched := fun _ e => Empty.elim e
        prog    :=
          .callIo 0x1234#64 (fun _ res =>
            .callAdv (.inl ()) (fun _ rpcCnt =>
              .callAdv (.inr .getFrameCount) (fun _ frameCnt =>
                .done (fun _ => (res, rpcCnt, frameCnt))))) }
     let advDeliver : UcAdversary
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        PortSig.empty
        (PortSig.sum rpcOuterSchedPort authRealSchedPort) :=
      { State   := Unit
        init    := ()
        stepAdv := fun _ q => .call q (fun r => .ret ((), r))
        onSched := fun _ sq =>
          match sq with
          | .inl _ => .ret () true
          | .inr _ => .ret () .deliver }
     let advTamper : UcAdversary
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        PortSig.empty
        (PortSig.sum rpcOuterSchedPort authRealSchedPort) :=
      { State   := Unit
        init    := ()
        stepAdv := fun _ q => .call q (fun r => .ret ((), r))
        onSched := fun _ sq =>
          match sq with
          | .inl _ => .ret () true
          | .inr _ => .ret () (.tamper 0xdeadbeef#64) }
     let compSim := simAuth.liftRight.comp
      (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                         (PortSig.sum rpcOuterSchedPort authIdealSchedPort))
     execReal Z (rpcHybrid.plug realAuthProto) advDeliver = (some (0x1234#64 ^^^ 0x55#64), 1, 1) ∧
     execIdeal Z idealRpcFunc compSim advDeliver = (some (0x1234#64 ^^^ 0x55#64), 1, 1) ∧
     execReal Z (rpcHybrid.plug realAuthProto) advTamper = (none, 0, 1) ∧
     execIdeal Z idealRpcFunc compSim advTamper = (none, 0, 1)) :=
  ⟨fun Pi F G P SimPi SimP hSub hOuter =>
     uc_compose_sound Pi F G P SimPi SimP hSub hOuter,
   fun SessionId _ {_ _ _ _ _} Pi F Sim hReal =>
     uc_multisession_sound SessionId Pi F Sim hReal,
   composedRpc_uc_realizes_idealRpc,
   composedRpc_active_tamper_witness⟩

/-- Verified Vickrey second-price auction dominant-strategy incentive
    compatibility, truthful Nash equilibrium, and allocative efficiency. -/
theorem uc_vickrey_incentive_compatible_verified :
    (∀ n : Nat, IncentiveCompatible (vickreyMechanism n)) ∧
    (∀ (n : Nat) (vals : StrategyProfile n Nat),
       NashEquilibrium
         { payoff := fun i bids => (vickreyMechanism n).utility i (vals i) bids } vals) ∧
    (∀ {n : Nat} {i : Fin n} (bids : StrategyProfile n Nat),
       vickreyWins i bids = true →
       ∀ j : Fin n, bids j ≤ bids i) :=
  ⟨vickrey_incentive_compatible,
   vickrey_truthful_nash,
   fun bids hi => vickrey_efficient bids hi⟩
