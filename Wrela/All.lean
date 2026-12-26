/-
  Wrela.All: Unified umbrella module importing the ENTIRE landed Wrela Lean 4
  formalization across v2, v3, v4, and v5+ (Core semantics, Constitutional bridges,
  Vocab.Physics, RISC-V extensions, non-von-Neumann accelerators, bare-metal OS
  devices, reversible thermodynamics, and CRN population protocols).

  Verifies the entire Lean module graph in one `lake build Wrela.All` invocation
  and exports `wrela_all_sanity_check` referencing proved theorems from every layer
  so `#print axioms Wrela.All.wrela_all_sanity_check` audits all transitive axioms
  across the entire ecosystem simultaneously.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/
import Wrela
import Wrela.Core.DataAndStreams
import Wrela.Core.RelationsAndOwnership
import Wrela.Core.HyperProbReflect
import Wrela.Constitution.Lift
import Wrela.Constitution.SpecBridge
import Wrela.Constitution.V3Semantics
import Wrela.Constitution.UC
import Wrela.Constitution.SecHw
import Wrela.Vocab.Physics
import Wrela.Isa.Rv64Zbb
import Wrela.Isa.Rv64V
import Wrela.Isa.Rv64A
import Wrela.Isa.Simt
import Wrela.Isa.Dataflow
import Wrela.Isa.IsingPbit
import Wrela.Isa.Rv64Priv
import Wrela.Isa.CheriRv64
import Wrela.Isa.HybridOde
import Wrela.Isa.Spiking
import Wrela.Isa.Quantum
import Wrela.Devices.Uart16550
import Wrela.Devices.VirtioBlk
import Wrela.Devices.Nvme
import Wrela.Devices.ITree
import Wrela.Semantics.Reversible
import Wrela.Semantics.PopulationCrn

namespace Wrela.All

/-- Unified cross-ecosystem sanity theorem referencing flagship proved theorems from EVERY
    landed layer across v2, v3, v4, and v5+:
    1.  v2 Core (`Wrela`: `Rv64`, `Semantics`, `Defaults`, `Bridge`)
    2.  v3+v4 Core #1 (`DataAndStreams`: DBSP incremental equivalence + shortest paths)
    3.  v3+v4 Core #2–#4 (`RelationsAndOwnership`: RLE round-trip, RMQ+PG no double-write, self-stabilization)
    4.  v3+v4 Core #6–#8 (`HyperProbReflect`: constant-time NI, Pearl `do(x)` causality, ZK witness hiding)
    5.  v3 Constitutional Lift (`Lift`: conservative v2→v3 lift + Garden-of-Eden rejection)
    6.  v3+v4 Constitutional SpecBridge (`SpecBridge`: v2 constants preserved, CT witness, v2→v3 bridge)
    7.  v4 Vocab.Physics (`OpticsPBR`, `Acoustics`, `CelStyle`)
    8.  v3 RISC-V Extensions (`Rv64Zbb`, `Rv64V`, `Rv64A`)
    9.  v4 Non-von-Neumann Targets (`Simt`, `Dataflow`, `IsingPbit`)
    10. v5+ Bare-Metal / Hardware Security (`Rv64Priv`, `CheriRv64`)
    11. v5+ Exotic Physical Substrates (`HybridOde`, `Spiking`, `Quantum`)
    12. v5+ Verified Bare-Metal Devices & ITrees (`Uart16550`, `VirtioBlk`, `Nvme`, `ITree`)
    13. v5+ Reversible Thermodynamics & CRN Swarms (`Reversible`, `PopulationCrn`)
    14. v4 Constitutional Distributed UC & Hardware Security (`UC`, `SecHw`, `Nvme`)
    15. v3+v4+v5+ Unified Lossless `V3Semantics` (`specImpossibleV3_blocks_totalCorrectV3Spec`,
        `v3_secret_branch_leak_unprovable`, `v3_garden_of_eden_fails_nonVacuous`,
        `v3_non_productive_stream_fails_totalCorrect`, `v3_tautology_pure_fails_nonVacuous`).

    Running `#print axioms Wrela.All.wrela_all_sanity_check` transitively audits the axiom
    closure of the entire Wrela Lean ecosystem in a single kernel query. -/
theorem wrela_all_sanity_check :
    -- 1. v2 Core (Rv64, Semantics, Defaults, Bridge)
    (∀ i : Wrela.Isa.Rv64.Instr, i.validEncoding →
      Wrela.Isa.Rv64.decode (Wrela.Isa.Rv64.encode i) = some i) ∧
    (∀ (env : Wrela.Semantics.EvalEnv) (p : Wrela.Semantics.WPred),
      Wrela.Semantics.evalPredBool env p = true ↔ Wrela.Semantics.evalPred env p) ∧
    Wrela.Constitution.coreDefaultsEnforced Wrela.Constitution.wrelaV2Defaults ∧
    (∀ (s s' : Wrela.Isa.Rv64.MachineState) (steps n : Nat) (bound : Wrela.Constitution.CostBound),
      s.cost = Wrela.Isa.Rv64.CostVec.zero →
      Wrela.Isa.Rv64.stepN steps s = some s' →
      s'.cost.le (bound.eval n) →
      steps ≤ bound.totalSteps n) ∧
    -- 2. Core #1: Data & Streams
    (∀ deltas : List Wrela.Core.DataAndStreams.Delta,
      Wrela.Core.DataAndStreams.dbspRunIncremental 0 deltas =
        Wrela.Core.DataAndStreams.batchRecomputeSum deltas ∧
      Wrela.Core.DataAndStreams.DBSPCostBound
        (fun d => (Wrela.Core.DataAndStreams.dbspSumStep 0 d).2) 1 1) ∧
    -- 3. Core #2–#4: Relations, Ownership, Extern Ports, Self-Stabilization
    Wrela.Core.RelationsAndOwnership.RoundTripSound Wrela.Core.RelationsAndOwnership.rleBiRel ∧
    (∀ trace : List Wrela.Core.RelationsAndOwnership.DeliveryEvent,
      let finalSt := Wrela.Core.RelationsAndOwnership.rmqPgRunTrace
        Wrela.Core.RelationsAndOwnership.RmqPgState.init trace
      Wrela.Core.RelationsAndOwnership.NoDoubleWrite finalSt ∧
      Wrela.Core.RelationsAndOwnership.CommitBeforeAck finalSt.emittedLog) ∧
    Wrela.Core.RelationsAndOwnership.SelfStabilizing 1
      Wrela.Core.RelationsAndOwnership.auctionRecoverInv
      Wrela.Core.RelationsAndOwnership.auctionRecoverStep ∧
    -- 4. Core #6–#8: Hyperproperties, Pearl Causality, ZK Witness Hiding
    Wrela.Core.HyperProbReflect.ConstantTimeNI
      (fun (a b : Wrela.Semantics.U64 × Wrela.Semantics.U64) => a.1 = b.1)
      (Wrela.Core.HyperProbReflect.Rv64RunOutcome
        (Wrela.Core.HyperProbReflect.initPubSecState Wrela.Core.HyperProbReflect.ctConstTimeProg)
        Wrela.Isa.Rv64.HALT_ADDR
        (fun s => s.getReg .x10)) ∧
    Wrela.Core.HyperProbReflect.ZkWitnessHiding
      Wrela.Core.HyperProbReflect.xorSplitRel
      Wrela.Core.HyperProbReflect.uniform4Tapes
      Wrela.Core.HyperProbReflect.xorCommitView ∧
    -- 5. Constitutional Lift
    (¬ Wrela.Constitution.Lift.machineSpecNonVacuousInit
        Wrela.Constitution.Lift.gardenOfEdenMachine) ∧
    -- 6. Constitutional SpecBridge
    (Wrela.Constitution.MAX_CODE_WORDS = 1020 ∧
     Wrela.Semantics.MAX_ARRAY_LEN = 1024 ∧
     Wrela.Constitution.MAX_CODE_WORDS ≤ Wrela.Constitution.SpecBridge.MAX_V3_CODE_WORDS ∧
     Wrela.Semantics.MAX_ARRAY_LEN ≤ Wrela.Constitution.SpecBridge.MAX_V3_ARRAY_LEN) ∧
    (∀ (spec : Wrela.Semantics.WrelaSpec) (words : List Wrela.Isa.Rv64.InstWord)
       (bound : Wrela.Constitution.CostBound),
      Wrela.Constitution.TotalCorrect spec words bound →
      Wrela.Constitution.Lift.TotalCorrectV3
        (Wrela.Constitution.Lift.liftSpecV2ToV3 spec) words bound ∧
      Wrela.Constitution.TotalCorrectAtFrame
        Wrela.Constitution.SpecBridge.standardV3Frame.base spec words bound ∧
      words.length ≤ Wrela.Constitution.SpecBridge.MAX_V3_CODE_WORDS) ∧
    -- 7. Vocab.Physics (OpticsPBR, Acoustics, CelStyle)
    (∀ (mat : Wrela.Vocab.OpticsPBR.PBRMaterial)
       (ci ch L_in : Wrela.Core.DataAndStreams.WRat),
      Wrela.Core.DataAndStreams.WRat.le Wrela.Core.DataAndStreams.WRat.zero ci →
      Wrela.Core.DataAndStreams.WRat.le ci Wrela.Core.DataAndStreams.WRat.one →
      Wrela.Core.DataAndStreams.WRat.le Wrela.Core.DataAndStreams.WRat.zero ch →
      Wrela.Core.DataAndStreams.WRat.le ch Wrela.Core.DataAndStreams.WRat.one →
      Wrela.Core.DataAndStreams.WRat.le Wrela.Core.DataAndStreams.WRat.zero L_in →
      Wrela.Core.DataAndStreams.WRat.le Wrela.Core.DataAndStreams.WRat.zero
        (Wrela.Vocab.OpticsPBR.outgoingRadiance mat ci ch L_in) ∧
      Wrela.Core.DataAndStreams.WRat.le
        (Wrela.Vocab.OpticsPBR.outgoingRadiance mat ci ch L_in) L_in) ∧
    -- 8. RISC-V Extensions (Rv64Zbb, Rv64V, Rv64A)
    (∀ i : Wrela.Isa.Rv64Zbb.ZbbInstr,
      Wrela.Isa.Rv64Zbb.decodeZbb (Wrela.Isa.Rv64Zbb.encodeZbb i) = some i) ∧
    (Wrela.Isa.Rv64V.vecDotPairCost.le Wrela.Isa.Rv64V.scalarDotPairCost ∧
     Wrela.Isa.Rv64V.vecDotPairCost.total < Wrela.Isa.Rv64V.scalarDotPairCost.total) ∧
    (∀ i : Wrela.Isa.Rv64A.AInstr,
      Wrela.Isa.Rv64A.decodeA (Wrela.Isa.Rv64A.encodeA i) = some i) ∧
    -- 9. Non-von-Neumann Targets (Simt, Dataflow, IsingPbit)
    (∀ (base : Wrela.Isa.Rv64.Word) (vals : Wrela.Isa.Simt.LaneId → Wrela.Isa.Rv64.Word),
      ∃ sFinal : Wrela.Isa.Simt.WarpState,
        Wrela.Isa.Simt.stepWarpN 11 (Wrela.Isa.Simt.initWarpReduceState base vals) = some sFinal ∧
        (∀ l : Wrela.Isa.Simt.LaneId,
          (sFinal.lanes l).get .x10 = Wrela.Isa.Simt.warpLaneSum vals) ∧
        sFinal.barrierEpoch = 1 ∧
        sFinal.cost = { alu := 10, sram := 0, sync := 1, divergence := 0 }) ∧
    (∀ (xs ys : List Wrela.Isa.Rv64.Word) (cap : Nat),
      xs.length = ys.length → 1 ≤ cap →
      let m0 := Wrela.Isa.Dataflow.systolicDotMesh xs ys cap
      let mFinal := Wrela.Isa.Dataflow.stepMeshN xs.length m0
      (mFinal.channels xs.length).queue = [Wrela.Isa.Dataflow.dotProductList xs ys]) ∧
    (∀ {n : Nat} (G : Wrela.Isa.IsingPbit.WeightedGraph n) (s : Wrela.Isa.IsingPbit.SpinConfig n),
      Wrela.Isa.IsingPbit.isGroundState (Wrela.Isa.IsingPbit.maxCutHamiltonian G) s ↔
        ∀ s' : Wrela.Isa.IsingPbit.SpinConfig n,
          Wrela.Isa.IsingPbit.cutValue G s' ≤ Wrela.Isa.IsingPbit.cutValue G s) ∧
    -- 10. Bare-Metal / Hardware Security (Rv64Priv, CheriRv64)
    (∀ (mem : Wrela.Isa.Rv64.Word → BitVec 8) (rootPpn : BitVec 44) (va : Wrela.Isa.Rv64.Word)
       (acc : Wrela.Isa.Rv64Priv.AccessType) (sum mxr : Bool),
      (∀ pte effPpn, Wrela.Isa.Rv64Priv.Sv39Leaf mem rootPpn va pte effPpn →
        Wrela.Isa.Rv64Priv.pteU pte = false) →
      Wrela.Isa.Rv64Priv.sv39Walk mem rootPpn va .U acc sum mxr = none) ∧
    (∀ i : Wrela.Isa.CheriRv64.CheriInstr,
      Wrela.Isa.CheriRv64.decodeCheri (Wrela.Isa.CheriRv64.encodeCheri i) = some i) ∧
    -- 11. Exotic Physical Substrates (HybridOde, Spiking, Quantum)
    (∀ (n : Nat) (s0 sn : Wrela.Isa.HybridOde.HybridState Wrela.Isa.HybridOde.ThermostatMode 1),
      Wrela.Isa.HybridOde.thermostatSafe s0.mode s0.x →
      Wrela.Isa.HybridOde.HybridTrace Wrela.Isa.HybridOde.safeThermostatAutomaton
        Wrela.Isa.HybridOde.thermoDt Wrela.Isa.HybridOde.thermoDt_nonneg n s0 sn →
      Wrela.Isa.HybridOde.QRat.zero ≤ Wrela.Isa.HybridOde.thermostatBarrier sn.mode sn.x ∧
      Wrela.Isa.HybridOde.thermostatSafe sn.mode sn.x) ∧
    (∀ (net : Wrela.Isa.Spiking.SpikingNet) (evIn : Wrela.Isa.Spiking.SpikeEvent)
       (res : Wrela.Isa.Spiking.StepResult) (delay : Nat),
      Wrela.Isa.Spiking.processSpike net evIn = some res →
      0 < delay →
      (∀ i j, delay ≤ net.delays i j) →
      ∀ evOut ∈ res.emitted,
        evIn.time + delay ≤ evOut.time ∧ evIn.time < evOut.time) ∧
    (Wrela.Isa.Quantum.QState.eqv
        (Wrela.Isa.Quantum.applyCircuit Wrela.Isa.Quantum.bellCircuit Wrela.Isa.Quantum.ket00)
        Wrela.Isa.Quantum.bellState ∧
     (Wrela.Isa.Quantum.stateNormSq
        (Wrela.Isa.Quantum.applyCircuit Wrela.Isa.Quantum.bellCircuit Wrela.Isa.Quantum.ket00)).eqv
        Wrela.Isa.Quantum.qone) ∧
    -- 12. Bare-Metal Devices & Capability ITrees (Uart16550, VirtioBlk, ITree)
    (∀ (ram : Wrela.Isa.Rv64.Word → BitVec 8) (msg : String),
      let s0 : Wrela.Devices.Uart16550.UartBusState :=
        Wrela.Devices.Uart16550.uartInit { ram := ram, uart := {} }
      ∃ s1, Wrela.Devices.Uart16550.uartPutBytes s0 (Wrela.Devices.Uart16550.asciiBytes msg) = some s1 ∧
        s1.uart.uartTxTrace = Wrela.Devices.Uart16550.asciiBytes msg ∧
        s1.uart.ier = 0x00#8 ∧
        s1.ram = ram) ∧
    (∀ (s s' : Wrela.Devices.VirtioBlk.VirtioBlkSystem)
       (ops : List Wrela.Devices.VirtioBlk.DriverOp),
      Wrela.Devices.VirtioBlk.DisjointDmaRegions s →
      Wrela.Devices.VirtioBlk.PendingReqValid s →
      Wrela.Devices.VirtioBlk.NoDmaRace s →
      Wrela.Devices.VirtioBlk.execDriverTrace s ops = some s' →
      Wrela.Devices.VirtioBlk.DisjointDmaRegions s' ∧
      Wrela.Devices.VirtioBlk.PendingReqValid s' ∧
      Wrela.Devices.VirtioBlk.NoDmaRace s') ∧
    (∀ {World α : Type} {allowed : List Wrela.Devices.ITree.EcallCap}
       {t : Wrela.Devices.ITree.EcallITree α},
      Wrela.Devices.ITree.AllowlistSafe allowed t →
      ∀ (fuel : Nat) (env : Wrela.Devices.ITree.StatefulEcallEnv World) (w0 : World),
        (Wrela.Devices.ITree.runITree fuel allowed env w0 t).noViolation ∧
        ∀ ev ∈ (Wrela.Devices.ITree.runITree fuel allowed env w0 t).trace,
          Wrela.Devices.ITree.CapAllowed allowed ev) ∧
    -- 13. Reversible Thermodynamics & Population CRN Swarms
    (∀ prog : List Wrela.Semantics.Reversible.RevInstr,
      (Wrela.Semantics.Reversible.progRevCost prog).erasedBits = 0 →
      (∀ st st' cost,
        Wrela.Semantics.Reversible.execRev prog st = some (st', cost) →
        Wrela.Semantics.Reversible.execRev
          (Wrela.Semantics.Reversible.invProg prog) st' =
          some (st, Wrela.Semantics.Reversible.progRevCost prog)) ∧
      (∀ st st' cost,
        Wrela.Semantics.Reversible.execRev
          (Wrela.Semantics.Reversible.invProg prog) st' = some (st, cost) →
        Wrela.Semantics.Reversible.execRev prog st =
          some (st', Wrela.Semantics.Reversible.progRevCost prog)) ∧
      (Wrela.Semantics.Reversible.progRevCost
        (Wrela.Semantics.Reversible.invProg prog)).erasedBits = 0) ∧
    (∀ {cfg0 cfg : Wrela.Semantics.PopulationCrn.Bag Wrela.Semantics.PopulationCrn.MajState},
      Wrela.Semantics.PopulationCrn.CrnReach Wrela.Semantics.PopulationCrn.majorityRules cfg0 cfg →
      cfg0.count .B < cfg0.count .A →
      Wrela.Semantics.PopulationCrn.isTerminal Wrela.Semantics.PopulationCrn.majorityRules cfg →
      cfg.count .B = 0 ∧ cfg.count .b = 0) ∧
    -- 14. Constitutional Distributed UC, Hardware Security (SLH/WAL/TEE), and Linear NVMe DMA
    Wrela.Constitution.UC.UcRealizes
      (Wrela.Constitution.UC.rpcHybrid.plug Wrela.Constitution.UC.realAuthProto)
      Wrela.Constitution.UC.idealRpcFunc
      (Wrela.Constitution.UC.simAuth.liftRight.comp
        (Wrela.Constitution.UC.UcAdversary.dummy
          (Wrela.Constitution.UC.PortSig.sum Wrela.Constitution.UC.rpcOuterAdvPort Wrela.Constitution.UC.authIdealAdvPort)
          (Wrela.Constitution.UC.PortSig.sum Wrela.Constitution.UC.rpcOuterSchedPort Wrela.Constitution.UC.authIdealSchedPort))) ∧
    (∃ (scheme : Wrela.Constitution.SecHw.AttestScheme)
       (tee : Wrela.Constitution.SecHw.TeeState)
       (st stAfter : Wrela.Constitution.SecHw.AttestSystemState)
       (advRelay advTamper : Wrela.Constitution.SecHw.AttestAdversary),
      scheme.correct ∧
      Wrela.Constitution.SecHw.AttestSteps scheme (Wrela.Constitution.SecHw.AttestSystemState.init tee) st ∧
      Wrela.Constitution.SecHw.EufCmaUnforgeable scheme tee st.signedQuotes advRelay ∧
      Wrela.Constitution.SecHw.EufCmaUnforgeable scheme tee st.signedQuotes advTamper ∧
      (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes).nonce ∉ st.seenNonces ∧
      Wrela.Constitution.SecHw.verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
        tee.measuredKernelId tee.measuredBinHash 42 st.seenNonces
        (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = true ∧
      Wrela.Constitution.SecHw.AttestStep scheme st stAfter ∧
      Wrela.Constitution.SecHw.verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
        tee.measuredKernelId tee.measuredBinHash 42 stAfter.seenNonces
        (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false ∧
      Wrela.Constitution.SecHw.verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
        tee.measuredKernelId tee.measuredBinHash 42 st.seenNonces
        (advTamper (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false) ∧
    (let initNand : Wrela.Devices.Nvme.Lba → List (BitVec 8) :=
       fun _ => List.replicate Wrela.Devices.Nvme.SECTOR_BYTES 0#8
     let pay0 : List (BitVec 8) := List.replicate Wrela.Devices.Nvme.SECTOR_BYTES 0x11#8
     let pay1 : List (BitVec 8) := List.replicate Wrela.Devices.Nvme.SECTOR_BYTES 0x22#8
     let s0 := Wrela.Devices.Nvme.NvmeSystemState.init (fun _ => 0#8)
       Wrela.Devices.Nvme.standardDmaRegions initNand 1 8
     ∃ sFinal : Wrela.Devices.Nvme.NvmeSystemState,
       Wrela.Devices.Nvme.ValidDmaRegions s0.dmaRegions ∧
       Wrela.Devices.Nvme.LinearDmaSafe s0 ∧
       Wrela.Devices.Nvme.LinearNvmeSteps s0 sFinal ∧
       Wrela.Devices.Nvme.RawNvmeSteps s0 sFinal ∧
       Wrela.Devices.Nvme.LinearDmaSafe sFinal ∧
       sFinal.dmaRaceOccurred = false ∧
       (Wrela.Devices.Nvme.nvmePowerLoss sFinal).nandMedia 0 = pay0 ∧
       (Wrela.Devices.Nvme.nvmePowerLoss sFinal).nandMedia 1 = pay1) ∧
    -- 15. v3+v4+v5+ Unified Lossless V3Semantics Soundness & Anti-Vacuity Meta-Theorems
    (∀ (spec : Wrela.Constitution.V3Semantics.V3Spec),
      Wrela.Constitution.V3Semantics.SpecImpossibleV3 spec →
      ∀ (words : List Wrela.Isa.Rv64.InstWord) (cb : Wrela.Constitution.CostBound),
        ¬ (Wrela.Constitution.V3Semantics.TotalCorrectV3Spec spec words cb ∧
           Wrela.Constitution.V3Semantics.NonVacuousV3 spec)) ∧
    (∀ cb : Wrela.Constitution.CostBound,
      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec
          (.machine Wrela.Constitution.V3Semantics.v3SecretBranchMachine)
          Wrela.Constitution.V3Semantics.v3LeakyMachineProg cb) ∧
    (¬ Wrela.Constitution.V3Semantics.NonVacuousV3
        (.machine Wrela.Constitution.V3Semantics.v3GardenOfEdenMachine) ∧
     Wrela.Constitution.V3Semantics.SpecImpossibleV3
        (.machine Wrela.Constitution.V3Semantics.v3GardenOfEdenMachine)) ∧
    (∀ (words : List Wrela.Isa.Rv64.InstWord) (cb : Wrela.Constitution.CostBound),
      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec
          (.stream Wrela.Constitution.V3Semantics.v3NonProductiveStream) words cb ∧
      ¬ Wrela.Constitution.V3Semantics.NonVacuousV3
          (.stream Wrela.Constitution.V3Semantics.v3NonProductiveStream)) ∧
    (¬ Wrela.Constitution.V3Semantics.NonVacuousV3
        (.pure Wrela.Constitution.V3Semantics.v3EmptyEnsuresPure) ∧
     ¬ Wrela.Constitution.V3Semantics.NonVacuousV3
        (.pure Wrela.Constitution.V3Semantics.v3TautologyPure)) :=
  ⟨ Wrela.Isa.Rv64.decode_encode
  , Wrela.Semantics.evalPredBool_eq_true_iff
  , Wrela.Constitution.wrelaV2Defaults_core_enforced
  , fun _ _ _ _ _ hc hr hle => Wrela.Constitution.totalCorrect_implies_steps_le hc hr hle
  , Wrela.Core.DataAndStreams.dbsp_incremental_sum_equiv
  , Wrela.Core.RelationsAndOwnership.rleBiRel_roundTripSound
  , Wrela.Core.RelationsAndOwnership.rmq_pg_worker_no_double_write
  , Wrela.Core.RelationsAndOwnership.auction_recover_within_1_step
  , Wrela.Core.HyperProbReflect.ctConstTimeProg_constantTimeNI
  , Wrela.Core.HyperProbReflect.xorCommit_zkWitnessHiding
  , Wrela.Constitution.Lift.gardenOfEden_fails_init_nonVacuous
  , Wrela.Constitution.SpecBridge.v2_constants_preserved
  , Wrela.Constitution.SpecBridge.v2_embed_into_v3_bridge
  , Wrela.Vocab.OpticsPBR.brdf_energy_conserving
  , Wrela.Isa.Rv64Zbb.decodeZbb_encodeZbb
  , Wrela.Isa.Rv64V.vecDotPairCost_dominates_scalar
  , Wrela.Isa.Rv64A.decodeA_encodeA
  , Wrela.Isa.Simt.simt_warp_reduction_equiv
  , fun xs ys cap hlen hcap =>
      (Wrela.Isa.Dataflow.systolic_dot_product_equiv xs ys hlen cap hcap).1
  , fun G s => Wrela.Isa.IsingPbit.maxCut_ising_ground_state_equiv G s
  , fun _ _ _ acc sum mxr hSup =>
      Wrela.Isa.Rv64Priv.sv39_user_cannot_access_supervisor_page hSup acc sum mxr
  , Wrela.Isa.CheriRv64.decodeCheri_encodeCheri
  , Wrela.Isa.HybridOde.thermostatSafe_proved
  , Wrela.Isa.Spiking.spiking_causality
  , Wrela.Isa.Quantum.bell_state_exact
  , Wrela.Devices.Uart16550.uartPutBytes_ascii_exact
  , fun _ _ _ hd hp hr ht => Wrela.Devices.VirtioBlk.execDriverTrace_no_dma_race hd hp hr ht
  , fun hsafe fuel env w0 => Wrela.Devices.ITree.itree_respects_caps hsafe fuel env w0
  , Wrela.Semantics.Reversible.zero_erased_bits_program_invertible
  , fun hr hm ht => Wrela.Semantics.PopulationCrn.majority_consensus_sound hr hm ht
  , Wrela.Constitution.UC.composedRpc_uc_realizes_idealRpc
  , Wrela.Constitution.SecHw.attest_model_nonvacuous
  , Wrela.Devices.Nvme.nvme_model_nonvacuous
  , Wrela.Constitution.V3Semantics.specImpossibleV3_blocks_totalCorrectV3Spec
  , Wrela.Constitution.V3Semantics.v3_secret_branch_leak_unprovable
  , Wrela.Constitution.V3Semantics.v3_garden_of_eden_fails_nonVacuous
  , Wrela.Constitution.V3Semantics.v3_non_productive_stream_fails_totalCorrect
  , Wrela.Constitution.V3Semantics.v3_tautology_pure_fails_nonVacuous
  ⟩

end Wrela.All
