/-
  WrelaCI.All: Unified umbrella module importing the complete Wrela Lean 4
  formalization across `WrelaCore` and `WrelaTargets` (Core canonical semantics,
  elaboration witness checker, RISC-V extensions, non-von-Neumann accelerators,
  bare-metal OS devices, reversible thermodynamics, and CRN population protocols).

  Verifies the entire Lean module graph in one `lake build WrelaCI.All` invocation
  and exports `wrela_all_sanity_check` referencing proved theorems from every layer
  so `#print axioms WrelaCI.All.wrela_all_sanity_check` audits all transitive axioms
  across the entire ecosystem simultaneously.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/
import WrelaCore
import WrelaCI.RelationalTests
import WrelaCI.BoundedValuesTests
import WrelaCI.TargetMachineTests
import WrelaCI.WasmTargetTests
import WrelaCI.ResidentDeltaTests
import WrelaCI.ClockMonitorTests
import WrelaCI.ParallelPlanTests
import WrelaCI.SharedRegionsTests
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationsAndOwnership
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Core.Canonical
import WrelaCore.Core.ElaborationWitness
import WrelaTargets.Domains.UC
import WrelaTargets.Domains.SecHw
import WrelaTargets.Domains.Physics
import WrelaTargets.Domains.PhysicsBridge
import WrelaTargets.Isa.Rv64WeakMem
import WrelaTargets.Isa.Simt
import WrelaTargets.Isa.Dataflow
import WrelaTargets.Isa.IsingPbit
import WrelaTargets.Isa.Rv64Priv
import WrelaTargets.Isa.CheriRv64
import WrelaTargets.Isa.HybridOde
import WrelaTargets.Isa.Spiking
import WrelaTargets.Isa.Quantum
import WrelaTargets.Isa.Wasm
import WrelaTargets.Isa.WasmSeqTarget
import WrelaTargets.Isa.WasmSimd
import WrelaTargets.Isa.WasmSimdTarget
import WrelaTargets.Isa.WasmSharedRegions
import WrelaTargets.Isa.WasmSharedRegionsTarget
import WrelaTargets.Devices.Uart16550
import WrelaTargets.Devices.VirtioBlk
import WrelaTargets.Devices.Nvme
import WrelaTargets.Devices.ITree
import WrelaTargets.Domains.Reversible
import WrelaTargets.Domains.PopulationCrn
import WrelaTargets.Domains.ClockMonitor
import WrelaTargets.Domains.ParallelPlan

namespace WrelaCI.All

open WrelaCore.Core.RelationsAndOwnership

/-- Unified cross-ecosystem sanity theorem referencing flagship proved theorems from EVERY
    active layer across `WrelaCore` and `WrelaTargets`.

    Running `#print axioms WrelaCI.All.wrela_all_sanity_check` transitively audits the axiom
    closure of the entire Wrela Lean ecosystem in a single kernel query. -/
theorem wrela_all_sanity_check :
    -- 1. Core (Rv64, Semantics, Defaults, Bridge)
    (∀ i : WrelaCore.Isa.Rv64.Instr, i.validEncoding →
      WrelaCore.Isa.Rv64.decode (WrelaCore.Isa.Rv64.encode i) = some i) ∧
    (∀ (env : WrelaCore.Semantics.EvalEnv) (p : WrelaCore.Semantics.WPred),
      WrelaCore.Semantics.evalPredBool env p = true ↔ WrelaCore.Semantics.evalPred env p) ∧
    WrelaCore.Constitution.coreDefaultsEnforced WrelaCore.Constitution.wrelaDefaults ∧
    (∀ (s s' : WrelaCore.Isa.Rv64.MachineState) (steps n : Nat) (bound : WrelaCore.Constitution.CostBound),
      s.cost = WrelaCore.Isa.Rv64.CostVec.zero →
      WrelaCore.Isa.Rv64.stepN steps s = some s' →
      s'.cost.le (bound.eval n) →
      steps ≤ bound.totalSteps n) ∧
    -- 2. Data & Streams (DBSP incremental equivalence)
    (∀ deltas : List WrelaCore.Core.DataAndStreams.Delta,
      WrelaCore.Core.DataAndStreams.dbspRunIncremental 0 deltas =
        WrelaCore.Core.DataAndStreams.batchRecomputeSum deltas ∧
      WrelaCore.Core.DataAndStreams.DBSPCostBound
        (fun d => (WrelaCore.Core.DataAndStreams.dbspSumStep 0 d).2) 1 1) ∧
    -- 3. Relations, Ownership, Extern Ports, Self-Stabilization
    WrelaCore.Core.RelationsAndOwnership.RoundTripSound WrelaCore.Core.RelationsAndOwnership.rleBiRel ∧
    (∀ trace : List WrelaCore.Core.RelationsAndOwnership.DeliveryEvent,
      let finalSt := WrelaCore.Core.RelationsAndOwnership.rmqPgRunTrace
        WrelaCore.Core.RelationsAndOwnership.RmqPgState.init trace
      WrelaCore.Core.RelationsAndOwnership.NoDoubleWrite finalSt ∧
      WrelaCore.Core.RelationsAndOwnership.CommitBeforeAck finalSt.emittedLog) ∧
    WrelaCore.Core.RelationsAndOwnership.SelfStabilizing 1
      WrelaCore.Core.RelationsAndOwnership.auctionRecoverInv
      WrelaCore.Core.RelationsAndOwnership.auctionRecoverStep ∧
    (∀ ctx uses level id ty, LinearUsageOk ctx uses level → (id, ty) ∈ ctx → ty.qty = .one →
      uses.count id = 1) ∧
    -- 4. Hyperproperties & ZK Witness Hiding
    WrelaCore.Core.HyperProbReflect.ConstantTimeNI
      (fun (a b : WrelaCore.Semantics.U64 × WrelaCore.Semantics.U64) => a.1 = b.1)
      (WrelaCore.Core.HyperProbReflect.Rv64RunOutcome
        (WrelaCore.Core.HyperProbReflect.initPubSecState WrelaCore.Core.HyperProbReflect.ctConstTimeProg)
        WrelaCore.Isa.Rv64.HALT_ADDR
        (fun s => s.getReg .x10)) ∧
    WrelaCore.Core.HyperProbReflect.ZkWitnessHiding
      WrelaCore.Core.HyperProbReflect.xorSplitRel
      WrelaCore.Core.HyperProbReflect.uniform4Tapes
      WrelaCore.Core.HyperProbReflect.xorCommitView ∧
    -- 5. Domains.Physics (OpticsPBR energy conservation)
    (∀ (mat : WrelaTargets.Domains.Physics.OpticsPBR.PBRMaterial)
       (ci ch L_in : WrelaCore.Core.DataAndStreams.WRat),
      WrelaCore.Core.DataAndStreams.WRat.le WrelaCore.Core.DataAndStreams.WRat.zero ci →
      WrelaCore.Core.DataAndStreams.WRat.le ci WrelaCore.Core.DataAndStreams.WRat.one →
      WrelaCore.Core.DataAndStreams.WRat.le WrelaCore.Core.DataAndStreams.WRat.zero ch →
      WrelaCore.Core.DataAndStreams.WRat.le ch WrelaCore.Core.DataAndStreams.WRat.one →
      WrelaCore.Core.DataAndStreams.WRat.le WrelaCore.Core.DataAndStreams.WRat.zero L_in →
      WrelaCore.Core.DataAndStreams.WRat.le WrelaCore.Core.DataAndStreams.WRat.zero
        (WrelaTargets.Domains.Physics.OpticsPBR.outgoingRadiance mat ci ch L_in) ∧
      WrelaCore.Core.DataAndStreams.WRat.le
        (WrelaTargets.Domains.Physics.OpticsPBR.outgoingRadiance mat ci ch L_in) L_in) ∧
    -- 6. Unified RV64 Extended ISA (Zbb/RVV/RV64A/Zkr) + Relational Weak-Memory Target
    (∀ i : WrelaCore.Isa.Rv64.ExtInstr,
      WrelaCore.Isa.Rv64.decodeExt (WrelaCore.Isa.Rv64.encodeExt i) = some i) ∧
    (WrelaCore.Isa.Rv64.vecDotPairCost.le WrelaCore.Isa.Rv64.scalarDotPairCost ∧
     WrelaCore.Isa.Rv64.vecDotPairCost.total < WrelaCore.Isa.Rv64.scalarDotPairCost.total) ∧
    (∀ (s s' : WrelaCore.Isa.Rv64.MachineState),
      WrelaCore.Isa.Rv64.step s = some s' →
      ∃ ev, WrelaTargets.Isa.Rv64WeakMem.stepWithARel s s' ev) ∧
    (∀ (s : WrelaCore.Isa.Rv64.MachineState) (rd rs1 rs2 : WrelaCore.Isa.Rv64.Reg)
       (aq rl : Bool) (failCode : WrelaCore.Isa.Rv64.Word),
      failCode ≠ 0#64 →
      s.code s.pc = some (WrelaCore.Isa.Rv64.encodeExt (.sc_d rd rs1 rs2 aq rl)) →
      WrelaCore.Isa.Rv64.isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 = true →
      WrelaTargets.Isa.Rv64WeakMem.stepWithARel s
        ((((s.setReg rd failCode).setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 })
        (some { kind := .sc_d_fail, addr := some (s.getReg rs1), aq := aq, rl := rl })) ∧
    -- 7. Non-von-Neumann Targets (Simt, Dataflow, IsingPbit)
    (∀ (base : WrelaCore.Isa.Rv64.Word) (vals : WrelaTargets.Isa.Simt.LaneId → WrelaCore.Isa.Rv64.Word),
      ∃ sFinal : WrelaTargets.Isa.Simt.WarpState,
        WrelaTargets.Isa.Simt.stepWarpN 11 (WrelaTargets.Isa.Simt.initWarpReduceState base vals) = some sFinal ∧
        (∀ l : WrelaTargets.Isa.Simt.LaneId,
          (sFinal.lanes l).get .x10 = WrelaTargets.Isa.Simt.warpLaneSum vals) ∧
        sFinal.barrierEpoch = 1 ∧
        sFinal.cost = { alu := 10, sram := 0, sync := 1, divergence := 0 }) ∧
    (∀ (xs ys : List WrelaCore.Isa.Rv64.Word) (cap : Nat),
      xs.length = ys.length → 1 ≤ cap →
      let m0 := WrelaTargets.Isa.Dataflow.systolicDotMesh xs ys cap
      let mFinal := WrelaTargets.Isa.Dataflow.stepMeshN xs.length m0
      (mFinal.channels xs.length).queue = [WrelaTargets.Isa.Dataflow.dotProductList xs ys]) ∧
    (∀ {n : Nat} (G : WrelaTargets.Isa.IsingPbit.WeightedGraph n) (s : WrelaTargets.Isa.IsingPbit.SpinConfig n),
      WrelaTargets.Isa.IsingPbit.isGroundState (WrelaTargets.Isa.IsingPbit.maxCutHamiltonian G) s ↔
        ∀ s' : WrelaTargets.Isa.IsingPbit.SpinConfig n,
          WrelaTargets.Isa.IsingPbit.cutValue G s' ≤ WrelaTargets.Isa.IsingPbit.cutValue G s) ∧
    -- 8. Bare-Metal / Hardware Security (Rv64Priv, CheriRv64)
    (∀ (mem : WrelaCore.Isa.Rv64.Word → BitVec 8) (rootPpn : BitVec 44) (va : WrelaCore.Isa.Rv64.Word)
       (acc : WrelaTargets.Isa.Rv64Priv.AccessType) (sum mxr : Bool),
      (∀ pte effPpn, WrelaTargets.Isa.Rv64Priv.Sv39Leaf mem rootPpn va pte effPpn →
        WrelaTargets.Isa.Rv64Priv.pteU pte = false) →
      WrelaTargets.Isa.Rv64Priv.sv39Walk mem rootPpn va .U acc sum mxr = none) ∧
    (∀ i : WrelaTargets.Isa.CheriRv64.CheriInstr,
      WrelaTargets.Isa.CheriRv64.decodeCheri (WrelaTargets.Isa.CheriRv64.encodeCheri i) = some i) ∧
    -- 9. Exotic Physical Substrates (HybridOde, Spiking, Quantum)
    (∀ (n : Nat) (s0 sn : WrelaTargets.Isa.HybridOde.HybridState WrelaTargets.Isa.HybridOde.ThermostatMode 1),
      WrelaTargets.Isa.HybridOde.thermostatSafe s0.mode s0.x →
      WrelaTargets.Isa.HybridOde.HybridTrace WrelaTargets.Isa.HybridOde.safeThermostatAutomaton
        WrelaTargets.Isa.HybridOde.thermoDt WrelaTargets.Isa.HybridOde.thermoDt_nonneg n s0 sn →
      WrelaTargets.Isa.HybridOde.QRat.zero ≤ WrelaTargets.Isa.HybridOde.thermostatBarrier sn.mode sn.x ∧
      WrelaTargets.Isa.HybridOde.thermostatSafe sn.mode sn.x) ∧
    (∀ (net : WrelaTargets.Isa.Spiking.SpikingNet) (evIn : WrelaTargets.Isa.Spiking.SpikeEvent)
       (res : WrelaTargets.Isa.Spiking.StepResult) (delay : Nat),
      WrelaTargets.Isa.Spiking.processSpike net evIn = some res →
      0 < delay →
      (∀ i j, delay ≤ net.delays i j) →
      ∀ evOut ∈ res.emitted,
        evIn.time + delay ≤ evOut.time ∧ evIn.time < evOut.time) ∧
    (WrelaTargets.Isa.Quantum.QState.eqv
        (WrelaTargets.Isa.Quantum.applyCircuit WrelaTargets.Isa.Quantum.bellCircuit WrelaTargets.Isa.Quantum.ket00)
        WrelaTargets.Isa.Quantum.bellState ∧
     (WrelaTargets.Isa.Quantum.stateNormSq
        (WrelaTargets.Isa.Quantum.applyCircuit WrelaTargets.Isa.Quantum.bellCircuit WrelaTargets.Isa.Quantum.ket00)).eqv
        WrelaTargets.Isa.Quantum.qone) ∧
    -- 10. Bare-Metal Devices & Capability ITrees (Uart16550, VirtioBlk, ITree)
    (∀ (ram : WrelaCore.Isa.Rv64.Word → BitVec 8) (msg : String),
      let s0 : WrelaTargets.Devices.Uart16550.UartBusState :=
        WrelaTargets.Devices.Uart16550.uartInit { ram := ram, uart := {} }
      ∃ s1, WrelaTargets.Devices.Uart16550.uartPutBytes s0 (WrelaTargets.Devices.Uart16550.asciiBytes msg) = some s1 ∧
        s1.uart.uartTxTrace = WrelaTargets.Devices.Uart16550.asciiBytes msg ∧
        s1.uart.ier = 0x00#8 ∧
        s1.ram = ram) ∧
    (∀ (s s' : WrelaTargets.Devices.VirtioBlk.VirtioBlkSystem)
       (ops : List WrelaTargets.Devices.VirtioBlk.DriverOp),
      WrelaTargets.Devices.VirtioBlk.DisjointDmaRegions s →
      WrelaTargets.Devices.VirtioBlk.PendingReqValid s →
      WrelaTargets.Devices.VirtioBlk.NoDmaRace s →
      WrelaTargets.Devices.VirtioBlk.execDriverTrace s ops = some s' →
      WrelaTargets.Devices.VirtioBlk.DisjointDmaRegions s' ∧
      WrelaTargets.Devices.VirtioBlk.PendingReqValid s' ∧
      WrelaTargets.Devices.VirtioBlk.NoDmaRace s') ∧
    (∀ {World α : Type} {allowed : List WrelaTargets.Devices.ITree.EcallCap}
       {t : WrelaTargets.Devices.ITree.EcallITree α},
      WrelaTargets.Devices.ITree.AllowlistSafe allowed t →
      ∀ (fuel : Nat) (env : WrelaTargets.Devices.ITree.StatefulEcallEnv World) (w0 : World),
        (WrelaTargets.Devices.ITree.runITree fuel allowed env w0 t).noViolation ∧
        ∀ ev ∈ (WrelaTargets.Devices.ITree.runITree fuel allowed env w0 t).trace,
          WrelaTargets.Devices.ITree.CapAllowed allowed ev) ∧
    -- 11. Reversible Thermodynamics & Population CRN Swarms
    (∀ prog : List WrelaTargets.Domains.Reversible.RevInstr,
      (WrelaTargets.Domains.Reversible.progRevCost prog).erasedBits = 0 →
      (∀ st st' cost,
        WrelaTargets.Domains.Reversible.execRev prog st = some (st', cost) →
        WrelaTargets.Domains.Reversible.execRev
          (WrelaTargets.Domains.Reversible.invProg prog) st' =
          some (st, WrelaTargets.Domains.Reversible.progRevCost prog)) ∧
      (∀ st st' cost,
        WrelaTargets.Domains.Reversible.execRev
          (WrelaTargets.Domains.Reversible.invProg prog) st' = some (st, cost) →
        WrelaTargets.Domains.Reversible.execRev prog st =
          some (st', WrelaTargets.Domains.Reversible.progRevCost prog)) ∧
      (WrelaTargets.Domains.Reversible.progRevCost
        (WrelaTargets.Domains.Reversible.invProg prog)).erasedBits = 0) ∧
    (∀ {cfg0 cfg : WrelaTargets.Domains.PopulationCrn.Bag WrelaTargets.Domains.PopulationCrn.MajState},
      WrelaTargets.Domains.PopulationCrn.CrnReach WrelaTargets.Domains.PopulationCrn.majorityRules cfg0 cfg →
      cfg0.count .B < cfg0.count .A →
      WrelaTargets.Domains.PopulationCrn.isTerminal WrelaTargets.Domains.PopulationCrn.majorityRules cfg →
      cfg.count .B = 0 ∧ cfg.count .b = 0) ∧
    -- 12. Constitutional Distributed UC, Hardware Security (SLH/WAL/TEE), and Linear NVMe DMA
    WrelaTargets.Domains.UC.UcRealizes
      (WrelaTargets.Domains.UC.rpcHybrid.plug WrelaTargets.Domains.UC.realAuthProto)
      WrelaTargets.Domains.UC.idealRpcFunc
      (WrelaTargets.Domains.UC.simAuth.liftRight.comp
        (WrelaTargets.Domains.UC.UcAdversary.dummy
          (WrelaTargets.Domains.UC.PortSig.sum WrelaTargets.Domains.UC.rpcOuterAdvPort WrelaTargets.Domains.UC.authIdealAdvPort)
          (WrelaTargets.Domains.UC.PortSig.sum WrelaTargets.Domains.UC.rpcOuterSchedPort WrelaTargets.Domains.UC.authIdealSchedPort))) ∧
    (∃ (scheme : WrelaTargets.Domains.SecHw.AttestScheme)
       (tee : WrelaTargets.Domains.SecHw.TeeState)
       (st stAfter : WrelaTargets.Domains.SecHw.AttestSystemState)
       (advRelay advTamper : WrelaTargets.Domains.SecHw.AttestAdversary),
      scheme.correct ∧
      WrelaTargets.Domains.SecHw.AttestSteps scheme (WrelaTargets.Domains.SecHw.AttestSystemState.init tee) st ∧
      WrelaTargets.Domains.SecHw.EufCmaUnforgeable scheme tee st.signedQuotes advRelay ∧
      WrelaTargets.Domains.SecHw.EufCmaUnforgeable scheme tee st.signedQuotes advTamper ∧
      (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes).nonce ∉ st.seenNonces ∧
      WrelaTargets.Domains.SecHw.verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
        tee.measuredKernelId tee.measuredBinHash 42 st.seenNonces
        (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = true ∧
      WrelaTargets.Domains.SecHw.AttestStep scheme st stAfter ∧
      WrelaTargets.Domains.SecHw.verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
        tee.measuredKernelId tee.measuredBinHash 42 stAfter.seenNonces
        (advRelay (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false ∧
      WrelaTargets.Domains.SecHw.verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
        tee.measuredKernelId tee.measuredBinHash 42 st.seenNonces
        (advTamper (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false) ∧
    (let initNand : WrelaTargets.Devices.Nvme.Lba → List (BitVec 8) :=
       fun _ => List.replicate WrelaTargets.Devices.Nvme.SECTOR_BYTES 0#8
     let pay0 : List (BitVec 8) := List.replicate WrelaTargets.Devices.Nvme.SECTOR_BYTES 0x11#8
     let pay1 : List (BitVec 8) := List.replicate WrelaTargets.Devices.Nvme.SECTOR_BYTES 0x22#8
     let s0 := WrelaTargets.Devices.Nvme.NvmeSystemState.init (fun _ => 0#8)
       WrelaTargets.Devices.Nvme.standardDmaRegions initNand 1 8
     ∃ sFinal : WrelaTargets.Devices.Nvme.NvmeSystemState,
       WrelaTargets.Devices.Nvme.ValidDmaRegions s0.dmaRegions ∧
       WrelaTargets.Devices.Nvme.LinearDmaSafe s0 ∧
       WrelaTargets.Devices.Nvme.LinearNvmeSteps s0 sFinal ∧
       WrelaTargets.Devices.Nvme.RawNvmeSteps s0 sFinal ∧
       WrelaTargets.Devices.Nvme.LinearDmaSafe sFinal ∧
       sFinal.dmaRaceOccurred = false ∧
       (WrelaTargets.Devices.Nvme.nvmePowerLoss sFinal).nandMedia 0 = pay0 ∧
       (WrelaTargets.Devices.Nvme.nvmePowerLoss sFinal).nandMedia 1 = pay1) ∧
    -- 13. Canonical Roundtrip & Certified Elaboration Soundness
    WrelaCore.Core.Canonical.WrelaRoundtripBundle
      WrelaCore.Core.Canonical.witnessPureWithDepSrc
      WrelaCore.Core.Canonical.witnessPureBehTlv
      WrelaCore.Core.Canonical.witnessPureDepTlv = true ∧
    -- 14. Relational Contract & Refinement Calculus Positive + Negative Suite
    WrelaCI.RelationalTests.RelationalSanityProp ∧
    -- 15. Bounded Values, LFP, Traces & Distributions Positive + Negative Suite
    WrelaCI.BoundedValuesTests.BoundedValuesSanityProp ∧
    -- 16. Law-Carrying TargetMachine Interfaces & Extensible RV64 Suite
    WrelaCI.TargetMachineTests.TargetMachineSanityProp ∧
    -- 17. `wasm_int` Formal Subset Model (Encoding, Traps, Fuel, Observations, Cost)
    ((∀ n, n < 2 ^ 32 → ∀ rest,
        WrelaTargets.Isa.Wasm.decodeU32Leb (WrelaTargets.Isa.Wasm.encodeU32Leb n ++ rest) = .ok (n, rest)) ∧
     (∀ v rest,
        WrelaTargets.Isa.Wasm.decodeI32Leb (WrelaTargets.Isa.Wasm.encodeI32Leb v ++ rest) = .ok (v, rest)) ∧
     (∀ v rest,
        WrelaTargets.Isa.Wasm.decodeI64Leb (WrelaTargets.Isa.Wasm.encodeI64Leb v ++ rest) = .ok (v, rest)) ∧
     (∀ m, m.Encodable →
        WrelaTargets.Isa.Wasm.decodeModule (WrelaTargets.Isa.Wasm.encodeModule m) = .ok m) ∧
     (∀ m name args mem fuel,
        WrelaTargets.Isa.Wasm.eraseObs (WrelaTargets.Isa.Wasm.execModuleObs m name args mem fuel) =
          WrelaTargets.Isa.Wasm.execModule m name args mem fuel) ∧
     (∀ m fuel (st : WrelaTargets.Isa.Wasm.ExecState) obs,
        st.cost.le (WrelaTargets.Isa.Wasm.runWasmObsAux m fuel st obs).finalCost)) ∧
    -- 18. `wasm_int` Private-ABI Target, Fixed Frame Adapter & TargetMachine Suite
    WrelaCI.WasmTargetTests.WasmTargetSanityProp ∧
    -- 19. Resident State, Validated Delta Log, Compaction & Secret Isolation Suite
    WrelaCI.ResidentDeltaTests.ResidentDeltaSanityProp ∧
    -- 20. Durable Clock/Epoch & Bounded Temporal Monitor Positive + Negative Suite
    WrelaCI.ClockMonitorTests.ClockMonitorSanityProp ∧
    -- 21. Multicore Execution Plan Composition Positive + Negative Suite
    WrelaCI.ParallelPlanTests.ParallelPlanSanityProp ∧
    -- 22. `wasm_simd128` Conservative Extension (Embed, Lanes, Round-Trip, Obs, Cost)
    ((∀ m : WrelaTargets.Isa.Wasm.WasmModule,
        WrelaTargets.Isa.WasmSimd.encodeSimdModule (WrelaTargets.Isa.WasmSimd.embedScalar m) =
          WrelaTargets.Isa.Wasm.encodeModule m) ∧
     (∀ m, m.Encodable →
        WrelaTargets.Isa.WasmSimd.decodeSimdModule (WrelaTargets.Isa.WasmSimd.encodeSimdModule m) = .ok m) ∧
     (∀ mem ea v, ea + 16 ≤ mem.byteLen →
        ∃ mem', WrelaTargets.Isa.WasmSimd.writeV128 mem ea v = .ok mem' ∧
                WrelaTargets.Isa.WasmSimd.readV128 mem' ea = .ok v) ∧
     (∀ m name args mem fuel,
        WrelaTargets.Isa.WasmSimd.eraseSimdObs
          (WrelaTargets.Isa.WasmSimd.execSimdModuleObs m name args mem fuel) =
          WrelaTargets.Isa.WasmSimd.execSimdModule m name args mem fuel) ∧
     (∀ m fuel (st : WrelaTargets.Isa.WasmSimd.ExecStateSimd) obs,
        st.cost.le (WrelaTargets.Isa.WasmSimd.runSimdObsAux m fuel st obs).finalCost) ∧
     (WrelaTargets.Isa.WasmSimdTarget.WasmSimdExecProfile.wasm_simd128_private.features.hasSimd128 = true ∧
      WrelaTargets.Isa.WasmSimdTarget.WasmSimdExecProfile.wasm_simd128_private.features.relaxedSimdAllowed = false ∧
      WrelaTargets.Isa.WasmSimdTarget.WasmSimdExecProfile.wasm_simd128_private.features.sharedMemoryAllowed = false ∧
      WrelaTargets.Isa.WasmSimdTarget.WasmSimdExecProfile.wasm_simd128_private.features.floatOpsAllowed = false ∧
      WrelaTargets.Isa.WasmSimdTarget.WasmSimdExecProfile.wasm_simd128_private.features.v128ExportAllowed = false) ∧
     (∀ c : WrelaTargets.Isa.WasmSimdTarget.WasmSimdAppContract,
        (hLay : c.layout = WrelaTargets.Isa.WasmTarget.standardPrivateLayout) →
        let tm := WrelaTargets.Isa.WasmSimdTarget.standardWasmSimdTargetMachine c hLay
        (∀ s, tm.sem.runFuel 1 s = tm.sem.step s) ∧
        (∀ f, tm.abi.validLogicalIn f → (tm.abi.encodeIn f).isSome = true) ∧
        (∀ r, tm.abi.validLogicalOut r → (tm.abi.encodeOut r).isSome = true) ∧
        (∀ s, tm.abi.validLogicalState s → (tm.abi.encodeCheckpoint s).isSome = true) ∧
        (∀ k prog inp, tm.obs.eraseObs (tm.obs.execFuelObs k prog inp) = tm.sem.execFuel k prog inp)) ∧
     (∀ sc m (_hm : m.Encodable) dig vm,
        WrelaTargets.Isa.WasmTarget.validatePrivateApp sc (WrelaTargets.Isa.Wasm.encodeModule m) dig = .ok vm →
        vm.mod = m ∧
        WrelaTargets.Isa.WasmSimdTarget.validatePrivateSimdApp
          (WrelaTargets.Isa.WasmSimdTarget.liftScalarContract sc) (WrelaTargets.Isa.Wasm.encodeModule m) dig =
          .ok { mod := WrelaTargets.Isa.WasmSimd.embedScalar m } ∧
        (∀ args mem fuel,
          WrelaTargets.Isa.WasmSimd.execSimdModuleObs (WrelaTargets.Isa.WasmSimd.embedScalar m) sc.entryName args mem fuel =
            WrelaTargets.Isa.WasmSimd.liftExecOutcomeObs (WrelaTargets.Isa.Wasm.execModuleObs m sc.entryName args mem fuel) ∧
          WrelaTargets.Isa.WasmSimd.execSimdModule (WrelaTargets.Isa.WasmSimd.embedScalar m) sc.entryName args mem fuel =
            WrelaTargets.Isa.WasmSimd.liftExecOutcome (WrelaTargets.Isa.Wasm.execModule m sc.entryName args mem fuel))) ∧
     (∀ v, v < 65536 → ∀ rest,
        WrelaTargets.Isa.WasmSeqTarget.decodeU16LE (WrelaTargets.Isa.WasmSeqTarget.encodeU16LE v ++ rest) =
          .ok (v, rest))) ∧
    -- 20. Level 3 `shared_regions` Loader, Region Safety, Noninterference & TargetMachine
    (WrelaCI.SharedRegionsTests.SharedRegionsSanityProp ∧
     (∀ c : WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsAppContract,
        let tm := WrelaTargets.Isa.WasmSharedRegionsTarget.standardWasmSharedRegionsTargetMachine c
        (∀ s, tm.sem.runFuel 1 s = tm.sem.step s) ∧
        (∀ f, tm.abi.validLogicalIn f → (tm.abi.encodeIn f).isSome = true) ∧
        (∀ r, tm.abi.validLogicalOut r → (tm.abi.encodeOut r).isSome = true) ∧
        (∀ s, tm.abi.validLogicalState s → (tm.abi.encodeCheckpoint s).isSome = true) ∧
        (∀ k prog inp, tm.obs.eraseObs (tm.obs.execFuelObs k prog inp) = tm.sem.execFuel k prog inp)) ∧
     (∀ (bs : List UInt8) (m : WrelaTargets.Isa.WasmSharedRegions.SharedRegionModule),
        WrelaTargets.Isa.WasmSharedRegions.decodeSharedRegionModule bs = .ok m →
        (WrelaTargets.Isa.Wasm.decodeModule bs).isOk = false ∧
        (WrelaTargets.Isa.WasmSimd.decodeSimdModule bs).isOk = false)) :=
  ⟨ WrelaCore.Isa.Rv64.decode_encode
  , WrelaCore.Semantics.evalPredBool_eq_true_iff
  , WrelaCore.Constitution.wrelaDefaults_core_enforced
  , fun _ _ _ _ _ hc hr hle => WrelaCore.Constitution.totalCorrect_implies_steps_le hc hr hle
  , WrelaCore.Core.DataAndStreams.dbsp_incremental_sum_equiv
  , WrelaCore.Core.RelationsAndOwnership.rleBiRel_roundTripSound
  , WrelaCore.Core.RelationsAndOwnership.rmq_pg_worker_no_double_write
  , WrelaCore.Core.RelationsAndOwnership.auction_recover_within_1_step
  , fun _ _ _ _ _ usage mem grade => usage.exactly_once mem grade
  , WrelaCore.Core.HyperProbReflect.ctConstTimeProg_constantTimeNI
  , WrelaCore.Core.HyperProbReflect.xorCommit_zkWitnessHiding
  , WrelaTargets.Domains.Physics.OpticsPBR.brdf_energy_conserving
  , WrelaCore.Isa.Rv64.decodeExt_encodeExt
  , WrelaCore.Isa.Rv64.vecDotPairCost_dominates_scalar
  , fun _ _ h => WrelaTargets.Isa.Rv64WeakMem.stepWithARel_of_step h
  , WrelaTargets.Isa.Rv64WeakMem.stepWithARel_sc_d_spurious_fail
  , WrelaTargets.Isa.Simt.simt_warp_reduction_equiv
  , fun xs ys cap hlen hcap =>
      (WrelaTargets.Isa.Dataflow.systolic_dot_product_equiv xs ys hlen cap hcap).1
  , fun G s => WrelaTargets.Isa.IsingPbit.maxCut_ising_ground_state_equiv G s
  , fun _ _ _ acc sum mxr hSup =>
      WrelaTargets.Isa.Rv64Priv.sv39_user_cannot_access_supervisor_page hSup acc sum mxr
  , WrelaTargets.Isa.CheriRv64.decodeCheri_encodeCheri
  , WrelaTargets.Isa.HybridOde.thermostatSafe_proved
  , WrelaTargets.Isa.Spiking.spiking_causality
  , WrelaTargets.Isa.Quantum.bell_state_exact
  , WrelaTargets.Devices.Uart16550.uartPutBytes_ascii_exact
  , fun _ _ _ hd hp hr ht => WrelaTargets.Devices.VirtioBlk.execDriverTrace_no_dma_race hd hp hr ht
  , fun hsafe fuel env w0 => WrelaTargets.Devices.ITree.itree_respects_caps hsafe fuel env w0
  , WrelaTargets.Domains.Reversible.zero_erased_bits_program_invertible
  , fun hr hm ht => WrelaTargets.Domains.PopulationCrn.majority_consensus_sound hr hm ht
  , WrelaTargets.Domains.UC.composedRpc_uc_realizes_idealRpc
  , WrelaTargets.Domains.SecHw.attest_model_nonvacuous
  , WrelaTargets.Devices.Nvme.nvme_model_nonvacuous
  , WrelaCore.Core.Canonical.roundtrip_accepts_pure_with_deploy_witness
  , WrelaCI.RelationalTests.relational_sanity_check
  , WrelaCI.BoundedValuesTests.bounded_values_sanity_check
  , WrelaCI.TargetMachineTests.target_machine_sanity_check
  , ⟨ WrelaTargets.Isa.Wasm.decodeU32Leb_encodeU32Leb
    , WrelaTargets.Isa.Wasm.decodeI32Leb_encodeI32Leb
    , WrelaTargets.Isa.Wasm.decodeI64Leb_encodeI64Leb
    , WrelaTargets.Isa.Wasm.decodeModule_encodeModule
    , WrelaTargets.Isa.Wasm.eraseObs_execModuleObs_eq_execModule
    , WrelaTargets.Isa.Wasm.cost_monotone ⟩
  , WrelaCI.WasmTargetTests.wasm_target_sanity_check
  , WrelaCI.ResidentDeltaTests.resident_delta_sanity_check
  , WrelaCI.ClockMonitorTests.clock_monitor_sanity_check
  , WrelaCI.ParallelPlanTests.parallel_plan_sanity_check
  , ⟨ WrelaTargets.Isa.WasmSimd.encodeSimdModule_embedScalar
    , WrelaTargets.Isa.WasmSimd.decodeSimdModule_encodeSimdModule
    , WrelaTargets.Isa.WasmSimd.readV128_writeV128
    , WrelaTargets.Isa.WasmSimd.eraseObs_execSimdModuleObs_eq_execSimdModule
    , WrelaTargets.Isa.WasmSimd.simd_cost_monotone
    , WrelaTargets.Isa.WasmSimdTarget.wasmSimd128_profile_feature_contract
    , WrelaTargets.Isa.WasmSimdTarget.standardWasmSimdTargetMachine_laws
    , WrelaTargets.Isa.WasmSimdTarget.wasmSimd_conservative_over_scalar
    , WrelaTargets.Isa.WasmSeqTarget.decodeU16LE_encodeU16LE ⟩
  , ⟨ WrelaCI.SharedRegionsTests.shared_regions_sanity_check
    , WrelaTargets.Isa.WasmSharedRegionsTarget.standardWasmSharedRegionsTargetMachine_laws
    , WrelaTargets.Isa.WasmSharedRegionsTarget.private_profiles_refuse_shared_regions_binary ⟩
  ⟩

/-- Dedicated `wasm_int` sanity theorem bundling Tier 0B Wasm laws for `#print axioms`. -/
theorem wasm_sanity_check :
    (∀ n, n < 2 ^ 32 → ∀ rest,
      WrelaTargets.Isa.Wasm.decodeU32Leb (WrelaTargets.Isa.Wasm.encodeU32Leb n ++ rest) = .ok (n, rest)) ∧
    (∀ v rest,
      WrelaTargets.Isa.Wasm.decodeI32Leb (WrelaTargets.Isa.Wasm.encodeI32Leb v ++ rest) = .ok (v, rest)) ∧
    (∀ v rest,
      WrelaTargets.Isa.Wasm.decodeI64Leb (WrelaTargets.Isa.Wasm.encodeI64Leb v ++ rest) = .ok (v, rest)) ∧
    (∀ m, m.Encodable →
      WrelaTargets.Isa.Wasm.decodeModule (WrelaTargets.Isa.Wasm.encodeModule m) = .ok m) ∧
    (∀ fuel acc b rest,
      (WrelaTargets.Isa.Wasm.decodeSections fuel 10 acc (b :: rest)).isOk = false) ∧
    (∀ flags rest, (flags &&& 0x02) != 0 →
      WrelaTargets.Isa.Wasm.decodeMemLimits (flags :: rest) = .error .sharedMemoryForbidden) ∧
    (∀ payload,
      WrelaTargets.Isa.Wasm.decodeModule
        (WrelaTargets.Isa.Wasm.WASM_MAGIC ++ WrelaTargets.Isa.Wasm.WASM_VERSION ++ (0x02 :: payload)) =
        .error .forbiddenImportSection) ∧
    (∀ rest,
      WrelaTargets.Isa.Wasm.decodeSimpleInstr 0x43 rest = .error (.floatForbidden 0x43) ∧
      WrelaTargets.Isa.Wasm.decodeSimpleInstr 0x44 rest = .error (.floatForbidden 0x44) ∧
      WrelaTargets.Isa.Wasm.decodeSimpleInstr 0x92 rest = .error (.floatForbidden 0x92) ∧
      WrelaTargets.Isa.Wasm.decodeValType (0x7D :: rest) = .error (.floatForbidden 0x7D) ∧
      WrelaTargets.Isa.Wasm.decodeValType (0x7C :: rest) = .error (.floatForbidden 0x7C)) ∧
    (∀ rest,
      WrelaTargets.Isa.Wasm.decodeSimpleInstr 0xFD rest = .error .simdForbidden ∧
      WrelaTargets.Isa.Wasm.decodeValType (0x7B :: rest) = .error .simdForbidden ∧
      WrelaTargets.Isa.Wasm.decodeBlockType (0x7B :: rest) = .error .simdForbidden) ∧
    (∀ rest, WrelaTargets.Isa.Wasm.decodeSimpleInstr 0x40 rest = .error .memoryGrowForbidden) ∧
    (∀ m name args mem k k', k ≤ k' →
      (∀ vals mem' cost,
        WrelaTargets.Isa.Wasm.execModule m name args mem k = .ok vals mem' cost →
        WrelaTargets.Isa.Wasm.execModule m name args mem k' = .ok vals mem' cost) ∧
      (∀ kind mem' cost,
        WrelaTargets.Isa.Wasm.execModule m name args mem k = .trap kind mem' cost →
        WrelaTargets.Isa.Wasm.execModule m name args mem k' = .trap kind mem' cost)) ∧
    (∀ a32 a64,
      WrelaTargets.Isa.Wasm.wasmDivS32 a32 0#32 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmDivU32 a32 0#32 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmRemS32 a32 0#32 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmRemU32 a32 0#32 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmDivS64 a64 0#64 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmDivU64 a64 0#64 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmRemS64 a64 0#64 = .error .intDivByZero ∧
      WrelaTargets.Isa.Wasm.wasmRemU64 a64 0#64 = .error .intDivByZero) ∧
    WrelaTargets.Isa.Wasm.wasmDivS32 WrelaTargets.Isa.Wasm.INT32_MIN_BV WrelaTargets.Isa.Wasm.NEG1_32_BV =
      .error .intOverflow ∧
    WrelaTargets.Isa.Wasm.wasmRemS32 WrelaTargets.Isa.Wasm.INT32_MIN_BV WrelaTargets.Isa.Wasm.NEG1_32_BV =
      .ok 0#32 ∧
    WrelaTargets.Isa.Wasm.wasmDivS64 WrelaTargets.Isa.Wasm.INT64_MIN_BV WrelaTargets.Isa.Wasm.NEG1_64_BV =
      .error .intOverflow ∧
    WrelaTargets.Isa.Wasm.wasmRemS64 WrelaTargets.Isa.Wasm.INT64_MIN_BV WrelaTargets.Isa.Wasm.NEG1_64_BV =
      .ok 0#64 ∧
    (∀ m name args mem fuel,
      WrelaTargets.Isa.Wasm.eraseObs (WrelaTargets.Isa.Wasm.execModuleObs m name args mem fuel) =
        WrelaTargets.Isa.Wasm.execModule m name args mem fuel) ∧
    (∀ m fuel st obs1 obs2,
      WrelaTargets.Isa.Wasm.eraseObs (WrelaTargets.Isa.Wasm.runWasmObsAux m fuel st obs1) =
        WrelaTargets.Isa.Wasm.eraseObs (WrelaTargets.Isa.Wasm.runWasmObsAux m fuel st obs2)) ∧
    (∀ m fuel (st : WrelaTargets.Isa.Wasm.ExecState) obs,
      st.cost.le (WrelaTargets.Isa.Wasm.runWasmObsAux m fuel st obs).finalCost) ∧
    (∀ a b c : WrelaTargets.Isa.Wasm.WasmCostVec, (a.add b).add c = a.add (b.add c)) ∧
    (∀ c : WrelaTargets.Isa.Wasm.WasmCostVec, WrelaTargets.Isa.Wasm.WasmCostVec.zero.add c = c) :=
  ⟨ WrelaTargets.Isa.Wasm.decodeU32Leb_encodeU32Leb
  , WrelaTargets.Isa.Wasm.decodeI32Leb_encodeI32Leb
  , WrelaTargets.Isa.Wasm.decodeI64Leb_encodeI64Leb
  , WrelaTargets.Isa.Wasm.decodeModule_encodeModule
  , WrelaTargets.Isa.Wasm.decode_rejects_trailing_bytes
  , fun flags rest h => WrelaTargets.Isa.Wasm.decode_rejects_shared_memory flags rest h
  , WrelaTargets.Isa.Wasm.decode_rejects_imports
  , WrelaTargets.Isa.Wasm.decode_rejects_floats
  , WrelaTargets.Isa.Wasm.decode_rejects_simd
  , WrelaTargets.Isa.Wasm.decode_rejects_memory_grow
  , fun m name args mem _ _ hle => WrelaTargets.Isa.Wasm.execModule_fuel_mono m name args mem hle
  , WrelaTargets.Isa.Wasm.exec_div_zero_traps
  , WrelaTargets.Isa.Wasm.exec_i32_div_s_min_neg1_traps
  , WrelaTargets.Isa.Wasm.exec_i32_rem_s_min_neg1_zero
  , WrelaTargets.Isa.Wasm.exec_i64_div_s_min_neg1_traps
  , WrelaTargets.Isa.Wasm.exec_i64_rem_s_min_neg1_zero
  , WrelaTargets.Isa.Wasm.eraseObs_execModuleObs_eq_execModule
  , WrelaTargets.Isa.Wasm.runWasmObsAux_obs_independent
  , WrelaTargets.Isa.Wasm.cost_monotone
  , WrelaTargets.Isa.Wasm.cost_add_assoc
  , WrelaTargets.Isa.Wasm.cost_zero_left
  ⟩

/-- Dedicated `wasm_simd128` sanity theorem bundling Tier 0B integer SIMD
    conservative-extension, lane/bitwise, encoding/rejection, observation, fuel, and
    cost laws for `#print axioms`. -/
theorem wasm_simd_sanity_check :
    -- 1. Conservative scalar extension (encoding, decode, validation, obs+erased exec)
    (∀ m : WrelaTargets.Isa.Wasm.WasmModule,
      WrelaTargets.Isa.WasmSimd.encodeSimdModule (WrelaTargets.Isa.WasmSimd.embedScalar m) =
        WrelaTargets.Isa.Wasm.encodeModule m ∧
      (m.Encodable →
        WrelaTargets.Isa.WasmSimd.decodeSimdModule (WrelaTargets.Isa.Wasm.encodeModule m) =
          .ok (WrelaTargets.Isa.WasmSimd.embedScalar m)) ∧
      (∀ vm, WrelaTargets.Isa.Wasm.validateModule m = .ok vm →
        WrelaTargets.Isa.WasmSimd.validateSimdModule (WrelaTargets.Isa.WasmSimd.embedScalar m) =
          .ok { mod := WrelaTargets.Isa.WasmSimd.embedScalar m }) ∧
      (∀ name args mem fuel,
        WrelaTargets.Isa.WasmSimd.execSimdModuleObs (WrelaTargets.Isa.WasmSimd.embedScalar m) name args mem fuel =
          WrelaTargets.Isa.WasmSimd.liftExecOutcomeObs (WrelaTargets.Isa.Wasm.execModuleObs m name args mem fuel) ∧
        WrelaTargets.Isa.WasmSimd.execSimdModule (WrelaTargets.Isa.WasmSimd.embedScalar m) name args mem fuel =
          WrelaTargets.Isa.WasmSimd.liftExecOutcome (WrelaTargets.Isa.Wasm.execModule m name args mem fuel))) ∧
    -- 2. Lane & bitwise algebraic laws + 16-byte little-endian memory round-trip
    (∀ x l, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2Splat x) l = x) ∧
    (∀ v l x, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2ReplaceLane v l x) l = x) ∧
    (∀ v l1 l2 x, l1 < 2 → l2 < 2 → l1 ≠ l2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2ReplaceLane v l1 x) l2 =
        WrelaTargets.Isa.WasmSimd.extractLaneI64x2 v l2) ∧
    (∀ a b l, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2Add a b) l =
        WrelaTargets.Isa.WasmSimd.extractLaneI64x2 a l + WrelaTargets.Isa.WasmSimd.extractLaneI64x2 b l) ∧
    (∀ a b l, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2Sub a b) l =
        WrelaTargets.Isa.WasmSimd.extractLaneI64x2 a l - WrelaTargets.Isa.WasmSimd.extractLaneI64x2 b l) ∧
    (∀ a b l, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2Mul a b) l =
        WrelaTargets.Isa.WasmSimd.extractLaneI64x2 a l * WrelaTargets.Isa.WasmSimd.extractLaneI64x2 b l) ∧
    (∀ a s l, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2Shl a s) l =
        BitVec.shiftLeft (WrelaTargets.Isa.WasmSimd.extractLaneI64x2 a l) (s.toNat % 64)) ∧
    (∀ a s l, l < 2 →
      WrelaTargets.Isa.WasmSimd.extractLaneI64x2 (WrelaTargets.Isa.WasmSimd.i64x2ShrU a s) l =
        BitVec.ushiftRight (WrelaTargets.Isa.WasmSimd.extractLaneI64x2 a l) (s.toNat % 64)) ∧
    (∀ a b l, l < 4 →
      WrelaTargets.Isa.WasmSimd.extractLaneI32x4 (WrelaTargets.Isa.WasmSimd.i32x4Eq a b) l =
        if WrelaTargets.Isa.WasmSimd.extractLaneI32x4 a l == WrelaTargets.Isa.WasmSimd.extractLaneI32x4 b l
        then 0xFFFFFFFF#32 else 0x00000000#32) ∧
    (∀ a b, WrelaTargets.Isa.WasmSimd.v128AndNot a b =
      WrelaTargets.Isa.WasmSimd.v128And a (WrelaTargets.Isa.WasmSimd.v128Not b)) ∧
    (∀ mem ea v, ea + 16 ≤ mem.byteLen →
      ∃ mem', WrelaTargets.Isa.WasmSimd.writeV128 mem ea v = .ok mem' ∧
              WrelaTargets.Isa.WasmSimd.readV128 mem' ea = .ok v) ∧
    -- 3. Canonical encoding round-trip & strict rejection laws
    (∀ m, m.Encodable →
      WrelaTargets.Isa.WasmSimd.decodeSimdModule (WrelaTargets.Isa.WasmSimd.encodeSimdModule m) = .ok m) ∧
    (∀ lane rest, lane.toNat ≥ 4 →
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD (0x1B :: lane :: rest) =
        .error (.invalidLaneIndex lane.toNat 4)) ∧
    (∀ lane rest, lane.toNat ≥ 2 →
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD (0x1D :: lane :: rest) =
        .error (.invalidLaneIndex lane.toNat 2) ∧
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD (0x1E :: lane :: rest) =
        .error (.invalidLaneIndex lane.toNat 2)) ∧
    (∀ subOp rest, 256 ≤ subOp → subOp < 2 ^ 32 →
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD
        (WrelaTargets.Isa.Wasm.encodeU32Leb subOp ++ rest) =
        .error (.relaxedSimdForbidden subOp)) ∧
    (∀ rest,
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD
        (WrelaTargets.Isa.Wasm.encodeU32Leb 0xE4 ++ rest) = .error (.floatSimdForbidden 0xE4) ∧
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD
        (WrelaTargets.Isa.Wasm.encodeU32Leb 0xF0 ++ rest) = .error (.floatSimdForbidden 0xF0) ∧
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD
        (WrelaTargets.Isa.Wasm.encodeU32Leb 0x13 ++ rest) = .error (.floatSimdForbidden 0x13) ∧
      WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD
        (WrelaTargets.Isa.Wasm.encodeU32Leb 0x14 ++ rest) = .error (.floatSimdForbidden 0x14) ∧
      (∀ subOp, subOp < 256 → WrelaTargets.Isa.WasmSimd.isFloatSimdSubOp subOp = true →
        WrelaTargets.Isa.WasmSimd.decodeSimpleInstrSimd 0xFD
          (WrelaTargets.Isa.Wasm.encodeU32Leb subOp ++ rest) = .error (.floatSimdForbidden subOp))) ∧
    (∀ m e idx fty, e.desc = .func idx → idx < m.funcs.length →
      WrelaTargets.Isa.WasmSimd.funcTypeOfSimd? m idx = some fty →
      fty.isHostAbiScalar = false →
      WrelaTargets.Isa.WasmSimd.validateExportSimd m e = .error (.exportUsesV128 e.name)) ∧
    (∀ (mem : WrelaTargets.Isa.Wasm.WasmMem) (addr : BitVec 32) (ma : WrelaTargets.Isa.Wasm.MemArg),
      mem.byteLen < addr.toNat + ma.offset + 16 →
      WrelaTargets.Isa.WasmSimd.readV128 mem (addr.toNat + ma.offset) = .error .memOutOfBounds) ∧
    (∀ (mem : WrelaTargets.Isa.Wasm.WasmMem) (addr : BitVec 32) (ma : WrelaTargets.Isa.Wasm.MemArg) (v : BitVec 128),
      mem.byteLen < addr.toNat + ma.offset + 16 →
      WrelaTargets.Isa.WasmSimd.writeV128 mem (addr.toNat + ma.offset) v = .error .memOutOfBounds) ∧
    -- 4. Observation erasure, independence, fuel monotonicity, cost monotonicity
    (∀ m name args mem fuel,
      WrelaTargets.Isa.WasmSimd.eraseSimdObs
        (WrelaTargets.Isa.WasmSimd.execSimdModuleObs m name args mem fuel) =
        WrelaTargets.Isa.WasmSimd.execSimdModule m name args mem fuel) ∧
    (∀ m fuel st obs1 obs2,
      WrelaTargets.Isa.WasmSimd.eraseSimdObs (WrelaTargets.Isa.WasmSimd.runSimdObsAux m fuel st obs1) =
        WrelaTargets.Isa.WasmSimd.eraseSimdObs (WrelaTargets.Isa.WasmSimd.runSimdObsAux m fuel st obs2)) ∧
    (∀ m name args mem k k', k ≤ k' →
      (∀ vals mem' cost,
        WrelaTargets.Isa.WasmSimd.execSimdModule m name args mem k = .ok vals mem' cost →
        WrelaTargets.Isa.WasmSimd.execSimdModule m name args mem k' = .ok vals mem' cost) ∧
      (∀ kind mem' cost,
        WrelaTargets.Isa.WasmSimd.execSimdModule m name args mem k = .trap kind mem' cost →
        WrelaTargets.Isa.WasmSimd.execSimdModule m name args mem k' = .trap kind mem' cost)) ∧
    (∀ m fuel (st : WrelaTargets.Isa.WasmSimd.ExecStateSimd) obs,
      st.cost.le (WrelaTargets.Isa.WasmSimd.runSimdObsAux m fuel st obs).finalCost) ∧
    (∀ a b c : WrelaTargets.Isa.WasmSimd.WasmSimdCostVec, (a.add b).add c = a.add (b.add c)) ∧
    (∀ c : WrelaTargets.Isa.WasmSimd.WasmSimdCostVec, WrelaTargets.Isa.WasmSimd.WasmSimdCostVec.zero.add c = c) :=
  ⟨ WrelaTargets.Isa.WasmSimd.conservative_scalar_embed
  , WrelaTargets.Isa.WasmSimd.i64x2_extract_splat
  , WrelaTargets.Isa.WasmSimd.i64x2_extract_replace_same
  , WrelaTargets.Isa.WasmSimd.i64x2_extract_replace_other
  , WrelaTargets.Isa.WasmSimd.i64x2_add_lanes
  , WrelaTargets.Isa.WasmSimd.i64x2_sub_lanes
  , WrelaTargets.Isa.WasmSimd.i64x2_mul_lanes
  , WrelaTargets.Isa.WasmSimd.i64x2_shl_lanes
  , WrelaTargets.Isa.WasmSimd.i64x2_shr_u_lanes
  , WrelaTargets.Isa.WasmSimd.i32x4_eq_lanes
  , WrelaTargets.Isa.WasmSimd.v128_andnot_def
  , WrelaTargets.Isa.WasmSimd.readV128_writeV128
  , WrelaTargets.Isa.WasmSimd.decodeSimdModule_encodeSimdModule
  , WrelaTargets.Isa.WasmSimd.decodeSimd_rejects_bad_lane_i32x4
  , WrelaTargets.Isa.WasmSimd.decodeSimd_rejects_bad_lane_i64x2
  , WrelaTargets.Isa.WasmSimd.decodeSimd_rejects_relaxed_simd
  , WrelaTargets.Isa.WasmSimd.decodeSimd_rejects_float_simd
  , WrelaTargets.Isa.WasmSimd.validateSimd_rejects_v128_export
  , WrelaTargets.Isa.WasmSimd.execSimd_v128_oob_load_traps
  , WrelaTargets.Isa.WasmSimd.execSimd_v128_oob_store_traps
  , WrelaTargets.Isa.WasmSimd.eraseObs_execSimdModuleObs_eq_execSimdModule
  , WrelaTargets.Isa.WasmSimd.runSimdObsAux_obs_independent
  , fun m name args mem _ _ hle => WrelaTargets.Isa.WasmSimd.execSimdModule_fuel_mono m name args mem hle
  , WrelaTargets.Isa.WasmSimd.simd_cost_monotone
  , WrelaTargets.Isa.WasmSimd.simd_cost_add_assoc
  , WrelaTargets.Isa.WasmSimd.simd_cost_zero_left
  ⟩

/-- Dedicated Level 3 `shared_regions` sanity theorem bundling Tier 0B loader/validator,
    private-profile preservation, byte-level access safety, noninterference, fine-grained +
    coarse-grained schedule independence, private-copy & matrix join equivalence, lifecycle
    fencing/scrub, and `TargetMachine` laws for `#print axioms`. -/
theorem wasm_shared_regions_sanity_check :
    WrelaCI.SharedRegionsTests.SharedRegionsSanityProp ∧
    (∀ c : WrelaTargets.Isa.WasmSharedRegionsTarget.WasmSharedRegionsAppContract,
      let tm := WrelaTargets.Isa.WasmSharedRegionsTarget.standardWasmSharedRegionsTargetMachine c
      (∀ s, tm.sem.runFuel 1 s = tm.sem.step s) ∧
      (∀ f, tm.abi.validLogicalIn f → (tm.abi.encodeIn f).isSome = true) ∧
      (∀ r, tm.abi.validLogicalOut r → (tm.abi.encodeOut r).isSome = true) ∧
      (∀ s, tm.abi.validLogicalState s → (tm.abi.encodeCheckpoint s).isSome = true) ∧
      (∀ k prog inp, tm.obs.eraseObs (tm.obs.execFuelObs k prog inp) = tm.sem.execFuel k prog inp)) ∧
    (∀ (bs : List UInt8) (m : WrelaTargets.Isa.WasmSharedRegions.SharedRegionModule),
      WrelaTargets.Isa.WasmSharedRegions.decodeSharedRegionModule bs = .ok m →
      (WrelaTargets.Isa.Wasm.decodeModule bs).isOk = false ∧
      (WrelaTargets.Isa.WasmSimd.decodeSimdModule bs).isOk = false) :=
  ⟨ WrelaCI.SharedRegionsTests.shared_regions_sanity_check
  , WrelaTargets.Isa.WasmSharedRegionsTarget.standardWasmSharedRegionsTargetMachine_laws
  , WrelaTargets.Isa.WasmSharedRegionsTarget.private_profiles_refuse_shared_regions_binary
  ⟩

end WrelaCI.All
