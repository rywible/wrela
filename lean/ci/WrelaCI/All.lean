/-
  WrelaCI.All: Unified umbrella module importing the ENTIRE landed Wrela Lean 4
  formalization across v2, v3, v4, and v5+ (Core semantics, Constitutional bridges,
  Vocab.Physics, RISC-V extensions, non-von-Neumann accelerators, bare-metal OS
  devices, reversible thermodynamics, and CRN population protocols).

  Verifies the entire Lean module graph in one `lake build WrelaCI.All` invocation
  and exports `wrela_all_sanity_check` referencing proved theorems from every layer
  so `#print axioms WrelaCI.All.wrela_all_sanity_check` audits all transitive axioms
  across the entire ecosystem simultaneously.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/
import WrelaCore
import WrelaCI.Admission
import WrelaCI.RelationalTests
import WrelaCI.PX12Tests
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationsAndOwnership
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Constitution.Lift
import WrelaCore.Constitution.SpecBridge
import WrelaCore.Constitution.ExtendedSpec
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
import WrelaTargets.Devices.Uart16550
import WrelaTargets.Devices.VirtioBlk
import WrelaTargets.Devices.Nvme
import WrelaTargets.Devices.ITree
import WrelaTargets.Domains.Reversible
import WrelaTargets.Domains.PopulationCrn

namespace WrelaCI.All

open WrelaCore.Constitution.ExtendedSpec WrelaCore.Core.RelationsAndOwnership

/-- Unified cross-ecosystem sanity theorem referencing flagship proved theorems from EVERY
    landed layer across `WrelaCore` and `WrelaTargets`:
    1.  Core (`WrelaCore`: `Rv64`, `Semantics`, `Defaults`, `Bridge`)
    2.  Core #1 (`DataAndStreams`: DBSP incremental equivalence + shortest paths)
    3.  Core #2–#4 (`RelationsAndOwnership`: RLE round-trip, RMQ+PG no double-write, self-stabilization)
    4.  Core #6–#8 (`HyperProbReflect`: constant-time NI, Pearl `do(x)` causality, ZK witness hiding)
    5.  Constitutional Lift (`Lift`: conservative lift + Garden-of-Eden rejection)
    6.  Constitutional SpecBridge (`SpecBridge`: base constants preserved, CT witness, frame bridge)
    7.  Domains.Physics + PhysicsBridge (`OpticsPBR`, `Acoustics`, `CelStyle`, live `physicsDomainHooks`)
    8.  Unified RV64 Extended ISA (`Rv64.decodeExt_encodeExt`, `Rv64.vecDotPairCost_dominates_scalar`)
        + Target Weak-Memory (`Rv64WeakMem.stepWithARel_of_step`, `stepWithARel_sc_d_spurious_fail`)
    9.  Non-von-Neumann Targets (`Simt`, `Dataflow`, `IsingPbit`)
    10. Bare-Metal / Hardware Security (`Rv64Priv`, `CheriRv64`)
    11. Exotic Physical Substrates (`HybridOde`, `Spiking`, `Quantum`)
    12. Verified Bare-Metal Devices & ITrees (`Uart16550`, `VirtioBlk`, `Nvme`, `ITree`)
    13. Reversible Thermodynamics & CRN Swarms (`Reversible`, `PopulationCrn`, live `crnDomainHooks`)
    14. Constitutional Distributed UC & Hardware Security (`UC`, `SecHw`, `Nvme`)
    15. Unified Lossless `ExtendedSpec` (`specImpossibleExt_blocks_totalCorrectExtSpec` for all `DomainHooks`,
        `ext_secret_branch_leak_unprovable`, `ext_garden_of_eden_fails_nonVacuous`,
        `ext_non_productive_stream_fails_totalCorrect`, `ext_tautology_pure_fails_nonVacuous`).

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
    -- 2. Core #1: Data & Streams
    (∀ deltas : List WrelaCore.Core.DataAndStreams.Delta,
      WrelaCore.Core.DataAndStreams.dbspRunIncremental 0 deltas =
        WrelaCore.Core.DataAndStreams.batchRecomputeSum deltas ∧
      WrelaCore.Core.DataAndStreams.DBSPCostBound
        (fun d => (WrelaCore.Core.DataAndStreams.dbspSumStep 0 d).2) 1 1) ∧
    -- 3. Core #2–#4: Relations, Ownership, Extern Ports, Self-Stabilization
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
    (∀ ss es ty, 0 < ExtType.linSlots ss es ty ↔ ExtType.isLinearIn ss es ty = true) ∧
    (∀ (d : ExtMachineSpec) (h : ExtHandlerDef) words cb hooks st args cmd (tape : Option WrelaCore.Core.HyperProbReflect.EntropyTape)
       hwEnt hwOpst k (s : WrelaCore.Isa.Rv64.MachineState) (out : ExtMachineOut),
      TotalCorrectExtMachine d words cb hooks → extMachineDomain d st hooks → extCmdArgsValid d cmd args →
      lookupExtHandler d.handlers cmd.toNat = some h → d.entropies.isEmpty = tape.isNone →
      WrelaCore.Isa.Rv64.stepN k (initExtMachineState d words st cmd args tape hwEnt hwOpst) = some s →
      s.pc = WrelaCore.Isa.Rv64.HALT_ADDR → decodeExtMachineOut d (extCmdOkTy d cmd) s = some out →
      out.status = 0#64 →
      ExtType.linSlots d.structs d.enums h.okTy + (out.effects.map (fun e => extEffectSlots d e.name e.tag)).sum ≤
        extParamSlots d.structs d.enums h.params + extAllocationCredit d h) ∧
    -- 4. Core #6–#8: Hyperproperties, Pearl Causality, ZK Witness Hiding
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
    -- 5. Constitutional Lift
    (¬ WrelaCore.Constitution.Lift.machineSpecNonVacuousInit
        WrelaCore.Constitution.Lift.gardenOfEdenMachine) ∧
    -- 6. Constitutional SpecBridge
    (WrelaCore.Constitution.MAX_CODE_WORDS = 1020 ∧
     WrelaCore.Semantics.MAX_ARRAY_LEN = 1024 ∧
     WrelaCore.Constitution.MAX_CODE_WORDS ≤ WrelaCore.Constitution.SpecBridge.MAX_EXT_CODE_WORDS ∧
     WrelaCore.Semantics.MAX_ARRAY_LEN ≤ WrelaCore.Constitution.SpecBridge.MAX_EXT_ARRAY_LEN) ∧
    (∀ (spec : WrelaCore.Semantics.WrelaSpec) (words : List WrelaCore.Isa.Rv64.InstWord)
       (bound : WrelaCore.Constitution.CostBound),
      WrelaCore.Constitution.TotalCorrect spec words bound →
      WrelaCore.Constitution.Lift.TotalCorrectLifted
        (WrelaCore.Constitution.Lift.liftBaseSpec spec) words bound ∧
      WrelaCore.Constitution.TotalCorrectAtFrame
        WrelaCore.Constitution.SpecBridge.standardExtFrame.base spec words bound ∧
      words.length ≤ WrelaCore.Constitution.SpecBridge.MAX_EXT_CODE_WORDS) ∧
    -- 7. Domains.Physics + PhysicsBridge (OpticsPBR, Acoustics, CelStyle, live physicsDomainHooks)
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
    (let nVal : WrelaCore.Constitution.ExtendedSpec.ExtVal :=
       .structVal "Vec3" [("x", .rat 1 1), ("y", .rat 0 1), ("z", .rat 0 1)]
     let vVal : WrelaCore.Constitution.ExtendedSpec.ExtVal :=
       .structVal "Vec3" [("x", .rat 0 1), ("y", .rat 1 1), ("z", .rat 0 1)]
     let callExpr : WrelaCore.Constitution.ExtendedSpec.ExtExpr :=
       .call "is_silhouette_edge" [.var "n", .var "v", .ratLit 1 4]
     let envWithHook : WrelaCore.Constitution.ExtendedSpec.ExtEnv :=
       { vars := [("n", nVal), ("v", vVal)], hooks := WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks }
     let envNoHook : WrelaCore.Constitution.ExtendedSpec.ExtEnv :=
       { vars := [("n", nVal), ("v", vVal)] }
     WrelaCore.Constitution.ExtendedSpec.evalExtExpr 8 envWithHook callExpr = .bool true ∧
     WrelaCore.Constitution.ExtendedSpec.evalExtExpr 8 envNoHook callExpr = .err) ∧
    -- 8. Unified RV64 Extended ISA (Zbb/RVV/RV64A/Zkr) + Relational Weak-Memory Target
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
    -- 9. Non-von-Neumann Targets (Simt, Dataflow, IsingPbit)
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
    -- 10. Bare-Metal / Hardware Security (Rv64Priv, CheriRv64)
    (∀ (mem : WrelaCore.Isa.Rv64.Word → BitVec 8) (rootPpn : BitVec 44) (va : WrelaCore.Isa.Rv64.Word)
       (acc : WrelaTargets.Isa.Rv64Priv.AccessType) (sum mxr : Bool),
      (∀ pte effPpn, WrelaTargets.Isa.Rv64Priv.Sv39Leaf mem rootPpn va pte effPpn →
        WrelaTargets.Isa.Rv64Priv.pteU pte = false) →
      WrelaTargets.Isa.Rv64Priv.sv39Walk mem rootPpn va .U acc sum mxr = none) ∧
    (∀ i : WrelaTargets.Isa.CheriRv64.CheriInstr,
      WrelaTargets.Isa.CheriRv64.decodeCheri (WrelaTargets.Isa.CheriRv64.encodeCheri i) = some i) ∧
    -- 11. Exotic Physical Substrates (HybridOde, Spiking, Quantum)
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
    -- 12. Bare-Metal Devices & Capability ITrees (Uart16550, VirtioBlk, ITree)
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
    -- 13. Reversible Thermodynamics & Population CRN Swarms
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
    (let majEnum : WrelaCore.Constitution.ExtendedSpec.ExtEnumDecl :=
       { name := "MajState", variants := [("A", []), ("B", []), ("a", []), ("b", [])] }
     let cancelRule : WrelaCore.Constitution.ExtendedSpec.ExtCrnRule :=
       { reactants := ["A", "B"], products := ["a", "b"], rateNum := 1, rateDen := 1 }
     let bag0 : WrelaCore.Constitution.ExtendedSpec.ExtVal :=
       .arr [.u64 2#64, .u64 1#64, .u64 0#64, .u64 0#64]
     let bag1 : WrelaCore.Constitution.ExtendedSpec.ExtVal :=
       .arr [.u64 1#64, .u64 0#64, .u64 1#64, .u64 1#64]
     let callExpr : WrelaCore.Constitution.ExtendedSpec.ExtExpr :=
       .call "crn_step" [.var "pop", .u64Lit 0#64]
     let envWithHook : WrelaCore.Constitution.ExtendedSpec.ExtEnv :=
       { vars := [("pop", bag0)], enums := [majEnum], crnRules := [cancelRule],
         hooks := WrelaTargets.Domains.PopulationCrn.crnDomainHooks }
     let envNoHook : WrelaCore.Constitution.ExtendedSpec.ExtEnv :=
       { vars := [("pop", bag0)], enums := [majEnum], crnRules := [cancelRule] }
     WrelaCore.Constitution.ExtendedSpec.evalExtExpr 8 envWithHook callExpr = bag1 ∧
     WrelaTargets.Domains.PopulationCrn.crnDomainHooks.applyCrnRule ["A", "B", "a", "b"] cancelRule bag0 = some bag1 ∧
     WrelaCore.Constitution.ExtendedSpec.evalExtExpr 8 envNoHook callExpr = .err ∧
     WrelaCore.Constitution.ExtendedSpec.DomainHooks.none.applyCrnRule ["A", "B", "a", "b"] cancelRule bag0 = none) ∧
    -- 14. Constitutional Distributed UC, Hardware Security (SLH/WAL/TEE), and Linear NVMe DMA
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
    -- 15. Unified Lossless ExtendedSpec Soundness & Anti-Vacuity Meta-Theorems
    (∀ (spec : WrelaCore.Constitution.ExtendedSpec.ExtSpec)
       (hooks : WrelaCore.Constitution.ExtendedSpec.DomainHooks),
      WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt spec hooks →
      ∀ (words : List WrelaCore.Isa.Rv64.InstWord) (cb : WrelaCore.Constitution.CostBound),
        ¬ (WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec spec words cb hooks ∧
           WrelaCore.Constitution.ExtendedSpec.NonVacuousExt spec hooks)) ∧
    (∀ cb : WrelaCore.Constitution.CostBound,
      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec
          (.machine WrelaCore.Constitution.ExtendedSpec.extSecretBranchMachine)
          WrelaCore.Constitution.ExtendedSpec.extLeakyMachineProg cb) ∧
    (¬ WrelaCore.Constitution.ExtendedSpec.NonVacuousExt
        (.machine WrelaCore.Constitution.ExtendedSpec.extGardenOfEdenMachine) ∧
     WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt
        (.machine WrelaCore.Constitution.ExtendedSpec.extGardenOfEdenMachine)) ∧
    (∀ (words : List WrelaCore.Isa.Rv64.InstWord) (cb : WrelaCore.Constitution.CostBound),
      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec
          (.stream WrelaCore.Constitution.ExtendedSpec.extNonProductiveStream) words cb ∧
      ¬ WrelaCore.Constitution.ExtendedSpec.NonVacuousExt
          (.stream WrelaCore.Constitution.ExtendedSpec.extNonProductiveStream)) ∧
    (¬ WrelaCore.Constitution.ExtendedSpec.NonVacuousExt
        (.pure WrelaCore.Constitution.ExtendedSpec.extEmptyEnsuresPure) ∧
     ¬ WrelaCore.Constitution.ExtendedSpec.NonVacuousExt
        (.pure WrelaCore.Constitution.ExtendedSpec.extTautologyPure)) ∧
    -- 16. Wave 1 (PX-11) Relational Contract & Refinement Calculus Positive + Negative Suite
    WrelaCI.RelationalTests.PX11RelationalSanityProp ∧
    -- 17. Wave 1 (PX-12) Bounded Values, LFP, Traces & Distributions Positive + Negative Suite
    WrelaCI.PX12Tests.PX12SanityProp :=
  ⟨ WrelaCore.Isa.Rv64.decode_encode
  , WrelaCore.Semantics.evalPredBool_eq_true_iff
  , WrelaCore.Constitution.wrelaDefaults_core_enforced
  , fun _ _ _ _ _ hc hr hle => WrelaCore.Constitution.totalCorrect_implies_steps_le hc hr hle
  , WrelaCore.Core.DataAndStreams.dbsp_incremental_sum_equiv
  , WrelaCore.Core.RelationsAndOwnership.rleBiRel_roundTripSound
  , WrelaCore.Core.RelationsAndOwnership.rmq_pg_worker_no_double_write
  , WrelaCore.Core.RelationsAndOwnership.auction_recover_within_1_step
  , fun _ _ _ _ _ usage mem grade => usage.exactly_once mem grade
  , ExtType.linSlots_pos
  , fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ tc dom args dispatch mode run halt decode ok =>
      tc.slot_bound dom args dispatch mode run halt decode ok
  , WrelaCore.Core.HyperProbReflect.ctConstTimeProg_constantTimeNI
  , WrelaCore.Core.HyperProbReflect.xorCommit_zkWitnessHiding
  , WrelaCore.Constitution.Lift.gardenOfEden_fails_init_nonVacuous
  , WrelaCore.Constitution.SpecBridge.base_constants_preserved
  , WrelaCore.Constitution.SpecBridge.base_embed_into_lifted_bridge
  , WrelaTargets.Domains.Physics.OpticsPBR.brdf_energy_conserving
  , WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks_isSilhouetteEdge_live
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
  , WrelaTargets.Domains.PopulationCrn.crnDomainHooks_majority_step_live
  , WrelaTargets.Domains.UC.composedRpc_uc_realizes_idealRpc
  , WrelaTargets.Domains.SecHw.attest_model_nonvacuous
  , WrelaTargets.Devices.Nvme.nvme_model_nonvacuous
  , fun spec _ himp words cb =>
      WrelaCore.Constitution.ExtendedSpec.specImpossibleExt_blocks_totalCorrectExtSpec spec himp words cb
  , WrelaCore.Constitution.ExtendedSpec.ext_secret_branch_leak_unprovable
  , WrelaCore.Constitution.ExtendedSpec.ext_garden_of_eden_fails_nonVacuous
  , WrelaCore.Constitution.ExtendedSpec.ext_non_productive_stream_fails_totalCorrect
  , WrelaCore.Constitution.ExtendedSpec.ext_tautology_pure_fails_nonVacuous
  , WrelaCI.RelationalTests.px11_relational_sanity_check
  , WrelaCI.PX12Tests.px12_sanity_check
  ⟩

end WrelaCI.All
