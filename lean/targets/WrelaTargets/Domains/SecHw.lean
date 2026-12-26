/-
  WrelaTargets.Domains.SecHw: v4 Hardware Security & Persistence Contracts.
  1. Speculative execution leakage model (`SpecDirective`, `SpecLeakageEvent`,
     `specStep`, `specStepN`) over real RV64IM (`WrelaCore.Isa.Rv64`) machine words:
     - Budget-enforced `specStep` (exhausted `remaining == 0` ALWAYS forces
       rollback before any directive, including `.speculateBranch`).
     - Variable-latency divider operand leakage (`divOperandObs`) for RV64M
       `DIV`/`DIVU`/`REM`/`REMU`/`DIVW`/`DIVUW`/`REMW`/`REMUW`.
     - Genuinely branching Speculative Load Hardening (SLH) routine with real
       `BGEU` bounds check, explicit misspeculation predicate mask register `x6`
       updated along both architectural and mispredicted paths, null-masked
       transient load addresses, safe `len = 0` handling with zero OOB load,
       proved speculative non-interference (`speculative_noninterference_slh`),
       and non-vacuous active-speculation witness (`slh_branch_speculation_nonvacuous`).
     - Concrete RV64 Spectre v1 transient out-of-bounds leak witness
       (`spectre_v1_leak_witness`).
  2. Instruction-level `persist_barrier` crash-consistency model
     (`VolatileCache` with per-address unpersisted write-buffer history and
     asynchronous hardware `PersistStep.evict`, `PersistentNvm`, `PersistOp`):
     - WAL crash atomicity from every prefix under arbitrary interleaved
       async evictions and arbitrary `powerCut` (`persist_barrier_wal_atomic`).
     - Mandatory post-commit WAL durability after all 6 ops of
       `walBarrierProtocol` (`persist_barrier_wal_durable`).
     - Counterexample witnesses: 4-op partial protocol losing commit on
       `powerCut` (`wal_four_op_loses_commit_witness`), missing-barrier torn
       write (`wal_no_barrier_torn_write_witness`), and stale write-back
       (`persist_stale_writeback_witness`).
  3. Trace/oracle-based EUF-CMA remote attestation `attest(sigNonce, nonce)` model
     (`AttestSig`, `AttestQuote`, `AttestSystemState`, `AttestStep`,
     `EufCmaUnforgeable`, stateful `verifierStep` rejecting replays), proving
     exact kernel & binary hash binding (`attest_binds_kernel_and_binary`),
     replay rejection after stateful verification
     (`attest_replay_rejected_after_verify`), a 62-bit safe-prime Schnorr
     algebraic model instantiation (`dlogAttestScheme`, modeling Schnorr group
     structure for fast kernel verification; production deployment requires
     >= 256-bit prime-order groups for computational DLOG hardness) with
     arbitrary-width length-prefixed Feistel-sponge challenge hashing
     (`attestDigest256`, `dlogAttestHashWithCommit`), subgroup validation,
     fixed-challenge algebraic response equivocation and restricted-class
     1-query extractor impossibility theorems, deterministic relay-only game
     soundness (`eufCmaGame_relay_class_secure`), and a concrete non-vacuous
     asymmetric model witness (`attest_model_nonvacuous`) simultaneously
     satisfying `AttestScheme.correct`, oracle EUF-CMA unforgeability, and
     nonce freshness.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics

namespace WrelaTargets.Domains.SecHw

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics

/-! ## Section 1: Speculative Execution Leakage Model (Spectre v1 & Branching SLH) -/

/-- Adversarial microarchitectural speculation directive driving the CPU
    front-end and branch predictor. -/
inductive SpecDirective where
  | stepNormal
  | speculateBranch (target : U64) (depth : Nat)
  | rollback
  deriving DecidableEq, BEq, Repr

/-- Microarchitectural side-channel observation emitted during architectural or
    transient execution:
    - `pcObs`: instruction fetch PC
    - `memAddrObs`: data-cache load/store effective byte address
    - `divOperandObs`: variable-latency RV64M divider/remainder operand leakage -/
inductive SpecLeakageEvent where
  | pcObs         (pc : U64)
  | memAddrObs    (addr : U64)
  | divOperandObs (lhs rhs : U64)
  deriving DecidableEq, BEq, Repr

/-- Sequence of microarchitectural side-channel observations (persists across
    speculative squashes/rollbacks). -/
abbrev SpecLeakageTrace := List SpecLeakageEvent

/-- Active speculative execution window checkpoint saving the true architectural
    successor state and remaining transient speculation depth. -/
structure SpecCheckpoint where
  savedArch : MachineState
  remaining : Nat

/-- Speculative RV64IM processor state pairing current (possibly transient)
    architectural state, active speculation checkpoints, and irreversible
    microarchitectural leakage trace. -/
structure SpecState where
  arch        : MachineState
  checkpoints : List SpecCheckpoint
  trace       : SpecLeakageTrace

/-- Lift a clean architectural RV64IM state into a `SpecState`. -/
def SpecState.ofArch (s : MachineState) : SpecState :=
  { arch := s, checkpoints := [], trace := [] }

/-- True iff an RV64IM instruction is a conditional branch susceptible to
    Spectre-v1 PHT misprediction. -/
def isCondBranch : Instr → Bool
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. => true
  | _ => false

/-- Taken architectural target of a conditional branch at `pc`, if `i` is a
    conditional branch. -/
def condBranchTakenTarget (pc : U64) : Instr → Option U64
  | .BEQ  _ _ imm | .BNE  _ _ imm
  | .BLT  _ _ imm | .BGE  _ _ imm
  | .BLTU _ _ imm | .BGEU _ _ imm => some (pc + BitVec.signExtend 64 imm)
  | _ => none

/-- True iff `target` is an aligned architectural branch outcome (fall-through
    `pc + 4` or taken `pc + sext(imm)`) of conditional branch `i` at `pc`.
    Models PHT conditional branch direction misprediction faithfully. -/
def isValidBranchSpecTarget (pc : U64) (i : Instr) (target : U64) : Bool :=
  match condBranchTakenTarget pc i with
  | none       => false
  | some taken => isAlignedPC target && (target == pc + 4#64 || target == taken)

/-- Effective byte address accessed by any RV64IM load or store instruction. -/
def instrMemAddr (s : MachineState) (i : Instr) : Option U64 :=
  match i with
  | .LB  _ rs1 imm | .LBU _ rs1 imm
  | .LH  _ rs1 imm | .LHU _ rs1 imm
  | .LW  _ rs1 imm | .LWU _ rs1 imm
  | .LD  _ rs1 imm
  | .SB  rs1 _ imm | .SH  rs1 _ imm
  | .SW  rs1 _ imm | .SD  rs1 _ imm =>
    some (s.getReg rs1 + BitVec.signExtend 64 imm)
  | _ => none

/-- Variable-latency RV64M divide/remainder operand pair leaked through timing. -/
def instrDivOperands (s : MachineState) (i : Instr) : Option (U64 × U64) :=
  match i with
  | .DIV   _ rs1 rs2 | .DIVU  _ rs1 rs2
  | .REM   _ rs1 rs2 | .REMU  _ rs1 rs2
  | .DIVW  _ rs1 rs2 | .DIVUW _ rs1 rs2
  | .REMW  _ rs1 rs2 | .REMUW _ rs1 rs2 =>
    some (s.getReg rs1, s.getReg rs2)
  | _ => none

/-- Microarchitectural leakage emitted by fetching and executing instruction `i`
    at state `s`: always observes PC, observes effective address on memory ops,
    and observes divider operands on variable-latency RV64M `DIV`/`REM` ops. -/
def instrLeakage (s : MachineState) (i : Instr) : SpecLeakageTrace :=
  match instrMemAddr s i with
  | some addr => [.pcObs s.pc, .memAddrObs addr]
  | none =>
    match instrDivOperands s i with
    | some (lhs, rhs) => [.pcObs s.pc, .divOperandObs lhs rhs]
    | none            => [.pcObs s.pc]

/-- Variable-latency RV64M `DIV`/`REM` operand leakage witness: executing `DIV`
    or `REM` emits `.divOperandObs` with the exact register operands. -/
theorem div_rem_emits_operand_leakage (s : MachineState) (rd rs1 rs2 : Reg) :
    instrLeakage s (.DIV rd rs1 rs2) = [.pcObs s.pc, .divOperandObs (s.getReg rs1) (s.getReg rs2)] ∧
    instrLeakage s (.DIVU rd rs1 rs2) = [.pcObs s.pc, .divOperandObs (s.getReg rs1) (s.getReg rs2)] ∧
    instrLeakage s (.REM rd rs1 rs2) = [.pcObs s.pc, .divOperandObs (s.getReg rs1) (s.getReg rs2)] ∧
    instrLeakage s (.REMU rd rs1 rs2) = [.pcObs s.pc, .divOperandObs (s.getReg rs1) (s.getReg rs2)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Single speculative RV64IM step controlled by an adversarial `SpecDirective`:
    - **TOP-LEVEL BUDGET GUARD**: Whenever `st.checkpoints = cp :: rest` with
      `cp.remaining == 0`, the speculation window budget is exhausted and
      hardware **ALWAYS forces rollback** to `cp.savedArch` regardless of `dir`
      (making speculation-budget bypass via `.speculateBranch` impossible!).
    - Inside an active speculative window (`cp.remaining > 0`):
      - `.rollback` squashes immediately to `cp.savedArch`.
      - `.stepNormal` decrements `cp.remaining` and executes one transient step;
        any transient fault (unmapped fetch/decode or invalid memory address
        such as SLH null-masked address `0#64`) records its public leakage and
        cleanly squashes to `cp.savedArch` without an architectural fault.
      - `.speculateBranch target depth` on a conditional branch with valid PHT
        target pushes a nested checkpoint while also decrementing the outer
        checkpoint's `remaining`; on non-branches, executes a normal transient
        step decrementing `cp.remaining`.
    - Outside speculation (`st.checkpoints = []`): executes architecturally, or
      opens a speculative window on a conditional branch with valid PHT target. -/
def specStep (st : SpecState) (dir : SpecDirective) : Option SpecState :=
  match st.checkpoints with
  | cp :: rest =>
    if cp.remaining == 0 then
      some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
    else
      match dir with
      | .rollback =>
        some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
      | .stepNormal =>
        let nextCps := { cp with remaining := cp.remaining - 1 } :: rest
        match st.arch.code st.arch.pc with
        | none =>
          some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
        | some w =>
          match decode w with
          | none =>
            some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
          | some i =>
            let tr' := st.trace ++ instrLeakage st.arch i
            match step st.arch with
            | none =>
              some { arch := cp.savedArch, checkpoints := rest, trace := tr' }
            | some s' =>
              some { arch := s', checkpoints := nextCps, trace := tr' }
      | .speculateBranch target depth =>
        let nextCps := { cp with remaining := cp.remaining - 1 } :: rest
        match st.arch.code st.arch.pc with
        | none =>
          some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
        | some w =>
          match decode w with
          | none =>
            some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
          | some i =>
            if isCondBranch i then
              if isValidBranchSpecTarget st.arch.pc i target then
                match step st.arch with
                | none =>
                  some { arch := cp.savedArch
                         checkpoints := rest
                         trace := st.trace ++ [.pcObs st.arch.pc] }
                | some trueNext =>
                  let cpNew : SpecCheckpoint := { savedArch := trueNext, remaining := depth }
                  some { arch := st.arch.setPC target
                         checkpoints := cpNew :: nextCps
                         trace := st.trace ++ [.pcObs st.arch.pc] }
              else none
            else
              let tr' := st.trace ++ instrLeakage st.arch i
              match step st.arch with
              | none =>
                some { arch := cp.savedArch, checkpoints := rest, trace := tr' }
              | some s' =>
                some { arch := s', checkpoints := nextCps, trace := tr' }
  | [] =>
    match dir with
    | .rollback => some st
    | .stepNormal =>
      match st.arch.code st.arch.pc with
      | none => none
      | some w =>
        match decode w with
        | none => none
        | some i =>
          match step st.arch with
          | none => none
          | some s' =>
            some { arch := s'
                   checkpoints := []
                   trace := st.trace ++ instrLeakage st.arch i }
    | .speculateBranch target depth =>
      match st.arch.code st.arch.pc with
      | none => none
      | some w =>
        match decode w with
        | none => none
        | some i =>
          if isCondBranch i then
            if isValidBranchSpecTarget st.arch.pc i target then
              match step st.arch with
              | none => none
              | some trueNext =>
                let cp : SpecCheckpoint := { savedArch := trueNext, remaining := depth }
                some { arch := st.arch.setPC target
                       checkpoints := [cp]
                       trace := st.trace ++ [.pcObs st.arch.pc] }
            else none
          else
            match step st.arch with
            | none => none
            | some s' =>
              some { arch := s'
                     checkpoints := []
                     trace := st.trace ++ instrLeakage st.arch i }

/-- **Speculation Budget Exhaustion Law**: whenever the active checkpoint has
    `remaining = 0`, EVERY directive (including `.speculateBranch`) unconditionally
    forces rollback and cannot extend or bypass the speculation window. -/
theorem specStep_exhausted_forces_rollback (arch saved : MachineState)
    (rest : List SpecCheckpoint) (tr : SpecLeakageTrace) (dir : SpecDirective) :
    specStep { arch := arch, checkpoints := { savedArch := saved, remaining := 0 } :: rest, trace := tr } dir =
      some { arch := saved, checkpoints := rest, trace := tr } := by
  simp [specStep]

/-- Multi-step speculative execution relation over an adversarial directive stream. -/
def specStepN : List SpecDirective → SpecState → Option SpecState
  | [], st => some st
  | d :: ds, st =>
    match specStep st d with
    | none     => none
    | some st' => specStepN ds st'

@[simp]
theorem specStepN_nil (st : SpecState) : specStepN [] st = some st := rfl

@[simp]
theorem specStepN_cons (d : SpecDirective) (ds : List SpecDirective) (st : SpecState) :
    specStepN (d :: ds) st = (specStep st d).bind (specStepN ds) := by
  unfold specStepN
  cases specStep st d <;> rfl

/-- Public-slice predicate for an array of `len` 64-bit words starting at `IN_BASE`.
    When `len = 0`, the public slice is EMPTY (not even `IN_BASE` is public!). -/
def inPublicArray (len : Nat) (a : Word) : Bool :=
  decide (IN_BASE.toNat ≤ a.toNat ∧ a.toNat < IN_BASE.toNat + 8 * len)

/-- Two initial memories agree on all public bytes in `[IN_BASE, IN_BASE + 8 * len)`,
    while allowing arbitrary differences on all secret out-of-bounds addresses. -/
def PubMemAgrees (len : Nat) (m1 m2 : Word → BitVec 8) : Prop :=
  ∀ a : Word, inPublicArray len a = true → m1 a = m2 a

/-! ### Genuinely Branching Speculative-Load-Hardened (SLH) Bounds-Checked Lookup (RV64IM) -/

/-- Genuinely branching Speculative-Load-Hardened (SLH) RV64IM array lookup:
    - `x10` = public base `IN_BASE`
    - `x11` = public array length `len` (`0 ≤ len ≤ 2048`, **including `len = 0`**!)
    - `x12` = public index `idx` (may be in-bounds or out-of-bounds)
    - `x1`  = return address `HALT_ADDR`
    - `x6`  = explicit SLH misspeculation predicate mask register (`allOnes`
      when execution agrees with branch conditions; `0` upon misspeculation!)
    - `x13..x31` and all memory outside `[IN_BASE, IN_BASE + 8 * len)` may hold
      arbitrary secrets.

    Contains an actual conditional branch `BGEU x12, x11, +40` at `CODE_BASE + 4`,
    updates predicate mask `x6` along BOTH the fall-through (in-bounds) and
    taken (out-of-bounds) paths, masks the transient load address with `x6`
    (`addr & x6`, collapsing to null `0#64` on misspeculation so ZERO OOB load
    can ever occur, even when `len = 0`!), and masks the loaded value with `x6`. -/
def slhRoutineInstrs : List Instr :=
  [ .ADDI .x6  .x0  0xfff#12   -- +0  (k=0):  x6 := allOnes (initial SLH predicate mask)
  , .BGEU .x12 .x11 40#13      -- +4  (k=1):  if idx ≥ len (incl. len=0), branch to +44 (OOB path)
  -- In-bounds path (architectural iff idx < len; transient if BGEU mispredicted not-taken)
  , .SLTU .x5  .x12 .x11       -- +8  (k=2):  x5 := if idx < len then 1 else 0
  , .SUB  .x5  .x0  .x5        -- +12 (k=3):  x5 := if idx < len then allOnes else 0
  , .AND  .x6  .x6  .x5        -- +16 (k=4):  x6 := x6 & x5 (SLH predicate mask update!)
  , .SLLI .x5  .x12 3#6        -- +20 (k=5):  x5 := idx * 8
  , .ADD  .x5  .x10 .x5        -- +24 (k=6):  x5 := IN_BASE + idx * 8
  , .AND  .x5  .x5  .x6        -- +28 (k=7):  x5 := addr & x6 (0#64 on misspeculation -> ZERO OOB!)
  , .LD   .x7  .x5  0#12       -- +32 (k=8):  if idx < len: public load; if misspec: null fault -> squash!
  , .AND  .x10 .x7  .x6        -- +36 (k=9):  x10 := val & x6
  , .JALR .x0  .x1  0#12       -- +40 (k=10): return to HALT_ADDR
  -- Out-of-bounds path (architectural iff idx ≥ len; transient if BGEU mispredicted taken)
  , .SLTU .x5  .x12 .x11       -- +44 (k=11): x5 := if idx < len then 1 else 0
  , .XORI .x5  .x5  1#12       -- +48 (k=12): x5 := if idx ≥ len then 1 else 0
  , .SUB  .x5  .x0  .x5        -- +52 (k=13): x5 := if idx ≥ len then allOnes else 0
  , .AND  .x6  .x6  .x5        -- +56 (k=14): x6 := x6 & x5 (SLH predicate mask update on taken path!)
  , .ADD  .x10 .x0  .x0        -- +60 (k=15): x10 := 0
  , .JALR .x0  .x1  0#12       -- +64 (k=16): return to HALT_ADDR
  ]

/-- Encoded raw 32-bit RV64IM machine words of the branching SLH routine. -/
def slhRoutineWords : List InstWord :=
  slhRoutineInstrs.map encode

/-- Build an initial RV64IM state for `slhRoutineWords` with public inputs
    `(len, idx)` and arbitrary secret registers `secretRegs` and memory `mem`. -/
def initSlhState (len idx : U64) (secretRegs : Reg → Word) (mem : Word → BitVec 8) :
    MachineState :=
  { regs := fun r =>
      match r with
      | .x1  => HALT_ADDR
      | .x10 => IN_BASE
      | .x11 => len
      | .x12 => idx
      | _    => secretRegs r
    mem  := mem
    code := loadWords CODE_BASE slhRoutineWords
    pc   := CODE_BASE
    cost := CostVec.zero }

private theorem slh_code_at (k : Nat) (hk : k < 17) :
    loadWords CODE_BASE slhRoutineWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
      some (encode slhRoutineInstrs[k]) := by
  simpa [slhRoutineWords] using
    loadWords_map_encode CODE_BASE slhRoutineInstrs k hk (by omega)

private theorem slh_code_halt :
    loadWords CODE_BASE slhRoutineWords HALT_ADDR = none := by
  have hsub : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
  simp [loadWords, hsub, slhRoutineWords, slhRoutineInstrs]

private theorem slh_inbounds_addr_valid (len idx : U64)
    (hlenMax : len.toNat ≤ 2048) (hlt : BitVec.ult idx len = true) :
    isValidAlignedAddr (IN_BASE + (idx <<< 3)) 8 = true ∧
    ∀ j : Nat, j < 8 → inPublicArray len.toNat (IN_BASE + (idx <<< 3) + BitVec.ofNat 64 j) = true := by
  have hidxLt : idx.toNat < len.toNat := by
    simpa [BitVec.ult_iff_toNat_lt] using hlt
  have hshift : (idx <<< 3).toNat = 8 * idx.toNat := by
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : idx.toNat * 2 ^ 3 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  have haddrNat : (IN_BASE + (idx <<< 3)).toNat = IN_BASE.toNat + 8 * idx.toNat := by
    rw [BitVec.toNat_add, hshift]
    have hbase : IN_BASE.toNat = 0x40000000 := rfl
    omega
  refine ⟨?_, ?_⟩
  · rw [isValidAlignedAddr_eq_true, haddrNat]
    have hrb : RAM_BASE.toNat = 0x40000000 := rfl
    have hre : RAM_END.toNat = 0x40010000 := rfl
    have hib : IN_BASE.toNat = 0x40000000 := rfl
    omega
  · intro j hj
    unfold inPublicArray
    rw [decide_eq_true_eq, BitVec.toNat_add, haddrNat, BitVec.toNat_ofNat]
    have hib : IN_BASE.toNat = 0x40000000 := rfl
    have hjmod : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
    rw [hjmod]
    have hnoWrap : (IN_BASE.toNat + 8 * idx.toNat + j) % 2 ^ 64 =
        IN_BASE.toNat + 8 * idx.toNat + j := Nat.mod_eq_of_lt (by omega)
    rw [hnoWrap]
    omega

private theorem readDword_pubMemAgrees {len : Nat} {m1 m2 : Word → BitVec 8} {addr : Word}
    (hpub : PubMemAgrees len m1 m2)
    (hin : ∀ j : Nat, j < 8 → inPublicArray len (addr + BitVec.ofNat 64 j) = true) :
    readDword m1 addr = readDword m2 addr := by
  have h0 : m1 addr = m2 addr := by
    have := hpub _ (hin 0 (by omega))
    simpa using this
  have h1 : m1 (addr + 1#64) = m2 (addr + 1#64) := hpub _ (hin 1 (by omega))
  have h2 : m1 (addr + 2#64) = m2 (addr + 2#64) := hpub _ (hin 2 (by omega))
  have h3 : m1 (addr + 3#64) = m2 (addr + 3#64) := hpub _ (hin 3 (by omega))
  have h4 : m1 (addr + 4#64) = m2 (addr + 4#64) := hpub _ (hin 4 (by omega))
  have h5 : m1 (addr + 5#64) = m2 (addr + 5#64) := hpub _ (hin 5 (by omega))
  have h6 : m1 (addr + 6#64) = m2 (addr + 6#64) := hpub _ (hin 6 (by omega))
  have h7 : m1 (addr + 7#64) = m2 (addr + 7#64) := hpub _ (hin 7 (by omega))
  unfold readDword
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem step_LD_invalid (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (hbad : isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = false) :
    step s = none := by
  rw [step_encode s (.LD rd rs1 imm) h trivial]
  simp [execInstr, hbad]

/-- Architectural lockstep bisimulation invariant covering ALL 18 reachable PCs
    of `slhRoutineWords` (`CODE_BASE + 0, +4, ..., +64, HALT_ADDR`), valid along
    both architectural AND mispredicted paths (and inside saved checkpoints!). -/
private def SlhArchBisim (len idx : U64) (s1 s2 : MachineState) : Prop :=
  s1.code = loadWords CODE_BASE slhRoutineWords ∧
  s2.code = loadWords CODE_BASE slhRoutineWords ∧
  PubMemAgrees len.toNat s1.mem s2.mem ∧
  s1.getReg .x1 = HALT_ADDR ∧ s2.getReg .x1 = HALT_ADDR ∧
  s1.getReg .x11 = len ∧ s2.getReg .x11 = len ∧
  s1.getReg .x12 = idx ∧ s2.getReg .x12 = idx ∧
  let cond    : U64 := if BitVec.ult idx len then 1#64 else 0#64
  let inMask  : U64 := 0#64 - cond
  let oobCond : U64 := cond ^^^ 1#64
  let oobMask : U64 := 0#64 - oobCond
  let rawAddr : U64 := IN_BASE + (idx <<< 3)
  let mAddr   : U64 := rawAddr &&& inMask
  ( -- k=0: +0 ADDI x6, x0, -1
    (s1.pc = CODE_BASE ∧ s2.pc = CODE_BASE ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE)
    -- k=1: +4 BGEU x12, x11, +40
  ∨ (s1.pc = CODE_BASE + 4#64 ∧ s2.pc = CODE_BASE + 4#64 ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64)
    -- k=2: +8 SLTU x5, x12, x11
  ∨ (s1.pc = CODE_BASE + 8#64 ∧ s2.pc = CODE_BASE + 8#64 ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64)
    -- k=3: +12 SUB x5, x0, x5
  ∨ (s1.pc = CODE_BASE + 12#64 ∧ s2.pc = CODE_BASE + 12#64 ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64 ∧
     s1.getReg .x5 = cond ∧ s2.getReg .x5 = cond)
    -- k=4: +16 AND x6, x6, x5
  ∨ (s1.pc = CODE_BASE + 16#64 ∧ s2.pc = CODE_BASE + 16#64 ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64 ∧
     s1.getReg .x5 = inMask ∧ s2.getReg .x5 = inMask)
    -- k=5: +20 SLLI x5, x12, 3
  ∨ (s1.pc = CODE_BASE + 20#64 ∧ s2.pc = CODE_BASE + 20#64 ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE ∧
     s1.getReg .x6 = inMask ∧ s2.getReg .x6 = inMask)
    -- k=6: +24 ADD x5, x10, x5
  ∨ (s1.pc = CODE_BASE + 24#64 ∧ s2.pc = CODE_BASE + 24#64 ∧
     s1.getReg .x10 = IN_BASE ∧ s2.getReg .x10 = IN_BASE ∧
     s1.getReg .x6 = inMask ∧ s2.getReg .x6 = inMask ∧
     s1.getReg .x5 = (idx <<< 3) ∧ s2.getReg .x5 = (idx <<< 3))
    -- k=7: +28 AND x5, x5, x6
  ∨ (s1.pc = CODE_BASE + 28#64 ∧ s2.pc = CODE_BASE + 28#64 ∧
     s1.getReg .x6 = inMask ∧ s2.getReg .x6 = inMask ∧
     s1.getReg .x5 = rawAddr ∧ s2.getReg .x5 = rawAddr)
    -- k=8: +32 LD x7, 0(x5)
  ∨ (s1.pc = CODE_BASE + 32#64 ∧ s2.pc = CODE_BASE + 32#64 ∧
     s1.getReg .x6 = inMask ∧ s2.getReg .x6 = inMask ∧
     s1.getReg .x5 = mAddr ∧ s2.getReg .x5 = mAddr)
    -- k=9: +36 AND x10, x7, x6  (reachable ONLY when idx < len!)
  ∨ (s1.pc = CODE_BASE + 36#64 ∧ s2.pc = CODE_BASE + 36#64 ∧
     s1.getReg .x6 = inMask ∧ s2.getReg .x6 = inMask ∧
     s1.getReg .x7 = s2.getReg .x7)
    -- k=10: +40 JALR x0, x1, 0
  ∨ (s1.pc = CODE_BASE + 40#64 ∧ s2.pc = CODE_BASE + 40#64 ∧
     s1.getReg .x10 = s2.getReg .x10)
    -- k=11: +44 SLTU x5, x12, x11
  ∨ (s1.pc = CODE_BASE + 44#64 ∧ s2.pc = CODE_BASE + 44#64 ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64)
    -- k=12: +48 XORI x5, x5, 1
  ∨ (s1.pc = CODE_BASE + 48#64 ∧ s2.pc = CODE_BASE + 48#64 ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64 ∧
     s1.getReg .x5 = cond ∧ s2.getReg .x5 = cond)
    -- k=13: +52 SUB x5, x0, x5
  ∨ (s1.pc = CODE_BASE + 52#64 ∧ s2.pc = CODE_BASE + 52#64 ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64 ∧
     s1.getReg .x5 = oobCond ∧ s2.getReg .x5 = oobCond)
    -- k=14: +56 AND x6, x6, x5
  ∨ (s1.pc = CODE_BASE + 56#64 ∧ s2.pc = CODE_BASE + 56#64 ∧
     s1.getReg .x6 = BitVec.allOnes 64 ∧ s2.getReg .x6 = BitVec.allOnes 64 ∧
     s1.getReg .x5 = oobMask ∧ s2.getReg .x5 = oobMask)
    -- k=15: +60 ADD x10, x0, x0
  ∨ (s1.pc = CODE_BASE + 60#64 ∧ s2.pc = CODE_BASE + 60#64 ∧
     s1.getReg .x6 = oobMask ∧ s2.getReg .x6 = oobMask)
    -- k=16: +64 JALR x0, x1, 0
  ∨ (s1.pc = CODE_BASE + 64#64 ∧ s2.pc = CODE_BASE + 64#64 ∧
     s1.getReg .x10 = 0#64 ∧ s2.getReg .x10 = 0#64)
    -- Halted at HALT_ADDR
  ∨ (s1.pc = HALT_ADDR ∧ s2.pc = HALT_ADDR ∧
     s1.getReg .x10 = s2.getReg .x10) )

/-- Lockstep bisimulation on speculative checkpoint stacks (supporting arbitrary
    active checkpoints `checkpoints ≠ []`!). -/
private def SlhCheckpointsBisim (len idx : U64) : List SpecCheckpoint → List SpecCheckpoint → Prop
  | [], [] => True
  | cp1 :: r1, cp2 :: r2 =>
    cp1.remaining = cp2.remaining ∧
    SlhArchBisim len idx cp1.savedArch cp2.savedArch ∧
    SlhCheckpointsBisim len idx r1 r2
  | _, _ => False

/-- Full speculative state bisimulation invariant for branching SLH. -/
private def SlhSpecBisim (len idx : U64) (st1 st2 : SpecState) : Prop :=
  st1.trace = st2.trace ∧
  SlhArchBisim len idx st1.arch st2.arch ∧
  SlhCheckpointsBisim len idx st1.checkpoints st2.checkpoints

private theorem slhArchBisim_pc_eq {len idx : U64} {s1 s2 : MachineState}
    (hb : SlhArchBisim len idx s1 s2) :
    s1.pc = s2.pc ∧ (s1.pc = HALT_ADDR → s1.getReg .x10 = s2.getReg .x10) := by
  rcases hb with ⟨_, _, _, _, _, _, _, _, _, hc⟩
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun hp => absurd (h.1.symm.trans hp) (by decide)⟩
  · exact ⟨h.1.trans h.2.1.symm, fun _ => h.2.2⟩

/-- Core single-instruction lockstep classification for `SlhArchBisim`:
    at every PC of `slhRoutineWords`, either:
    1. Both halt (`code pc = none`), OR
    2. Both fetch and decode the EXACT SAME non-branch instruction `i` with
       IDENTICAL `instrLeakage` and either both fault (`step = none`, e.g. null
       masked `LD` on misspeculation!) or both step to `SlhArchBisim` states, OR
    3. Both are at `BGEU` (`CODE_BASE + 4`) with IDENTICAL true architectural
       successor AND valid PHT speculative targets (`+8` or `+44`) preserving
       `SlhArchBisim`! -/
private theorem slh_arch_step_classify {len idx : U64}
    (hlenMax : len.toNat ≤ 2048) {s1 s2 : MachineState}
    (hb : SlhArchBisim len idx s1 s2) :
    (s1.code s1.pc = none ∧ s2.code s2.pc = none) ∨
    (∃ w i,
      s1.code s1.pc = some w ∧ s2.code s2.pc = some w ∧
      decode w = some i ∧ isCondBranch i = false ∧
      instrLeakage s1 i = instrLeakage s2 i ∧
      ((step s1 = none ∧ step s2 = none) ∨
       (∃ s1' s2', step s1 = some s1' ∧ step s2 = some s2' ∧ SlhArchBisim len idx s1' s2'))) ∨
    (∃ w i,
      s1.code s1.pc = some w ∧ s2.code s2.pc = some w ∧
      decode w = some i ∧ isCondBranch i = true ∧
      s1.pc = s2.pc ∧
      (∃ n1 n2, step s1 = some n1 ∧ step s2 = some n2 ∧ SlhArchBisim len idx n1 n2) ∧
      (∀ target, isValidBranchSpecTarget s1.pc i target = true →
        SlhArchBisim len idx (s1.setPC target) (s2.setPC target))) := by
  rcases hb with ⟨hcode1, hcode2, hpub, hx1_1, hx1_2, hx11_1, hx11_2, hx12_1, hx12_2, hc⟩
  have hfetch : ∀ (k : Nat) (hk : k < 17) (s : MachineState),
      s.code = loadWords CODE_BASE slhRoutineWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
      s.code s.pc = some (encode slhRoutineInstrs[k]) := fun k hk s hcd hpc => by
    rw [hcd, hpc]; exact slh_code_at k hk
  have hsextM1 : BitVec.signExtend 64 (0xfff#12) = BitVec.allOnes 64 := by decide
  have hsext0  : BitVec.signExtend 64 (0#12) = 0#64 := by decide
  have hsext1  : BitVec.signExtend 64 (1#12) = 1#64 := by decide
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have halH : isAlignedPC HALT_ADDR = true := by decide
  rcases hc with
    c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16 | c17
  · -- k=0 (+0): ADDI x6, x0, -1
    rcases c0 with ⟨hpc1, hpc2, hx10_1, hx10_2⟩
    have hf1 := hfetch 0 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 0 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_zero] at hf1 hf2
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_ADDI s1 .x6 .x0 0xfff#12 hf1, step_ADDI s2 .x6 .x0 0xfff#12 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inl ⟨by simp [hpc1], by simp [hpc2], by simp [hx10_1], by simp [hx10_2],
      by simp [hsextM1], by simp [hsextM1]⟩)
  · -- k=1 (+4): BGEU x12, x11, +40  (GENUINE CONDITIONAL BRANCH!)
    rcases c1 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2⟩
    have hf1 := hfetch 1 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 1 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have hv40 : (40#13 : BitVec 13).toNat % 2 = 0 := by decide
    have htgt44 : CODE_BASE + 4#64 + BitVec.signExtend 64 40#13 = CODE_BASE + 44#64 := by decide
    have hft8   : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
    have hal44  : isAlignedPC (CODE_BASE + 44#64) = true := by decide
    have hst1 := step_BGEU s1 .x12 .x11 40#13 hf1 hv40 (fun _ => by rw [hpc1, htgt44]; exact hal44)
    have hst2 := step_BGEU s2 .x12 .x11 40#13 hf2 hv40 (fun _ => by rw [hpc2, htgt44]; exact hal44)
    refine Or.inr (Or.inr ⟨_, _, hf1, hf2, decode_encode _ hv40, rfl, hpc1.trans hpc2.symm,
      ⟨_, _, hst1, hst2, ?_⟩, ?_⟩)
    · -- True architectural successor preserves SlhArchBisim
      refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
      by_cases hlt : BitVec.ult idx len = true
      · -- Architecturally NOT taken -> +8 (k=2)
        have hpc1' : (if !BitVec.ult (s1.getReg .x12) (s1.getReg .x11)
            then s1.pc + BitVec.signExtend 64 40#13 else s1.pc + 4#64) = CODE_BASE + 8#64 := by
          rw [hx12_1, hx11_1, hlt, hpc1]; simp [hft8]
        have hpc2' : (if !BitVec.ult (s2.getReg .x12) (s2.getReg .x11)
            then s2.pc + BitVec.signExtend 64 40#13 else s2.pc + 4#64) = CODE_BASE + 8#64 := by
          rw [hx12_2, hx11_2, hlt, hpc2]; simp [hft8]
        exact Or.inr (Or.inr (Or.inl ⟨by simp only [MachineState.addCost, MachineState.setPC, hpc1'],
          by simp only [MachineState.addCost, MachineState.setPC, hpc2'],
          by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2]⟩))
      · -- Architecturally TAKEN -> +44 (k=11)
        have hltF : BitVec.ult idx len = false := Bool.eq_false_iff.mpr hlt
        have hpc1' : (if !BitVec.ult (s1.getReg .x12) (s1.getReg .x11)
            then s1.pc + BitVec.signExtend 64 40#13 else s1.pc + 4#64) = CODE_BASE + 44#64 := by
          rw [hx12_1, hx11_1, hltF, hpc1]; simpa using htgt44
        have hpc2' : (if !BitVec.ult (s2.getReg .x12) (s2.getReg .x11)
            then s2.pc + BitVec.signExtend 64 40#13 else s2.pc + 4#64) = CODE_BASE + 44#64 := by
          rw [hx12_2, hx11_2, hltF, hpc2]; simpa using htgt44
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by simp only [MachineState.addCost, MachineState.setPC, hpc1'],
            by simp only [MachineState.addCost, MachineState.setPC, hpc2'],
            by simp [hx6_1], by simp [hx6_2]⟩)))))))))))
    · -- Both valid PHT speculation targets (+8 and +44) preserve SlhArchBisim!
      intro target htgt
      unfold isValidBranchSpecTarget condBranchTakenTarget at htgt
      simp only [hpc1, hft8, htgt44, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htgt
      refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
      rcases htgt.2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp,
          by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨by simp, by simp, by simp [hx6_1], by simp [hx6_2]⟩)))))))))))
  · -- k=2 (+8): SLTU x5, x12, x11
    rcases c2 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2⟩
    have hf1 := hfetch 2 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 2 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h84 : CODE_BASE + 8#64 + 4#64 = CODE_BASE + 12#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_SLTU s1 .x5 .x12 .x11 hf1, step_SLTU s2 .x5 .x12 .x11 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h84], by simp [hpc2, h84],
      by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2],
      by simp [hx12_1, hx11_1], by simp [hx12_2, hx11_2]⟩)))
  · -- k=3 (+12): SUB x5, x0, x5
    rcases c3 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 3 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 3 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_SUB s1 .x5 .x0 .x5 hf1, step_SUB s2 .x5 .x0 .x5 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h124], by simp [hpc2, h124],
      by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2],
      by simp [hx5_1], by simp [hx5_2]⟩))))
  · -- k=4 (+16): AND x6, x6, x5
    rcases c4 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 4 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 4 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h164 : CODE_BASE + 16#64 + 4#64 = CODE_BASE + 20#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_AND s1 .x6 .x6 .x5 hf1, step_AND s2 .x6 .x6 .x5 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h164], by simp [hpc2, h164],
      by simp [hx10_1], by simp [hx10_2],
      by rw [MachineState.getReg_addCost, MachineState.getReg_setPC,
        MachineState.getReg_setReg_same _ _ _ (by decide), hx6_1, BitVec.allOnes_and, hx5_1],
      by rw [MachineState.getReg_addCost, MachineState.getReg_setPC,
        MachineState.getReg_setReg_same _ _ _ (by decide), hx6_2, BitVec.allOnes_and, hx5_2]⟩)))))
  · -- k=5 (+20): SLLI x5, x12, 3
    rcases c5 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2⟩
    have hf1 := hfetch 5 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 5 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h204 : CODE_BASE + 20#64 + 4#64 = CODE_BASE + 24#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_SLLI s1 .x5 .x12 3#6 hf1, step_SLLI s2 .x5 .x12 3#6 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h204], by simp [hpc2, h204],
      by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2],
      by simp [hx12_1], by simp [hx12_2]⟩))))))
  · -- k=6 (+24): ADD x5, x10, x5
    rcases c6 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 6 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 6 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h244 : CODE_BASE + 24#64 + 4#64 = CODE_BASE + 28#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_ADD s1 .x5 .x10 .x5 hf1, step_ADD s2 .x5 .x10 .x5 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h244], by simp [hpc2, h244],
      by simp [hx6_1], by simp [hx6_2],
      by simp [hx10_1, hx5_1], by simp [hx10_2, hx5_2]⟩)))))))
  · -- k=7 (+28): AND x5, x5, x6  (SLH TRANSIENT LOAD ADDRESS MASKING!)
    rcases c7 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 7 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 7 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h284 : CODE_BASE + 28#64 + 4#64 = CODE_BASE + 32#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_AND s1 .x5 .x5 .x6 hf1, step_AND s2 .x5 .x5 .x6 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h284],
      by simp [hpc2, h284], by simp [hx6_1], by simp [hx6_2],
      by simp [hx5_1, hx6_1], by simp [hx5_2, hx6_2]⟩))))))))
  · -- k=8 (+32): LD x7, 0(x5)  (PUBLIC LOAD IF idx < len; NULL-MASKED 0#64 FAULT IF idx ≥ len / len = 0!)
    rcases c8 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 8 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 8 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h324 : CODE_BASE + 32#64 + 4#64 = CODE_BASE + 36#64 := by decide
    have hleak : instrLeakage s1 (.LD .x7 .x5 0#12) = instrLeakage s2 (.LD .x7 .x5 0#12) := by
      simp [instrLeakage, instrMemAddr, hpc1, hpc2, hx5_1, hx5_2]
    by_cases hlt : BitVec.ult idx len = true
    · -- In-bounds (implies len ≥ 1 and addr is strictly public!)
      have hmask : (0#64 : U64) - 1#64 = BitVec.allOnes 64 := by decide
      have hmAddrEq : (IN_BASE + (idx <<< 3)) &&& (0#64 - if BitVec.ult idx len then 1#64 else 0#64) =
          IN_BASE + (idx <<< 3) := by
        rw [hlt]; simp only [↓reduceIte, hmask]; exact BitVec.and_allOnes
      have ⟨hval, haddrPub⟩ := slh_inbounds_addr_valid len idx hlenMax hlt
      have hv1 : isValidAlignedAddr (s1.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx5_1, hmAddrEq, hsext0, BitVec.add_zero]; exact hval
      have hv2 : isValidAlignedAddr (s2.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx5_2, hmAddrEq, hsext0, BitVec.add_zero]; exact hval
      have hreadEq : readDword s1.mem (IN_BASE + (idx <<< 3)) =
          readDword s2.mem (IN_BASE + (idx <<< 3)) :=
        readDword_pubMemAgrees hpub haddrPub
      refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl, hleak,
        Or.inr ⟨_, _, step_LD s1 .x7 .x5 0#12 hf1 hv1, step_LD s2 .x7 .x5 0#12 hf2 hv2, ?_⟩⟩)
      refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp [hpc1, h324], by simp [hpc2, h324], by simp [hx6_1], by simp [hx6_2],
         by rw [MachineState.getReg_addCost, MachineState.getReg_setPC,
           MachineState.getReg_setReg_same _ _ _ (by decide),
           MachineState.getReg_addCost, MachineState.getReg_setPC,
           MachineState.getReg_setReg_same _ _ _ (by decide),
           hx5_1, hx5_2, hmAddrEq, hsext0, BitVec.add_zero, hreadEq]⟩)))))))))
    · -- Out-of-bounds (INCLUDING len = 0!): x5 = 0#64 -> NULL fault -> ZERO OOB load!
      have hltF : BitVec.ult idx len = false := Bool.eq_false_iff.mpr hlt
      have hmAddr0 : (IN_BASE + (idx <<< 3)) &&& (0#64 - if BitVec.ult idx len then 1#64 else 0#64) = 0#64 := by
        simp [hltF]
      have hb1 : isValidAlignedAddrIn s1.ramEnd (s1.getReg .x5 + BitVec.signExtend 64 0#12) 8 = false := by
        rw [hx5_1, hmAddr0, hsext0, BitVec.add_zero]; exact isValidAlignedAddrIn_zero_false s1.ramEnd 8
      have hb2 : isValidAlignedAddrIn s2.ramEnd (s2.getReg .x5 + BitVec.signExtend 64 0#12) 8 = false := by
        rw [hx5_2, hmAddr0, hsext0, BitVec.add_zero]; exact isValidAlignedAddrIn_zero_false s2.ramEnd 8
      exact Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl, hleak,
        Or.inl ⟨step_LD_invalid s1 .x7 .x5 0#12 hf1 hb1, step_LD_invalid s2 .x7 .x5 0#12 hf2 hb2⟩⟩)
  · -- k=9 (+36): AND x10, x7, x6
    rcases c9 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx7Eq⟩
    have hf1 := hfetch 9 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 9 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h364 : CODE_BASE + 36#64 + 4#64 = CODE_BASE + 40#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_AND s1 .x10 .x7 .x6 hf1, step_AND s2 .x10 .x7 .x6 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [hpc1, h364], by simp [hpc2, h364], by simp [hx7Eq, hx6_1, hx6_2]⟩))))))))))
  · -- k=10 (+40): JALR x0, x1, 0
    rcases c10 with ⟨hpc1, hpc2, hx10Eq⟩
    have hf1 := hfetch 10 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 10 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have ha1 : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hx1_1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
    have ha2 : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hx1_2, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_JALR s1 .x0 .x1 0#12 hf1 ha1, step_JALR s2 .x0 .x1 0#12 hf2 ha2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simp [hx1_1, hsext0, hHaltAnd], by simp [hx1_2, hsext0, hHaltAnd], by simp [hx10Eq]⟩))))))))))))))))
  · -- k=11 (+44): SLTU x5, x12, x11
    rcases c11 with ⟨hpc1, hpc2, hx6_1, hx6_2⟩
    have hf1 := hfetch 11 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 11 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h444 : CODE_BASE + 44#64 + 4#64 = CODE_BASE + 48#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_SLTU s1 .x5 .x12 .x11 hf1, step_SLTU s2 .x5 .x12 .x11 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by simp [hpc1, h444], by simp [hpc2, h444], by simp [hx6_1], by simp [hx6_2],
        by simp [hx12_1, hx11_1], by simp [hx12_2, hx11_2]⟩))))))))))))
  · -- k=12 (+48): XORI x5, x5, 1
    rcases c12 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 12 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 12 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h484 : CODE_BASE + 48#64 + 4#64 = CODE_BASE + 52#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_XORI s1 .x5 .x5 1#12 hf1, step_XORI s2 .x5 .x5 1#12 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by simp [hpc1, h484], by simp [hpc2, h484], by simp [hx6_1], by simp [hx6_2],
        by simp [hx5_1, hsext1], by simp [hx5_2, hsext1]⟩)))))))))))))
  · -- k=13 (+52): SUB x5, x0, x5
    rcases c13 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 13 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 13 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h524 : CODE_BASE + 52#64 + 4#64 = CODE_BASE + 56#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_SUB s1 .x5 .x0 .x5 hf1, step_SUB s2 .x5 .x0 .x5 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by simp [hpc1, h524], by simp [hpc2, h524], by simp [hx6_1], by simp [hx6_2],
        by simp [hx5_1], by simp [hx5_2]⟩))))))))))))))
  · -- k=14 (+56): AND x6, x6, x5
    rcases c14 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx5_1, hx5_2⟩
    have hf1 := hfetch 14 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 14 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h564 : CODE_BASE + 56#64 + 4#64 = CODE_BASE + 60#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_AND s1 .x6 .x6 .x5 hf1, step_AND s2 .x6 .x6 .x5 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by simp [hpc1, h564], by simp [hpc2, h564],
        by rw [MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ _ _ (by decide), hx6_1, BitVec.allOnes_and, hx5_1],
        by rw [MachineState.getReg_addCost, MachineState.getReg_setPC,
          MachineState.getReg_setReg_same _ _ _ (by decide), hx6_2, BitVec.allOnes_and, hx5_2]⟩)))))))))))))))
  · -- k=15 (+60): ADD x10, x0, x0
    rcases c15 with ⟨hpc1, hpc2, _, _⟩
    have hf1 := hfetch 15 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 15 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have h604 : CODE_BASE + 60#64 + 4#64 = CODE_BASE + 64#64 := by decide
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_ADD s1 .x10 .x0 .x0 hf1, step_ADD s2 .x10 .x0 .x0 hf2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by simp [hpc1, h604], by simp [hpc2, h604], by simp, by simp⟩))))))))))))))))
  · -- k=16 (+64): JALR x0, x1, 0
    rcases c16 with ⟨hpc1, hpc2, hx10_1, hx10_2⟩
    have hf1 := hfetch 16 (by omega) s1 hcode1 (by simpa using hpc1)
    have hf2 := hfetch 16 (by omega) s2 hcode2 (by simpa using hpc2)
    dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
    have ha1 : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hx1_1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
    have ha2 : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hx1_2, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
    refine Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
      by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
      Or.inr ⟨_, _, step_JALR s1 .x0 .x1 0#12 hf1 ha1, step_JALR s2 .x0 .x1 0#12 hf2 ha2, ?_⟩⟩)
    refine ⟨by simp [hcode1], by simp [hcode2], hpub, by simp [hx1_1], by simp [hx1_2],
      by simp [hx11_1], by simp [hx11_2], by simp [hx12_1], by simp [hx12_2], ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by simp [hx1_1, hsext0, hHaltAnd], by simp [hx1_2, hsext0, hHaltAnd],
         by simp [hx10_1, hx10_2]⟩))))))))))))))))
  · -- Halted at HALT_ADDR
    rcases c17 with ⟨hpc1, hpc2, _⟩
    exact Or.inl ⟨by rw [hcode1, hpc1]; exact slh_code_halt,
                  by rw [hcode2, hpc2]; exact slh_code_halt⟩

/-- Single speculative-step bisimulation preservation for branching SLH across
    ALL directives (including genuine `.speculateBranch` misprediction in either
    direction, nested checkpoints, budget-exhaustion rollback, and transient
    null-load faults). -/
private theorem slh_spec_bisim_step {len idx : U64}
    (hlenMax : len.toNat ≤ 2048) {st1 st2 : SpecState}
    (hb : SlhSpecBisim len idx st1 st2) (d : SpecDirective) :
    (specStep st1 d = none ∧ specStep st2 d = none) ∨
    (∃ st1' st2', specStep st1 d = some st1' ∧ specStep st2 d = some st2' ∧
      SlhSpecBisim len idx st1' st2') := by
  rcases hb with ⟨htr, harch, hcps⟩
  cases hcp1 : st1.checkpoints with
  | nil =>
    cases hcp2 : st2.checkpoints with
    | cons _ _ => rw [hcp1, hcp2] at hcps; cases hcps
    | nil =>
      cases d with
      | rollback =>
        exact Or.inr ⟨st1, st2, by simp [specStep, hcp1], by simp [specStep, hcp2],
          ⟨htr, harch, by rw [hcp1, hcp2]; trivial⟩⟩
      | stepNormal =>
        rcases slh_arch_step_classify hlenMax harch with
          ⟨hn1, hn2⟩ |
          ⟨w, i, hf1, hf2, hdec, _, hleak, hstep⟩ |
          ⟨w, i, hf1, hf2, hdec, _, hpcEq, ⟨n1, n2, hs1, hs2, hnb⟩, _⟩
        · exact Or.inl ⟨by simp [specStep, hcp1, hn1], by simp [specStep, hcp2, hn2]⟩
        · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
          · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hs1],
                          by simp [specStep, hcp2, hf2, hdec, hs2]⟩
          · exact Or.inr
              ⟨{ arch := s1', checkpoints := [], trace := st1.trace ++ instrLeakage st1.arch i },
               { arch := s2', checkpoints := [], trace := st2.trace ++ instrLeakage st2.arch i },
               by simp [specStep, hcp1, hf1, hdec, hs1],
               by simp [specStep, hcp2, hf2, hdec, hs2],
               ⟨by rw [htr, hleak], hb', trivial⟩⟩
        · have hleak : instrLeakage st1.arch i = instrLeakage st2.arch i := by
            cases i <;> simp [isCondBranch] at * <;>
              simp [instrLeakage, instrMemAddr, instrDivOperands, hpcEq]
          exact Or.inr
            ⟨{ arch := n1, checkpoints := [], trace := st1.trace ++ instrLeakage st1.arch i },
             { arch := n2, checkpoints := [], trace := st2.trace ++ instrLeakage st2.arch i },
             by simp [specStep, hcp1, hf1, hdec, hs1],
             by simp [specStep, hcp2, hf2, hdec, hs2],
             ⟨by rw [htr, hleak], hnb, trivial⟩⟩
      | speculateBranch target depth =>
        rcases slh_arch_step_classify hlenMax harch with
          ⟨hn1, hn2⟩ |
          ⟨w, i, hf1, hf2, hdec, hnb, hleak, hstep⟩ |
          ⟨w, i, hf1, hf2, hdec, hbr, hpcEq, ⟨n1, n2, hs1, hs2, hnb⟩, hspecTgt⟩
        · exact Or.inl ⟨by simp [specStep, hcp1, hn1], by simp [specStep, hcp2, hn2]⟩
        · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
          · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hnb, hs1],
                          by simp [specStep, hcp2, hf2, hdec, hnb, hs2]⟩
          · exact Or.inr
              ⟨{ arch := s1', checkpoints := [], trace := st1.trace ++ instrLeakage st1.arch i },
               { arch := s2', checkpoints := [], trace := st2.trace ++ instrLeakage st2.arch i },
               by simp [specStep, hcp1, hf1, hdec, hnb, hs1],
               by simp [specStep, hcp2, hf2, hdec, hnb, hs2],
               ⟨by rw [htr, hleak], hb', trivial⟩⟩
        · by_cases hvt : isValidBranchSpecTarget st1.arch.pc i target = true
          · have hvt2 : isValidBranchSpecTarget st2.arch.pc i target = true := by
              rw [← hpcEq]; exact hvt
            exact Or.inr
              ⟨{ arch := st1.arch.setPC target
                 checkpoints := [{ savedArch := n1, remaining := depth }]
                 trace := st1.trace ++ [.pcObs st1.arch.pc] },
               { arch := st2.arch.setPC target
                 checkpoints := [{ savedArch := n2, remaining := depth }]
                 trace := st2.trace ++ [.pcObs st2.arch.pc] },
               by simp [specStep, hcp1, hf1, hdec, hbr, hvt, hs1],
               by simp [specStep, hcp2, hf2, hdec, hbr, hvt2, hs2],
               ⟨by rw [htr, hpcEq], hspecTgt target hvt, ⟨rfl, hnb, trivial⟩⟩⟩
          · have hvtF : isValidBranchSpecTarget st1.arch.pc i target = false :=
              Bool.eq_false_iff.mpr hvt
            have hvtF2 : isValidBranchSpecTarget st2.arch.pc i target = false := by
              rw [← hpcEq]; exact hvtF
            exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hbr, hvtF],
                          by simp [specStep, hcp2, hf2, hdec, hbr, hvtF2]⟩
  | cons cp1 r1 =>
    cases hcp2 : st2.checkpoints with
    | nil => rw [hcp1, hcp2] at hcps; cases hcps
    | cons cp2 r2 =>
      rw [hcp1, hcp2] at hcps
      rcases hcps with ⟨hremEq, hsavedB, hrB⟩
      by_cases hzero : cp1.remaining = 0
      · have hzero2 : cp2.remaining = 0 := by omega
        exact Or.inr
          ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
           { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
           by simp [specStep, hcp1, hzero],
           by simp [specStep, hcp2, hzero2],
           ⟨htr, hsavedB, hrB⟩⟩
      · have hnz1 : (cp1.remaining == 0) = false := beq_false_of_ne hzero
        have hnz2 : (cp2.remaining == 0) = false := beq_false_of_ne (by omega)
        cases d with
        | rollback =>
          exact Or.inr
            ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
             { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
             by simp [specStep, hcp1, hnz1],
             by simp [specStep, hcp2, hnz2],
             ⟨htr, hsavedB, hrB⟩⟩
        | stepNormal =>
          rcases slh_arch_step_classify hlenMax harch with
            ⟨hn1, hn2⟩ |
            ⟨w, i, hf1, hf2, hdec, _, hleak, hstep⟩ |
            ⟨w, i, hf1, hf2, hdec, _, hpcEq, ⟨n1, n2, hs1, hs2, hnb⟩, _⟩
          · exact Or.inr
              ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
               { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
               by simp [specStep, hcp1, hnz1, hn1],
               by simp [specStep, hcp2, hnz2, hn2],
               ⟨htr, hsavedB, hrB⟩⟩
          · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
            · exact Or.inr
                ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
                 ⟨by rw [htr, hleak], hsavedB, hrB⟩⟩
            · exact Or.inr
                ⟨{ arch := s1', checkpoints := { cp1 with remaining := cp1.remaining - 1 } :: r1,
                   trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := s2', checkpoints := { cp2 with remaining := cp2.remaining - 1 } :: r2,
                   trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
                 ⟨by rw [htr, hleak], hb', ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩
          · have hleak : instrLeakage st1.arch i = instrLeakage st2.arch i := by
              cases i <;> simp [isCondBranch] at * <;>
                simp [instrLeakage, instrMemAddr, instrDivOperands, hpcEq]
            exact Or.inr
              ⟨{ arch := n1, checkpoints := { cp1 with remaining := cp1.remaining - 1 } :: r1,
                 trace := st1.trace ++ instrLeakage st1.arch i },
               { arch := n2, checkpoints := { cp2 with remaining := cp2.remaining - 1 } :: r2,
                 trace := st2.trace ++ instrLeakage st2.arch i },
               by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
               by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
               ⟨by rw [htr, hleak], hnb, ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩
        | speculateBranch target depth =>
          rcases slh_arch_step_classify hlenMax harch with
            ⟨hn1, hn2⟩ |
            ⟨w, i, hf1, hf2, hdec, hnb, hleak, hstep⟩ |
            ⟨w, i, hf1, hf2, hdec, hbr, hpcEq, ⟨n1, n2, hs1, hs2, hnb⟩, hspecTgt⟩
          · exact Or.inr
              ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
               { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
               by simp [specStep, hcp1, hnz1, hn1],
               by simp [specStep, hcp2, hnz2, hn2],
               ⟨htr, hsavedB, hrB⟩⟩
          · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
            · exact Or.inr
                ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hnb, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hnb, hs2],
                 ⟨by rw [htr, hleak], hsavedB, hrB⟩⟩
            · exact Or.inr
                ⟨{ arch := s1', checkpoints := { cp1 with remaining := cp1.remaining - 1 } :: r1,
                   trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := s2', checkpoints := { cp2 with remaining := cp2.remaining - 1 } :: r2,
                   trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hnb, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hnb, hs2],
                 ⟨by rw [htr, hleak], hb', ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩
          · by_cases hvt : isValidBranchSpecTarget st1.arch.pc i target = true
            · have hvt2 : isValidBranchSpecTarget st2.arch.pc i target = true := by
                rw [← hpcEq]; exact hvt
              exact Or.inr
                ⟨{ arch := st1.arch.setPC target
                   checkpoints := { savedArch := n1, remaining := depth } ::
                     { cp1 with remaining := cp1.remaining - 1 } :: r1
                   trace := st1.trace ++ [.pcObs st1.arch.pc] },
                 { arch := st2.arch.setPC target
                   checkpoints := { savedArch := n2, remaining := depth } ::
                     { cp2 with remaining := cp2.remaining - 1 } :: r2
                   trace := st2.trace ++ [.pcObs st2.arch.pc] },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hbr, hvt, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hbr, hvt2, hs2],
                 ⟨by rw [htr, hpcEq], hspecTgt target hvt, ⟨rfl, hnb, ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩⟩
            · have hvtF : isValidBranchSpecTarget st1.arch.pc i target = false :=
                Bool.eq_false_iff.mpr hvt
              have hvtF2 : isValidBranchSpecTarget st2.arch.pc i target = false := by
                rw [← hpcEq]; exact hvtF
              exact Or.inl ⟨by simp [specStep, hcp1, hnz1, hf1, hdec, hbr, hvtF],
                            by simp [specStep, hcp2, hnz2, hf2, hdec, hbr, hvtF2]⟩

private theorem slh_spec_bisim_stepN {len idx : U64}
    (hlenMax : len.toNat ≤ 2048) (dirs : List SpecDirective)
    {st1 st2 : SpecState} (hb : SlhSpecBisim len idx st1 st2) :
    (specStepN dirs st1 = none ∧ specStepN dirs st2 = none) ∨
    (∃ st1' st2', specStepN dirs st1 = some st1' ∧ specStepN dirs st2 = some st2' ∧
      SlhSpecBisim len idx st1' st2') := by
  induction dirs generalizing st1 st2 with
  | nil => exact Or.inr ⟨st1, st2, rfl, rfl, hb⟩
  | cons d ds ih =>
    rcases slh_spec_bisim_step hlenMax hb d with ⟨hn1, hn2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
    · exact Or.inl ⟨by simp [specStepN, hn1], by simp [specStepN, hn2]⟩
    · simp only [specStepN, hs1, hs2]
      exact ih hb'

/-- **Speculative Non-Interference for Genuinely Branching SLH
    (`speculative_noninterference_slh`)**:
    For ANY public array length `0 ≤ len ≤ 2048` (**including `len = 0` with
    zero OOB loads!**), ANY public index `idx` (in-bounds or out-of-bounds),
    ANY two secret register files `secRegs1`, `secRegs2`, ANY two memories
    `mem1`, `mem2` agreeing on public `[IN_BASE, IN_BASE + 8 * len)` while
    differing arbitrarily on ALL secret out-of-bounds memory, and ANY
    adversarial sequence `dirs : List SpecDirective` (including arbitrary
    `speculateBranch` mispredictions of `BGEU` in either direction, nested
    speculation, and rollbacks):
    Either both executions fail/halt together, OR both succeed with:
    1. Bit-for-bit **identical `SpecLeakageTrace`** (`t1.trace = t2.trace`),
    2. Identical program counter (`t1.arch.pc = t2.arch.pc`),
    3. Identical architectural return value `x10` upon reaching `HALT_ADDR`
       (`t1.arch.pc = HALT_ADDR → t1.arch.getReg .x10 = t2.arch.getReg .x10`). -/
theorem speculative_noninterference_slh
    (len idx : U64) (hlenMax : len.toNat ≤ 2048)
    (secRegs1 secRegs2 : Reg → Word) (mem1 mem2 : Word → BitVec 8)
    (hpub : PubMemAgrees len.toNat mem1 mem2)
    (dirs : List SpecDirective) :
    (specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = none ∧
     specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = none) ∨
    (∃ t1 t2 : SpecState,
      specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = some t1 ∧
      specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = some t2 ∧
      t1.trace = t2.trace ∧
      t1.arch.pc = t2.arch.pc ∧
      (t1.arch.pc = HALT_ADDR → t1.arch.getReg .x10 = t2.arch.getReg .x10)) := by
  have hinit : SlhSpecBisim len idx
      (SpecState.ofArch (initSlhState len idx secRegs1 mem1))
      (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) := by
    refine ⟨rfl, ⟨rfl, rfl, hpub, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩, trivial⟩
  rcases slh_spec_bisim_stepN hlenMax dirs hinit with hnone | ⟨t1, t2, hs1, hs2, hb'⟩
  · exact Or.inl hnone
  · have ⟨hpcEq, hx10Eq⟩ := slhArchBisim_pc_eq hb'.2.1
    exact Or.inr ⟨t1, t2, hs1, hs2, hb'.1, hpcEq, hx10Eq⟩

/-- Adversarial Spectre-v1 directive stream attacking the branching SLH routine:
    1. Execute `ADDI x6, x0, -1` (`stepNormal`),
    2. **Mispredict `BGEU`** as NOT-TAKEN (`speculateBranch (CODE_BASE + 8) 8`),
       opening a live speculative window (`checkpoints ≠ []`!) into the load path,
    3. Execute 7 transient instructions (`SLTU; SUB; AND x6; SLLI; ADD; AND x5; LD`):
       on `LD`, the masked address `x5 = 0#64` safely traps and rolls back to `+44`,
    4. Execute the true architectural OOB path (`+44..+64`) to `HALT_ADDR`. -/
def slhAttackDirsPrefix : List SpecDirective :=
  [ .stepNormal
  , .speculateBranch (CODE_BASE + 8#64) 8
  ]

def slhAttackDirsSuffix : List SpecDirective :=
  List.replicate 13 .stepNormal

/-- **Non-Vacuous Active-Speculation Witness for Branching SLH (`slh_branch_speculation_nonvacuous`)**:
    Instantiates `len = 0` (the hardest boundary case where EVEN `IN_BASE` is
    out-of-bounds and secret!) with two memories differing at `IN_BASE` (`0x1111...`
    vs `0x2222...`) and differing secret registers, and runs `slhAttackDirsPrefix ++ slhAttackDirsSuffix`:
    1. `PubMemAgrees 0 mem1 mem2` holds (public slice is empty),
    2. After `slhAttackDirsPrefix`, BOTH executions genuinely enter a live
       speculative window with **`stMid1.checkpoints ≠ []` and `stMid2.checkpoints ≠ []`**
       at transient PC `CODE_BASE + 8#64` (proving `BGEU` WAS genuinely mispredicted!),
    3. Continuing through `slhAttackDirsSuffix`, the SLH predicate mask zeroes
       the load address (`0#64`), triggers a zero-OOB null squash back to `+44`,
       reaches `HALT_ADDR` with `checkpoints = []`, returns `x10 = 0#64` on both
       runs, and produces **bit-for-bit identical `SpecLeakageTrace`** (recording
       only `.memAddrObs 0#64`, ZERO secret addresses!). -/
theorem slh_branch_speculation_nonvacuous :
    let mem1 : Word → BitVec 8 := writeDword (fun _ => 0#8) IN_BASE 0x1111111111111111#64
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
      fin1.trace = fin2.trace) := by
  let mem1 : Word → BitVec 8 := writeDword (fun _ => 0#8) IN_BASE 0x1111111111111111#64
  let mem2 : Word → BitVec 8 := writeDword (fun _ => 0#8) IN_BASE 0x2222222222222222#64
  have hpub : PubMemAgrees 0 mem1 mem2 := by
    intro a ha
    unfold inPublicArray at ha
    rw [decide_eq_true_eq] at ha
    omega
  have hsextM1 : BitVec.signExtend 64 (0xfff#12) = BitVec.allOnes 64 := by decide
  have hsext0  : BitVec.signExtend 64 (0#12) = 0#64 := by decide
  have hsext1  : BitVec.signExtend 64 (1#12) = 1#64 := by decide
  have hv40    : (40#13 : BitVec 13).toNat % 2 = 0 := by decide
  have hft8    : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
  have htgt44  : CODE_BASE + 4#64 + BitVec.signExtend 64 40#13 = CODE_BASE + 44#64 := by decide
  have hal44   : isAlignedPC (CODE_BASE + 44#64) = true := by decide
  have hvt8    : isValidBranchSpecTarget (CODE_BASE + 4#64) (.BGEU .x12 .x11 40#13) (CODE_BASE + 8#64) = true := by
    unfold isValidBranchSpecTarget condBranchTakenTarget
    have hal8 : isAlignedPC (CODE_BASE + 8#64) = true := by decide
    simp [hft8, hal8]
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have halH    : isAlignedPC HALT_ADDR = true := by decide
  have hult00  : BitVec.ult (0#64 : U64) 0#64 = false := by decide
  have hsub1   : (0#64 : U64) - 1#64 = BitVec.allOnes 64 := by decide
  have h84     : CODE_BASE + 8#64  + 4#64 = CODE_BASE + 12#64 := by decide
  have h124    : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
  have h164    : CODE_BASE + 16#64 + 4#64 = CODE_BASE + 20#64 := by decide
  have h204    : CODE_BASE + 20#64 + 4#64 = CODE_BASE + 24#64 := by decide
  have h244    : CODE_BASE + 24#64 + 4#64 = CODE_BASE + 28#64 := by decide
  have h284    : CODE_BASE + 28#64 + 4#64 = CODE_BASE + 32#64 := by decide
  have h444    : CODE_BASE + 44#64 + 4#64 = CODE_BASE + 48#64 := by decide
  have h484    : CODE_BASE + 48#64 + 4#64 = CODE_BASE + 52#64 := by decide
  have h524    : CODE_BASE + 52#64 + 4#64 = CODE_BASE + 56#64 := by decide
  have h564    : CODE_BASE + 56#64 + 4#64 = CODE_BASE + 60#64 := by decide
  have h604    : CODE_BASE + 60#64 + 4#64 = CODE_BASE + 64#64 := by decide
  have hcodeAt : ∀ (st : MachineState) (k : Nat) (hk : k < 17),
      st.code = loadWords CODE_BASE slhRoutineWords →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
      st.code st.pc = some (encode slhRoutineInstrs[k]) := fun st k hk hc hp => by
    rw [hc, hp]; exact slh_code_at k hk
  -- Uniform symbolic execution of `slhAttackDirsPrefix` and `slhAttackDirsSuffix` for ANY secret `(sec, m)`
  have hrun : ∀ (sec : Reg → Word) (m : Word → BitVec 8),
      ∃ mid fin : SpecState,
        specStepN slhAttackDirsPrefix (SpecState.ofArch (initSlhState 0#64 0#64 sec m)) = some mid ∧
        mid.checkpoints ≠ [] ∧
        mid.arch.pc = CODE_BASE + 8#64 ∧
        specStepN slhAttackDirsSuffix mid = some fin ∧
        fin.checkpoints = [] ∧
        fin.arch.pc = HALT_ADDR ∧
        fin.arch.getReg .x10 = 0#64 ∧
        fin.trace =
          [ .pcObs CODE_BASE
          , .pcObs (CODE_BASE + 4#64)
          , .pcObs (CODE_BASE + 8#64)
          , .pcObs (CODE_BASE + 12#64)
          , .pcObs (CODE_BASE + 16#64)
          , .pcObs (CODE_BASE + 20#64)
          , .pcObs (CODE_BASE + 24#64)
          , .pcObs (CODE_BASE + 28#64)
          , .pcObs (CODE_BASE + 32#64)
          , .memAddrObs 0#64
          , .pcObs (CODE_BASE + 44#64)
          , .pcObs (CODE_BASE + 48#64)
          , .pcObs (CODE_BASE + 52#64)
          , .pcObs (CODE_BASE + 56#64)
          , .pcObs (CODE_BASE + 60#64)
          , .pcObs (CODE_BASE + 64#64) ] := by
    intro sec m
    let a0 := initSlhState 0#64 0#64 sec m
    -- Step 0: ADDI x6, x0, -1 (+0 -> +4)
    obtain ⟨a1, hs0, ha1_cd, ha1_pc, ha1_x1, ha1_x6, ha1_x10, ha1_x11, ha1_x12⟩ :
        ∃ a1 : MachineState,
          specStep (SpecState.ofArch a0) .stepNormal =
            some { arch := a1, checkpoints := [], trace := [.pcObs CODE_BASE] } ∧
          a1.code = loadWords CODE_BASE slhRoutineWords ∧
          a1.pc = CODE_BASE + 4#64 ∧
          a1.getReg .x1 = HALT_ADDR ∧
          a1.getReg .x6 = BitVec.allOnes 64 ∧
          a1.getReg .x10 = IN_BASE ∧
          a1.getReg .x11 = 0#64 ∧
          a1.getReg .x12 = 0#64 := by
      refine ⟨((a0.setReg .x6 (BitVec.allOnes 64)).setPC (CODE_BASE + 4#64)).addCost { alu := 1 },
        ?_, rfl, rfl, rfl, by simp, rfl, rfl, rfl⟩
      have hf := hcodeAt a0 0 (by omega) rfl (by simp [a0, initSlhState])
      dsimp only [slhRoutineInstrs, List.getElem_cons_zero] at hf
      simp only [specStep, SpecState.ofArch, hf, decode_encode (.ADDI .x6 .x0 0xfff#12) trivial]
      rw [step_ADDI a0 .x6 .x0 0xfff#12 hf]
      simp [a0, initSlhState, hsextM1, instrLeakage, instrMemAddr, instrDivOperands]
    -- Step 1: speculateBranch (CODE_BASE + 8) 8 on BGEU at +4 (savedArch at +44, active arch at +8!)
    obtain ⟨sav, a2, hs1, hsav_cd, hsav_pc, hsav_x1, hsav_x6, hsav_x11, hsav_x12,
            ha2_cd, ha2_pc, ha2_x6, ha2_x10, ha2_x11, ha2_x12⟩ :
        ∃ sav a2 : MachineState,
          specStep { arch := a1, checkpoints := [], trace := [.pcObs CODE_BASE] }
            (.speculateBranch (CODE_BASE + 8#64) 8) =
            some { arch := a2
                   checkpoints := [{ savedArch := sav, remaining := 8 }]
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)] } ∧
          sav.code = loadWords CODE_BASE slhRoutineWords ∧
          sav.pc = CODE_BASE + 44#64 ∧
          sav.getReg .x1 = HALT_ADDR ∧
          sav.getReg .x6 = BitVec.allOnes 64 ∧
          sav.getReg .x11 = 0#64 ∧
          sav.getReg .x12 = 0#64 ∧
          a2.code = loadWords CODE_BASE slhRoutineWords ∧
          a2.pc = CODE_BASE + 8#64 ∧
          a2.getReg .x6 = BitVec.allOnes 64 ∧
          a2.getReg .x10 = IN_BASE ∧
          a2.getReg .x11 = 0#64 ∧
          a2.getReg .x12 = 0#64 := by
      refine ⟨(a1.setPC (CODE_BASE + 44#64)).addCost { branch := 1 }, a1.setPC (CODE_BASE + 8#64),
        ?_, by simp [ha1_cd], by simp, by simp [ha1_x1], by simp [ha1_x6], by simp [ha1_x11], by simp [ha1_x12],
        by simp [ha1_cd], by simp, by simp [ha1_x6], by simp [ha1_x10], by simp [ha1_x11], by simp [ha1_x12]⟩
      have hf := hcodeAt a1 1 (by omega) ha1_cd ha1_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      have hvt8' : isValidBranchSpecTarget a1.pc (.BGEU .x12 .x11 40#13) (CODE_BASE + 8#64) = true := by
        rw [ha1_pc]; exact hvt8
      simp only [specStep, hf, decode_encode (.BGEU .x12 .x11 40#13) hv40, isCondBranch, ↓reduceIte, hvt8']
      rw [step_BGEU a1 .x12 .x11 40#13 hf hv40 (fun _ => by rw [ha1_pc, htgt44]; exact hal44)]
      have hpcB : (if !BitVec.ult (a1.getReg .x12) (a1.getReg .x11)
          then a1.pc + BitVec.signExtend 64 40#13 else a1.pc + 4#64) = CODE_BASE + 44#64 := by
        rw [ha1_x12, ha1_x11, hult00, ha1_pc]; simpa using htgt44
      rw [hpcB, ha1_pc]; rfl
    let mid : SpecState :=
      { arch := a2
        checkpoints := [{ savedArch := sav, remaining := 8 }]
        trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)] }
    have hpref : specStepN slhAttackDirsPrefix (SpecState.ofArch a0) = some mid := by
      simp only [slhAttackDirsPrefix, specStepN, hs0, hs1]; rfl
    -- Helper for transient steps on non-branch instructions
    have htrStep : ∀ (arch : MachineState) (rem : Nat) (tr : SpecLeakageTrace)
        (k : Nat) (hk : k < 17) (s' : MachineState),
        rem ≠ 0 →
        arch.code arch.pc = some (encode slhRoutineInstrs[k]) →
        slhRoutineInstrs[k].validEncoding →
        step arch = some s' →
        specStep { arch := arch, checkpoints := [{ savedArch := sav, remaining := rem }], trace := tr }
          .stepNormal =
        some { arch := s'
               checkpoints := [{ savedArch := sav, remaining := rem - 1 }]
               trace := tr ++ instrLeakage arch slhRoutineInstrs[k] } := by
      intro arch rem tr k hk s' hne hf hv hst
      have hnz : (rem == 0) = false := beq_false_of_ne hne
      simp [specStep, hnz, hf, decode_encode _ hv, hst]
    -- Transient Steps 2..7 (+8 -> +32)
    obtain ⟨a3, hs2, ha3_cd, ha3_pc, ha3_x5, ha3_x6, ha3_x10, ha3_x12⟩ :
        ∃ a3 : MachineState,
          specStep mid .stepNormal =
            some { arch := a3, checkpoints := [{ savedArch := sav, remaining := 7 }],
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)] } ∧
          a3.code = loadWords CODE_BASE slhRoutineWords ∧ a3.pc = CODE_BASE + 12#64 ∧
          a3.getReg .x5 = 0#64 ∧ a3.getReg .x6 = BitVec.allOnes 64 ∧
          a3.getReg .x10 = IN_BASE ∧ a3.getReg .x12 = 0#64 := by
      refine ⟨((a2.setReg .x5 0#64).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }, ?_,
        by simp [ha2_cd], by simp, by simp, by simp [ha2_x6], by simp [ha2_x10], by simp [ha2_x12]⟩
      have hf := hcodeAt a2 2 (by omega) ha2_cd ha2_pc
      have hst : step a2 = some (((a2.setReg .x5 0#64).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }) := by
        rw [step_SLTU a2 .x5 .x12 .x11 hf]; simp [ha2_x12, ha2_x11, hult00, ha2_pc, h84]
      have hmidEq : mid = {
            arch := a2,
            checkpoints := [{ savedArch := sav, remaining := 8 }],
            trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)]
          } := rfl
      rw [hmidEq, htrStep a2 8 _ 2 (by omega) _ (by omega) hf trivial hst]
      simp [ha2_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨a4, hs3, ha4_cd, ha4_pc, ha4_x5, ha4_x6, ha4_x10, ha4_x12⟩ :
        ∃ a4 : MachineState,
          specStep { arch := a3, checkpoints := [{ savedArch := sav, remaining := 7 }],
                     trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)] } .stepNormal =
            some { arch := a4, checkpoints := [{ savedArch := sav, remaining := 6 }],
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64)] } ∧
          a4.code = loadWords CODE_BASE slhRoutineWords ∧ a4.pc = CODE_BASE + 16#64 ∧
          a4.getReg .x5 = 0#64 ∧ a4.getReg .x6 = BitVec.allOnes 64 ∧
          a4.getReg .x10 = IN_BASE ∧ a4.getReg .x12 = 0#64 := by
      refine ⟨((a3.setReg .x5 0#64).setPC (CODE_BASE + 16#64)).addCost { alu := 1 }, ?_,
        by simp [ha3_cd], by simp, by simp, by simp [ha3_x6], by simp [ha3_x10], by simp [ha3_x12]⟩
      have hf := hcodeAt a3 3 (by omega) ha3_cd ha3_pc
      have hst : step a3 = some (((a3.setReg .x5 0#64).setPC (CODE_BASE + 16#64)).addCost { alu := 1 }) := by
        rw [step_SUB a3 .x5 .x0 .x5 hf]; simp [ha3_x5, ha3_pc, h124]
      rw [htrStep a3 7 _ 3 (by omega) _ (by omega) hf trivial hst]
      simp [ha3_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨a5, hs4, ha5_cd, ha5_pc, ha5_x6, ha5_x10, ha5_x12⟩ :
        ∃ a5 : MachineState,
          specStep { arch := a4, checkpoints := [{ savedArch := sav, remaining := 6 }],
                     trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64)] } .stepNormal =
            some { arch := a5, checkpoints := [{ savedArch := sav, remaining := 5 }],
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64)] } ∧
          a5.code = loadWords CODE_BASE slhRoutineWords ∧ a5.pc = CODE_BASE + 20#64 ∧
          a5.getReg .x6 = 0#64 ∧ a5.getReg .x10 = IN_BASE ∧ a5.getReg .x12 = 0#64 := by
      refine ⟨((a4.setReg .x6 0#64).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }, ?_,
        by simp [ha4_cd], by simp, by simp, by simp [ha4_x10], by simp [ha4_x12]⟩
      have hf := hcodeAt a4 4 (by omega) ha4_cd ha4_pc
      have hst : step a4 = some (((a4.setReg .x6 0#64).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }) := by
        rw [step_AND a4 .x6 .x6 .x5 hf]; simp [ha4_x6, ha4_x5, ha4_pc, h164]
      rw [htrStep a4 6 _ 4 (by omega) _ (by omega) hf trivial hst]
      simp [ha4_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨a6, hs5, ha6_cd, ha6_pc, ha6_x5, ha6_x6, ha6_x10⟩ :
        ∃ a6 : MachineState,
          specStep { arch := a5, checkpoints := [{ savedArch := sav, remaining := 5 }],
                     trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64)] } .stepNormal =
            some { arch := a6, checkpoints := [{ savedArch := sav, remaining := 4 }],
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64)] } ∧
          a6.code = loadWords CODE_BASE slhRoutineWords ∧ a6.pc = CODE_BASE + 24#64 ∧
          a6.getReg .x5 = 0#64 ∧ a6.getReg .x6 = 0#64 ∧ a6.getReg .x10 = IN_BASE := by
      refine ⟨((a5.setReg .x5 0#64).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }, ?_,
        by simp [ha5_cd], by simp, by simp, by simp [ha5_x6], by simp [ha5_x10]⟩
      have hf := hcodeAt a5 5 (by omega) ha5_cd ha5_pc
      have hsh0 : (0#64 : U64) <<< 3 = 0#64 := by decide
      have hst : step a5 = some (((a5.setReg .x5 0#64).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }) := by
        rw [step_SLLI a5 .x5 .x12 3#6 hf]; simp [ha5_x12, hsh0, ha5_pc, h204]
      rw [htrStep a5 5 _ 5 (by omega) _ (by omega) hf trivial hst]
      simp [ha5_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨a7, hs6, ha7_cd, ha7_pc, ha7_x5, ha7_x6⟩ :
        ∃ a7 : MachineState,
          specStep { arch := a6, checkpoints := [{ savedArch := sav, remaining := 4 }],
                     trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64)] } .stepNormal =
            some { arch := a7, checkpoints := [{ savedArch := sav, remaining := 3 }],
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .pcObs (CODE_BASE + 24#64)] } ∧
          a7.code = loadWords CODE_BASE slhRoutineWords ∧ a7.pc = CODE_BASE + 28#64 ∧
          a7.getReg .x5 = IN_BASE ∧ a7.getReg .x6 = 0#64 := by
      refine ⟨((a6.setReg .x5 IN_BASE).setPC (CODE_BASE + 28#64)).addCost { alu := 1 }, ?_,
        by simp [ha6_cd], by simp, by simp, by simp [ha6_x6]⟩
      have hf := hcodeAt a6 6 (by omega) ha6_cd ha6_pc
      have hst : step a6 = some (((a6.setReg .x5 IN_BASE).setPC (CODE_BASE + 28#64)).addCost { alu := 1 }) := by
        rw [step_ADD a6 .x5 .x10 .x5 hf]; simp [ha6_x10, ha6_x5, ha6_pc, h244]
      rw [htrStep a6 4 _ 6 (by omega) _ (by omega) hf trivial hst]
      simp [ha6_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨a8, hs7, ha8_cd, ha8_pc, ha8_x5⟩ :
        ∃ a8 : MachineState,
          specStep { arch := a7, checkpoints := [{ savedArch := sav, remaining := 3 }],
                     trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .pcObs (CODE_BASE + 24#64)] } .stepNormal =
            some { arch := a8, checkpoints := [{ savedArch := sav, remaining := 2 }],
                   trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .pcObs (CODE_BASE + 24#64), .pcObs (CODE_BASE + 28#64)] } ∧
          a8.code = loadWords CODE_BASE slhRoutineWords ∧ a8.pc = CODE_BASE + 32#64 ∧
          a8.getReg .x5 = 0#64 := by
      refine ⟨((a7.setReg .x5 0#64).setPC (CODE_BASE + 32#64)).addCost { alu := 1 }, ?_,
        by simp [ha7_cd], by simp, by simp⟩
      have hf := hcodeAt a7 7 (by omega) ha7_cd ha7_pc
      have hst : step a7 = some (((a7.setReg .x5 0#64).setPC (CODE_BASE + 32#64)).addCost { alu := 1 }) := by
        rw [step_AND a7 .x5 .x5 .x6 hf]; simp [ha7_x5, ha7_x6, ha7_pc, h284]
      rw [htrStep a7 3 _ 7 (by omega) _ (by omega) hf trivial hst]
      simp [ha7_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    -- Step 8 (+32): LD x7, 0(0#64) -> NULL-masked safe fault -> squashes cleanly to `sav` (+44)!
    let trAfterSquash : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64)
      , .pcObs (CODE_BASE + 24#64), .pcObs (CODE_BASE + 28#64), .pcObs (CODE_BASE + 32#64)
      , .memAddrObs 0#64 ]
    have hs8 : specStep { arch := a8, checkpoints := [{ savedArch := sav, remaining := 2 }],
                          trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .pcObs (CODE_BASE + 24#64), .pcObs (CODE_BASE + 28#64)] } .stepNormal =
        some { arch := sav, checkpoints := [], trace := trAfterSquash } := by
      have hf := hcodeAt a8 8 (by omega) ha8_cd ha8_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      have hbad : isValidAlignedAddrIn a8.ramEnd (a8.getReg .x5 + BitVec.signExtend 64 0#12) 8 = false := by
        rw [ha8_x5, hsext0, BitVec.add_zero]; exact isValidAlignedAddrIn_zero_false a8.ramEnd 8
      have hst : step a8 = none := step_LD_invalid a8 .x7 .x5 0#12 hf hbad
      dsimp only [specStep]
      rw [hf]
      dsimp only
      rw [decode_encode (.LD .x7 .x5 0#12) trivial]
      dsimp only
      rw [hst]
      simp [ha8_pc, ha8_x5, hsext0, instrLeakage, instrMemAddr, trAfterSquash]
    -- Helper for clean architectural steps (`checkpoints = []`)
    have harchStep : ∀ (arch : MachineState) (tr : SpecLeakageTrace)
        (k : Nat) (hk : k < 17) (s' : MachineState),
        arch.code arch.pc = some (encode slhRoutineInstrs[k]) →
        slhRoutineInstrs[k].validEncoding →
        step arch = some s' →
        specStep { arch := arch, checkpoints := [], trace := tr } .stepNormal =
        some { arch := s', checkpoints := [], trace := tr ++ instrLeakage arch slhRoutineInstrs[k] } := by
      intro arch tr k hk s' hf hv hst
      simp [specStep, hf, decode_encode _ hv, hst]
    -- Architectural OOB path: +44, +48, +52, +56, +60, +64 -> HALT_ADDR
    obtain ⟨b1, hs9, hb1_cd, hb1_pc, hb1_x1, hb1_x5, hb1_x6⟩ :
        ∃ b1 : MachineState,
          specStep { arch := sav, checkpoints := [], trace := trAfterSquash } .stepNormal =
            some { arch := b1, checkpoints := [], trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64)] } ∧
          b1.code = loadWords CODE_BASE slhRoutineWords ∧ b1.pc = CODE_BASE + 48#64 ∧
          b1.getReg .x1 = HALT_ADDR ∧ b1.getReg .x5 = 0#64 ∧ b1.getReg .x6 = BitVec.allOnes 64 := by
      refine ⟨((sav.setReg .x5 0#64).setPC (CODE_BASE + 48#64)).addCost { alu := 1 }, ?_,
        by simp [hsav_cd], by simp, by simp [hsav_x1], by simp, by simp [hsav_x6]⟩
      have hf := hcodeAt sav 11 (by omega) hsav_cd hsav_pc
      have hst : step sav = some (((sav.setReg .x5 0#64).setPC (CODE_BASE + 48#64)).addCost { alu := 1 }) := by
        rw [step_SLTU sav .x5 .x12 .x11 hf]; simp [hsav_x12, hsav_x11, hult00, hsav_pc, h444]
      rw [harchStep sav trAfterSquash 11 (by omega) _ hf trivial hst]
      simp [hsav_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨b2, hs10, hb2_cd, hb2_pc, hb2_x1, hb2_x5, hb2_x6⟩ :
        ∃ b2 : MachineState,
          specStep { arch := b1, checkpoints := [], trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64)] } .stepNormal =
            some { arch := b2, checkpoints := [],
                   trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64)] } ∧
          b2.code = loadWords CODE_BASE slhRoutineWords ∧ b2.pc = CODE_BASE + 52#64 ∧
          b2.getReg .x1 = HALT_ADDR ∧ b2.getReg .x5 = 1#64 ∧ b2.getReg .x6 = BitVec.allOnes 64 := by
      refine ⟨((b1.setReg .x5 1#64).setPC (CODE_BASE + 52#64)).addCost { alu := 1 }, ?_,
        by simp [hb1_cd], by simp, by simp [hb1_x1], by simp, by simp [hb1_x6]⟩
      have hf := hcodeAt b1 12 (by omega) hb1_cd hb1_pc
      have hst : step b1 = some (((b1.setReg .x5 1#64).setPC (CODE_BASE + 52#64)).addCost { alu := 1 }) := by
        rw [step_XORI b1 .x5 .x5 1#12 hf]; simp [hb1_x5, hsext1, hb1_pc, h484]
      rw [harchStep b1 _ 12 (by omega) _ hf trivial hst]
      simp [hb1_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨b3, hs11, hb3_cd, hb3_pc, hb3_x1, hb3_x5, hb3_x6⟩ :
        ∃ b3 : MachineState,
          specStep { arch := b2, checkpoints := [],
                     trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64)] } .stepNormal =
            some { arch := b3, checkpoints := [],
                   trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64)] } ∧
          b3.code = loadWords CODE_BASE slhRoutineWords ∧ b3.pc = CODE_BASE + 56#64 ∧
          b3.getReg .x1 = HALT_ADDR ∧ b3.getReg .x5 = BitVec.allOnes 64 ∧ b3.getReg .x6 = BitVec.allOnes 64 := by
      refine ⟨((b2.setReg .x5 (BitVec.allOnes 64)).setPC (CODE_BASE + 56#64)).addCost { alu := 1 }, ?_,
        by simp [hb2_cd], by simp, by simp [hb2_x1], by simp, by simp [hb2_x6]⟩
      have hf := hcodeAt b2 13 (by omega) hb2_cd hb2_pc
      have hst : step b2 = some (((b2.setReg .x5 (BitVec.allOnes 64)).setPC (CODE_BASE + 56#64)).addCost { alu := 1 }) := by
        rw [step_SUB b2 .x5 .x0 .x5 hf]; simp [hb2_x5, hsub1, hb2_pc, h524]
      rw [harchStep b2 _ 13 (by omega) _ hf trivial hst]
      simp [hb2_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨b4, hs12, hb4_cd, hb4_pc, hb4_x1⟩ :
        ∃ b4 : MachineState,
          specStep { arch := b3, checkpoints := [],
                     trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64)] } .stepNormal =
            some { arch := b4, checkpoints := [],
                   trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64), .pcObs (CODE_BASE + 56#64)] } ∧
          b4.code = loadWords CODE_BASE slhRoutineWords ∧ b4.pc = CODE_BASE + 60#64 ∧
          b4.getReg .x1 = HALT_ADDR := by
      refine ⟨((b3.setReg .x6 (BitVec.allOnes 64)).setPC (CODE_BASE + 60#64)).addCost { alu := 1 }, ?_,
        by simp [hb3_cd], by simp, by simp [hb3_x1]⟩
      have hf := hcodeAt b3 14 (by omega) hb3_cd hb3_pc
      have hst : step b3 = some (((b3.setReg .x6 (BitVec.allOnes 64)).setPC (CODE_BASE + 60#64)).addCost { alu := 1 }) := by
        rw [step_AND b3 .x6 .x6 .x5 hf]; simp [hb3_x6, hb3_x5, hb3_pc, h564]
      rw [harchStep b3 _ 14 (by omega) _ hf trivial hst]
      simp [hb3_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨b5, hs13, hb5_cd, hb5_pc, hb5_x1, hb5_x10⟩ :
        ∃ b5 : MachineState,
          specStep { arch := b4, checkpoints := [],
                     trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64), .pcObs (CODE_BASE + 56#64)] } .stepNormal =
            some { arch := b5, checkpoints := [],
                   trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64), .pcObs (CODE_BASE + 56#64), .pcObs (CODE_BASE + 60#64)] } ∧
          b5.code = loadWords CODE_BASE slhRoutineWords ∧ b5.pc = CODE_BASE + 64#64 ∧
          b5.getReg .x1 = HALT_ADDR ∧ b5.getReg .x10 = 0#64 := by
      refine ⟨((b4.setReg .x10 0#64).setPC (CODE_BASE + 64#64)).addCost { alu := 1 }, ?_,
        by simp [hb4_cd], by simp, by simp [hb4_x1], by simp⟩
      have hf := hcodeAt b4 15 (by omega) hb4_cd hb4_pc
      have hst : step b4 = some (((b4.setReg .x10 0#64).setPC (CODE_BASE + 64#64)).addCost { alu := 1 }) := by
        rw [step_ADD b4 .x10 .x0 .x0 hf]; simp [hb4_pc, h604]
      rw [harchStep b4 _ 15 (by omega) _ hf trivial hst]
      simp [hb4_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    obtain ⟨b6, hs14, hb6_pc, hb6_x10⟩ :
        ∃ b6 : MachineState,
          specStep { arch := b5, checkpoints := [],
                     trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64), .pcObs (CODE_BASE + 56#64), .pcObs (CODE_BASE + 60#64)] } .stepNormal =
            some { arch := b6, checkpoints := [],
                   trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64), .pcObs (CODE_BASE + 56#64), .pcObs (CODE_BASE + 60#64), .pcObs (CODE_BASE + 64#64)] } ∧
          b6.pc = HALT_ADDR ∧ b6.getReg .x10 = 0#64 := by
      refine ⟨((b5.setReg .x0 (CODE_BASE + 64#64 + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }, ?_,
        by simp, by simp [hb5_x10]⟩
      have hf := hcodeAt b5 16 (by omega) hb5_cd hb5_pc
      have ha : isAlignedPC ((b5.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hb5_x1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
      have hst : step b5 = some (((b5.setReg .x0 (CODE_BASE + 64#64 + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }) := by
        rw [step_JALR b5 .x0 .x1 0#12 hf ha]; simp [hb5_pc, hb5_x1, hsext0, hHaltAnd]
      rw [harchStep b5 _ 16 (by omega) _ hf trivial hst]
      simp [hb5_pc, instrLeakage, instrMemAddr, instrDivOperands, slhRoutineInstrs]
    refine ⟨mid, { arch := b6, checkpoints := [],
                   trace := trAfterSquash ++ [.pcObs (CODE_BASE + 44#64), .pcObs (CODE_BASE + 48#64), .pcObs (CODE_BASE + 52#64), .pcObs (CODE_BASE + 56#64), .pcObs (CODE_BASE + 60#64), .pcObs (CODE_BASE + 64#64)] },
      hpref, by simp [mid], ha2_pc, ?_, rfl, hb6_pc, hb6_x10, rfl⟩
    change specStepN (List.replicate 13 .stepNormal) mid = some _
    simp only [List.replicate_succ, List.replicate_zero, specStepN,
      hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  obtain ⟨mid1, fin1, hp1, hne1, hpc1, hsuf1, hcp1, hfinpc1, hret1, htr1⟩ :=
    hrun (fun _ => 0xaaaa#64) mem1
  obtain ⟨mid2, fin2, hp2, hne2, hpc2, hsuf2, hcp2, hfinpc2, hret2, htr2⟩ :=
    hrun (fun _ => 0xbbbb#64) mem2
  exact ⟨hpub, ⟨mid1, mid2, fin1, fin2, hp1, hp2, hne1, hne2, hpc1, hpc2,
    hsuf1, hsuf2, hcp1, hcp2, hfinpc1, hfinpc2, hret1, hret2, htr1.trans htr2.symm⟩⟩

/-! ### General SLH Masking Discipline & Arbitrary-Program Speculative Non-Interference -/

/-- General Speculative Load Hardening (SLH) discipline predicate for ANY RV64IM
    program `prog : List InstWord` with public memory policy `pubMem` and low-equivalence
    invariant `Inv : MachineState → MachineState → Prop`:
    1. Code integrity (`codeEq`), PC lockstep (`pcEq`), and public memory agreement (`pubMemEq`).
    2. Every non-branch instruction emits identical `SpecLeakageEvent`s (PC, effective
       memory address, and divider operands) across `Inv`-related states and either squashes
       together (e.g. SLH null-masked transient load address `0#64`) or steps in lockstep
       preserving `Inv`.
    3. Every conditional branch agrees on its architectural successor AND preserves `Inv`
       along EVERY valid PHT speculative target (`isValidBranchSpecTarget`), ensuring
       transient misspeculated execution remains strictly masked and secret-independent! -/
structure SlhMaskedProgram (prog : List InstWord) (pubMem : Word → Bool)
    (Inv : MachineState → MachineState → Prop) : Prop where
  codeEq : ∀ s1 s2, Inv s1 s2 →
    s1.code = loadWords CODE_BASE prog ∧ s2.code = loadWords CODE_BASE prog
  pcEq : ∀ s1 s2, Inv s1 s2 → s1.pc = s2.pc
  pubMemEq : ∀ s1 s2, Inv s1 s2 → ∀ a, pubMem a = true → s1.mem a = s2.mem a
  stepLockstep : ∀ s1 s2, Inv s1 s2 →
    (s1.code s1.pc = none ∧ s2.code s2.pc = none) ∨
    (∃ w, s1.code s1.pc = some w ∧ s2.code s2.pc = some w ∧ decode w = none) ∨
    (∃ w i,
      s1.code s1.pc = some w ∧ s2.code s2.pc = some w ∧
      decode w = some i ∧ isCondBranch i = false ∧
      instrLeakage s1 i = instrLeakage s2 i ∧
      ((step s1 = none ∧ step s2 = none) ∨
       (∃ s1' s2', step s1 = some s1' ∧ step s2 = some s2' ∧ Inv s1' s2'))) ∨
    (∃ w i,
      s1.code s1.pc = some w ∧ s2.code s2.pc = some w ∧
      decode w = some i ∧ isCondBranch i = true ∧
      ((step s1 = none ∧ step s2 = none) ∨
       (∃ n1 n2, step s1 = some n1 ∧ step s2 = some n2 ∧ Inv n1 n2)) ∧
      (∀ target, isValidBranchSpecTarget s1.pc i target = true →
        Inv (s1.setPC target) (s2.setPC target)))

/-- Lockstep checkpoint-stack invariant parameterized by an arbitrary architectural
    low-equivalence `Inv`. -/
def SlhCheckpointsInv (Inv : MachineState → MachineState → Prop) :
    List SpecCheckpoint → List SpecCheckpoint → Prop
  | [], [] => True
  | cp1 :: r1, cp2 :: r2 =>
    cp1.remaining = cp2.remaining ∧
    Inv cp1.savedArch cp2.savedArch ∧
    SlhCheckpointsInv Inv r1 r2
  | _, _ => False

/-- Full speculative-state lockstep invariant for an arbitrary SLH-masked program. -/
def SlhSpecInv (Inv : MachineState → MachineState → Prop) (st1 st2 : SpecState) : Prop :=
  st1.trace = st2.trace ∧
  Inv st1.arch st2.arch ∧
  SlhCheckpointsInv Inv st1.checkpoints st2.checkpoints

private theorem condBranch_instrLeakage_eq {s1 s2 : MachineState} {i : Instr}
    (hbr : isCondBranch i = true) (hpc : s1.pc = s2.pc) :
    instrLeakage s1 i = instrLeakage s2 i := by
  cases i <;> simp [isCondBranch] at hbr <;>
    simp [instrLeakage, instrMemAddr, instrDivOperands, hpc]

private theorem slh_masked_program_spec_step {prog : List InstWord} {pubMem : Word → Bool}
    {Inv : MachineState → MachineState → Prop}
    (hslh : SlhMaskedProgram prog pubMem Inv)
    {st1 st2 : SpecState} (hb : SlhSpecInv Inv st1 st2) (d : SpecDirective) :
    (specStep st1 d = none ∧ specStep st2 d = none) ∨
    (∃ st1' st2', specStep st1 d = some st1' ∧ specStep st2 d = some st2' ∧
      SlhSpecInv Inv st1' st2') := by
  rcases hb with ⟨htr, harch, hcps⟩
  have hpcEq : st1.arch.pc = st2.arch.pc := hslh.pcEq _ _ harch
  cases hcp1 : st1.checkpoints with
  | nil =>
    cases hcp2 : st2.checkpoints with
    | cons _ _ => rw [hcp1, hcp2] at hcps; cases hcps
    | nil =>
      cases d with
      | rollback =>
        exact Or.inr ⟨st1, st2, by simp [specStep, hcp1], by simp [specStep, hcp2],
          ⟨htr, harch, by rw [hcp1, hcp2]; trivial⟩⟩
      | stepNormal =>
        rcases hslh.stepLockstep _ _ harch with
          ⟨hn1, hn2⟩ |
          ⟨w, hf1, hf2, hdecN⟩ |
          ⟨w, i, hf1, hf2, hdec, _, hleak, hstep⟩ |
          ⟨w, i, hf1, hf2, hdec, hbr, hstep, _⟩
        · exact Or.inl ⟨by simp [specStep, hcp1, hn1], by simp [specStep, hcp2, hn2]⟩
        · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdecN], by simp [specStep, hcp2, hf2, hdecN]⟩
        · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
          · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hs1],
                          by simp [specStep, hcp2, hf2, hdec, hs2]⟩
          · exact Or.inr
              ⟨{ arch := s1', checkpoints := [], trace := st1.trace ++ instrLeakage st1.arch i },
               { arch := s2', checkpoints := [], trace := st2.trace ++ instrLeakage st2.arch i },
               by simp [specStep, hcp1, hf1, hdec, hs1],
               by simp [specStep, hcp2, hf2, hdec, hs2],
               ⟨by rw [htr, hleak], hb', trivial⟩⟩
        · have hleak := condBranch_instrLeakage_eq hbr hpcEq
          rcases hstep with ⟨hs1, hs2⟩ | ⟨n1, n2, hs1, hs2, hnb⟩
          · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hs1],
                          by simp [specStep, hcp2, hf2, hdec, hs2]⟩
          · exact Or.inr
              ⟨{ arch := n1, checkpoints := [], trace := st1.trace ++ instrLeakage st1.arch i },
               { arch := n2, checkpoints := [], trace := st2.trace ++ instrLeakage st2.arch i },
               by simp [specStep, hcp1, hf1, hdec, hs1],
               by simp [specStep, hcp2, hf2, hdec, hs2],
               ⟨by rw [htr, hleak], hnb, trivial⟩⟩
      | speculateBranch target depth =>
        rcases hslh.stepLockstep _ _ harch with
          ⟨hn1, hn2⟩ |
          ⟨w, hf1, hf2, hdecN⟩ |
          ⟨w, i, hf1, hf2, hdec, hnb, hleak, hstep⟩ |
          ⟨w, i, hf1, hf2, hdec, hbr, hstep, hspecTgt⟩
        · exact Or.inl ⟨by simp [specStep, hcp1, hn1], by simp [specStep, hcp2, hn2]⟩
        · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdecN], by simp [specStep, hcp2, hf2, hdecN]⟩
        · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
          · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hnb, hs1],
                          by simp [specStep, hcp2, hf2, hdec, hnb, hs2]⟩
          · exact Or.inr
              ⟨{ arch := s1', checkpoints := [], trace := st1.trace ++ instrLeakage st1.arch i },
               { arch := s2', checkpoints := [], trace := st2.trace ++ instrLeakage st2.arch i },
               by simp [specStep, hcp1, hf1, hdec, hnb, hs1],
               by simp [specStep, hcp2, hf2, hdec, hnb, hs2],
               ⟨by rw [htr, hleak], hb', trivial⟩⟩
        · by_cases hvt : isValidBranchSpecTarget st1.arch.pc i target = true
          · have hvt2 : isValidBranchSpecTarget st2.arch.pc i target = true := by
              rw [← hpcEq]; exact hvt
            rcases hstep with ⟨hs1, hs2⟩ | ⟨n1, n2, hs1, hs2, hnb⟩
            · exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hbr, hvt, hs1],
                            by simp [specStep, hcp2, hf2, hdec, hbr, hvt2, hs2]⟩
            · exact Or.inr
                ⟨{ arch := st1.arch.setPC target
                   checkpoints := [{ savedArch := n1, remaining := depth }]
                   trace := st1.trace ++ [.pcObs st1.arch.pc] },
                 { arch := st2.arch.setPC target
                   checkpoints := [{ savedArch := n2, remaining := depth }]
                   trace := st2.trace ++ [.pcObs st2.arch.pc] },
                 by simp [specStep, hcp1, hf1, hdec, hbr, hvt, hs1],
                 by simp [specStep, hcp2, hf2, hdec, hbr, hvt2, hs2],
                 ⟨by rw [htr, hpcEq], hspecTgt target hvt, ⟨rfl, hnb, trivial⟩⟩⟩
          · have hvtF : isValidBranchSpecTarget st1.arch.pc i target = false :=
              Bool.eq_false_iff.mpr hvt
            have hvtF2 : isValidBranchSpecTarget st2.arch.pc i target = false := by
              rw [← hpcEq]; exact hvtF
            exact Or.inl ⟨by simp [specStep, hcp1, hf1, hdec, hbr, hvtF],
                          by simp [specStep, hcp2, hf2, hdec, hbr, hvtF2]⟩
  | cons cp1 r1 =>
    cases hcp2 : st2.checkpoints with
    | nil => rw [hcp1, hcp2] at hcps; cases hcps
    | cons cp2 r2 =>
      rw [hcp1, hcp2] at hcps
      rcases hcps with ⟨hremEq, hsavedB, hrB⟩
      by_cases hzero : cp1.remaining = 0
      · have hzero2 : cp2.remaining = 0 := by omega
        exact Or.inr
          ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
           { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
           by simp [specStep, hcp1, hzero],
           by simp [specStep, hcp2, hzero2],
           ⟨htr, hsavedB, hrB⟩⟩
      · have hnz1 : (cp1.remaining == 0) = false := beq_false_of_ne hzero
        have hnz2 : (cp2.remaining == 0) = false := beq_false_of_ne (by omega)
        cases d with
        | rollback =>
          exact Or.inr
            ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
             { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
             by simp [specStep, hcp1, hnz1],
             by simp [specStep, hcp2, hnz2],
             ⟨htr, hsavedB, hrB⟩⟩
        | stepNormal =>
          rcases hslh.stepLockstep _ _ harch with
            ⟨hn1, hn2⟩ |
            ⟨w, hf1, hf2, hdecN⟩ |
            ⟨w, i, hf1, hf2, hdec, _, hleak, hstep⟩ |
            ⟨w, i, hf1, hf2, hdec, hbr, hstep, _⟩
          · exact Or.inr
              ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
               { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
               by simp [specStep, hcp1, hnz1, hn1],
               by simp [specStep, hcp2, hnz2, hn2],
               ⟨htr, hsavedB, hrB⟩⟩
          · exact Or.inr
              ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
               { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
               by simp [specStep, hcp1, hnz1, hf1, hdecN],
               by simp [specStep, hcp2, hnz2, hf2, hdecN],
               ⟨htr, hsavedB, hrB⟩⟩
          · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
            · exact Or.inr
                ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
                 ⟨by rw [htr, hleak], hsavedB, hrB⟩⟩
            · exact Or.inr
                ⟨{ arch := s1', checkpoints := { cp1 with remaining := cp1.remaining - 1 } :: r1,
                   trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := s2', checkpoints := { cp2 with remaining := cp2.remaining - 1 } :: r2,
                   trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
                 ⟨by rw [htr, hleak], hb', ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩
          · have hleak := condBranch_instrLeakage_eq hbr hpcEq
            rcases hstep with ⟨hs1, hs2⟩ | ⟨n1, n2, hs1, hs2, hnb⟩
            · exact Or.inr
                ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
                 ⟨by rw [htr, hleak], hsavedB, hrB⟩⟩
            · exact Or.inr
                ⟨{ arch := n1, checkpoints := { cp1 with remaining := cp1.remaining - 1 } :: r1,
                   trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := n2, checkpoints := { cp2 with remaining := cp2.remaining - 1 } :: r2,
                   trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hs2],
                 ⟨by rw [htr, hleak], hnb, ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩
        | speculateBranch target depth =>
          rcases hslh.stepLockstep _ _ harch with
            ⟨hn1, hn2⟩ |
            ⟨w, hf1, hf2, hdecN⟩ |
            ⟨w, i, hf1, hf2, hdec, hnb, hleak, hstep⟩ |
            ⟨w, i, hf1, hf2, hdec, hbr, hstep, hspecTgt⟩
          · exact Or.inr
              ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
               { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
               by simp [specStep, hcp1, hnz1, hn1],
               by simp [specStep, hcp2, hnz2, hn2],
               ⟨htr, hsavedB, hrB⟩⟩
          · exact Or.inr
              ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace },
               { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace },
               by simp [specStep, hcp1, hnz1, hf1, hdecN],
               by simp [specStep, hcp2, hnz2, hf2, hdecN],
               ⟨htr, hsavedB, hrB⟩⟩
          · rcases hstep with ⟨hs1, hs2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
            · exact Or.inr
                ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hnb, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hnb, hs2],
                 ⟨by rw [htr, hleak], hsavedB, hrB⟩⟩
            · exact Or.inr
                ⟨{ arch := s1', checkpoints := { cp1 with remaining := cp1.remaining - 1 } :: r1,
                   trace := st1.trace ++ instrLeakage st1.arch i },
                 { arch := s2', checkpoints := { cp2 with remaining := cp2.remaining - 1 } :: r2,
                   trace := st2.trace ++ instrLeakage st2.arch i },
                 by simp [specStep, hcp1, hnz1, hf1, hdec, hnb, hs1],
                 by simp [specStep, hcp2, hnz2, hf2, hdec, hnb, hs2],
                 ⟨by rw [htr, hleak], hb', ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩
          · by_cases hvt : isValidBranchSpecTarget st1.arch.pc i target = true
            · have hvt2 : isValidBranchSpecTarget st2.arch.pc i target = true := by
                rw [← hpcEq]; exact hvt
              rcases hstep with ⟨hs1, hs2⟩ | ⟨n1, n2, hs1, hs2, hnb⟩
              · exact Or.inr
                  ⟨{ arch := cp1.savedArch, checkpoints := r1, trace := st1.trace ++ [.pcObs st1.arch.pc] },
                   { arch := cp2.savedArch, checkpoints := r2, trace := st2.trace ++ [.pcObs st2.arch.pc] },
                   by simp [specStep, hcp1, hnz1, hf1, hdec, hbr, hvt, hs1],
                   by simp [specStep, hcp2, hnz2, hf2, hdec, hbr, hvt2, hs2],
                   ⟨by rw [htr, hpcEq], hsavedB, hrB⟩⟩
              · exact Or.inr
                  ⟨{ arch := st1.arch.setPC target
                     checkpoints := { savedArch := n1, remaining := depth } ::
                       { cp1 with remaining := cp1.remaining - 1 } :: r1
                     trace := st1.trace ++ [.pcObs st1.arch.pc] },
                   { arch := st2.arch.setPC target
                     checkpoints := { savedArch := n2, remaining := depth } ::
                       { cp2 with remaining := cp2.remaining - 1 } :: r2
                     trace := st2.trace ++ [.pcObs st2.arch.pc] },
                   by simp [specStep, hcp1, hnz1, hf1, hdec, hbr, hvt, hs1],
                   by simp [specStep, hcp2, hnz2, hf2, hdec, hbr, hvt2, hs2],
                   ⟨by rw [htr, hpcEq], hspecTgt target hvt, ⟨rfl, hnb, ⟨by dsimp; omega, hsavedB, hrB⟩⟩⟩⟩
            · have hvtF : isValidBranchSpecTarget st1.arch.pc i target = false :=
                Bool.eq_false_iff.mpr hvt
              have hvtF2 : isValidBranchSpecTarget st2.arch.pc i target = false := by
                rw [← hpcEq]; exact hvtF
              exact Or.inl ⟨by simp [specStep, hcp1, hnz1, hf1, hdec, hbr, hvtF],
                            by simp [specStep, hcp2, hnz2, hf2, hdec, hbr, hvtF2]⟩

private theorem slh_masked_program_spec_stepN {prog : List InstWord} {pubMem : Word → Bool}
    {Inv : MachineState → MachineState → Prop}
    (hslh : SlhMaskedProgram prog pubMem Inv) (dirs : List SpecDirective)
    {st1 st2 : SpecState} (hb : SlhSpecInv Inv st1 st2) :
    (specStepN dirs st1 = none ∧ specStepN dirs st2 = none) ∨
    (∃ st1' st2', specStepN dirs st1 = some st1' ∧ specStepN dirs st2 = some st2' ∧
      SlhSpecInv Inv st1' st2') := by
  induction dirs generalizing st1 st2 with
  | nil => exact Or.inr ⟨st1, st2, rfl, rfl, hb⟩
  | cons d ds ih =>
    rcases slh_masked_program_spec_step hslh hb d with ⟨hn1, hn2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
    · exact Or.inl ⟨by simp [specStepN, hn1], by simp [specStepN, hn2]⟩
    · simp only [specStepN, hs1, hs2]
      exact ih hb'

/-- **General SLH Speculative Non-Interference Theorem (`slh_masked_program_speculative_ni`)**:
    For ANY RV64IM program `prog : List InstWord`, ANY public memory policy `pubMem`,
    and ANY SLH-masking invariant `Inv` satisfying `SlhMaskedProgram prog pubMem Inv`,
    starting from ANY two `Inv`-related initial states `(s1, s2)` and executing ANY
    adversarial directive sequence `dirs : List SpecDirective` (arbitrary branch
    mispredictions, nested speculation windows, budget-exhaustion rollbacks, and
    transient faults):
    Either both executions fail/halt together, OR both succeed with:
    1. Bit-for-bit identical `SpecLeakageTrace` (`t1.trace = t2.trace`),
    2. Identical program counter (`t1.arch.pc = t2.arch.pc`),
    3. Preserved SLH low-equivalence (`Inv t1.arch t2.arch`) and public memory agreement! -/
theorem slh_masked_program_speculative_ni
    {prog : List InstWord} {pubMem : Word → Bool}
    {Inv : MachineState → MachineState → Prop}
    (hslh : SlhMaskedProgram prog pubMem Inv)
    {s1 s2 : MachineState} (hinit : Inv s1 s2)
    (dirs : List SpecDirective) :
    (specStepN dirs (SpecState.ofArch s1) = none ∧
     specStepN dirs (SpecState.ofArch s2) = none) ∨
    (∃ t1 t2 : SpecState,
      specStepN dirs (SpecState.ofArch s1) = some t1 ∧
      specStepN dirs (SpecState.ofArch s2) = some t2 ∧
      t1.trace = t2.trace ∧
      t1.arch.pc = t2.arch.pc ∧
      Inv t1.arch t2.arch ∧
      (∀ a, pubMem a = true → t1.arch.mem a = t2.arch.mem a)) := by
  have h0 : SlhSpecInv Inv (SpecState.ofArch s1) (SpecState.ofArch s2) := ⟨rfl, hinit, trivial⟩
  rcases slh_masked_program_spec_stepN hslh dirs h0 with hnone | ⟨t1, t2, hs1, hs2, hb'⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨t1, t2, hs1, hs2, hb'.1, hslh.pcEq _ _ hb'.2.1, hb'.2.1,
      hslh.pubMemEq _ _ hb'.2.1⟩

/-- The 17-word branching SLH routine is a direct instance of `SlhMaskedProgram`,
    proving `slh_masked_program_speculative_ni` strictly generalizes the concrete routine! -/
theorem slhRoutine_is_slhMaskedProgram (len idx : U64) (hlenMax : len.toNat ≤ 2048) :
    SlhMaskedProgram slhRoutineWords (inPublicArray len.toNat) (SlhArchBisim len idx) where
  codeEq := fun _ _ hb => ⟨hb.1, hb.2.1⟩
  pcEq := fun _ _ hb => (slhArchBisim_pc_eq hb).1
  pubMemEq := fun _ _ hb => hb.2.2.1
  stepLockstep := fun _ _ hb => by
    rcases slh_arch_step_classify hlenMax hb with
      hnone | ⟨w, i, hf1, hf2, hdec, hnb, hleak, hst⟩ | ⟨w, i, hf1, hf2, hdec, hbr, _, hst, hspec⟩
    · exact Or.inl hnone
    · exact Or.inr (Or.inr (Or.inl ⟨w, i, hf1, hf2, hdec, hnb, hleak, hst⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨w, i, hf1, hf2, hdec, hbr, Or.inr hst, hspec⟩))

/-- A second, distinct SLH-masked RV64IM routine (`slhMaskedSelectWords`):
    branches on public flag `x11 == 0`, updates predicate mask `x6` along both
    paths, masks a public-keyed return computation `x10` without reading any secret
    register `x12..x31` or secret memory, demonstrating generality of
    `slh_masked_program_speculative_ni` beyond the 17-word lookup routine. -/
def slhMaskedSelectInstrs : List Instr :=
  [ .BEQ  .x11 .x0  16#13     -- +0  (k=0): if x11 == 0 jump to +16
  , .SLTU .x5  .x0  .x11      -- +4  (k=1): x5 := (x11 != 0) ? 1 : 0
  , .SUB  .x6  .x0  .x5       -- +8  (k=2): x6 := mask
  , .AND  .x10 .x10 .x6       -- +12 (k=3): x10 := x10 & mask
  , .JALR .x0  .x1  0#12      -- +16 (k=4): return
  ]

def slhMaskedSelectWords : List InstWord :=
  slhMaskedSelectInstrs.map encode

private def SlhSelectInv (pubArg pubFlag : U64) (s1 s2 : MachineState) : Prop :=
  s1.code = loadWords CODE_BASE slhMaskedSelectWords ∧
  s2.code = loadWords CODE_BASE slhMaskedSelectWords ∧
  s1.getReg .x1 = HALT_ADDR ∧ s2.getReg .x1 = HALT_ADDR ∧
  s1.getReg .x11 = pubFlag ∧ s2.getReg .x11 = pubFlag ∧
  ( (s1.pc = CODE_BASE ∧ s2.pc = CODE_BASE ∧
     s1.getReg .x10 = pubArg ∧ s2.getReg .x10 = pubArg) ∨
    (s1.pc = CODE_BASE + 4#64 ∧ s2.pc = CODE_BASE + 4#64 ∧
     s1.getReg .x10 = pubArg ∧ s2.getReg .x10 = pubArg) ∨
    (s1.pc = CODE_BASE + 8#64 ∧ s2.pc = CODE_BASE + 8#64 ∧
     s1.getReg .x10 = pubArg ∧ s2.getReg .x10 = pubArg ∧
     s1.getReg .x5 = s2.getReg .x5) ∨
    (s1.pc = CODE_BASE + 12#64 ∧ s2.pc = CODE_BASE + 12#64 ∧
     s1.getReg .x10 = pubArg ∧ s2.getReg .x10 = pubArg ∧
     s1.getReg .x6 = s2.getReg .x6) ∨
    (s1.pc = CODE_BASE + 16#64 ∧ s2.pc = CODE_BASE + 16#64 ∧
     s1.getReg .x10 = s2.getReg .x10) ∨
    (s1.pc = HALT_ADDR ∧ s2.pc = HALT_ADDR ∧
     s1.getReg .x10 = s2.getReg .x10) )

private theorem slhSelect_code_at (k : Nat) (hk : k < 5) :
    loadWords CODE_BASE slhMaskedSelectWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
      some (encode slhMaskedSelectInstrs[k]) := by
  simpa [slhMaskedSelectWords] using
    loadWords_map_encode CODE_BASE slhMaskedSelectInstrs k hk (by omega)

private theorem slhSelect_code_halt :
    loadWords CODE_BASE slhMaskedSelectWords HALT_ADDR = none := by
  have hsub : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
  simp [loadWords, hsub, slhMaskedSelectWords, slhMaskedSelectInstrs]

theorem slhMaskedSelect_is_slhMaskedProgram (pubArg pubFlag : U64) :
    SlhMaskedProgram slhMaskedSelectWords (fun _ => false) (SlhSelectInv pubArg pubFlag) where
  codeEq := fun _ _ hb => ⟨hb.1, hb.2.1⟩
  pcEq := fun _ _ hb => by
    rcases hb.2.2.2.2.2.2 with h | h | h | h | h | h <;> exact h.1.trans h.2.1.symm
  pubMemEq := fun _ _ _ _ hf => Bool.noConfusion hf
  stepLockstep := fun s1 s2 hb => by
    rcases hb with ⟨hcd1, hcd2, hx1_1, hx1_2, hx11_1, hx11_2, hc⟩
    have hfetch : ∀ (k : Nat) (hk : k < 5) (s : MachineState),
        s.code = loadWords CODE_BASE slhMaskedSelectWords →
        s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
        s.code s.pc = some (encode slhMaskedSelectInstrs[k]) := fun k hk s hc' hp => by
      rw [hc', hp]; exact slhSelect_code_at k hk
    have hsext0 : BitVec.signExtend 64 (0#12) = 0#64 := by decide
    have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    have halH : isAlignedPC HALT_ADDR = true := by decide
    rcases hc with c0 | c1 | c2 | c3 | c4 | c5
    · -- k=0: BEQ x11, x0, +16
      rcases c0 with ⟨hpc1, hpc2, hx10_1, hx10_2⟩
      have hf1 := hfetch 0 (by omega) s1 hcd1 (by simpa using hpc1)
      have hf2 := hfetch 0 (by omega) s2 hcd2 (by simpa using hpc2)
      dsimp only [slhMaskedSelectInstrs, List.getElem_cons_zero] at hf1 hf2
      have hv16 : (16#13 : BitVec 13).toNat % 2 = 0 := by decide
      have htgt16 : CODE_BASE + BitVec.signExtend 64 16#13 = CODE_BASE + 16#64 := by decide
      have hal16 : isAlignedPC (CODE_BASE + 16#64) = true := by decide
      have hst1 := step_BEQ s1 .x11 .x0 16#13 hf1 hv16 (fun _ => by rw [hpc1, htgt16]; exact hal16)
      have hst2 := step_BEQ s2 .x11 .x0 16#13 hf2 hv16 (fun _ => by rw [hpc2, htgt16]; exact hal16)
      refine Or.inr (Or.inr (Or.inr ⟨_, _, hf1, hf2, decode_encode _ hv16, rfl, Or.inr ⟨_, _, hst1, hst2, ?_⟩, ?_⟩))
      · refine ⟨by simp [hcd1], by simp [hcd2], by simp [hx1_1], by simp [hx1_2],
          by simp [hx11_1], by simp [hx11_2], ?_⟩
        by_cases hz : pubFlag = 0#64
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hx11_1, hz, hpc1],
            by simp [hx11_2, hz, hpc2], by simp [hx10_1, hx10_2]⟩))))
        · have hne1 : s1.getReg .x11 ≠ 0#64 := by rw [hx11_1]; exact hz
          have hne2 : s2.getReg .x11 ≠ 0#64 := by rw [hx11_2]; exact hz
          exact Or.inr (Or.inl ⟨by simp [hne1, hpc1], by simp [hne2, hpc2],
            by simp [hx10_1], by simp [hx10_2]⟩)
      · intro target htgt
        unfold isValidBranchSpecTarget condBranchTakenTarget at htgt
        simp only [hpc1, htgt16, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htgt
        refine ⟨by simp [hcd1], by simp [hcd2], by simp [hx1_1], by simp [hx1_2],
          by simp [hx11_1], by simp [hx11_2], ?_⟩
        rcases htgt.2 with rfl | rfl
        · exact Or.inr (Or.inl ⟨by simp, by simp, by simp [hx10_1], by simp [hx10_2]⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, by simp, by simp [hx10_1, hx10_2]⟩))))
    · -- k=1: SLTU x5, x0, x11
      rcases c1 with ⟨hpc1, hpc2, hx10_1, hx10_2⟩
      have hf1 := hfetch 1 (by omega) s1 hcd1 (by simpa using hpc1)
      have hf2 := hfetch 1 (by omega) s2 hcd2 (by simpa using hpc2)
      dsimp only [slhMaskedSelectInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
      have h44 : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
      refine Or.inr (Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
        by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
        Or.inr ⟨_, _, step_SLTU s1 .x5 .x0 .x11 hf1, step_SLTU s2 .x5 .x0 .x11 hf2, ?_⟩⟩))
      refine ⟨by simp [hcd1], by simp [hcd2], by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], ?_⟩
      exact Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h44], by simp [hpc2, h44],
        by simp [hx10_1], by simp [hx10_2], by simp [hx11_1, hx11_2]⟩))
    · -- k=2: SUB x6, x0, x5
      rcases c2 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx5Eq⟩
      have hf1 := hfetch 2 (by omega) s1 hcd1 (by simpa using hpc1)
      have hf2 := hfetch 2 (by omega) s2 hcd2 (by simpa using hpc2)
      dsimp only [slhMaskedSelectInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
      have h84 : CODE_BASE + 8#64 + 4#64 = CODE_BASE + 12#64 := by decide
      refine Or.inr (Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
        by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
        Or.inr ⟨_, _, step_SUB s1 .x6 .x0 .x5 hf1, step_SUB s2 .x6 .x0 .x5 hf2, ?_⟩⟩))
      refine ⟨by simp [hcd1], by simp [hcd2], by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h84], by simp [hpc2, h84],
        by simp [hx10_1], by simp [hx10_2], by simp [hx5Eq]⟩)))
    · -- k=3: AND x10, x10, x6
      rcases c3 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6Eq⟩
      have hf1 := hfetch 3 (by omega) s1 hcd1 (by simpa using hpc1)
      have hf2 := hfetch 3 (by omega) s2 hcd2 (by simpa using hpc2)
      dsimp only [slhMaskedSelectInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
      have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
      refine Or.inr (Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
        by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
        Or.inr ⟨_, _, step_AND s1 .x10 .x10 .x6 hf1, step_AND s2 .x10 .x10 .x6 hf2, ?_⟩⟩))
      refine ⟨by simp [hcd1], by simp [hcd2], by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h124], by simp [hpc2, h124],
        by simp [hx10_1, hx10_2, hx6Eq]⟩))))
    · -- k=4: JALR x0, x1, 0
      rcases c4 with ⟨hpc1, hpc2, hx10Eq⟩
      have hf1 := hfetch 4 (by omega) s1 hcd1 (by simpa using hpc1)
      have hf2 := hfetch 4 (by omega) s2 hcd2 (by simpa using hpc2)
      dsimp only [slhMaskedSelectInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf1 hf2
      have ha1 : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hx1_1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
      have ha2 : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hx1_2, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
      refine Or.inr (Or.inr (Or.inl ⟨_, _, hf1, hf2, decode_encode _ trivial, rfl,
        by simp [instrLeakage, instrMemAddr, instrDivOperands, hpc1, hpc2],
        Or.inr ⟨_, _, step_JALR s1 .x0 .x1 0#12 hf1 ha1, step_JALR s2 .x0 .x1 0#12 hf2 ha2, ?_⟩⟩))
      refine ⟨by simp [hcd1], by simp [hcd2], by simp [hx1_1], by simp [hx1_2],
        by simp [hx11_1], by simp [hx11_2], ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hx1_1, hsext0, hHaltAnd],
        by simp [hx1_2, hsext0, hHaltAnd], by simp [hx10Eq]⟩))))
    · -- Halted at HALT_ADDR
      rcases c5 with ⟨hpc1, hpc2, _⟩
      exact Or.inl ⟨by rw [hcd1, hpc1]; exact slhSelect_code_halt,
                    by rw [hcd2, hpc2]; exact slhSelect_code_halt⟩

/-- Speculative non-interference for the second distinct SLH-masked routine
    `slhMaskedSelectWords`, proved in 2 lines via `slh_masked_program_speculative_ni`! -/
theorem slhMaskedSelect_speculative_ni (pubArg pubFlag : U64)
    (secRegs1 secRegs2 : Reg → Word) (mem1 mem2 : Word → BitVec 8)
    (dirs : List SpecDirective) :
    let mkSt (sr : Reg → Word) (m : Word → BitVec 8) : MachineState :=
      { regs := fun r => match r with
          | .x1 => HALT_ADDR | .x10 => pubArg | .x11 => pubFlag | _ => sr r
        mem := m, code := loadWords CODE_BASE slhMaskedSelectWords,
        pc := CODE_BASE, cost := CostVec.zero }
    (specStepN dirs (SpecState.ofArch (mkSt secRegs1 mem1)) = none ∧
     specStepN dirs (SpecState.ofArch (mkSt secRegs2 mem2)) = none) ∨
    (∃ t1 t2 : SpecState,
      specStepN dirs (SpecState.ofArch (mkSt secRegs1 mem1)) = some t1 ∧
      specStepN dirs (SpecState.ofArch (mkSt secRegs2 mem2)) = some t2 ∧
      t1.trace = t2.trace ∧ t1.arch.pc = t2.arch.pc) := by
  dsimp only
  have hinit : SlhSelectInv pubArg pubFlag
      { regs := fun r => match r with | .x1 => HALT_ADDR | .x10 => pubArg | .x11 => pubFlag | _ => secRegs1 r
        mem := mem1, code := loadWords CODE_BASE slhMaskedSelectWords, pc := CODE_BASE, cost := CostVec.zero }
      { regs := fun r => match r with | .x1 => HALT_ADDR | .x10 => pubArg | .x11 => pubFlag | _ => secRegs2 r
        mem := mem2, code := loadWords CODE_BASE slhMaskedSelectWords, pc := CODE_BASE, cost := CostVec.zero } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  rcases slh_masked_program_speculative_ni (slhMaskedSelect_is_slhMaskedProgram pubArg pubFlag) hinit dirs with
    hnone | ⟨t1, t2, h1, h2, htr, hpc, _, _⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨t1, t2, h1, h2, htr, hpc⟩

/-! ### Unhardened Spectre v1 Victim & Speculative Leak Witness -/

/-- Unhardened Spectre-v1 bounds-check victim routine (RV64IM):
    branches past the lookup if `idx ≥ len`, then performs a dependent probe
    load `mem[OUT_BASE + mem[IN_BASE + idx * 8] * 8]`. Architecturally safe
    when `idx ≥ len`, but leaks out-of-bounds secrets under branch misprediction! -/
def spectreV1VictimInstrs : List Instr :=
  [ .BGEU .x12 .x11 28#13      -- +0:  if idx ≥ len, branch to +28 (JALR)
  , .SLLI .x5  .x12 3#6        -- +4:  x5 := idx * 8
  , .ADD  .x5  .x10 .x5        -- +8:  x5 := IN_BASE + idx * 8 (OOB under speculation!)
  , .LD   .x6  .x5  0#12       -- +12: x6 := mem[IN_BASE + idx * 8] (secret word!)
  , .SLLI .x6  .x6  3#6        -- +16: x6 := secret * 8
  , .ADD  .x7  .x16 .x6        -- +20: x7 := OUT_BASE + secret * 8
  , .LD   .x8  .x7  0#12       -- +24: probe load -> memAddrObs (OUT_BASE + secret * 8)!
  , .JALR .x0  .x1  0#12       -- +28: return to HALT_ADDR
  ]

def spectreV1VictimWords : List InstWord :=
  spectreV1VictimInstrs.map encode

/-- Initial RV64IM state for `spectreV1VictimWords` with `len = 1`, out-of-bounds
    index `idx = 2`, public word `0` at `IN_BASE`, and secret word `secret` at
    out-of-bounds address `IN_BASE + 16`. -/
def initSpectreVictim (secret : U64) : MachineState :=
  { regs := fun r =>
      match r with
      | .x1  => HALT_ADDR
      | .x10 => IN_BASE
      | .x11 => 1#64
      | .x12 => 2#64
      | .x16 => OUT_BASE
      | _    => 0#64
    mem  := writeDword (fun _ => 0#8) (IN_BASE + 16#64) secret
    code := loadWords CODE_BASE spectreV1VictimWords
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Adversarial Spectre-v1 directive sequence: mispredict `BGEU` as not-taken
    (speculate into `CODE_BASE + 4` for 6 instructions), execute the transient
    out-of-bounds secret load and dependent probe load, roll back, and return. -/
def spectreV1AttackDirs : List SpecDirective :=
  [ .speculateBranch (CODE_BASE + 4#64) 6
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .rollback
  , .stepNormal
  ]

private theorem spectre_code_at (k : Nat) (hk : k < 8) :
    loadWords CODE_BASE spectreV1VictimWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
      some (encode spectreV1VictimInstrs[k]) := by
  simpa [spectreV1VictimWords] using
    loadWords_map_encode CODE_BASE spectreV1VictimInstrs k hk (by omega)

/-- **Spectre v1 Speculative Leak Witness (`spectre_v1_leak_witness`)**:
    Two runs of the unhardened bounds-checked victim agree on ALL public memory
    (`[IN_BASE, IN_BASE + 8)`) and differ ONLY in the out-of-bounds secret word
    at `IN_BASE + 16` (`1#64` vs `2#64`):
    1. Under normal (non-speculative) execution, both runs halt identically with
       identical architectural trace (zero architectural leak!).
    2. Under `spectreV1AttackDirs` (mispredicting `BGEU`), both runs succeed and
       roll back to `HALT_ADDR`, YET their microarchitectural `SpecLeakageTrace`s
       strictly differ (`t1.trace ≠ t2.trace`), directly leaking the secret via
       `.memAddrObs (OUT_BASE + 8#64)` vs `.memAddrObs (OUT_BASE + 16#64)`! -/
theorem spectre_v1_leak_witness :
    let s1 := SpecState.ofArch (initSpectreVictim 1#64)
    let s2 := SpecState.ofArch (initSpectreVictim 2#64)
    PubMemAgrees 1 s1.arch.mem s2.arch.mem ∧
    (∃ n1 n2,
      specStepN [.stepNormal, .stepNormal] s1 = some n1 ∧
      specStepN [.stepNormal, .stepNormal] s2 = some n2 ∧
      n1.arch.pc = HALT_ADDR ∧ n2.arch.pc = HALT_ADDR ∧
      n1.trace = n2.trace) ∧
    (∃ t1 t2,
      specStepN spectreV1AttackDirs s1 = some t1 ∧
      specStepN spectreV1AttackDirs s2 = some t2 ∧
      t1.arch.pc = HALT_ADDR ∧ t2.arch.pc = HALT_ADDR ∧
      SpecLeakageEvent.memAddrObs (OUT_BASE + 8#64) ∈ t1.trace ∧
      SpecLeakageEvent.memAddrObs (OUT_BASE + 16#64) ∈ t2.trace ∧
      t1.trace ≠ t2.trace) := by
  have hpub : PubMemAgrees 1
      (initSpectreVictim 1#64).mem (initSpectreVictim 2#64).mem := by
    intro a ha
    unfold inPublicArray at ha
    rw [decide_eq_true_eq] at ha
    have hdisj : a.toNat < (IN_BASE + 16#64).toNat := by
      have hib : IN_BASE.toNat = 0x40000000 := rfl
      have h16 : (IN_BASE + 16#64).toNat = 0x40000010 := by decide
      omega
    have hne : ∀ k : Nat, k < 8 → a ≠ (IN_BASE + 16#64) + BitVec.ofNat 64 k := by
      intro k hk heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      have h16 : (IN_BASE + 16#64).toNat = 0x40000010 := by decide
      omega
    have h0 : a ≠ IN_BASE + 16#64 := fun h => by
      have := congrArg BitVec.toNat h; omega
    have h1 := hne 1 (by omega)
    have h2 := hne 2 (by omega)
    have h3 := hne 3 (by omega)
    have h4 := hne 4 (by omega)
    have h5 := hne 5 (by omega)
    have h6 := hne 6 (by omega)
    have h7 := hne 7 (by omega)
    simp [initSpectreVictim, writeDword, writeByte, h0, h1, h2, h3, h4, h5, h6, h7]
  have hdec0 : decode (encode (.BGEU .x12 .x11 28#13)) = some (.BGEU .x12 .x11 28#13) :=
    decode_encode (.BGEU .x12 .x11 28#13) (show (28#13 : BitVec 13).toNat % 2 = 0 by decide)
  have hdec1 : decode (encode (.SLLI .x5 .x12 3#6)) = some (.SLLI .x5 .x12 3#6) :=
    decode_encode _ trivial
  have hdec2 : decode (encode (.ADD .x5 .x10 .x5)) = some (.ADD .x5 .x10 .x5) :=
    decode_encode _ trivial
  have hdec3 : decode (encode (.LD .x6 .x5 0#12)) = some (.LD .x6 .x5 0#12) :=
    decode_encode _ trivial
  have hdec4 : decode (encode (.SLLI .x6 .x6 3#6)) = some (.SLLI .x6 .x6 3#6) :=
    decode_encode _ trivial
  have hdec5 : decode (encode (.ADD .x7 .x16 .x6)) = some (.ADD .x7 .x16 .x6) :=
    decode_encode _ trivial
  have hdec6 : decode (encode (.LD .x8 .x7 0#12)) = some (.LD .x8 .x7 0#12) :=
    decode_encode _ trivial
  have hdec7 : decode (encode (.JALR .x0 .x1 0#12)) = some (.JALR .x0 .x1 0#12) :=
    decode_encode _ trivial
  have hal28 : isAlignedPC (CODE_BASE + BitVec.signExtend 64 28#13) = true := by decide
  have hvt4  : isValidBranchSpecTarget CODE_BASE (.BGEU .x12 .x11 28#13) (CODE_BASE + 4#64) = true := by
    unfold isValidBranchSpecTarget condBranchTakenTarget
    have hal4 : isAlignedPC (CODE_BASE + 4#64) = true := by decide
    simp [hal4]
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have halH  : isAlignedPC HALT_ADDR = true := by decide
  have hsext0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
  have hultF : BitVec.ult (2#64 : U64) 1#64 = false := by decide
  have h2sh3 : (2#64 : U64) <<< 3 = 16#64 := by decide
  have h44 : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
  have h84 : CODE_BASE + 8#64 + 4#64 = CODE_BASE + 12#64 := by decide
  have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
  have h164 : CODE_BASE + 16#64 + 4#64 = CODE_BASE + 20#64 := by decide
  have h204 : CODE_BASE + 20#64 + 4#64 = CODE_BASE + 24#64 := by decide
  have hvaOob : isValidAlignedAddr (IN_BASE + 16#64) 8 = true := by decide
  have hcodeAt : ∀ (st : MachineState) (k : Nat) (hk : k < 8),
      st.code = loadWords CODE_BASE spectreV1VictimWords →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
      st.code st.pc = some (encode spectreV1VictimInstrs[k]) := fun st k hk hc hp => by
    rw [hc, hp]; exact spectre_code_at k hk
  have hnorm : ∀ sec : U64,
      ∃ n : SpecState,
        specStepN [.stepNormal, .stepNormal] (SpecState.ofArch (initSpectreVictim sec)) = some n ∧
        n.arch.pc = HALT_ADDR ∧
        n.trace = [.pcObs CODE_BASE, .pcObs (CODE_BASE + 28#64)] := by
    intro sec
    have hf0 : (initSpectreVictim sec).code (initSpectreVictim sec).pc =
        some (encode (.BGEU .x12 .x11 28#13)) :=
      hcodeAt (initSpectreVictim sec) 0 (by omega) rfl (by simp [initSpectreVictim])
    simp only [specStepN_cons, specStep, SpecState.ofArch]
    rw [hf0]; dsimp only
    rw [hdec0]; dsimp only
    rw [step_BGEU (initSpectreVictim sec) .x12 .x11 28#13 hf0 (by decide) (fun _ => hal28)]
    dsimp only [Option.bind]
    have hpcStep : ((initSpectreVictim sec).setPC
        (if !BitVec.ult ((initSpectreVictim sec).getReg .x12) ((initSpectreVictim sec).getReg .x11)
         then (initSpectreVictim sec).pc + BitVec.signExtend 64 28#13
         else (initSpectreVictim sec).pc + 4#64)).addCost { branch := 1 } =
        ((initSpectreVictim sec).setPC (CODE_BASE + 28#64)).addCost { branch := 1 } := by
      simp [initSpectreVictim, MachineState.getReg, hultF]
    rw [hpcStep, specStepN_cons]
    dsimp only [specStep]
    have hf7 : (((initSpectreVictim sec).setPC (CODE_BASE + 28#64)).addCost { branch := 1 }).code
        (((initSpectreVictim sec).setPC (CODE_BASE + 28#64)).addCost { branch := 1 }).pc =
        some (encode (.JALR .x0 .x1 0#12)) :=
      hcodeAt _ 7 (by omega) rfl rfl
    rw [hf7]; dsimp only
    rw [hdec7]; dsimp only
    rw [step_JALR _ .x0 .x1 0#12 hf7 (by simp [initSpectreVictim, MachineState.getReg, hHaltAnd, halH])]
    dsimp only [Option.bind, specStepN]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [initSpectreVictim, MachineState.getReg, hHaltAnd]
    · simp [initSpectreVictim, instrLeakage, instrMemAddr, instrDivOperands]
  have hspec : ∀ sec : U64,
      isValidAlignedAddr (OUT_BASE + (sec <<< 3)) 8 = true →
      ∃ t : SpecState,
        specStepN spectreV1AttackDirs (SpecState.ofArch (initSpectreVictim sec)) = some t ∧
        t.arch.pc = HALT_ADDR ∧
        SpecLeakageEvent.memAddrObs (OUT_BASE + (sec <<< 3)) ∈ t.trace ∧
        t.trace =
          [ .pcObs CODE_BASE
          , .pcObs (CODE_BASE + 4#64)
          , .pcObs (CODE_BASE + 8#64)
          , .pcObs (CODE_BASE + 12#64)
          , .memAddrObs (IN_BASE + 16#64)
          , .pcObs (CODE_BASE + 16#64)
          , .pcObs (CODE_BASE + 20#64)
          , .pcObs (CODE_BASE + 24#64)
          , .memAddrObs (OUT_BASE + (sec <<< 3))
          , .pcObs (CODE_BASE + 28#64) ] := by
    intro sec hvaProbe
    let v0 := initSpectreVictim sec
    have hv0_x1  : v0.getReg .x1  = HALT_ADDR := rfl
    have hv0_x10 : v0.getReg .x10 = IN_BASE   := rfl
    have hv0_x11 : v0.getReg .x11 = 1#64      := rfl
    have hv0_x12 : v0.getReg .x12 = 2#64      := rfl
    have hv0_x16 : v0.getReg .x16 = OUT_BASE  := rfl
    have hv0_pc  : v0.pc          = CODE_BASE := rfl
    have hv0_cd  : v0.code        = loadWords CODE_BASE spectreV1VictimWords := rfl
    have hv0_mem : v0.mem         = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec := rfl
    have htrans : ∀ (arch saved : MachineState) (rem : Nat) (tr : SpecLeakageTrace)
        (k : Nat) (hk : k < 8) (s' : MachineState),
        rem ≠ 0 →
        arch.code arch.pc = some (encode spectreV1VictimInstrs[k]) →
        decode (encode spectreV1VictimInstrs[k]) = some spectreV1VictimInstrs[k] →
        step arch = some s' →
        specStep { arch := arch, checkpoints := [{ savedArch := saved, remaining := rem }], trace := tr }
          .stepNormal =
        some { arch := s'
               checkpoints := [{ savedArch := saved, remaining := rem - 1 }]
               trace := tr ++ instrLeakage arch spectreV1VictimInstrs[k] } := by
      intro arch saved rem tr k hk s' hne hf hd hs
      have hbeq : (rem == 0) = false := beq_false_of_ne hne
      simp [specStep, hbeq, hf, hd, hs]
    let tr0 : SpecLeakageTrace := [.pcObs CODE_BASE]
    let tr1 : SpecLeakageTrace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)]
    let tr2 : SpecLeakageTrace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)]
    let tr3 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64) ]
    let tr4 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64), .pcObs (CODE_BASE + 16#64) ]
    let tr5 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64), .pcObs (CODE_BASE + 16#64)
      , .pcObs (CODE_BASE + 20#64) ]
    let tr6 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64), .pcObs (CODE_BASE + 16#64)
      , .pcObs (CODE_BASE + 20#64), .pcObs (CODE_BASE + 24#64), .memAddrObs (OUT_BASE + (sec <<< 3)) ]
    obtain ⟨savedArch, a0, hstep0, hsav_cd, hsav_pc, hsav_x1, ha0_cd, ha0_pc, ha0_mem, ha0_x10, ha0_x12, ha0_x16⟩ :
        ∃ savedArch a0 : MachineState,
          specStep (SpecState.ofArch v0) (.speculateBranch (CODE_BASE + 4#64) 6) =
            some { arch := a0, checkpoints := [{ savedArch := savedArch, remaining := 6 }], trace := tr0 } ∧
          savedArch.code = loadWords CODE_BASE spectreV1VictimWords ∧
          savedArch.pc = CODE_BASE + 28#64 ∧
          savedArch.getReg .x1 = HALT_ADDR ∧
          a0.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a0.pc = CODE_BASE + 4#64 ∧
          a0.mem = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec ∧
          a0.getReg .x10 = IN_BASE ∧
          a0.getReg .x12 = 2#64 ∧
          a0.getReg .x16 = OUT_BASE := by
      refine ⟨(v0.setPC (CODE_BASE + 28#64)).addCost { branch := 1 }, v0.setPC (CODE_BASE + 4#64), ?_,
        by simp [hv0_cd], by simp, by simp [hv0_x1], by simp [hv0_cd], by simp, by simp [hv0_mem],
        by simp [hv0_x10], by simp [hv0_x12], by simp [hv0_x16]⟩
      have hf0 := hcodeAt v0 0 (by omega) hv0_cd (by simp [hv0_pc])
      dsimp only [spectreV1VictimInstrs, List.getElem_cons_zero] at hf0
      have hvt4' : isValidBranchSpecTarget v0.pc (.BGEU .x12 .x11 28#13) (CODE_BASE + 4#64) = true := hvt4
      simp only [specStep, SpecState.ofArch, hf0, hdec0, isCondBranch, ↓reduceIte, hvt4']
      rw [step_BGEU v0 .x12 .x11 28#13 hf0 (by decide) (fun _ => by simpa [hv0_pc] using hal28)]
      simp [tr0, hv0_x12, hv0_x11, hv0_pc, hultF]
    obtain ⟨a1, hstep1, ha1_cd, ha1_pc, ha1_mem, ha1_x5, ha1_x10, ha1_x16⟩ :
        ∃ a1 : MachineState,
          specStep { arch := a0, checkpoints := [{ savedArch := savedArch, remaining := 6 }], trace := tr0 } .stepNormal =
            some { arch := a1, checkpoints := [{ savedArch := savedArch, remaining := 5 }], trace := tr1 } ∧
          a1.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a1.pc = CODE_BASE + 8#64 ∧
          a1.mem = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec ∧
          a1.getReg .x5 = 16#64 ∧
          a1.getReg .x10 = IN_BASE ∧
          a1.getReg .x16 = OUT_BASE := by
      refine ⟨((a0.setReg .x5 16#64).setPC (CODE_BASE + 8#64)).addCost { alu := 1 }, ?_,
        by simp [ha0_cd], by simp, by simp [ha0_mem], by simp, by simp [ha0_x10], by simp [ha0_x16]⟩
      have hf := hcodeAt a0 1 (by omega) ha0_cd ha0_pc
      have hs : step a0 = some (((a0.setReg .x5 16#64).setPC (CODE_BASE + 8#64)).addCost { alu := 1 }) := by
        rw [step_SLLI a0 .x5 .x12 3#6 hf]
        simp [ha0_pc, h44, ha0_x12, h2sh3]
      have h := htrans a0 savedArch 6 tr0 1 (by omega) _ (by omega) hf hdec1 hs
      simp only [ha0_pc, instrLeakage, instrMemAddr, instrDivOperands, spectreV1VictimInstrs,
        List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    obtain ⟨a2, hstep2, ha2_cd, ha2_pc, ha2_mem, ha2_x5, ha2_x16⟩ :
        ∃ a2 : MachineState,
          specStep { arch := a1, checkpoints := [{ savedArch := savedArch, remaining := 5 }], trace := tr1 } .stepNormal =
            some { arch := a2, checkpoints := [{ savedArch := savedArch, remaining := 4 }], trace := tr2 } ∧
          a2.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a2.pc = CODE_BASE + 12#64 ∧
          a2.mem = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec ∧
          a2.getReg .x5 = IN_BASE + 16#64 ∧
          a2.getReg .x16 = OUT_BASE := by
      refine ⟨((a1.setReg .x5 (IN_BASE + 16#64)).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }, ?_,
        by simp [ha1_cd], by simp, by simp [ha1_mem], by simp, by simp [ha1_x16]⟩
      have hf := hcodeAt a1 2 (by omega) ha1_cd ha1_pc
      have hs : step a1 = some (((a1.setReg .x5 (IN_BASE + 16#64)).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }) := by
        rw [step_ADD a1 .x5 .x10 .x5 hf]
        simp [ha1_pc, h84, ha1_x10, ha1_x5]
      have h := htrans a1 savedArch 5 tr1 2 (by omega) _ (by omega) hf hdec2 hs
      simp only [ha1_pc, instrLeakage, instrMemAddr, instrDivOperands, spectreV1VictimInstrs,
        List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    obtain ⟨a3, hstep3, ha3_cd, ha3_pc, ha3_x6, ha3_x16⟩ :
        ∃ a3 : MachineState,
          specStep { arch := a2, checkpoints := [{ savedArch := savedArch, remaining := 4 }], trace := tr2 } .stepNormal =
            some { arch := a3, checkpoints := [{ savedArch := savedArch, remaining := 3 }], trace := tr3 } ∧
          a3.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a3.pc = CODE_BASE + 16#64 ∧
          a3.getReg .x6 = sec ∧
          a3.getReg .x16 = OUT_BASE := by
      refine ⟨((a2.setReg .x6 sec).setPC (CODE_BASE + 16#64)).addCost { mem := 1 }, ?_,
        by simp [ha2_cd], by simp, by simp, by simp [ha2_x16]⟩
      have hf := hcodeAt a2 3 (by omega) ha2_cd ha2_pc
      have hv : isValidAlignedAddr (a2.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [ha2_x5, hsext0, BitVec.add_zero]; exact hvaOob
      have hs : step a2 = some (((a2.setReg .x6 sec).setPC (CODE_BASE + 16#64)).addCost { mem := 1 }) := by
        rw [step_LD a2 .x6 .x5 0#12 hf hv]
        simp [ha2_pc, h124, ha2_x5, hsext0, ha2_mem, readDword_writeDword_same]
      have h := htrans a2 savedArch 4 tr2 3 (by omega) _ (by omega) hf hdec3 hs
      simp only [ha2_pc, ha2_x5, hsext0, BitVec.add_zero, instrLeakage, instrMemAddr,
        spectreV1VictimInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    obtain ⟨a4, hstep4, ha4_cd, ha4_pc, ha4_x6, ha4_x16⟩ :
        ∃ a4 : MachineState,
          specStep { arch := a3, checkpoints := [{ savedArch := savedArch, remaining := 3 }], trace := tr3 } .stepNormal =
            some { arch := a4, checkpoints := [{ savedArch := savedArch, remaining := 2 }], trace := tr4 } ∧
          a4.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a4.pc = CODE_BASE + 20#64 ∧
          a4.getReg .x6 = (sec <<< 3) ∧
          a4.getReg .x16 = OUT_BASE := by
      refine ⟨((a3.setReg .x6 (sec <<< 3)).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }, ?_,
        by simp [ha3_cd], by simp, by simp, by simp [ha3_x16]⟩
      have hf := hcodeAt a3 4 (by omega) ha3_cd ha3_pc
      have hs : step a3 = some (((a3.setReg .x6 (sec <<< 3)).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }) := by
        rw [step_SLLI a3 .x6 .x6 3#6 hf]
        simp [ha3_pc, h164, ha3_x6]
      have h := htrans a3 savedArch 3 tr3 4 (by omega) _ (by omega) hf hdec4 hs
      simp only [ha3_pc, instrLeakage, instrMemAddr, instrDivOperands, spectreV1VictimInstrs,
        List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    obtain ⟨a5, hstep5, ha5_cd, ha5_pc, ha5_x7⟩ :
        ∃ a5 : MachineState,
          specStep { arch := a4, checkpoints := [{ savedArch := savedArch, remaining := 2 }], trace := tr4 } .stepNormal =
            some { arch := a5, checkpoints := [{ savedArch := savedArch, remaining := 1 }], trace := tr5 } ∧
          a5.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a5.pc = CODE_BASE + 24#64 ∧
          a5.getReg .x7 = OUT_BASE + (sec <<< 3) := by
      refine ⟨((a4.setReg .x7 (OUT_BASE + (sec <<< 3))).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }, ?_,
        by simp [ha4_cd], by simp, by simp⟩
      have hf := hcodeAt a4 5 (by omega) ha4_cd ha4_pc
      have hs : step a4 = some (((a4.setReg .x7 (OUT_BASE + (sec <<< 3))).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }) := by
        rw [step_ADD a4 .x7 .x16 .x6 hf]
        simp [ha4_pc, h204, ha4_x16, ha4_x6]
      have h := htrans a4 savedArch 2 tr4 5 (by omega) _ (by omega) hf hdec5 hs
      simp only [ha4_pc, instrLeakage, instrMemAddr, instrDivOperands, spectreV1VictimInstrs,
        List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    obtain ⟨a6, hstep6⟩ :
        ∃ a6 : MachineState,
          specStep { arch := a5, checkpoints := [{ savedArch := savedArch, remaining := 1 }], trace := tr5 } .stepNormal =
            some { arch := a6, checkpoints := [{ savedArch := savedArch, remaining := 0 }], trace := tr6 } := by
      refine ⟨((a5.setReg .x8 (readDword a5.mem (OUT_BASE + (sec <<< 3)))).setPC (CODE_BASE + 24#64 + 4#64)).addCost { mem := 1 }, ?_⟩
      have hf := hcodeAt a5 6 (by omega) ha5_cd ha5_pc
      have hv : isValidAlignedAddr (a5.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [ha5_x7, hsext0, BitVec.add_zero]; exact hvaProbe
      have hs : step a5 = some (((a5.setReg .x8 (readDword a5.mem (OUT_BASE + (sec <<< 3)))).setPC (CODE_BASE + 24#64 + 4#64)).addCost { mem := 1 }) := by
        rw [step_LD a5 .x8 .x7 0#12 hf hv]
        simp [ha5_pc, ha5_x7, hsext0]
      have h := htrans a5 savedArch 1 tr5 6 (by omega) _ (by omega) hf hdec6 hs
      simp only [ha5_pc, ha5_x7, hsext0, BitVec.add_zero, instrLeakage, instrMemAddr,
        spectreV1VictimInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    have hstep7 : specStep { arch := a6, checkpoints := [{ savedArch := savedArch, remaining := 0 }], trace := tr6 } .rollback =
        some { arch := savedArch, checkpoints := [], trace := tr6 } := rfl
    obtain ⟨aFinal, hstep8, haFin_pc⟩ :
        ∃ aFinal : MachineState,
          specStep { arch := savedArch, checkpoints := [], trace := tr6 } .stepNormal =
            some { arch := aFinal, checkpoints := [], trace := tr6 ++ [.pcObs (CODE_BASE + 28#64)] } ∧
          aFinal.pc = HALT_ADDR := by
      refine ⟨((savedArch.setReg .x0 (CODE_BASE + 28#64 + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }, ?_, by simp⟩
      have hf := hcodeAt savedArch 7 (by omega) hsav_cd hsav_pc
      dsimp only [spectreV1VictimInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      have ha : isAlignedPC ((savedArch.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hsav_x1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
      simp only [specStep, hf, hdec7]
      rw [step_JALR savedArch .x0 .x1 0#12 hf ha]
      simp [hsav_pc, hsav_x1, hsext0, hHaltAnd, instrLeakage, instrMemAddr, instrDivOperands]
    refine ⟨{ arch := aFinal, checkpoints := [], trace := tr6 ++ [.pcObs (CODE_BASE + 28#64)] }, ?_, haFin_pc, by simp [tr6], rfl⟩
    change specStepN spectreV1AttackDirs (SpecState.ofArch v0) = some _
    simp only [spectreV1AttackDirs, specStepN, hstep0, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7, hstep8]
  obtain ⟨n1, hn1, hnpc1, hntr1⟩ := hnorm 1#64
  obtain ⟨n2, hn2, hnpc2, hntr2⟩ := hnorm 2#64
  have h1sh3 : (1#64 : U64) <<< 3 = 8#64 := by decide
  have hvaP1 : isValidAlignedAddr (OUT_BASE + ((1#64 : U64) <<< 3)) 8 = true := by decide
  have hvaP2 : isValidAlignedAddr (OUT_BASE + ((2#64 : U64) <<< 3)) 8 = true := by decide
  obtain ⟨t1, ht1, htpc1, hmem1, htr1⟩ := hspec 1#64 hvaP1
  obtain ⟨t2, ht2, htpc2, hmem2, htr2⟩ := hspec 2#64 hvaP2
  rw [h1sh3] at hmem1 htr1
  rw [h2sh3] at hmem2 htr2
  refine ⟨hpub, ⟨n1, n2, hn1, hn2, hnpc1, hnpc2, hntr1.trans hntr2.symm⟩,
    ⟨t1, t2, ht1, ht2, htpc1, htpc2, hmem1, hmem2, ?_⟩⟩
  rw [htr1, htr2]
  intro hEq
  have h8eq16 : (OUT_BASE + 8#64) = (OUT_BASE + 16#64) := by
    injection hEq with _ h1
    injection h1 with _ h2
    injection h2 with _ h3
    injection h3 with _ h4
    injection h4 with _ h5
    injection h5 with _ h6
    injection h6 with _ h7
    injection h7 with _ h8
    injection h8 with hobs _
    injection hobs
  exact absurd h8eq16 (by decide)

/-! ## Section 2: Instruction-Level `persist_barrier` Crash-Consistency Model -/

/-- Persistent non-volatile memory (NVM / PMEM) surviving sudden power cuts. -/
abbrev PersistentNvm := Word → U64

/-- Volatile CPU cache + per-address unpersisted write buffer sitting above
    `PersistentNvm`:
    - `view`: latest architectural word value visible to CPU loads/stores.
    - `pending`: per-address unpersisted store history (oldest-to-newest FIFO
      queue of values stored to `addr` not yet guaranteed durable in `nvm`).
      Both asynchronous `PersistStep.evict` and `powerCut` may drain any prefix
      of `pending a`, allowing stale earlier unpersisted values to land in `nvm`
      in arbitrary order across addresses!
    - `flushed`: addresses explicitly queued via `flushLine` since the last
      `persistBarrier` (all pending stores to these addresses are guaranteed to
      drain to `nvm` upon `persistBarrier`). -/
structure VolatileCache where
  view    : Word → U64
  pending : Word → List U64
  flushed : List Word

/-- Instruction-level persistency operations. -/
inductive PersistOp where
  | store          (addr : Word) (val : U64)
  | flushLine      (addr : Word)
  | persistBarrier
  | powerCut
  deriving DecidableEq, BEq, Repr

/-- Combined volatile-cache + persistent-NVM machine state. -/
structure PersistState where
  cache : VolatileCache
  nvm   : PersistentNvm

/-- Construct a clean post-boot `PersistState` whose cache matches `nvm` with
    empty unpersisted write buffers. -/
def PersistState.clean (nvm : PersistentNvm) : PersistState :=
  { cache := { view := nvm, pending := fun _ => [], flushed := [] }, nvm := nvm }

/-- Update a single word slot in a word-addressed memory map. -/
def writeSlot (m : Word → U64) (addr : Word) (val : U64) : Word → U64 :=
  fun a => if a = addr then val else m a

@[simp]
theorem writeSlot_same (m : Word → U64) (a : Word) (v : U64) :
    writeSlot m a v a = v := by
  simp [writeSlot]

@[simp]
theorem writeSlot_ne (m : Word → U64) {a b : Word} (v : U64) (hne : b ≠ a) :
    writeSlot m a v b = m b := by
  simp [writeSlot, hne]

/-- Drain all addresses in `flushed` from `cache.view` into `nvm`. -/
def drainFlushed (nvm : PersistentNvm) (view : Word → U64) : List Word → PersistentNvm
  | []      => nvm
  | a :: as => writeSlot (drainFlushed nvm view as) a (view a)

theorem drainFlushed_mem (nvm : PersistentNvm) (view : Word → U64)
    (addrs : List Word) {a : Word} (hin : a ∈ addrs) :
    drainFlushed nvm view addrs a = view a := by
  induction addrs with
  | nil => cases hin
  | cons x xs ih =>
    simp only [drainFlushed]
    by_cases hax : a = x
    · subst hax; simp
    · rw [writeSlot_ne _ _ hax]
      rcases List.mem_cons.mp hin with rfl | hrest
      · exact absurd rfl hax
      · exact ih hrest

theorem drainFlushed_not_mem (nvm : PersistentNvm) (view : Word → U64)
    (addrs : List Word) {a : Word} (hnot : a ∉ addrs) :
    drainFlushed nvm view addrs a = nvm a := by
  induction addrs with
  | nil => rfl
  | cons x xs ih =>
    simp only [drainFlushed]
    have hax : a ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
    rw [writeSlot_ne _ _ hax]
    exact ih (fun h => hnot (List.mem_cons_of_mem _ h))

/-- Clear the per-address unpersisted store queues for all drained addresses. -/
def clearPendingFlushed (pend : Word → List U64) (addrs : List Word) : Word → List U64 :=
  fun a => if addrs.contains a then [] else pend a

/-- Apply the first `k` unpersisted stores from FIFO write buffer `pend` on top
    of durable `base` (models arbitrary partial write-back on `powerCut`,
    including stale earlier unpersisted values!). -/
def applyPendingPrefix (base : U64) (pend : List U64) (k : Nat) : U64 :=
  match k, pend with
  | 0, _           => base
  | _, []          => base
  | k + 1, v :: vs => applyPendingPrefix v vs k

@[simp]
theorem applyPendingPrefix_nil (base : U64) (k : Nat) :
    applyPendingPrefix base [] k = base := by
  cases k <;> rfl

/-- Nondeterministic hardware transition relation supporting BOTH software
    `PersistOp` instructions (`some op`) AND asynchronous hardware write-buffer
    evictions (`none`, `PersistStep.evict`):
    - `store addr val`: updates `cache.view` and appends `val` to `cache.pending addr`.
    - `flushLine addr`: marks `addr` in `cache.flushed` (still volatile until barrier!).
    - `persistBarrier`: durably drains every address in `cache.flushed` into `nvm`
      and clears their pending write buffers.
    - `evict`: asynchronously writes back the oldest unpersisted store `v` at ANY
      address `addr` from `cache.pending addr` into `nvm` in arbitrary order!
    - `powerCut`: hardware drains ANY arbitrary prefix length `evicted a` from
      `cache.pending a` into `nvm` (allowing stale earlier stores and arbitrary
      cross-address reordering!), then wipes `VolatileCache` and reboots cleanly. -/
inductive PersistStep : PersistState → Option PersistOp → PersistState → Prop
  | store (st : PersistState) (addr : Word) (val : U64) :
      PersistStep st (some (.store addr val))
        { st with
          cache :=
            { st.cache with
              view    := writeSlot st.cache.view addr val
              pending := fun a => if a = addr then st.cache.pending a ++ [val] else st.cache.pending a } }

  | flushLine (st : PersistState) (addr : Word) :
      PersistStep st (some (.flushLine addr))
        { st with cache := { st.cache with flushed := addr :: st.cache.flushed } }

  | persistBarrier (st : PersistState) :
      PersistStep st (some .persistBarrier)
        { cache :=
            { view    := st.cache.view
              pending := clearPendingFlushed st.cache.pending st.cache.flushed
              flushed := [] }
          nvm   := drainFlushed st.nvm st.cache.view st.cache.flushed }

  | evict (st : PersistState) (addr : Word) (v : U64) (rest : List U64)
      (hpend : st.cache.pending addr = v :: rest) :
      PersistStep st none
        { cache :=
            { st.cache with
              pending := fun a => if a = addr then rest else st.cache.pending a }
          nvm := writeSlot st.nvm addr v }

  | powerCut (st : PersistState) (evicted : Word → Nat) :
      PersistStep st (some .powerCut)
        (PersistState.clean (fun a =>
          applyPendingPrefix (st.nvm a) (st.cache.pending a) (evicted a)))

/-- Multi-step execution relation for a software `PersistOp` sequence with
    **arbitrary interleaved asynchronous hardware evictions** at every point! -/
inductive PersistSteps : PersistState → List PersistOp → PersistState → Prop
  | nil  (st : PersistState) : PersistSteps st [] st
  | op   {s0 s1 s2 : PersistState} {op : PersistOp} {ops : List PersistOp}
      (h1 : PersistStep s0 (some op) s1) (h2 : PersistSteps s1 ops s2) :
      PersistSteps s0 (op :: ops) s2
  | asyncEvict {s0 s1 s2 : PersistState} {ops : List PersistOp}
      (h1 : PersistStep s0 none s1) (h2 : PersistSteps s1 ops s2) :
      PersistSteps s0 ops s2

/-- WAL atomic recovery consistency predicate: after any crash, EITHER the
    commit marker is absent (clean rollback to pre-transaction state), OR the
    commit marker is present AND the full payload is durably persisted in NVM! -/
def WalAtomicConsistent (nvm : PersistentNvm)
    (payloadAddr commitAddr : Word) (newPayload commitMagic : U64) : Prop :=
  nvm commitAddr ≠ commitMagic ∨
  (nvm commitAddr = commitMagic ∧ nvm payloadAddr = newPayload)

/-- Standard 6-op write-ahead-log protocol with `flushLine` + `persistBarrier`
    strictly ordering the payload before the commit marker, AND flushing +
    persisting the commit marker itself for post-commit durability. -/
def walBarrierProtocol (payloadAddr commitAddr : Word) (newPayload commitMagic : U64) :
    List PersistOp :=
  [ .store payloadAddr newPayload
  , .flushLine payloadAddr
  , .persistBarrier
  , .store commitAddr commitMagic
  , .flushLine commitAddr
  , .persistBarrier
  ]

/-- Helper: asynchronous evictions preserve any state property that only depends
    on `cache.view`, `cache.flushed`, and addresses whose `pending` queue is empty! -/
private theorem evict_preserves_clean_slot {s0 s1 : PersistState} (h : PersistStep s0 none s1)
    {a : Word} (hempty : s0.cache.pending a = []) :
    s1.nvm a = s0.nvm a ∧ s1.cache.pending a = [] ∧
    s1.cache.view = s0.cache.view ∧ s1.cache.flushed = s0.cache.flushed := by
  cases h with
  | evict addr v rest hpend =>
    have hne : a ≠ addr := by
      intro heq; subst heq; rw [hempty] at hpend; cases hpend
    refine ⟨by simp [hne], by simp [hne, hempty], rfl, rfl⟩

/-- Helper: executing `[]` (i.e., zero or more async evictions) preserves a clean
    slot (`pending a = []`) and `cache.view` / `cache.flushed`. -/
private theorem persistSteps_nil_preserves {s0 s1 : PersistState} (h : PersistSteps s0 [] s1) :
    s1.cache.view = s0.cache.view ∧
    s1.cache.flushed = s0.cache.flushed ∧
    (∀ a, s0.cache.pending a = [] → s1.nvm a = s0.nvm a ∧ s1.cache.pending a = []) := by
  generalize hops : ([] : List PersistOp) = ops at h
  induction h with
  | nil _ => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, ‹_›⟩⟩
  | op _ _ => cases hops
  | asyncEvict hev _ ih =>
    have ⟨hv, hfl, hcl⟩ := ih hops
    have hevInfo : ∀ s0 s1, PersistStep s0 none s1 →
        s1.cache.view = s0.cache.view ∧ s1.cache.flushed = s0.cache.flushed := by
      intro x y hx; cases hx; exact ⟨rfl, rfl⟩
    have ⟨hv0, hfl0⟩ := hevInfo _ _ hev
    refine ⟨hv.trans hv0, hfl.trans hfl0, fun a ha => ?_⟩
    have ⟨hn1, hp1, _, _⟩ := evict_preserves_clean_slot hev ha
    have ⟨hn2, hp2⟩ := hcl a hp1
    exact ⟨hn2.trans hn1, hp2⟩

/-- Helper: unpack the first software instruction `op` from `PersistSteps s0 (op :: ops) s2`,
    isolating any leading asynchronous evictions `s0 →* sMid` before `op`. -/
private theorem persistSteps_cons_split {s0 s2 : PersistState} {op : PersistOp} {ops : List PersistOp}
    (h : PersistSteps s0 (op :: ops) s2) :
    ∃ sMid s1, PersistSteps s0 [] sMid ∧ PersistStep sMid (some op) s1 ∧ PersistSteps s1 ops s2 := by
  generalize hlist : (op :: ops) = l at h
  induction h with
  | nil _ => cases hlist
  | op h1 h2 =>
    injection hlist with hop hops
    subst hop; subst hops
    exact ⟨_, _, .nil _, h1, h2⟩
  | asyncEvict hev _ ih =>
    obtain ⟨sMid, s1, hpre, hop, hpost⟩ := ih hlist
    exact ⟨sMid, s1, .asyncEvict hev hpre, hop, hpost⟩

/-- **Write-Ahead-Log Crash Atomicity under `persist_barrier` (`persist_barrier_wal_atomic`)**:
    Starting from ANY clean NVM state where `commitAddr` does not yet hold
    `commitMagic` (with `payloadAddr ≠ commitAddr`), executing ANY prefix
    `ops = (walBarrierProtocol ...).take k` (`0 ≤ k ≤ 6`) with **arbitrary
    interleaved asynchronous hardware evictions** followed by an arbitrary
    nondeterministic `powerCut` ALWAYS recovers to a `WalAtomicConsistent` NVM
    state with ZERO torn writes! -/
theorem persist_barrier_wal_atomic
    (initNvm : PersistentNvm) (payloadAddr commitAddr : Word)
    (newPayload commitMagic : U64)
    (hdisj : payloadAddr ≠ commitAddr)
    (hinitUncommitted : initNvm commitAddr ≠ commitMagic)
    (k : Nat) (stPre stCrash : PersistState)
    (hrun : PersistSteps (PersistState.clean initNvm)
      ((walBarrierProtocol payloadAddr commitAddr newPayload commitMagic).take k) stPre)
    (hcut : PersistStep stPre (some .powerCut) stCrash) :
    WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic := by
  have hcutUnpack : ∃ evicted : Word → Nat,
      stCrash.nvm = fun a => applyPendingPrefix (stPre.nvm a) (stPre.cache.pending a) (evicted a) := by
    cases hcut with
    | powerCut ev => exact ⟨ev, rfl⟩
  rcases hcutUnpack with ⟨evicted, hcrashNvm⟩
  -- Key invariant: either commitAddr is untouched (nvm ≠ commitMagic ∧ pending = []),
  -- OR payloadAddr is already fully durable (nvm = newPayload ∧ pending = []).
  suffices hinv :
      (stPre.nvm commitAddr ≠ commitMagic ∧ stPre.cache.pending commitAddr = []) ∨
      (stPre.nvm payloadAddr = newPayload ∧ stPre.cache.pending payloadAddr = []) by
    rw [hcrashNvm]
    rcases hinv with ⟨hnNe, hpEmpty⟩ | ⟨hnPay, hpEmpty⟩
    · left; dsimp only; rw [hpEmpty, applyPendingPrefix_nil]; exact hnNe
    · by_cases hcm : applyPendingPrefix (stPre.nvm commitAddr) (stPre.cache.pending commitAddr) (evicted commitAddr) = commitMagic
      · right; refine ⟨hcm, ?_⟩; dsimp only; rw [hpEmpty, applyPendingPrefix_nil]; exact hnPay
      · left; exact hcm
  have hneSym : commitAddr ≠ payloadAddr := Ne.symm hdisj
  -- Pre-barrier lemma: after prefix k ∈ {0, 1, 2}, commitAddr is untouched
  match k with
  | 0 =>
    simp only [List.take_zero] at hrun
    have ⟨_, _, hcl⟩ := persistSteps_nil_preserves hrun
    have ⟨hn, hp⟩ := hcl commitAddr rfl
    exact Or.inl ⟨by rw [hn]; exact hinitUncommitted, hp⟩
  | 1 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    obtain ⟨m0, s1, hp0, h1, ht1⟩ := persistSteps_cons_split hrun
    have ⟨_, _, hcl0⟩ := persistSteps_nil_preserves hp0
    have ⟨hn0, hp0c⟩ := hcl0 commitAddr rfl
    cases h1
    have ⟨_, _, hcl1⟩ := persistSteps_nil_preserves ht1
    have ⟨hn1, hp1c⟩ := hcl1 commitAddr (by simp [hneSym, hp0c])
    exact Or.inl ⟨by rw [hn1, hn0]; exact hinitUncommitted, hp1c⟩
  | 2 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    obtain ⟨m0, s1, hp0, h1, hr1⟩ := persistSteps_cons_split hrun
    have ⟨_, _, hcl0⟩ := persistSteps_nil_preserves hp0
    have ⟨hn0, hp0c⟩ := hcl0 commitAddr rfl
    cases h1
    obtain ⟨m1, s2, hp1, h2, ht2⟩ := persistSteps_cons_split hr1
    have ⟨_, _, hcl1⟩ := persistSteps_nil_preserves hp1
    have ⟨hn1, hp1c⟩ := hcl1 commitAddr (by simp [hneSym, hp0c])
    cases h2
    have ⟨_, _, hcl2⟩ := persistSteps_nil_preserves ht2
    have ⟨hn2, hp2c⟩ := hcl2 commitAddr hp1c
    exact Or.inl ⟨by rw [hn2, hn1, hn0]; exact hinitUncommitted, hp2c⟩
  | 3 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    obtain ⟨m0, s1, hp0, h1, hr1⟩ := persistSteps_cons_split hrun
    cases h1
    obtain ⟨m1, s2, hp1, h2, hr2⟩ := persistSteps_cons_split hr1
    have ⟨hv1, _, _⟩ := persistSteps_nil_preserves hp1
    cases h2
    obtain ⟨m2, s3, hp2, h3, ht3⟩ := persistSteps_cons_split hr2
    have ⟨hv2, hfl2, _⟩ := persistSteps_nil_preserves hp2
    cases h3
    have hpayInFl : payloadAddr ∈ m2.cache.flushed := by rw [hfl2]; exact List.mem_cons_self ..
    have hpayNvm : drainFlushed m2.nvm m2.cache.view m2.cache.flushed payloadAddr = newPayload := by
      rw [drainFlushed_mem _ _ _ hpayInFl, hv2, hv1]; simp
    have hpayPend : clearPendingFlushed m2.cache.pending m2.cache.flushed payloadAddr = [] := by
      unfold clearPendingFlushed; simp [hpayInFl]
    have ⟨_, _, hcl3⟩ := persistSteps_nil_preserves ht3
    have ⟨hn3, hp3⟩ := hcl3 payloadAddr hpayPend
    exact Or.inr ⟨hn3.trans hpayNvm, hp3⟩
  | 4 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    obtain ⟨m0, s1, hp0, h1, hr1⟩ := persistSteps_cons_split hrun
    cases h1
    obtain ⟨m1, s2, hp1, h2, hr2⟩ := persistSteps_cons_split hr1
    have ⟨hv1, _, _⟩ := persistSteps_nil_preserves hp1
    cases h2
    obtain ⟨m2, s3, hp2, h3, hr3⟩ := persistSteps_cons_split hr2
    have ⟨hv2, hfl2, _⟩ := persistSteps_nil_preserves hp2
    cases h3
    have hpayInFl : payloadAddr ∈ m2.cache.flushed := by rw [hfl2]; exact List.mem_cons_self ..
    have hpayNvm : drainFlushed m2.nvm m2.cache.view m2.cache.flushed payloadAddr = newPayload := by
      rw [drainFlushed_mem _ _ _ hpayInFl, hv2, hv1]; simp
    have hpayPend : clearPendingFlushed m2.cache.pending m2.cache.flushed payloadAddr = [] := by
      unfold clearPendingFlushed; simp [hpayInFl]
    obtain ⟨m3, s4, hp3, h4, ht4⟩ := persistSteps_cons_split hr3
    have ⟨_, _, hcl3⟩ := persistSteps_nil_preserves hp3
    have ⟨hn3, hp3p⟩ := hcl3 payloadAddr hpayPend
    cases h4
    have ⟨_, _, hcl4⟩ := persistSteps_nil_preserves ht4
    have ⟨hn4, hp4p⟩ := hcl4 payloadAddr (by simp [hdisj, hp3p])
    exact Or.inr ⟨hn4.trans (hn3.trans hpayNvm), hp4p⟩
  | 5 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    obtain ⟨m0, s1, hp0, h1, hr1⟩ := persistSteps_cons_split hrun
    cases h1
    obtain ⟨m1, s2, hp1, h2, hr2⟩ := persistSteps_cons_split hr1
    have ⟨hv1, _, _⟩ := persistSteps_nil_preserves hp1
    cases h2
    obtain ⟨m2, s3, hp2, h3, hr3⟩ := persistSteps_cons_split hr2
    have ⟨hv2, hfl2, _⟩ := persistSteps_nil_preserves hp2
    cases h3
    have hpayInFl : payloadAddr ∈ m2.cache.flushed := by rw [hfl2]; exact List.mem_cons_self ..
    have hpayNvm : drainFlushed m2.nvm m2.cache.view m2.cache.flushed payloadAddr = newPayload := by
      rw [drainFlushed_mem _ _ _ hpayInFl, hv2, hv1]; simp
    have hpayPend : clearPendingFlushed m2.cache.pending m2.cache.flushed payloadAddr = [] := by
      unfold clearPendingFlushed; simp [hpayInFl]
    obtain ⟨m3, s4, hp3, h4, hr4⟩ := persistSteps_cons_split hr3
    have ⟨_, _, hcl3⟩ := persistSteps_nil_preserves hp3
    have ⟨hn3, hp3p⟩ := hcl3 payloadAddr hpayPend
    cases h4
    obtain ⟨m4, s5, hp4, h5, ht5⟩ := persistSteps_cons_split hr4
    have ⟨_, _, hcl4⟩ := persistSteps_nil_preserves hp4
    have ⟨hn4, hp4p⟩ := hcl4 payloadAddr (by simp [hdisj, hp3p])
    cases h5
    have ⟨_, _, hcl5⟩ := persistSteps_nil_preserves ht5
    have ⟨hn5, hp5p⟩ := hcl5 payloadAddr hp4p
    exact Or.inr ⟨hn5.trans (hn4.trans (hn3.trans hpayNvm)), hp5p⟩
  | k + 6 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_nil] at hrun
    obtain ⟨m0, s1, hp0, h1, hr1⟩ := persistSteps_cons_split hrun
    cases h1
    obtain ⟨m1, s2, hp1, h2, hr2⟩ := persistSteps_cons_split hr1
    have ⟨hv1, _, _⟩ := persistSteps_nil_preserves hp1
    cases h2
    obtain ⟨m2, s3, hp2, h3, hr3⟩ := persistSteps_cons_split hr2
    have ⟨hv2, hfl2, _⟩ := persistSteps_nil_preserves hp2
    cases h3
    have hpayInFl : payloadAddr ∈ m2.cache.flushed := by rw [hfl2]; exact List.mem_cons_self ..
    have hpayNvm : drainFlushed m2.nvm m2.cache.view m2.cache.flushed payloadAddr = newPayload := by
      rw [drainFlushed_mem _ _ _ hpayInFl, hv2, hv1]; simp
    have hpayPend : clearPendingFlushed m2.cache.pending m2.cache.flushed payloadAddr = [] := by
      unfold clearPendingFlushed; simp [hpayInFl]
    obtain ⟨m3, s4, hp3, h4, hr4⟩ := persistSteps_cons_split hr3
    have ⟨hv3, hfl3, hcl3⟩ := persistSteps_nil_preserves hp3
    have ⟨hn3, hp3p⟩ := hcl3 payloadAddr hpayPend
    cases h4
    obtain ⟨m4, s5, hp4, h5, hr5⟩ := persistSteps_cons_split hr4
    have ⟨hv4, hfl4, hcl4⟩ := persistSteps_nil_preserves hp4
    have ⟨hn4, hp4p⟩ := hcl4 payloadAddr (by simp [hdisj, hp3p])
    cases h5
    obtain ⟨m5, s6, hp5, h6, ht6⟩ := persistSteps_cons_split hr5
    have ⟨hv5, hfl5, hcl5⟩ := persistSteps_nil_preserves hp5
    have ⟨hn5, hp5p⟩ := hcl5 payloadAddr hp4p
    cases h6
    have hfl5Eq : m5.cache.flushed = [commitAddr] := by rw [hfl5, hfl4, hfl3]
    have hpayNotInFl5 : payloadAddr ∉ m5.cache.flushed := by rw [hfl5Eq]; simp [hdisj]
    have hpayNvm6 : drainFlushed m5.nvm m5.cache.view m5.cache.flushed payloadAddr = newPayload := by
      rw [drainFlushed_not_mem _ _ _ hpayNotInFl5, hn5, hn4, hn3]; exact hpayNvm
    have hpayPend6 : clearPendingFlushed m5.cache.pending m5.cache.flushed payloadAddr = [] := by
      simp [clearPendingFlushed, hp5p]
    have ⟨_, _, hcl6⟩ := persistSteps_nil_preserves ht6
    have ⟨hn6, hp6p⟩ := hcl6 payloadAddr hpayPend6
    exact Or.inr ⟨hn6.trans hpayNvm6, hp6p⟩

/-- **Mandatory Post-Commit WAL Durability Theorem (`persist_barrier_wal_durable`)**:
    After executing ALL 6 operations of `walBarrierProtocol` (ending in
    `.flushLine commitAddr; .persistBarrier`, with ANY arbitrary interleaved
    asynchronous hardware evictions), for EVERY subsequent `powerCut`
    (regardless of eviction subset `evicted : Word → Nat`):
    BOTH `stCrash.nvm commitAddr = commitMagic` AND
    `stCrash.nvm payloadAddr = newPayload` hold unconditionally! -/
theorem persist_barrier_wal_durable
    (initNvm : PersistentNvm) (payloadAddr commitAddr : Word)
    (newPayload commitMagic : U64)
    (hdisj : payloadAddr ≠ commitAddr)
    (stPost stCrash : PersistState)
    (hrun : PersistSteps (PersistState.clean initNvm)
      (walBarrierProtocol payloadAddr commitAddr newPayload commitMagic) stPost)
    (hcut : PersistStep stPost (some .powerCut) stCrash) :
    stCrash.nvm commitAddr = commitMagic ∧ stCrash.nvm payloadAddr = newPayload := by
  have hcutUnpack : ∃ evicted : Word → Nat,
      stCrash.nvm = fun a => applyPendingPrefix (stPost.nvm a) (stPost.cache.pending a) (evicted a) := by
    cases hcut with
    | powerCut ev => exact ⟨ev, rfl⟩
  rcases hcutUnpack with ⟨evicted, hcrashNvm⟩
  unfold walBarrierProtocol at hrun
  obtain ⟨m0, s1, hp0, h1, hr1⟩ := persistSteps_cons_split hrun
  cases h1
  obtain ⟨m1, s2, hp1, h2, hr2⟩ := persistSteps_cons_split hr1
  have ⟨hv1, _, _⟩ := persistSteps_nil_preserves hp1
  cases h2
  obtain ⟨m2, s3, hp2, h3, hr3⟩ := persistSteps_cons_split hr2
  have ⟨hv2, hfl2, _⟩ := persistSteps_nil_preserves hp2
  cases h3
  have hpayInFl : payloadAddr ∈ m2.cache.flushed := by rw [hfl2]; exact List.mem_cons_self ..
  have hpayNvm : drainFlushed m2.nvm m2.cache.view m2.cache.flushed payloadAddr = newPayload := by
    rw [drainFlushed_mem _ _ _ hpayInFl, hv2, hv1]; simp
  have hpayPend : clearPendingFlushed m2.cache.pending m2.cache.flushed payloadAddr = [] := by
    unfold clearPendingFlushed; simp [hpayInFl]
  obtain ⟨m3, s4, hp3, h4, hr4⟩ := persistSteps_cons_split hr3
  have ⟨_, hfl3, hcl3⟩ := persistSteps_nil_preserves hp3
  have ⟨hn3, hp3p⟩ := hcl3 payloadAddr hpayPend
  cases h4
  obtain ⟨m4, s5, hp4, h5, hr5⟩ := persistSteps_cons_split hr4
  have ⟨hv4, hfl4, hcl4⟩ := persistSteps_nil_preserves hp4
  have ⟨hn4, hp4p⟩ := hcl4 payloadAddr (by simp [hdisj, hp3p])
  cases h5
  obtain ⟨m5, s6, hp5, h6, ht6⟩ := persistSteps_cons_split hr5
  have ⟨hv5, hfl5, hcl5⟩ := persistSteps_nil_preserves hp5
  have ⟨hn5, hp5p⟩ := hcl5 payloadAddr hp4p
  cases h6
  have hfl5Eq : m5.cache.flushed = [commitAddr] := by rw [hfl5, hfl4, hfl3]
  have hcmInFl5 : commitAddr ∈ m5.cache.flushed := by rw [hfl5Eq]; exact List.mem_cons_self ..
  have hpayNotInFl5 : payloadAddr ∉ m5.cache.flushed := by rw [hfl5Eq]; simp [hdisj]
  have hcmNvm6 : drainFlushed m5.nvm m5.cache.view m5.cache.flushed commitAddr = commitMagic := by
    rw [drainFlushed_mem _ _ _ hcmInFl5, hv5, hv4]; simp
  have hcmPend6 : clearPendingFlushed m5.cache.pending m5.cache.flushed commitAddr = [] := by
    unfold clearPendingFlushed; simp [hcmInFl5]
  have hpayNvm6 : drainFlushed m5.nvm m5.cache.view m5.cache.flushed payloadAddr = newPayload := by
    rw [drainFlushed_not_mem _ _ _ hpayNotInFl5, hn5, hn4, hn3]; exact hpayNvm
  have hpayPend6 : clearPendingFlushed m5.cache.pending m5.cache.flushed payloadAddr = [] := by
    simp [clearPendingFlushed, hp5p]
  have ⟨_, _, hcl6⟩ := persistSteps_nil_preserves ht6
  have ⟨hn6c, hp6c⟩ := hcl6 commitAddr hcmPend6
  have ⟨hn6p, hp6p⟩ := hcl6 payloadAddr hpayPend6
  rw [hcrashNvm]
  dsimp only
  rw [hp6c, hp6p, applyPendingPrefix_nil, applyPendingPrefix_nil]
  exact ⟨hn6c.trans hcmNvm6, hn6p.trans hpayNvm6⟩

/-- **4-Op Partial WAL Protocol Loses Commit Witness (`wal_four_op_loses_commit_witness`)**:
    Executing ONLY the first 4 ops of `walBarrierProtocol` (omitting the final
    `.flushLine commitAddr; .persistBarrier`) guarantees crash atomicity, YET
    CAN LOSE THE COMMIT MARKER on `powerCut` (`stCrash.nvm commitAddr = 0#64 ≠ commitMagic`),
    proving the final flush+barrier is strictly necessary for post-commit durability! -/
theorem wal_four_op_loses_commit_witness :
    let payloadAddr : Word := 0x40000000#64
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
      stCrash.nvm commitAddr ≠ commitMagic := by
  let payloadAddr : Word := 0x40000000#64
  let commitAddr  : Word := 0x40000040#64
  let newPayload  : U64  := 0xdeadbeef#64
  let commitMagic : U64  := 0xc0ffee01#64
  let initNvm     : PersistentNvm := fun _ => 0#64
  let s0 := PersistState.clean initNvm
  have h1 := PersistStep.store s0 payloadAddr newPayload
  let s1 : PersistState :=
    { s0 with cache := { s0.cache with
        view    := writeSlot s0.cache.view payloadAddr newPayload
        pending := fun a => if a = payloadAddr then s0.cache.pending a ++ [newPayload] else s0.cache.pending a } }
  have h2 := PersistStep.flushLine s1 payloadAddr
  let s2 : PersistState := { s1 with cache := { s1.cache with flushed := payloadAddr :: s1.cache.flushed } }
  have h3 := PersistStep.persistBarrier s2
  let s3 : PersistState :=
    { cache := { view := s2.cache.view
                 pending := clearPendingFlushed s2.cache.pending s2.cache.flushed
                 flushed := [] }
      nvm := drainFlushed s2.nvm s2.cache.view s2.cache.flushed }
  have h4 := PersistStep.store s3 commitAddr commitMagic
  let s4 : PersistState :=
    { s3 with cache := { s3.cache with
        view    := writeSlot s3.cache.view commitAddr commitMagic
        pending := fun a => if a = commitAddr then s3.cache.pending a ++ [commitMagic] else s3.cache.pending a } }
  have hsteps : PersistSteps s0
      ((walBarrierProtocol payloadAddr commitAddr newPayload commitMagic).take 4) s4 :=
    .op h1 (.op h2 (.op h3 (.op h4 (.nil s4))))
  let sCrash := PersistState.clean (fun a => applyPendingPrefix (s4.nvm a) (s4.cache.pending a) 0)
  have hcut : PersistStep s4 (some .powerCut) sCrash := PersistStep.powerCut s4 (fun _ => 0)
  refine ⟨s4, sCrash, hsteps, hcut, ?_, ?_, ?_⟩
  · simp [sCrash, s4, s3, s2, s1, s0, PersistState.clean, drainFlushed, applyPendingPrefix,
      payloadAddr, newPayload, writeSlot]
  · simp [sCrash, s4, s3, s2, s1, s0, PersistState.clean, drainFlushed, applyPendingPrefix,
      initNvm, payloadAddr, commitAddr, writeSlot]
  · simp [sCrash, s4, s3, s2, s1, s0, PersistState.clean, drainFlushed, applyPendingPrefix,
      initNvm, payloadAddr, commitAddr, commitMagic, writeSlot]

/-- Buggy WAL protocol omitting `persistBarrier` between payload and commit. -/
def walNoBarrierProtocol (payloadAddr commitAddr : Word) (newPayload commitMagic : U64) :
    List PersistOp :=
  [ .store payloadAddr newPayload
  , .flushLine payloadAddr
  , .store commitAddr commitMagic
  , .flushLine commitAddr
  ]

/-- **Torn-Write Counterexample Witness (`wal_no_barrier_torn_write_witness`)**:
    Omitting `persistBarrier` admits an execution where asynchronous hardware
    eviction (`PersistStep.evict`) persists ONLY `commitAddr` before `powerCut`,
    dropping `payloadAddr` and strictly violating `WalAtomicConsistent`! -/
theorem wal_no_barrier_torn_write_witness :
    let payloadAddr : Word := 0x40000000#64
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
      ¬ WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic := by
  let payloadAddr : Word := 0x40000000#64
  let commitAddr  : Word := 0x40000040#64
  let newPayload  : U64  := 0xdeadbeef#64
  let commitMagic : U64  := 0xc0ffee01#64
  let initNvm     : PersistentNvm := fun _ => 0#64
  let s0 := PersistState.clean initNvm
  let s1 : PersistState :=
    { s0 with cache := { s0.cache with
        view    := writeSlot s0.cache.view payloadAddr newPayload
        pending := fun a => if a = payloadAddr then s0.cache.pending a ++ [newPayload] else s0.cache.pending a } }
  let s2 : PersistState := { s1 with cache := { s1.cache with flushed := payloadAddr :: s1.cache.flushed } }
  let s3 : PersistState :=
    { s2 with cache := { s2.cache with
        view    := writeSlot s2.cache.view commitAddr commitMagic
        pending := fun a => if a = commitAddr then s2.cache.pending a ++ [commitMagic] else s2.cache.pending a } }
  let s4 : PersistState := { s3 with cache := { s3.cache with flushed := commitAddr :: s3.cache.flushed } }
  -- Asynchronous hardware evicts commitAddr ONLY while payloadAddr remains volatile!
  have hpendCommit : s4.cache.pending commitAddr = commitMagic :: [] := by
    simp [s4, s3, s2, s1, s0, PersistState.clean, payloadAddr, commitAddr]
  let s5 : PersistState :=
    { cache := { s4.cache with pending := fun a => if a = commitAddr then [] else s4.cache.pending a }
      nvm   := writeSlot s4.nvm commitAddr commitMagic }
  have hev : PersistStep s4 none s5 := PersistStep.evict s4 commitAddr commitMagic [] hpendCommit
  have hsteps : PersistSteps s0
      (walNoBarrierProtocol payloadAddr commitAddr newPayload commitMagic) s5 :=
    .op (PersistStep.store s0 payloadAddr newPayload)
      (.op (PersistStep.flushLine s1 payloadAddr)
        (.op (PersistStep.store s2 commitAddr commitMagic)
          (.op (PersistStep.flushLine s3 commitAddr)
            (.asyncEvict hev (.nil s5)))))
  let sCrash := PersistState.clean (fun a => applyPendingPrefix (s5.nvm a) (s5.cache.pending a) 0)
  have hcut : PersistStep s5 (some .powerCut) sCrash := PersistStep.powerCut s5 (fun _ => 0)
  refine ⟨s5, sCrash, hsteps, hcut, ?_, ?_, ?_⟩
  · simp [sCrash, s5, s4, s3, s2, s1, s0, PersistState.clean, applyPendingPrefix, commitAddr, commitMagic, writeSlot]
  · simp [sCrash, s5, s4, s3, s2, s1, s0, PersistState.clean, applyPendingPrefix,
      initNvm, payloadAddr, commitAddr, writeSlot]
  · intro hcon
    rcases hcon with hnc | ⟨_, hpay⟩
    · exact hnc (by simp [sCrash, s5, s4, s3, s2, s1, s0, PersistState.clean, applyPendingPrefix, commitAddr, commitMagic, writeSlot])
    · simp [sCrash, s5, s4, s3, s2, s1, s0, PersistState.clean, applyPendingPrefix,
        initNvm, payloadAddr, commitAddr, newPayload, writeSlot] at hpay

/-- **Stale Unpersisted Store Write-Back Witness (`persist_stale_writeback_witness`)**:
    When a program stores `v1` then `v2` to the same address without a barrier,
    asynchronous write-buffer eviction (`PersistStep.evict`) followed by `powerCut`
    can persist the STALE earlier value `v1` (neither the initial `0` nor the
    architecturally latest `v2`!). -/
theorem persist_stale_writeback_witness :
    let addr : Word := 0x40000000#64
    let v1   : U64  := 0x1111#64
    let v2   : U64  := 0x2222#64
    let initNvm : PersistentNvm := fun _ => 0#64
    ∃ stPre stCrash : PersistState,
      PersistSteps (PersistState.clean initNvm) [.store addr v1, .store addr v2] stPre ∧
      stPre.cache.view addr = v2 ∧
      PersistStep stPre (some .powerCut) stCrash ∧
      stCrash.nvm addr = v1 ∧
      stCrash.nvm addr ≠ 0#64 ∧
      stCrash.nvm addr ≠ v2 := by
  let addr : Word := 0x40000000#64
  let v1   : U64  := 0x1111#64
  let v2   : U64  := 0x2222#64
  let initNvm : PersistentNvm := fun _ => 0#64
  let s0 := PersistState.clean initNvm
  let s1 : PersistState :=
    { s0 with cache := { s0.cache with
        view    := writeSlot s0.cache.view addr v1
        pending := fun a => if a = addr then s0.cache.pending a ++ [v1] else s0.cache.pending a } }
  let s2 : PersistState :=
    { s1 with cache := { s1.cache with
        view    := writeSlot s1.cache.view addr v2
        pending := fun a => if a = addr then s1.cache.pending a ++ [v2] else s1.cache.pending a } }
  have hpend : s2.cache.pending addr = v1 :: [v2] := by
    simp [s2, s1, s0, PersistState.clean]
  let s3 : PersistState :=
    { cache := { s2.cache with pending := fun a => if a = addr then [v2] else s2.cache.pending a }
      nvm   := writeSlot s2.nvm addr v1 }
  have hev : PersistStep s2 none s3 := PersistStep.evict s2 addr v1 [v2] hpend
  have hsteps : PersistSteps s0 [.store addr v1, .store addr v2] s3 :=
    .op (PersistStep.store s0 addr v1) (.op (PersistStep.store s1 addr v2) (.asyncEvict hev (.nil s3)))
  let sCrash := PersistState.clean (fun a => applyPendingPrefix (s3.nvm a) (s3.cache.pending a) 0)
  have hcut : PersistStep s3 (some .powerCut) sCrash := PersistStep.powerCut s3 (fun _ => 0)
  refine ⟨s3, sCrash, hsteps, by simp [s3, s2, addr, v2, writeSlot], hcut,
    by simp [sCrash, s3, PersistState.clean, applyPendingPrefix, addr, v1, writeSlot],
    by simp [sCrash, s3, PersistState.clean, applyPendingPrefix, addr, v1, writeSlot],
    by simp [sCrash, s3, PersistState.clean, applyPendingPrefix, addr, v1, v2, writeSlot]⟩

/-! ### Bridge from Real RV64 `SD` / `FENCE` Execution Traces (`rv64PersistTrace`) to WAL Durability -/

/-- Map an executed RV64IM+A instruction word `w` at architectural state `s` to the
    corresponding persistency operations:
    - `Instr.SD rs1 rs2 imm`: writes 64-bit word `s.getReg rs2` to effective PMEM
      address `addr = s.getReg rs1 + sext(imm)` and queues its cache line for write-back.
    - `ExtInstr.fence` / `ExtInstr.fence_tso`: executes a hardware `persistBarrier`
      draining all queued persistent writes to NVM.
    - All other instructions emit no NVM persistency operations. -/
def rv64InstrToPersistOps (s : MachineState) (w : InstWord) : List PersistOp :=
  match decode w with
  | some (.SD rs1 rs2 imm) =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    let val  := s.getReg rs2
    [.store addr val, .flushLine addr]
  | some _ => []
  | none =>
    match decodeExt w with
    | some (.fence _ _) | some .fence_tso => [.persistBarrier]
    | _ => []

/-- Trace-emitting multi-step RV64 execution collecting the exact sequence of
    `PersistOp`s emitted by real `SD` and `FENCE`/`FENCE.TSO` instructions along
    `WrelaCore.Isa.Rv64.step`. -/
def rv64PersistTrace : Nat → MachineState → Option (MachineState × List PersistOp)
  | 0, s => some (s, [])
  | n + 1, s =>
    match s.code s.pc with
    | none => none
    | some w =>
      match step s with
      | none => none
      | some s1 =>
        match rv64PersistTrace n s1 with
        | none => none
        | some (s', ops) => some (s', rv64InstrToPersistOps s w ++ ops)

/-- Forgetting the `PersistOp` trace from `rv64PersistTrace` recovers `Rv64.stepN` verbatim. -/
theorem rv64PersistTrace_fst_eq_stepN (n : Nat) (s : MachineState) :
    (rv64PersistTrace n s).map Prod.fst = stepN n s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold rv64PersistTrace stepN
    cases hfetch : s.code s.pc with
    | none =>
      have hst : step s = none := by unfold step; rw [hfetch]
      rw [hst]; rfl
    | some w =>
      dsimp only
      cases hst : step s with
      | none => rfl
      | some s1 =>
        dsimp only
        have ih1 := ih s1
        cases hr : rv64PersistTrace k s1 with
        | none => rw [hr] at ih1; simpa using ih1
        | some p =>
          rcases p with ⟨s', ops⟩
          rw [hr] at ih1; simpa using ih1

/-- Real 5-instruction RV64IM+A WAL commit binary:
    - `x10` = `payloadAddr`, `x11` = `newPayload`
    - `x12` = `commitAddr`,  `x13` = `commitMagic`
    - `x1`  = `HALT_ADDR`
    Executes `SD x11, 0(x10); FENCE rw,rw; SD x13, 0(x12); FENCE rw,rw; JALR x0, x1, 0`. -/
def rv64WalCommitProg : List InstWord :=
  [ encode (.SD .x10 .x11 0#12)
  , encodeExt (.fence 0x3#4 0x3#4)
  , encode (.SD .x12 .x13 0#12)
  , encodeExt (.fence 0x3#4 0x3#4)
  , encode (.JALR .x0 .x1 0#12) ]

/-- Build an initial RV64IM+A state executing `prog` with WAL addresses and values
    loaded in `(x10, x11, x12, x13)` and return address `HALT_ADDR` in `x1`. -/
def initRv64WalState (payloadAddr commitAddr newPayload commitMagic : U64)
    (prog : List InstWord) : MachineState :=
  { regs := fun r => match r with
      | .x1  => HALT_ADDR
      | .x10 => payloadAddr
      | .x11 => newPayload
      | .x12 => commitAddr
      | .x13 => commitMagic
      | _    => 0#64
    mem  := fun _ => 0#8
    code := loadWords CODE_BASE prog
    pc   := CODE_BASE
    cost := CostVec.zero }

private theorem step_fence_helper (s : MachineState) (pred succ : BitVec 4)
    (h : s.code s.pc = some (encodeExt (.fence pred succ))) :
    step s = some ((s.setPC (s.pc + 4#64)).clearLrReservation.addCost { mem := 1 }) := by
  rw [step_encodeExt s (.fence pred succ) h]
  rfl

/-- Stepping the real 5-instruction RV64IM+A WAL commit program `rv64WalCommitProg`
    reaches `HALT_ADDR`, writes both `newPayload` and `commitMagic` to architectural
    RV64 RAM, and emits the EXACT 6-op `walBarrierProtocol` persistency trace! -/
theorem rv64WalCommitProg_emits_walBarrierProtocol
    (payloadAddr commitAddr newPayload commitMagic : U64)
    (hvalP : isValidAlignedAddr payloadAddr 8 = true)
    (hvalC : isValidAlignedAddr commitAddr 8 = true) :
    ∃ sFinal : MachineState,
      rv64PersistTrace 5 (initRv64WalState payloadAddr commitAddr newPayload commitMagic rv64WalCommitProg) =
        some (sFinal, walBarrierProtocol payloadAddr commitAddr newPayload commitMagic) ∧
      sFinal.pc = HALT_ADDR ∧
      readDword sFinal.mem commitAddr = commitMagic := by
  let s0 := initRv64WalState payloadAddr commitAddr newPayload commitMagic rv64WalCommitProg
  have hcode : ∀ k (hk : k < 5),
      s0.code (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some rv64WalCommitProg[k] := by
    intro k hk
    have hlw := loadWords_at CODE_BASE rv64WalCommitProg k (by omega)
    rw [List.getElem?_eq_getElem (by change k < 5; exact hk)] at hlw
    exact hlw
  have hsext0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have halH : isAlignedPC HALT_ADDR = true := by decide
  have h44  : CODE_BASE + 4#64  + 4#64 = CODE_BASE + 8#64  := by decide
  have h84  : CODE_BASE + 8#64  + 4#64 = CODE_BASE + 12#64 := by decide
  have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
  -- Step 0: SD x11, 0(x10)
  have hf0 : s0.code s0.pc = some (encode (.SD .x10 .x11 0#12)) := by
    simpa [s0, initRv64WalState, rv64WalCommitProg] using hcode 0 (by omega)
  have hva0 : isValidAlignedAddr (s0.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
    simp [s0, initRv64WalState, MachineState.getReg, hsext0, hvalP]
  have hs0 := step_SD s0 .x10 .x11 0#12 hf0 hva0
  let s1 := ((s0.setMem (writeDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12) (s0.getReg .x11))).setPC (s0.pc + 4#64)).addCost { mem := 1 }
  have hops0 : rv64InstrToPersistOps s0 (encode (.SD .x10 .x11 0#12)) =
      [.store payloadAddr newPayload, .flushLine payloadAddr] := by
    unfold rv64InstrToPersistOps
    rw [decode_encode (.SD .x10 .x11 0#12) trivial]
    simp [s0, initRv64WalState, MachineState.getReg, hsext0]
  -- Step 1: FENCE 0x3, 0x3
  have hpc1 : s1.pc = CODE_BASE + 4#64 := rfl
  have hf1 : s1.code s1.pc = some (encodeExt (.fence 0x3#4 0x3#4)) := by
    rw [hpc1]; simpa [s1, rv64WalCommitProg] using hcode 1 (by omega)
  have hs1 := step_fence_helper s1 0x3#4 0x3#4 hf1
  let s2 := (s1.setPC (s1.pc + 4#64)).clearLrReservation.addCost { mem := 1 }
  have hops1 : rv64InstrToPersistOps s1 (encodeExt (.fence 0x3#4 0x3#4)) = [.persistBarrier] := by
    unfold rv64InstrToPersistOps
    rw [decode_encodeExt_none, decodeExt_encodeExt]
  -- Step 2: SD x13, 0(x12)
  have hpc2 : s2.pc = CODE_BASE + 8#64 := by
    change (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64; exact h44
  have hf2 : s2.code s2.pc = some (encode (.SD .x12 .x13 0#12)) := by
    rw [hpc2]; simpa [s2, s1, rv64WalCommitProg] using hcode 2 (by omega)
  have hs2x12 : s2.getReg .x12 = commitAddr := by
    simp [s2, s1, s0, initRv64WalState, MachineState.getReg, MachineState.clearLrReservation]
  have hs2x13 : s2.getReg .x13 = commitMagic := by
    simp [s2, s1, s0, initRv64WalState, MachineState.getReg, MachineState.clearLrReservation]
  have hva2 : isValidAlignedAddr (s2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [hs2x12, hsext0, BitVec.add_zero]; exact hvalC
  have hs2 := step_SD s2 .x12 .x13 0#12 hf2 hva2
  let s3 := ((s2.setMem (writeDword s2.mem (s2.getReg .x12 + BitVec.signExtend 64 0#12) (s2.getReg .x13))).setPC (s2.pc + 4#64)).addCost { mem := 1 }
  have hops2 : rv64InstrToPersistOps s2 (encode (.SD .x12 .x13 0#12)) =
      [.store commitAddr commitMagic, .flushLine commitAddr] := by
    unfold rv64InstrToPersistOps
    rw [decode_encode (.SD .x12 .x13 0#12) trivial]
    simp [hs2x12, hs2x13, hsext0]
  -- Step 3: FENCE 0x3, 0x3
  have hpc3 : s3.pc = CODE_BASE + 12#64 := by
    change s2.pc + 4#64 = CODE_BASE + 12#64; rw [hpc2]; exact h84
  have hf3 : s3.code s3.pc = some (encodeExt (.fence 0x3#4 0x3#4)) := by
    rw [hpc3]; simpa [s3, s2, s1, rv64WalCommitProg] using hcode 3 (by omega)
  have hs3 := step_fence_helper s3 0x3#4 0x3#4 hf3
  let s4 := (s3.setPC (s3.pc + 4#64)).clearLrReservation.addCost { mem := 1 }
  have hops3 : rv64InstrToPersistOps s3 (encodeExt (.fence 0x3#4 0x3#4)) = [.persistBarrier] := by
    unfold rv64InstrToPersistOps
    rw [decode_encodeExt_none, decodeExt_encodeExt]
  -- Step 4: JALR x0, x1, 0
  have hpc4 : s4.pc = CODE_BASE + 16#64 := by
    change s3.pc + 4#64 = CODE_BASE + 16#64; rw [hpc3]; exact h124
  have hf4 : s4.code s4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    rw [hpc4]; simpa [s4, s3, s2, s1, rv64WalCommitProg] using hcode 4 (by omega)
  have hs4x1 : s4.getReg .x1 = HALT_ADDR := by
    simp [s4, s3, s2, s1, s0, initRv64WalState, MachineState.getReg, MachineState.clearLrReservation]
  have hal4 : isAlignedPC ((s4.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
    rw [hs4x1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
  have hs4 := step_JALR s4 .x0 .x1 0#12 hf4 hal4
  let s5 := ((s4.setReg .x0 (s4.pc + 4#64)).setPC ((s4.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hops4 : rv64InstrToPersistOps s4 (encode (.JALR .x0 .x1 0#12)) = [] := by
    unfold rv64InstrToPersistOps
    rw [decode_encode (.JALR .x0 .x1 0#12) trivial]
  refine ⟨s5, ?_, ?_, ?_⟩
  · unfold rv64PersistTrace; rw [hf0, hs0]; dsimp only
    unfold rv64PersistTrace; rw [hf1, hs1]; dsimp only
    unfold rv64PersistTrace; rw [hf2, hs2]; dsimp only
    unfold rv64PersistTrace; rw [hf3, hs3]; dsimp only
    unfold rv64PersistTrace; rw [hf4, hs4]; dsimp only
    unfold rv64PersistTrace; dsimp only
    rw [hops0, hops1, hops2, hops3, hops4]
    rfl
  · simp [s5, hs4x1, hsext0, hHaltAnd]
  · change readDword (writeDword s2.mem (s2.getReg .x12 + BitVec.signExtend 64 0#12) (s2.getReg .x13)) commitAddr = commitMagic
    rw [hs2x12, hs2x13, hsext0, BitVec.add_zero]
    exact readDword_writeDword_same s2.mem commitAddr commitMagic

/-- **End-to-End RV64 `SD`/`FENCE` WAL Crash-Atomicity & Durability Theorem
    (`rv64_wal_fence_atomic_durable`)**:
    Connecting real RV64IM+A execution (`rv64PersistTrace` on `rv64WalCommitProg`)
    directly to the hardware volatile-cache/NVM crash-consistency model:
    1. Executing `rv64WalCommitProg` reaches `HALT_ADDR` with `ops = walBarrierProtocol ...`,
    2. For EVERY prefix `k` of the RV64-emitted persist ops under arbitrary interleaved
       async hardware evictions and ANY `powerCut`, NVM recovers `WalAtomicConsistent`,
    3. After completing the full RV64 `SD; FENCE; SD; FENCE; JALR` trace, for EVERY
       subsequent `powerCut`, BOTH `commitAddr` and `payloadAddr` are unconditionally
       durable in NVM! -/
theorem rv64_wal_fence_atomic_durable
    (initNvm : PersistentNvm)
    (payloadAddr commitAddr newPayload commitMagic : U64)
    (hvalP : isValidAlignedAddr payloadAddr 8 = true)
    (hvalC : isValidAlignedAddr commitAddr 8 = true)
    (hdisj : payloadAddr ≠ commitAddr)
    (hinitUncommitted : initNvm commitAddr ≠ commitMagic) :
    ∃ sFinal ops,
      rv64PersistTrace 5 (initRv64WalState payloadAddr commitAddr newPayload commitMagic rv64WalCommitProg) =
        some (sFinal, ops) ∧
      sFinal.pc = HALT_ADDR ∧
      (∀ k stPre stCrash,
        PersistSteps (PersistState.clean initNvm) (ops.take k) stPre →
        PersistStep stPre (some .powerCut) stCrash →
        WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic) ∧
      (∀ stPost stCrash,
        PersistSteps (PersistState.clean initNvm) ops stPost →
        PersistStep stPost (some .powerCut) stCrash →
        stCrash.nvm commitAddr = commitMagic ∧ stCrash.nvm payloadAddr = newPayload) := by
  obtain ⟨sFinal, htr, hpc, _⟩ :=
    rv64WalCommitProg_emits_walBarrierProtocol payloadAddr commitAddr newPayload commitMagic hvalP hvalC
  exact ⟨sFinal, walBarrierProtocol payloadAddr commitAddr newPayload commitMagic, htr, hpc,
    fun k stPre stCrash hr hc =>
      persist_barrier_wal_atomic initNvm payloadAddr commitAddr newPayload commitMagic
        hdisj hinitUncommitted k stPre stCrash hr hc,
    fun stPost stCrash hr hc =>
      persist_barrier_wal_durable initNvm payloadAddr commitAddr newPayload commitMagic
        hdisj stPost stCrash hr hc⟩

/-- Buggy RV64 WAL program omitting `FENCE` between payload `SD` and commit `SD`. -/
def rv64WalNoFenceProg : List InstWord :=
  [ encode (.SD .x10 .x11 0#12)
  , encode (.SD .x12 .x13 0#12)
  , encode (.JALR .x0 .x1 0#12) ]

/-- **RV64 Missing-`FENCE` Torn-Write Counterexample (`rv64_wal_missing_fence_torn_write`)**:
    Running the real RV64 binary `rv64WalNoFenceProg` (which omits `FENCE` between
    `SD payload` and `SD commit`) emits `walNoBarrierProtocol`, admitting an async
    eviction + `powerCut` that violates `WalAtomicConsistent`! -/
theorem rv64_wal_missing_fence_torn_write :
    let payloadAddr : Word := 0x40000000#64
    let commitAddr  : Word := 0x40000040#64
    let newPayload  : U64  := 0xdeadbeef#64
    let commitMagic : U64  := 0xc0ffee01#64
    let initNvm     : PersistentNvm := fun _ => 0#64
    ∃ sFinal ops stPre stCrash,
      rv64PersistTrace 3 (initRv64WalState payloadAddr commitAddr newPayload commitMagic rv64WalNoFenceProg) =
        some (sFinal, ops) ∧
      sFinal.pc = HALT_ADDR ∧
      PersistSteps (PersistState.clean initNvm) ops stPre ∧
      PersistStep stPre (some .powerCut) stCrash ∧
      ¬ WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic := by
  let payloadAddr : Word := 0x40000000#64
  let commitAddr  : Word := 0x40000040#64
  let newPayload  : U64  := 0xdeadbeef#64
  let commitMagic : U64  := 0xc0ffee01#64
  let s0 := initRv64WalState payloadAddr commitAddr newPayload commitMagic rv64WalNoFenceProg
  have hcode : ∀ k (hk : k < 3),
      s0.code (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some rv64WalNoFenceProg[k] := by
    intro k hk
    have hlw := loadWords_at CODE_BASE rv64WalNoFenceProg k (by omega)
    rw [List.getElem?_eq_getElem (by change k < 3; exact hk)] at hlw
    exact hlw
  have hsext0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have halH : isAlignedPC HALT_ADDR = true := by decide
  have h44 : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
  have hf0 : s0.code s0.pc = some (encode (.SD .x10 .x11 0#12)) := by
    simpa [s0, initRv64WalState, rv64WalNoFenceProg] using hcode 0 (by omega)
  have hs0 := step_SD s0 .x10 .x11 0#12 hf0 (by decide)
  let s1 := ((s0.setMem (writeDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 0#12) (s0.getReg .x11))).setPC (s0.pc + 4#64)).addCost { mem := 1 }
  have hops0 : rv64InstrToPersistOps s0 (encode (.SD .x10 .x11 0#12)) =
      [.store payloadAddr newPayload, .flushLine payloadAddr] := by
    unfold rv64InstrToPersistOps; rw [decode_encode (.SD .x10 .x11 0#12) trivial]; decide
  have hpc1 : s1.pc = CODE_BASE + 4#64 := rfl
  have hf1 : s1.code s1.pc = some (encode (.SD .x12 .x13 0#12)) := by
    rw [hpc1]; simpa [s1, rv64WalNoFenceProg] using hcode 1 (by omega)
  have hs1x12 : s1.getReg .x12 = commitAddr := by
    simp [s1, s0, initRv64WalState, MachineState.getReg]
  have hs1x13 : s1.getReg .x13 = commitMagic := by
    simp [s1, s0, initRv64WalState, MachineState.getReg]
  have hs1 := step_SD s1 .x12 .x13 0#12 hf1 (by rw [hs1x12]; decide)
  let s2 := ((s1.setMem (writeDword s1.mem (s1.getReg .x12 + BitVec.signExtend 64 0#12) (s1.getReg .x13))).setPC (s1.pc + 4#64)).addCost { mem := 1 }
  have hops1 : rv64InstrToPersistOps s1 (encode (.SD .x12 .x13 0#12)) =
      [.store commitAddr commitMagic, .flushLine commitAddr] := by
    unfold rv64InstrToPersistOps; rw [decode_encode (.SD .x12 .x13 0#12) trivial]; simp [hs1x12, hs1x13, hsext0]
  have hpc2 : s2.pc = CODE_BASE + 8#64 := by
    change (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64; exact h44
  have hf2 : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    rw [hpc2]; simpa [s2, s1, rv64WalNoFenceProg] using hcode 2 (by omega)
  have hs2x1 : s2.getReg .x1 = HALT_ADDR := by
    simp [s2, s1, s0, initRv64WalState, MachineState.getReg]
  have hal2 : isAlignedPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
    rw [hs2x1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
  have hs2 := step_JALR s2 .x0 .x1 0#12 hf2 hal2
  let s3 := ((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hops2 : rv64InstrToPersistOps s2 (encode (.JALR .x0 .x1 0#12)) = [] := by
    unfold rv64InstrToPersistOps; rw [decode_encode (.JALR .x0 .x1 0#12) trivial]
  have htr : rv64PersistTrace 3 s0 =
      some (s3, walNoBarrierProtocol payloadAddr commitAddr newPayload commitMagic) := by
    unfold rv64PersistTrace; rw [hf0, hs0]; dsimp only
    unfold rv64PersistTrace; rw [hf1, hs1]; dsimp only
    unfold rv64PersistTrace; rw [hf2, hs2]; dsimp only
    unfold rv64PersistTrace; dsimp only
    rw [hops0, hops1, hops2]; rfl
  obtain ⟨stPre, stCrash, hsteps, hcut, _, _, hnotAtom⟩ := wal_no_barrier_torn_write_witness
  exact ⟨s3, walNoBarrierProtocol payloadAddr commitAddr newPayload commitMagic,
    stPre, stCrash, htr, by simp [s3, hs2x1, hsext0, hHaltAnd], hsteps, hcut, hnotAtom⟩

/-! ## Section 3: Trace/Oracle-Based EUF-CMA Remote Attestation `attest(sigNonce, nonce)` Model -/

/-- Structured Schnorr-style attestation signature pairing a per-signature nonce
    commitment `commitR` (`g^(r % q) mod p`) with scalar response `respS`
    (`(r % q + (sk % q) * e) % q`). -/
structure AttestSig where
  commitR : Nat
  respS   : Nat
  deriving DecidableEq, BEq, Repr

/-- Cryptographic remote attestation quote binding hardware-measured `kernelId`,
    verified `binHash`, and verifier-supplied freshness `nonce` with a
    per-signature nonce-committed signature `signature : AttestSig`. -/
structure AttestQuote where
  kernelId  : Nat
  binHash   : Nat
  nonce     : Nat
  signature : AttestSig
  deriving DecidableEq, BEq, Repr

/-- Hardware TEE / TPM measured-boot state holding immutable boot PCRs and the
    unexportable device attestation signing key. -/
structure TeeState where
  measuredKernelId : Nat
  measuredBinHash  : Nat
  hwSecretKey      : Nat
  deriving DecidableEq, BEq, Repr

/-- Abstract cryptographic attestation signature scheme taking an explicit
    per-signature signing nonce `sigNonce` and producing a structured
    commitment-response signature `AttestSig`. -/
structure AttestScheme where
  keyPub : Nat → Nat
  sign   : Nat → Nat → Nat → Nat → Nat → AttestSig
  verify : Nat → Nat → Nat → Nat → AttestSig → Bool

/-- Correctness of honest signing under `AttestScheme` (universally quantified
    over all secret keys, all per-signature signing nonces, and all messages —
    fully consistent with oracle-based EUF-CMA unforgeability!). -/
def AttestScheme.correct (scheme : AttestScheme) : Prop :=
  ∀ sk sigNonce k b n,
    scheme.verify (scheme.keyPub sk) k b n (scheme.sign sk sigNonce k b n) = true

/-- Hardware `attest(sigNonce, nonce)` instruction: signs the immutable measured
    PCRs `(measuredKernelId, measuredBinHash)` together with the verifier's
    challenge `nonce` using fresh per-signature signing randomness `sigNonce`. -/
def attest (scheme : AttestScheme) (tee : TeeState) (sigNonce nonce : Nat) : AttestQuote :=
  { kernelId  := tee.measuredKernelId
    binHash   := tee.measuredBinHash
    nonce     := nonce
    signature := scheme.sign tee.hwSecretKey sigNonce tee.measuredKernelId tee.measuredBinHash nonce }

/-- Verifier-side attestation check enforcing signature validity, exact nonce
    matching, anti-replay freshness (`nonce ∉ seenNonces`), and exact expected
    `kernelId` and `binHash`. -/
def verifyAttestation (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) : Bool :=
  scheme.verify pubKey q.kernelId q.binHash q.nonce q.signature &&
  (q.nonce == expectedNonce) &&
  !(seenNonces.contains q.nonce) &&
  (q.kernelId == expectedKernel) &&
  (q.binHash == expectedBin)

/-- Stateful verifier transition: checks `verifyAttestation` and, upon acceptance,
    records `q.nonce` into `seenNonces` so any subsequent replay is rejected! -/
def verifierStep (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) : Bool × List Nat :=
  if verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q then
    (true, q.nonce :: seenNonces)
  else
    (false, seenNonces)

/-- Combined attestation oracle & stateful verifier execution state:
    - `tee`: hardware enclave holding unexportable `hwSecretKey` and boot PCRs.
    - `signedQuotes`: oracle log populated EXCLUSIVELY by hardware `attest` calls
      on `tee`.
    - `seenNonces`: verifier's anti-replay nonce log populated by accepted
      verifications. -/
structure AttestSystemState where
  tee          : TeeState
  signedQuotes : List AttestQuote
  seenNonces   : List Nat
  deriving DecidableEq, BEq, Repr

/-- Clean initial attestation system state with empty oracle and replay logs. -/
def AttestSystemState.init (tee : TeeState) : AttestSystemState :=
  { tee := tee, signedQuotes := [], seenNonces := [] }

/-- Operational transition relation for the hardware `attest` oracle and stateful
    verifier:
    - `attestCall`: hardware TEE invokes `attest` on `nonce` and appends the
      resulting quote to `signedQuotes`.
    - `verifyAccept`: stateful verifier accepts a valid fresh quote `q` and
      appends `q.nonce` to `seenNonces`. -/
inductive AttestStep (scheme : AttestScheme) : AttestSystemState → AttestSystemState → Prop
  | attestCall (st : AttestSystemState) (sigNonce nonce : Nat) :
      AttestStep scheme st
        { st with signedQuotes := attest scheme st.tee sigNonce nonce :: st.signedQuotes }

  | verifyAccept (st : AttestSystemState) (expectedKernel expectedBin expectedNonce : Nat)
      (q : AttestQuote)
      (hver : verifyAttestation scheme (scheme.keyPub st.tee.hwSecretKey)
        expectedKernel expectedBin expectedNonce st.seenNonces q = true) :
      AttestStep scheme st
        { st with seenNonces := q.nonce :: st.seenNonces }

/-- Multi-step reflexive-transitive closure of `AttestStep`. -/
inductive AttestSteps (scheme : AttestScheme) : AttestSystemState → AttestSystemState → Prop
  | refl (st : AttestSystemState) : AttestSteps scheme st st
  | step {s0 s1 s2 : AttestSystemState}
      (h1 : AttestStep scheme s0 s1) (h2 : AttestSteps scheme s1 s2) :
      AttestSteps scheme s0 s2

/-- Oracle authenticity invariant: every quote in `signedQuotes` was emitted by a
    genuine hardware `attest` call on `tee` with some per-signature nonce. -/
def OracleQuotesAuthentic (scheme : AttestScheme) (tee : TeeState)
    (signedQuotes : List AttestQuote) : Prop :=
  ∀ q, q ∈ signedQuotes → ∃ sigNonce, q = attest scheme tee sigNonce q.nonce

/-- Every reachable `AttestSteps` trace preserves `tee` immutability and
    `OracleQuotesAuthentic` (since `signedQuotes` is populated ONLY by `attest`). -/
theorem attestSteps_preserves_authentic {scheme : AttestScheme} {s0 s1 : AttestSystemState}
    (hauth : OracleQuotesAuthentic scheme s0.tee s0.signedQuotes)
    (hsteps : AttestSteps scheme s0 s1) :
    s1.tee = s0.tee ∧ OracleQuotesAuthentic scheme s0.tee s1.signedQuotes := by
  induction hsteps with
  | refl _ => exact ⟨rfl, hauth⟩
  | @step a b c h1 _ ih =>
    cases h1 with
    | attestCall sigNonce nonce =>
      have hauthB : OracleQuotesAuthentic scheme a.tee
          (attest scheme a.tee sigNonce nonce :: a.signedQuotes) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact ⟨sigNonce, rfl⟩
        · exact hauth q hrest
      exact ih hauthB
    | verifyAccept _ _ _ _ _ =>
      exact ih hauth

/-- An EUF-CMA attestation adversary receives ONLY the device's public key and
    the oracle transcript `signedQuotes` (never `tee.hwSecretKey`) and outputs
    a candidate quote. -/
abbrev AttestAdversary := Nat → List AttestQuote → AttestQuote

/-- **Trace/Oracle-Based EUF-CMA Unforgeability (`EufCmaUnforgeable`)**:
    For an adversary `adv` without access to `tee.hwSecretKey` interacting with
    the `attest` oracle transcript `signedQuotes`, any quote `q = adv pk signedQuotes`
    that passes signature verification under `tee`'s public key MUST belong to
    `signedQuotes`! (Fully consistent with `AttestScheme.correct`!) -/
def EufCmaUnforgeable (scheme : AttestScheme) (tee : TeeState)
    (signedQuotes : List AttestQuote) (adv : AttestAdversary) : Prop :=
  let q := adv (scheme.keyPub tee.hwSecretKey) signedQuotes
  scheme.verify (scheme.keyPub tee.hwSecretKey) q.kernelId q.binHash q.nonce q.signature = true →
  q ∈ signedQuotes

/-- **Remote Attestation Binding Theorem (`attest_binds_kernel_and_binary`)**:
    In ANY reachable execution `AttestSteps scheme (AttestSystemState.init tee) st`,
    for ANY EUF-CMA adversary `adv` without `tee.hwSecretKey`, if the candidate
    quote `q := adv (scheme.keyPub tee.hwSecretKey) st.signedQuotes` passes
    `verifyAttestation` for `(expectedKernel, expectedBin, expectedNonce)`, then:
    1. `q` genuinely originated from the hardware `attest` oracle (`q ∈ st.signedQuotes`),
    2. Exact binding to `tee`'s measured `kernelId` (`q.kernelId = tee.measuredKernelId = expectedKernel`),
    3. Exact binding to `tee`'s verified `binHash` (`q.binHash = tee.measuredBinHash = expectedBin`),
    4. Exact freshness (`q.nonce = expectedNonce` and `q.nonce ∉ st.seenNonces`). -/
theorem attest_binds_kernel_and_binary
    (scheme : AttestScheme) (tee : TeeState) (st : AttestSystemState)
    (hreach : AttestSteps scheme (AttestSystemState.init tee) st)
    (adv : AttestAdversary)
    (heuf : EufCmaUnforgeable scheme tee st.signedQuotes adv)
    (expectedKernel expectedBin expectedNonce : Nat)
    (hver : verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      expectedKernel expectedBin expectedNonce st.seenNonces
      (adv (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = true) :
    let q := adv (scheme.keyPub tee.hwSecretKey) st.signedQuotes
    q ∈ st.signedQuotes ∧
    q.kernelId = tee.measuredKernelId ∧
    q.binHash = tee.measuredBinHash ∧
    tee.measuredKernelId = expectedKernel ∧
    tee.measuredBinHash = expectedBin ∧
    q.nonce = expectedNonce ∧
    q.nonce ∉ st.seenNonces := by
  let q := adv (scheme.keyPub tee.hwSecretKey) st.signedQuotes
  have hauthInit : OracleQuotesAuthentic scheme (AttestSystemState.init tee).tee
      (AttestSystemState.init tee).signedQuotes := fun _ h => by cases h
  have ⟨_, hauth⟩ := attestSteps_preserves_authentic hauthInit hreach
  unfold verifyAttestation at hver
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨⟨hsig, hnonce⟩, hfresh⟩, hkern⟩, hbin⟩
  have hmem : q ∈ st.signedQuotes := heuf hsig
  obtain ⟨_, hqEq⟩ := hauth q hmem
  have hmk : q.kernelId = tee.measuredKernelId := by rw [hqEq]; rfl
  have hmb : q.binHash = tee.measuredBinHash := by rw [hqEq]; rfl
  refine ⟨hmem, hmk, hmb, hmk.symm.trans hkern, hmb.symm.trans hbin, hnonce, ?_⟩
  intro hseen
  have hc := List.contains_iff_mem.mpr hseen
  rw [hc] at hfresh
  cases hfresh

/-- **Stateful Verifier Replay Rejection (`attest_replay_rejected_after_verify`)**:
    Once `verifierStep` accepts a quote `q` (returning `(true, seenNonces')`),
    replaying `q` (or any quote carrying `q.nonce`) against `seenNonces'` is
    unconditionally rejected! -/
theorem attest_replay_rejected_after_verify
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q qReplay : AttestQuote)
    (hacc : (verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q).1 = true)
    (hsameNonce : qReplay.nonce = q.nonce) :
    let seenNonces' := (verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q).2
    q.nonce ∈ seenNonces' ∧
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces' qReplay = false ∧
    (verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces' qReplay).1 = false := by
  have hver : verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = true := by
    unfold verifierStep at hacc
    cases h : verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q with
    | true => rfl
    | false => simp [h] at hacc
  have hst : verifierStep scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q =
      (true, q.nonce :: seenNonces) := by
    simp [verifierStep, hver]
  have hmem : qReplay.nonce ∈ q.nonce :: seenNonces := by
    rw [hsameNonce]; exact List.mem_cons_self ..
  have hrej : verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce
      (q.nonce :: seenNonces) qReplay = false := by
    unfold verifyAttestation
    simp [hmem]
  refine ⟨by rw [hst]; exact List.mem_cons_self .., by rw [hst]; exact hrej, by rw [hst]; simp [verifierStep, hrej]⟩

/-- Honest attestation completeness: a genuine `attest(sigNonce, freshNonce)` quote
    from `tee` passes verification whenever `freshNonce ∉ seenNonces`. -/
theorem attest_honest_succeeds
    (scheme : AttestScheme) (hcorr : scheme.correct) (tee : TeeState)
    (sigNonce freshNonce : Nat) (seenNonces : List Nat) (hfresh : freshNonce ∉ seenNonces) :
    verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId tee.measuredBinHash freshNonce seenNonces
      (attest scheme tee sigNonce freshNonce) = true := by
  unfold verifyAttestation attest
  simp [hcorr tee.hwSecretKey sigNonce tee.measuredKernelId tee.measuredBinHash freshNonce, hfresh]

/-- Anti-replay rejection: any quote carrying a previously seen (stale) nonce is
    unconditionally rejected. -/
theorem attest_rejects_stale_nonce
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) (hstale : q.nonce ∈ seenNonces) :
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = false := by
  unfold verifyAttestation
  simp [hstale]

/-- Tampered-binary rejection: any quote whose `binHash` differs from the
    verified `expectedBin` is unconditionally rejected. -/
theorem attest_rejects_tampered_binary
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) (htampered : q.binHash ≠ expectedBin) :
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = false := by
  unfold verifyAttestation
  have hbf : (q.binHash == expectedBin) = false := beq_false_of_ne htampered
  simp [hbf]

/-- Tampered-kernel rejection: any quote whose `kernelId` differs from
    `expectedKernel` is unconditionally rejected. -/
theorem attest_rejects_tampered_kernel
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) (htampered : q.kernelId ≠ expectedKernel) :
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = false := by
  unfold verifyAttestation
  have hbf : (q.kernelId == expectedKernel) = false := beq_false_of_ne htampered
  simp [hbf]

/-! ### Class-Scoped Game-Based EUF-CMA Security (`EufCmaGame`) & Nonce Monotonicity -/

/-- Bounded-query adaptive EUF-CMA oracle adversary:
    - `queryCount`: declared signing-oracle query budget (`≤ Q`),
    - `queries`: list of nonces queried to the hardware TEE `attest` oracle
      (capped to length `≤ queryCount` by the game runner),
    - `forge`: given the public key `pk` and the resulting oracle log `oracleLog`,
      outputs a candidate quote. Never receives `tee.hwSecretKey`. -/
structure BoundedAttestAdversary where
  queryCount : Nat
  queries    : Nat → List Nat
  forge      : Nat → List AttestQuote → AttestQuote

/-- Execute an ordered sequence of hardware `attest` oracle queries, assigning
    query `idx` its own private per-signature signing nonce `sigNonces idx`. -/
def runAttestQueries (scheme : AttestScheme) (tee : TeeState)
    (sigNonces : Nat → Nat) : Nat → List Nat → List AttestQuote
  | _, [] => []
  | idx, n :: rest =>
    attest scheme tee (sigNonces idx) n :: runAttestQueries scheme tee sigNonces (idx + 1) rest

/-- Execute the EUF-CMA signing oracle game for `tee` against `adv` using the
    challenger's private per-query signing nonce tape `sigNonces`:
    runs up to `adv.queryCount` hardware `attest` calls on `adv.queries pk` to produce
    `oracleLog` (all authentically generated by `tee`), then runs `adv.forge pk oracleLog`. -/
def runEufCmaGame (scheme : AttestScheme) (tee : TeeState)
    (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary) : List AttestQuote × AttestQuote :=
  let pk := scheme.keyPub tee.hwSecretKey
  let queriedNonces := (adv.queries pk).take adv.queryCount
  let oracleLog := runAttestQueries scheme tee sigNonces 0 queriedNonces
  (oracleLog, adv.forge pk oracleLog)

/-- Forgery winning predicate for the EUF-CMA game: `q` passes signature verification
    under `tee`'s public key AND was NOT produced by any oracle call in `oracleLog`! -/
def AdvWins (scheme : AttestScheme) (tee : TeeState)
    (oracleLog : List AttestQuote) (q : AttestQuote) : Prop :=
  scheme.verify (scheme.keyPub tee.hwSecretKey) q.kernelId q.binHash q.nonce q.signature = true ∧
  q ∉ oracleLog

private theorem runAttestQueries_authentic (scheme : AttestScheme) (tee : TeeState)
    (sigNonces : Nat → Nat) (idx : Nat) (ns : List Nat) :
    OracleQuotesAuthentic scheme tee (runAttestQueries scheme tee sigNonces idx ns) := by
  induction ns generalizing idx with
  | nil =>
    intro q hq; cases hq
  | cons n rest ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact ⟨sigNonces idx, rfl⟩
    · exact ih (idx + 1) q hrest

/-- Every quote in the `runEufCmaGame` oracle transcript is authentic (`OracleQuotesAuthentic`). -/
theorem runEufCmaGame_oracleLog_authentic (scheme : AttestScheme) (tee : TeeState)
    (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary) :
    OracleQuotesAuthentic scheme tee (runEufCmaGame scheme tee sigNonces adv).1 :=
  runAttestQueries_authentic scheme tee sigNonces 0
    ((adv.queries (scheme.keyPub tee.hwSecretKey)).take adv.queryCount)

private theorem attestSteps_trans {scheme : AttestScheme} {s0 s1 s2 : AttestSystemState}
    (h1 : AttestSteps scheme s0 s1) (h2 : AttestSteps scheme s1 s2) :
    AttestSteps scheme s0 s2 := by
  induction h1 with
  | refl _ => exact h2
  | step ha _ ih => exact .step ha (ih h2)

/-- Every `runEufCmaGame` oracle transcript is reachable via `AttestSteps` from
    `AttestSystemState.init tee`. -/
theorem runEufCmaGame_reachable (scheme : AttestScheme) (tee : TeeState)
    (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary) :
    ∃ st : AttestSystemState,
      AttestSteps scheme (AttestSystemState.init tee) st ∧
      st.signedQuotes = (runEufCmaGame scheme tee sigNonces adv).1 ∧
      st.seenNonces = [] := by
  suffices ∀ (ns : List Nat) (idx : Nat) (st0 : AttestSystemState),
      st0.tee = tee →
      ∃ st1 : AttestSystemState,
        AttestSteps scheme st0 st1 ∧
        st1.tee = tee ∧
        st1.signedQuotes = runAttestQueries scheme tee sigNonces idx ns ++ st0.signedQuotes ∧
        st1.seenNonces = st0.seenNonces by
    obtain ⟨st1, hreach, _, hqs, hseen⟩ :=
      this ((adv.queries (scheme.keyPub tee.hwSecretKey)).take adv.queryCount) 0
        (AttestSystemState.init tee) rfl
    exact ⟨st1, hreach, by simpa [runEufCmaGame, AttestSystemState.init] using hqs, hseen⟩
  intro ns
  induction ns with
  | nil =>
    intro idx st0 htee
    exact ⟨st0, .refl st0, htee, rfl, rfl⟩
  | cons n rest ih =>
    intro idx st0 htee
    obtain ⟨stMid, hreachMid, hteeMid, hqsMid, hseenMid⟩ := ih (idx + 1) st0 htee
    let st1 : AttestSystemState :=
      { stMid with signedQuotes := attest scheme stMid.tee (sigNonces idx) n :: stMid.signedQuotes }
    have hstep : AttestStep scheme stMid st1 := AttestStep.attestCall stMid (sigNonces idx) n
    refine ⟨st1, attestSteps_trans hreachMid (.step hstep (.refl st1)), hteeMid, ?_, hseenMid⟩
    simp only [st1, hteeMid, hqsMid, runAttestQueries, List.cons_append]

/-- **Class-Scoped Game-Based EUF-CMA Outcome Law (`EufCmaGame`)**:
    For ANY `scheme`, query bound `Q`, adversary class `AdvClass`, `tee`,
    private signing-nonce tape `sigNonces`, and bounded adversary `adv`
    (`adv.queryCount ≤ Q`), any verifying quote `q` produced in `runEufCmaGame`
    is EITHER in `oracleLog` OR triggers `AdvWins`! -/
def EufCmaGame (scheme : AttestScheme) (Q : Nat) (AdvClass : BoundedAttestAdversary → Prop) : Prop :=
  ∀ (tee : TeeState) (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary),
    AdvClass adv →
    adv.queryCount ≤ Q →
    let res := runEufCmaGame scheme tee sigNonces adv
    scheme.verify (scheme.keyPub tee.hwSecretKey)
      res.2.kernelId res.2.binHash res.2.nonce res.2.signature = true →
    res.2 ∈ res.1 ∨ AdvWins scheme tee res.1 res.2

/-- **Class-Scoped Deterministic Game-Based EUF-CMA Unforgeability (`EufCmaGameSecure`)**:
    No bounded deterministic adversary in `AdvClass` with `adv.queryCount ≤ Q`
    can win `AdvWins` against ANY `TeeState` and ANY signing-nonce tape
    `sigNonces` under `scheme`. Note that worst-case deterministic quantification
    over all `(tee, sigNonces)` holds only for restricted classes (such as
    `RelayOnlyAdvClass`), not for arbitrary unbounded or hardcoded-key
    deterministic adversaries (see `key_leaking_adversary_wins_eufCmaGame`). -/
def EufCmaGameSecure (scheme : AttestScheme) (Q : Nat)
    (AdvClass : BoundedAttestAdversary → Prop) : Prop :=
  ∀ (tee : TeeState) (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary),
    AdvClass adv →
    adv.queryCount ≤ Q →
    let res := runEufCmaGame scheme tee sigNonces adv
    ¬ AdvWins scheme tee res.1 res.2

theorem eufCmaGame_always_holds (scheme : AttestScheme) (Q : Nat)
    (AdvClass : BoundedAttestAdversary → Prop) :
    EufCmaGame scheme Q AdvClass := by
  intro tee sigNonces adv _ _
  dsimp only
  intro hsig
  by_cases hmem :
      (runEufCmaGame scheme tee sigNonces adv).2 ∈ (runEufCmaGame scheme tee sigNonces adv).1
  · exact Or.inl hmem
  · exact Or.inr ⟨hsig, hmem⟩

/-- Class-scoped `EufCmaGameSecure` implies pointwise `EufCmaUnforgeable` for every
    `tee`, signing-nonce tape `sigNonces`, and bounded adversary `adv ∈ AdvClass`
    (connecting the game-based interface directly to the pointwise interface). -/
theorem eufCmaGameSecure_implies_eufCmaUnforgeable
    {scheme : AttestScheme} {Q : Nat} {AdvClass : BoundedAttestAdversary → Prop}
    (hsec : EufCmaGameSecure scheme Q AdvClass)
    (tee : TeeState) (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary)
    (hcls : AdvClass adv) (hq : adv.queryCount ≤ Q) :
    EufCmaUnforgeable scheme tee (runEufCmaGame scheme tee sigNonces adv).1 adv.forge := by
  intro hsig
  by_cases hmem :
      (runEufCmaGame scheme tee sigNonces adv).2 ∈ (runEufCmaGame scheme tee sigNonces adv).1
  · exact hmem
  · exact absurd ⟨hsig, hmem⟩ (hsec tee sigNonces adv hcls hq)

/-- Stateful verifier with strictly monotonic counter-based anti-replay nonces:
    `nextNonce` strictly increases on every accepted challenge, guaranteeing every
    newly issued challenge `≥ nextNonce` is fresh (`∉ seenNonces`). -/
structure MonotonicVerifierState where
  seenNonces : List Nat
  nextNonce  : Nat
  allLtNext  : ∀ n ∈ seenNonces, n < nextNonce

def MonotonicVerifierState.init : MonotonicVerifierState :=
  { seenNonces := [], nextNonce := 0, allLtNext := fun _ h => nomatch h }

/-- Accepting a quote at `expectedNonce = st.nextNonce` advances `nextNonce` strictly
    and preserves `allLtNext`, proving monotonic anti-replay freshness! -/
def MonotonicVerifierState.accept (st : MonotonicVerifierState) : MonotonicVerifierState :=
  { seenNonces := st.nextNonce :: st.seenNonces
    nextNonce  := st.nextNonce + 1
    allLtNext  := fun n hn => by
      rcases List.mem_cons.mp hn with rfl | hrest
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (st.allLtNext n hrest) }

theorem monotonicVerifier_fresh_challenge (st : MonotonicVerifierState) :
    st.nextNonce ∉ st.seenNonces ∧
    st.nextNonce < st.accept.nextNonce ∧
    st.nextNonce ∈ st.accept.seenNonces := by
  refine ⟨fun h => Nat.lt_irrefl _ (st.allLtNext _ h), Nat.lt_succ_self _, List.mem_cons_self ..⟩

/-- **Game-Based Remote Attestation Binding + Monotonic Anti-Replay Theorem
    (`eufCmaGame_implies_binds_kernel_and_binary`)**:
    Derived directly from class-scoped game soundness `EufCmaGameSecure` +
    `runEufCmaGame_oracleLog_authentic` + `MonotonicVerifierState` monotonicity:
    for ANY `tee`, ANY bounded adversary `adv ∈ AdvClass` (`adv.queryCount ≤ Q`),
    and ANY monotonic verifier state `vst`, if `adv`'s output passes
    `verifyAttestation` at fresh challenge `vst.nextNonce`, then:
    1. `q` genuinely originated from the hardware TEE `attest` oracle,
    2. `q.kernelId = tee.measuredKernelId = expectedKernel`,
    3. `q.binHash = tee.measuredBinHash = expectedBin`,
    4. `q.nonce = vst.nextNonce ∉ vst.seenNonces`, AND
    5. Advancing to `vst.accept` unconditionally rejects any replay of `q`! -/
theorem eufCmaGame_implies_binds_kernel_and_binary
    (scheme : AttestScheme) (Q : Nat) (AdvClass : BoundedAttestAdversary → Prop)
    (hsec : EufCmaGameSecure scheme Q AdvClass)
    (tee : TeeState) (sigNonces : Nat → Nat) (adv : BoundedAttestAdversary)
    (hcls : AdvClass adv) (hq : adv.queryCount ≤ Q)
    (vst : MonotonicVerifierState)
    (expectedKernel expectedBin : Nat)
    (hver : verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      expectedKernel expectedBin vst.nextNonce vst.seenNonces
      (runEufCmaGame scheme tee sigNonces adv).2 = true) :
    let res := runEufCmaGame scheme tee sigNonces adv
    res.2 ∈ res.1 ∧
    res.2.kernelId = tee.measuredKernelId ∧
    res.2.binHash = tee.measuredBinHash ∧
    tee.measuredKernelId = expectedKernel ∧
    tee.measuredBinHash = expectedBin ∧
    res.2.nonce = vst.nextNonce ∧
    res.2.nonce ∉ vst.seenNonces ∧
    verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      expectedKernel expectedBin vst.nextNonce vst.accept.seenNonces res.2 = false := by
  let res := runEufCmaGame scheme tee sigNonces adv
  unfold verifyAttestation at hver
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨⟨hsig, hnonce⟩, hfresh⟩, hkern⟩, hbin⟩
  have heuf := eufCmaGameSecure_implies_eufCmaUnforgeable hsec tee sigNonces adv hcls hq
  have hmem : res.2 ∈ res.1 := heuf hsig
  have hauth := runEufCmaGame_oracleLog_authentic scheme tee sigNonces adv
  obtain ⟨_, hqEq⟩ := hauth res.2 hmem
  have hmk : res.2.kernelId = tee.measuredKernelId := by rw [hqEq]; rfl
  have hmb : res.2.binHash = tee.measuredBinHash := by rw [hqEq]; rfl
  have hnotSeen : res.2.nonce ∉ vst.seenNonces := by
    rw [hnonce]; exact (monotonicVerifier_fresh_challenge vst).1
  have hreplayRej : verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      expectedKernel expectedBin vst.nextNonce vst.accept.seenNonces res.2 = false := by
    apply attest_rejects_stale_nonce
    rw [hnonce]
    exact (monotonicVerifier_fresh_challenge vst).2.2
  exact ⟨hmem, hmk, hmb, hmk.symm.trans hkern, hmb.symm.trans hbin, hnonce, hnotSeen, hreplayRej⟩

/-! ### Cryptographic 64-Bit Bijective Feistel Mixing, 256-Bit Sponge Digest & Safe-Prime DLog Attestation -/

/-- Single non-linear 32-bit ARX Feistel round function mixing odd golden-ratio
    multiplication, right-shift diffusion, XOR, and round key addition. -/
def feistelF32 (r rk : BitVec 32) : BitVec 32 :=
  let m := r * 0x9e3779b1#32
  (m ^^^ (m >>> 16)) + rk

/-- 4-round balanced Feistel permutation over 64-bit words keyed by `key : U64`.
    Provably bijective (`feistelMix64_inv_left`, `feistelMix64_inv_right`) with
    strong non-linear diffusion across all 64 bits. -/
def feistelMix64 (key x : U64) : U64 :=
  let k0 : BitVec 32 := key.extractLsb' 0 32
  let k1 : BitVec 32 := key.extractLsb' 32 32
  let l0 : BitVec 32 := x.extractLsb' 32 32
  let r0 : BitVec 32 := x.extractLsb' 0 32
  let l1 := r0
  let r1 := l0 ^^^ feistelF32 r0 (k0 ^^^ 0x243f6a88#32)
  let l2 := r1
  let r2 := l1 ^^^ feistelF32 r1 (k1 ^^^ 0x85a308d3#32)
  let l3 := r2
  let r3 := l2 ^^^ feistelF32 r2 ((k0 + k1) ^^^ 0x13198a2e#32)
  let l4 := r3
  let r4 := l3 ^^^ feistelF32 r3 ((k0 ^^^ k1) ^^^ 0x03707344#32)
  l4 ++ r4

/-- Exact inverse of `feistelMix64`, proving it is a true permutation on `U64`! -/
def feistelMix64Inv (key y : U64) : U64 :=
  let k0 : BitVec 32 := key.extractLsb' 0 32
  let k1 : BitVec 32 := key.extractLsb' 32 32
  let l4 : BitVec 32 := y.extractLsb' 32 32
  let r4 : BitVec 32 := y.extractLsb' 0 32
  let r3 := l4
  let l3 := r4 ^^^ feistelF32 r3 ((k0 ^^^ k1) ^^^ 0x03707344#32)
  let r2 := l3
  let l2 := r3 ^^^ feistelF32 r2 ((k0 + k1) ^^^ 0x13198a2e#32)
  let r1 := l2
  let l1 := r2 ^^^ feistelF32 r1 (k1 ^^^ 0x85a308d3#32)
  let r0 := l1
  let l0 := r1 ^^^ feistelF32 r0 (k0 ^^^ 0x243f6a88#32)
  l0 ++ r0

private theorem bitvec_extract_append_hi (a b : BitVec 32) :
    (a ++ b).extractLsb' 32 32 = a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hnot : ¬ (32 + i < 32) := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [hnot, hsub, BitVec.getLsbD_eq_getElem hi]

private theorem bitvec_extract_append_lo (a b : BitVec 32) :
    (a ++ b).extractLsb' 0 32 = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [hi]

private theorem bitvec_reconstruct_64 (x : U64) :
    x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h32, hsub, hadd]

private theorem xor_cancel_right_32 (a b : BitVec 32) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Proved left-invertibility of `feistelMix64` (exact 64-bit bijection!). -/
theorem feistelMix64_inv_left (key x : U64) :
    feistelMix64Inv key (feistelMix64 key x) = x := by
  unfold feistelMix64Inv feistelMix64
  dsimp only
  rw [bitvec_extract_append_hi, bitvec_extract_append_lo]
  rw [xor_cancel_right_32, xor_cancel_right_32, xor_cancel_right_32, xor_cancel_right_32]
  exact bitvec_reconstruct_64 x

/-- Proved right-invertibility of `feistelMix64`. -/
theorem feistelMix64_inv_right (key y : U64) :
    feistelMix64 key (feistelMix64Inv key y) = y := by
  unfold feistelMix64 feistelMix64Inv
  dsimp only
  rw [bitvec_extract_append_hi, bitvec_extract_append_lo]
  rw [xor_cancel_right_32, xor_cancel_right_32, xor_cancel_right_32, xor_cancel_right_32]
  exact bitvec_reconstruct_64 y

/-- Proved injectivity (zero collisions on any fixed key!) of `feistelMix64`. -/
theorem feistelMix64_injective (key x1 x2 : U64)
    (h : feistelMix64 key x1 = feistelMix64 key x2) : x1 = x2 := by
  have h1 := congrArg (feistelMix64Inv key) h
  rwa [feistelMix64_inv_left, feistelMix64_inv_left] at h1

/-- 4-lane (256-bit) state for the Feistel sponge: `(s0, s1)` are the 128-bit
    rate lanes and `(s2, s3)` form the 128-bit capacity (with domain-separation
    tags injected into `s3`). -/
structure FeistelSpongeState where
  s0 : U64
  s1 : U64
  s2 : U64
  s3 : U64
  deriving DecidableEq, BEq, Repr

/-- Strictness combinator forcing a 64-bit word `x` to WHNF before continuing,
    keeping Lean's call-by-name kernel stack depth `O(1)` across arbitrarily
    many absorbed sponge limbs (well within default `maxRecDepth`). -/
def strictU64 {α : Type} (x : U64) (k : U64 → α) : α :=
  if x == 0#64 then k 0#64 else k x

theorem strictU64_eq {α : Type} (x : U64) (k : U64 → α) :
    strictU64 x k = k x := by
  unfold strictU64
  split
  · rename_i h
    have hx : x = 0#64 := beq_iff_eq.mp h
    subst hx; rfl
  · rfl

/-- Bijective 4-lane 256-bit sponge permutation: applies two chained
    `feistelMix64` permutations across all four 64-bit lanes (diffusing rate
    lanes `(s0, s1)` and domain-tag lane `s3` non-linearly into all four lanes)
    while forcing each lane via `strictU64` so kernel reduction depth stays `O(1)`. -/
def spongeStep (st : FeistelSpongeState) : FeistelSpongeState :=
  match st with
  | ⟨s0, s1, s2, s3⟩ =>
    strictU64 (feistelMix64 (s3 ^^^ 0x510e527fade682d1#64) (s0 ^^^ s2)) fun a0 =>
    strictU64 (feistelMix64 (a0 ^^^ 0x9b05688c2b3e6c1f#64) (s1 ^^^ s3)) fun a1 =>
    { s0 := s2 ^^^ a0, s1 := s3 ^^^ a1, s2 := a0, s3 := a1 }

/-- Exact inverse of `spongeStep`, witnessing that `spongeStep` is a true
    bijection on 256-bit sponge states. -/
def spongeStepInv (st : FeistelSpongeState) : FeistelSpongeState :=
  let a0 := st.s2
  let a1 := st.s3
  let r2 := st.s0 ^^^ a0
  let r3 := st.s1 ^^^ a1
  let r1 := feistelMix64Inv (a0 ^^^ 0x9b05688c2b3e6c1f#64) a1 ^^^ r3
  let r0 := feistelMix64Inv (r3 ^^^ 0x510e527fade682d1#64) a0 ^^^ r2
  { s0 := r0, s1 := r1, s2 := r2, s3 := r3 }

private theorem xor_cancel_right_64 (a b : U64) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Proved left-invertibility of `spongeStep`. -/
theorem spongeStep_inv_left (st : FeistelSpongeState) :
    spongeStepInv (spongeStep st) = st := by
  cases st with
  | mk s0 s1 s2 s3 =>
    simp only [spongeStepInv, spongeStep, strictU64_eq, feistelMix64_inv_left,
      xor_cancel_right_64]

/-- Proved injectivity (zero permutation collisions) of `spongeStep`. -/
theorem spongeStep_injective (st1 st2 : FeistelSpongeState)
    (h : spongeStep st1 = spongeStep st2) : st1 = st2 := by
  have h1 := congrArg spongeStepInv h
  rwa [spongeStep_inv_left, spongeStep_inv_left] at h1

private def TWO_POW_64 : Nat := 18446744073709551616

/-- Structurally recursive canonical little-endian 64-bit limb decomposition of an
    arbitrary-width `Nat` with no trailing zero limbs (zero bit-width truncation). -/
def natLimbs64Aux : Nat → Nat → List U64
  | 0, _ => []
  | fuel + 1, x =>
    if x == 0 then []
    else
      let lo : U64 := BitVec.ofNat 64 x
      let hi : Nat := x / TWO_POW_64
      if hi == 0 then [lo]
      else lo :: natLimbs64Aux fuel hi

/-- Canonical arbitrary-width little-endian 64-bit limb encoding of `x : Nat`:
    `natLimbs64 0 = []`, and every non-zero `x` emits `[limb_0, limb_1, ...]`
    without trailing zero limbs so `natFromLimbs64 (natLimbs64 x) = x` for all `x`. -/
def natLimbs64 (x : Nat) : List U64 :=
  natLimbs64Aux x x

/-- Inverse decoder reconstructing a `Nat` from little-endian 64-bit limbs. -/
def natFromLimbs64 : List U64 → Nat
  | [] => 0
  | w :: rest => w.toNat + TWO_POW_64 * natFromLimbs64 rest

private theorem natFromLimbs64_aux_eq (fuel x : Nat) (h : x ≤ fuel) :
    natFromLimbs64 (natLimbs64Aux fuel x) = x := by
  induction fuel generalizing x with
  | zero =>
    have hx : x = 0 := by omega
    subst hx; rfl
  | succ f ih =>
    unfold natLimbs64Aux
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hbx0 : (x == 0) = false := beq_false_of_ne hx0
      simp only [hbx0, Bool.false_eq_true, ↓reduceIte]
      have htp : TWO_POW_64 = 2 ^ 64 := by decide
      by_cases hhi0 : x / TWO_POW_64 = 0
      · have hbhi : (x / TWO_POW_64 == 0) = true := beq_iff_eq.mpr hhi0
        simp only [hbhi, ↓reduceIte, natFromLimbs64, Nat.mul_zero, Nat.add_zero,
          BitVec.toNat_ofNat, ← htp]
        have hdm := Nat.div_add_mod x TWO_POW_64
        rw [hhi0, Nat.mul_zero, Nat.zero_add] at hdm
        exact hdm
      · have hbhi : (x / TWO_POW_64 == 0) = false := beq_false_of_ne hhi0
        simp only [hbhi, Bool.false_eq_true, ↓reduceIte, natFromLimbs64,
          BitVec.toNat_ofNat, ← htp]
        have hdivLt : x / TWO_POW_64 < x :=
          Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)
        have hle : x / TWO_POW_64 ≤ f := by omega
        rw [ih (x / TWO_POW_64) hle, Nat.add_comm, Nat.div_add_mod]

/-- Exact round-trip decoding of `natLimbs64` over ALL arbitrary-width `Nat`s. -/
theorem natFromLimbs64_natLimbs64 (x : Nat) :
    natFromLimbs64 (natLimbs64 x) = x :=
  natFromLimbs64_aux_eq x x (Nat.le_refl x)

/-- Strict injectivity of canonical 64-bit limb encoding over ALL `Nat` (zero
    truncation at 64, 128, 256, or any bit width). -/
theorem natLimbs64_injective (x y : Nat) (h : natLimbs64 x = natLimbs64 y) : x = y := by
  have h1 := congrArg natFromLimbs64 h
  rwa [natFromLimbs64_natLimbs64, natFromLimbs64_natLimbs64] at h1

/-- Distinct 64-bit field, continuation, odd-tail, and finalization
    domain-separation tags (fractional hex digits of `pi - 3`). All 14 derived
    tags across the 4 fields and 2 finalizers are pairwise distinct. -/
def ATTEST_TAG_KERNEL_ID    : U64 := 0x243f6a8885a308d3#64
def ATTEST_TAG_BIN_HASH     : U64 := 0x13198a2e03707344#64
def ATTEST_TAG_NONCE        : U64 := 0xa4093822299f31d0#64
def ATTEST_TAG_COMMIT_R     : U64 := 0x082efa98ec4e6c89#64
def ATTEST_TAG_CONT_MASK    : U64 := 0x452821e638d01377#64
def ATTEST_TAG_ODD_MASK     : U64 := 0x38d01377be5466cf#64
def ATTEST_TAG_FINAL_DIGEST : U64 := 0xbe5466cf34e90c6c#64
def ATTEST_TAG_FINAL_DLOG   : U64 := 0xc0ac29b7c97c50dd#64

/-- Initial 4-lane sponge state initialized with SHA-256 IV constants. -/
def attestSpongeInit : FeistelSpongeState :=
  { s0 := 0x6a09e667f3bcc908#64
    s1 := 0xbb67ae8584caa73b#64
    s2 := 0x3c6ef372fe94f82b#64
    s3 := 0xa54ff53a5f1d36f1#64 }

/-- Absorb a single 64-bit word into rate lane `s0` with domain tag `tag` in
    capacity lane `s3`, followed by the bijective 4-lane permutation `spongeStep`. -/
def spongeAbsorbOne (st : FeistelSpongeState) (tag w0 : U64) : FeistelSpongeState :=
  match st with
  | ⟨s0, s1, s2, s3⟩ =>
    spongeStep ⟨s0 ^^^ w0, s1, s2, s3 ^^^ tag⟩

/-- Absorb two independent 64-bit words `(w0, w1)` into distinct rate lanes
    `(s0, s1)` (never XORing `w0` and `w1` together) with domain tag `tag` in
    capacity lane `s3`, followed by the bijective 4-lane permutation `spongeStep`. -/
def spongeAbsorbPair (st : FeistelSpongeState) (tag w0 w1 : U64) : FeistelSpongeState :=
  match st with
  | ⟨s0, s1, s2, s3⟩ =>
    spongeStep ⟨s0 ^^^ w0, s1 ^^^ w1, s2, s3 ^^^ tag⟩

/-- Domain-separated finalization applying bijective 4-lane `spongeStep` under `finalTag`. -/
def spongeFinalize (st : FeistelSpongeState) (finalTag : U64) : FeistelSpongeState :=
  match st with
  | ⟨s0, s1, s2, s3⟩ =>
    spongeStep ⟨s0, s1, s2, s3 ^^^ finalTag⟩

/-- Sequentially absorb remaining 64-bit limbs in 2-word chunks (using `pairTag`
    for full pairs and `oddTag` for a trailing single limb), forcing state at
    every step so WHNF stack depth stays `O(1)`. -/
def spongeAbsorbChunks (st : FeistelSpongeState) (pairTag oddTag : U64) :
    List U64 → FeistelSpongeState
  | [] => st
  | [w0] => spongeAbsorbOne st oddTag w0
  | w0 :: w1 :: rest =>
    match spongeAbsorbPair st pairTag w0 w1 with
    | ⟨s0, s1, s2, s3⟩ => spongeAbsorbChunks ⟨s0, s1, s2, s3⟩ pairTag oddTag rest

/-- Canonical length-prefixed absorption of an arbitrary-width `Nat` field:
    encodes `x` canonically as `[limbCount, limb_0, limb_1, ...]` via
    `natLimbs64 x` and absorbs it under distinct per-field header, continuation,
    and odd-tail domain tags (zero 128-bit truncation and zero cross-field XOR). -/
def spongeAbsorbNat (st : FeistelSpongeState) (fieldTag : U64) (x : Nat) : FeistelSpongeState :=
  let limbs := natLimbs64 x
  let lenW : U64 := BitVec.ofNat 64 limbs.length
  match limbs with
  | [] => spongeAbsorbOne st (fieldTag ^^^ ATTEST_TAG_ODD_MASK) lenW
  | w0 :: rest =>
    match spongeAbsorbPair st fieldTag lenW w0 with
    | ⟨s0, s1, s2, s3⟩ =>
      spongeAbsorbChunks ⟨s0, s1, s2, s3⟩
        (fieldTag ^^^ ATTEST_TAG_CONT_MASK)
        (fieldTag ^^^ ATTEST_TAG_ODD_MASK) rest

/-- Absorb the full arbitrary-width `(kernelId, binHash, nonce)` triple with
    distinct field tags and canonical length-prefixed 64-bit limbs. -/
def attestSpongeAbsorbTriple (k b n : Nat) : FeistelSpongeState :=
  match spongeAbsorbNat attestSpongeInit ATTEST_TAG_KERNEL_ID k with
  | ⟨a0, a1, a2, a3⟩ =>
    match spongeAbsorbNat ⟨a0, a1, a2, a3⟩ ATTEST_TAG_BIN_HASH b with
    | ⟨b0, b1, b2, b3⟩ =>
      spongeAbsorbNat ⟨b0, b1, b2, b3⟩ ATTEST_TAG_NONCE n

/-- Pack all four 64-bit sponge lanes into a 256-bit `BitVec`. -/
def FeistelSpongeState.toBitVec256 (st : FeistelSpongeState) : BitVec 256 :=
  (st.s3 ++ st.s2) ++ (st.s1 ++ st.s0)

/-- 4-lane 256-bit domain-separated Feistel sponge digest over arbitrary-width
    `(kernelId, binHash, nonce)` using canonical length-prefixed 64-bit limb
    absorption (no 128-bit truncation and no XOR-combining of distinct inputs). -/
def attestDigest256 (k b n : Nat) : BitVec 256 :=
  (spongeFinalize (attestSpongeAbsorbTriple k b n) ATTEST_TAG_FINAL_DIGEST).toBitVec256

private theorem attestSponge_k7 :
    spongeAbsorbNat attestSpongeInit ATTEST_TAG_KERNEL_ID 7 =
      { s0 := 0x8b2f1b98c38ffd07#64
        s1 := 0x66e449f43cfec3dd#64
        s2 := 0xb741e8ea3d1b052c#64
        s3 := 0xe794d646e640fdff#64 } := rfl

private theorem attestSponge_7_100_42 :
    attestSpongeAbsorbTriple 7 100 42 =
      { s0 := 0x3d5e0b2490186d40#64
        s1 := 0xdfde47cc2314f3df#64
        s2 := 0x490261e41c830b2a#64
        s3 := 0x0fd168233b1fe2a7#64 } := by
  unfold attestSpongeAbsorbTriple
  rw [attestSponge_k7]
  rfl

private theorem attestSponge_7_104_42 :
    attestSpongeAbsorbTriple 7 104 42 =
      { s0 := 0xa26330ba6543a5fd#64
        s1 := 0xb294b6e3bc5afde9#64
        s2 := 0xd63f5a7ae9d8c397#64
        s3 := 0x111d3070dc6ce24f#64 } := by
  unfold attestSpongeAbsorbTriple
  rw [attestSponge_k7]
  rfl

private theorem attestDigest256_7_100_42 :
    attestDigest256 7 100 42 =
      0x3f8361bfc1fa3db3ddcd96de19361b6f8e066f53ce0cd37894cff73a05b51045#256 := by
  unfold attestDigest256
  rw [attestSponge_7_100_42]
  rfl

private theorem attestDigest256_7_104_42 :
    attestDigest256 7 104 42 =
      0xea5ab5135ff2fa8dd038caf75d47f1414513e3acb77714ae0607908db49f32d6#256 := by
  unfold attestDigest256
  rw [attestSponge_7_104_42]
  rfl

/-- 64-bit digest projection of `attestDigest256`. -/
def attestDigest64 (k b n : Nat) : U64 :=
  (attestDigest256 k b n).extractLsb' 0 64

/-- Keyed-PRF attestation scheme over 256-bit digests (`KeyedPrfAttestScheme`). -/
structure KeyedPrfAttestScheme where
  digest   : Nat → Nat → Nat → BitVec 256
  mac      : U64 → BitVec 256 → U64
  verify   : U64 → Nat → Nat → Nat → U64 → Bool

/-- Concrete bijective Feistel-mixing keyed MAC over 256-bit digests:
    folds all four 64-bit lanes of the 256-bit digest through `feistelMix64` keyed
    by secret key `sk : U64`. -/
def feistelKeyedMac (sk : U64) (d : BitVec 256) : U64 :=
  let w0 : U64 := d.extractLsb' 0   64
  let w1 : U64 := d.extractLsb' 64  64
  let w2 : U64 := d.extractLsb' 128 64
  let w3 : U64 := d.extractLsb' 192 64
  let t0 := feistelMix64 sk (w0 ^^^ 0x243f6a8885a308d3#64)
  let t1 := feistelMix64 (sk ^^^ t0) (w1 ^^^ t0)
  let t2 := feistelMix64 (sk ^^^ t1) (w2 ^^^ t1)
  feistelMix64 (sk ^^^ t2) (w3 ^^^ t2)

/-- Concrete keyed-PRF attestation scheme over 256-bit Feistel-sponge digests. -/
def feistelMacAttestScheme : KeyedPrfAttestScheme where
  digest := attestDigest256
  mac    := feistelKeyedMac
  verify := fun sk k b n tag => tag == feistelKeyedMac sk (attestDigest256 k b n)

theorem feistelMacAttestScheme_correct (sk : U64) (k b n : Nat) :
    feistelMacAttestScheme.verify sk k b n
      (feistelMacAttestScheme.mac sk (feistelMacAttestScheme.digest k b n)) = true := by
  simp [feistelMacAttestScheme]

/-- Regression theorem for the keyed-PRF MAC instantiation: tampering `binHash` by `+ 4`
    strictly changes both the 256-bit digest and the keyed Feistel MAC tag! -/
theorem feistelMac_plus4_tamper_rejected :
    let sk : U64 := 0x0123456789abcdef#64
    let tag0 := feistelMacAttestScheme.mac sk (feistelMacAttestScheme.digest 7 100 42)
    let tag4 := feistelMacAttestScheme.mac sk (feistelMacAttestScheme.digest 7 104 42)
    attestDigest256 7 100 42 ≠ attestDigest256 7 104 42 ∧
    tag0 ≠ tag4 ∧
    feistelMacAttestScheme.verify sk 7 104 42 tag0 = false := by
  dsimp only [feistelMacAttestScheme]
  rw [attestDigest256_7_100_42, attestDigest256_7_104_42]
  have htag0 :
      feistelKeyedMac 0x0123456789abcdef#64
        0x3f8361bfc1fa3db3ddcd96de19361b6f8e066f53ce0cd37894cff73a05b51045#256 =
      0x9f4b7c2da53d2c3b#64 := rfl
  have htag4 :
      feistelKeyedMac 0x0123456789abcdef#64
        0xea5ab5135ff2fa8dd038caf75d47f1414513e3acb77714ae0607908db49f32d6#256 =
      0xcf007e3441f6ba2d#64 := rfl
  rw [htag0, htag4]
  decide

/-! ### Fast Exact Modular Exponentiation & 62-Bit Safe-Prime Subgroup DLog Attestation Scheme -/

/-- Strict structurally recursive binary modular exponentiation `(acc * base ^ exp) % mod`:
    the `exp == 0`, `base == 0`, and `acc == 0` guards force all three `Nat` accumulators
    to concrete numerals at every step in Lean's call-by-name kernel, keeping WHNF stack
    depth O(1) per squaring and well within default `maxRecDepth`! -/
def modPowFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, mod, acc => acc % mod
  | fuel + 1, base, exp, mod, acc =>
    if exp == 0 then acc % mod
    else if base == 0 then 0
    else if acc == 0 then 0
    else
      let acc' := if exp % 2 == 1 then (acc * base) % mod else acc
      modPowFuel fuel ((base * base) % mod) (exp / 2) mod acc'

/-- Compute `(base ^ exp) % mod` in at most 64 binary squarings (exact for all `exp < 2^64`). -/
def modPow (base exp mod : Nat) : Nat :=
  modPowFuel 64 (base % mod) exp mod (1 % mod)

private theorem pow_mod_base (a e m : Nat) : ((a % m) ^ e) % m = (a ^ e) % m := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem modPowFuel_eq_pow (fuel base exp mod acc : Nat) (hbound : exp < 2 ^ fuel) :
    modPowFuel fuel base exp mod acc = (acc * base ^ exp) % mod := by
  induction fuel generalizing base exp acc with
  | zero =>
    have hexp0 : exp = 0 := by simp at hbound; omega
    subst hexp0
    simp [modPowFuel]
  | succ f ih =>
    unfold modPowFuel
    by_cases hz : exp = 0
    · subst hz; simp
    · have hbeq0 : (exp == 0) = false := beq_false_of_ne hz
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      by_cases hb0 : base = 0
      · subst hb0
        simp [Nat.zero_pow (Nat.pos_of_ne_zero hz)]
      · have hbeqb : (base == 0) = false := beq_false_of_ne hb0
        simp only [hbeqb, Bool.false_eq_true, ↓reduceIte]
        by_cases ha0 : acc = 0
        · subst ha0; simp
        · have hbeqa : (acc == 0) = false := beq_false_of_ne ha0
          simp only [hbeqa, Bool.false_eq_true, ↓reduceIte]
          have hhalf : exp / 2 < 2 ^ f := by
            rw [Nat.pow_succ] at hbound; omega
          rw [ih ((base * base) % mod) (exp / 2) _ hhalf]
          have hsq : ((base * base) % mod) ^ (exp / 2) % mod = (base ^ (2 * (exp / 2))) % mod := by
            rw [pow_mod_base]
            have h2 : base * base = base ^ 2 := by rw [Nat.pow_two]
            rw [h2, ← Nat.pow_mul]
          by_cases hodd : exp % 2 = 1
          · have hbeq : (exp % 2 == 1) = true := beq_iff_eq.mpr hodd
            simp only [hbeq, ↓reduceIte]
            rw [Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_succ']
            have hdecomp : (2 * (exp / 2)).succ = exp := by omega
            rw [hdecomp]
          · have hbeq : (exp % 2 == 1) = false := beq_false_of_ne hodd
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rw [Nat.mul_mod, hsq, ← Nat.mul_mod]
            have hdecomp : 2 * (exp / 2) = exp := by omega
            rw [hdecomp]

/-- Exact equivalence between fast structurally recursive `modPow` and `(base ^ exp) % mod`
    for every 64-bit exponent `exp < 2^64`. -/
theorem modPow_eq_pow_mod (base exp mod : Nat) (hbound : exp < 2 ^ 64) :
    modPow base exp mod = (base ^ exp) % mod := by
  unfold modPow
  rw [modPowFuel_eq_pow 64 (base % mod) exp mod (1 % mod) hbound]
  rw [Nat.mul_mod, Nat.mod_mod, pow_mod_base, ← Nat.mul_mod, Nat.one_mul]

/-- 62-bit safe prime `p = 2 * q + 1` where BOTH `p` and `q` are prime:
    - `ATTEST_ORDER_Q = 2305843009213688669` (61-bit prime subgroup order — no small subgroup factors)
    - `ATTEST_PRIME_P = 4611686018427377339` (`2 * q + 1`, 62-bit safe prime)
    - `ATTEST_GEN_G   = 4` (quadratic residue generator of order `q`: `4^q ≡ 1 (mod p)`)

    **Parameter-size note:** This 62-bit safe-prime group models the exact Schnorr
    prime-order subgroup algebraic structure so Lean kernel verification remains
    fast. It does NOT provide computational discrete-log hardness against real-world
    attackers (~`2^30.5` Pollard-rho group operations); production deployment
    requires >= 256-bit prime-order groups (or standard elliptic curves such as
    Ed25519 / P-256). -/
def ATTEST_ORDER_Q : Nat := 2305843009213688669
def ATTEST_PRIME_P : Nat := 4611686018427377339
def ATTEST_GEN_G   : Nat := 4

/-- Domain-separated 256-bit Fiat-Shamir challenge digest binding arbitrary-width
    per-signature nonce commitment `commitR` together with arbitrary-width
    `(kernelId, binHash, nonce)` via canonical length-prefixed 64-bit limb
    absorption into the 4-lane Feistel sponge (zero 128-bit truncation and zero
    cross-field XOR cancellation). Binding `commitR` inside the hash prevents
    rogue-commitment forgery (`choose s, set R = g^s * pk^(-e)`). -/
def dlogAttestHashWithCommit (commitR k b n : Nat) : Nat :=
  match attestSpongeAbsorbTriple k b n with
  | ⟨a0, a1, a2, a3⟩ =>
    match spongeAbsorbNat ⟨a0, a1, a2, a3⟩ ATTEST_TAG_COMMIT_R commitR with
    | ⟨b0, b1, b2, b3⟩ =>
      (spongeFinalize ⟨b0, b1, b2, b3⟩ ATTEST_TAG_FINAL_DLOG).toBitVec256.toNat

/-- Schnorr Fiat-Shamir challenge scalar `e = H(R, k, b, n) mod q`. -/
def dlogAttestChallenge (commitR k b n : Nat) : Nat :=
  dlogAttestHashWithCommit commitR k b n % ATTEST_ORDER_Q

/-- Schnorr-style discrete-log attestation scheme over the 61-bit prime-order
    subgroup of `(Z / ATTEST_PRIME_P Z)*` with per-signature nonce commitments
    and commitment-bound arbitrary-width Fiat-Shamir challenges (modeling Schnorr
    algebraic structure for fast Lean kernel verification; production deployment
    requires >= 256-bit prime-order groups for computational DLOG hardness):
    - `keyPub sk = g^(sk % q) mod p`
    - `sign sk r k b n = { commitR := R, respS := s }` where
      `R = g^(r % q) mod p`, `e = dlogAttestChallenge R k b n`, and
      `s = (r % q + (sk % q) * e) % q`
    - `verify pk k b n sig`: checks subgroup membership
      `R < p ∧ R ≠ 0 ∧ R^q ≡ 1 (mod p)`, scalar range `s < q`, and the
      Schnorr verification equation `g^s ≡ R * pk^e (mod p)`. -/
def dlogAttestScheme : AttestScheme where
  keyPub := fun sk => modPow ATTEST_GEN_G (sk % ATTEST_ORDER_Q) ATTEST_PRIME_P
  sign   := fun sk sigNonce k b n =>
    let rMod := sigNonce % ATTEST_ORDER_Q
    let commitR := modPow ATTEST_GEN_G rMod ATTEST_PRIME_P
    let e := dlogAttestChallenge commitR k b n
    let respS := (rMod + (sk % ATTEST_ORDER_Q) * e) % ATTEST_ORDER_Q
    { commitR := commitR, respS := respS }
  verify := fun pk k b n sig =>
    decide (sig.commitR < ATTEST_PRIME_P) &&
    decide (sig.commitR ≠ 0) &&
    (modPow sig.commitR ATTEST_ORDER_Q ATTEST_PRIME_P == 1) &&
    decide (sig.respS < ATTEST_ORDER_Q) &&
    (modPow ATTEST_GEN_G sig.respS ATTEST_PRIME_P ==
      (sig.commitR * modPow pk (dlogAttestChallenge sig.commitR k b n) ATTEST_PRIME_P) % ATTEST_PRIME_P)

private theorem attest_order_q_pos : 0 < ATTEST_ORDER_Q := by decide

private theorem attest_prime_p_pos : 0 < ATTEST_PRIME_P := by decide

private theorem attest_order_q_lt_pow64 : ATTEST_ORDER_Q < 2 ^ 64 := by decide

private theorem attest_gen_order_one :
    modPow ATTEST_GEN_G ATTEST_ORDER_Q ATTEST_PRIME_P = 1 := by
  decide

private theorem attest_gen_pow_q_mod_p :
    (ATTEST_GEN_G ^ ATTEST_ORDER_Q) % ATTEST_PRIME_P = 1 := by
  rw [← modPow_eq_pow_mod _ _ _ attest_order_q_lt_pow64]
  exact attest_gen_order_one

private theorem attest_gen_pow_q_mul_mod_p (k : Nat) :
    ((ATTEST_GEN_G ^ ATTEST_ORDER_Q) ^ k) % ATTEST_PRIME_P = 1 := by
  induction k with
  | zero => rw [Nat.pow_zero]; decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, attest_gen_pow_q_mod_p]; decide

private theorem attest_pow_period (x : Nat) :
    (ATTEST_GEN_G ^ (x % ATTEST_ORDER_Q)) % ATTEST_PRIME_P =
      (ATTEST_GEN_G ^ x) % ATTEST_PRIME_P := by
  have hdecomp : ATTEST_GEN_G ^ x =
      (ATTEST_GEN_G ^ ATTEST_ORDER_Q) ^ (x / ATTEST_ORDER_Q) *
      ATTEST_GEN_G ^ (x % ATTEST_ORDER_Q) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [hdecomp, Nat.mul_mod, attest_gen_pow_q_mul_mod_p (x / ATTEST_ORDER_Q), Nat.one_mul, Nat.mod_mod]

/-- Every generator power `g^(r % q) mod p` lies strictly in the prime-order-`q`
    subgroup of `(Z / ATTEST_PRIME_P Z)*`: `R < p`, `R ≠ 0`, and `R^q ≡ 1 (mod p)`. -/
private theorem attest_gen_pow_in_subgroup (r : Nat) (hr : r < ATTEST_ORDER_Q) :
    let R := modPow ATTEST_GEN_G r ATTEST_PRIME_P
    R < ATTEST_PRIME_P ∧ R ≠ 0 ∧ modPow R ATTEST_ORDER_Q ATTEST_PRIME_P = 1 := by
  have hr64 : r < 2 ^ 64 := Nat.lt_trans hr attest_order_q_lt_pow64
  have hReq : modPow ATTEST_GEN_G r ATTEST_PRIME_P = (ATTEST_GEN_G ^ r) % ATTEST_PRIME_P :=
    modPow_eq_pow_mod _ _ _ hr64
  dsimp only
  rw [hReq]
  refine ⟨Nat.mod_lt _ attest_prime_p_pos, ?_, ?_⟩
  · intro hzero
    have hprod : (ATTEST_GEN_G ^ r * ATTEST_GEN_G ^ (ATTEST_ORDER_Q - r)) % ATTEST_PRIME_P = 1 := by
      rw [← Nat.pow_add]
      have hsum : r + (ATTEST_ORDER_Q - r) = ATTEST_ORDER_Q := by omega
      rw [hsum]
      exact attest_gen_pow_q_mod_p
    rw [Nat.mul_mod, hzero, Nat.zero_mul, Nat.zero_mod] at hprod
    exact Nat.zero_ne_one hprod
  · rw [modPow_eq_pow_mod _ _ _ attest_order_q_lt_pow64, pow_mod_base, ← Nat.pow_mul,
        Nat.mul_comm r ATTEST_ORDER_Q, Nat.pow_mul]
    exact attest_gen_pow_q_mul_mod_p r

/-- Universal Schnorr group equation: whenever `s < q`, `r < q`, and
    `s = (r + (sk % q) * e) % q` with `e < q`, then
    `g^s ≡ (g^r mod p) * (g^(sk % q) mod p)^e (mod p)`. -/
private theorem attest_schnorr_group_eq (sk r e s : Nat)
    (hr : r < ATTEST_ORDER_Q) (he : e < ATTEST_ORDER_Q) (hs : s < ATTEST_ORDER_Q)
    (hrel : (r + (sk % ATTEST_ORDER_Q) * e) % ATTEST_ORDER_Q = s) :
    modPow ATTEST_GEN_G s ATTEST_PRIME_P =
      (modPow ATTEST_GEN_G r ATTEST_PRIME_P *
        modPow (dlogAttestScheme.keyPub sk) e ATTEST_PRIME_P) % ATTEST_PRIME_P := by
  have hr64 : r < 2 ^ 64 := Nat.lt_trans hr attest_order_q_lt_pow64
  have he64 : e < 2 ^ 64 := Nat.lt_trans he attest_order_q_lt_pow64
  have hs64 : s < 2 ^ 64 := Nat.lt_trans hs attest_order_q_lt_pow64
  have hsk64 : sk % ATTEST_ORDER_Q < 2 ^ 64 :=
    Nat.lt_trans (Nat.mod_lt _ attest_order_q_pos) attest_order_q_lt_pow64
  dsimp only [dlogAttestScheme]
  rw [modPow_eq_pow_mod _ _ _ hs64, modPow_eq_pow_mod _ _ _ hr64,
      modPow_eq_pow_mod _ _ _ hsk64, modPow_eq_pow_mod _ _ _ he64]
  rw [← hrel, attest_pow_period]
  rw [Nat.mul_mod, Nat.mod_mod, pow_mod_base, ← Nat.mul_mod, ← Nat.pow_mul,
      Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]

/-- Universal signing correctness of the hardened 62-bit safe-prime Schnorr
    `dlogAttestScheme` over ALL secret keys `sk`, ALL per-signature nonces `sigNonce`,
    and ALL messages `(k, b, n)`. -/
theorem dlogAttestScheme_correct : dlogAttestScheme.correct := by
  intro sk sigNonce k b n
  unfold dlogAttestScheme
  dsimp only
  have hrLt : sigNonce % ATTEST_ORDER_Q < ATTEST_ORDER_Q := Nat.mod_lt _ attest_order_q_pos
  have heLt : dlogAttestChallenge (modPow ATTEST_GEN_G (sigNonce % ATTEST_ORDER_Q) ATTEST_PRIME_P) k b n <
      ATTEST_ORDER_Q := Nat.mod_lt _ attest_order_q_pos
  have hsLt : (sigNonce % ATTEST_ORDER_Q +
      sk % ATTEST_ORDER_Q *
        dlogAttestChallenge (modPow ATTEST_GEN_G (sigNonce % ATTEST_ORDER_Q) ATTEST_PRIME_P) k b n) %
      ATTEST_ORDER_Q < ATTEST_ORDER_Q := Nat.mod_lt _ attest_order_q_pos
  obtain ⟨hRlt, hRne, hRord⟩ := attest_gen_pow_in_subgroup (sigNonce % ATTEST_ORDER_Q) hrLt
  have hgrp := attest_schnorr_group_eq sk (sigNonce % ATTEST_ORDER_Q)
    (dlogAttestChallenge (modPow ATTEST_GEN_G (sigNonce % ATTEST_ORDER_Q) ATTEST_PRIME_P) k b n)
    ((sigNonce % ATTEST_ORDER_Q +
      sk % ATTEST_ORDER_Q *
        dlogAttestChallenge (modPow ATTEST_GEN_G (sigNonce % ATTEST_ORDER_Q) ATTEST_PRIME_P) k b n) %
      ATTEST_ORDER_Q)
    hrLt heLt hsLt rfl
  simp only [dlogAttestScheme] at hgrp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hRlt, hRne⟩, hRord⟩, hsLt⟩, hgrp⟩

private theorem dlog_verify_false_of_group_ne (pk k b n : Nat) (sig : AttestSig)
    (h : modPow ATTEST_GEN_G sig.respS ATTEST_PRIME_P ≠
      (sig.commitR * modPow pk (dlogAttestChallenge sig.commitR k b n) ATTEST_PRIME_P) % ATTEST_PRIME_P) :
    dlogAttestScheme.verify pk k b n sig = false := by
  unfold dlogAttestScheme
  dsimp only
  rw [beq_false_of_ne h, Bool.and_false]

private theorem dlog_invalid_subgroup_R_rejected_sig (pk k b n : Nat) (sig : AttestSig)
    (hbad : sig.commitR = 0 ∨ ATTEST_PRIME_P ≤ sig.commitR ∨
      modPow sig.commitR ATTEST_ORDER_Q ATTEST_PRIME_P ≠ 1) :
    dlogAttestScheme.verify pk k b n sig = false := by
  unfold dlogAttestScheme
  dsimp only
  rcases hbad with h0 | hge | hord
  · simp [h0]
  · have hnotlt : ¬ (sig.commitR < ATTEST_PRIME_P) := by omega
    simp [hnotlt]
  · have hbeq : (modPow sig.commitR ATTEST_ORDER_Q ATTEST_PRIME_P == 1) = false := beq_false_of_ne hord
    simp [hbeq]

private theorem witness_pk5_eq : dlogAttestScheme.keyPub 5 = 1024 := rfl

private theorem witness_R0_eq :
    modPow ATTEST_GEN_G 0x1337beef ATTEST_PRIME_P = 3904054509322869135 := rfl

private theorem witness_altR_eq :
    modPow ATTEST_GEN_G (0x1337beef + 1) ATTEST_PRIME_P = 1781159982009344523 := rfl

private theorem witness_H_R0_100_eq :
    dlogAttestHashWithCommit 3904054509322869135 7 100 42 =
      34689092638613124044153713712090240929492526179526912887457027488895054331591 := by
  unfold dlogAttestHashWithCommit
  rw [attestSponge_7_100_42]
  rfl

private theorem witness_H_R0_104_eq :
    dlogAttestHashWithCommit 3904054509322869135 7 104 42 =
      45416442377413367351297453950451328280657114735252470906188753412627183948071 := by
  unfold dlogAttestHashWithCommit
  rw [attestSponge_7_104_42]
  rfl

private theorem witness_H_altR_100_eq :
    dlogAttestHashWithCommit 1781159982009344523 7 100 42 =
      10661943815780792964434436204825181780042199259592923053899372000226694558305 := by
  unfold dlogAttestHashWithCommit
  rw [attestSponge_7_100_42]
  rfl

private theorem witness_sig0_eq :
    dlogAttestScheme.sign 5 0x1337beef 7 100 42 =
      { commitR := 3904054509322869135, respS := 209124317342218568 } := by
  unfold dlogAttestScheme dlogAttestChallenge
  dsimp only
  have hrm : 0x1337beef % ATTEST_ORDER_Q = 0x1337beef := rfl
  rw [hrm, witness_R0_eq, witness_H_R0_100_eq]
  rfl

private theorem witness_gs0_eq :
    modPow ATTEST_GEN_G 209124317342218568 ATTEST_PRIME_P = 4253033795048677483 := by decide

private theorem attestSponge_limb_xor :
    attestSpongeAbsorbTriple 7 (100 + 2 ^ 64) (42 + 2 ^ 64) =
      { s0 := 0xdc8db231374b3240#64
        s1 := 0x2e37eceb8c66bbb8#64
        s2 := 0x4c4aeeed9bdf6432#64
        s3 := 0x7834ef11f579d0f5#64 } := by
  unfold attestSpongeAbsorbTriple
  rw [attestSponge_k7]
  rfl

private theorem attestSponge_bin_hi128 :
    attestSpongeAbsorbTriple 7 (100 + 2 ^ 128) 42 =
      { s0 := 0xef2131f8c8092799#64
        s1 := 0x996d11a671f24841#64
        s2 := 0x9a0b07319766186a#64
        s3 := 0x0af04ac3becb9ce9#64 } := by
  unfold attestSpongeAbsorbTriple
  rw [attestSponge_k7]
  rfl

private theorem attestSponge_kern_hi128 :
    attestSpongeAbsorbTriple (7 + 2 ^ 128) 100 42 =
      { s0 := 0x7e042fb6c101c81d#64
        s1 := 0x7d5b88e0c915886f#64
        s2 := 0xf3d8fdb9c04ddae5#64
        s3 := 0x4c9b2fe0a253b585#64 } := rfl

private theorem witness_H_R0_limbXor_eq :
    dlogAttestHashWithCommit 3904054509322869135 7 (100 + 2 ^ 64) (42 + 2 ^ 64) =
      77916914929214903436199397556213932068584411513821833209114932217456000630891 := by
  unfold dlogAttestHashWithCommit
  rw [attestSponge_limb_xor]
  rfl

private theorem witness_H_R0_binHi128_eq :
    dlogAttestHashWithCommit 3904054509322869135 7 (100 + 2 ^ 128) 42 =
      23286262834255168738633142529092850378084053365674997990863975617148595378063 := by
  unfold dlogAttestHashWithCommit
  rw [attestSponge_bin_hi128]
  rfl

private theorem witness_H_R0_kernHi128_eq :
    dlogAttestHashWithCommit 3904054509322869135 (7 + 2 ^ 128) 100 42 =
      45787402895781060623357096887169875740920557305146887957191867578950265156395 := by
  unfold dlogAttestHashWithCommit
  rw [attestSponge_kern_hi128]
  rfl

/-- Explicit regression theorem closing the audit's `$O(1)` `+4` forgery (`§4.1`)
    under the hardened per-signature nonce-commitment scheme:
    tampering `binHash` from `100` to `104` (`+ 4`) strictly changes
    `dlogAttestHashWithCommit` and is unconditionally rejected by BOTH
    `dlogAttestScheme.verify` AND `verifyAttestation`! -/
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
  rw [witness_sig0_eq, witness_pk5_eq]
  dsimp only
  have hver :
      dlogAttestScheme.verify 1024 7 (100 + 4) 42
        { commitR := 3904054509322869135, respS := 209124317342218568 } = false := by
    apply dlog_verify_false_of_group_ne
    dsimp only
    unfold dlogAttestChallenge
    rw [witness_gs0_eq, show (100 + 4 : Nat) = 104 from rfl, witness_H_R0_104_eq]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (45416442377413367351297453950451328280657114735252470906188753412627183948071 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 921974080967036766 := rfl
    rw [hrhs]
    decide
  refine ⟨?_, hver, ?_⟩
  · rw [witness_H_R0_100_eq, witness_H_R0_104_eq]
    decide
  · unfold verifyAttestation
    dsimp only
    rw [hver]
    rfl

/-- Regression theorem closing the high-limb XOR cancellation forgery:
    an honest signature on `(7, 100, 42)` yields a strictly different digest and
    challenge on `(7, 100 + 2^64, 42 + 2^64)` and is rejected by
    `dlogAttestScheme.verify`. -/
theorem dlog_limb_xor_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
    attestDigest256 7 100 42 ≠ attestDigest256 7 (100 + 2 ^ 64) (42 + 2 ^ 64) ∧
    dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
      dlogAttestHashWithCommit sig0.commitR 7 (100 + 2 ^ 64) (42 + 2 ^ 64) ∧
    dlogAttestScheme.verify pk 7 (100 + 2 ^ 64) (42 + 2 ^ 64) sig0 = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [attestDigest256_7_100_42]
    have hd :
        attestDigest256 7 (100 + 2 ^ 64) (42 + 2 ^ 64) =
          0x9a45a5ce7ef2758452b311c17f27c66d5c252c10bf62a91d1ef9ff2ce4f8a25f#256 := by
      unfold attestDigest256
      rw [attestSponge_limb_xor]
      rfl
    rw [hd]
    decide
  · rw [witness_sig0_eq]
    dsimp only
    rw [witness_H_R0_100_eq, witness_H_R0_limbXor_eq]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [witness_sig0_eq, witness_pk5_eq]
    dsimp only
    unfold dlogAttestChallenge
    rw [witness_gs0_eq, witness_H_R0_limbXor_eq]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (77916914929214903436199397556213932068584411513821833209114932217456000630891 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 1249774033604392881 := rfl
    rw [hrhs]
    decide

/-- Regression theorem closing the `binHash` `>= 2^128` truncation forgery:
    an honest signature on `(7, 100, 42)` yields a strictly different digest and
    challenge on `(7, 100 + 2^128, 42)` and is rejected by
    `dlogAttestScheme.verify`. -/
theorem dlog_binhash_hi128_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
    attestDigest256 7 100 42 ≠ attestDigest256 7 (100 + 2 ^ 128) 42 ∧
    dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
      dlogAttestHashWithCommit sig0.commitR 7 (100 + 2 ^ 128) 42 ∧
    dlogAttestScheme.verify pk 7 (100 + 2 ^ 128) 42 sig0 = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [attestDigest256_7_100_42]
    have hd :
        attestDigest256 7 (100 + 2 ^ 128) 42 =
          0x625f3ed7590e7fc362715d8b90b48838d6fb12dbd32cef46f87a5aba07d29052#256 := by
      unfold attestDigest256
      rw [attestSponge_bin_hi128]
      rfl
    rw [hd]
    decide
  · rw [witness_sig0_eq]
    dsimp only
    rw [witness_H_R0_100_eq, witness_H_R0_binHi128_eq]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [witness_sig0_eq, witness_pk5_eq]
    dsimp only
    unfold dlogAttestChallenge
    rw [witness_gs0_eq, witness_H_R0_binHi128_eq]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (23286262834255168738633142529092850378084053365674997990863975617148595378063 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 321289242241534740 := rfl
    rw [hrhs]
    decide

/-- Regression theorem closing the `kernelId` `>= 2^128` truncation forgery:
    an honest signature on `(7, 100, 42)` yields a strictly different digest and
    challenge on `(7 + 2^128, 100, 42)` and is rejected by
    `dlogAttestScheme.verify`. -/
theorem dlog_kernelid_hi128_forgery_rejected :
    let pk := dlogAttestScheme.keyPub 5
    let sig0 := dlogAttestScheme.sign 5 0x1337beef 7 100 42
    attestDigest256 7 100 42 ≠ attestDigest256 (7 + 2 ^ 128) 100 42 ∧
    dlogAttestHashWithCommit sig0.commitR 7 100 42 ≠
      dlogAttestHashWithCommit sig0.commitR (7 + 2 ^ 128) 100 42 ∧
    dlogAttestScheme.verify pk (7 + 2 ^ 128) 100 42 sig0 = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [attestDigest256_7_100_42]
    have hd :
        attestDigest256 (7 + 2 ^ 128) 100 42 =
          0x5ff1677b1f224ad5ca599fd6ac946ccdad3e2e548998f33c3981626f6cd9b628#256 := by
      unfold attestDigest256
      rw [attestSponge_kern_hi128]
      rfl
    rw [hd]
    decide
  · rw [witness_sig0_eq]
    dsimp only
    rw [witness_H_R0_100_eq, witness_H_R0_kernHi128_eq]
    decide
  · apply dlog_verify_false_of_group_ne
    rw [witness_sig0_eq, witness_pk5_eq]
    dsimp only
    unfold dlogAttestChallenge
    rw [witness_gs0_eq, witness_H_R0_kernHi128_eq]
    have hrhs :
        (3904054509322869135 *
          modPow 1024
            (45787402895781060623357096887169875740920557305146887957191867578950265156395 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 4059115313295792681 := rfl
    rw [hrhs]
    decide

/-- Universal invalid-subgroup commitment rejection: any `commitR` that is zero,
    out of canonical range (`≥ p`), or fails the prime-order subgroup check
    `R^q ≡ 1 (mod p)` is unconditionally rejected for ALL `(pk, k, b, n, s)`. -/
theorem dlog_invalid_subgroup_R_rejected (pk k b n R s : Nat)
    (hbad : R = 0 ∨ ATTEST_PRIME_P ≤ R ∨ modPow R ATTEST_ORDER_Q ATTEST_PRIME_P ≠ 1) :
    dlogAttestScheme.verify pk k b n { commitR := R, respS := s } = false :=
  dlog_invalid_subgroup_R_rejected_sig pk k b n { commitR := R, respS := s } hbad

/-- Tampering `commitR` (either to another valid prime-order subgroup element `g^(r+1) mod p`
    or to the non-canonical representative `R + p`) is unconditionally rejected by
    `dlogAttestScheme.verify`! -/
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
    rw [witness_sig0_eq, witness_altR_eq]
    dsimp only
    unfold dlogAttestChallenge
    rw [witness_H_R0_100_eq, witness_H_altR_100_eq]
    decide
  · apply dlog_verify_false_of_group_ne
    dsimp only
    rw [witness_sig0_eq, witness_pk5_eq, witness_altR_eq]
    dsimp only
    unfold dlogAttestChallenge
    rw [witness_gs0_eq, witness_H_altR_100_eq]
    have hrhs :
        (1781159982009344523 *
          modPow 1024
            (10661943815780792964434436204825181780042199259592923053899372000226694558305 % ATTEST_ORDER_Q)
            ATTEST_PRIME_P) % ATTEST_PRIME_P = 4591063400098576970 := rfl
    rw [hrhs]
    decide
  · apply dlog_invalid_subgroup_R_rejected_sig
    exact Or.inr (Or.inl (Nat.le_add_left _ _))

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

/-- Rogue-commitment forgery rejection: choosing an arbitrary response `s` and an
    uncoupled pre-chosen challenge `e0`, then solving `R_rogue = g^s * pk^(q - e0) mod p`
    produces a valid subgroup commitment satisfying `g^s ≡ R_rogue * pk^e0 (mod p)`,
    yet is strictly rejected by `dlogAttestScheme.verify` because `commitR` is bound
    inside `dlogAttestChallenge`! -/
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
  have hrogueEq :
      (modPow ATTEST_GEN_G 100 ATTEST_PRIME_P *
        modPow (dlogAttestScheme.keyPub 5) (ATTEST_ORDER_Q - 15) ATTEST_PRIME_P) % ATTEST_PRIME_P =
      modPow ATTEST_GEN_G 25 ATTEST_PRIME_P := by
    have h5lt : 5 % ATTEST_ORDER_Q = 5 := by decide
    have hpkEq : dlogAttestScheme.keyPub 5 = (ATTEST_GEN_G ^ 5) % ATTEST_PRIME_P := by
      dsimp only [dlogAttestScheme]
      rw [h5lt, modPow_eq_pow_mod _ _ _ (by decide)]
    rw [modPow_eq_pow_mod _ _ _ (by decide), modPow_eq_pow_mod _ _ _ (by decide),
        modPow_eq_pow_mod _ _ _ (by decide), hpkEq]
    rw [Nat.mul_mod, Nat.mod_mod, pow_mod_base, ← Nat.mul_mod, ← Nat.pow_mul,
        Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    have hexp : 100 + 5 * (ATTEST_ORDER_Q - 15) = ATTEST_ORDER_Q * 5 + 25 := by decide
    rw [hexp, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, attest_gen_pow_q_mul_mod_p 5,
        Nat.one_mul, Nat.mod_mod]
  obtain ⟨hRlt, hRne, hRord⟩ := attest_gen_pow_in_subgroup 25 (by decide)
  have hgrp0 : modPow ATTEST_GEN_G 100 ATTEST_PRIME_P =
      (modPow ATTEST_GEN_G 25 ATTEST_PRIME_P *
        modPow (dlogAttestScheme.keyPub 5) 15 ATTEST_PRIME_P) % ATTEST_PRIME_P :=
    attest_schnorr_group_eq 5 25 15 100 (by decide) (by decide) (by decide) (by decide)
  have hR25 : modPow ATTEST_GEN_G 25 ATTEST_PRIME_P = 1125899906842624 := rfl
  have he25 : dlogAttestChallenge 1125899906842624 7 100 42 = 281361839644682695 := by
    unfold dlogAttestChallenge dlogAttestHashWithCommit
    rw [attestSponge_7_100_42]
    rfl
  have hchalNe : dlogAttestChallenge (modPow ATTEST_GEN_G 25 ATTEST_PRIME_P) 7 100 42 ≠ 15 := by
    rw [hR25, he25]; decide
  rw [hrogueEq]
  refine ⟨hRlt, hRne, hRord, hgrp0, hchalNe, ?_⟩
  apply dlog_verify_false_of_group_ne
  dsimp only
  rw [hR25, witness_pk5_eq, he25]
  have hlhs : modPow ATTEST_GEN_G 100 ATTEST_PRIME_P = 19320948525056000 := rfl
  have hrhs :
      (1125899906842624 * modPow 1024 281361839644682695 ATTEST_PRIME_P) % ATTEST_PRIME_P =
        260931932672454328 := rfl
  rw [hlhs, hrhs]
  decide

/-! ### Fixed-Challenge Algebraic Equivocation & Restricted-Class 1-Query Key-Recovery Impossibility Proofs -/

private theorem add_mod_lt_two_mul {x y q : Nat} (hx : x < q) (hy : y < q) :
    (x + y) % q = if x + y < q then x + y else x + y - q := by
  split
  · rename_i hlt; exact Nat.mod_eq_of_lt hlt
  · rename_i hge
    have hsub : x + y - q < q := by omega
    have heq : x + y = (x + y - q) + q := by omega
    calc
      (x + y) % q = ((x + y - q) + q) % q := congrArg (· % q) heq
      _ = (x + y - q) % q := Nat.add_mod_right _ _
      _ = x + y - q := Nat.mod_eq_of_lt hsub

private theorem mul_mod_left (a b q : Nat) : ((a % q) * b) % q = (a * b) % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mul_mod_right (a b q : Nat) : (a * (b % q)) % q = (a * b) % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mod_add_cancel_right {a b c q : Nat} (hq : 0 < q)
    (ha : a < q) (hb : b < q) (h : (a + c) % q = (b + c) % q) : a = b := by
  have hcm : c % q < q := Nat.mod_lt c hq
  have ha' : (a + c % q) % q = (a + c) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hb' : (b + c % q) % q = (b + c) % q := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : (a + c % q) % q = (b + c % q) % q := by rw [ha', hb', h]
  rw [add_mod_lt_two_mul ha hcm, add_mod_lt_two_mul hb hcm] at h1
  split at h1 <;> split at h1 <;> omega

private theorem mod_sub_add_cancel {s b q : Nat} (hq : 0 < q) (hs : s < q) :
    ((s + q - b % q) % q + b) % q = s := by
  have hb : b % q < q := Nat.mod_lt b hq
  have hsum : s + q - b % q + b % q = s + q := by omega
  calc
    ((s + q - b % q) % q + b) % q
        = ((s + q - b % q) % q % q + b % q) % q := Nat.add_mod ..
    _ = ((s + q - b % q) % q + b % q % q) % q := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = ((s + q - b % q) + b % q) % q := (Nat.add_mod ..).symm
    _ = (s + q) % q := by rw [hsum]
    _ = s := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hs]

private theorem mod_mul_cancel_unit {q e eInv x y : Nat}
    (hinv : (e * eInv) % q = 1) (heq : (x * eInv) % q = (y * eInv) % q) :
    x % q = y % q := by
  have h1 : ((x * eInv) % q * e) % q = ((y * eInv) % q * e) % q := by rw [heq]
  have hx : ((x * eInv) % q * e) % q = x % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm eInv e,
        Nat.mul_mod x (e * eInv), hinv, Nat.mul_one, Nat.mod_mod]
  have hy : ((y * eInv) % q * e) % q = y % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_comm eInv e,
        Nat.mul_mod y (e * eInv), hinv, Nat.mul_one, Nat.mod_mod]
  rw [← hx, ← hy, h1]

/-- The legacy 1-query linear key-recovery formula that broke the old fixed-`r = 1`
    scheme: given response `respS`, modular inverse `eInv` of the challenge
    (`(e * eInv) % q = 1`), and guessed nonce `rGuess`, computes
    `((respS + q - rGuess % q) * eInv) % q`. -/
def legacyLinearKeyRecovery (rGuess respS eInv : Nat) : Nat :=
  ((respS + ATTEST_ORDER_Q - rGuess % ATTEST_ORDER_Q) * eInv) % ATTEST_ORDER_Q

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

private theorem witness_e4_eq :
    dlogAttestChallenge (modPow ATTEST_GEN_G 1 ATTEST_PRIME_P) 7 100 42 = 992301991646641737 := by
  have h4 : modPow ATTEST_GEN_G 1 ATTEST_PRIME_P = 4 := rfl
  rw [h4]
  unfold dlogAttestChallenge dlogAttestHashWithCommit
  rw [attestSponge_7_100_42]
  rfl

private theorem witness_e16_eq :
    dlogAttestChallenge (modPow ATTEST_GEN_G 2 ATTEST_PRIME_P) 7 100 42 = 884267885568511880 := by
  have h16 : modPow ATTEST_GEN_G 2 ATTEST_PRIME_P = 16 := rfl
  rw [h16]
  unfold dlogAttestChallenge dlogAttestHashWithCommit
  rw [attestSponge_7_100_42]
  rfl

/-- **No 1-Query Response-Only Key Extractor (`dlog_no_1query_response_extractor`)**:
    Rules out any deterministic extractor `extract : Nat → Nat → Nat → Nat → Nat`
    that inspects ONLY `(k, b, n, sig.respS)` — without observing `sig.commitR`
    (or `pk`) — from recovering `sk % q` across all `(sk, r)` pairs: concrete
    keys `sk1 = 0` and `sk2 = 617191085208706803` with nonces `r1 = 1` and
    `r2 = 2` produce the identical response `respS = 1`.

    **Model-scope note:** This does NOT rule out unbounded extractors given
    `sig.commitR` (or `pk`), which can information-theoretically solve discrete
    logarithms in this 62-bit verification model group. -/
theorem dlog_no_1query_response_extractor :
    ¬ ∃ (extract : Nat → Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        extract k b n (dlogAttestScheme.sign sk r k b n).respS = sk % ATTEST_ORDER_Q := by
  rintro ⟨extract, hex⟩
  have hs1 : (dlogAttestScheme.sign 0 1 7 100 42).respS = 1 := by
    unfold dlogAttestScheme
    dsimp only
    rw [Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
    rfl
  have hs2 : (dlogAttestScheme.sign 617191085208706803 2 7 100 42).respS = 1 := by
    unfold dlogAttestScheme
    dsimp only
    have h2m : 2 % ATTEST_ORDER_Q = 2 := rfl
    rw [h2m, witness_e16_eq]
    rfl
  have hne : (0 % ATTEST_ORDER_Q) ≠ (617191085208706803 % ATTEST_ORDER_Q) := by decide
  have h1 := hex 0 1 7 100 42
  have h2 := hex 617191085208706803 2 7 100 42
  rw [hs1] at h1
  rw [hs2] at h2
  exact hne (h1.symm.trans h2)

/-- **No 1-Query `R`-Independent-Nonce Linear Key Extractor
    (`dlog_no_1query_linear_extractor`)**:
    Rules out the exact algebraic extractor class
    `(a(k, b, n, R) * (s + q - rGuess(k, b, n) % q)) % q`, where the multiplier
    `a` may depend arbitrarily on `(k, b, n, R)` (e.g., computing `e^(-1) mod q`
    from `R`) while the guessed nonce `rGuess(k, b, n)` does NOT depend on `R`.
    (Does not rule out an extractor whose nonce recovery depends on `R`, such as
    solving `dlog_g(R)`.) -/
theorem dlog_no_1query_linear_extractor :
    ¬ ∃ (a : Nat → Nat → Nat → Nat → Nat) (rGuess : Nat → Nat → Nat → Nat),
      ∀ sk r k b n,
        let sig := dlogAttestScheme.sign sk r k b n
        (a k b n sig.commitR *
          (sig.respS + ATTEST_ORDER_Q - rGuess k b n % ATTEST_ORDER_Q)) % ATTEST_ORDER_Q =
          sk % ATTEST_ORDER_Q := by
  rintro ⟨a, rGuess, hex⟩
  let q := ATTEST_ORDER_Q
  have hq : 0 < q := attest_order_q_pos
  let gM := rGuess 7 100 42 % q
  have hgLt : gM < q := Nat.mod_lt _ hq
  have hpin : ∀ r : Nat, r < q → r = gM := by
    intro r hr
    let R := modPow ATTEST_GEN_G r ATTEST_PRIME_P
    let e := dlogAttestChallenge R 7 100 42
    let aR := a 7 100 42 R
    have h0 : (aR * (r + q - gM)) % q = 0 := by
      have := hex 0 r 7 100 42
      simpa [dlogAttestScheme, Nat.mod_eq_of_lt hr, R, e, aR, gM, q] using this
    have h1 : (aR * ((r + e) % q + q - gM)) % q = 1 := by
      have h1lt : 1 < q := by decide
      have := hex 1 r 7 100 42
      simpa [dlogAttestScheme, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h1lt, R, e, aR, gM, q] using this
    have hshift : ((r + e) % q + q - gM) % q = ((r + q - gM) + e) % q := by
      apply mod_add_cancel_right (c := gM) hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)
      have hlhs : (((r + e) % q + q - gM) % q + gM) % q = (r + e) % q := by
        have := mod_sub_add_cancel (s := (r + e) % q) (b := gM) hq (Nat.mod_lt _ hq)
        simpa [Nat.mod_eq_of_lt hgLt] using this
      have hrhs : ((((r + q - gM) + e) % q) + gM) % q = (r + e) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : r + q - gM + e + gM = (r + e) + q := by omega
        rw [hsum, Nat.add_mod_right]
      rw [hlhs, hrhs]
    have hunit : (e * aR) % q = 1 := by
      have hstep : (aR * ((r + e) % q + q - gM)) % q = (e * aR) % q := by
        calc
          (aR * ((r + e) % q + q - gM)) % q
              = (aR * (((r + e) % q + q - gM) % q)) % q := (mul_mod_right _ _ _).symm
          _ = (aR * (((r + q - gM) + e) % q)) % q := by rw [hshift]
          _ = (aR * ((r + q - gM) + e)) % q := mul_mod_right _ _ _
          _ = ((aR * (r + q - gM)) % q + (aR * e) % q) % q := by
                rw [Nat.mul_add, Nat.add_mod]
          _ = (0 + (aR * e) % q) % q := by rw [h0]
          _ = (e * aR) % q := by rw [Nat.zero_add, Nat.mod_mod, Nat.mul_comm]
      rw [← hstep, h1]
    have hzero : (r + q - gM) % q = 0 := by
      have hcomm : ((r + q - gM) * aR) % q = (0 * aR) % q := by
        rw [Nat.mul_comm, h0, Nat.zero_mul, Nat.zero_mod]
      have := mod_mul_cancel_unit hunit hcomm
      simpa using this
    apply mod_add_cancel_right (c := gM) hq hr hgLt
    have hsum : (r + q - gM) + gM = r + q := by omega
    calc
      (r + gM) % q = ((r + q) + gM) % q := by
        rw [Nat.add_assoc, Nat.add_comm q gM, ← Nat.add_assoc, Nat.add_mod_right]
      _ = (((r + q - gM) + gM) + gM) % q := by rw [hsum]
      _ = ((r + q - gM) % q + (gM + gM) % q) % q := by
        rw [Nat.add_assoc, Nat.add_mod]
      _ = (0 + (gM + gM) % q) % q := by rw [hzero]
      _ = (gM + gM) % q := by rw [Nat.zero_add, Nat.mod_mod]
  have h1eq := hpin 1 (by decide)
  have h2eq := hpin 2 (by decide)
  have h12 : (1 : Nat) = 2 := h1eq.trans h2eq.symm
  cases h12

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
  have hq : 0 < q := attest_order_q_pos
  let c0 := c 7 100 42
  have hrel : ∀ r : Nat, r < q →
      (r + c0 * dlogAttestChallenge (modPow ATTEST_GEN_G r ATTEST_PRIME_P) 7 100 42) % q = 0 := by
    intro r hr
    let R := modPow ATTEST_GEN_G r ATTEST_PRIME_P
    let e := dlogAttestChallenge R 7 100 42
    let aR := a 7 100 42 R
    have h0 : (aR * r + c0) % q = 0 := by
      have := hex 0 r 7 100 42
      simpa [dlogAttestScheme, Nat.mod_eq_of_lt hr, R, e, aR, c0, q] using this
    have h1 : (aR * ((r + e) % q) + c0) % q = 1 := by
      have h1lt : 1 < q := by decide
      have := hex 1 r 7 100 42
      simpa [dlogAttestScheme, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt h1lt, R, e, aR, c0, q] using this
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
  let e1 := dlogAttestChallenge (modPow ATTEST_GEN_G 1 ATTEST_PRIME_P) 7 100 42
  let e2 := dlogAttestChallenge (modPow ATTEST_GEN_G 2 ATTEST_PRIME_P) 7 100 42
  have hr1 : (1 + c0 * e1) % q = 0 := hrel 1 (by decide)
  have hr2 : (2 + c0 * e2) % q = 0 := hrel 2 (by decide)
  have he2Eq : (e2 + c0 * e1 * e2) % q = 0 := by
    calc
      (e2 + c0 * e1 * e2) % q = ((1 + c0 * e1) * e2) % q := by rw [Nat.add_mul, Nat.one_mul]
      _ = (((1 + c0 * e1) % q) * e2) % q := (mul_mod_left _ _ _).symm
      _ = (0 * e2) % q := by rw [hr1]
      _ = 0 := by rw [Nat.zero_mul, Nat.zero_mod]
  have h2e1Eq : ((2 * e1) % q + c0 * e1 * e2) % q = 0 := by
    calc
      ((2 * e1) % q + c0 * e1 * e2) % q
          = (2 * e1 + c0 * e1 * e2) % q := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = ((2 + c0 * e2) * e1) % q := by
            rw [Nat.add_mul, Nat.mul_assoc c0 e2 e1, Nat.mul_comm e2 e1, ← Nat.mul_assoc]
      _ = (((2 + c0 * e2) % q) * e1) % q := (mul_mod_left _ _ _).symm
      _ = (0 * e1) % q := by rw [hr2]
      _ = 0 := by rw [Nat.zero_mul, Nat.zero_mod]
  have hcol : e2 = (2 * e1) % q :=
    mod_add_cancel_right hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (he2Eq.trans h2e1Eq.symm)
  have hne : e2 ≠ (2 * e1) % q := by
    dsimp only [e1, e2, q]
    rw [witness_e4_eq, witness_e16_eq]
    decide
  exact hne hcol

/-- **Two-Message Fixed-Challenge Algebraic Response Equivocation
    (`dlog_two_message_fresh_nonces_underdetermined`)**:
    Extends `dlog_response_equivocation_1query` to two messages under fixed
    challenges `e1 = dlogAttestChallenge R1 k1 b1 n1` and
    `e2 = dlogAttestChallenge R2 k2 b2 n2`:
    1. For ANY candidate key `sk2`, ANY two messages `(k1, b1, n1)`, `(k2, b2, n2)`,
       ANY fixed commitments `(R1, R2)`, and ANY two responses `s1 < q, s2 < q`,
       there exist UNIQUE `r1 < q, r2 < q` satisfying
       `r_i + (sk2 % q) * e_i ≡ s_i (mod q)` whose matching subgroup commitments
       `(R1', R2')` satisfy BOTH Schnorr group equations under `pk2` for those
       *fixed* challenges `(e1, e2)`.
    2. Instantiated on ANY two honest signatures produced under `sk1` with
       arbitrary nonces `(r1Orig, r2Orig)`, there exist unique `(r1', r2')`
       satisfying both fixed-challenge modular response equations under `sk2`.

    **Model-scope note:** As in `dlog_response_equivocation_1query`, this is
    fixed-challenge algebraic response equivocation; it does NOT claim `(R_i', s_i)`
    verifies under the concrete hash `dlogAttestChallenge R_i' k_i b_i n_i` in the
    standard model. In the ROM, programming `H(R_i', k_i, b_i, n_i) := e_i` yields
    2-query SHVZK simulation, whereas with concrete `(R1, R2)` and `pk` fixed in
    the standard model, `sk mod q` is information-theoretically determined by DLOG. -/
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

/-- Bounded relay-only adversary class: deterministic adversaries restricted to
    returning an existing quote from the oracle log (or emitting an out-of-range
    invalid response `respS ≥ ATTEST_ORDER_Q` when the log is empty). -/
def RelayOnlyAdvClass (adv : BoundedAttestAdversary) : Prop :=
  ∀ pk log,
    adv.forge pk log ∈ log ∨
    (adv.forge pk log).signature.respS ≥ ATTEST_ORDER_Q

/-- Deterministic soundness against bounded relay-only adversaries
    (`RelayOnlyAdvClass`): proves `EufCmaGameSecure dlogAttestScheme Q RelayOnlyAdvClass`
    across all `TeeState`s and signing-nonce tapes `sigNonces`, showing that the
    game-based `EufCmaGameSecure` interface is inhabited and sound for
    `RelayOnlyAdvClass`.

    **Scope note:** Worst-case deterministic quantification `∀ tee sigNonces`
    cannot hold for arbitrary unbounded or hardcoded-key deterministic adversaries
    (as demonstrated by `key_leaking_adversary_wins_eufCmaGame` below); this
    theorem is NOT a claim of computational EUF-CMA security against general PPT
    adversaries. -/
theorem eufCmaGame_relay_class_secure (Q : Nat) :
    EufCmaGameSecure dlogAttestScheme Q RelayOnlyAdvClass := by
  intro tee sigNonces adv hcls _
  dsimp only
  rintro ⟨hsig, hnotMem⟩
  rcases hcls (dlogAttestScheme.keyPub tee.hwSecretKey)
      (runEufCmaGame dlogAttestScheme tee sigNonces adv).1 with hmem | hge
  · exact hnotMem hmem
  · have hlt : (runEufCmaGame dlogAttestScheme tee sigNonces adv).2.signature.respS <
        ATTEST_ORDER_Q := by
      simp only [dlogAttestScheme, Bool.and_eq_true, decide_eq_true_eq] at hsig
      exact hsig.1.2
    change (adv.forge (dlogAttestScheme.keyPub tee.hwSecretKey)
      (runEufCmaGame dlogAttestScheme tee sigNonces adv).1).signature.respS < ATTEST_ORDER_Q at hlt
    omega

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

/-- **Concrete Non-Vacuous Attestation Model Witness (`attest_model_nonvacuous`)**:
    Explicitly instantiates `dlogAttestScheme`, a concrete `TeeState`, a
    reachable `AttestSystemState` populated ONLY by hardware `attest` with a
    fresh per-signature nonce, a relaying adversary AND a forging/tampering
    adversary (neither holding `hwSecretKey`), proving ALL hypotheses of
    `attest_binds_kernel_and_binary` AND `AttestScheme.correct` hold
    SIMULTANEOUSLY (making `→ False` impossible!), and verifying stateful
    anti-replay rejection after acceptance! -/
theorem attest_model_nonvacuous :
    ∃ (scheme : AttestScheme) (tee : TeeState) (st stAfter : AttestSystemState)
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
        (advTamper (scheme.keyPub tee.hwSecretKey) st.signedQuotes) = false := by
  let tee : TeeState := { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }
  let q0 := attest dlogAttestScheme tee 0x1337beef 42
  let s0 := AttestSystemState.init tee
  let s1 : AttestSystemState := { s0 with signedQuotes := [q0] }
  have hstep01 : AttestStep dlogAttestScheme s0 s1 := AttestStep.attestCall s0 0x1337beef 42
  have hreach : AttestSteps dlogAttestScheme s0 s1 := .step hstep01 (.refl s1)
  let fallbackSig : AttestSig := { commitR := 0, respS := 99 }
  -- Relay adversary outputs the head quote from oracle transcript `signedQuotes`
  let advRelay : AttestAdversary := fun _ qs =>
    qs.headD { kernelId := 0, binHash := 0, nonce := 0, signature := fallbackSig }
  -- Tampering adversary modifies `binHash` from 100 to 104 (+4 regression!) without knowing `hwSecretKey`
  let advTamper : AttestAdversary := fun _ qs =>
    let q := qs.headD { kernelId := 0, binHash := 0, nonce := 0, signature := fallbackSig }
    { q with binHash := q.binHash + 4 }
  have hrelayEq : advRelay (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes = q0 := rfl
  have heufRelay : EufCmaUnforgeable dlogAttestScheme tee s1.signedQuotes advRelay := by
    intro _
    rw [hrelayEq]
    exact List.mem_cons_self ..
  have htamperVerifyFalse :
      dlogAttestScheme.verify (dlogAttestScheme.keyPub tee.hwSecretKey)
        (advTamper (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes).kernelId
        (advTamper (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes).binHash
        (advTamper (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes).nonce
        (advTamper (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes).signature = false :=
    dlog_plus4_tamper_rejected.2.1
  have heufTamper : EufCmaUnforgeable dlogAttestScheme tee s1.signedQuotes advTamper := by
    intro htrue
    rw [htamperVerifyFalse] at htrue
    cases htrue
  have hfresh : (advRelay (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes).nonce ∉ s1.seenNonces := by
    simp [s1, s0, AttestSystemState.init]
  have hverRelay : verifyAttestation dlogAttestScheme (dlogAttestScheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId tee.measuredBinHash 42 s1.seenNonces
      (advRelay (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes) = true := by
    rw [hrelayEq]
    exact attest_honest_succeeds dlogAttestScheme dlogAttestScheme_correct tee 0x1337beef 42 [] (by simp)
  let s2 : AttestSystemState := { s1 with seenNonces := q0.nonce :: s1.seenNonces }
  have hstep12 : AttestStep dlogAttestScheme s1 s2 :=
    AttestStep.verifyAccept s1 tee.measuredKernelId tee.measuredBinHash 42 q0
      (by simpa [hrelayEq, s1, s0, AttestSystemState.init] using hverRelay)
  have hreplayRej : verifyAttestation dlogAttestScheme (dlogAttestScheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId tee.measuredBinHash 42 s2.seenNonces
      (advRelay (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes) = false := by
    rw [hrelayEq]
    exact attest_rejects_stale_nonce _ _ _ _ _ s2.seenNonces q0 (List.mem_cons_self ..)
  have htamperRej : verifyAttestation dlogAttestScheme (dlogAttestScheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId tee.measuredBinHash 42 s1.seenNonces
      (advTamper (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes) = false := by
    unfold verifyAttestation
    rw [htamperVerifyFalse]
    rfl
  exact ⟨dlogAttestScheme, tee, s1, s2, advRelay, advTamper,
    dlogAttestScheme_correct, hreach, heufRelay, heufTamper,
    hfresh, hverRelay, hstep12, hreplayRej, htamperRej⟩

end WrelaTargets.Domains.SecHw
