/-
  Wrela.Constitution.SecHw: v4 Hardware Security & Persistence Contracts.
  1. Speculative execution leakage model (`SpecDirective`, `SpecLeakageEvent`,
     `specStep`, `specStepN`) over real RV64IM (`Wrela.Isa.Rv64`) machine words:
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
  3. Trace/oracle-based EUF-CMA remote attestation `attest(nonce)` model
     (`AttestQuote`, `AttestSystemState`, `AttestStep`, `EufCmaUnforgeable`,
     stateful `verifierStep` rejecting replays), proving exact kernel & binary
     hash binding (`attest_binds_kernel_and_binary`), replay rejection after
     stateful verification (`attest_replay_rejected_after_verify`), and a
     concrete non-vacuous asymmetric model witness (`attest_model_nonvacuous`)
     simultaneously satisfying `AttestScheme.correct`, oracle EUF-CMA
     unforgeability, and nonce freshness.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import Wrela.Isa.Rv64
import Wrela.Semantics

namespace Wrela.Constitution.SecHw

open Wrela.Isa.Rv64
open Wrela.Semantics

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
    (hbad : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = false) :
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
      have hnullBad : isValidAlignedAddr (0#64 : U64) 8 = false := by decide
      have hb1 : isValidAlignedAddr (s1.getReg .x5 + BitVec.signExtend 64 0#12) 8 = false := by
        rw [hx5_1, hmAddr0, hsext0, BitVec.add_zero]; exact hnullBad
      have hb2 : isValidAlignedAddr (s2.getReg .x5 + BitVec.signExtend 64 0#12) 8 = false := by
        rw [hx5_2, hmAddr0, hsext0, BitVec.add_zero]; exact hnullBad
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
  have hnullBad : isValidAlignedAddr (0#64 : U64) 8 = false := by decide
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
      have hbad : isValidAlignedAddr (a8.getReg .x5 + BitVec.signExtend 64 0#12) 8 = false := by
        rw [ha8_x5, hsext0, BitVec.add_zero]; exact hnullBad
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

/-! ## Section 3: Trace/Oracle-Based EUF-CMA Remote Attestation `attest(nonce)` Model -/

/-- Cryptographic remote attestation quote binding hardware-measured `kernelId`,
    verified `binHash`, and verifier-supplied freshness `nonce`. -/
structure AttestQuote where
  kernelId  : Nat
  binHash   : Nat
  nonce     : Nat
  signature : Nat
  deriving DecidableEq, BEq, Repr

/-- Hardware TEE / TPM measured-boot state holding immutable boot PCRs and the
    unexportable device attestation signing key. -/
structure TeeState where
  measuredKernelId : Nat
  measuredBinHash  : Nat
  hwSecretKey      : Nat
  deriving DecidableEq, BEq, Repr

/-- Abstract cryptographic attestation signature scheme. -/
structure AttestScheme where
  keyPub : Nat → Nat
  sign   : Nat → Nat → Nat → Nat → Nat
  verify : Nat → Nat → Nat → Nat → Nat → Bool

/-- Correctness of honest signing under `AttestScheme` (universally quantified
    over all secret keys and messages — fully consistent with oracle-based
    EUF-CMA unforgeability!). -/
def AttestScheme.correct (scheme : AttestScheme) : Prop :=
  ∀ sk k b n, scheme.verify (scheme.keyPub sk) k b n (scheme.sign sk k b n) = true

/-- Hardware `attest(nonce)` instruction: signs the immutable measured PCRs
    `(measuredKernelId, measuredBinHash)` together with the verifier's `nonce`. -/
def attest (scheme : AttestScheme) (tee : TeeState) (nonce : Nat) : AttestQuote :=
  { kernelId  := tee.measuredKernelId
    binHash   := tee.measuredBinHash
    nonce     := nonce
    signature := scheme.sign tee.hwSecretKey tee.measuredKernelId tee.measuredBinHash nonce }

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
  | attestCall (st : AttestSystemState) (nonce : Nat) :
      AttestStep scheme st
        { st with signedQuotes := attest scheme st.tee nonce :: st.signedQuotes }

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
    genuine hardware `attest` call on `tee`. -/
def OracleQuotesAuthentic (scheme : AttestScheme) (tee : TeeState)
    (signedQuotes : List AttestQuote) : Prop :=
  ∀ q, q ∈ signedQuotes → q = attest scheme tee q.nonce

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
    | attestCall nonce =>
      have hauthB : OracleQuotesAuthentic scheme a.tee (attest scheme a.tee nonce :: a.signedQuotes) := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hrest
        · rfl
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
  have hqEq : q = attest scheme tee q.nonce := hauth q hmem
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

/-- Honest attestation completeness: a genuine `attest(freshNonce)` quote from
    `tee` passes verification whenever `freshNonce ∉ seenNonces`. -/
theorem attest_honest_succeeds
    (scheme : AttestScheme) (hcorr : scheme.correct) (tee : TeeState)
    (freshNonce : Nat) (seenNonces : List Nat) (hfresh : freshNonce ∉ seenNonces) :
    verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId tee.measuredBinHash freshNonce seenNonces
      (attest scheme tee freshNonce) = true := by
  unfold verifyAttestation attest
  simp [hcorr tee.hwSecretKey tee.measuredKernelId tee.measuredBinHash freshNonce, hfresh]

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

/-! ### Concrete Non-Vacuous Asymmetric Model Witness for Remote Attestation -/

/-- Concrete Schnorr-like discrete-log signature scheme over `Z/29Z` (primitive
    root `g = 2`, group order `28`, `2^28 ≡ 1 (mod 29)`):
    - `keyPub sk = 2^(sk % 28) % 29` (non-injective public key!)
    - `sign sk k b n = (1 + (sk % 28) * h) % 28` (uses secret key `sk` directly!)
    - `verify pk k b n sig`: checks `sig < 28 ∧ 2^sig ≡ 2 * pk^h (mod 29)` using
      ONLY `pk`! -/
def dlogAttestHash (k b n : Nat) : Nat :=
  (k * 13 + b * 7 + n * 5 + 1) % 28

def dlogAttestScheme : AttestScheme where
  keyPub := fun sk => (2 ^ (sk % 28)) % 29
  sign   := fun sk k b n => (1 + (sk % 28) * dlogAttestHash k b n) % 28
  verify := fun pk k b n sig =>
    decide (sig < 28) && ((2 ^ sig) % 29 == (2 * (pk ^ dlogAttestHash k b n)) % 29)

private theorem pow2_mod_29_period (x : Nat) :
    (2 ^ (x % 28)) % 29 = (2 ^ x) % 29 := by
  have hfermat : (2 ^ 28) % 29 = 1 := by decide
  have hpow1 : ∀ q : Nat, ((2 ^ 28) ^ q) % 29 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, hfermat]
  have hdecomp : 2 ^ x = (2 ^ 28) ^ (x / 28) * 2 ^ (x % 28) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [hdecomp, Nat.mul_mod, hpow1 (x / 28), Nat.one_mul, Nat.mod_mod]

theorem dlogAttestScheme_correct : dlogAttestScheme.correct := by
  intro sk k b n
  unfold dlogAttestScheme
  dsimp only
  have hlt : (1 + (sk % 28) * dlogAttestHash k b n) % 28 < 28 := Nat.mod_lt _ (by omega)
  have hpowMod : ∀ (a e : Nat), ((a % 29) ^ e) % 29 = (a ^ e) % 29 := by
    intro a e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]
  have hrhs : (2 * ((2 ^ (sk % 28) % 29) ^ dlogAttestHash k b n)) % 29 =
      (2 ^ (1 + (sk % 28) * dlogAttestHash k b n)) % 29 := by
    rw [Nat.mul_mod, hpowMod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_succ']
    have he : 1 + sk % 28 * dlogAttestHash k b n = sk % 28 * dlogAttestHash k b n + 1 := by omega
    rw [he]
  have hlhs : (2 ^ ((1 + sk % 28 * dlogAttestHash k b n) % 28)) % 29 =
      (2 ^ (1 + sk % 28 * dlogAttestHash k b n)) % 29 :=
    pow2_mod_29_period (1 + sk % 28 * dlogAttestHash k b n)
  simp [hlt, hlhs, hrhs]

/-- **Concrete Non-Vacuous Attestation Model Witness (`attest_model_nonvacuous`)**:
    Explicitly instantiates `dlogAttestScheme`, a concrete `TeeState`, a
    reachable `AttestSystemState` populated ONLY by hardware `attest`, a
    relaying adversary AND a forging/tampering adversary (neither holding
    `hwSecretKey`), proving ALL hypotheses of `attest_binds_kernel_and_binary`
    AND `AttestScheme.correct` hold SIMULTANEOUSLY (making `→ False` impossible!),
    and verifying stateful anti-replay rejection after acceptance! -/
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
  let q0 := attest dlogAttestScheme tee 42
  let s0 := AttestSystemState.init tee
  let s1 : AttestSystemState := { s0 with signedQuotes := [q0] }
  have hstep01 : AttestStep dlogAttestScheme s0 s1 := AttestStep.attestCall s0 42
  have hreach : AttestSteps dlogAttestScheme s0 s1 := .step hstep01 (.refl s1)
  -- Relay adversary outputs the head quote from oracle transcript `signedQuotes`
  let advRelay : AttestAdversary := fun _ qs => qs.headD { kernelId := 0, binHash := 0, nonce := 0, signature := 99 }
  -- Tampering adversary modifies `binHash` from 100 to 101 without knowing `hwSecretKey`
  let advTamper : AttestAdversary := fun _ qs =>
    let q := qs.headD { kernelId := 0, binHash := 0, nonce := 0, signature := 99 }
    { q with binHash := q.binHash + 1 }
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
        (advTamper (dlogAttestScheme.keyPub tee.hwSecretKey) s1.signedQuotes).signature = false := by
    decide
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
    exact attest_honest_succeeds dlogAttestScheme dlogAttestScheme_correct tee 42 [] (by simp)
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

end Wrela.Constitution.SecHw
