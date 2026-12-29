/-
  WrelaIRToRv64: Untrusted Tier 3 compositional proof-producing RV64IM lowering for `WrelaIR`.

  Architecture:
  - Pure Lean compiler `compileIRToRv64 : IRProg → List WrelaCore.Isa.Rv64.InstWord`
    with clean fixed slot-to-register mapping (`0..4 ↦ x5..x9`, `5..14 ↦ x18..x27`, `15 ↦ x15`),
    dedicated system/base registers (`x1 = HALT_ADDR`, `x3 = IN_BASE`, `x4 = OUT_BASE`,
    `x13 = SCRATCH_BASE`, `x16 = EFFECT_BASE`, `x17 = effCount`), and 2 disjoint scratch
    registers (`x28`, `x29`), zero stack spills, branchless 5-instruction `select`, and exact
    PC-relative `BEQ`/`JAL` offsets.
  - Explicit RV64 observation semantics (`Rv64ObsEvent`, `stepRv64Obs`, `stepNRv64Obs`,
    `projectRv64Obs`) with proved erasure to `WrelaCore.Isa.Rv64.stepN`.
  - ONE generic structural lowering simulation theorem `compileStmt_simulates` and
    `compileIRToRv64_simulates` proving, for EVERY well-formed `IRProg` with
    `(compileIRToRv64 prog).length ≤ MAX_CODE_WORDS`:
    1. Clean termination at `HALT_ADDR` under ALL Zkr hardware entropy tapes
       (`entropyTape`, `seedOpstTape`) via direct universal-entropy simulation;
    2. Exact reply (`x10`/`x11`/`x12`), output/state memory (`OUT_BASE`), and emitted effects
       (`EFFECT_BASE`) matching `evalIRProgObs prog` (and `evalIRProg prog`);
    3. Exact IR-level observation preservation (`projectRv64Obs rvObs = irObs.events`);
    4. Certified four-axis RV64IM cost upper bound `s'.cost.le ((irRv64CostBound prog).eval n)`.
  - Instantiates `compileIRToRv64_simulates` + `Refines.trans` with `WrelaIRSpecLib`'s
    target-independent proofs to produce end-to-end RV64IM theorems for ALL FOUR programs:
    1. `rv64_search_argmin_correct`
    2. `rv64_funded_ledger_correct`
    3. `rv64_seats_bitset_correct`
    4. `rv64_seats_sorted_set_correct`
  - Concrete negative checked theorems (`¬ ...`):
    1. `neg_bad_lowering_wrong_branch`: mutating a compiled RV64 branch breaks simulation.
    2. `neg_hidden_observable_change`: replacing branchless `select` with a branching lowering
       preserves functional output yet strictly violates observation preservation.
  - Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide` / `unsafe` /
    `partial` / `implemented_by` / `Float`.
-/
import WrelaCore.Semantics
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Isa.Rv64
import WrelaCore.Constitution.Bridge
import WrelaIR
import WrelaIRSpecLib

set_option genCtorIdx false

namespace WrelaIRToRv64

open WrelaCore.Semantics
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaIR
open WrelaIRSpecLib

/-! ============================================================================
    1. Register Allocation & Disjointness Lemmas
    ============================================================================ -/

/-- Fixed injective slot-to-register mapping for `0 .. 15`. -/
def slotReg : Slot → Reg
  | 0  => .x5  | 1  => .x6  | 2  => .x7  | 3  => .x8  | 4  => .x9
  | 5  => .x18 | 6  => .x19 | 7  => .x20 | 8  => .x21 | 9  => .x22
  | 10 => .x23 | 11 => .x24 | 12 => .x25 | 13 => .x26 | 14 => .x27
  | 15 => .x15 | _  => .x0

/-- Dedicated system registers (never aliased by any `slotReg s`, `s < 16`). -/
def regInBase      : Reg := .x3
def regOutBase     : Reg := .x4
def regScratchBase : Reg := .x13
def regEffectBase  : Reg := .x16
def regEffCount    : Reg := .x17
def regTmp0        : Reg := .x28
def regTmp1        : Reg := .x29

def bufBaseReg : IRMemBuf → Reg
  | .inBuf      => regInBase
  | .outBuf     => regOutBase
  | .scratchBuf => regScratchBase

def writeBufBaseReg : IRWriteBuf → Reg
  | .outBuf     => regOutBase
  | .scratchBuf => regScratchBase

def bufBaseAddr : IRMemBuf → Word
  | .inBuf      => IN_BASE
  | .outBuf     => OUT_BASE
  | .scratchBuf => SCRATCH_BASE

def writeBufBaseAddr : IRWriteBuf → Word
  | .outBuf     => OUT_BASE
  | .scratchBuf => SCRATCH_BASE

private theorem slotReg_cases (s : Slot) (hs : s < MAX_SLOTS) :
    s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨
    s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by
  revert hs; unfold Slot MAX_SLOTS; intro hs; omega

theorem slotReg_ne_x0 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x0 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_x1 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x1 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_x3 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x3 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_x4 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x4 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_x13 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x13 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_x16 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x16 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_x17 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ .x17 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_tmp0 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ regTmp0 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_ne_tmp1 {s : Slot} (hs : s < MAX_SLOTS) : slotReg s ≠ regTmp1 := by
  rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem slotReg_inj {s1 s2 : Slot} (h1 : s1 < MAX_SLOTS) (h2 : s2 < MAX_SLOTS)
    (heq : slotReg s1 = slotReg s2) : s1 = s2 := by
  rcases slotReg_cases s1 h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases slotReg_cases s2 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | cases heq

/-! ============================================================================
    2. RV64IM Compiler (`compileConst`, `compileBinOp`, `compileStmt`, `compileIRToRv64`)
    ============================================================================ -/

/-- Materialize an arbitrary 64-bit constant into `rd`.
    Fast path: 1 instruction (`ADDI rd, x0, imm12`) whenever `val` fits in signed 12-bit.
    General path: 11 instructions (six unsigned 11-bit chunks `< 2048` shifted & ORed). -/
def compileConst (rd : Reg) (val : U64) : List InstWord :=
  let imm12 := val.extractLsb' 0 12
  if BitVec.signExtend 64 imm12 == val then
    [encode (.ADDI rd .x0 imm12)]
  else
    let c5 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 55 9).toNat
    let c4 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 44 11).toNat
    let c3 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 33 11).toNat
    let c2 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 22 11).toNat
    let c1 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 11 11).toNat
    let c0 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 0 11).toNat
    [ encode (.ADDI rd .x0 c5)
    , encode (.SLLI rd rd 11#6), encode (.ORI rd rd c4)
    , encode (.SLLI rd rd 11#6), encode (.ORI rd rd c3)
    , encode (.SLLI rd rd 11#6), encode (.ORI rd rd c2)
    , encode (.SLLI rd rd 11#6), encode (.ORI rd rd c1)
    , encode (.SLLI rd rd 11#6), encode (.ORI rd rd c0) ]

/-- Compile an `IRBinOp` into 1–2 RV64IM instructions (using `regTmp0` when 2 instructions). -/
def compileBinOp (rd rs1 rs2 : Reg) : IRBinOp → List InstWord
  | .add    => [encode (.ADD  rd rs1 rs2)]
  | .sub    => [encode (.SUB  rd rs1 rs2)]
  | .mul    => [encode (.MUL  rd rs1 rs2)]
  | .divu   => [encode (.DIVU rd rs1 rs2)]
  | .remu   => [encode (.REMU rd rs1 rs2)]
  | .bitAnd => [encode (.AND  rd rs1 rs2)]
  | .bitOr  => [encode (.OR   rd rs1 rs2)]
  | .bitXor => [encode (.XOR  rd rs1 rs2)]
  | .shl    => [encode (.SLL  rd rs1 rs2)]
  | .shr    => [encode (.SRL  rd rs1 rs2)]
  | .eq     => [encode (.SUB  regTmp0 rs1 rs2), encode (.SLTIU rd regTmp0 1#12)]
  | .ne     => [encode (.SUB  regTmp0 rs1 rs2), encode (.SLTU  rd .x0 regTmp0)]
  | .ult    => [encode (.SLTU rd rs1 rs2)]
  | .ule    => [encode (.SLTU regTmp0 rs2 rs1), encode (.XORI  rd regTmp0 1#12)]
  | .ugt    => [encode (.SLTU rd rs2 rs1)]
  | .uge    => [encode (.SLTU regTmp0 rs1 rs2), encode (.XORI  rd regTmp0 1#12)]

/-- Compile branchless `select dst cond tSrc fSrc` into 5 RV64IM ALU instructions
    (zero branches, safe under arbitrary slot aliasing). -/
def compileSelect (rd rCond rTrue rFalse : Reg) : List InstWord :=
  [ encode (.SLTU regTmp0 .x0 rCond)
  , encode (.SUB  regTmp0 .x0 regTmp0)
  , encode (.XOR  regTmp1 rTrue rFalse)
  , encode (.AND  regTmp1 regTmp1 regTmp0)
  , encode (.XOR  rd rFalse regTmp1) ]

/-- Compile a structured `IRStmt` into relocatable RV64IM machine words.
    When `canon = false` (default `compileStmt`), emits WrelaIR's internal return ABI
    (`status = 1` ok / `0` reject). When `canon = true` (`compileStmtCanon`), emits the
    exact `WrelaCore.Core.Canonical.TotalCorrectRv64` return ABI (`x11 = 0` ok for pure;
    `x10 = 0` ok / `1` reject for machines). -/
noncomputable def compileStmtAbi (canon : Bool) (mode : IRMode) : IRStmt → List InstWord
  | .nop => []
  | .seq s1 s2 => compileStmtAbi canon mode s1 ++ compileStmtAbi canon mode s2
  | .assignConst dst val => compileConst (slotReg dst) val
  | .assignMov dst src => [encode (.ADDI (slotReg dst) (slotReg src) 0#12)]
  | .assignBinOp dst op lhs rhs => compileBinOp (slotReg dst) (slotReg lhs) (slotReg rhs) op
  | .select dst cond tSrc fSrc =>
      compileSelect (slotReg dst) (slotReg cond) (slotReg tSrc) (slotReg fSrc)
  | .loadWord dst buf idx =>
      [ encode (.SLLI regTmp0 (slotReg idx) 3#6)
      , encode (.ADD  regTmp0 (bufBaseReg buf) regTmp0)
      , encode (.LD   (slotReg dst) regTmp0 0#12) ]
  | .storeWord buf idx val =>
      [ encode (.SLLI regTmp0 (slotReg idx) 3#6)
      , encode (.ADD  regTmp0 (writeBufBaseReg buf) regTmp0)
      , encode (.SD   regTmp0 (slotReg val) 0#12) ]
  | .emitEffect tag a0 a1 a2 =>
      [ encode (.SLLI regTmp0 regEffCount 5#6)
      , encode (.ADD  regTmp0 regEffectBase regTmp0)
      , encode (.SD   regTmp0 (slotReg tag) 0#12)
      , encode (.SD   regTmp0 (slotReg a0)  8#12)
      , encode (.SD   regTmp0 (slotReg a1)  16#12)
      , encode (.SD   regTmp0 (slotReg a2)  24#12)
      , encode (.ADDI regEffCount regEffCount 1#12) ]
  | .ifThenElse cond tBody eBody =>
      let cT := compileStmtAbi canon mode tBody
      let cE := compileStmtAbi canon mode eBody
      let skipT : BitVec 13 := BitVec.ofNat 13 (4 * (cT.length + 2))
      let skipE : BitVec 21 := BitVec.ofNat 21 (4 * (cE.length + 1))
      [encode (.BEQ (slotReg cond) .x0 skipT)] ++ cT ++ [encode (.JAL .x0 skipE)] ++ cE
  | .whileLoop _ cond body =>
      let cB := compileStmtAbi canon mode body
      let exitOff : BitVec 13 := BitVec.ofNat 13 (4 * (cB.length + 2))
      let backOff : BitVec 21 := BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))
      [encode (.BEQ (slotReg cond) .x0 exitOff)] ++ cB ++ [encode (.JAL .x0 backOff)]
  | .returnOk val =>
      match canon, mode with
      | false, .pure =>
          [ encode (.ADDI .x10 (slotReg val) 0#12)
          , encode (.JALR .x0 .x1 0#12) ]
      | true, .pure =>
          [ encode (.ADDI .x10 (slotReg val) 0#12)
          , encode (.ADDI .x11 .x0 0#12)
          , encode (.JALR .x0 .x1 0#12) ]
      | false, .machine =>
          [ encode (.ADDI .x10 .x0 1#12)
          , encode (.ADDI .x11 (slotReg val) 0#12)
          , encode (.ADDI .x12 regEffCount 0#12)
          , encode (.JALR .x0 .x1 0#12) ]
      | true, .machine =>
          [ encode (.ADDI .x10 .x0 0#12)
          , encode (.ADDI .x11 (slotReg val) 0#12)
          , encode (.ADDI .x12 regEffCount 0#12)
          , encode (.JALR .x0 .x1 0#12) ]
  | .returnReject err =>
      match canon, mode with
      | false, .pure =>
          [ encode (.ADDI .x10 .x0 0#12)
          , encode (.JALR .x0 .x1 0#12) ]
      | true, .pure =>
          [ encode (.ADDI .x10 .x0 0#12)
          , encode (.ADDI .x11 .x0 1#12)
          , encode (.JALR .x0 .x1 0#12) ]
      | false, .machine =>
          [ encode (.ADDI .x10 .x0 0#12)
          , encode (.ADDI .x11 (slotReg err) 0#12)
          , encode (.ADDI .x12 regEffCount 0#12)
          , encode (.JALR .x0 .x1 0#12) ]
      | true, .machine =>
          [ encode (.ADDI .x10 .x0 1#12)
          , encode (.ADDI .x11 (slotReg err) 0#12)
          , encode (.ADDI .x12 regEffCount 0#12)
          , encode (.JALR .x0 .x1 0#12) ]

/-- Default internal-ABI statement compiler (`canon = false`). -/
noncomputable abbrev compileStmt (mode : IRMode) : IRStmt → List InstWord :=
  compileStmtAbi false mode

/-- Canonical-ABI statement compiler (`canon = true`, matching `Canonical.TotalCorrectRv64`). -/
noncomputable abbrev compileStmtCanon (mode : IRMode) : IRStmt → List InstWord :=
  compileStmtAbi true mode

/-- Standard ABI prologue (21 instructions):
    saves `IN_BASE`, `OUT_BASE`, `EFFECT_BASE`, initializes `effCount := 0`,
    copies entry args `x11..x15` into slots `0..4`, loads `SCRATCH_BASE` into `x13`,
    and zeroes slots `5..15`. -/
def compilePrologue : List InstWord :=
  [ encode (.ADDI regInBase .x10 0#12)
  , encode (.ADDI regOutBase .x16 0#12)
  , encode (.LUI  regEffectBase 0x40006#20)
  , encode (.ADDI regEffCount .x0 0#12)
  , encode (.ADDI (slotReg 0) .x11 0#12)
  , encode (.ADDI (slotReg 1) .x12 0#12)
  , encode (.ADDI (slotReg 2) .x13 0#12)
  , encode (.ADDI (slotReg 3) .x14 0#12)
  , encode (.ADDI (slotReg 4) .x15 0#12)
  , encode (.LUI  regScratchBase 0x40008#20)
  , encode (.ADDI (slotReg 5)  .x0 0#12)
  , encode (.ADDI (slotReg 6)  .x0 0#12)
  , encode (.ADDI (slotReg 7)  .x0 0#12)
  , encode (.ADDI (slotReg 8)  .x0 0#12)
  , encode (.ADDI (slotReg 9)  .x0 0#12)
  , encode (.ADDI (slotReg 10) .x0 0#12)
  , encode (.ADDI (slotReg 11) .x0 0#12)
  , encode (.ADDI (slotReg 12) .x0 0#12)
  , encode (.ADDI (slotReg 13) .x0 0#12)
  , encode (.ADDI (slotReg 14) .x0 0#12)
  , encode (.ADDI (slotReg 15) .x0 0#12) ]

/-- Standard fallback epilogue (4 instructions) if a program body falls through. -/
def compileEpilogueAbi (canon : Bool) (mode : IRMode) : List InstWord :=
  match canon, mode with
  | false, _ =>
      [ encode (.ADDI .x10 .x0 0#12)
      , encode (.ADDI .x11 .x0 0#12)
      , encode (.ADDI .x12 regEffCount 0#12)
      , encode (.JALR .x0 .x1 0#12) ]
  | true, .pure =>
      [ encode (.ADDI .x10 .x0 0#12)
      , encode (.ADDI .x11 .x0 1#12)
      , encode (.ADDI .x12 regEffCount 0#12)
      , encode (.JALR .x0 .x1 0#12) ]
  | true, .machine =>
      [ encode (.ADDI .x10 .x0 1#12)
      , encode (.ADDI .x11 .x0 0#12)
      , encode (.ADDI .x12 regEffCount 0#12)
      , encode (.JALR .x0 .x1 0#12) ]

def compileEpilogue : List InstWord :=
  [ encode (.ADDI .x10 .x0 0#12)
  , encode (.ADDI .x11 .x0 0#12)
  , encode (.ADDI .x12 regEffCount 0#12)
  , encode (.JALR .x0 .x1 0#12) ]

/-- Top-level pure Lean compiler `IRProg → List InstWord` (internal IR ABI). -/
noncomputable def compileIRToRv64 (prog : IRProg) : List InstWord :=
  compilePrologue ++ compileStmt prog.mode prog.body ++ compileEpilogue

/-- Top-level pure Lean compiler `IRProg → List InstWord` (Canonical RV64 ABI). -/
noncomputable def compileIRToRv64Canon (prog : IRProg) : List InstWord :=
  compilePrologue ++ compileStmtCanon prog.mode prog.body ++ compileEpilogueAbi true prog.mode

/-! ============================================================================
    3. Static Four-Axis RV64IM Cost Bound (`irRv64CostBound`)
    ============================================================================ -/

def costVecMax (a b : CostVec) : CostVec :=
  { alu    := max a.alu b.alu
    mem    := max a.mem b.mem
    branch := max a.branch b.branch
    mulDiv := max a.mulDiv b.mulDiv }

def costVecScale (k : Nat) (c : CostVec) : CostVec :=
  { alu    := k * c.alu
    mem    := k * c.mem
    branch := k * c.branch
    mulDiv := k * c.mulDiv }

theorem costVec_le_max_left (a b : CostVec) : a.le (costVecMax a b) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem costVec_le_max_right (a b : CostVec) : b.le (costVecMax a b) :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩

@[simp] private theorem costVec_add_mk (a1 m1 b1 d1 a2 m2 b2 d2 : Nat) :
    ({ alu := a1, mem := m1, branch := b1, mulDiv := d1 } : CostVec) +
    { alu := a2, mem := m2, branch := b2, mulDiv := d2 } =
    { alu := a1 + a2, mem := m1 + m2, branch := b1 + b2, mulDiv := d1 + d2 } := rfl

theorem costVecScale_succ (k : Nat) (c : CostVec) :
    costVecScale (k + 1) c = c + costVecScale k c := by
  cases c
  simp only [costVecScale, costVec_add_mk, CostVec.mk.injEq]
  exact ⟨by rw [Nat.succ_mul, Nat.add_comm], by rw [Nat.succ_mul, Nat.add_comm],
         by rw [Nat.succ_mul, Nat.add_comm], by rw [Nat.succ_mul, Nat.add_comm]⟩

theorem costVecScale_zero (c : CostVec) : costVecScale 0 c = CostVec.zero := by
  cases c
  simp [costVecScale, CostVec.zero]

def compileBinOpCost : IRBinOp → CostVec
  | .mul | .divu | .remu => { mulDiv := 1 }
  | .eq | .ne | .ule | .uge => { alu := 2 }
  | _ => { alu := 1 }

noncomputable def compileStmtCostBoundAbi (canon : Bool) (mode : IRMode) : IRStmt → CostVec
  | .nop => CostVec.zero
  | .seq s1 s2 => compileStmtCostBoundAbi canon mode s1 + compileStmtCostBoundAbi canon mode s2
  | .assignConst _ val =>
      if BitVec.signExtend 64 (val.extractLsb' 0 12) == val then { alu := 1 } else { alu := 11 }
  | .assignMov _ _ => { alu := 1 }
  | .assignBinOp _ op _ _ => compileBinOpCost op
  | .select _ _ _ _ => { alu := 5 }
  | .loadWord _ _ _ => { alu := 2, mem := 1 }
  | .storeWord _ _ _ => { alu := 2, mem := 1 }
  | .emitEffect _ _ _ _ => { alu := 3, mem := 4 }
  | .ifThenElse _ t e =>
      { branch := 2 } + costVecMax (compileStmtCostBoundAbi canon mode t) (compileStmtCostBoundAbi canon mode e)
  | .whileLoop bound _ body =>
      { branch := 1 } + costVecScale bound ({ branch := 2 } + compileStmtCostBoundAbi canon mode body)
  | .returnOk _ =>
      match canon, mode with
      | false, .pure    => { alu := 1, branch := 1 }
      | true,  .pure    => { alu := 2, branch := 1 }
      | _,     .machine => { alu := 3, branch := 1 }
  | .returnReject _ =>
      match canon, mode with
      | false, .pure    => { alu := 1, branch := 1 }
      | true,  .pure    => { alu := 2, branch := 1 }
      | _,     .machine => { alu := 3, branch := 1 }

noncomputable abbrev compileStmtCostBound (mode : IRMode) : IRStmt → CostVec :=
  compileStmtCostBoundAbi false mode

noncomputable def progRv64CostVec (prog : IRProg) : CostVec :=
  { alu := 21 } + compileStmtCostBound prog.mode prog.body + { alu := 3, branch := 1 }

noncomputable def progRv64CanonCostVec (prog : IRProg) : CostVec :=
  { alu := 21 } + compileStmtCostBoundAbi true prog.mode prog.body + { alu := 3, branch := 1 }

/-- Certified four-axis `CostBound` for any compiled `IRProg` (internal IR ABI). -/
noncomputable def irRv64CostBound (prog : IRProg) : CostBound :=
  let c := progRv64CostVec prog
  { alu    := { constVal := c.alu }
    mem    := { constVal := c.mem }
    branch := { constVal := c.branch }
    mulDiv := { constVal := c.mulDiv } }

/-- Certified four-axis `CostBound` for any compiled `IRProg` (Canonical RV64 ABI). -/
noncomputable def irRv64CanonCostBound (prog : IRProg) : CostBound :=
  let c := progRv64CanonCostVec prog
  { alu    := { constVal := c.alu }
    mem    := { constVal := c.mem }
    branch := { constVal := c.branch }
    mulDiv := { constVal := c.mulDiv } }

theorem irRv64CostBound_valid (prog : IRProg) : (irRv64CostBound prog).valid := by
  simp [irRv64CostBound, CostBound.valid, AxisBound.valid]

theorem irRv64CostBound_eval (prog : IRProg) (n : Nat) :
    (irRv64CostBound prog).eval n = progRv64CostVec prog := by
  simp [irRv64CostBound, CostBound.eval, AxisBound.eval, ceilDiv]

theorem irRv64CanonCostBound_valid (prog : IRProg) : (irRv64CanonCostBound prog).valid := by
  simp [irRv64CanonCostBound, CostBound.valid, AxisBound.valid]

theorem irRv64CanonCostBound_eval (prog : IRProg) (n : Nat) :
    (irRv64CanonCostBound prog).eval n = progRv64CanonCostVec prog := by
  simp [irRv64CanonCostBound, CostBound.eval, AxisBound.eval, ceilDiv]

/-! ============================================================================
    4. RV64 Observation Semantics (`Rv64ObsEvent`, `stepRv64Obs`, `projectRv64Obs`)
    ============================================================================ -/

/-- RV64 execution observation events directly derived from architectural `step`. -/
inductive Rv64ObsEvent where
  | branch     (taken : Bool)
  | memLoad    (buf : IRMemBuf) (wordIdx : Nat)
  | memStore   (buf : IRWriteBuf) (wordIdx : Nat)
  | divRem     (isRem : Bool) (lhs rhs : U64)
  | effectEmit (rec : EffectRecord)

def Rv64ObsEvent.ctorIdx : Rv64ObsEvent → Nat
  | .branch _     => 0
  | .memLoad _ _  => 1
  | .memStore _ _ => 2
  | .divRem _ _ _ => 3
  | .effectEmit _ => 4

deriving instance DecidableEq, BEq, Repr for Rv64ObsEvent

/-- Classify a memory address into a logical buffer and word index (if aligned & in bounds). -/
def classifyReadAddr (addr : Word) : Option (IRMemBuf × Nat) :=
  if IN_BASE.toNat ≤ addr.toNat ∧ addr.toNat < IN_BASE.toNat + 8 * MAX_ARRAY_LEN ∧
      (addr.toNat - IN_BASE.toNat) % 8 = 0 then
    some (.inBuf, (addr.toNat - IN_BASE.toNat) / 8)
  else if OUT_BASE.toNat ≤ addr.toNat ∧ addr.toNat < OUT_BASE.toNat + 8 * MAX_ARRAY_LEN ∧
      (addr.toNat - OUT_BASE.toNat) % 8 = 0 then
    some (.outBuf, (addr.toNat - OUT_BASE.toNat) / 8)
  else if SCRATCH_BASE.toNat ≤ addr.toNat ∧ addr.toNat < SCRATCH_BASE.toNat + 8 * MAX_ARRAY_LEN ∧
      (addr.toNat - SCRATCH_BASE.toNat) % 8 = 0 then
    some (.scratchBuf, (addr.toNat - SCRATCH_BASE.toNat) / 8)
  else
    none

def classifyWriteAddr (addr : Word) : Option (IRWriteBuf × Nat) :=
  if OUT_BASE.toNat ≤ addr.toNat ∧ addr.toNat < OUT_BASE.toNat + 8 * MAX_ARRAY_LEN ∧
      (addr.toNat - OUT_BASE.toNat) % 8 = 0 then
    some (.outBuf, (addr.toNat - OUT_BASE.toNat) / 8)
  else if SCRATCH_BASE.toNat ≤ addr.toNat ∧ addr.toNat < SCRATCH_BASE.toNat + 8 * MAX_ARRAY_LEN ∧
      (addr.toNat - SCRATCH_BASE.toNat) % 8 = 0 then
    some (.scratchBuf, (addr.toNat - SCRATCH_BASE.toNat) / 8)
  else
    none

def classifyEffectCommitAddr (addr : Word) : Option Nat :=
  if EFFECT_BASE.toNat + 24 ≤ addr.toNat ∧
      addr.toNat < EFFECT_BASE.toNat + 32 * MAX_EFFECTS ∧
      (addr.toNat - EFFECT_BASE.toNat) % 32 = 24 then
    some ((addr.toNat - EFFECT_BASE.toNat) / 32)
  else
    none

/-- Single-step RV64 observation event extractor from `(s, s')`. -/
def stepObsEvents (s s' : MachineState) : List Rv64ObsEvent :=
  match s.code s.pc with
  | none => []
  | some w =>
      match decode w with
      | some (.BEQ rs1 rs2 _)  => [.branch (s.getReg rs1 == s.getReg rs2)]
      | some (.BNE rs1 rs2 _)  => [.branch (s.getReg rs1 != s.getReg rs2)]
      | some (.BLT rs1 rs2 _)  => [.branch (BitVec.slt (s.getReg rs1) (s.getReg rs2))]
      | some (.BGE rs1 rs2 _)  => [.branch (!BitVec.slt (s.getReg rs1) (s.getReg rs2))]
      | some (.BLTU rs1 rs2 _) => [.branch (BitVec.ult (s.getReg rs1) (s.getReg rs2))]
      | some (.BGEU rs1 rs2 _) => [.branch (!BitVec.ult (s.getReg rs1) (s.getReg rs2))]
      | some (.LD _ rs1 imm) =>
          let addr := s.getReg rs1 + BitVec.signExtend 64 imm
          match classifyReadAddr addr with
          | some (buf, k) => [.memLoad buf k]
          | none          => []
      | some (.SD rs1 _ imm) =>
          let addr := s.getReg rs1 + BitVec.signExtend 64 imm
          match classifyWriteAddr addr with
          | some (buf, k) => [.memStore buf k]
          | none =>
              match classifyEffectCommitAddr addr with
              | some idx => [.effectEmit (readEffectAt EFFECT_BASE s'.mem idx)]
              | none     => []
      | some (.DIVU _ rs1 rs2) => [.divRem false (s.getReg rs1) (s.getReg rs2)]
      | some (.REMU _ rs1 rs2) => [.divRem true (s.getReg rs1) (s.getReg rs2)]
      | _ => []

/-- Observed single-step RV64 transition. -/
def stepRv64Obs (s : MachineState) : Option (MachineState × List Rv64ObsEvent) :=
  match step s with
  | none    => none
  | some s' => some (s', stepObsEvents s s')

/-- Observed multi-step RV64 transition accumulating `List Rv64ObsEvent`. -/
noncomputable def stepNRv64Obs : Nat → MachineState → Option (MachineState × List Rv64ObsEvent)
  | 0, s => some (s, [])
  | n + 1, s =>
      match stepRv64Obs s with
      | none => none
      | some (s1, e1) =>
          match stepNRv64Obs n s1 with
          | none => none
          | some (s2, e2) => some (s2, e1 ++ e2)

theorem stepRv64Obs_erases_to_step (s : MachineState) :
    (stepRv64Obs s).map Prod.fst = step s := by
  unfold stepRv64Obs; cases step s <;> rfl

theorem stepNRv64Obs_erases_to_stepN :
    ∀ (n : Nat) (s : MachineState), (stepNRv64Obs n s).map Prod.fst = stepN n s
  | 0, _ => rfl
  | n + 1, s => by
      unfold stepNRv64Obs stepN
      unfold stepRv64Obs
      cases hs : step s with
      | none => rfl
      | some s1 =>
          dsimp only
          have ih := stepNRv64Obs_erases_to_stepN n s1
          cases h2 : stepNRv64Obs n s1 with
          | none => rw [h2] at ih; simp at ih; rw [← ih]; rfl
          | some p => rw [h2] at ih; simp at ih; rw [← ih]; rfl

theorem stepNRv64Obs_trans {m n : Nat} {s0 s1 s2 : MachineState} {e1 e2 : List Rv64ObsEvent}
    (h1 : stepNRv64Obs m s0 = some (s1, e1))
    (h2 : stepNRv64Obs n s1 = some (s2, e2)) :
    stepNRv64Obs (m + n) s0 = some (s2, e1 ++ e2) := by
  induction m generalizing s0 e1 with
  | zero =>
      simp only [stepNRv64Obs, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simpa using h2
  | succ m ih =>
      simp only [stepNRv64Obs] at h1
      cases hs : stepRv64Obs s0 with
      | none => simp [hs] at h1
      | some p =>
          obtain ⟨sa, ea⟩ := p
          simp only [hs] at h1
          cases hm : stepNRv64Obs m sa with
          | none => simp [hm] at h1
          | some q =>
              obtain ⟨sb, eb⟩ := q
              simp only [hm, Option.some.injEq, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl⟩ := h1
              rw [Nat.succ_add]
              simp only [stepNRv64Obs, hs, ih hm, List.append_assoc]

theorem stepNRv64Obs_one {s s' : MachineState} {ev : List Rv64ObsEvent}
    (hs : step s = some s') (hev : stepObsEvents s s' = ev) :
    stepNRv64Obs 1 s = some (s', ev) := by
  simp [stepNRv64Obs, stepRv64Obs, hs, hev]

/-- Projection from RV64 observation events to portable IR-level `IRObsEvent`.
    In `compileStmt`, `BEQ rCond, x0, ...` is taken iff `cond == 0` (IR branch = `false`),
    so RV64 branch `taken` projects to IR branch `!taken`. -/
def projectRv64ObsEvent : Rv64ObsEvent → IRObsEvent
  | .branch taken   => .branch (!taken)
  | .memLoad b k    => .memLoad b k
  | .memStore b k   => .memStore b k
  | .divRem r a b   => .divRem r a b
  | .effectEmit rec => .effect rec

def projectRv64Obs (evts : List Rv64ObsEvent) : List IRObsEvent :=
  evts.map projectRv64ObsEvent

@[simp] theorem projectRv64Obs_nil : projectRv64Obs [] = [] := rfl

theorem projectRv64Obs_append (a b : List Rv64ObsEvent) :
    projectRv64Obs (a ++ b) = projectRv64Obs a ++ projectRv64Obs b := by
  simp [projectRv64Obs]

/-! ============================================================================
    5. Code-Slice Containedness, Seed-Freedom, and Memory/BitVec Helpers
    ============================================================================ -/

/-- Relocatable code-slice predicate: `code` contains `words` contiguously starting at `base`. -/
def CodeContains (code : Word → Option InstWord) (base : Word) (words : List InstWord) : Prop :=
  ∀ k, k < words.length → code (base + BitVec.ofNat 64 (4 * k)) = some (words[k]!)

theorem codeContains_loadWords (base : Word) (words : List InstWord)
    (hlen : 4 * words.length < 2 ^ 64) :
    CodeContains (loadWords base words) base words := by
  intro k hk
  rw [loadWords_at base words k (by omega)]
  simp [hk]

theorem codeContains_left {code : Word → Option InstWord} {base : Word} {c1 c2 : List InstWord}
    (h : CodeContains code base (c1 ++ c2)) : CodeContains code base c1 := by
  intro k hk
  have h1 := h k (by simp; omega)
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk] using h1

theorem codeContains_right {code : Word → Option InstWord} {base : Word} {c1 c2 : List InstWord}
    (h : CodeContains code base (c1 ++ c2)) :
    CodeContains code (base + BitVec.ofNat 64 (4 * c1.length)) c2 := by
  intro k hk
  have h1 := h (c1.length + k) (by simp; omega)
  have haddr : base + BitVec.ofNat 64 (4 * c1.length) + BitVec.ofNat 64 (4 * k) =
      base + BitVec.ofNat 64 (4 * (c1.length + k)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [haddr]
  have hget : (c1 ++ c2)[c1.length + k]! = c2[k]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
  rw [← hget]; exact h1

theorem codeContains_head {code : Word → Option InstWord} {base : Word} {w : InstWord}
    {rest : List InstWord} (h : CodeContains code base (w :: rest)) :
    code base = some w := by
  have h0 := h 0 (by simp)
  simpa using h0

theorem codeContains_tail {code : Word → Option InstWord} {base : Word} {w : InstWord}
    {rest : List InstWord} (h : CodeContains code base (w :: rest)) :
    CodeContains code (base + 4#64) rest := by
  have hr := codeContains_right (c1 := [w]) (c2 := rest) h
  simpa using hr

/-- Generic `isSeedWord` freedom for every validly encoded RV64IM instruction. -/
private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

theorem compileConst_noSeed (rd : Reg) (val : U64) :
    ∀ w ∈ compileConst rd val, isSeedWord w = false := by
  unfold compileConst
  dsimp only
  split
  · intro w hw; simp at hw; subst hw; exact isSeedWord_encode _ trivial
  · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isSeedWord_encode _ trivial

theorem compileBinOp_noSeed (rd rs1 rs2 : Reg) (op : IRBinOp) :
    ∀ w ∈ compileBinOp rd rs1 rs2 op, isSeedWord w = false := by
  cases op <;> (
    intro w hw
    simp only [compileBinOp, List.mem_cons, List.not_mem_nil, or_false] at hw
    first
    | (subst hw; exact isSeedWord_encode _ trivial)
    | (rcases hw with rfl | rfl <;> exact isSeedWord_encode _ trivial))

theorem compileSelect_noSeed (rd rc rt rf : Reg) :
    ∀ w ∈ compileSelect rd rc rt rf, isSeedWord w = false := by
  intro w hw; simp only [compileSelect, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial

private theorem bv13_mul4_even (k : Nat) : (BitVec.ofNat 13 (4 * k)).toNat % 2 = 0 := by
  rw [BitVec.toNat_ofNat]
  have hdvd : 2 ∣ 2 ^ 13 := ⟨2 ^ 12, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]; omega

private theorem bv21_mul4_even (k : Nat) : (BitVec.ofNat 21 (4 * k)).toNat % 2 = 0 := by
  rw [BitVec.toNat_ofNat]
  have hdvd : 2 ∣ 2 ^ 21 := ⟨2 ^ 20, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]; omega

private theorem bv21_sub_mul4_even (k : Nat) : (BitVec.ofNat 21 (2 ^ 21 - 4 * k)).toNat % 2 = 0 := by
  rw [BitVec.toNat_ofNat]
  have hdvd : 2 ∣ 2 ^ 21 := ⟨2 ^ 20, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]; omega

theorem compileStmtAbi_noSeed (canon : Bool) (mode : IRMode) :
    ∀ (stmt : IRStmt) (w : InstWord), w ∈ compileStmtAbi canon mode stmt → isSeedWord w = false
  | .nop, _, hw => by cases hw
  | .seq s1 s2, w, hw => by
      simp only [compileStmtAbi, List.mem_append] at hw
      rcases hw with h1 | h2
      · exact compileStmtAbi_noSeed canon mode s1 w h1
      · exact compileStmtAbi_noSeed canon mode s2 w h2
  | .assignConst dst val, w, hw => compileConst_noSeed (slotReg dst) val w hw
  | .assignMov dst src, w, hw => by
      simp only [compileStmtAbi, List.mem_singleton] at hw; subst hw; exact isSeedWord_encode _ trivial
  | .assignBinOp dst op lhs rhs, w, hw => compileBinOp_noSeed _ _ _ op w hw
  | .select dst c t f, w, hw => compileSelect_noSeed _ _ _ _ w hw
  | .loadWord _ _ _, w, hw => by
      simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
  | .storeWord _ _ _, w, hw => by
      simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
  | .emitEffect _ _ _ _, w, hw => by
      simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
  | .ifThenElse _ t e, w, hw => by
      simp only [compileStmtAbi, List.mem_append, List.mem_singleton] at hw
      rcases hw with ((rfl | ht) | rfl) | he
      · exact isSeedWord_encode _ (bv13_mul4_even _)
      · exact compileStmtAbi_noSeed canon mode t w ht
      · exact isSeedWord_encode _ (bv21_mul4_even _)
      · exact compileStmtAbi_noSeed canon mode e w he
  | .whileLoop _ _ b, w, hw => by
      simp only [compileStmtAbi, List.mem_append, List.mem_singleton] at hw
      rcases hw with (rfl | hb) | rfl
      · exact isSeedWord_encode _ (bv13_mul4_even _)
      · exact compileStmtAbi_noSeed canon mode b w hb
      · exact isSeedWord_encode _ (bv21_sub_mul4_even _)
  | .returnOk _, w, hw => by
      cases canon <;> cases mode
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact isSeedWord_encode _ trivial
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
  | .returnReject _, w, hw => by
      cases canon <;> cases mode
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact isSeedWord_encode _ trivial
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial
      · simp only [compileStmtAbi, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial

theorem compileStmt_noSeed (mode : IRMode) (stmt : IRStmt) (w : InstWord)
    (hw : w ∈ compileStmt mode stmt) : isSeedWord w = false :=
  compileStmtAbi_noSeed false mode stmt w hw

theorem compileIRToRv64_noSeed (prog : IRProg) :
    ∀ w ∈ compileIRToRv64 prog, isSeedWord w = false := by
  intro w hw
  simp only [compileIRToRv64, List.mem_append] at hw
  rcases hw with (hp | hb) | he
  · simp only [compilePrologue, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isSeedWord_encode _ trivial
  · exact compileStmt_noSeed prog.mode prog.body w hb
  · simp only [compileEpilogue, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact isSeedWord_encode _ trivial

/-! ============================================================================
    6. Address Arithmetic & Memory Framing Lemmas
    ============================================================================ -/

private theorem bv64_add_assoc_ofNat (base : Word) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem pc_align_add_mul4 (pc : Word) (halign : pc.toNat % 4 = 0) (k : Nat) :
    isAlignedPC (pc + BitVec.ofNat 64 (4 * k)) = true := by
  rw [isAlignedPC_eq_true, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hdvd : 4 ∣ 2 ^ 64 := ⟨2 ^ 62, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

private theorem signExtend_bv13_mul4 (k : Nat) (hk : k ≤ 1020) :
    BitVec.signExtend 64 (BitVec.ofNat 13 (4 * k)) = BitVec.ofNat 64 (4 * k) := by
  have hmsb : (BitVec.ofNat 13 (4 * k)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 13), Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]

private theorem signExtend_bv21_mul4 (k : Nat) (hk : k ≤ 1020) :
    BitVec.signExtend 64 (BitVec.ofNat 21 (4 * k)) = BitVec.ofNat 64 (4 * k) := by
  have hmsb : (BitVec.ofNat 21 (4 * k)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 21), Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]

private theorem add_signExtend_bv21_back (pc : Word) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ 1020) :
    (pc + BitVec.ofNat 64 (4 * k)) + BitVec.signExtend 64 (BitVec.ofNat 21 (2 ^ 21 - 4 * k)) = pc := by
  have hmsb : (BitVec.ofNat 21 (2 ^ 21 - 4 * k)).msb = true := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  have hse : (BitVec.signExtend 64 (BitVec.ofNat 21 (2 ^ 21 - 4 * k))).toNat = 2 ^ 64 - 4 * k := by
    rw [BitVec.toNat_signExtend]
    simp only [hmsb, ↓reduceIte, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ 21 - 4 * k < 2 ^ 21),
      Nat.mod_eq_of_lt (by omega : 2 ^ 21 - 4 * k < 2 ^ 64)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hse, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]
  have hpc := pc.isLt
  have h1 : ((pc.toNat + 4 * k) % 2 ^ 64 + (2 ^ 64 - 4 * k)) % 2 ^ 64 =
      ((pc.toNat + 4 * k) + (2 ^ 64 - 4 * k)) % 2 ^ 64 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : pc.toNat + 4 * k + (2 ^ 64 - 4 * k) = pc.toNat + 2 ^ 64 := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hpc]

private theorem signExtend_bv12_pos (n : Nat) (hn : n < 2048) :
    BitVec.signExtend 64 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  have hmsb : (BitVec.ofNat 12 n).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 12), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem add_zero_imm12 (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0]; simp

private theorem shl3_mul8_word (v : Word) (hv : v.toNat < MAX_ARRAY_LEN) :
    v <<< 3 = BitVec.ofNat 64 (8 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hv
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem shl5_mul32_word (n : Nat) (hn : n < MAX_EFFECTS) :
    BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_EFFECTS at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem scratchBase_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (SCRATCH_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  unfold MAX_ARRAY_LEN at hk
  have hrb : RAM_BASE.toNat = 0x40000000 := rfl
  have hre : RAM_END.toNat = 0x40010000 := rfl
  have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bufBaseAddr_valid (buf : IRMemBuf) (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (bufBaseAddr buf + BitVec.ofNat 64 (8 * k)) 8 = true := by
  cases buf with
  | inBuf      => exact inBase_valid_dword k hk
  | outBuf     => exact outBase_valid_dword k hk
  | scratchBuf => exact scratchBase_valid_dword k hk

private theorem writeBufBaseAddr_valid (buf : IRWriteBuf) (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (writeBufBaseAddr buf + BitVec.ofNat 64 (8 * k)) 8 = true := by
  cases buf with
  | outBuf     => exact outBase_valid_dword k hk
  | scratchBuf => exact scratchBase_valid_dword k hk

private theorem classifyReadAddr_buf (buf : IRMemBuf) (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    classifyReadAddr (bufBaseAddr buf + BitVec.ofNat 64 (8 * k)) = some (buf, k) := by
  unfold MAX_ARRAY_LEN at hk
  have hib : IN_BASE.toNat = 0x40000000 := rfl
  have hob : OUT_BASE.toNat = 0x40004000 := rfl
  have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
  cases buf with
  | inBuf =>
      unfold classifyReadAddr bufBaseAddr
      have haddr : (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40000000 + 8 * k := by
        rw [BitVec.toNat_add, hib, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr]; simp only [hib, hob, hsb, MAX_ARRAY_LEN]
      split
      · congr 2; omega
      · omega
  | outBuf =>
      unfold classifyReadAddr bufBaseAddr
      have haddr : (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40004000 + 8 * k := by
        rw [BitVec.toNat_add, hob, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr]; simp only [hib, hob, hsb, MAX_ARRAY_LEN]
      split
      · omega
      · split
        · congr 2; omega
        · omega
  | scratchBuf =>
      unfold classifyReadAddr bufBaseAddr
      have haddr : (SCRATCH_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40008000 + 8 * k := by
        rw [BitVec.toNat_add, hsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr]; simp only [hib, hob, hsb, MAX_ARRAY_LEN]
      split
      · omega
      · split
        · omega
        · split
          · congr 2; omega
          · omega

private theorem classifyWriteAddr_buf (buf : IRWriteBuf) (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    classifyWriteAddr (writeBufBaseAddr buf + BitVec.ofNat 64 (8 * k)) = some (buf, k) := by
  unfold MAX_ARRAY_LEN at hk
  have hob : OUT_BASE.toNat = 0x40004000 := rfl
  have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
  cases buf with
  | outBuf =>
      unfold classifyWriteAddr writeBufBaseAddr
      have haddr : (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40004000 + 8 * k := by
        rw [BitVec.toNat_add, hob, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr]; simp only [hob, hsb, MAX_ARRAY_LEN]
      split
      · congr 2; omega
      · omega
  | scratchBuf =>
      unfold classifyWriteAddr writeBufBaseAddr
      have haddr : (SCRATCH_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40008000 + 8 * k := by
        rw [BitVec.toNat_add, hsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [haddr]; simp only [hob, hsb, MAX_ARRAY_LEN]
      split
      · omega
      · split
        · congr 2; omega
        · omega

private theorem classifyWriteAddr_effect_none (idx : Nat) (hidx : idx < MAX_EFFECTS)
    (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    classifyWriteAddr (EFFECT_BASE + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off) = none := by
  unfold MAX_EFFECTS at hidx
  have hob : OUT_BASE.toNat = 0x40004000 := rfl
  have heb : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
  rw [bv64_add_assoc_ofNat]
  have haddr : (EFFECT_BASE + BitVec.ofNat 64 (32 * idx + off)).toNat = 0x40006000 + 32 * idx + off := by
    rw [BitVec.toNat_add, heb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold classifyWriteAddr
  rw [haddr]
  simp only [hob, hsb, MAX_ARRAY_LEN]
  split
  · omega
  · split
    · omega
    · rfl

private theorem classifyEffectCommitAddr_off (idx : Nat) (hidx : idx < MAX_EFFECTS)
    (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    classifyEffectCommitAddr (EFFECT_BASE + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off) =
      if off = 24 then some idx else none := by
  unfold MAX_EFFECTS at hidx
  have heb : EFFECT_BASE.toNat = 0x40006000 := rfl
  rw [bv64_add_assoc_ofNat]
  have haddr : (EFFECT_BASE + BitVec.ofNat 64 (32 * idx + off)).toNat = 0x40006000 + 32 * idx + off := by
    rw [BitVec.toNat_add, heb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold classifyEffectCommitAddr
  rw [haddr]
  simp only [heb, MAX_EFFECTS]
  rcases hoff with rfl | rfl | rfl | rfl
  · split
    · omega
    · rfl
  · split
    · omega
    · rfl
  · split
    · omega
    · rfl
  · split
    · congr 1; omega
    · omega

/-- General disjoint-dword read-after-write lemma (`a` and `b` separated by `≥ 8` bytes with no wrap). -/
private theorem readDword_writeDword_disjoint_nat (m : Word → BitVec 8) (a b v : Word)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (hdisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readDword (writeDword m a v) b = readDword m b := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → b + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 i := by
    intro i j hi hj heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  have hbyte : ∀ j : Nat, j < 8 → writeDword m a v (b + BitVec.ofNat 64 j) = m (b + BitVec.ofNat 64 j) := by
    intro j hj
    unfold writeDword
    have h0 : b + BitVec.ofNat 64 j ≠ a := by simpa using hne 0 j (by omega) hj
    rw [writeByte_ne _ _ _ _ (hne 7 j (by omega) hj),
        writeByte_ne _ _ _ _ (hne 6 j (by omega) hj),
        writeByte_ne _ _ _ _ (hne 5 j (by omega) hj),
        writeByte_ne _ _ _ _ (hne 4 j (by omega) hj),
        writeByte_ne _ _ _ _ (hne 3 j (by omega) hj),
        writeByte_ne _ _ _ _ (hne 2 j (by omega) hj),
        writeByte_ne _ _ _ _ (hne 1 j (by omega) hj),
        writeByte_ne _ _ _ _ h0]
  unfold readDword
  have hb0 : writeDword m a v b = m b := by simpa using hbyte 0 (by omega)
  rw [hb0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem readDword_initMemWords_disjoint (base : Word) (ws : List Word) (addr : Word)
    (hbase : base.toNat + 8 * ws.length < 2 ^ 64) (haddr : addr.toNat + 8 < 2 ^ 64)
    (hdisj : base.toNat + 8 * ws.length ≤ addr.toNat ∨ addr.toNat + 8 ≤ base.toNat) :
    readDword (initMemWords base ws) addr = 0#64 := by
  have hbyte : ∀ j : Nat, j < 8 → initMemWords base ws (addr + BitVec.ofNat 64 j) = 0#8 := by
    intro j hj
    unfold initMemWords
    dsimp only
    have hge : ws.length ≤ ((addr + BitVec.ofNat 64 j) - base).toNat / 8 := by
      have ha : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, ha]
      rcases hdisj with h1 | h2
      · have h1' : (2 ^ 64 - base.toNat + (addr.toNat + j)) % 2 ^ 64 = addr.toNat + j - base.toNat := by
          have heq : 2 ^ 64 - base.toNat + (addr.toNat + j) = (addr.toNat + j - base.toNat) + 2 ^ 64 := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1']; omega
      · have h2' : (2 ^ 64 - base.toNat + (addr.toNat + j)) % 2 ^ 64 = 2 ^ 64 - base.toNat + addr.toNat + j := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [h2']; omega
    rw [List.getElem?_eq_none hge]
  unfold readDword
  have hb0 : initMemWords base ws addr = 0#8 := by simpa using hbyte 0 (by omega)
  rw [hb0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
  rfl

/-! ============================================================================
    7. State Relation (`RelState`) and Structural Lowering Simulation (`compileStmt_simulates`)
    ============================================================================ -/

/-- Fast closed-form code-length calculator (avoids reducing `encode` in headroom proofs). -/
def compileConstLen (val : U64) : Nat :=
  if BitVec.signExtend 64 (val.extractLsb' 0 12) == val then 1 else 11

def compileBinOpLen : IRBinOp → Nat
  | .eq | .ne | .ule | .uge => 2
  | _ => 1

noncomputable def compileStmtLenAbi (canon : Bool) (mode : IRMode) : IRStmt → Nat
  | .nop => 0
  | .seq s1 s2 => compileStmtLenAbi canon mode s1 + compileStmtLenAbi canon mode s2
  | .assignConst _ val => compileConstLen val
  | .assignMov _ _ => 1
  | .assignBinOp _ op _ _ => compileBinOpLen op
  | .select _ _ _ _ => 5
  | .loadWord _ _ _ => 3
  | .storeWord _ _ _ => 3
  | .emitEffect _ _ _ _ => 7
  | .ifThenElse _ t e => 2 + compileStmtLenAbi canon mode t + compileStmtLenAbi canon mode e
  | .whileLoop _ _ b => 2 + compileStmtLenAbi canon mode b
  | .returnOk _ => match canon, mode with | false, .pure => 2 | true, .pure => 3 | _, .machine => 4
  | .returnReject _ => match canon, mode with | false, .pure => 2 | true, .pure => 3 | _, .machine => 4

noncomputable abbrev compileStmtLen (mode : IRMode) : IRStmt → Nat :=
  compileStmtLenAbi false mode

theorem compileConst_length (rd : Reg) (val : U64) :
    (compileConst rd val).length = compileConstLen val := by
  unfold compileConst compileConstLen
  dsimp only
  split <;> rfl

theorem compileBinOp_length (rd rs1 rs2 : Reg) (op : IRBinOp) :
    (compileBinOp rd rs1 rs2 op).length = compileBinOpLen op := by
  cases op <;> rfl

theorem compileStmtAbi_length (canon : Bool) (mode : IRMode) :
    ∀ s : IRStmt, (compileStmtAbi canon mode s).length = compileStmtLenAbi canon mode s
  | .nop => rfl
  | .seq s1 s2 => by
      simp [compileStmtAbi, compileStmtLenAbi, compileStmtAbi_length canon mode s1,
            compileStmtAbi_length canon mode s2]
  | .assignConst dst val => compileConst_length (slotReg dst) val
  | .assignMov _ _ => rfl
  | .assignBinOp dst op l r => compileBinOp_length (slotReg dst) (slotReg l) (slotReg r) op
  | .select _ _ _ _ => rfl
  | .loadWord _ _ _ => rfl
  | .storeWord _ _ _ => rfl
  | .emitEffect _ _ _ _ => rfl
  | .ifThenElse _ t e => by
      simp [compileStmtAbi, compileStmtLenAbi, compileStmtAbi_length canon mode t,
            compileStmtAbi_length canon mode e]; omega
  | .whileLoop _ _ b => by
      simp [compileStmtAbi, compileStmtLenAbi, compileStmtAbi_length canon mode b]; omega
  | .returnOk _ => by cases canon <;> cases mode <;> rfl
  | .returnReject _ => by cases canon <;> cases mode <;> rfl

theorem compileStmt_length (mode : IRMode) (s : IRStmt) :
    (compileStmt mode s).length = compileStmtLen mode s :=
  compileStmtAbi_length false mode s

theorem compileIRToRv64_length (prog : IRProg) :
    (compileIRToRv64 prog).length = 21 + compileStmtLen prog.mode prog.body + 4 := by
  simp [compileIRToRv64, compilePrologue, compileEpilogue, compileStmt_length]
  omega

theorem compileIRToRv64Canon_length (prog : IRProg) :
    (compileIRToRv64Canon prog).length = 21 + compileStmtLenAbi true prog.mode prog.body + 4 := by
  have hepi : (compileEpilogueAbi true prog.mode).length = 4 := by cases prog.mode <;> rfl
  simp [compileIRToRv64Canon, compilePrologue, hepi, compileStmtAbi_length]
  omega

/-- Simulation relation linking an `IRState` to an RV64 `MachineState`. -/
private instance : Inhabited EffectRecord :=
  ⟨{ tag := 0#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 }⟩

structure RelState (ir : IRState) (ms : MachineState) : Prop where
  x1_halt     : ms.getReg .x1 = HALT_ADDR
  x3_in       : ms.getReg regInBase = IN_BASE
  x4_out      : ms.getReg regOutBase = OUT_BASE
  x13_scratch : ms.getReg regScratchBase = SCRATCH_BASE
  x16_eff     : ms.getReg regEffectBase = EFFECT_BASE
  x17_effCnt  : ms.getReg regEffCount = BitVec.ofNat 64 ir.effects.length
  eff_bound   : ir.effects.length ≤ MAX_EFFECTS
  slots_eq    : ∀ s, s < MAX_SLOTS → ms.getReg (slotReg s) = ir.slots s
  in_mem_eq   : ∀ k, k < MAX_ARRAY_LEN →
                  readDword ms.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = ir.inMem k
  out_mem_eq  : ∀ k, k < MAX_ARRAY_LEN →
                  readDword ms.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) = ir.outMem k
  scr_mem_eq  : ∀ k, k < MAX_ARRAY_LEN →
                  readDword ms.mem (SCRATCH_BASE + BitVec.ofNat 64 (8 * k)) = ir.scratchMem k
  effects_eq  : ∀ k, k < ir.effects.length →
                  readEffectAt EFFECT_BASE ms.mem k = ir.effects[k]!

/-- Helper: single ALU/register-update step with zero observations. -/
private theorem obs_step_alu {s : MachineState} {rd : Reg} {v : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC (s.pc + 4#64)).addCost c))
    (hev : stepObsEvents s (((s.setReg rd v).setPC (s.pc + 4#64)).addCost c) = []) :
    ∃ s', stepNRv64Obs 1 s = some (s', []) ∧
      s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.cost = s.cost + c ∧
      (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, stepNRv64Obs_one hstep hev, rfl, by simp, by simp, by simp, by simp,
    fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem fetch_eq {s s0 : MachineState} {pc : Word} {w : InstWord}
    (hc : s.code = s0.code) (hp : s.pc = pc) (h : s0.code pc = some w) :
    s.code s.pc = some w := by
  rw [hc, hp]; exact h

/-- Pure helper classifying the observation event(s) of a decoded instruction (independent of `hf`/`hv`
    so Lean reduces `obsEventsOfInstr s s' (.SD ...)` definitionally!). -/
@[simp] private def obsEventsOfInstr (s s' : MachineState) : Instr → List Rv64ObsEvent
  | .BEQ rs1 rs2 _  => [.branch (s.getReg rs1 == s.getReg rs2)]
  | .BNE rs1 rs2 _  => [.branch (s.getReg rs1 != s.getReg rs2)]
  | .BLT rs1 rs2 _  => [.branch (BitVec.slt (s.getReg rs1) (s.getReg rs2))]
  | .BGE rs1 rs2 _  => [.branch (!BitVec.slt (s.getReg rs1) (s.getReg rs2))]
  | .BLTU rs1 rs2 _ => [.branch (BitVec.ult (s.getReg rs1) (s.getReg rs2))]
  | .BGEU rs1 rs2 _ => [.branch (!BitVec.ult (s.getReg rs1) (s.getReg rs2))]
  | .LD _ rs1 imm =>
      match classifyReadAddr (s.getReg rs1 + BitVec.signExtend 64 imm) with
      | some (buf, k) => [.memLoad buf k]
      | none          => []
  | .SD rs1 _ imm =>
      let addr := s.getReg rs1 + BitVec.signExtend 64 imm
      match classifyWriteAddr addr with
      | some (buf, k) => [.memStore buf k]
      | none =>
          match classifyEffectCommitAddr addr with
          | some idx => [.effectEmit (readEffectAt EFFECT_BASE s'.mem idx)]
          | none     => []
  | .DIVU _ rs1 rs2 => [.divRem false (s.getReg rs1) (s.getReg rs2)]
  | .REMU _ rs1 rs2 => [.divRem true (s.getReg rs1) (s.getReg rs2)]
  | _ => []

/-- Helper: `stepObsEvents` agrees with `obsEventsOfInstr` on every validly encoded instruction. -/
private theorem stepObsEvents_of_encode {s s' : MachineState} {i : Instr}
    (hf : s.code s.pc = some (encode i)) (hv : i.validEncoding) :
    stepObsEvents s s' = obsEventsOfInstr s s' i := by
  unfold stepObsEvents obsEventsOfInstr
  simp only [hf, decode_encode i hv]
  cases i <;> rfl

/-- Helper: general 64-bit constant reassembly from 6 unsigned chunks (9 + 5×11 bits). -/
private theorem reassemble_64_chunks (val : U64) :
    let c5 := BitVec.ofNat 64 (val.extractLsb' 55 9).toNat
    let c4 := BitVec.ofNat 64 (val.extractLsb' 44 11).toNat
    let c3 := BitVec.ofNat 64 (val.extractLsb' 33 11).toNat
    let c2 := BitVec.ofNat 64 (val.extractLsb' 22 11).toNat
    let c1 := BitVec.ofNat 64 (val.extractLsb' 11 11).toNat
    let c0 := BitVec.ofNat 64 (val.extractLsb' 0 11).toNat
    ((((((((((c5 <<< 11) ||| c4) <<< 11) ||| c3) <<< 11) ||| c2) <<< 11) ||| c1) <<< 11) ||| c0) = val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
             BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hnat : ∀ (n s m j : Nat), m ≤ 11 → j < 64 →
      Nat.testBit (n / 2 ^ s % 2 ^ m) j = (decide (j < m) && Nat.testBit n (s + j)) := by
    intro n s m j _ _
    by_cases hjm : j < m
    · simp only [hjm, decide_true, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hjm, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
    · simp only [hjm, decide_false, Bool.false_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_false hjm, Bool.false_and]
  have hmod11 : ∀ (n j : Nat), j < 64 →
      Nat.testBit (n % 2048) j = (decide (j < 11) && Nat.testBit n j) := fun n j hj => by
    simpa using hnat n 0 11 j (by decide) hj
  have hdiv11 : ∀ (n d s j : Nat), d = 2 ^ s → j < 64 →
      Nat.testBit (n / d % 2048) j = (decide (j < 11) && Nat.testBit n (s + j)) := fun n d s j hd hj => by
    subst hd; exact hnat n s 11 j (by decide) hj
  have hdiv9 : ∀ (n d s j : Nat), d = 2 ^ s → j < 64 →
      Nat.testBit (n / d % 512) j = (decide (j < 9) && Nat.testBit n (s + j)) := fun n d s j hd hj => by
    subst hd; exact hnat n s 9 j (by decide) hj
  have hval : val.getLsbD i = Nat.testBit val.toNat i := rfl
  rw [hval]
  by_cases h0 : i < 11
  · simp [hi, h0, hmod11 val.toNat i hi]
  · by_cases h1 : i < 22
    · have h1' : i - 11 < 11 := by omega
      simp [hi, show i - 11 < 64 by omega, h0, h1',
            hmod11 val.toNat i hi,
            hdiv11 val.toNat 2048 11 (i - 11) rfl (by omega),
            show 11 + (i - 11) = i by omega]
    · by_cases h2 : i < 33
      · simp [hi, show i - 11 < 64 by omega, show i - 11 - 11 < 64 by omega,
              h0, show ¬ (i - 11 < 11) by omega, show i - 11 - 11 < 11 by omega,
              show 11 ≤ i by omega,
              hmod11 val.toNat i hi,
              hdiv11 val.toNat 2048 11 (i - 11) rfl (by omega),
              hdiv11 val.toNat 4194304 22 (i - 11 - 11) rfl (by omega),
              show 22 + (i - 11 - 11) = i by omega]
      · by_cases h3 : i < 44
        · simp [hi, show i - 11 < 64 by omega, show i - 11 - 11 < 64 by omega,
                show i - 11 - 11 - 11 < 64 by omega,
                h0, show ¬ (i - 11 < 11) by omega, show ¬ (i - 11 - 11 < 11) by omega,
                show i - 11 - 11 - 11 < 11 by omega,
                show 11 ≤ i by omega,
                hmod11 val.toNat i hi,
                hdiv11 val.toNat 2048 11 (i - 11) rfl (by omega),
                hdiv11 val.toNat 4194304 22 (i - 11 - 11) rfl (by omega),
                hdiv11 val.toNat 8589934592 33 (i - 11 - 11 - 11) rfl (by omega),
                show 33 + (i - 11 - 11 - 11) = i by omega]
        · by_cases h4 : i < 55
          · simp [hi, show i - 11 < 64 by omega, show i - 11 - 11 < 64 by omega,
                  show i - 11 - 11 - 11 < 64 by omega, show i - 11 - 11 - 11 - 11 < 64 by omega,
                  h0, show ¬ (i - 11 < 11) by omega, show ¬ (i - 11 - 11 < 11) by omega,
                  show ¬ (i - 11 - 11 - 11 < 11) by omega, show i - 11 - 11 - 11 - 11 < 11 by omega,
                  show 11 ≤ i by omega,
                  hmod11 val.toNat i hi,
                  hdiv11 val.toNat 2048 11 (i - 11) rfl (by omega),
                  hdiv11 val.toNat 4194304 22 (i - 11 - 11) rfl (by omega),
                  hdiv11 val.toNat 8589934592 33 (i - 11 - 11 - 11) rfl (by omega),
                  hdiv11 val.toNat 17592186044416 44 (i - 11 - 11 - 11 - 11) rfl (by omega),
                  show 44 + (i - 11 - 11 - 11 - 11) = i by omega]
          · simp [hi, show i - 11 < 64 by omega, show i - 11 - 11 < 64 by omega,
                  show i - 11 - 11 - 11 < 64 by omega, show i - 11 - 11 - 11 - 11 < 64 by omega,
                  show i - 11 - 11 - 11 - 11 - 11 < 64 by omega,
                  h0, show ¬ (i - 11 < 11) by omega, show ¬ (i - 11 - 11 < 11) by omega,
                  show ¬ (i - 11 - 11 - 11 < 11) by omega, show ¬ (i - 11 - 11 - 11 - 11 < 11) by omega,
                  show 11 ≤ i by omega,
                  hmod11 val.toNat i hi,
                  hdiv11 val.toNat 2048 11 (i - 11) rfl (by omega),
                  hdiv11 val.toNat 4194304 22 (i - 11 - 11) rfl (by omega),
                  hdiv11 val.toNat 8589934592 33 (i - 11 - 11 - 11) rfl (by omega),
                  hdiv11 val.toNat 17592186044416 44 (i - 11 - 11 - 11 - 11) rfl (by omega),
                  hdiv9 val.toNat 36028797018963968 55 (i - 11 - 11 - 11 - 11 - 11) rfl (by omega),
                  show i - 11 - 11 - 11 - 11 - 11 < 9 by omega,
                  show 55 + (i - 11 - 11 - 11 - 11 - 11) = i by omega]

/-- Correctness of `compileConst` (both 1-instruction fast path and 11-instruction general path). -/
private theorem compileConst_simulates (rd : Reg) (hrd : rd ≠ .x0) (val : U64)
    (s : MachineState) (hcode : CodeContains s.code s.pc (compileConst rd val)) :
    ∃ steps s',
      stepNRv64Obs steps s = some (s', []) ∧
      s'.pc = s.pc + BitVec.ofNat 64 (4 * (compileConst rd val).length) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.cost.le (s.cost + if BitVec.signExtend 64 (val.extractLsb' 0 12) == val then { alu := 1 } else { alu := 11 }) ∧
      (∀ r, s'.getReg r = if r = rd then val else s.getReg r) := by
  unfold compileConst at hcode ⊢
  cases hfit : (BitVec.signExtend 64 (val.extractLsb' 0 12) == val) with
  | true =>
      simp only [hfit, ↓reduceIte] at hcode ⊢
      have hval : BitVec.signExtend 64 (val.extractLsb' 0 12) = val := beq_iff_eq.mp hfit
      have hf := codeContains_head hcode
      have hst := step_ADDI s rd .x0 (val.extractLsb' 0 12) hf
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd hst (stepObsEvents_of_encode hf trivial)
      refine ⟨1, s1, hr1, by simpa using hp1, hc1, hm1, hre1,
        by rw [hco1]; exact CostVec.le_refl _, ?_⟩
      intro r; rw [hrg1 r]; simp [hval]
  | false =>
      simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      let c5 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 55 9).toNat
      let c4 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 44 11).toNat
      let c3 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 33 11).toNat
      let c2 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 22 11).toNat
      let c1 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 11 11).toNat
      let c0 : BitVec 12 := BitVec.ofNat 12 (val.extractLsb' 0 11).toNat
      have hf0 := codeContains_head hcode
      have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
      have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
      have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
      have ht4 := codeContains_tail ht3;   have hf4 := codeContains_head ht4
      have ht5 := codeContains_tail ht4;   have hf5 := codeContains_head ht5
      have ht6 := codeContains_tail ht5;   have hf6 := codeContains_head ht6
      have ht7 := codeContains_tail ht6;   have hf7 := codeContains_head ht7
      have ht8 := codeContains_tail ht7;   have hf8 := codeContains_head ht8
      have ht9 := codeContains_tail ht8;   have hf9 := codeContains_head ht9
      have ht10 := codeContains_tail ht9;  have hf10 := codeContains_head ht10
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_ADDI s rd .x0 c5 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu hrd (step_SLLI s1 rd rd 11#6 hf1') (stepObsEvents_of_encode hf1' trivial)
      have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
      obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
        obs_step_alu hrd (step_ORI s2 rd rd c4 hf2') (stepObsEvents_of_encode hf2' trivial)
      have hf3' := fetch_eq (hc3.trans (hc2.trans hc1)) (by rw [hp3, hp2, hp1]) hf3
      obtain ⟨s4, hr4, hp4, hc4, hm4, hre4, hco4, hrg4⟩ :=
        obs_step_alu hrd (step_SLLI s3 rd rd 11#6 hf3') (stepObsEvents_of_encode hf3' trivial)
      have hf4' := fetch_eq (hc4.trans (hc3.trans (hc2.trans hc1))) (by rw [hp4, hp3, hp2, hp1]) hf4
      obtain ⟨s5, hr5, hp5, hc5, hm5, hre5, hco5, hrg5⟩ :=
        obs_step_alu hrd (step_ORI s4 rd rd c3 hf4') (stepObsEvents_of_encode hf4' trivial)
      have hf5' := fetch_eq (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))) (by rw [hp5, hp4, hp3, hp2, hp1]) hf5
      obtain ⟨s6, hr6, hp6, hc6, hm6, hre6, hco6, hrg6⟩ :=
        obs_step_alu hrd (step_SLLI s5 rd rd 11#6 hf5') (stepObsEvents_of_encode hf5' trivial)
      have hf6' := fetch_eq (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))))) (by rw [hp6, hp5, hp4, hp3, hp2, hp1]) hf6
      obtain ⟨s7, hr7, hp7, hc7, hm7, hre7, hco7, hrg7⟩ :=
        obs_step_alu hrd (step_ORI s6 rd rd c2 hf6') (stepObsEvents_of_encode hf6' trivial)
      have hf7' := fetch_eq (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))))) (by rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf7
      obtain ⟨s8, hr8, hp8, hc8, hm8, hre8, hco8, hrg8⟩ :=
        obs_step_alu hrd (step_SLLI s7 rd rd 11#6 hf7') (stepObsEvents_of_encode hf7' trivial)
      have hf8' := fetch_eq (hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))))))) (by rw [hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf8
      obtain ⟨s9, hr9, hp9, hc9, hm9, hre9, hco9, hrg9⟩ :=
        obs_step_alu hrd (step_ORI s8 rd rd c1 hf8') (stepObsEvents_of_encode hf8' trivial)
      have hf9' := fetch_eq (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))))))) (by rw [hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf9
      obtain ⟨s10, hr10, hp10, hc10, hm10, hre10, hco10, hrg10⟩ :=
        obs_step_alu hrd (step_SLLI s9 rd rd 11#6 hf9') (stepObsEvents_of_encode hf9' trivial)
      have hf10' := fetch_eq (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))))))))) (by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf10
      obtain ⟨s11, hr11, hp11, hc11, hm11, hre11, hco11, hrg11⟩ :=
        obs_step_alu hrd (step_ORI s10 rd rd c0 hf10') (stepObsEvents_of_encode hf10' trivial)
      have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
        (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
        (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11
      have hse5 : BitVec.signExtend 64 c5 = BitVec.ofNat 64 (val.extractLsb' 55 9).toNat :=
        signExtend_bv12_pos _ (by have := (val.extractLsb' 55 9).isLt; omega)
      have hse4 : BitVec.signExtend 64 c4 = BitVec.ofNat 64 (val.extractLsb' 44 11).toNat :=
        signExtend_bv12_pos _ (by have := (val.extractLsb' 44 11).isLt; omega)
      have hse3 : BitVec.signExtend 64 c3 = BitVec.ofNat 64 (val.extractLsb' 33 11).toNat :=
        signExtend_bv12_pos _ (by have := (val.extractLsb' 33 11).isLt; omega)
      have hse2 : BitVec.signExtend 64 c2 = BitVec.ofNat 64 (val.extractLsb' 22 11).toNat :=
        signExtend_bv12_pos _ (by have := (val.extractLsb' 22 11).isLt; omega)
      have hse1 : BitVec.signExtend 64 c1 = BitVec.ofNat 64 (val.extractLsb' 11 11).toNat :=
        signExtend_bv12_pos _ (by have := (val.extractLsb' 11 11).isLt; omega)
      have hse0 : BitVec.signExtend 64 c0 = BitVec.ofNat 64 (val.extractLsb' 0 11).toNat :=
        signExtend_bv12_pos _ (by have := (val.extractLsb' 0 11).isLt; omega)
      refine ⟨11, s11, by simpa using hrun, ?_,
        by rw [hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1],
        by rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
        by rw [hre11, hre10, hre9, hre8, hre7, hre6, hre5, hre4, hre3, hre2, hre1], ?_, ?_⟩
      · rw [hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]
        simp only [List.length_cons, List.length_nil]
        repeat rw [bv64_add_assoc_ofNat]
      · rw [hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
        cases s.cost
        simp only [costVec_add_mk, CostVec.le]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · intro r
        by_cases hrr : r = rd
        · subst hrr
          simp only [hrg11, hrg10, hrg9, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1,
                     ↓reduceIte, MachineState.getReg_x0, BitVec.zero_add, hse5, hse4, hse3, hse2, hse1, hse0]
          exact reassemble_64_chunks val
        · simp [hrg11, hrg10, hrg9, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1, hrr]

/-- Helper: branchless 5-instruction `select` algebraic identity. -/
private theorem branchless_select_eq (c t f : U64) :
    f ^^^ ((t ^^^ f) &&& (0#64 - (if BitVec.ult 0#64 c then 1#64 else 0#64))) =
      if c != 0#64 then t else f := by
  by_cases hc : c = 0#64
  · subst hc; simp
  · have hult : BitVec.ult 0#64 c = true := by
      unfold BitVec.ult; have h0 : (0#64 : U64).toNat = 0 := rfl; rw [h0]
      have hpos : 0 < c.toNat := by
        cases h : c.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h) hc
        | succ _ => omega
      exact decide_eq_true hpos
    have hne : (c != 0#64) = true := by simp [bne, beq_false_of_ne hc]
    have hm : (0#64 : U64) - 1#64 = BitVec.allOnes 64 := rfl
    rw [hult, hne, ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h), hm]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true]
    cases f.getLsbD i <;> cases t.getLsbD i <;> rfl

/-- Correctness of `compileSelect` (5 ALU instructions, zero branches, zero observations). -/
private theorem compileSelect_simulates (rd rc rt rf : Reg)
    (hrd : rd ≠ .x0) (_hrc0 : rc ≠ regTmp0) (hrt0 : rt ≠ regTmp0) (hrf0 : rf ≠ regTmp0)
    (_hrc1 : rc ≠ regTmp1) (_hrt1 : rt ≠ regTmp1) (hrf1 : rf ≠ regTmp1)
    (hrd0 : rd ≠ regTmp0) (hrd1 : rd ≠ regTmp1)
    (s : MachineState) (hcode : CodeContains s.code s.pc (compileSelect rd rc rt rf)) :
    ∃ s',
      stepNRv64Obs 5 s = some (s', []) ∧
      s'.pc = s.pc + BitVec.ofNat 64 (4 * (compileSelect rd rc rt rf).length) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.cost = s.cost + { alu := 5 } ∧
      (∀ r, r ≠ regTmp0 → r ≠ regTmp1 →
        s'.getReg r = if r = rd then (if s.getReg rc != 0#64 then s.getReg rt else s.getReg rf) else s.getReg r) := by
  unfold compileSelect at hcode
  have hf0 := codeContains_head hcode
  have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
  have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
  have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
  have ht4 := codeContains_tail ht3;   have hf4 := codeContains_head ht4
  obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
    obs_step_alu (by decide) (step_SLTU s regTmp0 .x0 rc hf0) (stepObsEvents_of_encode hf0 trivial)
  have hf1' := fetch_eq hc1 hp1 hf1
  obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
    obs_step_alu (by decide) (step_SUB s1 regTmp0 .x0 regTmp0 hf1') (stepObsEvents_of_encode hf1' trivial)
  have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
  obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
    obs_step_alu (by decide) (step_XOR s2 regTmp1 rt rf hf2') (stepObsEvents_of_encode hf2' trivial)
  have hf3' := fetch_eq (hc3.trans (hc2.trans hc1)) (by rw [hp3, hp2, hp1]) hf3
  obtain ⟨s4, hr4, hp4, hc4, hm4, hre4, hco4, hrg4⟩ :=
    obs_step_alu (by decide) (step_AND s3 regTmp1 regTmp1 regTmp0 hf3') (stepObsEvents_of_encode hf3' trivial)
  have hf4' := fetch_eq (hc4.trans (hc3.trans (hc2.trans hc1))) (by rw [hp4, hp3, hp2, hp1]) hf4
  obtain ⟨s5, hr5, hp5, hc5, hm5, hre5, hco5, hrg5⟩ :=
    obs_step_alu hrd (step_XOR s4 rd rf regTmp1 hf4') (stepObsEvents_of_encode hf4' trivial)
  have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4) hr5
  refine ⟨s5, by simpa using hrun, ?_,
    by rw [hc5, hc4, hc3, hc2, hc1], by rw [hm5, hm4, hm3, hm2, hm1],
    by rw [hre5, hre4, hre3, hre2, hre1], ?_, ?_⟩
  · rw [hp5, hp4, hp3, hp2, hp1]; unfold compileSelect; simp only [List.length_cons, List.length_nil]
    repeat rw [bv64_add_assoc_ofNat]
  · rw [hco5, hco4, hco3, hco2, hco1]; cases s.cost; simp only [costVec_add_mk]
  · intro r hr0 hr1'
    by_cases hrr : r = rd
    · subst hrr
      have hne01 : regTmp0 ≠ regTmp1 := by decide
      simp only [hrg5, hrg4, hrg3, hrg2, hrg1, ↓reduceIte, hrf1, hrf0, hrt0,
                 hne01, MachineState.getReg_x0]
      exact branchless_select_eq (s.getReg rc) (s.getReg rt) (s.getReg rf)
    · simp [hrg5, hrg4, hrg3, hrg2, hrg1, hrr, hr0, hr1']

/-- Helper: `compileBinOp` correctness (exact value, exact observations, exact cost). -/
private theorem compileBinOp_simulates (rd rs1 rs2 : Reg) (op : IRBinOp)
    (hrd : rd ≠ .x0) (hrd0 : rd ≠ regTmp0) (_hrs10 : rs1 ≠ regTmp0) (_hrs20 : rs2 ≠ regTmp0)
    (s : MachineState) (hcode : CodeContains s.code s.pc (compileBinOp rd rs1 rs2 op))
    {v : U64} (heval : evalIRBinOp op (s.getReg rs1) (s.getReg rs2) = some v) :
    ∃ steps s' rvEvts,
      stepNRv64Obs steps s = some (s', rvEvts) ∧
      projectRv64Obs rvEvts =
        (match op with
         | .divu => [.divRem false (s.getReg rs1) (s.getReg rs2)]
         | .remu => [.divRem true  (s.getReg rs1) (s.getReg rs2)]
         | _     => []) ∧
      s'.pc = s.pc + BitVec.ofNat 64 (4 * (compileBinOp rd rs1 rs2 op).length) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.cost = s.cost + compileBinOpCost op ∧
      (∀ r, r ≠ regTmp0 → s'.getReg r = if r = rd then v else s.getReg r) := by
  cases op with
  | add =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_ADD s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | sub =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_SUB s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | mul =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_MUL s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | bitAnd =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_AND s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | bitOr =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_OR s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | bitXor =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_XOR s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | shl =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_SLL s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | shr =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_SRL s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | ult =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_SLTU s rd rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | ugt =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu hrd (step_SLTU s rd rs2 rs1 hf0) (stepObsEvents_of_encode hf0 trivial)
      exact ⟨1, s1, [], hr1, rfl, by simpa [compileBinOp] using hp1, hc1, hm1, hre1, hco1, fun r _ => hrg1 r⟩
  | divu =>
      simp only [evalIRBinOp] at heval
      cases hb0 : (s.getReg rs2 == 0#64) with
      | true => simp [hb0] at heval
      | false =>
          simp only [hb0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
          subst heval
          have hf0 := codeContains_head hcode
          have hst := step_DIVU s rd rs1 rs2 hf0
          have hev := stepObsEvents_of_encode (s' := (((s.setReg rd (rvDivu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 })) hf0 trivial
          have hdiv : rvDivu64 (s.getReg rs1) (s.getReg rs2) =
              BitVec.ofNat 64 ((s.getReg rs1).toNat / (s.getReg rs2).toNat) := by
            unfold rvDivu64; simp [hb0]
          refine ⟨1, _, [.divRem false (s.getReg rs1) (s.getReg rs2)],
            stepNRv64Obs_one hst hev, rfl, by simp [compileBinOp],
            by simp, by simp, by simp, by simp [compileBinOpCost],
            fun r _ => by by_cases h : r = rd <;> simp [h, hrd, hdiv]⟩
  | remu =>
      simp only [evalIRBinOp] at heval
      cases hb0 : (s.getReg rs2 == 0#64) with
      | true => simp [hb0] at heval
      | false =>
          simp only [hb0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
          subst heval
          have hf0 := codeContains_head hcode
          have hst := step_REMU s rd rs1 rs2 hf0
          have hev := stepObsEvents_of_encode (s' := (((s.setReg rd (rvRemu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 })) hf0 trivial
          have hrem : rvRemu64 (s.getReg rs1) (s.getReg rs2) =
              BitVec.ofNat 64 ((s.getReg rs1).toNat % (s.getReg rs2).toNat) := by
            unfold rvRemu64; simp [hb0]
          refine ⟨1, _, [.divRem true (s.getReg rs1) (s.getReg rs2)],
            stepNRv64Obs_one hst hev, rfl, by simp [compileBinOp],
            by simp, by simp, by simp, by simp [compileBinOpCost],
            fun r _ => by by_cases h : r = rd <;> simp [h, hrd, hrem]⟩
  | eq =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      have hf1 := codeContains_head (codeContains_tail hcode)
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu (by decide) (step_SUB s regTmp0 rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu hrd (step_SLTIU s1 rd regTmp0 1#12 hf1') (stepObsEvents_of_encode hf1' trivial)
      have heqBit : BitVec.ult (s.getReg rs1 - s.getReg rs2) 1#64 = (s.getReg rs1 == s.getReg rs2) := by
        unfold BitVec.ult
        have h1n : (1#64 : U64).toNat = 1 := rfl; rw [h1n]
        by_cases h : s.getReg rs1 = s.getReg rs2
        · rw [h]; simp
        · have hnz : (s.getReg rs1 - s.getReg rs2).toNat ≠ 0 := by
            intro h0; apply h
            have hsub0 : s.getReg rs1 - s.getReg rs2 = 0#64 := BitVec.eq_of_toNat_eq h0
            have hadd := congrArg (· + s.getReg rs2) hsub0
            rw [BitVec.sub_add_cancel, BitVec.zero_add] at hadd; exact hadd
          have hnotlt : ¬ ((s.getReg rs1 - s.getReg rs2).toNat < 1) := by omega
          rw [decide_eq_false hnotlt, beq_eq_false_iff_ne.mpr h]
      refine ⟨2, s2, [], by simpa using stepNRv64Obs_trans hr1 hr2, rfl,
        by rw [hp2, hp1]; unfold compileBinOp; simp [bv64_add_assoc_ofNat],
        by rw [hc2, hc1], by rw [hm2, hm1], by rw [hre2, hre1],
        by rw [hco2, hco1]; cases s.cost; simp only [compileBinOpCost, costVec_add_mk],
        fun r hr0 => by
          by_cases hrr : r = rd
          · subst hrr
            have hse1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
            simp [hrg2, hrg1, hse1, heqBit]
          · simp [hrg2, hrg1, hrr, hr0]⟩
  | ne =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      have hf1 := codeContains_head (codeContains_tail hcode)
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu (by decide) (step_SUB s regTmp0 rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu hrd (step_SLTU s1 rd .x0 regTmp0 hf1') (stepObsEvents_of_encode hf1' trivial)
      have hneBit : BitVec.ult 0#64 (s.getReg rs1 - s.getReg rs2) = (s.getReg rs1 != s.getReg rs2) := by
        unfold BitVec.ult; have h0 : (0#64 : U64).toNat = 0 := rfl; rw [h0]
        by_cases h : s.getReg rs1 = s.getReg rs2
        · rw [h]; simp
        · have hnz : (s.getReg rs1 - s.getReg rs2).toNat ≠ 0 := by
            intro h0; apply h
            have hsub0 : s.getReg rs1 - s.getReg rs2 = 0#64 := BitVec.eq_of_toNat_eq h0
            have hadd := congrArg (· + s.getReg rs2) hsub0
            rw [BitVec.sub_add_cancel, BitVec.zero_add] at hadd; exact hadd
          have hpos : 0 < (s.getReg rs1 - s.getReg rs2).toNat := by omega
          rw [decide_eq_true hpos, bne, beq_eq_false_iff_ne.mpr h]; rfl
      refine ⟨2, s2, [], by simpa using stepNRv64Obs_trans hr1 hr2, rfl,
        by rw [hp2, hp1]; unfold compileBinOp; simp [bv64_add_assoc_ofNat],
        by rw [hc2, hc1], by rw [hm2, hm1], by rw [hre2, hre1],
        by rw [hco2, hco1]; cases s.cost; simp only [compileBinOpCost, costVec_add_mk],
        fun r hr0 => by
          by_cases hrr : r = rd
          · simp only [hrg2, hrg1, hrr, show Reg.x0 ≠ regTmp0 by decide, ↓reduceIte, MachineState.getReg_x0, hneBit]
          · simp [hrg2, hrg1, hrr, hr0]⟩
  | ule =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      have hf1 := codeContains_head (codeContains_tail hcode)
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu (by decide) (step_SLTU s regTmp0 rs2 rs1 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu hrd (step_XORI s1 rd regTmp0 1#12 hf1') (stepObsEvents_of_encode hf1' trivial)
      have hxor : ((if BitVec.ult (s.getReg rs2) (s.getReg rs1) then 1#64 else 0#64) ^^^ 1#64) =
          if (!BitVec.ult (s.getReg rs2) (s.getReg rs1)) = true then 1#64 else 0#64 := by
        cases BitVec.ult (s.getReg rs2) (s.getReg rs1) <;> decide
      refine ⟨2, s2, [], by simpa using stepNRv64Obs_trans hr1 hr2, rfl,
        by rw [hp2, hp1]; unfold compileBinOp; simp [bv64_add_assoc_ofNat],
        by rw [hc2, hc1], by rw [hm2, hm1], by rw [hre2, hre1],
        by rw [hco2, hco1]; cases s.cost; simp only [compileBinOpCost, costVec_add_mk],
        fun r hr0 => by
          by_cases hrr : r = rd
          · subst hrr
            have hse1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
            simp [hrg2, hrg1, hse1, hxor]
          · simp [hrg2, hrg1, hrr, hr0]⟩
  | uge =>
      simp only [evalIRBinOp, Option.some.injEq] at heval; subst heval
      have hf0 := codeContains_head hcode
      have hf1 := codeContains_head (codeContains_tail hcode)
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu (by decide) (step_SLTU s regTmp0 rs1 rs2 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu hrd (step_XORI s1 rd regTmp0 1#12 hf1') (stepObsEvents_of_encode hf1' trivial)
      have hxor : ((if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64) ^^^ 1#64) =
          if (!BitVec.ult (s.getReg rs1) (s.getReg rs2)) = true then 1#64 else 0#64 := by
        cases BitVec.ult (s.getReg rs1) (s.getReg rs2) <;> decide
      refine ⟨2, s2, [], by simpa using stepNRv64Obs_trans hr1 hr2, rfl,
        by rw [hp2, hp1]; unfold compileBinOp; simp [bv64_add_assoc_ofNat],
        by rw [hc2, hc1], by rw [hm2, hm1], by rw [hre2, hre1],
        by rw [hco2, hco1]; cases s.cost; simp only [compileBinOpCost, costVec_add_mk],
        fun r hr0 => by
          by_cases hrr : r = rd
          · subst hrr
            have hse1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
            simp [hrg2, hrg1, hse1, hxor]
          · simp [hrg2, hrg1, hrr, hr0]⟩

/-- Helper: preserving `RelState` when only `slotReg dst` (and optionally scratch regs) changed. -/
private theorem relState_setSlot {ir : IRState} {ms ms' : MachineState} {dst : Slot} {v : U64}
    (hdst : dst < MAX_SLOTS) (hrel : RelState ir ms) (hmem : ms'.mem = ms.mem)
    (hreg : ∀ r, r ≠ regTmp0 → r ≠ regTmp1 →
      ms'.getReg r = if r = slotReg dst then v else ms.getReg r) :
    RelState (ir.setSlot dst v) ms' where
  x1_halt     := by rw [hreg .x1 (by decide) (by decide)]; simp [(slotReg_ne_x1 hdst).symm, hrel.x1_halt]
  x3_in       := by
    have hne : regInBase ≠ slotReg dst := (slotReg_ne_x3 hdst).symm
    rw [hreg regInBase (by decide) (by decide)]; simp [hne, hrel.x3_in]
  x4_out      := by
    have hne : regOutBase ≠ slotReg dst := (slotReg_ne_x4 hdst).symm
    rw [hreg regOutBase (by decide) (by decide)]; simp [hne, hrel.x4_out]
  x13_scratch := by
    have hne : regScratchBase ≠ slotReg dst := (slotReg_ne_x13 hdst).symm
    rw [hreg regScratchBase (by decide) (by decide)]; simp [hne, hrel.x13_scratch]
  x16_eff     := by
    have hne : regEffectBase ≠ slotReg dst := (slotReg_ne_x16 hdst).symm
    rw [hreg regEffectBase (by decide) (by decide)]; simp [hne, hrel.x16_eff]
  x17_effCnt  := by
    have hne : regEffCount ≠ slotReg dst := (slotReg_ne_x17 hdst).symm
    rw [hreg regEffCount (by decide) (by decide)]; simp [hne, hrel.x17_effCnt]
  eff_bound   := hrel.eff_bound
  slots_eq    := fun s hs => by
    rw [hreg (slotReg s) (slotReg_ne_tmp0 hs) (slotReg_ne_tmp1 hs)]
    by_cases hsd : s = dst
    · subst hsd; simp
    · have hne : slotReg s ≠ slotReg dst := fun h => hsd (slotReg_inj hs hdst h)
      simp [hsd, hne, hrel.slots_eq s hs]
  in_mem_eq   := fun k hk => by rw [hmem]; exact hrel.in_mem_eq k hk
  out_mem_eq  := fun k hk => by rw [hmem]; exact hrel.out_mem_eq k hk
  scr_mem_eq  := fun k hk => by rw [hmem]; exact hrel.scr_mem_eq k hk
  effects_eq  := fun k hk => by rw [hmem]; exact hrel.effects_eq k hk

/-- Helper: preserving `RelState` on `storeWord` to `outBuf` or `scratchBuf`. -/
private theorem relState_writeBuf {ir : IRState} {ms ms' : MachineState}
    {buf : IRWriteBuf} {k : Nat} {v : U64}
    (hk : k < MAX_ARRAY_LEN) (hrel : RelState ir ms)
    (hmem : ms'.mem = writeDword ms.mem (writeBufBaseAddr buf + BitVec.ofNat 64 (8 * k)) v)
    (hreg : ∀ r, r ≠ regTmp0 → ms'.getReg r = ms.getReg r) :
    RelState (ir.writeBuf buf k v) ms' := by
  unfold MAX_ARRAY_LEN at hk
  have hib : IN_BASE.toNat = 0x40000000 := rfl
  have hob : OUT_BASE.toNat = 0x40004000 := rfl
  have heb : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
  have haddNat : ∀ (b : Word) (n : Nat), b.toNat + n < 2 ^ 64 →
      (b + BitVec.ofNat 64 n).toNat = b.toNat + n := fun b n hn => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hdisjBase : ∀ (a b : Word), a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      readDword (writeDword ms.mem a v) b = readDword ms.mem b :=
    fun a b ha hb hd => readDword_writeDword_disjoint_nat ms.mem a b v ha hb hd
  refine
    { x1_halt     := by rw [hreg .x1 (by decide)]; exact hrel.x1_halt
      x3_in       := by rw [hreg regInBase (by decide)]; exact hrel.x3_in
      x4_out      := by rw [hreg regOutBase (by decide)]; exact hrel.x4_out
      x13_scratch := by rw [hreg regScratchBase (by decide)]; exact hrel.x13_scratch
      x16_eff     := by rw [hreg regEffectBase (by decide)]; exact hrel.x16_eff
      x17_effCnt  := by cases buf <;> (rw [hreg regEffCount (by decide)]; exact hrel.x17_effCnt)
      eff_bound   := by cases buf <;> exact hrel.eff_bound
      slots_eq    := fun s hs => by cases buf <;> (rw [hreg (slotReg s) (slotReg_ne_tmp0 hs)]; exact hrel.slots_eq s hs)
      in_mem_eq   := fun j hj => by
        unfold MAX_ARRAY_LEN at hj; rw [hmem]
        cases buf with
        | outBuf =>
            simp only [writeBufBaseAddr]
            rw [hdisjBase _ _ (by rw [haddNat OUT_BASE _ (by omega)]; omega)
              (by rw [haddNat IN_BASE _ (by omega)]; omega)
              (by rw [haddNat OUT_BASE _ (by omega), haddNat IN_BASE _ (by omega)]; omega)]
            exact hrel.in_mem_eq j (by unfold MAX_ARRAY_LEN; omega)
        | scratchBuf =>
            simp only [writeBufBaseAddr]
            rw [hdisjBase _ _ (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)
              (by rw [haddNat IN_BASE _ (by omega)]; omega)
              (by rw [haddNat SCRATCH_BASE _ (by omega), haddNat IN_BASE _ (by omega)]; omega)]
            exact hrel.in_mem_eq j (by unfold MAX_ARRAY_LEN; omega)
      out_mem_eq  := fun j hj => by
        unfold MAX_ARRAY_LEN at hj; rw [hmem]
        cases buf with
        | outBuf =>
            simp only [IRState.writeBuf, writeBufBaseAddr]
            by_cases hjk : j = k
            · subst hjk; simp [readDword_writeDword_same]
            · simp only [hjk, ↓reduceIte]
              rw [hdisjBase _ _ (by rw [haddNat OUT_BASE _ (by omega)]; omega)
                (by rw [haddNat OUT_BASE _ (by omega)]; omega)
                (by rw [haddNat OUT_BASE _ (by omega), haddNat OUT_BASE _ (by omega)]; omega)]
              exact hrel.out_mem_eq j (by unfold MAX_ARRAY_LEN; omega)
        | scratchBuf =>
            simp only [IRState.writeBuf, writeBufBaseAddr]
            rw [hdisjBase _ _ (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)
              (by rw [haddNat OUT_BASE _ (by omega)]; omega)
              (by rw [haddNat SCRATCH_BASE _ (by omega), haddNat OUT_BASE _ (by omega)]; omega)]
            exact hrel.out_mem_eq j (by unfold MAX_ARRAY_LEN; omega)
      scr_mem_eq  := fun j hj => by
        unfold MAX_ARRAY_LEN at hj; rw [hmem]
        cases buf with
        | outBuf =>
            simp only [IRState.writeBuf, writeBufBaseAddr]
            rw [hdisjBase _ _ (by rw [haddNat OUT_BASE _ (by omega)]; omega)
              (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)
              (by rw [haddNat OUT_BASE _ (by omega), haddNat SCRATCH_BASE _ (by omega)]; omega)]
            exact hrel.scr_mem_eq j (by unfold MAX_ARRAY_LEN; omega)
        | scratchBuf =>
            simp only [IRState.writeBuf, writeBufBaseAddr]
            by_cases hjk : j = k
            · subst hjk; simp [readDword_writeDword_same]
            · simp only [hjk, ↓reduceIte]
              rw [hdisjBase _ _ (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)
                (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)
                (by rw [haddNat SCRATCH_BASE _ (by omega), haddNat SCRATCH_BASE _ (by omega)]; omega)]
              exact hrel.scr_mem_eq j (by unfold MAX_ARRAY_LEN; omega)
      effects_eq  := fun j hj => by
        have hjlt : j < MAX_EFFECTS := by
          cases buf <;> (simp only [IRState.writeBuf] at hj; have := hrel.eff_bound; omega)
        unfold MAX_EFFECTS at hjlt
        have heff_disj : ∀ (off : Nat), off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 →
            readDword ms'.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 off) =
              readDword ms.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 off) := by
          intro off hoff; rw [hmem, bv64_add_assoc_ofNat]
          cases buf with
          | outBuf =>
              simp only [writeBufBaseAddr]
              exact hdisjBase _ _ (by rw [haddNat OUT_BASE _ (by omega)]; omega)
                (by rw [haddNat EFFECT_BASE _ (by omega)]; omega)
                (by rw [haddNat OUT_BASE _ (by omega), haddNat EFFECT_BASE _ (by omega)]; omega)
          | scratchBuf =>
              simp only [writeBufBaseAddr]
              exact hdisjBase _ _ (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)
                (by rw [haddNat EFFECT_BASE _ (by omega)]; omega)
                (by rw [haddNat SCRATCH_BASE _ (by omega), haddNat EFFECT_BASE _ (by omega)]; omega)
        have h0 := heff_disj 0 (Or.inl rfl); simp only [BitVec.add_zero] at h0
        have h8 := heff_disj 8 (Or.inr (Or.inl rfl))
        have h16 := heff_disj 16 (Or.inr (Or.inr (Or.inl rfl)))
        have h24 := heff_disj 24 (Or.inr (Or.inr (Or.inr rfl)))
        cases buf <;> (
          unfold readEffectAt; dsimp only
          rw [h0, h8, h16, h24]
          exact hrel.effects_eq j hj) }

/-- Helper: effect write address validity inside `[RAM_BASE, RAM_END)`. -/
private theorem effect_field_valid (idx : Nat) (hidx : idx < MAX_EFFECTS)
    (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    isValidAlignedAddr (EFFECT_BASE + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off) 8 = true := by
  rw [isValidAlignedAddr_eq_true, bv64_add_assoc_ofNat]
  unfold MAX_EFFECTS at hidx
  have hrb : RAM_BASE.toNat = 0x40000000 := rfl
  have hre : RAM_END.toNat = 0x40010000 := rfl
  have heb : EFFECT_BASE.toNat = 0x40006000 := rfl
  rw [BitVec.toNat_add, heb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases hoff with rfl | rfl | rfl | rfl <;> omega

/-- Helper: `readEffectAt` right after writing the 4 words of `eff` at `idx`. -/
private theorem readEffectAt_after_4writes (m : Word → BitVec 8) (idx : Nat) (hidx : idx < MAX_EFFECTS)
    (eff : EffectRecord) :
    let base := EFFECT_BASE + BitVec.ofNat 64 (32 * idx)
    let m1 := writeDword m base eff.tag
    let m2 := writeDword m1 (base + 8#64) eff.arg0
    let m3 := writeDword m2 (base + 16#64) eff.arg1
    let m4 := writeDword m3 (base + 24#64) eff.arg2
    readEffectAt EFFECT_BASE m4 idx = eff := by
  unfold MAX_EFFECTS at hidx
  have heb : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hbase : (EFFECT_BASE + BitVec.ofNat 64 (32 * idx)).toNat = 0x40006000 + 32 * idx := by
    rw [BitVec.toNat_add, heb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbo : ∀ off : Nat, off ≤ 24 →
      (EFFECT_BASE + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 off).toNat = 0x40006000 + 32 * idx + off := by
    intro off hoff
    rw [bv64_add_assoc_ofNat, BitVec.toNat_add, heb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  dsimp only
  unfold readEffectAt
  cases eff with
  | mk t a0 a1 a2 =>
      simp only [EffectRecord.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 24 (by omega)]; omega) (by omega) (by rw [hbo 24 (by omega)]; omega),
            readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 16 (by omega)]; omega) (by omega) (by rw [hbo 16 (by omega)]; omega),
            readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 8 (by omega)]; omega) (by omega) (by rw [hbo 8 (by omega)]; omega),
            readDword_writeDword_same]
      · rw [readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 24 (by omega)]; omega) (by rw [hbo 8 (by omega)]; omega) (by rw [hbo 24 (by omega), hbo 8 (by omega)]; omega),
            readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 16 (by omega)]; omega) (by rw [hbo 8 (by omega)]; omega) (by rw [hbo 16 (by omega), hbo 8 (by omega)]; omega),
            readDword_writeDword_same]
      · rw [readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 24 (by omega)]; omega) (by rw [hbo 16 (by omega)]; omega) (by rw [hbo 24 (by omega), hbo 16 (by omega)]; omega),
            readDword_writeDword_same]
      · rw [readDword_writeDword_same]

/-- Helper: preserving `RelState` on `emitEffect`. -/
private theorem relState_pushEffect {ir : IRState} {ms ms' : MachineState} {eff : EffectRecord}
    (hlt : ir.effects.length < MAX_EFFECTS) (hrel : RelState ir ms)
    (hmem : ms'.mem =
      let base := EFFECT_BASE + BitVec.ofNat 64 (32 * ir.effects.length)
      let m1 := writeDword ms.mem base eff.tag
      let m2 := writeDword m1 (base + 8#64) eff.arg0
      let m3 := writeDword m2 (base + 16#64) eff.arg1
      writeDword m3 (base + 24#64) eff.arg2)
    (hreg : ∀ r, r ≠ regTmp0 →
      ms'.getReg r = if r = regEffCount then BitVec.ofNat 64 (ir.effects.length + 1) else ms.getReg r) :
    RelState (ir.pushEffect eff) ms' := by
  have hidx := hlt
  unfold MAX_EFFECTS at hlt
  have hib : IN_BASE.toNat = 0x40000000 := rfl
  have hob : OUT_BASE.toNat = 0x40004000 := rfl
  have heb : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
  have hbo : ∀ off : Nat, off ≤ 24 →
      (EFFECT_BASE + BitVec.ofNat 64 (32 * ir.effects.length) + BitVec.ofNat 64 off).toNat =
        0x40006000 + 32 * ir.effects.length + off := by
    intro off hoff
    rw [bv64_add_assoc_ofNat, BitVec.toNat_add, heb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hbase : (EFFECT_BASE + BitVec.ofNat 64 (32 * ir.effects.length)).toNat =
      0x40006000 + 32 * ir.effects.length := by
    rw [BitVec.toNat_add, heb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h4disj : ∀ (addr : Word), addr.toNat + 8 < 2 ^ 64 →
      (addr.toNat + 8 ≤ 0x40006000 + 32 * ir.effects.length ∨
       0x40006000 + 32 * ir.effects.length + 32 ≤ addr.toNat) →
      readDword ms'.mem addr = readDword ms.mem addr := by
    intro addr ha hd
    rw [hmem]; dsimp only
    rw [readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 24 (by omega)]; omega) ha (by rw [hbo 24 (by omega)]; omega),
        readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 16 (by omega)]; omega) ha (by rw [hbo 16 (by omega)]; omega),
        readDword_writeDword_disjoint_nat _ _ _ _ (by rw [hbo 8 (by omega)]; omega) ha (by rw [hbo 8 (by omega)]; omega),
        readDword_writeDword_disjoint_nat _ _ _ _ (by omega) ha (by omega)]
  have haddNat : ∀ (b : Word) (n : Nat), b.toNat + n < 2 ^ 64 →
      (b + BitVec.ofNat 64 n).toNat = b.toNat + n := fun b n hn => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine
    { x1_halt     := by rw [hreg .x1 (by decide), ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact hrel.x1_halt
      x3_in       := by rw [hreg regInBase (by decide), ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact hrel.x3_in
      x4_out      := by rw [hreg regOutBase (by decide), ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact hrel.x4_out
      x13_scratch := by rw [hreg regScratchBase (by decide), ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact hrel.x13_scratch
      x16_eff     := by rw [hreg regEffectBase (by decide), ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact hrel.x16_eff
      x17_effCnt  := by rw [hreg regEffCount (by decide)]; simp [IRState.pushEffect]
      eff_bound   := by simp [IRState.pushEffect]; unfold MAX_EFFECTS; omega
      slots_eq    := fun s hs => by
        have hne : slotReg s ≠ regEffCount := slotReg_ne_x17 hs
        rw [hreg (slotReg s) (slotReg_ne_tmp0 hs), ite_eq_right_iff.mpr (fun h => absurd h hne)]
        exact hrel.slots_eq s hs
      in_mem_eq   := fun k hk => by
        unfold MAX_ARRAY_LEN at hk
        rw [h4disj _ (by rw [haddNat IN_BASE _ (by omega)]; omega) (by rw [haddNat IN_BASE _ (by omega)]; omega)]
        exact hrel.in_mem_eq k (by unfold MAX_ARRAY_LEN; omega)
      out_mem_eq  := fun k hk => by
        unfold MAX_ARRAY_LEN at hk
        rw [h4disj _ (by rw [haddNat OUT_BASE _ (by omega)]; omega) (by rw [haddNat OUT_BASE _ (by omega)]; omega)]
        exact hrel.out_mem_eq k (by unfold MAX_ARRAY_LEN; omega)
      scr_mem_eq  := fun k hk => by
        unfold MAX_ARRAY_LEN at hk
        rw [h4disj _ (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega) (by rw [haddNat SCRATCH_BASE _ (by omega)]; omega)]
        exact hrel.scr_mem_eq k (by unfold MAX_ARRAY_LEN; omega)
      effects_eq  := fun k hk => by
        simp only [IRState.pushEffect, List.length_append, List.length_singleton] at hk ⊢
        by_cases hkeq : k = ir.effects.length
        · subst hkeq
          rw [hmem]
          have hget : (ir.effects ++ [eff])[ir.effects.length]! = eff := by
            simp
          rw [hget]
          exact readEffectAt_after_4writes ms.mem ir.effects.length hidx eff
        · have hklt : k < ir.effects.length := by omega
          have hget : (ir.effects ++ [eff])[k]! = ir.effects[k]! := by
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hklt]
          rw [hget]
          have hko : ∀ off : Nat, off ≤ 24 →
              readDword ms'.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 off) =
                readDword ms.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 off) := by
            intro off hoff
            have ha : (EFFECT_BASE + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 off).toNat =
                0x40006000 + 32 * k + off := by
              rw [bv64_add_assoc_ofNat, BitVec.toNat_add, heb, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            exact h4disj _ (by rw [ha]; omega) (by rw [ha]; omega)
          have h0 : readDword ms'.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * k)) =
              readDword ms.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * k)) := by
            have := hko 0 (by omega); simpa using this
          unfold readEffectAt; dsimp only
          rw [h0, hko 8 (by omega), hko 16 (by omega), hko 24 (by omega)]
          exact hrel.effects_eq k hklt }

/-- Final halted-state match predicate between `IRHalted` and an RV64 `MachineState` at `HALT_ADDR`. -/
def RelHaltedAbi (canon : Bool) (mode : IRMode) (ret : IRHalted) (ms : MachineState) : Prop :=
  ms.pc = HALT_ADDR ∧
  (match canon with
   | false =>
       match mode with
       | .pure    => ms.getReg .x10 = ret.reply
       | .machine => ms.getReg .x10 = ret.status ∧ ms.getReg .x11 = ret.reply ∧
                     ms.getReg .x12 = BitVec.ofNat 64 ret.state.effects.length
   | true =>
       match mode with
       | .pure    => ms.getReg .x10 = ret.reply ∧
                     ms.getReg .x11 = (if ret.status == 1#64 then 0#64 else 1#64)
       | .machine => ms.getReg .x10 = (if ret.status == 1#64 then 0#64 else 1#64) ∧
                     ms.getReg .x11 = ret.reply ∧
                     ms.getReg .x12 = BitVec.ofNat 64 ret.state.effects.length) ∧
  (∀ k, k < MAX_ARRAY_LEN →
    readDword ms.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) = ret.state.outMem k) ∧
  (∀ k, k < ret.state.effects.length →
    readEffectAt EFFECT_BASE ms.mem k = ret.state.effects[k]!) ∧
  ret.state.effects.length ≤ MAX_EFFECTS

abbrev RelHalted (mode : IRMode) (ret : IRHalted) (ms : MachineState) : Prop :=
  RelHaltedAbi false mode ret ms

/-- Helper: simulation of a compiled bounded `whileLoop` given body simulation `ihBody`. -/
private theorem compileWhile_simulates (canon : Bool) (mode : IRMode) (cond : Slot) (body : IRStmt)
    (hcond : cond < MAX_SLOTS)
    (hlenSum : 1 + (compileStmtAbi canon mode body).length + 1 ≤ MAX_CODE_WORDS)
    (ihBody : ∀ ir ms, ms.pc.toNat % 4 = 0 →
      CodeContains ms.code ms.pc (compileStmtAbi canon mode body) → RelState ir ms →
      (∀ ir' obs, evalIRStmtObs mode body ir = .cont ir' obs →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps ms = some (ms', rvEvts) ∧
          ms'.pc = ms.pc + BitVec.ofNat 64 (4 * (compileStmtAbi canon mode body).length) ∧
          ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
          RelState ir' ms' ∧
          projectRv64Obs rvEvts = obs.events ∧
          ms'.cost.le (ms.cost + compileStmtCostBoundAbi canon mode body)) ∧
      (∀ ret obs, evalIRStmtObs mode body ir = .halted ret obs →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps ms = some (ms', rvEvts) ∧
          ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
          RelHaltedAbi canon mode ret ms' ∧
          projectRv64Obs rvEvts = obs.events ∧
          ms'.cost.le (ms.cost + compileStmtCostBoundAbi canon mode body))) :
    ∀ (fuel : Nat) (ir : IRState) (ms : MachineState),
      ms.pc.toNat % 4 = 0 →
      CodeContains ms.code ms.pc
        ([encode (.BEQ (slotReg cond) .x0 (BitVec.ofNat 13 (4 * ((compileStmtAbi canon mode body).length + 2))))] ++
         compileStmtAbi canon mode body ++
         [encode (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * ((compileStmtAbi canon mode body).length + 1))))]) →
      RelState ir ms →
      (∀ ir' obs, evalIRStmtObs.evalWhileObs mode fuel cond body ir = .cont ir' obs →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps ms = some (ms', rvEvts) ∧
          ms'.pc = ms.pc + BitVec.ofNat 64 (4 * ((compileStmtAbi canon mode body).length + 2)) ∧
          ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
          RelState ir' ms' ∧
          projectRv64Obs rvEvts = obs.events ∧
          ms'.cost.le (ms.cost + ({ branch := 1 } + costVecScale fuel ({ branch := 2 } + compileStmtCostBoundAbi canon mode body)))) ∧
      (∀ ret obs, evalIRStmtObs.evalWhileObs mode fuel cond body ir = .halted ret obs →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps ms = some (ms', rvEvts) ∧
          ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
          RelHaltedAbi canon mode ret ms' ∧
          projectRv64Obs rvEvts = obs.events ∧
          ms'.cost.le (ms.cost + ({ branch := 1 } + costVecScale fuel ({ branch := 2 } + compileStmtCostBoundAbi canon mode body))))
  | fuel, ir, ms, halign, hcode, hrel => by
      let cB := compileStmtAbi canon mode body
      have hexitLt : cB.length + 2 ≤ 1020 := by dsimp only [cB]; unfold MAX_CODE_WORDS at hlenSum; omega
      have hbackLt : cB.length + 1 ≤ 1020 := by dsimp only [cB]; unfold MAX_CODE_WORDS at hlenSum; omega
      have hcode' : CodeContains ms.code ms.pc
          ([encode (.BEQ (slotReg cond) .x0 (BitVec.ofNat 13 (4 * (cB.length + 2))))] ++
           (cB ++ [encode (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))))])) := by
        simpa [List.append_assoc] using hcode
      have hfBeq := codeContains_head hcode'
      have hcodeRest := codeContains_right
        (c1 := [encode (.BEQ (slotReg cond) .x0 (BitVec.ofNat 13 (4 * (cB.length + 2))))]) hcode'
      have hcodeB : CodeContains ms.code (ms.pc + 4#64) cB := by simpa using codeContains_left hcodeRest
      have hfJal : ms.code (ms.pc + BitVec.ofNat 64 (4 * (cB.length + 1))) =
          some (encode (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))))) := by
        have h0 := codeContains_head (codeContains_right hcodeRest)
        have haddr : ms.pc + BitVec.ofNat 64 (4 * 1) + BitVec.ofNat 64 (4 * cB.length) =
            ms.pc + BitVec.ofNat 64 (4 * (cB.length + 1)) := by
          rw [bv64_add_assoc_ofNat]; congr 1; congr 1; omega
        simpa [haddr] using h0
      have hcondReg : ms.getReg (slotReg cond) = ir.slots cond := hrel.slots_eq cond hcond
      have hbeqStep := step_BEQ ms (slotReg cond) .x0 (BitVec.ofNat 13 (4 * (cB.length + 2)))
        hfBeq (bv13_mul4_even _) (fun _ => by
          rw [signExtend_bv13_mul4 _ hexitLt]; exact pc_align_add_mul4 ms.pc halign _)
      let ms1 := (ms.setPC (if ms.getReg (slotReg cond) == ms.getReg .x0
        then ms.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (4 * (cB.length + 2)))
        else ms.pc + 4#64)).addCost { branch := 1 }
      have hbeqObs : stepObsEvents ms ms1 = [.branch (ir.slots cond == 0#64)] := by
        rw [stepObsEvents_of_encode hfBeq (bv13_mul4_even _)]
        simp [obsEventsOfInstr, hcondReg, MachineState.getReg_x0]
      have hrBeq : stepNRv64Obs 1 ms = some (ms1, [.branch (ir.slots cond == 0#64)]) :=
        stepNRv64Obs_one hbeqStep hbeqObs
      have hrel1 : RelState ir ms1 :=
        { x1_halt := hrel.x1_halt, x3_in := hrel.x3_in, x4_out := hrel.x4_out,
          x13_scratch := hrel.x13_scratch, x16_eff := hrel.x16_eff, x17_effCnt := hrel.x17_effCnt,
          eff_bound := hrel.eff_bound, slots_eq := hrel.slots_eq, in_mem_eq := hrel.in_mem_eq,
          out_mem_eq := hrel.out_mem_eq, scr_mem_eq := hrel.scr_mem_eq, effects_eq := hrel.effects_eq }
      cases fuel with
      | zero =>
          constructor
          · intro ir' obs h
            simp only [evalIRStmtObs.evalWhileObs, evalWhileObsFuel] at h
            cases hc : (ir.slots cond != 0#64) with
            | true => simp [hc] at h
            | false =>
                have hbeqTrue : (ir.slots cond == 0#64) = true := by
                  simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
                simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨1, ms1, [.branch true], by simpa [hbeqTrue] using hrBeq,
                  by simp [ms1, cB, hcondReg, hbeqTrue, signExtend_bv13_mul4 _ hexitLt],
                  rfl, rfl, hrel1, rfl, by simp [ms1, costVecScale_zero]; exact CostVec.le_refl _⟩
          · intro ret obs h
            simp only [evalIRStmtObs.evalWhileObs, evalWhileObsFuel] at h
            split at h <;> cases h
      | succ fuel' =>
          constructor
          · intro ir' obs h
            simp only [evalIRStmtObs.evalWhileObs, evalWhileObsFuel] at h
            cases hc : (ir.slots cond != 0#64) with
            | false =>
                have hbeqTrue : (ir.slots cond == 0#64) = true := by
                  simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
                simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨1, ms1, [.branch true], by simpa [hbeqTrue] using hrBeq,
                  by simp [ms1, cB, hcondReg, hbeqTrue, signExtend_bv13_mul4 _ hexitLt],
                  rfl, rfl, hrel1, rfl, ?_⟩
                simp only [ms1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
            | true =>
                have hbeqFalse : (ir.slots cond == 0#64) = false := by
                  simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
                simp only [hc, ↓reduceIte] at h
                cases hb : evalIRStmtObs mode body ir with
                | fault => simp [hb] at h
                | halted r o => simp [hb] at h
                | cont irB oB =>
                    simp only [hb] at h
                    cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel' cond irB with
                    | fault => simp [hw] at h
                    | halted r o => simp [hw] at h
                    | cont irW oW =>
                        simp only [hw, IRStepResultObs.cont.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        have hpc1 : ms1.pc = ms.pc + 4#64 := by simp [ms1, hcondReg, hbeqFalse]
                        have halign1 : ms1.pc.toNat % 4 = 0 := by
                          rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign 1)
                        obtain ⟨stB, msB, evB, hrB, hpcB, hcB, hreB, hrelB, hobsB, hcostB⟩ :=
                          (ihBody ir ms1 halign1 (by rw [hpc1]; exact hcodeB) hrel1).1 irB oB hb
                        have hpcB' : msB.pc = ms.pc + BitVec.ofNat 64 (4 * (cB.length + 1)) := by
                          rw [hpcB, hpc1, bv64_add_assoc_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [cB]; omega
                        have hfJal' : msB.code msB.pc =
                            some (encode (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))))) := by
                          rw [hcB, hpcB']; exact hfJal
                        have hbackPC : msB.pc + BitVec.signExtend 64 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))) = ms.pc := by
                          rw [hpcB']; exact add_signExtend_bv21_back ms.pc (cB.length + 1) (by omega) hbackLt
                        have hjalStep := step_JAL msB .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1)))
                          hfJal' (bv21_sub_mul4_even _) (by rw [hbackPC]; exact (isAlignedPC_eq_true _).mpr halign)
                        let msLoop := ((msB.setReg .x0 (msB.pc + 4#64)).setPC
                          (msB.pc + BitVec.signExtend 64 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))))).addCost { branch := 1 }
                        have hrJal := stepNRv64Obs_one hjalStep
                          (stepObsEvents_of_encode hfJal' (bv21_sub_mul4_even _))
                        have hpcLoop : msLoop.pc = ms.pc := by simp [msLoop, hbackPC]
                        have hcLoop : msLoop.code = ms.code := by simp [msLoop, hcB, ms1]
                        have hrelLoop : RelState irB msLoop :=
                          { x1_halt := hrelB.x1_halt, x3_in := hrelB.x3_in, x4_out := hrelB.x4_out,
                            x13_scratch := hrelB.x13_scratch, x16_eff := hrelB.x16_eff,
                            x17_effCnt := hrelB.x17_effCnt, eff_bound := hrelB.eff_bound,
                            slots_eq := hrelB.slots_eq, in_mem_eq := hrelB.in_mem_eq,
                            out_mem_eq := hrelB.out_mem_eq, scr_mem_eq := hrelB.scr_mem_eq,
                            effects_eq := hrelB.effects_eq }
                        have ihW := compileWhile_simulates canon mode cond body hcond hlenSum ihBody fuel' irB msLoop
                          (by rw [hpcLoop]; exact halign)
                          (by rw [hcLoop, hpcLoop]; exact hcode)
                          hrelLoop
                        obtain ⟨stW, msW, evW, hrW, hpcW, hcW, hreW, hrelW, hobsW, hcostW⟩ := ihW.1 irW oW hw
                        have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hrBeq hrB) hrJal) hrW
                        refine ⟨1 + stB + 1 + stW, msW, [.branch false] ++ evB ++ evW,
                          by simpa [hbeqFalse, List.append_assoc] using hrun,
                          by rw [hpcW, hpcLoop],
                          by rw [hcW]; exact hcB,
                          by rw [hreW]; exact hreB, hrelW, ?_, ?_⟩
                        · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsB, ← hobsW]
                        · rw [costVecScale_succ]
                          obtain ⟨a1, m1, b1, d1⟩ := hcostB
                          obtain ⟨a2, m2, b2, d2⟩ := hcostW
                          refine ⟨?_, ?_, ?_, ?_⟩ <;>
                            simp [msLoop, ms1] at a1 m1 b1 d1 a2 m2 b2 d2 ⊢ <;> omega
          · intro ret obs h
            simp only [evalIRStmtObs.evalWhileObs, evalWhileObsFuel] at h
            cases hc : (ir.slots cond != 0#64) with
            | false => simp [hc] at h
            | true =>
                have hbeqFalse : (ir.slots cond == 0#64) = false := by
                  simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
                simp only [hc, ↓reduceIte] at h
                have hpc1 : ms1.pc = ms.pc + 4#64 := by simp [ms1, hcondReg, hbeqFalse]
                have halign1 : ms1.pc.toNat % 4 = 0 := by
                  rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign 1)
                cases hb : evalIRStmtObs mode body ir with
                | fault => simp [hb] at h
                | halted r oB =>
                    simp only [hb, IRStepResultObs.halted.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    obtain ⟨stB, msB, evB, hrB, hcB, hreB, hrelB, hobsB, hcostB⟩ :=
                      (ihBody ir ms1 halign1 (by rw [hpc1]; exact hcodeB) hrel1).2 r oB hb
                    refine ⟨1 + stB, msB, [.branch false] ++ evB,
                      by simpa [hbeqFalse] using stepNRv64Obs_trans hrBeq hrB,
                      hcB, hreB, hrelB, ?_, ?_⟩
                    · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsB]
                    · rw [costVecScale_succ]
                      obtain ⟨a1, m1, b1, d1⟩ := hcostB
                      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ms1] at a1 m1 b1 d1 ⊢ <;> omega
                | cont irB oB =>
                    simp only [hb] at h
                    cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel' cond irB with
                    | fault => simp [hw] at h
                    | cont irW o => simp [hw] at h
                    | halted r oW =>
                        simp only [hw, IRStepResultObs.halted.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        obtain ⟨stB, msB, evB, hrB, hpcB, hcB, hreB, hrelB, hobsB, hcostB⟩ :=
                          (ihBody ir ms1 halign1 (by rw [hpc1]; exact hcodeB) hrel1).1 irB oB hb
                        have hpcB' : msB.pc = ms.pc + BitVec.ofNat 64 (4 * (cB.length + 1)) := by
                          rw [hpcB, hpc1, bv64_add_assoc_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [cB]; omega
                        have hfJal' : msB.code msB.pc =
                            some (encode (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))))) := by
                          rw [hcB, hpcB']; exact hfJal
                        have hbackPC : msB.pc + BitVec.signExtend 64 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))) = ms.pc := by
                          rw [hpcB']; exact add_signExtend_bv21_back ms.pc (cB.length + 1) (by omega) hbackLt
                        have hjalStep := step_JAL msB .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1)))
                          hfJal' (bv21_sub_mul4_even _) (by rw [hbackPC]; exact (isAlignedPC_eq_true _).mpr halign)
                        let msLoop := ((msB.setReg .x0 (msB.pc + 4#64)).setPC
                          (msB.pc + BitVec.signExtend 64 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cB.length + 1))))).addCost { branch := 1 }
                        have hrJal := stepNRv64Obs_one hjalStep
                          (stepObsEvents_of_encode hfJal' (bv21_sub_mul4_even _))
                        have hpcLoop : msLoop.pc = ms.pc := by simp [msLoop, hbackPC]
                        have hcLoop : msLoop.code = ms.code := by simp [msLoop, hcB, ms1]
                        have hrelLoop : RelState irB msLoop :=
                          { x1_halt := hrelB.x1_halt, x3_in := hrelB.x3_in, x4_out := hrelB.x4_out,
                            x13_scratch := hrelB.x13_scratch, x16_eff := hrelB.x16_eff,
                            x17_effCnt := hrelB.x17_effCnt, eff_bound := hrelB.eff_bound,
                            slots_eq := hrelB.slots_eq, in_mem_eq := hrelB.in_mem_eq,
                            out_mem_eq := hrelB.out_mem_eq, scr_mem_eq := hrelB.scr_mem_eq,
                            effects_eq := hrelB.effects_eq }
                        have ihW := compileWhile_simulates canon mode cond body hcond hlenSum ihBody fuel' irB msLoop
                          (by rw [hpcLoop]; exact halign)
                          (by rw [hcLoop, hpcLoop]; exact hcode)
                          hrelLoop
                        obtain ⟨stW, msW, evW, hrW, hcW, hreW, hrelW, hobsW, hcostW⟩ := ihW.2 r oW hw
                        have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hrBeq hrB) hrJal) hrW
                        refine ⟨1 + stB + 1 + stW, msW, [.branch false] ++ evB ++ evW,
                          by simpa [hbeqFalse, List.append_assoc] using hrun,
                          by rw [hcW]; exact hcB,
                          by rw [hreW]; exact hreB, hrelW, ?_, ?_⟩
                        · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsB, ← hobsW]
                        · rw [costVecScale_succ]
                          obtain ⟨a1, m1, b1, d1⟩ := hcostB
                          obtain ⟨a2, m2, b2, d2⟩ := hcostW
                          refine ⟨?_, ?_, ?_, ?_⟩ <;>
                            simp [msLoop, ms1] at a1 m1 b1 d1 a2 m2 b2 d2 ⊢ <;> omega

/-- **FLAGSHIP GENERIC COMPOSITIONAL LOWERING THEOREM (`compileStmt_simulates`)**:
    For EVERY well-formed `IRStmt` within `MAX_CODE_WORDS`, executing its compiled RV64IM
    code slice reproduces the exact big-step semantics `evalIRStmtObs` — matching next PC
    (or `HALT_ADDR`), all registers, all memory buffers, all emitted effects, exact
    projected observations `projectRv64Obs rvEvts = irObs.events`, and certified four-axis
    RV64 cost bound `compileStmtCostBound`! -/
theorem compileStmtAbi_simulates (canon : Bool) (mode : IRMode) :
    ∀ (stmt : IRStmt), stmt.wfSlots →
      (compileStmtAbi canon mode stmt).length ≤ MAX_CODE_WORDS →
      ∀ (ir : IRState) (ms : MachineState),
      ms.pc.toNat % 4 = 0 →
      CodeContains ms.code ms.pc (compileStmtAbi canon mode stmt) →
      RelState ir ms →
      (∀ ir' obs, evalIRStmtObs mode stmt ir = .cont ir' obs →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps ms = some (ms', rvEvts) ∧
          ms'.pc = ms.pc + BitVec.ofNat 64 (4 * (compileStmtAbi canon mode stmt).length) ∧
          ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
          RelState ir' ms' ∧
          projectRv64Obs rvEvts = obs.events ∧
          ms'.cost.le (ms.cost + compileStmtCostBoundAbi canon mode stmt)) ∧
      (∀ ret obs, evalIRStmtObs mode stmt ir = .halted ret obs →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps ms = some (ms', rvEvts) ∧
          ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
          RelHaltedAbi canon mode ret ms' ∧
          projectRv64Obs rvEvts = obs.events ∧
          ms'.cost.le (ms.cost + compileStmtCostBoundAbi canon mode stmt))
  | .nop, _, _, ir, ms, _, _, hrel => by
      constructor
      · intro ir' obs h; unfold evalIRStmtObs at h; cases h
        exact ⟨0, ms, [], rfl, by simp [compileStmtAbi], rfl, rfl, hrel, rfl, CostVec.le_refl _⟩
      · intro ret obs h; unfold evalIRStmtObs at h; cases h
  | .seq s1 s2, ⟨hwf1, hwf2⟩, hlen, ir, ms, halign, hcode, hrel => by
      have hlenApp : (compileStmtAbi canon mode s1).length + (compileStmtAbi canon mode s2).length ≤ MAX_CODE_WORDS := by
        simpa [compileStmtAbi] using hlen
      have hcode1 := codeContains_left hcode
      have hcode2 := codeContains_right hcode
      have ih1 := compileStmtAbi_simulates canon mode s1 hwf1 (by omega) ir ms halign hcode1 hrel
      constructor
      · intro ir' obs h
        unfold evalIRStmtObs at h
        cases h1 : evalIRStmtObs mode s1 ir with
        | fault => simp [h1] at h
        | halted r o1 => simp [h1] at h
        | cont ir1 o1 =>
            simp only [h1] at h
            cases h2 : evalIRStmtObs mode s2 ir1 with
            | fault => simp [h2] at h
            | halted r o2 => simp [h2] at h
            | cont ir2 o2 =>
                simp only [h2, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨st1, ms1, ev1, hr1, hpc1, hc1, hre1, hrel1, hobs1, hcost1⟩ := ih1.1 ir1 o1 h1
                have halign1 : ms1.pc.toNat % 4 = 0 := by
                  rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign _)
                have ih2 := compileStmtAbi_simulates canon mode s2 hwf2 (by omega) ir1 ms1 halign1
                  (by rw [hc1, hpc1]; exact hcode2) hrel1
                obtain ⟨st2, ms2, ev2, hr2, hpc2, hc2, hre2, hrel2, hobs2, hcost2⟩ := ih2.1 ir2 o2 h2
                refine ⟨st1 + st2, ms2, ev1 ++ ev2, stepNRv64Obs_trans hr1 hr2, ?_,
                  hc2.trans hc1, hre2.trans hre1, hrel2, ?_, ?_⟩
                · rw [hpc2, hpc1, bv64_add_assoc_ofNat]; simp [compileStmtAbi, Nat.mul_add]
                · rw [projectRv64Obs_append, hobs1, hobs2]; rfl
                · have hc := CostVec.le_trans hcost2 (CostVec.add_le_add hcost1 (CostVec.le_refl _))
                  simpa [compileStmtCostBoundAbi, CostVec.add_assoc] using hc
      · intro ret obs h
        unfold evalIRStmtObs at h
        cases h1 : evalIRStmtObs mode s1 ir with
        | fault => simp [h1] at h
        | halted r o1 =>
            simp only [h1, IRStepResultObs.halted.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨st1, ms1, ev1, hr1, hc1, hre1, hrel1, hobs1, hcost1⟩ := ih1.2 r o1 h1
            refine ⟨st1, ms1, ev1, hr1, hc1, hre1, hrel1, hobs1, ?_⟩
            have hmono := CostVec.le_add_right (ms.cost + compileStmtCostBoundAbi canon mode s1) (compileStmtCostBoundAbi canon mode s2)
            rw [CostVec.add_assoc] at hmono
            exact CostVec.le_trans hcost1 hmono
        | cont ir1 o1 =>
            simp only [h1] at h
            cases h2 : evalIRStmtObs mode s2 ir1 with
            | fault => simp [h2] at h
            | cont ir2 o2 => simp [h2] at h
            | halted r o2 =>
                simp only [h2, IRStepResultObs.halted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨st1, ms1, ev1, hr1, hpc1, hc1, hre1, hrel1, hobs1, hcost1⟩ := ih1.1 ir1 o1 h1
                have halign1 : ms1.pc.toNat % 4 = 0 := by
                  rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign _)
                have ih2 := compileStmtAbi_simulates canon mode s2 hwf2 (by omega) ir1 ms1 halign1
                  (by rw [hc1, hpc1]; exact hcode2) hrel1
                obtain ⟨st2, ms2, ev2, hr2, hc2, hre2, hrel2, hobs2, hcost2⟩ := ih2.2 r o2 h2
                refine ⟨st1 + st2, ms2, ev1 ++ ev2, stepNRv64Obs_trans hr1 hr2,
                  hc2.trans hc1, hre2.trans hre1, hrel2, ?_, ?_⟩
                · rw [projectRv64Obs_append, hobs1, hobs2]; rfl
                · have hc := CostVec.le_trans hcost2 (CostVec.add_le_add hcost1 (CostVec.le_refl _))
                  simpa [compileStmtCostBoundAbi, CostVec.add_assoc] using hc
  | .assignConst dst val, hwf, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h; unfold evalIRStmtObs at h; cases h
        obtain ⟨steps, ms1, hr1, hpc1, hc1, hm1, hre1, hcost1, hreg1⟩ :=
          compileConst_simulates (slotReg dst) (slotReg_ne_x0 hwf) val ms hcode
        exact ⟨steps, ms1, [], hr1, hpc1, hc1, hre1,
          relState_setSlot hwf hrel hm1 (fun r _ _ => hreg1 r), rfl, hcost1⟩
      · intro ret obs h; unfold evalIRStmtObs at h; cases h
  | .assignMov dst src, ⟨hdst, hsrc⟩, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h; unfold evalIRStmtObs at h; cases h
        have hf0 := codeContains_head hcode
        obtain ⟨ms1, hr1, hpc1, hc1, hm1, hre1, hcost1, hreg1⟩ :=
          obs_step_alu (slotReg_ne_x0 hdst) (step_ADDI ms (slotReg dst) (slotReg src) 0#12 hf0)
            (stepObsEvents_of_encode hf0 trivial)
        refine ⟨1, ms1, [], hr1, by simpa [compileStmtAbi] using hpc1, hc1, hre1, ?_, rfl,
          by rw [hcost1]; exact CostVec.le_refl _⟩
        apply relState_setSlot hdst hrel hm1
        intro r _ _; rw [hreg1 r, add_zero_imm12, hrel.slots_eq src hsrc]
      · intro ret obs h; unfold evalIRStmtObs at h; cases h
  | .assignBinOp dst op lhs rhs, ⟨hdst, hlhs, hrhs⟩, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hv : evalIRBinOp op (ir.slots lhs) (ir.slots rhs) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResultObs.cont.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hvReg : evalIRBinOp op (ms.getReg (slotReg lhs)) (ms.getReg (slotReg rhs)) = some v := by
              rw [hrel.slots_eq lhs hlhs, hrel.slots_eq rhs hrhs]; exact hv
            obtain ⟨steps, ms1, rvEvts, hr1, hobs1, hpc1, hc1, hm1, hre1, hcost1, hreg1⟩ :=
              compileBinOp_simulates (slotReg dst) (slotReg lhs) (slotReg rhs) op
                (slotReg_ne_x0 hdst) (slotReg_ne_tmp0 hdst) (slotReg_ne_tmp0 hlhs) (slotReg_ne_tmp0 hrhs)
                ms hcode hvReg
            refine ⟨steps, ms1, rvEvts, hr1, hpc1, hc1, hre1,
              relState_setSlot hdst hrel hm1 (fun r hr0 _ => hreg1 r hr0), ?_,
              by rw [hcost1]; exact CostVec.le_refl _⟩
            cases op <;> simp [hobs1, hrel.slots_eq lhs hlhs, hrel.slots_eq rhs hrhs]
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hv : evalIRBinOp op (ir.slots lhs) (ir.slots rhs) <;> simp [hv] at h
  | .select dst cond tSrc fSrc, ⟨hdst, hcond, htSrc, hfSrc⟩, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h; unfold evalIRStmtObs at h; dsimp only at h; cases h
        obtain ⟨ms1, hr1, hpc1, hc1, hm1, hre1, hcost1, hreg1⟩ :=
          compileSelect_simulates (slotReg dst) (slotReg cond) (slotReg tSrc) (slotReg fSrc)
            (slotReg_ne_x0 hdst) (slotReg_ne_tmp0 hcond) (slotReg_ne_tmp0 htSrc) (slotReg_ne_tmp0 hfSrc)
            (slotReg_ne_tmp1 hcond) (slotReg_ne_tmp1 htSrc) (slotReg_ne_tmp1 hfSrc)
            (slotReg_ne_tmp0 hdst) (slotReg_ne_tmp1 hdst) ms hcode
        refine ⟨5, ms1, [], hr1, hpc1, hc1, hre1, ?_, rfl,
          by rw [hcost1]; exact CostVec.le_refl _⟩
        apply relState_setSlot hdst hrel hm1
        intro r hr0 hr1'
        rw [hreg1 r hr0 hr1', hrel.slots_eq cond hcond, hrel.slots_eq tSrc htSrc, hrel.slots_eq fSrc hfSrc]
      · intro ret obs h; unfold evalIRStmtObs at h; dsimp only at h; cases h
  | .loadWord dst buf idx, ⟨hdst, hidx⟩, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        by_cases hk : (ir.slots idx).toNat < MAX_ARRAY_LEN
        · simp only [hk, ↓reduceIte, IRStepResultObs.cont.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hf0 := codeContains_head hcode
          have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
          have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
          obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
            obs_step_alu (by decide) (step_SLLI ms regTmp0 (slotReg idx) 3#6 hf0)
              (stepObsEvents_of_encode hf0 trivial)
          have hf1' := fetch_eq hc1 hp1 hf1
          obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
            obs_step_alu (by decide) (step_ADD s1 regTmp0 (bufBaseReg buf) regTmp0 hf1')
              (stepObsEvents_of_encode hf1' trivial)
          have hbaseEq : ms.getReg (bufBaseReg buf) = bufBaseAddr buf := by
            cases buf
            · exact hrel.x3_in
            · exact hrel.x4_out
            · exact hrel.x13_scratch
          have hbaseNe0 : bufBaseReg buf ≠ regTmp0 := by cases buf <;> decide
          have haddr : s2.getReg regTmp0 = bufBaseAddr buf + BitVec.ofNat 64 (8 * (ir.slots idx).toNat) := by
            simp only [hrg2, hrg1, hbaseNe0, ↓reduceIte, hbaseEq, hrel.slots_eq idx hidx]
            exact congrArg (bufBaseAddr buf + ·) (shl3_mul8_word (ir.slots idx) hk)
          have hvalRead : readDword s2.mem (s2.getReg regTmp0 + BitVec.signExtend 64 0#12) =
              ir.readBuf buf (ir.slots idx).toNat := by
            rw [hm2, hm1, add_zero_imm12, haddr]
            cases buf
            · exact hrel.in_mem_eq _ hk
            · exact hrel.out_mem_eq _ hk
            · exact hrel.scr_mem_eq _ hk
          have hf2' : s2.code s2.pc = some (encode (.LD (slotReg dst) regTmp0 0#12)) := by
            rw [hc2, hc1, hp2, hp1]; exact hf2
          have hldValid : isValidAlignedAddr (s2.getReg regTmp0 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [add_zero_imm12, haddr]; exact bufBaseAddr_valid buf _ hk
          have hst3 := step_LD s2 (slotReg dst) regTmp0 0#12 hf2' hldValid
          let s3 := ((s2.setReg (slotReg dst) (readDword s2.mem (s2.getReg regTmp0 + BitVec.signExtend 64 0#12))).setPC (s2.pc + 4#64)).addCost { mem := 1 }
          have hev3 : stepObsEvents s2 s3 = [.memLoad buf (ir.slots idx).toNat] := by
            rw [stepObsEvents_of_encode hf2' trivial]
            simp only [obsEventsOfInstr, add_zero_imm12, haddr, classifyReadAddr_buf buf _ hk]
          have hr3 := stepNRv64Obs_one hst3 hev3
          have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3
          refine ⟨3, _, [.memLoad buf (ir.slots idx).toNat], by simpa using hrun,
            by simp [hp2, hp1, compileStmtAbi, bv64_add_assoc_ofNat],
            by simp [hc2, hc1], by simp [hre2, hre1], ?_, rfl,
            by simp [hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
          apply relState_setSlot hdst hrel (by simp [hm2, hm1])
          intro r hr0 _
          by_cases hrr : r = slotReg dst
          · subst hrr
            rw [add_zero_imm12] at hvalRead
            simp [slotReg_ne_x0 hdst, hvalRead]
          · simp [hrr, hrg2 r, hrg1 r, hr0]
        · simp [hk] at h
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h <;> cases h
  | .storeWord buf idx val, ⟨hidx, hval⟩, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        by_cases hk : (ir.slots idx).toNat < MAX_ARRAY_LEN
        · simp only [hk, ↓reduceIte, IRStepResultObs.cont.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hf0 := codeContains_head hcode
          have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
          have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
          obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
            obs_step_alu (by decide) (step_SLLI ms regTmp0 (slotReg idx) 3#6 hf0)
              (stepObsEvents_of_encode hf0 trivial)
          have hf1' := fetch_eq hc1 hp1 hf1
          obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
            obs_step_alu (by decide) (step_ADD s1 regTmp0 (writeBufBaseReg buf) regTmp0 hf1')
              (stepObsEvents_of_encode hf1' trivial)
          have hbaseEq : ms.getReg (writeBufBaseReg buf) = writeBufBaseAddr buf := by
            cases buf
            · exact hrel.x4_out
            · exact hrel.x13_scratch
          have hbaseNe0 : writeBufBaseReg buf ≠ regTmp0 := by cases buf <;> decide
          have haddr : s2.getReg regTmp0 = writeBufBaseAddr buf + BitVec.ofNat 64 (8 * (ir.slots idx).toNat) := by
            simp only [hrg2, hrg1, hbaseNe0, ↓reduceIte, hbaseEq, hrel.slots_eq idx hidx]
            exact congrArg (writeBufBaseAddr buf + ·) (shl3_mul8_word (ir.slots idx) hk)
          have hf2' : s2.code s2.pc = some (encode (.SD regTmp0 (slotReg val) 0#12)) := by
            rw [hc2, hc1, hp2, hp1]; exact hf2
          have hsdValid : isValidAlignedAddr (s2.getReg regTmp0 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [add_zero_imm12, haddr]; exact writeBufBaseAddr_valid buf _ hk
          have hst3 := step_SD s2 regTmp0 (slotReg val) 0#12 hf2' hsdValid
          let s3 := ((s2.setMem (writeDword s2.mem (s2.getReg regTmp0 + BitVec.signExtend 64 0#12) (s2.getReg (slotReg val)))).setPC (s2.pc + 4#64)).addCost { mem := 1 }
          have hev3 : stepObsEvents s2 s3 = [.memStore buf (ir.slots idx).toNat] := by
            rw [stepObsEvents_of_encode hf2' trivial]
            simp only [obsEventsOfInstr, add_zero_imm12, haddr, classifyWriteAddr_buf buf _ hk]
          have hr3 := stepNRv64Obs_one hst3 hev3
          have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3
          have hvalEq : s2.getReg (slotReg val) = ir.slots val := by
            simp only [hrg2, hrg1, slotReg_ne_tmp0 hval, ↓reduceIte, hrel.slots_eq val hval]
          refine ⟨3, _, [.memStore buf (ir.slots idx).toNat], by simpa using hrun,
            by simp [hp2, hp1, compileStmtAbi, bv64_add_assoc_ofNat],
            by simp [hc2, hc1], by simp [hre2, hre1], ?_, rfl,
            by simp [hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
          apply relState_writeBuf hk hrel
            (by simp [hm2, hm1, haddr, hvalEq])
            (fun r hr0 => by simp [hrg2 r, hrg1 r, hr0])
        · simp [hk] at h
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h <;> cases h
  | .emitEffect tag a0 a1 a2, ⟨htag, ha0, ha1, ha2⟩, _, ir, ms, _, hcode, hrel => by
      constructor
      · intro ir' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        by_cases he : ir.effects.length < MAX_EFFECTS
        · simp only [he, ↓reduceIte, IRStepResultObs.cont.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          let eff : EffectRecord :=
            { tag := ir.slots tag, arg0 := ir.slots a0, arg1 := ir.slots a1, arg2 := ir.slots a2 }
          have hf0 := codeContains_head hcode
          have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
          have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
          have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
          have ht4 := codeContains_tail ht3;   have hf4 := codeContains_head ht4
          have ht5 := codeContains_tail ht4;   have hf5 := codeContains_head ht5
          have ht6 := codeContains_tail ht5;   have hf6 := codeContains_head ht6
          obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
            obs_step_alu (by decide) (step_SLLI ms regTmp0 regEffCount 5#6 hf0)
              (stepObsEvents_of_encode hf0 trivial)
          have hf1' := fetch_eq hc1 hp1 hf1
          obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
            obs_step_alu (by decide) (step_ADD s1 regTmp0 regEffectBase regTmp0 hf1')
              (stepObsEvents_of_encode hf1' trivial)
          have hbase : s2.getReg regTmp0 = EFFECT_BASE + BitVec.ofNat 64 (32 * ir.effects.length) := by
            have hneEff : regEffectBase ≠ regTmp0 := by decide
            simp only [hrg2, hrg1, hneEff, ↓reduceIte, hrel.x16_eff, hrel.x17_effCnt]
            exact congrArg (EFFECT_BASE + ·) (shl5_mul32_word ir.effects.length he)
          have hs2slot : ∀ s, s < MAX_SLOTS → s2.getReg (slotReg s) = ir.slots s := fun s hs => by
            simp only [hrg2, hrg1, slotReg_ne_tmp0 hs, ↓reduceIte, hrel.slots_eq s hs]
          -- 4 consecutive SDs at offsets 0, 8, 16, 24
          have hse0 : BitVec.signExtend 64 0#12 = BitVec.ofNat 64 0 := rfl
          have hse8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
          have hse16 : BitVec.signExtend 64 16#12 = BitVec.ofNat 64 16 := rfl
          have hse24 : BitVec.signExtend 64 24#12 = BitVec.ofNat 64 24 := rfl
          have hf2' : s2.code s2.pc = some (encode (.SD regTmp0 (slotReg tag) 0#12)) := by rw [hc2, hc1, hp2, hp1]; exact hf2
          have hst3 := step_SD s2 regTmp0 (slotReg tag) 0#12 hf2' (by rw [hbase, hse0]; exact effect_field_valid _ he 0 (Or.inl rfl))
          let s3 := ((s2.setMem (writeDword s2.mem (s2.getReg regTmp0 + BitVec.signExtend 64 0#12) (s2.getReg (slotReg tag)))).setPC (s2.pc + 4#64)).addCost { mem := 1 }
          have hr3 : stepNRv64Obs 1 s2 = some (s3, []) := stepNRv64Obs_one hst3 (by
            rw [stepObsEvents_of_encode hf2' trivial]
            simp only [obsEventsOfInstr, hbase, hse0,
                classifyWriteAddr_effect_none _ he 0 (Or.inl rfl),
                classifyEffectCommitAddr_off _ he 0 (Or.inl rfl)]; rfl)
          have hf3' : s3.code s3.pc = some (encode (.SD regTmp0 (slotReg a0) 8#12)) := by
            simp only [s3, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setMem,
                       MachineState.pc_addCost, MachineState.pc_setPC, hc2, hc1, hp2, hp1]; exact hf3
          have hst4 := step_SD s3 regTmp0 (slotReg a0) 8#12 hf3' (by
            have : s3.getReg regTmp0 = s2.getReg regTmp0 := rfl; rw [this, hbase, hse8]
            exact effect_field_valid _ he 8 (Or.inr (Or.inl rfl)))
          let s4 := ((s3.setMem (writeDword s3.mem (s3.getReg regTmp0 + BitVec.signExtend 64 8#12) (s3.getReg (slotReg a0)))).setPC (s3.pc + 4#64)).addCost { mem := 1 }
          have hr4 : stepNRv64Obs 1 s3 = some (s4, []) := stepNRv64Obs_one hst4 (by
            have : s3.getReg regTmp0 = s2.getReg regTmp0 := rfl
            rw [stepObsEvents_of_encode hf3' trivial]
            simp only [obsEventsOfInstr, this, hbase, hse8,
                classifyWriteAddr_effect_none _ he 8 (Or.inr (Or.inl rfl)),
                classifyEffectCommitAddr_off _ he 8 (Or.inr (Or.inl rfl))]; rfl)
          have hf4' : s4.code s4.pc = some (encode (.SD regTmp0 (slotReg a1) 16#12)) := by
            simp only [s4, s3, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setMem,
                       MachineState.pc_addCost, MachineState.pc_setPC, hc2, hc1, hp2, hp1]; exact hf4
          have hst5 := step_SD s4 regTmp0 (slotReg a1) 16#12 hf4' (by
            have : s4.getReg regTmp0 = s2.getReg regTmp0 := rfl; rw [this, hbase, hse16]
            exact effect_field_valid _ he 16 (Or.inr (Or.inr (Or.inl rfl))))
          let s5 := ((s4.setMem (writeDword s4.mem (s4.getReg regTmp0 + BitVec.signExtend 64 16#12) (s4.getReg (slotReg a1)))).setPC (s4.pc + 4#64)).addCost { mem := 1 }
          have hr5 : stepNRv64Obs 1 s4 = some (s5, []) := stepNRv64Obs_one hst5 (by
            have : s4.getReg regTmp0 = s2.getReg regTmp0 := rfl
            rw [stepObsEvents_of_encode hf4' trivial]
            simp only [obsEventsOfInstr, this, hbase, hse16,
                classifyWriteAddr_effect_none _ he 16 (Or.inr (Or.inr (Or.inl rfl))),
                classifyEffectCommitAddr_off _ he 16 (Or.inr (Or.inr (Or.inl rfl)))]; rfl)
          have hf5' : s5.code s5.pc = some (encode (.SD regTmp0 (slotReg a2) 24#12)) := by
            simp only [s5, s4, s3, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setMem,
                       MachineState.pc_addCost, MachineState.pc_setPC, hc2, hc1, hp2, hp1]; exact hf5
          have hst6 := step_SD s5 regTmp0 (slotReg a2) 24#12 hf5' (by
            have : s5.getReg regTmp0 = s2.getReg regTmp0 := rfl; rw [this, hbase, hse24]
            exact effect_field_valid _ he 24 (Or.inr (Or.inr (Or.inr rfl))))
          let s6 := ((s5.setMem (writeDword s5.mem (s5.getReg regTmp0 + BitVec.signExtend 64 24#12) (s5.getReg (slotReg a2)))).setPC (s5.pc + 4#64)).addCost { mem := 1 }
          have hs6mem : s6.mem =
              let base := EFFECT_BASE + BitVec.ofNat 64 (32 * ir.effects.length)
              let m1 := writeDword ms.mem base eff.tag
              let m2 := writeDword m1 (base + 8#64) eff.arg0
              let m3 := writeDword m2 (base + 16#64) eff.arg1
              writeDword m3 (base + 24#64) eff.arg2 := by
            simp only [s6, s5, s4, s3, MachineState.mem_addCost, MachineState.mem_setPC,
                       MachineState.mem_setMem, MachineState.getReg_addCost, MachineState.getReg_setPC,
                       MachineState.getReg_setMem, hm2, hm1, hbase, hse0, hse8, hse16, hse24,
                       BitVec.add_zero, hs2slot tag htag, hs2slot a0 ha0, hs2slot a1 ha1, hs2slot a2 ha2, eff]
          have hreadEff : readEffectAt EFFECT_BASE s6.mem ir.effects.length = eff := by
            rw [hs6mem]; exact readEffectAt_after_4writes ms.mem ir.effects.length he eff
          have hr6 : stepNRv64Obs 1 s5 = some (s6, [.effectEmit eff]) := stepNRv64Obs_one hst6 (by
            have : s5.getReg regTmp0 = s2.getReg regTmp0 := rfl
            rw [stepObsEvents_of_encode hf5' trivial]
            simp only [obsEventsOfInstr, this, hbase, hse24,
                classifyWriteAddr_effect_none _ he 24 (Or.inr (Or.inr (Or.inr rfl))),
                classifyEffectCommitAddr_off _ he 24 (Or.inr (Or.inr (Or.inr rfl)))]
            exact congrArg (fun x => [Rv64ObsEvent.effectEmit x]) hreadEff)
          have hf6' : s6.code s6.pc = some (encode (.ADDI regEffCount regEffCount 1#12)) := by
            simp only [s6, s5, s4, s3, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setMem,
                       MachineState.pc_addCost, MachineState.pc_setPC, hc2, hc1, hp2, hp1]; exact hf6
          obtain ⟨s7, hr7, hp7, hc7, hm7, hre7, hco7, hrg7⟩ :=
            obs_step_alu (by decide) (step_ADDI s6 regEffCount regEffCount 1#12 hf6')
              (stepObsEvents_of_encode hf6' trivial)
          have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
            (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4) hr5) hr6) hr7
          refine ⟨7, s7, [.effectEmit eff], by simpa using hrun, ?_,
            by simp [hc7, s6, s5, s4, s3, hc2, hc1],
            by simp [hre7, s6, s5, s4, s3, hre2, hre1], ?_, rfl, ?_⟩
          · rw [hp7]; simp only [s6, s5, s4, s3, MachineState.pc_addCost, MachineState.pc_setPC, hp2, hp1,
                compileStmtAbi, List.length_cons, List.length_nil]
            repeat rw [bv64_add_assoc_ofNat]
          · apply relState_pushEffect he hrel (by rw [hm7, hs6mem])
            intro r hr0
            rw [hrg7 r]
            by_cases hr17 : r = regEffCount
            · subst hr17
              simp only [↓reduceIte]
              have hs6c : s6.getReg regEffCount = BitVec.ofNat 64 ir.effects.length := by
                change s2.getReg regEffCount = _
                have hneC : regEffCount ≠ regTmp0 := by decide
                simp only [hrg2, hrg1, hneC, ↓reduceIte, hrel.x17_effCnt]
              rw [hs6c]
              have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
              rw [h1, bv64_ofNat_add]
            · simp only [hr17, ↓reduceIte]
              change s2.getReg r = ms.getReg r
              simp only [hrg2, hrg1, hr0, ↓reduceIte]
          · rw [hco7]; simp only [s6, s5, s4, s3, MachineState.cost_addCost, MachineState.cost_setPC,
              MachineState.cost_setMem, hco2, hco1, compileStmtCostBoundAbi]
            cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩
        · simp [he] at h
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h <;> cases h
  | .ifThenElse cond tBody eBody, ⟨hcond, hwfT, hwfE⟩, hlen, ir, ms, halign, hcode, hrel => by
      let cT := compileStmtAbi canon mode tBody
      let cE := compileStmtAbi canon mode eBody
      have hlenSum : 1 + cT.length + 1 + cE.length ≤ MAX_CODE_WORDS := by
        dsimp only [compileStmtAbi] at hlen
        simp only [List.length_append, List.length_singleton] at hlen
        change 1 + (compileStmtAbi canon mode tBody).length + 1 + (compileStmtAbi canon mode eBody).length ≤ MAX_CODE_WORDS
        omega
      have hlenT : cT.length ≤ MAX_CODE_WORDS := by omega
      have hlenE : cE.length ≤ MAX_CODE_WORDS := by omega
      have hskipTLt : cT.length + 2 ≤ 1020 := by unfold MAX_CODE_WORDS at hlenSum; omega
      have hskipELt : cE.length + 1 ≤ 1020 := by unfold MAX_CODE_WORDS at hlenSum; omega
      have hcode' : CodeContains ms.code ms.pc
          ([encode (.BEQ (slotReg cond) .x0 (BitVec.ofNat 13 (4 * (cT.length + 2))))] ++
           (cT ++ ([encode (.JAL .x0 (BitVec.ofNat 21 (4 * (cE.length + 1))))] ++ cE))) := by
        simpa [compileStmtAbi, cT, cE, List.append_assoc] using hcode
      have hfBeq := codeContains_head hcode'
      have hcodeRest := codeContains_right (c1 := [encode (.BEQ (slotReg cond) .x0 (BitVec.ofNat 13 (4 * (cT.length + 2))))]) hcode'
      have hcodeT : CodeContains ms.code (ms.pc + 4#64) cT := by
        simpa using codeContains_left hcodeRest
      have hcodeAfterT := codeContains_right hcodeRest
      have hfJal : ms.code (ms.pc + BitVec.ofNat 64 (4 * (1 + cT.length))) =
          some (encode (.JAL .x0 (BitVec.ofNat 21 (4 * (cE.length + 1))))) := by
        have h0 := codeContains_head hcodeAfterT
        simpa [bv64_add_assoc_ofNat, Nat.mul_add] using h0
      have hcodeE : CodeContains ms.code (ms.pc + BitVec.ofNat 64 (4 * (cT.length + 2))) cE := by
        have h1 := codeContains_tail hcodeAfterT
        have haddrEq : ms.pc + BitVec.ofNat 64 (4 * 1) + BitVec.ofNat 64 (4 * cT.length) + 4#64 =
            ms.pc + BitVec.ofNat 64 (4 * (cT.length + 2)) := by
          repeat rw [bv64_add_assoc_ofNat]
          congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add]; omega
        simpa [haddrEq] using h1
      have hbeqStep := step_BEQ ms (slotReg cond) .x0 (BitVec.ofNat 13 (4 * (cT.length + 2)))
        hfBeq (bv13_mul4_even _) (fun _ => by
          rw [signExtend_bv13_mul4 _ hskipTLt]; exact pc_align_add_mul4 ms.pc halign _)
      have hcondReg : ms.getReg (slotReg cond) = ir.slots cond := hrel.slots_eq cond hcond
      let ms1 := (ms.setPC (if ms.getReg (slotReg cond) == ms.getReg .x0
        then ms.pc + BitVec.signExtend 64 (BitVec.ofNat 13 (4 * (cT.length + 2)))
        else ms.pc + 4#64)).addCost { branch := 1 }
      have hbeqObs : stepObsEvents ms ms1 = [.branch (ir.slots cond == 0#64)] := by
        rw [stepObsEvents_of_encode hfBeq (bv13_mul4_even _)]
        simp [obsEventsOfInstr, hcondReg, MachineState.getReg_x0]
      have hrBeq : stepNRv64Obs 1 ms = some (ms1, [.branch (ir.slots cond == 0#64)]) :=
        stepNRv64Obs_one hbeqStep hbeqObs
      have hrel1 : RelState ir ms1 :=
        { x1_halt := hrel.x1_halt, x3_in := hrel.x3_in, x4_out := hrel.x4_out,
          x13_scratch := hrel.x13_scratch, x16_eff := hrel.x16_eff, x17_effCnt := hrel.x17_effCnt,
          eff_bound := hrel.eff_bound, slots_eq := hrel.slots_eq, in_mem_eq := hrel.in_mem_eq,
          out_mem_eq := hrel.out_mem_eq, scr_mem_eq := hrel.scr_mem_eq, effects_eq := hrel.effects_eq }
      have hEndLen : (compileStmtAbi canon mode (.ifThenElse cond tBody eBody)).length = cT.length + 2 + cE.length := by
        simp [compileStmtAbi, cT, cE]; omega
      constructor
      · intro ir' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hc : (ir.slots cond != 0#64) with
        | true =>
            have hbeqFalse : (ir.slots cond == 0#64) = false := by
              simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
            simp only [hc, ↓reduceIte] at h
            have hpc1 : ms1.pc = ms.pc + 4#64 := by
              simp [ms1, hcondReg, hbeqFalse]
            have halign1 : ms1.pc.toNat % 4 = 0 := by
              rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign 1)
            have ihT := compileStmtAbi_simulates canon mode tBody hwfT hlenT ir ms1 halign1
              (by rw [hpc1]; exact hcodeT) hrel1
            cases ht : evalIRStmtObs mode tBody ir with
            | fault => simp [ht] at h
            | halted r o => simp [ht] at h
            | cont irT oT =>
                simp only [ht, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨stT, msT, evT, hrT, hpcT, hcT, hreT, hrelT, hobsT, hcostT⟩ := ihT.1 irT oT ht
                have hpcT' : msT.pc = ms.pc + BitVec.ofNat 64 (4 * (1 + cT.length)) := by
                  rw [hpcT, hpc1, bv64_add_assoc_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [cT, Nat.mul_add]
                have hfJal' : msT.code msT.pc = some (encode (.JAL .x0 (BitVec.ofNat 21 (4 * (cE.length + 1))))) := by
                  rw [hcT, hpcT']; exact hfJal
                have hjalAlign : isAlignedPC (msT.pc + BitVec.signExtend 64 (BitVec.ofNat 21 (4 * (cE.length + 1)))) = true := by
                  rw [signExtend_bv21_mul4 _ hskipELt, hpcT', bv64_add_assoc_ofNat]
                  have hmul : 4 * (1 + cT.length) + 4 * (cE.length + 1) = 4 * (cT.length + 2 + cE.length) := by omega
                  rw [hmul]; exact pc_align_add_mul4 ms.pc halign _
                have hjalStep := step_JAL msT .x0 (BitVec.ofNat 21 (4 * (cE.length + 1)))
                  hfJal' (bv21_mul4_even _) hjalAlign
                have hrJal := stepNRv64Obs_one hjalStep (stepObsEvents_of_encode hfJal' (bv21_mul4_even _))
                have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans hrBeq hrT) hrJal
                refine ⟨1 + stT + 1, _, [.branch false] ++ evT, by simpa [hbeqFalse] using hrun,
                  ?_, by simp [hcT, ms1], by simp [hreT, ms1], ?_, ?_, ?_⟩
                · simp only [MachineState.pc_addCost, MachineState.pc_setPC, signExtend_bv21_mul4 _ hskipELt,
                             hpcT', bv64_add_assoc_ofNat, hEndLen]
                  congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
                · exact { x1_halt := hrelT.x1_halt, x3_in := hrelT.x3_in, x4_out := hrelT.x4_out,
                          x13_scratch := hrelT.x13_scratch, x16_eff := hrelT.x16_eff,
                          x17_effCnt := hrelT.x17_effCnt, eff_bound := hrelT.eff_bound,
                          slots_eq := hrelT.slots_eq, in_mem_eq := hrelT.in_mem_eq,
                          out_mem_eq := hrelT.out_mem_eq, scr_mem_eq := hrelT.scr_mem_eq,
                          effects_eq := hrelT.effects_eq }
                · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsT]
                · simp only [MachineState.cost_addCost, MachineState.cost_setPC, compileStmtCostBoundAbi]
                  have hmax := costVec_le_max_left (compileStmtCostBoundAbi canon mode tBody) (compileStmtCostBoundAbi canon mode eBody)
                  obtain ⟨a1, m1, b1, d1⟩ := hcostT
                  obtain ⟨a2, m2, b2, d2⟩ := hmax
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ms1] at a1 m1 b1 d1 ⊢ <;> omega
        | false =>
            have hbeqTrue : (ir.slots cond == 0#64) = true := by
              simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            have hpc1 : ms1.pc = ms.pc + BitVec.ofNat 64 (4 * (cT.length + 2)) := by
              simp [ms1, hcondReg, hbeqTrue, signExtend_bv13_mul4 _ hskipTLt]
            have halign1 : ms1.pc.toNat % 4 = 0 := by
              rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign _)
            have ihE := compileStmtAbi_simulates canon mode eBody hwfE hlenE ir ms1 halign1
              (by rw [hpc1]; exact hcodeE) hrel1
            cases he : evalIRStmtObs mode eBody ir with
            | fault => simp [he] at h
            | halted r o => simp [he] at h
            | cont irE oE =>
                simp only [he, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨stE, msE, evE, hrE, hpcE, hcE, hreE, hrelE, hobsE, hcostE⟩ := ihE.1 irE oE he
                refine ⟨1 + stE, msE, [.branch true] ++ evE, by simpa [hbeqTrue] using stepNRv64Obs_trans hrBeq hrE,
                  ?_, hcE, hreE, hrelE, ?_, ?_⟩
                · rw [hpcE, hpc1, bv64_add_assoc_ofNat, hEndLen]
                  congr 1; apply BitVec.eq_of_toNat_eq; simp [cE]; omega
                · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsE]
                · have hmax := costVec_le_max_right (compileStmtCostBoundAbi canon mode tBody) (compileStmtCostBoundAbi canon mode eBody)
                  obtain ⟨a1, m1, b1, d1⟩ := hcostE
                  obtain ⟨a2, m2, b2, d2⟩ := hmax
                  simp only [compileStmtCostBoundAbi]
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ms1] at a1 m1 b1 d1 ⊢ <;> omega
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hc : (ir.slots cond != 0#64) with
        | true =>
            have hbeqFalse : (ir.slots cond == 0#64) = false := by
              simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
            simp only [hc, ↓reduceIte] at h
            have hpc1 : ms1.pc = ms.pc + 4#64 := by simp [ms1, hcondReg, hbeqFalse]
            have halign1 : ms1.pc.toNat % 4 = 0 := by
              rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign 1)
            have ihT := compileStmtAbi_simulates canon mode tBody hwfT hlenT ir ms1 halign1
              (by rw [hpc1]; exact hcodeT) hrel1
            cases ht : evalIRStmtObs mode tBody ir with
            | fault => simp [ht] at h
            | cont irT o => simp [ht] at h
            | halted r oT =>
                simp only [ht, IRStepResultObs.halted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨stT, msT, evT, hrT, hcT, hreT, hrelT, hobsT, hcostT⟩ := ihT.2 r oT ht
                refine ⟨1 + stT, msT, [.branch false] ++ evT, by simpa [hbeqFalse] using stepNRv64Obs_trans hrBeq hrT,
                  hcT, hreT, hrelT, ?_, ?_⟩
                · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsT]
                · have hmax := costVec_le_max_left (compileStmtCostBoundAbi canon mode tBody) (compileStmtCostBoundAbi canon mode eBody)
                  obtain ⟨a1, m1, b1, d1⟩ := hcostT
                  obtain ⟨a2, m2, b2, d2⟩ := hmax
                  simp only [compileStmtCostBoundAbi]
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ms1] at a1 m1 b1 d1 ⊢ <;> omega
        | false =>
            have hbeqTrue : (ir.slots cond == 0#64) = true := by
              simp only [bne] at hc; cases hq : (ir.slots cond == 0#64) <;> simp [hq] at hc ⊢
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            have hpc1 : ms1.pc = ms.pc + BitVec.ofNat 64 (4 * (cT.length + 2)) := by
              simp [ms1, hcondReg, hbeqTrue, signExtend_bv13_mul4 _ hskipTLt]
            have halign1 : ms1.pc.toNat % 4 = 0 := by
              rw [hpc1]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 ms.pc halign _)
            have ihE := compileStmtAbi_simulates canon mode eBody hwfE hlenE ir ms1 halign1
              (by rw [hpc1]; exact hcodeE) hrel1
            cases he : evalIRStmtObs mode eBody ir with
            | fault => simp [he] at h
            | cont irE o => simp [he] at h
            | halted r oE =>
                simp only [he, IRStepResultObs.halted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨stE, msE, evE, hrE, hcE, hreE, hrelE, hobsE, hcostE⟩ := ihE.2 r oE he
                refine ⟨1 + stE, msE, [.branch true] ++ evE, by simpa [hbeqTrue] using stepNRv64Obs_trans hrBeq hrE,
                  hcE, hreE, hrelE, ?_, ?_⟩
                · simp [projectRv64Obs, projectRv64ObsEvent, IRObs.append, ← hobsE]
                · have hmax := costVec_le_max_right (compileStmtCostBoundAbi canon mode tBody) (compileStmtCostBoundAbi canon mode eBody)
                  obtain ⟨a1, m1, b1, d1⟩ := hcostE
                  obtain ⟨a2, m2, b2, d2⟩ := hmax
                  simp only [compileStmtCostBoundAbi]
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ms1] at a1 m1 b1 d1 ⊢ <;> omega
  | .whileLoop bound cond body, ⟨hcond, hwfB⟩, hlen, ir, ms, halign, hcode, hrel => by
      let cB := compileStmtAbi canon mode body
      have hlenSum : 1 + cB.length + 1 ≤ MAX_CODE_WORDS := by
        simp only [compileStmtAbi, List.length_append, List.length_singleton] at hlen
        change 1 + (compileStmtAbi canon mode body).length + 1 ≤ MAX_CODE_WORDS
        omega
      have hlenB : cB.length ≤ MAX_CODE_WORDS := by omega
      have hihBody := fun ir' ms' hal' hc' hr' =>
        compileStmtAbi_simulates canon mode body hwfB hlenB ir' ms' hal' hc' hr'
      have hloop := compileWhile_simulates canon mode cond body hcond hlenSum hihBody bound ir ms halign hcode hrel
      simpa [evalIRStmtObs, compileStmtAbi, cB, compileStmtCostBoundAbi] using hloop
  | .returnOk val, hval, _, ir, ms, _, hcode, hrel => by
      cases canon with
      | false =>
        cases mode with
        | pure =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have hf1 := codeContains_head (codeContains_tail hcode)
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 (slotReg val) 0#12 hf0)
                  (stepObsEvents_of_encode hf0 trivial)
              have hx1 : s1.getReg .x1 = HALT_ADDR := by
                simp only [hrg1, show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
              have hf1' : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by rw [hc1, hp1]; exact hf1
              have hst2 := step_JALR s1 .x0 .x1 0#12 hf1' (by rw [hx1]; decide)
              have hr2 := stepNRv64Obs_one hst2 (stepObsEvents_of_encode hf1' trivial)
              refine ⟨2, _, [], by simpa using stepNRv64Obs_trans hr1 hr2,
                by simp [hc1], by simp [hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                by simp [hrg1 .x10, hrel.slots_eq val hval],
                fun k hk => by simp [hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
        | machine =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
              have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
              have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 .x0 1#12 hf0) (stepObsEvents_of_encode hf0 trivial)
              have hf1' := fetch_eq hc1 hp1 hf1
              obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
                obs_step_alu (by decide) (step_ADDI s1 .x11 (slotReg val) 0#12 hf1')
                  (stepObsEvents_of_encode hf1' trivial)
              have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
              obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
                obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2')
                  (stepObsEvents_of_encode hf2' trivial)
              have hx1 : s3.getReg .x1 = HALT_ADDR := by
                simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
                           show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
              have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
              have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
              have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
              have hvalNe10 : slotReg val ≠ .x10 := by
                rcases slotReg_cases val hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              refine ⟨4, _, [], by simpa using stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4,
                by simp [hc3, hc2, hc1], by simp [hre3, hre2, hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10],
                 by simp [hrg3 .x11, hrg2 .x11, hrg1 (slotReg val), hvalNe10, hrel.slots_eq val hval],
                 by simp only [MachineState.getReg_addCost, MachineState.getReg_setPC,
                               hrg3, hrg2, hrg1, show regEffCount ≠ .x11 by decide,
                               show regEffCount ≠ .x10 by decide, ↓reduceIte, add_zero_imm12, hrel.x17_effCnt]⟩,
                fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
      | true =>
        cases mode with
        | pure =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
              have hf2 := codeContains_head (codeContains_tail ht1)
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 (slotReg val) 0#12 hf0)
                  (stepObsEvents_of_encode hf0 trivial)
              have hf1' := fetch_eq hc1 hp1 hf1
              obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
                obs_step_alu (by decide) (step_ADDI s1 .x11 .x0 0#12 hf1')
                  (stepObsEvents_of_encode hf1' trivial)
              have hx1 : s2.getReg .x1 = HALT_ADDR := by
                simp only [hrg2, hrg1, show Reg.x1 ≠ .x11 by decide, show Reg.x1 ≠ .x10 by decide,
                           ↓reduceIte, hrel.x1_halt]
              have hf2' : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc2, hc1, hp2, hp1]; exact hf2
              have hst3 := step_JALR s2 .x0 .x1 0#12 hf2' (by rw [hx1]; decide)
              have hr3 := stepNRv64Obs_one hst3 (stepObsEvents_of_encode hf2' trivial)
              refine ⟨3, _, [], by simpa using stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3,
                by simp [hc2, hc1], by simp [hre2, hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                ⟨by simp [hrg2 .x10, hrg1 .x10, hrel.slots_eq val hval],
                 by simp [hrg2 .x11]⟩,
                fun k hk => by simp [hm2, hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
        | machine =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
              have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
              have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 .x0 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
              have hf1' := fetch_eq hc1 hp1 hf1
              obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
                obs_step_alu (by decide) (step_ADDI s1 .x11 (slotReg val) 0#12 hf1')
                  (stepObsEvents_of_encode hf1' trivial)
              have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
              obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
                obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2')
                  (stepObsEvents_of_encode hf2' trivial)
              have hx1 : s3.getReg .x1 = HALT_ADDR := by
                simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
                           show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
              have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
              have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
              have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
              have hvalNe10 : slotReg val ≠ .x10 := by
                rcases slotReg_cases val hval with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              refine ⟨4, _, [], by simpa using stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4,
                by simp [hc3, hc2, hc1], by simp [hre3, hre2, hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10],
                 by simp [hrg3 .x11, hrg2 .x11, hrg1 (slotReg val), hvalNe10, hrel.slots_eq val hval],
                 by simp only [MachineState.getReg_addCost, MachineState.getReg_setPC,
                               hrg3, hrg2, hrg1, show regEffCount ≠ .x11 by decide,
                               show regEffCount ≠ .x10 by decide, ↓reduceIte, add_zero_imm12, hrel.x17_effCnt]⟩,
                fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
  | .returnReject err, herr, _, ir, ms, _, hcode, hrel => by
      cases canon with
      | false =>
        cases mode with
        | pure =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have hf1 := codeContains_head (codeContains_tail hcode)
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 .x0 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
              have hx1 : s1.getReg .x1 = HALT_ADDR := by
                simp only [hrg1, show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
              have hf1' : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by rw [hc1, hp1]; exact hf1
              have hst2 := step_JALR s1 .x0 .x1 0#12 hf1' (by rw [hx1]; decide)
              have hr2 := stepNRv64Obs_one hst2 (stepObsEvents_of_encode hf1' trivial)
              refine ⟨2, _, [], by simpa using stepNRv64Obs_trans hr1 hr2,
                by simp [hc1], by simp [hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide, by simp [hrg1 .x10],
                fun k hk => by simp [hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
        | machine =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
              have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
              have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 .x0 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
              have hf1' := fetch_eq hc1 hp1 hf1
              obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
                obs_step_alu (by decide) (step_ADDI s1 .x11 (slotReg err) 0#12 hf1')
                  (stepObsEvents_of_encode hf1' trivial)
              have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
              obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
                obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2')
                  (stepObsEvents_of_encode hf2' trivial)
              have hx1 : s3.getReg .x1 = HALT_ADDR := by
                simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
                           show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
              have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
              have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
              have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
              have herrNe10 : slotReg err ≠ .x10 := by
                rcases slotReg_cases err herr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              refine ⟨4, _, [], by simpa using stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4,
                by simp [hc3, hc2, hc1], by simp [hre3, hre2, hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10],
                 by simp [hrg3 .x11, hrg2 .x11, hrg1 (slotReg err), herrNe10, hrel.slots_eq err herr],
                 by simp only [MachineState.getReg_addCost, MachineState.getReg_setPC,
                               hrg3, hrg2, hrg1, show regEffCount ≠ .x11 by decide,
                               show regEffCount ≠ .x10 by decide, ↓reduceIte, add_zero_imm12, hrel.x17_effCnt]⟩,
                fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
      | true =>
        cases mode with
        | pure =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
              have hf2 := codeContains_head (codeContains_tail ht1)
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 .x0 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
              have hf1' := fetch_eq hc1 hp1 hf1
              obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
                obs_step_alu (by decide) (step_ADDI s1 .x11 .x0 1#12 hf1') (stepObsEvents_of_encode hf1' trivial)
              have hx1 : s2.getReg .x1 = HALT_ADDR := by
                simp only [hrg2, hrg1, show Reg.x1 ≠ .x11 by decide, show Reg.x1 ≠ .x10 by decide,
                           ↓reduceIte, hrel.x1_halt]
              have hf2' : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc2, hc1, hp2, hp1]; exact hf2
              have hst3 := step_JALR s2 .x0 .x1 0#12 hf2' (by rw [hx1]; decide)
              have hr3 := stepNRv64Obs_one hst3 (stepObsEvents_of_encode hf2' trivial)
              refine ⟨3, _, [], by simpa using stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3,
                by simp [hc2, hc1], by simp [hre2, hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                ⟨by simp [hrg2 .x10, hrg1 .x10],
                 by simp [hrg2 .x11]⟩,
                fun k hk => by simp [hm2, hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
        | machine =>
            constructor
            · intro ir' obs h; unfold evalIRStmtObs at h; cases h
            · intro ret obs h; unfold evalIRStmtObs at h; cases h
              have hf0 := codeContains_head hcode
              have ht1 := codeContains_tail hcode; have hf1 := codeContains_head ht1
              have ht2 := codeContains_tail ht1;   have hf2 := codeContains_head ht2
              have ht3 := codeContains_tail ht2;   have hf3 := codeContains_head ht3
              obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
                obs_step_alu (by decide) (step_ADDI ms .x10 .x0 1#12 hf0) (stepObsEvents_of_encode hf0 trivial)
              have hf1' := fetch_eq hc1 hp1 hf1
              obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
                obs_step_alu (by decide) (step_ADDI s1 .x11 (slotReg err) 0#12 hf1')
                  (stepObsEvents_of_encode hf1' trivial)
              have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
              obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
                obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2')
                  (stepObsEvents_of_encode hf2' trivial)
              have hx1 : s3.getReg .x1 = HALT_ADDR := by
                simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
                           show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
              have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
              have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
              have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
              have herrNe10 : slotReg err ≠ .x10 := by
                rcases slotReg_cases err herr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              refine ⟨4, _, [], by simpa using stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4,
                by simp [hc3, hc2, hc1], by simp [hre3, hre2, hre1], ?_, rfl,
                by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1, compileStmtCostBoundAbi]; cases ms.cost; simp only [costVec_add_mk, CostVec.le]; exact ⟨by omega, by omega, by omega, by omega⟩⟩
              refine ⟨by simp [hx1]; decide,
                ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10],
                 by simp [hrg3 .x11, hrg2 .x11, hrg1 (slotReg err), herrNe10, hrel.slots_eq err herr],
                 by simp only [MachineState.getReg_addCost, MachineState.getReg_setPC,
                               hrg3, hrg2, hrg1, show regEffCount ≠ .x11 by decide,
                               show regEffCount ≠ .x10 by decide, ↓reduceIte, add_zero_imm12, hrel.x17_effCnt]⟩,
                fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
                fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩

theorem compileStmt_simulates (mode : IRMode) (stmt : IRStmt) (hwf : stmt.wfSlots)
    (hlen : (compileStmt mode stmt).length ≤ MAX_CODE_WORDS)
    (ir : IRState) (ms : MachineState) (halign : ms.pc.toNat % 4 = 0)
    (hcode : CodeContains ms.code ms.pc (compileStmt mode stmt)) (hrel : RelState ir ms) :
    (∀ ir' obs, evalIRStmtObs mode stmt ir = .cont ir' obs →
      ∃ steps ms' rvEvts,
        stepNRv64Obs steps ms = some (ms', rvEvts) ∧
        ms'.pc = ms.pc + BitVec.ofNat 64 (4 * (compileStmt mode stmt).length) ∧
        ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
        RelState ir' ms' ∧
        projectRv64Obs rvEvts = obs.events ∧
        ms'.cost.le (ms.cost + compileStmtCostBound mode stmt)) ∧
    (∀ ret obs, evalIRStmtObs mode stmt ir = .halted ret obs →
      ∃ steps ms' rvEvts,
        stepNRv64Obs steps ms = some (ms', rvEvts) ∧
        ms'.code = ms.code ∧ ms'.ramEnd = ms.ramEnd ∧
        RelHalted mode ret ms' ∧
        projectRv64Obs rvEvts = obs.events ∧
        ms'.cost.le (ms.cost + compileStmtCostBound mode stmt)) :=
  compileStmtAbi_simulates false mode stmt hwf hlen ir ms halign hcode hrel

/-! ============================================================================
    8. Top-Level Program Simulation (`compileIRToRv64_simulates`)
    ============================================================================ -/

/-- Build an initial RV64 `MachineState` matching `IRInput` under `standardFrame` and
    arbitrary hardware Zkr entropy tapes. -/
noncomputable def initRv64ForIR (prog : IRProg) (inp : IRInput)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  match prog.mode with
  | .pure =>
      initPureStateAtFrame standardFrame (compileIRToRv64 prog)
        { arrays := [inp.inWords], scalars := [inp.arg1, inp.arg2, inp.arg3, inp.arg4] }
        entropyTape seedOpstTape
  | .machine =>
      initMachineStateAtFrame standardFrame (compileIRToRv64 prog)
        inp.inWords inp.arg1 inp.arg2 inp.arg3 inp.arg4
        entropyTape seedOpstTape

/-- Execute the 21-instruction prologue and establish `RelState (initIRState inp) msP`. -/
private theorem compilePrologue_simulates (s : MachineState) (inp : IRInput)
    (hcode : CodeContains s.code s.pc compilePrologue)
    (hx1  : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx11 : s.getReg .x11 = inp.arg0)
    (hx12 : s.getReg .x12 = inp.arg1)
    (hx13 : s.getReg .x13 = inp.arg2)
    (hx14 : s.getReg .x14 = inp.arg3)
    (hx15 : s.getReg .x15 = inp.arg4)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hmem : s.mem = initMemWords IN_BASE inp.inWords)
    (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN) :
    ∃ msP,
      stepNRv64Obs 21 s = some (msP, []) ∧
      msP.pc = s.pc + BitVec.ofNat 64 (4 * compilePrologue.length) ∧
      msP.code = s.code ∧ msP.ramEnd = s.ramEnd ∧
      msP.cost = s.cost + { alu := 21 } ∧
      RelState (initIRState inp) msP := by
  unfold compilePrologue at hcode
  have hf0  := codeContains_head hcode;  have ht1  := codeContains_tail hcode
  have hf1  := codeContains_head ht1;    have ht2  := codeContains_tail ht1
  have hf2  := codeContains_head ht2;    have ht3  := codeContains_tail ht2
  have hf3  := codeContains_head ht3;    have ht4  := codeContains_tail ht3
  have hf4  := codeContains_head ht4;    have ht5  := codeContains_tail ht4
  have hf5  := codeContains_head ht5;    have ht6  := codeContains_tail ht5
  have hf6  := codeContains_head ht6;    have ht7  := codeContains_tail ht6
  have hf7  := codeContains_head ht7;    have ht8  := codeContains_tail ht7
  have hf8  := codeContains_head ht8;    have ht9  := codeContains_tail ht8
  have hf9  := codeContains_head ht9;    have ht10 := codeContains_tail ht9
  have hf10 := codeContains_head ht10;   have ht11 := codeContains_tail ht10
  have hf11 := codeContains_head ht11;   have ht12 := codeContains_tail ht11
  have hf12 := codeContains_head ht12;   have ht13 := codeContains_tail ht12
  have hf13 := codeContains_head ht13;   have ht14 := codeContains_tail ht13
  have hf14 := codeContains_head ht14;   have ht15 := codeContains_tail ht14
  have hf15 := codeContains_head ht15;   have ht16 := codeContains_tail ht15
  have hf16 := codeContains_head ht16;   have ht17 := codeContains_tail ht16
  have hf17 := codeContains_head ht17;   have ht18 := codeContains_tail ht17
  have hf18 := codeContains_head ht18;   have ht19 := codeContains_tail ht18
  have hf19 := codeContains_head ht19;   have ht20 := codeContains_tail ht19
  have hf20 := codeContains_head ht20
  obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
    obs_step_alu (by decide) (step_ADDI s regInBase .x10 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
  have hf1' := fetch_eq hc1 hp1 hf1
  obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
    obs_step_alu (by decide) (step_ADDI s1 regOutBase .x16 0#12 hf1') (stepObsEvents_of_encode hf1' trivial)
  have hf2' := fetch_eq (by rw [hc2, hc1]) (by rw [hp2, hp1]) hf2
  obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
    obs_step_alu (by decide) (step_LUI s2 regEffectBase 0x40006#20 hf2') (stepObsEvents_of_encode hf2' trivial)
  have hf3' := fetch_eq (by rw [hc3, hc2, hc1]) (by rw [hp3, hp2, hp1]) hf3
  obtain ⟨s4, hr4, hp4, hc4, hm4, hre4, hco4, hrg4⟩ :=
    obs_step_alu (by decide) (step_ADDI s3 regEffCount .x0 0#12 hf3') (stepObsEvents_of_encode hf3' trivial)
  have hf4' := fetch_eq (by rw [hc4, hc3, hc2, hc1]) (by rw [hp4, hp3, hp2, hp1]) hf4
  obtain ⟨s5, hr5, hp5, hc5, hm5, hre5, hco5, hrg5⟩ :=
    obs_step_alu (by decide) (step_ADDI s4 (slotReg 0) .x11 0#12 hf4') (stepObsEvents_of_encode hf4' trivial)
  have hf5' := fetch_eq (by rw [hc5, hc4, hc3, hc2, hc1]) (by rw [hp5, hp4, hp3, hp2, hp1]) hf5
  obtain ⟨s6, hr6, hp6, hc6, hm6, hre6, hco6, hrg6⟩ :=
    obs_step_alu (by decide) (step_ADDI s5 (slotReg 1) .x12 0#12 hf5') (stepObsEvents_of_encode hf5' trivial)
  have hf6' := fetch_eq (by rw [hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp6, hp5, hp4, hp3, hp2, hp1]) hf6
  obtain ⟨s7, hr7, hp7, hc7, hm7, hre7, hco7, hrg7⟩ :=
    obs_step_alu (by decide) (step_ADDI s6 (slotReg 2) .x13 0#12 hf6') (stepObsEvents_of_encode hf6' trivial)
  have hf7' := fetch_eq (by rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf7
  obtain ⟨s8, hr8, hp8, hc8, hm8, hre8, hco8, hrg8⟩ :=
    obs_step_alu (by decide) (step_ADDI s7 (slotReg 3) .x14 0#12 hf7') (stepObsEvents_of_encode hf7' trivial)
  have hf8' := fetch_eq (by rw [hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf8
  obtain ⟨s9, hr9, hp9, hc9, hm9, hre9, hco9, hrg9⟩ :=
    obs_step_alu (by decide) (step_ADDI s8 (slotReg 4) .x15 0#12 hf8') (stepObsEvents_of_encode hf8' trivial)
  have hf9' := fetch_eq (by rw [hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf9
  obtain ⟨s10, hr10, hp10, hc10, hm10, hre10, hco10, hrg10⟩ :=
    obs_step_alu (by decide) (step_LUI s9 regScratchBase 0x40008#20 hf9') (stepObsEvents_of_encode hf9' trivial)
  have hf10' := fetch_eq (by rw [hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf10
  obtain ⟨s11, hr11, hp11, hc11, hm11, hre11, hco11, hrg11⟩ :=
    obs_step_alu (by decide) (step_ADDI s10 (slotReg 5) .x0 0#12 hf10') (stepObsEvents_of_encode hf10' trivial)
  have hf11' := fetch_eq (by rw [hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf11
  obtain ⟨s12, hr12, hp12, hc12, hm12, hre12, hco12, hrg12⟩ :=
    obs_step_alu (by decide) (step_ADDI s11 (slotReg 6) .x0 0#12 hf11') (stepObsEvents_of_encode hf11' trivial)
  have hf12' := fetch_eq (by rw [hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf12
  obtain ⟨s13, hr13, hp13, hc13, hm13, hre13, hco13, hrg13⟩ :=
    obs_step_alu (by decide) (step_ADDI s12 (slotReg 7) .x0 0#12 hf12') (stepObsEvents_of_encode hf12' trivial)
  have hf13' := fetch_eq (by rw [hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf13
  obtain ⟨s14, hr14, hp14, hc14, hm14, hre14, hco14, hrg14⟩ :=
    obs_step_alu (by decide) (step_ADDI s13 (slotReg 8) .x0 0#12 hf13') (stepObsEvents_of_encode hf13' trivial)
  have hf14' := fetch_eq (by rw [hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf14
  obtain ⟨s15, hr15, hp15, hc15, hm15, hre15, hco15, hrg15⟩ :=
    obs_step_alu (by decide) (step_ADDI s14 (slotReg 9) .x0 0#12 hf14') (stepObsEvents_of_encode hf14' trivial)
  have hf15' := fetch_eq (by rw [hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf15
  obtain ⟨s16, hr16, hp16, hc16, hm16, hre16, hco16, hrg16⟩ :=
    obs_step_alu (by decide) (step_ADDI s15 (slotReg 10) .x0 0#12 hf15') (stepObsEvents_of_encode hf15' trivial)
  have hf16' := fetch_eq (by rw [hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf16
  obtain ⟨s17, hr17, hp17, hc17, hm17, hre17, hco17, hrg17⟩ :=
    obs_step_alu (by decide) (step_ADDI s16 (slotReg 11) .x0 0#12 hf16') (stepObsEvents_of_encode hf16' trivial)
  have hf17' := fetch_eq (by rw [hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp17, hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf17
  obtain ⟨s18, hr18, hp18, hc18, hm18, hre18, hco18, hrg18⟩ :=
    obs_step_alu (by decide) (step_ADDI s17 (slotReg 12) .x0 0#12 hf17') (stepObsEvents_of_encode hf17' trivial)
  have hf18' := fetch_eq (by rw [hc18, hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp18, hp17, hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf18
  obtain ⟨s19, hr19, hp19, hc19, hm19, hre19, hco19, hrg19⟩ :=
    obs_step_alu (by decide) (step_ADDI s18 (slotReg 13) .x0 0#12 hf18') (stepObsEvents_of_encode hf18' trivial)
  have hf19' := fetch_eq (by rw [hc19, hc18, hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp19, hp18, hp17, hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf19
  obtain ⟨s20, hr20, hp20, hc20, hm20, hre20, hco20, hrg20⟩ :=
    obs_step_alu (by decide) (step_ADDI s19 (slotReg 14) .x0 0#12 hf19') (stepObsEvents_of_encode hf19' trivial)
  have hf20' := fetch_eq (by rw [hc20, hc19, hc18, hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]) (by rw [hp20, hp19, hp18, hp17, hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]) hf20
  obtain ⟨s21, hr21, hp21, hc21, hm21, hre21, hco21, hrg21⟩ :=
    obs_step_alu (by decide) (step_ADDI s20 (slotReg 15) .x0 0#12 hf20') (stepObsEvents_of_encode hf20' trivial)
  have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
    (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
    (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
    (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
    (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans
      hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15) hr16) hr17) hr18) hr19) hr20) hr21
  have hm21eq : s21.mem = initMemWords IN_BASE inp.inWords := by
    rw [hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hmem]
  have heffBase : immU64 0x40006#20 = EFFECT_BASE := rfl
  have hscrBase : immU64 0x40008#20 = SCRATCH_BASE := rfl
  refine ⟨s21, by simpa using hrun, ?_,
    by rw [hc21, hc20, hc19, hc18, hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1],
    by rw [hre21, hre20, hre19, hre18, hre17, hre16, hre15, hre14, hre13, hre12, hre11, hre10, hre9, hre8, hre7, hre6, hre5, hre4, hre3, hre2, hre1],
    ?_, ?_⟩
  · rw [hp21, hp20, hp19, hp18, hp17, hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]
    unfold compilePrologue; simp only [List.length_cons, List.length_nil]
    repeat rw [bv64_add_assoc_ofNat]
  · rw [hco21, hco20, hco19, hco18, hco17, hco16, hco15, hco14, hco13, hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
    cases s.cost; simp only [costVec_add_mk]
  · have rne : ∀ {sa sb : MachineState} {rd r : Reg} {v : Word},
        (∀ x, sb.getReg x = if x = rd then v else sa.getReg x) → r ≠ rd → sb.getReg r = sa.getReg r :=
      fun h hne => by rw [h _, ite_eq_right_iff.mpr (fun he => absurd he hne)]
    have req : ∀ {sa sb : MachineState} {rd : Reg} {v : Word},
        (∀ x, sb.getReg x = if x = rd then v else sa.getReg x) → sb.getReg rd = v :=
      fun h => by rw [h _, ite_eq_left_iff.mpr (fun he => absurd rfl he)]
    have hs1_16 : s1.getReg .x16 = OUT_BASE := by rw [rne hrg1 (by decide), hx16]
    have hs4_11 : s4.getReg .x11 = inp.arg0 := by rw [rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), rne hrg1 (by decide), hx11]
    have hs5_12 : s5.getReg .x12 = inp.arg1 := by rw [rne hrg5 (by decide), rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), rne hrg1 (by decide), hx12]
    have hs6_13 : s6.getReg .x13 = inp.arg2 := by rw [rne hrg6 (by decide), rne hrg5 (by decide), rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), rne hrg1 (by decide), hx13]
    have hs7_14 : s7.getReg .x14 = inp.arg3 := by rw [rne hrg7 (by decide), rne hrg6 (by decide), rne hrg5 (by decide), rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), rne hrg1 (by decide), hx14]
    have hs8_15 : s8.getReg .x15 = inp.arg4 := by rw [rne hrg8 (by decide), rne hrg7 (by decide), rne hrg6 (by decide), rne hrg5 (by decide), rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), rne hrg1 (by decide), hx15]
    have hpass11 : ∀ r, r ≠ slotReg 5 → r ≠ slotReg 6 → r ≠ slotReg 7 → r ≠ slotReg 8 →
        r ≠ slotReg 9 → r ≠ slotReg 10 → r ≠ slotReg 11 → r ≠ slotReg 12 →
        r ≠ slotReg 13 → r ≠ slotReg 14 → r ≠ slotReg 15 → s21.getReg r = s10.getReg r :=
      fun r h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => by
        rw [rne hrg21 h15, rne hrg20 h14, rne hrg19 h13, rne hrg18 h12, rne hrg17 h11,
            rne hrg16 h10, rne hrg15 h9, rne hrg14 h8, rne hrg13 h7, rne hrg12 h6, rne hrg11 h5]
    have hpass5 : ∀ r, r ≠ regScratchBase → r ≠ slotReg 4 → r ≠ slotReg 3 → r ≠ slotReg 2 →
        r ≠ slotReg 1 → r ≠ slotReg 0 → s10.getReg r = s4.getReg r :=
      fun r hs h4 h3 h2 h1 h0 => by
        rw [rne hrg10 hs, rne hrg9 h4, rne hrg8 h3, rne hrg7 h2, rne hrg6 h1, rne hrg5 h0]
    refine
      { x1_halt     := by
          rw [hpass11 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hpass5 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), rne hrg1 (by decide), hx1]
        x3_in       := by
          rw [hpass11 regInBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hpass5 regInBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              rne hrg4 (by decide), rne hrg3 (by decide), rne hrg2 (by decide), req hrg1, hx10, add_zero_imm12]
        x4_out      := by
          rw [hpass11 regOutBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hpass5 regOutBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              rne hrg4 (by decide), rne hrg3 (by decide), req hrg2, hs1_16, add_zero_imm12]
        x13_scratch := by
          rw [hpass11 regScratchBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              req hrg10, hscrBase]
        x16_eff     := by
          rw [hpass11 regEffectBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hpass5 regEffectBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              rne hrg4 (by decide), req hrg3, heffBase]
        x17_effCnt  := by
          rw [hpass11 regEffCount (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hpass5 regEffCount (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              req hrg4]; rfl
        eff_bound   := by simp [initIRState]
        slots_eq    := fun sl hsl => by
          rcases slotReg_cases sl hsl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hpass11 (slotReg 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                rne hrg10 (by decide), rne hrg9 (by decide), rne hrg8 (by decide), rne hrg7 (by decide), rne hrg6 (by decide), req hrg5, hs4_11, add_zero_imm12]; rfl
          · rw [hpass11 (slotReg 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                rne hrg10 (by decide), rne hrg9 (by decide), rne hrg8 (by decide), rne hrg7 (by decide), req hrg6, hs5_12, add_zero_imm12]; rfl
          · rw [hpass11 (slotReg 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                rne hrg10 (by decide), rne hrg9 (by decide), rne hrg8 (by decide), req hrg7, hs6_13, add_zero_imm12]; rfl
          · rw [hpass11 (slotReg 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                rne hrg10 (by decide), rne hrg9 (by decide), req hrg8, hs7_14, add_zero_imm12]; rfl
          · rw [hpass11 (slotReg 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                rne hrg10 (by decide), req hrg9, hs8_15, add_zero_imm12]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), rne hrg17 (by decide), rne hrg16 (by decide), rne hrg15 (by decide), rne hrg14 (by decide), rne hrg13 (by decide), rne hrg12 (by decide), req hrg11]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), rne hrg17 (by decide), rne hrg16 (by decide), rne hrg15 (by decide), rne hrg14 (by decide), rne hrg13 (by decide), req hrg12]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), rne hrg17 (by decide), rne hrg16 (by decide), rne hrg15 (by decide), rne hrg14 (by decide), req hrg13]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), rne hrg17 (by decide), rne hrg16 (by decide), rne hrg15 (by decide), req hrg14]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), rne hrg17 (by decide), rne hrg16 (by decide), req hrg15]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), rne hrg17 (by decide), req hrg16]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), rne hrg18 (by decide), req hrg17]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), rne hrg19 (by decide), req hrg18]; rfl
          · rw [rne hrg21 (by decide), rne hrg20 (by decide), req hrg19]; rfl
          · rw [rne hrg21 (by decide), req hrg20]; rfl
          · rw [req hrg21]; rfl
        in_mem_eq   := fun k hk => by
          rw [hm21eq]; unfold initIRState; dsimp only
          by_cases hkl : k < inp.inWords.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
            exact readDword_initPureMem inp.inWords k hkl hlenIn
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            unfold MAX_ARRAY_LEN at hk hlenIn
            have hib : IN_BASE.toNat = 0x40000000 := rfl
            have ha : (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40000000 + 8 * k := by
              rw [BitVec.toNat_add, hib, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            exact readDword_initMemWords_disjoint IN_BASE inp.inWords _ (by omega) (by rw [ha]; omega) (by rw [ha]; omega)
        out_mem_eq  := fun k hk => by
          rw [hm21eq]; unfold initIRState; dsimp only
          unfold MAX_ARRAY_LEN at hk hlenIn
          have hib : IN_BASE.toNat = 0x40000000 := rfl
          have hob : OUT_BASE.toNat = 0x40004000 := rfl
          have ha : (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40004000 + 8 * k := by
            rw [BitVec.toNat_add, hob, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact readDword_initMemWords_disjoint IN_BASE inp.inWords _ (by omega) (by rw [ha]; omega) (by rw [ha]; omega)
        scr_mem_eq  := fun k hk => by
          rw [hm21eq]; unfold initIRState; dsimp only
          unfold MAX_ARRAY_LEN at hk hlenIn
          have hib : IN_BASE.toNat = 0x40000000 := rfl
          have hsb : SCRATCH_BASE.toNat = 0x40008000 := rfl
          have ha : (SCRATCH_BASE + BitVec.ofNat 64 (8 * k)).toNat = 0x40008000 + 8 * k := by
            rw [BitVec.toNat_add, hsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          exact readDword_initMemWords_disjoint IN_BASE inp.inWords _ (by omega) (by rw [ha]; omega) (by rw [ha]; omega)
        effects_eq  := fun k hk => by simp [initIRState] at hk }

/-- Execute the 4-instruction fallback epilogue if a statement body falls through. -/
private theorem compileEpilogue_simulates (mode : IRMode) (ir : IRState) (ms : MachineState)
    (hcode : CodeContains ms.code ms.pc compileEpilogue) (hrel : RelState ir ms) :
    ∃ msE,
      stepNRv64Obs 4 ms = some (msE, []) ∧
      RelHalted mode { status := 0#64, reply := 0#64, state := ir } msE ∧
      msE.cost = ms.cost + { alu := 3, branch := 1 } := by
  unfold compileEpilogue at hcode
  have hf0 := codeContains_head hcode; have ht1 := codeContains_tail hcode
  have hf1 := codeContains_head ht1;   have ht2 := codeContains_tail ht1
  have hf2 := codeContains_head ht2;   have ht3 := codeContains_tail ht2
  have hf3 := codeContains_head ht3
  obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
    obs_step_alu (by decide) (step_ADDI ms .x10 .x0 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
  have hf1' := fetch_eq hc1 hp1 hf1
  obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
    obs_step_alu (by decide) (step_ADDI s1 .x11 .x0 0#12 hf1') (stepObsEvents_of_encode hf1' trivial)
  have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
  obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
    obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2') (stepObsEvents_of_encode hf2' trivial)
  have hx1 : s3.getReg .x1 = HALT_ADDR := by
    simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
               show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
  have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
  have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
  have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
  have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4
  refine ⟨_, by simpa using hrun, ?_,
    by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1]; cases ms.cost; simp only [costVec_add_mk]⟩
  refine ⟨by simp [hx1]; decide, ?_,
    fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
    fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
  cases mode with
  | pure => simp [hrg3 .x10, hrg2 .x10, hrg1 .x10]
  | machine =>
      exact ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10],
             by simp [hrg3 .x11, hrg2 .x11],
             by simp only [MachineState.getReg_addCost, MachineState.getReg_setPC,
                           hrg3, hrg2, hrg1, show regEffCount ≠ .x11 by decide,
                           show regEffCount ≠ .x10 by decide, ↓reduceIte, add_zero_imm12, hrel.x17_effCnt]⟩

/-- Helper: `readOutWords` equals `readIROutWords` whenever `outMem` agrees on `< count`. -/
private theorem readOutWords_eq_readIROutWords (m : Word → BitVec 8) (ir : IRState) (count : Nat)
    (h : ∀ k, k < count → readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) = ir.outMem k) :
    readOutWords m count = readIROutWords ir count := by
  unfold readOutWords readOutWordsAt readIROutWords
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    exact h k (by simpa using hk1)

/-- Helper: `readEffects` equals `ir.effects` whenever `readEffectAt` agrees on `< length`. -/
private theorem readEffects_eq_irEffects (m : Word → BitVec 8) (effs : List EffectRecord)
    (h : ∀ k, k < effs.length → readEffectAt EFFECT_BASE m k = effs[k]!) :
    readEffects m effs.length = effs := by
  unfold readEffects readEffectsAt
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    rw [h k hk2, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl

/-- **FLAGSHIP TOP-LEVEL GENERIC LOWERING SIMULATION THEOREM (`compileIRToRv64_simulates`)**:
    For EVERY well-formed `IRProg` within `MAX_CODE_WORDS`, executing `compileIRToRv64 prog`
    on `WrelaCore.Isa.Rv64` under ANY Zkr entropy tapes (`entropyTape`, `seedOpstTape`)
    terminates cleanly at `HALT_ADDR`, matches `evalIRProgObs prog inp` on exact reply
    (`x10`/`x11`/`x12`), output/state memory (`OUT_BASE`), emitted effects (`EFFECT_BASE`),
    exact projected IR observations (`projectRv64Obs rvEvts = irObs.events`), and satisfies
    `s'.cost.le ((irRv64CostBound prog).eval n)`! -/
theorem compileIRToRv64_simulates (prog : IRProg) (hwf : prog.wf)
    (hcodeLen : (compileIRToRv64 prog).length ≤ MAX_CODE_WORDS)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    (harg0 : inp.arg0 = BitVec.ofNat 64 inp.inWords.length)
    {res : IRResult} {irObs : IRObs}
    (heval : evalIRProgObs prog inp = some (res, irObs))
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) (sizeParam : Nat) :
    ∃ steps ms' rvEvts,
      stepNRv64Obs steps (initRv64ForIR prog inp entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR prog inp entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      (match prog.mode with
       | .pure    => ms'.getReg .x10 = res.reply
       | .machine => ms'.getReg .x10 = res.status ∧ ms'.getReg .x11 = res.reply ∧
                     ms'.getReg .x12 = BitVec.ofNat 64 res.effects.length) ∧
      readOutWords ms'.mem prog.outWords = res.outWords ∧
      readEffects ms'.mem res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound prog).eval sizeParam) := by
  let s0 := initRv64ForIR prog inp entropyTape seedOpstTape
  have hs0pc : s0.pc = CODE_BASE := by cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hs0code : s0.code = loadWords CODE_BASE (compileIRToRv64 prog) := by cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hs0cost : s0.cost = CostVec.zero := by cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hs0mem : s0.mem = initMemWords IN_BASE inp.inWords := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hcodeAll : CodeContains s0.code s0.pc (compileIRToRv64 prog) := by
    rw [hs0code, hs0pc]
    exact codeContains_loadWords CODE_BASE _ (by unfold MAX_CODE_WORDS at hcodeLen; omega)
  have hcodeFull : CodeContains s0.code s0.pc (compilePrologue ++ (compileStmt prog.mode prog.body ++ compileEpilogue)) := by
    simpa [compileIRToRv64, List.append_assoc] using hcodeAll
  have hcodePro := codeContains_left hcodeFull
  have hcodeMid := codeContains_right hcodeFull
  have hcodeBody := codeContains_left hcodeMid
  have hcodeEpi := codeContains_right hcodeMid
  have hx1  : s0.getReg .x1 = HALT_ADDR := by cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, initPureRegsAt, initMachineRegsAt, standardFrame, MachineState.getReg]
  have hx10 : s0.getReg .x10 = IN_BASE := by cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, initPureRegsAt, initMachineRegsAt, standardFrame, MachineState.getReg]
  have hx11 : s0.getReg .x11 = inp.arg0 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg, harg0]
  have hx12 : s0.getReg .x12 = inp.arg1 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx13 : s0.getReg .x13 = inp.arg2 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx14 : s0.getReg .x14 = inp.arg3 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx15 : s0.getReg .x15 = inp.arg4 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx16 : s0.getReg .x16 = OUT_BASE := by cases hpm : prog.mode <;> simp [s0, initRv64ForIR, hpm, initPureStateAtFrame, initMachineStateAtFrame, initPureRegsAt, initMachineRegsAt, standardFrame, MachineState.getReg]
  obtain ⟨msP, hrPro, hpcPro, hcPro, _, hcostPro, hrelPro⟩ :=
    compilePrologue_simulates s0 inp hcodePro hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hs0mem hlenIn
  have hbodyLen : (compileStmt prog.mode prog.body).length ≤ MAX_CODE_WORDS := by
    simp only [compileIRToRv64, List.length_append] at hcodeLen; omega
  have halignP : msP.pc.toNat % 4 = 0 := by
    rw [hpcPro, hs0pc]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 CODE_BASE (by decide) _)
  have hsimBody := compileStmt_simulates prog.mode prog.body hwf.1 hbodyLen
    (initIRState inp) msP halignP (by rw [hcPro, hpcPro]; exact hcodeBody) hrelPro
  unfold evalIRProgObs at heval; dsimp only at heval
  cases hstmt : evalIRStmtObs prog.mode prog.body (initIRState inp) with
  | fault => simp [hstmt] at heval
  | halted ret o =>
      simp only [hstmt, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨stB, ms', rvEvts, hrB, _, _, ⟨hpcH, hregH, houtH, heffH, heffBnd⟩, hobsH, hcostH⟩ :=
        hsimBody.2 ret o hstmt
      have hrunObs := stepNRv64Obs_trans hrPro hrB
      have hrunStepN : stepN (21 + stB) s0 = some ms' := by
        have her := stepNRv64Obs_erases_to_stepN (21 + stB) s0
        rw [hrunObs] at her; exact her.symm
      refine ⟨21 + stB, ms', rvEvts, by simpa using hrunObs, hrunStepN, hpcH, hregH,
        readOutWords_eq_readIROutWords ms'.mem ret.state prog.outWords
          (fun k hk => houtH k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readEffects_eq_irEffects ms'.mem ret.state.effects heffH,
        heffBnd, hobsH, ?_⟩
      rw [irRv64CostBound_eval, progRv64CostVec]
      rw [hcostPro, hs0cost, CostVec.zero_add] at hcostH
      exact CostVec.le_trans hcostH (CostVec.le_add_right _ _)
  | cont irC o =>
      simp only [hstmt, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨stB, msB, rvEvts, hrB, hpcB, hcB, _, hrelB, hobsB, hcostB⟩ := hsimBody.1 irC o hstmt
      obtain ⟨msE, hrE, ⟨hpcH, hregH, houtH, heffH, heffBnd⟩, hcostE⟩ :=
        compileEpilogue_simulates prog.mode irC msB (by rw [hcB, hcPro, hpcB, hpcPro]; exact hcodeEpi) hrelB
      have hrunObs := stepNRv64Obs_trans (stepNRv64Obs_trans hrPro hrB) hrE
      have hrunStepN : stepN (21 + stB + 4) s0 = some msE := by
        have her := stepNRv64Obs_erases_to_stepN (21 + stB + 4) s0
        rw [hrunObs] at her; exact her.symm
      refine ⟨21 + stB + 4, msE, rvEvts, by simpa using hrunObs, hrunStepN, hpcH, hregH,
        readOutWords_eq_readIROutWords msE.mem irC prog.outWords
          (fun k hk => houtH k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readEffects_eq_irEffects msE.mem irC.effects heffH,
        heffBnd, hobsB, ?_⟩
      rw [irRv64CostBound_eval, progRv64CostVec, hcostE]
      rw [hcostPro, hs0cost, CostVec.zero_add] at hcostB
      exact CostVec.add_le_add hcostB (CostVec.le_refl _)

/-- Unobserved corollary: `compileIRToRv64_simulates` directly from `evalIRProg prog inp = some res`
    via `WrelaIR.eraseIRObs_prog`! -/
theorem compileIRToRv64_simulates_unobs (prog : IRProg) (hwf : prog.wf)
    (hcodeLen : (compileIRToRv64 prog).length ≤ MAX_CODE_WORDS)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    (harg0 : inp.arg0 = BitVec.ofNat 64 inp.inWords.length)
    {res : IRResult} (heval : evalIRProg prog inp = some res)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) (sizeParam : Nat) :
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs prog inp = some (res, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR prog inp entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR prog inp entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      (match prog.mode with
       | .pure    => ms'.getReg .x10 = res.reply
       | .machine => ms'.getReg .x10 = res.status ∧ ms'.getReg .x11 = res.reply ∧
                     ms'.getReg .x12 = BitVec.ofNat 64 res.effects.length) ∧
      readOutWords ms'.mem prog.outWords = res.outWords ∧
      readEffects ms'.mem res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound prog).eval sizeParam) := by
  have her := eraseIRObs_prog prog inp
  rw [heval] at her
  cases hobs : evalIRProgObs prog inp with
  | none => rw [hobs] at her; cases her
  | some p =>
      obtain ⟨res', irObs⟩ := p
      rw [hobs] at her
      simp only [Option.map_some, Option.some.injEq] at her
      subst her
      obtain ⟨steps, ms', rvEvts, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        compileIRToRv64_simulates prog hwf hcodeLen inp hlenIn harg0 hobs entropyTape seedOpstTape sizeParam
      exact ⟨steps, ms', rvEvts, irObs, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Execute the 4-instruction canonical fallback epilogue (`canon = true`). -/
private theorem compileEpilogueCanon_simulates (mode : IRMode) (ir : IRState) (ms : MachineState)
    (hcode : CodeContains ms.code ms.pc (compileEpilogueAbi true mode)) (hrel : RelState ir ms) :
    ∃ msE,
      stepNRv64Obs 4 ms = some (msE, []) ∧
      RelHaltedAbi true mode { status := 0#64, reply := 0#64, state := ir } msE ∧
      msE.cost = ms.cost + { alu := 3, branch := 1 } := by
  cases mode with
  | pure =>
      unfold compileEpilogueAbi at hcode
      have hf0 := codeContains_head hcode; have ht1 := codeContains_tail hcode
      have hf1 := codeContains_head ht1;   have ht2 := codeContains_tail ht1
      have hf2 := codeContains_head ht2;   have ht3 := codeContains_tail ht2
      have hf3 := codeContains_head ht3
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu (by decide) (step_ADDI ms .x10 .x0 0#12 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu (by decide) (step_ADDI s1 .x11 .x0 1#12 hf1') (stepObsEvents_of_encode hf1' trivial)
      have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
      obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
        obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2') (stepObsEvents_of_encode hf2' trivial)
      have hx1 : s3.getReg .x1 = HALT_ADDR := by
        simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
                   show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
      have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
      have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
      have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
      have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4
      refine ⟨_, by simpa using hrun, ?_,
        by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1]; cases ms.cost; simp only [costVec_add_mk]⟩
      refine ⟨by simp [hx1]; decide,
        ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10], by simp [hrg3 .x11, hrg2 .x11]⟩,
        fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
        fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩
  | machine =>
      unfold compileEpilogueAbi at hcode
      have hf0 := codeContains_head hcode; have ht1 := codeContains_tail hcode
      have hf1 := codeContains_head ht1;   have ht2 := codeContains_tail ht1
      have hf2 := codeContains_head ht2;   have ht3 := codeContains_tail ht2
      have hf3 := codeContains_head ht3
      obtain ⟨s1, hr1, hp1, hc1, hm1, hre1, hco1, hrg1⟩ :=
        obs_step_alu (by decide) (step_ADDI ms .x10 .x0 1#12 hf0) (stepObsEvents_of_encode hf0 trivial)
      have hf1' := fetch_eq hc1 hp1 hf1
      obtain ⟨s2, hr2, hp2, hc2, hm2, hre2, hco2, hrg2⟩ :=
        obs_step_alu (by decide) (step_ADDI s1 .x11 .x0 0#12 hf1') (stepObsEvents_of_encode hf1' trivial)
      have hf2' := fetch_eq (hc2.trans hc1) (by rw [hp2, hp1]) hf2
      obtain ⟨s3, hr3, hp3, hc3, hm3, hre3, hco3, hrg3⟩ :=
        obs_step_alu (by decide) (step_ADDI s2 .x12 regEffCount 0#12 hf2') (stepObsEvents_of_encode hf2' trivial)
      have hx1 : s3.getReg .x1 = HALT_ADDR := by
        simp only [hrg3, hrg2, hrg1, show Reg.x1 ≠ .x12 by decide, show Reg.x1 ≠ .x11 by decide,
                   show Reg.x1 ≠ .x10 by decide, ↓reduceIte, hrel.x1_halt]
      have hf3' : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hc3, hc2, hc1, hp3, hp2, hp1]; exact hf3
      have hst4 := step_JALR s3 .x0 .x1 0#12 hf3' (by rw [hx1]; decide)
      have hr4 := stepNRv64Obs_one hst4 (stepObsEvents_of_encode hf3' trivial)
      have hrun := stepNRv64Obs_trans (stepNRv64Obs_trans (stepNRv64Obs_trans hr1 hr2) hr3) hr4
      refine ⟨_, by simpa using hrun, ?_,
        by simp only [MachineState.cost_addCost, MachineState.cost_setPC, hco3, hco2, hco1]; cases ms.cost; simp only [costVec_add_mk]⟩
      refine ⟨by simp [hx1]; decide,
        ⟨by simp [hrg3 .x10, hrg2 .x10, hrg1 .x10],
         by simp [hrg3 .x11, hrg2 .x11],
         by simp only [MachineState.getReg_addCost, MachineState.getReg_setPC,
                       hrg3, hrg2, hrg1, show regEffCount ≠ .x11 by decide,
                       show regEffCount ≠ .x10 by decide, ↓reduceIte, add_zero_imm12, hrel.x17_effCnt]⟩,
        fun k hk => by simp [hm3, hm2, hm1, hrel.out_mem_eq k hk],
        fun k hk => by simp [hm3, hm2, hm1, hrel.effects_eq k hk], hrel.eff_bound⟩

/-- Build an initial RV64 `MachineState` for a canonical-ABI compiled IR program. -/
noncomputable def initRv64ForIRCanon (prog : IRProg) (inp : IRInput)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  match prog.mode with
  | .pure =>
      initPureStateAtFrame standardFrame (compileIRToRv64Canon prog)
        { arrays := [inp.inWords], scalars := [inp.arg1, inp.arg2, inp.arg3, inp.arg4] }
        entropyTape seedOpstTape
  | .machine =>
      initMachineStateAtFrame standardFrame (compileIRToRv64Canon prog)
        inp.inWords inp.arg1 inp.arg2 inp.arg3 inp.arg4 entropyTape seedOpstTape

/-- **CANONICAL-ABI GENERIC LOWERING SIMULATION THEOREM (`compileIRToRv64Canon_simulates`)**:
    Identical to `compileIRToRv64_simulates`, but lowering directly to the exact
    `WrelaCore.Core.Canonical.TotalCorrectRv64` return register convention (`x11 = 0` ok for
    pure; `x10 = 0` ok / `1` reject for machines)! -/
theorem compileIRToRv64Canon_simulates (prog : IRProg) (hwf : prog.wf)
    (hcodeLen : (compileIRToRv64Canon prog).length ≤ MAX_CODE_WORDS)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    (harg0 : inp.arg0 = BitVec.ofNat 64 inp.inWords.length)
    {res : IRResult} {irObs : IRObs}
    (heval : evalIRProgObs prog inp = some (res, irObs))
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) (sizeParam : Nat) :
    ∃ steps ms' rvEvts,
      stepNRv64Obs steps (initRv64ForIRCanon prog inp entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIRCanon prog inp entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      (match prog.mode with
       | .pure    => ms'.getReg .x10 = res.reply ∧
                     ms'.getReg .x11 = (if res.status == 1#64 then 0#64 else 1#64)
       | .machine => ms'.getReg .x10 = (if res.status == 1#64 then 0#64 else 1#64) ∧
                     ms'.getReg .x11 = res.reply ∧
                     ms'.getReg .x12 = BitVec.ofNat 64 res.effects.length) ∧
      readOutWords ms'.mem prog.outWords = res.outWords ∧
      readEffects ms'.mem res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CanonCostBound prog).eval sizeParam) := by
  let s0 := initRv64ForIRCanon prog inp entropyTape seedOpstTape
  have hs0pc : s0.pc = CODE_BASE := by cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hs0code : s0.code = loadWords CODE_BASE (compileIRToRv64Canon prog) := by cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hs0cost : s0.cost = CostVec.zero := by cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hs0mem : s0.mem = initMemWords IN_BASE inp.inWords := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, standardFrame]
  have hcodeAll : CodeContains s0.code s0.pc (compileIRToRv64Canon prog) := by
    rw [hs0code, hs0pc]
    exact codeContains_loadWords CODE_BASE _ (by unfold MAX_CODE_WORDS at hcodeLen; omega)
  have hcodeFull : CodeContains s0.code s0.pc (compilePrologue ++ (compileStmtCanon prog.mode prog.body ++ compileEpilogueAbi true prog.mode)) := by
    simpa [compileIRToRv64Canon, List.append_assoc] using hcodeAll
  have hcodePro := codeContains_left hcodeFull
  have hcodeMid := codeContains_right hcodeFull
  have hcodeBody := codeContains_left hcodeMid
  have hcodeEpi := codeContains_right hcodeMid
  have hx1  : s0.getReg .x1 = HALT_ADDR := by cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, initPureRegsAt, initMachineRegsAt, standardFrame, MachineState.getReg]
  have hx10 : s0.getReg .x10 = IN_BASE := by cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, initPureRegsAt, initMachineRegsAt, standardFrame, MachineState.getReg]
  have hx11 : s0.getReg .x11 = inp.arg0 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg, harg0]
  have hx12 : s0.getReg .x12 = inp.arg1 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx13 : s0.getReg .x13 = inp.arg2 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx14 : s0.getReg .x14 = inp.arg3 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx15 : s0.getReg .x15 = inp.arg4 := by
    cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame,
      initPureRegsAt, initMachineRegsAt, pureMetaArgs, standardFrame, MachineState.getReg]
  have hx16 : s0.getReg .x16 = OUT_BASE := by cases hpm : prog.mode <;> simp [s0, initRv64ForIRCanon, hpm, initPureStateAtFrame, initMachineStateAtFrame, initPureRegsAt, initMachineRegsAt, standardFrame, MachineState.getReg]
  obtain ⟨msP, hrPro, hpcPro, hcPro, _, hcostPro, hrelPro⟩ :=
    compilePrologue_simulates s0 inp hcodePro hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hs0mem hlenIn
  have hbodyLen : (compileStmtCanon prog.mode prog.body).length ≤ MAX_CODE_WORDS := by
    simp only [compileIRToRv64Canon, List.length_append] at hcodeLen; omega
  have halignP : msP.pc.toNat % 4 = 0 := by
    rw [hpcPro, hs0pc]; exact (isAlignedPC_eq_true _).mp (pc_align_add_mul4 CODE_BASE (by decide) _)
  have hsimBody := compileStmtAbi_simulates true prog.mode prog.body hwf.1 hbodyLen
    (initIRState inp) msP halignP (by rw [hcPro, hpcPro]; exact hcodeBody) hrelPro
  unfold evalIRProgObs at heval; dsimp only at heval
  cases hstmt : evalIRStmtObs prog.mode prog.body (initIRState inp) with
  | fault => simp [hstmt] at heval
  | halted ret o =>
      simp only [hstmt, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨stB, ms', rvEvts, hrB, _, _, ⟨hpcH, hregH, houtH, heffH, heffBnd⟩, hobsH, hcostH⟩ :=
        hsimBody.2 ret o hstmt
      have hrunObs := stepNRv64Obs_trans hrPro hrB
      have hrunStepN : stepN (21 + stB) s0 = some ms' := by
        have her := stepNRv64Obs_erases_to_stepN (21 + stB) s0
        rw [hrunObs] at her; exact her.symm
      refine ⟨21 + stB, ms', rvEvts, by simpa using hrunObs, hrunStepN, hpcH, hregH,
        readOutWords_eq_readIROutWords ms'.mem ret.state prog.outWords
          (fun k hk => houtH k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readEffects_eq_irEffects ms'.mem ret.state.effects heffH,
        heffBnd, hobsH, ?_⟩
      rw [irRv64CanonCostBound_eval, progRv64CanonCostVec]
      rw [hcostPro, hs0cost, CostVec.zero_add] at hcostH
      exact CostVec.le_trans hcostH (CostVec.le_add_right _ _)
  | cont irC o =>
      simp only [hstmt, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      obtain ⟨stB, msB, rvEvts, hrB, hpcB, hcB, _, hrelB, hobsB, hcostB⟩ := hsimBody.1 irC o hstmt
      obtain ⟨msE, hrE, ⟨hpcH, hregH, houtH, heffH, heffBnd⟩, hcostE⟩ :=
        compileEpilogueCanon_simulates prog.mode irC msB (by rw [hcB, hcPro, hpcB, hpcPro]; exact hcodeEpi) hrelB
      have hrunObs := stepNRv64Obs_trans (stepNRv64Obs_trans hrPro hrB) hrE
      have hrunStepN : stepN (21 + stB + 4) s0 = some msE := by
        have her := stepNRv64Obs_erases_to_stepN (21 + stB + 4) s0
        rw [hrunObs] at her; exact her.symm
      refine ⟨21 + stB + 4, msE, rvEvts, by simpa using hrunObs, hrunStepN, hpcH, hregH,
        readOutWords_eq_readIROutWords msE.mem irC prog.outWords
          (fun k hk => houtH k (Nat.lt_of_lt_of_le hk hwf.2.1)),
        readEffects_eq_irEffects msE.mem irC.effects heffH,
        heffBnd, hobsB, ?_⟩
      rw [irRv64CanonCostBound_eval, progRv64CanonCostVec, hcostE]
      rw [hcostPro, hs0cost, CostVec.zero_add] at hcostB
      exact CostVec.add_le_add hcostB (CostVec.le_refl _)

theorem compileIRToRv64Canon_simulates_unobs (prog : IRProg) (hwf : prog.wf)
    (hcodeLen : (compileIRToRv64Canon prog).length ≤ MAX_CODE_WORDS)
    (inp : IRInput) (hlenIn : inp.inWords.length ≤ MAX_ARRAY_LEN)
    (harg0 : inp.arg0 = BitVec.ofNat 64 inp.inWords.length)
    {res : IRResult} (heval : evalIRProg prog inp = some res)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) (sizeParam : Nat) :
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs prog inp = some (res, irObs) ∧
      stepNRv64Obs steps (initRv64ForIRCanon prog inp entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIRCanon prog inp entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      (match prog.mode with
       | .pure    => ms'.getReg .x10 = res.reply ∧
                     ms'.getReg .x11 = (if res.status == 1#64 then 0#64 else 1#64)
       | .machine => ms'.getReg .x10 = (if res.status == 1#64 then 0#64 else 1#64) ∧
                     ms'.getReg .x11 = res.reply ∧
                     ms'.getReg .x12 = BitVec.ofNat 64 res.effects.length) ∧
      readOutWords ms'.mem prog.outWords = res.outWords ∧
      readEffects ms'.mem res.effects.length = res.effects ∧
      res.effects.length ≤ MAX_EFFECTS ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CanonCostBound prog).eval sizeParam) := by
  have her := eraseIRObs_prog prog inp
  rw [heval] at her
  cases hobs : evalIRProgObs prog inp with
  | none => rw [hobs] at her; cases her
  | some p =>
      obtain ⟨res', irObs⟩ := p
      rw [hobs] at her
      simp only [Option.map_some, Option.some.injEq] at her
      subst her
      obtain ⟨steps, ms', rvEvts, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        compileIRToRv64Canon_simulates prog hwf hcodeLen inp hlenIn harg0 hobs entropyTape seedOpstTape sizeParam
      exact ⟨steps, ms', rvEvts, irObs, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ============================================================================
    9. Generic `Refines` Bridge from Compiled RV64 Binaries to IR Contracts
    ============================================================================ -/

/-- Generic RV64 machine `TransitionContract` for a compiled RV64 binary `words`
    executing at `standardFrame` under universal Zkr entropy quantification and `bound`. -/
def rv64MachineContract {I E : Type}
    (words : List InstWord) (outWords : Nat) (bound : CostBound)
    (initP invP : List U64 → Prop) (domP accP : List U64 → I → Prop)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E) :
    TransitionContract (List U64) I U64 E EffectRecord where
  init   := initP
  inv    := invP
  dom    := domP
  accept := accP
  step   := fun st inp st' out effs =>
    let (cmd, a0, a1, a2) := encodeIn inp
    ∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps ms',
        stepN steps (initMachineStateAtFrame standardFrame words st cmd a0 a1 a2 entropyTape seedOpstTape) = some ms' ∧
        ms'.pc = HALT_ADDR ∧
        ms'.cost.le (bound.eval outWords) ∧
        (ms'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        st' = readOutWords ms'.mem outWords ∧
        out = decodeOut (ms'.getReg .x10) (ms'.getReg .x11) ∧
        effs = readEffects ms'.mem (ms'.getReg .x12).toNat

/-- Generic lowering refinement lemma: ANY compiled machine `IRProg` refines its IR-level
    `TransitionContract` via `Refines Eq`! Composes immediately with `WrelaIRSpecLib` via
    `Refines.trans`! -/
theorem rv64MachineContract_refines_ir {I E : Type}
    (prog : IRProg) (hmode : prog.mode = .machine) (hwf : prog.wf)
    (hcodeLen : (compileIRToRv64 prog).length ≤ MAX_CODE_WORDS)
    (initP invP : List U64 → Prop) (domP accP : List U64 → I → Prop)
    (hinvLen : ∀ st, invP st → st.length ≤ MAX_ARRAY_LEN)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E)
    (irContract : TransitionContract (List U64) I U64 E EffectRecord)
    (hinit : irContract.init = initP) (_hinv : irContract.inv = invP)
    (hdom : irContract.dom = domP) (hacc : irContract.accept = accP)
    (hstepIR : ∀ st inp, invP st → domP st inp →
      let (cmd, a0, a1, a2) := encodeIn inp
      ∃ res, evalIRProg prog (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
        irContract.step st inp res.outWords (decodeOut res.status res.reply) res.effects) :
    Refines Eq
      (rv64MachineContract (compileIRToRv64 prog) prog.outWords (irRv64CostBound prog)
        initP invP domP accP encodeIn decodeOut)
      irContract where
  init_sim := fun sc hi => ⟨sc, hinit ▸ hi, rfl⟩
  dom_preserve := fun _ _ _ heq _ _ hd => by subst heq; exact hdom ▸ hd
  accept_preserve := fun _ _ _ heq _ _ _ => by subst heq; simp only [rv64MachineContract, hacc]
  step_sim := fun sc sa inp sc' out effs heq hcInv _ hsDom hstep => by
    subst heq
    have hdom' : domP sc inp := hdom ▸ hsDom
    rcases hargs : encodeIn inp with ⟨cmd, a0, a1, a2⟩
    have hstepIR' := hstepIR sc inp hcInv hdom'
    unfold rv64MachineContract at hstep
    dsimp only at hstepIR' hstep
    rw [hargs] at hstepIR' hstep
    dsimp only at hstepIR' hstep
    obtain ⟨res, heval, hirStep⟩ := hstepIR'
    obtain ⟨st1, ms1, _, _, _, _, hr1, hpc1, hreg1, hout1, heff1, heffBnd1, _, _⟩ :=
      compileIRToRv64_simulates_unobs prog hwf hcodeLen (IRInput.ofMachine sc cmd a0 a1 a2)
        (by simp [IRInput.ofMachine]; exact hinvLen sc hcInv) rfl heval (fun _ => 0#64) (fun _ => .es16) prog.outWords
    obtain ⟨st2, ms2, hr2, hpc2, _, _, hsc', hout', heffs'⟩ := hstep (fun _ => 0#64) (fun _ => .es16)
    have hinitEq : initRv64ForIR prog (IRInput.ofMachine sc cmd a0 a1 a2) (fun _ => 0#64) (fun _ => .es16) =
        initMachineStateAtFrame standardFrame (compileIRToRv64 prog) sc cmd a0 a1 a2 (fun _ => 0#64) (fun _ => .es16) := by
      simp [initRv64ForIR, hmode, IRInput.ofMachine]
    rw [hinitEq] at hr1
    -- Both `ms1` and `ms2` reached `HALT_ADDR`, where `step` returns `none`, so `ms1 = ms2`!
    have hhaltNone : ∀ s, s.pc = HALT_ADDR → s.code = loadWords CODE_BASE (compileIRToRv64 prog) → step s = none := by
      intro s hpc hcd; unfold step
      have hnone : loadWords CODE_BASE (compileIRToRv64 prog) HALT_ADDR = none := by
        unfold loadWords CODE_BASE HALT_ADDR
        have hdiff : (0x80001000#64 - 0x80000000#64 : Word).toNat = 4096 := by decide
        rw [hdiff]; unfold MAX_CODE_WORDS at hcodeLen
        have hge : (compileIRToRv64 prog).length ≤ 4096 / 4 := by omega
        simp [List.getElem?_eq_none hge]
      rw [hcd, hpc, hnone]
    have hcode1 : ms1.code = loadWords CODE_BASE (compileIRToRv64 prog) := by
      have := stepN_code hr1; simpa [initMachineStateAtFrame, standardFrame] using this
    have hcode2 : ms2.code = loadWords CODE_BASE (compileIRToRv64 prog) := by
      have := stepN_code hr2; simpa [initMachineStateAtFrame, standardFrame] using this
    have hmsEq : ms2 = ms1 := by
      by_cases hlt : st1 < st2
      · exfalso
        have ⟨k, hk⟩ : ∃ k, st2 = st1 + (k + 1) := ⟨st2 - st1 - 1, by omega⟩
        rw [hk, stepN_add, hr1] at hr2
        simp only [Option.bind_some, stepN, hhaltNone ms1 hpc1 hcode1] at hr2
        cases hr2
      · by_cases hgt : st2 < st1
        · exfalso
          have ⟨k, hk⟩ : ∃ k, st1 = st2 + (k + 1) := ⟨st1 - st2 - 1, by omega⟩
          rw [hk, stepN_add, hr2] at hr1
          simp only [Option.bind_some, stepN, hhaltNone ms2 hpc2 hcode2] at hr1
          cases hr1
        · have heq : st1 = st2 := by omega
          subst heq
          exact Option.some.inj (hr2.symm.trans hr1)
    subst hmsEq
    rw [hmode] at hreg1
    obtain ⟨hx10, hx11, hx12⟩ := hreg1
    have hx12nat : (ms2.getReg .x12).toNat = res.effects.length := by
      rw [hx12]; exact bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at heffBnd1; omega)
    rw [hsc', hout1, hout', hx10, hx11, heffs', hx12nat, heff1]
    exact ⟨res.outWords, hirStep, rfl⟩

/-! ============================================================================
    10. Instantiated Concrete End-to-End RV64IM Proofs for ALL FOUR Programs
    ============================================================================ -/

/-- Compiled RV64IM binaries for all 4 shared `WrelaIR` programs. -/
noncomputable def rv64SearchArgminWords  : List InstWord := compileIRToRv64 searchArgminIR
noncomputable def rv64FundedLedgerWords  : List InstWord := compileIRToRv64 fundedLedgerIR
noncomputable def rv64SeatsBitsetWords   : List InstWord := compileIRToRv64 seatsBitsetIR
noncomputable def rv64SeatsSortedSetWords : List InstWord := compileIRToRv64 seatsSortedSetIR

theorem rv64SearchArgminWords_headroom  : rv64SearchArgminWords.length  ≤ 510 := by
  unfold rv64SearchArgminWords; rw [compileIRToRv64_length]; decide
theorem rv64FundedLedgerWords_headroom  : rv64FundedLedgerWords.length  ≤ 510 := by
  unfold rv64FundedLedgerWords; rw [compileIRToRv64_length]; decide
theorem rv64SeatsBitsetWords_headroom   : rv64SeatsBitsetWords.length   ≤ 510 := by
  unfold rv64SeatsBitsetWords; rw [compileIRToRv64_length]; decide
theorem rv64SeatsSortedSetWords_headroom : rv64SeatsSortedSetWords.length ≤ 510 := by
  unfold rv64SeatsSortedSetWords; rw [compileIRToRv64_length]; decide

/-- **End-to-End RV64IM Theorem #1 (`rv64_search_argmin_correct`)**:
    Instantiates `compileIRToRv64_simulates_unobs` + `searchArgminIR_correct` in ~10 lines!
    Proves universal Zkr entropy independence, `HALT_ADDR` termination, exact smallest-index
    argmin in `x10`, exact observation preservation, and certified RV64IM `CostBound`. -/
theorem rv64_search_argmin_correct
    (xs : List U64) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs searchArgminIR (IRInput.ofPureArray xs) =
        some ({ status := 1#64, reply := ms'.getReg .x10, outWords := [], effects := [] }, irObs) ∧
      stepNRv64Obs steps (initPureState rv64SearchArgminWords { arrays := [xs], scalars := [0#64, 0#64, 0#64, 0#64] }
        entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initPureState rv64SearchArgminWords { arrays := [xs], scalars := [0#64, 0#64, 0#64, 0#64] }
        entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      IsArgminSmallest xs (ms'.getReg .x10) ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound searchArgminIR).eval xs.length) := by
  obtain ⟨res, heval, hst, heff, harg⟩ := searchArgminIR_correct xs h1len hmax
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hrObs, hrN, hpc, hx10, hout, _, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs searchArgminIR searchArgminIR_wf
      (by have := rv64SearchArgminWords_headroom; unfold rv64SearchArgminWords at this; unfold MAX_CODE_WORDS; omega)
      (IRInput.ofPureArray xs) hmax rfl heval entropyTape seedOpstTape xs.length
  have hresEq : res = { status := 1#64, reply := ms'.getReg .x10, outWords := [], effects := [] } := by
    cases res; simp only [IRResult.mk.injEq] at *; exact ⟨hst, hx10.symm, by simpa [readOutWords, readOutWordsAt, searchArgminIR] using hout.symm, heff⟩
  exact ⟨steps, ms', rvEvts, irObs, hresEq ▸ hobs, hrObs, hrN, hpc, hx10 ▸ harg, hproj, hcost⟩

/-- **End-to-End RV64IM Theorem #2 (`rv64_funded_ledger_correct`)**:
    Composes `rv64MachineContract_refines_ir` with `fundedLedgerIR_refines_ledgerAbs` via
    `Refines.trans` AND proves universal-entropy RV64 execution, exact `Int` conservation,
    closed framing, audit effect emission, observation preservation, and `CostBound`! -/
noncomputable def rv64FundedLedgerContract :
    TransitionContract (List U64) LedgerInput U64 LedgerErr EffectRecord :=
  rv64MachineContract rv64FundedLedgerWords LEDGER_ACCOUNTS (irRv64CostBound fundedLedgerIR)
    (fun st => st = ledgerInitState) (fun st => st.length = LEDGER_ACCOUNTS)
    (fun _ _ => True) ledgerAccept
    (fun inp => (0#64, inp.src, inp.dst, inp.amt)) decodeLedgerOutcome

theorem rv64_funded_ledger_refines_abs :
    Refines (relCompInv fundedLedgerContract.inv Eq Eq)
      rv64FundedLedgerContract ledgerAbstractContract :=
  Refines.trans fundedLedgerIR_refines_ledgerAbs.1.1
    (rv64MachineContract_refines_ir fundedLedgerIR rfl fundedLedgerIR_wf
      (by have := rv64FundedLedgerWords_headroom; unfold rv64FundedLedgerWords at this; unfold MAX_CODE_WORDS; omega)
      _ _ _ _ (fun st h => by rw [h]; decide) _ _ fundedLedgerContract rfl rfl rfl rfl
      (fun st inp hinv _ => by
        obtain ⟨res, heval, _⟩ := fundedLedgerIR_eval_spec st hinv inp
        exact ⟨res, heval, res, heval, rfl, rfl, rfl⟩))
    fundedLedgerIR_refines_ledgerAbs.2

theorem rv64_funded_ledger_correct
    (st : List U64) (hinv : st.length = LEDGER_ACCOUNTS) (inp : LedgerInput)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs fundedLedgerIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) =
        some ({ status := ms'.getReg .x10, reply := ms'.getReg .x11,
                outWords := readOutWords ms'.mem LEDGER_ACCOUNTS,
                effects := readEffects ms'.mem (ms'.getReg .x12).toNat }, irObs) ∧
      stepNRv64Obs steps (initMachineState rv64FundedLedgerWords st 0#64 inp.src inp.dst inp.amt
        entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initMachineState rv64FundedLedgerWords st 0#64 inp.src inp.dst inp.amt
        entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      (ms'.getReg .x12).toNat ≤ 1 ∧
      ledgerAbstractContract.step st inp
        (readOutWords ms'.mem LEDGER_ACCOUNTS)
        (decodeLedgerOutcome (ms'.getReg .x10) (ms'.getReg .x11))
        (readEffects ms'.mem (ms'.getReg .x12).toNat) ∧
      ledgerSumInt (readOutWords ms'.mem LEDGER_ACCOUNTS) = ledgerSumInt st ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound fundedLedgerIR).eval LEDGER_ACCOUNTS) := by
  obtain ⟨res, heval, hstepA⟩ := fundedLedgerIR_eval_spec st hinv inp
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hrObs, hrN, hpc, ⟨hx10, hx11, hx12⟩, hout, heff, heffBnd, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs fundedLedgerIR fundedLedgerIR_wf
      (by have := rv64FundedLedgerWords_headroom; unfold rv64FundedLedgerWords at this; unfold MAX_CODE_WORDS; omega)
      (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) (by simp [IRInput.ofMachine, hinv, LEDGER_ACCOUNTS, MAX_ARRAY_LEN]) rfl heval
      entropyTape seedOpstTape LEDGER_ACCOUNTS
  have hout' : readOutWords ms'.mem LEDGER_ACCOUNTS = res.outWords := hout
  have hx12n : (ms'.getReg .x12).toNat = res.effects.length := by
    rw [hx12]; exact bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at heffBnd; omega)
  have hresEq : res =
      { status := ms'.getReg .x10, reply := ms'.getReg .x11,
        outWords := readOutWords ms'.mem LEDGER_ACCOUNTS,
        effects := readEffects ms'.mem (ms'.getReg .x12).toNat } := by
    cases res; simp only [IRResult.mk.injEq] at *
    exact ⟨hx10.symm, hx11.symm, hout'.symm, by rw [hx12n, heff]⟩
  have heffLe1 : res.effects.length ≤ 1 := by
    rcases hstepA.2 with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, he⟩ <;> simp [he]
  have hcons := ledgerAbstractContract_conserves st inp res.outWords
    (decodeLedgerOutcome res.status res.reply) res.effects hinv trivial hstepA
  exact ⟨steps, ms', rvEvts, irObs, hresEq ▸ hobs, hrObs, hrN, hpc, hx12n ▸ heffLe1,
    by rw [hout', hx10, hx11, hx12n, heff]; exact hstepA,
    by rw [hout']; exact hcons, hproj, hcost⟩

/-- **End-to-End RV64IM Theorem #3 (`rv64_seats_bitset_correct`)**:
    Composes `rv64MachineContract_refines_ir` with `seatsBitsetIR_refines_seatsAbs` via
    `Refines.trans`! -/
noncomputable def rv64SeatsBitsetContract :
    TransitionContract (List U64) SeatsInput U64 SeatsErr EffectRecord :=
  rv64MachineContract rv64SeatsBitsetWords 1 (irRv64CostBound seatsBitsetIR)
    (fun st => st = [0#64]) (fun st => st.length = 1) (fun _ _ => True)
    seatsBitsetContract.accept SeatsInput.toCmdArgs decodeSeatsOutcome

theorem rv64_seats_bitset_refines_abs :
    Refines (relCompInv seatsBitsetContract.inv Eq R_bitset)
      rv64SeatsBitsetContract seatsAbstractContract :=
  Refines.trans seatsBitsetIR_refines_seatsAbs.1.1
    (rv64MachineContract_refines_ir seatsBitsetIR rfl seatsBitsetIR_wf
      (by have := rv64SeatsBitsetWords_headroom; unfold rv64SeatsBitsetWords at this; unfold MAX_CODE_WORDS; omega)
      _ _ _ _ (fun st h => by rw [h]; decide) _ _ seatsBitsetContract rfl rfl rfl rfl
      (fun st inp hinv _ => by
        cases st with
        | nil => cases hinv
        | cons mask rest =>
            cases rest with
            | cons _ _ => cases hinv
            | nil =>
                obtain ⟨res, heval, _, _⟩ := seatsBitsetIR_eval_spec mask inp
                exact ⟨res, heval, res, heval, rfl, rfl, rfl⟩))
    seatsBitsetIR_refines_seatsAbs.2

theorem rv64_seats_bitset_correct
    (mask : U64) (inp : SeatsInput)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs seatsBitsetIR (IRInput.ofMachine [mask] cmd a0 a1 a2) =
        some ({ status := ms'.getReg .x10, reply := ms'.getReg .x11,
                outWords := readOutWords ms'.mem 1,
                effects := readEffects ms'.mem (ms'.getReg .x12).toNat }, irObs) ∧
      stepNRv64Obs steps (initMachineState rv64SeatsBitsetWords [mask] cmd a0 a1 a2
        entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initMachineState rv64SeatsBitsetWords [mask] cmd a0 a1 a2
        entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      seatsAbstractContract.step (bitsetDenotes mask) inp
        (bitsetDenotes ((readOutWords ms'.mem 1).getD 0 0#64))
        (decodeSeatsOutcome (ms'.getReg .x10) (ms'.getReg .x11))
        (readEffects ms'.mem (ms'.getReg .x12).toNat) ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound seatsBitsetIR).eval 1) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hspec := seatsBitsetIR_eval_spec mask inp
  dsimp only at hspec
  rw [hargs] at hspec
  dsimp only at hspec
  obtain ⟨res, heval, hstepA, _⟩ := hspec
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hrObs, hrN, hpc, ⟨hx10, hx11, hx12⟩, hout, heff, heffBnd, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs seatsBitsetIR seatsBitsetIR_wf
      (by have := rv64SeatsBitsetWords_headroom; unfold rv64SeatsBitsetWords at this; unfold MAX_CODE_WORDS; omega)
      (IRInput.ofMachine [mask] cmd a0 a1 a2) (by simp [IRInput.ofMachine, MAX_ARRAY_LEN]) rfl heval
      entropyTape seedOpstTape 1
  have hout' : readOutWords ms'.mem 1 = res.outWords := hout
  have hx12n : (ms'.getReg .x12).toNat = res.effects.length := by
    rw [hx12]; exact bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at heffBnd; omega)
  have hresEq : res =
      { status := ms'.getReg .x10, reply := ms'.getReg .x11,
        outWords := readOutWords ms'.mem 1,
        effects := readEffects ms'.mem (ms'.getReg .x12).toNat } := by
    cases res; simp only [IRResult.mk.injEq] at *
    exact ⟨hx10.symm, hx11.symm, hout'.symm, by rw [hx12n, heff]⟩
  exact ⟨steps, ms', rvEvts, irObs, hresEq ▸ hobs, hrObs, hrN, hpc,
    by rw [hout', hx10, hx11, hx12n, heff]; exact hstepA, hproj, hcost⟩

/-- **End-to-End RV64IM Theorem #4 (`rv64_seats_sorted_set_correct`)**:
    Composes `rv64MachineContract_refines_ir` with `seatsSortedSetIR_refines_seatsAbs` via
    `Refines.trans` — proving the SECOND radically different RV64IM binary against the
    EXACT SAME `seatsAbstractContract`! -/
noncomputable def rv64SeatsSortedSetContract :
    TransitionContract (List U64) SeatsInput U64 SeatsErr EffectRecord :=
  rv64MachineContract rv64SeatsSortedSetWords 65 (irRv64CostBound seatsSortedSetIR)
    (fun st => st = sortedSetInit) SortedSetInv (fun _ _ => True)
    seatsSortedSetContract.accept SeatsInput.toCmdArgs decodeSeatsOutcome

theorem rv64_seats_sorted_set_refines_abs :
    Refines (relCompInv seatsSortedSetContract.inv Eq R_sorted)
      rv64SeatsSortedSetContract seatsAbstractContract :=
  Refines.trans seatsSortedSetIR_refines_seatsAbs.1.1
    (rv64MachineContract_refines_ir seatsSortedSetIR rfl seatsSortedSetIR_wf
      (by have := rv64SeatsSortedSetWords_headroom; unfold rv64SeatsSortedSetWords at this; unfold MAX_CODE_WORDS; omega)
      _ _ _ _ (fun st h => by rw [h.len65]; decide) _ _ seatsSortedSetContract rfl rfl rfl rfl
      (fun st inp hinv _ => by
        obtain ⟨res, heval, _, _⟩ := seatsSortedSetIR_eval_spec st hinv inp
        exact ⟨res, heval, res, heval, rfl, rfl, rfl⟩))
    seatsSortedSetIR_refines_seatsAbs.2

theorem rv64_seats_sorted_set_correct
    (st : List U64) (hinv : SortedSetInv st) (inp : SeatsInput)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs seatsSortedSetIR (IRInput.ofMachine st cmd a0 a1 a2) =
        some ({ status := ms'.getReg .x10, reply := ms'.getReg .x11,
                outWords := readOutWords ms'.mem 65,
                effects := readEffects ms'.mem (ms'.getReg .x12).toNat }, irObs) ∧
      stepNRv64Obs steps (initMachineState rv64SeatsSortedSetWords st cmd a0 a1 a2
        entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initMachineState rv64SeatsSortedSetWords st cmd a0 a1 a2
        entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      SortedSetInv (readOutWords ms'.mem 65) ∧
      seatsAbstractContract.step (sortedSetDenotes st) inp
        (sortedSetDenotes (readOutWords ms'.mem 65))
        (decodeSeatsOutcome (ms'.getReg .x10) (ms'.getReg .x11))
        (readEffects ms'.mem (ms'.getReg .x12).toNat) ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound seatsSortedSetIR).eval 65) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hspec := seatsSortedSetIR_eval_spec st hinv inp
  dsimp only at hspec
  rw [hargs] at hspec
  dsimp only at hspec
  obtain ⟨res, heval, hinv', hstepA⟩ := hspec
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hrObs, hrN, hpc, ⟨hx10, hx11, hx12⟩, hout, heff, heffBnd, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs seatsSortedSetIR seatsSortedSetIR_wf
      (by have := rv64SeatsSortedSetWords_headroom; unfold rv64SeatsSortedSetWords at this; unfold MAX_CODE_WORDS; omega)
      (IRInput.ofMachine st cmd a0 a1 a2) (by simp [IRInput.ofMachine, hinv.len65, MAX_ARRAY_LEN]) rfl heval
      entropyTape seedOpstTape 65
  have hout' : readOutWords ms'.mem 65 = res.outWords := hout
  have hx12n : (ms'.getReg .x12).toNat = res.effects.length := by
    rw [hx12]; exact bv64_toNat_ofNat_lt (by unfold MAX_EFFECTS at heffBnd; omega)
  have hresEq : res =
      { status := ms'.getReg .x10, reply := ms'.getReg .x11,
        outWords := readOutWords ms'.mem 65,
        effects := readEffects ms'.mem (ms'.getReg .x12).toNat } := by
    cases res; simp only [IRResult.mk.injEq] at *
    exact ⟨hx10.symm, hx11.symm, hout'.symm, by rw [hx12n, heff]⟩
  exact ⟨steps, ms', rvEvts, irObs, hresEq ▸ hobs, hrObs, hrN, hpc,
    hout' ▸ hinv', by rw [hout', hx10, hx11, hx12n, heff]; exact hstepA, hproj, hcost⟩

/-! ============================================================================
    11. Negative Checked Theorems (`¬ ...`): Bad Lowering & Hidden Observable Change
    ============================================================================ -/

/-- Simple conditional IR program: returns `1` if `arg1 != 0`, else `2`. -/
noncomputable def branchTestIR : IRProg where
  name       := "branch_test"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .ifThenElse 1
    (.seq (.assignConst 5 1#64) (.returnOk 5))
    (.seq (.assignConst 5 2#64) (.returnOk 5))

/-- Mutated/buggy RV64 lowering of `branchTestIR` that flips `BEQ` to `BNE` (inverted branch). -/
def badBranchLoweringWords : List InstWord :=
  [ encode (.BNE  .x12 .x0 12#13)   -- BUG: flipped BEQ -> BNE!
  , encode (.ADDI .x10 .x0 1#12)
  , encode (.JALR .x0  .x1 0#12)
  , encode (.ADDI .x10 .x0 2#12)
  , encode (.JALR .x0  .x1 0#12) ]

/-- **Negative Checked Theorem #1 (`neg_bad_lowering_wrong_branch`)**:
    Mutating a compiled RV64 branch (`BEQ` → `BNE`) strictly fails RV64 functional
    simulation against `evalIRProg branchTestIR`! -/
theorem neg_bad_lowering_wrong_branch :
    ¬ (∀ (inp : IRInput) (res : IRResult),
        evalIRProg branchTestIR inp = some res →
        ∃ steps ms',
          stepN steps (initPureState badBranchLoweringWords
            { arrays := [inp.inWords], scalars := [inp.arg1, inp.arg2, inp.arg3, inp.arg4] }) = some ms' ∧
          ms'.pc = HALT_ADDR ∧
          ms'.getReg .x10 = res.reply) := by
  intro hsim
  let inp : IRInput := IRInput.ofPureArray [] 1#64 0#64 0#64 0#64
  have heval : evalIRProg branchTestIR inp = some { status := 1#64, reply := 1#64, outWords := [], effects := [] } := by
    decide
  obtain ⟨steps, ms', hrun, hpc, hx10⟩ := hsim inp _ heval
  let s0 := initPureState badBranchLoweringWords { arrays := [[]], scalars := [1#64, 0#64, 0#64, 0#64] }
  change stepN steps s0 = some ms' at hrun
  have hc0 : s0.code CODE_BASE = some (encode (.BNE .x12 .x0 12#13)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, badBranchLoweringWords] using
      loadWords_at CODE_BASE badBranchLoweringWords 0 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.ADDI .x10 .x0 2#12)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, badBranchLoweringWords] using
      loadWords_at CODE_BASE badBranchLoweringWords 3 (by decide)
  have hc4 : s0.code (CODE_BASE + 16#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, badBranchLoweringWords] using
      loadWords_at CODE_BASE badBranchLoweringWords 4 (by decide)
  have hs0x12 : s0.getReg .x12 = 1#64 := rfl
  have hst0 := step_BNE s0 .x12 .x0 12#13 hc0 (by decide) (fun _ => by decide)
  let s1 := (s0.setPC (if s0.getReg .x12 != s0.getReg .x0 then s0.pc + BitVec.signExtend 64 12#13 else s0.pc + 4#64)).addCost { branch := 1 }
  have hs1pc : s1.pc = CODE_BASE + 12#64 := by simp [s1, s0, initPureState, initPureStateAtFrame, standardFrame]; decide
  have hst1 := step_ADDI s1 .x10 .x0 2#12 (by rw [hs1pc]; exact hc3)
  let s2 := ((s1.setReg .x10 (s1.getReg .x0 + BitVec.signExtend 64 2#12)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 16#64 := by simp [s2, hs1pc]; decide
  have hs2x1 : s2.getReg .x1 = HALT_ADDR := rfl
  have hst2 := step_JALR s2 .x0 .x1 0#12 (by rw [hs2pc]; exact hc4) (by rw [hs2x1]; decide)
  let s3 := ((s2.setReg .x0 (s2.pc + 4#64)).setPC ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs3pc : s3.pc = HALT_ADDR := by simp [s3, hs2x1]; decide
  have hs3step : step s3 = none := by
    unfold step; rw [hs3pc]
    have hnone : s3.code HALT_ADDR = none := by
      change loadWords CODE_BASE badBranchLoweringWords HALT_ADDR = none
      unfold loadWords CODE_BASE HALT_ADDR badBranchLoweringWords; decide
    rw [hnone]
  have hsEq : ms' = s3 := by
    match steps with
    | 0 => simp only [stepN_zero, Option.some.injEq] at hrun; subst hrun; exact absurd hpc (by decide)
    | 1 => rw [stepN_cons 0 s0 s1 hst0, stepN_zero, Option.some.injEq] at hrun; subst hrun; rw [hs1pc] at hpc; exact absurd hpc (by decide)
    | 2 => rw [stepN_cons 1 s0 s1 hst0, stepN_cons 0 s1 s2 hst1, stepN_zero, Option.some.injEq] at hrun; subst hrun; rw [hs2pc] at hpc; exact absurd hpc (by decide)
    | 3 => rw [stepN_cons 2 s0 s1 hst0, stepN_cons 1 s1 s2 hst1, stepN_cons 0 s2 s3 hst2, stepN_zero, Option.some.injEq] at hrun; exact hrun.symm
    | k + 4 =>
        rw [stepN_cons (k + 3) s0 s1 hst0, stepN_cons (k + 2) s1 s2 hst1, stepN_cons (k + 1) s2 s3 hst2] at hrun
        unfold stepN at hrun; rw [hs3step] at hrun; cases hrun
  subst hsEq
  have hs3x10 : s3.getReg .x10 = 2#64 := rfl
  rw [hs3x10] at hx10; exact absurd hx10 (by decide)

/-- Simple branchless `select` IR program: emits ZERO `IRObsEvent`s (`obs.events = []`). -/
noncomputable def selectTestIR : IRProg where
  name       := "select_test"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .select 5 1 2 3
    , .returnOk 5 ]

/-- Functionally equivalent but OBSERVATION-VIOLATING RV64 lowering of `selectTestIR`:
    replaces branchless `select` with a secret/condition-dependent `BEQ` branch!
    Returns the exact same `x10` value (`arg1 != 0 ? arg2 : arg3`), yet leaks a hidden
    `.branch` observation event that `selectTestIR` forbids (`irObs.events = []`)! -/
def leakyBranchSelectWords : List InstWord :=
  [ encode (.BEQ  .x12 .x0 12#13)   -- HIDDEN OBSERVABLE BRANCH (forbidden for `select`!)
  , encode (.ADDI .x10 .x13 0#12)
  , encode (.JALR .x0  .x1 0#12)
  , encode (.ADDI .x10 .x14 0#12)
  , encode (.JALR .x0  .x1 0#12) ]

/-- **Negative Checked Theorem #2 (`neg_hidden_observable_change`)**:
    Replacing branchless `select` with a branching RV64 sequence preserves the functional
    output `x10`, YET STRICTLY VIOLATES RV64 observation preservation
    (`projectRv64Obs rvEvts = irObs.events`)! -/
theorem neg_hidden_observable_change :
    ¬ (∀ (inp : IRInput) (res : IRResult) (irObs : IRObs),
        evalIRProgObs selectTestIR inp = some (res, irObs) →
        ∃ steps ms' rvEvts,
          stepNRv64Obs steps (initPureState leakyBranchSelectWords
            { arrays := [inp.inWords], scalars := [inp.arg1, inp.arg2, inp.arg3, inp.arg4] }) =
            some (ms', rvEvts) ∧
          ms'.pc = HALT_ADDR ∧
          ms'.getReg .x10 = res.reply ∧
          projectRv64Obs rvEvts = irObs.events) := by
  intro hsim
  let inp : IRInput := IRInput.ofPureArray [] 1#64 42#64 99#64 0#64
  have hobs : evalIRProgObs selectTestIR inp =
      some ({ status := 1#64, reply := 42#64, outWords := [], effects := [] },
            { events := [], cost := { alu := 1, branch := 1 } }) := by
    decide
  obtain ⟨steps, ms', rvEvts, hrun, hpc, _, hproj⟩ := hsim inp _ _ hobs
  let s0 := initPureState leakyBranchSelectWords { arrays := [[]], scalars := [1#64, 42#64, 99#64, 0#64] }
  change stepNRv64Obs steps s0 = some (ms', rvEvts) at hrun
  have hc0 : s0.code CODE_BASE = some (encode (.BEQ .x12 .x0 12#13)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, leakyBranchSelectWords] using
      loadWords_at CODE_BASE leakyBranchSelectWords 0 (by decide)
  have hs0x12 : s0.getReg .x12 = 1#64 := rfl
  have hst0 := step_BEQ s0 .x12 .x0 12#13 hc0 (by decide) (fun h => by rw [hs0x12] at h; cases h)
  let s1 := (s0.setPC (if s0.getReg .x12 == s0.getReg .x0 then s0.pc + BitVec.signExtend 64 12#13 else s0.pc + 4#64)).addCost { branch := 1 }
  have hv0 : (Instr.BEQ .x12 .x0 12#13).validEncoding := by unfold Instr.validEncoding; decide
  have hev0 : stepObsEvents s0 s1 = [.branch false] := by
    rw [stepObsEvents_of_encode hc0 hv0]
    simp [obsEventsOfInstr, hs0x12, MachineState.getReg_x0]
  cases steps with
  | zero =>
      simp only [stepNRv64Obs, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact absurd hpc (by decide)
  | succ k =>
      simp only [stepNRv64Obs, stepRv64Obs, hst0] at hrun
      change (match stepNRv64Obs k s1 with
        | none => none
        | some (s2, e2) => some (s2, stepObsEvents s0 s1 ++ e2)) = some (ms', rvEvts) at hrun
      rw [hev0] at hrun
      cases hrest : stepNRv64Obs k s1 with
      | none => simp [hrest] at hrun
      | some p =>
          obtain ⟨sf, ef⟩ := p
          simp only [hrest, List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨_, rfl⟩ := hrun
          -- `rvEvts = .branch false :: ef`, so `projectRv64Obs rvEvts` is NON-EMPTY (`≠ []`)!
          simp [projectRv64Obs, projectRv64ObsEvent] at hproj

/-! ============================================================================
    12. Canonical-ABI IR Combinators & Composed Programs (Zero Proof Duplication)
    ============================================================================ -/

/-- Map WrelaIR 1-indexed effect tags (`tag = 1#64`) to Canonical 0-indexed tags (`0#64`). -/
def mapCanonEffTag (e : EffectRecord) : EffectRecord :=
  { e with tag := if e.tag == 1#64 then 0#64 else e.tag }

/-- Generic IR AST combinator replacing `.emitEffect oldTag a0 a1 a2` with
    `.emitEffect newTag a0 a1 a2`. -/
noncomputable def remapEffectTag (oldTag newTag : Slot) : IRStmt → IRStmt
  | .nop => .nop
  | .seq s1 s2 => .seq (remapEffectTag oldTag newTag s1) (remapEffectTag oldTag newTag s2)
  | .ifThenElse c t e => .ifThenElse c (remapEffectTag oldTag newTag t) (remapEffectTag oldTag newTag e)
  | .whileLoop b c body => .whileLoop b c (remapEffectTag oldTag newTag body)
  | .emitEffect t a0 a1 a2 =>
      .emitEffect (if t == oldTag then newTag else t) a0 a1 a2
  | other => other

theorem remapEffectTag_wfSlots (oldTag newTag : Slot) (hnew : newTag < MAX_SLOTS) :
    ∀ s : IRStmt, s.wfSlots → (remapEffectTag oldTag newTag s).wfSlots
  | .nop, h => h
  | .seq s1 s2, ⟨h1, h2⟩ => ⟨remapEffectTag_wfSlots oldTag newTag hnew s1 h1,
                              remapEffectTag_wfSlots oldTag newTag hnew s2 h2⟩
  | .ifThenElse _ t e, ⟨hc, ht, he⟩ =>
      ⟨hc, remapEffectTag_wfSlots oldTag newTag hnew t ht,
           remapEffectTag_wfSlots oldTag newTag hnew e he⟩
  | .whileLoop _ _ b, ⟨hc, hb⟩ => ⟨hc, remapEffectTag_wfSlots oldTag newTag hnew b hb⟩
  | .emitEffect t _ _ _, ⟨ht, ha0, ha1, ha2⟩ => by
      unfold remapEffectTag IRStmt.wfSlots
      split
      · exact ⟨hnew, ha0, ha1, ha2⟩
      · exact ⟨ht, ha0, ha1, ha2⟩
  | .assignConst _ _, h => h
  | .assignMov _ _, h => h
  | .assignBinOp _ _ _ _, h => h
  | .select _ _ _ _, h => h
  | .loadWord _ _ _, h => h
  | .storeWord _ _ _, h => h
  | .returnOk _, h => h
  | .returnReject _, h => h

/-- Static check that a statement never writes slots 5 or 6. -/
noncomputable def noWrite56 : IRStmt → Bool
  | .nop => true
  | .seq s1 s2 => noWrite56 s1 && noWrite56 s2
  | .assignConst d _ => d != 5 && d != 6
  | .assignMov d _ => d != 5 && d != 6
  | .assignBinOp d _ _ _ => d != 5 && d != 6
  | .select d _ _ _ => d != 5 && d != 6
  | .loadWord d _ _ => d != 5 && d != 6
  | .storeWord _ _ _ => true
  | .emitEffect t _ _ _ => t == 6
  | .ifThenElse _ t e => noWrite56 t && noWrite56 e
  | .whileLoop _ _ b => noWrite56 b
  | .returnOk _ => true
  | .returnReject _ => true

private def RelEffTag (s1 s2 : IRState) : Prop :=
  s2.slots = s1.slots ∧ s2.inMem = s1.inMem ∧ s2.outMem = s1.outMem ∧
  s2.scratchMem = s1.scratchMem ∧ s2.effects = s1.effects.map mapCanonEffTag ∧
  s1.slots 5 = 0#64 ∧ s1.slots 6 = 1#64

private theorem evalWhileFuel_remapEff56 (mode : IRMode) (body : IRStmt)
    (ih : ∀ s1 s2, RelEffTag s1 s2 →
      (∀ s1', evalIRStmt mode body s1 = .cont s1' →
        ∃ s2', evalIRStmt mode (remapEffectTag 6 5 body) s2 = .cont s2' ∧ RelEffTag s1' s2') ∧
      (∀ r1, evalIRStmt mode body s1 = .halted r1 →
        ∃ r2, evalIRStmt mode (remapEffectTag 6 5 body) s2 = .halted r2 ∧
          r2.status = r1.status ∧ r2.reply = r1.reply ∧ RelEffTag r1.state r2.state)) :
    ∀ (fuel : Nat) (cond : Slot) (s1 s2 : IRState), RelEffTag s1 s2 →
      (∀ s1', evalWhileFuel (evalIRStmt mode body) fuel cond s1 = .cont s1' →
        ∃ s2', evalWhileFuel (evalIRStmt mode (remapEffectTag 6 5 body)) fuel cond s2 = .cont s2' ∧ RelEffTag s1' s2') ∧
      (∀ r1, evalWhileFuel (evalIRStmt mode body) fuel cond s1 = .halted r1 →
        ∃ r2, evalWhileFuel (evalIRStmt mode (remapEffectTag 6 5 body)) fuel cond s2 = .halted r2 ∧
          r2.status = r1.status ∧ r2.reply = r1.reply ∧ RelEffTag r1.state r2.state)
  | 0, cond, s1, s2, hrel => by
      constructor
      · intro s1' h; unfold evalWhileFuel at h
        cases hc : (s1.slots cond != 0#64) with
        | true => simp [hc] at h
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h
            subst h; exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1, hc], hrel⟩
      · intro r1 h; unfold evalWhileFuel at h; split at h <;> cases h
  | fuel + 1, cond, s1, s2, hrel => by
      constructor
      · intro s1' h; unfold evalWhileFuel at h
        cases hc : (s1.slots cond != 0#64) with
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h
            subst h; exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1, hc], hrel⟩
        | true =>
            simp only [hc, ↓reduceIte] at h
            cases hb : evalIRStmt mode body s1 with
            | fault => simp [hb] at h
            | halted r => simp [hb] at h
            | cont s1a =>
                simp only [hb] at h
                obtain ⟨s2a, hb2, hrelA⟩ := (ih s1 s2 hrel).1 s1a hb
                obtain ⟨s2f, hw2, hrelF⟩ := (evalWhileFuel_remapEff56 mode body ih fuel cond s1a s2a hrelA).1 s1' h
                exact ⟨s2f, by unfold evalWhileFuel; simp [hrel.1, hc, hb2, hw2], hrelF⟩
      · intro r1 h; unfold evalWhileFuel at h
        cases hc : (s1.slots cond != 0#64) with
        | false => simp [hc] at h
        | true =>
            simp only [hc, ↓reduceIte] at h
            cases hb : evalIRStmt mode body s1 with
            | fault => simp [hb] at h
            | halted r =>
                simp only [hb, IRStepResult.halted.injEq] at h; subst h
                obtain ⟨r2, hb2, hs, hr, hrelR⟩ := (ih s1 s2 hrel).2 r hb
                exact ⟨r2, by unfold evalWhileFuel; simp [hrel.1, hc, hb2], hs, hr, hrelR⟩
            | cont s1a =>
                simp only [hb] at h
                obtain ⟨s2a, hb2, hrelA⟩ := (ih s1 s2 hrel).1 s1a hb
                obtain ⟨r2, hw2, hs, hr, hrelR⟩ := (evalWhileFuel_remapEff56 mode body ih fuel cond s1a s2a hrelA).2 r1 h
                exact ⟨r2, by unfold evalWhileFuel; simp [hrel.1, hc, hb2, hw2], hs, hr, hrelR⟩

private theorem ne_of_bne_true {a b : Nat} (h : (a != b) = true) : a ≠ b := by
  intro heq; subst heq; simp at h

private theorem evalIRStmt_remapEff56 (mode : IRMode) :
    ∀ (stmt : IRStmt), noWrite56 stmt = true →
      ∀ (s1 s2 : IRState), RelEffTag s1 s2 →
      (∀ s1', evalIRStmt mode stmt s1 = .cont s1' →
        ∃ s2', evalIRStmt mode (remapEffectTag 6 5 stmt) s2 = .cont s2' ∧ RelEffTag s1' s2') ∧
      (∀ r1, evalIRStmt mode stmt s1 = .halted r1 →
        ∃ r2, evalIRStmt mode (remapEffectTag 6 5 stmt) s2 = .halted r2 ∧
          r2.status = r1.status ∧ r2.reply = r1.reply ∧ RelEffTag r1.state r2.state)
  | .nop, _, s1, s2, hrel =>
      ⟨fun _ h => by cases h; exact ⟨s2, rfl, hrel⟩, fun _ h => by cases h⟩
  | .seq a b, hnw, s1, s2, hrel => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have iha := evalIRStmt_remapEff56 mode a hnw.1 s1 s2 hrel
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases ha : evalIRStmt mode a s1 with
        | fault => simp [ha] at h
        | halted r => simp [ha] at h
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨s2b, hb2, hrelB⟩ := (evalIRStmt_remapEff56 mode b hnw.2 s1a s2a hrelA).1 s1' h
            exact ⟨s2b, by simp [remapEffectTag, evalIRStmt_seq, ha2, hb2], hrelB⟩
      · intro r1 h; unfold evalIRStmt at h
        cases ha : evalIRStmt mode a s1 with
        | fault => simp [ha] at h
        | halted r =>
            simp only [ha, IRStepResult.halted.injEq] at h; subst h
            obtain ⟨r2, ha2, hs, hr, hrelR⟩ := iha.2 r ha
            exact ⟨r2, by simp [remapEffectTag, evalIRStmt_seq, ha2], hs, hr, hrelR⟩
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨r2, hb2, hs, hr, hrelR⟩ := (evalIRStmt_remapEff56 mode b hnw.2 s1a s2a hrelA).2 r1 h
            exact ⟨r2, by simp [remapEffectTag, evalIRStmt_seq, ha2, hb2], hs, hr, hrelR⟩
  | .assignConst d v, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      refine ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d v, rfl,
          by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
          by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩,
        fun _ h => by cases h⟩
  | .assignMov d src, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      refine ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (s2.slots src), rfl,
          by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
          by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩,
        fun _ h => by cases h⟩
  | .assignBinOp d op l r, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hv : evalIRBinOp op (s1.slots l) (s1.slots r) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2.setSlot d v, by unfold remapEffectTag evalIRStmt; simp [hsl, hv],
              by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
              by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩
      · intro r1 h; unfold evalIRStmt at h; split at h <;> cases h
  | .select d c t f, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      refine ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (if s2.slots c != 0#64 then s2.slots t else s2.slots f), rfl,
          by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
          by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩,
        fun _ h => by cases h⟩
  | .loadWord d buf idx, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      have hd5 : (5 : Slot) ≠ d := (ne_of_bne_true hnw.1).symm
      have hd6 : (6 : Slot) ≠ d := (ne_of_bne_true hnw.2).symm
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          have hrb : s2.readBuf buf (s1.slots idx).toNat = s1.readBuf buf (s1.slots idx).toNat := by
            cases buf <;> simp [IRState.readBuf, hin, hout, hscr]
          exact ⟨s2.setSlot d (s1.readBuf buf (s1.slots idx).toNat),
            by unfold remapEffectTag evalIRStmt; simp [hsl, hk, hrb],
            by funext k; simp [IRState.setSlot, hsl], hin, hout, hscr, heff,
            by simp [IRState.setSlot, hd5, h5], by simp [IRState.setSlot, hd6, h6]⟩
        · cases h
      · intro r1 h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord buf idx val, _, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          refine ⟨s2.writeBuf buf (s1.slots idx).toNat (s1.slots val),
            by unfold remapEffectTag evalIRStmt; simp [hsl, hk],
            by simp [hsl], by simp [hin], ?_, ?_, ?_, by simp [h5], by simp [h6]⟩
          · cases buf <;> simp [IRState.writeBuf, hout]
          · cases buf <;> simp [IRState.writeBuf, hscr]
          · cases buf <;> simp [IRState.writeBuf, heff]
        · cases h
      · intro r1 h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect t a0 a1 a2, hnw, s1, s2, ⟨hsl, hin, hout, hscr, heff, h5, h6⟩ => by
      have ht6 : t = 6 := by simp [noWrite56] at hnw; exact hnw
      subst ht6
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hlt; cases h
          have hlenEq : s2.effects.length = s1.effects.length := by rw [heff]; simp
          refine ⟨s2.pushEffect { tag := s2.slots 5, arg0 := s2.slots a0, arg1 := s2.slots a1, arg2 := s2.slots a2 },
            by unfold remapEffectTag evalIRStmt; simp [hlenEq, hlt],
            hsl, hin, hout, hscr, ?_, h5, h6⟩
          simp [IRState.pushEffect, heff, hsl, h5, h6, mapCanonEffTag]
        · cases h
      · intro r1 h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse c t e, hnw, s1, s2, hrel => by
      simp only [noWrite56, Bool.and_eq_true] at hnw
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hc : (s1.slots c != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            obtain ⟨s2', ht2, hrel'⟩ := (evalIRStmt_remapEff56 mode t hnw.1 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, ht2], hrel'⟩
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s2', he2, hrel'⟩ := (evalIRStmt_remapEff56 mode e hnw.2 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, he2], hrel'⟩
      · intro r1 h; unfold evalIRStmt at h
        cases hc : (s1.slots c != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            obtain ⟨r2, ht2, hs, hr, hrel'⟩ := (evalIRStmt_remapEff56 mode t hnw.1 s1 s2 hrel).2 r1 h
            exact ⟨r2, by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, ht2], hs, hr, hrel'⟩
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r2, he2, hs, hr, hrel'⟩ := (evalIRStmt_remapEff56 mode e hnw.2 s1 s2 hrel).2 r1 h
            exact ⟨r2, by unfold remapEffectTag evalIRStmt; simp [hrel.1, hc, he2], hs, hr, hrel'⟩
  | .whileLoop b c body, hnw, s1, s2, hrel => by
      simp only [noWrite56] at hnw
      have ih := evalIRStmt_remapEff56 mode body hnw
      have hw := evalWhileFuel_remapEff56 mode body ih b c s1 s2 hrel
      simpa [remapEffectTag, evalIRStmt] using hw
  | .returnOk val, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases mode <;> cases h),
       fun _ h => (by
         cases mode <;> (cases h; exact ⟨_, rfl, rfl, by simp [hrel.1], hrel⟩))⟩
  | .returnReject err, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases mode <;> cases h),
       fun _ h => (by
         cases mode <;> (cases h; exact ⟨_, rfl, rfl, by simp [hrel.1], hrel⟩))⟩

/-- Effect-tag remapped funded ledger IR program (reuses `fundedLedgerIR` verbatim). -/
noncomputable def fundedLedgerCanonIR : IRProg :=
  { fundedLedgerIR with body := remapEffectTag 6 5 fundedLedgerIR.body }

theorem fundedLedgerCanonIR_wf : fundedLedgerCanonIR.wf :=
  ⟨remapEffectTag_wfSlots 6 5 (by decide) fundedLedgerIR.body fundedLedgerIR_wf.1,
   fundedLedgerIR_wf.2.1, fundedLedgerIR_wf.2.2⟩

/-- Explicit tail of `fundedLedgerIR.body` after `slot 5 := 0; slot 6 := 1`. -/
private noncomputable def seqTail1 : IRStmt → IRStmt
  | .seq _ t => t
  | s => s

private noncomputable def fundedLedgerTailStmt : IRStmt :=
  seqTail1 (seqTail1 fundedLedgerIR.body)

private theorem fundedLedgerIR_body_split :
    fundedLedgerIR.body = .seq (.assignConst 5 0#64) (.seq (.assignConst 6 1#64) fundedLedgerTailStmt) := rfl

private theorem fundedLedgerTailStmt_noWrite56 : noWrite56 fundedLedgerTailStmt = true := by
  decide

/-- Direct compositional refinement lemma: `fundedLedgerCanonIR` evaluates identically to
    `fundedLedgerIR` on every 8-account state and input, with effect tag `1#64 ↦ 0#64`!
    Reuses `WrelaIRSpecLib.fundedLedgerIR_eval_spec` directly with ZERO duplicated ledger proof! -/
theorem fundedLedgerCanonIR_eval_spec (st : List U64) (hinv : st.length = LEDGER_ACCOUNTS)
    (inp : LedgerInput) :
    ∃ res orig,
      evalIRProg fundedLedgerCanonIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = some res ∧
      evalIRProg fundedLedgerIR (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = some orig ∧
      res.status = orig.status ∧
      res.reply = orig.reply ∧
      res.outWords = orig.outWords ∧
      res.effects = orig.effects.map mapCanonEffTag ∧
      ledgerAbstractContract.step st inp orig.outWords (decodeLedgerOutcome orig.status orig.reply) orig.effects := by
  obtain ⟨orig, horig, hstepA⟩ := fundedLedgerIR_eval_spec st hinv inp
  let inpIR := IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt
  let s0 := initIRState inpIR
  let s1 := (s0.setSlot 5 0#64).setSlot 6 1#64
  have hrel1 : RelEffTag s1 s1 :=
    ⟨rfl, rfl, rfl, rfl, by simp [s1, s0, initIRState], by simp [s1], by simp [s1]⟩
  have hsim := evalIRStmt_remapEff56 .machine fundedLedgerTailStmt fundedLedgerTailStmt_noWrite56 s1 s1 hrel1
  have hstepOrig : evalIRStmt .machine fundedLedgerIR.body s0 = evalIRStmt .machine fundedLedgerTailStmt s1 := by
    rw [fundedLedgerIR_body_split]
    simp only [evalIRStmt_seq, evalIRStmt_assignConst]
    rfl
  have hstepCan : evalIRStmt .machine fundedLedgerCanonIR.body s0 =
      evalIRStmt .machine (remapEffectTag 6 5 fundedLedgerTailStmt) s1 := by
    change evalIRStmt .machine (remapEffectTag 6 5 fundedLedgerIR.body) s0 = _
    rw [fundedLedgerIR_body_split]
    simp only [remapEffectTag, evalIRStmt_seq, evalIRStmt_assignConst]
    rfl
  have horig' := horig
  unfold evalIRProg at horig'
  change (match evalIRStmt .machine fundedLedgerIR.body s0 with
    | .halted ret => some { status := ret.status, reply := ret.reply, outWords := readIROutWords ret.state fundedLedgerIR.outWords, effects := ret.state.effects }
    | .cont st' => some { status := 0#64, reply := 0#64, outWords := readIROutWords st' fundedLedgerIR.outWords, effects := st'.effects }
    | .fault => none) = some orig at horig'
  rw [hstepOrig] at horig'
  cases ht : evalIRStmt .machine fundedLedgerTailStmt s1 with
  | fault => simp [ht] at horig'
  | cont sc =>
      simp only [ht, Option.some.injEq] at horig'
      obtain ⟨sc2, hsc2, hrelC⟩ := hsim.1 sc ht
      refine ⟨{ status := 0#64, reply := 0#64, outWords := readIROutWords sc2 fundedLedgerIR.outWords, effects := sc2.effects },
              orig, ?_, horig, by rw [← horig'], by rw [← horig'],
              by rw [← horig']; simp [readIROutWords, hrelC.2.2.1],
              by rw [← horig']; exact hrelC.2.2.2.2.1, hstepA⟩
      unfold evalIRProg; dsimp only
      rw [show fundedLedgerCanonIR.mode = .machine from rfl, show initIRState (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = s0 from rfl, hstepCan, hsc2]
      rfl
  | halted r1 =>
      simp only [ht, Option.some.injEq] at horig'
      obtain ⟨r2, hr2, hstEq, hrepEq, hrelR⟩ := hsim.2 r1 ht
      refine ⟨{ status := r2.status, reply := r2.reply, outWords := readIROutWords r2.state fundedLedgerIR.outWords, effects := r2.state.effects },
              orig, ?_, horig, by rw [← horig']; exact hstEq, by rw [← horig']; exact hrepEq,
              by rw [← horig']; simp [readIROutWords, hrelR.2.2.1],
              by rw [← horig']; exact hrelR.2.2.2.2.1, hstepA⟩
      unfold evalIRProg; dsimp only
      rw [show fundedLedgerCanonIR.mode = .machine from rfl, show initIRState (IRInput.ofMachine st 0#64 inp.src inp.dst inp.amt) = s0 from rfl, hstepCan, hr2]
      rfl

/-! ### Representation #2 Interchange Adapter: `seatsSortedSetInterchangeIR`
    Composes:
      1. `decodeMaskToSortedStmt`: decodes logical `inBuf[0]` bitmask into a 65-word strictly
         sorted array `[len, s_0, ..., s_{len-1}, 0, ...]` in `scratchBuf[0..64]`.
      2. `remapInToScratch` + `replaceTailReturn` applied to `WrelaIRSpecLib.seatsSortedSetIR.body`:
         executes the EXACT sorted-set reserve/release algorithm on `scratchBuf[0..64] -> outBuf[0..64]`
         (reusing `WrelaIRSpecLib.seatsSortedSetIR_eval_spec` verbatim!).
      3. `encodeSortedToMaskStmt`: encodes the updated 65-word sorted array `outBuf[0..64]` back to
         logical interchange `outBuf[0]`, returning the exact `ok`/`reject` outcome! -/

/-- Decode 64-bit logical seat bitmask `inBuf[0]` into canonical 65-word sorted array
    `[len, s_0, ..., s_{len-1}, 0, ...]` in `scratchBuf[0..64]` (preserves slots 0..4). -/
noncomputable def decodeMaskToSortedStmt : IRStmt :=
  .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .assignConst 7 64#64
    , .loadWord 8 .inBuf 5
    , .assignConst 9 0#64
    , .assignConst 10 0#64
    , .assignBinOp 11 .ult 9 7
    , .whileLoop 64 11
        (.seqList
          [ .assignBinOp 12 .shr 8 9
          , .assignBinOp 12 .bitAnd 12 6
          , .ifThenElse 12
              (.seqList
                [ .assignBinOp 13 .add 10 6
                , .storeWord .scratchBuf 13 9
                , .assignBinOp 10 .add 10 6
                ])
              .nop
          , .assignBinOp 9 .add 9 6
          , .assignBinOp 11 .ult 9 7
          ])
    , .storeWord .scratchBuf 5 10
    , .assignConst 0 65#64
    , .assignConst 5 0#64
    , .assignConst 6 0#64
    , .assignConst 7 0#64
    , .assignConst 8 0#64
    , .assignConst 9 0#64
    , .assignConst 10 0#64
    , .assignConst 11 0#64
    , .assignConst 12 0#64
    , .assignConst 13 0#64
    ]

/-- Encode 65-word sorted array `outBuf[0..64]` back into logical bitmask at `outBuf[0]`,
    preserving `valSlot` into slot `15` and terminating with `returnOk 15` / `returnReject 15`. -/
noncomputable def encodeSortedAndReturn (isOk : Bool) (valSlot : Slot) : IRStmt :=
  .seqList
    [ .assignMov 15 valSlot
    , .assignConst 5 0#64
    , .assignConst 6 1#64
    , .loadWord 7 .outBuf 5
    , .assignConst 8 0#64
    , .assignConst 9 0#64
    , .assignBinOp 10 .ult 9 7
    , .whileLoop 64 10
        (.seqList
          [ .assignBinOp 11 .add 9 6
          , .loadWord 12 .outBuf 11
          , .assignBinOp 13 .shl 6 12
          , .assignBinOp 8 .bitOr 8 13
          , .assignBinOp 9 .add 9 6
          , .assignBinOp 10 .ult 9 7
          ])
    , .storeWord .outBuf 5 8
    , if isOk then .returnOk 15 else .returnReject 15
    ]

/-- Generic IR combinator: redirect `.inBuf` reads to `.scratchBuf` and replace every
    `.returnOk v` / `.returnReject e` with `onOk v` / `onRej e`. -/
noncomputable def remapInToScratchAndReturn (onOk onRej : Slot → IRStmt) : IRStmt → IRStmt
  | .nop => .nop
  | .seq s1 s2 => .seq (remapInToScratchAndReturn onOk onRej s1) (remapInToScratchAndReturn onOk onRej s2)
  | .loadWord d buf idx =>
      .loadWord d (match buf with | .inBuf => .scratchBuf | other => other) idx
  | .ifThenElse c t e =>
      .ifThenElse c (remapInToScratchAndReturn onOk onRej t) (remapInToScratchAndReturn onOk onRej e)
  | .whileLoop b c body =>
      .whileLoop b c (remapInToScratchAndReturn onOk onRej body)
  | .returnOk v => onOk v
  | .returnReject e => onRej e
  | other => other

/-- Composed sorted-set seats IR program over the identical 1-word canonical interchange ABI! -/
noncomputable def seatsSortedSetInterchangeIR : IRProg where
  name       := "seats_sorted_set_interchange"
  mode       := .machine
  outWords   := 1
  maxEffects := 0
  body       := .seq decodeMaskToSortedStmt
                  (remapInToScratchAndReturn
                    (encodeSortedAndReturn true)
                    (encodeSortedAndReturn false)
                    seatsSortedSetIR.body)

theorem seatsSortedSetInterchangeIR_wf : seatsSortedSetInterchangeIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- Helper: bit test `((mask >>> k) &&& 1#64 != 0#64)` equals `mask.getLsbD k` for `k < 64`. -/
private theorem bitTest_ne_zero_iff (mask : U64) (k : Nat) (hk : k < 64) :
    (((mask >>> (k % 64)) &&& 1#64) != 0#64) = mask.getLsbD k := by
  rw [Nat.mod_eq_of_lt hk]
  have hlsb : ((mask >>> k) &&& 1#64).toNat = if mask.getLsbD k then 1 else 0 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h1 : (1#64 : U64).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hget : mask.getLsbD k = ((mask.toNat / 2 ^ k) % 2 == 1) := by
      change Nat.testBit mask.toNat k = _
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hget]
    cases hbit : (mask.toNat / 2 ^ k) % 2 with
    | zero => simp
    | succ n =>
        have hlt : (mask.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hn : n = 0 := by omega
        subst hn; simp
  cases h : mask.getLsbD k with
  | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hlsb
      have heq : ((mask >>> k) &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq hlsb
      rw [heq]; rfl
  | true =>
      simp only [h, ↓reduceIte] at hlsb
      have hne : ((mask >>> k) &&& 1#64) ≠ 0#64 := by
        intro heq; rw [heq] at hlsb; cases hlsb
      simp [bne, beq_false_of_ne hne]

@[simp] private theorem scratchMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).scratchMem = st.scratchMem := rfl

/-- Inductive loop proof for `decodeMaskToSortedStmt`. -/
private theorem decodeMask_loop_spec (mask : U64) :
    ∀ (rem k len : Nat) (ir : IRState),
      k + rem = 64 →
      len ≤ k →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = 64#64 →
      ir.slots 8 = mask →
      ir.slots 9 = BitVec.ofNat 64 k →
      ir.slots 10 = BitVec.ofNat 64 len →
      ir.slots 11 = (if k < 64 then 1#64 else 0#64) →
      (∀ i, i < len → (ir.scratchMem (i + 1)).toNat < k) →
      (∀ i j, i < j → j < len → (ir.scratchMem (i + 1)).toNat < (ir.scratchMem (j + 1)).toNat) →
      (∀ i, len ≤ i → i < 64 → ir.scratchMem (i + 1) = 0#64) →
      (∀ m, 65 ≤ m → ir.scratchMem m = 0#64) →
      (∀ s : Nat, s < k →
        (mask.getLsbD s = true ↔ ∃ i, i < len ∧ (ir.scratchMem (i + 1)).toNat = s)) →
      ∃ (len' : Nat) (ir' : IRState),
        evalIRStmt.evalWhile .machine rem 11
          (.seqList
            [ .assignBinOp 12 .shr 8 9
            , .assignBinOp 12 .bitAnd 12 6
            , .ifThenElse 12
                (.seqList
                  [ .assignBinOp 13 .add 10 6
                  , .storeWord .scratchBuf 13 9
                  , .assignBinOp 10 .add 10 6
                  ])
                .nop
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 11 .ult 9 7
            ]) ir = .cont ir' ∧
        len' ≤ 64 ∧
        ir'.slots 1 = ir.slots 1 ∧
        ir'.slots 2 = ir.slots 2 ∧
        ir'.slots 3 = ir.slots 3 ∧
        ir'.slots 4 = ir.slots 4 ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 10 = BitVec.ofNat 64 len' ∧
        ir'.slots 14 = ir.slots 14 ∧
        ir'.slots 15 = ir.slots 15 ∧
        ir'.outMem = ir.outMem ∧
        ir'.effects = ir.effects ∧
        (∀ i, i < len' → (ir'.scratchMem (i + 1)).toNat < 64) ∧
        (∀ i j, i < j → j < len' → (ir'.scratchMem (i + 1)).toNat < (ir'.scratchMem (j + 1)).toNat) ∧
        (∀ i, len' ≤ i → i < 64 → ir'.scratchMem (i + 1) = 0#64) ∧
        (∀ m, 65 ≤ m → ir'.scratchMem m = 0#64) ∧
        (∀ s : Nat, s < 64 →
          (mask.getLsbD s = true ↔ ∃ i, i < len' ∧ (ir'.scratchMem (i + 1)).toNat = s))
  | 0, k, len, ir, hsum, hle, hs5, _, _, _, _, hs10, hs11, helt, hstr, htz, htzHi, hcov => by
      have hk64 : k = 64 := by omega
      subst hk64
      exact ⟨len, ir, evalWhile_false _ 0 _ _ ir (by simp [hs11]),
        hle, rfl, rfl, rfl, rfl, hs5, hs10, rfl, rfl, rfl, rfl, helt, hstr, htz, htzHi, hcov⟩
  | rem + 1, k, len, ir, hsum, hle, hs5, hs6, hs7, hs8, hs9, hs10, hs11, helt, hstr, htz, htzHi, hcov => by
      have hklt : k < 64 := by omega
      have hk_nat : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt (by omega)
      have hlen_nat : (BitVec.ofNat 64 len).toNat = len := bv64_toNat_ofNat_lt (by omega)
      rw [evalWhile_true_succ _ rem _ _ ir (by simp [hs11, hklt])]
      simp only [IRStmt.seqList, evalIRStmt_seq]
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .shr (ir.slots 8) (ir.slots 9) = some (BitVec.ushiftRight mask (k % 64)) by
          simp [evalIRBinOp, hs8, hs9, hk_nat])]
      dsimp only
      rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
        (show evalIRBinOp .bitAnd _ _ = some ((BitVec.ushiftRight mask (k % 64)) &&& 1#64) by
          simp [evalIRBinOp, hs6])]
      dsimp only
      have hbt := bitTest_ne_zero_iff mask k hklt
      cases hbit : mask.getLsbD k with
      | true =>
          rw [hbit] at hbt
          rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simpa using hbt)]
          simp only [evalIRStmt_seq]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (len + 1)) by
              simp [evalIRBinOp, hs10, hs6, bv64_ofNat_add])]
          dsimp only
          have hlp1 : (BitVec.ofNat 64 (len + 1)).toNat = len + 1 := bv64_toNat_ofNat_lt (by omega)
          rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hlp1]; unfold MAX_ARRAY_LEN; omega)]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (len + 1)) by
              simp [evalIRBinOp, hs10, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (k + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if k + 1 < 64 then 1#64 else 0#64) by
              simp [evalIRBinOp, hs7, bv64_ult_ofNat (k + 1) 64 (by omega) (by decide)])]
          dsimp only
          apply decodeMask_loop_spec mask rem (k + 1) (len + 1) _ (by omega) (by omega)
          · simp [hs5]
          · simp [hs6]
          · simp [hs7]
          · simp [hs8]
          · simp
          · simp
          · simp
          · intro i hi
            by_cases hilen : i = len
            · subst hilen; simp [IRState.writeBuf, hlp1, hs9, hk_nat]
            · have hilt : i < len := by omega
              simp [IRState.writeBuf, hlp1, hilen]; have := helt i hilt; omega
          · intro i j hij hj
            by_cases hjlen : j = len
            · have hilt : i < len := by omega
              have hne : i ≠ len := by omega
              simp [IRState.writeBuf, hlp1, hne, hjlen, hs9, hk_nat]; exact helt i hilt
            · have hjlt : j < len := by omega
              have hnei : i ≠ len := by omega
              simp [IRState.writeBuf, hlp1, hnei, hjlen]; exact hstr i j hij hjlt
          · intro i hge hi64
            have hne : i ≠ len := by omega
            simp [IRState.writeBuf, hlp1, hne]; exact htz i (by omega) hi64
          · intro m hm
            have hne : m ≠ len + 1 := by omega
            simp [IRState.writeBuf, hlp1, hne]; exact htzHi m hm
          · intro s hs
            by_cases hsk : s = k
            · subst hsk; constructor
              · intro _; exact ⟨len, by omega, by simp [IRState.writeBuf, hlp1, hs9, hk_nat]⟩
              · intro _; exact hbit
            · have hslt : s < k := by omega
              rw [hcov s hslt]; constructor
              · rintro ⟨i, hi, heq⟩
                have hne : i ≠ len := by omega
                exact ⟨i, by omega, by simp [IRState.writeBuf, hlp1, hne, heq]⟩
              · rintro ⟨i, hi, heq⟩
                by_cases hilen : i = len
                · subst hilen; simp [IRState.writeBuf, hlp1, hs9, hk_nat] at heq; omega
                · simp [IRState.writeBuf, hlp1, hilen] at heq
                  exact ⟨i, by omega, heq⟩
      | false =>
          rw [hbit] at hbt
          rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simpa using hbt)]
          simp only [evalIRStmt_nop]
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .add _ _ = some (BitVec.ofNat 64 (k + 1)) by
              simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])]
          dsimp only
          rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
            (show evalIRBinOp .ult _ _ = some (if k + 1 < 64 then 1#64 else 0#64) by
              simp [evalIRBinOp, hs7, bv64_ult_ofNat (k + 1) 64 (by omega) (by decide)])]
          dsimp only
          apply decodeMask_loop_spec mask rem (k + 1) len _ (by omega) (by omega)
          · simp [hs5]
          · simp [hs6]
          · simp [hs7]
          · simp [hs8]
          · simp
          · simp [hs10]
          · simp
          · intro i hi; simp only [scratchMem_setSlot]; have := helt i hi; omega
          · intro i j hij hj; simp only [scratchMem_setSlot]; exact hstr i j hij hj
          · intro i hge hi64; simp only [scratchMem_setSlot]; exact htz i hge hi64
          · intro m hm; simp only [scratchMem_setSlot]; exact htzHi m hm
          · intro s hs
            by_cases hsk : s = k
            · subst hsk; constructor
              · intro ht; rw [hbit] at ht; cases ht
              · rintro ⟨i, hi, heq⟩; simp only [scratchMem_setSlot] at heq; have := helt i hi; omega
            · simp only [scratchMem_setSlot]; exact hcov s (by omega)

/-- Full specification of `decodeMaskToSortedStmt`: produces a valid 65-word `SortedSetInv`
    array in `scratchBuf` denoting the exact same `SeatSet` as `bitsetDenotes mask`, with
    all 16 slots matching `initIRState (IRInput.ofMachine arr cmd a0 a1 a2)`! -/
private theorem decodeMaskToSorted_spec (mask cmd a0 a1 a2 : U64) :
    let s0 := initIRState (IRInput.ofMachine [mask] cmd a0 a1 a2)
    ∃ (arr : List U64) (s1 : IRState),
      evalIRStmt .machine decodeMaskToSortedStmt s0 = .cont s1 ∧
      SortedSetInv arr ∧
      sortedSetDenotes arr = bitsetDenotes mask ∧
      (∀ s, s < MAX_SLOTS → s1.slots s = (initIRState (IRInput.ofMachine arr cmd a0 a1 a2)).slots s) ∧
      (∀ k, s1.scratchMem k = arr.getD k 0#64) ∧
      s1.outMem = (fun _ => 0#64) ∧
      s1.effects = [] := by
  intro s0
  simp only [decodeMaskToSortedStmt, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [MAX_ARRAY_LEN])]
  dsimp only
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _ (show evalIRBinOp .ult 0#64 64#64 = some 1#64 by decide)]
  dsimp only
  let sA := (((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 64#64)
  have hload0 : sA.readBuf .inBuf (sA.slots 5).toNat = mask := by
    simp [sA, s0, initIRState, IRInput.ofMachine, IRState.readBuf, IRState.setSlot]
  let sPre := (((sA.setSlot 8 (sA.readBuf .inBuf (sA.slots 5).toNat)).setSlot 9 0#64).setSlot 10 0#64).setSlot 11 1#64
  have hloop := decodeMask_loop_spec mask 64 0 0 sPre rfl (Nat.le_refl 0)
    rfl rfl rfl (by simpa [sPre] using hload0)
    rfl rfl rfl (fun _ hi => by omega) (fun _ _ _ hj => by omega)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ hs => by omega)
  obtain ⟨len', s1, hlp, hle, hs1, hs2, hs3, hs4, hs5, hs10, hs14, hs15, hout, heff, helt, hstr, htz, htzHi, hcov⟩ := hloop
  simp only [IRStmt.seqList] at hlp
  rw [evalIRStmt_whileLoop, hlp]
  dsimp only
  rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by rw [hs5]; decide)]
  dsimp only
  let sW := s1.writeBuf .scratchBuf 0 (BitVec.ofNat 64 len')
  let sF := ((((((((((sW.setSlot 0 65#64).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 0#64).setSlot 8 0#64).setSlot 9 0#64).setSlot 10 0#64).setSlot 11 0#64).setSlot 12 0#64).setSlot 13 0#64)
  let arr : List U64 := (List.range 65).map sW.scratchMem
  have hget : ∀ k, k < 65 → arr.getD k 0#64 = sW.scratchMem k := by
    intro k hk
    rw [list_getD_eq_getElem arr 0#64 (by simp [arr, hk])]
    simp [arr]
  have hlen_nat : (BitVec.ofNat 64 len').toNat = len' := bv64_toNat_ofNat_lt (by omega)
  have h0 : arr.getD 0 0#64 = BitVec.ofNat 64 len' := by
    rw [hget 0 (by decide)]; simp [sW, IRState.writeBuf]
  have hsucc : ∀ i, i < 64 → arr.getD (i + 1) 0#64 = s1.scratchMem (i + 1) := by
    intro i hi; rw [hget (i + 1) (by omega)]; simp [sW, IRState.writeBuf]
  have hinv : SortedSetInv arr :=
    { len65    := by simp [arr]
      countLe  := by rw [h0, hlen_nat]; exact hle
      elemLt   := fun i hi => by
        rw [h0, hlen_nat] at hi; rw [hsucc i (by omega)]; exact helt i hi
      strict   := fun i j hij hj => by
        rw [h0, hlen_nat] at hj
        rw [hsucc i (by omega), hsucc j (by omega)]; exact hstr i j hij hj
      tailZero := fun i hge hi64 => by
        rw [h0, hlen_nat] at hge; rw [hsucc i hi64]; exact htz i hge hi64 }
  have hden : sortedSetDenotes arr = bitsetDenotes mask := by
    funext s
    apply Bool.eq_iff_iff.mpr
    rw [sortedSetDenotes_eq_true_iff arr s, h0, hlen_nat]
    unfold bitsetDenotes
    rw [hcov s.val s.isLt]
    constructor
    · rintro ⟨i, hi, heq⟩; rw [hsucc i (by omega)] at heq; exact ⟨i, hi, heq⟩
    · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, by rw [hsucc i (by omega)]; exact heq⟩
  refine ⟨arr, sF, by simp [sF, sW, hs5, hs10], hinv, hden, ?_, ?_,
    by simp [sF, sW, IRState.writeBuf, hout, sPre, sA, s0, initIRState],
    by simp [sF, sW, IRState.writeBuf, heff, sPre, sA, s0, initIRState]⟩
  · intro s hs
    rcases slotReg_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sF, sW, sPre, sA, s0, initIRState, IRInput.ofMachine, IRState.writeBuf, hinv.len65, hs1, hs2, hs3, hs4, hs14, hs15]
  · intro k
    have hsfScr : sF.scratchMem k = sW.scratchMem k := rfl
    rw [hsfScr]
    by_cases hk : k < 65
    · exact (hget k hk).symm
    · have hge : 65 ≤ k := by omega
      rw [list_getD_eq_default arr 0#64 (by simp [arr]; omega)]
      have hk0 : k ≠ 0 := by omega
      simp [sW, IRState.writeBuf, hk0]; exact htzHi k hge

/-- Helper: setting bit `s` in `acc` via `acc ||| (1#64 <<< (s % 64))`. -/
private theorem getLsbD_or_shl1 (acc : U64) (s j : Nat) (hs : s < 64) (hj : j < 64) :
    (acc ||| (1#64 <<< (s % 64))).getLsbD j = (acc.getLsbD j || decide (j = s)) := by
  rw [Nat.mod_eq_of_lt hs, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases hjs : j = s
  · subst hjs; simp [hj]
  · simp only [hjs, decide_false, Bool.or_false]
    by_cases hle : s ≤ j
    · have hpos : j - s ≠ 0 := by omega
      have h1 : (1#64 : U64).getLsbD (j - s) = false := by
        change Nat.testBit 1 (j - s) = false
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (j - s) ≥ 2 := Nat.le_self_pow hpos 2
        have hdiv : 1 / 2 ^ (j - s) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv]; rfl
      simp [hj, h1]
    · simp [hj, show ¬ (s ≤ j) by omega]

/-- Inductive loop proof for `encodeSortedAndReturn`. -/
private theorem encodeSorted_loop_spec (arr : List U64) (hinv : SortedSetInv arr)
    (len : Nat) (hlen : len = (arr.getD 0 0#64).toNat) :
    ∀ (rem i : Nat) (acc : U64) (ir : IRState),
      i + rem = 64 →
      i ≤ len →
      ir.slots 5 = 0#64 →
      ir.slots 6 = 1#64 →
      ir.slots 7 = BitVec.ofNat 64 len →
      ir.slots 8 = acc →
      ir.slots 9 = BitVec.ofNat 64 i →
      ir.slots 10 = (if i < len then 1#64 else 0#64) →
      (∀ k, k < 65 → ir.outMem k = arr.getD k 0#64) →
      (∀ s : Seat, acc.getLsbD s.val =
        (List.range i).any (fun j => arr.getD (j + 1) 0#64 == BitVec.ofNat 64 s.val)) →
      ∃ (acc' : U64) (ir' : IRState),
        evalIRStmt.evalWhile .machine rem 10
          (.seqList
            [ .assignBinOp 11 .add 9 6
            , .loadWord 12 .outBuf 11
            , .assignBinOp 13 .shl 6 12
            , .assignBinOp 8 .bitOr 8 13
            , .assignBinOp 9 .add 9 6
            , .assignBinOp 10 .ult 9 7
            ]) ir = .cont ir' ∧
        ir'.slots 5 = 0#64 ∧
        ir'.slots 8 = acc' ∧
        ir'.slots 15 = ir.slots 15 ∧
        ir'.effects = ir.effects ∧
        bitsetDenotes acc' = sortedSetDenotes arr
  | 0, i, acc, ir, hsum, hle, hs5, _, _, hs8, _, hs10, _, hacc => by
      have hi64 : i = 64 := by omega
      have hlen64 : len = 64 := by have := hinv.countLe; omega
      subst hi64; subst hlen64
      refine ⟨acc, ir, evalWhile_false _ 0 _ _ ir (by simp [hs10]), hs5, hs8, rfl, rfl, ?_⟩
      funext s; unfold bitsetDenotes sortedSetDenotes; rw [← hlen]; exact hacc s
  | rem + 1, i, acc, ir, hsum, hle, hs5, hs6, hs7, hs8, hs9, hs10, hout, hacc => by
      have hlenLe : len ≤ 64 := hlen ▸ hinv.countLe
      by_cases hilt : i < len
      · rw [evalWhile_true_succ _ rem _ _ ir (by simp [hs10, hilt])]
        let w := arr.getD (i + 1) 0#64
        have hwLt : w.toNat < 64 := hinv.elemLt i (by omega)
        have hread : ir.outMem (i + 1) = w := hout (i + 1) (by omega)
        have hip1 : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := bv64_toNat_ofNat_lt (by omega)
        let ir1 := ir.setSlot 11 (BitVec.ofNat 64 (i + 1))
        let ir2 := ir1.setSlot 12 w
        let ir3 := ir2.setSlot 13 (1#64 <<< (w.toNat % 64))
        let ir4 := ir3.setSlot 8 (acc ||| (1#64 <<< (w.toNat % 64)))
        let ir5 := ir4.setSlot 9 (BitVec.ofNat 64 (i + 1))
        let ir6 := ir5.setSlot 10 (if i + 1 < len then 1#64 else 0#64)
        have hbodyStep :
            evalIRStmt .machine
              (.seqList
                [ .assignBinOp 11 .add 9 6
                , .loadWord 12 .outBuf 11
                , .assignBinOp 13 .shl 6 12
                , .assignBinOp 8 .bitOr 8 13
                , .assignBinOp 9 .add 9 6
                , .assignBinOp 10 .ult 9 7
                ]) ir = .cont ir6 := by
          have h1 : evalIRStmt .machine (.assignBinOp 11 .add 9 6) ir = .cont ir1 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add (ir.slots 9) (ir.slots 6) = some (BitVec.ofNat 64 (i + 1)) by
                simp [evalIRBinOp, hs9, hs6, bv64_ofNat_add])
          have h2 : evalIRStmt .machine (.loadWord 12 .outBuf 11) ir1 = .cont ir2 := by
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [ir1, hip1]; unfold MAX_ARRAY_LEN; omega)]
            congr 1; simp [ir2, ir1, IRState.readBuf, hip1, hread]
          have h3 : evalIRStmt .machine (.assignBinOp 13 .shl 6 12) ir2 = .cont ir3 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .shl (ir2.slots 6) (ir2.slots 12) = some (1#64 <<< (w.toNat % 64)) by
                simp [ir2, ir1, evalIRBinOp, hs6])
          have h4 : evalIRStmt .machine (.assignBinOp 8 .bitOr 8 13) ir3 = .cont ir4 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .bitOr (ir3.slots 8) (ir3.slots 13) = some (acc ||| (1#64 <<< (w.toNat % 64))) by
                simp [ir3, ir2, ir1, evalIRBinOp, hs8])
          have h5 : evalIRStmt .machine (.assignBinOp 9 .add 9 6) ir4 = .cont ir5 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .add (ir4.slots 9) (ir4.slots 6) = some (BitVec.ofNat 64 (i + 1)) by
                simp [ir4, ir3, ir2, ir1, evalIRBinOp, hs9, hs6, bv64_ofNat_add])
          have h6 : evalIRStmt .machine (.assignBinOp 10 .ult 9 7) ir5 = .cont ir6 :=
            evalIRStmt_assignBinOp_some _ _ _ _ _ _
              (show evalIRBinOp .ult (ir5.slots 9) (ir5.slots 7) = some (if i + 1 < len then 1#64 else 0#64) by
                simp [ir5, ir4, ir3, ir2, ir1, evalIRBinOp, hs7, bv64_ult_ofNat (i + 1) len (by omega) (by omega)])
          simp only [IRStmt.seqList, evalIRStmt_seq, h1, h2, h3, h4, h5, h6]
        rw [hbodyStep]
        dsimp only
        have hnext := encodeSorted_loop_spec arr hinv len hlen rem (i + 1) (acc ||| (1#64 <<< (w.toNat % 64))) ir6
          (by omega) (by omega)
          (by simp [ir6, ir5, ir4, ir3, ir2, ir1, hs5])
          (by simp [ir6, ir5, ir4, ir3, ir2, ir1, hs6])
          (by simp [ir6, ir5, ir4, ir3, ir2, ir1, hs7])
          (by simp [ir6, ir5, ir4])
          (by simp [ir6, ir5])
          (by simp [ir6])
          hout
          (fun s => by
            rw [getLsbD_or_shl1 acc w.toNat s.val hwLt s.isLt, hacc s, List.range_succ, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false]
            congr 1
            have hwEq : (w == BitVec.ofNat 64 s.val) = decide (s.val = w.toNat) := by
              by_cases h : s.val = w.toNat
              · have hbv : w = BitVec.ofNat 64 s.val :=
                  BitVec.eq_of_toNat_eq (by rw [bv64_toNat_ofNat_lt (by omega), h])
                rw [decide_eq_true h, hbv, beq_self_eq_true]
              · have hne : w ≠ BitVec.ofNat 64 s.val := by
                  intro hbv; have := congrArg BitVec.toNat hbv; rw [bv64_toNat_ofNat_lt (by omega)] at this; omega
                rw [beq_false_of_ne hne, decide_eq_false h]
            exact hwEq.symm)
        obtain ⟨acc', ir', hlp', hs5', hs8', hs15', heff', hden'⟩ := hnext
        exact ⟨acc', ir', hlp', hs5', hs8', by simpa [ir6, ir5, ir4, ir3, ir2, ir1] using hs15', by simpa [ir6, ir5, ir4, ir3, ir2, ir1] using heff', hden'⟩
      · have hieq : i = len := by omega
        subst hieq
        refine ⟨acc, ir, evalWhile_false _ (rem + 1) _ _ ir (by simp [hs10]), hs5, hs8, rfl, rfl, ?_⟩
        funext s; unfold bitsetDenotes sortedSetDenotes; rw [← hlen]; exact hacc s

/-- Full specification of `encodeSortedAndReturn`: converts `outMem[0..64]` (`SortedSetInv`)
    back to `outMem[0] = newMask` with `bitsetDenotes newMask = sortedSetDenotes arr`! -/
private theorem encodeSortedAndReturn_spec (isOk : Bool) (valSlot : Slot) (arr : List U64)
    (hinv : SortedSetInv arr) (ir : IRState)
    (hout : ∀ k, k < 65 → ir.outMem k = arr.getD k 0#64) :
    ∃ (newMask : U64) (ret : IRHalted),
      evalIRStmt .machine (encodeSortedAndReturn isOk valSlot) ir = .halted ret ∧
      ret.status = (if isOk then 1#64 else 0#64) ∧
      ret.reply = ir.slots valSlot ∧
      ret.state.outMem 0 = newMask ∧
      ret.state.effects = ir.effects ∧
      bitsetDenotes newMask = sortedSetDenotes arr := by
  simp only [encodeSortedAndReturn, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignMov, evalIRStmt_assignConst]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [MAX_ARRAY_LEN])]
  dsimp only
  let len := (arr.getD 0 0#64).toNat
  have hlenLe : len ≤ 64 := hinv.countLe
  have h0eq : ir.outMem 0 = BitVec.ofNat 64 len := by
    rw [hout 0 (by decide)]
    apply BitVec.eq_of_toNat_eq; rw [bv64_toNat_ofNat_lt (by omega)]
  rw [evalIRStmt_assignBinOp_some _ _ _ _ _ _
    (show evalIRBinOp .ult _ _ = some (if 0 < len then 1#64 else 0#64) by
      simp [evalIRBinOp, IRState.readBuf, h0eq, bv64_ult_ofNat 0 len (by decide) (by omega)])]
  dsimp only
  let sA := (((ir.setSlot 15 (ir.slots valSlot)).setSlot 5 0#64).setSlot 6 1#64)
  have hload0 : sA.readBuf .outBuf (sA.slots 5).toNat = BitVec.ofNat 64 len := by
    simp [sA, IRState.readBuf, IRState.setSlot, h0eq]
  let sPre := (((sA.setSlot 7 (sA.readBuf .outBuf (sA.slots 5).toNat)).setSlot 8 0#64).setSlot 9 0#64).setSlot 10 (if 0 < len then 1#64 else 0#64)
  have hloop := encodeSorted_loop_spec arr hinv len rfl 64 0 0#64 sPre rfl (Nat.zero_le _)
    rfl rfl (by simpa [sPre] using hload0) rfl rfl rfl hout
    (fun s => by simp)
  obtain ⟨newMask, ir1, hlp, hs5, hs8, hs15, heff, hden⟩ := hloop
  simp only [IRStmt.seqList] at hlp
  rw [evalIRStmt_whileLoop, hlp]
  dsimp only
  rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by rw [hs5]; decide)]
  dsimp only
  cases isOk with
  | true =>
      simp only [↓reduceIte, evalIRStmt_returnOk_machine]
      exact ⟨newMask, _, rfl, rfl, by simpa [sPre, sA] using hs15,
        by simp [IRState.writeBuf, hs5, hs8], by simpa [IRState.writeBuf, sPre, sA] using heff, hden⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalIRStmt_returnReject_machine]
      exact ⟨newMask, _, rfl, rfl, by simpa [sPre, sA] using hs15,
        by simp [IRState.writeBuf, hs5, hs8], by simpa [IRState.writeBuf, sPre, sA] using heff, hden⟩

/-- Static check that `whileLoop` bodies contain no `.returnOk` / `.returnReject`. -/
noncomputable def noReturns : IRStmt → Bool
  | .nop => true
  | .seq a b => noReturns a && noReturns b
  | .ifThenElse _ t e => noReturns t && noReturns e
  | .whileLoop _ _ b => noReturns b
  | .returnOk _ => false
  | .returnReject _ => false
  | _ => true

private theorem evalIRStmt_noReturns_not_halted :
    ∀ (s : IRStmt), noReturns s = true → ∀ st r, evalIRStmt .machine s st ≠ .halted r := by
  intro s
  induction s with
  | nop => intro _ st r h; cases h
  | seq a b iha ihb =>
      intro hnr st r h; simp only [noReturns, Bool.and_eq_true] at hnr
      unfold evalIRStmt at h
      cases ha : evalIRStmt .machine a st with
      | fault => simp [ha] at h
      | halted r0 => exact iha hnr.1 st r0 ha
      | cont st1 => simp only [ha] at h; exact ihb hnr.2 st1 r h
  | assignConst _ _ => intro _ st r h; cases h
  | assignMov _ _ => intro _ st r h; cases h
  | assignBinOp _ _ _ _ => intro _ st r h; unfold evalIRStmt at h; split at h <;> cases h
  | select _ _ _ _ => intro _ st r h; cases h
  | loadWord _ _ _ => intro _ st r h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | storeWord _ _ _ => intro _ st r h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | emitEffect _ _ _ _ => intro _ st r h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | ifThenElse _ t e iht ihe =>
      intro hnr st r h; simp only [noReturns, Bool.and_eq_true] at hnr
      unfold evalIRStmt at h; split at h
      · exact iht hnr.1 st r h
      · exact ihe hnr.2 st r h
  | whileLoop b c body ihb =>
      intro hnr st r h; simp only [noReturns] at hnr
      have hgen : ∀ fuel st0, evalWhileFuel (evalIRStmt .machine body) fuel c st0 ≠ .halted r := by
        intro fuel; induction fuel with
        | zero => intro st0 hw; unfold evalWhileFuel at hw; split at hw <;> cases hw
        | succ f ihf =>
            intro st0 hw; unfold evalWhileFuel at hw
            split at hw
            · cases hb : evalIRStmt .machine body st0 with
              | fault => simp [hb] at hw
              | halted r0 => exact ihb hnr st0 r0 hb
              | cont st1 => simp only [hb] at hw; exact ihf st1 hw
            · cases hw
      exact hgen b st h
  | returnOk _ => intro hnr; cases hnr
  | returnReject _ => intro hnr; cases hnr

/-- Check that a statement never accesses `.scratchBuf`, has no returns on the left of `.seq`,
    and has no returns inside `whileLoop`. -/
noncomputable def safeForInToScr : IRStmt → Bool
  | .nop => true
  | .seq a b => noReturns a && safeForInToScr a && safeForInToScr b
  | .ifThenElse _ t e => safeForInToScr t && safeForInToScr e
  | .whileLoop _ _ b => noReturns b && safeForInToScr b
  | .loadWord _ .scratchBuf _ => false
  | .storeWord .scratchBuf _ _ => false
  | _ => true

/-- Generic simulation lemma for `remapInToScratchAndReturn` whenever `inBuf` accesses
    stay within `< 65` (guaranteed when `s1.inMem k = 0#64` for `k ≥ 65` AND `s2.scratchMem k = 0#64`
    for `k ≥ 65`, which holds identically for `initIRState` and `decodeMaskToSortedStmt`!). -/
private def RelInToScrFull (s1 s2 : IRState) : Prop :=
  (∀ s, s < MAX_SLOTS → s2.slots s = s1.slots s) ∧
  (∀ k, s2.scratchMem k = s1.inMem k) ∧
  s2.outMem = s1.outMem ∧
  s2.effects = s1.effects

private theorem evalWhileFuel_remapInFull (onOk onRej : Slot → IRStmt) (body : IRStmt)
    (ih : ∀ s1 s2, RelInToScrFull s1 s2 →
      ∀ s1', evalIRStmt .machine body s1 = .cont s1' →
        ∃ s2', evalIRStmt .machine (remapInToScratchAndReturn onOk onRej body) s2 = .cont s2' ∧ RelInToScrFull s1' s2') :
    ∀ (fuel : Nat) (cond : Slot), cond < MAX_SLOTS → ∀ (s1 s2 : IRState), RelInToScrFull s1 s2 →
      ∀ s1', evalWhileFuel (evalIRStmt .machine body) fuel cond s1 = .cont s1' →
        ∃ s2', evalWhileFuel (evalIRStmt .machine (remapInToScratchAndReturn onOk onRej body)) fuel cond s2 = .cont s2' ∧
          RelInToScrFull s1' s2'
  | 0, cond, hc, s1, s2, hrel, s1', h => by
      unfold evalWhileFuel at h
      cases hq : (s1.slots cond != 0#64) with
      | true => simp [hq] at h
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h; subst h
          exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1 cond hc, hq], hrel⟩
  | fuel + 1, cond, hc, s1, s2, hrel, s1', h => by
      unfold evalWhileFuel at h
      cases hq : (s1.slots cond != 0#64) with
      | false =>
          simp only [hq, Bool.false_eq_true, ↓reduceIte, IRStepResult.cont.injEq] at h; subst h
          exact ⟨s2, by unfold evalWhileFuel; simp [hrel.1 cond hc, hq], hrel⟩
      | true =>
          simp only [hq, ↓reduceIte] at h
          cases hb : evalIRStmt .machine body s1 with
          | fault => simp [hb] at h
          | halted _ => simp [hb] at h
          | cont s1a =>
              simp only [hb] at h
              obtain ⟨s2a, hb2, hrelA⟩ := ih s1 s2 hrel s1a hb
              obtain ⟨s2f, hw2, hrelF⟩ := evalWhileFuel_remapInFull onOk onRej body ih fuel cond hc s1a s2a hrelA s1' h
              exact ⟨s2f, by unfold evalWhileFuel; simp [hrel.1 cond hc, hq, hb2, hw2], hrelF⟩

private theorem evalIRStmt_remapInToScr (onOk onRej : Slot → IRStmt) :
    ∀ (stmt : IRStmt), stmt.wfSlots → safeForInToScr stmt = true →
      ∀ (s1 s2 : IRState), RelInToScrFull s1 s2 →
      (∀ s1', evalIRStmt .machine stmt s1 = .cont s1' →
        ∃ s2', evalIRStmt .machine (remapInToScratchAndReturn onOk onRej stmt) s2 = .cont s2' ∧
          RelInToScrFull s1' s2') ∧
      (∀ r1, evalIRStmt .machine stmt s1 = .halted r1 →
        ∃ (isOk : Bool) (vSlot : Slot) (s2h : IRState),
          vSlot < MAX_SLOTS ∧
          r1.status = (if isOk then 1#64 else 0#64) ∧
          r1.reply = r1.state.slots vSlot ∧
          RelInToScrFull r1.state s2h ∧
          evalIRStmt .machine (remapInToScratchAndReturn onOk onRej stmt) s2 =
            evalIRStmt .machine (if isOk then onOk vSlot else onRej vSlot) s2h)
  | .nop, _, _, s1, s2, hrel =>
      ⟨fun _ h => by cases h; exact ⟨s2, rfl, hrel⟩, fun _ h => by cases h⟩
  | .seq a b, ⟨hwa, hwb⟩, hsf, s1, s2, hrel => by
      simp only [safeForInToScr, Bool.and_eq_true] at hsf
      have iha := evalIRStmt_remapInToScr onOk onRej a hwa hsf.1.2 s1 s2 hrel
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases ha : evalIRStmt .machine a s1 with
        | fault => simp [ha] at h
        | halted _ => simp [ha] at h
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨s2b, hb2, hrelB⟩ := (evalIRStmt_remapInToScr onOk onRej b hwb hsf.2 s1a s2a hrelA).1 s1' h
            exact ⟨s2b, by simp [remapInToScratchAndReturn, evalIRStmt_seq, ha2, hb2], hrelB⟩
      · intro r1 h; unfold evalIRStmt at h
        cases ha : evalIRStmt .machine a s1 with
        | fault => simp [ha] at h
        | halted r0 =>
            exact absurd ha (evalIRStmt_noReturns_not_halted a hsf.1.1 s1 r0)
        | cont s1a =>
            simp only [ha] at h
            obtain ⟨s2a, ha2, hrelA⟩ := iha.1 s1a ha
            obtain ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH, hev⟩ :=
              (evalIRStmt_remapInToScr onOk onRej b hwb hsf.2 s1a s2a hrelA).2 r1 h
            exact ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH,
              by simp [remapInToScratchAndReturn, evalIRStmt_seq, ha2, hev]⟩
  | .assignConst d v, _, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ =>
      ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d v, rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
          hsc, hout, heff⟩,
       fun _ h => by cases h⟩
  | .assignMov d src, ⟨_, hsrc⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ =>
      ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (s2.slots src), rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hsl src hsrc],
          hsc, hout, heff⟩,
       fun _ h => by cases h⟩
  | .assignBinOp d op l r, ⟨_, hl, hr⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hv : evalIRBinOp op (s1.slots l) (s1.slots r) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResult.cont.injEq] at h; subst h
            exact ⟨s2.setSlot d v, by unfold remapInToScratchAndReturn evalIRStmt; simp [hsl l hl, hsl r hr, hv],
              fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
              hsc, hout, heff⟩
      · intro _ h; unfold evalIRStmt at h; split at h <;> cases h
  | .select d c t f, ⟨_, hc, ht, hf⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ =>
      ⟨fun _ h => by
        cases h
        exact ⟨s2.setSlot d (if s2.slots c != 0#64 then s2.slots t else s2.slots f), rfl,
          fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs, hsl c hc, hsl t ht, hsl f hf],
          hsc, hout, heff⟩,
       fun _ h => by cases h⟩
  | .loadWord d buf idx, ⟨_, hidx⟩, hsf, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hk; cases h
          cases buf with
          | scratchBuf => simp [safeForInToScr] at hsf
          | inBuf =>
              exact ⟨s2.setSlot d (s1.readBuf .inBuf (s1.slots idx).toNat),
                by unfold remapInToScratchAndReturn evalIRStmt; dsimp only; rw [hsl idx hidx]; simp [hk, IRState.readBuf, hsc],
                fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
                hsc, hout, heff⟩
          | outBuf =>
              exact ⟨s2.setSlot d (s1.readBuf .outBuf (s1.slots idx).toNat),
                by unfold remapInToScratchAndReturn evalIRStmt; dsimp only; rw [hsl idx hidx]; simp [hk, IRState.readBuf, hout],
                fun s hs => by by_cases hsd : s = d <;> simp [IRState.setSlot, hsd, hsl s hs],
                hsc, hout, heff⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .storeWord buf idx val, ⟨hidx, hval⟩, hsf, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      cases buf with
      | scratchBuf => simp [safeForInToScr] at hsf
      | outBuf =>
          constructor
          · intro s1' h; unfold evalIRStmt at h; dsimp only at h
            split at h
            · rename_i hk; cases h
              exact ⟨s2.writeBuf .outBuf (s1.slots idx).toNat (s1.slots val),
                by unfold remapInToScratchAndReturn evalIRStmt; simp [hsl idx hidx, hsl val hval, hk],
                hsl, hsc, by simp [IRState.writeBuf, hout], heff⟩
            · cases h
          · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .emitEffect t a0 a1 a2, ⟨ht, h0, h1, h2⟩, _, s1, s2, ⟨hsl, hsc, hout, heff⟩ => by
      constructor
      · intro s1' h; unfold evalIRStmt at h; dsimp only at h
        split at h
        · rename_i hlt; cases h
          exact ⟨s2.pushEffect { tag := s1.slots t, arg0 := s1.slots a0, arg1 := s1.slots a1, arg2 := s1.slots a2 },
            by unfold remapInToScratchAndReturn evalIRStmt; simp [heff, hlt, hsl t ht, hsl a0 h0, hsl a1 h1, hsl a2 h2],
            hsl, hsc, hout, by simp [IRState.pushEffect, heff]⟩
        · cases h
      · intro _ h; unfold evalIRStmt at h; dsimp only at h; split at h <;> cases h
  | .ifThenElse c t e, ⟨hc, hwt, hwe⟩, hsf, s1, s2, hrel => by
      simp only [safeForInToScr, Bool.and_eq_true] at hsf
      constructor
      · intro s1' h; unfold evalIRStmt at h
        cases hq : (s1.slots c != 0#64) with
        | true =>
            simp only [hq, ↓reduceIte] at h
            obtain ⟨s2', ht2, hrel'⟩ := (evalIRStmt_remapInToScr onOk onRej t hwt hsf.1 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapInToScratchAndReturn evalIRStmt; simp [hrel.1 c hc, hq, ht2], hrel'⟩
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s2', he2, hrel'⟩ := (evalIRStmt_remapInToScr onOk onRej e hwe hsf.2 s1 s2 hrel).1 s1' h
            exact ⟨s2', by unfold remapInToScratchAndReturn evalIRStmt; simp [hrel.1 c hc, hq, he2], hrel'⟩
      · intro r1 h; unfold evalIRStmt at h
        cases hq : (s1.slots c != 0#64) with
        | true =>
            simp only [hq, ↓reduceIte] at h
            obtain ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH, hev⟩ :=
              (evalIRStmt_remapInToScr onOk onRej t hwt hsf.1 s1 s2 hrel).2 r1 h
            exact ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH,
              by rw [show evalIRStmt .machine (remapInToScratchAndReturn onOk onRej (.ifThenElse c t e)) s2 =
                     if (s2.slots c != 0#64) then evalIRStmt .machine (remapInToScratchAndReturn onOk onRej t) s2
                     else evalIRStmt .machine (remapInToScratchAndReturn onOk onRej e) s2 from rfl,
                     hrel.1 c hc, hq]
                 simpa only [↓reduceIte] using hev⟩
        | false =>
            simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH, hev⟩ :=
              (evalIRStmt_remapInToScr onOk onRej e hwe hsf.2 s1 s2 hrel).2 r1 h
            exact ⟨isOk, vSlot, s2h, hv, hst, hrep, hrelH,
              by rw [show evalIRStmt .machine (remapInToScratchAndReturn onOk onRej (.ifThenElse c t e)) s2 =
                     if (s2.slots c != 0#64) then evalIRStmt .machine (remapInToScratchAndReturn onOk onRej t) s2
                     else evalIRStmt .machine (remapInToScratchAndReturn onOk onRej e) s2 from rfl,
                     hrel.1 c hc, hq]
                 simpa only [Bool.false_eq_true, ↓reduceIte] using hev⟩
  | .whileLoop b c body, ⟨hc, hwb⟩, hsf, s1, s2, hrel => by
      simp only [safeForInToScr, Bool.and_eq_true] at hsf
      have ih := fun sa sb hr => (evalIRStmt_remapInToScr onOk onRej body hwb hsf.2 sa sb hr).1
      constructor
      · intro s1' h
        exact evalWhileFuel_remapInFull onOk onRej body ih b c hc s1 s2 hrel s1' h
      · intro r1 h
        exact absurd h (evalIRStmt_noReturns_not_halted (.whileLoop b c body) hsf.1 s1 r1)
  | .returnOk v, hv, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases h),
       fun r1 h => (by
         cases h
         exact ⟨true, v, s2, hv, rfl, rfl, hrel, rfl⟩)⟩
  | .returnReject e, he, _, s1, s2, hrel =>
      ⟨fun _ h => (by cases h),
       fun r1 h => (by
         cases h
         exact ⟨false, e, s2, he, rfl, rfl, hrel, rfl⟩)⟩

/-- Static check that every execution path of `stmt` ends in `.returnOk` or `.returnReject`. -/
noncomputable def alwaysHalts : IRStmt → Bool
  | .seq a b => alwaysHalts a || alwaysHalts b
  | .ifThenElse _ t e => alwaysHalts t && alwaysHalts e
  | .returnOk _ => true
  | .returnReject _ => true
  | _ => false

private theorem evalIRStmt_alwaysHalts_ne_cont :
    ∀ (s : IRStmt), alwaysHalts s = true → ∀ st s', evalIRStmt .machine s st ≠ .cont s' := by
  intro s
  induction s with
  | seq a b iha ihb =>
      intro ha st s' h; simp only [alwaysHalts, Bool.or_eq_true] at ha
      unfold evalIRStmt at h
      cases h1 : evalIRStmt .machine a st with
      | fault => simp [h1] at h
      | halted _ => simp [h1] at h
      | cont st1 =>
          simp only [h1] at h
          rcases ha with ha1 | hb1
          · exact iha ha1 st st1 h1
          · exact ihb hb1 st1 s' h
  | ifThenElse _ t e iht ihe =>
      intro ha st s' h; simp only [alwaysHalts, Bool.and_eq_true] at ha
      unfold evalIRStmt at h; split at h
      · exact iht ha.1 st s' h
      · exact ihe ha.2 st s' h
  | returnOk _ => intro _ st s' h; cases h
  | returnReject _ => intro _ st s' h; cases h
  | _ => intro ha; cases ha

theorem seatsSortedSetInterchangeIR_eval_spec (mask : U64) (inp : SeatsInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res,
      evalIRProg seatsSortedSetInterchangeIR (IRInput.ofMachine [mask] cmd a0 a1 a2) = some res ∧
      seatsAbstractContract.step (bitsetDenotes mask) inp
        (bitsetDenotes (res.outWords.getD 0 0#64))
        (decodeSeatsOutcome res.status res.reply) res.effects ∧
      (res.status = 1#64 ∨ res.status = 0#64) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  -- Step 1: decode `mask` into 65-word `SortedSetInv` array `arr` in `scratchBuf`
  obtain ⟨arr, s1, hdec, hinv, hdenArr, hslotsEq, hscrEq, houtZ, heffZ⟩ :=
    decodeMaskToSorted_spec mask cmd a0 a1 a2
  -- Step 2: invoke UNCHANGED `WrelaIRSpecLib.seatsSortedSetIR_eval_spec` on `arr`!
  have hsorted := seatsSortedSetIR_eval_spec arr hinv inp
  dsimp only at hsorted; rw [hargs] at hsorted; dsimp only at hsorted
  obtain ⟨resS, hevalS, hinv', hstepA⟩ := hsorted
  let sInitArr := initIRState (IRInput.ofMachine arr cmd a0 a1 a2)
  have hsafe : safeForInToScr seatsSortedSetIR.body = true := by decide
  have hhalts : alwaysHalts seatsSortedSetIR.body = true := by decide
  have hrelInit : RelInToScrFull sInitArr s1 :=
    ⟨hslotsEq, hscrEq, houtZ, heffZ⟩
  have hnoCont : ∀ s', evalIRStmt .machine seatsSortedSetIR.body sInitArr ≠ .cont s' :=
    evalIRStmt_alwaysHalts_ne_cont seatsSortedSetIR.body hhalts sInitArr
  unfold evalIRProg at hevalS
  change (match evalIRStmt .machine seatsSortedSetIR.body sInitArr with
    | .halted ret => some { status := ret.status, reply := ret.reply, outWords := readIROutWords ret.state 65, effects := ret.state.effects }
    | .cont st' => some { status := 0#64, reply := 0#64, outWords := readIROutWords st' 65, effects := st'.effects }
    | .fault => none) = some resS at hevalS
  cases hstS : evalIRStmt .machine seatsSortedSetIR.body sInitArr with
  | fault => simp [hstS] at hevalS
  | cont sC => exact absurd hstS (hnoCont sC)
  | halted r1 =>
      simp only [hstS, Option.some.injEq] at hevalS
      subst hevalS
      -- Step 2b: transfer `seatsSortedSetIR.body` from `inBuf` to `scratchBuf` via `evalIRStmt_remapInToScr`!
      obtain ⟨isOk, vSlot, s2h, hvSlot, hr1St, hr1Rep, hrelH, hremEv⟩ :=
        (evalIRStmt_remapInToScr (encodeSortedAndReturn true) (encodeSortedAndReturn false)
          seatsSortedSetIR.body seatsSortedSetIR_wf.1 hsafe sInitArr s1 hrelInit).2 r1 hstS
      -- Step 3: encode `s2h.outMem[0..64]` (`SortedSetInv`) back to `outBuf[0]`!
      have houtMatch : ∀ k, k < 65 → s2h.outMem k = (readIROutWords r1.state 65).getD k 0#64 := by
        intro k hk; rw [hrelH.2.2.1, readIROutWords_getD r1.state 65 k hk]
      obtain ⟨newMask, retF, hencF, hretSt, hretRep, hretOut0, hretEff, hdenNew⟩ :=
        encodeSortedAndReturn_spec isOk vSlot (readIROutWords r1.state 65) hinv' s2h houtMatch
      have hbodyEv :
          evalIRStmt .machine seatsSortedSetInterchangeIR.body
            (initIRState (IRInput.ofMachine [mask] cmd a0 a1 a2)) = .halted retF := by
        change evalIRStmt .machine (.seq decodeMaskToSortedStmt _) _ = _
        rw [evalIRStmt_seq, hdec]
        dsimp only
        rw [hremEv]
        cases isOk <;> exact hencF
      refine ⟨{ status := retF.status, reply := retF.reply,
                outWords := readIROutWords retF.state 1, effects := retF.state.effects },
        by unfold evalIRProg; dsimp only; rw [show seatsSortedSetInterchangeIR.mode = .machine from rfl, hbodyEv]; rfl,
        ?_, by cases isOk <;> simp [hretSt]⟩
      have hout0 : (readIROutWords retF.state 1).getD 0 0#64 = newMask := by
        rw [readIROutWords_getD retF.state 1 0 (by decide)]; exact hretOut0
      have hrepEq : retF.reply = r1.reply := by
        rw [hretRep, hrelH.1 vSlot hvSlot, hr1Rep]
      have hstEq : retF.status = r1.status := by rw [hretSt, hr1St]
      have heffEq : retF.state.effects = r1.state.effects := by rw [hretEff, hrelH.2.2.2]
      rw [hout0, hdenNew, hrepEq, hstEq, heffEq, ← hdenArr]
      exact hstepA

/-- **Canonical Compiled RV64IM Words & Headroom** for all 4 shared IR programs. -/
noncomputable def rv64CanonSearchArgminWords  : List InstWord := compileIRToRv64Canon searchArgminIR
noncomputable def rv64CanonFundedLedgerWords  : List InstWord := compileIRToRv64Canon fundedLedgerCanonIR
noncomputable def rv64CanonSeatsBitsetWords   : List InstWord := compileIRToRv64Canon seatsBitsetIR
noncomputable def rv64CanonSeatsSortedSetWords : List InstWord := compileIRToRv64Canon seatsSortedSetInterchangeIR

theorem rv64CanonSearchArgminWords_headroom  : rv64CanonSearchArgminWords.length  ≤ 510 := by
  unfold rv64CanonSearchArgminWords; rw [compileIRToRv64Canon_length]; decide
theorem rv64CanonFundedLedgerWords_headroom  : rv64CanonFundedLedgerWords.length  ≤ 510 := by
  unfold rv64CanonFundedLedgerWords; rw [compileIRToRv64Canon_length]; decide
theorem rv64CanonSeatsBitsetWords_headroom   : rv64CanonSeatsBitsetWords.length   ≤ 510 := by
  unfold rv64CanonSeatsBitsetWords; rw [compileIRToRv64Canon_length]; decide
theorem rv64CanonSeatsSortedSetWords_headroom : rv64CanonSeatsSortedSetWords.length ≤ 510 := by
  unfold rv64CanonSeatsSortedSetWords; rw [compileIRToRv64Canon_length]; decide

end WrelaIRToRv64
