/-
  Wrela.Constitution.Bridge: Flat-memory & relocatable RV64IM ABI bridge connecting
  pure mathematical `Wrela.Semantics` and `Wrela.Constitution.Defaults` to
  `Wrela.Isa.Rv64`.
-/
import Wrela.Semantics
import Wrela.Constitution.Defaults
import Wrela.Isa.Rv64

namespace Wrela.Constitution

open Wrela.Semantics
open Wrela.Isa.Rv64

/-! ## Unified Monotone Four-Axis Cost Bounds -/

/-- Single-axis rational / logarithmic / quadratic cost bound (`1 ≤ linDen`).
    Evaluated at size `n` as `ceilDiv (linNum * n) linDen + logMul * natLog2 n + quadMul * n^2 + constVal`. -/
structure AxisBound where
  linNum   : Nat := 0
  linDen   : Nat := 1
  logMul   : Nat := 0
  quadMul  : Nat := 0
  constVal : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Well-formedness of an `AxisBound`: positive rational denominator. -/
def AxisBound.valid (a : AxisBound) : Prop :=
  1 ≤ a.linDen

instance (a : AxisBound) : Decidable a.valid :=
  inferInstanceAs (Decidable (1 ≤ a.linDen))

/-- Evaluate an `AxisBound` at input size `n`. -/
def AxisBound.eval (a : AxisBound) (n : Nat) : Nat :=
  ceilDiv (a.linNum * n) a.linDen + a.logMul * natLog2 n + a.quadMul * n * n + a.constVal

/-- Unified four-axis upper bound over RV64IM `CostVec`. -/
structure CostBound where
  alu    : AxisBound
  mem    : AxisBound
  branch : AxisBound
  mulDiv : AxisBound
  deriving DecidableEq, BEq, Repr

/-- Well-formedness of a `CostBound`: all four axis denominators are positive (`≥ 1`). -/
def CostBound.valid (b : CostBound) : Prop :=
  b.alu.valid ∧ b.mem.valid ∧ b.branch.valid ∧ b.mulDiv.valid

instance (b : CostBound) : Decidable b.valid :=
  inferInstanceAs (Decidable (b.alu.valid ∧ b.mem.valid ∧ b.branch.valid ∧ b.mulDiv.valid))

/-- Evaluate a `CostBound` at input size `n`. -/
def CostBound.eval (b : CostBound) (n : Nat) : CostVec :=
  { alu    := b.alu.eval n
    mem    := b.mem.eval n
    branch := b.branch.eval n
    mulDiv := b.mulDiv.eval n }

/-- Total instruction step upper bound across all four axes at input size `n`. -/
def CostBound.totalSteps (b : CostBound) (n : Nat) : Nat :=
  (b.eval n).total

/-- Strict Pareto dominance of bound `a` over bound `b` at input size `n`. -/
def CostBound.dominatesAt (n : Nat) (a b : CostBound) : Prop :=
  (a.eval n).le (b.eval n) ∧ a.eval n ≠ b.eval n

@[simp] theorem CostBound.eval_alu (b : CostBound) (n : Nat) :
    (b.eval n).alu = b.alu.eval n := rfl
@[simp] theorem CostBound.eval_mem (b : CostBound) (n : Nat) :
    (b.eval n).mem = b.mem.eval n := rfl
@[simp] theorem CostBound.eval_branch (b : CostBound) (n : Nat) :
    (b.eval n).branch = b.branch.eval n := rfl
@[simp] theorem CostBound.eval_mulDiv (b : CostBound) (n : Nat) :
    (b.eval n).mulDiv = b.mulDiv.eval n := rfl

/-! ## Relocatable Flat-Memory RV64IM Calling Conventions -/

/-- Parameterized execution frame for standalone and modularly composed RV64IM binaries. -/
structure RelocatableFrame where
  codeBase    : Word
  inBase      : Word
  outBase     : Word
  effectBase  : Word
  scratchBase : Word
  haltAddr    : Word
  spInit      : Word
  deriving DecidableEq, BEq, Repr

/-- Standard top-level Wrela flat-memory ABI frame (`wrela/GRAMMAR.md`). -/
def standardFrame : RelocatableFrame :=
  { codeBase    := CODE_BASE
    inBase      := IN_BASE
    outBase     := OUT_BASE
    effectBase  := EFFECT_BASE
    scratchBase := SCRATCH_BASE
    haltAddr    := HALT_ADDR
    spInit      := INIT_SP }

/-- Register metadata vector `arrayLengths ++ scalars` passed in `x11..x15` for pure specs. -/
def pureMetaArgs (inp : PureInput) : List Word :=
  (inp.arrays.map (fun a => BitVec.ofNat 64 a.length)) ++ inp.scalars

/-- Initial register file for pure specifications at an arbitrary `RelocatableFrame`. -/
def initPureRegsAt (frame : RelocatableFrame) (inp : PureInput) : Reg → Word :=
  let metaArgs := pureMetaArgs inp
  fun r => match r with
    | .x1  => frame.haltAddr
    | .x2  => frame.spInit
    | .x10 => frame.inBase
    | .x11 => metaArgs.getD 0 0#64
    | .x12 => metaArgs.getD 1 0#64
    | .x13 => metaArgs.getD 2 0#64
    | .x14 => metaArgs.getD 3 0#64
    | .x15 => metaArgs.getD 4 0#64
    | .x16 => frame.outBase
    | _    => 0#64

/-- Initial RV64IM machine state for pure specifications at an arbitrary `RelocatableFrame`. -/
def initPureStateAtFrame (frame : RelocatableFrame) (words : List InstWord)
    (inp : PureInput) : MachineState :=
  { regs := initPureRegsAt frame inp
    mem  := initMemWords frame.inBase inp.arrays.flatten
    code := loadWords frame.codeBase words
    pc   := frame.codeBase
    cost := CostVec.zero }

/-- Initial RV64IM machine state for pure specifications at `standardFrame`. -/
def initPureState (words : List InstWord) (inp : PureInput) : MachineState :=
  initPureStateAtFrame standardFrame words inp

/-- Initial register file for machine and composite specifications at `frame`. -/
def initMachineRegsAt (frame : RelocatableFrame) (stLen : Nat)
    (cmd a0 a1 a2 : Word) : Reg → Word
  | .x1  => frame.haltAddr
  | .x2  => frame.spInit
  | .x10 => frame.inBase
  | .x11 => BitVec.ofNat 64 stLen
  | .x12 => cmd
  | .x13 => a0
  | .x14 => a1
  | .x15 => a2
  | .x16 => frame.outBase
  | .x17 => frame.effectBase
  | _    => 0#64

/-- Initial RV64IM machine state for machine and composite specifications at `frame`. -/
def initMachineStateAtFrame (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) : MachineState :=
  { regs := initMachineRegsAt frame st.length cmd a0 a1 a2
    mem  := initMemWords frame.inBase st
    code := loadWords frame.codeBase words
    pc   := frame.codeBase
    cost := CostVec.zero }

/-- Initial RV64IM machine state for machine and composite specifications at `standardFrame`. -/
def initMachineState (words : List InstWord) (st : List Word)
    (cmd a0 a1 a2 : Word) : MachineState :=
  initMachineStateAtFrame standardFrame words st cmd a0 a1 a2

/-- Read `count` contiguous little-endian `U64` output words starting at `outBase`. -/
def readOutWordsAt (outBase : Word) (m : Word → BitVec 8) (count : Nat) : List Word :=
  (List.range count).map (fun k => readDword m (outBase + BitVec.ofNat 64 (8 * k)))

/-- Read `count` contiguous little-endian `U64` output words from `OUT_BASE`. -/
def readOutWords (m : Word → BitVec 8) (count : Nat) : List Word :=
  readOutWordsAt OUT_BASE m count

/-- Read canonical 4-word `EffectRecord` at slot `idx` (`effectBase + 32 * idx`). -/
def readEffectAt (effectBase : Word) (m : Word → BitVec 8) (idx : Nat) : EffectRecord :=
  let base := effectBase + BitVec.ofNat 64 (32 * idx)
  { tag  := readDword m base
    arg0 := readDword m (base + 8#64)
    arg1 := readDword m (base + 16#64)
    arg2 := readDword m (base + 24#64) }

/-- Read `count` canonical `EffectRecord`s starting at `effectBase`. -/
def readEffectsAt (effectBase : Word) (m : Word → BitVec 8) (count : Nat) : List EffectRecord :=
  (List.range count).map (readEffectAt effectBase m)

/-- Read `count` canonical `EffectRecord`s from `EFFECT_BASE`. -/
def readEffects (m : Word → BitVec 8) (count : Nat) : List EffectRecord :=
  readEffectsAt EFFECT_BASE m count

/-! ## Foundational Proof Obligations -/

/-- Maximum RV64IM instruction word count between `CODE_BASE` (`0x80000000`) and
    `START_ADDR` (`0x80000ff0`). -/
def MAX_CODE_WORDS : Nat := 1020

/-- Total correctness and resource-bound obligation for a candidate RV64IM binary
    executing inside `frame` against a canonical `WrelaSpec`. -/
def TotalCorrectAtFrame (frame : RelocatableFrame) (spec : WrelaSpec)
    (words : List InstWord) (bound : CostBound) : Prop :=
  match spec with
  | .pure d =>
    bound.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    ∀ (inp : PureInput),
      pureDomain d inp →
      ∃ steps s',
        stepN steps (initPureStateAtFrame frame words inp) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize inp.arrays)) ∧
        denotePureValid d inp
          (if d.outIsArray then readOutWordsAt frame.outBase s'.mem d.outWords
           else [s'.getReg .x10])
  | .machine d =>
    bound.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    ∀ (st : List Word) (cmd a0 a1 a2 : Word),
      machineDomain d st →
      ∃ steps s',
        stepN steps (initMachineStateAtFrame frame words st cmd a0 a1 a2) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (machineStateLen d)) ∧
        (s'.getReg .x12).toNat ≤ d.maxEffects ∧
        machineDomain d (readOutWordsAt frame.outBase s'.mem (machineStateLen d)) ∧
        denoteMachineValid d st cmd a0 a1 a2
          { status    := s'.getReg .x10
            reply     := s'.getReg .x11
            postState := readOutWordsAt frame.outBase s'.mem (machineStateLen d)
            effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }
  | .compose d =>
    bound.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    (∀ (c : Nat) (hc : c < d.children.length) (st : List Word) (cmd a0 a1 a2 : Word)
        (out : MachineOutput),
      machineDomain (d.children[c]'hc) st →
      denoteMachineValid (d.children[c]'hc) st cmd a0 a1 a2 out →
      machineDomain (d.children[c]'hc) out.postState) ∧
    ∀ (st : List Word) (cmd a0 a1 a2 : Word),
      composeDomain d st →
      ∃ steps s',
        stepN steps (initMachineStateAtFrame frame words st cmd a0 a1 a2) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (composeStateLen d)) ∧
        (s'.getReg .x12).toNat ≤ d.maxEffects ∧
        composeDomain d (readOutWordsAt frame.outBase s'.mem (composeStateLen d)) ∧
        denoteComposeValid d st cmd a0 a1 a2
          { status    := s'.getReg .x10
            reply     := s'.getReg .x11
            postState := readOutWordsAt frame.outBase s'.mem (composeStateLen d)
            effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }

/-- Total correctness obligation at the standard top-level ABI frame. -/
def TotalCorrect (spec : WrelaSpec) (words : List InstWord) (bound : CostBound) : Prop :=
  TotalCorrectAtFrame standardFrame spec words bound

/-- Monotone step-budget admissibility obligation. -/
def WithinBudget (spec : WrelaSpec) (bound : CostBound) : Prop :=
  match spec with
  | .pure d =>
    bound.valid ∧ d.budget.valid ∧
    let (lo, hi) := pureSizeRange d
    ∀ n, lo ≤ n → n ≤ hi → bound.totalSteps n ≤ d.budget.eval n
  | .machine d =>
    bound.valid ∧ d.budget.valid ∧
    bound.totalSteps (machineStateLen d) ≤ d.budget.eval (machineStateLen d)
  | .compose d =>
    bound.valid ∧ d.budget.valid ∧
    bound.totalSteps (composeStateLen d) ≤ d.budget.eval (composeStateLen d)

/-- Inherent constitutional non-vacuity obligation exported into `Wrela.Constitution`. -/
def NonVacuous (spec : WrelaSpec) : Prop :=
  Wrela.Semantics.specNonVacuous spec

/-! ## Relocatable Assume-Guarantee Frame Composition -/

/-- True iff byte address `a` lies in `[base, base + len)` (without wraparound). -/
def inAddrRange (base : Word) (len : Nat) (a : Word) : Bool :=
  decide (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len)

/-- Two memory region predicates are disjoint. -/
def MemDisjoint (r1 r2 : Word → Bool) : Prop :=
  ∀ a : Word, r1 a = true → r2 a = false

/-- Host code memory agrees with `loadWords codeBase words` on `[codeBase, codeBase + 4 * words.length)`. -/
def CodeExtends (hostCode : Word → Option InstWord) (codeBase : Word)
    (words : List InstWord) : Prop :=
  ∀ a : Word, inAddrRange codeBase (4 * words.length) a = true →
    hostCode a = loadWords codeBase words a

/-- Two byte memories agree at every address in `region`. -/
def MemAgreesOn (region : Word → Bool) (m1 m2 : Word → BitVec 8) : Prop :=
  ∀ a : Word, region a = true → m1 a = m2 a

/-- Memory transition `m ↦ m'` leaves every byte outside `writeRegion` untouched. -/
def FramePreserves (writeRegion : Word → Bool) (m m' : Word → BitVec 8) : Prop :=
  ∀ a : Word, writeRegion a = false → m' a = m a

theorem framePreserves_refl (writeRegion : Word → Bool) (m : Word → BitVec 8) :
    FramePreserves writeRegion m m :=
  fun _ _ => rfl

theorem framePreserves_trans {writeRegion : Word → Bool} {m1 m2 m3 : Word → BitVec 8}
    (h1 : FramePreserves writeRegion m1 m2) (h2 : FramePreserves writeRegion m2 m3) :
    FramePreserves writeRegion m1 m3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem framePreserves_disjoint {preserved writeRegion : Word → Bool} {m m' : Word → BitVec 8}
    (hpres : FramePreserves writeRegion m m')
    (hdisj : MemDisjoint preserved writeRegion) :
    MemAgreesOn preserved m' m :=
  fun a ha => hpres a (hdisj a ha)

/-- Memory read footprint `(baseAddr, byteCount)` of `i` at state `s`, if `i` is a load. -/
def instrReadFootprint (s : MachineState) (i : Instr) : Option (Word × Nat) :=
  match i with
  | .LB  _ rs1 imm | .LBU _ rs1 imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 1)
  | .LH  _ rs1 imm | .LHU _ rs1 imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 2)
  | .LW  _ rs1 imm | .LWU _ rs1 imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 4)
  | .LD  _ rs1 imm                  => some (s.getReg rs1 + BitVec.signExtend 64 imm, 8)
  | _ => none

/-- Memory write footprint `(baseAddr, byteCount)` of `i` at state `s`, if `i` is a store. -/
def instrWriteFootprint (s : MachineState) (i : Instr) : Option (Word × Nat) :=
  match i with
  | .SB rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 1)
  | .SH rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 2)
  | .SW rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 4)
  | .SD rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 8)
  | _ => none

/-- True iff instruction `i` at `s` writes byte address `a`. -/
def instrWritesByte (s : MachineState) (i : Instr) (a : Word) : Bool :=
  match instrWriteFootprint s i with
  | none => false
  | some (base, sz) =>
    (List.range sz).any (fun k => a == base + BitVec.ofNat 64 k)

/-- Every byte read by `i` at `s` satisfies `readSet`. -/
def instrReadIn (s : MachineState) (i : Instr) (readSet : Word → Bool) : Prop :=
  match instrReadFootprint s i with
  | none => True
  | some (base, sz) => ∀ k : Nat, k < sz → readSet (base + BitVec.ofNat 64 k) = true

/-- Every byte written by `i` at `s` satisfies `writeRegion`. -/
def instrWriteIn (s : MachineState) (i : Instr) (writeRegion : Word → Bool) : Prop :=
  match instrWriteFootprint s i with
  | none => True
  | some (base, sz) => ∀ k : Nat, k < sz → writeRegion (base + BitVec.ofNat 64 k) = true

/-- Multi-step RV64IM execution confined to `codeRegion` and `writeRegion`, tracking the
    monotone set `valid` of memory bytes whose values are initialized or written by the trace. -/
inductive StepNConfined (codeRegion writeRegion : Word → Bool) :
    Nat → (Word → Bool) → MachineState → (Word → Bool) → MachineState → Prop
  | zero (valid : Word → Bool) (s : MachineState) :
      StepNConfined codeRegion writeRegion 0 valid s valid s
  | step {n : Nat} {valid valid' : Word → Bool} {s s1 s2 : MachineState}
      {w : InstWord} {i : Instr}
      (hcode : codeRegion s.pc = true)
      (hfetch : s.code s.pc = some w)
      (hdec : decode w = some i)
      (hread : instrReadIn s i valid)
      (hwrite : instrWriteIn s i writeRegion)
      (hstep : step s = some s1)
      (hrest : StepNConfined codeRegion writeRegion n
        (fun a => valid a || instrWritesByte s i a) s1 valid' s2) :
      StepNConfined codeRegion writeRegion (n + 1) valid s valid' s2

/-- Every `StepNConfined` derivation witnesses `stepN n s = some s'`. -/
theorem stepNConfined_stepN {codeRegion writeRegion valid valid' : Word → Bool}
    {n : Nat} {s s' : MachineState}
    (h : StepNConfined codeRegion writeRegion n valid s valid' s') :
    stepN n s = some s' := by
  induction h with
  | zero _ _ => rfl
  | step _ _ _ _ _ hstep _ ih =>
    rw [stepN_cons _ _ _ hstep]
    exact ih

/-- Transitivity of `StepNConfined` across sequential trace fragments. -/
theorem stepNConfined_trans {codeRegion writeRegion v0 v1 v2 : Word → Bool}
    {m n : Nat} {s0 s1 s2 : MachineState}
    (h1 : StepNConfined codeRegion writeRegion m v0 s0 v1 s1)
    (h2 : StepNConfined codeRegion writeRegion n v1 s1 v2 s2) :
    StepNConfined codeRegion writeRegion (m + n) v0 s0 v2 s2 := by
  induction h1 with
  | zero _ _ => simpa [Nat.zero_add] using h2
  | step hcode hfetch hdec hread hwrite hstep _ ih =>
    rw [Nat.succ_add]
    exact StepNConfined.step hcode hfetch hdec hread hwrite hstep (ih h2)

/-- `StepNConfined` grows the valid memory predicate monotonically. -/
theorem stepNConfined_mono {codeRegion writeRegion v0 v1 : Word → Bool}
    {n : Nat} {s0 s1 : MachineState}
    (h : StepNConfined codeRegion writeRegion n v0 s0 v1 s1) :
    ∀ a : Word, v0 a = true → v1 a = true := by
  induction h with
  | zero _ _ => intro a ha; exact ha
  | step _ _ _ _ _ _ _ ih =>
    intro a ha
    exact ih a (by simp [ha])

private theorem word_add_zero (a : Word) : a + BitVec.ofNat 64 0 = a := by
  simp

private theorem word_add_nat_add (a : Word) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem setReg_getReg_congr {sA sB : MachineState} (rd : Reg) (v : Word)
    (hreg : ∀ r, sB.getReg r = sA.getReg r) :
    ∀ r, (sB.setReg rd v).getReg r = (sA.setReg rd v).getReg r := by
  intro r
  by_cases hrd : rd = .x0
  · subst hrd; simp [hreg]
  · by_cases hr : r = rd
    · subst hr; simp [hrd]
    · simp [hr, hreg]

private theorem readByte_congr {mA mB : Word → BitVec 8} {a : Word}
    (h : ∀ k : Nat, k < 1 → mA (a + BitVec.ofNat 64 k) = mB (a + BitVec.ofNat 64 k)) :
    readByte mB a = readByte mA a := by
  have h0 := h 0 (by decide)
  rw [word_add_zero] at h0
  exact h0.symm

private theorem readHalf_congr {mA mB : Word → BitVec 8} {a : Word}
    (h : ∀ k : Nat, k < 2 → mA (a + BitVec.ofNat 64 k) = mB (a + BitVec.ofNat 64 k)) :
    readHalf mB a = readHalf mA a := by
  have h0 := h 0 (by decide); rw [word_add_zero] at h0
  have h1 := h 1 (by decide)
  unfold readHalf
  rw [h0, h1]

private theorem readWord_congr {mA mB : Word → BitVec 8} {a : Word}
    (h : ∀ k : Nat, k < 4 → mA (a + BitVec.ofNat 64 k) = mB (a + BitVec.ofNat 64 k)) :
    readWord mB a = readWord mA a := by
  have h0 := h 0 (by decide); rw [word_add_zero] at h0
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  unfold readWord
  rw [h0, h1, h2, h3]

private theorem readDword_congr {mA mB : Word → BitVec 8} {a : Word}
    (h : ∀ k : Nat, k < 8 → mA (a + BitVec.ofNat 64 k) = mB (a + BitVec.ofNat 64 k)) :
    readDword mB a = readDword mA a := by
  have h0 := h 0 (by decide); rw [word_add_zero] at h0
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  unfold readDword
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem writeByte_preserves_outside {writeRegion : Word → Bool}
    {m : Word → BitVec 8} {a : Word} {v : BitVec 8}
    (hw : writeRegion a = true) :
    FramePreserves writeRegion m (writeByte m a v) := by
  intro c hc
  have hne : c ≠ a := fun h => by rw [h, hw] at hc; exact Bool.noConfusion hc
  exact writeByte_ne m a c v hne

private theorem writeByte_agrees_step {r : Word → Bool} {mA mB : Word → BitVec 8}
    {a : Word} {v : BitVec 8}
    (hmem : MemAgreesOn r mA mB) :
    MemAgreesOn (fun c => r c || (c == a)) (writeByte mA a v) (writeByte mB a v) := by
  intro c hc
  by_cases hca : c = a
  · subst hca; simp
  · rw [writeByte_ne mA a c v hca, writeByte_ne mB a c v hca]
    have hbeq : (c == a) = false := beq_false_of_ne hca
    simp only [hbeq, Bool.or_false] at hc
    exact hmem c hc

private theorem memAgreesOn_of_imp {r1 r2 : Word → Bool} {mA mB : Word → BitVec 8}
    (himp : ∀ c, r2 c = true → r1 c = true) (h : MemAgreesOn r1 mA mB) :
    MemAgreesOn r2 mA mB :=
  fun c hc => h c (himp c hc)

private theorem writeHalf_frame_and_agree {writeRegion r : Word → Bool}
    {mA mB : Word → BitVec 8} {addr : Word} {v : BitVec 16}
    (hw : ∀ k : Nat, k < 2 → writeRegion (addr + BitVec.ofNat 64 k) = true)
    (hmem : MemAgreesOn r mA mB) :
    FramePreserves writeRegion mB (writeHalf mB addr v) ∧
    MemAgreesOn (fun c => r c || (List.range 2).any (fun k => c == addr + BitVec.ofNat 64 k))
      (writeHalf mA addr v) (writeHalf mB addr v) := by
  have hw0 : writeRegion addr = true := by simpa [word_add_zero] using hw 0 (by decide)
  have hw1 : writeRegion (addr + 1#64) = true := hw 1 (by decide)
  constructor
  · exact framePreserves_trans (writeByte_preserves_outside hw0) (writeByte_preserves_outside hw1)
  · have h1 := writeByte_agrees_step (v := v.extractLsb' 0 8) (a := addr) hmem
    have h2 := writeByte_agrees_step (v := v.extractLsb' 8 8) (a := addr + 1#64) h1
    apply memAgreesOn_of_imp _ h2
    intro c hc
    have h0 : addr + BitVec.ofNat 64 0 = addr := word_add_zero addr
    simp only [List.range_succ, List.range_zero, List.nil_append, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, h0] at hc
    cases hr : r c <;> simp_all

private theorem writeWord_frame_and_agree {writeRegion r : Word → Bool}
    {mA mB : Word → BitVec 8} {addr : Word} {v : BitVec 32}
    (hw : ∀ k : Nat, k < 4 → writeRegion (addr + BitVec.ofNat 64 k) = true)
    (hmem : MemAgreesOn r mA mB) :
    FramePreserves writeRegion mB (writeWord mB addr v) ∧
    MemAgreesOn (fun c => r c || (List.range 4).any (fun k => c == addr + BitVec.ofNat 64 k))
      (writeWord mA addr v) (writeWord mB addr v) := by
  have hw0 : writeRegion addr = true := by simpa [word_add_zero] using hw 0 (by decide)
  have hw1 : writeRegion (addr + 1#64) = true := hw 1 (by decide)
  have hw2 : writeRegion (addr + 2#64) = true := hw 2 (by decide)
  have hw3 : writeRegion (addr + 3#64) = true := hw 3 (by decide)
  constructor
  · exact framePreserves_trans (writeByte_preserves_outside hw0)
      (framePreserves_trans (writeByte_preserves_outside hw1)
        (framePreserves_trans (writeByte_preserves_outside hw2)
          (writeByte_preserves_outside hw3)))
  · have h1 := writeByte_agrees_step (v := v.extractLsb' 0 8) (a := addr) hmem
    have h2 := writeByte_agrees_step (v := v.extractLsb' 8 8) (a := addr + 1#64) h1
    have h3 := writeByte_agrees_step (v := v.extractLsb' 16 8) (a := addr + 2#64) h2
    have h4 := writeByte_agrees_step (v := v.extractLsb' 24 8) (a := addr + 3#64) h3
    apply memAgreesOn_of_imp _ h4
    intro c hc
    have h0 : addr + BitVec.ofNat 64 0 = addr := word_add_zero addr
    simp only [List.range_succ, List.range_zero, List.nil_append, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, h0] at hc
    cases hr : r c <;> simp_all

private theorem writeDword_frame_and_agree {writeRegion r : Word → Bool}
    {mA mB : Word → BitVec 8} {addr : Word} {v : Word}
    (hw : ∀ k : Nat, k < 8 → writeRegion (addr + BitVec.ofNat 64 k) = true)
    (hmem : MemAgreesOn r mA mB) :
    FramePreserves writeRegion mB (writeDword mB addr v) ∧
    MemAgreesOn (fun c => r c || (List.range 8).any (fun k => c == addr + BitVec.ofNat 64 k))
      (writeDword mA addr v) (writeDword mB addr v) := by
  have hw0 : writeRegion addr = true := by simpa [word_add_zero] using hw 0 (by decide)
  have hw1 : writeRegion (addr + 1#64) = true := hw 1 (by decide)
  have hw2 : writeRegion (addr + 2#64) = true := hw 2 (by decide)
  have hw3 : writeRegion (addr + 3#64) = true := hw 3 (by decide)
  have hw4 : writeRegion (addr + 4#64) = true := hw 4 (by decide)
  have hw5 : writeRegion (addr + 5#64) = true := hw 5 (by decide)
  have hw6 : writeRegion (addr + 6#64) = true := hw 6 (by decide)
  have hw7 : writeRegion (addr + 7#64) = true := hw 7 (by decide)
  constructor
  · exact framePreserves_trans (writeByte_preserves_outside hw0)
      (framePreserves_trans (writeByte_preserves_outside hw1)
        (framePreserves_trans (writeByte_preserves_outside hw2)
          (framePreserves_trans (writeByte_preserves_outside hw3)
            (framePreserves_trans (writeByte_preserves_outside hw4)
              (framePreserves_trans (writeByte_preserves_outside hw5)
                (framePreserves_trans (writeByte_preserves_outside hw6)
                  (writeByte_preserves_outside hw7)))))))
  · have h1 := writeByte_agrees_step (v := v.extractLsb' 0 8) (a := addr) hmem
    have h2 := writeByte_agrees_step (v := v.extractLsb' 8 8) (a := addr + 1#64) h1
    have h3 := writeByte_agrees_step (v := v.extractLsb' 16 8) (a := addr + 2#64) h2
    have h4 := writeByte_agrees_step (v := v.extractLsb' 24 8) (a := addr + 3#64) h3
    have h5 := writeByte_agrees_step (v := v.extractLsb' 32 8) (a := addr + 4#64) h4
    have h6 := writeByte_agrees_step (v := v.extractLsb' 40 8) (a := addr + 5#64) h5
    have h7 := writeByte_agrees_step (v := v.extractLsb' 48 8) (a := addr + 6#64) h6
    have h8 := writeByte_agrees_step (v := v.extractLsb' 56 8) (a := addr + 7#64) h7
    apply memAgreesOn_of_imp _ h8
    intro c hc
    have h0 : addr + BitVec.ofNat 64 0 = addr := word_add_zero addr
    simp only [List.range_succ, List.range_zero, List.nil_append, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, h0] at hc
    cases hr : r c <;> simp_all

/-- Single-instruction congruence over disjoint/agreed memory footprints for all 62 RV64IM instructions. -/
theorem execInstr_congr {writeRegion valid : Word → Bool}
    {sA sA1 sB : MachineState} {i : Instr}
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hmem : MemAgreesOn valid sA.mem sB.mem)
    (hread : instrReadIn sA i valid)
    (hwrite : instrWriteIn sA i writeRegion)
    (hexec : execInstr sA i = some sA1) :
    ∃ sB1 : MachineState,
      execInstr sB i = some sB1 ∧
      sB1.pc = sA1.pc ∧
      (∀ r, sB1.getReg r = sA1.getReg r) ∧
      sB1.code = sB.code ∧
      sB1.cost = sB.cost ∧
      FramePreserves writeRegion sB.mem sB1.mem ∧
      MemAgreesOn (fun a => valid a || instrWritesByte sA i a) sA1.mem sB1.mem := by
  have hmemNoWrite : ∀ {mA mB : Word → BitVec 8}, MemAgreesOn valid mA mB →
      MemAgreesOn (fun a => valid a || false) mA mB := by
    intro mA mB hm a ha
    simp only [Bool.or_false] at ha
    exact hm a ha
  cases i with
  -- Pure register ALU / upper / mul-div (43 instructions)
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | ADDI rd rs1 imm | SLTI rd rs1 imm | SLTIU rd rs1 imm | XORI rd rs1 imm | ORI rd rs1 imm
  | ANDI rd rs1 imm | SLLI rd rs1 shamt | SRLI rd rs1 shamt | SRAI rd rs1 shamt
  | ADDW rd rs1 rs2 | SUBW rd rs1 rs2 | SLLW rd rs1 rs2 | SRLW rd rs1 rs2 | SRAW rd rs1 rs2
  | ADDIW rd rs1 imm | SLLIW rd rs1 shamt | SRLIW rd rs1 shamt | SRAIW rd rs1 shamt
  | LUI rd imm | AUIPC rd imm
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2
  | DIV rd rs1 rs2 | DIVU rd rs1 rs2 | REM rd rs1 rs2 | REMU rd rs1 rs2
  | MULW rd rs1 rs2 | DIVW rd rs1 rs2 | DIVUW rd rs1 rs2 | REMW rd rs1 rs2 | REMUW rd rs1 rs2 =>
    simp only [execInstr, Option.some.injEq] at hexec
    subst hexec
    refine ⟨_, rfl, ?_, ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
    · simp [hpc]
    · simp only [MachineState.getReg_setPC, hpc, hregs]
      exact setReg_getReg_congr rd _ hregs
    · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
  -- Loads (7 instructions)
  | LB rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrb : readByte sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readByte sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readByte_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LB rd rs1 imm) =
          some ((sB.setReg rd (BitVec.signExtend 64 (readByte sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrb]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  | LBU rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrb : readByte sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readByte sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readByte_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LBU rd rs1 imm) =
          some ((sB.setReg rd (BitVec.zeroExtend 64 (readByte sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrb]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  | LH rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrh : readHalf sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readHalf sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readHalf_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LH rd rs1 imm) =
          some ((sB.setReg rd (BitVec.signExtend 64 (readHalf sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrh]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  | LHU rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrh : readHalf sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readHalf sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readHalf_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LHU rd rs1 imm) =
          some ((sB.setReg rd (BitVec.zeroExtend 64 (readHalf sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrh]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  | LW rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrw : readWord sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readWord sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readWord_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LW rd rs1 imm) =
          some ((sB.setReg rd (BitVec.signExtend 64 (readWord sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrw]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  | LWU rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrw : readWord sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readWord sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readWord_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LWU rd rs1 imm) =
          some ((sB.setReg rd (BitVec.zeroExtend 64 (readWord sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrw]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  | LD rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hrd : readDword sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readDword sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readDword_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LD rd rs1 imm) =
          some ((sB.setReg rd (readDword sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrd]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
    · cases hexec
  -- Stores (4 instructions)
  | SB rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hw0 : writeRegion (sA.getReg rs1 + BitVec.signExtend 64 imm) = true := by
        simpa [word_add_zero] using hwrite 0 (by decide)
      have hexecB : execInstr sB (.SB rs1 rs2 imm) =
          some ((sB.setMem (writeByte sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 8 (sB.getReg rs2)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_⟩
      · simp only [MachineState.mem_setPC, MachineState.mem_setMem, hregs]
        exact writeByte_preserves_outside hw0
      · simp only [MachineState.mem_setPC, MachineState.mem_setMem, hregs,
          instrWritesByte, instrWriteFootprint]
        have hstep := writeByte_agrees_step (v := BitVec.setWidth 8 (sA.getReg rs2))
          (a := sA.getReg rs1 + BitVec.signExtend 64 imm) hmem
        apply memAgreesOn_of_imp _ hstep
        intro c hc
        have h0 : (sA.getReg rs1 + BitVec.signExtend 64 imm) + BitVec.ofNat 64 0 =
            sA.getReg rs1 + BitVec.signExtend 64 imm := word_add_zero _
        simpa [List.range_succ, List.range_zero, h0] using hc
    · cases hexec
  | SH rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have ⟨hfr, hag⟩ := writeHalf_frame_and_agree (v := BitVec.setWidth 16 (sA.getReg rs2)) hwrite hmem
      have hexecB : execInstr sB (.SH rs1 rs2 imm) =
          some ((sB.setMem (writeHalf sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 16 (sB.getReg rs2)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_⟩
      · simpa [hregs] using hfr
      · simpa [hregs, instrWritesByte, instrWriteFootprint] using hag
    · cases hexec
  | SW rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have ⟨hfr, hag⟩ := writeWord_frame_and_agree (v := BitVec.setWidth 32 (sA.getReg rs2)) hwrite hmem
      have hexecB : execInstr sB (.SW rs1 rs2 imm) =
          some ((sB.setMem (writeWord sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 32 (sB.getReg rs2)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_⟩
      · simpa [hregs] using hfr
      · simpa [hregs, instrWritesByte, instrWriteFootprint] using hag
    · cases hexec
  | SD rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have ⟨hfr, hag⟩ := writeDword_frame_and_agree (v := sA.getReg rs2) hwrite hmem
      have hexecB : execInstr sB (.SD rs1 rs2 imm) =
          some ((sB.setMem (writeDword sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (sB.getReg rs2))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddr, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_⟩
      · simpa [hregs] using hfr
      · simpa [hregs, instrWritesByte, instrWriteFootprint] using hag
    · cases hexec
  -- Branches (6 instructions)
  | BEQ rs1 rs2 imm | BNE rs1 rs2 imm | BLT rs1 rs2 imm
  | BGE rs1 rs2 imm | BLTU rs1 rs2 imm | BGEU rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next hcond =>
      split at hexec
      · next halign =>
        simp only [Option.some.injEq] at hexec; subst hexec
        refine ⟨sB.setPC (sB.pc + BitVec.signExtend 64 imm), ?_, by simp [hpc], by simp [hregs],
          by simp, by simp, by simp [framePreserves_refl],
          by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem⟩
        simp only [execInstr, hregs, hpc, hcond, halign, ↓reduceIte]
      · cases hexec
    · next hcond =>
      simp only [Option.some.injEq] at hexec; subst hexec
      refine ⟨sB.setPC (sB.pc + 4#64), ?_, by simp [hpc], by simp [hregs], by simp, by simp,
        by simp [framePreserves_refl],
        by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem⟩
      simp only [execInstr, hregs, hpc, hcond, Bool.false_eq_true, ↓reduceIte]
  -- Jumps (2 instructions)
  | JAL rd imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next halign =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hexecB : execInstr sB (.JAL rd imm) =
          some ((sB.setReg rd (sB.pc + 4#64)).setPC (sB.pc + BitVec.signExtend 64 imm)) := by
        simp only [execInstr, hpc, halign, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp,
        by simp [framePreserves_refl], by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem⟩
      simp only [MachineState.getReg_setPC, hpc]
      exact setReg_getReg_congr rd _ hregs
    · cases hexec
  | JALR rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next halign =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hexecB : execInstr sB (.JALR rd rs1 imm) =
          some ((sB.setReg rd (sB.pc + 4#64)).setPC ((sB.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64)) := by
        simp only [execInstr, hregs, halign, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc, hregs], ?_, by simp, by simp,
        by simp [framePreserves_refl], by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem⟩
      simp only [MachineState.getReg_setPC, hpc]
      exact setReg_getReg_congr rd _ hregs
    · cases hexec

/-- Multi-step congruence theorem lifting any `StepNConfined` trace to an arbitrary
    host state `sB` agreeing on PC, registers, code region, and initially valid memory. -/
theorem stepN_congr {codeRegion writeRegion valid valid' : Word → Bool}
    {n : Nat} {sA sA' sB : MachineState}
    (hconf : StepNConfined codeRegion writeRegion n valid sA valid' sA')
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hcode : ∀ a, codeRegion a = true → sB.code a = sA.code a)
    (hmem : MemAgreesOn valid sA.mem sB.mem) :
    ∃ (delta : CostVec) (sB' : MachineState),
      stepN n sB = some sB' ∧
      sB'.pc = sA'.pc ∧
      (∀ r, sB'.getReg r = sA'.getReg r) ∧
      sB'.code = sB.code ∧
      sA'.cost = sA.cost + delta ∧
      sB'.cost = sB.cost + delta ∧
      FramePreserves writeRegion sB.mem sB'.mem ∧
      MemAgreesOn valid' sA'.mem sB'.mem := by
  induction hconf generalizing sB with
  | zero valid s =>
    refine ⟨CostVec.zero, sB, rfl, hpc, hregs, rfl, by simp, by simp,
      framePreserves_refl _ _, hmem⟩
  | @step m v0 v1 s0 s1 s2 w i hc hfetch hdec hread hwrite hstep hrest ih =>
    have hstepA : step s0 = (execInstr s0 i).map (fun st => st.addCost (instrCost i)) :=
      step_decode s0 w i hfetch hdec
    rw [hstepA] at hstep
    cases hexec : execInstr s0 i with
    | none => simp [hexec] at hstep
    | some s0' =>
      simp only [hexec, Option.map_some, Option.some.injEq] at hstep
      have hs0'_cost : s0'.cost = s0.cost := execInstr_cost hexec
      have ⟨sB0', hexecB, hpc1, hregs1, hcode1, hcost1, hfr1, hmem1⟩ :=
        execInstr_congr hpc hregs hmem hread hwrite hexec
      have hfetchB : sB.code sB.pc = some w := by
        rw [hpc, hcode s0.pc hc, hfetch]
      have hstepB : step sB = some (sB0'.addCost (instrCost i)) := by
        rw [step_decode sB w i hfetchB hdec, hexecB]
        rfl
      let sB1 := sB0'.addCost (instrCost i)
      have hsB1_code : sB1.code = sB.code := by simp [sB1, hcode1]
      have hsB1_pc : sB1.pc = s1.pc := by rw [← hstep]; simp [sB1, hpc1]
      have hsB1_regs : ∀ r, sB1.getReg r = s1.getReg r := fun r => by
        rw [← hstep]; simp [sB1, hregs1]
      have hsB1_mem : MemAgreesOn (fun a => v0 a || instrWritesByte s0 i a) s1.mem sB1.mem := by
        rw [← hstep]; simpa [sB1] using hmem1
      have ⟨deltaRest, sB2, hrunRest, hpc2, hregs2, hcode2, hcostA2, hcostB2, hfr2, hmem2⟩ :=
        ih hsB1_pc hsB1_regs
          (fun a ha => by rw [hsB1_code, hcode a ha, ← hstep, MachineState.code_addCost, execInstr_code hexec])
          hsB1_mem
      refine ⟨instrCost i + deltaRest, sB2, ?_, hpc2, hregs2, hcode2.trans hsB1_code, ?_, ?_, ?_, hmem2⟩
      · rw [stepN_cons m sB sB1 hstepB]
        exact hrunRest
      · rw [hcostA2, ← hstep]
        simp only [MachineState.cost_addCost, hs0'_cost, CostVec.add_assoc]
      · rw [hcostB2]
        simp only [sB1, MachineState.cost_addCost, hcost1, CostVec.add_assoc]
      · exact framePreserves_trans (by simpa [sB1] using hfr1) hfr2

/-- Assume-guarantee contract for a relocatable RV64IM child machine binary executing
    inside `frame` with write footprint strictly contained in `writeRegion`. -/
def RelocatableContract (frame : RelocatableFrame) (d : MachineSpecDef)
    (words : List InstWord) (bound : CostBound) (writeRegion : Word → Bool) : Prop :=
  bound.valid ∧
  words.length ≤ MAX_CODE_WORDS ∧
  ∀ (st : List Word) (cmd a0 a1 a2 : Word),
    machineDomain d st →
    let s0 := initMachineStateAtFrame frame words st cmd a0 a1 a2
    let inReg := inAddrRange frame.inBase (8 * st.length)
    let codeReg := inAddrRange frame.codeBase (4 * words.length)
    ∃ steps validFin s',
      StepNConfined codeReg writeRegion steps inReg s0 validFin s' ∧
      s'.pc = frame.haltAddr ∧
      s'.cost.le (bound.eval (machineStateLen d)) ∧
      (s'.getReg .x12).toNat ≤ d.maxEffects ∧
      (∀ k : Nat, k < 8 * machineStateLen d → validFin (frame.outBase + BitVec.ofNat 64 k) = true) ∧
      (∀ k : Nat, k < 32 * (s'.getReg .x12).toNat → validFin (frame.effectBase + BitVec.ofNat 64 k) = true) ∧
      machineDomain d (readOutWordsAt frame.outBase s'.mem (machineStateLen d)) ∧
      denoteMachineValid d st cmd a0 a1 a2
        { status    := s'.getReg .x10
          reply     := s'.getReg .x11
          postState := readOutWordsAt frame.outBase s'.mem (machineStateLen d)
          effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }

/-- Any `RelocatableContract` immediately implies `TotalCorrectAtFrame`. -/
theorem relocatableContract_implies_totalCorrectAtFrame
    {frame : RelocatableFrame} {d : MachineSpecDef} {words : List InstWord}
    {bound : CostBound} {writeRegion : Word → Bool}
    (hcon : RelocatableContract frame d words bound writeRegion) :
    TotalCorrectAtFrame frame (.machine d) words bound := by
  obtain ⟨hval, hlen, hrun⟩ := hcon
  refine ⟨hval, hlen, fun st cmd a0 a1 a2 hdom => ?_⟩
  obtain ⟨steps, _, s', hconf, hpc, hcost, heff, _, _, hpostDom, hsem⟩ := hrun st cmd a0 a1 a2 hdom
  exact ⟨steps, s', stepNConfined_stepN hconf, hpc, hcost, heff, hpostDom, hsem⟩

private theorem readOutWordsAt_congr {outBase : Word} {valid : Word → Bool}
    {mA mB : Word → BitVec 8} {count : Nat}
    (hmem : MemAgreesOn valid mA mB)
    (hval : ∀ k : Nat, k < 8 * count → valid (outBase + BitVec.ofNat 64 k) = true) :
    readOutWordsAt outBase mB count = readOutWordsAt outBase mA count := by
  unfold readOutWordsAt
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  apply readDword_congr
  intro b hb
  rw [word_add_nat_add]
  exact hmem _ (hval (8 * j + b) (by omega))

private theorem readEffectsAt_congr {effectBase : Word} {valid : Word → Bool}
    {mA mB : Word → BitVec 8} {count : Nat}
    (hmem : MemAgreesOn valid mA mB)
    (hval : ∀ k : Nat, k < 32 * count → valid (effectBase + BitVec.ofNat 64 k) = true) :
    readEffectsAt effectBase mB count = readEffectsAt effectBase mA count := by
  unfold readEffectsAt
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  unfold readEffectAt
  dsimp only
  congr 1
  · apply readDword_congr
    intro b hb
    rw [word_add_nat_add]
    exact hmem _ (hval (32 * j + b) (by omega))
  · apply readDword_congr
    intro b hb
    rw [word_add_nat_add, word_add_nat_add]
    exact hmem _ (hval (32 * j + (8 + b)) (by omega))
  · apply readDword_congr
    intro b hb
    rw [word_add_nat_add, word_add_nat_add]
    exact hmem _ (hval (32 * j + (16 + b)) (by omega))
  · apply readDword_congr
    intro b hb
    rw [word_add_nat_add, word_add_nat_add]
    exact hmem _ (hval (32 * j + (24 + b)) (by omega))

/-- Relocatable assume-guarantee call lemma (register-extensional form):
    invokes an independently verified child RV64IM binary inside an arbitrary host state
    `sHost` without re-stepping through child instructions, preserving every memory byte
    outside `writeRegion` and accumulating exact child `CostVec`. -/
theorem relocatable_call_lemma_getReg
    {frame : RelocatableFrame} {d : MachineSpecDef} {words : List InstWord}
    {bound : CostBound} {writeRegion : Word → Bool}
    {st : List Word} {cmd a0 a1 a2 : Word} {sHost : MachineState}
    (hcon : RelocatableContract frame d words bound writeRegion)
    (hdom : machineDomain d st)
    (hpc : sHost.pc = frame.codeBase)
    (hregs : ∀ r, sHost.getReg r = initMachineRegsAt frame st.length cmd a0 a1 a2 r)
    (hcode : CodeExtends sHost.code frame.codeBase words)
    (hmem : MemAgreesOn (inAddrRange frame.inBase (8 * st.length))
      (initMemWords frame.inBase st) sHost.mem) :
    ∃ (steps : Nat) (childCost : CostVec) (sHost' : MachineState),
      stepN steps sHost = some sHost' ∧
      sHost'.pc = frame.haltAddr ∧
      sHost'.code = sHost.code ∧
      sHost'.cost = sHost.cost + childCost ∧
      childCost.le (bound.eval st.length) ∧
      (sHost'.getReg .x12).toNat ≤ d.maxEffects ∧
      machineDomain d (readOutWordsAt frame.outBase sHost'.mem (machineStateLen d)) ∧
      denoteMachineValid d st cmd a0 a1 a2
        { status    := sHost'.getReg .x10
          reply     := sHost'.getReg .x11
          postState := readOutWordsAt frame.outBase sHost'.mem (machineStateLen d)
          effects   := readEffectsAt frame.effectBase sHost'.mem (sHost'.getReg .x12).toNat } ∧
      FramePreserves writeRegion sHost.mem sHost'.mem := by
  obtain ⟨_, _, hrun⟩ := hcon
  obtain ⟨steps, validFin, sChild', hconf, hchildPc, hchildCost, hchildEff,
          hvalOut, hvalEff, hpostDom, hsem⟩ := hrun st cmd a0 a1 a2 hdom
  have hregsInit : ∀ r, sHost.getReg r =
      (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg r := by
    intro r
    rw [hregs r]
    unfold initMachineStateAtFrame MachineState.getReg
    cases r <;> rfl
  have ⟨delta, sHost', hrunHost, hpc', hregs', hcode', hcostA, hcostB, hfr, hmem'⟩ :=
    stepN_congr hconf hpc hregsInit hcode hmem
  have hdeltaEq : delta = sChild'.cost := by
    have hz : (initMachineStateAtFrame frame words st cmd a0 a1 a2).cost = CostVec.zero := rfl
    rw [hz, CostVec.zero_add] at hcostA
    exact hcostA.symm
  have hlenEq : st.length = machineStateLen d := hdom.1
  have houtEq : readOutWordsAt frame.outBase sHost'.mem (machineStateLen d) =
      readOutWordsAt frame.outBase sChild'.mem (machineStateLen d) :=
    readOutWordsAt_congr hmem' hvalOut
  have heffEq : readEffectsAt frame.effectBase sHost'.mem (sHost'.getReg .x12).toNat =
      readEffectsAt frame.effectBase sChild'.mem (sChild'.getReg .x12).toNat := by
    rw [hregs' .x12]
    exact readEffectsAt_congr hmem' hvalEff
  refine ⟨steps, delta, sHost', hrunHost, hpc'.trans hchildPc, hcode', hcostB, ?_, ?_, ?_, ?_, hfr⟩
  · rw [hdeltaEq, hlenEq]
    exact hchildCost
  · rw [hregs' .x12]
    exact hchildEff
  · rw [houtEq]
    exact hpostDom
  · rw [hregs' .x10, hregs' .x11, houtEq, heffEq]
    exact hsem

/-- Relocatable assume-guarantee call lemma (exact `sHost.regs` form):
    directly instantiates `relocatable_call_lemma_getReg` when
    `sHost.regs = initMachineRegsAt frame st.length cmd a0 a1 a2`. -/
theorem relocatable_call_lemma
    {frame : RelocatableFrame} {d : MachineSpecDef} {words : List InstWord}
    {bound : CostBound} {writeRegion : Word → Bool}
    {st : List Word} {cmd a0 a1 a2 : Word} {sHost : MachineState}
    (hcon : RelocatableContract frame d words bound writeRegion)
    (hdom : machineDomain d st)
    (hpc : sHost.pc = frame.codeBase)
    (hregs : sHost.regs = initMachineRegsAt frame st.length cmd a0 a1 a2)
    (hcode : CodeExtends sHost.code frame.codeBase words)
    (hmem : MemAgreesOn (inAddrRange frame.inBase (8 * st.length))
      (initMemWords frame.inBase st) sHost.mem) :
    ∃ (steps : Nat) (childCost : CostVec) (sHost' : MachineState),
      stepN steps sHost = some sHost' ∧
      sHost'.pc = frame.haltAddr ∧
      sHost'.code = sHost.code ∧
      sHost'.cost = sHost.cost + childCost ∧
      childCost.le (bound.eval st.length) ∧
      (sHost'.getReg .x12).toNat ≤ d.maxEffects ∧
      machineDomain d (readOutWordsAt frame.outBase sHost'.mem (machineStateLen d)) ∧
      denoteMachineValid d st cmd a0 a1 a2
        { status    := sHost'.getReg .x10
          reply     := sHost'.getReg .x11
          postState := readOutWordsAt frame.outBase sHost'.mem (machineStateLen d)
          effects   := readEffectsAt frame.effectBase sHost'.mem (sHost'.getReg .x12).toNat } ∧
      FramePreserves writeRegion sHost.mem sHost'.mem := by
  apply relocatable_call_lemma_getReg hcon hdom hpc _ hcode hmem
  intro r
  unfold MachineState.getReg
  rw [hregs]
  cases r <;> rfl

/-! ## Canonical Wire-Format Decoders for Stage-2 Checkers & Compilers -/

/-- Decode a fixed-tag `U64` wire word into `CmpOp`. -/
def decodeCmpOpWire (w : Word) : Option CmpOp :=
  match w with
  | 0#64 => some .eq
  | 1#64 => some .ne
  | 2#64 => some .lt
  | 3#64 => some .le
  | 4#64 => some .gt
  | 5#64 => some .ge
  | _    => none

/-- Decode a fixed-tag `U64` wire word into `TiePolicy`. -/
def decodeTiePolicyWire (w : Word) : Option TiePolicy :=
  match w with
  | 0#64 => some .any
  | 1#64 => some .smallest
  | 2#64 => some .largest
  | _    => none

/-- Decode a fixed-tag `U64` wire word into `ArithOp`. -/
def decodeArithOpWire (w : Word) : Option ArithOp :=
  match w with
  | 0#64  => some .add
  | 1#64  => some .sub
  | 2#64  => some .mul
  | 3#64  => some .div
  | 4#64  => some .mod
  | 5#64  => some .bitAnd
  | 6#64  => some .bitOr
  | 7#64  => some .bitXor
  | 8#64  => some .shl
  | 9#64  => some .shr
  | 10#64 => some .min
  | 11#64 => some .max
  | _     => none

/-- Decode a 5-word `AxisBound` prefix, requiring `1 ≤ linDen`. -/
def decodeAxisBoundWirePrefix : List Word → Option (AxisBound × List Word)
  | linNum :: linDen :: logMul :: quadMul :: constVal :: rest =>
    if 1 ≤ linDen.toNat then
      some ({ linNum   := linNum.toNat
              linDen   := linDen.toNat
              logMul   := logMul.toNat
              quadMul  := quadMul.toNat
              constVal := constVal.toNat }, rest)
    else
      none
  | _ => none

/-- Decode a 20-word `CostBound` prefix (`alu`, `mem`, `branch`, `mulDiv`),
    enforcing `1 ≤ linDen` on all four axes. -/
def decodeCostBoundWirePrefix (ws : List Word) : Option (CostBound × List Word) :=
  match decodeAxisBoundWirePrefix ws with
  | none => none
  | some (alu, r1) =>
    match decodeAxisBoundWirePrefix r1 with
    | none => none
    | some (mem, r2) =>
      match decodeAxisBoundWirePrefix r2 with
      | none => none
      | some (branch, r3) =>
        match decodeAxisBoundWirePrefix r3 with
        | none => none
        | some (mulDiv, r4) =>
          some ({ alu := alu, mem := mem, branch := branch, mulDiv := mulDiv }, r4)

/-- Decode an exact 20-word `List Word` into a `CostBound`. -/
def decodeCostBoundWire (ws : List Word) : Option CostBound :=
  match decodeCostBoundWirePrefix ws with
  | some (bound, []) => some bound
  | _ => none

/-- Decode a 5-word `BudgetExpr` prefix, requiring `1 ≤ linDen`. -/
def decodeBudgetExprWirePrefix : List Word → Option (BudgetExpr × List Word)
  | linNum :: linDen :: logMul :: quadMul :: constVal :: rest =>
    if 1 ≤ linDen.toNat then
      some ({ linNum   := linNum.toNat
              linDen   := linDen.toNat
              logMul   := logMul.toNat
              quadMul  := quadMul.toNat
              constVal := constVal.toNat }, rest)
    else
      none
  | _ => none

/-- Decode a fixed count `n` of wire elements using item decoder `dec`. -/
def decodeListWirePrefix {α : Type} (dec : List Word → Option (α × List Word)) :
    Nat → List Word → Option (List α × List Word)
  | 0, ws => some ([], ws)
  | n + 1, ws =>
    match dec ws with
    | none => none
    | some (x, r1) =>
      match decodeListWirePrefix dec n r1 with
      | none => none
      | some (xs, r2) => some (x :: xs, r2)

/-- Decode a length-prefixed list `[count, item_0, ...]` bounded by remaining buffer length. -/
def decodeCountedListWirePrefix {α : Type} (dec : List Word → Option (α × List Word)) :
    List Word → Option (List α × List Word)
  | nWord :: rest =>
    if nWord.toNat ≤ rest.length then
      decodeListWirePrefix dec nWord.toNat rest
    else
      none
  | [] => none

/-- Decode a single `U64` word from the wire prefix. -/
def decodeWordWirePrefix : List Word → Option (Word × List Word)
  | w :: rest => some (w, rest)
  | []        => none

/-- Decode a single `Nat` word from the wire prefix. -/
def decodeNatWirePrefix : List Word → Option (Nat × List Word)
  | w :: rest => some (w.toNat, rest)
  | []        => none

/-- Decode a `Bool` word (`0` = false, `1` = true). -/
def decodeBoolWirePrefix : List Word → Option (Bool × List Word)
  | 0#64 :: rest => some (false, rest)
  | 1#64 :: rest => some (true, rest)
  | _            => none

mutual
/-- Fuel-bounded tag-length-value decoder for `WExpr`. -/
def decodeWExprWirePrefix : Nat → List Word → Option (WExpr × List Word)
  | 0, _ => none
  | fuel + 1, ws =>
    match ws with
    | 0#64 :: v :: rest => some (.lit v, rest)
    | 1#64 :: idx :: rest => some (.scalar idx.toNat, rest)
    | 2#64 :: arrIdx :: rest => some (.arrLen arrIdx.toNat, rest)
    | 3#64 :: arrIdx :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | some (idx, r1) => some (.arrElem arrIdx.toNat idx, r1)
      | none => none
    | 4#64 :: idx :: rest => some (.outWord idx.toNat, rest)
    | 5#64 :: fieldIdx :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | some (idx, r1) => some (.state fieldIdx.toNat idx, r1)
      | none => none
    | 6#64 :: fieldIdx :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | some (idx, r1) => some (.oldState fieldIdx.toNat idx, r1)
      | none => none
    | 7#64 :: depth :: rest => some (.bvar depth.toNat, rest)
    | 8#64 :: opW :: rest =>
      match decodeArithOpWire opW with
      | none => none
      | some op =>
        match decodeWExprWirePrefix fuel rest with
        | none => none
        | some (lhs, r1) =>
          match decodeWExprWirePrefix fuel r1 with
          | none => none
          | some (rhs, r2) => some (.binOp op lhs rhs, r2)
    | 9#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (w, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (b, r2) => some (.bit w b, r2)
    | 10#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (w, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (b, r2) => some (.setBit w b, r2)
    | 11#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (w, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (b, r2) => some (.clearBit w b, r2)
    | 12#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | some (w, r1) => some (.popcount w, r1)
      | none => none
    | 13#64 :: rest =>
      match decodeWPredWirePrefix fuel rest with
      | none => none
      | some (c, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (t, r2) =>
          match decodeWExprWirePrefix fuel r2 with
          | none => none
          | some (e, r3) => some (.ite c t e, r3)
    | 14#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (val, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (body, r2) => some (.letIn val body, r2)
    | 15#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (lo, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (hi, r2) =>
          match decodeWExprWirePrefix fuel r2 with
          | none => none
          | some (body, r3) => some (.sumRange lo hi body, r3)
    | 16#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (lo, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (hi, r2) =>
          match decodeWPredWirePrefix fuel r2 with
          | none => none
          | some (body, r3) => some (.countRange lo hi body, r3)
    | _ => none

def decodeWPredWirePrefix : Nat → List Word → Option (WPred × List Word)
  | 0, _ => none
  | fuel + 1, ws =>
    match ws with
    | 0#64 :: rest => some (.tt, rest)
    | 1#64 :: rest => some (.ff, rest)
    | 2#64 :: opW :: rest =>
      match decodeCmpOpWire opW with
      | none => none
      | some op =>
        match decodeWExprWirePrefix fuel rest with
        | none => none
        | some (lhs, r1) =>
          match decodeWExprWirePrefix fuel r1 with
          | none => none
          | some (rhs, r2) => some (.cmp op lhs rhs, r2)
    | 3#64 :: rest =>
      match decodeWPredWirePrefix fuel rest with
      | some (p, r1) => some (.not p, r1)
      | none => none
    | 4#64 :: rest =>
      match decodeWPredWirePrefix fuel rest with
      | none => none
      | some (p, r1) =>
        match decodeWPredWirePrefix fuel r1 with
        | none => none
        | some (q, r2) => some (.and p q, r2)
    | 5#64 :: rest =>
      match decodeWPredWirePrefix fuel rest with
      | none => none
      | some (p, r1) =>
        match decodeWPredWirePrefix fuel r1 with
        | none => none
        | some (q, r2) => some (.or p q, r2)
    | 6#64 :: rest =>
      match decodeWPredWirePrefix fuel rest with
      | none => none
      | some (p, r1) =>
        match decodeWPredWirePrefix fuel r1 with
        | none => none
        | some (q, r2) => some (.imp p q, r2)
    | 7#64 :: rest =>
      match decodeWPredWirePrefix fuel rest with
      | none => none
      | some (p, r1) =>
        match decodeWPredWirePrefix fuel r1 with
        | none => none
        | some (q, r2) => some (.iff p q, r2)
    | 8#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (lo, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (hi, r2) =>
          match decodeWPredWirePrefix fuel r2 with
          | none => none
          | some (body, r3) => some (.forallR lo hi body, r3)
    | 9#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (lo, r1) =>
        match decodeWExprWirePrefix fuel r1 with
        | none => none
        | some (hi, r2) =>
          match decodeWPredWirePrefix fuel r2 with
          | none => none
          | some (body, r3) => some (.existsR lo hi body, r3)
    | 10#64 :: rest =>
      match decodeWExprWirePrefix fuel rest with
      | none => none
      | some (val, r1) =>
        match decodeWPredWirePrefix fuel r1 with
        | none => none
        | some (body, r2) => some (.letIn val body, r2)
    | _ => none
end

def decodeArrayBoundWirePrefix : List Word → Option (ArrayBound × List Word)
  | lo :: hi :: rest => some ({ minLen := lo.toNat, maxLen := hi.toNat }, rest)
  | _ => none

def decodeStateFieldSpecWirePrefix : List Word → Option (StateFieldSpec × List Word)
  | wc :: dur :: hasInit :: rest =>
    match decodeBoolWirePrefix [dur] with
    | some (durable, []) =>
      match hasInit with
      | 0#64 => some ({ wordCount := wc.toNat, durable := durable, initWords := none }, rest)
      | 1#64 =>
        match decodeCountedListWirePrefix decodeWordWirePrefix rest with
        | some (iw, r1) => some ({ wordCount := wc.toNat, durable := durable, initWords := some iw }, r1)
        | none => none
      | _ => none
    | _ => none
  | _ => none

def decodeEffectDeclWirePrefix : List Word → Option (EffectDecl × List Word)
  | tag :: arity :: rest => some ({ tag := tag.toNat, arity := arity.toNat }, rest)
  | _ => none

def decodePickDefWirePrefix (fuel : Nat) (ws : List Word) : Option (PickDef × List Word) :=
  match decodeWExprWirePrefix fuel ws with
  | none => none
  | some (lo, r1) =>
    match decodeWExprWirePrefix fuel r1 with
    | none => none
    | some (hi, r2) =>
      match decodeWPredWirePrefix fuel r2 with
      | none => none
      | some (pred, r3) =>
        match r3 with
        | tieW :: r4 =>
          match decodeTiePolicyWire tieW with
          | some tie => some ({ lo := lo, hi := hi, pred := pred, tie := tie }, r4)
          | none => none
        | [] => none

def decodeStateUpdateWirePrefix (fuel : Nat) : List Word → Option (StateUpdate × List Word)
  | fIdx :: rest =>
    match decodeWExprWirePrefix fuel rest with
    | none => none
    | some (elemIdx, r1) =>
      match decodeWExprWirePrefix fuel r1 with
      | none => none
      | some (val, r2) =>
        some ({ fieldIdx := fIdx.toNat, elemIdx := elemIdx, value := val }, r2)
  | [] => none

def decodeEmitDefWirePrefix (fuel : Nat) : List Word → Option (EmitDef × List Word)
  | tag :: rest =>
    match decodeCountedListWirePrefix (decodeWExprWirePrefix fuel) rest with
    | some (args, r1) => some ({ tag := tag.toNat, args := args }, r1)
    | none => none
  | [] => none

def decodeHandlerDefWirePrefix (fuel : Nat) : List Word → Option (HandlerDef × List Word)
  | cmdId :: argCount :: rest =>
    match decodeCountedListWirePrefix (decodeWPredWirePrefix fuel) rest with
    | none => none
    | some (reqs, r1) =>
      match r1 with
      | hasPick :: r2 =>
        let pickRes : Option (Option PickDef × List Word) :=
          match hasPick with
          | 0#64 => some (none, r2)
          | 1#64 =>
            match decodePickDefWirePrefix fuel r2 with
            | some (pk, r2') => some (some pk, r2')
            | none => none
          | _ => none
        match pickRes with
        | none => none
        | some (pick, r3) =>
          match decodeCountedListWirePrefix (decodeWPredWirePrefix fuel) r3 with
          | none => none
          | some (postReqs, r4) =>
            match decodeCountedListWirePrefix (decodeStateUpdateWirePrefix fuel) r4 with
            | none => none
            | some (updates, r5) =>
              match decodeCountedListWirePrefix (decodeEmitDefWirePrefix fuel) r5 with
              | none => none
              | some (emits, r6) =>
                match decodeWExprWirePrefix fuel r6 with
                | none => none
                | some (reply, r7) =>
                  some ({ cmdId := cmdId.toNat
                          argCount := argCount.toNat
                          requires := reqs
                          pick := pick
                          postReqs := postReqs
                          updates := updates
                          emits := emits
                          reply := reply }, r7)
      | [] => none
  | _ => none

def decodePureSpecDefWirePrefix (fuel : Nat) (ws : List Word) : Option (PureSpecDef × List Word) :=
  match decodeCountedListWirePrefix decodeArrayBoundWirePrefix ws with
  | none => none
  | some (bounds, r1) =>
    match r1 with
    | sc :: ow :: oia :: r2 =>
      match decodeBoolWirePrefix [oia] with
      | some (outIsArray, []) =>
        match decodeCountedListWirePrefix (decodeWPredWirePrefix fuel) r2 with
        | none => none
        | some (reqs, r3) =>
          match decodeCountedListWirePrefix (decodeWPredWirePrefix fuel) r3 with
          | none => none
          | some (enss, r4) =>
            match r4 with
            | tieW :: r5 =>
              match decodeTiePolicyWire tieW with
              | none => none
              | some tie =>
                match decodeBudgetExprWirePrefix r5 with
                | none => none
                | some (budget, r6) =>
                  some ({ arrayBounds := bounds
                          scalarCount := sc.toNat
                          outWords := ow.toNat
                          outIsArray := outIsArray
                          requires := reqs
                          ensures := enss
                          tie := tie
                          budget := budget }, r6)
            | [] => none
      | _ => none
    | _ => none

def decodeMachineSpecDefWirePrefix (fuel : Nat) (ws : List Word) :
    Option (MachineSpecDef × List Word) :=
  match decodeCountedListWirePrefix decodeStateFieldSpecWirePrefix ws with
  | none => none
  | some (fields, r1) =>
    match decodeCountedListWirePrefix (decodeWPredWirePrefix fuel) r1 with
    | none => none
    | some (invs, r2) =>
      match decodeCountedListWirePrefix decodeEffectDeclWirePrefix r2 with
      | none => none
      | some (effs, r3) =>
        match decodeCountedListWirePrefix (decodeHandlerDefWirePrefix fuel) r3 with
        | none => none
        | some (handlers, r4) =>
          match r4 with
          | maxEff :: r5 =>
            match decodeBudgetExprWirePrefix r5 with
            | none => none
            | some (budget, r6) =>
              some ({ fields := fields
                      invariants := invs
                      effects := effs
                      handlers := handlers
                      maxEffects := maxEff.toNat
                      budget := budget }, r6)
          | [] => none

def decodeRouteEdgeWirePrefix : List Word → Option (RouteEdge × List Word)
  | sc :: se :: dc :: dm :: rest =>
    match decodeCountedListWirePrefix decodeNatWirePrefix rest with
    | some (am, r1) =>
      some ({ srcChild := sc.toNat
              srcEffTag := se.toNat
              dstChild := dc.toNat
              dstCmdId := dm.toNat
              argMap := am }, r1)
    | none => none
  | _ => none

def decodeExposedHandlerWirePrefix : List Word → Option (ExposedHandler × List Word)
  | cmdId :: ac :: dc :: dm :: rest =>
    match decodeCountedListWirePrefix decodeNatWirePrefix rest with
    | some (am, r1) =>
      some ({ cmdId := cmdId.toNat
              argCount := ac.toNat
              dstChild := dc.toNat
              dstCmdId := dm.toNat
              argMap := am }, r1)
    | none => none
  | _ => none

def decodeExposedEffectWirePrefix : List Word → Option (ExposedEffect × List Word)
  | sc :: se :: et :: rest =>
    some ({ srcChild := sc.toNat, srcEffTag := se.toNat, extTag := et.toNat }, rest)
  | _ => none

def decodeComposeSpecDefWirePrefix (fuel : Nat) (ws : List Word) :
    Option (ComposeSpecDef × List Word) :=
  match decodeCountedListWirePrefix (decodeMachineSpecDefWirePrefix fuel) ws with
  | none => none
  | some (children, r1) =>
    match decodeCountedListWirePrefix decodeRouteEdgeWirePrefix r1 with
    | none => none
    | some (routes, r2) =>
      match decodeCountedListWirePrefix decodeExposedHandlerWirePrefix r2 with
      | none => none
      | some (exHs, r3) =>
        match decodeCountedListWirePrefix decodeExposedEffectWirePrefix r3 with
        | none => none
        | some (exEs, r4) =>
          match decodeCountedListWirePrefix (decodeWPredWirePrefix fuel) r4 with
          | none => none
          | some (invs, r5) =>
            match r5 with
            | mh :: me :: r6 =>
              match decodeBudgetExprWirePrefix r6 with
              | none => none
              | some (budget, r7) =>
                some ({ children := children
                        routes := routes
                        exposedHandlers := exHs
                        exposedEffects := exEs
                        invariants := invs
                        maxHops := mh.toNat
                        maxEffects := me.toNat
                        budget := budget }, r7)
            | _ => none

/-- Fuel-bounded tag-length-value decoder for a leading canonical `WrelaSpec` wire prefix.
    Tags: `0` = `pure`, `1` = `machine`, `2` = `compose`. -/
def decodeSpecWirePrefix (ws : List Word) : Option (WrelaSpec × List Word) :=
  let fuel := ws.length
  match ws with
  | 0#64 :: rest =>
    match decodePureSpecDefWirePrefix fuel rest with
    | some (d, tail) => some (.pure d, tail)
    | none => none
  | 1#64 :: rest =>
    match decodeMachineSpecDefWirePrefix fuel rest with
    | some (d, tail) => some (.machine d, tail)
    | none => none
  | 2#64 :: rest =>
    match decodeComposeSpecDefWirePrefix fuel rest with
    | some (d, tail) => some (.compose d, tail)
    | none => none
  | _ => none

/-- Decode an exact `List Word` wire payload into a canonical `WrelaSpec`. -/
def decodeSpecWire (ws : List Word) : Option WrelaSpec :=
  match decodeSpecWirePrefix ws with
  | some (spec, []) => some spec
  | _ => none

/-- Unpack `count` little-endian 32-bit RV64IM instruction words packed two per
    64-bit `Word` (instruction `2*k` in bits `0..31`, instruction `2*k+1` in bits
    `32..63`; when `count` is odd, bits `32..63` of the final `Word` must be zero). -/
def unpackInstWords : Nat → List Word → Option (List InstWord × List Word)
  | 0, rest => some ([], rest)
  | 1, w :: rest =>
    if w.extractLsb' 32 32 == 0#32 then
      some ([w.extractLsb' 0 32], rest)
    else
      none
  | n + 2, w :: rest =>
    match unpackInstWords n rest with
    | some (ws, tail) =>
      some (w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: ws, tail)
    | none => none
  | _ + 1, [] => none

/-- Decode a Stage-2 checker input buffer from `IN_BASE`:
    `specPrefix ++ candBound (20 words) ++ [candWordCount] ++ packedCandWords ++ proofPayload`. -/
def decodeCheckerInputWire (ws : List Word) :
    Option (WrelaSpec × List InstWord × CostBound) :=
  match decodeSpecWirePrefix ws with
  | none => none
  | some (spec, r1) =>
    match decodeCostBoundWirePrefix r1 with
    | none => none
    | some (candBound, r2) =>
      match r2 with
      | countWord :: r3 =>
        if countWord.toNat ≤ MAX_CODE_WORDS then
          match unpackInstWords countWord.toNat r3 with
          | some (candWords, _proofPayload) => some (spec, candWords, candBound)
          | none => none
        else
          none
      | [] => none

/-- Decode a Stage-2 compiler output buffer from `OUT_BASE`:
    `outBound (20 words) ++ [outWordCount] ++ packedOutWords` (exact length match).
    Fits every valid `≤ MAX_CODE_WORDS` program in at most `21 + 510 = 531 ≤ MAX_ARRAY_LEN` words. -/
def decodeCompilerOutWire (ws : List Word) :
    Option (List InstWord × CostBound) :=
  match decodeCostBoundWirePrefix ws with
  | none => none
  | some (outBound, r1) =>
    match r1 with
    | countWord :: r2 =>
      if countWord.toNat ≤ MAX_CODE_WORDS then
        match unpackInstWords countWord.toNat r2 with
        | some (outWords, []) => some (outWords, outBound)
        | _ => none
      else
        none
    | [] => none

private theorem decodeAxisBoundWirePrefix_length {ws tail : List Word} {ax : AxisBound}
    (h : decodeAxisBoundWirePrefix ws = some (ax, tail)) :
    ws.length = 5 + tail.length ∧ ax.valid := by
  unfold decodeAxisBoundWirePrefix at h
  match ws with
  | w0 :: w1 :: w2 :: w3 :: w4 :: rest =>
    dsimp only at h
    split at h
    · next hden =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp; omega, hden⟩
    · cases h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => cases h

private theorem decodeCostBoundWirePrefix_length {ws tail : List Word} {b : CostBound}
    (h : decodeCostBoundWirePrefix ws = some (b, tail)) :
    ws.length = 20 + tail.length ∧ b.valid := by
  unfold decodeCostBoundWirePrefix at h
  cases h1 : decodeAxisBoundWirePrefix ws with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨alu, r1⟩
    simp only [h1] at h
    cases h2 : decodeAxisBoundWirePrefix r1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨mem, r2⟩
      simp only [h2] at h
      cases h3 : decodeAxisBoundWirePrefix r2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨branch, r3⟩
        simp only [h3] at h
        cases h4 : decodeAxisBoundWirePrefix r3 with
        | none => simp [h4] at h
        | some p4 =>
          rcases p4 with ⟨mulDiv, r4⟩
          simp only [h4, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ⟨hl1, hv1⟩ := decodeAxisBoundWirePrefix_length h1
          have ⟨hl2, hv2⟩ := decodeAxisBoundWirePrefix_length h2
          have ⟨hl3, hv3⟩ := decodeAxisBoundWirePrefix_length h3
          have ⟨hl4, hv4⟩ := decodeAxisBoundWirePrefix_length h4
          exact ⟨by omega, ⟨hv1, hv2, hv3, hv4⟩⟩

private theorem unpackInstWords_length_aux :
    ∀ (k : Nat) (n : Nat) (ws : List Word) (insts : List InstWord) (tail : List Word),
      n ≤ k →
      unpackInstWords n ws = some (insts, tail) →
      insts.length = n ∧ ws.length = (n + 1) / 2 + tail.length := by
  intro k
  induction k with
  | zero =>
    intro n ws insts tail hle h
    have hn : n = 0 := by omega
    subst hn
    simp only [unpackInstWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ k ih =>
    intro n ws insts tail hle h
    match n, ws with
    | 0, rest =>
      simp only [unpackInstWords, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | 1, w :: rest =>
      simp only [unpackInstWords] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Nat.add_comm]
      · cases h
    | n' + 2, w :: rest =>
      simp only [unpackInstWords] at h
      cases hrec : unpackInstWords n' rest with
      | none => simp [hrec] at h
      | some p =>
        rcases p with ⟨ws', tail'⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨hlen1, hlen2⟩ := ih n' rest ws' tail' (by omega) hrec
        constructor
        · simp [hlen1]
        · simp only [List.length_cons]
          omega
    | _ + 1, [] =>
      simp [unpackInstWords] at h

theorem unpackInstWords_length (n : Nat) (ws : List Word)
    (insts : List InstWord) (tail : List Word)
    (h : unpackInstWords n ws = some (insts, tail)) :
    insts.length = n ∧ ws.length = (n + 1) / 2 + tail.length :=
  unpackInstWords_length_aux n n ws insts tail (Nat.le_refl n) h

/-- Any successfully decoded compiler output satisfies the RV64IM code-size bound,
    has valid positive denominators on all 4 axes, and fits strictly inside the
    `OUT_BASE` ABI buffer (`≤ MAX_ARRAY_LEN` words). -/
theorem decodeCompilerOutWire_bounds {ws : List Word} {outWords : List InstWord}
    {outBound : CostBound}
    (h : decodeCompilerOutWire ws = some (outWords, outBound)) :
    outWords.length ≤ MAX_CODE_WORDS ∧ ws.length ≤ MAX_ARRAY_LEN ∧ outBound.valid := by
  unfold decodeCompilerOutWire at h
  cases hcb : decodeCostBoundWirePrefix ws with
  | none => simp [hcb] at h
  | some p =>
    rcases p with ⟨b, r1⟩
    simp only [hcb] at h
    cases r1 with
    | nil => cases h
    | cons countWord r2 =>
      dsimp only at h
      split at h
      · next hcnt =>
        cases hunp : unpackInstWords countWord.toNat r2 with
        | none => simp [hunp] at h
        | some p2 =>
          rcases p2 with ⟨ws', tail'⟩
          cases tail' with
          | nil =>
            simp only [hunp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ⟨hblen, hbval⟩ := decodeCostBoundWirePrefix_length hcb
            have ⟨h1, h2⟩ := unpackInstWords_length countWord.toNat r2 ws' [] hunp
            simp only [List.length_cons, List.length_nil, Nat.add_zero] at hblen h2
            unfold MAX_CODE_WORDS MAX_ARRAY_LEN at *
            exact ⟨by omega, by omega, hbval⟩
          | cons _ _ => simp [hunp] at h
      · cases h

/-- Non-triviality sanity check: `decodeSpecWire` decodes a real open-world pure specification. -/
theorem decodeSpecWire_pure_nontrivial :
    decodeSpecWire
      [0#64,
       1#64, 1#64, 1024#64,   -- arrayBounds: [{ minLen := 1, maxLen := 1024 }]
       0#64,                  -- scalarCount := 0
       1#64,                  -- outWords := 1
       0#64,                  -- outIsArray := false
       0#64,                  -- requires := []
       1#64, 2#64, 0#64, 4#64, 0#64, 0#64, 0#64, -- ensures: [cmp eq (outWord 0) (lit 0)]
       0#64,                  -- tie := .any
       16#64, 1#64, 0#64, 0#64, 32#64] = -- budget: 16/1*n + 32
      some (.pure
        { arrayBounds := [{ minLen := 1, maxLen := 1024 }]
          scalarCount := 0
          outWords    := 1
          outIsArray  := false
          requires    := []
          ensures     := [.cmp .eq (.outWord 0) (.lit 0#64)]
          tie         := .any
          budget      := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 } }) := rfl

/-- Non-triviality sanity check: `decodeCheckerInputWire` decodes a full
    `(spec, candWords, candBound)` input with trailing proof payload words. -/
theorem decodeCheckerInputWire_nontrivial :
    decodeCheckerInputWire
      [0#64,
       1#64, 1#64, 1024#64,
       0#64, 1#64, 0#64, 0#64,
       1#64, 2#64, 0#64, 4#64, 0#64, 0#64, 0#64,
       0#64,
       16#64, 1#64, 0#64, 0#64, 32#64,
       -- 20-word CostBound (4 axes × 5 words)
       4#64, 1#64, 0#64, 0#64, 8#64,
       2#64, 1#64, 0#64, 0#64, 4#64,
       1#64, 1#64, 0#64, 0#64, 2#64,
       0#64, 1#64, 0#64, 0#64, 0#64,
       -- 1 instruction + trailing proof payload word
       1#64, 0x0000000000008067#64, 0xdeadbeef#64] =
      some (.pure
        { arrayBounds := [{ minLen := 1, maxLen := 1024 }]
          scalarCount := 0
          outWords    := 1
          outIsArray  := false
          requires    := []
          ensures     := [.cmp .eq (.outWord 0) (.lit 0#64)]
          tie         := .any
          budget      := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 } },
        [0x00008067#32],
        { alu    := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }
          mem    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }
          branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
          mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }) := rfl

/-- Non-triviality sanity check: `decodeCompilerOutWire` decodes packed RV64IM output words
    together with their 20-word `CostBound`. -/
theorem decodeCompilerOutWire_nontrivial :
    decodeCompilerOutWire
      [4#64, 1#64, 0#64, 0#64, 8#64,
       2#64, 1#64, 0#64, 0#64, 4#64,
       1#64, 1#64, 0#64, 0#64, 2#64,
       0#64, 1#64, 0#64, 0#64, 0#64,
       2#64, 0x0000806700000513#64] =
      some ([0x00000513#32, 0x00008067#32],
        { alu    := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }
          mem    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }
          branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
          mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }) := rfl

/-! ## Stage-2 Checker & Compiler Soundness Obligations -/

/-- Soundness, total termination, and non-triviality obligation for a self-hosted
    RV64IM proof checker binary under the unified v2 ABI. -/
def CheckerSound
    (checkerWords : List InstWord)
    (checkerBound : CostBound) : Prop :=
  checkerBound.valid ∧
  checkerWords.length ≤ MAX_CODE_WORDS ∧
  (∀ (payload : List Word),
    1 ≤ payload.length →
    payload.length ≤ MAX_ARRAY_LEN →
    ∃ steps s',
      stepN steps (initPureState checkerWords { arrays := [payload], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (checkerBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 →
        ∃ spec candWords candBound,
          decodeCheckerInputWire payload = some (spec, candWords, candBound) ∧
          TotalCorrect spec candWords candBound ∧
          WithinBudget spec candBound ∧
          NonVacuous spec)) ∧
  (∃ (payload : List Word) (spec : WrelaSpec) (candWords : List InstWord)
     (candBound : CostBound) (steps : Nat) (s' : MachineState),
    1 ≤ payload.length ∧
    payload.length ≤ MAX_ARRAY_LEN ∧
    decodeCheckerInputWire payload = some (spec, candWords, candBound) ∧
    stepN steps (initPureState checkerWords { arrays := [payload], scalars := [] }) = some s' ∧
    s'.pc = HALT_ADDR ∧
    s'.cost.le (checkerBound.eval payload.length) ∧
    s'.getReg .x10 = 0#64) ∧
  (∃ (payload' : List Word) (spec' : WrelaSpec) (candWords' : List InstWord)
     (candBound' : CostBound) (steps' : Nat) (s'' : MachineState),
    1 ≤ payload'.length ∧
    payload'.length ≤ MAX_ARRAY_LEN ∧
    decodeCheckerInputWire payload' = some (spec', candWords', candBound') ∧
    stepN steps' (initPureState checkerWords { arrays := [payload'], scalars := [] }) = some s'' ∧
    s''.pc = HALT_ADDR ∧
    s''.cost.le (checkerBound.eval payload'.length) ∧
    s''.getReg .x10 ≠ 0#64)

/-- Soundness, total termination, and non-triviality obligation for a verified
    RV64IM compiler binary under the unified v2 `Machine` ABI (`x16 = OUT_BASE`). -/
def CompilerSound
    (compilerWords : List InstWord)
    (compilerBound : CostBound) : Prop :=
  compilerBound.valid ∧
  compilerWords.length ≤ MAX_CODE_WORDS ∧
  (∀ (payload : List Word),
    1 ≤ payload.length →
    payload.length ≤ MAX_ARRAY_LEN →
    ∃ steps s',
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 →
        ∃ spec outWords outBound,
          decodeSpecWire payload = some spec ∧
          decodeCompilerOutWire (readOutWords s'.mem (s'.getReg .x11).toNat) =
            some (outWords, outBound) ∧
          TotalCorrect spec outWords outBound ∧
          WithinBudget spec outBound ∧
          NonVacuous spec)) ∧
  (∃ (payload : List Word) (spec : WrelaSpec) (steps : Nat) (s' : MachineState),
    1 ≤ payload.length ∧
    payload.length ≤ MAX_ARRAY_LEN ∧
    decodeSpecWire payload = some spec ∧
    stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
    s'.pc = HALT_ADDR ∧
    s'.cost.le (compilerBound.eval payload.length) ∧
    s'.getReg .x10 = 0#64)

/-! ## ABI Proof Lemmas -/

@[simp] theorem initPureStateAtFrame_pc (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).pc = frame.codeBase := rfl

@[simp] theorem initPureStateAtFrame_code (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).code = loadWords frame.codeBase words := rfl

@[simp] theorem initPureStateAtFrame_mem (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).mem = initMemWords frame.inBase inp.arrays.flatten := rfl

@[simp] theorem initPureStateAtFrame_cost (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).cost = CostVec.zero := rfl

@[simp] theorem initPureStateAtFrame_x0 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x0 = 0#64 := rfl

@[simp] theorem initPureStateAtFrame_x1 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x1 = frame.haltAddr := rfl

@[simp] theorem initPureStateAtFrame_x2 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x2 = frame.spInit := rfl

@[simp] theorem initPureStateAtFrame_x10 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x10 = frame.inBase := rfl

@[simp] theorem initPureStateAtFrame_x11 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x11 = (pureMetaArgs inp).getD 0 0#64 := rfl

@[simp] theorem initPureStateAtFrame_x12 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x12 = (pureMetaArgs inp).getD 1 0#64 := rfl

@[simp] theorem initPureStateAtFrame_x13 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x13 = (pureMetaArgs inp).getD 2 0#64 := rfl

@[simp] theorem initPureStateAtFrame_x14 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x14 = (pureMetaArgs inp).getD 3 0#64 := rfl

@[simp] theorem initPureStateAtFrame_x15 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x15 = (pureMetaArgs inp).getD 4 0#64 := rfl

@[simp] theorem initPureStateAtFrame_x16 (frame : RelocatableFrame) (words : List InstWord) (inp : PureInput) :
    (initPureStateAtFrame frame words inp).getReg .x16 = frame.outBase := rfl

@[simp] theorem initPureState_pc (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).pc = CODE_BASE := rfl

@[simp] theorem initPureState_code (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).code = loadWords CODE_BASE words := rfl

@[simp] theorem initPureState_mem (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).mem = initMemWords IN_BASE inp.arrays.flatten := rfl

@[simp] theorem initPureState_cost (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).cost = CostVec.zero := rfl

@[simp] theorem initPureState_x0 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x0 = 0#64 := rfl

@[simp] theorem initPureState_x1 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x1 = HALT_ADDR := rfl

@[simp] theorem initPureState_x2 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x2 = INIT_SP := rfl

@[simp] theorem initPureState_x10 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x10 = IN_BASE := rfl

@[simp] theorem initPureState_x11 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x11 = (pureMetaArgs inp).getD 0 0#64 := rfl

@[simp] theorem initPureState_x12 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x12 = (pureMetaArgs inp).getD 1 0#64 := rfl

@[simp] theorem initPureState_x13 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x13 = (pureMetaArgs inp).getD 2 0#64 := rfl

@[simp] theorem initPureState_x14 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x14 = (pureMetaArgs inp).getD 3 0#64 := rfl

@[simp] theorem initPureState_x15 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x15 = (pureMetaArgs inp).getD 4 0#64 := rfl

@[simp] theorem initPureState_x16 (words : List InstWord) (inp : PureInput) :
    (initPureState words inp).getReg .x16 = OUT_BASE := rfl

@[simp] theorem initMachineStateAtFrame_pc (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).pc = frame.codeBase := rfl

@[simp] theorem initMachineStateAtFrame_code (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).code = loadWords frame.codeBase words := rfl

@[simp] theorem initMachineStateAtFrame_mem (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).mem = initMemWords frame.inBase st := rfl

@[simp] theorem initMachineStateAtFrame_cost (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).cost = CostVec.zero := rfl

@[simp] theorem initMachineStateAtFrame_x0 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x0 = 0#64 := rfl

@[simp] theorem initMachineStateAtFrame_x1 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x1 = frame.haltAddr := rfl

@[simp] theorem initMachineStateAtFrame_x2 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x2 = frame.spInit := rfl

@[simp] theorem initMachineStateAtFrame_x10 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x10 = frame.inBase := rfl

@[simp] theorem initMachineStateAtFrame_x11 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x11 = BitVec.ofNat 64 st.length := rfl

@[simp] theorem initMachineStateAtFrame_x12 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x12 = cmd := rfl

@[simp] theorem initMachineStateAtFrame_x13 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x13 = a0 := rfl

@[simp] theorem initMachineStateAtFrame_x14 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x14 = a1 := rfl

@[simp] theorem initMachineStateAtFrame_x15 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x15 = a2 := rfl

@[simp] theorem initMachineStateAtFrame_x16 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x16 = frame.outBase := rfl

@[simp] theorem initMachineStateAtFrame_x17 (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineStateAtFrame frame words st cmd a0 a1 a2).getReg .x17 = frame.effectBase := rfl

@[simp] theorem initMachineState_pc (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).pc = CODE_BASE := rfl

@[simp] theorem initMachineState_code (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).code = loadWords CODE_BASE words := rfl

@[simp] theorem initMachineState_mem (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).mem = initMemWords IN_BASE st := rfl

@[simp] theorem initMachineState_cost (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).cost = CostVec.zero := rfl

@[simp] theorem initMachineState_x0 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x0 = 0#64 := rfl

@[simp] theorem initMachineState_x1 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x1 = HALT_ADDR := rfl

@[simp] theorem initMachineState_x2 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x2 = INIT_SP := rfl

@[simp] theorem initMachineState_x10 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x10 = IN_BASE := rfl

@[simp] theorem initMachineState_x11 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x11 = BitVec.ofNat 64 st.length := rfl

@[simp] theorem initMachineState_x12 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x12 = cmd := rfl

@[simp] theorem initMachineState_x13 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x13 = a0 := rfl

@[simp] theorem initMachineState_x14 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x14 = a1 := rfl

@[simp] theorem initMachineState_x15 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x15 = a2 := rfl

@[simp] theorem initMachineState_x16 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x16 = OUT_BASE := rfl

@[simp] theorem initMachineState_x17 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x17 = EFFECT_BASE := rfl

/-- Every element address `IN_BASE + 8*k` for `k < MAX_ARRAY_LEN` is a valid aligned 8-byte RAM address. -/
theorem inBase_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hmax : k < 1024 := hk
  simp only [IN_BASE, RAM_BASE, RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every element address `OUT_BASE + 8*k` for `k < MAX_ARRAY_LEN` is a valid aligned 8-byte RAM address. -/
theorem outBase_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hmax : k < 1024 := hk
  simp only [OUT_BASE, RAM_BASE, RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every effect word address `EFFECT_BASE + 8*k` for `k < 4 * MAX_EFFECTS` is a valid aligned 8-byte RAM address. -/
theorem effectBase_valid_dword (k : Nat) (hk : k < 4 * MAX_EFFECTS) :
    isValidAlignedAddr (EFFECT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hmax : k < 256 := hk
  simp only [EFFECT_BASE, RAM_BASE, RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Reading doubleword `k` from the initialized input buffer at `IN_BASE + 8*k` returns `xs[k]`. -/
theorem readDword_initPureMem (xs : List Word) (k : Nat) (hk : k < xs.length)
    (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    readDword (initMemWords IN_BASE xs) (IN_BASE + BitVec.ofNat 64 (8 * k)) = xs[k]'hk :=
  readDword_initMemWords IN_BASE xs k hk (by unfold MAX_ARRAY_LEN at hmax; omega)

/-- Reading a single output word from `OUT_BASE`. -/
theorem readOutWords_one (m : Word → BitVec 8) :
    readOutWords m 1 = [readDword m OUT_BASE] := by
  simp [readOutWords, readOutWordsAt]

@[simp]
theorem readOutWordsAt_length (outBase : Word) (m : Word → BitVec 8) (count : Nat) :
    (readOutWordsAt outBase m count).length = count := by
  simp [readOutWordsAt]

@[simp]
theorem readOutWords_length (m : Word → BitVec 8) (count : Nat) :
    (readOutWords m count).length = count := by
  simp [readOutWords]

theorem readOutWordsAt_getElem (outBase : Word) (m : Word → BitVec 8) (count k : Nat)
    (hk : k < count) :
    (readOutWordsAt outBase m count)[k]'(by simp [hk]) =
      readDword m (outBase + BitVec.ofNat 64 (8 * k)) := by
  simp [readOutWordsAt]

theorem readOutWords_getElem (m : Word → BitVec 8) (count k : Nat) (hk : k < count) :
    (readOutWords m count)[k]'(by simp [hk]) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) := by
  simp [readOutWords, readOutWordsAt]

@[simp]
theorem readEffectsAt_length (effectBase : Word) (m : Word → BitVec 8) (count : Nat) :
    (readEffectsAt effectBase m count).length = count := by
  simp [readEffectsAt]

@[simp]
theorem readEffects_length (m : Word → BitVec 8) (count : Nat) :
    (readEffects m count).length = count := by
  simp [readEffects]

theorem readEffectsAt_getElem (effectBase : Word) (m : Word → BitVec 8) (count k : Nat)
    (hk : k < count) :
    (readEffectsAt effectBase m count)[k]'(by simp [hk]) = readEffectAt effectBase m k := by
  simp [readEffectsAt]

theorem readEffects_getElem (m : Word → BitVec 8) (count k : Nat) (hk : k < count) :
    (readEffects m count)[k]'(by simp [hk]) = readEffectAt EFFECT_BASE m k := by
  simp [readEffects, readEffectsAt]

/-- Component-wise cost bound implies total step-count bound. -/
theorem costVec_le_total {a b : CostVec} (h : a.le b) : a.total ≤ b.total := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold CostVec.total
  omega

/-- Any multi-step execution starting from zero cost whose final cost vector is bounded by
    `bound.eval n` executes at most `bound.totalSteps n` steps. -/
theorem totalCorrect_implies_steps_le {s s' : MachineState} {steps n : Nat}
    {bound : CostBound}
    (hcost0 : s.cost = CostVec.zero)
    (hrun : stepN steps s = some s')
    (hle : s'.cost.le (bound.eval n)) :
    steps ≤ bound.totalSteps n := by
  have htot := stepN_cost_total hrun
  rw [hcost0] at htot
  have hzero : CostVec.zero.total = 0 := rfl
  rw [hzero, Nat.zero_add] at htot
  have hleTot := costVec_le_total hle
  unfold CostBound.totalSteps
  omega

end Wrela.Constitution
