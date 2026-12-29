/-
  WrelaCore.Constitution.Bridge: Flat-memory & relocatable RV64IM ABI bridge connecting
  pure mathematical `WrelaCore.Semantics` and `WrelaCore.Constitution.Defaults` to
  `WrelaCore.Isa.Rv64`.
-/
import WrelaCore.Semantics
import WrelaCore.Isa.Rv64
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaCore.Constitution

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Core.RelationsAndOwnership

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

/-- Maximum RV64IM instruction word count between `CODE_BASE` (`0x80000000`) and
    `START_ADDR` (`0x80000ff0`). -/
def MAX_CODE_WORDS : Nat := 1020

/-- Parameterized execution frame for standalone and modularly composed RV64IM binaries,
    carrying explicit per-frame code and array-word capacity limits. -/
structure RelocatableFrame where
  codeBase     : Word
  inBase       : Word
  outBase      : Word
  effectBase   : Word
  scratchBase  : Word
  haltAddr     : Word
  spInit       : Word
  maxCodeWords : Nat := MAX_CODE_WORDS
  maxArrayLen  : Nat := MAX_ARRAY_LEN
  ramEnd       : Word := RAM_END
  deriving DecidableEq, BEq, Repr

/-- Standard top-level Wrela flat-memory ABI frame (`wrela/GRAMMAR.md`). -/
def standardFrame : RelocatableFrame :=
  { codeBase     := CODE_BASE
    inBase       := IN_BASE
    outBase      := OUT_BASE
    effectBase   := EFFECT_BASE
    scratchBase  := SCRATCH_BASE
    haltAddr     := HALT_ADDR
    spInit       := INIT_SP
    maxCodeWords := MAX_CODE_WORDS
    maxArrayLen  := MAX_ARRAY_LEN }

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

/-- Initial RV64IM machine state for pure specifications at an arbitrary `RelocatableFrame`,
    parameterized by hardware Zkr `entropyTape` and `seedOpstTape` (defaulting to zero / `es16`
    for deterministic backward compatibility while universally quantified in `TotalCorrectAtFrame`). -/
def initPureStateAtFrame (frame : RelocatableFrame) (words : List InstWord)
    (inp : PureInput)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { regs         := initPureRegsAt frame inp
    mem          := initMemWords frame.inBase inp.arrays.flatten
    code         := loadWords frame.codeBase words
    pc           := frame.codeBase
    cost         := CostVec.zero
    entropyTape  := entropyTape
    seedOpstTape := seedOpstTape
    ramEnd       := frame.ramEnd }

/-- Initial RV64IM machine state for pure specifications at `standardFrame`. -/
def initPureState (words : List InstWord) (inp : PureInput)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  initPureStateAtFrame standardFrame words inp entropyTape seedOpstTape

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

/-- Initial RV64IM machine state for machine and composite specifications at `frame`,
    parameterized by hardware Zkr `entropyTape` and `seedOpstTape`. -/
def initMachineStateAtFrame (frame : RelocatableFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { regs         := initMachineRegsAt frame st.length cmd a0 a1 a2
    mem          := initMemWords frame.inBase st
    code         := loadWords frame.codeBase words
    pc           := frame.codeBase
    cost         := CostVec.zero
    entropyTape  := entropyTape
    seedOpstTape := seedOpstTape
    ramEnd       := frame.ramEnd }

/-- Initial RV64IM machine state for machine and composite specifications at `standardFrame`. -/
def initMachineState (words : List InstWord) (st : List Word)
    (cmd a0 a1 a2 : Word)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  initMachineStateAtFrame standardFrame words st cmd a0 a1 a2 entropyTape seedOpstTape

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

/-- Total correctness and resource-bound obligation for a candidate RV64IM binary
    executing inside `frame` against a canonical `WrelaSpec`:
    - Universally quantified over ALL Zkr hardware entropy tapes (`entropyTape`) and
      `seedOpstTape`s (blocking Zkr `seed` Trojans mathematically at root cause);
    - Enforces `words.length ≤ frame.maxCodeWords` and total input/state words `≤ frame.maxArrayLen`;
    - Preserves the default-tape specialization projection for backward compatibility. -/
def TotalCorrectAtFrame (frame : RelocatableFrame) (spec : WrelaSpec)
    (words : List InstWord) (bound : CostBound) : Prop :=
  match spec with
  | .pure d =>
    (bound.valid ∧
     (∀ (inp : PureInput), pureDomain d inp → (inp.arrays.map List.length).sum ≤ frame.maxArrayLen) ∧
     ∀ (inp : PureInput) (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
       pureDomain d inp →
       ∃ steps s',
         stepN steps (initPureStateAtFrame frame words inp entropyTape seedOpstTape) = some s' ∧
         s'.pc = frame.haltAddr ∧
         s'.cost.le (bound.eval (pureInputSize inp.arrays)) ∧
         denotePureValid d inp
           (if d.outIsArray then readOutWordsAt frame.outBase s'.mem d.outWords
            else [s'.getReg .x10])) ∧
    words.length ≤ frame.maxCodeWords ∧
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
    (bound.valid ∧
     machineStateLen d ≤ frame.maxArrayLen ∧
     ∀ (st : List Word) (cmd a0 a1 a2 : Word)
       (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
       machineDomain d st →
       ∃ steps s',
         stepN steps (initMachineStateAtFrame frame words st cmd a0 a1 a2 entropyTape seedOpstTape) = some s' ∧
         s'.pc = frame.haltAddr ∧
         s'.cost.le (bound.eval (machineStateLen d)) ∧
         (s'.getReg .x12).toNat ≤ d.maxEffects ∧
         machineDomain d (readOutWordsAt frame.outBase s'.mem (machineStateLen d)) ∧
         denoteMachineValid d st cmd a0 a1 a2
           { status    := s'.getReg .x10
             reply     := s'.getReg .x11
             postState := readOutWordsAt frame.outBase s'.mem (machineStateLen d)
             effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }) ∧
    words.length ≤ frame.maxCodeWords ∧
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
    (bound.valid ∧
     composeStateLen d ≤ frame.maxArrayLen ∧
     ∀ (st : List Word) (cmd a0 a1 a2 : Word)
       (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
       composeDomain d st →
       ∃ steps s',
         stepN steps (initMachineStateAtFrame frame words st cmd a0 a1 a2 entropyTape seedOpstTape) = some s' ∧
         s'.pc = frame.haltAddr ∧
         s'.cost.le (bound.eval (composeStateLen d)) ∧
         (s'.getReg .x12).toNat ≤ d.maxEffects ∧
         composeDomain d (readOutWordsAt frame.outBase s'.mem (composeStateLen d)) ∧
         denoteComposeValid d st cmd a0 a1 a2
           { status    := s'.getReg .x10
             reply     := s'.getReg .x11
             postState := readOutWordsAt frame.outBase s'.mem (composeStateLen d)
             effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }) ∧
    words.length ≤ frame.maxCodeWords ∧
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

/-- Helper constructor for `TotalCorrectAtFrame (.pure d)` from an arbitrary-entropy proof. -/
theorem totalCorrectAtFrame_pure_of_allEntropy
    {frame : RelocatableFrame} {d : PureSpecDef} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (harr : ∀ inp, pureDomain d inp → (inp.arrays.map List.length).sum ≤ frame.maxArrayLen)
    (hall : ∀ (inp : PureInput) (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      pureDomain d inp →
      ∃ steps s',
        stepN steps (initPureStateAtFrame frame words inp entropyTape seedOpstTape) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize inp.arrays)) ∧
        denotePureValid d inp
          (if d.outIsArray then readOutWordsAt frame.outBase s'.mem d.outWords
           else [s'.getReg .x10])) :
    TotalCorrectAtFrame frame (.pure d) words bound :=
  ⟨⟨hvalid, harr, hall⟩, hlen, fun inp hdom => hall inp (fun _ => 0#64) (fun _ => .es16) hdom⟩

/-- Helper lifting any seed-free default-tape pure correctness proof to universal entropy
    quantification via `WrelaCore.Isa.Rv64.stepN_independent_of_entropy`! -/
theorem totalCorrectAtFrame_pure_of_noSeed
    {frame : RelocatableFrame} {d : PureSpecDef} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (harr : ∀ inp, pureDomain d inp → (inp.arrays.map List.length).sum ≤ frame.maxArrayLen)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (inp : PureInput),
      pureDomain d inp →
      ∃ steps s',
        stepN steps (initPureStateAtFrame frame words inp) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize inp.arrays)) ∧
        denotePureValid d inp
          (if d.outIsArray then readOutWordsAt frame.outBase s'.mem d.outWords
           else [s'.getReg .x10])) :
    TotalCorrectAtFrame frame (.pure d) words bound := by
  refine ⟨⟨hvalid, harr, fun inp entropyTape seedOpstTape hdom => ?_⟩, hlen, hdef⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hval⟩ := hdef inp hdom
  have hcode : CodeNoSeed (initPureStateAtFrame frame words inp).code :=
    codeNoSeed_loadWords frame.codeBase words hnoSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun entropyTape seedOpstTape
  refine ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, ?_⟩
  have hx10 : s2'.getReg .x10 = s'.getReg .x10 := by unfold MachineState.getReg; rw [hregs]
  rw [hmem, hx10]
  exact hval

/-- Helper lifting any seed-free default-tape machine correctness proof to universal entropy
    quantification via `WrelaCore.Isa.Rv64.stepN_independent_of_entropy`! -/
theorem totalCorrectAtFrame_machine_of_noSeed
    {frame : RelocatableFrame} {d : MachineSpecDef} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hstLen : machineStateLen d ≤ frame.maxArrayLen)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (st : List Word) (cmd a0 a1 a2 : Word),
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
            effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }) :
    TotalCorrectAtFrame frame (.machine d) words bound := by
  refine ⟨⟨hvalid, hstLen, fun st cmd a0 a1 a2 entropyTape seedOpstTape hdom => ?_⟩, hlen, hdef⟩
  obtain ⟨steps, s', hrun, hpc, hcost, heff, hpostDom, hsem⟩ := hdef st cmd a0 a1 a2 hdom
  have hcode : CodeNoSeed (initMachineStateAtFrame frame words st cmd a0 a1 a2).code :=
    codeNoSeed_loadWords frame.codeBase words hnoSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun entropyTape seedOpstTape
  have hreg : ∀ r, s2'.getReg r = s'.getReg r := fun r => by unfold MachineState.getReg; rw [hregs]
  refine ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
    by rw [hreg]; exact heff, by rw [hmem]; exact hpostDom, ?_⟩
  rw [hreg .x10, hreg .x11, hreg .x12, hmem]
  exact hsem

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

/-- Inherent constitutional non-vacuity obligation exported into `WrelaCore.Constitution`:
    enforces `init`-reachability non-vacuity (`specNonVacuousInit`), blocking Garden-of-Eden
    handlers and dead reject guards so `TotalCorrect ∧ WithinBudget ∧ NonVacuous` and
    `Lift.SpecImpossible` are provably mutually exclusive across ALL spec kinds! -/
def NonVacuous (spec : WrelaSpec) : Prop :=
  WrelaCore.Semantics.specNonVacuousInit spec

theorem nonVacuous_implies_specNonVacuous (spec : WrelaSpec) (h : NonVacuous spec) :
    WrelaCore.Semantics.specNonVacuous spec :=
  WrelaCore.Semantics.specNonVacuousInit_implies_specNonVacuous spec h

/-! ## Zkr `seed` Trojan Rejection Proof (`zkr_seed_trojan_blocked_by_totalCorrect`) -/

/-- Simple pure spec demanding constant output `0#64`. -/
def zkrTrojanSpec : PureSpecDef where
  arrayBounds := []
  scalarCount := 0
  outWords    := 1
  outIsArray  := false
  requires    := []
  ensures     := [.cmp .eq (.outWord 0) (.lit 0#64)]
  tie         := .smallest
  budget      := { constVal := 16 }

/-- Concrete Zkr `seed` Trojan RV64 binary:
    reads hardware entropy via `csrrw x5, seed, x0`, shifts bits `[15:0]` into `[63:48]`,
    returns the benign spec-compliant value `0#64` when `(seed & 0xffff) == 0`, and
    branches to a backdoor returning the WRONG value `1#64` whenever `(seed & 0xffff) != 0`! -/
def zkrSeedTrojanProg : List InstWord :=
  [ encodeExt (.seed .x5)          -- +0:  read Zkr seed CSR into x5
  , encode (.SLLI .x5 .x5 48#6)    -- +4:  isolate low 16 bits in bits [63:48]
  , encode (.BNE  .x5 .x0 12#13)   -- +8:  if (seed & 0xffff) != 0 -> branch to +20 (backdoor)
  , encode (.ADDI .x10 .x0 0#12)   -- +12: benign path: x10 := 0
  , encode (.JALR .x0 .x1 0#12)    -- +16: return to HALT_ADDR
  , encode (.ADDI .x10 .x0 1#12)   -- +20: BACKDOOR path: x10 := 1 (wrong answer!)
  , encode (.JALR .x0 .x1 0#12) ]  -- +24: return to HALT_ADDR

private theorem zkrTrojanSpec_dom_empty :
    pureDomain zkrTrojanSpec { arrays := [], scalars := [] } := by
  refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩
  · intro i hi; cases hi
  · intro p hp; cases hp

/-- Demonstration of why the old hardcoded all-zero tape was exploitable: on the default
    all-zero entropy tape, `zkrSeedTrojanProg` halts in 5 steps returning `0#64`. -/
theorem zkrSeedTrojanProg_passes_default_zero_tape :
    ∃ s',
      stepN 5 (initPureState zkrSeedTrojanProg { arrays := [], scalars := [] }) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 := by
  let s0 := initPureState zkrSeedTrojanProg { arrays := [], scalars := [] }
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encodeExt (.seed .x5)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SLLI .x5 .x5 48#6)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.BNE .x5 .x0 12#13)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.ADDI .x10 .x0 0#12)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 3 (by decide)
  have hc4 : s0.code (CODE_BASE + 16#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 4 (by decide)
  have hst0 := step_SEED_nonzero s0 .x5 (by decide) (by rw [hs0pc]; exact hc0)
  let s1 := ({ ((s0.setReg .x5 (formatSeedWord (s0.seedOpstTape s0.entropyIdx) (s0.entropyTape s0.entropyIdx))).setPC (s0.pc + 4#64)).clearLrReservation with entropyIdx := s0.entropyIdx + 1 }).addCost { alu := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x5 : s1.getReg .x5 = 0x80000000#64 := by
    simp [s1, s0, initPureState, initPureStateAtFrame, standardFrame, formatSeedWord,
          MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.clearLrReservation,
          MachineState.addCost]
  have hst1 := step_SLLI s1 .x5 .x5 48#6 (by rw [hs1pc]; exact hc1)
  let s2 := ((s1.setReg .x5 (s1.getReg .x5 <<< (48#6).toNat)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := by
    simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1pc]; decide
  have hs2x5 : s2.getReg .x5 = 0#64 := by
    simp only [s2, hs1x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s1 .x5 _ (by decide)]
    decide
  have hst2 := step_BNE s2 .x5 .x0 12#13 (by rw [hs2pc]; exact hc2) (by decide)
    (fun h => by rw [hs2x5] at h; exact absurd h (by decide))
  let s3 := (s2.setPC (if (s2.getReg .x5 != s2.getReg .x0) = true then s2.pc + BitVec.signExtend 64 12#13 else s2.pc + 4#64)).addCost { branch := 1 }
  have hs3pc : s3.pc = CODE_BASE + 12#64 := by
    simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2x5, MachineState.getReg_x0, hs2pc]
    decide
  have hst3 := step_ADDI s3 .x10 .x0 0#12 (by rw [hs3pc]; exact hc3)
  let s4 := ((s3.setReg .x10 (s3.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s3.pc + 4#64)).addCost { alu := 1 }
  have hs4pc : s4.pc = CODE_BASE + 16#64 := by
    simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3pc]; decide
  have hs4x1 : s4.getReg .x1 = HALT_ADDR := by
    simp [s4, s3, s2, s1, s0, initPureState, initPureStateAtFrame, standardFrame, initPureRegsAt,
          MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.clearLrReservation,
          MachineState.addCost]
  have hst4 := step_JALR s4 .x0 .x1 0#12 (by rw [hs4pc]; exact hc4) (by rw [hs4x1]; decide)
  let s5 := ((s4.setReg .x0 (s4.pc + 4#64)).setPC ((s4.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  refine ⟨s5, ?_, by simp [s5, hs4x1]; decide, by simp [s5, s4, MachineState.getReg, MachineState.setReg]⟩
  rw [stepN_cons 4 s0 s1 hst0, stepN_cons 3 s1 s2 hst1, stepN_cons 2 s2 s3 hst2,
      stepN_cons 1 s3 s4 hst3, stepN_cons 0 s4 s5 hst4, stepN_zero]

/-- Explicit P0 §1.1 negative security theorem:
    ANY Zkr `seed` Trojan branching on `(seed & 0xffff) != 0` to return a wrong answer
    CANNOT satisfy `TotalCorrect` for ANY `CostBound`, because `TotalCorrect` universally
    quantifies over arbitrary hardware `entropyTape`s and `seedOpstTape`s! -/
theorem zkr_seed_trojan_blocked_by_totalCorrect (cb : CostBound) :
    ¬ TotalCorrect (.pure zkrTrojanSpec) zkrSeedTrojanProg cb := by
  intro htc
  obtain ⟨⟨_, _, hall⟩, _, _⟩ := htc
  obtain ⟨steps, s', hrun, hhalt, _, hval⟩ :=
    hall { arrays := [], scalars := [] } (fun _ => 1#64) (fun _ => .es16) zkrTrojanSpec_dom_empty
  let s0 := initPureState zkrSeedTrojanProg { arrays := [], scalars := [] } (fun _ => 1#64) (fun _ => .es16)
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encodeExt (.seed .x5)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SLLI .x5 .x5 48#6)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.BNE .x5 .x0 12#13)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 2 (by decide)
  have hc5 : s0.code (CODE_BASE + 20#64) = some (encode (.ADDI .x10 .x0 1#12)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 5 (by decide)
  have hc6 : s0.code (CODE_BASE + 24#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initPureState, initPureStateAtFrame, standardFrame, zkrSeedTrojanProg] using
      loadWords_at CODE_BASE zkrSeedTrojanProg 6 (by decide)
  have hst0 := step_SEED_nonzero s0 .x5 (by decide) (by rw [hs0pc]; exact hc0)
  let s1 := ({ ((s0.setReg .x5 (formatSeedWord (s0.seedOpstTape s0.entropyIdx) (s0.entropyTape s0.entropyIdx))).setPC (s0.pc + 4#64)).clearLrReservation with entropyIdx := s0.entropyIdx + 1 }).addCost { alu := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x5 : s1.getReg .x5 = 0x80000001#64 := by
    simp [s1, s0, initPureState, initPureStateAtFrame, standardFrame, formatSeedWord,
          MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.clearLrReservation,
          MachineState.addCost]
  have hst1 := step_SLLI s1 .x5 .x5 48#6 (by rw [hs1pc]; exact hc1)
  let s2 := ((s1.setReg .x5 (s1.getReg .x5 <<< (48#6).toNat)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := by
    simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1pc]; decide
  have hs2x5 : s2.getReg .x5 = 0x0001000000000000#64 := by
    simp only [s2, hs1x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s1 .x5 _ (by decide)]
    decide
  have hst2 := step_BNE s2 .x5 .x0 12#13 (by rw [hs2pc]; exact hc2) (by decide) (fun _ => by rw [hs2pc]; decide)
  let s3 := (s2.setPC (if (s2.getReg .x5 != s2.getReg .x0) = true then s2.pc + BitVec.signExtend 64 12#13 else s2.pc + 4#64)).addCost { branch := 1 }
  have hs3pc : s3.pc = CODE_BASE + 20#64 := by
    simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2x5, MachineState.getReg_x0, hs2pc]
    decide
  have hst3 := step_ADDI s3 .x10 .x0 1#12 (by rw [hs3pc]; exact hc5)
  let s4 := ((s3.setReg .x10 (s3.getReg .x0 + BitVec.signExtend 64 1#12)).setPC (s3.pc + 4#64)).addCost { alu := 1 }
  have hs4pc : s4.pc = CODE_BASE + 24#64 := by
    simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3pc]; decide
  have hs4x1 : s4.getReg .x1 = HALT_ADDR := by
    simp [s4, s3, s2, s1, s0, initPureState, initPureStateAtFrame, standardFrame, initPureRegsAt,
          MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.clearLrReservation,
          MachineState.addCost]
  have hst4 := step_JALR s4 .x0 .x1 0#12 (by rw [hs4pc]; exact hc6) (by rw [hs4x1]; decide)
  let s5 := ((s4.setReg .x0 (s4.pc + 4#64)).setPC ((s4.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs5pc : s5.pc = HALT_ADDR := by simp [s5, hs4x1]; decide
  have hs5step : step s5 = none := by
    unfold step
    have hnone : s5.code HALT_ADDR = none := by
      change loadWords CODE_BASE zkrSeedTrojanProg HALT_ADDR = none
      unfold loadWords CODE_BASE HALT_ADDR zkrSeedTrojanProg
      decide
    rw [hs5pc, hnone]
  have hs5x10 : s5.getReg .x10 = 1#64 := by
    simp [s5, s4, MachineState.getReg, MachineState.setReg]
  -- Deterministically force `s' = s5` (since steps 0..4 have `pc ≠ HALT_ADDR` and step 5 traps on `HALT_ADDR`)
  change stepN steps s0 = some s' at hrun
  have hsEq : s' = s5 := by
    match steps with
    | 0 =>
      simp only [stepN_zero, Option.some.injEq] at hrun
      subst hrun; exact absurd hhalt (by decide)
    | 1 =>
      rw [stepN_cons 0 s0 s1 hst0, stepN_zero, Option.some.injEq] at hrun
      subst hrun; rw [hs1pc] at hhalt; exact absurd hhalt (by decide)
    | 2 =>
      rw [stepN_cons 1 s0 s1 hst0, stepN_cons 0 s1 s2 hst1, stepN_zero, Option.some.injEq] at hrun
      subst hrun; rw [hs2pc] at hhalt; exact absurd hhalt (by decide)
    | 3 =>
      rw [stepN_cons 2 s0 s1 hst0, stepN_cons 1 s1 s2 hst1, stepN_cons 0 s2 s3 hst2,
          stepN_zero, Option.some.injEq] at hrun
      subst hrun; rw [hs3pc] at hhalt; exact absurd hhalt (by decide)
    | 4 =>
      rw [stepN_cons 3 s0 s1 hst0, stepN_cons 2 s1 s2 hst1, stepN_cons 1 s2 s3 hst2,
          stepN_cons 0 s3 s4 hst3, stepN_zero, Option.some.injEq] at hrun
      subst hrun; rw [hs4pc] at hhalt; exact absurd hhalt (by decide)
    | 5 =>
      rw [stepN_cons 4 s0 s1 hst0, stepN_cons 3 s1 s2 hst1, stepN_cons 2 s2 s3 hst2,
          stepN_cons 1 s3 s4 hst3, stepN_cons 0 s4 s5 hst4, stepN_zero, Option.some.injEq] at hrun
      exact hrun.symm
    | k + 6 =>
      rw [stepN_cons (k + 5) s0 s1 hst0, stepN_cons (k + 4) s1 s2 hst1,
          stepN_cons (k + 3) s2 s3 hst2, stepN_cons (k + 2) s3 s4 hst3,
          stepN_cons (k + 1) s4 s5 hst4] at hrun
      unfold stepN at hrun
      rw [hs5step] at hrun
      cases hrun
  subst hsEq
  have hens := denotePureValid_implies_ensures hval
  have hp := hens.2 (.cmp .eq (.outWord 0) (.lit 0#64)) (by simp [zkrTrojanSpec])
  simp only [zkrTrojanSpec, Bool.false_eq_true, ↓reduceIte, evalPred, evalCmp, evalExpr,
             EvalEnv.ofPure, hs5x10] at hp
  exact absurd hp (by decide)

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

export WrelaCore.Isa.Rv64 (instrReadFootprint instrWriteFootprint)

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

/-- Memory read footprint(s) `(baseAddr, byteCount)` of an `ExtInstr` at state `s`
    (`vle64` active lanes, `lr_d`, and all 7 `amo*.d` ops). -/
def extReadFootprints (s : MachineState) (e : ExtInstr) : List (Word × Nat) :=
  match e with
  | .vle64 _ rs1 vm =>
    let a0 := s.getReg rs1
    (if extLaneActive s vm 0 then [(a0, 8)] else []) ++
    (if extLaneActive s vm 1 then [(a0 + 8#64, 8)] else [])
  | .lr_d _ rs1 _ _
  | .amoswap_d _ rs1 _ _ _ | .amoadd_d _ rs1 _ _ _ | .amoand_d _ rs1 _ _ _
  | .amoor_d _ rs1 _ _ _ | .amoxor_d _ rs1 _ _ _ | .amominu_d _ rs1 _ _ _
  | .amomaxu_d _ rs1 _ _ _ =>
    [(s.getReg rs1, 8)]
  | _ => []

/-- Memory write footprint(s) `(baseAddr, byteCount)` of an `ExtInstr` at state `s`
    (`vse64` active lanes, succeeding `sc_d`, and all 7 `amo*.d` ops). -/
def extWriteFootprints (s : MachineState) (e : ExtInstr) : List (Word × Nat) :=
  match e with
  | .vse64 _ rs1 vm =>
    let a0 := s.getReg rs1
    (if extLaneActive s vm 0 then [(a0, 8)] else []) ++
    (if extLaneActive s vm 1 then [(a0 + 8#64, 8)] else [])
  | .sc_d _ rs1 _ _ _ =>
    if s.lrReservation == some (s.getReg rs1) then [(s.getReg rs1, 8)] else []
  | .amoswap_d _ rs1 _ _ _ | .amoadd_d _ rs1 _ _ _ | .amoand_d _ rs1 _ _ _
  | .amoor_d _ rs1 _ _ _ | .amoxor_d _ rs1 _ _ _ | .amominu_d _ rs1 _ _ _
  | .amomaxu_d _ rs1 _ _ _ =>
    [(s.getReg rs1, 8)]
  | _ => []

/-- True iff extension instruction `e` at `s` writes byte address `a`. -/
def extWritesByte (s : MachineState) (e : ExtInstr) (a : Word) : Bool :=
  (extWriteFootprints s e).any (fun fp =>
    (List.range fp.2).any (fun k => a == fp.1 + BitVec.ofNat 64 k))

/-- Every byte read by extension instruction `e` at `s` satisfies `readSet`. -/
def extReadIn (s : MachineState) (e : ExtInstr) (readSet : Word → Bool) : Prop :=
  ∀ fp ∈ extReadFootprints s e, ∀ k : Nat, k < fp.2 → readSet (fp.1 + BitVec.ofNat 64 k) = true

/-- Every byte written by extension instruction `e` at `s` satisfies `writeRegion`. -/
def extWriteIn (s : MachineState) (e : ExtInstr) (writeRegion : Word → Bool) : Prop :=
  ∀ fp ∈ extWriteFootprints s e, ∀ k : Nat, k < fp.2 → writeRegion (fp.1 + BitVec.ofNat 64 k) = true

/-- Agreement of all extension architectural state fields (`vregs`, `vl`, `vtype`, `vill`,
    `lrReservation`, `lrFresh`, `entropyTape`, `seedOpstTape`, `entropyIdx`) plus monotone
    `effectiveRamEnd` containment across two states. -/
def SameExtState (sA sB : MachineState) : Prop :=
  sB.vregs = sA.vregs ∧
  sB.vl = sA.vl ∧
  sB.vtype = sA.vtype ∧
  sB.vill = sA.vill ∧
  sB.lrReservation = sA.lrReservation ∧
  sB.lrFresh = sA.lrFresh ∧
  sB.entropyTape = sA.entropyTape ∧
  sB.seedOpstTape = sA.seedOpstTape ∧
  sB.entropyIdx = sA.entropyIdx ∧
  effectiveRamEnd sA.ramEnd ≤ effectiveRamEnd sB.ramEnd

/-- Initial clean extension-state precondition for a host calling a relocatable child binary
    (matching the defaults of `initMachineStateAtFrame` for any `entropyTape`/`seedOpstTape`). -/
def ExtStateClean (s : MachineState) : Prop :=
  s.vregs = (fun _ => (0#64, 0#64)) ∧
  s.vl = 0 ∧
  s.vtype = 0#11 ∧
  s.vill = true ∧
  s.lrReservation = none ∧
  s.lrFresh = false ∧
  s.entropyIdx = 0

/-- Multi-step RV64IM + Zbb + RVV 1.0 + RV64A/FENCE/Zkr execution confined to `codeRegion`
    and `writeRegion`, tracking the monotone set `valid` of memory bytes whose values are
    initialized or written by the trace. Supports BOTH all 62 base RV64IM instructions (`step`)
    AND all 27 unified extension instructions (`stepExt`)! -/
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
  | stepExt {n : Nat} {valid valid' : Word → Bool} {s s1 s2 : MachineState}
      {w : InstWord} {e : ExtInstr}
      (hcode : codeRegion s.pc = true)
      (hfetch : s.code s.pc = some w)
      (hbase : decode w = none)
      (hdec : decodeExt w = some e)
      (hread : extReadIn s e valid)
      (hwrite : extWriteIn s e writeRegion)
      (hstep : step s = some s1)
      (hrest : StepNConfined codeRegion writeRegion n
        (fun a => valid a || extWritesByte s e a) s1 valid' s2) :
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
  | stepExt _ _ _ _ _ _ hstep _ ih =>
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
  | stepExt hcode hfetch hbase hdec hread hwrite hstep _ ih =>
    rw [Nat.succ_add]
    exact StepNConfined.stepExt hcode hfetch hbase hdec hread hwrite hstep (ih h2)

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
  | stepExt _ _ _ _ _ _ _ _ ih =>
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

private theorem sameExt_setReg {sA sB : MachineState} (h : SameExtState sA sB) (r : Reg) (v : Word) :
    SameExtState (sA.setReg r v) (sB.setReg r v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [MachineState.setReg] <;> split <;> assumption

private theorem sameExt_setPC {sA sB : MachineState} (h : SameExtState sA sB) (p : Word) :
    SameExtState (sA.setPC p) (sB.setPC p) := h

private theorem sameExt_setMem {sA sB : MachineState} (h : SameExtState sA sB) (mA mB : Word → BitVec 8) :
    SameExtState (sA.setMem mA) (sB.setMem mB) := by
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, rfl, rfl, h7, h8, h9, h10⟩

private theorem sameExt_clearLr {sA sB : MachineState} (h : SameExtState sA sB) :
    SameExtState sA.clearLrReservation sB.clearLrReservation := by
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, rfl, rfl, h7, h8, h9, h10⟩

private theorem sameExt_setVReg {sA sB : MachineState} (h : SameExtState sA sB)
    (idx : BitVec 5) (val : Word × Word) :
    SameExtState (sA.setVReg idx val) (sB.setVReg idx val) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  funext k; unfold MachineState.setVReg; dsimp only; rw [h1]

private theorem sameExt_setVConfig {sA sB : MachineState} (h : SameExtState sA sB)
    (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    SameExtState (sA.setVConfig vt vl vill) (sB.setVConfig vt vl vill) := by
  obtain ⟨h1, _, _, _, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, rfl, rfl, rfl, h5, h6, h7, h8, h9, h10⟩

private theorem sameExt_addCost {sA sB : MachineState} (h : SameExtState sA sB) (c : CostVec) :
    SameExtState (sA.addCost c) (sB.addCost c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, rfl, h7, h8, h9, h10⟩
  unfold MachineState.addCost; dsimp only; rw [h5, h6]

private theorem extValidPair_mono {act0 act1 : Bool} {rA rB addr0 addr1 : Word}
    (hram : effectiveRamEnd rA ≤ effectiveRamEnd rB)
    (h : ((act0 && !isValidAlignedAddrIn rA addr0 8) || (act1 && !isValidAlignedAddrIn rA addr1 8)) = false) :
    ((act0 && !isValidAlignedAddrIn rB addr0 8) || (act1 && !isValidAlignedAddrIn rB addr1 8)) = false := by
  have h0 : (act0 && !isValidAlignedAddrIn rA addr0 8) = false := by
    cases h' : (act0 && !isValidAlignedAddrIn rA addr0 8) <;> simp_all
  have h1 : (act1 && !isValidAlignedAddrIn rA addr1 8) = false := by
    cases h' : (act1 && !isValidAlignedAddrIn rA addr1 8) <;> simp_all
  have h0' : (act0 && !isValidAlignedAddrIn rB addr0 8) = false := by
    cases act0
    · rfl
    · simp only [Bool.true_and, Bool.not_eq_false'] at h0 ⊢
      exact isValidAlignedAddrIn_mono hram h0
  have h1' : (act1 && !isValidAlignedAddrIn rB addr1 8) = false := by
    cases act1
    · rfl
    · simp only [Bool.true_and, Bool.not_eq_false'] at h1 ⊢
      exact isValidAlignedAddrIn_mono hram h1
  simp [h0', h1']

private theorem congr_alu_step {writeRegion valid : Word → Bool}
    {sA sB : MachineState} {i : Instr} {rd : Reg} {vA vB : Word}
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hv : vB = vA)
    (hmem : MemAgreesOn valid sA.mem sB.mem)
    (hnowrite : ∀ a, instrWritesByte sA i a = false)
    (hexecB : execInstr sB i = some ((sB.setReg rd vB).setPC (sB.pc + 4#64))) :
    ∃ sB1 : MachineState,
      execInstr sB i = some sB1 ∧
      sB1.pc = ((sA.setReg rd vA).setPC (sA.pc + 4#64)).pc ∧
      (∀ r, sB1.getReg r = ((sA.setReg rd vA).setPC (sA.pc + 4#64)).getReg r) ∧
      sB1.code = sB.code ∧
      sB1.cost = sB.cost ∧
      FramePreserves writeRegion sB.mem sB1.mem ∧
      MemAgreesOn (fun a => valid a || instrWritesByte sA i a) ((sA.setReg rd vA).setPC (sA.pc + 4#64)).mem sB1.mem ∧
      (SameExtState sA sB → SameExtState ((sA.setReg rd vA).setPC (sA.pc + 4#64)) sB1) := by
  refine ⟨_, hexecB, congrArg (· + 4#64) hpc, ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
  · intro r
    rw [MachineState.getReg_setPC, MachineState.getReg_setPC, hv]
    exact setReg_getReg_congr rd vA hregs r
  · intro a ha
    dsimp only at ha
    rw [hnowrite a, Bool.or_false] at ha
    simpa using hmem a ha
  · rw [hpc, hv]
    exact sameExt_setPC (sameExt_setReg hext rd vA) (sA.pc + 4#64)

/-- Single-instruction congruence over disjoint/agreed memory footprints for all 62 RV64IM
    instructions, also preserving full extension architectural state `SameExtState`. -/
theorem execInstr_congr {writeRegion valid : Word → Bool}
    {sA sA1 sB : MachineState} {i : Instr}
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hram : effectiveRamEnd sA.ramEnd ≤ effectiveRamEnd sB.ramEnd)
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
      MemAgreesOn (fun a => valid a || instrWritesByte sA i a) sA1.mem sB1.mem ∧
      (SameExtState sA sB → SameExtState sA1 sB1) := by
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
    dsimp only [execInstr] at hexec
    injection hexec with hexec'; subst hexec'
    exact congr_alu_step hpc hregs (by simp only [hpc, hregs]) hmem (fun _ => rfl) rfl
  -- Loads (7 instructions)
  | LB rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrb : readByte sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readByte sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readByte_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LB rd rs1 imm) =
          some ((sB.setReg rd (BitVec.signExtend 64 (readByte sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrb]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrb]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  | LBU rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrb : readByte sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readByte sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readByte_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LBU rd rs1 imm) =
          some ((sB.setReg rd (BitVec.zeroExtend 64 (readByte sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrb]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrb]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  | LH rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrh : readHalf sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readHalf sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readHalf_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LH rd rs1 imm) =
          some ((sB.setReg rd (BitVec.signExtend 64 (readHalf sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrh]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrh]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  | LHU rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrh : readHalf sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readHalf sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readHalf_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LHU rd rs1 imm) =
          some ((sB.setReg rd (BitVec.zeroExtend 64 (readHalf sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrh]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrh]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  | LW rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrw : readWord sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readWord sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readWord_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LW rd rs1 imm) =
          some ((sB.setReg rd (BitVec.signExtend 64 (readWord sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrw]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrw]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  | LWU rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrw : readWord sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readWord sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readWord_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LWU rd rs1 imm) =
          some ((sB.setReg rd (BitVec.zeroExtend 64 (readWord sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrw]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrw]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  | LD rd rs1 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrd : readDword sB.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) =
          readDword sA.mem (sA.getReg rs1 + BitVec.signExtend 64 imm) :=
        readDword_congr (fun k hk => hmem _ (hread k hk))
      have hexecB : execInstr sB (.LD rd rs1 imm) =
          some ((sB.setReg rd (readDword sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, by simp, by simp, by simp [framePreserves_refl], ?_, fun hext => ?_⟩
      · simp only [MachineState.getReg_setPC, hregs, hrd]
        exact setReg_getReg_congr rd _ hregs
      · simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem
      · simp only [hpc, hregs, hrd]; exact sameExt_setPC (sameExt_setReg hext rd _) _
    · cases hexec
  -- Stores (4 instructions)
  | SB rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hw0 : writeRegion (sA.getReg rs1 + BitVec.signExtend 64 imm) = true := by
        simpa [word_add_zero] using hwrite 0 (by decide)
      have hexecB : execInstr sB (.SB rs1 rs2 imm) =
          some ((sB.setMem (writeByte sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 8 (sB.getReg rs2)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_, fun hext => ?_⟩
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
      · simp only [hpc]; exact sameExt_setPC (sameExt_setMem hext _ _) _
    · cases hexec
  | SH rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have ⟨hfr, hag⟩ := writeHalf_frame_and_agree (v := BitVec.setWidth 16 (sA.getReg rs2)) hwrite hmem
      have hexecB : execInstr sB (.SH rs1 rs2 imm) =
          some ((sB.setMem (writeHalf sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 16 (sB.getReg rs2)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_, fun hext => ?_⟩
      · simpa [hregs] using hfr
      · simpa [hregs, instrWritesByte, instrWriteFootprint] using hag
      · simp only [hpc]; exact sameExt_setPC (sameExt_setMem hext _ _) _
    · cases hexec
  | SW rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have ⟨hfr, hag⟩ := writeWord_frame_and_agree (v := BitVec.setWidth 32 (sA.getReg rs2)) hwrite hmem
      have hexecB : execInstr sB (.SW rs1 rs2 imm) =
          some ((sB.setMem (writeWord sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 32 (sB.getReg rs2)))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_, fun hext => ?_⟩
      · simpa [hregs] using hfr
      · simpa [hregs, instrWritesByte, instrWriteFootprint] using hag
      · simp only [hpc]; exact sameExt_setPC (sameExt_setMem hext _ _) _
    · cases hexec
  | SD rs1 rs2 imm =>
    simp only [execInstr] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have ⟨hfr, hag⟩ := writeDword_frame_and_agree (v := sA.getReg rs2) hwrite hmem
      have hexecB : execInstr sB (.SD rs1 rs2 imm) =
          some ((sB.setMem (writeDword sB.mem (sB.getReg rs1 + BitVec.signExtend 64 imm) (sB.getReg rs2))).setPC (sB.pc + 4#64)) := by
        simp only [execInstr, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], by simp, by simp, ?_, ?_, fun hext => ?_⟩
      · simpa [hregs] using hfr
      · simpa [hregs, instrWritesByte, instrWriteFootprint] using hag
      · simp only [hpc]; exact sameExt_setPC (sameExt_setMem hext _ _) _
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
          by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem,
          fun hext => by simp only [hpc]; exact sameExt_setPC hext _⟩
        simp only [execInstr, hregs, hpc, hcond, halign, ↓reduceIte]
      · cases hexec
    · next hcond =>
      simp only [Option.some.injEq] at hexec; subst hexec
      refine ⟨sB.setPC (sB.pc + 4#64), ?_, by simp [hpc], by simp [hregs], by simp, by simp,
        by simp [framePreserves_refl],
        by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem,
        fun hext => by simp only [hpc]; exact sameExt_setPC hext _⟩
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
        by simp [framePreserves_refl], by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem,
        fun hext => by simp only [hpc]; exact sameExt_setPC (sameExt_setReg hext rd _) _⟩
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
        by simp [framePreserves_refl], by simpa [instrWritesByte, instrWriteFootprint] using hmemNoWrite hmem,
        fun hext => by simp only [hpc, hregs]; exact sameExt_setPC (sameExt_setReg hext rd _) _⟩
      simp only [MachineState.getReg_setPC, hpc]
      exact setReg_getReg_congr rd _ hregs
    · cases hexec

private theorem congr_ext_amo_step {writeRegion valid : Word → Bool}
    {sA sB : MachineState} {e : ExtInstr} {rd : Reg} {addr vOldA vOldB vNewA vNewB : Word}
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hext : SameExtState sA sB)
    (hmem : MemAgreesOn valid sA.mem sB.mem)
    (hvOld : vOldB = vOldA)
    (hw8 : ∀ k : Nat, k < 8 → writeRegion (addr + BitVec.ofNat 64 k) = true)
    (hwb : ∀ a, extWritesByte sA e a = (List.range 8).any (fun k => a == addr + BitVec.ofNat 64 k))
    (hexecB : execExt sB e =
      some (((sB.setMem (writeDword sB.mem addr vNewB)).setReg rd vOldB).setPC (sB.pc + 4#64)))
    (hvNew : vNewB = vNewA) :
    ∃ sB1 : MachineState,
      execExt sB e = some sB1 ∧
      sB1.pc = (((sA.setMem (writeDword sA.mem addr vNewA)).setReg rd vOldA).setPC (sA.pc + 4#64)).pc ∧
      (∀ r, sB1.getReg r = (((sA.setMem (writeDword sA.mem addr vNewA)).setReg rd vOldA).setPC (sA.pc + 4#64)).getReg r) ∧
      SameExtState (((sA.setMem (writeDword sA.mem addr vNewA)).setReg rd vOldA).setPC (sA.pc + 4#64)) sB1 ∧
      sB1.code = sB.code ∧
      sB1.cost = sB.cost ∧
      FramePreserves writeRegion sB.mem sB1.mem ∧
      MemAgreesOn (fun a => valid a || extWritesByte sA e a)
        (((sA.setMem (writeDword sA.mem addr vNewA)).setReg rd vOldA).setPC (sA.pc + 4#64)).mem sB1.mem := by
  have ⟨hfr, hag⟩ := writeDword_frame_and_agree (v := vNewA) hw8 hmem
  refine ⟨_, hexecB, congrArg (· + 4#64) hpc, ?_, ?_, by simp, by simp, ?_, ?_⟩
  · intro r
    rw [MachineState.getReg_setPC, MachineState.getReg_setPC, hvOld]
    exact setReg_getReg_congr rd vOldA (fun r' => by simp [hregs]) r
  · rw [hpc, hvOld, hvNew]
    exact sameExt_setPC (sameExt_setReg (sameExt_setMem hext _ _) rd vOldA) (sA.pc + 4#64)
  · simpa [hvNew] using hfr
  · intro a ha
    dsimp only at ha
    rw [hwb a] at ha
    simpa [hvNew] using hag a ha

/-- Single-instruction congruence over disjoint/agreed memory footprints for ALL 27 unified
    RV64 extension instructions (`Zbb`, `RVV 1.0`, `RV64A`, `FENCE`, `FENCE.TSO`, `Zkr`),
    enabling modular relocatable composition (`RelocatableContract`) with ISA extensions! -/
theorem execExt_congr {writeRegion valid : Word → Bool}
    {sA sA1 sB : MachineState} {e : ExtInstr}
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hext : SameExtState sA sB)
    (hmem : MemAgreesOn valid sA.mem sB.mem)
    (hread : extReadIn sA e valid)
    (hwrite : extWriteIn sA e writeRegion)
    (hexec : execExt sA e = some sA1) :
    ∃ sB1 : MachineState,
      execExt sB e = some sB1 ∧
      sB1.pc = sA1.pc ∧
      (∀ r, sB1.getReg r = sA1.getReg r) ∧
      SameExtState sA1 sB1 ∧
      sB1.code = sB.code ∧
      sB1.cost = sB.cost ∧
      FramePreserves writeRegion sB.mem sB1.mem ∧
      MemAgreesOn (fun a => valid a || extWritesByte sA e a) sA1.mem sB1.mem := by
  have hmemNoWrite : ∀ {mA mB : Word → BitVec 8}, MemAgreesOn valid mA mB →
      MemAgreesOn (fun a => valid a || false) mA mB := by
    intro mA mB hm a ha
    simp only [Bool.or_false] at ha
    exact hm a ha
  have hvreg : ∀ idx, sB.getVReg idx = sA.getVReg idx := fun idx => by
    unfold MachineState.getVReg; rw [hext.1]
  have hvl : sB.vl = sA.vl := hext.2.1
  have hvt : sB.vtype = sA.vtype := hext.2.2.1
  have hvill : sB.vill = sA.vill := hext.2.2.2.1
  have hlr : sB.lrReservation = sA.lrReservation := hext.2.2.2.2.1
  have hent : sB.entropyTape = sA.entropyTape := hext.2.2.2.2.2.2.1
  have hopst : sB.seedOpstTape = sA.seedOpstTape := hext.2.2.2.2.2.2.2.1
  have hidx : sB.entropyIdx = sA.entropyIdx := hext.2.2.2.2.2.2.2.2.1
  have hram : effectiveRamEnd sA.ramEnd ≤ effectiveRamEnd sB.ramEnd := hext.2.2.2.2.2.2.2.2.2
  have hcfg : extIsConfiguredE64M1 sB = extIsConfiguredE64M1 sA := by
    unfold extIsConfiguredE64M1; rw [hvill, hvt, hvl]
  have hact : ∀ vm k, extLaneActive sB vm k = extLaneActive sA vm k := fun vm k => by
    unfold extLaneActive; rw [hvl, hext.1]
  cases e with
  -- Zbb (5)
  | clz rd rs1 | ctz rd rs1 | cpop rd rs1 | minu rd rs1 rs2 | maxu rd rs1 rs2 =>
    simp only [execExt, Option.some.injEq] at hexec; subst hexec
    refine ⟨_, rfl, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
      by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
    · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, hregs]
      exact setReg_getReg_congr rd _ hregs
    · simp only [hpc, hregs]; exact sameExt_clearLr (sameExt_setPC (sameExt_setReg hext rd _) _)
  -- RVV vsetvli
  | vsetvli rd rs1 vtypei =>
    simp only [execExt] at hexec
    by_cases hv : extIsValidVTypeE64M1 vtypei = false
    · simp only [hv, Bool.not_false, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
      have hexecB : execExt sB (.vsetvli rd rs1 vtypei) =
          some ((((sB.setReg rd 0#64).setVConfig 0#11 0 true).setPC (sB.pc + 4#64)).clearLrReservation) := by
        simp only [execExt, hv, Bool.not_false, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, MachineState.getReg_setVConfig]
        exact setReg_getReg_congr rd _ hregs
      · simp only [hpc]; exact sameExt_clearLr (sameExt_setPC (sameExt_setVConfig (sameExt_setReg hext rd _) _ _ _) _)
    · have hvtTrue : extIsValidVTypeE64M1 vtypei = true := by cases h' : extIsValidVTypeE64M1 vtypei <;> simp_all
      simp only [hvtTrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
      split at hexec
      · next hrs1 =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.vsetvli rd rs1 vtypei) =
            some ((((sB.setReg rd (BitVec.ofNat 64 (min (sB.getReg rs1).toNat 2))).setVConfig vtypei (min (sB.getReg rs1).toNat 2) false).setPC (sB.pc + 4#64)).clearLrReservation) := by
          simp [execExt, hvtTrue, hrs1]
        refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
        · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, MachineState.getReg_setVConfig, hregs]
          exact setReg_getReg_congr rd _ hregs
        · simp only [hpc, hregs]; exact sameExt_clearLr (sameExt_setPC (sameExt_setVConfig (sameExt_setReg hext rd _) _ _ _) _)
      · next hrs1 =>
        split at hexec
        · next hrd =>
          simp only [Option.some.injEq] at hexec; subst hexec
          have hexecB : execExt sB (.vsetvli rd rs1 vtypei) =
              some ((((sB.setReg rd 2#64).setVConfig vtypei 2 false).setPC (sB.pc + 4#64)).clearLrReservation) := by
            simp [execExt, hvtTrue, hrs1, hrd]
          refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
            by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
          · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, MachineState.getReg_setVConfig]
            exact setReg_getReg_congr rd _ hregs
          · simp only [hpc]; exact sameExt_clearLr (sameExt_setPC (sameExt_setVConfig (sameExt_setReg hext rd _) _ _ _) _)
        · next hrd =>
          cases hcf : extIsConfiguredE64M1 sA with
          | true =>
            simp only [hcf, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
            have hexecB : execExt sB (.vsetvli rd rs1 vtypei) =
                some ((((sB.setReg rd (BitVec.ofNat 64 sB.vl)).setVConfig vtypei sB.vl false).setPC (sB.pc + 4#64)).clearLrReservation) := by
              simp only [execExt, hvtTrue, Bool.not_true, Bool.false_eq_true, hrs1, hrd, hcfg, hcf, ↓reduceIte]
            refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
              by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
            · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, MachineState.getReg_setVConfig, hvl]
              exact setReg_getReg_congr rd _ hregs
            · simp only [hpc, hvl]; exact sameExt_clearLr (sameExt_setPC (sameExt_setVConfig (sameExt_setReg hext rd _) _ _ _) _)
          | false =>
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
            have hexecB : execExt sB (.vsetvli rd rs1 vtypei) =
                some ((((sB.setReg rd 0#64).setVConfig 0#11 0 true).setPC (sB.pc + 4#64)).clearLrReservation) := by
              simp only [execExt, hvtTrue, Bool.not_true, Bool.false_eq_true, hrs1, hrd, hcfg, hcf, ↓reduceIte]
            refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
              by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
            · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, MachineState.getReg_setVConfig]
              exact setReg_getReg_congr rd _ hregs
            · simp only [hpc]; exact sameExt_clearLr (sameExt_setPC (sameExt_setVConfig (sameExt_setReg hext rd _) _ _ _) _)
  -- RVV vle64
  | vle64 vd rs1 vm =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      split at hexec
      · cases hexec
      · next hmask =>
        split at hexec
        · cases hexec
        · next hvalidAddr =>
          simp only [Option.some.injEq] at hexec; subst hexec
          have hvalidAddrB := extValidPair_mono hram (by simpa using hvalidAddr)
          have hl0 : (if extLaneActive sB vm 0 = true then readDword sB.mem (sB.getReg rs1) else (sB.getVReg vd).1) =
              (if extLaneActive sA vm 0 = true then readDword sA.mem (sA.getReg rs1) else (sA.getVReg vd).1) := by
            rw [hact, hregs, hvreg]
            by_cases ha0 : extLaneActive sA vm 0 = true
            · simp only [ha0, ↓reduceIte]
              exact readDword_congr (fun k hk => hmem _ (hread (sA.getReg rs1, 8) (by simp [extReadFootprints, ha0]) k hk))
            · simp [ha0]
          have hl1 : (if extLaneActive sB vm 1 = true then readDword sB.mem (sB.getReg rs1 + 8#64) else (sB.getVReg vd).2) =
              (if extLaneActive sA vm 1 = true then readDword sA.mem (sA.getReg rs1 + 8#64) else (sA.getVReg vd).2) := by
            rw [hact, hregs, hvreg]
            by_cases ha1 : extLaneActive sA vm 1 = true
            · simp only [ha1, ↓reduceIte]
              exact readDword_congr (fun k hk => hmem _ (hread (sA.getReg rs1 + 8#64, 8) (by simp [extReadFootprints, ha1]) k hk))
            · simp [ha1]
          have hexecB : execExt sB (.vle64 vd rs1 vm) =
              some (((sB.setVReg vd
                (if extLaneActive sB vm 0 = true then readDword sB.mem (sB.getReg rs1) else (sB.getVReg vd).1,
                 if extLaneActive sB vm 1 = true then readDword sB.mem (sB.getReg rs1 + 8#64) else (sB.getVReg vd).2)).setPC
                  (sB.pc + 4#64)).clearLrReservation) := by
            simp only [execExt, hcfg, hact, hregs, hcf, hmask, hvalidAddrB, Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_, by simp, by simp, by simp [framePreserves_refl],
            by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
          rw [hl0, hl1, hpc]
          exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  -- RVV vse64
  | vse64 vs3 rs1 vm =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      split at hexec
      · cases hexec
      · next hvalidAddr =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hvalidAddrB := extValidPair_mono hram (by simpa using hvalidAddr)
        have hexecB : execExt sB (.vse64 vs3 rs1 vm) =
            some ((sB.setMem
              (let m1 := if extLaneActive sB vm 0 = true then writeDword sB.mem (sB.getReg rs1) (sB.getVReg vs3).1 else sB.mem
               if extLaneActive sB vm 1 = true then writeDword m1 (sB.getReg rs1 + 8#64) (sB.getVReg vs3).2 else m1)).setPC (sB.pc + 4#64)) := by
          simp only [execExt, hcfg, hact, hregs, hcf, hvalidAddrB, Bool.false_eq_true, ↓reduceIte]
        have hstep0 :
            let mA1 := if extLaneActive sA vm 0 = true then writeDword sA.mem (sA.getReg rs1) (sA.getVReg vs3).1 else sA.mem
            let mB1 := if extLaneActive sA vm 0 = true then writeDword sB.mem (sA.getReg rs1) (sA.getVReg vs3).1 else sB.mem
            FramePreserves writeRegion sB.mem mB1 ∧
            MemAgreesOn (fun c => valid c || (if extLaneActive sA vm 0 = true then (List.range 8).any (fun k => c == sA.getReg rs1 + BitVec.ofNat 64 k) else false)) mA1 mB1 := by
          by_cases ha0 : extLaneActive sA vm 0 = true
          · simp only [ha0, ↓reduceIte]
            exact writeDword_frame_and_agree (fun k hk => hwrite (sA.getReg rs1, 8) (by simp [extWriteFootprints, ha0]) k hk) hmem
          · simp only [ha0]
            exact ⟨framePreserves_refl _ _, hmemNoWrite hmem⟩
        have hstep1 :
            let mA1 := if extLaneActive sA vm 0 = true then writeDword sA.mem (sA.getReg rs1) (sA.getVReg vs3).1 else sA.mem
            let mB1 := if extLaneActive sA vm 0 = true then writeDword sB.mem (sA.getReg rs1) (sA.getVReg vs3).1 else sB.mem
            let mA2 := if extLaneActive sA vm 1 = true then writeDword mA1 (sA.getReg rs1 + 8#64) (sA.getVReg vs3).2 else mA1
            let mB2 := if extLaneActive sA vm 1 = true then writeDword mB1 (sA.getReg rs1 + 8#64) (sA.getVReg vs3).2 else mB1
            FramePreserves writeRegion sB.mem mB2 ∧
            MemAgreesOn (fun c => valid c || extWritesByte sA (.vse64 vs3 rs1 vm) c) mA2 mB2 := by
          obtain ⟨hfr0, hag0⟩ := hstep0
          by_cases ha1 : extLaneActive sA vm 1 = true
          · simp only [ha1, ↓reduceIte]
            have ⟨hfr1, hag1⟩ := writeDword_frame_and_agree (v := (sA.getVReg vs3).2)
              (fun k hk => hwrite (sA.getReg rs1 + 8#64, 8) (by simp [extWriteFootprints, ha1]) k hk) hag0
            refine ⟨framePreserves_trans hfr0 hfr1, memAgreesOn_of_imp ?_ hag1⟩
            intro c hc
            cases ha0 : extLaneActive sA vm 0 <;> simp_all [extWritesByte, extWriteFootprints, or_assoc]
          · simp only [ha1]
            refine ⟨hfr0, memAgreesOn_of_imp ?_ hag0⟩
            intro c hc
            cases ha0 : extLaneActive sA vm 0 <;> simp_all [extWritesByte, extWriteFootprints]
        refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_, by simp, by simp, ?_, ?_⟩
        · simp only [hpc]; exact sameExt_setPC (sameExt_setMem hext _ _) _
        · simpa [hact, hregs, hvreg] using hstep1.1
        · simpa [hact, hregs, hvreg] using hstep1.2
  -- RVV vector ALU / reductions / moves (7)
  | vadd_vv vd vs2 vs1 vm =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      split at hexec
      · cases hexec
      · next hmask =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.vadd_vv vd vs2 vs1 vm) =
            some (((sB.setVReg vd
              (if extLaneActive sB vm 0 = true then (sB.getVReg vs2).1 + (sB.getVReg vs1).1 else (sB.getVReg vd).1,
               if extLaneActive sB vm 1 = true then (sB.getVReg vs2).2 + (sB.getVReg vs1).2 else (sB.getVReg vd).2)).setPC (sB.pc + 4#64)).clearLrReservation) := by
          simp [execExt, hcfg, hcf, hmask]
        refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
          by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
        simp only [hact, hvreg, hpc]
        exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  | vsub_vv vd vs2 vs1 vm =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      split at hexec
      · cases hexec
      · next hmask =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.vsub_vv vd vs2 vs1 vm) =
            some (((sB.setVReg vd
              (if extLaneActive sB vm 0 = true then (sB.getVReg vs2).1 - (sB.getVReg vs1).1 else (sB.getVReg vd).1,
               if extLaneActive sB vm 1 = true then (sB.getVReg vs2).2 - (sB.getVReg vs1).2 else (sB.getVReg vd).2)).setPC (sB.pc + 4#64)).clearLrReservation) := by
          simp [execExt, hcfg, hcf, hmask]
        refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
          by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
        simp only [hact, hvreg, hpc]
        exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  | vmul_vv vd vs2 vs1 vm =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      split at hexec
      · cases hexec
      · next hmask =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.vmul_vv vd vs2 vs1 vm) =
            some (((sB.setVReg vd
              (if extLaneActive sB vm 0 = true then (sB.getVReg vs2).1 * (sB.getVReg vs1).1 else (sB.getVReg vd).1,
               if extLaneActive sB vm 1 = true then (sB.getVReg vs2).2 * (sB.getVReg vs1).2 else (sB.getVReg vd).2)).setPC (sB.pc + 4#64)).clearLrReservation) := by
          simp [execExt, hcfg, hcf, hmask]
        refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
          by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
        simp only [hact, hvreg, hpc]
        exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  | vredsum_vs vd vs2 vs1 vm =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      split at hexec
      · next hvl0 =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.vredsum_vs vd vs2 vs1 vm) =
            some ((sB.setPC (sB.pc + 4#64)).clearLrReservation) := by
          simp only [execExt, hcfg, hcf, hvl, hvl0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
          by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
        simp only [hpc]; exact sameExt_clearLr (sameExt_setPC hext _)
      · next hvl0 =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.vredsum_vs vd vs2 vs1 vm) =
            some (((sB.setVReg vd
              ((sB.getVReg vs1).1 + (if extLaneActive sB vm 0 = true then (sB.getVReg vs2).1 else 0#64) +
               (if extLaneActive sB vm 1 = true then (sB.getVReg vs2).2 else 0#64),
               (sB.getVReg vd).2)).setPC (sB.pc + 4#64)).clearLrReservation) := by
          simp only [execExt, hcfg, hcf, hvl, hvl0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
          by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
        simp only [hact, hvreg, hpc]
        exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  | vmv_x_s rd vs2 =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hexecB : execExt sB (.vmv_x_s rd vs2) =
          some (((sB.setReg rd (sB.getVReg vs2).1).setPC (sB.pc + 4#64)).clearLrReservation) := by
        simp only [execExt, hcfg, hcf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, ?_,
        by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      · simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, hvreg]
        exact setReg_getReg_congr rd _ hregs
      · simp only [hvreg, hpc]; exact sameExt_clearLr (sameExt_setPC (sameExt_setReg hext rd _) _)
  | vmv_v_x vd rs1 =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hexecB : execExt sB (.vmv_v_x vd rs1) =
          some (((sB.setVReg vd
            (if 0 < sB.vl then sB.getReg rs1 else (sB.getVReg vd).1,
             if 1 < sB.vl then sB.getReg rs1 else (sB.getVReg vd).2)).setPC (sB.pc + 4#64)).clearLrReservation) := by
        simp only [execExt, hcfg, hcf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
        by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      simp only [hregs, hvreg, hvl, hpc]
      exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  | vmv_v_i vd simm5 =>
    simp only [execExt] at hexec
    split at hexec
    · cases hexec
    · next hcf =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have hexecB : execExt sB (.vmv_v_i vd simm5) =
          some (((sB.setVReg vd
            (if 0 < sB.vl then BitVec.signExtend 64 simm5 else (sB.getVReg vd).1,
             if 1 < sB.vl then BitVec.signExtend 64 simm5 else (sB.getVReg vd).2)).setPC (sB.pc + 4#64)).clearLrReservation) := by
        simp only [execExt, hcfg, hcf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
        by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      simp only [hvreg, hvl, hpc]
      exact sameExt_clearLr (sameExt_setPC (sameExt_setVReg hext vd _) _)
  -- RV64A lr_d
  | lr_d rd rs1 aq rl =>
    simp only [execExt] at hexec
    split at hexec
    · next haddr =>
      simp only [Option.some.injEq] at hexec; subst hexec
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrd : readDword sB.mem (sA.getReg rs1) = readDword sA.mem (sA.getReg rs1) :=
        readDword_congr (fun k hk => hmem _ (hread (sA.getReg rs1, 8) (by simp [extReadFootprints]) k hk))
      have hexecB : execExt sB (.lr_d rd rs1 aq rl) =
          some { (sB.setReg rd (readDword sB.mem (sB.getReg rs1))).setPC (sB.pc + 4#64) with
                 lrReservation := some (sB.getReg rs1), lrFresh := true } := by
        simp only [execExt, hregs, haddrB, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      · intro r
        change ((sB.setReg rd (readDword sB.mem (sB.getReg rs1))).setPC (sB.pc + 4#64)).getReg r =
               ((sA.setReg rd (readDword sA.mem (sA.getReg rs1))).setPC (sA.pc + 4#64)).getReg r
        simp only [MachineState.getReg_setPC, hregs, hrd]
        exact setReg_getReg_congr rd _ hregs r
      · have hbase := sameExt_setPC (sameExt_setReg hext rd (readDword sA.mem (sA.getReg rs1))) (sA.pc + 4#64)
        obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, h10⟩ := hbase
        simp only [hregs, hrd, hpc]
        exact ⟨h1, h2, h3, h4, rfl, rfl, h7, h8, h9, h10⟩
    · cases hexec
  -- RV64A sc_d
  | sc_d rd rs1 rs2 aq rl =>
    simp only [execExt] at hexec
    split at hexec
    · next haddr =>
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      split at hexec
      · next hres =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have ⟨hfr, hag⟩ := writeDword_frame_and_agree (v := sA.getReg rs2)
          (fun k hk => hwrite (sA.getReg rs1, 8) (by simp [extWriteFootprints, hres]) k hk) hmem
        have hexecB : execExt sB (.sc_d rd rs1 rs2 aq rl) =
            some (((sB.setMem (writeDword sB.mem (sB.getReg rs1) (sB.getReg rs2))).setReg rd 0#64).setPC (sB.pc + 4#64)) := by
          simp only [execExt, hregs, haddrB, hlr, hres, ↓reduceIte]
        refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, ?_, ?_⟩
        · simp only [MachineState.getReg_setPC]
          exact setReg_getReg_congr rd 0#64 (fun r => by simp [hregs])
        · simp only [hpc]; exact sameExt_setPC (sameExt_setReg (sameExt_setMem hext _ _) rd 0#64) _
        · simpa [hregs] using hfr
        · simpa [hregs, extWritesByte, extWriteFootprints, hres] using hag
      · next hres =>
        simp only [Option.some.injEq] at hexec; subst hexec
        have hexecB : execExt sB (.sc_d rd rs1 rs2 aq rl) =
            some { (sB.setReg rd 1#64).setPC (sB.pc + 4#64) with lrReservation := none, lrFresh := false } := by
          simp only [execExt, hregs, haddrB, hlr, hres, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, hexecB, by simp [hpc], ?_, ?_, by simp, by simp, by simp [framePreserves_refl],
          by simpa [extWritesByte, extWriteFootprints, hres] using hmemNoWrite hmem⟩
        · intro r
          change ((sB.setReg rd 1#64).setPC (sB.pc + 4#64)).getReg r =
                 ((sA.setReg rd 1#64).setPC (sA.pc + 4#64)).getReg r
          simp only [MachineState.getReg_setPC]
          exact setReg_getReg_congr rd 1#64 hregs r
        · have hbase := sameExt_setPC (sameExt_setReg hext rd 1#64) (sA.pc + 4#64)
          obtain ⟨h1, h2, h3, h4, _, _, h7, h8, h9, h10⟩ := hbase
          simp only [hpc]
          exact ⟨h1, h2, h3, h4, rfl, rfl, h7, h8, h9, h10⟩
    · cases hexec
  -- RV64A AMO*.D (7 instructions)
  | amoswap_d rd rs1 rs2 aq rl | amoadd_d rd rs1 rs2 aq rl | amoand_d rd rs1 rs2 aq rl
  | amoor_d rd rs1 rs2 aq rl | amoxor_d rd rs1 rs2 aq rl
  | amominu_d rd rs1 rs2 aq rl | amomaxu_d rd rs1 rs2 aq rl =>
    dsimp only [execExt] at hexec
    split at hexec
    · next haddr =>
      injection hexec with hexec'; subst hexec'
      have haddrB := isValidAlignedAddrIn_mono hram haddr
      have hrd : readDword sB.mem (sA.getReg rs1) = readDword sA.mem (sA.getReg rs1) :=
        readDword_congr (fun k hk => hmem _ (hread (sA.getReg rs1, 8) (by simp only [extReadFootprints, List.mem_singleton]) k hk))
      have hw8 : ∀ k : Nat, k < 8 → writeRegion (sA.getReg rs1 + BitVec.ofNat 64 k) = true :=
        fun k hk => hwrite (sA.getReg rs1, 8) (by simp only [extWriteFootprints, List.mem_singleton]) k hk
      exact congr_ext_amo_step hpc hregs hext hmem hrd hw8
        (fun a => by simp only [extWritesByte, extWriteFootprints, List.any_cons, List.any_nil, Bool.or_false])
        (by dsimp only [execExt]; rw [hregs rs1, haddrB]; simp only [↓reduceIte, hregs]; rfl)
        (by try simp only [hrd])
    · cases hexec
  -- FENCE / FENCE.TSO
  | fence pred succ | fence_tso =>
    simp only [execExt, Option.some.injEq] at hexec; subst hexec
    refine ⟨_, rfl, by simp [hpc], by simp [hregs], ?_, by simp, by simp, by simp [framePreserves_refl],
      by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
    simp only [hpc]; exact sameExt_clearLr (sameExt_setPC hext _)
  -- Zkr SEED
  | seed rd =>
    simp only [execExt] at hexec
    by_cases hrd0 : (rd == .x0) = true
    · simp only [hrd0, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
      have hexecB : execExt sB (.seed rd) = some ((sB.setPC (sB.pc + 4#64)).clearLrReservation) := by
        simp only [execExt, hrd0, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], by simp [hregs], ?_,
        by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      simp only [hpc]; exact sameExt_clearLr (sameExt_setPC hext _)
    · simp only [hrd0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
      have hexecB : execExt sB (.seed rd) =
          some { ((sB.setReg rd (formatSeedWord (sB.seedOpstTape sB.entropyIdx) (sB.entropyTape sB.entropyIdx))).setPC (sB.pc + 4#64)).clearLrReservation with
                 entropyIdx := sB.entropyIdx + 1 } := by
        simp only [execExt, hrd0, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, hexecB, by simp [hpc], ?_, ?_,
        by simp, by simp, by simp [framePreserves_refl],
        by simpa [extWritesByte, extWriteFootprints] using hmemNoWrite hmem⟩
      · intro r
        change (((sB.setReg rd (formatSeedWord (sB.seedOpstTape sB.entropyIdx) (sB.entropyTape sB.entropyIdx))).setPC (sB.pc + 4#64)).clearLrReservation).getReg r =
               (((sA.setReg rd (formatSeedWord (sA.seedOpstTape sA.entropyIdx) (sA.entropyTape sA.entropyIdx))).setPC (sA.pc + 4#64)).clearLrReservation).getReg r
        simp only [MachineState.getReg_clearLrReservation, MachineState.getReg_setPC, hopst, hent, hidx]
        exact setReg_getReg_congr rd _ hregs r
      · have hbase := sameExt_clearLr (sameExt_setPC (sameExt_setReg hext rd (formatSeedWord (sA.seedOpstTape sA.entropyIdx) (sA.entropyTape sA.entropyIdx))) (sA.pc + 4#64))
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩ := hbase
        simp only [hopst, hent, hidx, hpc]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl, h10⟩

/-- Multi-step congruence theorem lifting any `StepNConfined` trace (over ALL 89 RV64IM +
    Zbb + RVV 1.0 + RV64A/FENCE/Zkr instructions!) to an arbitrary host state `sB`
    agreeing on PC, registers, extension state, code region, and initially valid memory. -/
theorem stepN_congr {codeRegion writeRegion valid valid' : Word → Bool}
    {n : Nat} {sA sA' sB : MachineState}
    (hconf : StepNConfined codeRegion writeRegion n valid sA valid' sA')
    (hpc : sB.pc = sA.pc)
    (hregs : ∀ r, sB.getReg r = sA.getReg r)
    (hext : SameExtState sA sB)
    (hcode : ∀ a, codeRegion a = true → sB.code a = sA.code a)
    (hmem : MemAgreesOn valid sA.mem sB.mem) :
    ∃ (delta : CostVec) (sB' : MachineState),
      stepN n sB = some sB' ∧
      sB'.pc = sA'.pc ∧
      (∀ r, sB'.getReg r = sA'.getReg r) ∧
      SameExtState sA' sB' ∧
      sB'.code = sB.code ∧
      sA'.cost = sA.cost + delta ∧
      sB'.cost = sB.cost + delta ∧
      FramePreserves writeRegion sB.mem sB'.mem ∧
      MemAgreesOn valid' sA'.mem sB'.mem := by
  induction hconf generalizing sB with
  | zero valid s =>
    refine ⟨CostVec.zero, sB, rfl, hpc, hregs, hext, rfl, by simp, by simp,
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
      have ⟨sB0', hexecB, hpc1, hregs1, hcode1, hcost1, hfr1, hmem1, hext1⟩ :=
        execInstr_congr hpc hregs hext.2.2.2.2.2.2.2.2.2 hmem hread hwrite hexec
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
      have hsB1_ext : SameExtState s1 sB1 := by
        rw [← hstep]; exact sameExt_addCost (hext1 hext) (instrCost i)
      have hsB1_mem : MemAgreesOn (fun a => v0 a || instrWritesByte s0 i a) s1.mem sB1.mem := by
        rw [← hstep]; simpa [sB1] using hmem1
      have ⟨deltaRest, sB2, hrunRest, hpc2, hregs2, hext2, hcode2, hcostA2, hcostB2, hfr2, hmem2⟩ :=
        ih hsB1_pc hsB1_regs hsB1_ext
          (fun a ha => by rw [hsB1_code, hcode a ha, ← hstep, MachineState.code_addCost, execInstr_code hexec])
          hsB1_mem
      refine ⟨instrCost i + deltaRest, sB2, ?_, hpc2, hregs2, hext2, hcode2.trans hsB1_code, ?_, ?_, ?_, hmem2⟩
      · rw [stepN_cons m sB sB1 hstepB]
        exact hrunRest
      · rw [hcostA2, ← hstep]
        simp only [MachineState.cost_addCost, hs0'_cost, CostVec.add_assoc]
      · rw [hcostB2]
        simp only [sB1, MachineState.cost_addCost, hcost1, CostVec.add_assoc]
      · exact framePreserves_trans (by simpa [sB1] using hfr1) hfr2
  | @stepExt m v0 v1 s0 s1 s2 w e hc hfetch hbase hdec hread hwrite hstep hrest ih =>
    have hstepA : step s0 = (execExt s0 e).map (fun st => st.addCost (instrCostExt e)) := by
      unfold step; rw [hfetch]; dsimp only; rw [hbase]; dsimp only; rw [hdec]; dsimp only
      cases execExt s0 e <;> rfl
    rw [hstepA] at hstep
    cases hexec : execExt s0 e with
    | none => simp [hexec] at hstep
    | some s0' =>
      simp only [hexec, Option.map_some, Option.some.injEq] at hstep
      have hs0'_cost : s0'.cost = s0.cost := execExt_cost hexec
      have ⟨sB0', hexecB, hpc1, hregs1, hext1, hcode1, hcost1, hfr1, hmem1⟩ :=
        execExt_congr hpc hregs hext hmem hread hwrite hexec
      have hfetchB : sB.code sB.pc = some w := by
        rw [hpc, hcode s0.pc hc, hfetch]
      have hstepB : step sB = some (sB0'.addCost (instrCostExt e)) := by
        unfold step; rw [hfetchB]; dsimp only; rw [hbase]; dsimp only; rw [hdec]; dsimp only
        rw [hexecB]
      let sB1 := sB0'.addCost (instrCostExt e)
      have hsB1_code : sB1.code = sB.code := by simp [sB1, hcode1]
      have hsB1_pc : sB1.pc = s1.pc := by rw [← hstep]; simp [sB1, hpc1]
      have hsB1_regs : ∀ r, sB1.getReg r = s1.getReg r := fun r => by
        rw [← hstep]; simp [sB1, hregs1]
      have hsB1_ext : SameExtState s1 sB1 := by
        rw [← hstep]; exact sameExt_addCost hext1 (instrCostExt e)
      have hsB1_mem : MemAgreesOn (fun a => v0 a || extWritesByte s0 e a) s1.mem sB1.mem := by
        rw [← hstep]; simpa [sB1] using hmem1
      have ⟨deltaRest, sB2, hrunRest, hpc2, hregs2, hext2, hcode2, hcostA2, hcostB2, hfr2, hmem2⟩ :=
        ih hsB1_pc hsB1_regs hsB1_ext
          (fun a ha => by rw [hsB1_code, hcode a ha, ← hstep, MachineState.code_addCost, execExt_code hexec])
          hsB1_mem
      refine ⟨instrCostExt e + deltaRest, sB2, ?_, hpc2, hregs2, hext2, hcode2.trans hsB1_code, ?_, ?_, ?_, hmem2⟩
      · rw [stepN_cons m sB sB1 hstepB]
        exact hrunRest
      · rw [hcostA2, ← hstep]
        simp only [MachineState.cost_addCost, hs0'_cost, CostVec.add_assoc]
      · rw [hcostB2]
        simp only [sB1, MachineState.cost_addCost, hcost1, CostVec.add_assoc]
      · exact framePreserves_trans (by simpa [sB1] using hfr1) hfr2

/-- Concrete positive witness that `StepNConfined` steps unified ISA extensions
    (Zbb `CLZ` + RVV `VSETVLI`/`VMV_V_I`/`VMV_X_S` + RV64A `LR.D`/`SC.D`) cleanly
    within a confined frame! -/
theorem stepNConfined_ext_witness :
    let prog : List InstWord :=
      [ encodeExt (.clz .x5 .x10)
      , encodeExt (.vsetvli .x6 .x0 0x018#11)
      , encodeExt (.vmv_v_i 1#5 7#5)
      , encodeExt (.vmv_x_s .x7 1#5)
      , encodeExt (.lr_d .x8 .x10 false false)
      , encodeExt (.sc_d .x9 .x10 .x7 false false) ]
    let s0 : MachineState :=
      { regs := fun | .x10 => OUT_BASE | _ => 0#64
        mem  := initMemWords OUT_BASE [42#64]
        code := loadWords CODE_BASE prog
        pc   := CODE_BASE
        cost := CostVec.zero }
    let codeReg := inAddrRange CODE_BASE (4 * prog.length)
    let outReg  := inAddrRange OUT_BASE 8
    ∃ validFin sFin,
      StepNConfined codeReg outReg 6 outReg s0 validFin sFin ∧
      sFin.getReg .x7 = 7#64 ∧
      sFin.getReg .x8 = 42#64 ∧
      sFin.getReg .x9 = 0#64 ∧
      readDword sFin.mem OUT_BASE = 7#64 := by
  intro prog s0 codeReg outReg
  have hf0 : s0.code CODE_BASE = some (encodeExt (.clz .x5 .x10)) := by
    simpa [s0, prog] using loadWords_at CODE_BASE prog 0 (by decide)
  have hf1 : s0.code (CODE_BASE + 4#64) = some (encodeExt (.vsetvli .x6 .x0 0x018#11)) := by
    simpa [s0, prog] using loadWords_at CODE_BASE prog 1 (by decide)
  have hf2 : s0.code (CODE_BASE + 8#64) = some (encodeExt (.vmv_v_i 1#5 7#5)) := by
    simpa [s0, prog] using loadWords_at CODE_BASE prog 2 (by decide)
  have hf3 : s0.code (CODE_BASE + 12#64) = some (encodeExt (.vmv_x_s .x7 1#5)) := by
    simpa [s0, prog] using loadWords_at CODE_BASE prog 3 (by decide)
  have hf4 : s0.code (CODE_BASE + 16#64) = some (encodeExt (.lr_d .x8 .x10 false false)) := by
    simpa [s0, prog] using loadWords_at CODE_BASE prog 4 (by decide)
  have hf5 : s0.code (CODE_BASE + 20#64) = some (encodeExt (.sc_d .x9 .x10 .x7 false false)) := by
    simpa [s0, prog] using loadWords_at CODE_BASE prog 5 (by decide)
  have ⟨s1, hst0, hs1pc, hs1code, hs1mem, hs1x10⟩ :
      ∃ s1 : MachineState,
        step s0 = some s1 ∧
        s1.pc = CODE_BASE + 4#64 ∧
        s1.code = s0.code ∧
        s1.mem = s0.mem ∧
        s1.getReg .x10 = OUT_BASE := by
    refine ⟨_, step_CLZ s0 .x5 .x10 (by simpa [s0] using hf0), rfl, rfl, rfl, ?_⟩
    simp [MachineState.getReg, MachineState.setReg, s0]
  have ⟨s2, hst1, hs2pc, hs2code, hs2mem, hs2x10, hs2cfg, hs2vl⟩ :
      ∃ s2 : MachineState,
        step s1 = some s2 ∧
        s2.pc = CODE_BASE + 8#64 ∧
        s2.code = s0.code ∧
        s2.mem = s0.mem ∧
        s2.getReg .x10 = OUT_BASE ∧
        extIsConfiguredE64M1 s2 = true ∧
        s2.vl = 2 := by
    refine ⟨_, step_VSETVLI_vlmax s1 .x6 0x018#11 (by rw [hs1pc, hs1code]; exact hf1) rfl (by decide),
      ?_, by simp [hs1code], by simp [hs1mem], ?_, by simp [extIsConfiguredE64M1, extIsValidVTypeE64M1], rfl⟩
    · simp only [MachineState.pc_addCost, MachineState.pc_clearLrReservation, MachineState.pc_setPC, hs1pc]; decide
    · simpa [MachineState.getReg, MachineState.setReg] using hs1x10
  have ⟨s3, hst2, hs3pc, hs3code, hs3mem, hs3x10, hs3cfg, hs3v1⟩ :
      ∃ s3 : MachineState,
        step s2 = some s3 ∧
        s3.pc = CODE_BASE + 12#64 ∧
        s3.code = s0.code ∧
        s3.mem = s0.mem ∧
        s3.getReg .x10 = OUT_BASE ∧
        extIsConfiguredE64M1 s3 = true ∧
        (s3.getVReg 1#5).1 = 7#64 := by
    refine ⟨_, step_VMV_V_I s2 1#5 7#5 (by rw [hs2pc, hs2code]; exact hf2) hs2cfg,
      ?_, by simp [hs2code], by simp [hs2mem], ?_, ?_, ?_⟩
    · simp only [MachineState.pc_addCost, MachineState.pc_clearLrReservation, MachineState.pc_setPC, hs2pc]; decide
    · simpa only [MachineState.getReg_addCost, MachineState.getReg_clearLrReservation,
        MachineState.getReg_setPC, MachineState.getReg_setVReg] using hs2x10
    · exact hs2cfg
    · have h02 : (0 < 2) = True := by simp
      simp only [MachineState.getVReg_addCost, MachineState.getVReg_clearLrReservation,
        MachineState.getVReg_setPC, MachineState.getVReg_setVReg_same, hs2vl, h02, ↓reduceIte]
      decide
  have ⟨s4, hst3, hs4pc, hs4code, hs4mem, hs4x10, hs4x7⟩ :
      ∃ s4 : MachineState,
        step s3 = some s4 ∧
        s4.pc = CODE_BASE + 16#64 ∧
        s4.code = s0.code ∧
        s4.mem = s0.mem ∧
        s4.getReg .x10 = OUT_BASE ∧
        s4.getReg .x7 = 7#64 := by
    refine ⟨_, step_VMV_X_S s3 .x7 1#5 (by rw [hs3pc, hs3code]; exact hf3) hs3cfg,
      ?_, by simp [hs3code], by simp [hs3mem], ?_, ?_⟩
    · simp only [MachineState.pc_addCost, MachineState.pc_clearLrReservation, MachineState.pc_setPC, hs3pc]; decide
    · simpa [MachineState.getReg, MachineState.setReg] using hs3x10
    · simp [MachineState.getReg, MachineState.setReg, hs3v1]
  have hs4addr : isValidAlignedAddr (s4.getReg .x10) 8 = true := by rw [hs4x10]; decide
  have ⟨s5, hst4, hs5pc, hs5code, hs5mem, hs5x10, hs5x7, hs5x8, hs5lr⟩ :
      ∃ s5 : MachineState,
        step s4 = some s5 ∧
        s5.pc = CODE_BASE + 20#64 ∧
        s5.code = s0.code ∧
        s5.mem = s0.mem ∧
        s5.getReg .x10 = OUT_BASE ∧
        s5.getReg .x7 = 7#64 ∧
        s5.getReg .x8 = 42#64 ∧
        s5.lrReservation = some OUT_BASE := by
    have hstep4 : step s4 = some (({ (s4.setReg .x8 (readDword s4.mem (s4.getReg .x10))).setPC (s4.pc + 4#64) with
        lrReservation := some (s4.getReg .x10), lrFresh := true }).addCost { mem := 1 }) := by
      rw [step_encodeExt s4 (.lr_d .x8 .x10 false false) (by rw [hs4pc, hs4code]; exact hf4)]
      have hs4addrIn := isValidAlignedAddr_implies_in (ramEnd := s4.ramEnd) hs4addr
      simp only [execExt, instrCostExt, hs4addrIn, ↓reduceIte, Option.map_some]
    refine ⟨_, hstep4, ?_, by simpa [MachineState.code_addCost] using hs4code,
      by simpa [MachineState.mem_addCost] using hs4mem, ?_, ?_, ?_, ?_⟩
    · simp only [MachineState.pc_addCost, MachineState.pc_setPC, hs4pc]; decide
    · simpa [MachineState.getReg, MachineState.setReg] using hs4x10
    · simpa [MachineState.getReg, MachineState.setReg] using hs4x7
    · change ((s4.setReg .x8 (readDword s4.mem (s4.getReg .x10))).setPC (s4.pc + 4#64)).getReg .x8 = 42#64
      simp only [MachineState.getReg_setPC,
        MachineState.getReg_setReg_same s4 .x8 _ (by decide), hs4mem, hs4x10]
      simpa [s0] using readDword_initMemWords OUT_BASE [42#64] 0 (by decide) (by decide)
    · simp [MachineState.addCost, hs4x10]
  have hs5addr : isValidAlignedAddr (s5.getReg .x10) 8 = true := by rw [hs5x10]; decide
  have ⟨s6, hst5, hs6x7, hs6x8, hs6x9, hs6mem⟩ :
      ∃ s6 : MachineState,
        step s5 = some s6 ∧
        s6.getReg .x7 = 7#64 ∧
        s6.getReg .x8 = 42#64 ∧
        s6.getReg .x9 = 0#64 ∧
        readDword s6.mem OUT_BASE = 7#64 := by
    have hstep5 : step s5 = some ((((s5.setMem (writeDword s5.mem (s5.getReg .x10) (s5.getReg .x7))).setReg .x9 0#64).setPC (s5.pc + 4#64)).addCost { mem := 1 }) := by
      rw [step_encodeExt s5 (.sc_d .x9 .x10 .x7 false false) (by rw [hs5pc, hs5code]; exact hf5)]
      have hlrEq : (s5.lrReservation == some (s5.getReg .x10)) = true := by
        rw [hs5lr, hs5x10]; rfl
      have hs5addrIn := isValidAlignedAddr_implies_in (ramEnd := s5.ramEnd) hs5addr
      simp only [execExt, instrCostExt, hs5addrIn, hlrEq, ↓reduceIte, Option.map_some]
    refine ⟨_, hstep5, ?_, ?_, ?_, ?_⟩
    · simpa [MachineState.getReg, MachineState.setReg] using hs5x7
    · simpa [MachineState.getReg, MachineState.setReg] using hs5x8
    · simp [MachineState.getReg, MachineState.setReg]
    · simp only [MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setReg,
        MachineState.mem_setMem, hs5x10, hs5x7]
      exact readDword_writeDword_same _ OUT_BASE 7#64
  have houtRange : ∀ k : Nat, k < 8 → outReg (OUT_BASE + BitVec.ofNat 64 k) = true := by
    intro k hk; unfold outReg inAddrRange
    simp only [decide_eq_true_eq, OUT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hcodeLen : 4 * prog.length = 24 := rfl
  have hcr0 : codeReg s0.pc = true := by
    change inAddrRange CODE_BASE (4 * prog.length) CODE_BASE = true; rw [hcodeLen]; decide
  have hcr1 : codeReg s1.pc = true := by
    rw [hs1pc]; change inAddrRange CODE_BASE (4 * prog.length) (CODE_BASE + 4#64) = true; rw [hcodeLen]; decide
  have hcr2 : codeReg s2.pc = true := by
    rw [hs2pc]; change inAddrRange CODE_BASE (4 * prog.length) (CODE_BASE + 8#64) = true; rw [hcodeLen]; decide
  have hcr3 : codeReg s3.pc = true := by
    rw [hs3pc]; change inAddrRange CODE_BASE (4 * prog.length) (CODE_BASE + 12#64) = true; rw [hcodeLen]; decide
  have hcr4 : codeReg s4.pc = true := by
    rw [hs4pc]; change inAddrRange CODE_BASE (4 * prog.length) (CODE_BASE + 16#64) = true; rw [hcodeLen]; decide
  have hcr5 : codeReg s5.pc = true := by
    rw [hs5pc]; change inAddrRange CODE_BASE (4 * prog.length) (CODE_BASE + 20#64) = true; rw [hcodeLen]; decide
  exact ⟨_, s6,
    StepNConfined.stepExt hcr0 (by simpa [s0] using hf0)
      (decode_encodeExt_none _) (decodeExt_encodeExt _) (by simp [extReadIn, extReadFootprints])
      (by simp [extWriteIn, extWriteFootprints]) hst0
      (StepNConfined.stepExt hcr1 (by rw [hs1pc, hs1code]; exact hf1)
        (decode_encodeExt_none _) (decodeExt_encodeExt _) (by simp [extReadIn, extReadFootprints])
        (by simp [extWriteIn, extWriteFootprints]) hst1
        (StepNConfined.stepExt hcr2 (by rw [hs2pc, hs2code]; exact hf2)
          (decode_encodeExt_none _) (decodeExt_encodeExt _) (by simp [extReadIn, extReadFootprints])
          (by simp [extWriteIn, extWriteFootprints]) hst2
          (StepNConfined.stepExt hcr3 (by rw [hs3pc, hs3code]; exact hf3)
            (decode_encodeExt_none _) (decodeExt_encodeExt _) (by simp [extReadIn, extReadFootprints])
            (by simp [extWriteIn, extWriteFootprints]) hst3
            (StepNConfined.stepExt hcr4 (by rw [hs4pc, hs4code]; exact hf4)
              (decode_encodeExt_none _) (decodeExt_encodeExt _)
              (fun fp hfp k hk => by
                simp only [extReadFootprints, List.mem_singleton] at hfp; subst hfp
                simp only [hs4x10] at hk ⊢; simp [houtRange k hk])
              (by simp [extWriteIn, extWriteFootprints]) hst4
              (StepNConfined.stepExt hcr5 (by rw [hs5pc, hs5code]; exact hf5)
                (decode_encodeExt_none _) (decodeExt_encodeExt _)
                (by simp [extReadIn, extReadFootprints])
                (fun fp hfp k hk => by
                  simp only [extWriteFootprints, hs5lr, hs5x10, beq_self_eq_true, ↓reduceIte,
                    List.mem_singleton] at hfp; subst hfp
                  exact houtRange k hk)
                hst5 (StepNConfined.zero _ s6)))))),
    hs6x7, hs6x8, hs6x9, hs6mem⟩

/-- Assume-guarantee contract for a relocatable RV64IM (+ Zbb/RVV/A/Zkr) child machine binary
    executing inside `frame` with write footprint strictly contained in `writeRegion`,
    universally quantified over arbitrary Zkr hardware entropy tapes. -/
def RelocatableContract (frame : RelocatableFrame) (d : MachineSpecDef)
    (words : List InstWord) (bound : CostBound) (writeRegion : Word → Bool) : Prop :=
  bound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  machineStateLen d ≤ frame.maxArrayLen ∧
  ∀ (st : List Word) (cmd a0 a1 a2 : Word)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
    machineDomain d st →
    let s0 := initMachineStateAtFrame frame words st cmd a0 a1 a2 entropyTape seedOpstTape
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
  obtain ⟨hval, hlen, hstLen, hrun⟩ := hcon
  refine ⟨⟨hval, hstLen, fun st cmd a0 a1 a2 entropyTape seedOpstTape hdom => ?_⟩, hlen,
    fun st cmd a0 a1 a2 hdom => ?_⟩
  · obtain ⟨steps, _, s', hconf, hpc, hcost, heff, _, _, hpostDom, hsem⟩ :=
      hrun st cmd a0 a1 a2 entropyTape seedOpstTape hdom
    exact ⟨steps, s', stepNConfined_stepN hconf, hpc, hcost, heff, hpostDom, hsem⟩
  · obtain ⟨steps, _, s', hconf, hpc, hcost, heff, _, _, hpostDom, hsem⟩ :=
      hrun st cmd a0 a1 a2 (fun _ => 0#64) (fun _ => .es16) hdom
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
    invokes an independently verified child RV64IM (+ Zbb/RVV/A/Zkr) binary inside an
    arbitrary host state `sHost` without re-stepping through child instructions, preserving
    every memory byte outside `writeRegion` and accumulating exact child `CostVec`. -/
theorem relocatable_call_lemma_getReg
    {frame : RelocatableFrame} {d : MachineSpecDef} {words : List InstWord}
    {bound : CostBound} {writeRegion : Word → Bool}
    {st : List Word} {cmd a0 a1 a2 : Word} {sHost : MachineState}
    (hcon : RelocatableContract frame d words bound writeRegion)
    (hdom : machineDomain d st)
    (hpc : sHost.pc = frame.codeBase)
    (hregs : ∀ r, sHost.getReg r = initMachineRegsAt frame st.length cmd a0 a1 a2 r)
    (hclean : ExtStateClean sHost)
    (hcode : CodeExtends sHost.code frame.codeBase words)
    (hmem : MemAgreesOn (inAddrRange frame.inBase (8 * st.length))
      (initMemWords frame.inBase st) sHost.mem)
    (hram : effectiveRamEnd frame.ramEnd ≤ effectiveRamEnd sHost.ramEnd :=
      by simpa using ramEnd_le_effectiveRamEnd sHost.ramEnd) :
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
  obtain ⟨_, _, _, hrun⟩ := hcon
  obtain ⟨steps, validFin, sChild', hconf, hchildPc, hchildCost, hchildEff,
          hvalOut, hvalEff, hpostDom, hsem⟩ :=
    hrun st cmd a0 a1 a2 sHost.entropyTape sHost.seedOpstTape hdom
  have hregsInit : ∀ r, sHost.getReg r =
      (initMachineStateAtFrame frame words st cmd a0 a1 a2 sHost.entropyTape sHost.seedOpstTape).getReg r := by
    intro r
    rw [hregs r]
    unfold initMachineStateAtFrame MachineState.getReg
    cases r <;> rfl
  have hextInit : SameExtState
      (initMachineStateAtFrame frame words st cmd a0 a1 a2 sHost.entropyTape sHost.seedOpstTape) sHost := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hclean
    exact ⟨h1, h2, h3, h4, h5, h6, rfl, rfl, h7, hram⟩
  have ⟨delta, sHost', hrunHost, hpc', hregs', _, hcode', hcostA, hcostB, hfr, hmem'⟩ :=
    stepN_congr hconf hpc hregsInit hextInit hcode hmem
  have hdeltaEq : delta = sChild'.cost := by
    have hz : (initMachineStateAtFrame frame words st cmd a0 a1 a2 sHost.entropyTape sHost.seedOpstTape).cost = CostVec.zero := rfl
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
    (hclean : ExtStateClean sHost)
    (hcode : CodeExtends sHost.code frame.codeBase words)
    (hmem : MemAgreesOn (inAddrRange frame.inBase (8 * st.length))
      (initMemWords frame.inBase st) sHost.mem)
    (hram : effectiveRamEnd frame.ramEnd ≤ effectiveRamEnd sHost.ramEnd :=
      by simpa using ramEnd_le_effectiveRamEnd sHost.ramEnd) :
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
  apply relocatable_call_lemma_getReg hcon hdom hpc _ hclean hcode hmem hram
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

/-- Structural size/policy profile of a `WrelaSpec` (spec kind, array-bound / state-field sizes,
    output/handler count, tie/hop policy), used to require genuine non-singleton parametric
    coverage in `CheckerSound` and `CompilerSound`. -/
def specProfile : WrelaSpec → Nat × List (Nat × Nat) × Nat × Nat
  | .pure d =>
    (0,
     d.arrayBounds.map (fun b => (b.minLen, b.maxLen)),
     d.outWords,
     match d.tie with | .any => 0 | .smallest => 1 | .largest => 2)
  | .machine d =>
    (1,
     d.fields.map (fun f => (f.wordCount, if f.durable then 1 else 0)),
     d.handlers.length,
     d.maxEffects)
  | .compose d =>
    (2,
     d.children.map (fun c => (machineStateLen c, c.handlers.length)),
     d.exposedHandlers.length,
     d.maxHops)

/-- Soundness, total termination, Zkr entropy-tape independence, and non-singleton
    parametric coverage obligation for a self-hosted RV64IM proof checker binary:
    1. Universally quantified over ALL `entropyTape` and `seedOpstTape` (blocking Zkr `seed` Trojans);
    2. `checkerWords.length ≤ MAX_CODE_WORDS`;
    3. Default-tape soundness projection (for stratified meta-level consumers);
    4. At least 2 distinct accepted spec sizes/instances (`specProfile spec1 ≠ specProfile spec2`),
       both accepted (`x10 = 0#64`) for ALL `entropyTape` and `seedOpstTape`;
    5. At least 2 distinct rejected cases (`payload1' ≠ payload2'`),
       both rejected (`x10 ≠ 0#64`) for ALL `entropyTape` and `seedOpstTape`. -/
def CheckerSound
    (checkerWords : List InstWord)
    (checkerBound : CostBound) : Prop :=
  (checkerBound.valid ∧
   ∀ (payload : List Word) (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
     1 ≤ payload.length →
     payload.length ≤ MAX_ARRAY_LEN →
     ∃ steps s',
       stepN steps (initPureState checkerWords { arrays := [payload], scalars := [] } entropyTape seedOpstTape) = some s' ∧
       s'.pc = HALT_ADDR ∧
       s'.cost.le (checkerBound.eval payload.length) ∧
       (s'.getReg .x10 = 0#64 →
         ∃ spec candWords candBound,
           decodeCheckerInputWire payload = some (spec, candWords, candBound) ∧
           TotalCorrect spec candWords candBound ∧
           WithinBudget spec candBound ∧
           NonVacuous spec)) ∧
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
  (∃ (p1 p2 : List Word) (spec1 spec2 : WrelaSpec)
     (w1 w2 : List InstWord) (b1 b2 : CostBound),
    p1 ≠ p2 ∧
    specProfile spec1 ≠ specProfile spec2 ∧
    1 ≤ p1.length ∧ p1.length ≤ MAX_ARRAY_LEN ∧
    1 ≤ p2.length ∧ p2.length ≤ MAX_ARRAY_LEN ∧
    decodeCheckerInputWire p1 = some (spec1, w1, b1) ∧
    decodeCheckerInputWire p2 = some (spec2, w2, b2) ∧
    (∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps1 s1',
        stepN steps1 (initPureState checkerWords { arrays := [p1], scalars := [] } entropyTape seedOpstTape) = some s1' ∧
        s1'.pc = HALT_ADDR ∧
        s1'.cost.le (checkerBound.eval p1.length) ∧
        s1'.getReg .x10 = 0#64) ∧
    (∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps2 s2',
        stepN steps2 (initPureState checkerWords { arrays := [p2], scalars := [] } entropyTape seedOpstTape) = some s2' ∧
        s2'.pc = HALT_ADDR ∧
        s2'.cost.le (checkerBound.eval p2.length) ∧
        s2'.getReg .x10 = 0#64)) ∧
  (∃ (p1' p2' : List Word) (spec1' spec2' : WrelaSpec)
     (w1' w2' : List InstWord) (b1' b2' : CostBound),
    p1' ≠ p2' ∧
    (specProfile spec1' ≠ specProfile spec2' ∨ w1' ≠ w2') ∧
    1 ≤ p1'.length ∧ p1'.length ≤ MAX_ARRAY_LEN ∧
    1 ≤ p2'.length ∧ p2'.length ≤ MAX_ARRAY_LEN ∧
    decodeCheckerInputWire p1' = some (spec1', w1', b1') ∧
    decodeCheckerInputWire p2' = some (spec2', w2', b2') ∧
    (∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps1' s1'',
        stepN steps1' (initPureState checkerWords { arrays := [p1'], scalars := [] } entropyTape seedOpstTape) = some s1'' ∧
        s1''.pc = HALT_ADDR ∧
        s1''.cost.le (checkerBound.eval p1'.length) ∧
        s1''.getReg .x10 ≠ 0#64) ∧
    (∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps2' s2'',
        stepN steps2' (initPureState checkerWords { arrays := [p2'], scalars := [] } entropyTape seedOpstTape) = some s2'' ∧
        s2''.pc = HALT_ADDR ∧
        s2''.cost.le (checkerBound.eval p2'.length) ∧
        s2''.getReg .x10 ≠ 0#64))

/-- Soundness, total termination, Zkr entropy-tape independence, and non-singleton
    parametric coverage obligation for a verified RV64IM compiler binary under the
    unified v2 `Machine` ABI (`x16 = OUT_BASE`):
    1. Universally quantified over ALL `entropyTape` and `seedOpstTape` (blocking Zkr `seed` Trojans);
    2. Requires compiling at least 2 distinct specs of different sizes/policies
       (`specProfile spec1 ≠ specProfile spec2`), both succeeding (`x10 = 0#64`)
       under ALL `entropyTape` and `seedOpstTape`. -/
def CompilerSound
    (compilerWords : List InstWord)
    (compilerBound : CostBound) : Prop :=
  compilerBound.valid ∧
  compilerWords.length ≤ MAX_CODE_WORDS ∧
  (∀ (payload : List Word) (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
    1 ≤ payload.length →
    payload.length ≤ MAX_ARRAY_LEN →
    ∃ steps s',
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64 entropyTape seedOpstTape) = some s' ∧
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
  (∃ (p1 p2 : List Word) (spec1 spec2 : WrelaSpec),
    p1 ≠ p2 ∧
    specProfile spec1 ≠ specProfile spec2 ∧
    1 ≤ p1.length ∧ p1.length ≤ MAX_ARRAY_LEN ∧
    1 ≤ p2.length ∧ p2.length ≤ MAX_ARRAY_LEN ∧
    decodeSpecWire p1 = some spec1 ∧
    decodeSpecWire p2 = some spec2 ∧
    (∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps1 s1',
        stepN steps1 (initMachineState compilerWords p1 0#64 0#64 0#64 0#64 entropyTape seedOpstTape) = some s1' ∧
        s1'.pc = HALT_ADDR ∧
        s1'.cost.le (compilerBound.eval p1.length) ∧
        s1'.getReg .x10 = 0#64) ∧
    (∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps2 s2',
        stepN steps2 (initMachineState compilerWords p2 0#64 0#64 0#64 0#64 entropyTape seedOpstTape) = some s2' ∧
        s2'.pc = HALT_ADDR ∧
        s2'.cost.le (compilerBound.eval p2.length) ∧
        s2'.getReg .x10 = 0#64))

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

/-! ## Bridge from Separation-Logic `Heap`/`SepStar` to RV64 Flat Memory (`MemDisjoint` / `FramePreserves`) -/

/-- Project an RV64 flat byte memory `m` restricted to a boolean byte region `r : Word → Bool`
    into a word-indexed separation-logic `Heap` (allocating aligned 8-byte word slot `wordIdx`
    iff all 8 bytes `[8 * wordIdx, 8 * wordIdx + 8)` lie inside `r`). -/
def memSliceHeap (r : Word → Bool) (m : Word → BitVec 8) : Heap :=
  fun wordIdx =>
    if wordIdx < 2 ^ 61 &&
       (List.range 8).all (fun j => r (BitVec.ofNat 64 (8 * wordIdx + j))) then
      some (readDword m (BitVec.ofNat 64 (8 * wordIdx)))
    else
      none

/-- Constitutional bridge lemma #1: RV64 region disjointness (`MemDisjoint`) directly
    implies separation-logic heap disjointness (`disjointMap`) on the projected word heaps. -/
theorem memDisjoint_implies_disjointMap {r1 r2 : Word → Bool}
    (hdisj : MemDisjoint r1 r2) (m1 m2 : Word → BitVec 8) :
    disjointMap (memSliceHeap r1 m1) (memSliceHeap r2 m2) := by
  intro k
  unfold memSliceHeap
  by_cases h1 : (k < 2 ^ 61 && (List.range 8).all (fun j => r1 (BitVec.ofNat 64 (8 * k + j)))) = true
  · right
    rw [Bool.and_eq_true, List.all_eq_true] at h1
    have hr10 : r1 (BitVec.ofNat 64 (8 * k + 0)) = true :=
      h1.2 0 (by simp)
    have hr20 : r2 (BitVec.ofNat 64 (8 * k + 0)) = false :=
      hdisj _ hr10
    have hallFalse : (List.range 8).all (fun j => r2 (BitVec.ofNat 64 (8 * k + j))) = false := by
      cases hall : (List.range 8).all (fun j => r2 (BitVec.ofNat 64 (8 * k + j))) with
      | false => rfl
      | true =>
        have htrue := List.all_eq_true.mp hall 0 (by simp)
        rw [hr20] at htrue
        exact Bool.noConfusion htrue
    simp [hallFalse]
  · left
    simp [h1]

/-- Constitutional bridge lemma #2: RV64 `FramePreserves` across a disjoint `preserved`
    region leaves the projected separation-logic frame heap `memSliceHeap preserved` strictly identical. -/
theorem framePreserves_memSliceHeap {writeRegion preserved : Word → Bool}
    {m m' : Word → BitVec 8}
    (hpres : FramePreserves writeRegion m m')
    (hdisj : MemDisjoint preserved writeRegion) :
    memSliceHeap preserved m' = memSliceHeap preserved m := by
  funext k
  unfold memSliceHeap
  by_cases hk : (k < 2 ^ 61 && (List.range 8).all (fun j => preserved (BitVec.ofNat 64 (8 * k + j)))) = true
  · simp only [hk, ↓reduceIte, Option.some.injEq]
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
    have hbyte : ∀ j : Nat, j < 8 →
        m' (BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) =
        m  (BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
      intro j hj
      have hadd : BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 * k + j) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hadd]
      exact hpres _ (hdisj _ (hk.2 j (List.mem_range.mpr hj)))
    have h0 : m' (BitVec.ofNat 64 (8 * k)) = m (BitVec.ofNat 64 (8 * k)) := by
      have hb := hbyte 0 (by decide)
      simpa using hb
    have h1 := hbyte 1 (by decide)
    have h2 := hbyte 2 (by decide)
    have h3 := hbyte 3 (by decide)
    have h4 := hbyte 4 (by decide)
    have h5 := hbyte 5 (by decide)
    have h6 := hbyte 6 (by decide)
    have h7 := hbyte 7 (by decide)
    unfold readDword
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  · simp [hk]

/-- Constitutional bridge lemma #3: combining `MemDisjoint` and `FramePreserves`
    lifts any local footprint postcondition `P' (memSliceHeap writeRegion m')` into a full
    separating conjunction `SepStar P' R` preserving any frame assertion `R` on `preserved`. -/
theorem framePreserves_sepStar {writeRegion preserved : Word → Bool}
    {m m' : Word → BitVec 8} {P' R : HeapPred}
    (hpres : FramePreserves writeRegion m m')
    (hdisj : MemDisjoint preserved writeRegion)
    (hP' : P' (memSliceHeap writeRegion m'))
    (hR : R (memSliceHeap preserved m)) :
    SepStar P' R (unionMap (memSliceHeap writeRegion m') (memSliceHeap preserved m')) := by
  have hdisjSym : MemDisjoint writeRegion preserved := by
    intro a hw
    cases hp : preserved a with
    | false => rfl
    | true =>
      have hwFalse := hdisj a hp
      rw [hw] at hwFalse
      exact Bool.noConfusion hwFalse
  refine ⟨memSliceHeap writeRegion m', memSliceHeap preserved m',
          memDisjoint_implies_disjointMap hdisjSym m' m', rfl, hP', ?_⟩
  rw [framePreserves_memSliceHeap hpres hdisj]
  exact hR

end WrelaCore.Constitution

namespace WrelaCore.Constitution.SpecBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

/-- Extended flat RAM exclusive end (`0x40030000` — full `192 KiB` non-overlapping window). -/
def EXT_RAM_END : Word := 0x40030000#64

/-- Dedicated 8-byte-aligned RAM base for mapped `EntropyTape` words
    (`16 KiB`: `[0x40014000, 0x40018000)` — strictly disjoint from all other regions). -/
def ENTROPY_BASE : Word := 0x40014000#64

/-- Overlay `count` contiguous 64-bit words `[tape 0, ..., tape (count - 1)]` from an
    entropy tape (`Nat → Word`) into `[entropyBase, entropyBase + 8 * count)` while leaving
    every byte outside untouched. -/
def writeEntropyWords (entropyBase : Word) (tape : Nat → Word) (count : Nat)
    (m : Word → BitVec 8) : Word → BitVec 8 :=
  fun addr =>
    if inAddrRange entropyBase (8 * count) addr then
      initMemWords entropyBase ((List.range count).map tape) addr
    else
      m addr

/-- Writing entropy-tape words leaves every byte outside `[entropyBase, entropyBase + 8 * count)`
    strictly untouched. -/
theorem writeEntropyWords_preserves_outside (entropyBase : Word) (tape : Nat → Word)
    (count : Nat) (m : Word → BitVec 8) :
    FramePreserves (inAddrRange entropyBase (8 * count)) m
      (writeEntropyWords entropyBase tape count m) := by
  intro a ha
  unfold writeEntropyWords
  simp [ha]

/-- Reading back word `k < count` from `writeEntropyWords` at `entropyBase + 8 * k`
    recovers `tape k` bit-for-bit. -/
theorem readDword_writeEntropyWords_same (entropyBase : Word) (tape : Nat → Word)
    (count k : Nat) (m : Word → BitVec 8)
    (hk : k < count) (hbound : entropyBase.toNat + 8 * count ≤ 2 ^ 64) :
    readDword (writeEntropyWords entropyBase tape count m)
      (entropyBase + BitVec.ofNat 64 (8 * k)) = tape k := by
  have hbyte : ∀ j : Nat, j < 8 →
      writeEntropyWords entropyBase tape count m
        (entropyBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) =
      initMemWords entropyBase ((List.range count).map tape)
        (entropyBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
    intro j hj
    unfold writeEntropyWords
    have hin : inAddrRange entropyBase (8 * count)
        (entropyBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) = true := by
      unfold inAddrRange
      simp only [decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp [hin]
  have h0 : writeEntropyWords entropyBase tape count m (entropyBase + BitVec.ofNat 64 (8 * k)) =
      initMemWords entropyBase ((List.range count).map tape) (entropyBase + BitVec.ofNat 64 (8 * k)) := by
    have hb := hbyte 0 (by decide)
    simpa using hb
  have h1 := hbyte 1 (by decide)
  have h2 := hbyte 2 (by decide)
  have h3 := hbyte 3 (by decide)
  have h4 := hbyte 4 (by decide)
  have h5 := hbyte 5 (by decide)
  have h6 := hbyte 6 (by decide)
  have h7 := hbyte 7 (by decide)
  have hrd : readDword (writeEntropyWords entropyBase tape count m)
      (entropyBase + BitVec.ofNat 64 (8 * k)) =
      readDword (initMemWords entropyBase ((List.range count).map tape))
        (entropyBase + BitVec.ofNat 64 (8 * k)) := by
    unfold readDword
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hrd]
  have hlen : ((List.range count).map tape).length = count := by simp
  have hrdInit := readDword_initMemWords entropyBase ((List.range count).map tape) k
    (by rw [hlen]; exact hk) (by rw [hlen]; omega)
  rw [hrdInit]
  simp

end WrelaCore.Constitution.SpecBridge
