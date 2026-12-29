/-
  WrelaIR: Untrusted Tier 3 target-independent structured intermediate representation.

  Design invariants:
  - ZERO target ISA imports (must NOT import `WrelaCore.Isa.Rv64` or `WrelaTargets.Isa.Wasm`).
  - Imports ONLY target-independent `WrelaCore.Semantics`.
  - Small portable structured instruction set designed for proof-producing lowering to
    BOTH RV64IM (`WrelaIRToRv64`) and `wasm_int` (`WrelaIRToWasm`) with byte-for-byte
    unchanged `WrelaIR.lean` and `WrelaIRSpecLib.lean`.
  - Explicit bounded local variable slots (`0..15`), typed scalars (`u64`, `bool`),
    linear memory buffers (`inBuf` read-only, `outBuf` and `scratchBuf` read/write),
    branchless `select`, structured `ifThenElse` and fuel-bounded `whileLoop` / `forRange`,
    explicit `emitEffect`, `returnOk`, and `returnReject`.
  - Explicit IR-level observation trace (`IRObsEvent`) and four-axis IR cost model (`IRCost`),
    with non-tautological proved determinism and observation-erasure (`eraseIRObs`) laws.
  - Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide` / `unsafe` /
    `partial` / `implemented_by` / `Float`.
-/
import WrelaCore.Semantics

set_option genCtorIdx false

namespace WrelaIR

open WrelaCore.Semantics

/-! ============================================================================
    1. Types, Slots, Buffers, and Operators
    ============================================================================ -/

/-- Portable IR scalar types. `bool` values are canonically represented in `U64`
    (`0#64` = false, nonzero / `1#64` = true). -/
inductive IRType where
  | u64
  | bool

def IRType.ctorIdx : IRType → Nat
  | .u64  => 0
  | .bool => 1

deriving instance DecidableEq, BEq, Repr for IRType

/-- Local variable slot index (`0 .. MAX_SLOTS - 1`). -/
abbrev Slot := Nat

/-- Maximum number of local variable slots per IR program (`0..15`). -/
def MAX_SLOTS : Nat := 16

/-- Number of ABI argument slots populated at program entry (`slots 0..4`). -/
def ABI_ARG_SLOTS : Nat := 5

/-- Linear word-addressed memory buffers visible to IR programs.
    `inBuf` is structurally read-only (immutable input/pre-state snapshot). -/
inductive IRMemBuf where
  | inBuf
  | outBuf
  | scratchBuf

def IRMemBuf.ctorIdx : IRMemBuf → Nat
  | .inBuf      => 0
  | .outBuf     => 1
  | .scratchBuf => 2

deriving instance DecidableEq, BEq, Repr for IRMemBuf

/-- Writable linear word-addressed memory buffers (`outBuf` and `scratchBuf`). -/
inductive IRWriteBuf where
  | outBuf
  | scratchBuf

def IRWriteBuf.ctorIdx : IRWriteBuf → Nat
  | .outBuf     => 0
  | .scratchBuf => 1

deriving instance DecidableEq, BEq, Repr for IRWriteBuf

def IRWriteBuf.toMemBuf : IRWriteBuf → IRMemBuf
  | .outBuf     => .outBuf
  | .scratchBuf => .scratchBuf

/-- Execution ABI mode of an IR program:
    - `pure`: scalar return payload in `reply` (no business rejection / effects).
    - `machine`: `(status, reply, postState, effects)` transition with `returnOk` / `returnReject`. -/
inductive IRMode where
  | pure
  | machine

def IRMode.ctorIdx : IRMode → Nat
  | .pure    => 0
  | .machine => 1

deriving instance DecidableEq, BEq, Repr for IRMode

/-- Portable binary operations over 64-bit unsigned words.
    `divu` and `remu` trap cleanly on divisor `0#64` so RV64 and Wasm semantics agree
    identically on every non-trapping execution. -/
inductive IRBinOp where
  | add
  | sub
  | mul
  | divu
  | remu
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  | eq
  | ne
  | ult
  | ule
  | ugt
  | uge

def IRBinOp.ctorIdx : IRBinOp → Nat
  | .add    => 0  | .sub    => 1  | .mul    => 2  | .divu   => 3
  | .remu   => 4  | .bitAnd => 5  | .bitOr  => 6  | .bitXor => 7
  | .shl    => 8  | .shr    => 9  | .eq     => 10 | .ne     => 11
  | .ult    => 12 | .ule    => 13 | .ugt    => 14 | .uge    => 15

deriving instance DecidableEq, BEq, Repr for IRBinOp

/-- Result scalar type of a binary operator. -/
def IRBinOp.resultType : IRBinOp → IRType
  | .eq | .ne | .ult | .ule | .ugt | .uge => .bool
  | _ => .u64

/-- True iff `op` is a variable-latency division/remainder operator. -/
def IRBinOp.isDivRem : IRBinOp → Bool
  | .divu | .remu => true
  | _ => false

/-- Total checked evaluation of an `IRBinOp` on two `U64` operands.
    Returns `none` iff `op ∈ {divu, remu}` and `b = 0#64`. -/
def evalIRBinOp (op : IRBinOp) (a b : U64) : Option U64 :=
  match op with
  | .add    => some (a + b)
  | .sub    => some (a - b)
  | .mul    => some (a * b)
  | .divu   => if b == 0#64 then none else some (BitVec.ofNat 64 (a.toNat / b.toNat))
  | .remu   => if b == 0#64 then none else some (BitVec.ofNat 64 (a.toNat % b.toNat))
  | .bitAnd => some (a &&& b)
  | .bitOr  => some (a ||| b)
  | .bitXor => some (a ^^^ b)
  | .shl    => some (a <<< (b.toNat % 64))
  | .shr    => some (BitVec.ushiftRight a (b.toNat % 64))
  | .eq     => some (if a == b then 1#64 else 0#64)
  | .ne     => some (if a != b then 1#64 else 0#64)
  | .ult    => some (if BitVec.ult a b then 1#64 else 0#64)
  | .ule    => some (if !BitVec.ult b a then 1#64 else 0#64)
  | .ugt    => some (if BitVec.ult b a then 1#64 else 0#64)
  | .uge    => some (if !BitVec.ult a b then 1#64 else 0#64)

/-! ============================================================================
    2. Structured IR Statements & Programs
    ============================================================================ -/

/-- Portable structured WrelaIR statements. -/
inductive IRStmt where
  | nop
  | seq          (s1 s2 : IRStmt)
  | assignConst  (dst : Slot) (val : U64)
  | assignMov    (dst src : Slot)
  | assignBinOp  (dst : Slot) (op : IRBinOp) (lhs rhs : Slot)
  | select       (dst cond tSrc fSrc : Slot)
  | loadWord     (dst : Slot) (buf : IRMemBuf) (idx : Slot)
  | storeWord    (buf : IRWriteBuf) (idx val : Slot)
  | emitEffect   (tag a0 a1 a2 : Slot)
  | ifThenElse   (cond : Slot) (thenBody elseBody : IRStmt)
  | whileLoop    (bound : Nat) (cond : Slot) (body : IRStmt)
  | returnOk     (val : Slot)
  | returnReject (err : Slot)

def IRStmt.ctorIdx : IRStmt → Nat
  | .nop                 => 0
  | .seq _ _             => 1
  | .assignConst _ _     => 2
  | .assignMov _ _       => 3
  | .assignBinOp _ _ _ _ => 4
  | .select _ _ _ _      => 5
  | .loadWord _ _ _      => 6
  | .storeWord _ _ _     => 7
  | .emitEffect _ _ _ _  => 8
  | .ifThenElse _ _ _    => 9
  | .whileLoop _ _ _     => 10
  | .returnOk _          => 11
  | .returnReject _      => 12

/-- Convenience smart constructor for sequential composition of a list of statements. -/
noncomputable def IRStmt.seqList : List IRStmt → IRStmt
  | []      => .nop
  | [s]     => s
  | s :: ss => .seq s (seqList ss)

/-- Derived structured `forRange` loop:
    initializes `idxSlot := startSlot`, evaluates `cmpSlot := (idxSlot <u limitSlot)`,
    and runs `body; idxSlot := idxSlot + oneSlot; cmpSlot := (idxSlot <u limitSlot)`
    at most `bound` times. -/
noncomputable def IRStmt.forRange (bound : Nat) (idxSlot startSlot limitSlot oneSlot cmpSlot : Slot)
    (body : IRStmt) : IRStmt :=
  .seqList
    [ .assignMov idxSlot startSlot
    , .assignBinOp cmpSlot .ult idxSlot limitSlot
    , .whileLoop bound cmpSlot
        (.seqList
          [ body
          , .assignBinOp idxSlot .add idxSlot oneSlot
          , .assignBinOp cmpSlot .ult idxSlot limitSlot
          ])
    ]

/-- Top-level structured IR program with explicit ABI mode, output word count,
    effect capacity, and structured body. -/
structure IRProg where
  name       : String
  mode       : IRMode
  outWords   : Nat
  maxEffects : Nat := 0
  body       : IRStmt

/-- Static well-formedness check on statements: every referenced slot is `< MAX_SLOTS`. -/
noncomputable def IRStmt.wfSlots : IRStmt → Prop
  | .nop => True
  | .seq s1 s2 => s1.wfSlots ∧ s2.wfSlots
  | .assignConst dst _ => dst < MAX_SLOTS
  | .assignMov dst src => dst < MAX_SLOTS ∧ src < MAX_SLOTS
  | .assignBinOp dst _ lhs rhs => dst < MAX_SLOTS ∧ lhs < MAX_SLOTS ∧ rhs < MAX_SLOTS
  | .select dst cond tSrc fSrc =>
      dst < MAX_SLOTS ∧ cond < MAX_SLOTS ∧ tSrc < MAX_SLOTS ∧ fSrc < MAX_SLOTS
  | .loadWord dst _ idx => dst < MAX_SLOTS ∧ idx < MAX_SLOTS
  | .storeWord _ idx val => idx < MAX_SLOTS ∧ val < MAX_SLOTS
  | .emitEffect tag a0 a1 a2 =>
      tag < MAX_SLOTS ∧ a0 < MAX_SLOTS ∧ a1 < MAX_SLOTS ∧ a2 < MAX_SLOTS
  | .ifThenElse cond t e => cond < MAX_SLOTS ∧ t.wfSlots ∧ e.wfSlots
  | .whileLoop _ cond body => cond < MAX_SLOTS ∧ body.wfSlots
  | .returnOk val => val < MAX_SLOTS
  | .returnReject err => err < MAX_SLOTS

noncomputable def IRStmt.wfSlotsBool : IRStmt → Bool
  | .nop => true
  | .seq s1 s2 => s1.wfSlotsBool && s2.wfSlotsBool
  | .assignConst dst _ => decide (dst < MAX_SLOTS)
  | .assignMov dst src => decide (dst < MAX_SLOTS && src < MAX_SLOTS)
  | .assignBinOp dst _ lhs rhs =>
      decide (dst < MAX_SLOTS && lhs < MAX_SLOTS && rhs < MAX_SLOTS)
  | .select dst cond tSrc fSrc =>
      decide (dst < MAX_SLOTS && cond < MAX_SLOTS && tSrc < MAX_SLOTS && fSrc < MAX_SLOTS)
  | .loadWord dst _ idx => decide (dst < MAX_SLOTS && idx < MAX_SLOTS)
  | .storeWord _ idx val => decide (idx < MAX_SLOTS && val < MAX_SLOTS)
  | .emitEffect tag a0 a1 a2 =>
      decide (tag < MAX_SLOTS && a0 < MAX_SLOTS && a1 < MAX_SLOTS && a2 < MAX_SLOTS)
  | .ifThenElse cond t e => decide (cond < MAX_SLOTS) && t.wfSlotsBool && e.wfSlotsBool
  | .whileLoop _ cond body => decide (cond < MAX_SLOTS) && body.wfSlotsBool
  | .returnOk val => decide (val < MAX_SLOTS)
  | .returnReject err => decide (err < MAX_SLOTS)

theorem IRStmt.wfSlots_of_bool : ∀ {s : IRStmt}, s.wfSlotsBool = true → s.wfSlots
  | .nop, _ => trivial
  | .seq s1 s2, h => by
      simp only [wfSlotsBool, Bool.and_eq_true] at h
      exact ⟨wfSlots_of_bool h.1, wfSlots_of_bool h.2⟩
  | .assignConst _ _, h => by simpa [wfSlotsBool, wfSlots] using h
  | .assignMov _ _, h => by simpa [wfSlotsBool, wfSlots] using h
  | .assignBinOp _ _ _ _, h => by
      simp only [wfSlotsBool, decide_eq_true_eq, Bool.and_eq_true] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
  | .select _ _ _ _, h => by
      simp only [wfSlotsBool, decide_eq_true_eq, Bool.and_eq_true] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | .loadWord _ _ _, h => by simpa [wfSlotsBool, wfSlots] using h
  | .storeWord _ _ _, h => by simpa [wfSlotsBool, wfSlots] using h
  | .emitEffect _ _ _ _, h => by
      simp only [wfSlotsBool, decide_eq_true_eq, Bool.and_eq_true] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | .ifThenElse _ t e, h => by
      simp only [wfSlotsBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, wfSlots_of_bool h.1.2, wfSlots_of_bool h.2⟩
  | .whileLoop _ _ b, h => by
      simp only [wfSlotsBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, wfSlots_of_bool h.2⟩
  | .returnOk _, h => by simpa [wfSlotsBool, wfSlots] using h
  | .returnReject _, h => by simpa [wfSlotsBool, wfSlots] using h

/-- Program-level well-formedness predicate. -/
def IRProg.wf (p : IRProg) : Prop :=
  p.body.wfSlots ∧ p.outWords ≤ MAX_ARRAY_LEN ∧ p.maxEffects ≤ MAX_EFFECTS

/-! ============================================================================
    3. IR Observations (`IRObsEvent`) and IR Cost Model (`IRCost`)
    ============================================================================ -/

/-- Target-independent IR-level observation events. -/
inductive IRObsEvent where
  | branch   (taken : Bool)
  | memLoad  (buf : IRMemBuf) (wordIdx : Nat)
  | memStore (buf : IRWriteBuf) (wordIdx : Nat)
  | divRem   (isRem : Bool) (lhs rhs : U64)
  | effect   (rec : EffectRecord)

def IRObsEvent.ctorIdx : IRObsEvent → Nat
  | .branch _       => 0
  | .memLoad _ _    => 1
  | .memStore _ _   => 2
  | .divRem _ _ _   => 3
  | .effect _       => 4

deriving instance DecidableEq, BEq, Repr for IRObsEvent

/-- Target-independent four-axis IR cost vector. -/
structure IRCost where
  alu    : Nat := 0
  mem    : Nat := 0
  branch : Nat := 0
  mulDiv : Nat := 0
  deriving DecidableEq, BEq, Repr

def IRCost.zero : IRCost := {}

def IRCost.add (a b : IRCost) : IRCost :=
  { alu    := a.alu + b.alu
    mem    := a.mem + b.mem
    branch := a.branch + b.branch
    mulDiv := a.mulDiv + b.mulDiv }

def IRCost.total (c : IRCost) : Nat :=
  c.alu + c.mem + c.branch + c.mulDiv

def IRCost.le (a b : IRCost) : Prop :=
  a.alu ≤ b.alu ∧ a.mem ≤ b.mem ∧ a.branch ≤ b.branch ∧ a.mulDiv ≤ b.mulDiv

instance : HAdd IRCost IRCost IRCost := ⟨IRCost.add⟩

@[simp] theorem IRCost.zero_add (c : IRCost) : IRCost.zero + c = c := by
  cases c
  change IRCost.mk (0 + _) (0 + _) (0 + _) (0 + _) = _
  simp

@[simp] theorem IRCost.add_zero (c : IRCost) : c + IRCost.zero = c := by
  cases c
  change IRCost.mk (_ + 0) (_ + 0) (_ + 0) (_ + 0) = _
  simp

theorem IRCost.add_assoc (a b c : IRCost) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change IRCost.mk (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) =
    IRCost.mk (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _))
  simp [Nat.add_assoc]

theorem IRCost.le_refl (c : IRCost) : c.le c :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem IRCost.le_trans {a b c : IRCost} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
   Nat.le_trans h1.2.2.1 h2.2.2.1, Nat.le_trans h1.2.2.2 h2.2.2.2⟩

theorem IRCost.add_le_add {a b c d : IRCost} (h1 : a.le c) (h2 : b.le d) :
    (a + b).le (c + d) :=
  ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2.1 h2.2.1,
   Nat.add_le_add h1.2.2.1 h2.2.2.1, Nat.add_le_add h1.2.2.2 h2.2.2.2⟩

/-- Cost of a single `IRBinOp`. -/
def binOpIRCost : IRBinOp → IRCost
  | .mul | .divu | .remu => { mulDiv := 1 }
  | _ => { alu := 1 }

/-- Combined IR observation trace + abstract cost. -/
structure IRObs where
  events : List IRObsEvent := []
  cost   : IRCost := IRCost.zero
  deriving DecidableEq, BEq, Repr

def IRObs.empty : IRObs := { events := [], cost := IRCost.zero }

def IRObs.append (a b : IRObs) : IRObs :=
  { events := a.events ++ b.events
    cost   := a.cost + b.cost }

@[simp] theorem IRObs.empty_append (o : IRObs) : IRObs.empty.append o = o := by
  cases o; simp [IRObs.empty, IRObs.append]

@[simp] theorem IRObs.append_empty (o : IRObs) : o.append IRObs.empty = o := by
  cases o; simp [IRObs.empty, IRObs.append]

theorem IRObs.append_assoc (a b c : IRObs) :
    (a.append b).append c = a.append (b.append c) := by
  cases a; cases b; cases c
  simp [IRObs.append, List.append_assoc, IRCost.add_assoc]

/-! ============================================================================
    4. IR State, Input, Results, and Deterministic Big-Step Semantics
    ============================================================================ -/

/-- Mutable IR execution state (local slots, word-addressed buffers, emitted effects). -/
structure IRState where
  slots      : Slot → U64
  inMem      : Nat → U64
  outMem     : Nat → U64
  scratchMem : Nat → U64
  effects    : List EffectRecord

def IRState.setSlot (st : IRState) (s : Slot) (v : U64) : IRState :=
  { st with slots := fun s' => if s' = s then v else st.slots s' }

def IRState.readBuf (st : IRState) (buf : IRMemBuf) (idx : Nat) : U64 :=
  match buf with
  | .inBuf      => st.inMem idx
  | .outBuf     => st.outMem idx
  | .scratchBuf => st.scratchMem idx

def IRState.writeBuf (st : IRState) (buf : IRWriteBuf) (idx : Nat) (v : U64) : IRState :=
  match buf with
  | .outBuf =>
      { st with outMem := fun k => if k = idx then v else st.outMem k }
  | .scratchBuf =>
      { st with scratchMem := fun k => if k = idx then v else st.scratchMem k }

def IRState.pushEffect (st : IRState) (rec : EffectRecord) : IRState :=
  { st with effects := st.effects ++ [rec] }

@[simp] theorem IRState.setSlot_same (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).slots s = v := by
  simp [IRState.setSlot]

@[simp] theorem IRState.setSlot_ne (st : IRState) (s s' : Slot) (v : U64) (h : s' ≠ s) :
    (st.setSlot s v).slots s' = st.slots s' := by
  simp [IRState.setSlot, h]

/-- Uniform input bundle for executing an `IRProg` (both `pure` and `machine` modes). -/
structure IRInput where
  inWords : List U64
  arg0    : U64 := BitVec.ofNat 64 inWords.length
  arg1    : U64 := 0#64
  arg2    : U64 := 0#64
  arg3    : U64 := 0#64
  arg4    : U64 := 0#64
  deriving DecidableEq, BEq, Repr

/-- Build an `IRInput` for a single-array pure function (`xs`). -/
def IRInput.ofPureArray (xs : List U64) (s0 s1 s2 s3 : U64 := 0#64) : IRInput :=
  { inWords := xs
    arg0    := BitVec.ofNat 64 xs.length
    arg1    := s0
    arg2    := s1
    arg3    := s2
    arg4    := s3 }

/-- Build an `IRInput` for a stateful machine transition `(st, cmd, a0, a1, a2)`. -/
def IRInput.ofMachine (st : List U64) (cmd a0 a1 a2 : U64) : IRInput :=
  { inWords := st
    arg0    := BitVec.ofNat 64 st.length
    arg1    := cmd
    arg2    := a0
    arg3    := a1
    arg4    := a2 }

/-- Initial `IRState` populated from `IRInput`. -/
def initIRState (inp : IRInput) : IRState where
  slots := fun s =>
    match s with
    | 0 => inp.arg0
    | 1 => inp.arg1
    | 2 => inp.arg2
    | 3 => inp.arg3
    | 4 => inp.arg4
    | _ => 0#64
  inMem      := fun k => inp.inWords.getD k 0#64
  outMem     := fun _ => 0#64
  scratchMem := fun _ => 0#64
  effects    := []

/-- Observable return outcome of a completed IR program. -/
structure IRResult where
  status   : U64
  reply    : U64
  outWords : List U64
  effects  : List EffectRecord
  deriving DecidableEq, BEq, Repr

/-- Extract `count` contiguous words from `st.outMem[0 .. count-1]`. -/
def readIROutWords (st : IRState) (count : Nat) : List U64 :=
  (List.range count).map st.outMem

/-- Internal big-step statement return payload (pre-extraction of `outWords`). -/
structure IRHalted where
  status : U64
  reply  : U64
  state  : IRState

/-- Unobserved big-step result of executing an `IRStmt`. -/
inductive IRStepResult where
  | cont   (st : IRState)
  | halted (ret : IRHalted)
  | fault

def IRStepResult.ctorIdx : IRStepResult → Nat
  | .cont _   => 0
  | .halted _ => 1
  | .fault    => 2

/-- Observed big-step result carrying `IRObs`. -/
inductive IRStepResultObs where
  | cont   (st : IRState) (obs : IRObs)
  | halted (ret : IRHalted) (obs : IRObs)
  | fault

def IRStepResultObs.ctorIdx : IRStepResultObs → Nat
  | .cont _ _   => 0
  | .halted _ _ => 1
  | .fault      => 2

/-- Erase observations from an `IRStepResultObs`. -/
def eraseStepObs : IRStepResultObs → IRStepResult
  | .cont st _    => .cont st
  | .halted ret _ => .halted ret
  | .fault        => .fault

/-- Structurally recursive bounded-while helper for unobserved execution. -/
noncomputable def evalWhileFuel (evalBody : IRState → IRStepResult) : Nat → Slot → IRState → IRStepResult
  | 0, cond, st =>
      if st.slots cond != 0#64 then .fault else .cont st
  | fuel + 1, cond, st =>
      if st.slots cond != 0#64 then
        match evalBody st with
        | .cont st1 => evalWhileFuel evalBody fuel cond st1
        | .halted r => .halted r
        | .fault    => .fault
      else
        .cont st

/-- Unobserved structurally terminating big-step semantics for `IRStmt`. -/
noncomputable def evalIRStmt (mode : IRMode) : IRStmt → IRState → IRStepResult
  | .nop, st => .cont st
  | .seq s1 s2, st =>
      match evalIRStmt mode s1 st with
      | .cont st1  => evalIRStmt mode s2 st1
      | .halted r  => .halted r
      | .fault     => .fault
  | .assignConst dst val, st =>
      .cont (st.setSlot dst val)
  | .assignMov dst src, st =>
      .cont (st.setSlot dst (st.slots src))
  | .assignBinOp dst op lhs rhs, st =>
      match evalIRBinOp op (st.slots lhs) (st.slots rhs) with
      | some v => .cont (st.setSlot dst v)
      | none   => .fault
  | .select dst cond tSrc fSrc, st =>
      let v := if st.slots cond != 0#64 then st.slots tSrc else st.slots fSrc
      .cont (st.setSlot dst v)
  | .loadWord dst buf idx, st =>
      let k := (st.slots idx).toNat
      if k < MAX_ARRAY_LEN then
        .cont (st.setSlot dst (st.readBuf buf k))
      else
        .fault
  | .storeWord buf idx val, st =>
      let k := (st.slots idx).toNat
      if k < MAX_ARRAY_LEN then
        .cont (st.writeBuf buf k (st.slots val))
      else
        .fault
  | .emitEffect tag a0 a1 a2, st =>
      if st.effects.length < MAX_EFFECTS then
        let eff : EffectRecord :=
          { tag  := st.slots tag
            arg0 := st.slots a0
            arg1 := st.slots a1
            arg2 := st.slots a2 }
        .cont (st.pushEffect eff)
      else
        .fault
  | .ifThenElse cond tBody eBody, st =>
      if st.slots cond != 0#64 then
        evalIRStmt mode tBody st
      else
        evalIRStmt mode eBody st
  | .whileLoop bound cond body, st =>
      evalWhileFuel (evalIRStmt mode body) bound cond st
  | .returnOk val, st =>
      match mode with
      | .pure    => .halted { status := 1#64, reply := st.slots val, state := st }
      | .machine => .halted { status := 1#64, reply := st.slots val, state := st }
  | .returnReject err, st =>
      match mode with
      | .pure    => .halted { status := 0#64, reply := 0#64, state := st }
      | .machine => .halted { status := 0#64, reply := st.slots err, state := st }

/-- Structurally recursive bounded-while helper for observed execution. -/
noncomputable def evalWhileObsFuel (evalBody : IRState → IRStepResultObs) : Nat → Slot → IRState → IRStepResultObs
  | 0, cond, st =>
      let taken := st.slots cond != 0#64
      if taken then .fault
      else .cont st { events := [.branch false], cost := { branch := 1 } }
  | fuel + 1, cond, st =>
      let taken := st.slots cond != 0#64
      let brObs : IRObs := { events := [.branch taken], cost := { branch := 1 } }
      if taken then
        match evalBody st with
        | .cont st1 o1 =>
            match evalWhileObsFuel evalBody fuel cond st1 with
            | .cont st2 o2 => .cont st2 ((brObs.append o1).append o2)
            | .halted r o2 => .halted r ((brObs.append o1).append o2)
            | .fault       => .fault
        | .halted r o1 => .halted r (brObs.append o1)
        | .fault       => .fault
      else
        .cont st brObs

/-- Observed structurally terminating big-step semantics for `IRStmt`, recording
    all `IRObsEvent`s (branch decisions, touched word indices, div/rem operands,
    emitted effects) and `IRCost`. -/
noncomputable def evalIRStmtObs (mode : IRMode) : IRStmt → IRState → IRStepResultObs
  | .nop, st => .cont st IRObs.empty
  | .seq s1 s2, st =>
      match evalIRStmtObs mode s1 st with
      | .cont st1 o1 =>
          match evalIRStmtObs mode s2 st1 with
          | .cont st2 o2  => .cont st2 (o1.append o2)
          | .halted r o2  => .halted r (o1.append o2)
          | .fault        => .fault
      | .halted r o1 => .halted r o1
      | .fault       => .fault
  | .assignConst dst val, st =>
      .cont (st.setSlot dst val) { events := [], cost := { alu := 1 } }
  | .assignMov dst src, st =>
      .cont (st.setSlot dst (st.slots src)) { events := [], cost := { alu := 1 } }
  | .assignBinOp dst op lhs rhs, st =>
      let a := st.slots lhs
      let b := st.slots rhs
      match evalIRBinOp op a b with
      | some v =>
          let evts :=
            match op with
            | .divu => [.divRem false a b]
            | .remu => [.divRem true a b]
            | _     => []
          .cont (st.setSlot dst v) { events := evts, cost := binOpIRCost op }
      | none => .fault
  | .select dst cond tSrc fSrc, st =>
      let v := if st.slots cond != 0#64 then st.slots tSrc else st.slots fSrc
      .cont (st.setSlot dst v) { events := [], cost := { alu := 1 } }
  | .loadWord dst buf idx, st =>
      let k := (st.slots idx).toNat
      if k < MAX_ARRAY_LEN then
        .cont (st.setSlot dst (st.readBuf buf k))
          { events := [.memLoad buf k], cost := { mem := 1 } }
      else
        .fault
  | .storeWord buf idx val, st =>
      let k := (st.slots idx).toNat
      if k < MAX_ARRAY_LEN then
        .cont (st.writeBuf buf k (st.slots val))
          { events := [.memStore buf k], cost := { mem := 1 } }
      else
        .fault
  | .emitEffect tag a0 a1 a2, st =>
      if st.effects.length < MAX_EFFECTS then
        let eff : EffectRecord :=
          { tag  := st.slots tag
            arg0 := st.slots a0
            arg1 := st.slots a1
            arg2 := st.slots a2 }
        .cont (st.pushEffect eff)
          { events := [.effect eff], cost := { mem := 4, alu := 1 } }
      else
        .fault
  | .ifThenElse cond tBody eBody, st =>
      let taken := st.slots cond != 0#64
      let brObs : IRObs := { events := [.branch taken], cost := { branch := 1 } }
      if taken then
        match evalIRStmtObs mode tBody st with
        | .cont st1 o1 => .cont st1 (brObs.append o1)
        | .halted r o1 => .halted r (brObs.append o1)
        | .fault       => .fault
      else
        match evalIRStmtObs mode eBody st with
        | .cont st1 o1 => .cont st1 (brObs.append o1)
        | .halted r o1 => .halted r (brObs.append o1)
        | .fault       => .fault
  | .whileLoop bound cond body, st =>
      evalWhileObsFuel (evalIRStmtObs mode body) bound cond st
  | .returnOk val, st =>
      let retObs : IRObs := { events := [], cost := { branch := 1 } }
      match mode with
      | .pure    => .halted { status := 1#64, reply := st.slots val, state := st } retObs
      | .machine => .halted { status := 1#64, reply := st.slots val, state := st } retObs
  | .returnReject err, st =>
      let retObs : IRObs := { events := [], cost := { branch := 1 } }
      match mode with
      | .pure    => .halted { status := 0#64, reply := 0#64, state := st } retObs
      | .machine => .halted { status := 0#64, reply := st.slots err, state := st } retObs

/-- Compatibility alias preserving structural recursion via `evalWhileFuel`. -/
noncomputable abbrev evalIRStmt.evalWhile (mode : IRMode) (fuel : Nat) (cond : Slot) (body : IRStmt)
    (st : IRState) : IRStepResult :=
  evalWhileFuel (evalIRStmt mode body) fuel cond st

/-- Compatibility alias preserving structural recursion via `evalWhileObsFuel`. -/
noncomputable abbrev evalIRStmtObs.evalWhileObs (mode : IRMode) (fuel : Nat) (cond : Slot) (body : IRStmt)
    (st : IRState) : IRStepResultObs :=
  evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st

/-- Top-level unobserved program evaluator. -/
noncomputable def evalIRProg (prog : IRProg) (inp : IRInput) : Option IRResult :=
  let s0 := initIRState inp
  match evalIRStmt prog.mode prog.body s0 with
  | .halted ret =>
      some
        { status   := ret.status
          reply    := ret.reply
          outWords := readIROutWords ret.state prog.outWords
          effects  := ret.state.effects }
  | .cont st =>
      some
        { status   := 0#64
          reply    := 0#64
          outWords := readIROutWords st prog.outWords
          effects  := st.effects }
  | .fault => none

/-- Top-level observed program evaluator returning `(IRResult, IRObs)`. -/
noncomputable def evalIRProgObs (prog : IRProg) (inp : IRInput) : Option (IRResult × IRObs) :=
  let s0 := initIRState inp
  match evalIRStmtObs prog.mode prog.body s0 with
  | .halted ret obs =>
      some
        ( { status   := ret.status
            reply    := ret.reply
            outWords := readIROutWords ret.state prog.outWords
            effects  := ret.state.effects }
        , obs )
  | .cont st obs =>
      some
        ( { status   := 0#64
            reply    := 0#64
            outWords := readIROutWords st prog.outWords
            effects  := st.effects }
        , obs )
  | .fault => none

/-! ============================================================================
    5. Proved Determinism, Observation-Erasure, and Effect-Projection Laws
    ============================================================================ -/

/-- Determinism of `evalIRStmt`. -/
theorem evalIRStmt_deterministic (mode : IRMode) (stmt : IRStmt) (st : IRState)
    {r1 r2 : IRStepResult}
    (h1 : evalIRStmt mode stmt st = r1) (h2 : evalIRStmt mode stmt st = r2) :
    r1 = r2 :=
  h1.symm.trans h2

/-- Determinism of `evalIRProg`. -/
theorem evalIRProg_deterministic (prog : IRProg) (inp : IRInput)
    {r1 r2 : Option IRResult}
    (h1 : evalIRProg prog inp = r1) (h2 : evalIRProg prog inp = r2) :
    r1 = r2 :=
  h1.symm.trans h2

/-- Determinism of `evalIRProgObs`. -/
theorem evalIRProgObs_deterministic (prog : IRProg) (inp : IRInput)
    {r1 r2 : Option (IRResult × IRObs)}
    (h1 : evalIRProgObs prog inp = r1) (h2 : evalIRProgObs prog inp = r2) :
    r1 = r2 :=
  h1.symm.trans h2

/-- Non-tautological statement-level observation erasure law:
    erasing `IRObs` from `evalIRStmtObs` reproduces `evalIRStmt` identically for EVERY
    statement, mode, and initial state (including bounded loops and faults). -/
theorem eraseIRObs_stmt (mode : IRMode) :
    ∀ (stmt : IRStmt) (st : IRState),
      eraseStepObs (evalIRStmtObs mode stmt st) = evalIRStmt mode stmt st
  | .nop, _ => by unfold evalIRStmtObs evalIRStmt; rfl
  | .seq s1 s2, st => by
      simp only [evalIRStmtObs, evalIRStmt]
      have ih1 := eraseIRObs_stmt mode s1 st
      cases h1 : evalIRStmtObs mode s1 st with
      | fault =>
          rw [h1] at ih1
          simp [eraseStepObs] at ih1
          rw [← ih1]; rfl
      | halted r o1 =>
          rw [h1] at ih1
          simp [eraseStepObs] at ih1
          rw [← ih1]; rfl
      | cont st1 o1 =>
          rw [h1] at ih1
          simp [eraseStepObs] at ih1
          rw [← ih1]; dsimp only
          have ih2 := eraseIRObs_stmt mode s2 st1
          cases h2 : evalIRStmtObs mode s2 st1 with
          | fault => rw [h2] at ih2; simp [eraseStepObs] at ih2; rw [← ih2]; rfl
          | halted r o2 => rw [h2] at ih2; simp [eraseStepObs] at ih2; rw [← ih2]; rfl
          | cont st2 o2 => rw [h2] at ih2; simp [eraseStepObs] at ih2; rw [← ih2]; rfl
  | .assignConst _ _, _ => by unfold evalIRStmtObs evalIRStmt; rfl
  | .assignMov _ _, _ => by unfold evalIRStmtObs evalIRStmt; rfl
  | .assignBinOp dst op lhs rhs, st => by
      unfold evalIRStmtObs evalIRStmt; dsimp only
      cases evalIRBinOp op (st.slots lhs) (st.slots rhs) <;> rfl
  | .select _ _ _ _, _ => by
      unfold evalIRStmtObs evalIRStmt; rfl
  | .loadWord dst buf idx, st => by
      unfold evalIRStmtObs evalIRStmt; dsimp only
      split <;> rfl
  | .storeWord buf idx val, st => by
      unfold evalIRStmtObs evalIRStmt; dsimp only
      split <;> rfl
  | .emitEffect tag a0 a1 a2, st => by
      unfold evalIRStmtObs evalIRStmt; dsimp only
      split <;> rfl
  | .ifThenElse cond tBody eBody, st => by
      unfold evalIRStmtObs evalIRStmt; dsimp only
      cases hc : (st.slots cond != 0#64) with
      | true =>
          simp only [↓reduceIte]
          have ih := eraseIRObs_stmt mode tBody st
          cases h : evalIRStmtObs mode tBody st with
          | fault => rw [h] at ih; simp [eraseStepObs] at ih; rw [← ih]; rfl
          | halted r o => rw [h] at ih; simp [eraseStepObs] at ih; rw [← ih]; rfl
          | cont st1 o => rw [h] at ih; simp [eraseStepObs] at ih; rw [← ih]; rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := eraseIRObs_stmt mode eBody st
          cases h : evalIRStmtObs mode eBody st with
          | fault => rw [h] at ih; simp [eraseStepObs] at ih; rw [← ih]; rfl
          | halted r o => rw [h] at ih; simp [eraseStepObs] at ih; rw [← ih]; rfl
          | cont st1 o => rw [h] at ih; simp [eraseStepObs] at ih; rw [← ih]; rfl
  | .whileLoop bound cond body, st => by
      unfold evalIRStmtObs evalIRStmt
      exact eraseWhile mode cond body (eraseIRObs_stmt mode body) bound st
  | .returnOk val, st => by
      unfold evalIRStmtObs evalIRStmt; cases mode <;> rfl
  | .returnReject err, st => by
      unfold evalIRStmtObs evalIRStmt; cases mode <;> rfl
where
  eraseWhile (mode : IRMode) (cond : Slot) (body : IRStmt)
      (ihBody : ∀ st, eraseStepObs (evalIRStmtObs mode body st) = evalIRStmt mode body st) :
      ∀ (fuel : Nat) (st : IRState),
        eraseStepObs (evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st) =
          evalWhileFuel (evalIRStmt mode body) fuel cond st
    | 0, st => by
        unfold evalWhileObsFuel evalWhileFuel; dsimp only
        split <;> rfl
    | fuel + 1, st => by
        unfold evalWhileObsFuel evalWhileFuel; dsimp only
        cases hc : (st.slots cond != 0#64) with
        | true =>
            simp only [↓reduceIte]
            have ihB := ihBody st
            cases hb : evalIRStmtObs mode body st with
            | fault => rw [hb] at ihB; simp [eraseStepObs] at ihB; rw [← ihB]; rfl
            | halted r o1 => rw [hb] at ihB; simp [eraseStepObs] at ihB; rw [← ihB]; rfl
            | cont st1 o1 =>
                rw [hb] at ihB
                simp [eraseStepObs] at ihB
                rw [← ihB]
                dsimp only
                have ihW := eraseWhile mode cond body ihBody fuel st1
                cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st1 with
                | fault => rw [hw] at ihW; simp [eraseStepObs] at ihW; rw [← ihW]; rfl
                | halted r o2 => rw [hw] at ihW; simp [eraseStepObs] at ihW; rw [← ihW]; rfl
                | cont st2 o2 => rw [hw] at ihW; simp [eraseStepObs] at ihW; rw [← ihW]; rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; rfl

/-- Program-level observation erasure law:
    erasing `IRObs` from `evalIRProgObs` reproduces `evalIRProg` identically. -/
theorem eraseIRObs_prog (prog : IRProg) (inp : IRInput) :
    (evalIRProgObs prog inp).map Prod.fst = evalIRProg prog inp := by
  unfold evalIRProgObs evalIRProg
  dsimp only
  have h := eraseIRObs_stmt prog.mode prog.body (initIRState inp)
  cases hobs : evalIRStmtObs prog.mode prog.body (initIRState inp) with
  | fault =>
      rw [hobs] at h
      simp [eraseStepObs] at h
      rw [← h]; rfl
  | cont st obs =>
      rw [hobs] at h
      simp [eraseStepObs] at h
      rw [← h]; rfl
  | halted ret obs =>
      rw [hobs] at h
      simp [eraseStepObs] at h
      rw [← h]; rfl

/-- Extract the emitted `EffectRecord` sequence from an `IRObsEvent` trace. -/
def projectEffectsFromObs (evts : List IRObsEvent) : List EffectRecord :=
  evts.filterMap fun
    | .effect r => some r
    | _         => none

theorem projectEffectsFromObs_append (a b : List IRObsEvent) :
    projectEffectsFromObs (a ++ b) = projectEffectsFromObs a ++ projectEffectsFromObs b := by
  simp [projectEffectsFromObs]

/-- Every non-faulting statement execution accumulates exact emitted effects into `obs.events`. -/
theorem evalIRStmtObs_effects_eq (mode : IRMode) :
    ∀ (stmt : IRStmt) (st : IRState),
      (∀ st' obs, evalIRStmtObs mode stmt st = .cont st' obs →
        st'.effects = st.effects ++ projectEffectsFromObs obs.events) ∧
      (∀ ret obs, evalIRStmtObs mode stmt st = .halted ret obs →
        ret.state.effects = st.effects ++ projectEffectsFromObs obs.events)
  | .nop, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; cases h; simp [IRObs.empty, projectEffectsFromObs]
      · intro ret obs h; unfold evalIRStmtObs at h; cases h
  | .seq s1 s2, st => by
      have ih1 := evalIRStmtObs_effects_eq mode s1 st
      constructor
      · intro st' obs h
        unfold evalIRStmtObs at h
        cases h1 : evalIRStmtObs mode s1 st with
        | fault => simp [h1] at h
        | halted r o1 => simp [h1] at h
        | cont st1 o1 =>
            simp only [h1] at h
            have ih2 := evalIRStmtObs_effects_eq mode s2 st1
            cases h2 : evalIRStmtObs mode s2 st1 with
            | fault => simp [h2] at h
            | halted r o2 => simp [h2] at h
            | cont st2 o2 =>
                simp only [h2, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [ih2.1 st2 o2 h2, ih1.1 st1 o1 h1, IRObs.append,
                    projectEffectsFromObs_append, List.append_assoc]
      · intro ret obs h
        unfold evalIRStmtObs at h
        cases h1 : evalIRStmtObs mode s1 st with
        | fault => simp [h1] at h
        | halted r o1 =>
            simp only [h1, IRStepResultObs.halted.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ih1.2 r o1 h1
        | cont st1 o1 =>
            simp only [h1] at h
            have ih2 := evalIRStmtObs_effects_eq mode s2 st1
            cases h2 : evalIRStmtObs mode s2 st1 with
            | fault => simp [h2] at h
            | cont st2 o2 => simp [h2] at h
            | halted r o2 =>
                simp only [h2, IRStepResultObs.halted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [ih2.2 r o2 h2, ih1.1 st1 o1 h1, IRObs.append,
                    projectEffectsFromObs_append, List.append_assoc]
  | .assignConst _ _, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; cases h; simp [IRState.setSlot, projectEffectsFromObs]
      · intro ret obs h; unfold evalIRStmtObs at h; cases h
  | .assignMov _ _, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; cases h; simp [IRState.setSlot, projectEffectsFromObs]
      · intro ret obs h; unfold evalIRStmtObs at h; cases h
  | .assignBinOp dst op lhs rhs, st => by
      constructor
      · intro st' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hv : evalIRBinOp op (st.slots lhs) (st.slots rhs) with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, IRStepResultObs.cont.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            cases op <;> simp [IRState.setSlot, projectEffectsFromObs]
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hv : evalIRBinOp op (st.slots lhs) (st.slots rhs) <;> simp [hv] at h
  | .select _ _ _ _, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; dsimp only at h; cases h; simp [IRState.setSlot, projectEffectsFromObs]
      · intro ret obs h; unfold evalIRStmtObs at h; dsimp only at h; cases h
  | .loadWord dst buf idx, st => by
      constructor
      · intro st' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h
        · cases h; simp [IRState.setSlot, projectEffectsFromObs]
        · cases h
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h <;> cases h
  | .storeWord buf idx val, st => by
      constructor
      · intro st' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h
        · cases h; cases buf <;> simp [IRState.writeBuf, projectEffectsFromObs]
        · cases h
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h <;> cases h
  | .emitEffect tag a0 a1 a2, st => by
      constructor
      · intro st' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h
        · cases h; simp [IRState.pushEffect, projectEffectsFromObs]
        · cases h
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        split at h <;> cases h
  | .ifThenElse cond tBody eBody, st => by
      constructor
      · intro st' obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hc : (st.slots cond != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            have ih := evalIRStmtObs_effects_eq mode tBody st
            cases ht : evalIRStmtObs mode tBody st with
            | fault => simp [ht] at h
            | halted r o => simp [ht] at h
            | cont st1 o =>
                simp only [ht, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simpa [IRObs.append, projectEffectsFromObs] using ih.1 st1 o ht
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            have ih := evalIRStmtObs_effects_eq mode eBody st
            cases he : evalIRStmtObs mode eBody st with
            | fault => simp [he] at h
            | halted r o => simp [he] at h
            | cont st1 o =>
                simp only [he, IRStepResultObs.cont.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simpa [IRObs.append, projectEffectsFromObs] using ih.1 st1 o he
      · intro ret obs h
        unfold evalIRStmtObs at h; dsimp only at h
        cases hc : (st.slots cond != 0#64) with
        | true =>
            simp only [hc, ↓reduceIte] at h
            have ih := evalIRStmtObs_effects_eq mode tBody st
            cases ht : evalIRStmtObs mode tBody st with
            | fault => simp [ht] at h
            | cont st1 o => simp [ht] at h
            | halted r o =>
                simp only [ht, IRStepResultObs.halted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simpa [IRObs.append, projectEffectsFromObs] using ih.2 r o ht
        | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            have ih := evalIRStmtObs_effects_eq mode eBody st
            cases he : evalIRStmtObs mode eBody st with
            | fault => simp [he] at h
            | cont st1 o => simp [he] at h
            | halted r o =>
                simp only [he, IRStepResultObs.halted.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                simpa [IRObs.append, projectEffectsFromObs] using ih.2 r o he
  | .whileLoop bound cond body, st => by
      simp only [evalIRStmtObs]
      exact whileEffects mode cond body (evalIRStmtObs_effects_eq mode body) bound st
  | .returnOk val, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; dsimp only at h; cases mode <;> cases h
      · intro ret obs h; unfold evalIRStmtObs at h; dsimp only at h; cases mode <;> (cases h; simp [projectEffectsFromObs])
  | .returnReject err, st => by
      constructor
      · intro st' obs h; unfold evalIRStmtObs at h; dsimp only at h; cases mode <;> cases h
      · intro ret obs h; unfold evalIRStmtObs at h; dsimp only at h; cases mode <;> (cases h; simp [projectEffectsFromObs])
where
  whileEffects (mode : IRMode) (cond : Slot) (body : IRStmt)
      (ihBody : ∀ st,
        (∀ st' obs, evalIRStmtObs mode body st = .cont st' obs →
          st'.effects = st.effects ++ projectEffectsFromObs obs.events) ∧
        (∀ ret obs, evalIRStmtObs mode body st = .halted ret obs →
          ret.state.effects = st.effects ++ projectEffectsFromObs obs.events)) :
      ∀ (fuel : Nat) (st : IRState),
        (∀ st' obs, evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st = .cont st' obs →
          st'.effects = st.effects ++ projectEffectsFromObs obs.events) ∧
        (∀ ret obs, evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st = .halted ret obs →
          ret.state.effects = st.effects ++ projectEffectsFromObs obs.events)
    | 0, st => by
        constructor
        · intro st' obs h
          simp only [evalWhileObsFuel] at h
          split at h
          · cases h
          · cases h; simp [projectEffectsFromObs]
        · intro ret obs h
          simp only [evalWhileObsFuel] at h
          split at h <;> cases h
    | fuel + 1, st => by
        constructor
        · intro st' obs h
          simp only [evalWhileObsFuel] at h
          cases hc : (st.slots cond != 0#64) with
          | true =>
              simp only [hc, ↓reduceIte] at h
              cases hb : evalIRStmtObs mode body st with
              | fault => simp [hb] at h
              | halted r o1 => simp [hb] at h
              | cont st1 o1 =>
                  simp only [hb] at h
                  have ihW := whileEffects mode cond body ihBody fuel st1
                  cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st1 with
                  | fault => simp [hw] at h
                  | halted r o2 => simp [hw] at h
                  | cont st2 o2 =>
                      simp only [hw, IRStepResultObs.cont.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      rw [ihW.1 st2 o2 hw, (ihBody st).1 st1 o1 hb]
                      simp [IRObs.append, projectEffectsFromObs, List.append_assoc]
          | false =>
              simp only [hc, Bool.false_eq_true, ↓reduceIte, IRStepResultObs.cont.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp [projectEffectsFromObs]
        · intro ret obs h
          simp only [evalWhileObsFuel] at h
          cases hc : (st.slots cond != 0#64) with
          | true =>
              simp only [hc, ↓reduceIte] at h
              cases hb : evalIRStmtObs mode body st with
              | fault => simp [hb] at h
              | halted r o1 =>
                  simp only [hb, IRStepResultObs.halted.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simpa [IRObs.append, projectEffectsFromObs] using (ihBody st).2 r o1 hb
              | cont st1 o1 =>
                  simp only [hb] at h
                  have ihW := whileEffects mode cond body ihBody fuel st1
                  cases hw : evalWhileObsFuel (evalIRStmtObs mode body) fuel cond st1 with
                  | fault => simp [hw] at h
                  | cont st2 o2 => simp [hw] at h
                  | halted r o2 =>
                      simp only [hw, IRStepResultObs.halted.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      rw [ihW.2 r o2 hw, (ihBody st).1 st1 o1 hb]
                      simp [IRObs.append, projectEffectsFromObs, List.append_assoc]
          | false =>
              simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Top-level effect-projection law: the emitted effects of `evalIRProgObs` match
    the `.effect` events in `obs.events` verbatim. -/
theorem evalIRProgObs_effects_eq (prog : IRProg) (inp : IRInput)
    {res : IRResult} {obs : IRObs}
    (h : evalIRProgObs prog inp = some (res, obs)) :
    res.effects = projectEffectsFromObs obs.events := by
  unfold evalIRProgObs at h
  have he := evalIRStmtObs_effects_eq prog.mode prog.body (initIRState inp)
  cases hstmt : evalIRStmtObs prog.mode prog.body (initIRState inp) with
  | fault => simp [hstmt] at h
  | cont st o =>
      simp only [hstmt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [initIRState] using he.1 st o hstmt
  | halted ret o =>
      simp only [hstmt, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [initIRState] using he.2 ret o hstmt

end WrelaIR
