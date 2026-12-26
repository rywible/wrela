/-
  WrelaCore.Semantics: Pure mathematical denotational semantics of Wrela v2 open-world
  specifications, stateful machines, and bounded routed compositions.
  Zero imports and zero dependence on any target ISA.
-/

namespace WrelaCore.Semantics

/-- Architectural unsigned 64-bit value domain. -/
abbrev U64 := BitVec 64

/-- Constitutional upper bound on input/output array length and machine state length. -/
def MAX_ARRAY_LEN : Nat := 1024

/-- Constitutional upper bound on emitted effect records per transition. -/
def MAX_EFFECTS : Nat := 64

/-- Constitutional upper bound on routed hops in a `compose` transition. -/
def MAX_HOPS_LIMIT : Nat := 16

/-! ## Operators & Policies -/

/-- Unsigned 64-bit comparison operators. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, BEq, Repr

/-- Tie-breaking policy for pure specs and machine `pick` clauses. -/
inductive TiePolicy where
  | any | smallest | largest
  deriving DecidableEq, BEq, Repr

/-- Total unsigned 64-bit arithmetic and bitwise operators. -/
inductive ArithOp where
  | add | sub | mul | div | mod
  | bitAnd | bitOr | bitXor
  | shl | shr | min | max
  deriving DecidableEq, BEq, Repr

/-! ## Positional (de Bruijn) Open-World Expression & Predicate AST -/

mutual
inductive WExpr where
  | lit        (v : U64)
  | scalar     (idx : Nat)
  | arrLen     (arrIdx : Nat)
  | arrElem    (arrIdx : Nat) (idx : WExpr)
  | outWord    (idx : Nat)
  | state      (fieldIdx : Nat) (idx : WExpr)
  | oldState   (fieldIdx : Nat) (idx : WExpr)
  | bvar       (depth : Nat)
  | binOp      (op : ArithOp) (lhs rhs : WExpr)
  | bit        (word bitIdx : WExpr)
  | setBit     (word bitIdx : WExpr)
  | clearBit   (word bitIdx : WExpr)
  | popcount   (word : WExpr)
  | ite        (cond : WPred) (t e : WExpr)
  | letIn      (val : WExpr) (body : WExpr)
  | sumRange   (lo hi : WExpr) (body : WExpr)
  | countRange (lo hi : WExpr) (body : WPred)
  deriving Repr

inductive WPred where
  | tt
  | ff
  | cmp     (op : CmpOp) (lhs rhs : WExpr)
  | not     (p : WPred)
  | and     (p q : WPred)
  | or      (p q : WPred)
  | imp     (p q : WPred)
  | iff     (p q : WPred)
  | forallR (lo hi : WExpr) (body : WPred)
  | existsR (lo hi : WExpr) (body : WPred)
  | letIn   (val : WExpr) (body : WPred)
  deriving Repr
end

/-! ## Rational & Non-Linear Budget Expressions -/

/-- Total floor binary logarithm (`natLog2 0 = 0`, `natLog2 n = Nat.log2 n` for `n ≥ 1`). -/
def natLog2 (n : Nat) : Nat :=
  if n == 0 then 0 else Nat.log2 n

/-- Total ceiling division (`ceilDiv num 0 = 0`). -/
def ceilDiv (num den : Nat) : Nat :=
  if den == 0 then 0 else (num + den - 1) / den

/-- Monotone rational / log / quadratic step-budget expression. -/
structure BudgetExpr where
  linNum   : Nat := 0
  linDen   : Nat := 1
  logMul   : Nat := 0
  quadMul  : Nat := 0
  constVal : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Evaluate a `BudgetExpr` at size parameter `n`. -/
def BudgetExpr.eval (b : BudgetExpr) (n : Nat) : Nat :=
  ceilDiv (b.linNum * n) b.linDen + b.logMul * natLog2 n + b.quadMul * n * n + b.constVal

/-- Well-formedness of a `BudgetExpr`: positive denominator and non-zero budget. -/
def BudgetExpr.valid (b : BudgetExpr) : Prop :=
  1 ≤ b.linDen ∧ 0 < b.linNum + b.logMul + b.quadMul + b.constVal

instance (b : BudgetExpr) : Decidable b.valid :=
  inferInstanceAs (Decidable (1 ≤ b.linDen ∧ 0 < b.linNum + b.logMul + b.quadMul + b.constVal))

/-! ## Canonical Open-World Specification Structures -/

/-- Inclusive length bounds on a pure input array. -/
structure ArrayBound where
  minLen : Nat
  maxLen : Nat
  deriving DecidableEq, BEq, Repr

/-- Open-world pure function specification. -/
structure PureSpecDef where
  arrayBounds : List ArrayBound
  scalarCount : Nat
  outWords    : Nat
  outIsArray  : Bool := false
  requires    : List WPred
  ensures     : List WPred
  tie         : TiePolicy := .any
  budget      : BudgetExpr
  deriving Repr

/-- Declared state field in a stateful machine. -/
structure StateFieldSpec where
  wordCount : Nat
  durable   : Bool
  initWords : Option (List U64) := none
  deriving DecidableEq, BEq, Repr

/-- Declared outbound effect port of a stateful machine. -/
structure EffectDecl where
  tag   : Nat
  arity : Nat
  deriving DecidableEq, BEq, Repr

/-- Canonical 4-word emitted effect record `(tag, arg0, arg1, arg2)`. -/
structure EffectRecord where
  tag  : U64
  arg0 : U64
  arg1 : U64
  arg2 : U64
  deriving DecidableEq, BEq, Repr

/-- Bounded existential pick clause inside a machine handler. -/
structure PickDef where
  lo   : WExpr
  hi   : WExpr
  pred : WPred
  tie  : TiePolicy := .smallest
  deriving Repr

/-- Single sequential state-field update inside a machine handler. -/
structure StateUpdate where
  fieldIdx : Nat
  elemIdx  : WExpr
  value    : WExpr
  deriving Repr

/-- Single outbound effect emission statement inside a machine handler. -/
structure EmitDef where
  tag  : Nat
  args : List WExpr
  deriving Repr

/-- Single `on` handler inside a stateful machine. -/
structure HandlerDef where
  cmdId    : Nat
  argCount : Nat
  requires : List WPred
  pick     : Option PickDef := none
  postReqs : List WPred := []
  updates  : List StateUpdate
  emits    : List EmitDef := []
  reply    : WExpr
  deriving Repr

/-- Open-world stateful machine specification. -/
structure MachineSpecDef where
  fields     : List StateFieldSpec
  invariants : List WPred
  effects    : List EffectDecl := []
  handlers   : List HandlerDef
  maxEffects : Nat := 0
  budget     : BudgetExpr
  deriving Repr

/-- Routed internal effect edge connecting `srcChild.srcEffTag` to `dstChild.dstCmdId`. -/
structure RouteEdge where
  srcChild  : Nat
  srcEffTag : Nat
  dstChild  : Nat
  dstCmdId  : Nat
  argMap    : List Nat
  deriving DecidableEq, BEq, Repr

/-- Exposed external command routed to a child machine handler. -/
structure ExposedHandler where
  cmdId    : Nat
  argCount : Nat
  dstChild : Nat
  dstCmdId : Nat
  argMap   : List Nat
  deriving DecidableEq, BEq, Repr

/-- Exposed external effect re-tagged from a child machine effect. -/
structure ExposedEffect where
  srcChild  : Nat
  srcEffTag : Nat
  extTag    : Nat
  deriving DecidableEq, BEq, Repr

/-- Open-world multi-machine composition specification. -/
structure ComposeSpecDef where
  children        : List MachineSpecDef
  routes          : List RouteEdge
  exposedHandlers : List ExposedHandler
  exposedEffects  : List ExposedEffect
  invariants      : List WPred
  maxHops         : Nat
  maxEffects      : Nat
  budget          : BudgetExpr
  deriving Repr

/-- Unified canonical Wrela v2 specification. -/
inductive WrelaSpec where
  | pure    (spec : PureSpecDef)
  | machine (spec : MachineSpecDef)
  | compose (spec : ComposeSpecDef)
  deriving Repr

/-! ## Runtime Values & Evaluation Environment -/

/-- Pure specification input bundle: input arrays and scalar arguments. -/
structure PureInput where
  arrays  : List (List U64)
  scalars : List U64
  deriving DecidableEq, BEq, Repr

/-- Observable result of a single machine or composition transition. -/
structure MachineOutput where
  status    : U64
  reply     : U64
  postState : List U64
  effects   : List EffectRecord
  deriving DecidableEq, BEq, Repr

/-- Evaluation environment for positional `WExpr` / `WPred` terms. -/
structure EvalEnv where
  arrays   : List (List U64)
  scalars  : List U64
  outputs  : List U64
  fields   : List StateFieldSpec
  curState : List U64
  oldState : List U64
  bvars    : List U64

/-- Push a newly bound de Bruijn variable (index `0`) onto `env.bvars`. -/
def EvalEnv.pushBVar (env : EvalEnv) (v : U64) : EvalEnv :=
  { env with bvars := v :: env.bvars }

/-- Build an `EvalEnv` for a pure specification input and candidate output words. -/
def EvalEnv.ofPure (inp : PureInput) (outputs : List U64) : EvalEnv :=
  { arrays   := inp.arrays
    scalars  := inp.scalars
    outputs  := outputs
    fields   := []
    curState := []
    oldState := []
    bvars    := [] }

/-- Build an `EvalEnv` for a stateful machine or composition. -/
def EvalEnv.ofMachine (fields : List StateFieldSpec) (curState oldState : List U64)
    (scalars bvars : List U64) : EvalEnv :=
  { arrays   := []
    scalars  := scalars
    outputs  := []
    fields   := fields
    curState := curState
    oldState := oldState
    bvars    := bvars }

/-! ## Primitive Arithmetic, Bitwise, and Range Helpers -/

/-- Unsigned 64-bit comparison semantics. -/
def evalCmp (op : CmpOp) (a b : U64) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => BitVec.ult a b
  | .le => BitVec.ule a b
  | .gt => BitVec.ult b a
  | .ge => BitVec.ule b a

/-- Total unsigned 64-bit arithmetic and bitwise operator semantics.
    Division/modulo-by-zero totality matches `wrela/GRAMMAR.md` and `WrelaCore.Isa.Rv64`:
    - `evalArith .div a 0#64 = 0#64` (language total unsigned division; RV64M `DIVU` returns `2^64-1`,
      so verified compilers guard `b == 0` when lowering `/`)
    - `evalArith .mod a 0#64 = a` (matching `WrelaCore.Isa.Rv64.rvRemu64 a 0#64 = a` and `wrela/GRAMMAR.md` `a % 0 = a`). -/
def evalArith (op : ArithOp) (a b : U64) : U64 :=
  match op with
  | .add    => a + b
  | .sub    => a - b
  | .mul    => a * b
  | .div    => if b == 0#64 then 0#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
  | .mod    => if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
  | .bitAnd => a &&& b
  | .bitOr  => a ||| b
  | .bitXor => a ^^^ b
  | .shl    => a <<< (b.toNat % 64)
  | .shr    => a >>> (b.toNat % 64)
  | .min    => if a.toNat ≤ b.toNat then a else b
  | .max    => if a.toNat ≤ b.toNat then b else a

@[simp] theorem evalArith_div_zero (a : U64) : evalArith .div a 0#64 = 0#64 := rfl

@[simp] theorem evalArith_mod_zero (a : U64) : evalArith .mod a 0#64 = a := rfl

theorem evalArith_div_eq_ofNat (a b : U64) :
    evalArith .div a b = BitVec.ofNat 64 (a.toNat / b.toNat) := by
  unfold evalArith
  by_cases hb : b = 0#64
  · subst hb; simp
  · simp [beq_false_of_ne hb]

theorem evalArith_mod_eq_ofNat (a b : U64) :
    evalArith .mod a b = BitVec.ofNat 64 (a.toNat % b.toNat) := by
  unfold evalArith
  by_cases hb : b = 0#64
  · subst hb
    simp only [beq_self_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have h0 : (0#64 : U64).toNat = 0 := rfl
    rw [h0, Nat.mod_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]
  · simp [beq_false_of_ne hb]

/-- Population count over bit positions `0 .. n - 1` of a `U64` word. -/
def popcountNatAux (w : U64) : Nat → Nat
  | 0     => 0
  | k + 1 => popcountNatAux w k + (if w.getLsbD k then 1 else 0)

/-- Population count over all 64 bits of a `U64` word. -/
def popcountNat (w : U64) : Nat :=
  popcountNatAux w 64

/-- Word offset of field `idx` within flattened state storage (sum of `wordCount` of fields `< idx`). -/
def fieldOffset (fields : List StateFieldSpec) : Nat → Nat
  | 0     => 0
  | n + 1 =>
    match fields with
    | []        => 0
    | f :: rest => f.wordCount + fieldOffset rest n

/-- Bounds-checked read of element `elemIdx` of field `fieldIdx` from flattened state `st`. -/
def readStateField (fields : List StateFieldSpec) (st : List U64)
    (fieldIdx elemIdx : Nat) : U64 :=
  match fields[fieldIdx]? with
  | none   => 0#64
  | some f =>
    if elemIdx < f.wordCount then
      st.getD (fieldOffset fields fieldIdx + elemIdx) 0#64
    else
      0#64

/-- Modular `U64` range sum over `j ∈ [cur, cur + count)`. -/
def sumRangeAux : Nat → Nat → U64 → (U64 → U64) → U64
  | 0,     _,   acc, _ => acc
  | k + 1, cur, acc, f => sumRangeAux k (cur + 1) (acc + f (BitVec.ofNat 64 cur)) f

/-- Count of `j ∈ [cur, cur + count)` satisfying boolean predicate `f`. -/
def countRangeAux : Nat → Nat → Nat → (U64 → Bool) → Nat
  | 0,     _,   acc, _ => acc
  | k + 1, cur, acc, f =>
    countRangeAux k (cur + 1) (if f (BitVec.ofNat 64 cur) then acc + 1 else acc) f

/-- Boolean universal quantification over `j ∈ [cur, cur + count)`. -/
def forallRangeBool : Nat → Nat → (U64 → Bool) → Bool
  | 0,     _,   _ => true
  | k + 1, cur, f => f (BitVec.ofNat 64 cur) && forallRangeBool k (cur + 1) f

/-- Boolean existential quantification over `j ∈ [cur, cur + count)`. -/
def existsRangeBool : Nat → Nat → (U64 → Bool) → Bool
  | 0,     _,   _ => false
  | k + 1, cur, f => f (BitVec.ofNat 64 cur) || existsRangeBool k (cur + 1) f

/-! ## Total Expression & Predicate Evaluators -/

mutual
/-- Total computable evaluator for `WExpr`. -/
def evalExpr (env : EvalEnv) : WExpr → U64
  | .lit v => v
  | .scalar idx => env.scalars.getD idx 0#64
  | .arrLen arrIdx => BitVec.ofNat 64 (env.arrays.getD arrIdx []).length
  | .arrElem arrIdx idx =>
    (env.arrays.getD arrIdx []).getD (evalExpr env idx).toNat 0#64
  | .outWord idx => env.outputs.getD idx 0#64
  | .state fieldIdx idx =>
    readStateField env.fields env.curState fieldIdx (evalExpr env idx).toNat
  | .oldState fieldIdx idx =>
    readStateField env.fields env.oldState fieldIdx (evalExpr env idx).toNat
  | .bvar depth => env.bvars.getD depth 0#64
  | .binOp op lhs rhs => evalArith op (evalExpr env lhs) (evalExpr env rhs)
  | .bit word bitIdx =>
    let w := evalExpr env word
    let b := (evalExpr env bitIdx).toNat
    if b < 64 && w.getLsbD b then 1#64 else 0#64
  | .setBit word bitIdx =>
    let w := evalExpr env word
    let b := (evalExpr env bitIdx).toNat
    if b < 64 then w ||| (1#64 <<< b) else w
  | .clearBit word bitIdx =>
    let w := evalExpr env word
    let b := (evalExpr env bitIdx).toNat
    if b < 64 then w &&& ~~~(1#64 <<< b) else w
  | .popcount word =>
    BitVec.ofNat 64 (popcountNat (evalExpr env word))
  | .ite cond t e =>
    if evalPredBool env cond then evalExpr env t else evalExpr env e
  | .letIn val body =>
    evalExpr (env.pushBVar (evalExpr env val)) body
  | .sumRange lo hi body =>
    let l := (evalExpr env lo).toNat
    let h := (evalExpr env hi).toNat
    sumRangeAux (h - l) l 0#64 (fun v => evalExpr (env.pushBVar v) body)
  | .countRange lo hi body =>
    let l := (evalExpr env lo).toNat
    let h := (evalExpr env hi).toNat
    BitVec.ofNat 64 (countRangeAux (h - l) l 0 (fun v => evalPredBool (env.pushBVar v) body))

/-- Total computable boolean evaluator for `WPred`. -/
def evalPredBool (env : EvalEnv) : WPred → Bool
  | .tt => true
  | .ff => false
  | .cmp op lhs rhs => evalCmp op (evalExpr env lhs) (evalExpr env rhs)
  | .not p => !evalPredBool env p
  | .and p q => evalPredBool env p && evalPredBool env q
  | .or p q => evalPredBool env p || evalPredBool env q
  | .imp p q => !evalPredBool env p || evalPredBool env q
  | .iff p q => evalPredBool env p == evalPredBool env q
  | .forallR lo hi body =>
    let l := (evalExpr env lo).toNat
    let h := (evalExpr env hi).toNat
    forallRangeBool (h - l) l (fun v => evalPredBool (env.pushBVar v) body)
  | .existsR lo hi body =>
    let l := (evalExpr env lo).toNat
    let h := (evalExpr env hi).toNat
    existsRangeBool (h - l) l (fun v => evalPredBool (env.pushBVar v) body)
  | .letIn val body =>
    evalPredBool (env.pushBVar (evalExpr env val)) body
end

/-- Propositional denotation of `WPred`. -/
def evalPred (env : EvalEnv) : WPred → Prop
  | .tt => True
  | .ff => False
  | .cmp op lhs rhs => evalCmp op (evalExpr env lhs) (evalExpr env rhs) = true
  | .not p => ¬ evalPred env p
  | .and p q => evalPred env p ∧ evalPred env q
  | .or p q => evalPred env p ∨ evalPred env q
  | .imp p q => evalPred env p → evalPred env q
  | .iff p q => evalPred env p ↔ evalPred env q
  | .forallR lo hi body =>
    ∀ j : Nat, (evalExpr env lo).toNat ≤ j → j < (evalExpr env hi).toNat →
      evalPred (env.pushBVar (BitVec.ofNat 64 j)) body
  | .existsR lo hi body =>
    ∃ j : Nat, (evalExpr env lo).toNat ≤ j ∧ j < (evalExpr env hi).toNat ∧
      evalPred (env.pushBVar (BitVec.ofNat 64 j)) body
  | .letIn val body =>
    evalPred (env.pushBVar (evalExpr env val)) body

/-- Boolean conjunction of a list of predicates. -/
def evalPredsBool (env : EvalEnv) (ps : List WPred) : Bool :=
  ps.all (evalPredBool env)

private theorem forallRangeBool_eq_true_iff (count cur : Nat) (f : U64 → Bool) :
    forallRangeBool count cur f = true ↔
      ∀ j : Nat, cur ≤ j → j < cur + count → f (BitVec.ofNat 64 j) = true := by
  induction count generalizing cur with
  | zero =>
    constructor
    · intro _ j hge hlt; omega
    · intro _; rfl
  | succ k ih =>
    unfold forallRangeBool
    rw [Bool.and_eq_true, ih (cur + 1)]
    constructor
    · intro ⟨hcur, hrest⟩ j hge hlt
      by_cases heq : j = cur
      · subst heq; exact hcur
      · exact hrest j (by omega) (by omega)
    · intro hall
      refine ⟨hall cur (Nat.le_refl _) (by omega), fun j hge hlt => hall j (by omega) (by omega)⟩

private theorem existsRangeBool_eq_true_iff (count cur : Nat) (f : U64 → Bool) :
    existsRangeBool count cur f = true ↔
      ∃ j : Nat, cur ≤ j ∧ j < cur + count ∧ f (BitVec.ofNat 64 j) = true := by
  induction count generalizing cur with
  | zero =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro ⟨j, hge, hlt, _⟩; omega
  | succ k ih =>
    unfold existsRangeBool
    rw [Bool.or_eq_true, ih (cur + 1)]
    constructor
    · intro h
      rcases h with hcur | ⟨j, hge, hlt, hj⟩
      · exact ⟨cur, Nat.le_refl _, by omega, hcur⟩
      · exact ⟨j, by omega, by omega, hj⟩
    · intro ⟨j, hge, hlt, hj⟩
      by_cases heq : j = cur
      · subst heq; exact Or.inl hj
      · exact Or.inr ⟨j, by omega, by omega, hj⟩

/-- Equivalence theorem connecting computable `evalPredBool` and propositional `evalPred`. -/
theorem evalPredBool_eq_true_iff (env : EvalEnv) :
    (p : WPred) → (evalPredBool env p = true ↔ evalPred env p)
  | .tt => by
    simp [evalPredBool, evalPred]
  | .ff => by
    simp [evalPredBool, evalPred]
  | .cmp op lhs rhs => by
    simp [evalPredBool, evalPred]
  | .not p => by
    unfold evalPredBool evalPred
    have ih := evalPredBool_eq_true_iff env p
    cases hb : evalPredBool env p with
    | true =>
      have hp : evalPred env p := ih.mp hb
      simp [hp]
    | false =>
      have hnp : ¬ evalPred env p := fun hp => Bool.noConfusion (hb.symm.trans (ih.mpr hp))
      simp [hnp]
  | .and p q => by
    unfold evalPredBool evalPred
    rw [Bool.and_eq_true, evalPredBool_eq_true_iff env p, evalPredBool_eq_true_iff env q]
  | .or p q => by
    unfold evalPredBool evalPred
    rw [Bool.or_eq_true, evalPredBool_eq_true_iff env p, evalPredBool_eq_true_iff env q]
  | .imp p q => by
    unfold evalPredBool evalPred
    have ihp := evalPredBool_eq_true_iff env p
    have ihq := evalPredBool_eq_true_iff env q
    cases hbp : evalPredBool env p with
    | false =>
      have hnp : ¬ evalPred env p := fun hp => Bool.noConfusion (hbp.symm.trans (ihp.mpr hp))
      simp [hnp]
    | true =>
      have hp : evalPred env p := ihp.mp hbp
      simp only [Bool.not_true, Bool.false_or]
      constructor
      · intro hbq _; exact ihq.mp hbq
      · intro h; exact ihq.mpr (h hp)
  | .iff p q => by
    unfold evalPredBool evalPred
    have ihp := evalPredBool_eq_true_iff env p
    have ihq := evalPredBool_eq_true_iff env q
    cases hbp : evalPredBool env p with
    | true =>
      have hp : evalPred env p := ihp.mp hbp
      cases hbq : evalPredBool env q with
      | true =>
        have hq : evalPred env q := ihq.mp hbq
        simp [hp, hq]
      | false =>
        have hnq : ¬ evalPred env q := fun hq => Bool.noConfusion (hbq.symm.trans (ihq.mpr hq))
        simp [hp, hnq]
    | false =>
      have hnp : ¬ evalPred env p := fun hp => Bool.noConfusion (hbp.symm.trans (ihp.mpr hp))
      cases hbq : evalPredBool env q with
      | true =>
        have hq : evalPred env q := ihq.mp hbq
        simp [hnp, hq]
      | false =>
        have hnq : ¬ evalPred env q := fun hq => Bool.noConfusion (hbq.symm.trans (ihq.mpr hq))
        simp [hnp, hnq]
  | .forallR lo hi body => by
    unfold evalPredBool evalPred
    dsimp only
    rw [forallRangeBool_eq_true_iff]
    constructor
    · intro h j hge hlt
      exact (evalPredBool_eq_true_iff (env.pushBVar (BitVec.ofNat 64 j)) body).mp
        (h j hge (by omega))
    · intro h j hge hlt
      exact (evalPredBool_eq_true_iff (env.pushBVar (BitVec.ofNat 64 j)) body).mpr
        (h j hge (by omega))
  | .existsR lo hi body => by
    unfold evalPredBool evalPred
    dsimp only
    rw [existsRangeBool_eq_true_iff]
    constructor
    · intro ⟨j, hge, hlt, hj⟩
      exact ⟨j, hge, by omega,
        (evalPredBool_eq_true_iff (env.pushBVar (BitVec.ofNat 64 j)) body).mp hj⟩
    · intro ⟨j, hge, hlt, hj⟩
      exact ⟨j, hge, by omega,
        (evalPredBool_eq_true_iff (env.pushBVar (BitVec.ofNat 64 j)) body).mpr hj⟩
  | .letIn val body => by
    unfold evalPredBool evalPred
    exact evalPredBool_eq_true_iff (env.pushBVar (evalExpr env val)) body

/-- Equivalence theorem connecting `evalPredsBool` and universal quantification over a predicate list. -/
theorem evalPredsBool_eq_true_iff (env : EvalEnv) (ps : List WPred) :
    evalPredsBool env ps = true ↔ ∀ p ∈ ps, evalPred env p := by
  unfold evalPredsBool
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact (evalPredBool_eq_true_iff env p).mp (h p hp)
  · intro h p hp
    exact (evalPredBool_eq_true_iff env p).mpr (h p hp)

/-! ## Pure Specification Semantics -/

/-- Canonical input size `n` for cost/budget evaluation of a pure specification:
    maximum length across ALL input arrays (`1` when there are no input arrays).
    The explicit singleton branch ensures `pureInputSize [a] = a.length` definitionally,
    preserving single-array equivalence while evaluating multi-array specs across every array. -/
def pureInputSize (arrays : List (List U64)) : Nat :=
  match arrays with
  | []        => 1
  | [a]       => a.length
  | a :: rest => rest.foldl (fun acc x => max acc x.length) a.length

/-- Canonical `[lo, hi]` input size range for budget admissibility of a pure specification,
    spanning the maximum array-length envelope across ALL declared `arrayBounds`. -/
def pureSizeRange (d : PureSpecDef) : Nat × Nat :=
  match d.arrayBounds with
  | []        => (1, 1)
  | [b]       => (b.minLen, b.maxLen)
  | b :: rest =>
    (rest.foldl (fun acc x => max acc x.minLen) b.minLen,
     rest.foldl (fun acc x => max acc x.maxLen) b.maxLen)

@[simp] theorem pureInputSize_nil : pureInputSize [] = 1 := rfl

@[simp] theorem pureInputSize_singleton (a : List U64) : pureInputSize [a] = a.length := rfl

theorem pureInputSize_eq_foldl (arrays : List (List U64)) (hne : arrays ≠ []) :
    pureInputSize arrays = arrays.foldl (fun acc a => max acc a.length) 0 := by
  cases arrays with
  | nil => exact absurd rfl hne
  | cons a rest =>
    cases rest with
    | nil => simp [pureInputSize]
    | cons b rest' => simp [pureInputSize]

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f rest _)
    | tail _ hmem => exact ih _ hmem

private theorem foldl_max_mono {α β : Type} (f : α → Nat) (g : β → Nat)
    (xs : List α) (ys : List β) (initA initB : Nat)
    (hinit : initA ≤ initB) (hlen : xs.length = ys.length)
    (hpoint : ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
      f (xs[i]'hx) ≤ g (ys[i]'hy)) :
    xs.foldl (fun acc x => max acc (f x)) initA ≤
    ys.foldl (fun acc y => max acc (g y)) initB := by
  induction xs generalizing ys initA initB with
  | nil =>
    cases ys with
    | nil => exact hinit
    | cons _ _ => simp at hlen
  | cons x xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      simp only [List.foldl_cons]
      have h0 := hpoint 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      exact ih ys' (max initA (f x)) (max initB (g y)) (by omega) (by simpa using hlen)
        (fun i hx hy => hpoint (i + 1) (by simp; omega) (by simp; omega))

theorem pureInputSize_ge_mem {arrays : List (List U64)} {a : List U64} (h : a ∈ arrays) :
    a.length ≤ pureInputSize arrays := by
  have hne : arrays ≠ [] := by intro heq; subst heq; cases h
  rw [pureInputSize_eq_foldl arrays hne]
  exact foldl_max_ge_mem List.length arrays 0 h

/-- Admissible input domain for an open-world pure specification. -/
def pureDomain (d : PureSpecDef) (inp : PureInput) : Prop :=
  d.outWords ≥ 1 ∧
  d.outWords ≤ MAX_ARRAY_LEN ∧
  (d.outIsArray = false → d.outWords = 1) ∧
  d.arrayBounds.length + d.scalarCount ≤ 5 ∧
  inp.arrays.length = d.arrayBounds.length ∧
  inp.scalars.length = d.scalarCount ∧
  (∀ (i : Nat) (h : i < d.arrayBounds.length) (ha : i < inp.arrays.length),
    let b := d.arrayBounds[i]'h
    let a := inp.arrays[i]'ha
    1 ≤ b.minLen ∧ b.minLen ≤ a.length ∧ a.length ≤ b.maxLen ∧ b.maxLen ≤ MAX_ARRAY_LEN) ∧
  (inp.arrays.map List.length).sum ≤ MAX_ARRAY_LEN ∧
  ∀ p ∈ d.requires, evalPred (EvalEnv.ofPure inp []) p

/-- Postcondition satisfaction for a pure specification output word list. -/
def denotePureEnsures (d : PureSpecDef) (inp : PureInput) (out : List U64) : Prop :=
  out.length = d.outWords ∧ ∀ p ∈ d.ensures, evalPred (EvalEnv.ofPure inp out) p

/-- Full input-output validity relation for an open-world pure specification (including tie policy). -/
def denotePureValid (d : PureSpecDef) (inp : PureInput) (out : List U64) : Prop :=
  match d.tie with
  | .any =>
    denotePureEnsures d inp out
  | .smallest =>
    d.outWords = 1 ∧ denotePureEnsures d inp out ∧
    ∀ v : U64, v.toNat < (out.headD 0#64).toNat → ¬ denotePureEnsures d inp [v]
  | .largest =>
    d.outWords = 1 ∧ denotePureEnsures d inp out ∧
    ∀ v : U64, (out.headD 0#64).toNat < v.toNat → ¬ denotePureEnsures d inp [v]

/-- Any valid pure output satisfies `denotePureEnsures` regardless of `TiePolicy`. -/
theorem denotePureValid_implies_ensures {d : PureSpecDef} {inp : PureInput} {out : List U64}
    (hv : denotePureValid d inp out) : denotePureEnsures d inp out := by
  unfold denotePureValid at hv
  cases htie : d.tie with
  | any => rw [htie] at hv; exact hv
  | smallest => rw [htie] at hv; exact hv.2.1
  | largest => rw [htie] at hv; exact hv.2.1

/-! ## Stateful Machine Semantics -/

/-- Total flattened `U64` word count of a machine's state storage. -/
def machineStateLen (d : MachineSpecDef) : Nat :=
  (d.fields.map (·.wordCount)).sum

/-- Apply one `StateUpdate` against current state `curSt` while preserving `oldSt`. -/
def applySingleUpdate (fields : List StateFieldSpec) (oldSt curSt : List U64)
    (scalars bvars : List U64) (u : StateUpdate) : List U64 :=
  let env := EvalEnv.ofMachine fields curSt oldSt scalars bvars
  let idx := (evalExpr env u.elemIdx).toNat
  let val := evalExpr env u.value
  match fields[u.fieldIdx]? with
  | none   => curSt
  | some f =>
    if idx < f.wordCount then
      curSt.set (fieldOffset fields u.fieldIdx + idx) val
    else
      curSt

/-- Sequentially apply a handler's `StateUpdate` list against current state while keeping `oldState := preSt`. -/
def applyUpdates (fields : List StateFieldSpec) (preSt : List U64)
    (scalars bvars : List U64) (updates : List StateUpdate) : List U64 :=
  updates.foldl (fun cur u => applySingleUpdate fields preSt cur scalars bvars u) preSt

theorem applySingleUpdate_length (fields : List StateFieldSpec) (oldSt curSt : List U64)
    (scalars bvars : List U64) (u : StateUpdate) :
    (applySingleUpdate fields oldSt curSt scalars bvars u).length = curSt.length := by
  unfold applySingleUpdate
  dsimp only
  split
  · rfl
  · split
    · exact List.length_set
    · rfl

theorem applyUpdates_length (fields : List StateFieldSpec) (preSt : List U64)
    (scalars bvars : List U64) (updates : List StateUpdate) :
    (applyUpdates fields preSt scalars bvars updates).length = preSt.length := by
  unfold applyUpdates
  suffices ∀ (us : List StateUpdate) (cur : List U64),
      (us.foldl (fun c u => applySingleUpdate fields preSt c scalars bvars u) cur).length = cur.length by
    exact this updates preSt
  intro us
  induction us with
  | nil => intro cur; rfl
  | cons u rest ih =>
    intro cur
    simp only [List.foldl_cons]
    rw [ih, applySingleUpdate_length]

/-- Evaluate one `EmitDef` against `(postSt, preSt)`, padding missing arguments with `0#64`. -/
def evalEmit (env : EvalEnv) (e : EmitDef) : EffectRecord :=
  let vals := e.args.map (evalExpr env)
  { tag  := BitVec.ofNat 64 e.tag
    arg0 := vals.getD 0 0#64
    arg1 := vals.getD 1 0#64
    arg2 := vals.getD 2 0#64 }

/-- Evaluate a handler's ordered `EmitDef` list against `(curState := postSt, oldState := preSt)`. -/
def evalEmits (fields : List StateFieldSpec) (postSt preSt : List U64)
    (scalars bvars : List U64) (emits : List EmitDef) : List EffectRecord :=
  let env := EvalEnv.ofMachine fields postSt preSt scalars bvars
  emits.map (evalEmit env)

@[simp]
theorem evalEmits_length (fields : List StateFieldSpec) (postSt preSt : List U64)
    (scalars bvars : List U64) (emits : List EmitDef) :
    (evalEmits fields postSt preSt scalars bvars emits).length = emits.length := by
  simp [evalEmits]

/-- Canonical atomic rejection output: `status = 1`, `reply = 0`, unchanged state, zero effects. -/
def machineReject (st : List U64) : MachineOutput :=
  { status := 1#64, reply := 0#64, postState := st, effects := [] }

/-- Admissible pre-state domain for a stateful machine specification. -/
def machineDomain (d : MachineSpecDef) (st : List U64) : Prop :=
  st.length = machineStateLen d ∧
  machineStateLen d ≤ MAX_ARRAY_LEN ∧
  d.maxEffects ≤ MAX_EFFECTS ∧
  ∀ inv ∈ d.invariants, evalPred (EvalEnv.ofMachine d.fields st st [] []) inv

/-- Candidate `k : Nat` lies in `[pk.lo, pk.hi)` and satisfies `pk.pred`. -/
def pickPredHolds (env : EvalEnv) (pk : PickDef) (k : Nat) : Prop :=
  (evalExpr env pk.lo).toNat ≤ k ∧
  k < (evalExpr env pk.hi).toNat ∧
  evalPred (env.pushBVar (BitVec.ofNat 64 k)) pk.pred

/-- Candidate `v : U64` satisfies `pk` together with `pk.tie`. -/
def validPick (env : EvalEnv) (pk : PickDef) (v : U64) : Prop :=
  pickPredHolds env pk v.toNat ∧
  match pk.tie with
  | .any      => True
  | .smallest => ∀ k : Nat, k < v.toNat → ¬ pickPredHolds env pk k
  | .largest  => ∀ k : Nat, v.toNat < k → ¬ pickPredHolds env pk k

/-- Look up the first handler matching `cmdId`. -/
def lookupHandler (handlers : List HandlerDef) (cmdId : Nat) : Option HandlerDef :=
  handlers.find? (fun h => h.cmdId == cmdId)

/-- Single-step transition validity relation for one machine handler `h`. -/
def denoteHandlerStep (d : MachineSpecDef) (h : HandlerDef) (st : List U64)
    (a0 a1 a2 : U64) (out : MachineOutput) : Prop :=
  let args := [a0, a1, a2]
  let env0 := EvalEnv.ofMachine d.fields st st args []
  match h.pick with
  | none =>
    let canAccept :=
      (∀ p ∈ h.requires, evalPred env0 p) ∧
      (∀ p ∈ h.postReqs, evalPred env0 p) ∧
      h.emits.length ≤ d.maxEffects
    (canAccept ∧
      let postSt := applyUpdates d.fields st args [] h.updates
      out.status = 0#64 ∧
      out.postState = postSt ∧
      out.effects = evalEmits d.fields postSt st args [] h.emits ∧
      out.reply = evalExpr (EvalEnv.ofMachine d.fields postSt st args []) h.reply) ∨
    (¬ canAccept ∧ out = machineReject st)
  | some pk =>
    let canAccept :=
      (∀ p ∈ h.requires, evalPred env0 p) ∧
      h.emits.length ≤ d.maxEffects ∧
      ∃ v : U64, validPick env0 pk v ∧ ∀ p ∈ h.postReqs, evalPred (env0.pushBVar v) p
    ((∀ p ∈ h.requires, evalPred env0 p) ∧
      h.emits.length ≤ d.maxEffects ∧
      ∃ v : U64,
        validPick env0 pk v ∧
        (∀ p ∈ h.postReqs, evalPred (env0.pushBVar v) p) ∧
        let postSt := applyUpdates d.fields st args [v] h.updates
        out.status = 0#64 ∧
        out.postState = postSt ∧
        out.effects = evalEmits d.fields postSt st args [v] h.emits ∧
        out.reply = evalExpr (EvalEnv.ofMachine d.fields postSt st args [v]) h.reply) ∨
    (¬ canAccept ∧ out = machineReject st)

/-- Single-step transition validity relation for a stateful machine specification. -/
def denoteMachineValid (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput) : Prop :=
  match lookupHandler d.handlers cmd.toNat with
  | some h => denoteHandlerStep d h st a0 a1 a2 out
  | none   => out = machineReject st

/-! ## Computable Deterministic Machine Evaluator & Soundness -/

/-- Find the smallest `j ∈ [cur, cur + count)` where `f (BitVec.ofNat 64 j) = true`. -/
def findFirstNat : Nat → Nat → (U64 → Bool) → Option U64
  | 0,     _,   _ => none
  | k + 1, cur, f =>
    let v := BitVec.ofNat 64 cur
    if f v then some v else findFirstNat k (cur + 1) f

/-- Find the largest `j ∈ [cur, cur + count)` where `f (BitVec.ofNat 64 j) = true`. -/
def findLastNat : Nat → Nat → (U64 → Bool) → Option U64
  | 0,     _,   _ => none
  | k + 1, cur, f =>
    let v := BitVec.ofNat 64 (cur + k)
    if f v then some v else findLastNat k cur f

/-- Computable pick resolver for a handler (checks `postReqs` cleanly for every `TiePolicy`). -/
def findPickForHandler (env : EvalEnv) (pk : PickDef) (postReqs : List WPred) : Option U64 :=
  let l := (evalExpr env pk.lo).toNat
  let h := (evalExpr env pk.hi).toNat
  match pk.tie with
  | .smallest =>
    match findFirstNat (h - l) l (fun v => evalPredBool (env.pushBVar v) pk.pred) with
    | some v => if evalPredsBool (env.pushBVar v) postReqs then some v else none
    | none   => none
  | .largest =>
    match findLastNat (h - l) l (fun v => evalPredBool (env.pushBVar v) pk.pred) with
    | some v => if evalPredsBool (env.pushBVar v) postReqs then some v else none
    | none   => none
  | .any =>
    findFirstNat (h - l) l (fun v =>
      evalPredBool (env.pushBVar v) pk.pred && evalPredsBool (env.pushBVar v) postReqs)

/-- Computable deterministic single-step evaluator for a handler. -/
def denoteHandlerDetStep (d : MachineSpecDef) (h : HandlerDef) (st : List U64)
    (a0 a1 a2 : U64) : MachineOutput :=
  let args := [a0, a1, a2]
  let env0 := EvalEnv.ofMachine d.fields st st args []
  if !evalPredsBool env0 h.requires || !(h.emits.length ≤ d.maxEffects) then
    machineReject st
  else
    match h.pick with
    | none =>
      if evalPredsBool env0 h.postReqs then
        let postSt := applyUpdates d.fields st args [] h.updates
        { status    := 0#64
          reply     := evalExpr (EvalEnv.ofMachine d.fields postSt st args []) h.reply
          postState := postSt
          effects   := evalEmits d.fields postSt st args [] h.emits }
      else
        machineReject st
    | some pk =>
      match findPickForHandler env0 pk h.postReqs with
      | some v =>
        let postSt := applyUpdates d.fields st args [v] h.updates
        { status    := 0#64
          reply     := evalExpr (EvalEnv.ofMachine d.fields postSt st args [v]) h.reply
          postState := postSt
          effects   := evalEmits d.fields postSt st args [v] h.emits }
      | none =>
        machineReject st

/-- Computable deterministic single-step evaluator for a stateful machine. -/
def denoteMachineDetStep (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) : MachineOutput :=
  match lookupHandler d.handlers cmd.toNat with
  | some h => denoteHandlerDetStep d h st a0 a1 a2
  | none   => machineReject st

private theorem findFirstNat_some {count cur : Nat} {f : U64 → Bool} {v : U64}
    (hbound : cur + count ≤ 2 ^ 64)
    (h : findFirstNat count cur f = some v) :
    cur ≤ v.toNat ∧ v.toNat < cur + count ∧ f v = true ∧
    ∀ j : Nat, cur ≤ j → j < v.toNat → f (BitVec.ofNat 64 j) = false := by
  induction count generalizing cur with
  | zero => cases h
  | succ k ih =>
    unfold findFirstNat at h
    dsimp only at h
    cases hf : f (BitVec.ofNat 64 cur) with
    | true =>
      simp only [hf, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hto : (BitVec.ofNat 64 cur).toNat = cur := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, hf, fun j hge hlt => by omega⟩
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3, h4⟩ := ih (by omega) h
      refine ⟨by omega, by omega, h3, fun j hge hlt => ?_⟩
      by_cases heq : j = cur
      · subst heq; exact hf
      · exact h4 j (by omega) hlt

private theorem findFirstNat_none {count cur : Nat} {f : U64 → Bool}
    (h : findFirstNat count cur f = none) :
    ∀ j : Nat, cur ≤ j → j < cur + count → f (BitVec.ofNat 64 j) = false := by
  induction count generalizing cur with
  | zero => intro j hge hlt; omega
  | succ k ih =>
    unfold findFirstNat at h
    dsimp only at h
    cases hf : f (BitVec.ofNat 64 cur) with
    | true => simp [hf] at h
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      intro j hge hlt
      by_cases heq : j = cur
      · subst heq; exact hf
      · exact ih h j (by omega) (by omega)

private theorem findLastNat_some {count cur : Nat} {f : U64 → Bool} {v : U64}
    (hbound : cur + count ≤ 2 ^ 64)
    (h : findLastNat count cur f = some v) :
    cur ≤ v.toNat ∧ v.toNat < cur + count ∧ f v = true ∧
    ∀ j : Nat, v.toNat < j → j < cur + count → f (BitVec.ofNat 64 j) = false := by
  induction count with
  | zero => cases h
  | succ k ih =>
    unfold findLastNat at h
    dsimp only at h
    cases hf : f (BitVec.ofNat 64 (cur + k)) with
    | true =>
      simp only [hf, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hto : (BitVec.ofNat 64 (cur + k)).toNat = cur + k := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by omega, by omega, hf, fun j hgt hlt => by omega⟩
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3, h4⟩ := ih (by omega) h
      refine ⟨h1, by omega, h3, fun j hgt hlt => ?_⟩
      by_cases heq : j = cur + k
      · subst heq; exact hf
      · exact h4 j hgt (by omega)

private theorem findLastNat_none {count cur : Nat} {f : U64 → Bool}
    (h : findLastNat count cur f = none) :
    ∀ j : Nat, cur ≤ j → j < cur + count → f (BitVec.ofNat 64 j) = false := by
  induction count with
  | zero => intro j hge hlt; omega
  | succ k ih =>
    unfold findLastNat at h
    dsimp only at h
    cases hf : f (BitVec.ofNat 64 (cur + k)) with
    | true => simp [hf] at h
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      intro j hge hlt
      by_cases heq : j = cur + k
      · subst heq; exact hf
      · exact ih h j hge (by omega)

private theorem validPick_unique_smallest {env : EvalEnv} {pk : PickDef} {v1 v2 : U64}
    (htie : pk.tie = .smallest) (h1 : validPick env pk v1) (h2 : validPick env pk v2) :
    v1 = v2 := by
  apply BitVec.eq_of_toNat_eq
  unfold validPick at h1 h2
  rw [htie] at h1 h2
  by_cases hlt1 : v1.toNat < v2.toNat
  · exact absurd h1.1 (h2.2 v1.toNat hlt1)
  · by_cases hlt2 : v2.toNat < v1.toNat
    · exact absurd h2.1 (h1.2 v2.toNat hlt2)
    · omega

private theorem validPick_unique_largest {env : EvalEnv} {pk : PickDef} {v1 v2 : U64}
    (htie : pk.tie = .largest) (h1 : validPick env pk v1) (h2 : validPick env pk v2) :
    v1 = v2 := by
  apply BitVec.eq_of_toNat_eq
  unfold validPick at h1 h2
  rw [htie] at h1 h2
  by_cases hlt1 : v1.toNat < v2.toNat
  · exact absurd h2.1 (h1.2 v2.toNat hlt1)
  · by_cases hlt2 : v2.toNat < v1.toNat
    · exact absurd h1.1 (h2.2 v1.toNat hlt2)
    · omega

private theorem findPickForHandler_some {env : EvalEnv} {pk : PickDef} {postReqs : List WPred}
    {v : U64} (h : findPickForHandler env pk postReqs = some v) :
    validPick env pk v ∧ ∀ p ∈ postReqs, evalPred (env.pushBVar v) p := by
  have hbound : (evalExpr env pk.lo).toNat + ((evalExpr env pk.hi).toNat - (evalExpr env pk.lo).toNat) ≤ 2 ^ 64 := by
    have hlo := (evalExpr env pk.lo).isLt
    have hhi := (evalExpr env pk.hi).isLt
    omega
  unfold findPickForHandler at h
  dsimp only at h
  cases htie : pk.tie with
  | smallest =>
    rw [htie] at h
    cases hf : findFirstNat ((evalExpr env pk.hi).toNat - (evalExpr env pk.lo).toNat)
        (evalExpr env pk.lo).toNat (fun v => evalPredBool (env.pushBVar v) pk.pred) with
    | none => simp [hf] at h
    | some u =>
      simp only [hf] at h
      split at h
      · next hpost =>
        simp only [Option.some.injEq] at h
        subst h
        have ⟨hge, hlt, hpred, hmin⟩ := findFirstNat_some hbound hf
        refine ⟨⟨⟨hge, by omega, ?_⟩, ?_⟩, (evalPredsBool_eq_true_iff _ _).mp hpost⟩
        · rw [BitVec.ofNat_toNat]
          exact (evalPredBool_eq_true_iff _ _).mp hpred
        · rw [htie]
          intro k hk hpk
          have hfalse := hmin k hpk.1 hk
          have htrue := (evalPredBool_eq_true_iff _ _).mpr hpk.2.2
          rw [hfalse] at htrue
          exact Bool.noConfusion htrue
      · cases h
  | largest =>
    rw [htie] at h
    cases hf : findLastNat ((evalExpr env pk.hi).toNat - (evalExpr env pk.lo).toNat)
        (evalExpr env pk.lo).toNat (fun v => evalPredBool (env.pushBVar v) pk.pred) with
    | none => simp [hf] at h
    | some u =>
      simp only [hf] at h
      split at h
      · next hpost =>
        simp only [Option.some.injEq] at h
        subst h
        have ⟨hge, hlt, hpred, hmax⟩ := findLastNat_some hbound hf
        refine ⟨⟨⟨hge, by omega, ?_⟩, ?_⟩, (evalPredsBool_eq_true_iff _ _).mp hpost⟩
        · rw [BitVec.ofNat_toNat]
          exact (evalPredBool_eq_true_iff _ _).mp hpred
        · rw [htie]
          intro k hk hpk
          have hklt : k < (evalExpr env pk.hi).toNat := hpk.2.1
          have hfalse := hmax k hk (by omega)
          have htrue := (evalPredBool_eq_true_iff _ _).mpr hpk.2.2
          rw [hfalse] at htrue
          exact Bool.noConfusion htrue
      · cases h
  | any =>
    rw [htie] at h
    dsimp only at h
    have ⟨hge, hlt, hboth, _⟩ := findFirstNat_some hbound h
    rw [Bool.and_eq_true] at hboth
    refine ⟨⟨⟨hge, by omega, ?_⟩, ?_⟩, (evalPredsBool_eq_true_iff _ _).mp hboth.2⟩
    · rw [BitVec.ofNat_toNat]
      exact (evalPredBool_eq_true_iff _ _).mp hboth.1
    · rw [htie]; trivial

private theorem findPickForHandler_none {env : EvalEnv} {pk : PickDef} {postReqs : List WPred}
    (h : findPickForHandler env pk postReqs = none) :
    ¬ ∃ v : U64, validPick env pk v ∧ ∀ p ∈ postReqs, evalPred (env.pushBVar v) p := by
  have hbound : (evalExpr env pk.lo).toNat + ((evalExpr env pk.hi).toNat - (evalExpr env pk.lo).toNat) ≤ 2 ^ 64 := by
    have hlo := (evalExpr env pk.lo).isLt
    have hhi := (evalExpr env pk.hi).isLt
    omega
  intro ⟨v, hv, hpost⟩
  unfold findPickForHandler at h
  dsimp only at h
  cases htie : pk.tie with
  | smallest =>
    rw [htie] at h
    cases hf : findFirstNat ((evalExpr env pk.hi).toNat - (evalExpr env pk.lo).toNat)
        (evalExpr env pk.lo).toNat (fun v => evalPredBool (env.pushBVar v) pk.pred) with
    | none =>
      have hnone := findFirstNat_none hf v.toNat hv.1.1 (by have := hv.1.2.1; omega)
      have htrue := (evalPredBool_eq_true_iff _ _).mpr hv.1.2.2
      rw [hnone] at htrue
      exact Bool.noConfusion htrue
    | some u =>
      simp only [hf] at h
      have ⟨hge, hlt, hpred, hmin⟩ := findFirstNat_some hbound hf
      have hu : validPick env pk u := by
        refine ⟨⟨hge, by omega, ?_⟩, ?_⟩
        · rw [BitVec.ofNat_toNat]; exact (evalPredBool_eq_true_iff _ _).mp hpred
        · rw [htie]
          intro k hk hpk
          have hfalse := hmin k hpk.1 hk
          have htrue := (evalPredBool_eq_true_iff _ _).mpr hpk.2.2
          rw [hfalse] at htrue; exact Bool.noConfusion htrue
      have heq : u = v := validPick_unique_smallest htie hu hv
      subst heq
      have hpb : evalPredsBool (env.pushBVar u) postReqs = true :=
        (evalPredsBool_eq_true_iff _ _).mpr hpost
      simp [hpb] at h
  | largest =>
    rw [htie] at h
    cases hf : findLastNat ((evalExpr env pk.hi).toNat - (evalExpr env pk.lo).toNat)
        (evalExpr env pk.lo).toNat (fun v => evalPredBool (env.pushBVar v) pk.pred) with
    | none =>
      have hnone := findLastNat_none hf v.toNat hv.1.1 (by have := hv.1.2.1; omega)
      have htrue := (evalPredBool_eq_true_iff _ _).mpr hv.1.2.2
      rw [hnone] at htrue
      exact Bool.noConfusion htrue
    | some u =>
      simp only [hf] at h
      have ⟨hge, hlt, hpred, hmax⟩ := findLastNat_some hbound hf
      have hu : validPick env pk u := by
        refine ⟨⟨hge, by omega, ?_⟩, ?_⟩
        · rw [BitVec.ofNat_toNat]; exact (evalPredBool_eq_true_iff _ _).mp hpred
        · rw [htie]
          intro k hk hpk
          have hklt : k < (evalExpr env pk.hi).toNat := hpk.2.1
          have hfalse := hmax k hk (by omega)
          have htrue := (evalPredBool_eq_true_iff _ _).mpr hpk.2.2
          rw [hfalse] at htrue; exact Bool.noConfusion htrue
      have heq : u = v := validPick_unique_largest htie hu hv
      subst heq
      have hpb : evalPredsBool (env.pushBVar u) postReqs = true :=
        (evalPredsBool_eq_true_iff _ _).mpr hpost
      simp [hpb] at h
  | any =>
    rw [htie] at h
    dsimp only at h
    have hnone := findFirstNat_none h v.toNat hv.1.1 (by have := hv.1.2.1; omega)
    have h1 := (evalPredBool_eq_true_iff _ _).mpr hv.1.2.2
    have h2 := (evalPredsBool_eq_true_iff _ _).mpr hpost
    have hvn : BitVec.ofNat 64 v.toNat = v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt v.isLt
    rw [hvn] at hnone h1
    simp [h1, h2] at hnone

/-- Soundness of computable `denoteHandlerDetStep` with respect to relational `denoteHandlerStep`. -/
theorem denoteHandlerDetStep_valid (d : MachineSpecDef) (h : HandlerDef) (st : List U64)
    (a0 a1 a2 : U64) :
    denoteHandlerStep d h st a0 a1 a2 (denoteHandlerDetStep d h st a0 a1 a2) := by
  unfold denoteHandlerStep denoteHandlerDetStep
  dsimp only
  cases hreq : evalPredsBool (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) h.requires with
  | false =>
    have hnreq : ¬ ∀ p ∈ h.requires, evalPred (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) p :=
      fun hall => Bool.noConfusion (hreq.symm.trans ((evalPredsBool_eq_true_iff _ _).mpr hall))
    cases hpk : h.pick with
    | none =>
      right
      exact ⟨fun hc => hnreq hc.1, by simp⟩
    | some pk =>
      right
      exact ⟨fun hc => hnreq hc.1, by simp⟩
  | true =>
    have hreqP : ∀ p ∈ h.requires, evalPred (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) p :=
      (evalPredsBool_eq_true_iff _ _).mp hreq
    by_cases heff : h.emits.length ≤ d.maxEffects
    · cases hpk : h.pick with
      | none =>
        cases hpost : evalPredsBool (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) h.postReqs with
        | true =>
          left
          have hpostP : ∀ p ∈ h.postReqs,
              evalPred (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) p :=
            (evalPredsBool_eq_true_iff _ _).mp hpost
          refine ⟨⟨hreqP, hpostP, heff⟩, ?_, ?_, ?_, ?_⟩ <;>
            simp [heff]
        | false =>
          right
          have hnpost : ¬ ∀ p ∈ h.postReqs,
              evalPred (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) p :=
            fun hall => Bool.noConfusion (hpost.symm.trans ((evalPredsBool_eq_true_iff _ _).mpr hall))
          exact ⟨fun hc => hnpost hc.2.1, by simp [heff]⟩
      | some pk =>
        cases hfind : findPickForHandler (EvalEnv.ofMachine d.fields st st [a0, a1, a2] []) pk h.postReqs with
        | some v =>
          left
          have ⟨hv, hpostP⟩ := findPickForHandler_some hfind
          refine ⟨hreqP, heff, v, hv, hpostP, ?_, ?_, ?_, ?_⟩ <;>
            simp [heff, hfind]
        | none =>
          right
          have hnone := findPickForHandler_none hfind
          exact ⟨fun hc => hnone hc.2.2, by simp [heff, hfind]⟩
    · cases hpk : h.pick with
      | none =>
        right
        exact ⟨fun hc => heff hc.2.2, by simp [heff]⟩
      | some pk =>
        right
        exact ⟨fun hc => heff hc.2.1, by simp [heff]⟩

/-- Soundness of computable `denoteMachineDetStep` with respect to relational `denoteMachineValid`. -/
theorem denoteMachineDetStep_valid (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) :
    denoteMachineValid d st cmd a0 a1 a2 (denoteMachineDetStep d st cmd a0 a1 a2) := by
  unfold denoteMachineValid denoteMachineDetStep
  cases lookupHandler d.handlers cmd.toNat with
  | none => rfl
  | some h => exact denoteHandlerDetStep_valid d h st a0 a1 a2

/-- A handler is deterministic when it does not use `TiePolicy.any` in `pick`. -/
def handlerIsDet (h : HandlerDef) : Bool :=
  match h.pick with
  | none    => true
  | some pk => pk.tie != .any

/-- For any deterministic handler, `denoteHandlerStep` holds iff `out = denoteHandlerDetStep ...`. -/
theorem denoteHandlerStep_iff_det (d : MachineSpecDef) (h : HandlerDef) (st : List U64)
    (a0 a1 a2 : U64) (out : MachineOutput) (hdet : handlerIsDet h = true) :
    denoteHandlerStep d h st a0 a1 a2 out ↔ out = denoteHandlerDetStep d h st a0 a1 a2 := by
  constructor
  · intro hstep
    have hdetStep := denoteHandlerDetStep_valid d h st a0 a1 a2
    generalize hdetEq : denoteHandlerDetStep d h st a0 a1 a2 = det at hdetStep ⊢
    unfold denoteHandlerStep at hstep hdetStep
    dsimp only at hstep hdetStep
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep hdetStep
      rcases hstep with ⟨hc1, hst1, hps1, hef1, hrep1⟩ | ⟨hnc1, hrej1⟩
      · rcases hdetStep with ⟨_, hst2, hps2, hef2, hrep2⟩ | ⟨hnc2, _⟩
        · cases out
          cases det
          simp only [MachineOutput.mk.injEq] at *
          exact ⟨hst1.trans hst2.symm, hrep1.trans hrep2.symm,
                 hps1.trans hps2.symm, hef1.trans hef2.symm⟩
        · exact absurd hc1 hnc2
      · rcases hdetStep with ⟨hc2, _⟩ | ⟨_, hrej2⟩
        · exact absurd hc2 hnc1
        · exact hrej1.trans hrej2.symm
    | some pk =>
      rw [hpk] at hstep hdetStep
      unfold handlerIsDet at hdet
      simp only [hpk] at hdet
      rcases hstep with ⟨hr1, he1, v1, hv1, hp1, hst1, hps1, hef1, hrep1⟩ | ⟨hnc1, hrej1⟩
      · rcases hdetStep with ⟨_, _, v2, hv2, _, hst2, hps2, hef2, hrep2⟩ | ⟨hnc2, _⟩
        · have hvEq : v1 = v2 := by
            cases htie : pk.tie with
            | any =>
              simp only [htie] at hdet
              exact Bool.noConfusion hdet
            | smallest => exact validPick_unique_smallest htie hv1 hv2
            | largest => exact validPick_unique_largest htie hv1 hv2
          subst hvEq
          cases out
          cases det
          simp only [MachineOutput.mk.injEq] at *
          exact ⟨hst1.trans hst2.symm, hrep1.trans hrep2.symm,
                 hps1.trans hps2.symm, hef1.trans hef2.symm⟩
        · exact absurd ⟨hr1, he1, v1, hv1, hp1⟩ hnc2
      · rcases hdetStep with ⟨hr2, he2, v2, hv2, hp2, _⟩ | ⟨_, hrej2⟩
        · exact absurd ⟨hr2, he2, v2, hv2, hp2⟩ hnc1
        · exact hrej1.trans hrej2.symm
  · intro heq
    rw [heq]
    exact denoteHandlerDetStep_valid d h st a0 a1 a2

/-- A machine is deterministic when every handler satisfies `handlerIsDet`. -/
def machineIsDet (d : MachineSpecDef) : Bool :=
  d.handlers.all handlerIsDet

/-- For any deterministic machine, `denoteMachineValid` holds iff `out = denoteMachineDetStep ...`. -/
theorem denoteMachineValid_iff_det (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput) (hdet : machineIsDet d = true) :
    denoteMachineValid d st cmd a0 a1 a2 out ↔ out = denoteMachineDetStep d st cmd a0 a1 a2 := by
  unfold denoteMachineValid denoteMachineDetStep
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none => rfl
  | some h =>
    have hmem : h ∈ d.handlers := List.mem_of_find?_eq_some hlu
    have hhdet : handlerIsDet h = true := List.all_eq_true.mp hdet h hmem
    exact denoteHandlerStep_iff_det d h st a0 a1 a2 out hhdet

/-! ## Multi-Machine Composition Semantics -/

/-- Total flattened `U64` word count across all children of a composition. -/
def composeStateLen (d : ComposeSpecDef) : Nat :=
  (d.children.map machineStateLen).sum

/-- Concatenated `StateFieldSpec` list across all children in declaration order. -/
def composeAllFields (d : ComposeSpecDef) : List StateFieldSpec :=
  (d.children.map (·.fields)).flatten

/-- Starting word offset of child `c` in the composite product state. -/
def childOffset (children : List MachineSpecDef) : Nat → Nat
  | 0     => 0
  | c + 1 =>
    match children with
    | []      => 0
    | m :: ms => machineStateLen m + childOffset ms c

/-- Extract child `c`'s state slice from the composite product state `st`. -/
def childSlice (d : ComposeSpecDef) (st : List U64) (c : Nat) : List U64 :=
  match d.children[c]? with
  | none   => []
  | some m => (st.drop (childOffset d.children c)).take (machineStateLen m)

/-- Replace child `c`'s state slice inside composite product state `st`. -/
def setChildSlice (d : ComposeSpecDef) (st : List U64) (c : Nat) (newSlice : List U64) : List U64 :=
  match d.children[c]? with
  | none   => st
  | some m =>
    let off := childOffset d.children c
    let len := machineStateLen m
    st.take off ++ newSlice ++ st.drop (off + len)

/-- Map up to 3 arguments through an `argMap` permutation/projection list. -/
def mapArgs3 (inArgs : List U64) (argMap : List Nat) : U64 × U64 × U64 :=
  let mapped := argMap.map (fun idx => inArgs.getD idx 0#64)
  (mapped.getD 0 0#64, mapped.getD 1 0#64, mapped.getD 2 0#64)

/-- Look up the first matching `ExposedHandler` for `cmdId`. -/
def lookupExposedHandler (hs : List ExposedHandler) (cmdId : Nat) : Option ExposedHandler :=
  hs.find? (fun h => h.cmdId == cmdId)

/-- Look up the first matching `RouteEdge` for `(srcChild, srcEffTag)`. -/
def lookupRoute (rs : List RouteEdge) (srcChild srcEffTag : Nat) : Option RouteEdge :=
  rs.find? (fun r => r.srcChild == srcChild && r.srcEffTag == srcEffTag)

/-- Look up the first matching `ExposedEffect` for `(srcChild, srcEffTag)`. -/
def lookupExposedEffect (es : List ExposedEffect) (srcChild srcEffTag : Nat) : Option ExposedEffect :=
  es.find? (fun e => e.srcChild == srcChild && e.srcEffTag == srcEffTag)

/-- Admissible product-state domain for a composition specification. -/
def composeDomain (d : ComposeSpecDef) (st : List U64) : Prop :=
  st.length = composeStateLen d ∧
  composeStateLen d ≤ MAX_ARRAY_LEN ∧
  d.maxHops ≤ MAX_HOPS_LIMIT ∧
  d.maxEffects ≤ MAX_EFFECTS ∧
  (∀ (c : Nat) (hc : c < d.children.length),
    machineDomain (d.children[c]'hc) (childSlice d st c)) ∧
  ∀ inv ∈ d.invariants, evalPred (EvalEnv.ofMachine (composeAllFields d) st st [] []) inv

/-- Drain remaining queue with zero routing fuel left (any routed edge fails). -/
def deliverQueueRelZero (d : ComposeSpecDef) :
    List (Nat × EffectRecord) → List U64 → List EffectRecord →
    Option (List U64 × List EffectRecord) → Prop
  | [], curSt, accEffs, res => res = some (curSt, accEffs)
  | (srcChild, eff) :: rest, curSt, accEffs, res =>
    match lookupRoute d.routes srcChild eff.tag.toNat with
    | some _ => res = none
    | none =>
      match lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex =>
        let extEff : EffectRecord := { eff with tag := BitVec.ofNat 64 ex.extTag }
        deliverQueueRelZero d rest curSt (accEffs ++ [extEff]) res
      | none =>
        deliverQueueRelZero d rest curSt accEffs res

/-- Process effect queue using continuation `prev` whenever a routed hop consumes 1 fuel. -/
def deliverQueueRelStep (d : ComposeSpecDef)
    (prev : List (Nat × EffectRecord) → List U64 → List EffectRecord →
      Option (List U64 × List EffectRecord) → Prop) :
    List (Nat × EffectRecord) → List U64 → List EffectRecord →
    Option (List U64 × List EffectRecord) → Prop
  | [], curSt, accEffs, res => res = some (curSt, accEffs)
  | (srcChild, eff) :: rest, curSt, accEffs, res =>
    match lookupRoute d.routes srcChild eff.tag.toNat with
    | some edge =>
      match d.children[edge.dstChild]? with
      | none => res = none
      | some child =>
        let (da0, da1, da2) := mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap
        let childSt := childSlice d curSt edge.dstChild
        ∃ childOut : MachineOutput,
          denoteMachineValid child childSt (BitVec.ofNat 64 edge.dstCmdId) da0 da1 da2 childOut ∧
          if childOut.status = 0#64 then
            let nextSt := setChildSlice d curSt edge.dstChild childOut.postState
            let nextQ := childOut.effects.map (fun e => (edge.dstChild, e)) ++ rest
            prev nextQ nextSt accEffs res
          else
            res = none
    | none =>
      match lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex =>
        let extEff : EffectRecord := { eff with tag := BitVec.ofNat 64 ex.extTag }
        deliverQueueRelStep d prev rest curSt (accEffs ++ [extEff]) res
      | none =>
        deliverQueueRelStep d prev rest curSt accEffs res

/-- Bounded depth-first effect-routing relation (structurally recursive on `(fuel, queue)`). -/
def deliverQueueRel (d : ComposeSpecDef) :
    Nat → List (Nat × EffectRecord) → List U64 → List EffectRecord →
    Option (List U64 × List EffectRecord) → Prop
  | 0        => deliverQueueRelZero d
  | fuel + 1 => deliverQueueRelStep d (deliverQueueRel d fuel)

/-- Single-step transition validity relation for a composition specification. -/
def denoteComposeValid (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput) : Prop :=
  match lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none => out = machineReject st
  | some eh =>
    match d.children[eh.dstChild]? with
    | none => out = machineReject st
    | some child =>
      let (da0, da1, da2) := mapArgs3 [a0, a1, a2] eh.argMap
      let childSt := childSlice d st eh.dstChild
      ∃ initOut : MachineOutput,
        denoteMachineValid child childSt (BitVec.ofNat 64 eh.dstCmdId) da0 da1 da2 initOut ∧
        if initOut.status = 0#64 then
          let midSt := setChildSlice d st eh.dstChild initOut.postState
          let initQ := initOut.effects.map (fun e => (eh.dstChild, e))
          ∃ qRes : Option (List U64 × List EffectRecord),
            deliverQueueRel d d.maxHops initQ midSt [] qRes ∧
            match qRes with
            | some (finalSt, extEffs) =>
              if extEffs.length ≤ d.maxEffects then
                out = { status    := 0#64
                        reply     := initOut.reply
                        postState := finalSt
                        effects   := extEffs }
              else
                out = machineReject st
            | none =>
              out = machineReject st
        else
          out = machineReject st

/-- Computable drain of remaining queue with zero routing fuel left. -/
def deliverQueueDetZero (d : ComposeSpecDef) :
    List (Nat × EffectRecord) → List U64 → List EffectRecord →
    Option (List U64 × List EffectRecord)
  | [], curSt, accEffs => some (curSt, accEffs)
  | (srcChild, eff) :: rest, curSt, accEffs =>
    match lookupRoute d.routes srcChild eff.tag.toNat with
    | some _ => none
    | none =>
      match lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex =>
        let extEff : EffectRecord := { eff with tag := BitVec.ofNat 64 ex.extTag }
        deliverQueueDetZero d rest curSt (accEffs ++ [extEff])
      | none =>
        deliverQueueDetZero d rest curSt accEffs

/-- Computable queue processing using continuation `prev` for routed hops. -/
def deliverQueueDetStep (d : ComposeSpecDef)
    (prev : List (Nat × EffectRecord) → List U64 → List EffectRecord →
      Option (List U64 × List EffectRecord)) :
    List (Nat × EffectRecord) → List U64 → List EffectRecord →
    Option (List U64 × List EffectRecord)
  | [], curSt, accEffs => some (curSt, accEffs)
  | (srcChild, eff) :: rest, curSt, accEffs =>
    match lookupRoute d.routes srcChild eff.tag.toNat with
    | some edge =>
      match d.children[edge.dstChild]? with
      | none => none
      | some child =>
        let (da0, da1, da2) := mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap
        let childSt := childSlice d curSt edge.dstChild
        let childOut := denoteMachineDetStep child childSt (BitVec.ofNat 64 edge.dstCmdId) da0 da1 da2
        if childOut.status == 0#64 then
          let nextSt := setChildSlice d curSt edge.dstChild childOut.postState
          let nextQ := childOut.effects.map (fun e => (edge.dstChild, e)) ++ rest
          prev nextQ nextSt accEffs
        else
          none
    | none =>
      match lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex =>
        let extEff : EffectRecord := { eff with tag := BitVec.ofNat 64 ex.extTag }
        deliverQueueDetStep d prev rest curSt (accEffs ++ [extEff])
      | none =>
        deliverQueueDetStep d prev rest curSt accEffs

/-- Computable deterministic bounded depth-first effect-routing evaluator. -/
def deliverQueueDet (d : ComposeSpecDef) :
    Nat → List (Nat × EffectRecord) → List U64 → List EffectRecord →
    Option (List U64 × List EffectRecord)
  | 0        => deliverQueueDetZero d
  | fuel + 1 => deliverQueueDetStep d (deliverQueueDet d fuel)

/-- Computable deterministic single-step evaluator for a composition specification. -/
def denoteComposeDetStep (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) : MachineOutput :=
  match lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none => machineReject st
  | some eh =>
    match d.children[eh.dstChild]? with
    | none => machineReject st
    | some child =>
      let (da0, da1, da2) := mapArgs3 [a0, a1, a2] eh.argMap
      let childSt := childSlice d st eh.dstChild
      let initOut := denoteMachineDetStep child childSt (BitVec.ofNat 64 eh.dstCmdId) da0 da1 da2
      if initOut.status == 0#64 then
        let midSt := setChildSlice d st eh.dstChild initOut.postState
        let initQ := initOut.effects.map (fun e => (eh.dstChild, e))
        match deliverQueueDet d d.maxHops initQ midSt [] with
        | some (finalSt, extEffs) =>
          if extEffs.length ≤ d.maxEffects then
            { status    := 0#64
              reply     := initOut.reply
              postState := finalSt
              effects   := extEffs }
          else
            machineReject st
        | none =>
          machineReject st
      else
        machineReject st

private theorem deliverQueueDetZero_valid (d : ComposeSpecDef) :
    ∀ (q : List (Nat × EffectRecord)) (curSt : List U64) (accEffs : List EffectRecord),
      deliverQueueRelZero d q curSt accEffs (deliverQueueDetZero d q curSt accEffs) := by
  intro q
  induction q with
  | nil => intro curSt accEffs; rfl
  | cons item rest ih =>
    intro curSt accEffs
    rcases item with ⟨srcChild, eff⟩
    unfold deliverQueueRelZero deliverQueueDetZero
    cases hr : lookupRoute d.routes srcChild eff.tag.toNat with
    | some _ => rfl
    | none =>
      cases he : lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex => exact ih curSt (accEffs ++ [{ eff with tag := BitVec.ofNat 64 ex.extTag }])
      | none    => exact ih curSt accEffs

private theorem deliverQueueDetStep_valid (d : ComposeSpecDef)
    (prevRel : List (Nat × EffectRecord) → List U64 → List EffectRecord →
      Option (List U64 × List EffectRecord) → Prop)
    (prevDet : List (Nat × EffectRecord) → List U64 → List EffectRecord →
      Option (List U64 × List EffectRecord))
    (hprev : ∀ q curSt accEffs, prevRel q curSt accEffs (prevDet q curSt accEffs)) :
    ∀ (q : List (Nat × EffectRecord)) (curSt : List U64) (accEffs : List EffectRecord),
      deliverQueueRelStep d prevRel q curSt accEffs (deliverQueueDetStep d prevDet q curSt accEffs) := by
  intro q
  induction q with
  | nil => intro curSt accEffs; rfl
  | cons item rest ih =>
    intro curSt accEffs
    rcases item with ⟨srcChild, eff⟩
    unfold deliverQueueRelStep deliverQueueDetStep
    cases hr : lookupRoute d.routes srcChild eff.tag.toNat with
    | some edge =>
      dsimp only
      cases hc : d.children[edge.dstChild]? with
      | none => rfl
      | some child =>
        dsimp only
        refine ⟨denoteMachineDetStep child (childSlice d curSt edge.dstChild)
            (BitVec.ofNat 64 edge.dstCmdId)
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2,
          denoteMachineDetStep_valid _ _ _ _ _ _, ?_⟩
        by_cases hok : (denoteMachineDetStep child (childSlice d curSt edge.dstChild)
            (BitVec.ofNat 64 edge.dstCmdId)
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2).status = 0#64
        · simp only [hok, ↓reduceIte, beq_self_eq_true]
          exact hprev _ _ _
        · have hbeq : ((denoteMachineDetStep child (childSlice d curSt edge.dstChild)
            (BitVec.ofNat 64 edge.dstCmdId)
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
            (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2).status == 0#64) = false :=
            beq_false_of_ne hok
          simp only [hok, ↓reduceIte, hbeq, Bool.false_eq_true]
    | none =>
      dsimp only
      cases he : lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex => dsimp only; exact ih curSt (accEffs ++ [{ eff with tag := BitVec.ofNat 64 ex.extTag }])
      | none    => dsimp only; exact ih curSt accEffs

private theorem deliverQueueDet_valid (d : ComposeSpecDef) (fuel : Nat) :
    ∀ (q : List (Nat × EffectRecord)) (curSt : List U64) (accEffs : List EffectRecord),
      deliverQueueRel d fuel q curSt accEffs (deliverQueueDet d fuel q curSt accEffs) := by
  induction fuel with
  | zero => exact deliverQueueDetZero_valid d
  | succ fuel' ihFuel => exact deliverQueueDetStep_valid d _ _ ihFuel

/-- Soundness of computable `denoteComposeDetStep` with respect to relational `denoteComposeValid`. -/
theorem denoteComposeDetStep_valid (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) :
    denoteComposeValid d st cmd a0 a1 a2 (denoteComposeDetStep d st cmd a0 a1 a2) := by
  unfold denoteComposeValid denoteComposeDetStep
  cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none => rfl
  | some eh =>
    dsimp only
    cases hc : d.children[eh.dstChild]? with
    | none => rfl
    | some child =>
      dsimp only
      refine ⟨denoteMachineDetStep child (childSlice d st eh.dstChild)
          (BitVec.ofNat 64 eh.dstCmdId)
          (mapArgs3 [a0, a1, a2] eh.argMap).1
          (mapArgs3 [a0, a1, a2] eh.argMap).2.1
          (mapArgs3 [a0, a1, a2] eh.argMap).2.2,
        denoteMachineDetStep_valid _ _ _ _ _ _, ?_⟩
      by_cases hok : (denoteMachineDetStep child (childSlice d st eh.dstChild)
          (BitVec.ofNat 64 eh.dstCmdId)
          (mapArgs3 [a0, a1, a2] eh.argMap).1
          (mapArgs3 [a0, a1, a2] eh.argMap).2.1
          (mapArgs3 [a0, a1, a2] eh.argMap).2.2).status = 0#64
      · simp only [hok, ↓reduceIte, beq_self_eq_true]
        refine ⟨deliverQueueDet d d.maxHops _ _ [], deliverQueueDet_valid d d.maxHops _ _ [], ?_⟩
        cases hq : deliverQueueDet d d.maxHops
            ((denoteMachineDetStep child (childSlice d st eh.dstChild)
              (BitVec.ofNat 64 eh.dstCmdId)
              (mapArgs3 [a0, a1, a2] eh.argMap).1
              (mapArgs3 [a0, a1, a2] eh.argMap).2.1
              (mapArgs3 [a0, a1, a2] eh.argMap).2.2).effects.map (fun e => (eh.dstChild, e)))
            (setChildSlice d st eh.dstChild
              (denoteMachineDetStep child (childSlice d st eh.dstChild)
                (BitVec.ofNat 64 eh.dstCmdId)
                (mapArgs3 [a0, a1, a2] eh.argMap).1
                (mapArgs3 [a0, a1, a2] eh.argMap).2.1
                (mapArgs3 [a0, a1, a2] eh.argMap).2.2).postState) [] with
        | none => rfl
        | some pair =>
          rcases pair with ⟨finalSt, extEffs⟩
          dsimp only
          by_cases hlen : extEffs.length ≤ d.maxEffects
          · simp [hlen]
          · simp [hlen]
      · have hbeq : ((denoteMachineDetStep child (childSlice d st eh.dstChild)
          (BitVec.ofNat 64 eh.dstCmdId)
          (mapArgs3 [a0, a1, a2] eh.argMap).1
          (mapArgs3 [a0, a1, a2] eh.argMap).2.1
          (mapArgs3 [a0, a1, a2] eh.argMap).2.2).status == 0#64) = false :=
          beq_false_of_ne hok
        simp only [hok, ↓reduceIte, hbeq, Bool.false_eq_true]

/-- A composition is deterministic when every child machine satisfies `machineIsDet`. -/
def composeIsDet (d : ComposeSpecDef) : Bool :=
  d.children.all machineIsDet

private theorem deliverQueueRelZero_iff_det (d : ComposeSpecDef) :
    ∀ (q : List (Nat × EffectRecord)) (curSt : List U64) (accEffs : List EffectRecord)
      (res : Option (List U64 × List EffectRecord)),
      deliverQueueRelZero d q curSt accEffs res ↔
        res = deliverQueueDetZero d q curSt accEffs := by
  intro q
  induction q with
  | nil => intro curSt accEffs res; rfl
  | cons item rest ih =>
    intro curSt accEffs res
    rcases item with ⟨srcChild, eff⟩
    unfold deliverQueueRelZero deliverQueueDetZero
    cases hr : lookupRoute d.routes srcChild eff.tag.toNat with
    | some _ => rfl
    | none =>
      cases he : lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex => exact ih curSt (accEffs ++ [{ eff with tag := BitVec.ofNat 64 ex.extTag }]) res
      | none    => exact ih curSt accEffs res

private theorem deliverQueueRelStep_iff_det (d : ComposeSpecDef) (hdet : composeIsDet d = true)
    (prevRel : List (Nat × EffectRecord) → List U64 → List EffectRecord →
      Option (List U64 × List EffectRecord) → Prop)
    (prevDet : List (Nat × EffectRecord) → List U64 → List EffectRecord →
      Option (List U64 × List EffectRecord))
    (hprev : ∀ q curSt accEffs res, prevRel q curSt accEffs res ↔ res = prevDet q curSt accEffs) :
    ∀ (q : List (Nat × EffectRecord)) (curSt : List U64) (accEffs : List EffectRecord)
      (res : Option (List U64 × List EffectRecord)),
      deliverQueueRelStep d prevRel q curSt accEffs res ↔
        res = deliverQueueDetStep d prevDet q curSt accEffs := by
  intro q
  induction q with
  | nil => intro curSt accEffs res; rfl
  | cons item rest ih =>
    intro curSt accEffs res
    rcases item with ⟨srcChild, eff⟩
    unfold deliverQueueRelStep deliverQueueDetStep
    cases hr : lookupRoute d.routes srcChild eff.tag.toNat with
    | some edge =>
      dsimp only
      cases hc : d.children[edge.dstChild]? with
      | none => rfl
      | some child =>
        dsimp only
        have hcmem : child ∈ d.children := List.mem_of_getElem? hc
        have hcdet : machineIsDet child = true := List.all_eq_true.mp hdet child hcmem
        constructor
        · intro ⟨childOut, hvalid, hcont⟩
          have heq : childOut = denoteMachineDetStep child (childSlice d curSt edge.dstChild)
              (BitVec.ofNat 64 edge.dstCmdId)
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2 :=
            (denoteMachineValid_iff_det _ _ _ _ _ _ _ hcdet).mp hvalid
          rw [← heq]
          by_cases hok : childOut.status = 0#64
          · simp only [hok, ↓reduceIte, beq_self_eq_true] at hcont ⊢
            exact (hprev _ _ _ res).mp hcont
          · have hbeq : (childOut.status == 0#64) = false := beq_false_of_ne hok
            simp only [hok, ↓reduceIte, hbeq, Bool.false_eq_true] at hcont ⊢
            exact hcont
        · intro hres
          rw [hres]
          refine ⟨denoteMachineDetStep child (childSlice d curSt edge.dstChild)
              (BitVec.ofNat 64 edge.dstCmdId)
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2,
            denoteMachineDetStep_valid _ _ _ _ _ _, ?_⟩
          by_cases hok : (denoteMachineDetStep child (childSlice d curSt edge.dstChild)
              (BitVec.ofNat 64 edge.dstCmdId)
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2).status = 0#64
          · simp only [hok, ↓reduceIte, beq_self_eq_true]
            exact (hprev _ _ _ _).mpr rfl
          · have hbeq : ((denoteMachineDetStep child (childSlice d curSt edge.dstChild)
              (BitVec.ofNat 64 edge.dstCmdId)
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.1
              (mapArgs3 [eff.arg0, eff.arg1, eff.arg2] edge.argMap).2.2).status == 0#64) = false :=
              beq_false_of_ne hok
            simp only [hok, ↓reduceIte, hbeq, Bool.false_eq_true]
    | none =>
      dsimp only
      cases he : lookupExposedEffect d.exposedEffects srcChild eff.tag.toNat with
      | some ex => dsimp only; exact ih curSt (accEffs ++ [{ eff with tag := BitVec.ofNat 64 ex.extTag }]) res
      | none    => dsimp only; exact ih curSt accEffs res

private theorem deliverQueueRel_iff_det (d : ComposeSpecDef) (hdet : composeIsDet d = true)
    (fuel : Nat) :
    ∀ (q : List (Nat × EffectRecord)) (curSt : List U64) (accEffs : List EffectRecord)
      (res : Option (List U64 × List EffectRecord)),
      deliverQueueRel d fuel q curSt accEffs res ↔
        res = deliverQueueDet d fuel q curSt accEffs := by
  induction fuel with
  | zero => exact deliverQueueRelZero_iff_det d
  | succ fuel' ihFuel => exact deliverQueueRelStep_iff_det d hdet _ _ ihFuel

/-- For any deterministic composition, `denoteComposeValid` holds iff `out = denoteComposeDetStep ...`. -/
theorem denoteComposeValid_iff_det (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput) (hdet : composeIsDet d = true) :
    denoteComposeValid d st cmd a0 a1 a2 out ↔ out = denoteComposeDetStep d st cmd a0 a1 a2 := by
  constructor
  · intro hvalid
    unfold denoteComposeValid at hvalid
    unfold denoteComposeDetStep
    cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
    | none => simpa [heh] using hvalid
    | some eh =>
      simp only [heh] at hvalid ⊢
      cases hc : d.children[eh.dstChild]? with
      | none => simpa [hc] using hvalid
      | some child =>
        simp only [hc] at hvalid ⊢
        have hcmem : child ∈ d.children := List.mem_of_getElem? hc
        have hcdet : machineIsDet child = true := List.all_eq_true.mp hdet child hcmem
        obtain ⟨initOut, hinit, hcont⟩ := hvalid
        have hinitEq : initOut = denoteMachineDetStep child (childSlice d st eh.dstChild)
            (BitVec.ofNat 64 eh.dstCmdId) (mapArgs3 [a0, a1, a2] eh.argMap).1
            (mapArgs3 [a0, a1, a2] eh.argMap).2.1 (mapArgs3 [a0, a1, a2] eh.argMap).2.2 :=
          (denoteMachineValid_iff_det _ _ _ _ _ _ _ hcdet).mp hinit
        rw [← hinitEq]
        by_cases hok : initOut.status = 0#64
        · simp only [hok, ↓reduceIte, beq_self_eq_true] at hcont ⊢
          obtain ⟨qRes, hqrel, hout⟩ := hcont
          have hqeq := (deliverQueueRel_iff_det d hdet d.maxHops _ _ _ qRes).mp hqrel
          rw [← hqeq]
          cases qRes with
          | none => exact hout
          | some pair =>
            rcases pair with ⟨finalSt, extEffs⟩
            dsimp only at hout ⊢
            by_cases hlen : extEffs.length ≤ d.maxEffects
            · simpa [hlen] using hout
            · simpa [hlen] using hout
        · have hbeq : (initOut.status == 0#64) = false := beq_false_of_ne hok
          simp only [hok, ↓reduceIte, hbeq, Bool.false_eq_true] at hcont ⊢
          exact hcont
  · intro heq
    rw [heq]
    exact denoteComposeDetStep_valid d st cmd a0 a1 a2

/-! ## Inherent Stronger Non-Vacuity (`specNonVacuous`) -/

/-- Whether a single machine handler has any rejecting guard (`requires`, `pick`, or `postReqs`). -/
def handlerHasGuards (h : HandlerDef) : Bool :=
  !h.requires.isEmpty || h.pick.isSome || !h.postReqs.isEmpty

/-- Whether `(childIdx, cmdId)` or any routed child handler reachable within `fuel` hops has guards.
    Normalizes `cmdId` and `em.tag` via `(BitVec.ofNat 64 _).toNat` to match `denoteComposeValid`
    and `deliverQueueRelStep` verbatim. -/
def routedHasGuards (d : ComposeSpecDef) : Nat → Nat → Nat → Bool
  | 0, childIdx, cmdId =>
    match d.children[childIdx]? with
    | none => false
    | some child =>
      match lookupHandler child.handlers (BitVec.ofNat 64 cmdId).toNat with
      | none   => false
      | some h => handlerHasGuards h
  | fuel + 1, childIdx, cmdId =>
    match d.children[childIdx]? with
    | none => false
    | some child =>
      match lookupHandler child.handlers (BitVec.ofNat 64 cmdId).toNat with
      | none   => false
      | some h =>
        handlerHasGuards h ||
        h.emits.any (fun em =>
          match lookupRoute d.routes childIdx (BitVec.ofNat 64 em.tag).toNat with
          | some edge => routedHasGuards d fuel edge.dstChild edge.dstCmdId
          | none      => false)

/-- Predicate asserting that exposed handler `eh` (or a child handler reachable within `d.maxHops`)
    has at least one guard (`requires`, `pick`, or `postReqs`). -/
def composeHandlerHasGuards (d : ComposeSpecDef) (eh : ExposedHandler) : Prop :=
  routedHasGuards d d.maxHops eh.dstChild eh.dstCmdId = true

/-- Inherent constitutional non-vacuity for an open-world pure specification:
    domain is non-empty AND every admissible input admits a forbidden output of length `d.outWords`. -/
def pureSpecNonVacuous (d : PureSpecDef) : Prop :=
  (∃ inp : PureInput, pureDomain d inp) ∧
  (∀ inp : PureInput, pureDomain d inp →
    ∃ out : List U64, out.length = d.outWords ∧ ¬ denotePureValid d inp out)

/-- Inherent constitutional non-vacuity for an open-world stateful machine specification:
    handlers are non-empty, have unique in-range `cmdId`s and in-range emit tags, and every
    handler admits an accepting transition, a rejecting transition whenever guarded, and a
    well-sized forbidden output with valid status (`0#64` or `1#64`). -/
def machineSpecNonVacuous (d : MachineSpecDef) : Prop :=
  d.handlers ≠ [] ∧
  (∀ h ∈ d.handlers, h.cmdId < 2 ^ 64) ∧
  (d.handlers.map (·.cmdId)).Nodup ∧
  (∀ h ∈ d.handlers, ∀ em ∈ h.emits, em.tag < 2 ^ 64) ∧
  ∀ h ∈ d.handlers,
    (∃ st a0 a1 a2 out,
      machineDomain d st ∧
      denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
      out.status = 0#64) ∧
    ((h.requires ≠ [] ∨ h.pick.isSome ∨ h.postReqs ≠ []) →
      ∃ st a0 a1 a2 out,
        machineDomain d st ∧
        denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
        out.status = 1#64) ∧
    (∃ st a0 a1 a2 out,
      machineDomain d st ∧
      (out.status = 0#64 ∨ out.status = 1#64) ∧
      out.postState.length = machineStateLen d ∧
      out.effects.length ≤ d.maxEffects ∧
      ¬ denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out)

/-- Inherent constitutional non-vacuity for an open-world composition specification:
    exposed handlers are non-empty with unique in-range `cmdId`s, all routed IDs/tags are
    in range, the composition is deterministic (`composeIsDet d = true`), every child machine
    is itself non-vacuous, and every exposed handler admits an accepting transition, a
    rejecting transition whenever guarded (directly or via routed children), and a well-sized
    forbidden output with valid status (`0#64` or `1#64`). -/
def composeSpecNonVacuous (d : ComposeSpecDef) : Prop :=
  d.exposedHandlers ≠ [] ∧
  (∀ eh ∈ d.exposedHandlers, eh.cmdId < 2 ^ 64) ∧
  (d.exposedHandlers.map (·.cmdId)).Nodup ∧
  (∀ eh ∈ d.exposedHandlers, eh.dstCmdId < 2 ^ 64) ∧
  (∀ r ∈ d.routes, r.srcEffTag < 2 ^ 64 ∧ r.dstCmdId < 2 ^ 64) ∧
  composeIsDet d = true ∧
  (∀ c ∈ d.children, machineSpecNonVacuous c) ∧
  ∀ eh ∈ d.exposedHandlers,
    (∃ st a0 a1 a2 out,
      composeDomain d st ∧
      denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out ∧
      out.status = 0#64) ∧
    (composeHandlerHasGuards d eh →
      ∃ st a0 a1 a2 out,
        composeDomain d st ∧
        denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out ∧
        out.status = 1#64) ∧
    (∃ st a0 a1 a2 out,
      composeDomain d st ∧
      (out.status = 0#64 ∨ out.status = 1#64) ∧
      out.postState.length = composeStateLen d ∧
      out.effects.length ≤ d.maxEffects ∧
      ¬ denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out)

/-- Inherent constitutional non-vacuity obligation for any Wrela v2 specification. -/
def specNonVacuous : WrelaSpec → Prop
  | .pure d    => pureSpecNonVacuous d
  | .machine d => machineSpecNonVacuous d
  | .compose d => composeSpecNonVacuous d

/-! ## Helper Theorems for Constitutional & Non-Vacuity Proofs -/

/-- Canonical rejection trivially preserves `machineDomain d`. -/
theorem machineReject_preserves_domain (d : MachineSpecDef) (st : List U64)
    (hdom : machineDomain d st) :
    machineDomain d (machineReject st).postState :=
  hdom

/-- Canonical rejection trivially preserves `composeDomain d`. -/
theorem composeReject_preserves_domain (d : ComposeSpecDef) (st : List U64)
    (hdom : composeDomain d st) :
    composeDomain d (machineReject st).postState :=
  hdom

/-- Any valid machine transition produces status `0#64` (ok) or `1#64` (reject). -/
theorem machine_status_zero_or_one (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out) :
    out.status = 0#64 ∨ out.status = 1#64 := by
  unfold denoteMachineValid at hstep
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    rw [hlu] at hstep
    rw [hstep]
    exact Or.inr rfl
  | some h =>
    rw [hlu] at hstep
    unfold denoteHandlerStep at hstep
    dsimp only at hstep
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, hst, _⟩ | ⟨_, hrej⟩
      · exact Or.inl hst
      · rw [hrej]; exact Or.inr rfl
    | some pk =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, _, _, _, _, hst, _⟩ | ⟨_, hrej⟩
      · exact Or.inl hst
      · rw [hrej]; exact Or.inr rfl

/-- Any valid composition transition produces status `0#64` (ok) or `1#64` (reject). -/
theorem compose_status_zero_or_one (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out) :
    out.status = 0#64 ∨ out.status = 1#64 := by
  unfold denoteComposeValid at hstep
  cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    simp only [heh] at hstep
    rw [hstep]
    exact Or.inr rfl
  | some eh =>
    simp only [heh] at hstep
    cases hc : d.children[eh.dstChild]? with
    | none =>
      simp only [hc] at hstep
      rw [hstep]
      exact Or.inr rfl
    | some child =>
      simp only [hc] at hstep
      obtain ⟨initOut, _, hcont⟩ := hstep
      split at hcont
      · obtain ⟨qRes, _, hout⟩ := hcont
        cases qRes with
        | none => rw [hout]; exact Or.inr rfl
        | some pair =>
          rcases pair with ⟨finalSt, extEffs⟩
          dsimp only at hout
          split at hout
          · rw [hout]; exact Or.inl rfl
          · rw [hout]; exact Or.inr rfl
      · rw [hcont]; exact Or.inr rfl

/-- An output with `status = 2#64` never satisfies `denoteMachineValid`. -/
theorem machine_invalid_status_two (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) :
    ¬ denoteMachineValid d st cmd a0 a1 a2
      { status := 2#64, reply := 0#64, postState := st, effects := [] } := by
  intro h
  rcases machine_status_zero_or_one d st cmd a0 a1 a2 _ h with h0 | h1
  · change (2#64 : U64) = 0#64 at h0
    exact absurd h0 (by decide)
  · change (2#64 : U64) = 1#64 at h1
    exact absurd h1 (by decide)

/-- An output with `status = 2#64` never satisfies `denoteComposeValid`. -/
theorem compose_invalid_status_two (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) :
    ¬ denoteComposeValid d st cmd a0 a1 a2
      { status := 2#64, reply := 0#64, postState := st, effects := [] } := by
  intro h
  rcases compose_status_zero_or_one d st cmd a0 a1 a2 _ h with h0 | h1
  · change (2#64 : U64) = 0#64 at h0
    exact absurd h0 (by decide)
  · change (2#64 : U64) = 1#64 at h1
    exact absurd h1 (by decide)

/-- A rejection status (`1#64`) never equals an acceptance status (`0#64`). -/
theorem machineReject_ne_accept (st : List U64) :
    (machineReject st).status ≠ 0#64 := by
  change (1#64 : U64) ≠ 0#64
  decide

/-- Helper constructor for proving `specNonVacuous (.pure d)` from a domain witness and a
    pointwise forbidden-output construction. -/
theorem pureSpecNonVacuous_of_witness (d : PureSpecDef)
    (inp0 : PureInput) (hdom0 : pureDomain d inp0)
    (hbad : ∀ inp : PureInput, pureDomain d inp →
      ∃ out : List U64, out.length = d.outWords ∧ ¬ denotePureEnsures d inp out) :
    specNonVacuous (.pure d) := by
  refine ⟨⟨inp0, hdom0⟩, fun inp hdom => ?_⟩
  obtain ⟨out, hlen, hne⟩ := hbad inp hdom
  exact ⟨out, hlen, fun hv => hne (denotePureValid_implies_ensures hv)⟩

/-- Whenever a machine transition accepts (`out.status = 0#64`), canonical rejection is
    forbidden for the same pre-state and arguments (even for nondeterministic `pick`). -/
theorem machine_accept_forbids_reject (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out)
    (hok : out.status = 0#64) :
    ¬ denoteMachineValid d st cmd a0 a1 a2 (machineReject st) := by
  intro hrej
  unfold denoteMachineValid at hstep hrej
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    simp only [hlu] at hstep
    rw [hstep] at hok
    exact machineReject_ne_accept st hok
  | some h =>
    simp only [hlu] at hstep hrej
    unfold denoteHandlerStep at hstep hrej
    dsimp only at hstep hrej
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep hrej
      rcases hstep with ⟨hcan, _⟩ | ⟨_, hEq⟩
      · rcases hrej with ⟨_, hst0, _⟩ | ⟨hncan, _⟩
        · exact machineReject_ne_accept st hst0
        · exact hncan hcan
      · rw [hEq] at hok
        exact machineReject_ne_accept st hok
    | some pk =>
      rw [hpk] at hstep hrej
      rcases hstep with ⟨hreq, heff, v, hv, hpost, _⟩ | ⟨_, hEq⟩
      · rcases hrej with ⟨_, _, _, _, _, hst0, _⟩ | ⟨hncan, _⟩
        · exact machineReject_ne_accept st hst0
        · exact hncan ⟨hreq, heff, v, hv, hpost⟩
      · rw [hEq] at hok
        exact machineReject_ne_accept st hok

/-- Whenever a deterministic composition transition accepts (`out.status = 0#64`), canonical
    rejection is forbidden for the same pre-state and arguments. -/
theorem compose_accept_forbids_reject (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hdet : composeIsDet d = true)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out)
    (hok : out.status = 0#64) :
    ¬ denoteComposeValid d st cmd a0 a1 a2 (machineReject st) := by
  intro hrej
  have h1 := (denoteComposeValid_iff_det d st cmd a0 a1 a2 out hdet).mp hstep
  have h2 := (denoteComposeValid_iff_det d st cmd a0 a1 a2 (machineReject st) hdet).mp hrej
  have heq : machineReject st = out := h2.trans h1.symm
  exact machineReject_ne_accept st (by rw [heq, hok])

/-- Helper to derive the non-trivial forbidden-output obligation for any machine handler
    directly from its accepting transition witness (`machineReject st` has valid status `1#64`). -/
theorem machineHandler_forbidden_of_accept (d : MachineSpecDef) (h : HandlerDef)
    (st : List U64) (a0 a1 a2 : U64) (out : MachineOutput)
    (hdom : machineDomain d st)
    (hstep : denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out)
    (hok : out.status = 0#64) :
    ∃ st' a0' a1' a2' out',
      machineDomain d st' ∧
      (out'.status = 0#64 ∨ out'.status = 1#64) ∧
      out'.postState.length = machineStateLen d ∧
      out'.effects.length ≤ d.maxEffects ∧
      ¬ denoteMachineValid d st' (BitVec.ofNat 64 h.cmdId) a0' a1' a2' out' :=
  ⟨st, a0, a1, a2, machineReject st, hdom, Or.inr rfl, hdom.1, Nat.zero_le _,
    machine_accept_forbids_reject d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out hstep hok⟩

/-- Helper to derive the non-trivial forbidden-output obligation for any exposed composition
    handler directly from its accepting transition witness (`machineReject st` has valid status `1#64`). -/
theorem composeHandler_forbidden_of_accept (d : ComposeSpecDef) (eh : ExposedHandler)
    (st : List U64) (a0 a1 a2 : U64) (out : MachineOutput)
    (hdet : composeIsDet d = true)
    (hdom : composeDomain d st)
    (hstep : denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out)
    (hok : out.status = 0#64) :
    ∃ st' a0' a1' a2' out',
      composeDomain d st' ∧
      (out'.status = 0#64 ∨ out'.status = 1#64) ∧
      out'.postState.length = composeStateLen d ∧
      out'.effects.length ≤ d.maxEffects ∧
      ¬ denoteComposeValid d st' (BitVec.ofNat 64 eh.cmdId) a0' a1' a2' out' :=
  ⟨st, a0, a1, a2, machineReject st, hdom, Or.inr rfl, hdom.1, Nat.zero_le _,
    compose_accept_forbids_reject d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out hdet hstep hok⟩

/-- Helper to construct a valid accepting or rejecting machine witness via computable `denoteMachineDetStep`. -/
theorem machineDet_witness (d : MachineSpecDef) (st : List U64) (cmd a0 a1 a2 status : U64)
    (hdom : machineDomain d st)
    (hst : (denoteMachineDetStep d st cmd a0 a1 a2).status = status) :
    ∃ out, machineDomain d st ∧ denoteMachineValid d st cmd a0 a1 a2 out ∧ out.status = status :=
  ⟨denoteMachineDetStep d st cmd a0 a1 a2, hdom, denoteMachineDetStep_valid d st cmd a0 a1 a2, hst⟩

/-- Helper to construct a valid accepting or rejecting compose witness via computable `denoteComposeDetStep`. -/
theorem composeDet_witness (d : ComposeSpecDef) (st : List U64) (cmd a0 a1 a2 status : U64)
    (hdom : composeDomain d st)
    (hst : (denoteComposeDetStep d st cmd a0 a1 a2).status = status) :
    ∃ out, composeDomain d st ∧ denoteComposeValid d st cmd a0 a1 a2 out ∧ out.status = status :=
  ⟨denoteComposeDetStep d st cmd a0 a1 a2, hdom, denoteComposeDetStep_valid d st cmd a0 a1 a2, hst⟩

/-- Every admissible pure input's `pureInputSize` lies inside `pureSizeRange d`. -/
theorem pureInputSize_in_pureSizeRange {d : PureSpecDef} {inp : PureInput}
    (hdom : pureDomain d inp) :
    (pureSizeRange d).1 ≤ pureInputSize inp.arrays ∧
    pureInputSize inp.arrays ≤ (pureSizeRange d).2 := by
  obtain ⟨_, _, _, _, hlen, _, hbounds, _, _⟩ := hdom
  cases hdb : d.arrayBounds with
  | nil =>
    have hnil : inp.arrays = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hdb]; rfl)
    simp [pureSizeRange, hdb, hnil, pureInputSize]
  | cons b brest =>
    cases ha : inp.arrays with
    | nil => rw [ha, hdb] at hlen; simp at hlen
    | cons a arest =>
      have hlen' : arest.length = brest.length := by rw [ha, hdb] at hlen; simpa using hlen
      have hb0 := hbounds 0 (by simp [hdb]) (by simp [ha])
      simp only [hdb, ha, List.getElem_cons_zero] at hb0
      cases brest with
      | nil =>
        have harest : arest = [] := List.eq_nil_of_length_eq_zero hlen'
        subst harest
        simp only [pureSizeRange, hdb, pureInputSize]
        exact ⟨hb0.2.1, hb0.2.2.1⟩
      | cons b2 brest2 =>
        cases arest with
        | nil => simp at hlen'
        | cons a2 arest2 =>
          simp only [pureSizeRange, hdb, pureInputSize]
          constructor
          · exact foldl_max_mono (fun x : ArrayBound => x.minLen) (fun x : List U64 => x.length)
              (b2 :: brest2) (a2 :: arest2) b.minLen a.length hb0.2.1 hlen'.symm
              (fun i hx hy => by
                have hbi := hbounds (i + 1) (by simp [hdb] at hx ⊢; omega) (by simp [ha] at hy ⊢; omega)
                simp only [hdb, ha, List.getElem_cons_succ] at hbi
                exact hbi.2.1)
          · exact foldl_max_mono (fun x : List U64 => x.length) (fun x : ArrayBound => x.maxLen)
              (a2 :: arest2) (b2 :: brest2) a.length b.maxLen hb0.2.2.1 hlen'
              (fun i hx hy => by
                have hbi := hbounds (i + 1) (by simp [hdb] at hy ⊢; omega) (by simp [ha] at hx ⊢; omega)
                simp only [hdb, ha, List.getElem_cons_succ] at hbi
                exact hbi.2.2.1)

/-! ## Reachability-from-`init` Constitutional Non-Vacuity (ISA-Free) -/

/-- Canonical initial word vector of a single `StateFieldSpec`, honoring `initWords`
    (truncated/zero-padded to exact length `f.wordCount`) and defaulting to all-zeros
    when `initWords = none`. -/
def fieldInitWords (f : StateFieldSpec) : List U64 :=
  match f.initWords with
  | some ws => (List.range f.wordCount).map (fun k => ws.getD k 0#64)
  | none    => List.replicate f.wordCount 0#64

@[simp]
theorem fieldInitWords_length (f : StateFieldSpec) :
    (fieldInitWords f).length = f.wordCount := by
  unfold fieldInitWords
  cases f.initWords <;> simp

/-- Canonical flattened initial state of a stateful machine constructed from `StateFieldSpec.initWords`. -/
def machineInitState (d : MachineSpecDef) : List U64 :=
  (d.fields.map fieldInitWords).flatten

theorem machineInitState_length (d : MachineSpecDef) :
    (machineInitState d).length = machineStateLen d := by
  unfold machineInitState machineStateLen
  suffices ∀ (fs : List StateFieldSpec),
      (fs.map fieldInitWords).flatten.length = (fs.map (·.wordCount)).sum from
    this d.fields
  intro fs
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp [ih]

/-- Relational single-step machine transition predicate over `denoteMachineValid`:
    `(st, cmd, args) ↦ (st', rep, effs)` enforcing post-state invariant preservation
    (`machineDomain d st'`) and bounded emitted effects (`effs.length ≤ d.maxEffects`). -/
def machineStepRel (d : MachineSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  machineDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  ∃ status : U64,
    denoteMachineValid d st cmd args.1 args.2.1 args.2.2
      { status := status, reply := rep, postState := st', effects := effs }

/-- Accepting relational single-step machine transition (`status = 0#64`) enforcing
    `machineDomain d st' ∧ effs.length ≤ d.maxEffects`. -/
def machineAcceptStepRel (d : MachineSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  machineDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  denoteMachineValid d st cmd args.1 args.2.1 args.2.2
    { status := 0#64, reply := rep, postState := st', effects := effs }

theorem machineAcceptStepRel_implies_stepRel {d : MachineSpecDef} {st st' : List U64}
    {cmd rep : U64} {args : U64 × U64 × U64} {effs : List EffectRecord}
    (h : machineAcceptStepRel d st cmd args st' rep effs) :
    machineStepRel d st cmd args st' rep effs :=
  ⟨h.1, h.2.1, 0#64, h.2.2⟩

/-- Inductive reachability from `machineInitState d` via finite sequences of valid accepting
    handler transitions whose intermediate states all satisfy `machineDomain d` and bounded effects. -/
inductive ReachableFromInit (d : MachineSpecDef) : List U64 → Prop where
  | init (hdom : machineDomain d (machineInitState d)) :
      ReachableFromInit d (machineInitState d)
  | step {st st' : List U64} {cmd rep : U64} {args : U64 × U64 × U64}
      {effs : List EffectRecord}
      (hreach : ReachableFromInit d st)
      (hstep : machineAcceptStepRel d st cmd args st' rep effs) :
      ReachableFromInit d st'

/-- Every state reachable from `init` satisfies `machineDomain d`. -/
theorem reachableFromInit_domain {d : MachineSpecDef} {st : List U64}
    (h : ReachableFromInit d st) : machineDomain d st := by
  cases h with
  | init hdom => exact hdom
  | step _ hstep => exact hstep.1

/-- Strengthened machine non-vacuity blocking BOTH unreachable "Garden-of-Eden" handlers
    AND dead reject guards:
    - `machineSpecNonVacuous d` and valid `machineInitState d`,
    - EVERY handler admits an accepting transition (`status = 0#64`) from a state `st`
      satisfying `ReachableFromInit d st` whose post-state preserves `machineDomain d`
      and `out.effects.length ≤ d.maxEffects`, AND
    - EVERY guarded handler (`requires ≠ [] ∨ pick.isSome ∨ postReqs ≠ []`) ALSO admits a
      rejecting transition (`status = 1#64`) from a state `st` satisfying `ReachableFromInit d st`
      preserving `machineDomain d` and `out.effects.length ≤ d.maxEffects`. -/
def machineSpecNonVacuousInit (d : MachineSpecDef) : Prop :=
  machineSpecNonVacuous d ∧
  machineDomain d (machineInitState d) ∧
  ∀ h ∈ d.handlers,
    (∃ st a0 a1 a2 out,
      ReachableFromInit d st ∧
      denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
      out.status = 0#64 ∧
      machineDomain d out.postState ∧
      out.effects.length ≤ d.maxEffects) ∧
    ((h.requires ≠ [] ∨ h.pick.isSome ∨ h.postReqs ≠ []) →
      ∃ st a0 a1 a2 out,
        ReachableFromInit d st ∧
        denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
        out.status = 1#64 ∧
        machineDomain d out.postState ∧
        out.effects.length ≤ d.maxEffects)

/-- Canonical flattened initial state of a composition constructed by concatenating
    each child's `machineInitState`. -/
def composeInitState (d : ComposeSpecDef) : List U64 :=
  (d.children.map machineInitState).flatten

theorem composeInitState_length (d : ComposeSpecDef) :
    (composeInitState d).length = composeStateLen d := by
  unfold composeInitState composeStateLen
  suffices ∀ (cs : List MachineSpecDef),
      (cs.map machineInitState).flatten.length = (cs.map machineStateLen).sum from
    this d.children
  intro cs
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [machineInitState_length c, ih]

/-- Relational single-step composition transition predicate over `denoteComposeValid`
    enforcing post-state invariant preservation (`composeDomain d st'`) and bounded exposed effects
    (`effs.length ≤ d.maxEffects`). -/
def composeStepRel (d : ComposeSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  composeDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  ∃ status : U64,
    denoteComposeValid d st cmd args.1 args.2.1 args.2.2
      { status := status, reply := rep, postState := st', effects := effs }

/-- Accepting relational single-step composition transition (`status = 0#64`). -/
def composeAcceptStepRel (d : ComposeSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  composeDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  denoteComposeValid d st cmd args.1 args.2.1 args.2.2
    { status := 0#64, reply := rep, postState := st', effects := effs }

/-- Inductive reachability from `composeInitState d` via finite sequences of valid accepting
    composite transitions preserving `composeDomain d` and bounded exposed effects. -/
inductive ComposeReachableFromInit (d : ComposeSpecDef) : List U64 → Prop where
  | init (hdom : composeDomain d (composeInitState d)) :
      ComposeReachableFromInit d (composeInitState d)
  | step {st st' : List U64} {cmd rep : U64} {args : U64 × U64 × U64}
      {effs : List EffectRecord}
      (hreach : ComposeReachableFromInit d st)
      (hstep : composeAcceptStepRel d st cmd args st' rep effs) :
      ComposeReachableFromInit d st'

/-- Every composite state reachable from `composeInitState d` satisfies `composeDomain d`. -/
theorem composeReachableFromInit_domain {d : ComposeSpecDef} {st : List U64}
    (h : ComposeReachableFromInit d st) : composeDomain d st := by
  cases h with
  | init hdom => exact hdom
  | step _ hstep => exact hstep.1

/-- Strengthened composition non-vacuity enforcing reachability from `composeInitState d`
    for EVERY exposed handler's accepting witness AND (when guarded) rejecting witness,
    in addition to child-level `machineSpecNonVacuousInit`. -/
def composeSpecNonVacuousInit (d : ComposeSpecDef) : Prop :=
  composeSpecNonVacuous d ∧
  composeDomain d (composeInitState d) ∧
  (∀ c ∈ d.children, machineSpecNonVacuousInit c) ∧
  ∀ eh ∈ d.exposedHandlers,
    (∃ st a0 a1 a2 out,
      ComposeReachableFromInit d st ∧
      denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out ∧
      out.status = 0#64 ∧
      composeDomain d out.postState ∧
      out.effects.length ≤ d.maxEffects) ∧
    (composeHandlerHasGuards d eh →
      ∃ st a0 a1 a2 out,
        ComposeReachableFromInit d st ∧
        denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out ∧
        out.status = 1#64 ∧
        composeDomain d out.postState ∧
        out.effects.length ≤ d.maxEffects)

/-- Unified `init`-reachable constitutional non-vacuity across all three `WrelaSpec` kinds
    (strictly consistent with `Lift.SpecImpossible`!). -/
def specNonVacuousInit : WrelaSpec → Prop
  | .pure d    => pureSpecNonVacuous d
  | .machine d => machineSpecNonVacuousInit d
  | .compose d => composeSpecNonVacuousInit d

theorem specNonVacuousInit_implies_specNonVacuous (spec : WrelaSpec)
    (h : specNonVacuousInit spec) : specNonVacuous spec := by
  cases spec with
  | pure _    => exact h
  | machine _ => exact h.1
  | compose _ => exact h.1

end WrelaCore.Semantics
