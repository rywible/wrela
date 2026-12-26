/-
  Wrela.Constitution.V3Semantics: Complete, lossless, float-free Lean 4 formal semantics
  and constitutional proof obligations (`TotalCorrectV3Spec`, `WithinBudgetV3Spec`,
  `NonVacuousV3`, `SpecImpossibleV3`) for ALL v3, v4, and v5+ `.wrela` specifications
  (`pure`, `machine`, `stream`, `relate`, `protocol`, `compose`, `crn`).

  Design & Soundness Invariants:
    - Exact frozen data schema matching `crates/wrela-spec/src/lean_emit.rs` character-for-character,
      with ZERO deploy-only fields inside `V3Spec` (strict `BehaviorId` / `DeployId` separation).
    - 100% float-free value domain (`V3Val`) and exact arithmetic over `U64`, `I64`, `U8`,
      `Fixed<S>`, and `WRat`.
    - Strictly fail-closed operational semantics: any unknown function, out-of-bounds index,
      type mismatch, division by zero in rationals, or fuel exhaustion yields `V3Val.err`,
      and `evalV3Pred` holds ONLY when evaluation yields `V3Val.bool true` (never `True` on error).
    - Fixed, deterministic, spec-derived RV64IM ABI (`encodeV3Val` / `decodeV3Val` /
      `initV3PureState` / `decodeV3PureOut` / `initV3MachineState` / `decodeV3MachineOut` /
      `initV3StreamState` / `initV3RelateState`) with ZERO existential caller-chosen codecs.
    - ZERO `sorry`, ZERO `admit`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO `Float`, ZERO `unsafe` / `partial` / `opaque`.
-/
import Wrela.Isa.Rv64
import Wrela.Semantics
import Wrela.Constitution.Bridge
import Wrela.Constitution.Lift
import Wrela.Constitution.SpecBridge
import Wrela.Core.DataAndStreams
import Wrela.Core.RelationsAndOwnership
import Wrela.Core.HyperProbReflect
import Wrela.Vocab.Physics
import Wrela.Semantics.PopulationCrn

namespace Wrela.Constitution.V3Semantics

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.DataAndStreams
open Wrela.Core.HyperProbReflect

/-! ============================================================================
    Section 1: Exact Frozen Data Schema (Matching `crates/wrela-spec/src/lean_emit.rs`)
    ============================================================================ -/

inductive V3Secrecy where | pub | sec deriving DecidableEq, BEq, Repr
inductive V3Durability where | durable | ephemeral deriving DecidableEq, BEq, Repr

inductive V3Type where
  | u64 | i64 | u8 | bool | unit | rat
  | fixed (scale : Nat)
  | realEps (epsNum : Int) (epsDen : Nat)
  | bytes (minLen maxLen : Nat)
  | array (elem : V3Type) (minLen maxLen : Nat)
  | bitset (width : Nat)
  | map (keyTy valTy : V3Type)
  | set (elem : V3Type)
  | option (inner : V3Type)
  | result (okTy errTy : V3Type)
  | named (name : String)
  | entropy (len : Nat)
  | dist (inner : V3Type)
  | specLevel (lvl : Nat)
  | bag (inner : V3Type)
  | chan (inner : V3Type)
  | graded (isLinear : Bool) (secrecy : V3Secrecy) (inner : V3Type)
  deriving DecidableEq, BEq, Repr

inductive V3UnOp where | not | neg | bitNot deriving DecidableEq, BEq, Repr
inductive V3BinOp where
  | add | sub | mul | div | rem
  | bitAnd | bitOr | bitXor | shl | shr
  | eq | ne | lt | le | gt | ge
  | and | or | implies | iff
  deriving DecidableEq, BEq, Repr

inductive V3Expr where
  | u64Lit (v : BitVec 64)
  | i64Lit (v : Int)
  | ratLit (num : Int) (den : Nat)
  | boolLit (b : Bool)
  | unitLit
  | strLit (s : String)
  | var (name : String)
  | old (inner : V3Expr)
  | unOp (op : V3UnOp) (e : V3Expr)
  | binOp (op : V3BinOp) (lhs rhs : V3Expr)
  | ite (cond thenE elseE : V3Expr)
  | letIn (name : String) (val body : V3Expr)
  | index (base idx : V3Expr)
  | field (base : V3Expr) (fieldName : String)
  | len (inner : V3Expr)
  | structLit (name : String) (fields : List (String × V3Expr))
  | arrayLit (elems : List V3Expr)
  | enumLit (enumName variantName : String) (args : List V3Expr)
  | call (fnName : String) (args : List V3Expr)
  | forallRange (varName : String) (lo hi body : V3Expr)
  | existsRange (varName : String) (lo hi body : V3Expr)
  | sumRange (varName : String) (lo hi body : V3Expr)
  | countRange (varName : String) (lo hi body : V3Expr)
  | forallTyped (varName : String) (ty : V3Type) (body : V3Expr)
  | existsTyped (varName : String) (ty : V3Type) (body : V3Expr)
  | causalDo (varName : String) (val target : V3Expr)
  | hyperField (runVar fieldName : String)
  deriving Repr

structure V3ParamDecl where
  name : String
  ty   : V3Type
  val  : V3Expr
  deriving Repr

structure V3StructDecl where
  name     : String
  isLinear : Bool
  fields   : List (String × V3Type)
  deriving Repr

structure V3EnumDecl where
  name     : String
  variants : List (String × List V3Type)
  deriving Repr

structure V3DefDecl where
  name   : String
  params : List (String × V3Type)
  retTy  : V3Type
  body   : V3Expr
  deriving Repr

structure V3VarDecl where
  name : String
  ty   : V3Type
  deriving Repr

structure V3StateDecl where
  name       : String
  durability : V3Durability
  ty         : V3Type
  init       : Option V3Expr
  deriving Repr

structure V3EffectDecl where
  name   : String
  tag    : Nat
  params : List V3VarDecl
  deriving Repr

structure V3ExternPort where
  name        : String
  effects     : List String
  events      : List String
  assumptions : List V3Expr
  deriving Repr

structure V3HyperClause where
  run1 : String
  run2 : String
  body : V3Expr
  deriving Repr

structure V3RecoverClause where
  steps      : Nat
  viaHandler : Option String
  deriving Repr

inductive V3LValue where
  | var (name : String)
  | index (base : V3LValue) (idx : V3Expr)
  | field (base : V3LValue) (fieldName : String)
  deriving Repr

inductive V3Stmt where
  | req (cond : V3Expr)
  | ens (cond : V3Expr)
  | letBind (name : String) (val : V3Expr)
  | pick (varName : String) (lo hi pred : V3Expr) (tie : Wrela.Semantics.TiePolicy)
  | nextAssign (target : V3LValue) (val : V3Expr)
  | emitEff (effectName : String) (tag : Nat) (args : List V3Expr)
  | declassify (expr : V3Expr) (whenCond : Option V3Expr) (toPrincipal : Option String)
  | persistBarrier
  | ifElse (cond : V3Expr) (thenStmts elseStmts : List V3Stmt)
  | replyOk (val : V3Expr)
  | replyReject
  deriving Repr

structure V3HandlerDef where
  name   : String
  cmdId  : Nat
  params : List V3VarDecl
  okTy   : V3Type
  stmts  : List V3Stmt
  deriving Repr

structure V3Roundtrip where
  name : String
  body : V3Expr
  deriving Repr

structure V3RouteEdge where
  srcAlias : String
  srcEff   : String
  dstAlias : String
  dstCmd   : String
  deriving Repr

structure V3ExposedHandler where
  name        : String
  cmdId       : Nat
  params      : List V3VarDecl
  targetAlias : String
  targetCmd   : String
  argExprs    : List V3Expr
  deriving Repr

structure V3CrnRule where
  reactants : List String
  products  : List String
  rateNum   : Int
  rateDen   : Nat
  deriving Repr

structure V3PureSpec where
  name      : String
  params    : List V3ParamDecl
  structs   : List V3StructDecl
  enums     : List V3EnumDecl
  defs      : List V3DefDecl
  vocabs    : List String
  inputs    : List V3VarDecl
  outputs   : List V3VarDecl
  entropies : List (String × Nat)
  requires  : List V3Expr
  ensures   : List V3Expr
  tie       : Wrela.Semantics.TiePolicy
  hypers    : List V3HyperClause
  deriving Repr

structure V3MachineSpec where
  name        : String
  params      : List V3ParamDecl
  structs     : List V3StructDecl
  enums       : List V3EnumDecl
  defs        : List V3DefDecl
  vocabs      : List String
  states      : List V3StateDecl
  effects     : List V3EffectDecl
  externPorts : List V3ExternPort
  entropies   : List (String × Nat)
  invariants  : List V3Expr
  recovers    : List V3RecoverClause
  hypers      : List V3HyperClause
  handlers    : List V3HandlerDef
  deriving Repr

structure V3StreamSpec where
  name       : String
  params     : List V3ParamDecl
  structs    : List V3StructDecl
  enums      : List V3EnumDecl
  defs       : List V3DefDecl
  vocabs     : List String
  states     : List V3StateDecl
  inputs     : List V3VarDecl
  outputs    : List V3VarDecl
  entropies  : List (String × Nat)
  invariants : List V3Expr
  chunkStmts : List V3Stmt
  requires   : List V3Expr
  ensures    : List V3Expr
  hypers     : List V3HyperClause
  productive : Bool
  deriving Repr

structure V3RelateSpec where
  name       : String
  params     : List V3ParamDecl
  structs    : List V3StructDecl
  enums      : List V3EnumDecl
  defs       : List V3DefDecl
  vocabs     : List String
  lhs        : V3VarDecl
  rhs        : V3VarDecl
  requires   : List V3Expr
  ensures    : List V3Expr
  roundtrips : List V3Roundtrip
  deriving Repr

structure V3ProtocolSpec where
  name       : String
  params     : List V3ParamDecl
  structs    : List V3StructDecl
  enums      : List V3EnumDecl
  defs       : List V3DefDecl
  vocabs     : List String
  roles      : List String
  states     : List V3StateDecl
  effects    : List V3EffectDecl
  invariants : List V3Expr
  steps      : List V3HandlerDef
  deriving Repr

structure V3ComposeSpec where
  name            : String
  isAsync         : Bool
  params          : List V3ParamDecl
  structs         : List V3StructDecl
  enums           : List V3EnumDecl
  defs            : List V3DefDecl
  vocabs          : List String
  children        : List (String × V3MachineSpec)
  spawns          : List (String × String)
  routes          : List V3RouteEdge
  exposedHandlers : List V3ExposedHandler
  exposedEffects  : List (String × String × String)
  invariants      : List V3Expr
  ensures         : List V3Expr
  maxHops         : Nat
  deriving Repr

structure V3CrnSpec where
  name        : String
  params      : List V3ParamDecl
  structs     : List V3StructDecl
  enums       : List V3EnumDecl
  defs        : List V3DefDecl
  vocabs      : List String
  populations : List (String × Nat)
  rules       : List V3CrnRule
  states      : List V3StateDecl
  invariants  : List V3Expr
  ensures     : List V3Expr
  handlers    : List V3HandlerDef
  deriving Repr

inductive V3Spec where
  | pure (d : V3PureSpec)
  | machine (d : V3MachineSpec)
  | stream (d : V3StreamSpec)
  | relate (d : V3RelateSpec)
  | protocol (d : V3ProtocolSpec)
  | compose (d : V3ComposeSpec)
  | crn (d : V3CrnSpec)
  deriving Repr

structure DeployBudgetV3Spec where
  stepBudget        : Wrela.Semantics.BudgetExpr
  maxEffects        : Nat := 0
  streamWithinSteps : Option Wrela.Semantics.BudgetExpr := none
  encodeStepBudget  : Option Wrela.Semantics.BudgetExpr := none
  decodeStepBudget  : Option Wrela.Semantics.BudgetExpr := none
  expectedStepsNum  : Option Nat := none
  expectedStepsDen  : Option Nat := none
  deriving Repr

/-! ============================================================================
    Section 2: Canonical Constants, Type Helpers, `V3Val`, and `V3Val.hasType`
    ============================================================================ -/

/-- Canonical fixed slot count for `Map<U64, V>` ABI tables (`keys 0..3`). -/
def V3_MAP_SLOTS : Nat := 4

/-- Default recursion fuel for type checking and ABI encoding/decoding. -/
def V3_TYPE_FUEL : Nat := 32

/-- Default recursion fuel for fail-closed expression and predicate evaluation. -/
def V3_EVAL_FUEL : Nat := 128

/-- Default recursion fuel for handler statement execution. -/
def V3_STMT_FUEL : Nat := 128

/-- Strip outer `graded` wrappers to inspect the underlying base `V3Type`. -/
def V3Type.unwrapGraded : V3Type → V3Type
  | .graded _ _ inner => inner.unwrapGraded
  | ty                => ty

/-- Returns `true` iff a `V3Type` carries a `.sec` confidentiality grade. -/
def V3Type.isSecret : V3Type → Bool
  | .graded _ .sec _     => true
  | .graded _ .pub inner => inner.isSecret
  | _                    => false

/-- Returns `true` iff a `V3Type` carries a linear usage grade. -/
def V3Type.isLinear : V3Type → Bool
  | .graded true _ _      => true
  | .graded false _ inner => inner.isLinear
  | _                     => false

/-- Float-free mathematical value domain for all v3/v4/v5+ Wrela specifications. -/
inductive V3Val where
  | u64       (v : U64)
  | i64       (v : Int)
  | u8        (v : Nat)
  | bool      (b : Bool)
  | unit
  | rat       (num : Int) (den : Nat)
  | fixed     (scale : Nat) (raw : Int)
  | bytes     (bs : List UInt8)
  | arr       (elems : List V3Val)
  | map       (entries : List (U64 × V3Val))
  | structVal (name : String) (fields : List (String × V3Val))
  | enumVal   (enumName variantName : String) (args : List V3Val)
  | err
  deriving Repr

/-- Look up a key in an association list keyed by `String`. -/
def lookupStr {α : Type} (xs : List (String × α)) (k : String) : Option α :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

/-- Update or insert a binding in a `String`-keyed association list. -/
def updateStr {α : Type} (xs : List (String × α)) (k : String) (v : α) : List (String × α) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest else (k', v') :: updateStr rest k v

/-- Look up a key in a `U64`-keyed map entry list. -/
def lookupMapU64 (entries : List (U64 × V3Val)) (k : U64) : Option V3Val :=
  (entries.find? (fun p => p.1 == k)).map Prod.snd

/-- Update or insert a key-value pair in a `U64`-keyed map entry list. -/
def updateMapU64 (entries : List (U64 × V3Val)) (k : U64) (v : V3Val) : List (U64 × V3Val) :=
  match entries with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest else (k', v') :: updateMapU64 rest k v

/-- Check whether `n : Int` lies within signed two's-complement 64-bit bounds `[-2^63, 2^63)`. -/
def inI64RangeBool (n : Int) : Bool :=
  decide (-(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int))

theorem inI64RangeBool_eq_true_iff (n : Int) :
    inI64RangeBool n = true ↔ -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) := by
  unfold inI64RangeBool
  exact decide_eq_true_iff

/-- Check whether a list of `(key, val)` pairs satisfies a boolean predicate pointwise. -/
def allZip2 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allZip2 f as bs
  | _, _ => false

/-- Strict, fail-closed, fuel-bounded type checker for `V3Val` against `V3Type`.
    - `.err` NEVER satisfies any type.
    - Enforces `u8 < 256`, `-2^63 ≤ i64 < 2^63`, `0 < rat.den`, `0 < fixed.scale`,
      `minLen ≤ bytes.length ≤ maxLen`, `minLen ≤ arr.length ≤ maxLen`,
      `bitset` width bounds, struct field match, and enum variant match. -/
def V3Val.hasTypeBool (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Val → V3Type → Bool
  | 0, _, _ => false
  | _ + 1, .err, _ => false
  | fuel + 1, v, .graded _ _ inner =>
    V3Val.hasTypeBool structs enums fuel v inner
  | _ + 1, .u64 _, .u64 => true
  | _ + 1, .i64 n, .i64 => inI64RangeBool n
  | _ + 1, .u8 b, .u8 => decide (b < 256)
  | _ + 1, .bool _, .bool => true
  | _ + 1, .unit, .unit => true
  | _ + 1, .rat _ d, .rat => decide (0 < d)
  | _ + 1, .fixed s r, .fixed scale =>
    decide (0 < scale ∧ s = scale) && inI64RangeBool r
  | _ + 1, .rat _ d, .realEps _ epsDen =>
    decide (0 < d ∧ 0 < epsDen)
  | _ + 1, .fixed s r, .realEps _ epsDen =>
    decide (0 < s ∧ 0 < epsDen) && inI64RangeBool r
  | _ + 1, .bytes bs, .bytes minLen maxLen =>
    decide (minLen ≤ bs.length ∧ bs.length ≤ maxLen)
  | fuel + 1, .arr xs, .array elem minLen maxLen =>
    decide (minLen ≤ xs.length ∧ xs.length ≤ maxLen) &&
    xs.all (fun x => V3Val.hasTypeBool structs enums fuel x elem)
  | _ + 1, .u64 w, .bitset width =>
    decide (width ≤ 64 ∧ (width < 64 → w.toNat < 2 ^ width))
  | fuel + 1, .map entries, .map keyTy valTy =>
    entries.all (fun p =>
      V3Val.hasTypeBool structs enums fuel (.u64 p.1) keyTy &&
      V3Val.hasTypeBool structs enums fuel p.2 valTy)
  | fuel + 1, .arr xs, .set elem =>
    xs.all (fun x => V3Val.hasTypeBool structs enums fuel x elem)
  | _ + 1, .enumVal "Option" "None" [], .option _ => true
  | fuel + 1, .enumVal "Option" "Some" [x], .option inner =>
    V3Val.hasTypeBool structs enums fuel x inner
  | fuel + 1, .enumVal "Result" "Ok" [x], .result okTy _ =>
    V3Val.hasTypeBool structs enums fuel x okTy
  | fuel + 1, .enumVal "Result" "Err" [e], .result _ errTy =>
    V3Val.hasTypeBool structs enums fuel e errTy
  | fuel + 1, .structVal sname fvals, .named name =>
    match structs.find? (fun s => s.name == name) with
    | none => false
    | some sd =>
      (sname == name) &&
      allZip2 (fun fv ft => (fv.1 == ft.1) && V3Val.hasTypeBool structs enums fuel fv.2 ft.2)
        fvals sd.fields
  | fuel + 1, .enumVal ename vname args, .named name =>
    match enums.find? (fun e => e.name == name) with
    | none => false
    | some ed =>
      (ename == name) &&
      match ed.variants.find? (fun p => p.1 == vname) with
      | none => false
      | some (_, argTys) =>
        allZip2 (fun a t => V3Val.hasTypeBool structs enums fuel a t) args argTys
  | _ + 1, .arr xs, .entropy len =>
    decide (xs.length = len) && xs.all (fun x => match x with | .u64 _ => true | _ => false)
  | _ + 1, .bytes bs, .entropy len =>
    decide (bs.length = len)
  | fuel + 1, .arr xs, .dist inner =>
    xs.all (fun x => V3Val.hasTypeBool structs enums fuel x inner)
  | _ + 1, .u64 _, .specLevel _ => true
  | _ + 1, .arr xs, .bag inner =>
    match inner.unwrapGraded with
    | .named enumName =>
      match enums.find? (fun e => e.name == enumName) with
      | some ed =>
        decide (xs.length = ed.variants.length) &&
        xs.all (fun x => match x with | .u64 _ => true | _ => false)
      | none =>
        xs.all (fun x => match x with | .u64 _ => true | _ => false)
    | _ =>
      xs.all (fun x => match x with | .u64 _ => true | _ => false)
  | _ + 1, .u64 _, .chan _ => true
  | _, _, _ => false

/-- Propositional typing judgment for `V3Val` against `V3Type`. -/
def V3Val.hasType (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (v : V3Val) (ty : V3Type) : Prop :=
  V3Val.hasTypeBool structs enums V3_TYPE_FUEL v ty = true

instance (structs : List V3StructDecl) (enums : List V3EnumDecl) (v : V3Val) (ty : V3Type) :
    Decidable (V3Val.hasType structs enums v ty) :=
  inferInstanceAs (Decidable (V3Val.hasTypeBool structs enums V3_TYPE_FUEL v ty = true))

@[simp]
theorem V3Val.hasType_err_false (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (ty : V3Type) : ¬ V3Val.hasType structs enums .err ty := by
  unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool
  simp

/-- Canonical default value for a `V3Type` (used when an explicit state initializer is omitted
    or when materializing canonical 4-slot map defaults). -/
def defaultV3Val (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → V3Val
  | 0, _ => .err
  | fuel + 1, .graded _ _ inner => defaultV3Val structs enums fuel inner
  | _ + 1, .u64 => .u64 0#64
  | _ + 1, .i64 => .i64 0
  | _ + 1, .u8 => .u8 0
  | _ + 1, .bool => .bool false
  | _ + 1, .unit => .unit
  | _ + 1, .rat => .rat 0 1
  | _ + 1, .fixed scale => if 0 < scale then .fixed scale 0 else .err
  | _ + 1, .realEps _ epsDen => if 0 < epsDen then .rat 0 1 else .err
  | _ + 1, .bytes minLen maxLen =>
    if minLen ≤ maxLen then .bytes (List.replicate minLen 0) else .err
  | fuel + 1, .array elem minLen maxLen =>
    if minLen ≤ maxLen then
      let d := defaultV3Val structs enums fuel elem
      match d with
      | .err => .err
      | _ => .arr (List.replicate minLen d)
    else .err
  | _ + 1, .bitset width => if width ≤ 64 then .u64 0#64 else .err
  | fuel + 1, .map _ valTy =>
    let d := defaultV3Val structs enums fuel valTy
    match d with
    | .err => .err
    | _ => .map ((List.range V3_MAP_SLOTS).map (fun k => (BitVec.ofNat 64 k, d)))
  | _ + 1, .set _ => .arr []
  | _ + 1, .option _ => .enumVal "Option" "None" []
  | fuel + 1, .result okTy _ =>
    let d := defaultV3Val structs enums fuel okTy
    match d with
    | .err => .err
    | _ => .enumVal "Result" "Ok" [d]
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd =>
      let fvals := sd.fields.map (fun p => (p.1, defaultV3Val structs enums fuel p.2))
      if fvals.any (fun p => match p.2 with | .err => true | _ => false) then .err
      else .structVal name fvals
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed =>
        match ed.variants with
        | [] => .err
        | (vname, argTys) :: _ =>
          let args := argTys.map (defaultV3Val structs enums fuel)
          if args.any (fun a => match a with | .err => true | _ => false) then .err
          else .enumVal name vname args
      | none => .err
  | _ + 1, .entropy len => .arr (List.replicate len (.u64 0#64))
  | _ + 1, .dist _ => .arr []
  | _ + 1, .specLevel _ => .u64 0#64
  | _ + 1, .bag inner =>
    match inner.unwrapGraded with
    | .named enumName =>
      match enums.find? (fun e => e.name == enumName) with
      | some ed => .arr (List.replicate ed.variants.length (.u64 0#64))
      | none => .arr []
    | _ => .arr []
  | _ + 1, .chan _ => .u64 0#64

/-- Coerce an unscaled `fixed_raw(r)` value (`.fixed 0 r`) to its declared `Fixed<scale>` scale
    when initializing parameters, state fields, or struct literals. -/
def coerceV3ValToType (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Val → V3Type → V3Val
  | 0, v, _ => v
  | fuel + 1, v, .graded _ _ inner => coerceV3ValToType structs enums fuel v inner
  | _ + 1, .fixed 0 r, .fixed scale => if 0 < scale then .fixed scale r else .err
  | _ + 1, .u64 w, .i64 => .i64 (I64.toSignedInt w)
  | _ + 1, .u64 w, .u8 => if w.toNat < 256 then .u8 w.toNat else .err
  | _ + 1, .u8 b, .u64 => if b < 256 then .u64 (BitVec.ofNat 64 b) else .err
  | _ + 1, .u8 b, .i64 => if b < 256 then .i64 (Int.ofNat b) else .err
  | _ + 1, .i64 n, .u64 => if 0 ≤ n ∧ n < (2 ^ 64 : Int) then .u64 (BitVec.ofNat 64 n.toNat) else .err
  | fuel + 1, .structVal sname fvals, .named name =>
    match structs.find? (fun s => s.name == name) with
    | none => .structVal sname fvals
    | some sd =>
      let coerced := sd.fields.map (fun ft =>
        match lookupStr fvals ft.1 with
        | some fv => (ft.1, coerceV3ValToType structs enums fuel fv ft.2)
        | none => (ft.1, .err))
      .structVal sname coerced
  | fuel + 1, .arr xs, .array elem _ _ =>
    .arr (xs.map (fun x => coerceV3ValToType structs enums fuel x elem))
  | _, v, _ => v

/-! ============================================================================
    Section 3: Fail-Closed Operational Evaluator (`evalV3Expr`, `evalV3Pred`)
    ============================================================================ -/

/-- Canonical effect event recorded in an execution trace. -/
structure V3EffectEvent where
  name : String
  tag  : Nat
  args : List V3Val
  deriving Repr

/-- Evaluation environment for v3/v4/v5+ expressions and predicates. -/
structure V3Env where
  vars         : List (String × V3Val) := []
  oldVars      : List (String × V3Val) := []
  defs         : List V3DefDecl := []
  structs      : List V3StructDecl := []
  enums        : List V3EnumDecl := []
  traceEffects : List V3EffectEvent := []
  deriving Repr

/-- Bind a variable in `V3Env`, shadowing prior bindings. -/
def V3Env.bind (env : V3Env) (name : String) (v : V3Val) : V3Env :=
  { env with vars := (name, v) :: env.vars }

/-- Bind multiple `(name, value)` pairs in `V3Env`. -/
def V3Env.bindMany (env : V3Env) (bs : List (String × V3Val)) : V3Env :=
  { env with vars := bs ++ env.vars }

/-- Exact binary modular exponentiation `base^exp mod m` (`exp` capped at 64 bits). -/
def powModNatAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | k + 1, base, exp, m, acc =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      let base' := (base * base) % m
      powModNatAux k base' (exp / 2) m acc'

def powModNat (base exp m : Nat) : Nat :=
  if m == 0 then 0 else powModNatAux 65 (base % m) exp m (1 % m)

/-- Extract a non-negative `Nat` index/bound from a numeric `V3Val` (fail-closed on negative or non-int). -/
def v3ValToNat? : V3Val → Option Nat
  | .u64 w => some w.toNat
  | .u8 b => if b < 256 then some b else none
  | .i64 n => if 0 ≤ n then some n.toNat else none
  | _ => none

/-- Extract an exact `Int` from integer-like `V3Val`s (fail-closed on non-integers). -/
def v3ValToInt? : V3Val → Option Int
  | .u64 w => some (Int.ofNat w.toNat)
  | .u8 b => if b < 256 then some (Int.ofNat b) else none
  | .i64 n => some n
  | _ => none

/-- Convert any numeric `V3Val` (`u64`, `i64`, `u8`, `fixed`, `rat`) into exact `WRat` (fail-closed). -/
def v3ValToWRat? : V3Val → Option WRat
  | .u64 w => some (WRat.ofNat w.toNat)
  | .i64 n => some (WRat.ofInt n)
  | .u8 b => if b < 256 then some (WRat.ofNat b) else none
  | .rat n d => if h : 0 < d then some ⟨n, d, h⟩ else none
  | .fixed s r => if h : 0 < s then some ⟨r, s, h⟩ else some (WRat.ofInt r)
  | _ => none

/-- Fuel-bounded fail-closed equality check between two `V3Val`s.
    Returns `none` on `.err` or incompatible types (strictly fail-closed!). -/
def v3ValEqAux : Nat → V3Val → V3Val → Option Bool
  | 0, _, _ => none
  | _ + 1, .err, _ => none
  | _ + 1, _, .err => none
  | _ + 1, .u64 a, .u64 b => some (a == b)
  | _ + 1, .i64 a, .i64 b => some (a == b)
  | _ + 1, .u8 a, .u8 b => if a < 256 && b < 256 then some (a == b) else none
  | _ + 1, .u8 a, .u64 b => if a < 256 then some (a == b.toNat) else none
  | _ + 1, .u64 a, .u8 b => if b < 256 then some (a.toNat == b) else none
  | _ + 1, .i64 a, .u64 b => some (a == Int.ofNat b.toNat)
  | _ + 1, .u64 a, .i64 b => some (Int.ofNat a.toNat == b)
  | _ + 1, .i64 a, .u8 b => if b < 256 then some (a == Int.ofNat b) else none
  | _ + 1, .u8 a, .i64 b => if a < 256 then some (Int.ofNat a == b) else none
  | _ + 1, .bool a, .bool b => some (a == b)
  | _ + 1, .unit, .unit => some true
  | _ + 1, .rat n1 d1, .rat n2 d2 =>
    if 0 < d1 && 0 < d2 then some (n1 * (d2 : Int) == n2 * (d1 : Int)) else none
  | _ + 1, .rat n1 d1, .u64 b =>
    if 0 < d1 then some (n1 == Int.ofNat b.toNat * (d1 : Int)) else none
  | _ + 1, .u64 a, .rat n2 d2 =>
    if 0 < d2 then some (Int.ofNat a.toNat * (d2 : Int) == n2) else none
  | _ + 1, .rat n1 d1, .i64 b =>
    if 0 < d1 then some (n1 == b * (d1 : Int)) else none
  | _ + 1, .i64 a, .rat n2 d2 =>
    if 0 < d2 then some (a * (d2 : Int) == n2) else none
  | _ + 1, .fixed s1 r1, .fixed s2 r2 =>
    if s1 == s2 || s1 == 0 || s2 == 0 then some (r1 == r2) else none
  | _ + 1, .bytes b1, .bytes b2 => some (b1 == b2)
  | fuel + 1, .arr xs, .arr ys => v3ValListEqAux fuel xs ys
  | fuel + 1, .map e1, .map e2 => v3MapEqAux fuel e1 e2
  | fuel + 1, .structVal n1 f1, .structVal n2 f2 =>
    if n1 != n2 then some false else v3FieldListEqAux fuel f1 f2
  | fuel + 1, .enumVal e1 v1 a1, .enumVal e2 v2 a2 =>
    if e1 != e2 || v1 != v2 then some false else v3ValListEqAux fuel a1 a2
  | _, _, _ => none
where
  v3ValListEqAux : Nat → List V3Val → List V3Val → Option Bool
    | _, [], [] => some true
    | fuel, x :: xs, y :: ys =>
      match v3ValEqAux fuel x y with
      | none => none
      | some false => some false
      | some true => v3ValListEqAux fuel xs ys
    | _, _, _ => some false
  v3FieldListEqAux : Nat → List (String × V3Val) → List (String × V3Val) → Option Bool
    | _, [], [] => some true
    | fuel, (k1, v1) :: r1, (k2, v2) :: r2 =>
      if k1 != k2 then some false
      else
        match v3ValEqAux fuel v1 v2 with
        | none => none
        | some false => some false
        | some true => v3FieldListEqAux fuel r1 r2
    | _, _, _ => some false
  v3MapEqAux : Nat → List (U64 × V3Val) → List (U64 × V3Val) → Option Bool
    | _, [], [] => some true
    | fuel, (k1, v1) :: r1, (k2, v2) :: r2 =>
      if k1 != k2 then some false
      else
        match v3ValEqAux fuel v1 v2 with
        | none => none
        | some false => some false
        | some true => v3MapEqAux fuel r1 r2
    | _, _, _ => some false

/-- Fail-closed total order comparison (`lt`, `le`, `gt`, `ge`) on numeric `V3Val`s. -/
def v3ValOrd (op : V3BinOp) (lv rv : V3Val) : V3Val :=
  let cmpInt (a b : Int) : V3Val :=
    match op with
    | .lt => .bool (decide (a < b))
    | .le => .bool (decide (a ≤ b))
    | .gt => .bool (decide (b < a))
    | .ge => .bool (decide (b ≤ a))
    | _   => .err
  match lv, rv with
  | .u64 a, .u64 b => cmpInt (Int.ofNat a.toNat) (Int.ofNat b.toNat)
  | .u8 a, .u8 b => if a < 256 && b < 256 then cmpInt (Int.ofNat a) (Int.ofNat b) else .err
  | .u8 a, .u64 b => if a < 256 then cmpInt (Int.ofNat a) (Int.ofNat b.toNat) else .err
  | .u64 a, .u8 b => if b < 256 then cmpInt (Int.ofNat a.toNat) (Int.ofNat b) else .err
  | .i64 a, .i64 b => cmpInt a b
  | .i64 a, .u64 b => cmpInt a (Int.ofNat b.toNat)
  | .u64 a, .i64 b => cmpInt (Int.ofNat a.toNat) b
  | .i64 a, .u8 b => if b < 256 then cmpInt a (Int.ofNat b) else .err
  | .u8 a, .i64 b => if a < 256 then cmpInt (Int.ofNat a) b else .err
  | .fixed s1 r1, .fixed s2 r2 =>
    if s1 == s2 || s1 == 0 || s2 == 0 then cmpInt r1 r2 else .err
  | .rat n1 d1, .rat n2 d2 =>
    if 0 < d1 && 0 < d2 then cmpInt (n1 * (d2 : Int)) (n2 * (d1 : Int)) else .err
  | .rat n1 d1, .u64 b =>
    if 0 < d1 then cmpInt n1 (Int.ofNat b.toNat * (d1 : Int)) else .err
  | .u64 a, .rat n2 d2 =>
    if 0 < d2 then cmpInt (Int.ofNat a.toNat * (d2 : Int)) n2 else .err
  | .rat n1 d1, .i64 b =>
    if 0 < d1 then cmpInt n1 (b * (d1 : Int)) else .err
  | .i64 a, .rat n2 d2 =>
    if 0 < d2 then cmpInt (a * (d2 : Int)) n2 else .err
  | _, _ => .err

/-- Fail-closed exact arithmetic & bitwise binary evaluation (matching `Semantics.evalArith`
    on `U64`, exact `Int` on `I64`, scaled fixed-point `Fixed<S>`, and exact `WRat`). -/
def v3EvalArithBit (op : V3BinOp) (lv rv : V3Val) : V3Val :=
  let evalU64 (a b : U64) : V3Val :=
    match op with
    | .add    => .u64 (evalArith .add a b)
    | .sub    => .u64 (evalArith .sub a b)
    | .mul    => .u64 (evalArith .mul a b)
    | .div    => .u64 (evalArith .div a b)
    | .rem    => .u64 (evalArith .mod a b)
    | .bitAnd => .u64 (evalArith .bitAnd a b)
    | .bitOr  => .u64 (evalArith .bitOr a b)
    | .bitXor => .u64 (evalArith .bitXor a b)
    | .shl    => .u64 (evalArith .shl a b)
    | .shr    => .u64 (evalArith .shr a b)
    | _       => .err
  let evalInt (a b : Int) : V3Val :=
    match op with
    | .add => .i64 (a + b)
    | .sub => .i64 (a - b)
    | .mul => .i64 (a * b)
    | .div => .i64 (if b == 0 then 0 else Int.tdiv a b)
    | .rem => .i64 (if b == 0 then 0 else Int.tmod a b)
    | _    => .err
  let evalRat (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : V3Val :=
    if h1 : 0 < d1 then
      if h2 : 0 < d2 then
        let q1 : WRat := ⟨n1, d1, h1⟩
        let q2 : WRat := ⟨n2, d2, h2⟩
        match op with
        | .add => let r := q1 + q2; .rat r.num r.den
        | .sub => let r := q1 - q2; .rat r.num r.den
        | .mul => let r := q1 * q2; .rat r.num r.den
        | .div =>
          match WRat.div q1 q2 with
          | some r => .rat r.num r.den
          | none   => .err
        | _ => .err
      else .err
    else .err
  match lv, rv with
  | .u64 a, .u64 b => evalU64 a b
  | .u8 a, .u8 b =>
    if a < 256 && b < 256 then evalU64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) else .err
  | .u8 a, .u64 b =>
    if a < 256 then evalU64 (BitVec.ofNat 64 a) b else .err
  | .u64 a, .u8 b =>
    if b < 256 then evalU64 a (BitVec.ofNat 64 b) else .err
  | .i64 a, .i64 b => evalInt a b
  | .i64 a, .u64 b => evalInt a (Int.ofNat b.toNat)
  | .u64 a, .i64 b => evalInt (Int.ofNat a.toNat) b
  | .i64 a, .u8 b => if b < 256 then evalInt a (Int.ofNat b) else .err
  | .u8 a, .i64 b => if a < 256 then evalInt (Int.ofNat a) b else .err
  | .fixed s1 r1, .fixed s2 r2 =>
    if s1 == s2 || s1 == 0 || s2 == 0 then
      let s := if 0 < s1 then s1 else s2
      match op with
      | .add => .fixed s (r1 + r2)
      | .sub => .fixed s (r1 - r2)
      | .mul => if 0 < s then .fixed s ((r1 * r2).tdiv (Int.ofNat s)) else .fixed 0 (r1 * r2)
      | .div =>
        if r2 == 0 then .fixed s 0
        else if 0 < s then .fixed s ((r1 * Int.ofNat s).tdiv r2)
        else .fixed 0 (r1.tdiv r2)
      | _ => .err
    else .err
  | .fixed s r, .u64 k =>
    let ki := Int.ofNat k.toNat
    match op with
    | .mul => .fixed s (r * ki)
    | .div => .fixed s (if ki == 0 then 0 else r.tdiv ki)
    | _    => .err
  | .u64 k, .fixed s r =>
    let ki := Int.ofNat k.toNat
    match op with
    | .mul => .fixed s (ki * r)
    | _    => .err
  | .fixed s r, .i64 ki =>
    match op with
    | .mul => .fixed s (r * ki)
    | .div => .fixed s (if ki == 0 then 0 else r.tdiv ki)
    | _    => .err
  | .i64 ki, .fixed s r =>
    match op with
    | .mul => .fixed s (ki * r)
    | _    => .err
  | .rat n1 d1, .rat n2 d2 => evalRat n1 d1 n2 d2
  | .rat n1 d1, .u64 b => evalRat n1 d1 (Int.ofNat b.toNat) 1
  | .u64 a, .rat n2 d2 => evalRat (Int.ofNat a.toNat) 1 n2 d2
  | .rat n1 d1, .i64 b => evalRat n1 d1 b 1
  | .i64 a, .rat n2 d2 => evalRat a 1 n2 d2
  | _, _ => .err

/-- Helper comparing two `V3Val` values for `argmax` / `argmin` (returns `some true` iff `a < b`). -/
def v3ValLtBool (a b : V3Val) : Option Bool :=
  match v3ValOrd .lt a b with
  | .bool res => some res
  | _         => none

/-- Compute `argmax` or `argmin` over a list of `(key : U64, val : V3Val)` entries,
    breaking ties by smallest key (fail-closed on empty or non-comparable entries). -/
def v3ArgExtremum (isMax : Bool) : List (U64 × V3Val) → V3Val
  | [] => .err
  | (k0, v0) :: rest =>
    let step (acc : Option (U64 × V3Val)) (p : U64 × V3Val) : Option (U64 × V3Val) :=
      match acc with
      | none => none
      | some (bk, bv) =>
        match v3ValLtBool bv p.2, v3ValLtBool p.2 bv with
        | some bvLtP, some pLtBv =>
          let better := if isMax then bvLtP else pLtBv
          let tied := !bvLtP && !pLtBv
          if better || (tied && p.1.toNat < bk.toNat) then some p else some (bk, bv)
        | _, _ => none
    match rest.foldl step (some (k0, v0)) with
    | some (bk, _) => .u64 bk
    | none         => .err

/-- Helper to evaluate `Vocab.Physics` (`OpticsPBR`, `CelStyle`, `Acoustics`) builtin calls
    over float-free `Fixed<S>` and `WRat` values (strictly matching `Wrela.Vocab.Physics`
    and `specs/v4/vocab_physics.wrela`). -/
def evalV3PhysicsBuiltin (fnName : String) (args : List V3Val) : Option V3Val :=
  let getFixedField (fs : List (String × V3Val)) (k : String) : Option (Nat × Int) :=
    match lookupStr fs k with
    | some (.fixed s r) => some (if 0 < s then s else 65536, r)
    | _                 => none
  let fixedMul (s : Nat) (a b : Int) : Int :=
    if 0 < s then (a * b).tdiv (Int.ofNat s) else a * b
  let fixedDiv (s : Nat) (a b : Int) : Int :=
    if b == 0 then 0 else if 0 < s then (a * Int.ofNat s).tdiv b else a.tdiv b
  match fnName, args with
  | "unit_channel", [.fixed s r] =>
    let sc : Int := Int.ofNat (if 0 < s then s else 65536)
    some (.bool (decide (0 ≤ r ∧ r ≤ sc)))
  | "clamp_nonneg", [.fixed s r] =>
    some (.fixed s (if r < 0 then 0 else r))
  | "dot3", [.structVal _ fa, .structVal _ fb] =>
    match getFixedField fa "x", getFixedField fa "y", getFixedField fa "z",
          getFixedField fb "x", getFixedField fb "y", getFixedField fb "z" with
    | some (s, ax), some (_, ay), some (_, az), some (_, bx), some (_, by_), some (_, bz) =>
      some (.fixed s (fixedMul s ax bx + fixedMul s ay by_ + fixedMul s az bz))
    | _, _, _, _, _, _ => some .err
  | "energy_conserving_brdf", [.structVal _ fmat] =>
    match lookupStr fmat "albedo", getFixedField fmat "roughness", getFixedField fmat "metallic" with
    | some (.structVal _ falb), some (sr, rough), some (sm, met) =>
      match getFixedField falb "r", getFixedField falb "g", getFixedField falb "b" with
      | some (s1, ar), some (s2, ag), some (s3, ab) =>
        let ok :=
          decide (0 ≤ ar ∧ ar ≤ Int.ofNat s1) &&
          decide (0 ≤ ag ∧ ag ≤ Int.ofNat s2) &&
          decide (0 ≤ ab ∧ ab ≤ Int.ofNat s3) &&
          decide (1024 ≤ rough ∧ rough ≤ Int.ofNat sr) &&
          decide (0 ≤ met ∧ met ≤ Int.ofNat sm)
        some (.bool ok)
      | _, _, _ => some .err
    | _, _, _ => some .err
  | "lambert_radiance", [.structVal _ falb, .structVal _ finc, .fixed sn ndotl] =>
    let cosPos := if ndotl < 0 then 0 else ndotl
    match getFixedField falb "r", getFixedField falb "g", getFixedField falb "b",
          getFixedField finc "r", getFixedField finc "g", getFixedField finc "b" with
    | some (s, ar), some (_, ag), some (_, ab), some (_, ir), some (_, ig), some (_, ib) =>
      let sc := if 0 < s then s else if 0 < sn then sn else 65536
      some (.structVal "SpectrumRGB"
        [ ("r", .fixed sc (fixedMul sc (fixedMul sc ar ir) cosPos))
        , ("g", .fixed sc (fixedMul sc (fixedMul sc ag ig) cosPos))
        , ("b", .fixed sc (fixedMul sc (fixedMul sc ab ib) cosPos)) ])
    | _, _, _, _, _, _ => some .err
  | "luminance", [.structVal _ fc] =>
    match getFixedField fc "r", getFixedField fc "g", getFixedField fc "b" with
    | some (s, r), some (_, g), some (_, b) =>
      some (.fixed s ((r * 2126 + g * 7152 + b * 722).tdiv 10000))
    | _, _, _ => some .err
  | "kajiya_radiance_bound", [.structVal _ fout, .structVal _ fex, epsVal] =>
    match v3ValToWRat? epsVal,
          lookupStr fout "r" >>= v3ValToWRat?, lookupStr fout "g" >>= v3ValToWRat?, lookupStr fout "b" >>= v3ValToWRat?,
          lookupStr fex "r" >>= v3ValToWRat?, lookupStr fex "g" >>= v3ValToWRat?, lookupStr fex "b" >>= v3ValToWRat? with
    | some eps, some or_, some og, some ob, some er, some eg, some eb =>
      let ok :=
        WRat.ble WRat.zero eps &&
        WRat.ble (WRat.abs (or_ - er)) eps &&
        WRat.ble (WRat.abs (og - eg)) eps &&
        WRat.ble (WRat.abs (ob - eb)) eps
      some (.bool ok)
    | _, _, _, _, _, _, _ => some .err
  | "valid_cel_palette", [.structVal _ fpal] =>
    match lookupStr fpal "band_count" >>= v3ValToNat?,
          lookupStr fpal "thresholds",
          getFixedField fpal "rim_edge_cutoff",
          getFixedField fpal "hysteresis" with
    | some bc, some (.arr ths), some (_, rim), some (_, hyst) =>
      let mono :=
        (List.range bc).all (fun i =>
          if i + 1 < bc then
            match ths[i]?, ths[i + 1]? with
            | some a, some b =>
              match v3ValOrd .lt a b with
              | .bool true => true
              | _          => false
            | _, _ => false
          else true)
      let ok :=
        decide (2 ≤ bc ∧ bc ≤ 4) &&
        decide (0 < rim ∧ rim < 32768) &&
        decide (0 ≤ hyst ∧ hyst ≤ 4096) &&
        mono
      some (.bool ok)
    | _, _, _, _ => some .err
  | "quantize_band", [lum, .structVal _ fpal] =>
    match lookupStr fpal "band_count" >>= v3ValToNat?, lookupStr fpal "thresholds" with
    | some bc, some (.arr ths) =>
      let rec countBands : Nat → Nat → Option Nat
        | 0, acc => some acc
        | k + 1, acc =>
          match ths[k]? with
          | none => none
          | some th =>
            match v3ValOrd .ge lum th with
            | .bool true  => countBands k (acc + 1)
            | .bool false => countBands k acc
            | _           => none
      match countBands bc 0 with
      | some c => some (.u64 (BitVec.ofNat 64 c))
      | none   => some .err
    | _, _ => some .err
  | "is_silhouette_edge", [.fixed _ ndotv, .structVal _ fpal] =>
    match getFixedField fpal "rim_edge_cutoff" with
    | some (_, rim) => some (.bool (decide (0 ≤ ndotv ∧ ndotv ≤ rim)))
    | none          => some .err
  | "is_silhouette_edge", [.structVal _ fn, .structVal _ fv, threshVal] =>
    match lookupStr fn "x" >>= v3ValToWRat?, lookupStr fn "y" >>= v3ValToWRat?, lookupStr fn "z" >>= v3ValToWRat?,
          lookupStr fv "x" >>= v3ValToWRat?, lookupStr fv "y" >>= v3ValToWRat?, lookupStr fv "z" >>= v3ValToWRat?,
          v3ValToWRat? threshVal with
    | some nx, some ny, some nz, some vx, some vy, some vz, some th =>
      some (.bool (Wrela.Vocab.CelStyle.isSilhouetteEdge ⟨nx, ny, nz⟩ ⟨vx, vy, vz⟩ th))
    | _, _, _, _, _, _, _ => some .err
  | "temporally_coherent", [prevB, nextB, .fixed _ delta, .structVal _ fpal] =>
    match getFixedField fpal "hysteresis", v3ValEqAux 16 prevB nextB with
    | some (_, hyst), some eqB =>
      if Int.ofNat delta.natAbs < hyst then some (.bool eqB) else some (.bool true)
    | _, _ => some .err
  | "cfl_stable", [.structVal _ fm] =>
    match getFixedField fm "wave_speed", getFixedField fm "grid_dx",
          getFixedField fm "dt", getFixedField fm "damping" with
    | some (s, ws), some (_, dx), some (_, dt), some (sd, damp) =>
      let ok :=
        decide (0 < ws ∧ 0 < dx ∧ 0 < dt ∧ fixedMul s ws dt ≤ dx ∧ 0 ≤ damp ∧ damp < Int.ofNat sd)
      some (.bool ok)
    | _, _, _, _ => some .err
  | "courant_sq", [.structVal _ fm] =>
    match getFixedField fm "wave_speed", getFixedField fm "grid_dx", getFixedField fm "dt" with
    | some (s, ws), some (_, dx), some (_, dt) =>
      let r := fixedDiv s (fixedMul s ws dt) dx
      some (.fixed s (fixedMul s r r))
    | _, _, _ => some .err
  | "wave_1d_step", [pPrev, pCurr, pLeft, pRight, .fixed s1 r2, .fixed s2 damp] =>
    match v3ValToInt? pPrev, v3ValToInt? pCurr, v3ValToInt? pLeft, v3ValToInt? pRight with
    | some pp, some pc, some pl, some pr =>
      let sc1 := if 0 < s1 then s1 else 65536
      let sc2 := if 0 < s2 then s2 else 65536
      let lap := pl - 2 * pc + pr
      let vel := pc - pp
      let accel := (r2 * lap).tdiv (Int.ofNat sc1)
      let loss := (damp * vel).tdiv (Int.ofNat sc2)
      some (.i64 (pc + vel + accel - loss))
    | _, _, _, _ => some .err
  | "passive_energy_bound", [eNext, ePrev] =>
    some (v3ValOrd .le eNext ePrev)
  | _, _ => none

/-- Check whether `e1` strictly happens-before `e2` across `traceEffects`:
    for every index `j` where `traceEffects[j]` matches `(name2, args2)`, there exists
    an earlier index `i < j` where `traceEffects[i]` matches `(name1, args1)`. -/
def checkHappensBeforeEvents (trace : List V3EffectEvent)
    (name1 : String) (args1 : List V3Val) (name2 : String) (args2 : List V3Val) : Bool :=
  let matchEv (ev : V3EffectEvent) (nm : String) (as : List V3Val) : Bool :=
    ev.name == nm &&
    match v3ValEqAux 16 (.arr ev.args) (.arr as) with
    | some true => true
    | _         => false
  let rec go : List V3EffectEvent → Bool → Bool
    | [], _ => true
    | ev :: rest, seen1 =>
      let seen1' := seen1 || matchEv ev name1 args1
      if matchEv ev name2 args2 then
        if seen1 then go rest seen1' else false
      else
        go rest seen1'
  go trace false

/-- Evaluate a builtin function call (after evaluating arguments).
    Returns `none` if `fnName` is not a known builtin so caller can check `env.defs`
    or fail-closed to `.err`. -/
def evalV3Builtin (env : V3Env) (fnName : String) (args : List V3Val) : Option V3Val :=
  match evalV3PhysicsBuiltin fnName args with
  | some v => some v
  | none =>
    match fnName, args with
    | "popcount", [.u64 w] => some (.u64 (BitVec.ofNat 64 (popcountNat w)))
    | "popcount", [.u8 b] =>
      if b < 256 then some (.u64 (BitVec.ofNat 64 (popcountNat (BitVec.ofNat 64 b))))
      else some .err
    | "bit", [.u64 w, idxVal] =>
      match v3ValToNat? idxVal with
      | some b => some (.bool (b < 64 && w.getLsbD b))
      | none   => some .err
    | "set_bit", [.u64 w, idxVal] =>
      match v3ValToNat? idxVal with
      | some b => some (.u64 (if b < 64 then w ||| (1#64 <<< b) else w))
      | none   => some .err
    | "clear_bit", [.u64 w, idxVal] =>
      match v3ValToNat? idxVal with
      | some b => some (.u64 (if b < 64 then w &&& ~~~(1#64 <<< b) else w))
      | none   => some .err
    | "abs", [.i64 n] => some (.i64 (Int.ofNat n.natAbs))
    | "abs", [.fixed s r] => some (.fixed s (Int.ofNat r.natAbs))
    | "abs", [.rat n d] => if 0 < d then some (.rat (Int.ofNat n.natAbs) d) else some .err
    | "abs", [.u64 w] => some (.u64 w)
    | "abs", [.u8 b] => if b < 256 then some (.u8 b) else some .err
    | "min", [a, b] =>
      match v3ValOrd .le a b with
      | .bool true  => some a
      | .bool false => some b
      | _           => some .err
    | "max", [a, b] =>
      match v3ValOrd .le a b with
      | .bool true  => some b
      | .bool false => some a
      | _           => some .err
    | "argmax", [.map entries] => some (v3ArgExtremum true entries)
    | "argmax", [.arr xs] =>
      let indexed := (List.range xs.length).zipWith (fun i v => (BitVec.ofNat 64 i, v)) xs
      some (v3ArgExtremum true indexed)
    | "argmax", [.bytes bs] =>
      let indexed := (List.range bs.length).zipWith (fun i b => (BitVec.ofNat 64 i, V3Val.u8 b.toNat)) bs
      some (v3ArgExtremum true indexed)
    | "argmin", [.map entries] => some (v3ArgExtremum false entries)
    | "argmin", [.arr xs] =>
      let indexed := (List.range xs.length).zipWith (fun i v => (BitVec.ofNat 64 i, v)) xs
      some (v3ArgExtremum false indexed)
    | "argmin", [.bytes bs] =>
      let indexed := (List.range bs.length).zipWith (fun i b => (BitVec.ofNat 64 i, V3Val.u8 b.toNat)) bs
      some (v3ArgExtremum false indexed)
    | "fixed_raw", [.i64 n] => some (.fixed 0 n)
    | "fixed_raw", [.u64 w] => some (.fixed 0 (I64.toSignedInt w))
    | "fixed_raw", [.u8 b] => if b < 256 then some (.fixed 0 (Int.ofNat b)) else some .err
    | "fixed_raw", [.fixed _ r] => some (.fixed 0 r)
    | "to_i64", [.fixed s r] => some (.i64 (if 0 < s then r.tdiv (Int.ofNat s) else r))
    | "to_i64", [.i64 n] => some (.i64 n)
    | "to_i64", [.u64 w] => some (.i64 (I64.toSignedInt w))
    | "to_i64", [.u8 b] => if b < 256 then some (.i64 (Int.ofNat b)) else some .err
    | "to_i64", [.rat n d] => if 0 < d then some (.i64 (n.tdiv (Int.ofNat d))) else some .err
    | "to_real", [.fixed s r] => some (if 0 < s then .rat r s else .rat r 1)
    | "to_real", [.rat n d] => if 0 < d then some (.rat n d) else some .err
    | "to_real", [.i64 n] => some (.rat n 1)
    | "to_real", [.u64 w] => some (.rat (Int.ofNat w.toNat) 1)
    | "to_real", [.u8 b] => if b < 256 then some (.rat (Int.ofNat b) 1) else some .err
    | "contains", [.arr xs, elem] =>
      let rec checkAny : List V3Val → V3Val
        | [] => .bool false
        | x :: rest =>
          match v3ValEqAux 16 x elem with
          | some true  => .bool true
          | some false => checkAny rest
          | none       => .err
      some (checkAny xs)
    | "contains", [.bytes bs, elem] =>
      match v3ValToNat? elem with
      | some n => some (.bool (bs.any (fun b => b.toNat == n)))
      | none   => some .err
    | "contains", [.map entries, .u64 k] =>
      some (.bool (entries.any (fun p => p.1 == k)))
    | "sum", [.arr xs] =>
      match xs with
      | [] => some (.u64 0#64)
      | x0 :: rest =>
        let init : V3Val := match x0 with
          | .u8 b => if b < 256 then .u64 (BitVec.ofNat 64 b) else .err
          | _     => x0
        some (rest.foldl (fun acc v => v3EvalArithBit .add acc v) init)
    | "sum", [.bytes bs] =>
      some (.u64 (BitVec.ofNat 64 (bs.foldl (fun acc b => acc + b.toNat) 0)))
    | "sum", [.map entries] =>
      match entries with
      | [] => some (.u64 0#64)
      | (_, v0) :: rest =>
        some (rest.foldl (fun acc p => v3EvalArithBit .add acc p.2) v0)
    | "pow_mod", [.u64 b, .u64 e, .u64 m] =>
      if m.toNat == 0 then some .err
      else some (.u64 (BitVec.ofNat 64 (powModNat b.toNat e.toNat m.toNat)))
    | "bag_size", [.arr counts] =>
      let rec go : List V3Val → Nat → V3Val
        | [], acc => .u64 (BitVec.ofNat 64 acc)
        | .u64 c :: rest, acc => go rest (acc + c.toNat)
        | _, _ => .err
      some (go counts 0)
    | "bag_count", [.arr counts, .enumVal en vn []] =>
      match env.enums.find? (fun e => e.name == en) with
      | none => some .err
      | some ed =>
        match ed.variants.findIdx? (fun p => p.1 == vn) with
        | some idx => some (counts.getD idx (.u64 0#64))
        | none     => some .err
    | "bag_count", [.arr counts, idxVal] =>
      match v3ValToNat? idxVal with
      | some idx => some (counts.getD idx (.u64 0#64))
      | none     => some .err
    | "bag_from_counts", xs =>
      if xs.all (fun v => match v with | .u64 _ => true | _ => false) then some (.arr xs)
      else some .err
    | "always", [.bool b] => some (.bool b)
    | "ok", [v] => some (.enumVal "Result" "Ok" [v])
    | "some", [v] => some (.enumVal "Option" "Some" [v])
    | _, _ => none

/-- Look up a nullary enum variant by bare variant name across declared enums. -/
def lookupNullaryEnumVar (enums : List V3EnumDecl) (name : String) : Option V3Val :=
  enums.findSome? (fun ed =>
    match ed.variants.find? (fun p => p.1 == name && p.2.isEmpty) with
    | some _ => some (.enumVal ed.name name [])
    | none   => none)

/-- Map an option-returning function across a list, failing closed on the first `none`. -/
private def mapOptionM {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x with
    | none => none
    | some y => (mapOptionM f xs).map (y :: ·)

private def evalForallRangeAux (evalStep : Nat → V3Val) : Nat → Nat → V3Val
  | 0, _ => .bool true
  | k + 1, cur =>
    match evalStep cur with
    | .bool true  => evalForallRangeAux evalStep k (cur + 1)
    | .bool false => .bool false
    | _           => .err

private def evalExistsRangeAux (evalStep : Nat → V3Val) : Nat → Nat → V3Val
  | 0, _ => .bool false
  | k + 1, cur =>
    match evalStep cur with
    | .bool true  => .bool true
    | .bool false => evalExistsRangeAux evalStep k (cur + 1)
    | _           => .err

private def evalSumRangeAux (evalStep : Nat → V3Val) : Nat → Nat → Option V3Val → V3Val
  | 0, _, none       => .u64 0#64
  | 0, _, some acc   => acc
  | k + 1, cur, accO =>
    match evalStep cur with
    | .err => .err
    | v    =>
      let vNorm := match v with
        | .u8 b => if b < 256 then .u64 (BitVec.ofNat 64 b) else .err
        | _     => v
      match accO with
      | none     => evalSumRangeAux evalStep k (cur + 1) (some vNorm)
      | some acc =>
        match v3EvalArithBit .add acc vNorm with
        | .err => .err
        | acc' => evalSumRangeAux evalStep k (cur + 1) (some acc')

private def evalCountRangeAux (evalStep : Nat → V3Val) : Nat → Nat → Nat → V3Val
  | 0, _, acc => .u64 (BitVec.ofNat 64 acc)
  | k + 1, cur, acc =>
    match evalStep cur with
    | .bool true  => evalCountRangeAux evalStep k (cur + 1) (acc + 1)
    | .bool false => evalCountRangeAux evalStep k (cur + 1) acc
    | _           => .err

/-- Exact, total, fail-closed fuel-bounded operational evaluator for `V3Expr`.
    - Fuel exhaustion, unknown variables/functions, out-of-bounds indices, and type errors
      ALL return `V3Val.err`.
    - Short-circuits boolean `&&`, `||`, `->`, and `ite` ONLY after the guard evaluates to
      a genuine `.bool b` (never on `.err`!). -/
def evalV3Expr : Nat → V3Env → V3Expr → V3Val
  | 0, _, _ => .err
  | _ + 1, _, .u64Lit v => .u64 v
  | _ + 1, _, .i64Lit v => .i64 v
  | _ + 1, _, .ratLit num den => if 0 < den then .rat num den else .err
  | _ + 1, _, .boolLit b => .bool b
  | _ + 1, _, .unitLit => .unit
  | _ + 1, _, .strLit s => .bytes (s.toList.map (fun c => UInt8.ofNat c.toNat))
  | _ + 1, env, .var name =>
    match lookupStr env.vars name with
    | some v => v
    | none   => (lookupNullaryEnumVar env.enums name).getD .err
  | fuel + 1, env, .old inner =>
    evalV3Expr fuel { env with vars := env.oldVars ++ env.vars } inner
  | fuel + 1, env, .unOp op e =>
    match op, evalV3Expr fuel env e with
    | .not, .bool b => .bool (!b)
    | .neg, .i64 n => .i64 (-n)
    | .neg, .u64 w => .i64 (-(Int.ofNat w.toNat))
    | .neg, .rat n d => if 0 < d then .rat (-n) d else .err
    | .neg, .fixed s r => .fixed s (-r)
    | .bitNot, .u64 w => .u64 (~~~w)
    | .bitNot, .u8 b => if b < 256 then .u8 (255 - b) else .err
    | _, _ => .err
  | fuel + 1, env, .binOp .and lhs rhs =>
    match evalV3Expr fuel env lhs with
    | .bool false => .bool false
    | .bool true  =>
      match evalV3Expr fuel env rhs with
      | .bool b => .bool b
      | _       => .err
    | _ => .err
  | fuel + 1, env, .binOp .or lhs rhs =>
    match evalV3Expr fuel env lhs with
    | .bool true  => .bool true
    | .bool false =>
      match evalV3Expr fuel env rhs with
      | .bool b => .bool b
      | _       => .err
    | _ => .err
  | fuel + 1, env, .binOp .implies lhs rhs =>
    match evalV3Expr fuel env lhs with
    | .bool false => .bool true
    | .bool true  =>
      match evalV3Expr fuel env rhs with
      | .bool b => .bool b
      | _       => .err
    | _ => .err
  | fuel + 1, env, .binOp .iff lhs rhs =>
    match evalV3Expr fuel env lhs, evalV3Expr fuel env rhs with
    | .bool a, .bool b => .bool (a == b)
    | _, _             => .err
  | fuel + 1, env, .binOp .eq lhs rhs =>
    match v3ValEqAux 32 (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs) with
    | some b => .bool b
    | none   => .err
  | fuel + 1, env, .binOp .ne lhs rhs =>
    match v3ValEqAux 32 (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs) with
    | some b => .bool (!b)
    | none   => .err
  | fuel + 1, env, .binOp .lt lhs rhs => v3ValOrd .lt (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs)
  | fuel + 1, env, .binOp .le lhs rhs => v3ValOrd .le (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs)
  | fuel + 1, env, .binOp .gt lhs rhs => v3ValOrd .gt (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs)
  | fuel + 1, env, .binOp .ge lhs rhs => v3ValOrd .ge (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs)
  | fuel + 1, env, .binOp op lhs rhs =>
    v3EvalArithBit op (evalV3Expr fuel env lhs) (evalV3Expr fuel env rhs)
  | fuel + 1, env, .ite cond thenE elseE =>
    match evalV3Expr fuel env cond with
    | .bool true  => evalV3Expr fuel env thenE
    | .bool false => evalV3Expr fuel env elseE
    | _           => .err
  | fuel + 1, env, .letIn name val body =>
    match evalV3Expr fuel env val with
    | .err => .err
    | v    => evalV3Expr fuel (env.bind name v) body
  | fuel + 1, env, .index base idx =>
    let bv := evalV3Expr fuel env base
    let iv := evalV3Expr fuel env idx
    match bv, v3ValToNat? iv with
    | .bytes bs, some i =>
      match bs[i]? with
      | some b => .u8 b.toNat
      | none   => .err
    | .arr xs, some i =>
      match xs[i]? with
      | some v => v
      | none   => .err
    | .map entries, some i =>
      let k := BitVec.ofNat 64 i
      match lookupMapU64 entries k with
      | some v => v
      | none   => if i < V3_MAP_SLOTS then .u64 0#64 else .err
    | _, _ => .err
  | fuel + 1, env, .field base fieldName =>
    match evalV3Expr fuel env base with
    | .structVal _ fields => (lookupStr fields fieldName).getD .err
    | _ => .err
  | fuel + 1, env, .len inner =>
    match evalV3Expr fuel env inner with
    | .bytes bs => .u64 (BitVec.ofNat 64 bs.length)
    | .arr xs   => .u64 (BitVec.ofNat 64 xs.length)
    | .map es   => .u64 (BitVec.ofNat 64 es.length)
    | _         => .err
  | fuel + 1, env, .structLit name fields =>
    let evalOne : String × V3Expr → Option (String × V3Val) := fun (fn, fe) =>
      match evalV3Expr fuel env fe with
      | .err => none
      | v    => some (fn, v)
    match mapOptionM evalOne fields with
    | none    => .err
    | some vs =>
      match env.structs.find? (fun s => s.name == name) with
      | some sd =>
        let ordered := sd.fields.map (fun ft =>
          match lookupStr vs ft.1 with
          | some fv => (ft.1, coerceV3ValToType env.structs env.enums 8 fv ft.2)
          | none    => (ft.1, .err))
        if ordered.any (fun p => match p.2 with | .err => true | _ => false) then .err
        else .structVal name ordered
      | none => .structVal name vs
  | fuel + 1, env, .arrayLit elems =>
    let evalOne : V3Expr → Option V3Val := fun e =>
      match evalV3Expr fuel env e with
      | .err => none
      | v    => some v
    match mapOptionM evalOne elems with
    | none    => .err
    | some vs => .arr vs
  | fuel + 1, env, .enumLit enumName variantName args =>
    let evalOne : V3Expr → Option V3Val := fun e =>
      match evalV3Expr fuel env e with
      | .err => none
      | v    => some v
    match mapOptionM evalOne args with
    | none    => .err
    | some vs => .enumVal enumName variantName vs
  | fuel + 1, env, .call "happens_before" [e1, e2] =>
    let evalOne : V3Expr → Option V3Val := fun e =>
      match evalV3Expr fuel env e with
      | .err => none
      | v    => some v
    match e1, e2 with
    | .call n1 a1, .call n2 a2 =>
      match mapOptionM evalOne a1, mapOptionM evalOne a2 with
      | some v1, some v2 => .bool (checkHappensBeforeEvents env.traceEffects n1 v1 n2 v2)
      | _, _             => .err
    | _, _ =>
      match evalV3Expr fuel env e1, evalV3Expr fuel env e2 with
      | .err, _ => .err
      | _, .err => .err
      | v1, v2  => .bool (checkHappensBeforeEvents env.traceEffects "" [v1] "" [v2])
  | fuel + 1, env, .call "always" [p] =>
    match evalV3Expr fuel env p with
    | .bool b => .bool b
    | _       => .err
  | fuel + 1, env, .call fnName args =>
    let evalOne : V3Expr → Option V3Val := fun e =>
      match evalV3Expr fuel env e with
      | .err => none
      | v    => some v
    match mapOptionM evalOne args with
    | none => .err
    | some argVals =>
      -- Check user-defined `def` declarations first, then built-in functions; else fail-closed `.err`.
      match env.defs.find? (fun d => d.name == fnName) with
      | some defDecl =>
        if argVals.length == defDecl.params.length then
          let bindings := defDecl.params.zipWith (fun p v =>
            (p.1, coerceV3ValToType env.structs env.enums 8 v p.2)) argVals
          let res := evalV3Expr fuel (env.bindMany bindings) defDecl.body
          coerceV3ValToType env.structs env.enums 8 res defDecl.retTy
        else .err
      | none =>
        (evalV3Builtin env fnName argVals).getD .err
  | fuel + 1, env, .forallRange varName lo hi body =>
    match v3ValToNat? (evalV3Expr fuel env lo), v3ValToNat? (evalV3Expr fuel env hi) with
    | some l, some h =>
      evalForallRangeAux (fun cur => evalV3Expr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l
    | _, _ => .err
  | fuel + 1, env, .existsRange varName lo hi body =>
    match v3ValToNat? (evalV3Expr fuel env lo), v3ValToNat? (evalV3Expr fuel env hi) with
    | some l, some h =>
      evalExistsRangeAux (fun cur => evalV3Expr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l
    | _, _ => .err
  | fuel + 1, env, .sumRange varName lo hi body =>
    match v3ValToNat? (evalV3Expr fuel env lo), v3ValToNat? (evalV3Expr fuel env hi) with
    | some l, some h =>
      evalSumRangeAux (fun cur => evalV3Expr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l none
    | _, _ => .err
  | fuel + 1, env, .countRange varName lo hi body =>
    match v3ValToNat? (evalV3Expr fuel env lo), v3ValToNat? (evalV3Expr fuel env hi) with
    | some l, some h =>
      evalCountRangeAux (fun cur => evalV3Expr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l 0
    | _, _ => .err
  | fuel + 1, env, .causalDo varName val target =>
    match evalV3Expr fuel env val with
    | .err => .err
    | v    => evalV3Expr fuel (env.bind varName v) target
  | _ + 1, env, .hyperField runVar fieldName =>
    (lookupStr env.vars (runVar ++ "." ++ fieldName)).getD .err
  | _ + 1, _, .forallTyped _ _ _ => .err
  | _ + 1, _, .existsTyped _ _ _ => .err

/-- Detects whether an expression contains a non-finite typed quantifier (`forallTyped` / `existsTyped`)
    requiring propositional lifting in `evalV3Pred`. -/
def v3ExprHasTypedQuant : V3Expr → Bool
  | .forallTyped _ _ _ => true
  | .existsTyped _ _ _ => true
  | .old e => v3ExprHasTypedQuant e
  | .unOp _ e => v3ExprHasTypedQuant e
  | .binOp _ l r => v3ExprHasTypedQuant l || v3ExprHasTypedQuant r
  | .ite c t e => v3ExprHasTypedQuant c || v3ExprHasTypedQuant t || v3ExprHasTypedQuant e
  | .letIn _ v b => v3ExprHasTypedQuant v || v3ExprHasTypedQuant b
  | .forallRange _ lo hi b => v3ExprHasTypedQuant lo || v3ExprHasTypedQuant hi || v3ExprHasTypedQuant b
  | .existsRange _ lo hi b => v3ExprHasTypedQuant lo || v3ExprHasTypedQuant hi || v3ExprHasTypedQuant b
  | .causalDo _ v t => v3ExprHasTypedQuant v || v3ExprHasTypedQuant t
  | _ => false

/-- Strictly fail-closed propositional predicate denotation for `V3Expr`:
    - For ALL expressions without `forallTyped`/`existsTyped`, holds IFF
      `evalV3Expr fuel env e = .bool true` (so `.err` or any malformed expression is ALWAYS `False`!).
    - For expressions containing `forallTyped`/`existsTyped`, lifts quantifiers over `V3Val.hasType`
      while preserving strict fail-closedness on every guard and subexpression. -/
def evalV3PredAux : Nat → V3Env → V3Expr → Prop
  | 0, _, _ => False
  | fuel + 1, env, e =>
    if !v3ExprHasTypedQuant e then
      evalV3Expr (fuel + 1) env e = .bool true
    else
      match e with
      | .forallTyped varName ty body =>
        ∀ v : V3Val, V3Val.hasType env.structs env.enums v ty →
          evalV3PredAux fuel (env.bind varName v) body
      | .existsTyped varName ty body =>
        ∃ v : V3Val, V3Val.hasType env.structs env.enums v ty ∧
          evalV3PredAux fuel (env.bind varName v) body
      | .forallRange varName lo hi body =>
        ∃ l h : Nat,
          v3ValToNat? (evalV3Expr fuel env lo) = some l ∧
          v3ValToNat? (evalV3Expr fuel env hi) = some h ∧
          ∀ j : Nat, l ≤ j → j < h →
            evalV3PredAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body
      | .existsRange varName lo hi body =>
        ∃ l h : Nat,
          v3ValToNat? (evalV3Expr fuel env lo) = some l ∧
          v3ValToNat? (evalV3Expr fuel env hi) = some h ∧
          ∃ j : Nat, l ≤ j ∧ j < h ∧
            evalV3PredAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body
      | .letIn name val body =>
        let v := evalV3Expr fuel env val
        v ≠ .err ∧ evalV3PredAux fuel (env.bind name v) body
      | .causalDo varName val target =>
        let v := evalV3Expr fuel env val
        v ≠ .err ∧ evalV3PredAux fuel (env.bind varName v) target
      | .binOp .and lhs rhs =>
        evalV3PredAux fuel env lhs ∧ evalV3PredAux fuel env rhs
      | .binOp .implies lhs rhs =>
        match evalV3Expr fuel env lhs with
        | .bool false => True
        | .bool true  => evalV3PredAux fuel env rhs
        | _           => False
      | .ite cond thenE elseE =>
        match evalV3Expr fuel env cond with
        | .bool true  => evalV3PredAux fuel env thenE
        | .bool false => evalV3PredAux fuel env elseE
        | _           => False
      | .old inner =>
        evalV3PredAux fuel { env with vars := env.oldVars ++ env.vars } inner
      | _ =>
        evalV3Expr (fuel + 1) env e = .bool true

/-- Top-level fail-closed predicate denotation at default fuel `V3_EVAL_FUEL`. -/
def evalV3Pred (env : V3Env) (e : V3Expr) : Prop :=
  evalV3PredAux V3_EVAL_FUEL env e

/-- Fail-closed soundness lemma: any quantifier-free expression evaluating to `.err`
    ALWAYS evaluates to `False` under `evalV3Pred`. -/
theorem evalV3Pred_of_err_false (env : V3Env) (e : V3Expr)
    (hnoq : v3ExprHasTypedQuant e = false)
    (herr : evalV3Expr V3_EVAL_FUEL env e = .err) :
    ¬ evalV3Pred env e := by
  intro hp
  unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux at hp
  simp only [hnoq, Bool.not_false, ↓reduceIte] at hp
  change evalV3Expr V3_EVAL_FUEL env e = .bool true at hp
  rw [herr] at hp
  cases hp

/-- Evaluate a list of `V3ParamDecl`s sequentially into `(name, val)` bindings. -/
def evalV3Params (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (defs : List V3DefDecl) (params : List V3ParamDecl) : List (String × V3Val) :=
  params.foldl (fun acc p =>
    let env : V3Env := { vars := acc, defs := defs, structs := structs, enums := enums }
    let raw := evalV3Expr V3_EVAL_FUEL env p.val
    let v := coerceV3ValToType structs enums 8 raw p.ty
    (p.name, v) :: acc) []

/-- Check that every parameter in `params` evaluates cleanly and satisfies its declared type. -/
def v3ParamsValid (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (defs : List V3DefDecl) (params : List V3ParamDecl) : Prop :=
  let envVars := evalV3Params structs enums defs params
  ∀ p ∈ params, ∃ v, lookupStr envVars p.name = some v ∧ V3Val.hasType structs enums v p.ty

/-! ============================================================================
    Section 4: Fixed, Spec-Derived RV64IM ABI (ZERO Existential Caller-Chosen Codec!)
    ============================================================================ -/

/-- Returns `true` iff a `V3Type` fits in a single scalar RV64 register (`x10`/`x11`). -/
def isV3SingleScalarType (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → Bool
  | 0, _ => false
  | fuel + 1, .graded _ _ inner => isV3SingleScalarType structs enums fuel inner
  | _ + 1, .u64 | _ + 1, .i64 | _ + 1, .u8 | _ + 1, .bool | _ + 1, .unit
  | _ + 1, .fixed _ | _ + 1, .bitset _ | _ + 1, .specLevel _ | _ + 1, .chan _ => true
  | _ + 1, .named name =>
    match enums.find? (fun e => e.name == name) with
    | some ed => ed.variants.all (fun p => p.2.isEmpty)
    | none    => false
  | _, _ => false

/-- Returns `true` iff a `V3Type` is passed in RAM (`IN_BASE`) rather than scalar metadata registers. -/
def isV3MemoryArgType (structs : List V3StructDecl) (enums : List V3EnumDecl) (ty : V3Type) : Bool :=
  !isV3SingleScalarType structs enums V3_TYPE_FUEL ty

/-- Deterministic, spec-derived RV64IM word serializer for `V3Val`.
    - `Bytes` -> `Wrela.Core.DataAndStreams.packBytesToU64` (`[len] ++ packChunksLE bs`)
    - `U64` / `Bitset<W>` -> `[w]`
    - `U8` -> `[BitVec.ofNat 64 b]`
    - `I64` / `Fixed<S>` -> `[I64.ofSignedInt n]`
    - `Bool` -> `[0#64 | 1#64]`, `Unit` -> `[0#64]`
    - `Enum` -> `[variantIdx] ++ args`
    - `Struct` -> field concatenation in declaration order
    - Fixed `Array<T>[N]` (`min = max`) -> element concatenation
    - Variable `Array<T>[min..max]` -> `[len] ++ elements`
    - `Map<U64, V>` -> canonical fixed 4-slot table (`V3_MAP_SLOTS = 4` values for keys `0..3`). -/
def encodeV3ValAux (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → V3Val → List Word
  | 0, _, _ => []
  | fuel + 1, .graded _ _ inner, v => encodeV3ValAux structs enums fuel inner v
  | _ + 1, .u64, .u64 w => [w]
  | _ + 1, .bitset _, .u64 w => [w]
  | _ + 1, .u8, .u8 b => [BitVec.ofNat 64 b]
  | _ + 1, .i64, .i64 n => [I64.ofSignedInt n]
  | _ + 1, .fixed _, .fixed _ r => [I64.ofSignedInt r]
  | _ + 1, .bool, .bool b => [if b then 1#64 else 0#64]
  | _ + 1, .unit, .unit => [0#64]
  | _ + 1, .rat, .rat num den => [I64.ofSignedInt num, BitVec.ofNat 64 den]
  | _ + 1, .realEps _ _, .rat num den => [I64.ofSignedInt num, BitVec.ofNat 64 den]
  | _ + 1, .realEps _ _, .fixed s r => [I64.ofSignedInt r, BitVec.ofNat 64 s]
  | _ + 1, .bytes _ _, .bytes bs => packBytesToU64 bs
  | fuel + 1, .array elem minLen maxLen, .arr xs =>
    let body := (xs.map (encodeV3ValAux structs enums fuel elem)).flatten
    if minLen == maxLen then body else BitVec.ofNat 64 xs.length :: body
  | fuel + 1, .map _ valTy, .map entries =>
    let dVal := defaultV3Val structs enums fuel valTy
    ((List.range V3_MAP_SLOTS).map (fun k =>
      let v := (lookupMapU64 entries (BitVec.ofNat 64 k)).getD dVal
      encodeV3ValAux structs enums fuel valTy v)).flatten
  | fuel + 1, .set elem, .arr xs =>
    BitVec.ofNat 64 xs.length :: (xs.map (encodeV3ValAux structs enums fuel elem)).flatten
  | _ + 1, .option _, .enumVal "Option" "None" [] => [0#64]
  | fuel + 1, .option inner, .enumVal "Option" "Some" [v] =>
    1#64 :: encodeV3ValAux structs enums fuel inner v
  | fuel + 1, .result okTy _, .enumVal "Result" "Ok" [v] =>
    0#64 :: encodeV3ValAux structs enums fuel okTy v
  | fuel + 1, .result _ errTy, .enumVal "Result" "Err" [e] =>
    1#64 :: encodeV3ValAux structs enums fuel errTy e
  | fuel + 1, .named name, .structVal _ fvals =>
    match structs.find? (fun s => s.name == name) with
    | none => []
    | some sd =>
      (sd.fields.map (fun ft =>
        match lookupStr fvals ft.1 with
        | some fv => encodeV3ValAux structs enums fuel ft.2 fv
        | none    => [])).flatten
  | fuel + 1, .named name, .enumVal _ vname args =>
    match enums.find? (fun e => e.name == name) with
    | none => []
    | some ed =>
      match ed.variants.findIdx? (fun p => p.1 == vname),
            ed.variants.find? (fun p => p.1 == vname) with
      | some idx, some (_, argTys) =>
        BitVec.ofNat 64 idx :: (argTys.zipWith (encodeV3ValAux structs enums fuel) args).flatten
      | _, _ => []
  | _ + 1, .entropy _, .arr xs =>
    xs.map (fun x => match x with | .u64 w => w | _ => 0#64)
  | _ + 1, .entropy _, .bytes bs => packBytesToU64 bs
  | fuel + 1, .dist inner, .arr xs =>
    BitVec.ofNat 64 xs.length :: (xs.map (encodeV3ValAux structs enums fuel inner)).flatten
  | _ + 1, .specLevel _, .u64 w => [w]
  | _ + 1, .bag _, .arr xs =>
    xs.map (fun x => match x with | .u64 w => w | _ => 0#64)
  | _ + 1, .chan _, .u64 w => [w]
  | _, _, _ => []

/-- Top-level fixed RV64IM encoder for a `V3Val` at its declared `V3Type`. -/
def encodeV3Val (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (ty : V3Type) (v : V3Val) : List Word :=
  encodeV3ValAux structs enums V3_TYPE_FUEL ty v

private def decSeqN {α σ : Type} (step : σ → Option (α × σ)) : Nat → σ → Option (List α × σ)
  | 0, cur => some ([], cur)
  | k + 1, cur =>
    match step cur with
    | none => none
    | some (v, cur') =>
      match decSeqN step k cur' with
      | none => none
      | some (vs, fin) => some (v :: vs, fin)

private def decSeqMapSlots {σ : Type} (step : σ → Option (V3Val × σ)) :
    Nat → Nat → σ → Option (List (U64 × V3Val) × σ)
  | 0, _, cur => some ([], cur)
  | k + 1, idx, cur =>
    match step cur with
    | none => none
    | some (v, cur') =>
      match decSeqMapSlots step k (idx + 1) cur' with
      | none => none
      | some (es, fin) => some ((BitVec.ofNat 64 idx, v) :: es, fin)

private def decSeqFields {σ : Type} (step : V3Type → σ → Option (V3Val × σ)) :
    List (String × V3Type) → σ → Option (List (String × V3Val) × σ)
  | [], cur => some ([], cur)
  | (fn, ft) :: restF, cur =>
    match step ft cur with
    | none => none
    | some (v, cur') =>
      match decSeqFields step restF cur' with
      | none => none
      | some (fvs, fin) => some ((fn, v) :: fvs, fin)

private def decSeqTypes {σ : Type} (step : V3Type → σ → Option (V3Val × σ)) :
    List V3Type → σ → Option (List V3Val × σ)
  | [], cur => some ([], cur)
  | t :: restT, cur =>
    match step t cur with
    | none => none
    | some (v, cur') =>
      match decSeqTypes step restT cur' with
      | none => none
      | some (vs, fin) => some (v :: vs, fin)

/-- Deterministic, spec-derived prefix-free RV64IM word decoder for `V3Val`. -/
def decodeV3ValAux (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → List Word → Option (V3Val × List Word)
  | 0, _, _ => none
  | fuel + 1, .graded _ _ inner, ws => decodeV3ValAux structs enums fuel inner ws
  | _ + 1, .u64, w :: rest => some (.u64 w, rest)
  | _ + 1, .bitset width, w :: rest =>
    if width ≤ 64 && (width == 64 || w.toNat < 2 ^ width) then some (.u64 w, rest) else none
  | _ + 1, .u8, w :: rest =>
    if w.toNat < 256 then some (.u8 w.toNat, rest) else none
  | _ + 1, .i64, w :: rest => some (.i64 (I64.toSignedInt w), rest)
  | _ + 1, .fixed scale, w :: rest =>
    if 0 < scale then some (.fixed scale (I64.toSignedInt w), rest) else none
  | _ + 1, .bool, w :: rest =>
    if w == 0#64 then some (.bool false, rest)
    else if w == 1#64 then some (.bool true, rest)
    else none
  | _ + 1, .unit, _ :: rest => some (.unit, rest)
  | _ + 1, .rat, wNum :: wDen :: rest =>
    if 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, rest) else none
  | _ + 1, .realEps _ epsDen, wNum :: wDen :: rest =>
    if 0 < epsDen && 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, rest) else none
  | _ + 1, .bytes minLen maxLen, lenW :: rest =>
    let n := lenW.toNat
    let chunks := (n + 7) / 8
    if minLen ≤ n && n ≤ maxLen && chunks ≤ rest.length then
      some (.bytes (unpackU64ToBytes (lenW :: rest.take chunks)), rest.drop chunks)
    else none
  | fuel + 1, .array elem minLen maxLen, ws =>
    if minLen == maxLen then
      (decSeqN (decodeV3ValAux structs enums fuel elem) minLen ws).map (fun p => (.arr p.1, p.2))
    else
      match ws with
      | [] => none
      | lenW :: rest =>
        let n := lenW.toNat
        if minLen ≤ n && n ≤ maxLen then
          (decSeqN (decodeV3ValAux structs enums fuel elem) n rest).map (fun p => (.arr p.1, p.2))
        else none
  | fuel + 1, .map _ valTy, ws =>
    (decSeqMapSlots (decodeV3ValAux structs enums fuel valTy) V3_MAP_SLOTS 0 ws).map
      (fun p => (.map p.1, p.2))
  | fuel + 1, .set elem, lenW :: rest =>
    (decSeqN (decodeV3ValAux structs enums fuel elem) lenW.toNat rest).map
      (fun p => (.arr p.1, p.2))
  | _ + 1, .option _, 0#64 :: rest => some (.enumVal "Option" "None" [], rest)
  | fuel + 1, .option inner, 1#64 :: rest =>
    (decodeV3ValAux structs enums fuel inner rest).map (fun p => (.enumVal "Option" "Some" [p.1], p.2))
  | fuel + 1, .result okTy _, 0#64 :: rest =>
    (decodeV3ValAux structs enums fuel okTy rest).map (fun p => (.enumVal "Result" "Ok" [p.1], p.2))
  | fuel + 1, .result _ errTy, 1#64 :: rest =>
    (decodeV3ValAux structs enums fuel errTy rest).map (fun p => (.enumVal "Result" "Err" [p.1], p.2))
  | fuel + 1, .named name, ws =>
    match structs.find? (fun s => s.name == name) with
    | some sd =>
      (decSeqFields (decodeV3ValAux structs enums fuel) sd.fields ws).map
        (fun p => (.structVal name p.1, p.2))
    | none =>
      match enums.find? (fun e => e.name == name), ws with
      | some ed, tagW :: rest =>
        match ed.variants[tagW.toNat]? with
        | none => none
        | some (vname, argTys) =>
          (decSeqTypes (decodeV3ValAux structs enums fuel) argTys rest).map
            (fun p => (.enumVal name vname p.1, p.2))
      | _, _ => none
  | _ + 1, .entropy len, ws =>
    if len ≤ ws.length then
      some (.arr ((ws.take len).map V3Val.u64), ws.drop len)
    else none
  | fuel + 1, .dist inner, lenW :: rest =>
    (decSeqN (decodeV3ValAux structs enums fuel inner) lenW.toNat rest).map
      (fun p => (.arr p.1, p.2))
  | _ + 1, .specLevel _, w :: rest => some (.u64 w, rest)
  | _ + 1, .bag inner, ws =>
    let cnt := match inner.unwrapGraded with
      | .named enumName =>
        match enums.find? (fun e => e.name == enumName) with
        | some ed => ed.variants.length
        | none    => 0
      | _ => 0
    if cnt ≤ ws.length then
      some (.arr ((ws.take cnt).map V3Val.u64), ws.drop cnt)
    else none
  | _ + 1, .chan _, w :: rest => some (.u64 w, rest)
  | _, _, _ => none

/-- Top-level fixed RV64IM decoder for a `V3Val` from a word list. -/
def decodeV3Val (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (ty : V3Type) (ws : List Word) : Option (V3Val × List Word) :=
  decodeV3ValAux structs enums V3_TYPE_FUEL ty ws

/-- Deterministic, cursor-driven RV64IM memory decoder directly from flat byte RAM `m` at
    word cursor `base + 8 * off`, returning `(decodedVal, nextWordOffset)`. -/
def decodeV3ValFromMemAux (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (base : Word) (m : Word → BitVec 8) :
    Nat → V3Type → Nat → Option (V3Val × Nat)
  | 0, _, _ => none
  | fuel + 1, .graded _ _ inner, off =>
    decodeV3ValFromMemAux structs enums base m fuel inner off
  | _ + 1, .u64, off =>
    some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
  | _ + 1, .bitset width, off =>
    let w := readDword m (base + BitVec.ofNat 64 (8 * off))
    if width ≤ 64 && (width == 64 || w.toNat < 2 ^ width) then some (.u64 w, off + 1) else none
  | _ + 1, .u8, off =>
    let w := readDword m (base + BitVec.ofNat 64 (8 * off))
    if w.toNat < 256 then some (.u8 w.toNat, off + 1) else none
  | _ + 1, .i64, off =>
    some (.i64 (I64.toSignedInt (readDword m (base + BitVec.ofNat 64 (8 * off)))), off + 1)
  | _ + 1, .fixed scale, off =>
    if 0 < scale then
      some (.fixed scale (I64.toSignedInt (readDword m (base + BitVec.ofNat 64 (8 * off)))), off + 1)
    else none
  | _ + 1, .bool, off =>
    let w := readDword m (base + BitVec.ofNat 64 (8 * off))
    if w == 0#64 then some (.bool false, off + 1)
    else if w == 1#64 then some (.bool true, off + 1)
    else none
  | _ + 1, .unit, off => some (.unit, off + 1)
  | _ + 1, .rat, off =>
    let wNum := readDword m (base + BitVec.ofNat 64 (8 * off))
    let wDen := readDword m (base + BitVec.ofNat 64 (8 * (off + 1)))
    if 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, off + 2) else none
  | _ + 1, .realEps _ epsDen, off =>
    let wNum := readDword m (base + BitVec.ofNat 64 (8 * off))
    let wDen := readDword m (base + BitVec.ofNat 64 (8 * (off + 1)))
    if 0 < epsDen && 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, off + 2) else none
  | _ + 1, .bytes minLen maxLen, off =>
    let lenW := readDword m (base + BitVec.ofNat 64 (8 * off))
    let n := lenW.toNat
    let chunks := (n + 7) / 8
    if minLen ≤ n && n ≤ maxLen then
      let chunkWs := (List.range chunks).map (fun k =>
        readDword m (base + BitVec.ofNat 64 (8 * (off + 1 + k))))
      some (.bytes (unpackU64ToBytes (lenW :: chunkWs)), off + 1 + chunks)
    else none
  | fuel + 1, .array elem minLen maxLen, off =>
    if minLen == maxLen then
      (decSeqN (decodeV3ValFromMemAux structs enums base m fuel elem) minLen off).map
        (fun p => (.arr p.1, p.2))
    else
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if minLen ≤ n && n ≤ maxLen then
        (decSeqN (decodeV3ValFromMemAux structs enums base m fuel elem) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
  | fuel + 1, .map _ valTy, off =>
    (decSeqMapSlots (decodeV3ValFromMemAux structs enums base m fuel valTy) V3_MAP_SLOTS 0 off).map
      (fun p => (.map p.1, p.2))
  | fuel + 1, .set elem, off =>
    let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
    (decSeqN (decodeV3ValFromMemAux structs enums base m fuel elem) n (off + 1)).map
      (fun p => (.arr p.1, p.2))
  | fuel + 1, .option inner, off =>
    let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
    if tagW == 0#64 then some (.enumVal "Option" "None" [], off + 1)
    else if tagW == 1#64 then
      (decodeV3ValFromMemAux structs enums base m fuel inner (off + 1)).map
        (fun p => (.enumVal "Option" "Some" [p.1], p.2))
    else none
  | fuel + 1, .result okTy errTy, off =>
    let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
    if tagW == 0#64 then
      (decodeV3ValFromMemAux structs enums base m fuel okTy (off + 1)).map
        (fun p => (.enumVal "Result" "Ok" [p.1], p.2))
    else if tagW == 1#64 then
      (decodeV3ValFromMemAux structs enums base m fuel errTy (off + 1)).map
        (fun p => (.enumVal "Result" "Err" [p.1], p.2))
    else none
  | fuel + 1, .named name, off =>
    match structs.find? (fun s => s.name == name) with
    | some sd =>
      (decSeqFields (decodeV3ValFromMemAux structs enums base m fuel) sd.fields off).map
        (fun p => (.structVal name p.1, p.2))
    | none =>
      match enums.find? (fun e => e.name == name) with
      | none => none
      | some ed =>
        let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
        match ed.variants[tagW.toNat]? with
        | none => none
        | some (vname, argTys) =>
          (decSeqTypes (decodeV3ValFromMemAux structs enums base m fuel) argTys (off + 1)).map
            (fun p => (.enumVal name vname p.1, p.2))
  | _ + 1, .entropy len, off =>
    let ws := (List.range len).map (fun k =>
      V3Val.u64 (readDword m (base + BitVec.ofNat 64 (8 * (off + k)))))
    some (.arr ws, off + len)
  | fuel + 1, .dist inner, off =>
    let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
    (decSeqN (decodeV3ValFromMemAux structs enums base m fuel inner) n (off + 1)).map
      (fun p => (.arr p.1, p.2))
  | _ + 1, .specLevel _, off =>
    some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
  | _ + 1, .bag inner, off =>
    let cnt := match inner.unwrapGraded with
      | .named enumName =>
        match enums.find? (fun e => e.name == enumName) with
        | some ed => ed.variants.length
        | none    => 0
      | _ => 0
    let ws := (List.range cnt).map (fun k =>
      V3Val.u64 (readDword m (base + BitVec.ofNat 64 (8 * (off + k)))))
    some (.arr ws, off + cnt)
  | _ + 1, .chan _, off =>
    some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)

/-- Decode a list of typed values sequentially starting at `base + 8 * off`. -/
def decodeV3ValsFromMem (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (base : Word) (m : Word → BitVec 8) :
    List V3Type → Nat → Option (List V3Val × Nat)
  | [], off => some ([], off)
  | ty :: rest, off =>
    match decodeV3ValFromMemAux structs enums base m V3_TYPE_FUEL ty off with
    | none => none
    | some (v, off') =>
      match decodeV3ValsFromMem structs enums base m rest off' with
      | none => none
      | some (vs, fin) => some (v :: vs, fin)

/-- Exact fixed word count of a state vector when encoded with `encodeV3Val` (deterministic
    upper bound / exact width for fixed-size states). -/
def v3TypeWordWidth (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → Nat
  | 0, _ => 0
  | fuel + 1, .graded _ _ inner => v3TypeWordWidth structs enums fuel inner
  | _ + 1, .u64 | _ + 1, .i64 | _ + 1, .u8 | _ + 1, .bool | _ + 1, .unit
  | _ + 1, .fixed _ | _ + 1, .bitset _ | _ + 1, .specLevel _ | _ + 1, .chan _ => 1
  | _ + 1, .rat | _ + 1, .realEps _ _ => 2
  | _ + 1, .bytes _ maxLen => 1 + (maxLen + 7) / 8
  | fuel + 1, .array elem minLen maxLen =>
    let ew := v3TypeWordWidth structs enums fuel elem
    if minLen == maxLen then minLen * ew else 1 + maxLen * ew
  | fuel + 1, .map _ valTy => V3_MAP_SLOTS * v3TypeWordWidth structs enums fuel valTy
  | fuel + 1, .set elem => 1 + v3TypeWordWidth structs enums fuel elem
  | fuel + 1, .option inner => 1 + v3TypeWordWidth structs enums fuel inner
  | fuel + 1, .result okTy errTy =>
    1 + max (v3TypeWordWidth structs enums fuel okTy) (v3TypeWordWidth structs enums fuel errTy)
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd => (sd.fields.map (fun p => v3TypeWordWidth structs enums fuel p.2)).sum
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed =>
        1 + ed.variants.foldl (fun acc p =>
          max acc (p.2.map (v3TypeWordWidth structs enums fuel)).sum) 0
      | none => 1
  | _ + 1, .entropy len => len
  | fuel + 1, .dist inner => 1 + v3TypeWordWidth structs enums fuel inner
  | _ + 1, .bag inner =>
    match inner.unwrapGraded with
    | .named enumName =>
      match enums.find? (fun e => e.name == enumName) with
      | some ed => ed.variants.length
      | none    => 1
    | _ => 1

/-- Encode an entire state vector in declared `states` order. -/
def encodeV3State (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (st : List V3Val) : List Word :=
  (states.zipWith (fun decl v => encodeV3Val structs enums decl.ty v) st).flatten

/-- Decode an entire state vector from a word list. -/
def decodeV3State (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (ws : List Word) : Option (List V3Val × List Word) :=
  let rec go : List V3StateDecl → List Word → Option (List V3Val × List Word)
    | [], rem => some ([], rem)
    | sd :: rest, cur =>
      match decodeV3Val structs enums sd.ty cur with
      | none => none
      | some (v, cur') =>
        match go rest cur' with
        | none => none
        | some (vs, fin) => some (v :: vs, fin)
  go states ws

/-- Decode an entire state vector directly from RV64 RAM starting at `base`. -/
def decodeV3StateFromMem (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (base : Word) (m : Word → BitVec 8) : Option (List V3Val × Nat) :=
  decodeV3ValsFromMem structs enums base m (states.map (·.ty)) 0

/-- Total word count of an entropy declaration list. -/
def totalEntropyWords (entropies : List (String × Nat)) : Nat :=
  (entropies.map Prod.snd).sum

/-! ### Pure Specification Fixed RV64IM ABI (`initV3PureState` / `decodeV3PureOut`) -/

/-- Build fixed `(memWords, metaArgs)` for a `V3PureSpec` input vector:
    - Memory-resident inputs (`Bytes`, `Array`, `Struct`, `Map`, etc.) are concatenated at `IN_BASE`;
      each `Bytes` or variable `Array` appends its logical length to `metaArgs`.
    - Scalar inputs (`U64`, `I64`, `U8`, `Bool`, `Fixed`, `Bitset`, etc.) append their single-word
      encoding to `metaArgs` (placed in `x11..x15`).
    For `bytes_filter.wrela` (`data : Bytes[1..1024]`, `threshold : U8`), this yields EXACTLY:
    `IN_BASE = packBytesToU64 data`, `x10 = IN_BASE`, `x11 = data.length`, `x12 = threshold`,
    `x16 = OUT_BASE`! -/
def v3PureEncodeInputs (d : V3PureSpec) (inputs : List V3Val) : List Word × List Word :=
  let rec go : List V3VarDecl → List V3Val → List Word × List Word
    | [], _ => ([], [])
    | _, [] => ([], [])
    | decl :: restD, v :: restV =>
      let (memRest, metaRest) := go restD restV
      if isV3MemoryArgType d.structs d.enums decl.ty then
        let enc := encodeV3Val d.structs d.enums decl.ty v
        let lenMeta : List Word := match decl.ty.unwrapGraded, v with
          | .bytes _ _, .bytes bs => [BitVec.ofNat 64 bs.length]
          | .array _ _ _, .arr xs => [BitVec.ofNat 64 xs.length]
          | _, _                  => []
        (enc ++ memRest, lenMeta ++ metaRest)
      else
        let scWord := (encodeV3Val d.structs d.enums decl.ty v).headD 0#64
        (memRest, scWord :: metaRest)
  go d.inputs inputs

/-- Initial RV64IM machine state for a `V3PureSpec`, with optional `EntropyTape` at `ENTROPY_BASE`. -/
def initV3PureState (d : V3PureSpec) (words : List InstWord) (inputs : List V3Val)
    (tape : Option EntropyTape := none) : MachineState :=
  let (memWords, metaArgs) := v3PureEncodeInputs d inputs
  let entWords := totalEntropyWords d.entropies
  let baseMem := initMemWords IN_BASE memWords
  let finalMem := match tape with
    | some t => if 0 < entWords then writeEntropyWords ENTROPY_BASE t entWords baseMem else baseMem
    | none   => baseMem
  { regs := fun r => match r with
      | .x1  => HALT_ADDR
      | .x2  => INIT_SP
      | .x10 => IN_BASE
      | .x11 => metaArgs.getD 0 0#64
      | .x12 => metaArgs.getD 1 0#64
      | .x13 => metaArgs.getD 2 0#64
      | .x14 => metaArgs.getD 3 0#64
      | .x15 => metaArgs.getD 4 0#64
      | .x16 => OUT_BASE
      | .x17 => if tape.isSome && 0 < entWords then ENTROPY_BASE else 0#64
      | .x18 => if tape.isSome && 0 < entWords then BitVec.ofNat 64 entWords else 0#64
      | _    => 0#64
    mem  := finalMem
    code := loadWords CODE_BASE words
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Deterministic RV64IM output decoder for `V3PureSpec`:
    - Single scalar output: decoded from `x10`.
    - `Bytes` / `Array` / `Struct` / multi-output: decoded sequentially from `OUT_BASE`
      (using `unpackU64ToBytes` for `Bytes`). -/
def decodeV3PureOut (d : V3PureSpec) (s' : MachineState) : Option (List V3Val) :=
  match d.outputs with
  | [decl] =>
    if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL decl.ty then
      (decodeV3Val d.structs d.enums decl.ty [s'.getReg .x10]).map (fun p => [p.1])
    else
      (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_TYPE_FUEL decl.ty 0).map
        (fun p => [p.1])
  | outs =>
    (decodeV3ValsFromMem d.structs d.enums OUT_BASE s'.mem (outs.map (·.ty)) 0).map Prod.fst

/-! ### Machine Specification Fixed RV64IM ABI (`initV3MachineState` / `decodeV3MachineOut`) -/

/-- Decoded observable result of one v3+ machine/protocol/compose/crn transition. -/
structure V3MachineOut where
  status    : U64
  reply     : Option V3Val
  postState : List V3Val
  effects   : List V3EffectEvent
  deriving Repr

/-- Look up the `V3HandlerDef` matching `cmd.toNat`. -/
def lookupV3Handler (handlers : List V3HandlerDef) (cmdId : Nat) : Option V3HandlerDef :=
  handlers.find? (fun h => h.cmdId == cmdId)

/-- Encode handler arguments into `(a0, a1, a2, extraMemWords)`:
    up to 3 single-word scalar arguments go into `(x13, x14, x15)`, matching `initMachineState`. -/
def encodeV3HandlerArgs (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (params : List V3VarDecl) (args : List V3Val) : Word × Word × Word × List Word :=
  let allScalar := params.all (fun p => isV3SingleScalarType structs enums V3_TYPE_FUEL p.ty)
  if allScalar && params.length ≤ 3 then
    let ws := params.zipWith (fun p v => (encodeV3Val structs enums p.ty v).headD 0#64) args
    (ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, [])
  else
    let flat := (params.zipWith (fun p v => encodeV3Val structs enums p.ty v) args).flatten
    (flat.getD 0 0#64, flat.getD 1 0#64, flat.getD 2 0#64, flat)

/-- Initial RV64IM machine state for a `V3MachineSpec`:
    directly uses `initMachineState words (encodeV3State ...) cmd a0 a1 a2`
    (plus optional `ENTROPY_BASE` overlay at `x18/x19` when `d.entropies ≠ []`). -/
def initV3MachineState (d : V3MachineSpec) (words : List InstWord) (st : List V3Val)
    (cmd : Word) (args : List V3Val) (tape : Option EntropyTape := none) : MachineState :=
  let stWords := encodeV3State d.structs d.enums d.states st
  let params := (lookupV3Handler d.handlers cmd.toNat).map (·.params) |>.getD []
  let (a0, a1, a2, extraWords) := encodeV3HandlerArgs d.structs d.enums params args
  let baseSt := initMachineState words (stWords ++ extraWords) cmd a0 a1 a2
  let entWords := totalEntropyWords d.entropies
  match tape with
  | some t =>
    if 0 < entWords then
      { baseSt with
        regs := fun r => match r with
          | .x18 => ENTROPY_BASE
          | .x19 => BitVec.ofNat 64 entWords
          | _    => baseSt.regs r
        mem  := writeEntropyWords ENTROPY_BASE t entWords baseSt.mem }
    else baseSt
  | none => baseSt

/-- Decode a canonical 4-word `EffectRecord` into a `V3EffectEvent` using `effects` declarations. -/
def decodeV3EffectRecord (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (effects : List V3EffectDecl) (rec : EffectRecord) : V3EffectEvent :=
  match effects.find? (fun ed => ed.tag == rec.tag.toNat) with
  | none =>
    { name := "", tag := rec.tag.toNat, args := [.u64 rec.arg0, .u64 rec.arg1, .u64 rec.arg2] }
  | some ed =>
    let rawWs := [rec.arg0, rec.arg1, rec.arg2]
    let decodedArgs := ed.params.zipWith (fun p w =>
      match decodeV3Val structs enums p.ty [w] with
      | some (v, _) => v
      | none        => .u64 w) rawWs
    { name := ed.name, tag := ed.tag, args := decodedArgs }

/-- Deterministic RV64IM output decoder for a `V3MachineSpec`:
    - `status := x10` (`0#64` = accept, `1#64` = reject)
    - `postState` decoded from `OUT_BASE`
    - `reply` decoded from `x11` (when scalar) or `OUT_BASE` immediately after `postState`
    - `effects` decoded from `EFFECT_BASE` (`x12` count `≤ MAX_EFFECTS`). -/
def decodeV3MachineOut (d : V3MachineSpec) (okTy : V3Type) (s' : MachineState) :
    Option V3MachineOut :=
  let status := s'.getReg .x10
  let effCount := (s'.getReg .x12).toNat
  if effCount > MAX_EFFECTS then none
  else
    match decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem with
    | none => none
    | some (postSt, nextOff) =>
      let effs := (readEffects s'.mem effCount).map (decodeV3EffectRecord d.structs d.enums d.effects)
      if status == 0#64 then
        let repOpt :=
          if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL okTy then
            (decodeV3Val d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
          else
            (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_TYPE_FUEL okTy nextOff).map Prod.fst
        match repOpt with
        | none => none
        | some repV =>
          some { status := status, reply := some repV, postState := postSt, effects := effs }
      else if status == 1#64 then
        some { status := status, reply := none, postState := postSt, effects := effs }
      else
        none

/-! ### Stream Specification Fixed RV64IM ABI (`initV3StreamState` / `decodeV3StreamOut`) -/

/-- Encode a stream input chunk in `d.inputs` declaration order. -/
def encodeV3Chunk (d : V3StreamSpec) (inp : List V3Val) : List Word :=
  (d.inputs.zipWith (fun decl v => encodeV3Val d.structs d.enums decl.ty v) inp).flatten

/-- Initial RV64IM machine state for a `V3StreamSpec` chunk step:
    places `encodeV3State d st ++ encodeV3Chunk d inp` at `IN_BASE` via `initMachineState`,
    with optional `EntropyTape` overlaid at `ENTROPY_BASE`. -/
def initV3StreamState (d : V3StreamSpec) (words : List InstWord) (st : List V3Val)
    (inp : List V3Val) (tape : Option EntropyTape := none) : MachineState :=
  let stWords := encodeV3State d.structs d.enums d.states st
  let chunkWords := encodeV3Chunk d inp
  let baseSt := initMachineState words (stWords ++ chunkWords) 0#64
    (BitVec.ofNat 64 stWords.length) (BitVec.ofNat 64 chunkWords.length) 0#64
  let entWords := totalEntropyWords d.entropies
  match tape with
  | some t =>
    if 0 < entWords then
      { baseSt with
        regs := fun r => match r with
          | .x18 => ENTROPY_BASE
          | .x19 => BitVec.ofNat 64 entWords
          | _    => baseSt.regs r
        mem  := writeEntropyWords ENTROPY_BASE t entWords baseSt.mem }
    else baseSt
  | none => baseSt

/-- Deterministic RV64IM output decoder for a `V3StreamSpec` chunk step:
    decodes updated `d.states` followed immediately by `d.outputs` from `OUT_BASE`. -/
def decodeV3StreamOut (d : V3StreamSpec) (s' : MachineState) :
    Option (List V3Val × List V3Val) :=
  match decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem with
  | none => none
  | some (postSt, nextOff) =>
    match decodeV3ValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) nextOff with
    | none => none
    | some (outs, _) => some (postSt, outs)

/-! ### Relate Specification Fixed RV64IM ABI (`initV3RelateState` / `decodeV3RelateOut`) -/

/-- Initial RV64IM machine state for a unified bidirectional `V3RelateSpec` binary:
    - `isInverse = false` (`cmd = 0#64`): forward direction `lhs → rhs`
    - `isInverse = true` (`cmd = 1#64`): inverse direction `rhs → lhs`. -/
def initV3RelateState (d : V3RelateSpec) (words : List InstWord) (isInverse : Bool)
    (v : V3Val) : MachineState :=
  let ty := if isInverse then d.rhs.ty else d.lhs.ty
  let cmd : Word := if isInverse then 1#64 else 0#64
  let inWords := encodeV3Val d.structs d.enums ty v
  initMachineState words inWords cmd (BitVec.ofNat 64 inWords.length) 0#64 0#64

/-- Deterministic RV64IM output decoder for a unified `V3RelateSpec` binary:
    returns `some (0#64, some outVal)` on accepted transform, `some (1#64, none)` on reject. -/
def decodeV3RelateOut (d : V3RelateSpec) (isInverse : Bool) (s' : MachineState) :
    Option (Word × Option V3Val) :=
  let status := s'.getReg .x10
  let outTy := if isInverse then d.lhs.ty else d.rhs.ty
  if status == 0#64 then
    (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_TYPE_FUEL outTy 0).map
      (fun p => (0#64, some p.1))
  else if status == 1#64 then
    some (1#64, none)
  else
    none

private theorem packChunksLE_length (xs : List UInt8) :
    (packChunksLE xs).length = (xs.length + 7) / 8 := by
  match xs with
  | [] => rfl
  | [_] => simp [packChunksLE]
  | [_, _] => simp [packChunksLE]
  | [_, _, _] => simp [packChunksLE]
  | [_, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _, _] => simp [packChunksLE]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    unfold packChunksLE
    simp only [List.length_cons, packChunksLE_length rest]
    omega

/-- Proved `Bytes` ABI round-trip theorem via `Wrela.Core.DataAndStreams.unpackU64ToBytes_packBytesToU64`. -/
theorem decodeV3Val_encodeV3Val_bytes (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (minLen maxLen : Nat) (bs : List UInt8)
    (hmin : minLen ≤ bs.length) (hmax : bs.length ≤ maxLen) (hlt : bs.length < 2 ^ 64) :
    decodeV3Val structs enums (.bytes minLen maxLen)
      (encodeV3Val structs enums (.bytes minLen maxLen) (.bytes bs)) =
      some (.bytes bs, []) := by
  unfold decodeV3Val encodeV3Val V3_TYPE_FUEL encodeV3ValAux decodeV3ValAux packBytesToU64
  dsimp only
  have htoNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  have htake : (packChunksLE bs).take ((bs.length + 7) / 8) = packChunksLE bs :=
    List.take_of_length_le (by rw [packChunksLE_length bs]; exact Nat.le_refl _)
  have hdrop : (packChunksLE bs).drop ((bs.length + 7) / 8) = [] :=
    List.drop_eq_nil_of_le (by rw [packChunksLE_length bs]; exact Nat.le_refl _)
  rw [htoNat, packChunksLE_length bs]
  simp only [hmin, hmax, Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte, htake, hdrop]
  have hrt := unpackU64ToBytes_packBytesToU64 bs hlt
  unfold packBytesToU64 at hrt
  rw [hrt]

/-! ============================================================================
    Section 5: Operational Statement Semantics (`V3Stmt`) & Domain Relations
    ============================================================================ -/

private def readV3LValue (env : V3Env) : V3LValue → Option V3Val
  | .var nm => lookupStr env.vars nm
  | .index b iE =>
    match readV3LValue env b, v3ValToNat? (evalV3Expr V3_EVAL_FUEL env iE) with
    | some (.arr xs), some i => xs[i]?
    | some (.bytes bs), some i => (bs[i]?).map (fun b => .u8 b.toNat)
    | some (.map es), some i =>
      match lookupMapU64 es (BitVec.ofNat 64 i) with
      | some v => some v
      | none   => if i < V3_MAP_SLOTS then some (.u64 0#64) else none
    | _, _ => none
  | .field b fn =>
    match readV3LValue env b with
    | some (.structVal _ fs) => lookupStr fs fn
    | _ => none

/-- Apply an assignment to a nested `V3LValue` inside `env.vars` (fail-closed -> `none`). -/
def applyV3LValueUpdate (env : V3Env) : V3LValue → V3Val → Option (List (String × V3Val))
  | .var name, val =>
    match val with
    | .err => none
    | _    => some (updateStr env.vars name val)
  | .index base idxExpr, val =>
    match val with
    | .err => none
    | _ =>
      match v3ValToNat? (evalV3Expr V3_EVAL_FUEL env idxExpr) with
      | none => none
      | some idx =>
        match readV3LValue env base with
        | some (.arr xs) =>
          if idx < xs.length then applyV3LValueUpdate env base (.arr (xs.set idx val))
          else none
        | some (.bytes bs) =>
          match val with
          | .u8 b =>
            if idx < bs.length && b < 256 then
              applyV3LValueUpdate env base (.bytes (bs.set idx (UInt8.ofNat b)))
            else none
          | _ => none
        | some (.map es) =>
          if idx < V3_MAP_SLOTS then
            applyV3LValueUpdate env base (.map (updateMapU64 es (BitVec.ofNat 64 idx) val))
          else none
        | _ => none
  | .field base fieldName, val =>
    match val with
    | .err => none
    | _ =>
      match readV3LValue env base with
      | some (.structVal sname fs) =>
        applyV3LValueUpdate env base (.structVal sname (updateStr fs fieldName val))
      | _ => none

/-- Outcome of executing a `V3Stmt` block during a handler or stream chunk transition. -/
inductive V3StmtResult where
  | cont (env : V3Env) (emitted : List V3EffectEvent) (declassified : List V3Val) (persisted : Bool)
  | ok   (env : V3Env) (replyVal : V3Val) (emitted : List V3EffectEvent) (declassified : List V3Val) (persisted : Bool)
  | reject (declassified : List V3Val)
  deriving Repr

/-- Pick predicate holds at candidate `k : Nat` within `[lo, hi)`. -/
def v3PickCandHolds (env : V3Env) (varName : String) (lo hi pred : V3Expr) (k : Nat) : Prop :=
  ∃ l h : Nat,
    v3ValToNat? (evalV3Expr V3_EVAL_FUEL env lo) = some l ∧
    v3ValToNat? (evalV3Expr V3_EVAL_FUEL env hi) = some h ∧
    l ≤ k ∧ k < h ∧
    evalV3Pred (env.bind varName (.u64 (BitVec.ofNat 64 k))) pred

/-- Candidate `k : Nat` satisfies `pick` together with `TiePolicy`. -/
def v3ValidPick (env : V3Env) (varName : String) (lo hi pred : V3Expr)
    (tie : TiePolicy) (k : Nat) : Prop :=
  v3PickCandHolds env varName lo hi pred k ∧
  match tie with
  | .any      => True
  | .smallest => ∀ j : Nat, j < k → ¬ v3PickCandHolds env varName lo hi pred j
  | .largest  => ∀ j : Nat, k < j → ¬ v3PickCandHolds env varName lo hi pred j

/-- Relational, fuel-bounded, fail-closed operational semantics of a `V3Stmt` list.
    Supports deterministic handlers, nondeterministic `pick ... tie any`, `ifElse`,
    `nextAssign`, `emitEff`, `declassify`, `persistBarrier`, `req`, `ens`, `replyOk`, `replyReject`. -/
def ExecV3StmtsAux : Nat → V3Env → List V3EffectEvent → List V3Val → Bool →
    List V3Stmt → V3StmtResult → Prop
  | 0, _, _, _, _, _, _ => False
  | _ + 1, env, em, dec, pers, [], res =>
    res = .cont env em dec pers
  | fuel + 1, env, em, dec, pers, stmt :: rest, res =>
    match stmt with
    | .req cond =>
      (evalV3Pred env cond ∧ ExecV3StmtsAux fuel env em dec pers rest res) ∨
      (¬ evalV3Pred env cond ∧ res = .reject dec)
    | .ens cond =>
      evalV3Pred env cond ∧ ExecV3StmtsAux fuel env em dec pers rest res
    | .letBind name val =>
      let v := evalV3Expr V3_EVAL_FUEL env val
      v ≠ .err ∧ ExecV3StmtsAux fuel (env.bind name v) em dec pers rest res
    | .pick varName lo hi pred tie =>
      (∃ k : Nat, v3ValidPick env varName lo hi pred tie k ∧
        ExecV3StmtsAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 k))) em dec pers rest res) ∨
      ((∀ k : Nat, ¬ v3PickCandHolds env varName lo hi pred k) ∧ res = .reject dec)
    | .nextAssign target val =>
      let v := evalV3Expr V3_EVAL_FUEL env val
      v ≠ .err ∧
      ∃ vars', applyV3LValueUpdate env target v = some vars' ∧
        ExecV3StmtsAux fuel { env with vars := vars' } em dec pers rest res
    | .emitEff effName tag args =>
      let evaled := args.map (evalV3Expr V3_EVAL_FUEL env)
      (∀ a ∈ evaled, a ≠ .err) ∧
      let ev : V3EffectEvent := { name := effName, tag := tag, args := evaled }
      let env' := { env with traceEffects := env.traceEffects ++ [ev] }
      ExecV3StmtsAux fuel env' (em ++ [ev]) dec pers rest res
    | .declassify expr whenCond _ =>
      match whenCond with
      | none =>
        let v := evalV3Expr V3_EVAL_FUEL env expr
        v ≠ .err ∧ ExecV3StmtsAux fuel env em (dec ++ [v]) pers rest res
      | some wc =>
        (evalV3Pred env wc ∧
          let v := evalV3Expr V3_EVAL_FUEL env expr
          v ≠ .err ∧ ExecV3StmtsAux fuel env em (dec ++ [v]) pers rest res) ∨
        (evalV3Expr V3_EVAL_FUEL env wc = .bool false ∧
          ExecV3StmtsAux fuel env em dec pers rest res)
    | .persistBarrier =>
      ExecV3StmtsAux fuel env em dec true rest res
    | .ifElse cond thenStmts elseStmts =>
      match evalV3Expr V3_EVAL_FUEL env cond with
      | .bool true =>
        ExecV3StmtsAux fuel env em dec pers (thenStmts ++ rest) res
      | .bool false =>
        ExecV3StmtsAux fuel env em dec pers (elseStmts ++ rest) res
      | _ => False
    | .replyOk val =>
      let v := evalV3Expr V3_EVAL_FUEL env val
      v ≠ .err ∧ res = .ok env v em dec pers
    | .replyReject =>
      res = .reject dec

/-- Top-level statement block execution relation at default fuel `V3_STMT_FUEL`. -/
def ExecV3Stmts (env : V3Env) (stmts : List V3Stmt) (res : V3StmtResult) : Prop :=
  ExecV3StmtsAux V3_STMT_FUEL env [] [] false stmts res

/-- Extract the post-state `List V3Val` in `states` declaration order from `env.vars`. -/
def extractV3StateVals (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (vars : List (String × V3Val)) : Option (List V3Val) :=
  let rec go : List V3StateDecl → Option (List V3Val)
    | [] => some []
    | sd :: rest =>
      match lookupStr vars sd.name with
      | none => none
      | some v =>
        let vc := coerceV3ValToType structs enums 8 v sd.ty
        if V3Val.hasTypeBool structs enums V3_TYPE_FUEL vc sd.ty then
          (go rest).map (vc :: ·)
        else none
  go states

/-- Returns `true` iff a statement list contains at least one rejecting guard (`req`, `pick`, or `replyReject`). -/
def v3StmtsHaveGuards : List V3Stmt → Bool
  | [] => false
  | .req _ :: _ => true
  | .pick _ _ _ _ _ :: _ => true
  | .replyReject :: _ => true
  | .ifElse _ t e :: rest => v3StmtsHaveGuards t || v3StmtsHaveGuards e || v3StmtsHaveGuards rest
  | _ :: rest => v3StmtsHaveGuards rest

/-- Returns `true` iff handler `h` contains a guard capable of rejecting. -/
def v3HandlerHasGuards (h : V3HandlerDef) : Bool :=
  v3StmtsHaveGuards h.stmts

/-! ### Pure Specification Semantics (`v3PureDomain`, `v3PureEnsuresHolds`, `v3PureSpecHolds`) -/

/-- Check that a value list matches a list of declared `V3VarDecl`s in length and strict types. -/
def v3DeclsMatchVals (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (decls : List V3VarDecl) (vals : List V3Val) : Prop :=
  decls.length = vals.length ∧
  ∀ (i : Nat) (hd : i < decls.length) (hv : i < vals.length),
    V3Val.hasType structs enums (vals[i]'hv) (decls[i]'hd).ty

/-- Build evaluation environment for a `V3PureSpec` given inputs and candidate outputs. -/
def v3PureEnv (d : V3PureSpec) (inputs outputs : List V3Val) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let inBs := d.inputs.zipWith (fun decl v => (decl.name, v)) inputs
  let outBs := d.outputs.zipWith (fun decl v => (decl.name, v)) outputs
  { vars    := outBs ++ inBs ++ paramBs
    oldVars := inBs ++ paramBs
    defs    := d.defs
    structs := d.structs
    enums   := d.enums }

/-- Admissible input domain for a `V3PureSpec`. -/
def v3PureDomain (d : V3PureSpec) (inp : List V3Val) : Prop :=
  d.outputs ≠ [] ∧
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  v3DeclsMatchVals d.structs d.enums d.inputs inp ∧
  ∀ req ∈ d.requires, evalV3Pred (v3PureEnv d inp []) req

/-- Postcondition ensures relation for a `V3PureSpec` (strict output typing + every `ensure`). -/
def v3PureEnsuresHolds (d : V3PureSpec) (inp out : List V3Val) : Prop :=
  v3DeclsMatchVals d.structs d.enums d.outputs out ∧
  ∀ ens ∈ d.ensures, evalV3Pred (v3PureEnv d inp out) ens

/-- Full input-output validity relation for a `V3PureSpec` including `TiePolicy`. -/
def v3PureSpecHolds (d : V3PureSpec) (inp out : List V3Val) : Prop :=
  match d.tie with
  | .any => v3PureEnsuresHolds d inp out
  | .smallest =>
    v3PureEnsuresHolds d inp out ∧
    match out with
    | [v] => ∀ v' : V3Val, v3ValOrd .lt v' v = .bool true → ¬ v3PureEnsuresHolds d inp [v']
    | _   => False
  | .largest =>
    v3PureEnsuresHolds d inp out ∧
    match out with
    | [v] => ∀ v' : V3Val, v3ValOrd .lt v v' = .bool true → ¬ v3PureEnsuresHolds d inp [v']
    | _   => False

theorem v3PureSpecHolds_implies_ensures {d : V3PureSpec} {inp out : List V3Val}
    (h : v3PureSpecHolds d inp out) : v3PureEnsuresHolds d inp out := by
  unfold v3PureSpecHolds at h
  cases htie : d.tie with
  | any => rw [htie] at h; exact h
  | smallest => rw [htie] at h; exact h.1
  | largest => rw [htie] at h; exact h.1

/-- Canonical input size `n` for cost/budget evaluation of a `V3PureSpec`. -/
def v3PureInputSize (d : V3PureSpec) (inp : List V3Val) : Nat :=
  let rec go : List V3VarDecl → List V3Val → Nat
    | [], _ => 1
    | _, [] => 1
    | decl :: restD, v :: restV =>
      match decl.ty.unwrapGraded, v with
      | .bytes _ _, .bytes bs => bs.length
      | .array _ _ _, .arr xs => xs.length
      | _, _                  => go restD restV
  go d.inputs inp

/-! ### Machine Specification Semantics (`v3MachineInitState`, `v3MachineDomain`, `ReachableFromInitV3`) -/

/-- Build state-only evaluation environment for checking machine invariants. -/
def v3MachineStateEnv (d : V3MachineSpec) (st : List V3Val)
    (traceEffs : List V3EffectEvent := []) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  { vars         := stBs ++ paramBs
    oldVars      := stBs ++ paramBs
    defs         := d.defs
    structs      := d.structs
    enums        := d.enums
    traceEffects := traceEffs }

/-- Check that `st` matches `d.states` in length and strict types. -/
def v3StatesMatchVals (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (st : List V3Val) : Prop :=
  states.length = st.length ∧
  ∀ (i : Nat) (hs : i < states.length) (hv : i < st.length),
    V3Val.hasType structs enums (st[i]'hv) (states[i]'hs).ty

/-- Construct the canonical initial state of a `V3MachineSpec` from `V3StateDecl.init`
    (falling back to `defaultV3Val` when `init = none`, fail-closed -> `none` on error). -/
def v3MachineInitState (d : V3MachineSpec) : Option (List V3Val) :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let env0 : V3Env := { vars := paramBs, oldVars := paramBs, defs := d.defs,
                        structs := d.structs, enums := d.enums }
  let rec go : List V3StateDecl → Option (List V3Val)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceV3ValToType d.structs d.enums 8 (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
        | none   => defaultV3Val d.structs d.enums V3_TYPE_FUEL sd.ty
      if V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  go d.states

/-- Admissible state domain for a `V3MachineSpec`: valid params, well-typed state fields,
    and every declared invariant holds. -/
def v3MachineDomain (d : V3MachineSpec) (st : List V3Val) : Prop :=
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  v3StatesMatchVals d.structs d.enums d.states st ∧
  ∀ inv ∈ d.invariants, evalV3Pred (v3MachineStateEnv d st) inv

/-- Admissible arguments for command `cmd` on `V3MachineSpec`:
    if `cmd` matches a handler `h`, `args` must strictly match `h.params`;
    if `cmd` is unknown, any `args` is allowed (and must atomically reject). -/
def v3CmdArgsValid (d : V3MachineSpec) (cmd : Word) (args : List V3Val) : Prop :=
  match lookupV3Handler d.handlers cmd.toNat with
  | some h => v3DeclsMatchVals d.structs d.enums h.params args
  | none   => True

/-- Expected reply `okTy` for command `cmd` (defaults to `.unit` on unknown commands). -/
def v3CmdOkTy (d : V3MachineSpec) (cmd : Word) : V3Type :=
  match lookupV3Handler d.handlers cmd.toNat with
  | some h => h.okTy
  | none   => .unit

/-- Single-step transition validity relation for a `V3MachineSpec`. -/
def denoteV3MachineValid (d : V3MachineSpec) (st : List V3Val) (cmd : Word)
    (args : List V3Val) (out : V3MachineOut) : Prop :=
  match lookupV3Handler d.handlers cmd.toNat with
  | none =>
    out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
  | some h =>
    let paramBs := evalV3Params d.structs d.enums d.defs d.params
    let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
    let argBs := h.params.zipWith (fun p v => (p.name, v)) args
    let env0 : V3Env :=
      { vars    := argBs ++ stBs ++ paramBs
        oldVars := stBs ++ paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums }
    ∃ res : V3StmtResult,
      ExecV3Stmts env0 h.stmts res ∧
      match res with
      | .ok env' repVal em _ _ =>
        let repCoerced := coerceV3ValToType d.structs d.enums 8 repVal h.okTy
        out.status = 0#64 ∧
        out.reply = some repCoerced ∧
        V3Val.hasType d.structs d.enums repCoerced h.okTy ∧
        extractV3StateVals d.structs d.enums d.states env'.vars = some out.postState ∧
        out.effects = em
      | .cont env' em _ _ =>
        out.status = 0#64 ∧
        out.reply = some .unit ∧
        V3Val.hasType d.structs d.enums .unit h.okTy ∧
        extractV3StateVals d.structs d.enums d.states env'.vars = some out.postState ∧
        out.effects = em
      | .reject _ =>
        out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []

/-- Inductive reachability from `v3MachineInitState d` via valid accepting transitions
    whose intermediate states all satisfy `v3MachineDomain d`. -/
inductive ReachableFromInitV3 (d : V3MachineSpec) : List V3Val → Prop where
  | init {st0 : List V3Val}
      (hinit : v3MachineInitState d = some st0)
      (hdom : v3MachineDomain d st0) :
      ReachableFromInitV3 d st0
  | step {st st' : List V3Val} {cmd : Word} {args : List V3Val} {out : V3MachineOut}
      (hreach : ReachableFromInitV3 d st)
      (hargs : v3CmdArgsValid d cmd args)
      (hval : denoteV3MachineValid d st cmd args out)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : v3MachineDomain d st') :
      ReachableFromInitV3 d st'

/-- Every state reachable via `ReachableFromInitV3` satisfies `v3MachineDomain d`. -/
theorem reachableFromInitV3_domain {d : V3MachineSpec} {st : List V3Val}
    (h : ReachableFromInitV3 d st) : v3MachineDomain d st := by
  cases h with
  | init _ hdom => exact hdom
  | step _ _ _ _ _ hdom' => exact hdom'

/-- Canonical encoded state size parameter for `V3MachineSpec`. -/
def v3MachineStateSize (d : V3MachineSpec) : Nat :=
  max 1 (d.states.map (fun sd => v3TypeWordWidth d.structs d.enums V3_TYPE_FUEL sd.ty)).sum

/-- Exact encoded word width of a `V3MachineSpec` state vector (for self-stabilization). -/
def v3MachineStateWordLen (d : V3MachineSpec) : Nat :=
  (d.states.map (fun sd => v3TypeWordWidth d.structs d.enums V3_TYPE_FUEL sd.ty)).sum

/-! ### Secrecy, Declassification, Hyperproperties, Self-Stabilization, & Extern Ports -/

/-- Returns `true` iff a `V3MachineSpec` declares any secret state field or secret handler parameter. -/
def v3MachineHasSecret (d : V3MachineSpec) : Bool :=
  d.states.any (fun s => s.ty.isSecret) ||
  d.handlers.any (fun h => h.params.any (fun p => p.ty.isSecret))

/-- Returns `true` iff a `V3PureSpec` declares any secret input or output. -/
def v3PureHasSecret (d : V3PureSpec) : Bool :=
  d.inputs.any (fun p => p.ty.isSecret) || d.outputs.any (fun p => p.ty.isSecret)

/-- Returns `true` iff a `V3StreamSpec` declares any secret state, input, or output. -/
def v3StreamHasSecret (d : V3StreamSpec) : Bool :=
  d.states.any (fun s => s.ty.isSecret) ||
  d.inputs.any (fun p => p.ty.isSecret) ||
  d.outputs.any (fun p => p.ty.isSecret)

/-- Call input bundle for a `V3MachineSpec`. -/
structure V3MachineCall where
  st   : List V3Val
  cmd  : Word
  args : List V3Val
  deriving Repr

/-- Project a state vector to its public (non-secret) values only. -/
def projectPublicState (states : List V3StateDecl) (st : List V3Val) : List V3Val :=
  (states.zip st).filterMap (fun p => if p.1.ty.isSecret then none else some p.2)

/-- Project a list of typed values to its public (non-secret) values only. -/
def projectPublicDecls (decls : List V3VarDecl) (vals : List V3Val) : List V3Val :=
  (decls.zip vals).filterMap (fun p => if p.1.ty.isSecret then none else some p.2)

/-- Public input equivalence for a `V3MachineSpec` (derived directly from `V3Type.isSecret`). -/
def v3MachinePublicEq (d : V3MachineSpec) (c1 c2 : V3MachineCall) : Prop :=
  v3MachineDomain d c1.st ∧
  v3MachineDomain d c2.st ∧
  v3CmdArgsValid d c1.cmd c1.args ∧
  v3CmdArgsValid d c2.cmd c2.args ∧
  c1.cmd = c2.cmd ∧
  projectPublicState d.states c1.st = projectPublicState d.states c2.st ∧
  match lookupV3Handler d.handlers c1.cmd.toNat with
  | some h => projectPublicDecls h.params c1.args = projectPublicDecls h.params c2.args
  | none   => True

/-- Collect the deterministic values released by `.declassify` statements for a call. -/
def evalV3DeclassifiedAux : Nat → V3Env → List V3Stmt → List V3Val
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, env, stmt :: rest =>
    match stmt with
    | .req cond =>
      match evalV3Expr V3_EVAL_FUEL env cond with
      | .bool true => evalV3DeclassifiedAux fuel env rest
      | _          => []
    | .letBind name val =>
      match evalV3Expr V3_EVAL_FUEL env val with
      | .err => []
      | v    => evalV3DeclassifiedAux fuel (env.bind name v) rest
    | .nextAssign target val =>
      match applyV3LValueUpdate env target (evalV3Expr V3_EVAL_FUEL env val) with
      | some vars' => evalV3DeclassifiedAux fuel { env with vars := vars' } rest
      | none       => []
    | .declassify expr whenCond _ =>
      let released := match whenCond with
        | none =>
          match evalV3Expr V3_EVAL_FUEL env expr with
          | .err => []
          | v    => [v]
        | some wc =>
          match evalV3Expr V3_EVAL_FUEL env wc with
          | .bool true =>
            match evalV3Expr V3_EVAL_FUEL env expr with
            | .err => []
            | v    => [v]
          | _ => []
      released ++ evalV3DeclassifiedAux fuel env rest
    | .ifElse cond t e =>
      match evalV3Expr V3_EVAL_FUEL env cond with
      | .bool true  => evalV3DeclassifiedAux fuel env (t ++ rest)
      | .bool false => evalV3DeclassifiedAux fuel env (e ++ rest)
      | _           => []
    | .replyOk _ | .replyReject => []
    | _ => evalV3DeclassifiedAux fuel env rest

/-- Declassification projection for a `V3MachineCall`. -/
def v3MachineDeclassify (d : V3MachineSpec) (c : V3MachineCall) : List V3Val :=
  match lookupV3Handler d.handlers c.cmd.toNat with
  | none => []
  | some h =>
    let paramBs := evalV3Params d.structs d.enums d.defs d.params
    let stBs := d.states.zipWith (fun sd v => (sd.name, v)) c.st
    let argBs := h.params.zipWith (fun p v => (p.name, v)) c.args
    let env0 : V3Env :=
      { vars := argBs ++ stBs ++ paramBs, oldVars := stBs ++ paramBs,
        defs := d.defs, structs := d.structs, enums := d.enums }
    evalV3DeclassifiedAux V3_STMT_FUEL env0 h.stmts

/-- Public output extractor for a halted RV64IM machine state (status, public reply, effect count,
    public post-state values, and emitted effect records). -/
def v3MachineExtractPub (d : V3MachineSpec) (s' : MachineState) :
    U64 × U64 × U64 × Option (List V3Val) × List EffectRecord :=
  let effCnt := (s'.getReg .x12).toNat
  let pubPost := (decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem).map
    (fun p => projectPublicState d.states p.1)
  (s'.getReg .x10, s'.getReg .x11, s'.getReg .x12, pubPost, readEffects s'.mem effCnt)

/-- Encode an RV64IM `ObsEvent` trace's PC sequence as a `V3Val.arr` for `hyperField _ "branch_trace"`. -/
def obsBranchTraceVal (tr : List ObsEvent) : V3Val :=
  .arr (tr.map (fun ev => .u64 ev.pc))

/-- Encode an RV64IM `ObsEvent` trace's memory-address sequence as a `V3Val.arr` for `hyperField _ "mem_trace"`. -/
def obsMemTraceVal (tr : List ObsEvent) : V3Val :=
  .arr (tr.map (fun ev => match ev.memAddr with
    | some a => .u64 a
    | none   => .u64 0#64))

/-- Encode an RV64IM `CostVec` as a `V3Val.arr` for `hyperField _ "cost"` / `"cost_vec"`. -/
def costVecVal (c : CostVec) : V3Val :=
  .arr [.u64 (BitVec.ofNat 64 c.alu), .u64 (BitVec.ofNat 64 c.mem),
        .u64 (BitVec.ofNat 64 c.branch), .u64 (BitVec.ofNat 64 c.mulDiv)]

/-- Build `runVar.*` bindings for evaluating a 2-run `V3HyperClause` over a halted `RunOutcome`. -/
def v3HyperRunBindings (runVar : String) (pubIn declassified pubOut : List V3Val)
    (namedFields : List (String × V3Val)) (tr : List ObsEvent) (cost : CostVec) :
    List (String × V3Val) :=
  let pref := runVar ++ "."
  [ (pref ++ "public_inputs", .arr pubIn)
  , (pref ++ "declassified", .arr declassified)
  , (pref ++ "public_outputs", .arr pubOut)
  , (pref ++ "branch_trace", obsBranchTraceVal tr)
  , (pref ++ "mem_trace", obsMemTraceVal tr)
  , (pref ++ "cost", costVecVal cost)
  , (pref ++ "cost_vec", costVecVal cost) ] ++
  namedFields.map (fun p => (pref ++ p.1, p.2))

/-- Additive 2-run secrecy/declassification/hyperproperty obligation for `V3MachineSpec`:
    enforces REAL trace-level `DeclassifyingNI` over `stepNWithObs` whenever the machine
    declares any `secret` type OR any `hyper` clause, AND evaluates every `hc ∈ d.hypers`
    across all pairs of halted `stepNWithObs` runs! -/
def v3MachineHyperObligation (d : V3MachineSpec) (words : List InstWord) : Prop :=
  (if d.hypers.isEmpty && !v3MachineHasSecret d then True
   else
     DeclassifyingNI
       (v3MachinePublicEq d)
       (v3MachineDeclassify d)
       (Rv64RunOutcome
         (fun c => initV3MachineState d words c.st c.cmd c.args none)
         HALT_ADDR
         (v3MachineExtractPub d))) ∧
  ∀ hc ∈ d.hypers,
    ∀ (c1 c2 : V3MachineCall) (steps1 steps2 : Nat)
      (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
      v3MachineDomain d c1.st →
      v3MachineDomain d c2.st →
      v3CmdArgsValid d c1.cmd c1.args →
      v3CmdArgsValid d c2.cmd c2.args →
      stepNWithObs steps1 (initV3MachineState d words c1.st c1.cmd c1.args none) = some (s1', tr1) →
      stepNWithObs steps2 (initV3MachineState d words c2.st c2.cmd c2.args none) = some (s2', tr2) →
      s1'.pc = HALT_ADDR →
      s2'.pc = HALT_ADDR →
      let pubIn1 := .u64 c1.cmd :: projectPublicState d.states c1.st ++
        ((lookupV3Handler d.handlers c1.cmd.toNat).map (fun h => projectPublicDecls h.params c1.args)).getD []
      let pubIn2 := .u64 c2.cmd :: projectPublicState d.states c2.st ++
        ((lookupV3Handler d.handlers c2.cmd.toNat).map (fun h => projectPublicDecls h.params c2.args)).getD []
      let pubOut1 := [.u64 (s1'.getReg .x10), .u64 (s1'.getReg .x11), .u64 (s1'.getReg .x12)] ++
        ((decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s1'.mem).map
          (fun p => projectPublicState d.states p.1)).getD []
      let pubOut2 := [.u64 (s2'.getReg .x10), .u64 (s2'.getReg .x11), .u64 (s2'.getReg .x12)] ++
        ((decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s2'.mem).map
          (fun p => projectPublicState d.states p.1)).getD []
      let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st
      let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st
      let paramBs := evalV3Params d.structs d.enums d.defs d.params
      let envH : V3Env :=
        { vars    := v3HyperRunBindings hc.run1 pubIn1 (v3MachineDeclassify d c1) pubOut1 named1 tr1 s1'.cost ++
                     v3HyperRunBindings hc.run2 pubIn2 (v3MachineDeclassify d c2) pubOut2 named2 tr2 s2'.cost ++
                     paramBs
          defs    := d.defs
          structs := d.structs
          enums   := d.enums }
      evalV3Pred envH hc.body

/-- Additive 2-run secrecy/hyperproperty obligation for `V3PureSpec`. -/
def v3PureHyperObligation (d : V3PureSpec) (words : List InstWord) : Prop :=
  (if !v3PureHasSecret d then True
   else
     ConstantTimeNI
       (fun in1 in2 =>
         v3PureDomain d in1 ∧ v3PureDomain d in2 ∧
         projectPublicDecls d.inputs in1 = projectPublicDecls d.inputs in2)
       (Rv64RunOutcome
         (fun inp => initV3PureState d words inp none)
         HALT_ADDR
         (fun s' => (decodeV3PureOut d s').map (projectPublicDecls d.outputs)))) ∧
  ∀ hc ∈ d.hypers,
    ∀ (in1 in2 : List V3Val) (steps1 steps2 : Nat)
      (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List V3Val),
      v3PureDomain d in1 →
      v3PureDomain d in2 →
      stepNWithObs steps1 (initV3PureState d words in1 none) = some (s1', tr1) →
      stepNWithObs steps2 (initV3PureState d words in2 none) = some (s2', tr2) →
      s1'.pc = HALT_ADDR →
      s2'.pc = HALT_ADDR →
      decodeV3PureOut d s1' = some out1 →
      decodeV3PureOut d s2' = some out2 →
      let named1 := d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                    d.outputs.zipWith (fun p v => (p.name, v)) out1
      let named2 := d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                    d.outputs.zipWith (fun p v => (p.name, v)) out2
      let paramBs := evalV3Params d.structs d.enums d.defs d.params
      let envH : V3Env :=
        { vars    := v3HyperRunBindings hc.run1 (projectPublicDecls d.inputs in1) []
                       (projectPublicDecls d.outputs out1) named1 tr1 s1'.cost ++
                     v3HyperRunBindings hc.run2 (projectPublicDecls d.inputs in2) []
                       (projectPublicDecls d.outputs out2) named2 tr2 s2'.cost ++
                     paramBs
          defs    := d.defs
          structs := d.structs
          enums   := d.enums }
      evalV3Pred envH hc.body

/-- Additive self-stabilization (`recover within K steps`) obligation for `V3MachineSpec`
    grounded directly in `Wrela.Core.RelationsAndOwnership.SelfStabilizing` and RV64IM `stepN`! -/
def v3MachineRecoverObligation (d : V3MachineSpec) (words : List InstWord) (cb : CostBound) : Prop :=
  ∀ rc ∈ d.recovers,
    ∃ (recoverCmd : Word) (stepFn : List Word → List Word),
      (match rc.viaHandler with
       | some hName => ∃ h ∈ d.handlers, h.name = hName ∧ recoverCmd = BitVec.ofNat 64 h.cmdId
       | none       => True) ∧
      Wrela.Core.RelationsAndOwnership.SelfStabilizing rc.steps
        (fun ws => ws.length = v3MachineStateWordLen d →
          ∃ st, decodeV3State d.structs d.enums d.states ws = some (st, []) ∧ v3MachineDomain d st)
        stepFn ∧
      (∀ ws : List Word, ws.length = v3MachineStateWordLen d →
        (stepFn ws).length = v3MachineStateWordLen d) ∧
      ∀ ws : List Word,
        ws.length = v3MachineStateWordLen d →
        ∃ steps s',
          stepN steps (initMachineState words ws recoverCmd 0#64 0#64 0#64) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
          readOutWords s'.mem (v3MachineStateWordLen d) = stepFn ws

/-- Additive external service port obligation (`externPorts`) enforcing assumption satisfaction,
    post-state domain preservation, and redelivery safety/idempotence on every emitted port effect. -/
def v3MachineExternObligation (d : V3MachineSpec) : Prop :=
  ∀ ep ∈ d.externPorts,
    (ep.effects ≠ [] ∨ ep.events ≠ []) ∧
    ∀ (st : List V3Val) (cmd : Word) (args : List V3Val) (out : V3MachineOut),
      v3MachineDomain d st →
      v3CmdArgsValid d cmd args →
      denoteV3MachineValid d st cmd args out →
      (∃ eff ∈ out.effects, eff.name ∈ ep.effects) →
      v3MachineDomain d out.postState ∧
      (∀ p ∈ ep.assumptions, evalV3Pred (v3MachineStateEnv d out.postState out.effects) p) ∧
      ∀ out2 : V3MachineOut,
        denoteV3MachineValid d out.postState cmd args out2 →
        v3MachineDomain d out2.postState ∧
        (∀ p ∈ ep.assumptions,
          evalV3Pred (v3MachineStateEnv d out2.postState (out.effects ++ out2.effects)) p)

/-! ### Stream, Relate, Protocol, Compose, and CRN Domain & Step Relations -/

/-- Build state-only evaluation environment for a `V3StreamSpec`. -/
def v3StreamStateEnv (d : V3StreamSpec) (st : List V3Val) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  { vars := stBs ++ paramBs, oldVars := stBs ++ paramBs,
    defs := d.defs, structs := d.structs, enums := d.enums }

/-- Canonical initial state of a `V3StreamSpec`. -/
def v3StreamInitState (d : V3StreamSpec) : Option (List V3Val) :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let env0 : V3Env := { vars := paramBs, oldVars := paramBs, defs := d.defs,
                        structs := d.structs, enums := d.enums }
  let rec go : List V3StateDecl → Option (List V3Val)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceV3ValToType d.structs d.enums 8 (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
        | none   => defaultV3Val d.structs d.enums V3_TYPE_FUEL sd.ty
      if V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  go d.states

/-- Admissible state domain for a `V3StreamSpec`. -/
def v3StreamDomain (d : V3StreamSpec) (st : List V3Val) : Prop :=
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  v3StatesMatchVals d.structs d.enums d.states st ∧
  ∀ inv ∈ d.invariants, evalV3Pred (v3StreamStateEnv d st) inv

/-- Admissible input chunk for a `V3StreamSpec` at state `st`. -/
def v3StreamInputsAdmissible (d : V3StreamSpec) (st inp : List V3Val) : Prop :=
  v3DeclsMatchVals d.structs d.enums d.inputs inp ∧
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
  let envReq : V3Env := { vars := inBs ++ stBs ++ paramBs, oldVars := stBs ++ paramBs,
                          defs := d.defs, structs := d.structs, enums := d.enums }
  ∀ req ∈ d.requires, evalV3Pred envReq req

/-- Chunk transition validity relation for `V3StreamSpec` (enforcing `d.outputs` typing,
    `d.ensures`, and `d.chunkStmts`). -/
def v3StreamStepValid (d : V3StreamSpec) (st inp st' out : List V3Val) : Prop :=
  v3StatesMatchVals d.structs d.enums d.states st' ∧
  v3DeclsMatchVals d.structs d.enums d.outputs out ∧
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let oldStBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let newStBs := d.states.zipWith (fun sd v => (sd.name, v)) st'
  let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
  let outBs := d.outputs.zipWith (fun p v => (p.name, v)) out
  let envEns : V3Env := { vars := outBs ++ newStBs ++ inBs ++ paramBs,
                          oldVars := oldStBs ++ inBs ++ paramBs,
                          defs := d.defs, structs := d.structs, enums := d.enums }
  (∀ ens ∈ d.ensures, evalV3Pred envEns ens) ∧
  (d.chunkStmts = [] ∨
    ∃ res : V3StmtResult,
      ExecV3Stmts envEns d.chunkStmts res ∧
      match res with
      | .ok envFinal _ _ _ _ | .cont envFinal _ _ _ =>
        extractV3StateVals d.structs d.enums d.states envFinal.vars = some st'
      | .reject _ => False)

/-- Canonical input chunk size `n` for cost/budget evaluation of a `V3StreamSpec`. -/
def v3StreamInputSize (d : V3StreamSpec) (inp : List V3Val) : Nat :=
  let rec go : List V3VarDecl → List V3Val → Nat
    | [], _ => 1
    | _, [] => 1
    | decl :: restD, v :: restV =>
      match decl.ty.unwrapGraded, v with
      | .bytes _ _, .bytes bs => bs.length
      | .array _ _ _, .arr xs => xs.length
      | _, _                  => go restD restV
  go d.inputs inp

/-- Bidirectional relation validity predicate for `V3RelateSpec`. -/
def v3RelateHolds (d : V3RelateSpec) (a b : V3Val) : Prop :=
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  V3Val.hasType d.structs d.enums a d.lhs.ty ∧
  V3Val.hasType d.structs d.enums b d.rhs.ty ∧
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let env : V3Env :=
    { vars    := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
      oldVars := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
      defs    := d.defs
      structs := d.structs
      enums   := d.enums }
  (∀ req ∈ d.requires, evalV3Pred env req) ∧
  (∀ ens ∈ d.ensures, evalV3Pred env ens)

/-- Canonical size metric for a `V3RelateSpec` value. -/
def v3RelateValSize : V3Val → Nat
  | .bytes bs => bs.length
  | .arr xs   => xs.length
  | _         => 1

/-- Lossless desugaring of a `V3ProtocolSpec` into its underlying `V3MachineSpec`
    (matching Core #4 multiparty session desugaring). -/
def V3ProtocolSpec.toMachineSpec (d : V3ProtocolSpec) : V3MachineSpec :=
  { name        := d.name
    params      := d.params
    structs     := d.structs
    enums       := d.enums
    defs        := d.defs
    vocabs      := d.vocabs
    states      := d.states
    effects     := d.effects
    externPorts := []
    entropies   := []
    invariants  := d.invariants
    recovers    := []
    hypers      := []
    handlers    := d.steps }

/-- Flattened state list across all children of a `V3ComposeSpec`. -/
def v3ComposeAllStates (d : V3ComposeSpec) : List V3StateDecl :=
  (d.children.map (fun c => c.2.states)).flatten

/-- Canonical initial composite state across all children of a `V3ComposeSpec`. -/
def v3ComposeInitState (d : V3ComposeSpec) : Option (List (List V3Val)) :=
  let rec go : List (String × V3MachineSpec) → Option (List (List V3Val))
    | [] => some []
    | (_, child) :: rest =>
      match v3MachineInitState child, go rest with
      | some cSt, some rSt => some (cSt :: rSt)
      | _, _               => none
  go d.children

/-- Build evaluation environment for `V3ComposeSpec` invariants and ensures. -/
def v3ComposeEnv (d : V3ComposeSpec) (st : List (List V3Val)) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let childBs := (d.children.zipWith (fun c cSt =>
    let fields := c.2.states.zipWith (fun sd v => (sd.name, v)) cSt
    (c.1, V3Val.structVal c.2.name fields) :: fields) st).flatten
  { vars := childBs ++ paramBs, oldVars := childBs ++ paramBs,
    defs := d.defs, structs := d.structs, enums := d.enums }

/-- Admissible composite state domain for a `V3ComposeSpec`. -/
def v3ComposeDomain (d : V3ComposeSpec) (st : List (List V3Val)) : Prop :=
  d.children ≠ [] ∧
  d.maxHops ≤ MAX_HOPS_LIMIT ∧
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  st.length = d.children.length ∧
  (∀ (i : Nat) (hc : i < d.children.length) (hs : i < st.length),
    v3MachineDomain (d.children[i]'hc).2 (st[i]'hs)) ∧
  ∀ inv ∈ d.invariants, evalV3Pred (v3ComposeEnv d st) inv

/-- Look up an exposed handler on `V3ComposeSpec` by `cmdId`. -/
def lookupV3ExposedHandler (ehs : List V3ExposedHandler) (cmdId : Nat) : Option V3ExposedHandler :=
  ehs.find? (fun eh => eh.cmdId == cmdId)

/-- Admissible command arguments for a `V3ComposeSpec`. -/
def v3ComposeCmdArgsValid (d : V3ComposeSpec) (cmd : Word) (args : List V3Val) : Prop :=
  match lookupV3ExposedHandler d.exposedHandlers cmd.toNat with
  | some eh => v3DeclsMatchVals d.structs d.enums eh.params args
  | none    => True

/-- Encode a composite state into flat RV64IM words (concatenation of child states). -/
def encodeV3ComposeState (d : V3ComposeSpec) (st : List (List V3Val)) : List Word :=
  (d.children.zipWith (fun c cSt => encodeV3State c.2.structs c.2.enums c.2.states cSt) st).flatten

/-- Decode a composite state from RV64IM memory starting at `OUT_BASE`. -/
def decodeV3ComposeStateFromMem (d : V3ComposeSpec) (m : Word → BitVec 8) :
    Option (List (List V3Val) × Nat) :=
  let rec go : List (String × V3MachineSpec) → Nat → Option (List (List V3Val) × Nat)
    | [], off => some ([], off)
    | (_, child) :: rest, off =>
      match decodeV3ValsFromMem child.structs child.enums OUT_BASE m (child.states.map (·.ty)) off with
      | none => none
      | some (cSt, off') =>
        match go rest off' with
        | none => none
        | some (rSt, fin) => some (cSt :: rSt, fin)
  go d.children 0

/-- Decoded observable result of one `V3ComposeSpec` transition. -/
structure V3ComposeOut where
  status    : U64
  reply     : U64
  postState : List (List V3Val)
  effects   : List EffectRecord
  deriving Repr

/-- Bounded routed effect propagation (`≤ hops` hops) across `V3ComposeSpec.children`. -/
def RouteV3Effects (d : V3ComposeSpec) :
    Nat → List (List V3Val) → List (String × V3EffectEvent) →
    List (List V3Val) → List V3EffectEvent → Prop
  | _, st, [], stFin, expEffs =>
    stFin = st ∧ expEffs = []
  | 0, _, _ :: _, _, _ => False
  | hops + 1, st, (srcAlias, ev) :: pending, stFin, expEffs =>
    let exposed := d.exposedEffects.filterMap (fun ee =>
      if ee.1 == srcAlias && ee.2.1 == ev.name then
        some { ev with name := ee.2.2 }
      else none)
    match d.routes.find? (fun r => r.srcAlias == srcAlias && r.srcEff == ev.name) with
    | none =>
      ∃ restExp,
        RouteV3Effects d hops st pending stFin restExp ∧
        expEffs = exposed ++ restExp
    | some edge =>
      match d.children.findIdx? (fun c => c.1 == edge.dstAlias) with
      | none => False
      | some dstIdx =>
        match d.children[dstIdx]?, st[dstIdx]? with
        | some (_, dstMach), some dstSt =>
          match dstMach.handlers.find? (fun h => h.name == edge.dstCmd) with
          | none => False
          | some dstH =>
            ∃ dstOut restExp,
              denoteV3MachineValid dstMach dstSt (BitVec.ofNat 64 dstH.cmdId) ev.args dstOut ∧
              v3MachineDomain dstMach dstOut.postState ∧
              let st' := st.set dstIdx dstOut.postState
              let newPending := pending ++ dstOut.effects.map (fun e => (edge.dstAlias, e))
              RouteV3Effects d hops st' newPending stFin restExp ∧
              expEffs = exposed ++ restExp
        | _, _ => False

/-- Single-step composite transition validity relation for a `V3ComposeSpec`. -/
def denoteV3ComposeValid (d : V3ComposeSpec) (st : List (List V3Val)) (cmd : Word)
    (args : List V3Val) (out : V3ComposeOut) : Prop :=
  match lookupV3ExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = []
  | some eh =>
    match d.children.findIdx? (fun c => c.1 == eh.targetAlias) with
    | none => False
    | some idx =>
      match d.children[idx]?, st[idx]? with
      | some (_, targetMach), some targetSt =>
        match targetMach.handlers.find? (fun h => h.name == eh.targetCmd) with
        | none => False
        | some targetH =>
          let paramBs := evalV3Params d.structs d.enums d.defs d.params
          let argBs := eh.params.zipWith (fun p v => (p.name, v)) args
          let envArg : V3Env := { vars := argBs ++ paramBs, defs := d.defs,
                                  structs := d.structs, enums := d.enums }
          let callArgs :=
            if eh.argExprs.isEmpty then args
            else eh.argExprs.map (evalV3Expr V3_EVAL_FUEL envArg)
          (∀ a ∈ callArgs, a ≠ .err) ∧
          ∃ targetOut expEffs,
            denoteV3MachineValid targetMach targetSt (BitVec.ofNat 64 targetH.cmdId) callArgs targetOut ∧
            v3MachineDomain targetMach targetOut.postState ∧
            if targetOut.status == 1#64 then
              out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = []
            else
              let st1 := st.set idx targetOut.postState
              RouteV3Effects d d.maxHops st1
                (targetOut.effects.map (fun e => (eh.targetAlias, e)))
                out.postState expEffs ∧
              out.status = 0#64 ∧
              out.effects.length = expEffs.length ∧
              (∀ ens ∈ d.ensures, evalV3Pred (v3ComposeEnv d out.postState) ens)
      | _, _ => False

/-- Canonical state size for `V3ComposeSpec`. -/
def v3ComposeStateSize (d : V3ComposeSpec) : Nat :=
  max 1 (d.children.map (fun c => v3MachineStateWordLen c.2)).sum

/-- Convert a `V3CrnRule` (with positive integer rate) into a `PopulationCrn.CrnRule String`. -/
def V3CrnRule.toPopRule (r : V3CrnRule) : Wrela.Semantics.PopulationCrn.CrnRule String :=
  { reactants := r.reactants
    products  := r.products
    rateNum   := if 0 < r.rateNum then r.rateNum.toNat else 0
    rateDen   := r.rateDen }

/-- Synthesize `V3StateDecl`s combining CRN populations (as `Bag`) and declared `states`. -/
def v3CrnAllStates (d : V3CrnSpec) : List V3StateDecl :=
  let popStates : List V3StateDecl := d.populations.map (fun p =>
    let popTy : V3Type := match d.enums.head? with
      | some ed => .bag (.named ed.name)
      | none    => .bag .u64
    { name := p.1, durability := .durable, ty := popTy, init := none })
  popStates ++ d.states

/-- Canonical initial state of a `V3CrnSpec`. -/
def v3CrnInitState (d : V3CrnSpec) : Option (List V3Val) :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let env0 : V3Env := { vars := paramBs, oldVars := paramBs, defs := d.defs,
                        structs := d.structs, enums := d.enums }
  let popInits : List V3Val := d.populations.map (fun p =>
    let k := match d.enums.head? with
      | some ed => ed.variants.length
      | none    => 1
    match k with
    | 0 => .arr []
    | m + 1 => .arr (.u64 (BitVec.ofNat 64 p.2) :: List.replicate m (.u64 0#64)))
  let rec go : List V3StateDecl → Option (List V3Val)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceV3ValToType d.structs d.enums 8 (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
        | none   => defaultV3Val d.structs d.enums V3_TYPE_FUEL sd.ty
      if V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  (go d.states).map (popInits ++ ·)

/-- Convert a `V3CrnSpec` into its underlying `V3MachineSpec` view for handler execution. -/
def V3CrnSpec.toMachineView (d : V3CrnSpec) : V3MachineSpec :=
  { name        := d.name
    params      := d.params
    structs     := d.structs
    enums       := d.enums
    defs        := d.defs
    vocabs      := d.vocabs
    states      := v3CrnAllStates d
    effects     := []
    externPorts := []
    entropies   := []
    invariants  := d.invariants
    recovers    := []
    hypers      := []
    handlers    := d.handlers }

/-- Admissible state domain for a `V3CrnSpec`: positive CRN rates + valid populations + invariants. -/
def v3CrnDomain (d : V3CrnSpec) (st : List V3Val) : Prop :=
  d.populations ≠ [] ∧
  d.rules ≠ [] ∧
  (∀ r ∈ d.rules, 0 < r.rateNum ∧ 0 < r.rateDen) ∧
  v3MachineDomain d.toMachineView st

/-- Single-step transition validity for a `V3CrnSpec` (enforcing handler stmts + `d.ensures`). -/
def denoteV3CrnValid (d : V3CrnSpec) (st : List V3Val) (cmd : Word)
    (args : List V3Val) (out : V3MachineOut) : Prop :=
  denoteV3MachineValid d.toMachineView st cmd args out ∧
  (out.status = 0#64 → ∀ ens ∈ d.ensures, evalV3Pred (v3MachineStateEnv d.toMachineView out.postState) ens)

/-- Canonical state size for `V3CrnSpec`. -/
def v3CrnStateSize (d : V3CrnSpec) : Nat :=
  v3MachineStateSize d.toMachineView

/-! ============================================================================
    Section 6: Top-Level Constitutional Predicates
    (`TotalCorrectV3Spec`, `WithinBudgetV3Spec`, `NonVacuousV3`, `SpecImpossibleV3`)
    ============================================================================ -/

/-- Behavioral total correctness obligation for a `V3MachineSpec`. -/
def TotalCorrectV3Machine (d : V3MachineSpec) (words : List InstWord) (cb : CostBound) : Prop :=
  cb.valid ∧
  words.length ≤ MAX_CODE_WORDS ∧
  v3MachineHyperObligation d words ∧
  v3MachineRecoverObligation d words cb ∧
  v3MachineExternObligation d ∧
  (∀ (st : List V3Val) (cmd : Word) (args : List V3Val),
    v3MachineDomain d st →
    v3CmdArgsValid d cmd args →
    if d.entropies.isEmpty then
      ∃ steps s' out,
        stepN steps (initV3MachineState d words st cmd args none) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out ∧
        v3MachineDomain d out.postState ∧
        denoteV3MachineValid d st cmd args out
    else
      ∀ tape : EntropyTape,
        ∃ steps s' out,
          stepN steps (initV3MachineState d words st cmd args (some tape)) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
          (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
          decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out ∧
          v3MachineDomain d out.postState ∧
          denoteV3MachineValid d st cmd args out)

/-- Unified behavioral total correctness obligation (`BehaviorId` layer) across ALL
    v3, v4, and v5+ specification kinds (`pure`, `machine`, `stream`, `relate`, `protocol`,
    `compose`, `crn`), strictly grounded in deterministic RV64IM execution (`stepN` & `stepNWithObs`)
    and fixed spec-derived ABIs with ZERO deploy-only numeric bounds! -/
def TotalCorrectV3Spec (spec : V3Spec) (words : List InstWord) (cb : CostBound) : Prop :=
  match spec with
  | .pure d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    v3PureHyperObligation d words ∧
    (∀ (inp : List V3Val),
      v3PureDomain d inp →
      if d.entropies.isEmpty then
        ∃ steps s' out,
          stepN steps (initV3PureState d words inp none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3PureInputSize d inp)) ∧
          decodeV3PureOut d s' = some out ∧
          v3PureSpecHolds d inp out
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initV3PureState d words inp (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3PureInputSize d inp)) ∧
            decodeV3PureOut d s' = some out ∧
            v3PureSpecHolds d inp out)
  | .machine d => TotalCorrectV3Machine d words cb
  | .stream d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.productive = true ∧
    (∃ initSt, v3StreamInitState d = some initSt ∧ v3StreamDomain d initSt) ∧
    (if !v3StreamHasSecret d && d.hypers.isEmpty then True
     else
       ConstantTimeNI
         (fun (p1 p2 : List V3Val × List V3Val) =>
           v3StreamDomain d p1.1 ∧ v3StreamDomain d p2.1 ∧
           v3StreamInputsAdmissible d p1.1 p1.2 ∧ v3StreamInputsAdmissible d p2.1 p2.2 ∧
           projectPublicState d.states p1.1 = projectPublicState d.states p2.1 ∧
           projectPublicDecls d.inputs p1.2 = projectPublicDecls d.inputs p2.2)
         (Rv64RunOutcome
           (fun p => initV3StreamState d words p.1 p.2 none)
           HALT_ADDR
           (fun s' => (decodeV3StreamOut d s').map (fun q =>
             (projectPublicState d.states q.1, projectPublicDecls d.outputs q.2))))) ∧
    (∀ (st inp : List V3Val),
      v3StreamDomain d st →
      v3StreamInputsAdmissible d st inp →
      if d.entropies.isEmpty then
        ∃ steps s' st' out,
          stepN steps (initV3StreamState d words st inp none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3StreamInputSize d inp)) ∧
          decodeV3StreamOut d s' = some (st', out) ∧
          v3StreamDomain d st' ∧
          v3StreamStepValid d st inp st' out
      else
        ∀ tape : EntropyTape,
          ∃ steps s' st' out,
            stepN steps (initV3StreamState d words st inp (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3StreamInputSize d inp)) ∧
            decodeV3StreamOut d s' = some (st', out) ∧
            v3StreamDomain d st' ∧
            v3StreamStepValid d st inp st' out)
  | .relate d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    (∀ a b : V3Val,
      v3RelateHolds d a b →
      (∃ stepsF sF,
        stepN stepsF (initV3RelateState d words false a) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval (v3RelateValSize a)) ∧
        decodeV3RelateOut d false sF = some (0#64, some b)) ∧
      (∃ stepsI sI,
        stepN stepsI (initV3RelateState d words true b) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval (v3RelateValSize b)) ∧
        decodeV3RelateOut d true sI = some (0#64, some a))) ∧
    (∃ fwd inv,
      Wrela.Core.RelationsAndOwnership.RoundTripSound
        { rel := v3RelateHolds d, fwd := fwd, inv := inv })
  | .protocol d =>
    d.roles ≠ [] ∧
    TotalCorrectV3Machine d.toMachineSpec words cb
  | .compose d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.children ≠ [] ∧
    d.maxHops ≤ MAX_HOPS_LIMIT ∧
    (∀ (st : List (List V3Val)) (cmd : Word) (args : List V3Val),
      v3ComposeDomain d st →
      v3ComposeCmdArgsValid d cmd args →
      let ehParams := (lookupV3ExposedHandler d.exposedHandlers cmd.toNat).map (·.params) |>.getD []
      let (a0, a1, a2, extraWords) := encodeV3HandlerArgs d.structs d.enums ehParams args
      ∃ steps s' postSt,
        stepN steps (initMachineState words (encodeV3ComposeState d st ++ extraWords) cmd a0 a1 a2) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3ComposeStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3ComposeStateFromMem d s'.mem = some (postSt, (encodeV3ComposeState d postSt).length) ∧
        v3ComposeDomain d postSt ∧
        denoteV3ComposeValid d st cmd args
          { status    := s'.getReg .x10
            reply     := s'.getReg .x11
            postState := postSt
            effects   := readEffects s'.mem (s'.getReg .x12).toNat })
  | .crn d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.populations ≠ [] ∧
    d.rules ≠ [] ∧
    (∀ r ∈ d.rules, 0 < r.rateNum ∧ 0 < r.rateDen) ∧
    (∀ (st : List V3Val) (cmd : Word) (args : List V3Val),
      v3CrnDomain d st →
      v3CmdArgsValid d.toMachineView cmd args →
      ∃ steps s' out,
        stepN steps (initV3MachineState d.toMachineView words st cmd args none) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3CrnStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3MachineOut d.toMachineView (v3CmdOkTy d.toMachineView cmd) s' = some out ∧
        v3CrnDomain d out.postState ∧
        denoteV3CrnValid d st cmd args out)

/-- Extract the admissible size range `(lo, hi)` of a `V3Type` for deploy budget checking. -/
def v3TypeSizeRange : V3Type → Nat × Nat
  | .graded _ _ inner => v3TypeSizeRange inner
  | .bytes minLen maxLen => (minLen, maxLen)
  | .array _ minLen maxLen => (minLen, maxLen)
  | _ => (1, 1)

/-- Canonical `[lo, hi]` input/state size range for deploy-layer budget evaluation. -/
def v3SpecSizeRange : V3Spec → Nat × Nat
  | .pure d =>
    match d.inputs.find? (fun p =>
      match p.ty.unwrapGraded with
      | .bytes _ _ | .array _ _ _ => true
      | _                         => false) with
    | some p => v3TypeSizeRange p.ty
    | none   => (1, 1)
  | .machine d =>
    let sz := v3MachineStateSize d
    (sz, sz)
  | .stream d =>
    match d.inputs.find? (fun p =>
      match p.ty.unwrapGraded with
      | .bytes _ _ | .array _ _ _ => true
      | _                         => false) with
    | some p => v3TypeSizeRange p.ty
    | none   => (1, 1)
  | .relate d => v3TypeSizeRange d.lhs.ty
  | .protocol d =>
    let sz := v3MachineStateSize d.toMachineSpec
    (sz, sz)
  | .compose d =>
    let sz := v3ComposeStateSize d
    (sz, sz)
  | .crn d =>
    let sz := v3CrnStateSize d
    (sz, sz)

/-- Strictly deploy-layer budget admissibility obligation (`DeployId` layer).
    Checks `cb` against `deploy.stepBudget` and all optional deploy bounds
    (`streamWithinSteps`, `encodeStepBudget`, `decodeStepBudget`, `expectedStepsNum`/`Den`)
    across the admissible input size range of `spec`. -/
def WithinBudgetV3Spec (spec : V3Spec) (deploy : DeployBudgetV3Spec) (cb : CostBound) : Prop :=
  let (lo, hi) := v3SpecSizeRange spec
  cb.valid ∧
  deploy.stepBudget.valid ∧
  deploy.maxEffects ≤ MAX_EFFECTS ∧
  (∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n ≤ deploy.stepBudget.eval n) ∧
  (match deploy.streamWithinSteps with
   | some sb => sb.valid ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n ≤ sb.eval n
   | none    => True) ∧
  (match deploy.encodeStepBudget with
   | some eb => eb.valid ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n ≤ eb.eval n
   | none    => True) ∧
  (match deploy.decodeStepBudget with
   | some db => db.valid ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n ≤ db.eval n
   | none    => True) ∧
  (match deploy.expectedStepsNum, deploy.expectedStepsDen with
   | some num, some den => 0 < num ∧ 0 < den
   | none, none         => True
   | _, _               => False)

/-- Anti-vacuity obligation for a `V3MachineSpec` (including `ReachableFromInitV3`
    accepting witnesses for every handler and rejecting witnesses for every guarded handler). -/
def NonVacuousV3Machine (d : V3MachineSpec) : Prop :=
  d.handlers ≠ [] ∧
  (∃ initSt, v3MachineInitState d = some initSt ∧ v3MachineDomain d initSt) ∧
  ∀ h ∈ d.handlers,
    (∃ st args out,
      ReachableFromInitV3 d st ∧
      v3DeclsMatchVals d.structs d.enums h.params args ∧
      denoteV3MachineValid d st (BitVec.ofNat 64 h.cmdId) args out ∧
      out.status = 0#64 ∧
      v3MachineDomain d out.postState) ∧
    (v3HandlerHasGuards h = true →
      ∃ st args out,
        ReachableFromInitV3 d st ∧
        v3DeclsMatchVals d.structs d.enums h.params args ∧
        denoteV3MachineValid d st (BitVec.ofNat 64 h.cmdId) args out ∧
        out.status = 1#64 ∧
        v3MachineDomain d out.postState)

/-- Constitutional anti-vacuity obligation (`NonVacuousV3`) across all 7 v3+ spec kinds:
    blocks empty/tautological pure ensures, Garden-of-Eden unreachable machine handlers,
    dead reject guards, non-productive streams, trivial relations, empty protocols/compositions/CRNs. -/
def NonVacuousV3 : V3Spec → Prop
  | .pure d =>
    d.ensures ≠ [] ∧
    d.outputs ≠ [] ∧
    (∃ inp outGood, v3PureDomain d inp ∧ v3PureSpecHolds d inp outGood) ∧
    (∃ inp outBad,
      v3PureDomain d inp ∧
      v3DeclsMatchVals d.structs d.enums d.outputs outBad ∧
      ¬ v3PureEnsuresHolds d inp outBad)
  | .machine d => NonVacuousV3Machine d
  | .stream d =>
    d.productive = true ∧
    d.outputs ≠ [] ∧
    (∃ initSt, v3StreamInitState d = some initSt ∧ v3StreamDomain d initSt) ∧
    (∃ st inp st' outGood,
      v3StreamDomain d st ∧
      v3StreamInputsAdmissible d st inp ∧
      v3StreamStepValid d st inp st' outGood ∧
      v3StreamDomain d st') ∧
    (∃ st inp st' outBad,
      v3StreamDomain d st ∧
      v3StreamInputsAdmissible d st inp ∧
      v3StreamDomain d st' ∧
      v3DeclsMatchVals d.structs d.enums d.outputs outBad ∧
      ¬ v3StreamStepValid d st inp st' outBad)
  | .relate d =>
    d.ensures ≠ [] ∧
    (∃ a b, v3RelateHolds d a b) ∧
    (∃ a bBad,
      V3Val.hasType d.structs d.enums a d.lhs.ty ∧
      V3Val.hasType d.structs d.enums bBad d.rhs.ty ∧
      ¬ v3RelateHolds d a bBad)
  | .protocol d =>
    d.roles ≠ [] ∧
    NonVacuousV3Machine d.toMachineSpec
  | .compose d =>
    d.children ≠ [] ∧
    d.exposedHandlers ≠ [] ∧
    (∀ c ∈ d.children, NonVacuousV3Machine c.2) ∧
    (∃ initSt, v3ComposeInitState d = some initSt ∧ v3ComposeDomain d initSt) ∧
    ∀ eh ∈ d.exposedHandlers,
      ∃ st args out,
        v3ComposeDomain d st ∧
        v3DeclsMatchVals d.structs d.enums eh.params args ∧
        denoteV3ComposeValid d st (BitVec.ofNat 64 eh.cmdId) args out ∧
        out.status = 0#64 ∧
        v3ComposeDomain d out.postState
  | .crn d =>
    d.populations ≠ [] ∧
    d.rules ≠ [] ∧
    d.handlers ≠ [] ∧
    (∀ r ∈ d.rules, 0 < r.rateNum ∧ 0 < r.rateDen) ∧
    (∃ initSt, v3CrnInitState d = some initSt ∧ v3CrnDomain d initSt) ∧
    ∀ h ∈ d.handlers,
      ∃ st args out,
        v3CrnDomain d st ∧
        v3DeclsMatchVals d.structs d.enums h.params args ∧
        denoteV3CrnValid d st (BitVec.ofNat 64 h.cmdId) args out ∧
        out.status = 0#64 ∧
        v3CrnDomain d out.postState

/-- CAS refutation predicate for a `V3MachineSpec`. -/
def SpecImpossibleV3Machine (d : V3MachineSpec) : Prop :=
  (∃ (st : List V3Val) (cmd : Word) (args : List V3Val),
    v3MachineDomain d st ∧
    v3CmdArgsValid d cmd args ∧
    ∀ out : V3MachineOut, ¬ (denoteV3MachineValid d st cmd args out ∧ v3MachineDomain d out.postState)) ∨
  ¬ NonVacuousV3Machine d

/-- Constitutional CAS refutation predicate (`SpecImpossibleV3`) across all 7 v3+ spec kinds. -/
def SpecImpossibleV3 : V3Spec → Prop
  | .pure d =>
    ∃ inp : List V3Val, v3PureDomain d inp ∧ ∀ out : List V3Val, ¬ v3PureSpecHolds d inp out
  | .machine d => SpecImpossibleV3Machine d
  | .stream d =>
    d.productive = false ∨
    (∃ (st inp : List V3Val),
      v3StreamDomain d st ∧
      v3StreamInputsAdmissible d st inp ∧
      ∀ (st' out : List V3Val), ¬ (v3StreamStepValid d st inp st' out ∧ v3StreamDomain d st')) ∨
    ¬ NonVacuousV3 (.stream d)
  | .relate d =>
    (∃ a b1 b2 : V3Val, v3RelateHolds d a b1 ∧ v3RelateHolds d a b2 ∧ b1 ≠ b2) ∨
    (∃ a1 a2 b : V3Val, v3RelateHolds d a1 b ∧ v3RelateHolds d a2 b ∧ a1 ≠ a2) ∨
    ¬ NonVacuousV3 (.relate d)
  | .protocol d =>
    SpecImpossibleV3Machine d.toMachineSpec ∨ d.roles = [] ∨ ¬ NonVacuousV3 (.protocol d)
  | .compose d =>
    (∃ (st : List (List V3Val)) (cmd : Word) (args : List V3Val),
      v3ComposeDomain d st ∧
      v3ComposeCmdArgsValid d cmd args ∧
      ∀ out : V3ComposeOut, ¬ (denoteV3ComposeValid d st cmd args out ∧ v3ComposeDomain d out.postState)) ∨
    ¬ NonVacuousV3 (.compose d)
  | .crn d =>
    (∃ (st : List V3Val) (cmd : Word) (args : List V3Val),
      v3CrnDomain d st ∧
      v3CmdArgsValid d.toMachineView cmd args ∧
      ∀ out : V3MachineOut, ¬ (denoteV3CrnValid d st cmd args out ∧ v3CrnDomain d out.postState)) ∨
    ¬ NonVacuousV3 (.crn d)

/-! ============================================================================
    Section 7: Proved Soundness & Anti-Vacuity Meta-Theorems (Zero `sorry`, Zero Custom Axioms)
    ============================================================================ -/

/-- Any loaded program within `MAX_CODE_WORDS` has `none` at `HALT_ADDR`. -/
theorem loadWords_haltAddr_none (words : List InstWord) (hlen : words.length ≤ MAX_CODE_WORDS) :
    loadWords CODE_BASE words HALT_ADDR = none := by
  unfold loadWords
  have hoff : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
  rw [hoff]
  have hge : words.length ≤ 4096 / 4 := by
    unfold MAX_CODE_WORDS at hlen; omega
  simp [List.getElem?_eq_none hge]

/-- Determinism of RV64IM halting states: if `s.code HALT_ADDR = none`, any two executions
    halting at `HALT_ADDR` take identical step counts and reach the exact same state. -/
theorem stepN_halt_unique {s s1 s2 : MachineState} {k1 k2 : Nat}
    (hcode : s.code HALT_ADDR = none)
    (h1 : stepN k1 s = some s1) (hh1 : s1.pc = HALT_ADDR)
    (h2 : stepN k2 s = some s2) (hh2 : s2.pc = HALT_ADDR) :
    k1 = k2 ∧ s1 = s2 := by
  induction k1 generalizing k2 s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h1
    subst h1
    cases k2 with
    | zero =>
      simp only [stepN_zero, Option.some.injEq] at h2
      exact ⟨rfl, h2⟩
    | succ m =>
      unfold stepN at h2
      have hnone : step s = none := by
        unfold step
        rw [hh1, hcode]
      rw [hnone] at h2
      cases h2
  | succ n ih =>
    unfold stepN at h1
    cases hstep : step s with
    | none => rw [hstep] at h1; cases h1
    | some s' =>
      rw [hstep] at h1
      dsimp only at h1
      cases k2 with
      | zero =>
        simp only [stepN_zero, Option.some.injEq] at h2
        subst h2
        have hnone : step s = none := by
          unfold step
          rw [hh2, hcode]
        rw [hnone] at hstep
        cases hstep
      | succ m =>
        unfold stepN at h2
        rw [hstep] at h2
        dsimp only at h2
        have hcode' : s'.code HALT_ADDR = none := by
          rw [step_code hstep]; exact hcode
        obtain ⟨hnm, hsEq⟩ := ih hcode' h1 h2
        exact ⟨congrArg Nat.succ hnm, hsEq⟩

private theorem specImpossibleV3Machine_blocks
    (d : V3MachineSpec) (himp : SpecImpossibleV3Machine d)
    (words : List InstWord) (cb : CostBound) :
    ¬ (TotalCorrectV3Machine d words cb ∧ NonVacuousV3Machine d) := by
  rintro ⟨htc, hnv⟩
  rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotNv
  · obtain ⟨_, _, _, _, _, hrun⟩ := htc
    have hstep := hrun st cmd args hdom hargs
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hstep
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hstep
      exact hno out ⟨hval, hpostDom⟩
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hstep (fun _ => 0#64)
      exact hno out ⟨hval, hpostDom⟩
  · exact hnotNv hnv

/-- **Meta-Theorem 1 (`specImpossibleV3_blocks_totalCorrectV3Spec`):**
    If `SpecImpossibleV3 spec` holds for ANY v3/v4/v5+ specification `spec`, then NO RV64IM
    binary `words` and NO `CostBound` `cb` can ever simultaneously satisfy
    `TotalCorrectV3Spec spec words cb ∧ NonVacuousV3 spec`. -/
theorem specImpossibleV3_blocks_totalCorrectV3Spec
    (spec : V3Spec) (himp : SpecImpossibleV3 spec)
    (words : List InstWord) (cb : CostBound) :
    ¬ (TotalCorrectV3Spec spec words cb ∧ NonVacuousV3 spec) := by
  rintro ⟨htc, hnv⟩
  cases spec with
  | pure d =>
    obtain ⟨inp, hdom, hno⟩ := himp
    obtain ⟨_, _, _, hrun⟩ := htc
    have hstep := hrun inp hdom
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hstep
      obtain ⟨_, _, out, _, _, _, _, hvalid⟩ := hstep
      exact hno out hvalid
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨_, _, out, _, _, _, _, hvalid⟩ := hstep (fun _ => 0#64)
      exact hno out hvalid
  | machine d =>
    exact specImpossibleV3Machine_blocks d himp words cb ⟨htc, hnv⟩
  | stream d =>
    rcases himp with hnonProd | ⟨st, inp, hdom, hadm, hno⟩ | hnotNv
    · have hprod : d.productive = true := htc.2.2.1
      rw [hnonProd] at hprod
      exact Bool.noConfusion hprod
    · obtain ⟨_, _, _, _, _, hrun⟩ := htc
      have hstep := hrun st inp hdom hadm
      cases hent : d.entropies.isEmpty with
      | true =>
        simp only [hent, ↓reduceIte] at hstep
        obtain ⟨_, _, st', out, _, _, _, _, hdom', hvalid⟩ := hstep
        exact hno st' out ⟨hvalid, hdom'⟩
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨_, _, st', out, _, _, _, _, hdom', hvalid⟩ := hstep (fun _ => 0#64)
        exact hno st' out ⟨hvalid, hdom'⟩
    · exact hnotNv hnv
  | relate d =>
    obtain ⟨_, hlen, hbi, _⟩ := htc
    have hcodeNone : ∀ isInv v, (initV3RelateState d words isInv v).code HALT_ADDR = none := by
      intro isInv v
      exact loadWords_haltAddr_none words hlen
    rcases himp with ⟨a, b1, b2, h1, h2, hne⟩ | ⟨a1, a2, b, h1, h2, hne⟩ | hnotNv
    · obtain ⟨⟨k1, s1, hr1, hh1, _, hd1⟩, _⟩ := hbi a b1 h1
      obtain ⟨⟨k2, s2, hr2, hh2, _, hd2⟩, _⟩ := hbi a b2 h2
      have ⟨_, hsEq⟩ := stepN_halt_unique (hcodeNone false a) hr1 hh1 hr2 hh2
      rw [hsEq] at hd1
      rw [hd1] at hd2
      simp only [Option.some.injEq, Prod.mk.injEq] at hd2
      exact hne hd2.2
    · obtain ⟨_, ⟨k1, s1, hr1, hh1, _, hd1⟩⟩ := hbi a1 b h1
      obtain ⟨_, ⟨k2, s2, hr2, hh2, _, hd2⟩⟩ := hbi a2 b h2
      have ⟨_, hsEq⟩ := stepN_halt_unique (hcodeNone true b) hr1 hh1 hr2 hh2
      rw [hsEq] at hd1
      rw [hd1] at hd2
      simp only [Option.some.injEq, Prod.mk.injEq] at hd2
      exact hne hd2.2
    · exact hnotNv hnv
  | protocol d =>
    rcases himp with himpM | hnoRoles | hnotNv
    · obtain ⟨_, htcM⟩ := htc
      obtain ⟨_, hnvM⟩ := hnv
      exact specImpossibleV3Machine_blocks d.toMachineSpec himpM words cb ⟨htcM, hnvM⟩
    · exact htc.1 hnoRoles
    · exact hnotNv hnv
  | compose d =>
    rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotNv
    · obtain ⟨_, _, _, _, hrun⟩ := htc
      obtain ⟨_, s', postSt, _, _, _, _, _, hpostDom, hval⟩ := hrun st cmd args hdom hargs
      exact hno _ ⟨hval, hpostDom⟩
    · exact hnotNv hnv
  | crn d =>
    rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotNv
    · obtain ⟨_, _, _, _, _, hrun⟩ := htc
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hrun st cmd args hdom hargs
      exact hno out ⟨hval, hpostDom⟩
    · exact hnotNv hnv

/-! ### Meta-Theorem 2: Secret-Branching Binary Unprovable on Hyper CT Machine -/

/-- Concrete constant-time `V3MachineSpec` taking a secret `U64` argument (`sec : U64 secret`)
    and enforcing a 2-run constant-time `hyper` clause. -/
def v3SecretBranchMachine : V3MachineSpec where
  name := "secret_branch_ct"
  params := []
  structs := []
  enums := []
  defs := []
  vocabs := []
  states :=
    [{ name := "x", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  effects := []
  externPorts := []
  entropies := []
  invariants := []
  recovers := []
  hypers :=
    [{ run1 := "run1"
       run2 := "run2"
       body := .binOp .implies
         (.binOp .and
           (.binOp .eq (.hyperField "run1" "public_inputs") (.hyperField "run2" "public_inputs"))
           (.binOp .eq (.hyperField "run1" "declassified") (.hyperField "run2" "declassified")))
         (.binOp .and
           (.binOp .eq (.hyperField "run1" "public_outputs") (.hyperField "run2" "public_outputs"))
           (.binOp .and
             (.binOp .eq (.hyperField "run1" "branch_trace") (.hyperField "run2" "branch_trace"))
             (.binOp .eq (.hyperField "run1" "cost") (.hyperField "run2" "cost")))) }]
  handlers :=
    [{ name   := "check"
       cmdId  := 0
       params := [{ name := "sec", ty := .graded false .sec .u64 }]
       okTy   := .unit
       stmts  := [.replyOk .unitLit] }]

/-- Secret-branching RV64IM machine binary: branches directly on secret argument `a0` in `x13`
    (`BEQ x13, x0, +8; ADDI x10, x0, 0; JALR x0, x1, 0`). -/
def v3LeakyMachineProg : List InstWord :=
  [ encode (.BEQ .x13 .x0 8#13)
  , encode (.ADDI .x10 .x0 0#12)
  , encode (.JALR .x0 .x1 0#12) ]

/-- **Meta-Theorem 2 (`v3_secret_branch_leak_unprovable`):**
    Concrete secret-branching RV64IM binary `v3LeakyMachineProg` CANNOT satisfy
    `TotalCorrectV3Spec (.machine v3SecretBranchMachine)` for ANY `CostBound`, because
    branching on secret `x13` produces distinct `ObsEvent` traces and `CostVec`s under
    identical public inputs and declassifications, violating `DeclassifyingNI` over `stepNWithObs`! -/
theorem v3_secret_branch_leak_unprovable (cb : CostBound) :
    ¬ TotalCorrectV3Spec (.machine v3SecretBranchMachine) v3LeakyMachineProg cb := by
  intro htc
  have hni : DeclassifyingNI
      (v3MachinePublicEq v3SecretBranchMachine)
      (v3MachineDeclassify v3SecretBranchMachine)
      (Rv64RunOutcome
        (fun c => initV3MachineState v3SecretBranchMachine v3LeakyMachineProg c.st c.cmd c.args none)
        HALT_ADDR
        (v3MachineExtractPub v3SecretBranchMachine)) := by
    have hh := htc.2.2.1.1
    simp [v3SecretBranchMachine, v3MachineHasSecret] at hh
    exact hh
  let c0 : V3MachineCall := { st := [.u64 0#64], cmd := 0#64, args := [.u64 0#64] }
  let c1 : V3MachineCall := { st := [.u64 0#64], cmd := 0#64, args := [.u64 1#64] }
  have hdom0 : v3MachineDomain v3SecretBranchMachine [.u64 0#64] := by
    refine ⟨?_, ⟨rfl, fun i hi _ => ?_⟩, ?_⟩
    · intro p hp; simp [v3SecretBranchMachine] at hp
    · have hi0 : i = 0 := by simp [v3SecretBranchMachine] at hi; omega
      subst hi0
      rfl
    · intro inv hinv; simp [v3SecretBranchMachine] at hinv
  have hargs0 : v3CmdArgsValid v3SecretBranchMachine 0#64 [.u64 0#64] := by
    unfold v3CmdArgsValid lookupV3Handler
    simp only [v3SecretBranchMachine, BitVec.toNat_ofNat, Nat.zero_mod, List.find?_cons, beq_self_eq_true]
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  have hargs1 : v3CmdArgsValid v3SecretBranchMachine 0#64 [.u64 1#64] := by
    unfold v3CmdArgsValid lookupV3Handler
    simp only [v3SecretBranchMachine, BitVec.toNat_ofNat, Nat.zero_mod, List.find?_cons, beq_self_eq_true]
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  have hpubEq : v3MachinePublicEq v3SecretBranchMachine c0 c1 := by
    refine ⟨hdom0, hdom0, hargs0, hargs1, rfl, rfl, ?_⟩
    unfold lookupV3Handler
    simp [c0, c1, v3SecretBranchMachine, projectPublicDecls, V3Type.isSecret]
  have hdeclEq : v3MachineDeclassify v3SecretBranchMachine c0 =
      v3MachineDeclassify v3SecretBranchMachine c1 := rfl
  have hbeqValid : (Instr.BEQ .x13 .x0 8#13).validEncoding := by
    change (8#13 : BitVec 13).toNat % 2 = 0
    decide
  -- Trace for c0 (sec = 0#64): BEQ taken -> JALR -> halt in 2 steps, cost = { branch := 2 }
  have hrun0 : ∃ s0,
      stepNWithObs 2 (initV3MachineState v3SecretBranchMachine v3LeakyMachineProg c0.st c0.cmd c0.args none) =
        some (s0, [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                   { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]) ∧
      s0.pc = HALT_ADDR ∧ s0.cost = { alu := 0, mem := 0, branch := 2, mulDiv := 0 } := by
    let init0 := initV3MachineState v3SecretBranchMachine v3LeakyMachineProg c0.st c0.cmd c0.args none
    have hc0 : init0.code CODE_BASE = some (encode (.BEQ .x13 .x0 8#13)) := by
      simpa [init0, initV3MachineState, initMachineState, initMachineStateAtFrame, standardFrame,
             v3LeakyMachineProg] using loadWords_at CODE_BASE v3LeakyMachineProg 0 (by decide)
    have hc2 : init0.code (CODE_BASE + 8#64) = some (encode (.JALR .x0 .x1 0#12)) := by
      simpa [init0, initV3MachineState, initMachineState, initMachineStateAtFrame, standardFrame,
             v3LeakyMachineProg] using loadWords_at CODE_BASE v3LeakyMachineProg 2 (by decide)
    have hpc0 : init0.pc = CODE_BASE := rfl
    have hx13 : init0.getReg .x13 = 0#64 := by decide
    have hx0 : init0.getReg .x0 = 0#64 := rfl
    have hs0 := step_BEQ init0 .x13 .x0 8#13 (by rwa [hpc0]) (by decide) (fun _ => by decide)
    have hse8 : BitVec.signExtend 64 8#13 = 8#64 := by decide
    simp only [hx13, hx0, beq_self_eq_true, ↓reduceIte, hse8, hpc0] at hs0
    have hobs0 : stepWithObs init0 =
        some ((init0.setPC (CODE_BASE + 8#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode (by rwa [hpc0]) hbeqValid hs0
    let s1 := (init0.setPC (CODE_BASE + 8#64)).addCost { branch := 1 }
    have hs1c : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by simpa [s1] using hc2
    have hs1x1 : s1.getReg .x1 = HALT_ADDR := by
      simp [s1, init0, initV3MachineState, initMachineState, initMachineStateAtFrame, standardFrame,
            initMachineRegsAt, MachineState.getReg]
    have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hs1x1]; decide
    have hs1 := step_JALR s1 .x0 .x1 0#12 hs1c halign
    let sEnd0 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC
      ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
    have hobs1 : stepWithObs s1 =
        some (sEnd0, { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode hs1c trivial hs1
    refine ⟨sEnd0, ?_, ?_, rfl⟩
    · exact stepNWithObs_cons hobs0 (stepNWithObs_cons hobs1 rfl)
    · simp only [sEnd0, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]; decide
  -- Trace for c1 (sec = 1#64): BEQ not taken -> ADDI -> JALR -> halt in 3 steps, cost = { alu := 1, branch := 2 }
  have hrun1 : ∃ s1f,
      stepNWithObs 3 (initV3MachineState v3SecretBranchMachine v3LeakyMachineProg c1.st c1.cmd c1.args none) =
        some (s1f, [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                    { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } },
                    { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]) ∧
      s1f.pc = HALT_ADDR ∧ s1f.cost = { alu := 1, mem := 0, branch := 2, mulDiv := 0 } := by
    let init1 := initV3MachineState v3SecretBranchMachine v3LeakyMachineProg c1.st c1.cmd c1.args none
    have hc0 : init1.code CODE_BASE = some (encode (.BEQ .x13 .x0 8#13)) := by
      simpa [init1, initV3MachineState, initMachineState, initMachineStateAtFrame, standardFrame,
             v3LeakyMachineProg] using loadWords_at CODE_BASE v3LeakyMachineProg 0 (by decide)
    have hc1 : init1.code (CODE_BASE + 4#64) = some (encode (.ADDI .x10 .x0 0#12)) := by
      simpa [init1, initV3MachineState, initMachineState, initMachineStateAtFrame, standardFrame,
             v3LeakyMachineProg] using loadWords_at CODE_BASE v3LeakyMachineProg 1 (by decide)
    have hc2 : init1.code (CODE_BASE + 8#64) = some (encode (.JALR .x0 .x1 0#12)) := by
      simpa [init1, initV3MachineState, initMachineState, initMachineStateAtFrame, standardFrame,
             v3LeakyMachineProg] using loadWords_at CODE_BASE v3LeakyMachineProg 2 (by decide)
    have hpc0 : init1.pc = CODE_BASE := rfl
    have hx13 : init1.getReg .x13 = 1#64 := by decide
    have hx0 : init1.getReg .x0 = 0#64 := rfl
    have hs0 := step_BEQ init1 .x13 .x0 8#13 (by rwa [hpc0]) (by decide) (fun _ => by decide)
    simp only [hx13, hx0, hpc0] at hs0
    have hneq : (1#64 == 0#64) = false := by decide
    simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hs0
    have hobs0 : stepWithObs init1 =
        some ((init1.setPC (CODE_BASE + 4#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode (by rwa [hpc0]) hbeqValid hs0
    let stA := (init1.setPC (CODE_BASE + 4#64)).addCost { branch := 1 }
    have hstAc : stA.code stA.pc = some (encode (.ADDI .x10 .x0 0#12)) := by simpa [stA] using hc1
    have hsA := step_ADDI stA .x10 .x0 0#12 hstAc
    let stB := ((stA.setReg .x10 (stA.getReg .x0 + BitVec.signExtend 64 0#12)).setPC
      (stA.pc + 4#64)).addCost { alu := 1 }
    have hobs1 : stepWithObs stA =
        some (stB, { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } }) :=
      stepWithObs_of_encode hstAc trivial hsA
    have hpcB : stB.pc = CODE_BASE + 8#64 := by
      change (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64; decide
    have hstBc : stB.code stB.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hpcB]; simpa [stB, stA] using hc2
    have hstBx1 : stB.getReg .x1 = HALT_ADDR := by
      simp [stB, stA, init1, initV3MachineState, initMachineState, initMachineStateAtFrame,
            standardFrame, initMachineRegsAt, MachineState.getReg, MachineState.setReg]
    have halign : isAlignedPC ((stB.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
      rw [hstBx1]; decide
    have hsB := step_JALR stB .x0 .x1 0#12 hstBc halign
    let sEnd1 := ((stB.setReg .x0 (stB.pc + 4#64)).setPC
      ((stB.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
    have hobs2 : stepWithObs stB =
        some (sEnd1, { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }) := by
      have h := stepWithObs_of_encode hstBc trivial hsB
      rwa [hpcB] at h
    refine ⟨sEnd1, ?_, ?_, rfl⟩
    · exact stepNWithObs_cons hobs0 (stepNWithObs_cons hobs1 (stepNWithObs_cons hobs2 rfl))
    · simp only [sEnd1, MachineState.pc_addCost, MachineState.pc_setPC, hstBx1]; decide
  obtain ⟨s0, hr0, hh0, hc0⟩ := hrun0
  obtain ⟨s1f, hr1, hh1, hc1⟩ := hrun1
  have hres := hni.2 c0 c1
    { pubOut := v3MachineExtractPub v3SecretBranchMachine s0
      trace  := [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]
      cost   := s0.cost }
    { pubOut := v3MachineExtractPub v3SecretBranchMachine s1f
      trace  := [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                 { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]
      cost   := s1f.cost }
    hpubEq hdeclEq
    ⟨2, s0, hr0, hh0, rfl, rfl⟩
    ⟨3, s1f, hr1, hh1, rfl, rfl⟩
  have hcostEq : ({ alu := 0, mem := 0, branch := 2, mulDiv := 0 } : CostVec) =
      { alu := 1, mem := 0, branch := 2, mulDiv := 0 } := by
    rw [← hc0, ← hc1]; exact hres.2.2
  exact absurd (congrArg CostVec.alu hcostEq) (by decide)

/-! ### Meta-Theorem 3: Garden-of-Eden Machine Fails `NonVacuousV3` AND Satisfies `SpecImpossibleV3` -/

/-- Concrete Garden-of-Eden `V3MachineSpec`:
    - State: `phase : U64 = 0`, invariant `phase <= 1`.
    - Handler `0` (`stay`): requires `phase == 0`, keeps `phase = 0`, replies `ok(0)`.
    - Handler `1` (`eden`): requires `phase == 1`, keeps `phase = 1`, replies `ok(42)`.
    State `[.u64 1#64]` satisfies the invariant, yet is unreachable from `init = [.u64 0#64]`! -/
def v3GardenOfEdenMachine : V3MachineSpec where
  name := "garden_of_eden_v3"
  params := []
  structs := []
  enums := []
  defs := []
  vocabs := []
  states :=
    [{ name := "phase", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  effects := []
  externPorts := []
  entropies := []
  invariants :=
    [.binOp .le (.var "phase") (.u64Lit 1#64)]
  recovers := []
  hypers := []
  handlers :=
    [{ name   := "stay"
       cmdId  := 0
       params := []
       okTy   := .u64
       stmts  :=
         [ .req (.binOp .eq (.var "phase") (.u64Lit 0#64))
         , .nextAssign (.var "phase") (.u64Lit 0#64)
         , .replyOk (.u64Lit 0#64) ] },
     { name   := "eden"
       cmdId  := 1
       params := []
       okTy   := .u64
       stmts  :=
         [ .req (.binOp .eq (.var "phase") (.u64Lit 1#64))
         , .nextAssign (.var "phase") (.u64Lit 1#64)
         , .replyOk (.u64Lit 42#64) ] }]

private theorem v3GardenOfEden_init_eq :
    v3MachineInitState v3GardenOfEdenMachine = some [.u64 0#64] := rfl

private theorem v3GardenOfEden_eval_phase_eq_1_false :
    ¬ evalV3Pred
      { vars := [("phase", .u64 0#64)], oldVars := [("phase", .u64 0#64)],
        defs := [], structs := [], enums := [] }
      (.binOp .eq (.var "phase") (.u64Lit 1#64)) := by
  intro h
  unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux at h
  simp [v3ExprHasTypedQuant, evalV3Expr, lookupStr, v3ValEqAux] at h

private theorem v3GardenOfEden_reachable_eq_zero (st : List V3Val)
    (h : ReachableFromInitV3 v3GardenOfEdenMachine st) :
    st = [.u64 0#64] := by
  induction h with
  | init hinit _ =>
    rw [v3GardenOfEden_init_eq, Option.some.injEq] at hinit
    exact hinit.symm
  | @step s s' cmd args out _ _ hval hok hpost _ ih =>
    subst ih
    subst hpost
    by_cases hc0 : cmd.toNat = 0
    · unfold denoteV3MachineValid lookupV3Handler at hval
      simp only [v3GardenOfEdenMachine, hc0, List.find?_cons, beq_self_eq_true,
                 List.zipWith_nil_left, List.nil_append, List.zipWith_cons_cons,
                 List.zipWith_nil_right, evalV3Params, List.foldl_nil, List.append_nil] at hval
      obtain ⟨res, hexec, hmatch⟩ := hval
      unfold ExecV3Stmts V3_STMT_FUEL ExecV3StmtsAux at hexec
      rcases hexec with ⟨_, _, vars1, hupd1, hres⟩ | ⟨_, rfl⟩
      · have hvars1 : vars1 = [("phase", .u64 0#64)] := by
          change some [("phase", .u64 0#64)] = some vars1 at hupd1
          exact (Option.some.inj hupd1).symm
        subst hvars1
        unfold ExecV3StmtsAux at hres
        obtain ⟨_, rfl⟩ := hres
        have hstEq : some [.u64 0#64] = some out.postState := hmatch.2.2.2.1
        exact (Option.some.inj hstEq).symm
      · rw [hmatch.1] at hok
        exact absurd hok (by decide)
    · by_cases hc1 : cmd.toNat = 1
      · unfold denoteV3MachineValid lookupV3Handler at hval
        simp only [v3GardenOfEdenMachine, hc1, List.find?_cons,
                   List.zipWith_cons_cons,
                   List.zipWith_nil_right, evalV3Params, List.foldl_nil, List.append_nil] at hval
        obtain ⟨res, hexec, hmatch⟩ := hval
        unfold ExecV3Stmts V3_STMT_FUEL ExecV3StmtsAux at hexec
        rcases hexec with ⟨hpred, _⟩ | ⟨_, rfl⟩
        · exact absurd hpred v3GardenOfEden_eval_phase_eq_1_false
        · rw [hmatch.1] at hok
          exact absurd hok (by decide)
      · have hlu : lookupV3Handler v3GardenOfEdenMachine.handlers cmd.toNat = none := by
          unfold lookupV3Handler
          simp only [v3GardenOfEdenMachine, List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc1 heq.symm)
          simp [b0, b1]
        unfold denoteV3MachineValid at hval
        rw [hlu] at hval
        rw [hval.1] at hok
        exact absurd hok (by decide)

/-- **Meta-Theorem 3 (`v3_garden_of_eden_fails_nonVacuous`):**
    The concrete Garden-of-Eden `V3MachineSpec` FAILS `NonVacuousV3` (because handler `eden`
    cannot accept from any state reachable from `init`) AND satisfies `SpecImpossibleV3`! -/
theorem v3_garden_of_eden_fails_nonVacuous :
    ¬ NonVacuousV3 (.machine v3GardenOfEdenMachine) ∧
    SpecImpossibleV3 (.machine v3GardenOfEdenMachine) := by
  have hnotNv : ¬ NonVacuousV3Machine v3GardenOfEdenMachine := by
    intro ⟨_, _, hall⟩
    have hedenMem :
        ({ name   := "eden"
           cmdId  := 1
           params := []
           okTy   := .u64
           stmts  :=
             [ .req (.binOp .eq (.var "phase") (.u64Lit 1#64))
             , .nextAssign (.var "phase") (.u64Lit 1#64)
             , .replyOk (.u64Lit 42#64) ] } : V3HandlerDef) ∈ v3GardenOfEdenMachine.handlers := by
      simp [v3GardenOfEdenMachine]
    obtain ⟨⟨st, args, out, hreach, _, hval, hok, _⟩, _⟩ := hall _ hedenMem
    have hst0 := v3GardenOfEden_reachable_eq_zero st hreach
    subst hst0
    unfold denoteV3MachineValid lookupV3Handler at hval
    simp only [v3GardenOfEdenMachine, BitVec.toNat_ofNat, List.find?_cons,
               List.zipWith_cons_cons,
               List.zipWith_nil_right, evalV3Params, List.foldl_nil, List.append_nil] at hval
    obtain ⟨res, hexec, hmatch⟩ := hval
    unfold ExecV3Stmts V3_STMT_FUEL ExecV3StmtsAux at hexec
    rcases hexec with ⟨hpred, _⟩ | ⟨_, rfl⟩
    · exact absurd hpred v3GardenOfEden_eval_phase_eq_1_false
    · rw [hmatch.1] at hok
      exact absurd hok (by decide)
  exact ⟨hnotNv, Or.inr hnotNv⟩

/-! ### Meta-Theorem 4: Non-Productive Stream Fails `TotalCorrectV3Spec` AND `NonVacuousV3` -/

/-- Concrete non-productive `V3StreamSpec` (`productive := false`). -/
def v3NonProductiveStream : V3StreamSpec where
  name := "non_productive_stream_v3"
  params := []
  structs := []
  enums := []
  defs := []
  vocabs := []
  states :=
    [{ name := "acc", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  inputs := [{ name := "x", ty := .u64 }]
  outputs := [{ name := "y", ty := .u64 }]
  entropies := []
  invariants := []
  chunkStmts := []
  requires := []
  ensures := [.binOp .eq (.var "y") (.var "x")]
  hypers := []
  productive := false

/-- **Meta-Theorem 4 (`v3_non_productive_stream_fails_totalCorrect`):**
    Any `V3StreamSpec` with `productive = false` unconditionally FAILS BOTH
    `TotalCorrectV3Spec` (for every binary and cost bound) AND `NonVacuousV3`! -/
theorem v3_non_productive_stream_fails_totalCorrect
    (words : List InstWord) (cb : CostBound) :
    ¬ TotalCorrectV3Spec (.stream v3NonProductiveStream) words cb ∧
    ¬ NonVacuousV3 (.stream v3NonProductiveStream) := by
  constructor
  · intro htc
    have hprod : v3NonProductiveStream.productive = true := htc.2.2.1
    exact Bool.noConfusion hprod
  · intro hnv
    have hprod : v3NonProductiveStream.productive = true := hnv.1
    exact Bool.noConfusion hprod

/-! ### Meta-Theorem 5: Empty / Tautological Pure Specs Fail `NonVacuousV3` -/

/-- Concrete empty-ensures `V3PureSpec` (`ensures := []`). -/
def v3EmptyEnsuresPure : V3PureSpec where
  name := "empty_ensures_pure_v3"
  params := []
  structs := []
  enums := []
  defs := []
  vocabs := []
  inputs := [{ name := "x", ty := .u64 }]
  outputs := [{ name := "y", ty := .u64 }]
  entropies := []
  requires := []
  ensures := []
  tie := .any
  hypers := []

/-- Concrete tautological `V3PureSpec` (`ensures := [.boolLit true]`). -/
def v3TautologyPure : V3PureSpec where
  name := "tautology_pure_v3"
  params := []
  structs := []
  enums := []
  defs := []
  vocabs := []
  inputs := [{ name := "x", ty := .u64 }]
  outputs := [{ name := "y", ty := .u64 }]
  entropies := []
  requires := []
  ensures := [.boolLit true]
  tie := .any
  hypers := []

/-- **Meta-Theorem 5 (`v3_tautology_pure_fails_nonVacuous`):**
    BOTH an empty-ensures `V3PureSpec` (`ensures := []`) AND a tautological `V3PureSpec`
    (`ensures := [.boolLit true]`) unconditionally FAIL `NonVacuousV3`! -/
theorem v3_tautology_pure_fails_nonVacuous :
    ¬ NonVacuousV3 (.pure v3EmptyEnsuresPure) ∧
    ¬ NonVacuousV3 (.pure v3TautologyPure) := by
  constructor
  · intro ⟨hne, _, _, _⟩
    exact hne rfl
  · intro ⟨_, _, _, inp, outBad, _, hmatch, hnotEns⟩
    apply hnotEns
    refine ⟨hmatch, ?_⟩
    intro ens hens
    simp only [v3TautologyPure, List.mem_singleton] at hens
    subst hens
    unfold evalV3Pred V3_EVAL_FUEL evalV3PredAux v3ExprHasTypedQuant evalV3Expr
    rfl

end Wrela.Constitution.V3Semantics
