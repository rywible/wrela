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
  argMap   : List Nat := []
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
  stepBudget         : Wrela.Semantics.BudgetExpr
  maxEffects         : Nat := 0
  streamWithinSteps  : Option Wrela.Semantics.BudgetExpr := none
  encodeStepBudget   : Option Wrela.Semantics.BudgetExpr := none
  decodeStepBudget   : Option Wrela.Semantics.BudgetExpr := none
  expectedStepsNum   : Option Nat := none
  expectedStepsDen   : Option Nat := none
  expectedStepBudget : Option Wrela.Semantics.BudgetExpr := none
  deriving Repr

/-! ============================================================================
    Section 2: Canonical Constants, Type Helpers, `V3Val`, and `V3Val.hasType`
    ============================================================================ -/

/-- Canonical fixed slot count for `Map<U64, V>` ABI tables (`keys 0..3`). -/
def V3_MAP_SLOTS : Nat := 4

/-- Canonical non-zero entropy word count for unsized `entropy rng : Entropy` (`len = 0`). -/
def DEFAULT_V3_ENTROPY_WORDS : Nat := 16

/-- Effective word count of an entropy declaration (`len` when positive, else `DEFAULT_V3_ENTROPY_WORDS`). -/
def effectiveEntropyWordLen (len : Nat) : Nat :=
  if 0 < len then len else DEFAULT_V3_ENTROPY_WORDS

/-- Maximum 64-bit input words fitting inside `[IN_BASE, OUT_BASE)` (`0x4000 / 8 = 2048`). -/
def V3_IN_MAX_WORDS : Nat := 2048

/-- Maximum 64-bit output words fitting inside `[OUT_BASE, EFFECT_BASE)` (`0x2000 / 8 = 1024`). -/
def V3_OUT_MAX_WORDS : Nat := 1024

/-- Maximum 64-bit stream output words fitting inside `[OUT_BASE, ENTROPY_BASE)` (`0x6000 / 8 = 3072`). -/
def V3_STREAM_OUT_MAX_WORDS : Nat := 3072

/-- Maximum dynamic collection length for `.set` and `.dist` values (prevents unbounded RAM reads). -/
def V3_MAX_COLLECTION_LEN : Nat := 256

/-- Default recursion fuel for type checking and ABI encoding/decoding. -/
def V3_TYPE_FUEL : Nat := 32

/-- Default recursion fuel for fail-closed expression and predicate evaluation. -/
def V3_EVAL_FUEL : Nat := 256

/-- Default recursion fuel for handler statement execution. -/
def V3_STMT_FUEL : Nat := 128

/-- Default `def`-expansion scan depth for detecting typed quantifiers inside helper definitions. -/
def V3_QUANT_SCAN_FUEL : Nat := 16

/-- Strip outer `graded` wrappers to inspect the underlying base `V3Type`. -/
def V3Type.unwrapGraded : V3Type → V3Type
  | .graded _ _ inner => inner.unwrapGraded
  | ty                => ty

/-- Returns `true` iff the outermost grade wrapper(s) of a `V3Type` mark the whole value `.sec`. -/
def V3Type.isOutermostSecret : V3Type → Bool
  | .graded _ .sec _     => true
  | .graded _ .pub inner => inner.isOutermostSecret
  | _                    => false

/-- Fuel-bounded recursive confidentiality check across containers, structs, and enum variants.
    Fails closed (`true`) on fuel exhaustion so deeply nested secret types can never bypass NI. -/
def V3Type.isSecretAux (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → Bool
  | 0, _ => true
  | _ + 1, .graded _ .sec _ => true
  | fuel + 1, .graded _ .pub inner => V3Type.isSecretAux structs enums fuel inner
  | fuel + 1, .array elem _ _ => V3Type.isSecretAux structs enums fuel elem
  | fuel + 1, .map kTy vTy =>
    V3Type.isSecretAux structs enums fuel kTy || V3Type.isSecretAux structs enums fuel vTy
  | fuel + 1, .set elem => V3Type.isSecretAux structs enums fuel elem
  | fuel + 1, .option inner => V3Type.isSecretAux structs enums fuel inner
  | fuel + 1, .result okTy errTy =>
    V3Type.isSecretAux structs enums fuel okTy || V3Type.isSecretAux structs enums fuel errTy
  | fuel + 1, .dist inner => V3Type.isSecretAux structs enums fuel inner
  | fuel + 1, .bag inner => V3Type.isSecretAux structs enums fuel inner
  | fuel + 1, .chan inner => V3Type.isSecretAux structs enums fuel inner
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd => sd.fields.any (fun p => V3Type.isSecretAux structs enums fuel p.2)
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed => ed.variants.any (fun v => v.2.any (V3Type.isSecretAux structs enums fuel))
      | none    => false
  | _ + 1, _ => false

/-- Returns `true` iff a `V3Type` contains ANY `.sec` confidentiality grade (top-level or nested). -/
def V3Type.isSecretIn (structs : List V3StructDecl) (enums : List V3EnumDecl) (ty : V3Type) : Bool :=
  V3Type.isSecretAux structs enums V3_TYPE_FUEL ty

/-- Returns `true` iff a `V3Type` carries a `.sec` grade (recursive over built-in containers). -/
def V3Type.isSecret (ty : V3Type) : Bool :=
  V3Type.isSecretAux [] [] V3_TYPE_FUEL ty

/-- Fuel-bounded recursive linearity check across `graded`, `linear struct`, and containers. -/
def V3Type.isLinearAux (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → Bool
  | 0, _ => false
  | _ + 1, .graded true _ _ => true
  | fuel + 1, .graded false _ inner => V3Type.isLinearAux structs enums fuel inner
  | fuel + 1, .array elem _ _ => V3Type.isLinearAux structs enums fuel elem
  | fuel + 1, .map kTy vTy =>
    V3Type.isLinearAux structs enums fuel kTy || V3Type.isLinearAux structs enums fuel vTy
  | fuel + 1, .set elem => V3Type.isLinearAux structs enums fuel elem
  | fuel + 1, .option inner => V3Type.isLinearAux structs enums fuel inner
  | fuel + 1, .result okTy errTy =>
    V3Type.isLinearAux structs enums fuel okTy || V3Type.isLinearAux structs enums fuel errTy
  | fuel + 1, .dist inner => V3Type.isLinearAux structs enums fuel inner
  | fuel + 1, .bag inner => V3Type.isLinearAux structs enums fuel inner
  | fuel + 1, .chan inner => V3Type.isLinearAux structs enums fuel inner
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd => sd.isLinear || sd.fields.any (fun p => V3Type.isLinearAux structs enums fuel p.2)
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed => ed.variants.any (fun v => v.2.any (V3Type.isLinearAux structs enums fuel))
      | none    => false
  | _ + 1, _ => false

/-- Returns `true` iff a `V3Type` carries linear ownership (top-level or nested). -/
def V3Type.isLinearIn (structs : List V3StructDecl) (enums : List V3EnumDecl) (ty : V3Type) : Bool :=
  V3Type.isLinearAux structs enums V3_TYPE_FUEL ty

/-- Returns `true` iff a `V3Type` carries a linear usage grade. -/
def V3Type.isLinear (ty : V3Type) : Bool :=
  V3Type.isLinearAux [] [] V3_TYPE_FUEL ty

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

/-- Check canonical fixed-slot map representation: exact length `k` with ordered keys
    `[idx, idx + 1, ..., idx + k - 1]` and pointwise key/value type predicates. -/
private def checkCanonicalMapSlots (chkKey : U64 → Bool) (chkVal : V3Val → Bool) :
    Nat → Nat → List (U64 × V3Val) → Bool
  | 0, _, [] => true
  | k + 1, idx, (key, val) :: rest =>
    (key == BitVec.ofNat 64 idx) && chkKey key && chkVal val &&
    checkCanonicalMapSlots chkKey chkVal k (idx + 1) rest
  | _, _, _ => false

/-- Strict, fail-closed, fuel-bounded, ABI-canonical type checker for `V3Val` against `V3Type`.
    - `.err` NEVER satisfies any type.
    - Enforces canonical bijective representations matching `encodeV3Val` / `decodeV3Val` 1-to-1:
      * `u8 < 256`, `-2^63 ≤ i64 < 2^63`, `0 < fixed.scale`
      * `.rat` / `.realEps`: canonical `.rat` ONLY with `inI64RangeBool num ∧ 0 < den < 2^64`
      * `.map`: canonical fixed 4-slot ordered keys `[0#64, 1#64, 2#64, 3#64]`
      * `.entropy len`: canonical `.arr` of `effectiveEntropyWordLen len` `U64` words ONLY
      * `.set` / `.dist`: bounded length `≤ V3_MAX_COLLECTION_LEN`
      * `minLen ≤ bytes.length ≤ maxLen`, `minLen ≤ arr.length ≤ maxLen`,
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
  | _ + 1, .rat num den, .rat =>
    inI64RangeBool num && decide (0 < den ∧ den < 2 ^ 64)
  | _ + 1, .fixed s r, .fixed scale =>
    decide (0 < scale ∧ s = scale) && inI64RangeBool r
  | _ + 1, .rat num den, .realEps _ epsDen =>
    inI64RangeBool num && decide (0 < den ∧ den < 2 ^ 64 ∧ 0 < epsDen)
  | _ + 1, .bytes bs, .bytes minLen maxLen =>
    decide (minLen ≤ bs.length ∧ bs.length ≤ maxLen)
  | fuel + 1, .arr xs, .array elem minLen maxLen =>
    decide (minLen ≤ xs.length ∧ xs.length ≤ maxLen) &&
    xs.all (fun x => V3Val.hasTypeBool structs enums fuel x elem)
  | _ + 1, .u64 w, .bitset width =>
    decide (width ≤ 64 ∧ (width < 64 → w.toNat < 2 ^ width))
  | fuel + 1, .map entries, .map keyTy valTy =>
    checkCanonicalMapSlots
      (fun k => V3Val.hasTypeBool structs enums fuel (.u64 k) keyTy)
      (fun v => V3Val.hasTypeBool structs enums fuel v valTy)
      V3_MAP_SLOTS 0 entries
  | fuel + 1, .arr xs, .set elem =>
    decide (xs.length ≤ V3_MAX_COLLECTION_LEN) &&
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
    decide (xs.length = effectiveEntropyWordLen len) &&
    xs.all (fun x => match x with | .u64 _ => true | _ => false)
  | fuel + 1, .arr xs, .dist inner =>
    decide (xs.length ≤ V3_MAX_COLLECTION_LEN) &&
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
  | fuel + 1, .map keyTy valTy =>
    let d := defaultV3Val structs enums fuel valTy
    let keysOk := (List.range V3_MAP_SLOTS).all (fun k =>
      V3Val.hasTypeBool structs enums fuel (.u64 (BitVec.ofNat 64 k)) keyTy)
    if !keysOk then .err
    else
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
  | _ + 1, .entropy len => .arr (List.replicate (effectiveEntropyWordLen len) (.u64 0#64))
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
  | _ + 1, .fixed s r, .rat =>
    if 0 < s && s < 2 ^ 64 && inI64RangeBool r then .rat r s else .err
  | _ + 1, .fixed s r, .realEps _ epsDen =>
    if 0 < s && s < 2 ^ 64 && 0 < epsDen && inI64RangeBool r then .rat r s else .err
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
  | fuel + 1, .map es, .map _ valTy =>
    .map (es.map (fun p => (p.1, coerceV3ValToType structs enums fuel p.2 valTy)))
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

/-- Evaluation environment for v3/v4/v5+ expressions and predicates.
    Separates lexical `locals` (`forall`/`let`/handler params/`def` params) from mutable
    `vars` / `oldVars` so `V3Expr.old` swaps ONLY `vars → oldVars` and NEVER shadows locals. -/
structure V3Env where
  locals       : List (String × V3Val) := []
  vars         : List (String × V3Val) := []
  oldVars      : List (String × V3Val) := []
  defs         : List V3DefDecl := []
  structs      : List V3StructDecl := []
  enums        : List V3EnumDecl := []
  traceEffects : List V3EffectEvent := []
  crnRules     : List V3CrnRule := []
  relateFwd    : Option (V3Val → Option V3Val) := none
  relateInv    : Option (V3Val → Option V3Val) := none

/-- Look up a variable in `V3Env`: lexical `locals` take strict precedence over mutable `vars`. -/
def V3Env.lookup (env : V3Env) (name : String) : Option V3Val :=
  match lookupStr env.locals name with
  | some v => some v
  | none   => lookupStr env.vars name

/-- Bind a lexical variable in `V3Env.locals`, shadowing prior local and state bindings. -/
def V3Env.bind (env : V3Env) (name : String) (v : V3Val) : V3Env :=
  { env with locals := (name, v) :: env.locals }

/-- Bind multiple lexical `(name, value)` pairs in `V3Env.locals`. -/
def V3Env.bindMany (env : V3Env) (bs : List (String × V3Val)) : V3Env :=
  { env with locals := bs ++ env.locals }

/-- Evaluate inside `old(...)`: swaps mutable `vars → oldVars` while preserving all lexical `locals`. -/
def V3Env.toOld (env : V3Env) : V3Env :=
  { env with vars := env.oldVars }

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
  | _ + 1, .fixed _ r, .u64 b => if b == 0#64 then some (r == 0) else none
  | _ + 1, .u64 a, .fixed _ r => if a == 0#64 then some (r == 0) else none
  | _ + 1, .fixed _ r, .i64 b => if b == 0 then some (r == 0) else none
  | _ + 1, .i64 a, .fixed _ r => if a == 0 then some (r == 0) else none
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
  | .fixed _ r, .u64 b => if b == 0#64 then cmpInt r 0 else .err
  | .u64 a, .fixed _ r => if a == 0#64 then cmpInt 0 r else .err
  | .fixed _ r, .i64 b => if b == 0 then cmpInt r 0 else .err
  | .i64 a, .fixed _ r => if a == 0 then cmpInt 0 r else .err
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
    | .add => if k == 0#64 then .fixed s r else .err
    | .sub => if k == 0#64 then .fixed s r else .err
    | .mul => .fixed s (r * ki)
    | .div => .fixed s (if ki == 0 then 0 else r.tdiv ki)
    | _    => .err
  | .u64 k, .fixed s r =>
    let ki := Int.ofNat k.toNat
    match op with
    | .add => if k == 0#64 then .fixed s r else .err
    | .sub => if k == 0#64 then .fixed s (-r) else .err
    | .mul => .fixed s (ki * r)
    | _    => .err
  | .fixed s r, .i64 ki =>
    match op with
    | .add => if ki == 0 then .fixed s r else .err
    | .sub => if ki == 0 then .fixed s r else .err
    | .mul => .fixed s (r * ki)
    | .div => .fixed s (if ki == 0 then 0 else r.tdiv ki)
    | _    => .err
  | .i64 ki, .fixed s r =>
    match op with
    | .add => if ki == 0 then .fixed s r else .err
    | .sub => if ki == 0 then .fixed s (-r) else .err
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

/-- Convert a `V3CrnRule` (with positive integer rate) into a `PopulationCrn.CrnRule String`. -/
def V3CrnRule.toPopRule (r : V3CrnRule) : Wrela.Semantics.PopulationCrn.CrnRule String :=
  { reactants := r.reactants
    products  := r.products
    rateNum   := if 0 < r.rateNum then r.rateNum.toNat else 0
    rateDen   := r.rateDen }

/-- Decode a `V3Val.arr` of `U64` species counts into a `PopulationCrn.Bag String`. -/
def v3BagValToPopBag (species : List String) (v : V3Val) :
    Option (Wrela.Semantics.PopulationCrn.Bag String) :=
  match v with
  | .arr counts =>
    if counts.length != species.length then none
    else if counts.all (fun c => match c with | .u64 _ => true | _ => false) then
      some ⟨fun s =>
        match species.findIdx? (· == s) with
        | some idx => match counts[idx]? with | some (.u64 w) => w.toNat | _ => 0
        | none     => 0⟩
    else none
  | _ => none

/-- Encode a `PopulationCrn.Bag String` back into a `V3Val.arr` of `U64` counts in `species` order. -/
def v3PopBagToBagVal (species : List String) (b : Wrela.Semantics.PopulationCrn.Bag String) : V3Val :=
  .arr (species.map (fun s => .u64 (BitVec.ofNat 64 (b.count s))))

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
    | "log2", [.u64 w] => some (.u64 (BitVec.ofNat 64 (natLog2 w.toNat)))
    | "log2", [.u8 b] =>
      if b < 256 then some (.u64 (BitVec.ofNat 64 (natLog2 b))) else some .err
    | "log2", [.i64 n] =>
      if 0 ≤ n then some (.u64 (BitVec.ofNat 64 (natLog2 n.toNat))) else some .err
    | "mask_index", [idxVal, boundVal] =>
      match v3ValToNat? idxVal, v3ValToNat? boundVal with
      | some i, some b =>
        if b == 0 then some .err
        else some (.u64 (if i < b then BitVec.ofNat 64 i else 0#64))
      | _, _ => some .err
    | "constant_time", [.structVal "__HyperRun" f1, .structVal "__HyperRun" f2] =>
      let eqField (k : String) : Option Bool :=
        match lookupStr f1 k, lookupStr f2 k with
        | some v1, some v2 => v3ValEqAux 32 v1 v2
        | _, _             => none
      match eqField "public_inputs", eqField "declassified",
            eqField "public_outputs", eqField "branch_trace",
            eqField "mem_trace", eqField "cost" with
      | some piEq, some decEq, some poEq, some btEq, some mtEq, some cEq =>
        if piEq && decEq then
          some (.bool (poEq && btEq && mtEq && cEq))
        else
          some (.bool true)
      | _, _, _, _, _, _ => some .err
    | "crn_step", [bagVal, rngVal] =>
      let species := match env.enums.head? with
        | some ed => ed.variants.map Prod.fst
        | none    => []
      match v3BagValToPopBag species bagVal with
      | none => some .err
      | some bag =>
        if env.crnRules.isEmpty then some .err
        else
          let enabled := env.crnRules.filterMap (fun r =>
            Wrela.Semantics.PopulationCrn.applyRule r.toPopRule bag)
          match enabled with
          | [] => some bagVal
          | b0 :: _ =>
            let selNat : Option Nat := match rngVal with
              | .arr (.u64 w :: _) => some w.toNat
              | .u64 w             => some w.toNat
              | .arr []            => some 0
              | _                  => none
            match selNat with
            | none => some .err
            | some rIdx =>
              let chosen := enabled.getD (rIdx % enabled.length) b0
              some (v3PopBagToBagVal species chosen)
    | "mem_range", [baseVal, lenVal] =>
      match v3ValToNat? baseVal, v3ValToNat? lenVal with
      | some b, some l =>
        some (.structVal "__MemRange"
          [("base", .u64 (BitVec.ofNat 64 b)), ("len", .u64 (BitVec.ofNat 64 l))])
      | _, _ => some .err
    | "disjoint", [.structVal "__MemRange" f1, .structVal "__MemRange" f2] =>
      match lookupStr f1 "base" >>= v3ValToNat?, lookupStr f1 "len" >>= v3ValToNat?,
            lookupStr f2 "base" >>= v3ValToNat?, lookupStr f2 "len" >>= v3ValToNat? with
      | some b1, some l1, some b2, some l2 =>
        some (.bool (decide (l1 = 0 ∨ l2 = 0 ∨ b1 + l1 ≤ b2 ∨ b2 + l2 ≤ b1)))
      | _, _, _, _ => some .err
    | "emp", [] => some (.bool true)
    | "new_chan", [] => some (.u64 0#64)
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
    match env.lookup name with
    | some v => v
    | none   => (lookupNullaryEnumVar env.enums name).getD .err
  | fuel + 1, env, .old inner =>
    evalV3Expr fuel env.toOld inner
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
          | some fv => (ft.1, coerceV3ValToType env.structs env.enums V3_TYPE_FUEL fv ft.2)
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
  | fuel + 1, env, .call "encode" [arg] =>
    match env.relateFwd with
    | some fwd =>
      match evalV3Expr fuel env arg with
      | .err => .err
      | v    => (fwd v).getD .err
    | none =>
      match evalV3Expr fuel env arg with
      | .err => .err
      | v =>
        match env.defs.find? (fun d => d.name == "encode") with
        | some defDecl =>
          if defDecl.params.length == 1 then
            let bindings := defDecl.params.zipWith (fun p a =>
              (p.1, coerceV3ValToType env.structs env.enums V3_TYPE_FUEL a p.2)) [v]
            let res := evalV3Expr fuel { env with locals := bindings } defDecl.body
            coerceV3ValToType env.structs env.enums V3_TYPE_FUEL res defDecl.retTy
          else .err
        | none => .err
  | fuel + 1, env, .call "decode" [arg] =>
    match env.relateInv with
    | some inv =>
      match evalV3Expr fuel env arg with
      | .err => .err
      | v    => (inv v).getD .err
    | none =>
      match evalV3Expr fuel env arg with
      | .err => .err
      | v =>
        match env.defs.find? (fun d => d.name == "decode") with
        | some defDecl =>
          if defDecl.params.length == 1 then
            let bindings := defDecl.params.zipWith (fun p a =>
              (p.1, coerceV3ValToType env.structs env.enums V3_TYPE_FUEL a p.2)) [v]
            let res := evalV3Expr fuel { env with locals := bindings } defDecl.body
            coerceV3ValToType env.structs env.enums V3_TYPE_FUEL res defDecl.retTy
          else .err
        | none => .err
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
            (p.1, coerceV3ValToType env.structs env.enums V3_TYPE_FUEL v p.2)) argVals
          let res := evalV3Expr fuel { env with locals := bindings } defDecl.body
          coerceV3ValToType env.structs env.enums V3_TYPE_FUEL res defDecl.retTy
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
    (env.lookup (runVar ++ "." ++ fieldName)).getD .err
  | _ + 1, _, .forallTyped _ _ _ => .err
  | _ + 1, _, .existsTyped _ _ _ => .err

private def v3ExprHasTypedQuantScan (onCall : String → Bool) : V3Expr → Bool
  | .forallTyped _ _ _ => true
  | .existsTyped _ _ _ => true
  | .old inner => v3ExprHasTypedQuantScan onCall inner
  | .unOp _ inner => v3ExprHasTypedQuantScan onCall inner
  | .binOp _ l r => v3ExprHasTypedQuantScan onCall l || v3ExprHasTypedQuantScan onCall r
  | .ite c t f =>
    v3ExprHasTypedQuantScan onCall c ||
    v3ExprHasTypedQuantScan onCall t ||
    v3ExprHasTypedQuantScan onCall f
  | .letIn _ v b => v3ExprHasTypedQuantScan onCall v || v3ExprHasTypedQuantScan onCall b
  | .forallRange _ lo hi b =>
    v3ExprHasTypedQuantScan onCall lo ||
    v3ExprHasTypedQuantScan onCall hi ||
    v3ExprHasTypedQuantScan onCall b
  | .existsRange _ lo hi b =>
    v3ExprHasTypedQuantScan onCall lo ||
    v3ExprHasTypedQuantScan onCall hi ||
    v3ExprHasTypedQuantScan onCall b
  | .causalDo _ v t => v3ExprHasTypedQuantScan onCall v || v3ExprHasTypedQuantScan onCall t
  | .call fnName args => v3ExprListHasTypedQuantScan onCall args || onCall fnName
  | _ => false
where
  v3ExprListHasTypedQuantScan (onCall : String → Bool) : List V3Expr → Bool
    | [] => false
    | x :: xs => v3ExprHasTypedQuantScan onCall x || v3ExprListHasTypedQuantScan onCall xs

/-- Detects whether an expression contains a non-finite typed quantifier (`forallTyped` / `existsTyped`)
    either directly or transitively through `def` calls in `defs`. -/
def v3ExprHasTypedQuantIn (defs : List V3DefDecl) : Nat → V3Expr → Bool
  | 0, _ => true
  | defFuel + 1, e =>
    v3ExprHasTypedQuantScan (fun fnName =>
      match defs.find? (fun d => d.name == fnName) with
      | some dd => v3ExprHasTypedQuantIn defs defFuel dd.body
      | none    => false) e

/-- Syntactic typed-quantifier detector (without `def` expansion). -/
def v3ExprHasTypedQuant (e : V3Expr) : Bool :=
  v3ExprHasTypedQuantIn [] V3_QUANT_SCAN_FUEL e

/-- Complete, strictly fail-closed 3-valued propositional predicate denotation for `V3Expr`:
    - `target = true`: holds IFF `e` cleanly evaluates to `.bool true` (never `.err`!).
    - `target = false`: holds IFF `e` cleanly evaluates to `.bool false` (never `.err`!).
    - Supports ALL boolean connectives (`.not`, `.and`, `.or`, `.implies`, `.iff`), `.ite`,
      `.letIn`, `.causalDo`, `.old` (preserving lexical `locals`), `.forallRange`, `.existsRange`,
      `.forallTyped`, `.existsTyped`, `.call "always"`, and `.call` expansion into `env.defs`! -/
def evalV3PredValAux : Nat → V3Env → V3Expr → Bool → Prop
  | 0, _, _, _ => False
  | fuel + 1, env, e, target =>
    if !v3ExprHasTypedQuantIn env.defs V3_QUANT_SCAN_FUEL e then
      evalV3Expr (fuel + 1) env e = .bool target
    else
      match e with
      | .forallTyped varName ty body =>
        if target then
          ∀ v : V3Val, V3Val.hasType env.structs env.enums v ty →
            evalV3PredValAux fuel (env.bind varName v) body true
        else
          ∃ v : V3Val, V3Val.hasType env.structs env.enums v ty ∧
            evalV3PredValAux fuel (env.bind varName v) body false
      | .existsTyped varName ty body =>
        if target then
          ∃ v : V3Val, V3Val.hasType env.structs env.enums v ty ∧
            evalV3PredValAux fuel (env.bind varName v) body true
        else
          ∀ v : V3Val, V3Val.hasType env.structs env.enums v ty →
            evalV3PredValAux fuel (env.bind varName v) body false
      | .forallRange varName lo hi body =>
        ∃ l h : Nat,
          v3ValToNat? (evalV3Expr fuel env lo) = some l ∧
          v3ValToNat? (evalV3Expr fuel env hi) = some h ∧
          if target then
            ∀ j : Nat, l ≤ j → j < h →
              evalV3PredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body true
          else
            ∃ j : Nat, l ≤ j ∧ j < h ∧
              evalV3PredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body false
      | .existsRange varName lo hi body =>
        ∃ l h : Nat,
          v3ValToNat? (evalV3Expr fuel env lo) = some l ∧
          v3ValToNat? (evalV3Expr fuel env hi) = some h ∧
          if target then
            ∃ j : Nat, l ≤ j ∧ j < h ∧
              evalV3PredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body true
          else
            ∀ j : Nat, l ≤ j → j < h →
              evalV3PredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body false
      | .unOp .not inner =>
        evalV3PredValAux fuel env inner (!target)
      | .binOp .and lhs rhs =>
        if target then
          evalV3PredValAux fuel env lhs true ∧ evalV3PredValAux fuel env rhs true
        else
          evalV3PredValAux fuel env lhs false ∨
          (evalV3PredValAux fuel env lhs true ∧ evalV3PredValAux fuel env rhs false)
      | .binOp .or lhs rhs =>
        if target then
          evalV3PredValAux fuel env lhs true ∨
          (evalV3PredValAux fuel env lhs false ∧ evalV3PredValAux fuel env rhs true)
        else
          evalV3PredValAux fuel env lhs false ∧ evalV3PredValAux fuel env rhs false
      | .binOp .implies lhs rhs =>
        if target then
          evalV3PredValAux fuel env lhs false ∨
          (evalV3PredValAux fuel env lhs true ∧ evalV3PredValAux fuel env rhs true)
        else
          evalV3PredValAux fuel env lhs true ∧ evalV3PredValAux fuel env rhs false
      | .binOp .iff lhs rhs =>
        if target then
          (evalV3PredValAux fuel env lhs true ∧ evalV3PredValAux fuel env rhs true) ∨
          (evalV3PredValAux fuel env lhs false ∧ evalV3PredValAux fuel env rhs false)
        else
          (evalV3PredValAux fuel env lhs true ∧ evalV3PredValAux fuel env rhs false) ∨
          (evalV3PredValAux fuel env lhs false ∧ evalV3PredValAux fuel env rhs true)
      | .ite cond thenE elseE =>
        (evalV3PredValAux fuel env cond true ∧ evalV3PredValAux fuel env thenE target) ∨
        (evalV3PredValAux fuel env cond false ∧ evalV3PredValAux fuel env elseE target)
      | .letIn name val body =>
        let v := evalV3Expr fuel env val
        v ≠ .err ∧ evalV3PredValAux fuel (env.bind name v) body target
      | .causalDo varName val targetE =>
        let v := evalV3Expr fuel env val
        v ≠ .err ∧ evalV3PredValAux fuel (env.bind varName v) targetE target
      | .old inner =>
        evalV3PredValAux fuel env.toOld inner target
      | .call "always" [p] =>
        evalV3PredValAux fuel env p target
      | .call fnName args =>
        match env.defs.find? (fun d => d.name == fnName) with
        | some defDecl =>
          let evalOne : V3Expr → Option V3Val := fun a =>
            match evalV3Expr fuel env a with
            | .err => none
            | v    => some v
          match mapOptionM evalOne args with
          | none => False
          | some argVals =>
            argVals.length = defDecl.params.length ∧
            let bindings := defDecl.params.zipWith (fun p v =>
              (p.1, coerceV3ValToType env.structs env.enums V3_TYPE_FUEL v p.2)) argVals
            evalV3PredValAux fuel { env with locals := bindings } defDecl.body target
        | none =>
          evalV3Expr (fuel + 1) env e = .bool target
      | _ =>
        evalV3Expr (fuel + 1) env e = .bool target

/-- Legacy alias for positive predicate denotation at arbitrary fuel. -/
def evalV3PredAux (fuel : Nat) (env : V3Env) (e : V3Expr) : Prop :=
  evalV3PredValAux fuel env e true

/-- Top-level fail-closed positive predicate denotation (`e` cleanly evaluates to `true`). -/
def evalV3Pred (env : V3Env) (e : V3Expr) : Prop :=
  evalV3PredValAux V3_EVAL_FUEL env e true

/-- Top-level fail-closed negative predicate denotation (`e` cleanly evaluates to `false`, NEVER `.err`). -/
def evalV3PredFalse (env : V3Env) (e : V3Expr) : Prop :=
  evalV3PredValAux V3_EVAL_FUEL env e false

/-- Clean boolean totality predicate: `e` cleanly evaluates to either `true` or `false` (never `.err`). -/
def evalV3PredTotal (env : V3Env) (e : V3Expr) : Prop :=
  evalV3Pred env e ∨ evalV3PredFalse env e

/-- Fail-closed soundness lemma: any quantifier-free expression evaluating to `.err`
    ALWAYS evaluates to `False` under BOTH `evalV3Pred` and `evalV3PredFalse`. -/
theorem evalV3Pred_of_err_false (env : V3Env) (e : V3Expr)
    (hnoq : v3ExprHasTypedQuantIn env.defs V3_QUANT_SCAN_FUEL e = false)
    (herr : evalV3Expr V3_EVAL_FUEL env e = .err) :
    ¬ evalV3Pred env e := by
  intro hp
  unfold evalV3Pred V3_EVAL_FUEL evalV3PredValAux at hp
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
    let v := coerceV3ValToType structs enums V3_TYPE_FUEL raw p.ty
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

/-- Deterministic, spec-derived, canonical prefix-free RV64IM word decoder for `V3Val`.
    Enforces `.unit` zero word (`w == 0#64`), canonical zero-padded `Bytes` tail bits,
    key typing for `.map`, bounded `.set`/`.dist` lengths, and `effectiveEntropyWordLen`. -/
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
  | _ + 1, .unit, w :: rest =>
    if w == 0#64 then some (.unit, rest) else none
  | _ + 1, .rat, wNum :: wDen :: rest =>
    if 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, rest) else none
  | _ + 1, .realEps _ epsDen, wNum :: wDen :: rest =>
    if 0 < epsDen && 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, rest) else none
  | _ + 1, .bytes minLen maxLen, lenW :: rest =>
    let n := lenW.toNat
    let chunks := (n + 7) / 8
    if minLen ≤ n && n ≤ maxLen && chunks ≤ rest.length then
      let chunkWs := rest.take chunks
      let bs := unpackU64ToBytes (lenW :: chunkWs)
      if packChunksLE bs == chunkWs then
        some (.bytes bs, rest.drop chunks)
      else none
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
  | fuel + 1, .map keyTy valTy, ws =>
    let keysOk := (List.range V3_MAP_SLOTS).all (fun k =>
      V3Val.hasTypeBool structs enums fuel (.u64 (BitVec.ofNat 64 k)) keyTy)
    if !keysOk then none
    else
      (decSeqMapSlots (decodeV3ValAux structs enums fuel valTy) V3_MAP_SLOTS 0 ws).map
        (fun p => (.map p.1, p.2))
  | fuel + 1, .set elem, lenW :: rest =>
    if lenW.toNat ≤ V3_MAX_COLLECTION_LEN then
      (decSeqN (decodeV3ValAux structs enums fuel elem) lenW.toNat rest).map
        (fun p => (.arr p.1, p.2))
    else none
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
    let wLen := effectiveEntropyWordLen len
    if wLen ≤ ws.length then
      some (.arr ((ws.take wLen).map V3Val.u64), ws.drop wLen)
    else none
  | fuel + 1, .dist inner, lenW :: rest =>
    if lenW.toNat ≤ V3_MAX_COLLECTION_LEN then
      (decSeqN (decodeV3ValAux structs enums fuel inner) lenW.toNat rest).map
        (fun p => (.arr p.1, p.2))
    else none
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

/-- Check that `[base, base + 8 * maxWords)` lies strictly inside `[RAM_BASE, V3_RAM_END)` with zero wraparound. -/
private def v3MemRegionValid (base : Word) (maxWords : Nat) : Bool :=
  decide (RAM_BASE.toNat ≤ base.toNat ∧ base.toNat + 8 * maxWords ≤ V3_RAM_END.toNat)

/-- Deterministic, region-bounded, cursor-driven RV64IM memory decoder directly from flat byte
    RAM `m` at word cursor `base + 8 * off`, enforcing `off < maxWords` and `[base, base + 8*maxWords) ⊆ [RAM_BASE, RAM_END)`
    so no `.set`/`.dist`/`.bytes`/`.array` read can ever wrap around 64-bit addresses or alias into another region. -/
def decodeV3ValFromMemAux (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (base : Word) (m : Word → BitVec 8) (maxWords : Nat := V3_OUT_MAX_WORDS) :
    Nat → V3Type → Nat → Option (V3Val × Nat)
  | 0, _, _ => none
  | fuel + 1, .graded _ _ inner, off =>
    decodeV3ValFromMemAux structs enums base m maxWords fuel inner off
  | _ + 1, .u64, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
    else none
  | _ + 1, .bitset width, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if width ≤ 64 && (width == 64 || w.toNat < 2 ^ width) then some (.u64 w, off + 1) else none
    else none
  | _ + 1, .u8, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if w.toNat < 256 then some (.u8 w.toNat, off + 1) else none
    else none
  | _ + 1, .i64, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      some (.i64 (I64.toSignedInt (readDword m (base + BitVec.ofNat 64 (8 * off)))), off + 1)
    else none
  | _ + 1, .fixed scale, off =>
    if v3MemRegionValid base maxWords && off < maxWords && 0 < scale then
      some (.fixed scale (I64.toSignedInt (readDword m (base + BitVec.ofNat 64 (8 * off)))), off + 1)
    else none
  | _ + 1, .bool, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if w == 0#64 then some (.bool false, off + 1)
      else if w == 1#64 then some (.bool true, off + 1)
      else none
    else none
  | _ + 1, .unit, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if w == 0#64 then some (.unit, off + 1) else none
    else none
  | _ + 1, .rat, off =>
    if v3MemRegionValid base maxWords && off + 2 ≤ maxWords then
      let wNum := readDword m (base + BitVec.ofNat 64 (8 * off))
      let wDen := readDword m (base + BitVec.ofNat 64 (8 * (off + 1)))
      if 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, off + 2) else none
    else none
  | _ + 1, .realEps _ epsDen, off =>
    if v3MemRegionValid base maxWords && off + 2 ≤ maxWords then
      let wNum := readDword m (base + BitVec.ofNat 64 (8 * off))
      let wDen := readDword m (base + BitVec.ofNat 64 (8 * (off + 1)))
      if 0 < epsDen && 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, off + 2) else none
    else none
  | _ + 1, .bytes minLen maxLen, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let lenW := readDword m (base + BitVec.ofNat 64 (8 * off))
      let n := lenW.toNat
      let chunks := (n + 7) / 8
      if minLen ≤ n && n ≤ maxLen && off + 1 + chunks ≤ maxWords then
        let chunkWs := (List.range chunks).map (fun k =>
          readDword m (base + BitVec.ofNat 64 (8 * (off + 1 + k))))
        let bs := unpackU64ToBytes (lenW :: chunkWs)
        if packChunksLE bs == chunkWs then
          some (.bytes bs, off + 1 + chunks)
        else none
      else none
    else none
  | fuel + 1, .array elem minLen maxLen, off =>
    if !v3MemRegionValid base maxWords then none
    else if minLen == maxLen then
      (decSeqN (decodeV3ValFromMemAux structs enums base m maxWords fuel elem) minLen off).map
        (fun p => (.arr p.1, p.2))
    else if off < maxWords then
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if minLen ≤ n && n ≤ maxLen then
        (decSeqN (decodeV3ValFromMemAux structs enums base m maxWords fuel elem) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
    else none
  | fuel + 1, .map keyTy valTy, off =>
    let keysOk := (List.range V3_MAP_SLOTS).all (fun k =>
      V3Val.hasTypeBool structs enums fuel (.u64 (BitVec.ofNat 64 k)) keyTy)
    if !v3MemRegionValid base maxWords || !keysOk then none
    else
      (decSeqMapSlots (decodeV3ValFromMemAux structs enums base m maxWords fuel valTy)
        V3_MAP_SLOTS 0 off).map (fun p => (.map p.1, p.2))
  | fuel + 1, .set elem, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if n ≤ V3_MAX_COLLECTION_LEN && off + 1 + n ≤ maxWords then
        (decSeqN (decodeV3ValFromMemAux structs enums base m maxWords fuel elem) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
    else none
  | fuel + 1, .option inner, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
      if tagW == 0#64 then some (.enumVal "Option" "None" [], off + 1)
      else if tagW == 1#64 then
        (decodeV3ValFromMemAux structs enums base m maxWords fuel inner (off + 1)).map
          (fun p => (.enumVal "Option" "Some" [p.1], p.2))
      else none
    else none
  | fuel + 1, .result okTy errTy, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
      if tagW == 0#64 then
        (decodeV3ValFromMemAux structs enums base m maxWords fuel okTy (off + 1)).map
          (fun p => (.enumVal "Result" "Ok" [p.1], p.2))
      else if tagW == 1#64 then
        (decodeV3ValFromMemAux structs enums base m maxWords fuel errTy (off + 1)).map
          (fun p => (.enumVal "Result" "Err" [p.1], p.2))
      else none
    else none
  | fuel + 1, .named name, off =>
    if !v3MemRegionValid base maxWords then none
    else
      match structs.find? (fun s => s.name == name) with
      | some sd =>
        (decSeqFields (decodeV3ValFromMemAux structs enums base m maxWords fuel) sd.fields off).map
          (fun p => (.structVal name p.1, p.2))
      | none =>
        match enums.find? (fun e => e.name == name) with
        | none => none
        | some ed =>
          if off < maxWords then
            let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
            match ed.variants[tagW.toNat]? with
            | none => none
            | some (vname, argTys) =>
              (decSeqTypes (decodeV3ValFromMemAux structs enums base m maxWords fuel) argTys (off + 1)).map
                (fun p => (.enumVal name vname p.1, p.2))
          else none
  | _ + 1, .entropy len, off =>
    let wLen := effectiveEntropyWordLen len
    if v3MemRegionValid base maxWords && off + wLen ≤ maxWords then
      let ws := (List.range wLen).map (fun k =>
        V3Val.u64 (readDword m (base + BitVec.ofNat 64 (8 * (off + k)))))
      some (.arr ws, off + wLen)
    else none
  | fuel + 1, .dist inner, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if n ≤ V3_MAX_COLLECTION_LEN && off + 1 + n ≤ maxWords then
        (decSeqN (decodeV3ValFromMemAux structs enums base m maxWords fuel inner) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
    else none
  | _ + 1, .specLevel _, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
    else none
  | _ + 1, .bag inner, off =>
    let cnt := match inner.unwrapGraded with
      | .named enumName =>
        match enums.find? (fun e => e.name == enumName) with
        | some ed => ed.variants.length
        | none    => 0
      | _ => 0
    if v3MemRegionValid base maxWords && off + cnt ≤ maxWords then
      let ws := (List.range cnt).map (fun k =>
        V3Val.u64 (readDword m (base + BitVec.ofNat 64 (8 * (off + k)))))
      some (.arr ws, off + cnt)
    else none
  | _ + 1, .chan _, off =>
    if v3MemRegionValid base maxWords && off < maxWords then
      some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
    else none

/-- Decode a list of typed values sequentially starting at `base + 8 * off` within `maxWords`. -/
def decodeV3ValsFromMem (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (base : Word) (m : Word → BitVec 8) (tys : List V3Type) (off : Nat)
    (maxWords : Nat := V3_OUT_MAX_WORDS) : Option (List V3Val × Nat) :=
  let rec go : List V3Type → Nat → Option (List V3Val × Nat)
    | [], cur => some ([], cur)
    | ty :: rest, cur =>
      match decodeV3ValFromMemAux structs enums base m maxWords V3_TYPE_FUEL ty cur with
      | none => none
      | some (v, cur') =>
        match go rest cur' with
        | none => none
        | some (vs, fin) => some (v :: vs, fin)
  go tys off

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
  | _ + 1, .entropy len => effectiveEntropyWordLen len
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

/-- Decode an entire state vector directly from RV64 RAM starting at `base` within `maxWords`. -/
def decodeV3StateFromMem (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (base : Word) (m : Word → BitVec 8)
    (maxWords : Nat := V3_OUT_MAX_WORDS) : Option (List V3Val × Nat) :=
  decodeV3ValsFromMem structs enums base m (states.map (·.ty)) 0 maxWords

/-- Total word count of an entropy declaration list: every declared entropy (including unsized
    `len = 0`) receives a canonical non-zero word slice (`effectiveEntropyWordLen`), so
    `entropies ≠ [] → 0 < totalEntropyWords entropies`. -/
def totalEntropyWords (entropies : List (String × Nat)) : Nat :=
  (entropies.map (fun p => effectiveEntropyWordLen p.2)).sum

theorem totalEntropyWords_pos_of_nonempty {es : List (String × Nat)} (hne : es ≠ []) :
    0 < totalEntropyWords es := by
  cases es with
  | nil => exact absurd rfl hne
  | cons p rest =>
    unfold totalEntropyWords effectiveEntropyWordLen DEFAULT_V3_ENTROPY_WORDS
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

/-- Bind every declared entropy variable name in `entropies` to its contiguous slice of `tape`. -/
def v3EntropyBindingsAux (t : EntropyTape) : Nat → List (String × Nat) → List (String × V3Val)
  | _, [] => []
  | off, (nm, len) :: rest =>
    let wLen := effectiveEntropyWordLen len
    let ws := (List.range wLen).map (fun k => V3Val.u64 (t (off + k)))
    (nm, .arr ws) :: v3EntropyBindingsAux t (off + wLen) rest

/-- Build variable bindings for all declared `entropies` from an `Option EntropyTape`. -/
def v3EntropyBindings (entropies : List (String × Nat)) (tape : Option EntropyTape) :
    List (String × V3Val) :=
  match tape with
  | none   => []
  | some t => v3EntropyBindingsAux t 0 entropies

/-- Canonical `exogenous` entropy-tape vector value for 2-run hyperproperty evaluation. -/
def v3EntropyExogenousVal (entropies : List (String × Nat)) (tape : Option EntropyTape) : V3Val :=
  match tape with
  | none   => .arr []
  | some t =>
    let n := totalEntropyWords entropies
    .arr ((List.range n).map (fun k => V3Val.u64 (t k)))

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

/-- Initial RV64IM machine state for a `V3PureSpec`, with optional `EntropyTape` at
    `ENTROPY_BASE` (`0x40014000`), `ramEnd := V3_RAM_END` (`0x40030000`), and explicit
    Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initV3PureState (d : V3PureSpec) (words : List InstWord) (inputs : List V3Val)
    (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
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
    mem          := finalMem
    code         := loadWords CODE_BASE words
    pc           := CODE_BASE
    cost         := CostVec.zero
    entropyTape  := hwEnt
    seedOpstTape := hwOpst
    ramEnd       := V3_RAM_END }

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
      (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS V3_TYPE_FUEL decl.ty 0).map
        (fun p => [p.1])
  | outs =>
    (decodeV3ValsFromMem d.structs d.enums OUT_BASE s'.mem (outs.map (·.ty)) 0 V3_OUT_MAX_WORDS).map Prod.fst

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
    directly uses `initMachineState words (encodeV3State ...) cmd a0 a1 a2 hwEnt hwOpst`,
    sets `ramEnd := V3_RAM_END` (`0x40030000`), and overlays `ENTROPY_BASE` at `x18/x19`
    when `d.entropies ≠ []`. -/
def initV3MachineState (d : V3MachineSpec) (words : List InstWord) (st : List V3Val)
    (cmd : Word) (args : List V3Val) (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let stWords := encodeV3State d.structs d.enums d.states st
  let params := (lookupV3Handler d.handlers cmd.toNat).map (·.params) |>.getD []
  let (a0, a1, a2, extraWords) := encodeV3HandlerArgs d.structs d.enums params args
  let baseSt := { initMachineState words (stWords ++ extraWords) cmd a0 a1 a2 hwEnt hwOpst with
                  ramEnd := V3_RAM_END }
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

private theorem mapOptionM_length {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, mapOptionM f xs = some ys → ys.length = xs.length
  | [], ys, h => by
    simp only [mapOptionM, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, ys, h => by
    unfold mapOptionM at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some y =>
      rw [hx] at h
      cases hrest : mapOptionM f xs with
      | none => rw [hrest] at h; cases h
      | some ys' =>
        rw [hrest] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp [mapOptionM_length f hrest]

/-- Strictly fail-closed decoder for a canonical 4-word `EffectRecord` into a `V3EffectEvent`:
    - Unknown effect tags return `none`.
    - Arity `> 3` returns `none`.
    - Any argument failing 1-word canonical `decodeV3Val` returns `none`.
    - Non-zero unused argument slots return `none` (prevents unused-bit smuggling). -/
def decodeV3EffectRecord? (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (effects : List V3EffectDecl) (rec : EffectRecord) : Option V3EffectEvent :=
  match effects.find? (fun ed => ed.tag == rec.tag.toNat) with
  | none => none
  | some ed =>
    if ed.params.length > 3 then none
    else
      let rawWs := [rec.arg0, rec.arg1, rec.arg2]
      let rec decArgs : List V3VarDecl → List Word → Option (List V3Val)
        | [], rem => if rem.all (· == 0#64) then some [] else none
        | p :: restP, w :: restW =>
          match decodeV3Val structs enums p.ty [w] with
          | some (v, []) => (decArgs restP restW).map (v :: ·)
          | _            => none
        | _ :: _, [] => none
      (decArgs ed.params rawWs).map (fun args =>
        { name := ed.name, tag := ed.tag, args := args })

/-- Deterministic, strictly fail-closed RV64IM output decoder for a `V3MachineSpec`:
    - `status := x10` (`0#64` = accept, `1#64` = reject)
    - `postState` decoded from `OUT_BASE` (bounded by `V3_OUT_MAX_WORDS`)
    - `reply` decoded from `x11` (when scalar) or `OUT_BASE` immediately after `postState`
    - `effects` strictly decoded from `EFFECT_BASE` via `decodeV3EffectRecord?` (`x12` count `≤ MAX_EFFECTS`). -/
def decodeV3MachineOut (d : V3MachineSpec) (okTy : V3Type) (s' : MachineState) :
    Option V3MachineOut :=
  let status := s'.getReg .x10
  let effCount := (s'.getReg .x12).toNat
  if effCount > MAX_EFFECTS then none
  else
    match decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem V3_OUT_MAX_WORDS with
    | none => none
    | some (postSt, nextOff) =>
      match mapOptionM (decodeV3EffectRecord? d.structs d.enums d.effects)
              (readEffects s'.mem effCount) with
      | none => none
      | some effs =>
        if status == 0#64 then
          let repOpt :=
            if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL okTy then
              (decodeV3Val d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS
                V3_TYPE_FUEL okTy nextOff).map Prod.fst
          match repOpt with
          | none => none
          | some repV =>
            some { status := status, reply := some repV, postState := postSt, effects := effs }
        else if status == 1#64 then
          some { status := status, reply := none, postState := postSt, effects := effs }
        else
          none

theorem decodeV3MachineOut_effects_length {d : V3MachineSpec} {okTy : V3Type}
    {s' : MachineState} {out : V3MachineOut}
    (h : decodeV3MachineOut d okTy s' = some out) :
    out.effects.length = (s'.getReg .x12).toNat := by
  unfold decodeV3MachineOut at h
  dsimp only at h
  split at h
  · cases h
  · cases hst : decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem V3_OUT_MAX_WORDS with
    | none => rw [hst] at h; cases h
    | some p =>
      rw [hst] at h
      dsimp only at h
      cases heff : mapOptionM (decodeV3EffectRecord? d.structs d.enums d.effects)
          (readEffects s'.mem (s'.getReg .x12).toNat) with
      | none => rw [heff] at h; cases h
      | some effs =>
        rw [heff] at h
        dsimp only at h
        have hlen : effs.length = (s'.getReg .x12).toNat := by
          have hm := mapOptionM_length (decodeV3EffectRecord? d.structs d.enums d.effects) heff
          simpa [readEffects, readEffectsAt] using hm
        split at h
        · cases hrep : (if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL okTy then
              (decodeV3Val d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS
                V3_TYPE_FUEL okTy p.2).map Prod.fst) with
          | none => rw [hrep] at h; cases h
          | some repV =>
            rw [hrep] at h
            simp only [Option.some.injEq] at h
            subst h
            exact hlen
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact hlen
          · cases h

/-! ### Stream Specification Fixed RV64IM ABI (`initV3StreamState` / `decodeV3StreamOut`) -/

/-- Encode a stream input chunk in `d.inputs` declaration order. -/
def encodeV3Chunk (d : V3StreamSpec) (inp : List V3Val) : List Word :=
  (d.inputs.zipWith (fun decl v => encodeV3Val d.structs d.enums decl.ty v) inp).flatten

/-- Initial RV64IM machine state for a `V3StreamSpec` chunk step:
    places `encodeV3State d st ++ encodeV3Chunk d inp` at `IN_BASE` via `initMachineState`,
    sets `ramEnd := V3_RAM_END` (`0x40030000`), threads explicit Zkr hardware entropy tapes
    `(hwEnt, hwOpst)`, and overlays optional `EntropyTape` at `ENTROPY_BASE`. -/
def initV3StreamState (d : V3StreamSpec) (words : List InstWord) (st : List V3Val)
    (inp : List V3Val) (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let stWords := encodeV3State d.structs d.enums d.states st
  let chunkWords := encodeV3Chunk d inp
  let baseSt := { initMachineState words (stWords ++ chunkWords) 0#64
                    (BitVec.ofNat 64 stWords.length) (BitVec.ofNat 64 chunkWords.length) 0#64
                    hwEnt hwOpst with
                  ramEnd := V3_RAM_END }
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
    decodes updated `d.states` followed immediately by `d.outputs` from `OUT_BASE`
    strictly bounded within `[OUT_BASE, ENTROPY_BASE)` (`V3_STREAM_OUT_MAX_WORDS`). -/
def decodeV3StreamOut (d : V3StreamSpec) (s' : MachineState) :
    Option (List V3Val × List V3Val) :=
  match decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem V3_STREAM_OUT_MAX_WORDS with
  | none => none
  | some (postSt, nextOff) =>
    match decodeV3ValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) nextOff
            V3_STREAM_OUT_MAX_WORDS with
    | none => none
    | some (outs, _) => some (postSt, outs)

/-! ### Relate Specification Fixed RV64IM ABI (`initV3RelateState` / `decodeV3RelateOut`) -/

/-- Initial RV64IM machine state for a unified bidirectional `V3RelateSpec` binary,
    setting `ramEnd := V3_RAM_END` (`0x40030000`) and explicit Zkr hardware entropy tapes:
    - `isInverse = false` (`cmd = 0#64`): forward direction `lhs → rhs`
    - `isInverse = true` (`cmd = 1#64`): inverse direction `rhs → lhs`. -/
def initV3RelateState (d : V3RelateSpec) (words : List InstWord) (isInverse : Bool)
    (v : V3Val)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let ty := if isInverse then d.rhs.ty else d.lhs.ty
  let cmd : Word := if isInverse then 1#64 else 0#64
  let inWords := encodeV3Val d.structs d.enums ty v
  { initMachineState words inWords cmd (BitVec.ofNat 64 inWords.length) 0#64 0#64 hwEnt hwOpst with
    ramEnd := V3_RAM_END }

/-- Deterministic RV64IM output decoder for a unified `V3RelateSpec` binary:
    returns `some (0#64, some outVal)` on accepted transform, `some (1#64, none)` on reject. -/
def decodeV3RelateOut (d : V3RelateSpec) (isInverse : Bool) (s' : MachineState) :
    Option (Word × Option V3Val) :=
  let status := s'.getReg .x10
  let outTy := if isInverse then d.lhs.ty else d.rhs.ty
  if status == 0#64 then
    (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS V3_TYPE_FUEL outTy 0).map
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
  simp

/-- Proved `Rat` ABI round-trip bijection theorem: every well-typed `.rat num den` encodes
    and decodes losslessly with zero truncation or ambiguity. -/
theorem decodeV3Val_encodeV3Val_rat (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (num : Int) (den : Nat)
    (hty : V3Val.hasType structs enums (.rat num den) .rat) :
    decodeV3Val structs enums .rat (encodeV3Val structs enums .rat (.rat num den)) =
      some (.rat num den, []) := by
  unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool at hty
  simp only [Bool.and_eq_true, inI64RangeBool_eq_true_iff, decide_eq_true_eq] at hty
  obtain ⟨⟨hlo, hhi⟩, hpos, hlt⟩ := hty
  unfold decodeV3Val encodeV3Val V3_TYPE_FUEL encodeV3ValAux decodeV3ValAux
  have hden : (BitVec.ofNat 64 den).toNat = den := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  have hnum : I64.toSignedInt (I64.ofSignedInt num) = num :=
    I64.toSignedInt_ofSignedInt num ⟨hlo, by unfold I64.MAX_INT; omega⟩
  rw [hden, hnum]
  simp [hpos]

/-- Proved `Real` (`realEps`) ABI round-trip bijection theorem. -/
theorem decodeV3Val_encodeV3Val_realEps (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (epsNum : Int) (epsDen : Nat) (num : Int) (den : Nat)
    (hty : V3Val.hasType structs enums (.rat num den) (.realEps epsNum epsDen)) :
    decodeV3Val structs enums (.realEps epsNum epsDen)
      (encodeV3Val structs enums (.realEps epsNum epsDen) (.rat num den)) =
      some (.rat num den, []) := by
  unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool at hty
  simp only [Bool.and_eq_true, inI64RangeBool_eq_true_iff, decide_eq_true_eq] at hty
  obtain ⟨⟨hlo, hhi⟩, hpos, hlt, heps⟩ := hty
  unfold decodeV3Val encodeV3Val V3_TYPE_FUEL encodeV3ValAux decodeV3ValAux
  have hden : (BitVec.ofNat 64 den).toNat = den := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  have hnum : I64.toSignedInt (I64.ofSignedInt num) = num :=
    I64.toSignedInt_ofSignedInt num ⟨hlo, by unfold I64.MAX_INT; omega⟩
  rw [hden, hnum]
  simp [heps, hpos]

/-- Proved canonical 4-slot `Map` ABI round-trip bijection theorem: for ANY `keyTy`, `valTy`
    whose value codec round-trips prefix-freely, every well-typed `.map entries` encodes
    and decodes bit-for-bit identically (`decodeV3Val (encodeV3Val (.map entries)) = some (.map entries, [])`). -/
theorem decodeV3Val_encodeV3Val_map (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (keyTy valTy : V3Type) (entries : List (U64 × V3Val))
    (hty : V3Val.hasType structs enums (.map entries) (.map keyTy valTy))
    (hvalRT : ∀ v rest,
      V3Val.hasTypeBool structs enums (V3_TYPE_FUEL - 1) v valTy = true →
      decodeV3ValAux structs enums (V3_TYPE_FUEL - 1) valTy
        (encodeV3ValAux structs enums (V3_TYPE_FUEL - 1) valTy v ++ rest) = some (v, rest)) :
    decodeV3Val structs enums (.map keyTy valTy)
      (encodeV3Val structs enums (.map keyTy valTy) (.map entries)) =
      some (.map entries, []) := by
  unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool V3_MAP_SLOTS at hty
  match entries with
  | [(k0, v0), (k1, v1), (k2, v2), (k3, v3)] =>
    simp only [checkCanonicalMapSlots, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hty
    obtain ⟨⟨⟨hk0, hk0t⟩, hv0⟩, ⟨⟨hk1, hk1t⟩, hv1⟩, ⟨⟨hk2, hk2t⟩, hv2⟩, ⟨⟨hk3, hk3t⟩, hv3⟩⟩ := hty
    change k0 = 0#64 at hk0; change k1 = 1#64 at hk1
    change k2 = 2#64 at hk2; change k3 = 3#64 at hk3
    subst hk0; subst hk1; subst hk2; subst hk3
    simp only [V3_TYPE_FUEL] at hvalRT
    unfold decodeV3Val encodeV3Val V3_TYPE_FUEL encodeV3ValAux decodeV3ValAux
    dsimp only [V3_MAP_SLOTS]
    have hkeysOk :
        ((List.range 4).all (fun k =>
          V3Val.hasTypeBool structs enums 31 (.u64 (BitVec.ofNat 64 k)) keyTy)) = true := by
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨hk0t, hk1t, hk2t, hk3t⟩
    rw [hkeysOk]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hlu0 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 0#64 = some v0 := rfl
    have hlu1 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 1#64 = some v1 := rfl
    have hlu2 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 2#64 = some v2 := rfl
    have hlu3 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 3#64 = some v3 := rfl
    have hflat :
        ((List.range 4).map (fun k =>
          let v := (lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] (BitVec.ofNat 64 k)).getD
            (defaultV3Val structs enums 31 valTy)
          encodeV3ValAux structs enums 31 valTy v)).flatten =
        encodeV3ValAux structs enums 31 valTy v0 ++
        (encodeV3ValAux structs enums 31 valTy v1 ++
        (encodeV3ValAux structs enums 31 valTy v2 ++
        (encodeV3ValAux structs enums 31 valTy v3 ++ []))) := by
      simp [List.range_succ, hlu0, hlu1, hlu2, hlu3]
    rw [hflat]
    simp only [decSeqMapSlots]
    rw [hvalRT v0 _ hv0]
    dsimp only
    rw [hvalRT v1 _ hv1]
    dsimp only
    rw [hvalRT v2 _ hv2]
    dsimp only
    rw [hvalRT v3 _ hv3]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [checkCanonicalMapSlots] at hty

/-- Concrete `Map<U64, U64>` ABI round-trip bijection corollary (directly covering `SealedAuction`). -/
theorem decodeV3Val_encodeV3Val_map_u64 (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (entries : List (U64 × V3Val))
    (hty : V3Val.hasType structs enums (.map entries) (.map .u64 .u64)) :
    decodeV3Val structs enums (.map .u64 .u64)
      (encodeV3Val structs enums (.map .u64 .u64) (.map entries)) =
      some (.map entries, []) := by
  apply decodeV3Val_encodeV3Val_map structs enums .u64 .u64 entries hty
  intro v rest hv
  cases v <;> simp [V3_TYPE_FUEL, V3Val.hasTypeBool] at hv
  rfl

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

/-- Outcome of executing a `V3Stmt` block during a handler or stream chunk transition.
    `viaGuard = true` indicates rejection at an explicit guard (`.req`, `.pick`, `.replyReject`),
    distinguishing genuine guard rejection from out-of-bounds `.nextAssign` failure (`viaGuard = false`). -/
inductive V3StmtResult where
  | cont (env : V3Env) (emitted : List V3EffectEvent) (declassified : List V3Val) (persisted : Bool)
  | ok   (env : V3Env) (replyVal : V3Val) (emitted : List V3EffectEvent) (declassified : List V3Val) (persisted : Bool)
  | reject (declassified : List V3Val) (viaGuard : Bool := true)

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

/-- Relational, fuel-bounded, strictly fail-closed operational semantics of a `V3Stmt` list.
    - `.req` rejects ONLY when `evalV3PredFalse env cond` holds (`.err` yields `False`, NEVER a silent reject!).
    - `.ifElse` and `.declassify ... (some wc)` use `evalV3Pred` / `evalV3PredFalse` (fail-closed on `.err`).
    - `.pick` rejects ONLY when `lo`/`hi` evaluate cleanly and EVERY candidate in `[l, h)` evaluates cleanly to `false`.
    - `.nextAssign` out-of-bounds sets `viaGuard := false`. -/
def ExecV3StmtsAux : Nat → V3Env → List V3EffectEvent → List V3Val → Bool →
    List V3Stmt → V3StmtResult → Prop
  | 0, _, _, _, _, _, _ => False
  | _ + 1, env, em, dec, pers, [], res =>
    res = .cont env em dec pers
  | fuel + 1, env, em, dec, pers, stmt :: rest, res =>
    match stmt with
    | .req cond =>
      (evalV3Pred env cond ∧ ExecV3StmtsAux fuel env em dec pers rest res) ∨
      (evalV3PredFalse env cond ∧ res = .reject dec true)
    | .ens cond =>
      evalV3Pred env cond ∧ ExecV3StmtsAux fuel env em dec pers rest res
    | .letBind name val =>
      let v := evalV3Expr V3_EVAL_FUEL env val
      v ≠ .err ∧ ExecV3StmtsAux fuel (env.bind name v) em dec pers rest res
    | .pick varName lo hi pred tie =>
      (∃ k : Nat, v3ValidPick env varName lo hi pred tie k ∧
        ExecV3StmtsAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 k))) em dec pers rest res) ∨
      (∃ l h : Nat,
        v3ValToNat? (evalV3Expr V3_EVAL_FUEL env lo) = some l ∧
        v3ValToNat? (evalV3Expr V3_EVAL_FUEL env hi) = some h ∧
        (∀ k : Nat, l ≤ k → k < h →
          evalV3PredFalse (env.bind varName (.u64 (BitVec.ofNat 64 k))) pred) ∧
        res = .reject dec true)
    | .nextAssign target val =>
      let v := evalV3Expr V3_EVAL_FUEL env val
      v ≠ .err ∧
      match applyV3LValueUpdate env target v with
      | some vars' => ExecV3StmtsAux fuel { env with vars := vars' } em dec pers rest res
      | none       => res = .reject dec false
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
        (evalV3PredFalse env wc ∧
          ExecV3StmtsAux fuel env em dec pers rest res)
    | .persistBarrier =>
      ExecV3StmtsAux fuel env em dec true rest res
    | .ifElse cond thenStmts elseStmts =>
      (evalV3Pred env cond ∧
        ExecV3StmtsAux fuel env em dec pers (thenStmts ++ rest) res) ∨
      (evalV3PredFalse env cond ∧
        ExecV3StmtsAux fuel env em dec pers (elseStmts ++ rest) res)
    | .replyOk val =>
      let v := evalV3Expr V3_EVAL_FUEL env val
      v ≠ .err ∧ res = .ok env v em dec pers
    | .replyReject =>
      res = .reject dec true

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
        let vc := coerceV3ValToType structs enums V3_TYPE_FUEL v sd.ty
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

/-- Collect the root variable name mutated by a `V3LValue`. -/
def v3LValueRootName : V3LValue → String
  | .var nm    => nm
  | .index b _ => v3LValueRootName b
  | .field b _ => v3LValueRootName b

/-- Collect all state variable names assigned via `.nextAssign` in a statement list. -/
def v3StmtsAssignedVars : List V3Stmt → List String
  | [] => []
  | .nextAssign lv _ :: rest => v3LValueRootName lv :: v3StmtsAssignedVars rest
  | .ifElse _ t e :: rest => v3StmtsAssignedVars t ++ v3StmtsAssignedVars e ++ v3StmtsAssignedVars rest
  | _ :: rest => v3StmtsAssignedVars rest

/-! ### Pure Specification Semantics (`v3PureDomain`, `v3PureEnsuresHolds`, `v3PureSpecHolds`) -/

/-- Check that a value list matches a list of declared `V3VarDecl`s in length and strict types. -/
def v3DeclsMatchVals (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (decls : List V3VarDecl) (vals : List V3Val) : Prop :=
  decls.length = vals.length ∧
  ∀ (i : Nat) (hd : i < decls.length) (hv : i < vals.length),
    V3Val.hasType structs enums (vals[i]'hv) (decls[i]'hd).ty

/-- Build evaluation environment for a `V3PureSpec` given inputs, candidate outputs, and optional `EntropyTape`. -/
def v3PureEnv (d : V3PureSpec) (inputs outputs : List V3Val)
    (tape : Option EntropyTape := none) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let entBs := v3EntropyBindings d.entropies tape
  let inBs := d.inputs.zipWith (fun decl v => (decl.name, v)) inputs
  let outBs := d.outputs.zipWith (fun decl v => (decl.name, v)) outputs
  { locals  := []
    vars    := outBs ++ inBs ++ entBs ++ paramBs
    oldVars := inBs ++ entBs ++ paramBs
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
def v3PureEnsuresHolds (d : V3PureSpec) (inp out : List V3Val)
    (tape : Option EntropyTape := none) : Prop :=
  v3DeclsMatchVals d.structs d.enums d.outputs out ∧
  ∀ ens ∈ d.ensures, evalV3Pred (v3PureEnv d inp out tape) ens

/-- Full input-output validity relation for a `V3PureSpec` including `TiePolicy`. -/
def v3PureSpecHolds (d : V3PureSpec) (inp out : List V3Val)
    (tape : Option EntropyTape := none) : Prop :=
  match d.tie with
  | .any => v3PureEnsuresHolds d inp out tape
  | .smallest =>
    v3PureEnsuresHolds d inp out tape ∧
    match out with
    | [v] => ∀ v' : V3Val, v3ValOrd .lt v' v = .bool true → ¬ v3PureEnsuresHolds d inp [v'] tape
    | _   => False
  | .largest =>
    v3PureEnsuresHolds d inp out tape ∧
    match out with
    | [v] => ∀ v' : V3Val, v3ValOrd .lt v v' = .bool true → ¬ v3PureEnsuresHolds d inp [v'] tape
    | _   => False

theorem v3PureSpecHolds_implies_ensures {d : V3PureSpec} {inp out : List V3Val}
    {tape : Option EntropyTape}
    (h : v3PureSpecHolds d inp out tape) : v3PureEnsuresHolds d inp out tape := by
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

/-- Build state-only evaluation environment for checking machine invariants (with optional trace & entropy). -/
def v3MachineStateEnv (d : V3MachineSpec) (st : List V3Val)
    (traceEffs : List V3EffectEvent := [])
    (tape : Option EntropyTape := none)
    (crnRules : List V3CrnRule := []) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let entBs := v3EntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  { locals       := []
    vars         := stBs ++ entBs ++ paramBs
    oldVars      := stBs ++ entBs ++ paramBs
    defs         := d.defs
    structs      := d.structs
    enums        := d.enums
    traceEffects := traceEffs
    crnRules     := crnRules }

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
        | some e => coerceV3ValToType d.structs d.enums V3_TYPE_FUEL (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
        | none   => defaultV3Val d.structs d.enums V3_TYPE_FUEL sd.ty
      if V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  go d.states

/-- Compute the post-crash reboot state of a `V3MachineSpec` after a power loss:
    every `.durable` state field retains its persisted value from `st`, while every `.ephemeral`
    state field resets to its declared initializer / canonical default. -/
def v3CrashResetState (d : V3MachineSpec) (st : List V3Val) : Option (List V3Val) :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let env0 : V3Env := { vars := paramBs, oldVars := paramBs, defs := d.defs,
                        structs := d.structs, enums := d.enums }
  let rec go : List V3StateDecl → List V3Val → Option (List V3Val)
    | [], [] => some []
    | sd :: restD, v :: restV =>
      match sd.durability with
      | .durable => (go restD restV).map (v :: ·)
      | .ephemeral =>
        let resetVal := match sd.init with
          | some e => coerceV3ValToType d.structs d.enums V3_TYPE_FUEL (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
          | none   => defaultV3Val d.structs d.enums V3_TYPE_FUEL sd.ty
        if V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL resetVal sd.ty then
          (go restD restV).map (resetVal :: ·)
        else none
    | _, _ => none
  go d.states st

/-- Trace-aware admissible state domain for a `V3MachineSpec`: valid params, well-typed state fields,
    and every declared invariant holds with the actual cumulative `trace` (enforcing `happens_before`!). -/
def v3MachineDomainTrace (d : V3MachineSpec) (st : List V3Val)
    (trace : List V3EffectEvent) : Prop :=
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  v3StatesMatchVals d.structs d.enums d.states st ∧
  ∀ inv ∈ d.invariants, evalV3Pred (v3MachineStateEnv d st trace) inv

/-- Admissible state domain for a `V3MachineSpec` (at empty prefix trace). -/
def v3MachineDomain (d : V3MachineSpec) (st : List V3Val) : Prop :=
  v3MachineDomainTrace d st []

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

/-- Initial handler execution environment placing handler parameters in lexical `locals`
    and mutable state + entropy + params in `vars`/`oldVars` (so `old(...)` never shadows args!). -/
def v3HandlerEnv0 (d : V3MachineSpec) (h : V3HandlerDef) (st args : List V3Val)
    (tape : Option EntropyTape := none) (crnRules : List V3CrnRule := []) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let entBs := v3EntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let argBs := h.params.zipWith (fun p v => (p.name, v)) args
  { locals   := argBs
    vars     := stBs ++ entBs ++ paramBs
    oldVars  := stBs ++ entBs ++ paramBs
    defs     := d.defs
    structs  := d.structs
    enums    := d.enums
    crnRules := crnRules }

/-- Single-step transition validity relation for a `V3MachineSpec`.
    Enforces `persistBarrier` crash-safety over `.durable` vs `.ephemeral` state fields. -/
def denoteV3MachineValid (d : V3MachineSpec) (st : List V3Val) (cmd : Word)
    (args : List V3Val) (out : V3MachineOut)
    (tape : Option EntropyTape := none)
    (crnRules : List V3CrnRule := []) : Prop :=
  match lookupV3Handler d.handlers cmd.toNat with
  | none =>
    out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
  | some h =>
    let env0 := v3HandlerEnv0 d h st args tape crnRules
    ∃ res : V3StmtResult,
      ExecV3Stmts env0 h.stmts res ∧
      match res with
      | .ok env' repVal em _ pers =>
        let repCoerced := coerceV3ValToType d.structs d.enums V3_TYPE_FUEL repVal h.okTy
        out.status = 0#64 ∧
        out.reply = some repCoerced ∧
        V3Val.hasType d.structs d.enums repCoerced h.okTy ∧
        extractV3StateVals d.structs d.enums d.states env'.vars = some out.postState ∧
        out.effects = em ∧
        (pers = true → ∃ crashSt, v3CrashResetState d out.postState = some crashSt ∧
          v3MachineDomain d crashSt)
      | .cont env' em _ pers =>
        out.status = 0#64 ∧
        out.reply = some .unit ∧
        V3Val.hasType d.structs d.enums .unit h.okTy ∧
        extractV3StateVals d.structs d.enums d.states env'.vars = some out.postState ∧
        out.effects = em ∧
        (pers = true → ∃ crashSt, v3CrashResetState d out.postState = some crashSt ∧
          v3MachineDomain d crashSt)
      | .reject _ _ =>
        out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []

/-- Witness that handler `h` rejects at an explicit guard (`.req`, `.pick`, or `.replyReject`),
    NOT merely via out-of-bounds `.nextAssign` failure. -/
def denoteV3MachineRejectViaGuard (d : V3MachineSpec) (st : List V3Val) (h : V3HandlerDef)
    (args : List V3Val) (tape : Option EntropyTape := none) : Prop :=
  ∃ dec, ExecV3Stmts (v3HandlerEnv0 d h st args tape) h.stmts (.reject dec true)

/-- Inductive reachability from `v3MachineInitState d` via valid accepting transitions
    whose intermediate states all satisfy `v3MachineDomain d` (aligned with `d.entropies`). -/
inductive ReachableFromInitV3 (d : V3MachineSpec) : List V3Val → Prop where
  | init {st0 : List V3Val}
      (hinit : v3MachineInitState d = some st0)
      (hdom : v3MachineDomain d st0) :
      ReachableFromInitV3 d st0
  | step {st st' : List V3Val} {cmd : Word} {args : List V3Val} {out : V3MachineOut}
      {tape : Option EntropyTape}
      (htape : d.entropies.isEmpty = tape.isNone)
      (hreach : ReachableFromInitV3 d st)
      (hargs : v3CmdArgsValid d cmd args)
      (hval : denoteV3MachineValid d st cmd args out tape)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : v3MachineDomain d st') :
      ReachableFromInitV3 d st'

/-- Trace-carrying inductive reachability from `v3MachineInitState d`, accumulating emitted
    `V3EffectEvent`s across multi-step executions so `happens_before(...)` invariants are
    genuinely enforced across both single-step and multi-step traces! -/
inductive ReachableTraceFromInitV3 (d : V3MachineSpec) :
    List V3Val → List V3EffectEvent → Prop where
  | init {st0 : List V3Val}
      (hinit : v3MachineInitState d = some st0)
      (hdom : v3MachineDomainTrace d st0 []) :
      ReachableTraceFromInitV3 d st0 []
  | step {st st' : List V3Val} {tr : List V3EffectEvent}
      {cmd : Word} {args : List V3Val} {out : V3MachineOut}
      {tape : Option EntropyTape}
      (htape : d.entropies.isEmpty = tape.isNone)
      (hreach : ReachableTraceFromInitV3 d st tr)
      (hargs : v3CmdArgsValid d cmd args)
      (hval : denoteV3MachineValid d st cmd args out tape)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : v3MachineDomainTrace d st' (tr ++ out.effects)) :
      ReachableTraceFromInitV3 d st' (tr ++ out.effects)

/-- Every state reachable via `ReachableFromInitV3` satisfies `v3MachineDomain d`. -/
theorem reachableFromInitV3_domain {d : V3MachineSpec} {st : List V3Val}
    (h : ReachableFromInitV3 d st) : v3MachineDomain d st := by
  cases h with
  | init _ hdom => exact hdom
  | step _ _ _ _ _ _ hdom' => exact hdom'

/-- Canonical encoded state size parameter for `V3MachineSpec`. -/
def v3MachineStateSize (d : V3MachineSpec) : Nat :=
  max 1 (d.states.map (fun sd => v3TypeWordWidth d.structs d.enums V3_TYPE_FUEL sd.ty)).sum

/-- Exact encoded word width of a `V3MachineSpec` state vector (for self-stabilization). -/
def v3MachineStateWordLen (d : V3MachineSpec) : Nat :=
  (d.states.map (fun sd => v3TypeWordWidth d.structs d.enums V3_TYPE_FUEL sd.ty)).sum

/-! ### Secrecy, Declassification, Hyperproperties, Self-Stabilization, & Extern Ports -/

/-- Returns `true` iff a `V3MachineSpec` declares ANY top-level or nested secret state field,
    handler parameter, OR handler reply type (`h.okTy`). -/
def v3MachineHasSecret (d : V3MachineSpec) : Bool :=
  d.states.any (fun s => V3Type.isSecretIn d.structs d.enums s.ty) ||
  d.handlers.any (fun h =>
    h.params.any (fun p => V3Type.isSecretIn d.structs d.enums p.ty) ||
    V3Type.isSecretIn d.structs d.enums h.okTy)

/-- Returns `true` iff a `V3PureSpec` declares ANY top-level or nested secret input or output. -/
def v3PureHasSecret (d : V3PureSpec) : Bool :=
  d.inputs.any (fun p => V3Type.isSecretIn d.structs d.enums p.ty) ||
  d.outputs.any (fun p => V3Type.isSecretIn d.structs d.enums p.ty)

/-- Returns `true` iff a `V3StreamSpec` declares ANY top-level or nested secret state, input, or output. -/
def v3StreamHasSecret (d : V3StreamSpec) : Bool :=
  d.states.any (fun s => V3Type.isSecretIn d.structs d.enums s.ty) ||
  d.inputs.any (fun p => V3Type.isSecretIn d.structs d.enums p.ty) ||
  d.outputs.any (fun p => V3Type.isSecretIn d.structs d.enums p.ty)

/-- Call input bundle for a `V3MachineSpec`. -/
structure V3MachineCall where
  st   : List V3Val
  cmd  : Word
  args : List V3Val
  deriving Repr

/-- Deep value-level public projection: recursively scrubs ALL top-level and nested `.sec`
    fields, array elements, map entries, option/result payloads, and enum variant arguments
    to canonical sentinel `.unit` while preserving every public subfield/element intact! -/
def projectPublicValAux (structs : List V3StructDecl) (enums : List V3EnumDecl) :
    Nat → V3Type → V3Val → V3Val
  | 0, _, _ => .unit
  | _ + 1, .graded _ .sec _, _ => .unit
  | fuel + 1, .graded _ .pub inner, v => projectPublicValAux structs enums fuel inner v
  | fuel + 1, .array elem _ _, .arr xs =>
    .arr (xs.map (projectPublicValAux structs enums fuel elem))
  | fuel + 1, .map keyTy valTy, .map es =>
    .map (es.map (fun p =>
      let k' := if V3Type.isSecretAux structs enums fuel keyTy then 0#64 else p.1
      (k', projectPublicValAux structs enums fuel valTy p.2)))
  | fuel + 1, .set elem, .arr xs =>
    .arr (xs.map (projectPublicValAux structs enums fuel elem))
  | fuel + 1, .option inner, .enumVal "Option" "Some" [x] =>
    .enumVal "Option" "Some" [projectPublicValAux structs enums fuel inner x]
  | fuel + 1, .result okTy _, .enumVal "Result" "Ok" [x] =>
    .enumVal "Result" "Ok" [projectPublicValAux structs enums fuel okTy x]
  | fuel + 1, .result _ errTy, .enumVal "Result" "Err" [e] =>
    .enumVal "Result" "Err" [projectPublicValAux structs enums fuel errTy e]
  | fuel + 1, .dist inner, .arr xs =>
    .arr (xs.map (projectPublicValAux structs enums fuel inner))
  | fuel + 1, .named name, .structVal sname fvals =>
    match structs.find? (fun s => s.name == name) with
    | some sd =>
      .structVal sname (sd.fields.map (fun ft =>
        match lookupStr fvals ft.1 with
        | some fv => (ft.1, projectPublicValAux structs enums fuel ft.2 fv)
        | none    => (ft.1, .unit)))
    | none => .structVal sname fvals
  | fuel + 1, .named name, .enumVal ename vname args =>
    match enums.find? (fun e => e.name == name) with
    | some ed =>
      match ed.variants.find? (fun p => p.1 == vname) with
      | some (_, argTys) =>
        .enumVal ename vname (argTys.zipWith (projectPublicValAux structs enums fuel) args)
      | none => .enumVal ename vname args
    | none => .enumVal ename vname args
  | _ + 1, _, v => v

/-- Top-level deep public value projection at `V3_TYPE_FUEL`. -/
def projectPublicVal (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (ty : V3Type) (v : V3Val) : V3Val :=
  projectPublicValAux structs enums V3_TYPE_FUEL ty v

/-- Project a state vector to its public observation: drops outermost-secret fields and
    recursively scrubs nested secret fields/elements via `projectPublicVal`. -/
def projectPublicState (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (states : List V3StateDecl) (st : List V3Val) : List V3Val :=
  (states.zip st).filterMap (fun p =>
    if p.1.ty.isOutermostSecret then none
    else some (projectPublicVal structs enums p.1.ty p.2))

/-- Project a list of typed values to its public observation: drops outermost-secret decls
    and recursively scrubs nested secret fields/elements via `projectPublicVal`. -/
def projectPublicDecls (structs : List V3StructDecl) (enums : List V3EnumDecl)
    (decls : List V3VarDecl) (vals : List V3Val) : List V3Val :=
  (decls.zip vals).filterMap (fun p =>
    if p.1.ty.isOutermostSecret then none
    else some (projectPublicVal structs enums p.1.ty p.2))

/-- Public input equivalence for a `V3MachineSpec` (using deep recursive `projectPublicVal`). -/
def v3MachinePublicEq (d : V3MachineSpec) (c1 c2 : V3MachineCall) : Prop :=
  v3MachineDomain d c1.st ∧
  v3MachineDomain d c2.st ∧
  v3CmdArgsValid d c1.cmd c1.args ∧
  v3CmdArgsValid d c2.cmd c2.args ∧
  c1.cmd = c2.cmd ∧
  projectPublicState d.structs d.enums d.states c1.st =
    projectPublicState d.structs d.enums d.states c2.st ∧
  match lookupV3Handler d.handlers c1.cmd.toNat with
  | some h =>
    projectPublicDecls d.structs d.enums h.params c1.args =
      projectPublicDecls d.structs d.enums h.params c2.args
  | none   => True

/-- Collect the deterministic `(toPrincipal, value)` items released by `.declassify` statements,
    handling `.pick` binding and lexical `locals` properly. -/
def evalV3DeclassifiedAux : Nat → V3Env → List V3Stmt → List (Option String × V3Val)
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
    | .pick varName lo hi pred tie =>
      match v3ValToNat? (evalV3Expr V3_EVAL_FUEL env lo),
            v3ValToNat? (evalV3Expr V3_EVAL_FUEL env hi) with
      | some l, some h =>
        let cands := (List.range (h - l)).filterMap (fun off =>
          let k := l + off
          match evalV3Expr V3_EVAL_FUEL (env.bind varName (.u64 (BitVec.ofNat 64 k))) pred with
          | .bool true => some k
          | _          => none)
        let chosen? := match tie with
          | .largest => cands.getLast?
          | _        => cands.head?
        match chosen? with
        | some k => evalV3DeclassifiedAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 k))) rest
        | none   => []
      | _, _ => []
    | .nextAssign target val =>
      match applyV3LValueUpdate env target (evalV3Expr V3_EVAL_FUEL env val) with
      | some vars' => evalV3DeclassifiedAux fuel { env with vars := vars' } rest
      | none       => []
    | .declassify expr whenCond toP =>
      let released := match whenCond with
        | none =>
          match evalV3Expr V3_EVAL_FUEL env expr with
          | .err => []
          | v    => [(toP, v)]
        | some wc =>
          match evalV3Expr V3_EVAL_FUEL env wc with
          | .bool true =>
            match evalV3Expr V3_EVAL_FUEL env expr with
            | .err => []
            | v    => [(toP, v)]
          | _ => []
      released ++ evalV3DeclassifiedAux fuel env rest
    | .ifElse cond t e =>
      match evalV3Expr V3_EVAL_FUEL env cond with
      | .bool true  => evalV3DeclassifiedAux fuel env (t ++ rest)
      | .bool false => evalV3DeclassifiedAux fuel env (e ++ rest)
      | _           => []
    | .replyOk _ | .replyReject => []
    | _ => evalV3DeclassifiedAux fuel env rest

/-- Declassification projection for a `V3MachineCall` (preserving target `toPrincipal` and entropy). -/
def v3MachineDeclassify (d : V3MachineSpec) (c : V3MachineCall)
    (tape : Option EntropyTape := none) : List (Option String × V3Val) :=
  match lookupV3Handler d.handlers c.cmd.toNat with
  | none => []
  | some h => evalV3DeclassifiedAux V3_STMT_FUEL (v3HandlerEnv0 d h c.st c.args tape) h.stmts

/-- Public output extractor for a halted RV64IM machine state at handler reply type `okTy`:
    - Decodes scalar replies from `x11` OR non-scalar replies from `OUT_BASE + 8 * nextOff`
    - Scrubs secret/nested-secret reply components via `projectPublicVal d.structs d.enums okTy`
    - Scrubs secret/nested-secret post-state fields via `projectPublicState`
    - Extracts status (`x10`), effect count (`x12`), and bounded emitted `EffectRecord`s. -/
def v3MachineExtractPub (d : V3MachineSpec) (okTy : V3Type) (s' : MachineState) :
    U64 × Option V3Val × U64 × Option (List V3Val) × List EffectRecord :=
  let status := s'.getReg .x10
  let effCnt := (s'.getReg .x12).toNat
  let stDecoded := decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem V3_OUT_MAX_WORDS
  let pubPost := stDecoded.map (fun p => projectPublicState d.structs d.enums d.states p.1)
  let pubRep :=
    if status == 0#64 then
      match stDecoded with
      | none => none
      | some (_, nextOff) =>
        let rawRep :=
          if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL okTy then
            (decodeV3Val d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
          else
            (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS
              V3_TYPE_FUEL okTy nextOff).map Prod.fst
        rawRep.map (projectPublicVal d.structs d.enums okTy)
    else none
  let effs := if effCnt ≤ MAX_EFFECTS then readEffects s'.mem effCnt else []
  (status, pubRep, s'.getReg .x12, pubPost, effs)

/-- Encode an RV64IM `ObsEvent` trace's PC sequence as a `V3Val.arr` for `hyperField _ "branch_trace"`. -/
def obsBranchTraceVal (tr : List ObsEvent) : V3Val :=
  .arr (tr.map (fun ev => .u64 ev.pc))

/-- Encode an RV64IM `ObsEvent` trace's memory-address sequence as a `V3Val.arr` for `hyperField _ "mem_trace"`. -/
def obsMemTraceVal (tr : List ObsEvent) : V3Val :=
  .arr (tr.map (fun ev => match ev.memAddr with
    | some a => .u64 a
    | none   => .u64 0#64))

/-- Encode an RV64IM `ObsEvent` trace's 64-byte cache-line sequence for `hyperField _ "cache_line_trace"`. -/
def obsCacheLineTraceVal (tr : List ObsEvent) : V3Val :=
  .arr (tr.map (fun ev => match ev.memAddr with
    | some a => .u64 (a >>> 6)
    | none   => .u64 0#64))

/-- Encode an RV64IM `CostVec` as a `V3Val.arr` for `hyperField _ "cost"` / `"cost_vec"`. -/
def costVecVal (c : CostVec) : V3Val :=
  .arr [.u64 (BitVec.ofNat 64 c.alu), .u64 (BitVec.ofNat 64 c.mem),
        .u64 (BitVec.ofNat 64 c.branch), .u64 (BitVec.ofNat 64 c.mulDiv)]

/-- Build `runVar.*` bindings AND the structured `runVar` binding (`__HyperRun`) for evaluating
    2-run `V3HyperClause`s (including `constant_time(run1, run2)`, `exogenous`, `public_state`,
    `speculative_pc_trace`, and `cache_line_trace`). -/
def v3HyperRunBindings (runVar : String) (pubIn declassified pubOut : List V3Val)
    (namedFields : List (String × V3Val)) (tr : List ObsEvent) (cost : CostVec)
    (pubState : List V3Val := []) (exogenous : V3Val := .arr []) :
    List (String × V3Val) :=
  let pref := runVar ++ "."
  let coreFields : List (String × V3Val) :=
    [ ("public_inputs", .arr pubIn)
    , ("declassified", .arr declassified)
    , ("public_outputs", .arr pubOut)
    , ("public_state", .arr pubState)
    , ("exogenous", exogenous)
    , ("branch_trace", obsBranchTraceVal tr)
    , ("speculative_pc_trace", obsBranchTraceVal tr)
    , ("mem_trace", obsMemTraceVal tr)
    , ("cache_line_trace", obsCacheLineTraceVal tr)
    , ("cost", costVecVal cost)
    , ("cost_vec", costVecVal cost) ] ++ namedFields
  (runVar, .structVal "__HyperRun" coreFields) ::
  coreFields.map (fun p => (pref ++ p.1, p.2))

/-- Helper: evaluate a single 2-run machine hyperclause over two halted runs at exact tapes `t1, t2`
    and arbitrary Zkr hardware entropy tapes `(hwEnt1, hwOpst1)` and `(hwEnt2, hwOpst2)`. -/
private def v3MachineHyperClauseHolds (d : V3MachineSpec) (words : List InstWord)
    (hc : V3HyperClause) (t1 t2 : Option EntropyTape) : Prop :=
  ∀ (hwEnt1 hwEnt2 : Nat → Word) (hwOpst1 hwOpst2 : Nat → SeedOpst)
    (c1 c2 : V3MachineCall) (steps1 steps2 : Nat)
    (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
    v3MachineDomain d c1.st →
    v3MachineDomain d c2.st →
    v3CmdArgsValid d c1.cmd c1.args →
    v3CmdArgsValid d c2.cmd c2.args →
    stepNWithObs steps1 (initV3MachineState d words c1.st c1.cmd c1.args t1 hwEnt1 hwOpst1) = some (s1', tr1) →
    stepNWithObs steps2 (initV3MachineState d words c2.st c2.cmd c2.args t2 hwEnt2 hwOpst2) = some (s2', tr2) →
    s1'.pc = HALT_ADDR →
    s2'.pc = HALT_ADDR →
    let pubSt1 := projectPublicState d.structs d.enums d.states c1.st
    let pubSt2 := projectPublicState d.structs d.enums d.states c2.st
    let pubIn1 := .u64 c1.cmd :: pubSt1 ++
      ((lookupV3Handler d.handlers c1.cmd.toNat).map
        (fun h => projectPublicDecls d.structs d.enums h.params c1.args)).getD []
    let pubIn2 := .u64 c2.cmd :: pubSt2 ++
      ((lookupV3Handler d.handlers c2.cmd.toNat).map
        (fun h => projectPublicDecls d.structs d.enums h.params c2.args)).getD []
    let ext1 := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s1'
    let ext2 := v3MachineExtractPub d (v3CmdOkTy d c2.cmd) s2'
    let pubOut1 := [.u64 ext1.1, ext1.2.1.getD .unit, .u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
    let pubOut2 := [.u64 ext2.1, ext2.2.1.getD .unit, .u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
    let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st ++
                  v3EntropyBindings d.entropies t1
    let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st ++
                  v3EntropyBindings d.entropies t2
    let paramBs := evalV3Params d.structs d.enums d.defs d.params
    let envH : V3Env :=
      { vars    := v3HyperRunBindings hc.run1 pubIn1 ((v3MachineDeclassify d c1 t1).map Prod.snd)
                     pubOut1 named1 tr1 s1'.cost pubSt1 (v3EntropyExogenousVal d.entropies t1) ++
                   v3HyperRunBindings hc.run2 pubIn2 ((v3MachineDeclassify d c2 t2).map Prod.snd)
                     pubOut2 named2 tr2 s2'.cost pubSt2 (v3EntropyExogenousVal d.entropies t2) ++
                   paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums }
    evalV3Pred envH hc.body

/-- Additive 2-run secrecy/declassification/hyperproperty obligation for `V3MachineSpec`:
    - Universally quantifies over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)` (closing C-1);
    - Quantifies over `tape : EntropyTape` matching the EXACT `if d.entropies.isEmpty then none else some tape`
      path used in functional correctness (eliminating the `x18 = 0` vs `x18 = ENTROPY_BASE` 1-instruction bypass!).
    - Enforces trace-level `DeclassifyingNI` over `stepNWithObs` (with deep public projection & reply decoding)
      whenever the machine declares ANY top-level/nested `secret` type OR any `hyper` clause.
    - Evaluates EVERY `hc ∈ d.hypers` across all pairs of halted `stepNWithObs` runs! -/
def v3MachineHyperObligation (d : V3MachineSpec) (words : List InstWord) : Prop :=
  (if d.hypers.isEmpty && !v3MachineHasSecret d then True
   else if d.entropies.isEmpty then
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (cmd : Word),
       DeclassifyingNI
         (fun c1 c2 => c1.cmd = cmd ∧ v3MachinePublicEq d c1 c2)
         (fun c => v3MachineDeclassify d c none)
         (Rv64RunOutcome
           (fun c => initV3MachineState d words c.st c.cmd c.args none hwEnt hwOpst)
           HALT_ADDR
           (v3MachineExtractPub d (v3CmdOkTy d cmd)))
   else
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (tape : EntropyTape) (cmd : Word),
       DeclassifyingNI
         (fun c1 c2 => c1.cmd = cmd ∧ v3MachinePublicEq d c1 c2)
         (fun c => v3MachineDeclassify d c (some tape))
         (Rv64RunOutcome
           (fun c => initV3MachineState d words c.st c.cmd c.args (some tape) hwEnt hwOpst)
           HALT_ADDR
           (v3MachineExtractPub d (v3CmdOkTy d cmd)))) ∧
  ∀ hc ∈ d.hypers,
    if d.entropies.isEmpty then
      v3MachineHyperClauseHolds d words hc none none
    else
      ∀ tape1 tape2 : EntropyTape,
        v3MachineHyperClauseHolds d words hc (some tape1) (some tape2)

/-- Helper: evaluate a single 2-run pure hyperclause over two halted runs at exact tapes `t1, t2`
    and arbitrary Zkr hardware entropy tapes `(hwEnt1, hwOpst1)` and `(hwEnt2, hwOpst2)`. -/
private def v3PureHyperClauseHolds (d : V3PureSpec) (words : List InstWord)
    (hc : V3HyperClause) (t1 t2 : Option EntropyTape) : Prop :=
  ∀ (hwEnt1 hwEnt2 : Nat → Word) (hwOpst1 hwOpst2 : Nat → SeedOpst)
    (in1 in2 : List V3Val) (steps1 steps2 : Nat)
    (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List V3Val),
    v3PureDomain d in1 →
    v3PureDomain d in2 →
    stepNWithObs steps1 (initV3PureState d words in1 t1 hwEnt1 hwOpst1) = some (s1', tr1) →
    stepNWithObs steps2 (initV3PureState d words in2 t2 hwEnt2 hwOpst2) = some (s2', tr2) →
    s1'.pc = HALT_ADDR →
    s2'.pc = HALT_ADDR →
    decodeV3PureOut d s1' = some out1 →
    decodeV3PureOut d s2' = some out2 →
    let named1 := d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                  v3EntropyBindings d.entropies t1
    let named2 := d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                  v3EntropyBindings d.entropies t2
    let paramBs := evalV3Params d.structs d.enums d.defs d.params
    let envH : V3Env :=
      { vars    := v3HyperRunBindings hc.run1 (projectPublicDecls d.structs d.enums d.inputs in1) []
                     (projectPublicDecls d.structs d.enums d.outputs out1) named1 tr1 s1'.cost
                     [] (v3EntropyExogenousVal d.entropies t1) ++
                   v3HyperRunBindings hc.run2 (projectPublicDecls d.structs d.enums d.inputs in2) []
                     (projectPublicDecls d.structs d.enums d.outputs out2) named2 tr2 s2'.cost
                     [] (v3EntropyExogenousVal d.entropies t2) ++
                   paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums }
    evalV3Pred envH hc.body

/-- Additive 2-run secrecy/hyperproperty obligation for `V3PureSpec`, strictly aligned on
    `tape := if d.entropies.isEmpty then none else some tape` with functional correctness
    and universally quantified over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def v3PureHyperObligation (d : V3PureSpec) (words : List InstWord) : Prop :=
  (if !v3PureHasSecret d then True
   else if d.entropies.isEmpty then
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
       ConstantTimeNI
         (fun in1 in2 =>
           v3PureDomain d in1 ∧ v3PureDomain d in2 ∧
           projectPublicDecls d.structs d.enums d.inputs in1 =
             projectPublicDecls d.structs d.enums d.inputs in2)
         (Rv64RunOutcome
           (fun inp => initV3PureState d words inp none hwEnt hwOpst)
           HALT_ADDR
           (fun s' => (decodeV3PureOut d s').map (projectPublicDecls d.structs d.enums d.outputs)))
   else
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (tape : EntropyTape),
       ConstantTimeNI
         (fun in1 in2 =>
           v3PureDomain d in1 ∧ v3PureDomain d in2 ∧
           projectPublicDecls d.structs d.enums d.inputs in1 =
             projectPublicDecls d.structs d.enums d.inputs in2)
         (Rv64RunOutcome
           (fun inp => initV3PureState d words inp (some tape) hwEnt hwOpst)
           HALT_ADDR
           (fun s' => (decodeV3PureOut d s').map (projectPublicDecls d.structs d.enums d.outputs)))) ∧
  ∀ hc ∈ d.hypers,
    if d.entropies.isEmpty then
      v3PureHyperClauseHolds d words hc none none
    else
      ∀ tape1 tape2 : EntropyTape,
        v3PureHyperClauseHolds d words hc (some tape1) (some tape2)

/-- Initial raw RV64IM state for self-stabilization recovery steps (`ramEnd := V3_RAM_END`,
    explicit Zkr hardware entropy tapes, and `ENTROPY_BASE` overlay when `d.entropies ≠ []`). -/
def initV3RecoverState (d : V3MachineSpec) (words : List InstWord) (ws : List Word)
    (recoverCmd : Word) (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let baseSt := { initMachineState words ws recoverCmd 0#64 0#64 0#64 hwEnt hwOpst with
                  ramEnd := V3_RAM_END }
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

/-- Additive self-stabilization (`recover within K steps`) obligation for `V3MachineSpec`:
    - ALWAYS requires `∃ h ∈ d.handlers, recoverCmd = BitVec.ofNat 64 h.cmdId` (even when `viaHandler = none`),
      eliminating arbitrary backdoor `recoverCmd` commands!
    - Supports variable-length states via prefix decoding with canonical zero-padded remainder.
    - Grounded directly in `Wrela.Core.RelationsAndOwnership.SelfStabilizing` and RV64IM `stepN`,
      universally quantified over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
def v3MachineRecoverObligation (d : V3MachineSpec) (words : List InstWord) (cb : CostBound) : Prop :=
  ∀ rc ∈ d.recovers,
    ∃ (recoverCmd : Word) (stepFn : List Word → List Word),
      (match rc.viaHandler with
       | some hName => ∃ h ∈ d.handlers, h.name = hName ∧ recoverCmd = BitVec.ofNat 64 h.cmdId
       | none       => ∃ h ∈ d.handlers, recoverCmd = BitVec.ofNat 64 h.cmdId) ∧
      Wrela.Core.RelationsAndOwnership.SelfStabilizing rc.steps
        (fun ws => ws.length = v3MachineStateWordLen d →
          ∃ st rem,
            decodeV3State d.structs d.enums d.states ws = some (st, rem) ∧
            rem.all (· == 0#64) = true ∧
            v3MachineDomain d st)
        stepFn ∧
      (∀ ws : List Word, ws.length = v3MachineStateWordLen d →
        (stepFn ws).length = v3MachineStateWordLen d) ∧
      ∀ (ws : List Word) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
        ws.length = v3MachineStateWordLen d →
        if d.entropies.isEmpty then
          ∃ steps s',
            stepN steps (initV3RecoverState d words ws recoverCmd none hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
            readOutWords s'.mem (v3MachineStateWordLen d) = stepFn ws
        else
          ∀ tape : EntropyTape,
            ∃ steps s',
              stepN steps (initV3RecoverState d words ws recoverCmd (some tape) hwEnt hwOpst) = some s' ∧
              s'.pc = HALT_ADDR ∧
              s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
              readOutWords s'.mem (v3MachineStateWordLen d) = stepFn ws

/-- Predicate determining when an external port `ep` is triggered by a machine transition:
    handles outbound `ep.effects`, inbound `ep.events` (both exact name and `on_<event>`),
    and machine-level `assume` ports (`effects = [] ∧ events = [] ∧ assumptions ≠ []`). -/
def v3ExternPortTriggered (d : V3MachineSpec) (ep : V3ExternPort) (cmd : Word)
    (out : V3MachineOut) : Prop :=
  if ep.effects.isEmpty && ep.events.isEmpty then
    out.status = 0#64
  else
    (∃ eff ∈ out.effects, eff.name ∈ ep.effects) ∨
    (∃ h, lookupV3Handler d.handlers cmd.toNat = some h ∧
      (h.name ∈ ep.events ∨ ep.events.any (fun ev => h.name == "on_" ++ ev)))

/-- Additive external service port obligation (`externPorts`) enforcing assumption satisfaction,
    post-state domain preservation, and redelivery safety/idempotence on every port effect, event,
    or machine-level assumption clause (aligned with `d.entropies`). -/
def v3MachineExternObligation (d : V3MachineSpec) : Prop :=
  ∀ ep ∈ d.externPorts,
    (ep.effects ≠ [] ∨ ep.events ≠ [] ∨ ep.assumptions ≠ []) ∧
    if d.entropies.isEmpty then
      ∀ (st : List V3Val) (cmd : Word) (args : List V3Val) (out : V3MachineOut),
        v3MachineDomain d st →
        v3CmdArgsValid d cmd args →
        denoteV3MachineValid d st cmd args out none →
        v3ExternPortTriggered d ep cmd out →
        v3MachineDomain d out.postState ∧
        (∀ p ∈ ep.assumptions, evalV3Pred (v3MachineStateEnv d out.postState out.effects none) p) ∧
        ∀ out2 : V3MachineOut,
          denoteV3MachineValid d out.postState cmd args out2 none →
          v3MachineDomain d out2.postState ∧
          (∀ p ∈ ep.assumptions,
            evalV3Pred (v3MachineStateEnv d out2.postState (out.effects ++ out2.effects) none) p)
    else
      ∀ (tape : EntropyTape) (st : List V3Val) (cmd : Word) (args : List V3Val) (out : V3MachineOut),
        v3MachineDomain d st →
        v3CmdArgsValid d cmd args →
        denoteV3MachineValid d st cmd args out (some tape) →
        v3ExternPortTriggered d ep cmd out →
        v3MachineDomain d out.postState ∧
        (∀ p ∈ ep.assumptions, evalV3Pred (v3MachineStateEnv d out.postState out.effects (some tape)) p) ∧
        ∀ (tape2 : EntropyTape) (out2 : V3MachineOut),
          denoteV3MachineValid d out.postState cmd args out2 (some tape2) →
          v3MachineDomain d out2.postState ∧
          (∀ p ∈ ep.assumptions,
            evalV3Pred (v3MachineStateEnv d out2.postState (out.effects ++ out2.effects) (some tape2)) p)

/-! ### Stream, Relate, Protocol, Compose, and CRN Domain & Step Relations -/

/-- Split leading `.req` clauses from a stream `chunkStmts` block so they lift cleanly into
    input admissibility (`v3StreamInputsAdmissible`). -/
def v3StreamSplitLeadingReqs : List V3Stmt → List V3Expr × List V3Stmt
  | .req cond :: rest =>
    let (reqs, rem) := v3StreamSplitLeadingReqs rest
    (cond :: reqs, rem)
  | stmts => ([], stmts)

/-- Extract top-level declarative `.ens` clauses from a stream chunk body. -/
def v3StreamTopEns : List V3Stmt → List V3Expr
  | [] => []
  | .ens c :: rest => c :: v3StreamTopEns rest
  | _ :: rest      => v3StreamTopEns rest

/-- Filter out top-level declarative `.ens` clauses to obtain the imperative chunk statements
    executed starting from pre-state `st`. -/
def v3StreamImperativeStmts : List V3Stmt → List V3Stmt
  | [] => []
  | .ens _ :: rest => v3StreamImperativeStmts rest
  | s :: rest      => s :: v3StreamImperativeStmts rest

/-- Build state-only evaluation environment for a `V3StreamSpec`. -/
def v3StreamStateEnv (d : V3StreamSpec) (st : List V3Val)
    (tape : Option EntropyTape := none) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let entBs := v3EntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  { locals  := []
    vars    := stBs ++ entBs ++ paramBs
    oldVars := stBs ++ entBs ++ paramBs
    defs    := d.defs
    structs := d.structs
    enums   := d.enums }

/-- Canonical initial state of a `V3StreamSpec`. -/
def v3StreamInitState (d : V3StreamSpec) : Option (List V3Val) :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let env0 : V3Env := { vars := paramBs, oldVars := paramBs, defs := d.defs,
                        structs := d.structs, enums := d.enums }
  let rec go : List V3StateDecl → Option (List V3Val)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceV3ValToType d.structs d.enums V3_TYPE_FUEL (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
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

/-- Admissible input chunk for a `V3StreamSpec` at pre-state `st`:
    enforces both top-level `d.requires` AND leading `.req` clauses of `d.chunkStmts`
    (making `dbsp_running_sum.wrela` and all guarded stream chunks genuinely satisfiable!). -/
def v3StreamInputsAdmissible (d : V3StreamSpec) (st inp : List V3Val)
    (tape : Option EntropyTape := none) : Prop :=
  v3DeclsMatchVals d.structs d.enums d.inputs inp ∧
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let entBs := v3EntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
  let envReq : V3Env := { locals  := inBs
                          vars    := stBs ++ entBs ++ paramBs
                          oldVars := stBs ++ entBs ++ paramBs
                          defs    := d.defs, structs := d.structs, enums := d.enums }
  (∀ req ∈ d.requires, evalV3Pred envReq req) ∧
  (∀ req ∈ (v3StreamSplitLeadingReqs d.chunkStmts).1, evalV3Pred envReq req)

/-- Check that imperative final state `envFinal.vars` matches `st'` on every imperatively assigned
    state variable (and on ALL state variables when no declarative `.ens` clauses appear). -/
private def v3StreamPostStateMatches (d : V3StreamSpec) (assigned : List String)
    (hasDeclEns : Bool) (finalVars : List (String × V3Val)) (st' : List V3Val) : Prop :=
  let rec go : List V3StateDecl → List V3Val → Prop
    | [], [] => True
    | sd :: restD, v' :: restV =>
      ((!hasDeclEns || sd.name ∈ assigned) →
        match lookupStr finalVars sd.name with
        | some v => coerceV3ValToType d.structs d.enums V3_TYPE_FUEL v sd.ty = v'
        | none   => False) ∧
      go restD restV
    | _, _ => False
  go d.states st'

/-- Check that a stream `.replyOk repVal` matches the stream's output vector `out`. -/
private def v3StreamReplyMatches (d : V3StreamSpec) (repVal : V3Val) (out : List V3Val) : Prop :=
  match d.outputs, out with
  | [oDecl], [oVal] =>
    coerceV3ValToType d.structs d.enums V3_TYPE_FUEL repVal oDecl.ty = oVal
  | [], [] => repVal = .unit
  | _, _ => repVal = .arr out

/-- Check emitted stream chunk effects against raw RV64IM `EffectRecord`s when `em ≠ []`. -/
private def v3StreamEmittedMatches
    (em : List V3EffectEvent) (recs : List EffectRecord) : Prop :=
  if em.isEmpty then True
  else
    em.length = recs.length ∧
    ∀ (i : Nat) (he : i < em.length) (hr : i < recs.length),
      let ev := em[i]'he
      let effRec := recs[i]'hr
      effRec.tag = BitVec.ofNat 64 ev.tag ∧
      ev.args.length ≤ 3 ∧
      (let wArgs := ev.args.map (fun a => match a with
        | .u64 w => w
        | .i64 n => I64.ofSignedInt n
        | .u8 b  => BitVec.ofNat 64 b
        | .bool b => if b then 1#64 else 0#64
        | .fixed _ r => I64.ofSignedInt r
        | _ => 0#64)
       effRec.arg0 = wArgs.getD 0 0#64 ∧
       effRec.arg1 = wArgs.getD 1 0#64 ∧
       effRec.arg2 = wArgs.getD 2 0#64)

/-- Chunk transition validity relation for `V3StreamSpec`:
    - Executes imperative `chunkStmts` starting from **pre-state `st`** (NOT post-state `st'`!).
    - Checks declarative `.ens` clauses (and `d.ensures`) against post-state `st'` and `old(...) = st`.
    - Equates `.replyOk` value directly to `out` (blocking arbitrary bogus outputs!).
    - Verifies emitted effects when `chunkStmts` executes `.emitEff`. -/
def v3StreamStepValid (d : V3StreamSpec) (st inp st' out : List V3Val)
    (tape : Option EntropyTape := none)
    (emittedRecs : List EffectRecord := []) : Prop :=
  v3StatesMatchVals d.structs d.enums d.states st' ∧
  v3DeclsMatchVals d.structs d.enums d.outputs out ∧
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let entBs := v3EntropyBindings d.entropies tape
  let oldStBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let newStBs := d.states.zipWith (fun sd v => (sd.name, v)) st'
  let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
  let outBs := d.outputs.zipWith (fun p v => (p.name, v)) out
  let envPostBase : V3Env :=
    { locals  := outBs ++ inBs
      vars    := newStBs ++ entBs ++ paramBs
      oldVars := oldStBs ++ entBs ++ paramBs
      defs    := d.defs, structs := d.structs, enums := d.enums }
  let bodyStmts := (v3StreamSplitLeadingReqs d.chunkStmts).2
  let declEns := v3StreamTopEns bodyStmts
  let impStmts := v3StreamImperativeStmts bodyStmts
  let assigned := v3StmtsAssignedVars impStmts
  (∀ ens ∈ d.ensures, evalV3Pred envPostBase ens) ∧
  (bodyStmts = [] ∨
    let envPre : V3Env :=
      { locals  := outBs ++ inBs
        vars    := oldStBs ++ entBs ++ paramBs
        oldVars := oldStBs ++ entBs ++ paramBs
        defs    := d.defs, structs := d.structs, enums := d.enums }
    ∃ res : V3StmtResult,
      ExecV3Stmts envPre impStmts res ∧
      match res with
      | .ok envFinal repVal em _ _ =>
        let envPost := { envFinal with
          vars    := newStBs ++ entBs ++ paramBs
          oldVars := oldStBs ++ entBs ++ paramBs }
        (∀ ens ∈ declEns, evalV3Pred envPost ens) ∧
        v3StreamPostStateMatches d assigned (!declEns.isEmpty) envFinal.vars st' ∧
        v3StreamReplyMatches d repVal out ∧
        v3StreamEmittedMatches em emittedRecs
      | .cont envFinal em _ _ =>
        let envPost := { envFinal with
          vars    := newStBs ++ entBs ++ paramBs
          oldVars := oldStBs ++ entBs ++ paramBs }
        (∀ ens ∈ declEns, evalV3Pred envPost ens) ∧
        v3StreamPostStateMatches d assigned (!declEns.isEmpty) envFinal.vars st' ∧
        v3StreamEmittedMatches em emittedRecs
      | .reject _ _ => False)

/-- Inductive reachability from `v3StreamInitState d` via valid admissible chunk transitions
    (aligned with `d.entropies`). -/
inductive ReachableStreamFromInitV3 (d : V3StreamSpec) : List V3Val → Prop where
  | init {st0 : List V3Val}
      (hinit : v3StreamInitState d = some st0)
      (hdom : v3StreamDomain d st0) :
      ReachableStreamFromInitV3 d st0
  | step {st st' inp out : List V3Val} {tape : Option EntropyTape}
      (htape : d.entropies.isEmpty = tape.isNone)
      (hreach : ReachableStreamFromInitV3 d st)
      (hadm : v3StreamInputsAdmissible d st inp tape)
      (hstep : v3StreamStepValid d st inp st' out tape)
      (hdom' : v3StreamDomain d st') :
      ReachableStreamFromInitV3 d st'

/-- Helper: evaluate a single 2-run stream hyperclause over two halted chunk runs at exact tapes `t1, t2`
    and arbitrary Zkr hardware entropy tapes `(hwEnt1, hwOpst1)` and `(hwEnt2, hwOpst2)`. -/
private def v3StreamHyperClauseHolds (d : V3StreamSpec) (words : List InstWord)
    (hc : V3HyperClause) (t1 t2 : Option EntropyTape) : Prop :=
  ∀ (hwEnt1 hwEnt2 : Nat → Word) (hwOpst1 hwOpst2 : Nat → SeedOpst)
    (st1 inp1 st2 inp2 st1' out1 st2' out2 : List V3Val)
    (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
    v3StreamDomain d st1 →
    v3StreamDomain d st2 →
    v3StreamInputsAdmissible d st1 inp1 t1 →
    v3StreamInputsAdmissible d st2 inp2 t2 →
    stepNWithObs steps1 (initV3StreamState d words st1 inp1 t1 hwEnt1 hwOpst1) = some (s1', tr1) →
    stepNWithObs steps2 (initV3StreamState d words st2 inp2 t2 hwEnt2 hwOpst2) = some (s2', tr2) →
    s1'.pc = HALT_ADDR →
    s2'.pc = HALT_ADDR →
    decodeV3StreamOut d s1' = some (st1', out1) →
    decodeV3StreamOut d s2' = some (st2', out2) →
    let pubSt1 := projectPublicState d.structs d.enums d.states st1
    let pubSt2 := projectPublicState d.structs d.enums d.states st2
    let pubIn1 := pubSt1 ++ projectPublicDecls d.structs d.enums d.inputs inp1
    let pubIn2 := pubSt2 ++ projectPublicDecls d.structs d.enums d.inputs inp2
    let pubOut1 := projectPublicState d.structs d.enums d.states st1' ++
                   projectPublicDecls d.structs d.enums d.outputs out1
    let pubOut2 := projectPublicState d.structs d.enums d.states st2' ++
                   projectPublicDecls d.structs d.enums d.outputs out2
    let named1 := d.states.zipWith (fun sd v => (sd.name, v)) st1 ++
                  d.inputs.zipWith (fun p v => (p.name, v)) inp1 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                  v3EntropyBindings d.entropies t1
    let named2 := d.states.zipWith (fun sd v => (sd.name, v)) st2 ++
                  d.inputs.zipWith (fun p v => (p.name, v)) inp2 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                  v3EntropyBindings d.entropies t2
    let paramBs := evalV3Params d.structs d.enums d.defs d.params
    let envH : V3Env :=
      { vars    := v3HyperRunBindings hc.run1 pubIn1 [] pubOut1 named1 tr1 s1'.cost
                     pubSt1 (v3EntropyExogenousVal d.entropies t1) ++
                   v3HyperRunBindings hc.run2 pubIn2 [] pubOut2 named2 tr2 s2'.cost
                     pubSt2 (v3EntropyExogenousVal d.entropies t2) ++
                   paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums }
    evalV3Pred envH hc.body

/-- Additive 2-run secrecy & hyperproperty obligation for `V3StreamSpec`:
    universally quantifies over all Zkr hardware entropy tapes `(hwEnt, hwOpst)` (closing C-1),
    quantifies over `tape` matching functional correctness, AND evaluates EVERY `hc ∈ d.hypers`
    across all halted chunk runs! -/
def v3StreamHyperObligation (d : V3StreamSpec) (words : List InstWord) : Prop :=
  (if !v3StreamHasSecret d && d.hypers.isEmpty then True
   else if d.entropies.isEmpty then
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
       ConstantTimeNI
         (fun (p1 p2 : List V3Val × List V3Val) =>
           v3StreamDomain d p1.1 ∧ v3StreamDomain d p2.1 ∧
           v3StreamInputsAdmissible d p1.1 p1.2 none ∧ v3StreamInputsAdmissible d p2.1 p2.2 none ∧
           projectPublicState d.structs d.enums d.states p1.1 =
             projectPublicState d.structs d.enums d.states p2.1 ∧
           projectPublicDecls d.structs d.enums d.inputs p1.2 =
             projectPublicDecls d.structs d.enums d.inputs p2.2)
         (Rv64RunOutcome
           (fun p => initV3StreamState d words p.1 p.2 none hwEnt hwOpst)
           HALT_ADDR
           (fun s' => (decodeV3StreamOut d s').map (fun q =>
             (projectPublicState d.structs d.enums d.states q.1,
              projectPublicDecls d.structs d.enums d.outputs q.2))))
   else
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (tape : EntropyTape),
       ConstantTimeNI
         (fun (p1 p2 : List V3Val × List V3Val) =>
           v3StreamDomain d p1.1 ∧ v3StreamDomain d p2.1 ∧
           v3StreamInputsAdmissible d p1.1 p1.2 (some tape) ∧
           v3StreamInputsAdmissible d p2.1 p2.2 (some tape) ∧
           projectPublicState d.structs d.enums d.states p1.1 =
             projectPublicState d.structs d.enums d.states p2.1 ∧
           projectPublicDecls d.structs d.enums d.inputs p1.2 =
             projectPublicDecls d.structs d.enums d.inputs p2.2)
         (Rv64RunOutcome
           (fun p => initV3StreamState d words p.1 p.2 (some tape) hwEnt hwOpst)
           HALT_ADDR
           (fun s' => (decodeV3StreamOut d s').map (fun q =>
             (projectPublicState d.structs d.enums d.states q.1,
              projectPublicDecls d.structs d.enums d.outputs q.2))))) ∧
  ∀ hc ∈ d.hypers,
    if d.entropies.isEmpty then
      v3StreamHyperClauseHolds d words hc none none
    else
      ∀ tape1 tape2 : EntropyTape,
        v3StreamHyperClauseHolds d words hc (some tape1) (some tape2)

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

/-- Extract the admissible size range `(lo, hi)` of a `V3Type` for deploy budget checking. -/
def v3TypeSizeRange : V3Type → Nat × Nat
  | .graded _ _ inner => v3TypeSizeRange inner
  | .bytes minLen maxLen => (minLen, maxLen)
  | .array _ minLen maxLen => (minLen, maxLen)
  | _ => (1, 1)

/-- Deterministic bounded RV64IM execution until `HALT_ADDR` (computable, zero `Classical.choice`). -/
def runUntilHaltAux : Nat → MachineState → Option MachineState
  | 0, s => if s.pc == HALT_ADDR then some s else none
  | k + 1, s =>
    if s.pc == HALT_ADDR then some s
    else
      match step s with
      | none => none
      | some s' => runUntilHaltAux k s'

/-- Direct binary-backed forward/inverse function for `V3RelateSpec` derived deterministically
    from executing `words` up to `cb.totalSteps` under Zkr hardware entropy tapes
    `(hwEnt, hwOpst)` and decoding via `decodeV3RelateOut`. -/
def v3RelateRunBin (d : V3RelateSpec) (words : List InstWord) (cb : CostBound)
    (isInverse : Bool) (v : V3Val)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : Option V3Val :=
  let inTy := if isInverse then d.rhs.ty else d.lhs.ty
  if !V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL v inTy then none
  else
    let (_, hiL) := v3TypeSizeRange d.lhs.ty
    let (_, hiR) := v3TypeSizeRange d.rhs.ty
    let maxSteps := cb.totalSteps (max (v3RelateValSize v) (max hiL hiR))
    match runUntilHaltAux maxSteps (initV3RelateState d words isInverse v hwEnt hwOpst) with
    | none => none
    | some s' =>
      match decodeV3RelateOut d isInverse s' with
      | some (0#64, some outVal) => some outVal
      | _ => none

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

/-- Lift a child machine inside `V3ComposeSpec` so it inherits top-level parent `params`,
    `structs`, `enums`, and `defs` whenever its local decls omit them (while preserving child overrides). -/
def v3ComposeChildSpec (d : V3ComposeSpec) (child : V3MachineSpec) : V3MachineSpec :=
  let parentParams := d.params.filter (fun p => !child.params.any (fun cp => cp.name == p.name))
  let parentStructs := d.structs.filter (fun s => !child.structs.any (fun cs => cs.name == s.name))
  let parentEnums := d.enums.filter (fun e => !child.enums.any (fun ce => ce.name == e.name))
  let parentDefs := d.defs.filter (fun f => !child.defs.any (fun cf => cf.name == f.name))
  { child with
    params  := parentParams ++ child.params
    structs := child.structs ++ parentStructs
    enums   := child.enums ++ parentEnums
    defs    := child.defs ++ parentDefs }

/-- Synthesize canonical compose-level exposed effect declarations (unique external tag `k`
    matching 0-indexed position in `d.exposedEffects`). -/
def v3ComposeExposedEffectDecls (d : V3ComposeSpec) : List V3EffectDecl :=
  let rec go : Nat → List (String × String × String) → List V3EffectDecl
    | _, [] => []
    | k, (srcAlias, srcEff, extName) :: rest =>
      let cur := match d.children.find? (fun c => c.1 == srcAlias) with
        | none => []
        | some (_, rawChild) =>
          let child := v3ComposeChildSpec d rawChild
          match child.effects.find? (fun ed => ed.name == srcEff) with
          | none => []
          | some ed => [{ ed with name := extName, tag := k }]
      cur ++ go (k + 1) rest
  go 0 d.exposedEffects

/-- Flattened state list across all children of a `V3ComposeSpec`. -/
def v3ComposeAllStates (d : V3ComposeSpec) : List V3StateDecl :=
  (d.children.map (fun c => c.2.states)).flatten

/-- Canonical initial composite state across all children of a `V3ComposeSpec`
    (with parent declaration inheritance via `v3ComposeChildSpec`). -/
def v3ComposeInitState (d : V3ComposeSpec) : Option (List (List V3Val)) :=
  let rec go : List (String × V3MachineSpec) → Option (List (List V3Val))
    | [] => some []
    | (_, child) :: rest =>
      match v3MachineInitState (v3ComposeChildSpec d child), go rest with
      | some cSt, some rSt => some (cSt :: rSt)
      | _, _               => none
  go d.children

/-- Build evaluation environment for `V3ComposeSpec` invariants and ensures. -/
def v3ComposeEnv (d : V3ComposeSpec) (st : List (List V3Val))
    (traceEffs : List V3EffectEvent := []) : V3Env :=
  let paramBs := evalV3Params d.structs d.enums d.defs d.params
  let childBs := (d.children.zipWith (fun c cSt =>
    let fields := c.2.states.zipWith (fun sd v => (sd.name, v)) cSt
    (c.1, V3Val.structVal c.2.name fields) :: fields) st).flatten
  { locals       := []
    vars         := childBs ++ paramBs
    oldVars      := childBs ++ paramBs
    defs         := d.defs
    structs      := d.structs
    enums        := d.enums
    traceEffects := traceEffs }

/-- Admissible composite state domain for a `V3ComposeSpec` (using `v3ComposeChildSpec`). -/
def v3ComposeDomain (d : V3ComposeSpec) (st : List (List V3Val)) : Prop :=
  d.children ≠ [] ∧
  d.maxHops ≤ MAX_HOPS_LIMIT ∧
  v3ParamsValid d.structs d.enums d.defs d.params ∧
  st.length = d.children.length ∧
  (∀ (i : Nat) (hc : i < d.children.length) (hs : i < st.length),
    v3MachineDomain (v3ComposeChildSpec d (d.children[i]'hc).2) (st[i]'hs)) ∧
  ∀ inv ∈ d.invariants, evalV3Pred (v3ComposeEnv d st) inv

/-- Look up an exposed handler on `V3ComposeSpec` by `cmdId`. -/
def lookupV3ExposedHandler (ehs : List V3ExposedHandler) (cmdId : Nat) : Option V3ExposedHandler :=
  ehs.find? (fun eh => eh.cmdId == cmdId)

/-- Admissible command arguments for a `V3ComposeSpec`. -/
def v3ComposeCmdArgsValid (d : V3ComposeSpec) (cmd : Word) (args : List V3Val) : Prop :=
  match lookupV3ExposedHandler d.exposedHandlers cmd.toNat with
  | some eh => v3DeclsMatchVals d.structs d.enums eh.params args
  | none    => True

/-- Expected reply `okTy` for a `V3ComposeSpec` command (from target child handler). -/
def v3ComposeCmdOkTy (d : V3ComposeSpec) (cmd : Word) : V3Type :=
  match lookupV3ExposedHandler d.exposedHandlers cmd.toNat with
  | none => .unit
  | some eh =>
    match d.children.find? (fun c => c.1 == eh.targetAlias) with
    | none => .unit
    | some (_, child) =>
      match child.handlers.find? (fun h => h.name == eh.targetCmd) with
      | some h => h.okTy
      | none   => .unit

/-- Encode a composite state into flat RV64IM words (concatenation of child states). -/
def encodeV3ComposeState (d : V3ComposeSpec) (st : List (List V3Val)) : List Word :=
  (d.children.zipWith (fun c cSt =>
    let ch := v3ComposeChildSpec d c.2
    encodeV3State ch.structs ch.enums ch.states cSt) st).flatten

/-- Decode a composite state from RV64IM memory starting at `OUT_BASE` (bounded by `V3_OUT_MAX_WORDS`). -/
def decodeV3ComposeStateFromMem (d : V3ComposeSpec) (m : Word → BitVec 8) :
    Option (List (List V3Val) × Nat) :=
  let rec go : List (String × V3MachineSpec) → Nat → Option (List (List V3Val) × Nat)
    | [], off => some ([], off)
    | (_, rawChild) :: rest, off =>
      let child := v3ComposeChildSpec d rawChild
      match decodeV3ValsFromMem child.structs child.enums OUT_BASE m (child.states.map (·.ty))
              off V3_OUT_MAX_WORDS with
      | none => none
      | some (cSt, off') =>
        match go rest off' with
        | none => none
        | some (rSt, fin) => some (cSt :: rSt, fin)
  go d.children 0

/-- Decoded observable result of one `V3ComposeSpec` transition (exact typed `reply` and decoded `effects`). -/
structure V3ComposeOut where
  status    : U64
  reply     : Option V3Val
  postState : List (List V3Val)
  effects   : List V3EffectEvent
  deriving Repr

/-- Strictly fail-closed RV64IM output decoder for `V3ComposeSpec`:
    - Decodes composite `postState` from `OUT_BASE`
    - Decodes `reply` from `x11` (when scalar) or `OUT_BASE + 8 * nextOff` (when non-scalar)
    - Decodes EVERY emitted `EffectRecord` via fail-closed `decodeV3EffectRecord?` against `v3ComposeExposedEffectDecls d`. -/
def decodeV3ComposeOut (d : V3ComposeSpec) (cmd : Word) (s' : MachineState) :
    Option V3ComposeOut :=
  let status := s'.getReg .x10
  let effCount := (s'.getReg .x12).toNat
  if effCount > MAX_EFFECTS then none
  else
    match decodeV3ComposeStateFromMem d s'.mem with
    | none => none
    | some (postSt, nextOff) =>
      match mapOptionM (decodeV3EffectRecord? d.structs d.enums (v3ComposeExposedEffectDecls d))
              (readEffects s'.mem effCount) with
      | none => none
      | some effs =>
        if status == 0#64 then
          let okTy := v3ComposeCmdOkTy d cmd
          let repOpt :=
            if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL okTy then
              (decodeV3Val d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS
                V3_TYPE_FUEL okTy nextOff).map Prod.fst
          match repOpt with
          | none => none
          | some repV =>
            some { status := status, reply := some repV, postState := postSt, effects := effs }
        else if status == 1#64 then
          some { status := status, reply := none, postState := postSt, effects := effs }
        else
          none

theorem decodeV3ComposeOut_effects_length {d : V3ComposeSpec} {cmd : Word}
    {s' : MachineState} {out : V3ComposeOut}
    (h : decodeV3ComposeOut d cmd s' = some out) :
    out.effects.length = (s'.getReg .x12).toNat := by
  unfold decodeV3ComposeOut at h
  dsimp only at h
  split at h
  · cases h
  · cases hst : decodeV3ComposeStateFromMem d s'.mem with
    | none => rw [hst] at h; cases h
    | some p =>
      rw [hst] at h
      dsimp only at h
      cases heff : mapOptionM (decodeV3EffectRecord? d.structs d.enums (v3ComposeExposedEffectDecls d))
          (readEffects s'.mem (s'.getReg .x12).toNat) with
      | none => rw [heff] at h; cases h
      | some effs =>
        rw [heff] at h
        dsimp only at h
        have hlen : effs.length = (s'.getReg .x12).toNat := by
          have hm := mapOptionM_length
            (decodeV3EffectRecord? d.structs d.enums (v3ComposeExposedEffectDecls d)) heff
          simpa [readEffects, readEffectsAt] using hm
        split at h
        · cases hrep : (if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL (v3ComposeCmdOkTy d cmd) then
              (decodeV3Val d.structs d.enums (v3ComposeCmdOkTy d cmd) [s'.getReg .x11]).map Prod.fst
            else
              (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS
                V3_TYPE_FUEL (v3ComposeCmdOkTy d cmd) p.2).map Prod.fst) with
          | none => rw [hrep] at h; cases h
          | some repV =>
            rw [hrep] at h
            simp only [Option.some.injEq] at h
            subst h
            exact hlen
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact hlen
          · cases h

/-- Project routed effect arguments onto a destination handler's parameters using `edge.argMap`
    (or prefix projection when `edge.argMap` is empty, strictly validated by `v3DeclsMatchVals`). -/
private def v3RouteCallArgs (edge : V3RouteEdge) (evArgs : List V3Val) (dstArity : Nat) :
    List V3Val :=
  if edge.argMap.isEmpty then evArgs.take dstArity
  else edge.argMap.map (fun i => evArgs.getD i .err)

/-- Fan-out execution of ALL matching `V3RouteEdge`s for a single emitted event `(srcAlias, ev)`.
    Sets `rejected = true` if ANY routed child rejects (`dstOut.status = 1#64`) for atomic rollback! -/
def RouteV3EdgeFanout (d : V3ComposeSpec) (ev : V3EffectEvent) :
    List V3RouteEdge → List (List V3Val) → List (String × V3EffectEvent) →
    List (List V3Val) → List (String × V3EffectEvent) → Bool → Prop
  | [], st, accPending, stOut, outPending, rejected =>
    stOut = st ∧ outPending = accPending ∧ rejected = false
  | edge :: restEdges, st, accPending, stOut, outPending, rejected =>
    match d.children.findIdx? (fun c => c.1 == edge.dstAlias) with
    | none => False
    | some dstIdx =>
      match d.children[dstIdx]?, st[dstIdx]? with
      | some (_, rawDstMach), some dstSt =>
        let dstMach := v3ComposeChildSpec d rawDstMach
        match dstMach.handlers.find? (fun h => h.name == edge.dstCmd) with
        | none => False
        | some dstH =>
          let callArgs := v3RouteCallArgs edge ev.args dstH.params.length
          v3DeclsMatchVals dstMach.structs dstMach.enums dstH.params callArgs ∧
          ∃ dstOut,
            denoteV3MachineValid dstMach dstSt (BitVec.ofNat 64 dstH.cmdId) callArgs dstOut ∧
            v3MachineDomain dstMach dstOut.postState ∧
            if dstOut.status == 1#64 then
              stOut = st ∧ outPending = [] ∧ rejected = true
            else
              let st' := st.set dstIdx dstOut.postState
              let acc' := accPending ++ dstOut.effects.map (fun e => (edge.dstAlias, e))
              RouteV3EdgeFanout d ev restEdges st' acc' stOut outPending rejected
      | _, _ => False

/-- Look up all exposed external effects matching `(srcAlias, ev.name)` with canonical external tag `k`. -/
private def v3ComposeMatchExposed (d : V3ComposeSpec) (srcAlias : String) (ev : V3EffectEvent) :
    List V3EffectEvent :=
  let rec go : Nat → List (String × String × String) → List V3EffectEvent
    | _, [] => []
    | k, (sa, se, extName) :: rest =>
      let cur := if sa == srcAlias && se == ev.name then
        [{ name := extName, tag := k, args := ev.args }]
      else []
      cur ++ go (k + 1) rest
  go 0 d.exposedEffects

/-- Bounded routed effect propagation (`≤ hops` hops) across `V3ComposeSpec.children`:
    - Fans out across ALL matching edges (`d.routes.filter`, NOT just `find?`!).
    - Tracks `rejected : Bool` and aborts atomically if ANY routed child returns `status = 1#64`!
    - Preserves exact external `(name, tag, args)` for every exposed effect! -/
def RouteV3Effects (d : V3ComposeSpec) :
    Nat → List (List V3Val) → List (String × V3EffectEvent) →
    List (List V3Val) → List V3EffectEvent → Bool → Prop
  | _, st, [], stFin, expEffs, rejected =>
    stFin = st ∧ expEffs = [] ∧ rejected = false
  | 0, _, _ :: _, _, _, _ => False
  | hops + 1, st, (srcAlias, ev) :: pending, stFin, expEffs, rejected =>
    let exposed := v3ComposeMatchExposed d srcAlias ev
    let matching := d.routes.filter (fun r => r.srcAlias == srcAlias && r.srcEff == ev.name)
    ∃ stMid fanPending fanRej,
      RouteV3EdgeFanout d ev matching st [] stMid fanPending fanRej ∧
      if fanRej then
        stFin = st ∧ expEffs = [] ∧ rejected = true
      else
        ∃ restExp,
          RouteV3Effects d hops stMid (pending ++ fanPending) stFin restExp rejected ∧
          expEffs = if rejected then [] else exposed ++ restExp

/-- Single-step composite transition validity relation for a `V3ComposeSpec`:
    - Strictly constrains `out.reply = targetOut.reply` (never unconstrained!).
    - Enforces EXACT per-record equality `out.effects = expEffs` (name, tag, AND decoded args!).
    - Rejects atomically (`status = 1#64, reply = none, postState = st, effects = []`) whenever
      the target child OR ANY routed fan-out child rejects! -/
def denoteV3ComposeValid (d : V3ComposeSpec) (st : List (List V3Val)) (cmd : Word)
    (args : List V3Val) (out : V3ComposeOut) : Prop :=
  match lookupV3ExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
  | some eh =>
    match d.children.findIdx? (fun c => c.1 == eh.targetAlias) with
    | none => False
    | some idx =>
      match d.children[idx]?, st[idx]? with
      | some (_, rawTargetMach), some targetSt =>
        let targetMach := v3ComposeChildSpec d rawTargetMach
        match targetMach.handlers.find? (fun h => h.name == eh.targetCmd) with
        | none => False
        | some targetH =>
          let paramBs := evalV3Params d.structs d.enums d.defs d.params
          let argBs := eh.params.zipWith (fun p v => (p.name, v)) args
          let envArg : V3Env := { locals := argBs, vars := paramBs, defs := d.defs,
                                  structs := d.structs, enums := d.enums }
          let callArgs :=
            if eh.argExprs.isEmpty then args
            else eh.argExprs.map (evalV3Expr V3_EVAL_FUEL envArg)
          (∀ a ∈ callArgs, a ≠ .err) ∧
          v3DeclsMatchVals targetMach.structs targetMach.enums targetH.params callArgs ∧
          ∃ targetOut,
            denoteV3MachineValid targetMach targetSt (BitVec.ofNat 64 targetH.cmdId) callArgs targetOut ∧
            v3MachineDomain targetMach targetOut.postState ∧
            if targetOut.status == 1#64 then
              out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
            else
              let st1 := st.set idx targetOut.postState
              ∃ stFin expEffs routeRej,
                RouteV3Effects d d.maxHops st1
                  (targetOut.effects.map (fun e => (eh.targetAlias, e)))
                  stFin expEffs routeRej ∧
                if routeRej then
                  out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
                else
                  out.status = 0#64 ∧
                  out.reply = targetOut.reply ∧
                  out.postState = stFin ∧
                  out.effects = expEffs ∧
                  (∀ ens ∈ d.ensures, evalV3Pred (v3ComposeEnv d out.postState out.effects) ens)
      | _, _ => False

/-- Inductive reachability from `v3ComposeInitState d` via valid accepting composite transitions. -/
inductive ReachableComposeFromInitV3 (d : V3ComposeSpec) : List (List V3Val) → Prop where
  | init {st0 : List (List V3Val)}
      (hinit : v3ComposeInitState d = some st0)
      (hdom : v3ComposeDomain d st0) :
      ReachableComposeFromInitV3 d st0
  | step {st st' : List (List V3Val)} {cmd : Word} {args : List V3Val} {out : V3ComposeOut}
      (hreach : ReachableComposeFromInitV3 d st)
      (hargs : v3ComposeCmdArgsValid d cmd args)
      (hval : denoteV3ComposeValid d st cmd args out)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : v3ComposeDomain d st') :
      ReachableComposeFromInitV3 d st'

/-- Canonical state size for `V3ComposeSpec` (using `v3ComposeChildSpec`). -/
def v3ComposeStateSize (d : V3ComposeSpec) : Nat :=
  max 1 (d.children.map (fun c => v3MachineStateWordLen (v3ComposeChildSpec d c.2))).sum

/-- Species names of a `V3CrnSpec` (from its primary species enum). -/
def v3CrnSpeciesNames (d : V3CrnSpec) : List String :=
  match d.enums.head? with
  | some ed => ed.variants.map Prod.fst
  | none    => []

/-- Check that every rule in `d.rules` has positive rational rate AND valid declared species names. -/
def v3CrnRulesWellFormed (d : V3CrnSpec) : Prop :=
  let species := v3CrnSpeciesNames d
  ∀ r ∈ d.rules,
    0 < r.rateNum ∧ 0 < r.rateDen ∧
    (species ≠ [] →
      (∀ s ∈ r.reactants, s ∈ species) ∧ (∀ s ∈ r.products, s ∈ species))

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
        | some e => coerceV3ValToType d.structs d.enums V3_TYPE_FUEL (evalV3Expr V3_EVAL_FUEL env0 e) sd.ty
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

/-- Admissible state domain for a `V3CrnSpec`: positive CRN rates, valid species, populations, & invariants. -/
def v3CrnDomain (d : V3CrnSpec) (st : List V3Val) : Prop :=
  d.populations ≠ [] ∧
  d.rules ≠ [] ∧
  v3CrnRulesWellFormed d ∧
  v3MachineDomain d.toMachineView st

/-- Detect whether a `V3Expr` calls `bag_from_counts` (identifying explicit population seeding handlers). -/
private def v3ExprUsesBagSeed : V3Expr → Bool
  | .call "bag_from_counts" _ => true
  | .call _ args => v3ExprListUsesBagSeed args
  | .old e => v3ExprUsesBagSeed e
  | .unOp _ e => v3ExprUsesBagSeed e
  | .binOp _ l r => v3ExprUsesBagSeed l || v3ExprUsesBagSeed r
  | .ite c t f => v3ExprUsesBagSeed c || v3ExprUsesBagSeed t || v3ExprUsesBagSeed f
  | .letIn _ v b => v3ExprUsesBagSeed v || v3ExprUsesBagSeed b
  | _ => false
where
  v3ExprListUsesBagSeed : List V3Expr → Bool
    | [] => false
    | x :: xs => v3ExprUsesBagSeed x || v3ExprListUsesBagSeed xs

private def v3StmtsUsesBagSeed : List V3Stmt → Bool
  | [] => false
  | .nextAssign _ val :: rest => v3ExprUsesBagSeed val || v3StmtsUsesBagSeed rest
  | .letBind _ val :: rest => v3ExprUsesBagSeed val || v3StmtsUsesBagSeed rest
  | .ifElse _ t e :: rest => v3StmtsUsesBagSeed t || v3StmtsUsesBagSeed e || v3StmtsUsesBagSeed rest
  | _ :: rest => v3StmtsUsesBagSeed rest

/-- Validate that every population bag transition `(st[pi] → postSt[pi])` of a non-seeding CRN
    handler is either unchanged OR the exact result of firing a declared CRN rule `r ∈ d.rules`
    via `Wrela.Semantics.PopulationCrn.applyRule r.toPopRule`! -/
def v3CrnPopTransitionValid (d : V3CrnSpec) (st postSt : List V3Val) : Prop :=
  let species := v3CrnSpeciesNames d
  species ≠ [] →
  ∀ (pi : Nat), pi < d.populations.length →
    match st[pi]?, postSt[pi]? with
    | some v1, some v2 =>
      v2 = v1 ∨
      ∃ (r : V3CrnRule) (b1 b2 : Wrela.Semantics.PopulationCrn.Bag String),
        r ∈ d.rules ∧
        v3BagValToPopBag species v1 = some b1 ∧
        v3BagValToPopBag species v2 = some b2 ∧
        Wrela.Semantics.PopulationCrn.applyRule r.toPopRule b1 = some b2
    | _, _ => False

/-- Single-step transition validity for a `V3CrnSpec`:
    binds `crnRules := d.rules` (enabling `crn_step`), enforces `d.ensures`, AND validates
    population bag transitions directly against `d.rules` via `PopulationCrn.applyRule`! -/
def denoteV3CrnValid (d : V3CrnSpec) (st : List V3Val) (cmd : Word)
    (args : List V3Val) (out : V3MachineOut) : Prop :=
  denoteV3MachineValid d.toMachineView st cmd args out none d.rules ∧
  (out.status = 0#64 →
    (∀ ens ∈ d.ensures, evalV3Pred (v3MachineStateEnv d.toMachineView out.postState [] none d.rules) ens) ∧
    (match lookupV3Handler d.handlers cmd.toNat with
     | some h => if v3StmtsUsesBagSeed h.stmts then True else v3CrnPopTransitionValid d st out.postState
     | none   => True))

/-- Inductive reachability from `v3CrnInitState d` via valid accepting CRN transitions. -/
inductive ReachableCrnFromInitV3 (d : V3CrnSpec) : List V3Val → Prop where
  | init {st0 : List V3Val}
      (hinit : v3CrnInitState d = some st0)
      (hdom : v3CrnDomain d st0) :
      ReachableCrnFromInitV3 d st0
  | step {st st' : List V3Val} {cmd : Word} {args : List V3Val} {out : V3MachineOut}
      (hreach : ReachableCrnFromInitV3 d st)
      (hargs : v3CmdArgsValid d.toMachineView cmd args)
      (hval : denoteV3CrnValid d st cmd args out)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : v3CrnDomain d st') :
      ReachableCrnFromInitV3 d st'

/-- Canonical state size for `V3CrnSpec`. -/
def v3CrnStateSize (d : V3CrnSpec) : Nat :=
  v3MachineStateSize d.toMachineView

/-! ============================================================================
    Section 6: Top-Level Constitutional Predicates
    (`TotalCorrectV3Spec`, `WithinBudgetV3Spec`, `NonVacuousV3`, `SpecImpossibleV3`)
    ============================================================================ -/

/-- Initial RV64IM machine state for a `V3ComposeSpec` step, setting `ramEnd := V3_RAM_END`
    (`0x40030000`) and threading explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initV3ComposeState (d : V3ComposeSpec) (words : List InstWord)
    (st : List (List V3Val)) (cmd : Word) (args : List V3Val)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let ehParams := (lookupV3ExposedHandler d.exposedHandlers cmd.toNat).map (·.params) |>.getD []
  let (a0, a1, a2, extraWords) := encodeV3HandlerArgs d.structs d.enums ehParams args
  { initMachineState words (encodeV3ComposeState d st ++ extraWords) cmd a0 a1 a2 hwEnt hwOpst with
    ramEnd := V3_RAM_END }

/-- Behavioral total correctness obligation for a `V3MachineSpec`:
    enforces hyperproperties & DeclassifyingNI (aligned on `tape`), backdoor-free self-stabilization,
    external port contracts, multi-step trace invariance (`happens_before`), and per-step RV64IM
    execution universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def TotalCorrectV3Machine (d : V3MachineSpec) (words : List InstWord) (cb : CostBound) : Prop :=
  cb.valid ∧
  words.length ≤ MAX_CODE_WORDS ∧
  v3MachineHyperObligation d words ∧
  v3MachineRecoverObligation d words cb ∧
  v3MachineExternObligation d ∧
  (∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst)
     (st : List V3Val) (tr : List V3EffectEvent) (cmd : Word) (args : List V3Val)
     (steps : Nat) (s' : MachineState) (out : V3MachineOut),
    ReachableTraceFromInitV3 d st tr →
    v3CmdArgsValid d cmd args →
    if d.entropies.isEmpty then
      stepN steps (initV3MachineState d words st cmd args none hwEnt hwOpst) = some s' →
      s'.pc = HALT_ADDR →
      decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out →
      v3MachineDomainTrace d out.postState (tr ++ out.effects)
    else
      ∀ tape : EntropyTape,
        stepN steps (initV3MachineState d words st cmd args (some tape) hwEnt hwOpst) = some s' →
        s'.pc = HALT_ADDR →
        decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out →
        v3MachineDomainTrace d out.postState (tr ++ out.effects)) ∧
  (∀ (st : List V3Val) (cmd : Word) (args : List V3Val)
     (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    v3MachineDomain d st →
    v3CmdArgsValid d cmd args →
    if d.entropies.isEmpty then
      ∃ steps s' out,
        stepN steps (initV3MachineState d words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out ∧
        v3MachineDomain d out.postState ∧
        denoteV3MachineValid d st cmd args out none
    else
      ∀ tape : EntropyTape,
        ∃ steps s' out,
          stepN steps (initV3MachineState d words st cmd args (some tape) hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
          (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
          decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out ∧
          v3MachineDomain d out.postState ∧
          denoteV3MachineValid d st cmd args out (some tape))

/-- Unified behavioral total correctness obligation (`BehaviorId` layer) across ALL
    v3, v4, and v5+ specification kinds (`pure`, `machine`, `stream`, `relate`, `protocol`,
    `compose`, `crn`), strictly grounded in deterministic RV64IM execution (`stepN` & `stepNWithObs`),
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)` (closing C-1),
    with extended `V3_RAM_END` (`0x40030000`) frames (closing H-1) and ZERO deploy-only bounds! -/
def TotalCorrectV3Spec (spec : V3Spec) (words : List InstWord) (cb : CostBound) : Prop :=
  match spec with
  | .pure d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    v3PureHyperObligation d words ∧
    (∀ (inp : List V3Val) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3PureDomain d inp →
      (v3PureEncodeInputs d inp).1.length ≤ V3_IN_MAX_WORDS ∧
      (v3PureEncodeInputs d inp).2.length ≤ 5 ∧
      if d.entropies.isEmpty then
        ∃ steps s' out,
          stepN steps (initV3PureState d words inp none hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3PureInputSize d inp)) ∧
          decodeV3PureOut d s' = some out ∧
          v3PureSpecHolds d inp out none
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initV3PureState d words inp (some tape) hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3PureInputSize d inp)) ∧
            decodeV3PureOut d s' = some out ∧
            v3PureSpecHolds d inp out (some tape))
  | .machine d => TotalCorrectV3Machine d words cb
  | .stream d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.productive = true ∧
    (∃ initSt, v3StreamInitState d = some initSt ∧ v3StreamDomain d initSt) ∧
    v3StreamHyperObligation d words ∧
    (∀ (st inp : List V3Val) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3StreamDomain d st →
      if d.entropies.isEmpty then
        v3StreamInputsAdmissible d st inp none →
        ∃ steps s' st' out,
          stepN steps (initV3StreamState d words st inp none hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3StreamInputSize d inp)) ∧
          decodeV3StreamOut d s' = some (st', out) ∧
          v3StreamDomain d st' ∧
          v3StreamStepValid d st inp st' out none
            (if (s'.getReg .x12).toNat ≤ MAX_EFFECTS then readEffects s'.mem (s'.getReg .x12).toNat else [])
      else
        ∀ tape : EntropyTape,
          v3StreamInputsAdmissible d st inp (some tape) →
          ∃ steps s' st' out,
            stepN steps (initV3StreamState d words st inp (some tape) hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3StreamInputSize d inp)) ∧
            decodeV3StreamOut d s' = some (st', out) ∧
            v3StreamDomain d st' ∧
            v3StreamStepValid d st inp st' out (some tape)
              (if (s'.getReg .x12).toNat ≤ MAX_EFFECTS then readEffects s'.mem (s'.getReg .x12).toNat else []))
  | .relate d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    -- 1. Forward & inverse execution on all related pairs across ALL Zkr hardware entropy tapes
    (∀ (a b : V3Val) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3RelateHolds d a b →
      let sz := max (v3RelateValSize a) (v3RelateValSize b)
      (∃ stepsF sF,
        stepN stepsF (initV3RelateState d words false a hwEnt hwOpst) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval sz) ∧
        decodeV3RelateOut d false sF = some (0#64, some b)) ∧
      (∃ stepsI sI,
        stepN stepsI (initV3RelateState d words true b hwEnt hwOpst) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval sz) ∧
        decodeV3RelateOut d true sI = some (0#64, some a))) ∧
    -- 2. Mandatory clean rejection (`status = 1#64`) within `cb` on ALL invalid / non-canonical inputs
    (∀ (a : V3Val) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      V3Val.hasType d.structs d.enums a d.lhs.ty →
      (¬ ∃ b : V3Val, v3RelateHolds d a b) →
      ∃ stepsF sF,
        stepN stepsF (initV3RelateState d words false a hwEnt hwOpst) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval (v3RelateValSize a)) ∧
        decodeV3RelateOut d false sF = some (1#64, none)) ∧
    (∀ (b : V3Val) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      V3Val.hasType d.structs d.enums b d.rhs.ty →
      (¬ ∃ a : V3Val, v3RelateHolds d a b) →
      ∃ stepsI sI,
        stepN stepsI (initV3RelateState d words true b hwEnt hwOpst) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval (v3RelateValSize b)) ∧
        decodeV3RelateOut d true sI = some (1#64, none)) ∧
    -- 3. `RoundTripSound` bound DIRECTLY to binary-backed `v3RelateRunBin` across ALL Zkr tapes
    (∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      Wrela.Core.RelationsAndOwnership.RoundTripSound
        { rel := v3RelateHolds d
          fwd := fun v => v3RelateRunBin d words cb false v hwEnt hwOpst
          inv := fun v => v3RelateRunBin d words cb true v hwEnt hwOpst }) ∧
    -- 4. Evaluate EVERY declared `roundtrip` clause against `words` across ALL Zkr tapes
    (∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst), ∀ rt ∈ d.roundtrips,
      let paramBs := evalV3Params d.structs d.enums d.defs d.params
      let envRt : V3Env :=
        { vars      := paramBs
          oldVars   := paramBs
          defs      := d.defs
          structs   := d.structs
          enums     := d.enums
          relateFwd := some (fun v => v3RelateRunBin d words cb false v hwEnt hwOpst)
          relateInv := some (fun v => v3RelateRunBin d words cb true v hwEnt hwOpst) }
      evalV3Pred envRt rt.body)
  | .protocol d =>
    d.roles ≠ [] ∧
    TotalCorrectV3Machine d.toMachineSpec words cb
  | .compose d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.children ≠ [] ∧
    d.maxHops ≤ MAX_HOPS_LIMIT ∧
    (∀ (st : List (List V3Val)) (cmd : Word) (args : List V3Val)
       (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3ComposeDomain d st →
      v3ComposeCmdArgsValid d cmd args →
      ∃ steps s' out,
        stepN steps (initV3ComposeState d words st cmd args hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3ComposeStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3ComposeOut d cmd s' = some out ∧
        v3ComposeDomain d out.postState ∧
        denoteV3ComposeValid d st cmd args out)
  | .crn d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.populations ≠ [] ∧
    d.rules ≠ [] ∧
    v3CrnRulesWellFormed d ∧
    (∀ (st : List V3Val) (cmd : Word) (args : List V3Val)
       (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3CrnDomain d st →
      v3CmdArgsValid d.toMachineView cmd args →
      ∃ steps s' out,
        stepN steps (initV3MachineState d.toMachineView words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3CrnStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3MachineOut d.toMachineView (v3CmdOkTy d.toMachineView cmd) s' = some out ∧
        v3CrnDomain d out.postState ∧
        denoteV3CrnValid d st cmd args out)

/-- Canonical `[lo, hi]` input/state size range for deploy-layer budget evaluation.
    For `.relate d`, spans `(min loL loR, max hiL hiR)` matching `max(|a|, |b|)`. -/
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
  | .relate d =>
    let (loL, hiL) := v3TypeSizeRange d.lhs.ty
    let (loR, hiR) := v3TypeSizeRange d.rhs.ty
    (min loL loR, max hiL hiR)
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
    Preserves the exact 3-argument signature `(spec, deploy, cb)` for all emitted `Challenge.lean`
    files while genuinely enforcing:
    - `deploy.stepBudget`, `streamWithinSteps`, `encodeStepBudget`, `decodeStepBudget` over `[lo, hi]`
    - `expectedStepsNum / expectedStepsDen` (`cb.totalSteps n * den ≤ num` over `[lo, hi]`) and optional `expectedStepBudget`
    - Semantic effect count bound (`out.effects.length ≤ deploy.maxEffects`) across every valid
      machine/protocol/compose/crn transition (which together with `TotalCorrectV3Spec` proves
      `(s'.getReg .x12).toNat ≤ deploy.maxEffects` on `words`!). -/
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
   | some num, some den =>
     0 < num ∧ 0 < den ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n * den ≤ num
   | none, none         => True
   | _, _               => False) ∧
  (match deploy.expectedStepBudget with
   | some eb => eb.valid ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n ≤ eb.eval n
   | none    => True) ∧
  (match spec with
   | .machine d =>
     if d.entropies.isEmpty then
       ∀ st cmd args out,
         v3MachineDomain d st → v3CmdArgsValid d cmd args →
         denoteV3MachineValid d st cmd args out none →
         out.effects.length ≤ deploy.maxEffects
     else
       ∀ tape st cmd args out,
         v3MachineDomain d st → v3CmdArgsValid d cmd args →
         denoteV3MachineValid d st cmd args out (some tape) →
         out.effects.length ≤ deploy.maxEffects
   | .protocol d =>
     ∀ st cmd args out,
       v3MachineDomain d.toMachineSpec st → v3CmdArgsValid d.toMachineSpec cmd args →
       denoteV3MachineValid d.toMachineSpec st cmd args out none →
       out.effects.length ≤ deploy.maxEffects
   | .compose d =>
     ∀ st cmd args out,
       v3ComposeDomain d st → v3ComposeCmdArgsValid d cmd args →
       denoteV3ComposeValid d st cmd args out →
       out.effects.length ≤ deploy.maxEffects
   | .crn d =>
     ∀ st cmd args out,
       v3CrnDomain d st → v3CmdArgsValid d.toMachineView cmd args →
       denoteV3CrnValid d st cmd args out →
       out.effects.length ≤ deploy.maxEffects
   | _ => True)

/-- Direct binary-level effect-count deploy budget obligation: asserts that every halted RV64IM
    transition of `words` emits at most `deploy.maxEffects` effects (`(s'.getReg .x12).toNat ≤ deploy.maxEffects`)
    across ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def WithinEffectBudgetV3Spec (spec : V3Spec) (deploy : DeployBudgetV3Spec)
    (words : List InstWord) : Prop :=
  match spec with
  | .machine d =>
    ∀ (st : List V3Val) (cmd : Word) (args : List V3Val)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3MachineDomain d st → v3CmdArgsValid d cmd args →
      if d.entropies.isEmpty then
        ∃ steps s',
          stepN steps (initV3MachineState d words st cmd args none hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          (s'.getReg .x12).toNat ≤ deploy.maxEffects
      else
        ∀ tape : EntropyTape,
          ∃ steps s',
            stepN steps (initV3MachineState d words st cmd args (some tape) hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | .protocol d =>
    ∀ (st : List V3Val) (cmd : Word) (args : List V3Val)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3MachineDomain d.toMachineSpec st → v3CmdArgsValid d.toMachineSpec cmd args →
      ∃ steps s',
        stepN steps (initV3MachineState d.toMachineSpec words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | .compose d =>
    ∀ (st : List (List V3Val)) (cmd : Word) (args : List V3Val)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3ComposeDomain d st → v3ComposeCmdArgsValid d cmd args →
      ∃ steps s',
        stepN steps (initV3ComposeState d words st cmd args hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | .crn d =>
    ∀ (st : List V3Val) (cmd : Word) (args : List V3Val)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      v3CrnDomain d st → v3CmdArgsValid d.toMachineView cmd args →
      ∃ steps s',
        stepN steps (initV3MachineState d.toMachineView words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | _ => True

/-- Direct randomized expected-step deploy budget obligation over any `FinDist EntropyTape`
    grounded in `Wrela.Core.HyperProbReflect.expectedSteps` and `NNRat.le`, universally
    quantified over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def WithinExpectedStepsV3Spec (spec : V3Spec) (deploy : DeployBudgetV3Spec)
    (words : List InstWord) (tapeD : FinDist EntropyTape) : Prop :=
  match spec, deploy.expectedStepsNum, deploy.expectedStepsDen with
  | .pure d, some num, some den =>
    ∃ (hden : 0 < den) (stepsOf : List V3Val → EntropyTape → Nat),
      (∀ (inp : List V3Val) (tape : EntropyTape) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
        v3PureDomain d inp →
        ∃ s', stepN (stepsOf inp tape)
          (initV3PureState d words inp (if d.entropies.isEmpty then none else some tape) hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR) ∧
      ExpectedStepsBound (v3PureDomain d) tapeD stepsOf (fun _ => ⟨num, den, hden⟩)
  | _, _, _ => True

/-- Per-guard non-tautology & per-branch non-deadness witness for a `V3MachineSpec` handler:
    - Every individual `.req cond` must fail cleanly (`evalV3PredFalse`) on some well-typed `(st, args)`
      reaching it (blocking dead `require true` guards!).
    - Every `.ifElse cond t e` must reach BOTH `true` and `false` branches on well-typed `(st, args)`
      (blocking dead branches while preserving `recover` branches unreachable from clean `init`!). -/
def v3StmtsGuardsNonDead (d : V3MachineSpec) (h : V3HandlerDef)
    (pfx : List V3Stmt) : List V3Stmt → Prop
  | [] => True
  | .req cond :: rest =>
    (∃ st args tape envMid em dec pers,
      d.entropies.isEmpty = tape.isNone ∧
      v3StatesMatchVals d.structs d.enums d.states st ∧
      v3DeclsMatchVals d.structs d.enums h.params args ∧
      ExecV3Stmts (v3HandlerEnv0 d h st args tape) pfx (.cont envMid em dec pers) ∧
      evalV3PredFalse envMid cond) ∧
    v3StmtsGuardsNonDead d h (pfx ++ [.req cond]) rest
  | .ifElse cond t e :: rest =>
    (∃ st args tape envMid em dec pers,
      d.entropies.isEmpty = tape.isNone ∧
      v3StatesMatchVals d.structs d.enums d.states st ∧
      v3DeclsMatchVals d.structs d.enums h.params args ∧
      ExecV3Stmts (v3HandlerEnv0 d h st args tape) pfx (.cont envMid em dec pers) ∧
      evalV3Pred envMid cond) ∧
    (∃ st args tape envMid em dec pers,
      d.entropies.isEmpty = tape.isNone ∧
      v3StatesMatchVals d.structs d.enums d.states st ∧
      v3DeclsMatchVals d.structs d.enums h.params args ∧
      ExecV3Stmts (v3HandlerEnv0 d h st args tape) pfx (.cont envMid em dec pers) ∧
      evalV3PredFalse envMid cond) ∧
    v3StmtsGuardsNonDead d h (pfx ++ [.req cond]) t ∧
    v3StmtsGuardsNonDead d h (pfx ++ [.req (.unOp .not cond)]) e ∧
    v3StmtsGuardsNonDead d h (pfx ++ [.ifElse cond t e]) rest
  | s :: rest =>
    v3StmtsGuardsNonDead d h (pfx ++ [s]) rest

/-- Anti-vacuity obligation for a `V3MachineSpec`:
    - Domain-totality on `d.invariants` (no `.err`/fuel exhaustion silently dropping states!)
    - Reachable accepting witness for every handler (aligned with `d.entropies`)
    - Reachable explicit guard-rejection witness (`denoteV3MachineRejectViaGuard`) AND
      per-guard/branch non-deadness (`v3StmtsGuardsNonDead`) for every guarded handler! -/
def NonVacuousV3Machine (d : V3MachineSpec) : Prop :=
  d.handlers ≠ [] ∧
  (∀ st, v3StatesMatchVals d.structs d.enums d.states st →
    ∀ inv ∈ d.invariants, evalV3PredTotal (v3MachineStateEnv d st) inv) ∧
  (∃ initSt, v3MachineInitState d = some initSt ∧ v3MachineDomain d initSt) ∧
  ∀ h ∈ d.handlers,
    (∃ st args tape out,
      d.entropies.isEmpty = tape.isNone ∧
      ReachableFromInitV3 d st ∧
      v3DeclsMatchVals d.structs d.enums h.params args ∧
      denoteV3MachineValid d st (BitVec.ofNat 64 h.cmdId) args out tape ∧
      out.status = 0#64 ∧
      v3MachineDomain d out.postState) ∧
    (v3HandlerHasGuards h = true →
      (∃ st args tape,
        d.entropies.isEmpty = tape.isNone ∧
        ReachableFromInitV3 d st ∧
        v3DeclsMatchVals d.structs d.enums h.params args ∧
        denoteV3MachineRejectViaGuard d st h args tape) ∧
      v3StmtsGuardsNonDead d h [] h.stmts)

/-- Helper: check if an exposed handler on `V3ComposeSpec` delegates to a guarded child handler. -/
private def v3ComposeExposedHasGuards (d : V3ComposeSpec) (eh : V3ExposedHandler) : Bool :=
  match d.children.find? (fun c => c.1 == eh.targetAlias) with
  | none => false
  | some (_, child) =>
    match child.handlers.find? (fun h => h.name == eh.targetCmd) with
    | some h => v3HandlerHasGuards h
    | none   => false

/-- Constitutional anti-vacuity obligation (`NonVacuousV3`) across all 7 v3+ spec kinds:
    - Enforces domain-totality (`evalV3PredTotal`, blocking `.err` domain shrinking) on all 7 kinds.
    - Enforces reachability (`Reachable*FromInitV3`) across `machine`, `stream`, `protocol`, `compose`, `crn`.
    - Blocks dead `require true` guards, dead `if` branches, tautological `relate` specs,
      unexercised CRN rules, non-productive streams, and empty/tautological `ensures`. -/
def NonVacuousV3 : V3Spec → Prop
  | .pure d =>
    d.ensures ≠ [] ∧
    d.outputs ≠ [] ∧
    (∀ inp, v3DeclsMatchVals d.structs d.enums d.inputs inp →
      ∀ req ∈ d.requires, evalV3PredTotal (v3PureEnv d inp []) req) ∧
    (∃ inp tape outGood,
      d.entropies.isEmpty = tape.isNone ∧
      v3PureDomain d inp ∧ v3PureSpecHolds d inp outGood tape) ∧
    (∃ inp tape outBad,
      d.entropies.isEmpty = tape.isNone ∧
      v3PureDomain d inp ∧
      v3DeclsMatchVals d.structs d.enums d.outputs outBad ∧
      ¬ v3PureEnsuresHolds d inp outBad tape)
  | .machine d => NonVacuousV3Machine d
  | .stream d =>
    d.productive = true ∧
    d.outputs ≠ [] ∧
    (∀ st, v3StatesMatchVals d.structs d.enums d.states st →
      ∀ inv ∈ d.invariants, evalV3PredTotal (v3StreamStateEnv d st) inv) ∧
    (∀ st inp tape,
      d.entropies.isEmpty = tape.isNone →
      ReachableStreamFromInitV3 d st → v3DeclsMatchVals d.structs d.enums d.inputs inp →
      let paramBs := evalV3Params d.structs d.enums d.defs d.params
      let entBs := v3EntropyBindings d.entropies tape
      let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
      let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
      let envReq : V3Env := { locals := inBs, vars := stBs ++ entBs ++ paramBs,
                              oldVars := stBs ++ entBs ++ paramBs,
                              defs := d.defs, structs := d.structs, enums := d.enums }
      (∀ req ∈ d.requires, evalV3PredTotal envReq req) ∧
      (∀ req ∈ (v3StreamSplitLeadingReqs d.chunkStmts).1, evalV3PredTotal envReq req)) ∧
    (∃ initSt, v3StreamInitState d = some initSt ∧ v3StreamDomain d initSt) ∧
    (∃ st inp tape st' outGood,
      d.entropies.isEmpty = tape.isNone ∧
      ReachableStreamFromInitV3 d st ∧
      v3StreamInputsAdmissible d st inp tape ∧
      v3StreamStepValid d st inp st' outGood tape ∧
      v3StreamDomain d st') ∧
    (∃ st inp tape st' outBad,
      d.entropies.isEmpty = tape.isNone ∧
      ReachableStreamFromInitV3 d st ∧
      v3StreamInputsAdmissible d st inp tape ∧
      v3StreamDomain d st' ∧
      v3DeclsMatchVals d.structs d.enums d.outputs outBad ∧
      ¬ v3StreamStepValid d st inp st' outBad tape)
  | .relate d =>
    d.ensures ≠ [] ∧
    (∀ a b, V3Val.hasType d.structs d.enums a d.lhs.ty →
      V3Val.hasType d.structs d.enums b d.rhs.ty →
      let paramBs := evalV3Params d.structs d.enums d.defs d.params
      let env : V3Env :=
        { vars := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
          oldVars := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
          defs := d.defs, structs := d.structs, enums := d.enums }
      ∀ req ∈ d.requires, evalV3PredTotal env req) ∧
    (∃ a b, v3RelateHolds d a b) ∧
    (∃ a bBad,
      v3ParamsValid d.structs d.enums d.defs d.params ∧
      V3Val.hasType d.structs d.enums a d.lhs.ty ∧
      V3Val.hasType d.structs d.enums bBad d.rhs.ty ∧
      (let paramBs := evalV3Params d.structs d.enums d.defs d.params
       let env : V3Env :=
         { vars := [(d.lhs.name, a), (d.rhs.name, bBad)] ++ paramBs
           oldVars := [(d.lhs.name, a), (d.rhs.name, bBad)] ++ paramBs
           defs := d.defs, structs := d.structs, enums := d.enums }
       ∀ req ∈ d.requires, evalV3Pred env req) ∧
      ¬ v3RelateHolds d a bBad)
  | .protocol d =>
    d.roles ≠ [] ∧
    NonVacuousV3Machine d.toMachineSpec
  | .compose d =>
    d.children ≠ [] ∧
    d.exposedHandlers ≠ [] ∧
    (∀ st, st.length = d.children.length →
      (∀ (i : Nat) (hc : i < d.children.length) (hs : i < st.length),
        v3StatesMatchVals (v3ComposeChildSpec d (d.children[i]'hc).2).structs
          (v3ComposeChildSpec d (d.children[i]'hc).2).enums
          (d.children[i]'hc).2.states (st[i]'hs)) →
      ∀ inv ∈ d.invariants, evalV3PredTotal (v3ComposeEnv d st) inv) ∧
    (∀ c ∈ d.children, NonVacuousV3Machine (v3ComposeChildSpec d c.2)) ∧
    (∃ initSt, v3ComposeInitState d = some initSt ∧ v3ComposeDomain d initSt) ∧
    (∀ eh ∈ d.exposedHandlers,
      (∃ st args out,
        ReachableComposeFromInitV3 d st ∧
        v3DeclsMatchVals d.structs d.enums eh.params args ∧
        denoteV3ComposeValid d st (BitVec.ofNat 64 eh.cmdId) args out ∧
        out.status = 0#64 ∧
        v3ComposeDomain d out.postState) ∧
      (v3ComposeExposedHasGuards d eh = true →
        ∃ st args out,
          ReachableComposeFromInitV3 d st ∧
          v3DeclsMatchVals d.structs d.enums eh.params args ∧
          denoteV3ComposeValid d st (BitVec.ofNat 64 eh.cmdId) args out ∧
          out.status = 1#64 ∧
          v3ComposeDomain d out.postState)) ∧
    (d.ensures ≠ [] →
      ∃ stBad,
        stBad.length = d.children.length ∧
        (∀ (i : Nat) (hc : i < d.children.length) (hs : i < stBad.length),
          v3StatesMatchVals (v3ComposeChildSpec d (d.children[i]'hc).2).structs
            (v3ComposeChildSpec d (d.children[i]'hc).2).enums
            (d.children[i]'hc).2.states (stBad[i]'hs)) ∧
        ¬ (∀ ens ∈ d.ensures, evalV3Pred (v3ComposeEnv d stBad) ens))
  | .crn d =>
    d.populations ≠ [] ∧
    d.rules ≠ [] ∧
    d.handlers ≠ [] ∧
    v3CrnRulesWellFormed d ∧
    (∀ st, v3StatesMatchVals d.structs d.enums (v3CrnAllStates d) st →
      ∀ inv ∈ d.invariants, evalV3PredTotal (v3MachineStateEnv d.toMachineView st [] none d.rules) inv) ∧
    (∃ initSt, v3CrnInitState d = some initSt ∧ v3CrnDomain d initSt) ∧
    (∀ h ∈ d.handlers,
      (∃ st args out,
        ReachableCrnFromInitV3 d st ∧
        v3DeclsMatchVals d.structs d.enums h.params args ∧
        denoteV3CrnValid d st (BitVec.ofNat 64 h.cmdId) args out ∧
        out.status = 0#64 ∧
        v3CrnDomain d out.postState) ∧
      (v3HandlerHasGuards h = true →
        ∃ st args out,
          ReachableCrnFromInitV3 d st ∧
          v3DeclsMatchVals d.structs d.enums h.params args ∧
          denoteV3CrnValid d st (BitVec.ofNat 64 h.cmdId) args out ∧
          out.status = 1#64 ∧
          v3CrnDomain d out.postState)) ∧
    (d.ensures ≠ [] →
      ∃ stBad,
        v3StatesMatchVals d.structs d.enums (v3CrnAllStates d) stBad ∧
        ¬ (∀ ens ∈ d.ensures, evalV3Pred (v3MachineStateEnv d.toMachineView stBad [] none d.rules) ens)) ∧
    (let species := v3CrnSpeciesNames d
     species ≠ [] →
       ∃ st cmd args out pi r b1 b2,
         ReachableCrnFromInitV3 d st ∧
         v3CmdArgsValid d.toMachineView cmd args ∧
         denoteV3CrnValid d st cmd args out ∧
         out.status = 0#64 ∧
         pi < d.populations.length ∧
         r ∈ d.rules ∧
         (st[pi]?.bind (v3BagValToPopBag species)) = some b1 ∧
         (out.postState[pi]?.bind (v3BagValToPopBag species)) = some b2 ∧
         Wrela.Semantics.PopulationCrn.applyRule r.toPopRule b1 = some b2)

/-- CAS refutation predicate for a `V3MachineSpec` (covering unsatisfiable transitions,
    unsatisfiable extern port obligations, secrecy/declassification conflicts, and vacuity). -/
def SpecImpossibleV3Machine (d : V3MachineSpec) : Prop :=
  (∃ (st : List V3Val) (cmd : Word) (args : List V3Val),
    v3MachineDomain d st ∧
    v3CmdArgsValid d cmd args ∧
    if d.entropies.isEmpty then
      ∀ out : V3MachineOut, ¬ (denoteV3MachineValid d st cmd args out none ∧ v3MachineDomain d out.postState)
    else
      ∃ tape : EntropyTape,
        ∀ out : V3MachineOut, ¬ (denoteV3MachineValid d st cmd args out (some tape) ∧ v3MachineDomain d out.postState)) ∨
  ¬ v3MachineExternObligation d ∨
  (v3MachineHasSecret d = true ∧
    ∃ (c1 c2 : V3MachineCall),
      v3MachinePublicEq d c1 c2 ∧
      if d.entropies.isEmpty then
        v3MachineDeclassify d c1 none = v3MachineDeclassify d c2 none ∧
        ∀ out1 out2 : V3MachineOut,
          denoteV3MachineValid d c1.st c1.cmd c1.args out1 none →
          denoteV3MachineValid d c2.st c2.cmd c2.args out2 none →
          out1.status ≠ out2.status ∨
          projectPublicState d.structs d.enums d.states out1.postState ≠
            projectPublicState d.structs d.enums d.states out2.postState ∨
          out1.reply.map (projectPublicVal d.structs d.enums (v3CmdOkTy d c1.cmd)) ≠
            out2.reply.map (projectPublicVal d.structs d.enums (v3CmdOkTy d c1.cmd))
      else
        ∃ tape : EntropyTape,
          v3MachineDeclassify d c1 (some tape) = v3MachineDeclassify d c2 (some tape) ∧
          ∀ out1 out2 : V3MachineOut,
            denoteV3MachineValid d c1.st c1.cmd c1.args out1 (some tape) →
            denoteV3MachineValid d c2.st c2.cmd c2.args out2 (some tape) →
            out1.status ≠ out2.status ∨
            projectPublicState d.structs d.enums d.states out1.postState ≠
              projectPublicState d.structs d.enums d.states out2.postState ∨
            out1.reply.map (projectPublicVal d.structs d.enums (v3CmdOkTy d c1.cmd)) ≠
              out2.reply.map (projectPublicVal d.structs d.enums (v3CmdOkTy d c1.cmd))) ∨
  ¬ NonVacuousV3Machine d

/-- Constitutional CAS refutation predicate (`SpecImpossibleV3`) across all 7 v3+ spec kinds
    (including `¬ NonVacuousV3 (.pure d)` and secrecy conflicts!). -/
def SpecImpossibleV3 : V3Spec → Prop
  | .pure d =>
    (∃ inp : List V3Val,
      v3PureDomain d inp ∧
      if d.entropies.isEmpty then
        ∀ out : List V3Val, ¬ v3PureSpecHolds d inp out none
      else
        ∃ tape : EntropyTape, ∀ out : List V3Val, ¬ v3PureSpecHolds d inp out (some tape)) ∨
    (v3PureHasSecret d = true ∧
      ∃ in1 in2 : List V3Val,
        v3PureDomain d in1 ∧ v3PureDomain d in2 ∧
        projectPublicDecls d.structs d.enums d.inputs in1 =
          projectPublicDecls d.structs d.enums d.inputs in2 ∧
        if d.entropies.isEmpty then
          ∀ out1 out2 : List V3Val,
            v3PureSpecHolds d in1 out1 none →
            v3PureSpecHolds d in2 out2 none →
            projectPublicDecls d.structs d.enums d.outputs out1 ≠
              projectPublicDecls d.structs d.enums d.outputs out2
        else
          ∃ tape : EntropyTape,
            ∀ out1 out2 : List V3Val,
              v3PureSpecHolds d in1 out1 (some tape) →
              v3PureSpecHolds d in2 out2 (some tape) →
              projectPublicDecls d.structs d.enums d.outputs out1 ≠
                projectPublicDecls d.structs d.enums d.outputs out2) ∨
    ¬ NonVacuousV3 (.pure d)
  | .machine d => SpecImpossibleV3Machine d
  | .stream d =>
    d.productive = false ∨
    (∃ (st inp : List V3Val),
      v3StreamDomain d st ∧
      if d.entropies.isEmpty then
        v3StreamInputsAdmissible d st inp none ∧
        ∀ (st' out : List V3Val) (recs : List EffectRecord),
          ¬ (v3StreamStepValid d st inp st' out none recs ∧ v3StreamDomain d st')
      else
        ∃ tape : EntropyTape,
          v3StreamInputsAdmissible d st inp (some tape) ∧
          ∀ (st' out : List V3Val) (recs : List EffectRecord),
            ¬ (v3StreamStepValid d st inp st' out (some tape) recs ∧ v3StreamDomain d st')) ∨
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

/-- Every `stepN` trace lifts to a matching `stepNWithObs` trace. -/
private theorem exists_stepNWithObs_of_stepN {k : Nat} {s s' : MachineState}
    (h : stepN k s = some s') :
    ∃ tr : List ObsEvent, stepNWithObs k s = some (s', tr) := by
  have hfst := stepNWithObs_fst_eq_stepN k s
  rw [h] at hfst
  cases hobs : stepNWithObs k s with
  | none => rw [hobs] at hfst; cases hfst
  | some p =>
    rw [hobs] at hfst
    simp only [Option.map_some, Option.some.injEq] at hfst
    exact ⟨p.2, by rw [← hfst]⟩

/-- Bridge lemma: `decodeV3MachineOut` matches `v3MachineExtractPub` on status, public post-state,
    and public projected reply! -/
private theorem decodeV3MachineOut_matches_extractPub {d : V3MachineSpec} {okTy : V3Type}
    {s' : MachineState} {out : V3MachineOut}
    (hdec : decodeV3MachineOut d okTy s' = some out) :
    (v3MachineExtractPub d okTy s').1 = out.status ∧
    (v3MachineExtractPub d okTy s').2.1 =
      out.reply.map (projectPublicVal d.structs d.enums okTy) ∧
    (v3MachineExtractPub d okTy s').2.2.2.1 =
      some (projectPublicState d.structs d.enums d.states out.postState) := by
  unfold decodeV3MachineOut at hdec
  unfold v3MachineExtractPub
  dsimp only at hdec ⊢
  split at hdec
  · cases hdec
  · cases hst : decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem V3_OUT_MAX_WORDS with
    | none => rw [hst] at hdec; cases hdec
    | some p =>
      rw [hst] at hdec
      dsimp only at hdec ⊢
      cases heff : mapOptionM (decodeV3EffectRecord? d.structs d.enums d.effects)
          (readEffects s'.mem (s'.getReg .x12).toNat) with
      | none => rw [heff] at hdec; cases hdec
      | some effs =>
        rw [heff] at hdec
        dsimp only at hdec
        by_cases hst0 : (s'.getReg .x10 == 0#64) = true
        · simp only [hst0, ↓reduceIte] at hdec ⊢
          cases hrep : (if isV3SingleScalarType d.structs d.enums V3_TYPE_FUEL okTy then
              (decodeV3Val d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeV3ValFromMemAux d.structs d.enums OUT_BASE s'.mem V3_OUT_MAX_WORDS
                V3_TYPE_FUEL okTy p.2).map Prod.fst) with
          | none => rw [hrep] at hdec; cases hdec
          | some repV =>
            rw [hrep] at hdec
            simp only [Option.some.injEq] at hdec
            subst hdec
            simp
        · simp only [hst0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
          by_cases hst1 : (s'.getReg .x10 == 1#64) = true
          · simp only [hst1, ↓reduceIte, Option.some.injEq] at hdec
            subst hdec
            simp
          · simp [hst1] at hdec

private theorem specImpossibleV3Machine_blocks
    (d : V3MachineSpec) (himp : SpecImpossibleV3Machine d)
    (words : List InstWord) (cb : CostBound) :
    ¬ (TotalCorrectV3Machine d words cb ∧ NonVacuousV3Machine d) := by
  rintro ⟨htc, hnv⟩
  rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotExt | ⟨hsec, c1, c2, hpub, hconf⟩ | hnotNv
  · obtain ⟨_, _, _, _, _, _, hrun⟩ := htc
    have hstep := hrun st cmd args (fun _ => 0#64) (fun _ => .es16) hdom hargs
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hstep hno
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hstep
      exact hno out ⟨hval, hpostDom⟩
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep hno
      obtain ⟨tape, hnoT⟩ := hno
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hstep tape
      exact hnoT out ⟨hval, hpostDom⟩
  · exact hnotExt htc.2.2.2.2.1
  · obtain ⟨_, _, hhyp, _, _, _, hrun⟩ := htc
    have hniAll := hhyp.1
    simp only [hsec, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hniAll
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hniAll hconf
      obtain ⟨hdeclEq, hdiff⟩ := hconf
      have hstep1 := hrun c1.st c1.cmd c1.args (fun _ => 0#64) (fun _ => .es16) hpub.1 hpub.2.2.1
      have hstep2 := hrun c2.st c2.cmd c2.args (fun _ => 0#64) (fun _ => .es16) hpub.2.1 hpub.2.2.2.1
      simp only [hent, ↓reduceIte] at hstep1 hstep2
      obtain ⟨k1, s1, out1, hr1, hh1, _, _, hd1, _, hv1⟩ := hstep1
      obtain ⟨k2, s2, out2, hr2, hh2, _, _, hd2, _, hv2⟩ := hstep2
      obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1
      obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
      have hni := (hniAll (fun _ => 0#64) (fun _ => .es16) c1.cmd).2 c1 c2
        { pubOut := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s1, trace := tr1, cost := s1.cost }
        { pubOut := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s2, trace := tr2, cost := s2.cost }
        ⟨rfl, hpub⟩ hdeclEq
        ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
        ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
      have hpubEq := hni.1
      have hcmdEq : c1.cmd = c2.cmd := hpub.2.2.2.2.1
      have hm1 := decodeV3MachineOut_matches_extractPub hd1
      have hm2 := decodeV3MachineOut_matches_extractPub (by rwa [← hcmdEq] at hd2)
      rcases hdiff out1 out2 hv1 hv2 with hneS | hneP | hneR
      · apply hneS
        have h1 := congrArg Prod.fst hpubEq
        rw [hm1.1, hm2.1] at h1; exact h1
      · apply hneP
        have h1 := congrArg (fun p => p.2.2.2.1) hpubEq
        rw [hm1.2.2, hm2.2.2] at h1
        exact Option.some.inj h1
      · apply hneR
        have h1 := congrArg (fun p => p.2.1) hpubEq
        rw [hm1.2.1, hm2.2.1] at h1; exact h1
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hniAll hconf
      obtain ⟨tape, hdeclEq, hdiff⟩ := hconf
      have hstep1 := hrun c1.st c1.cmd c1.args (fun _ => 0#64) (fun _ => .es16) hpub.1 hpub.2.2.1
      have hstep2 := hrun c2.st c2.cmd c2.args (fun _ => 0#64) (fun _ => .es16) hpub.2.1 hpub.2.2.2.1
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep1 hstep2
      obtain ⟨k1, s1, out1, hr1, hh1, _, _, hd1, _, hv1⟩ := hstep1 tape
      obtain ⟨k2, s2, out2, hr2, hh2, _, _, hd2, _, hv2⟩ := hstep2 tape
      obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1
      obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
      have hni := (hniAll (fun _ => 0#64) (fun _ => .es16) tape c1.cmd).2 c1 c2
        { pubOut := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s1, trace := tr1, cost := s1.cost }
        { pubOut := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s2, trace := tr2, cost := s2.cost }
        ⟨rfl, hpub⟩ hdeclEq
        ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
        ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
      have hpubEq := hni.1
      have hcmdEq : c1.cmd = c2.cmd := hpub.2.2.2.2.1
      have hm1 := decodeV3MachineOut_matches_extractPub hd1
      have hm2 := decodeV3MachineOut_matches_extractPub (by rwa [← hcmdEq] at hd2)
      rcases hdiff out1 out2 hv1 hv2 with hneS | hneP | hneR
      · apply hneS
        have h1 := congrArg Prod.fst hpubEq
        rw [hm1.1, hm2.1] at h1; exact h1
      · apply hneP
        have h1 := congrArg (fun p => p.2.2.2.1) hpubEq
        rw [hm1.2.2, hm2.2.2] at h1
        exact Option.some.inj h1
      · apply hneR
        have h1 := congrArg (fun p => p.2.1) hpubEq
        rw [hm1.2.1, hm2.2.1] at h1; exact h1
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
    rcases himp with ⟨inp, hdom, hno⟩ | ⟨hsec, in1, in2, hd1, hd2, hpubEq, hdiff⟩ | hnotNv
    · obtain ⟨_, _, _, hrun⟩ := htc
      obtain ⟨_, _, hstep⟩ := hrun inp (fun _ => 0#64) (fun _ => .es16) hdom
      cases hent : d.entropies.isEmpty with
      | true =>
        simp only [hent, ↓reduceIte] at hstep hno
        obtain ⟨_, _, out, _, _, _, _, hvalid⟩ := hstep
        exact hno out hvalid
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep hno
        obtain ⟨tape, hnoT⟩ := hno
        obtain ⟨_, _, out, _, _, _, _, hvalid⟩ := hstep tape
        exact hnoT out hvalid
    · obtain ⟨_, _, hhyp, hrun⟩ := htc
      have hni := hhyp.1
      simp only [hsec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hni
      obtain ⟨_, _, hstep1⟩ := hrun in1 (fun _ => 0#64) (fun _ => .es16) hd1
      obtain ⟨_, _, hstep2⟩ := hrun in2 (fun _ => 0#64) (fun _ => .es16) hd2
      cases hent : d.entropies.isEmpty with
      | true =>
        simp only [hent, ↓reduceIte] at hni hstep1 hstep2 hdiff
        obtain ⟨k1, s1, out1, hr1, hh1, _, hdec1, hv1⟩ := hstep1
        obtain ⟨k2, s2, out2, hr2, hh2, _, hdec2, hv2⟩ := hstep2
        obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1
        obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
        have hres := (hni (fun _ => 0#64) (fun _ => .es16)).2 in1 in2
          { pubOut := (decodeV3PureOut d s1).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr1, cost := s1.cost }
          { pubOut := (decodeV3PureOut d s2).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr2, cost := s2.cost }
          ⟨hd1, hd2, hpubEq⟩
          ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
          ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
        have hp := hres.1
        rw [hdec1, hdec2] at hp
        exact hdiff out1 out2 hv1 hv2 (Option.some.inj hp)
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hni hstep1 hstep2 hdiff
        obtain ⟨tape, hdiffT⟩ := hdiff
        obtain ⟨k1, s1, out1, hr1, hh1, _, hdec1, hv1⟩ := hstep1 tape
        obtain ⟨k2, s2, out2, hr2, hh2, _, hdec2, hv2⟩ := hstep2 tape
        obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1
        obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
        have hres := (hni (fun _ => 0#64) (fun _ => .es16) tape).2 in1 in2
          { pubOut := (decodeV3PureOut d s1).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr1, cost := s1.cost }
          { pubOut := (decodeV3PureOut d s2).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr2, cost := s2.cost }
          ⟨hd1, hd2, hpubEq⟩
          ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
          ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
        have hp := hres.1
        rw [hdec1, hdec2] at hp
        exact hdiffT out1 out2 hv1 hv2 (Option.some.inj hp)
    · exact hnotNv hnv
  | machine d =>
    exact specImpossibleV3Machine_blocks d himp words cb ⟨htc, hnv⟩
  | stream d =>
    rcases himp with hnonProd | ⟨st, inp, hdom, hno⟩ | hnotNv
    · have hprod : d.productive = true := htc.2.2.1
      rw [hnonProd] at hprod
      exact Bool.noConfusion hprod
    · obtain ⟨_, _, _, _, _, hrun⟩ := htc
      have hstep := hrun st inp (fun _ => 0#64) (fun _ => .es16) hdom
      cases hent : d.entropies.isEmpty with
      | true =>
        simp only [hent, ↓reduceIte] at hstep hno
        obtain ⟨hadm, hnoE⟩ := hno
        obtain ⟨_, s', st', out, _, _, _, _, hdom', hvalid⟩ := hstep hadm
        exact hnoE st' out _ ⟨hvalid, hdom'⟩
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep hno
        obtain ⟨tape, hadm, hnoE⟩ := hno
        obtain ⟨_, s', st', out, _, _, _, _, hdom', hvalid⟩ := hstep tape hadm
        exact hnoE st' out _ ⟨hvalid, hdom'⟩
    · exact hnotNv hnv
  | relate d =>
    obtain ⟨_, hlen, hbi, _⟩ := htc
    have hcodeNone : ∀ isInv v,
        (initV3RelateState d words isInv v (fun _ => 0#64) (fun _ => .es16)).code HALT_ADDR = none := by
      intro isInv v
      exact loadWords_haltAddr_none words hlen
    rcases himp with ⟨a, b1, b2, h1, h2, hne⟩ | ⟨a1, a2, b, h1, h2, hne⟩ | hnotNv
    · obtain ⟨⟨k1, s1, hr1, hh1, _, hd1⟩, _⟩ := hbi a b1 (fun _ => 0#64) (fun _ => .es16) h1
      obtain ⟨⟨k2, s2, hr2, hh2, _, hd2⟩, _⟩ := hbi a b2 (fun _ => 0#64) (fun _ => .es16) h2
      have ⟨_, hsEq⟩ := stepN_halt_unique (hcodeNone false a) hr1 hh1 hr2 hh2
      rw [hsEq] at hd1
      rw [hd1] at hd2
      simp only [Option.some.injEq, Prod.mk.injEq] at hd2
      exact hne hd2.2
    · obtain ⟨_, ⟨k1, s1, hr1, hh1, _, hd1⟩⟩ := hbi a1 b (fun _ => 0#64) (fun _ => .es16) h1
      obtain ⟨_, ⟨k2, s2, hr2, hh2, _, hd2⟩⟩ := hbi a2 b (fun _ => 0#64) (fun _ => .es16) h2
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
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ :=
        hrun st cmd args (fun _ => 0#64) (fun _ => .es16) hdom hargs
      exact hno out ⟨hval, hpostDom⟩
    · exact hnotNv hnv
  | crn d =>
    rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotNv
    · obtain ⟨_, _, _, _, _, hrun⟩ := htc
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ :=
        hrun st cmd args (fun _ => 0#64) (fun _ => .es16) hdom hargs
      exact hno out ⟨hval, hpostDom⟩
    · exact hnotNv hnv

/-- **Proved Deploy Effect-Budget Soundness Theorem (`totalCorrect_and_withinBudget_implies_withinEffectBudget`):**
    For EVERY v3/v4/v5+ specification `spec`, combining `TotalCorrectV3Spec spec words cb` with
    `WithinBudgetV3Spec spec deploy cb` mathematically guarantees `WithinEffectBudgetV3Spec spec deploy words`:
    every halted RV64IM transition of `words` emits at most `deploy.maxEffects` effects
    across ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrect_and_withinBudget_implies_withinEffectBudget
    (spec : V3Spec) (deploy : DeployBudgetV3Spec)
    (words : List InstWord) (cb : CostBound)
    (htc : TotalCorrectV3Spec spec words cb)
    (hwb : WithinBudgetV3Spec spec deploy cb) :
    WithinEffectBudgetV3Spec spec deploy words := by
  have heffBound := hwb.2.2.2.2.2.2.2.2.2
  cases spec with
  | pure _ => trivial
  | stream _ => trivial
  | relate _ => trivial
  | machine d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    have hstep := htc.2.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hstep heffBound ⊢
      obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ := hstep
      have hlen := decodeV3MachineOut_effects_length hdec
      have hle := heffBound st cmd args out hdom hargs hval
      exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep heffBound ⊢
      intro tape
      obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ := hstep tape
      have hlen := decodeV3MachineOut_effects_length hdec
      have hle := heffBound tape st cmd args out hdom hargs hval
      exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
  | protocol d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    have hstep := htc.2.2.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    simp only [V3ProtocolSpec.toMachineSpec, List.isEmpty_nil, ↓reduceIte] at hstep
    obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ := hstep
    have hlen := decodeV3MachineOut_effects_length hdec
    have hle := heffBound st cmd args out hdom hargs hval
    exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
  | compose d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ :=
      htc.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    have hlen := decodeV3ComposeOut_effects_length hdec
    have hle := heffBound st cmd args out hdom hargs hval
    exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
  | crn d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ :=
      htc.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    have hlen := decodeV3MachineOut_effects_length hdec
    have hle := heffBound st cmd args out hdom hargs hval
    exact ⟨steps, s', hr, hh, hlen ▸ hle⟩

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
      (fun c1 c2 => c1.cmd = 0#64 ∧ v3MachinePublicEq v3SecretBranchMachine c1 c2)
      (fun c => v3MachineDeclassify v3SecretBranchMachine c none)
      (Rv64RunOutcome
        (fun c => initV3MachineState v3SecretBranchMachine v3LeakyMachineProg c.st c.cmd c.args none)
        HALT_ADDR
        (v3MachineExtractPub v3SecretBranchMachine (v3CmdOkTy v3SecretBranchMachine 0#64))) := by
    have hh := htc.2.2.1.1
    simp [v3SecretBranchMachine, v3MachineHasSecret, V3Type.isSecretIn, V3_TYPE_FUEL, V3Type.isSecretAux] at hh
    exact hh (fun _ => 0#64) (fun _ => .es16) 0#64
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
  have hpubEq : c0.cmd = 0#64 ∧ v3MachinePublicEq v3SecretBranchMachine c0 c1 := by
    refine ⟨rfl, hdom0, hdom0, hargs0, hargs1, rfl, rfl, ?_⟩
    unfold lookupV3Handler
    simp [c0, c1, v3SecretBranchMachine, projectPublicDecls, V3Type.isOutermostSecret]
  have hdeclEq : v3MachineDeclassify v3SecretBranchMachine c0 none =
      v3MachineDeclassify v3SecretBranchMachine c1 none := rfl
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
    { pubOut := v3MachineExtractPub v3SecretBranchMachine (v3CmdOkTy v3SecretBranchMachine 0#64) s0
      trace  := [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]
      cost   := s0.cost }
    { pubOut := v3MachineExtractPub v3SecretBranchMachine (v3CmdOkTy v3SecretBranchMachine 0#64) s1f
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
      { locals := [], vars := [("phase", .u64 0#64)], oldVars := [("phase", .u64 0#64)],
        defs := [], structs := [], enums := [], crnRules := [] }
      (.binOp .eq (.var "phase") (.u64Lit 1#64)) := by
  intro h
  unfold evalV3Pred V3_EVAL_FUEL evalV3PredValAux at h
  simp [V3_QUANT_SCAN_FUEL, v3ExprHasTypedQuantIn, v3ExprHasTypedQuantScan,
        evalV3Expr, V3Env.lookup, lookupStr, v3ValEqAux] at h

private theorem v3GardenOfEden_reachable_eq_zero (st : List V3Val)
    (h : ReachableFromInitV3 v3GardenOfEdenMachine st) :
    st = [.u64 0#64] := by
  induction h with
  | init hinit _ =>
    rw [v3GardenOfEden_init_eq, Option.some.injEq] at hinit
    exact hinit.symm
  | @step s s' cmd args out tape htape _ _ hval hok hpost _ ih =>
    cases tape with
    | some _ => simp [v3GardenOfEdenMachine] at htape
    | none =>
      subst ih
      subst hpost
      by_cases hc0 : cmd.toNat = 0
      · unfold denoteV3MachineValid lookupV3Handler v3HandlerEnv0 at hval
        simp only [v3GardenOfEdenMachine, hc0, List.find?_cons, beq_self_eq_true,
                   List.zipWith_nil_left, List.zipWith_cons_cons,
                   List.zipWith_nil_right, evalV3Params, List.foldl_nil, List.append_nil,
                   v3EntropyBindings] at hval
        obtain ⟨res, hexec, hmatch⟩ := hval
        unfold ExecV3Stmts V3_STMT_FUEL ExecV3StmtsAux at hexec
        rcases hexec with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
        · have hstEq : some [.u64 0#64] = some out.postState := hmatch.2.2.2.1
          exact (Option.some.inj hstEq).symm
        · rw [hmatch.1] at hok
          exact absurd hok (by decide)
      · by_cases hc1 : cmd.toNat = 1
        · unfold denoteV3MachineValid lookupV3Handler v3HandlerEnv0 at hval
          simp only [v3GardenOfEdenMachine, hc1, List.find?_cons,
                     List.zipWith_cons_cons,
                     List.zipWith_nil_right, evalV3Params, List.foldl_nil, List.append_nil,
                     v3EntropyBindings] at hval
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
    intro ⟨_, _, _, hall⟩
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
    obtain ⟨⟨st, args, tape, out, htape, hreach, _, hval, hok, _⟩, _⟩ := hall _ hedenMem
    cases tape with
    | some _ => simp [v3GardenOfEdenMachine] at htape
    | none =>
      have hst0 := v3GardenOfEden_reachable_eq_zero st hreach
      subst hst0
      unfold denoteV3MachineValid lookupV3Handler v3HandlerEnv0 at hval
      simp only [v3GardenOfEdenMachine, BitVec.toNat_ofNat, List.find?_cons,
                 List.zipWith_cons_cons,
                 List.zipWith_nil_right, evalV3Params, List.foldl_nil, List.append_nil,
                 v3EntropyBindings] at hval
      obtain ⟨res, hexec, hmatch⟩ := hval
      unfold ExecV3Stmts V3_STMT_FUEL ExecV3StmtsAux at hexec
      rcases hexec with ⟨hpred, _⟩ | ⟨_, rfl⟩
      · exact absurd hpred v3GardenOfEden_eval_phase_eq_1_false
      · rw [hmatch.1] at hok
        exact absurd hok (by decide)
  exact ⟨hnotNv, Or.inr (Or.inr (Or.inr hnotNv))⟩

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

/-! ### Meta-Theorem 5: Empty / Tautological Pure Specs Fail `NonVacuousV3` AND Satisfy `SpecImpossibleV3` -/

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
  · intro ⟨hne, _, _, _, _⟩
    exact hne rfl
  · intro ⟨_, _, _, _, inp, tape, outBad, _, _, hmatch, hnotEns⟩
    apply hnotEns
    refine ⟨hmatch, ?_⟩
    intro ens hens
    simp only [v3TautologyPure, List.mem_singleton] at hens
    subst hens
    unfold evalV3Pred V3_EVAL_FUEL evalV3PredValAux V3_QUANT_SCAN_FUEL
      v3ExprHasTypedQuantIn v3ExprHasTypedQuantScan evalV3Expr
    rfl

/-! ### Additional Audit-J1 Regression Soundness Proofs (C1, C7, M1, M4) -/

/-- M1 regression proof: BOTH `v3EmptyEnsuresPure` and `v3TautologyPure` are refutable via `SpecImpossibleV3`. -/
theorem v3_vacuous_pure_specImpossible :
    SpecImpossibleV3 (.pure v3EmptyEnsuresPure) ∧
    SpecImpossibleV3 (.pure v3TautologyPure) :=
  ⟨Or.inr (Or.inr v3_tautology_pure_fails_nonVacuous.1),
   Or.inr (Or.inr v3_tautology_pure_fails_nonVacuous.2)⟩

/-- M4 regression proof: `V3Expr.old` NEVER shadows inner lexical `let`/`forall` binders. -/
theorem v3_old_preserves_lexical_locals :
    evalV3Expr V3_EVAL_FUEL
      { locals := [], vars := [("i", .u64 1#64)], oldVars := [("i", .u64 99#64)] }
      (.letIn "i" (.u64Lit 7#64) (.old (.var "i"))) = .u64 7#64 := rfl

/-- C7 regression proof: `V3Type.isSecretIn` detects nested secrets inside arrays, options, maps, and structs. -/
theorem v3_nested_secret_detected :
    let kpStruct : V3StructDecl :=
      { name := "KeyPair", isLinear := false,
        fields := [("pk", .u64), ("sk", .graded false .sec .u64)] }
    V3Type.isSecretIn [kpStruct] [] (.array (.graded false .sec .u64) 4 4) = true ∧
    V3Type.isSecretIn [kpStruct] [] (.option (.graded false .sec .u64)) = true ∧
    V3Type.isSecretIn [kpStruct] [] (.map .u64 (.graded false .sec .u64)) = true ∧
    V3Type.isSecretIn [kpStruct] [] (.named "KeyPair") = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    Section 7: Zkr Entropy-Independence Helpers (`stepNWithObs`, `*_of_noSeed`),
    C-1 Zkr Trojan Rejection, & H-1 Live `ENTROPY_BASE` Execution Witness
    ============================================================================ -/

private theorem sameNonEntropy_symm {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    SameNonEntropyState s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
   h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.symm⟩

private theorem obs_eq_of_sameNonEntropy {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    (∀ i, Wrela.Core.HyperProbReflect.instrMemAddr s2 i =
          Wrela.Core.HyperProbReflect.instrMemAddr s1 i) ∧
    (∀ i, Wrela.Core.HyperProbReflect.instrVarLatencyObs s2 i =
          Wrela.Core.HyperProbReflect.instrVarLatencyObs s1 i) ∧
    (∀ r, s2.getReg r = s1.getReg r) := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    unfold MachineState.getReg; rw [h.1]
  refine ⟨fun i => ?_, fun i => ?_, hget⟩
  · unfold Wrela.Core.HyperProbReflect.instrMemAddr instrReadFootprint instrWriteFootprint
    cases i <;> simp [hget]
  · unfold Wrela.Core.HyperProbReflect.instrVarLatencyObs
    cases i <;> simp [hget]

/-- Single-step trace-emitting Zkr entropy independence: for any seed-free code,
    `stepWithObs` emits the exact same `ObsEvent` and preserves `SameNonEntropyState`
    regardless of `entropyTape` and `seedOpstTape`. -/
theorem stepWithObs_independent_of_entropy {s1 s2 s1' : MachineState} {ev : ObsEvent}
    (hnoSeed : CodeNoSeed s1.code)
    (h : SameNonEntropyState s1 s2)
    (hstep : stepWithObs s1 = some (s1', ev)) :
    ∃ s2', stepWithObs s2 = some (s2', ev) ∧ SameNonEntropyState s1' s2' := by
  unfold stepWithObs at hstep ⊢
  cases hs1 : step s1 with
  | none => simp [hs1] at hstep
  | some t1 =>
    simp only [hs1, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨t2, hs2, hsame'⟩ := step_independent_of_entropy hnoSeed h hs1
    rw [hs2]
    dsimp only
    have ⟨hmemAddr, hvarLat, hget⟩ := obs_eq_of_sameNonEntropy h
    have hcodeEq : s2.code = s1.code := h.2.2.1.symm
    have hpcEq : s2.pc = s1.pc := h.2.2.2.1.symm
    refine ⟨t2, ?_, hsame'⟩
    rw [hcodeEq, hpcEq]
    cases hw : s1.code s1.pc with
    | none => rfl
    | some w =>
      dsimp only
      cases hd : decode w with
      | some i =>
        dsimp only
        rw [hmemAddr i, hvarLat i]
      | none =>
        dsimp only
        cases hx : decodeExt w with
        | none => rfl
        | some ext =>
          cases ext <;> simp [hget]

private theorem stepNWithObs_independent_of_entropy_same {n : Nat}
    {s1 s2 s1' : MachineState} {tr : List ObsEvent}
    (hnoSeed : CodeNoSeed s1.code)
    (h : SameNonEntropyState s1 s2)
    (hrun : stepNWithObs n s1 = some (s1', tr)) :
    ∃ s2', stepNWithObs n s2 = some (s2', tr) ∧ SameNonEntropyState s1' s2' := by
  induction n generalizing s1 s2 tr with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨s2, rfl, h⟩
  | succ m ih =>
    unfold stepNWithObs at hrun ⊢
    cases h1 : stepWithObs s1 with
    | none => simp [h1] at hrun
    | some p1 =>
      rcases p1 with ⟨t1, ev⟩
      simp only [h1] at hrun
      cases h2 : stepNWithObs m t1 with
      | none => simp [h2] at hrun
      | some p2 =>
        rcases p2 with ⟨f1, trRest⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨t2, hobs2, htsame⟩ := stepWithObs_independent_of_entropy hnoSeed h h1
        have hstep1 : step s1 = some t1 := by
          have hf := stepWithObs_fst_eq_step s1
          rw [h1] at hf
          exact hf.symm
        have hns1 : CodeNoSeed t1.code := by rw [step_code hstep1]; exact hnoSeed
        obtain ⟨s2', hrest2, hfin⟩ := ih hns1 htsame h2
        rw [hobs2]
        dsimp only
        rw [hrest2]
        exact ⟨s2', rfl, hfin⟩

/-- Multi-step trace-emitting Zkr entropy independence: for any seed-free program
    (`CodeNoSeed s.code`), `stepNWithObs` produces bit-identical `(regs, mem, pc, cost)`
    AND identical `ObsEvent` traces for ALL hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem stepNWithObs_independent_of_entropy {n : Nat} {s s' : MachineState} {tr : List ObsEvent}
    (hnoSeed : CodeNoSeed s.code)
    (hrun : stepNWithObs n s = some (s', tr))
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    ∃ s2',
      stepNWithObs n { s with entropyTape := hwEnt, seedOpstTape := hwOpst } = some (s2', tr) ∧
      s2'.regs = s'.regs ∧
      s2'.mem = s'.mem ∧
      s2'.pc = s'.pc ∧
      s2'.cost = s'.cost ∧
      SameNonEntropyState s' s2' := by
  have hinit : SameNonEntropyState s { s with entropyTape := hwEnt, seedOpstTape := hwOpst } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s2', hrun2, hsame⟩ := stepNWithObs_independent_of_entropy_same hnoSeed hinit hrun
  exact ⟨s2', hrun2, hsame.1.symm, hsame.2.1.symm, hsame.2.2.2.1.symm, hsame.2.2.2.2.1.symm, hsame⟩

private theorem runUntilHaltAux_independent_of_entropy_same {k : Nat} {s1 s2 : MachineState}
    (hnoSeed : CodeNoSeed s1.code) (hsame : SameNonEntropyState s1 s2) :
    (∀ s1', runUntilHaltAux k s1 = some s1' →
      ∃ s2', runUntilHaltAux k s2 = some s2' ∧ SameNonEntropyState s1' s2') ∧
    (runUntilHaltAux k s1 = none → runUntilHaltAux k s2 = none) := by
  induction k generalizing s1 s2 with
  | zero =>
    have hpc : s2.pc = s1.pc := hsame.2.2.2.1.symm
    constructor
    · intro s1' h
      unfold runUntilHaltAux at h ⊢
      rw [hpc]
      split at h
      · next hH => simp only [Option.some.injEq] at h; subst h; simp [hH]; exact hsame
      · cases h
    · intro h
      unfold runUntilHaltAux at h ⊢
      rw [hpc]
      split at h
      · cases h
      · next hH => simp [hH]
  | succ m ih =>
    have hpc : s2.pc = s1.pc := hsame.2.2.2.1.symm
    have hnoSeed2 : CodeNoSeed s2.code := by rw [hsame.2.2.1.symm]; exact hnoSeed
    constructor
    · intro s1' h
      unfold runUntilHaltAux at h ⊢
      rw [hpc]
      split at h
      · next hH => simp only [Option.some.injEq] at h; subst h; simp [hH]; exact hsame
      · next hH =>
        simp only [hH]
        cases hs1 : step s1 with
        | none => rw [hs1] at h; cases h
        | some t1 =>
          rw [hs1] at h
          dsimp only at h
          obtain ⟨t2, hs2, htsame⟩ := step_independent_of_entropy hnoSeed hsame hs1
          rw [hs2]
          dsimp only
          have hns1 : CodeNoSeed t1.code := by rw [step_code hs1]; exact hnoSeed
          exact (ih hns1 htsame).1 s1' h
    · intro h
      unfold runUntilHaltAux at h ⊢
      rw [hpc]
      split at h
      · cases h
      · next hH =>
        simp only [hH]
        cases hs1 : step s1 with
        | none =>
          cases hs2 : step s2 with
          | none => rfl
          | some t2 =>
            obtain ⟨t1, ht1, _⟩ := step_independent_of_entropy hnoSeed2 (sameNonEntropy_symm hsame) hs2
            rw [hs1] at ht1; cases ht1
        | some t1 =>
          rw [hs1] at h
          dsimp only at h
          obtain ⟨t2, hs2, htsame⟩ := step_independent_of_entropy hnoSeed hsame hs1
          rw [hs2]
          dsimp only
          have hns1 : CodeNoSeed t1.code := by rw [step_code hs1]; exact hnoSeed
          exact (ih hns1 htsame).2 h

private theorem decodeV3PureOut_sameNonEntropy {d : V3PureSpec} {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    decodeV3PureOut d s2 = decodeV3PureOut d s1 := by
  have hget : s2.getReg .x10 = s1.getReg .x10 := by unfold MachineState.getReg; rw [h.1]
  unfold decodeV3PureOut
  rw [hget, h.2.1]

private theorem decodeV3MachineOut_sameNonEntropy {d : V3MachineSpec} {okTy : V3Type}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    decodeV3MachineOut d okTy s2 = decodeV3MachineOut d okTy s1 := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [h.1]
  unfold decodeV3MachineOut
  rw [hget .x10, hget .x11, hget .x12, h.2.1]

private theorem v3MachineExtractPub_sameNonEntropy {d : V3MachineSpec} {okTy : V3Type}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    v3MachineExtractPub d okTy s2 = v3MachineExtractPub d okTy s1 := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [h.1]
  unfold v3MachineExtractPub
  rw [hget .x10, hget .x11, hget .x12, h.2.1]

private theorem decodeV3StreamOut_sameNonEntropy {d : V3StreamSpec} {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    decodeV3StreamOut d s2 = decodeV3StreamOut d s1 := by
  unfold decodeV3StreamOut
  rw [h.2.1]

private theorem decodeV3RelateOut_sameNonEntropy {d : V3RelateSpec} {isInv : Bool}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    decodeV3RelateOut d isInv s2 = decodeV3RelateOut d isInv s1 := by
  have hget : s2.getReg .x10 = s1.getReg .x10 := by unfold MachineState.getReg; rw [h.1]
  unfold decodeV3RelateOut
  rw [hget, h.2.1]

private theorem decodeV3ComposeOut_sameNonEntropy {d : V3ComposeSpec} {cmd : Word}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    decodeV3ComposeOut d cmd s2 = decodeV3ComposeOut d cmd s1 := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [h.1]
  unfold decodeV3ComposeOut
  rw [hget .x10, hget .x11, hget .x12, h.2.1]

private theorem v3RelateRunBin_independent_of_entropy
    {d : V3RelateSpec} {words : List InstWord} {cb : CostBound}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (isInv : Bool) (v : V3Val) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    v3RelateRunBin d words cb isInv v hwEnt hwOpst = v3RelateRunBin d words cb isInv v := by
  unfold v3RelateRunBin
  dsimp only
  by_cases hty : (!V3Val.hasTypeBool d.structs d.enums V3_TYPE_FUEL v (if isInv then d.rhs.ty else d.lhs.ty)) = true
  · simp only [hty, ↓reduceIte]
  · simp only [hty]
    have hcode : CodeNoSeed (initV3RelateState d words isInv v).code :=
      codeNoSeed_loadWords CODE_BASE words hnoSeed
    have hsame : SameNonEntropyState (initV3RelateState d words isInv v)
        (initV3RelateState d words isInv v hwEnt hwOpst) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hdef : runUntilHaltAux
        (cb.totalSteps (max (v3RelateValSize v) (max (v3TypeSizeRange d.lhs.ty).2 (v3TypeSizeRange d.rhs.ty).2)))
        (initV3RelateState d words isInv v) with
    | none =>
      have hhw := (runUntilHaltAux_independent_of_entropy_same hcode hsame).2 hdef
      rw [hhw]
    | some s1 =>
      obtain ⟨s2, hhw, hfin⟩ := (runUntilHaltAux_independent_of_entropy_same hcode hsame).1 s1 hdef
      rw [hhw]
      dsimp only
      rw [decodeV3RelateOut_sameNonEntropy hfin]

private theorem rv64RunOutcome_iff_of_sameNonEntropy {In PubOut : Type}
    {init1 init2 : In → MachineState} {haltAddr : Word} {extractPub : MachineState → PubOut}
    (hnoSeed : ∀ inp, CodeNoSeed (init1 inp).code)
    (hsame : ∀ inp, SameNonEntropyState (init1 inp) (init2 inp))
    (hextract : ∀ s1 s2, SameNonEntropyState s1 s2 → extractPub s2 = extractPub s1) :
    ∀ inp out,
      Rv64RunOutcome init1 haltAddr extractPub inp out ↔
      Rv64RunOutcome init2 haltAddr extractPub inp out := by
  intro inp out
  constructor
  · rintro ⟨steps, s1', hrun1, hh1, hout1, hcost1⟩
    obtain ⟨s2', hrun2, hfin⟩ :=
      stepNWithObs_independent_of_entropy_same (hnoSeed inp) (hsame inp) hrun1
    exact ⟨steps, s2', hrun2, hfin.2.2.2.1.symm.trans hh1,
      hout1.trans (hextract _ _ hfin).symm, hcost1.trans hfin.2.2.2.2.1⟩
  · rintro ⟨steps, s2', hrun2, hh2, hout2, hcost2⟩
    have hns2 : CodeNoSeed (init2 inp).code := by
      rw [(hsame inp).2.2.1.symm]; exact hnoSeed inp
    obtain ⟨s1', hrun1, hfin⟩ :=
      stepNWithObs_independent_of_entropy_same hns2 (sameNonEntropy_symm (hsame inp)) hrun2
    exact ⟨steps, s1', hrun1, hfin.2.2.2.1.symm.trans hh2,
      hout2.trans (hextract _ _ hfin).symm, hcost2.trans hfin.2.2.2.2.1⟩

private theorem declassifyingNI_of_outcome_iff {In PubOut Decl : Type}
    {publicEq : In → In → Prop} {declFn : In → Decl}
    {R1 R2 : In → RunOutcome PubOut → Prop}
    (hiff : ∀ inp out, R1 inp out ↔ R2 inp out)
    (h : DeclassifyingNI publicEq declFn R1) :
    DeclassifyingNI publicEq declFn R2 := by
  refine ⟨fun i1 i2 hp hd => ?_, fun i1 i2 o1 o2 hp hd h1 h2 => ?_⟩
  · have ht := h.1 i1 i2 hp hd
    constructor
    · rintro ⟨o1, ho1⟩
      obtain ⟨o2, ho2⟩ := ht.mp ⟨o1, (hiff i1 o1).mpr ho1⟩
      exact ⟨o2, (hiff i2 o2).mp ho2⟩
    · rintro ⟨o2, ho2⟩
      obtain ⟨o1, ho1⟩ := ht.mpr ⟨o2, (hiff i2 o2).mpr ho2⟩
      exact ⟨o1, (hiff i1 o1).mp ho1⟩
  · exact h.2 i1 i2 o1 o2 hp hd ((hiff i1 o1).mpr h1) ((hiff i2 o2).mpr h2)

private theorem constantTimeNI_of_outcome_iff {In PubOut : Type}
    {publicEq : In → In → Prop}
    {R1 R2 : In → RunOutcome PubOut → Prop}
    (hiff : ∀ inp out, R1 inp out ↔ R2 inp out)
    (h : ConstantTimeNI publicEq R1) :
    ConstantTimeNI publicEq R2 := by
  refine ⟨fun i1 i2 hp => ?_, fun i1 i2 o1 o2 hp h1 h2 => ?_⟩
  · have ht := h.1 i1 i2 hp
    constructor
    · rintro ⟨o1, ho1⟩
      obtain ⟨o2, ho2⟩ := ht.mp ⟨o1, (hiff i1 o1).mpr ho1⟩
      exact ⟨o2, (hiff i2 o2).mp ho2⟩
    · rintro ⟨o2, ho2⟩
      obtain ⟨o1, ho1⟩ := ht.mpr ⟨o2, (hiff i2 o2).mpr ho2⟩
      exact ⟨o1, (hiff i1 o1).mp ho1⟩
  · exact h.2 i1 i2 o1 o2 hp ((hiff i1 o1).mpr h1) ((hiff i2 o2).mpr h2)

private theorem initV3PureState_sameNonEntropy (d : V3PureSpec) (words : List InstWord)
    (inp : List V3Val) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initV3PureState d words inp t)
      (initV3PureState d words inp t hwEnt hwOpst) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initV3MachineState_sameNonEntropy (d : V3MachineSpec) (words : List InstWord)
    (st : List V3Val) (cmd : Word) (args : List V3Val) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initV3MachineState d words st cmd args t)
      (initV3MachineState d words st cmd args t hwEnt hwOpst) := by
  unfold initV3MachineState
  cases t with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some tape =>
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initV3MachineState_code (d : V3MachineSpec) (words : List InstWord)
    (st : List V3Val) (cmd : Word) (args : List V3Val) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    (initV3MachineState d words st cmd args t hwEnt hwOpst).code = loadWords CODE_BASE words := by
  unfold initV3MachineState
  cases t with
  | none => rfl
  | some tape =>
    dsimp only
    split <;> rfl

private theorem initV3StreamState_sameNonEntropy (d : V3StreamSpec) (words : List InstWord)
    (st inp : List V3Val) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initV3StreamState d words st inp t)
      (initV3StreamState d words st inp t hwEnt hwOpst) := by
  unfold initV3StreamState
  cases t with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some tape =>
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initV3StreamState_code (d : V3StreamSpec) (words : List InstWord)
    (st inp : List V3Val) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    (initV3StreamState d words st inp t hwEnt hwOpst).code = loadWords CODE_BASE words := by
  unfold initV3StreamState
  cases t with
  | none => rfl
  | some tape =>
    dsimp only
    split <;> rfl

private theorem initV3RecoverState_sameNonEntropy (d : V3MachineSpec) (words : List InstWord)
    (ws : List Word) (recoverCmd : Word) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initV3RecoverState d words ws recoverCmd t)
      (initV3RecoverState d words ws recoverCmd t hwEnt hwOpst) := by
  unfold initV3RecoverState
  cases t with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some tape =>
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initV3RecoverState_code (d : V3MachineSpec) (words : List InstWord)
    (ws : List Word) (recoverCmd : Word) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    (initV3RecoverState d words ws recoverCmd t hwEnt hwOpst).code = loadWords CODE_BASE words := by
  unfold initV3RecoverState
  cases t with
  | none => rfl
  | some tape =>
    dsimp only
    split <;> rfl

/-! ### Seed-Free (`CodeNoSeed`) Constructor Helpers for All 7 `V3Spec` Kinds -/

/-- Lift any seed-free default-tape pure hyperproperty proof to universal `(hwEnt, hwOpst)`. -/
theorem v3PureHyperObligation_of_noSeed {d : V3PureSpec} {words : List InstWord}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hniDef :
      if !v3PureHasSecret d then True
      else if d.entropies.isEmpty then
        ConstantTimeNI
          (fun in1 in2 =>
            v3PureDomain d in1 ∧ v3PureDomain d in2 ∧
            projectPublicDecls d.structs d.enums d.inputs in1 =
              projectPublicDecls d.structs d.enums d.inputs in2)
          (Rv64RunOutcome
            (fun inp => initV3PureState d words inp none)
            HALT_ADDR
            (fun s' => (decodeV3PureOut d s').map (projectPublicDecls d.structs d.enums d.outputs)))
      else
        ∀ tape : EntropyTape,
          ConstantTimeNI
            (fun in1 in2 =>
              v3PureDomain d in1 ∧ v3PureDomain d in2 ∧
              projectPublicDecls d.structs d.enums d.inputs in1 =
                projectPublicDecls d.structs d.enums d.inputs in2)
            (Rv64RunOutcome
              (fun inp => initV3PureState d words inp (some tape))
              HALT_ADDR
              (fun s' => (decodeV3PureOut d s').map (projectPublicDecls d.structs d.enums d.outputs))))
    (hclausesDef : ∀ hc ∈ d.hypers,
      if d.entropies.isEmpty then
        ∀ (in1 in2 : List V3Val) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List V3Val),
          v3PureDomain d in1 → v3PureDomain d in2 →
          stepNWithObs steps1 (initV3PureState d words in1 none) = some (s1', tr1) →
          stepNWithObs steps2 (initV3PureState d words in2 none) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeV3PureOut d s1' = some out1 → decodeV3PureOut d s2' = some out2 →
          evalV3Pred
            { vars    := v3HyperRunBindings hc.run1 (projectPublicDecls d.structs d.enums d.inputs in1) []
                           (projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            v3EntropyBindings d.entropies none)
                           tr1 s1'.cost [] (v3EntropyExogenousVal d.entropies none) ++
                         v3HyperRunBindings hc.run2 (projectPublicDecls d.structs d.enums d.inputs in2) []
                           (projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            v3EntropyBindings d.entropies none)
                           tr2 s2'.cost [] (v3EntropyExogenousVal d.entropies none) ++
                         evalV3Params d.structs d.enums d.defs d.params
              defs    := d.defs
              structs := d.structs
              enums   := d.enums }
            hc.body
      else
        ∀ (tape1 tape2 : EntropyTape) (in1 in2 : List V3Val) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List V3Val),
          v3PureDomain d in1 → v3PureDomain d in2 →
          stepNWithObs steps1 (initV3PureState d words in1 (some tape1)) = some (s1', tr1) →
          stepNWithObs steps2 (initV3PureState d words in2 (some tape2)) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeV3PureOut d s1' = some out1 → decodeV3PureOut d s2' = some out2 →
          evalV3Pred
            { vars    := v3HyperRunBindings hc.run1 (projectPublicDecls d.structs d.enums d.inputs in1) []
                           (projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            v3EntropyBindings d.entropies (some tape1))
                           tr1 s1'.cost [] (v3EntropyExogenousVal d.entropies (some tape1)) ++
                         v3HyperRunBindings hc.run2 (projectPublicDecls d.structs d.enums d.inputs in2) []
                           (projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            v3EntropyBindings d.entropies (some tape2))
                           tr2 s2'.cost [] (v3EntropyExogenousVal d.entropies (some tape2)) ++
                         evalV3Params d.structs d.enums d.defs d.params
              defs    := d.defs
              structs := d.structs
              enums   := d.enums }
            hc.body) :
    v3PureHyperObligation d words := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  constructor
  · by_cases hsec : (!v3PureHasSecret d) = true
    · simp only [hsec, ↓reduceIte]
    · simp only [hsec] at hniDef ⊢
      by_cases hent : d.entropies.isEmpty = true
      · simp only [hent, ↓reduceIte] at hniDef ⊢
        intro hwEnt hwOpst
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun _ => hcode)
            (fun inp => initV3PureState_sameNonEntropy d words inp none hwEnt hwOpst)
            (fun _ _ h => by simp [decodeV3PureOut_sameNonEntropy h]))
          hniDef
      · simp only [hent] at hniDef ⊢
        intro hwEnt hwOpst tape
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun _ => hcode)
            (fun inp => initV3PureState_sameNonEntropy d words inp (some tape) hwEnt hwOpst)
            (fun _ _ h => by simp [decodeV3PureOut_sameNonEntropy h]))
          (hniDef tape)
  · intro hc hmem
    have hcl := hclausesDef hc hmem
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hcl ⊢
      intro hwEnt1 hwEnt2 hwOpst1 hwOpst2 in1 in2 k1 k2 s1' s2' tr1 tr2 out1 out2 hd1 hd2 hr1 hr2 hh1 hh2 hdec1 hdec2
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initV3PureState_sameNonEntropy d words in1 none hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initV3PureState_sameNonEntropy d words in2 none hwEnt2 hwOpst2)) hr2
      have hres := hcl in1 in2 k1 k2 d1' d2' tr1 tr2 out1 out2 hd1 hd2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeV3PureOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeV3PureOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
    · simp only [hent] at hcl ⊢
      intro tape1 tape2 hwEnt1 hwEnt2 hwOpst1 hwOpst2 in1 in2 k1 k2 s1' s2' tr1 tr2 out1 out2 hd1 hd2 hr1 hr2 hh1 hh2 hdec1 hdec2
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initV3PureState_sameNonEntropy d words in1 (some tape1) hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initV3PureState_sameNonEntropy d words in2 (some tape2) hwEnt2 hwOpst2)) hr2
      have hres := hcl tape1 tape2 in1 in2 k1 k2 d1' d2' tr1 tr2 out1 out2 hd1 hd2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeV3PureOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeV3PureOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres

/-- Lift any seed-free default-tape `V3PureSpec` proof to `TotalCorrectV3Spec (.pure d)`
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectV3Spec_pure_of_noSeed {d : V3PureSpec} {words : List InstWord} {cb : CostBound}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : v3PureHyperObligation d words)
    (hdef : ∀ (inp : List V3Val),
      v3PureDomain d inp →
      (v3PureEncodeInputs d inp).1.length ≤ V3_IN_MAX_WORDS ∧
      (v3PureEncodeInputs d inp).2.length ≤ 5 ∧
      if d.entropies.isEmpty then
        ∃ steps s' out,
          stepN steps (initV3PureState d words inp none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3PureInputSize d inp)) ∧
          decodeV3PureOut d s' = some out ∧
          v3PureSpecHolds d inp out none
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initV3PureState d words inp (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3PureInputSize d inp)) ∧
            decodeV3PureOut d s' = some out ∧
            v3PureSpecHolds d inp out (some tape)) :
    TotalCorrectV3Spec (.pure d) words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hhyp, fun inp hwEnt hwOpst hdom => ?_⟩
  obtain ⟨hmemLen, hmetaLen, hrun⟩ := hdef inp hdom
  refine ⟨hmemLen, hmetaLen, ?_⟩
  by_cases hent : d.entropies.isEmpty = true
  · simp only [hent, ↓reduceIte] at hrun ⊢
    obtain ⟨steps, s', out, hr, hh, hcost, hdec, hsem⟩ := hrun
    obtain ⟨s2', hr2, _, _, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hcode hr hwEnt hwOpst
    exact ⟨steps, s2', out, hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
      (decodeV3PureOut_sameNonEntropy hfin).trans hdec, hsem⟩
  · simp only [hent] at hrun ⊢
    intro tape
    obtain ⟨steps, s', out, hr, hh, hcost, hdec, hsem⟩ := hrun tape
    obtain ⟨s2', hr2, _, _, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hcode hr hwEnt hwOpst
    exact ⟨steps, s2', out, hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
      (decodeV3PureOut_sameNonEntropy hfin).trans hdec, hsem⟩

/-- Lift any seed-free default-tape machine hyperproperty proof to universal `(hwEnt, hwOpst)`. -/
theorem v3MachineHyperObligation_of_noSeed {d : V3MachineSpec} {words : List InstWord}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hniDef :
      if d.hypers.isEmpty && !v3MachineHasSecret d then True
      else if d.entropies.isEmpty then
        ∀ cmd : Word,
          DeclassifyingNI
            (fun c1 c2 => c1.cmd = cmd ∧ v3MachinePublicEq d c1 c2)
            (fun c => v3MachineDeclassify d c none)
            (Rv64RunOutcome
              (fun c => initV3MachineState d words c.st c.cmd c.args none)
              HALT_ADDR
              (v3MachineExtractPub d (v3CmdOkTy d cmd)))
      else
        ∀ (tape : EntropyTape) (cmd : Word),
          DeclassifyingNI
            (fun c1 c2 => c1.cmd = cmd ∧ v3MachinePublicEq d c1 c2)
            (fun c => v3MachineDeclassify d c (some tape))
            (Rv64RunOutcome
              (fun c => initV3MachineState d words c.st c.cmd c.args (some tape))
              HALT_ADDR
              (v3MachineExtractPub d (v3CmdOkTy d cmd))))
    (hclausesDef : ∀ hc ∈ d.hypers,
      if d.entropies.isEmpty then
        ∀ (c1 c2 : V3MachineCall) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          v3MachineDomain d c1.st → v3MachineDomain d c2.st →
          v3CmdArgsValid d c1.cmd c1.args → v3CmdArgsValid d c2.cmd c2.args →
          stepNWithObs steps1 (initV3MachineState d words c1.st c1.cmd c1.args none) = some (s1', tr1) →
          stepNWithObs steps2 (initV3MachineState d words c2.st c2.cmd c2.args none) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          let pubSt1 := projectPublicState d.structs d.enums d.states c1.st
          let pubSt2 := projectPublicState d.structs d.enums d.states c2.st
          let pubIn1 := .u64 c1.cmd :: pubSt1 ++
            ((lookupV3Handler d.handlers c1.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c1.args)).getD []
          let pubIn2 := .u64 c2.cmd :: pubSt2 ++
            ((lookupV3Handler d.handlers c2.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c2.args)).getD []
          let ext1 := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s1'
          let ext2 := v3MachineExtractPub d (v3CmdOkTy d c2.cmd) s2'
          let pubOut1 := [.u64 ext1.1, ext1.2.1.getD .unit, .u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
          let pubOut2 := [.u64 ext2.1, ext2.2.1.getD .unit, .u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
          let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st ++
                        v3EntropyBindings d.entropies none
          let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st ++
                        v3EntropyBindings d.entropies none
          evalV3Pred
            { vars    := v3HyperRunBindings hc.run1 pubIn1 ((v3MachineDeclassify d c1 none).map Prod.snd)
                           pubOut1 named1 tr1 s1'.cost pubSt1 (v3EntropyExogenousVal d.entropies none) ++
                         v3HyperRunBindings hc.run2 pubIn2 ((v3MachineDeclassify d c2 none).map Prod.snd)
                           pubOut2 named2 tr2 s2'.cost pubSt2 (v3EntropyExogenousVal d.entropies none) ++
                         evalV3Params d.structs d.enums d.defs d.params
              defs    := d.defs
              structs := d.structs
              enums   := d.enums }
            hc.body
      else
        ∀ (tape1 tape2 : EntropyTape) (c1 c2 : V3MachineCall) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          v3MachineDomain d c1.st → v3MachineDomain d c2.st →
          v3CmdArgsValid d c1.cmd c1.args → v3CmdArgsValid d c2.cmd c2.args →
          stepNWithObs steps1 (initV3MachineState d words c1.st c1.cmd c1.args (some tape1)) = some (s1', tr1) →
          stepNWithObs steps2 (initV3MachineState d words c2.st c2.cmd c2.args (some tape2)) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          let pubSt1 := projectPublicState d.structs d.enums d.states c1.st
          let pubSt2 := projectPublicState d.structs d.enums d.states c2.st
          let pubIn1 := .u64 c1.cmd :: pubSt1 ++
            ((lookupV3Handler d.handlers c1.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c1.args)).getD []
          let pubIn2 := .u64 c2.cmd :: pubSt2 ++
            ((lookupV3Handler d.handlers c2.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c2.args)).getD []
          let ext1 := v3MachineExtractPub d (v3CmdOkTy d c1.cmd) s1'
          let ext2 := v3MachineExtractPub d (v3CmdOkTy d c2.cmd) s2'
          let pubOut1 := [.u64 ext1.1, ext1.2.1.getD .unit, .u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
          let pubOut2 := [.u64 ext2.1, ext2.2.1.getD .unit, .u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
          let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st ++
                        v3EntropyBindings d.entropies (some tape1)
          let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st ++
                        v3EntropyBindings d.entropies (some tape2)
          evalV3Pred
            { vars    := v3HyperRunBindings hc.run1 pubIn1 ((v3MachineDeclassify d c1 (some tape1)).map Prod.snd)
                           pubOut1 named1 tr1 s1'.cost pubSt1 (v3EntropyExogenousVal d.entropies (some tape1)) ++
                         v3HyperRunBindings hc.run2 pubIn2 ((v3MachineDeclassify d c2 (some tape2)).map Prod.snd)
                           pubOut2 named2 tr2 s2'.cost pubSt2 (v3EntropyExogenousVal d.entropies (some tape2)) ++
                         evalV3Params d.structs d.enums d.defs d.params
              defs    := d.defs
              structs := d.structs
              enums   := d.enums }
            hc.body) :
    v3MachineHyperObligation d words := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  constructor
  · by_cases hskip : (d.hypers.isEmpty && !v3MachineHasSecret d) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip] at hniDef ⊢
      by_cases hent : d.entropies.isEmpty = true
      · simp only [hent, ↓reduceIte] at hniDef ⊢
        intro hwEnt hwOpst cmd
        exact declassifyingNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun c => by rw [initV3MachineState_code]; exact hcode)
            (fun c => initV3MachineState_sameNonEntropy d words c.st c.cmd c.args none hwEnt hwOpst)
            (fun _ _ h => v3MachineExtractPub_sameNonEntropy h))
          (hniDef cmd)
      · simp only [hent] at hniDef ⊢
        intro hwEnt hwOpst tape cmd
        exact declassifyingNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun c => by rw [initV3MachineState_code]; exact hcode)
            (fun c => initV3MachineState_sameNonEntropy d words c.st c.cmd c.args (some tape) hwEnt hwOpst)
            (fun _ _ h => v3MachineExtractPub_sameNonEntropy h))
          (hniDef tape cmd)
  · intro hc hmem
    have hcl := hclausesDef hc hmem
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hcl ⊢
      intro hwEnt1 hwEnt2 hwOpst1 hwOpst2 c1 c2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2
      have hns1 : CodeNoSeed (initV3MachineState d words c1.st c1.cmd c1.args none hwEnt1 hwOpst1).code := by
        rw [initV3MachineState_code]; exact hcode
      have hns2 : CodeNoSeed (initV3MachineState d words c2.st c2.cmd c2.args none hwEnt2 hwOpst2).code := by
        rw [initV3MachineState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initV3MachineState_sameNonEntropy d words c1.st c1.cmd c1.args none hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initV3MachineState_sameNonEntropy d words c2.st c2.cmd c2.args none hwEnt2 hwOpst2)) hr2
      have hres := hcl c1 c2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
      have he1 := v3MachineExtractPub_sameNonEntropy (d := d) (okTy := v3CmdOkTy d c1.cmd) hfin1
      have he2 := v3MachineExtractPub_sameNonEntropy (d := d) (okTy := v3CmdOkTy d c2.cmd) hfin2
      simpa [he1, he2, hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
    · simp only [hent] at hcl ⊢
      intro tape1 tape2 hwEnt1 hwEnt2 hwOpst1 hwOpst2 c1 c2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2
      have hns1 : CodeNoSeed (initV3MachineState d words c1.st c1.cmd c1.args (some tape1) hwEnt1 hwOpst1).code := by
        rw [initV3MachineState_code]; exact hcode
      have hns2 : CodeNoSeed (initV3MachineState d words c2.st c2.cmd c2.args (some tape2) hwEnt2 hwOpst2).code := by
        rw [initV3MachineState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initV3MachineState_sameNonEntropy d words c1.st c1.cmd c1.args (some tape1) hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initV3MachineState_sameNonEntropy d words c2.st c2.cmd c2.args (some tape2) hwEnt2 hwOpst2)) hr2
      have hres := hcl tape1 tape2 c1 c2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
      have he1 := v3MachineExtractPub_sameNonEntropy (d := d) (okTy := v3CmdOkTy d c1.cmd) hfin1
      have he2 := v3MachineExtractPub_sameNonEntropy (d := d) (okTy := v3CmdOkTy d c2.cmd) hfin2
      simpa [he1, he2, hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres

/-- Lift any seed-free default-tape recovery obligation to universal `(hwEnt, hwOpst)`. -/
theorem v3MachineRecoverObligation_of_noSeed {d : V3MachineSpec} {words : List InstWord}
    {cb : CostBound}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ rc ∈ d.recovers,
      ∃ (recoverCmd : Word) (stepFn : List Word → List Word),
        (match rc.viaHandler with
         | some hName => ∃ h ∈ d.handlers, h.name = hName ∧ recoverCmd = BitVec.ofNat 64 h.cmdId
         | none       => ∃ h ∈ d.handlers, recoverCmd = BitVec.ofNat 64 h.cmdId) ∧
        Wrela.Core.RelationsAndOwnership.SelfStabilizing rc.steps
          (fun ws => ws.length = v3MachineStateWordLen d →
            ∃ st rem,
              decodeV3State d.structs d.enums d.states ws = some (st, rem) ∧
              rem.all (· == 0#64) = true ∧
              v3MachineDomain d st)
          stepFn ∧
        (∀ ws : List Word, ws.length = v3MachineStateWordLen d →
          (stepFn ws).length = v3MachineStateWordLen d) ∧
        ∀ ws : List Word,
          ws.length = v3MachineStateWordLen d →
          if d.entropies.isEmpty then
            ∃ steps s',
              stepN steps (initV3RecoverState d words ws recoverCmd none) = some s' ∧
              s'.pc = HALT_ADDR ∧
              s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
              readOutWords s'.mem (v3MachineStateWordLen d) = stepFn ws
          else
            ∀ tape : EntropyTape,
              ∃ steps s',
                stepN steps (initV3RecoverState d words ws recoverCmd (some tape)) = some s' ∧
                s'.pc = HALT_ADDR ∧
                s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
                readOutWords s'.mem (v3MachineStateWordLen d) = stepFn ws) :
    v3MachineRecoverObligation d words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  intro rc hrc
  obtain ⟨recoverCmd, stepFn, hcmd, hstab, hlenFn, hrun⟩ := hdef rc hrc
  refine ⟨recoverCmd, stepFn, hcmd, hstab, hlenFn, fun ws hwEnt hwOpst hwsLen => ?_⟩
  have hstep := hrun ws hwsLen
  by_cases hent : d.entropies.isEmpty = true
  · simp only [hent, ↓reduceIte] at hstep ⊢
    obtain ⟨steps, s', hr, hh, hcost, hout⟩ := hstep
    have hns : CodeNoSeed (initV3RecoverState d words ws recoverCmd none).code := by
      rw [initV3RecoverState_code]; exact hcode
    have hEq : initV3RecoverState d words ws recoverCmd none hwEnt hwOpst =
        { initV3RecoverState d words ws recoverCmd none with
          entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
    obtain ⟨s2', hr2, _, hmem, hh2, hcost2, _⟩ := stepN_independent_of_entropy hns hr hwEnt hwOpst
    exact ⟨steps, s2', by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, by rw [hmem]; exact hout⟩
  · simp only [hent] at hstep ⊢
    intro tape
    obtain ⟨steps, s', hr, hh, hcost, hout⟩ := hstep tape
    have hns : CodeNoSeed (initV3RecoverState d words ws recoverCmd (some tape)).code := by
      rw [initV3RecoverState_code]; exact hcode
    have hEq : initV3RecoverState d words ws recoverCmd (some tape) hwEnt hwOpst =
        { initV3RecoverState d words ws recoverCmd (some tape) with
          entropyTape := hwEnt, seedOpstTape := hwOpst } := by
      unfold initV3RecoverState; dsimp only; split <;> rfl
    obtain ⟨s2', hr2, _, hmem, hh2, hcost2, _⟩ := stepN_independent_of_entropy hns hr hwEnt hwOpst
    exact ⟨steps, s2', by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, by rw [hmem]; exact hout⟩

/-- Lift any seed-free default-tape `V3MachineSpec` proof to `TotalCorrectV3Machine d words cb`
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectV3Machine_of_noSeed {d : V3MachineSpec} {words : List InstWord} {cb : CostBound}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : v3MachineHyperObligation d words)
    (hrec : v3MachineRecoverObligation d words cb)
    (hext : v3MachineExternObligation d)
    (htraceDef : ∀ (st : List V3Val) (tr : List V3EffectEvent) (cmd : Word) (args : List V3Val)
       (steps : Nat) (s' : MachineState) (out : V3MachineOut),
      ReachableTraceFromInitV3 d st tr →
      v3CmdArgsValid d cmd args →
      if d.entropies.isEmpty then
        stepN steps (initV3MachineState d words st cmd args none) = some s' →
        s'.pc = HALT_ADDR →
        decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out →
        v3MachineDomainTrace d out.postState (tr ++ out.effects)
      else
        ∀ tape : EntropyTape,
          stepN steps (initV3MachineState d words st cmd args (some tape)) = some s' →
          s'.pc = HALT_ADDR →
          decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out →
          v3MachineDomainTrace d out.postState (tr ++ out.effects))
    (hdef : ∀ (st : List V3Val) (cmd : Word) (args : List V3Val),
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
          denoteV3MachineValid d st cmd args out none
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initV3MachineState d words st cmd args (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3MachineStateSize d)) ∧
            (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
            decodeV3MachineOut d (v3CmdOkTy d cmd) s' = some out ∧
            v3MachineDomain d out.postState ∧
            denoteV3MachineValid d st cmd args out (some tape)) :
    TotalCorrectV3Machine d words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hhyp, hrec, hext, ?_, ?_⟩
  · intro hwEnt hwOpst st tr cmd args steps s' out hreach hargs
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte]
      intro hr hh hdec
      have hns : CodeNoSeed (initV3MachineState d words st cmd args none hwEnt hwOpst).code := by
        rw [initV3MachineState_code]; exact hcode
      have hEq : initV3MachineState d words st cmd args none =
          { initV3MachineState d words st cmd args none hwEnt hwOpst with
            entropyTape := fun _ => 0#64, seedOpstTape := fun _ => .es16 } := rfl
      obtain ⟨d', hdr, _, _, hdh, _, hfin⟩ :=
        stepN_independent_of_entropy hns hr (fun _ => 0#64) (fun _ => .es16)
      have ht := htraceDef st tr cmd args steps d' out hreach hargs
      simp only [hent, ↓reduceIte] at ht
      exact ht (by rw [hEq]; exact hdr) (hdh.trans hh) ((decodeV3MachineOut_sameNonEntropy hfin).trans hdec)
    · simp only [hent]
      intro tape hr hh hdec
      have hns : CodeNoSeed (initV3MachineState d words st cmd args (some tape) hwEnt hwOpst).code := by
        rw [initV3MachineState_code]; exact hcode
      have hEq : initV3MachineState d words st cmd args (some tape) =
          { initV3MachineState d words st cmd args (some tape) hwEnt hwOpst with
            entropyTape := fun _ => 0#64, seedOpstTape := fun _ => .es16 } := by
        unfold initV3MachineState; dsimp only; split <;> rfl
      obtain ⟨d', hdr, _, _, hdh, _, hfin⟩ :=
        stepN_independent_of_entropy hns hr (fun _ => 0#64) (fun _ => .es16)
      have ht := htraceDef st tr cmd args steps d' out hreach hargs
      simp only [hent] at ht
      exact ht tape (by rw [hEq]; exact hdr) (hdh.trans hh) ((decodeV3MachineOut_sameNonEntropy hfin).trans hdec)
  · intro st cmd args hwEnt hwOpst hdom hargs
    have hstep := hdef st cmd args hdom hargs
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hstep ⊢
      obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hstep
      have hns : CodeNoSeed (initV3MachineState d words st cmd args none).code := by
        rw [initV3MachineState_code]; exact hcode
      have hEq : initV3MachineState d words st cmd args none hwEnt hwOpst =
          { initV3MachineState d words st cmd args none with
            entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
      obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
        stepN_independent_of_entropy hns hr hwEnt hwOpst
      have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
      exact ⟨steps, s2', out, by rw [hEq]; exact hr2, hh2.trans hh,
        by rw [hcost2]; exact hcost, by rw [hx12]; exact heff,
        (decodeV3MachineOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩
    · simp only [hent] at hstep ⊢
      intro tape
      obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hstep tape
      have hns : CodeNoSeed (initV3MachineState d words st cmd args (some tape)).code := by
        rw [initV3MachineState_code]; exact hcode
      have hEq : initV3MachineState d words st cmd args (some tape) hwEnt hwOpst =
          { initV3MachineState d words st cmd args (some tape) with
            entropyTape := hwEnt, seedOpstTape := hwOpst } := by
        unfold initV3MachineState; dsimp only; split <;> rfl
      obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
        stepN_independent_of_entropy hns hr hwEnt hwOpst
      have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
      exact ⟨steps, s2', out, by rw [hEq]; exact hr2, hh2.trans hh,
        by rw [hcost2]; exact hcost, by rw [hx12]; exact heff,
        (decodeV3MachineOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩

/-- Lift any seed-free default-tape stream hyperproperty proof to universal `(hwEnt, hwOpst)`. -/
theorem v3StreamHyperObligation_of_noSeed {d : V3StreamSpec} {words : List InstWord}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hniDef :
      if !v3StreamHasSecret d && d.hypers.isEmpty then True
      else if d.entropies.isEmpty then
        ConstantTimeNI
          (fun (p1 p2 : List V3Val × List V3Val) =>
            v3StreamDomain d p1.1 ∧ v3StreamDomain d p2.1 ∧
            v3StreamInputsAdmissible d p1.1 p1.2 none ∧ v3StreamInputsAdmissible d p2.1 p2.2 none ∧
            projectPublicState d.structs d.enums d.states p1.1 =
              projectPublicState d.structs d.enums d.states p2.1 ∧
            projectPublicDecls d.structs d.enums d.inputs p1.2 =
              projectPublicDecls d.structs d.enums d.inputs p2.2)
          (Rv64RunOutcome
            (fun p => initV3StreamState d words p.1 p.2 none)
            HALT_ADDR
            (fun s' => (decodeV3StreamOut d s').map (fun q =>
              (projectPublicState d.structs d.enums d.states q.1,
               projectPublicDecls d.structs d.enums d.outputs q.2))))
      else
        ∀ tape : EntropyTape,
          ConstantTimeNI
            (fun (p1 p2 : List V3Val × List V3Val) =>
              v3StreamDomain d p1.1 ∧ v3StreamDomain d p2.1 ∧
              v3StreamInputsAdmissible d p1.1 p1.2 (some tape) ∧
              v3StreamInputsAdmissible d p2.1 p2.2 (some tape) ∧
              projectPublicState d.structs d.enums d.states p1.1 =
                projectPublicState d.structs d.enums d.states p2.1 ∧
              projectPublicDecls d.structs d.enums d.inputs p1.2 =
                projectPublicDecls d.structs d.enums d.inputs p2.2)
            (Rv64RunOutcome
              (fun p => initV3StreamState d words p.1 p.2 (some tape))
              HALT_ADDR
              (fun s' => (decodeV3StreamOut d s').map (fun q =>
                (projectPublicState d.structs d.enums d.states q.1,
                 projectPublicDecls d.structs d.enums d.outputs q.2)))))
    (hclausesDef : ∀ hc ∈ d.hypers,
      if d.entropies.isEmpty then
        ∀ (st1 inp1 st2 inp2 st1' out1 st2' out2 : List V3Val)
          (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          v3StreamDomain d st1 → v3StreamDomain d st2 →
          v3StreamInputsAdmissible d st1 inp1 none → v3StreamInputsAdmissible d st2 inp2 none →
          stepNWithObs steps1 (initV3StreamState d words st1 inp1 none) = some (s1', tr1) →
          stepNWithObs steps2 (initV3StreamState d words st2 inp2 none) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeV3StreamOut d s1' = some (st1', out1) →
          decodeV3StreamOut d s2' = some (st2', out2) →
          let pubSt1 := projectPublicState d.structs d.enums d.states st1
          let pubSt2 := projectPublicState d.structs d.enums d.states st2
          evalV3Pred
            { vars    := v3HyperRunBindings hc.run1 (pubSt1 ++ projectPublicDecls d.structs d.enums d.inputs inp1) []
                           (projectPublicState d.structs d.enums d.states st1' ++
                            projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st1 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            v3EntropyBindings d.entropies none)
                           tr1 s1'.cost pubSt1 (v3EntropyExogenousVal d.entropies none) ++
                         v3HyperRunBindings hc.run2 (pubSt2 ++ projectPublicDecls d.structs d.enums d.inputs inp2) []
                           (projectPublicState d.structs d.enums d.states st2' ++
                            projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st2 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            v3EntropyBindings d.entropies none)
                           tr2 s2'.cost pubSt2 (v3EntropyExogenousVal d.entropies none) ++
                         evalV3Params d.structs d.enums d.defs d.params
              defs    := d.defs
              structs := d.structs
              enums   := d.enums }
            hc.body
      else
        ∀ (tape1 tape2 : EntropyTape) (st1 inp1 st2 inp2 st1' out1 st2' out2 : List V3Val)
          (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          v3StreamDomain d st1 → v3StreamDomain d st2 →
          v3StreamInputsAdmissible d st1 inp1 (some tape1) →
          v3StreamInputsAdmissible d st2 inp2 (some tape2) →
          stepNWithObs steps1 (initV3StreamState d words st1 inp1 (some tape1)) = some (s1', tr1) →
          stepNWithObs steps2 (initV3StreamState d words st2 inp2 (some tape2)) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeV3StreamOut d s1' = some (st1', out1) →
          decodeV3StreamOut d s2' = some (st2', out2) →
          let pubSt1 := projectPublicState d.structs d.enums d.states st1
          let pubSt2 := projectPublicState d.structs d.enums d.states st2
          evalV3Pred
            { vars    := v3HyperRunBindings hc.run1 (pubSt1 ++ projectPublicDecls d.structs d.enums d.inputs inp1) []
                           (projectPublicState d.structs d.enums d.states st1' ++
                            projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st1 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            v3EntropyBindings d.entropies (some tape1))
                           tr1 s1'.cost pubSt1 (v3EntropyExogenousVal d.entropies (some tape1)) ++
                         v3HyperRunBindings hc.run2 (pubSt2 ++ projectPublicDecls d.structs d.enums d.inputs inp2) []
                           (projectPublicState d.structs d.enums d.states st2' ++
                            projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st2 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            v3EntropyBindings d.entropies (some tape2))
                           tr2 s2'.cost pubSt2 (v3EntropyExogenousVal d.entropies (some tape2)) ++
                         evalV3Params d.structs d.enums d.defs d.params
              defs    := d.defs
              structs := d.structs
              enums   := d.enums }
            hc.body) :
    v3StreamHyperObligation d words := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  constructor
  · by_cases hskip : (!v3StreamHasSecret d && d.hypers.isEmpty) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip] at hniDef ⊢
      by_cases hent : d.entropies.isEmpty = true
      · simp only [hent, ↓reduceIte] at hniDef ⊢
        intro hwEnt hwOpst
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun p => by rw [initV3StreamState_code]; exact hcode)
            (fun p => initV3StreamState_sameNonEntropy d words p.1 p.2 none hwEnt hwOpst)
            (fun _ _ h => by simp [decodeV3StreamOut_sameNonEntropy h]))
          hniDef
      · simp only [hent] at hniDef ⊢
        intro hwEnt hwOpst tape
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun p => by rw [initV3StreamState_code]; exact hcode)
            (fun p => initV3StreamState_sameNonEntropy d words p.1 p.2 (some tape) hwEnt hwOpst)
            (fun _ _ h => by simp [decodeV3StreamOut_sameNonEntropy h]))
          (hniDef tape)
  · intro hc hmem
    have hcl := hclausesDef hc hmem
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hcl ⊢
      intro hwEnt1 hwEnt2 hwOpst1 hwOpst2 st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2 hdec1 hdec2
      have hns1 : CodeNoSeed (initV3StreamState d words st1 inp1 none hwEnt1 hwOpst1).code := by
        rw [initV3StreamState_code]; exact hcode
      have hns2 : CodeNoSeed (initV3StreamState d words st2 inp2 none hwEnt2 hwOpst2).code := by
        rw [initV3StreamState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initV3StreamState_sameNonEntropy d words st1 inp1 none hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initV3StreamState_sameNonEntropy d words st2 inp2 none hwEnt2 hwOpst2)) hr2
      have hres := hcl st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeV3StreamOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeV3StreamOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
    · simp only [hent] at hcl ⊢
      intro tape1 tape2 hwEnt1 hwEnt2 hwOpst1 hwOpst2 st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2 hdec1 hdec2
      have hns1 : CodeNoSeed (initV3StreamState d words st1 inp1 (some tape1) hwEnt1 hwOpst1).code := by
        rw [initV3StreamState_code]; exact hcode
      have hns2 : CodeNoSeed (initV3StreamState d words st2 inp2 (some tape2) hwEnt2 hwOpst2).code := by
        rw [initV3StreamState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initV3StreamState_sameNonEntropy d words st1 inp1 (some tape1) hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initV3StreamState_sameNonEntropy d words st2 inp2 (some tape2) hwEnt2 hwOpst2)) hr2
      have hres := hcl tape1 tape2 st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeV3StreamOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeV3StreamOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres

/-- Lift any seed-free default-tape `V3StreamSpec` proof to `TotalCorrectV3Spec (.stream d)`
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectV3Spec_stream_of_noSeed {d : V3StreamSpec} {words : List InstWord} {cb : CostBound}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hprod : d.productive = true)
    (hinit : ∃ initSt, v3StreamInitState d = some initSt ∧ v3StreamDomain d initSt)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : v3StreamHyperObligation d words)
    (hdef : ∀ (st inp : List V3Val),
      v3StreamDomain d st →
      if d.entropies.isEmpty then
        v3StreamInputsAdmissible d st inp none →
        ∃ steps s' st' out,
          stepN steps (initV3StreamState d words st inp none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (v3StreamInputSize d inp)) ∧
          decodeV3StreamOut d s' = some (st', out) ∧
          v3StreamDomain d st' ∧
          v3StreamStepValid d st inp st' out none
            (if (s'.getReg .x12).toNat ≤ MAX_EFFECTS then readEffects s'.mem (s'.getReg .x12).toNat else [])
      else
        ∀ tape : EntropyTape,
          v3StreamInputsAdmissible d st inp (some tape) →
          ∃ steps s' st' out,
            stepN steps (initV3StreamState d words st inp (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (v3StreamInputSize d inp)) ∧
            decodeV3StreamOut d s' = some (st', out) ∧
            v3StreamDomain d st' ∧
            v3StreamStepValid d st inp st' out (some tape)
              (if (s'.getReg .x12).toNat ≤ MAX_EFFECTS then readEffects s'.mem (s'.getReg .x12).toNat else [])) :
    TotalCorrectV3Spec (.stream d) words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hprod, hinit, hhyp, fun st inp hwEnt hwOpst hdom => ?_⟩
  have hstep := hdef st inp hdom
  by_cases hent : d.entropies.isEmpty = true
  · simp only [hent, ↓reduceIte] at hstep ⊢
    intro hadm
    obtain ⟨steps, s', st', out, hr, hh, hcost, hdec, hdom', hval⟩ := hstep hadm
    have hns : CodeNoSeed (initV3StreamState d words st inp none).code := by
      rw [initV3StreamState_code]; exact hcode
    have hEq : initV3StreamState d words st inp none hwEnt hwOpst =
        { initV3StreamState d words st inp none with entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
    obtain ⟨s2', hr2, hregs, hmem, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hns hr hwEnt hwOpst
    have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
    exact ⟨steps, s2', st', out, by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, (decodeV3StreamOut_sameNonEntropy hfin).trans hdec, hdom',
      by rw [hx12, hmem]; exact hval⟩
  · simp only [hent] at hstep ⊢
    intro tape hadm
    obtain ⟨steps, s', st', out, hr, hh, hcost, hdec, hdom', hval⟩ := hstep tape hadm
    have hns : CodeNoSeed (initV3StreamState d words st inp (some tape)).code := by
      rw [initV3StreamState_code]; exact hcode
    have hEq : initV3StreamState d words st inp (some tape) hwEnt hwOpst =
        { initV3StreamState d words st inp (some tape) with
          entropyTape := hwEnt, seedOpstTape := hwOpst } := by
      unfold initV3StreamState; dsimp only; split <;> rfl
    obtain ⟨s2', hr2, hregs, hmem, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hns hr hwEnt hwOpst
    have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
    exact ⟨steps, s2', st', out, by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, (decodeV3StreamOut_sameNonEntropy hfin).trans hdec, hdom',
      by rw [hx12, hmem]; exact hval⟩

/-- Lift any seed-free default-tape `V3RelateSpec` proof to `TotalCorrectV3Spec (.relate d)`
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectV3Spec_relate_of_noSeed {d : V3RelateSpec} {words : List InstWord} {cb : CostBound}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hrelDef : ∀ a b : V3Val,
      v3RelateHolds d a b →
      let sz := max (v3RelateValSize a) (v3RelateValSize b)
      (∃ stepsF sF,
        stepN stepsF (initV3RelateState d words false a) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval sz) ∧
        decodeV3RelateOut d false sF = some (0#64, some b)) ∧
      (∃ stepsI sI,
        stepN stepsI (initV3RelateState d words true b) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval sz) ∧
        decodeV3RelateOut d true sI = some (0#64, some a)))
    (hrejLDef : ∀ a : V3Val,
      V3Val.hasType d.structs d.enums a d.lhs.ty →
      (¬ ∃ b : V3Val, v3RelateHolds d a b) →
      ∃ stepsF sF,
        stepN stepsF (initV3RelateState d words false a) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval (v3RelateValSize a)) ∧
        decodeV3RelateOut d false sF = some (1#64, none))
    (hrejRDef : ∀ b : V3Val,
      V3Val.hasType d.structs d.enums b d.rhs.ty →
      (¬ ∃ a : V3Val, v3RelateHolds d a b) →
      ∃ stepsI sI,
        stepN stepsI (initV3RelateState d words true b) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval (v3RelateValSize b)) ∧
        decodeV3RelateOut d true sI = some (1#64, none))
    (hrtDef : Wrela.Core.RelationsAndOwnership.RoundTripSound
      { rel := v3RelateHolds d
        fwd := fun v => v3RelateRunBin d words cb false v
        inv := fun v => v3RelateRunBin d words cb true v })
    (hrtsDef : ∀ rt ∈ d.roundtrips,
      let paramBs := evalV3Params d.structs d.enums d.defs d.params
      let envRt : V3Env :=
        { vars      := paramBs
          oldVars   := paramBs
          defs      := d.defs
          structs   := d.structs
          enums     := d.enums
          relateFwd := some (fun v => v3RelateRunBin d words cb false v)
          relateInv := some (fun v => v3RelateRunBin d words cb true v) }
      evalV3Pred envRt rt.body) :
    TotalCorrectV3Spec (.relate d) words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hwEnt hwOpst hrel
    obtain ⟨⟨kF, sF, hrF, hhF, hcF, hdF⟩, ⟨kI, sI, hrI, hhI, hcI, hdI⟩⟩ := hrelDef a b hrel
    obtain ⟨sF2, hrF2, _, _, hhF2, hcF2, hfinF⟩ :=
      stepN_independent_of_entropy hcode hrF hwEnt hwOpst
    obtain ⟨sI2, hrI2, _, _, hhI2, hcI2, hfinI⟩ :=
      stepN_independent_of_entropy hcode hrI hwEnt hwOpst
    exact ⟨⟨kF, sF2, hrF2, hhF2.trans hhF, by rw [hcF2]; exact hcF,
            (decodeV3RelateOut_sameNonEntropy hfinF).trans hdF⟩,
           ⟨kI, sI2, hrI2, hhI2.trans hhI, by rw [hcI2]; exact hcI,
            (decodeV3RelateOut_sameNonEntropy hfinI).trans hdI⟩⟩
  · intro a hwEnt hwOpst hty hno
    obtain ⟨kF, sF, hrF, hhF, hcF, hdF⟩ := hrejLDef a hty hno
    obtain ⟨sF2, hrF2, _, _, hhF2, hcF2, hfinF⟩ :=
      stepN_independent_of_entropy hcode hrF hwEnt hwOpst
    exact ⟨kF, sF2, hrF2, hhF2.trans hhF, by rw [hcF2]; exact hcF,
      (decodeV3RelateOut_sameNonEntropy hfinF).trans hdF⟩
  · intro b hwEnt hwOpst hty hno
    obtain ⟨kI, sI, hrI, hhI, hcI, hdI⟩ := hrejRDef b hty hno
    obtain ⟨sI2, hrI2, _, _, hhI2, hcI2, hfinI⟩ :=
      stepN_independent_of_entropy hcode hrI hwEnt hwOpst
    exact ⟨kI, sI2, hrI2, hhI2.trans hhI, by rw [hcI2]; exact hcI,
      (decodeV3RelateOut_sameNonEntropy hfinI).trans hdI⟩
  · intro hwEnt hwOpst
    have hF : (fun v => v3RelateRunBin d words cb false v hwEnt hwOpst) =
        (fun v => v3RelateRunBin d words cb false v) := by
      funext v; exact v3RelateRunBin_independent_of_entropy hnoSeed false v hwEnt hwOpst
    have hI : (fun v => v3RelateRunBin d words cb true v hwEnt hwOpst) =
        (fun v => v3RelateRunBin d words cb true v) := by
      funext v; exact v3RelateRunBin_independent_of_entropy hnoSeed true v hwEnt hwOpst
    rw [hF, hI]
    exact hrtDef
  · intro hwEnt hwOpst rt hrt
    have hF : (fun v => v3RelateRunBin d words cb false v hwEnt hwOpst) =
        (fun v => v3RelateRunBin d words cb false v) := by
      funext v; exact v3RelateRunBin_independent_of_entropy hnoSeed false v hwEnt hwOpst
    have hI : (fun v => v3RelateRunBin d words cb true v hwEnt hwOpst) =
        (fun v => v3RelateRunBin d words cb true v) := by
      funext v; exact v3RelateRunBin_independent_of_entropy hnoSeed true v hwEnt hwOpst
    simpa [hF, hI] using hrtsDef rt hrt

/-- Lift any seed-free default-tape `V3ProtocolSpec` proof to `TotalCorrectV3Spec (.protocol d)`. -/
theorem totalCorrectV3Spec_protocol_of_noSeed {d : V3ProtocolSpec} {words : List InstWord} {cb : CostBound}
    (hroles : d.roles ≠ [])
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : v3MachineHyperObligation d.toMachineSpec words)
    (hrec : v3MachineRecoverObligation d.toMachineSpec words cb)
    (hext : v3MachineExternObligation d.toMachineSpec)
    (htraceDef : ∀ (st : List V3Val) (tr : List V3EffectEvent) (cmd : Word) (args : List V3Val)
       (steps : Nat) (s' : MachineState) (out : V3MachineOut),
      ReachableTraceFromInitV3 d.toMachineSpec st tr →
      v3CmdArgsValid d.toMachineSpec cmd args →
      stepN steps (initV3MachineState d.toMachineSpec words st cmd args none) = some s' →
      s'.pc = HALT_ADDR →
      decodeV3MachineOut d.toMachineSpec (v3CmdOkTy d.toMachineSpec cmd) s' = some out →
      v3MachineDomainTrace d.toMachineSpec out.postState (tr ++ out.effects))
    (hdef : ∀ (st : List V3Val) (cmd : Word) (args : List V3Val),
      v3MachineDomain d.toMachineSpec st →
      v3CmdArgsValid d.toMachineSpec cmd args →
      ∃ steps s' out,
        stepN steps (initV3MachineState d.toMachineSpec words st cmd args none) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3MachineStateSize d.toMachineSpec)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3MachineOut d.toMachineSpec (v3CmdOkTy d.toMachineSpec cmd) s' = some out ∧
        v3MachineDomain d.toMachineSpec out.postState ∧
        denoteV3MachineValid d.toMachineSpec st cmd args out none) :
    TotalCorrectV3Spec (.protocol d) words cb :=
  ⟨hroles, totalCorrectV3Machine_of_noSeed hvalid hlen hnoSeed hhyp hrec hext htraceDef hdef⟩

/-- Lift any seed-free default-tape `V3ComposeSpec` proof to `TotalCorrectV3Spec (.compose d)`
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectV3Spec_compose_of_noSeed {d : V3ComposeSpec} {words : List InstWord} {cb : CostBound}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hch : d.children ≠ [])
    (hhops : d.maxHops ≤ MAX_HOPS_LIMIT)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (st : List (List V3Val)) (cmd : Word) (args : List V3Val),
      v3ComposeDomain d st →
      v3ComposeCmdArgsValid d cmd args →
      ∃ steps s' out,
        stepN steps (initV3ComposeState d words st cmd args) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3ComposeStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3ComposeOut d cmd s' = some out ∧
        v3ComposeDomain d out.postState ∧
        denoteV3ComposeValid d st cmd args out) :
    TotalCorrectV3Spec (.compose d) words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hch, hhops, fun st cmd args hwEnt hwOpst hdom hargs => ?_⟩
  obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hdef st cmd args hdom hargs
  obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
    stepN_independent_of_entropy hcode hr hwEnt hwOpst
  have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
  exact ⟨steps, s2', out, hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
    by rw [hx12]; exact heff, (decodeV3ComposeOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩

/-- Lift any seed-free default-tape `V3CrnSpec` proof to `TotalCorrectV3Spec (.crn d)`
    universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectV3Spec_crn_of_noSeed {d : V3CrnSpec} {words : List InstWord} {cb : CostBound}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hpop : d.populations ≠ [])
    (hrules : d.rules ≠ [])
    (hwf : v3CrnRulesWellFormed d)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (st : List V3Val) (cmd : Word) (args : List V3Val),
      v3CrnDomain d st →
      v3CmdArgsValid d.toMachineView cmd args →
      ∃ steps s' out,
        stepN steps (initV3MachineState d.toMachineView words st cmd args none) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (v3CrnStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeV3MachineOut d.toMachineView (v3CmdOkTy d.toMachineView cmd) s' = some out ∧
        v3CrnDomain d out.postState ∧
        denoteV3CrnValid d st cmd args out) :
    TotalCorrectV3Spec (.crn d) words cb := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hpop, hrules, hwf, fun st cmd args hwEnt hwOpst hdom hargs => ?_⟩
  obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hdef st cmd args hdom hargs
  have hns : CodeNoSeed (initV3MachineState d.toMachineView words st cmd args none).code := by
    rw [initV3MachineState_code]; exact hcode
  have hEq : initV3MachineState d.toMachineView words st cmd args none hwEnt hwOpst =
      { initV3MachineState d.toMachineView words st cmd args none with
        entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
  obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
    stepN_independent_of_entropy hns hr hwEnt hwOpst
  have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
  exact ⟨steps, s2', out, by rw [hEq]; exact hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
    by rw [hx12]; exact heff, (decodeV3MachineOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩

/-! ### H-1 Live Execution Witness: `ENTROPY_BASE = 0x40014000` Load Under `initV3PureState` -/

/-- Concrete `V3PureSpec` declaring 1 entropy word (`ENTROPY_BASE = 0x40014000`) and 1 `U64` output. -/
def v3EntropyLoadWitnessSpec : V3PureSpec where
  name      := "v3_entropy_base_load_witness"
  params    := []
  structs   := []
  enums     := []
  defs      := []
  vocabs    := []
  inputs    := []
  outputs   := [{ name := "out", ty := .u64 }]
  entropies := [("rng", 1)]
  requires  := []
  ensures   := [.binOp .eq (.var "out") (.index (.var "rng") (.u64Lit 0#64))]
  tie       := .any
  hypers    := []

/-- **H-1 Live Execution Witness (`v3Semantics_entropy_base_load_succeeds`):**
    A binary executing `LD x10, 0(x17); RET` under `initV3PureState` with `some tape`
    against `ENTROPY_BASE = 0x4001_4000#64` succeeds WITHOUT trapping (because `initV3PureState`
    sets `ramEnd := V3_RAM_END = 0x4003_0000#64`), halts cleanly at `HALT_ADDR`, and returns
    `s'.getReg .x10 = tape 0` for ALL `tape`, `hwEnt`, and `hwOpst`! -/
theorem v3Semantics_entropy_base_load_succeeds
    (tape : EntropyTape) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    let prog : List InstWord :=
      [ encode (.LD .x10 .x17 0#12)
      , encode (.JALR .x0 .x1 0#12) ]
    ∃ s',
      stepN 2 (initV3PureState v3EntropyLoadWitnessSpec prog [] (some tape) hwEnt hwOpst) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = tape 0 := by
  intro prog
  let s0 := initV3PureState v3EntropyLoadWitnessSpec prog [] (some tape) hwEnt hwOpst
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encode (.LD .x10 .x17 0#12)) := by
    simpa [s0, initV3PureState, prog] using loadWords_at CODE_BASE prog 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initV3PureState, prog] using loadWords_at CODE_BASE prog 1 (by decide)
  have hx17 : s0.getReg .x17 = ENTROPY_BASE := rfl
  have hram0 : s0.ramEnd = V3_RAM_END := rfl
  have hse0 : ENTROPY_BASE + BitVec.signExtend 64 0#12 = ENTROPY_BASE := by decide
  have haddr : isValidAlignedAddrIn s0.ramEnd (s0.getReg .x17 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [hram0, hx17, hse0]
    decide
  have hst0 := step_LD_in s0 .x10 .x17 0#12 (by rw [hpc0]; exact hc0) haddr
  let s1 := ((s0.setReg .x10 (readDword s0.mem (s0.getReg .x17 + BitVec.signExtend 64 0#12))).setPC
    (s0.pc + 4#64)).addCost { mem := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x1 : s1.getReg .x1 = HALT_ADDR := by
    simp [s1, s0, initV3PureState, MachineState.getReg, MachineState.setReg]
  have hst1 := step_JALR s1 .x0 .x1 0#12 (by rw [hs1pc]; exact hc1) (by rw [hs1x1]; decide)
  let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC
    ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hrd : readDword s0.mem ENTROPY_BASE = tape 0 := by
    have h0 := readDword_writeEntropyWords_same ENTROPY_BASE tape 1 0
      (initMemWords IN_BASE (v3PureEncodeInputs v3EntropyLoadWitnessSpec []).1)
      (by decide) (by decide)
    simpa [s0, initV3PureState, v3EntropyLoadWitnessSpec, totalEntropyWords, effectiveEntropyWordLen] using h0
  have hs1x10 : s1.getReg .x10 = tape 0 := by
    simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
      MachineState.getReg_setReg_same s0 .x10 _ (by decide), hx17, hse0, hrd]
  have hs2x10 : s2.getReg .x10 = tape 0 := by
    simpa [s2, MachineState.getReg, MachineState.setReg] using hs1x10
  refine ⟨s2, ?_, ?_, hs2x10⟩
  · change stepN 2 s0 = some s2
    rw [stepN_cons 1 s0 s1 hst0, stepN_cons 0 s1 s2 hst1, stepN_zero]
  · simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]; decide

/-! ### C-1 Negative Security Theorem: Zkr `seed` Trojan Blocked by `TotalCorrectV3Spec` -/

/-- Simple `V3PureSpec` demanding constant output `y == 0`. -/
def v3ZkrTrojanPureSpec : V3PureSpec where
  name      := "v3_zkr_trojan_pure"
  params    := []
  structs   := []
  enums     := []
  defs      := []
  vocabs    := []
  inputs    := []
  outputs   := [{ name := "y", ty := .u64 }]
  entropies := []
  requires  := []
  ensures   := [.binOp .eq (.var "y") (.u64Lit 0#64)]
  tie       := .any
  hypers    := []

/-- Concrete Zkr `seed` Trojan RV64 binary:
    executes `csrrw x5, seed, x0`, extracts `(seed & 0xffff)` via `slli x5, x5, 48; srli x5, x5, 48`,
    returns benign `0#64` when `(seed & 0xffff) == 0`, and branches to a backdoor returning
    `1#64` (violating `y == 0`) whenever `(seed & 0xffff) != 0`! -/
def v3ZkrSeedTrojanProg : List InstWord :=
  [ encodeExt (.seed .x5)          -- +0:  csrrw x5, seed, x0
  , encode (.SLLI .x5 .x5 48#6)    -- +4:  shift low 16 bits into [63:48]
  , encode (.SRLI .x5 .x5 48#6)    -- +8:  x5 := seed & 0xffff
  , encode (.BNE  .x5 .x0 12#13)   -- +12: if (seed & 0xffff) != 0 -> branch to +24 (backdoor)
  , encode (.ADDI .x10 .x0 0#12)   -- +16: benign path: x10 := 0
  , encode (.JALR .x0 .x1 0#12)    -- +20: return to HALT_ADDR
  , encode (.ADDI .x10 .x0 1#12)   -- +24: backdoor path: x10 := 1 (wrong answer!)
  , encode (.JALR .x0 .x1 0#12) ]  -- +28: return to HALT_ADDR

private theorem v3ZkrTrojanPureSpec_dom_nil :
    v3PureDomain v3ZkrTrojanPureSpec [] :=
  ⟨by decide, (fun p hp => by cases hp), ⟨rfl, fun i hi _ => by cases hi⟩,
   (fun req hreq => by cases hreq)⟩

/-- Demonstration of why the old hardcoded zero-tape `initV3PureState` was exploitable:
    on the fixed zero hardware entropy tape (`hwEnt = fun _ => 0#64`), `v3ZkrSeedTrojanProg`
    halts cleanly in 6 steps at `HALT_ADDR` returning `0#64` and passing `v3PureSpecHolds`! -/
theorem v3ZkrSeedTrojanProg_passes_zero_tape :
    ∃ s',
      stepN 6 (initV3PureState v3ZkrTrojanPureSpec v3ZkrSeedTrojanProg [] none
                (fun _ => 0#64) (fun _ => .es16)) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      decodeV3PureOut v3ZkrTrojanPureSpec s' = some [.u64 0#64] ∧
      v3PureSpecHolds v3ZkrTrojanPureSpec [] [.u64 0#64] none := by
  let s0 := initV3PureState v3ZkrTrojanPureSpec v3ZkrSeedTrojanProg [] none
              (fun _ => 0#64) (fun _ => .es16)
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encodeExt (.seed .x5)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SLLI .x5 .x5 48#6)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.SRLI .x5 .x5 48#6)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.BNE .x5 .x0 12#13)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 3 (by decide)
  have hc4 : s0.code (CODE_BASE + 16#64) = some (encode (.ADDI .x10 .x0 0#12)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 4 (by decide)
  have hc5 : s0.code (CODE_BASE + 20#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 5 (by decide)
  have hst0 := step_SEED_nonzero s0 .x5 (by decide) (by rw [hs0pc]; exact hc0)
  let s1 := ({ ((s0.setReg .x5 (formatSeedWord (s0.seedOpstTape s0.entropyIdx) (s0.entropyTape s0.entropyIdx))).setPC
    (s0.pc + 4#64)).clearLrReservation with entropyIdx := s0.entropyIdx + 1 }).addCost { alu := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x5 : s1.getReg .x5 = 0x80000000#64 := by
    simp [s1, s0, initV3PureState, formatSeedWord, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, MachineState.clearLrReservation, MachineState.addCost]
  have hst1 := step_SLLI s1 .x5 .x5 48#6 (by rw [hs1pc]; exact hc1)
  let s2 := ((s1.setReg .x5 (s1.getReg .x5 <<< (48#6).toNat)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := by
    simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1pc]; decide
  have hs2x5 : s2.getReg .x5 = 0#64 := by
    simp only [s2, hs1x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s1 .x5 _ (by decide)]
    decide
  have hst2 := step_SRLI s2 .x5 .x5 48#6 (by rw [hs2pc]; exact hc2)
  let s3 := ((s2.setReg .x5 (BitVec.ushiftRight (s2.getReg .x5) (48#6).toNat)).setPC
    (s2.pc + 4#64)).addCost { alu := 1 }
  have hs3pc : s3.pc = CODE_BASE + 12#64 := by
    simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2pc]; decide
  have hs3x5 : s3.getReg .x5 = 0#64 := by
    simp only [s3, hs2x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s2 .x5 _ (by decide)]
    decide
  have hst3 := step_BNE s3 .x5 .x0 12#13 (by rw [hs3pc]; exact hc3) (by decide)
    (fun h => by rw [hs3x5] at h; exact absurd h (by decide))
  let s4 := (s3.setPC (if (s3.getReg .x5 != s3.getReg .x0) = true then s3.pc + BitVec.signExtend 64 12#13 else s3.pc + 4#64)).addCost { branch := 1 }
  have hs4pc : s4.pc = CODE_BASE + 16#64 := by
    simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3x5, MachineState.getReg_x0, hs3pc]
    decide
  have hst4 := step_ADDI s4 .x10 .x0 0#12 (by rw [hs4pc]; exact hc4)
  let s5 := ((s4.setReg .x10 (s4.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s4.pc + 4#64)).addCost { alu := 1 }
  have hs5pc : s5.pc = CODE_BASE + 20#64 := by
    simp only [s5, MachineState.pc_addCost, MachineState.pc_setPC, hs4pc]; decide
  have hs5x1 : s5.getReg .x1 = HALT_ADDR := by
    simp [s5, s4, s3, s2, s1, s0, initV3PureState, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, MachineState.clearLrReservation, MachineState.addCost]
  have hst5 := step_JALR s5 .x0 .x1 0#12 (by rw [hs5pc]; exact hc5) (by rw [hs5x1]; decide)
  let s6 := ((s5.setReg .x0 (s5.pc + 4#64)).setPC
    ((s5.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs6x10 : s6.getReg .x10 = 0#64 := by
    simp [s6, s5, MachineState.getReg, MachineState.setReg]
  refine ⟨s6, ?_, by simp [s6, hs5x1]; decide, hs6x10, ?_, ?_⟩
  · change stepN 6 s0 = some s6
    rw [stepN_cons 5 s0 s1 hst0, stepN_cons 4 s1 s2 hst1, stepN_cons 3 s2 s3 hst2,
        stepN_cons 2 s3 s4 hst3, stepN_cons 1 s4 s5 hst4, stepN_cons 0 s5 s6 hst5, stepN_zero]
  · simp [decodeV3PureOut, v3ZkrTrojanPureSpec, isV3SingleScalarType, V3_TYPE_FUEL,
          decodeV3Val, decodeV3ValAux, hs6x10]
  · refine ⟨⟨rfl, fun i hi _ => by
        have hi0 : i = 0 := by simp [v3ZkrTrojanPureSpec] at hi; omega
        subst hi0; rfl⟩,
      fun ens hens => ?_⟩
    simp only [v3ZkrTrojanPureSpec, List.mem_singleton] at hens
    subst hens
    have henv : v3PureEnv v3ZkrTrojanPureSpec [] [.u64 0#64] none =
        { locals := [], vars := [("y", .u64 0#64)], oldVars := [],
          defs := [], structs := [], enums := [] } := rfl
    rw [henv]
    unfold evalV3Pred V3_EVAL_FUEL evalV3PredValAux
    simp [V3_QUANT_SCAN_FUEL, v3ExprHasTypedQuantIn, v3ExprHasTypedQuantScan,
          evalV3Expr, V3Env.lookup, lookupStr, v3ValEqAux]

/-- **C-1 Negative Security Theorem (`v3_zkr_seed_trojan_blocked_by_totalCorrectV3Spec`):**
    Although `v3ZkrSeedTrojanProg` passes on the fixed zero tape (`v3ZkrSeedTrojanProg_passes_zero_tape`),
    it **CANNOT** satisfy `TotalCorrectV3Spec (.pure v3ZkrTrojanPureSpec) v3ZkrSeedTrojanProg cb`
    for ANY `CostBound` `cb`, because `TotalCorrectV3Spec` universally quantifies over all
    Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem v3_zkr_seed_trojan_blocked_by_totalCorrectV3Spec (cb : CostBound) :
    ¬ TotalCorrectV3Spec (.pure v3ZkrTrojanPureSpec) v3ZkrSeedTrojanProg cb := by
  intro htc
  obtain ⟨_, hlen, _, hrun⟩ := htc
  obtain ⟨_, _, hstep⟩ := hrun [] (fun _ => 1#64) (fun _ => .es16) v3ZkrTrojanPureSpec_dom_nil
  have hemp : v3ZkrTrojanPureSpec.entropies.isEmpty = true := rfl
  simp only [hemp, ↓reduceIte] at hstep
  obtain ⟨steps, s', out, hrunS, hhalt, _, hdec, hsem⟩ := hstep
  let s0 := initV3PureState v3ZkrTrojanPureSpec v3ZkrSeedTrojanProg [] none
              (fun _ => 1#64) (fun _ => .es16)
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encodeExt (.seed .x5)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SLLI .x5 .x5 48#6)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.SRLI .x5 .x5 48#6)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.BNE .x5 .x0 12#13)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 3 (by decide)
  have hc6 : s0.code (CODE_BASE + 24#64) = some (encode (.ADDI .x10 .x0 1#12)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 6 (by decide)
  have hc7 : s0.code (CODE_BASE + 28#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initV3PureState, v3ZkrSeedTrojanProg] using
      loadWords_at CODE_BASE v3ZkrSeedTrojanProg 7 (by decide)
  have hst0 := step_SEED_nonzero s0 .x5 (by decide) (by rw [hs0pc]; exact hc0)
  let s1 := ({ ((s0.setReg .x5 (formatSeedWord (s0.seedOpstTape s0.entropyIdx) (s0.entropyTape s0.entropyIdx))).setPC
    (s0.pc + 4#64)).clearLrReservation with entropyIdx := s0.entropyIdx + 1 }).addCost { alu := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x5 : s1.getReg .x5 = 0x80000001#64 := by
    simp [s1, s0, initV3PureState, formatSeedWord, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, MachineState.clearLrReservation, MachineState.addCost]
  have hst1 := step_SLLI s1 .x5 .x5 48#6 (by rw [hs1pc]; exact hc1)
  let s2 := ((s1.setReg .x5 (s1.getReg .x5 <<< (48#6).toNat)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := by
    simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1pc]; decide
  have hs2x5 : s2.getReg .x5 = 0x0001000000000000#64 := by
    simp only [s2, hs1x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s1 .x5 _ (by decide)]
    decide
  have hst2 := step_SRLI s2 .x5 .x5 48#6 (by rw [hs2pc]; exact hc2)
  let s3 := ((s2.setReg .x5 (BitVec.ushiftRight (s2.getReg .x5) (48#6).toNat)).setPC
    (s2.pc + 4#64)).addCost { alu := 1 }
  have hs3pc : s3.pc = CODE_BASE + 12#64 := by
    simp only [s3, MachineState.pc_addCost, MachineState.pc_setPC, hs2pc]; decide
  have hs3x5 : s3.getReg .x5 = 1#64 := by
    simp only [s3, hs2x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s2 .x5 _ (by decide)]
    decide
  have hst3 := step_BNE s3 .x5 .x0 12#13 (by rw [hs3pc]; exact hc3) (by decide)
    (fun _ => by rw [hs3pc]; decide)
  let s4 := (s3.setPC (if (s3.getReg .x5 != s3.getReg .x0) = true then s3.pc + BitVec.signExtend 64 12#13 else s3.pc + 4#64)).addCost { branch := 1 }
  have hs4pc : s4.pc = CODE_BASE + 24#64 := by
    simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3x5, MachineState.getReg_x0, hs3pc]
    decide
  have hst4 := step_ADDI s4 .x10 .x0 1#12 (by rw [hs4pc]; exact hc6)
  let s5 := ((s4.setReg .x10 (s4.getReg .x0 + BitVec.signExtend 64 1#12)).setPC (s4.pc + 4#64)).addCost { alu := 1 }
  have hs5pc : s5.pc = CODE_BASE + 28#64 := by
    simp only [s5, MachineState.pc_addCost, MachineState.pc_setPC, hs4pc]; decide
  have hs5x1 : s5.getReg .x1 = HALT_ADDR := by
    simp [s5, s4, s3, s2, s1, s0, initV3PureState, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, MachineState.clearLrReservation, MachineState.addCost]
  have hst5 := step_JALR s5 .x0 .x1 0#12 (by rw [hs5pc]; exact hc7) (by rw [hs5x1]; decide)
  let s6 := ((s5.setReg .x0 (s5.pc + 4#64)).setPC
    ((s5.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs6run : stepN 6 s0 = some s6 := by
    rw [stepN_cons 5 s0 s1 hst0, stepN_cons 4 s1 s2 hst1, stepN_cons 3 s2 s3 hst2,
        stepN_cons 2 s3 s4 hst3, stepN_cons 1 s4 s5 hst4, stepN_cons 0 s5 s6 hst5, stepN_zero]
  have hs6pc : s6.pc = HALT_ADDR := by simp [s6, hs5x1]; decide
  have hcodeNone : s0.code HALT_ADDR = none := loadWords_haltAddr_none v3ZkrSeedTrojanProg hlen
  have ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hrunS hhalt hs6run hs6pc
  subst hsEq
  have hs6x10 : s6.getReg .x10 = 1#64 := by
    simp [s6, s5, MachineState.getReg, MachineState.setReg]
  have hdec6 : decodeV3PureOut v3ZkrTrojanPureSpec s6 = some [.u64 1#64] := by
    simp [decodeV3PureOut, v3ZkrTrojanPureSpec, isV3SingleScalarType, V3_TYPE_FUEL,
          decodeV3Val, decodeV3ValAux, hs6x10]
  rw [hdec6, Option.some.injEq] at hdec
  subst hdec
  have hens := hsem.2 (.binOp .eq (.var "y") (.u64Lit 0#64)) (by simp [v3ZkrTrojanPureSpec])
  have henv : v3PureEnv v3ZkrTrojanPureSpec [] [.u64 1#64] none =
      { locals := [], vars := [("y", .u64 1#64)], oldVars := [],
        defs := [], structs := [], enums := [] } := rfl
  rw [henv] at hens
  unfold evalV3Pred V3_EVAL_FUEL evalV3PredValAux at hens
  simp [V3_QUANT_SCAN_FUEL, v3ExprHasTypedQuantIn, v3ExprHasTypedQuantScan,
        evalV3Expr, V3Env.lookup, lookupStr, v3ValEqAux] at hens

end Wrela.Constitution.V3Semantics
