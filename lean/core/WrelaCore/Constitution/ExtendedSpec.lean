/-
  WrelaCore.Constitution.ExtendedSpec: Complete, lossless, float-free Lean 4 formal semantics
  and constitutional proof obligations (`TotalCorrectExtSpec`, `WithinBudgetExtSpec`,
  `NonVacuousExt`, `SpecImpossibleExt`) for ALL v3, v4, and v5+ `.wrela` specifications
  (`pure`, `machine`, `stream`, `relate`, `protocol`, `compose`, `crn`).
  Design & Soundness Invariants:
    - Exact frozen data schema matching `crates/wrela-spec/src/lean_emit.rs` character-for-character,
      with ZERO deploy-only fields inside `ExtSpec` (strict `BehaviorId` / `DeployId` separation).
    - 100% float-free value domain (`ExtVal`) and exact arithmetic over `U64`, `I64`, `U8`,
      `Fixed<S>`, and `WRat`.
    - Strictly fail-closed operational semantics: any unknown function, out-of-bounds index,
      type mismatch, division by zero in rationals, or fuel exhaustion yields `ExtVal.err`,
      and `evalExtPred` holds ONLY when evaluation yields `ExtVal.bool true` (never `True` on error).
    - Fixed, deterministic, spec-derived RV64IM ABI (`encodeExtVal` / `decodeExtVal` /
      `initExtPureState` / `decodeExtPureOut` / `initExtMachineState` / `decodeExtMachineOut` /
      `initExtStreamState` / `initExtRelateState`) with ZERO existential caller-chosen codecs.
    - ZERO `sorry`, ZERO `admit`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO `Float`, ZERO `unsafe` / `partial` / `opaque`.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Constitution.SpecBridge
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationsAndOwnership
import WrelaCore.Core.HyperProbReflect
namespace WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.SpecBridge
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect

/-! Section 1: Exact Frozen Data Schema (Matching `crates/wrela-spec/src/lean_emit.rs`) -/
inductive ExtSecrecy where | pub | sec deriving DecidableEq, BEq, Repr
inductive ExtDurability where | durable | ephemeral deriving DecidableEq, BEq, Repr
inductive ExtType where
  | u64 | i64 | u8 | bool | unit | rat
  | fixed (scale : Nat)
  | realEps (epsNum : Int) (epsDen : Nat)
  | bytes (minLen maxLen : Nat)
  | array (elem : ExtType) (minLen maxLen : Nat)
  | bitset (width : Nat)
  | map (keyTy valTy : ExtType)
  | set (elem : ExtType)
  | option (inner : ExtType)
  | result (okTy errTy : ExtType)
  | named (name : String)
  | entropy (len : Nat)
  | dist (inner : ExtType)
  | specLevel (lvl : Nat)
  | bag (inner : ExtType)
  | chan (inner : ExtType)
  | graded (isLinear : Bool) (secrecy : ExtSecrecy) (inner : ExtType)
  deriving DecidableEq, BEq, Repr
inductive ExtUnOp where | not | neg | bitNot deriving DecidableEq, BEq, Repr
inductive ExtBinOp where
  | add | sub | mul | div | rem
  | bitAnd | bitOr | bitXor | shl | shr
  | eq | ne | lt | le | gt | ge
  | and | or | implies | iff
  deriving DecidableEq, BEq, Repr
inductive ExtExpr where
  | u64Lit (v : BitVec 64)
  | i64Lit (v : Int)
  | ratLit (num : Int) (den : Nat)
  | boolLit (b : Bool)
  | unitLit
  | strLit (s : String)
  | var (name : String)
  | old (inner : ExtExpr)
  | unOp (op : ExtUnOp) (e : ExtExpr)
  | binOp (op : ExtBinOp) (lhs rhs : ExtExpr)
  | ite (cond thenE elseE : ExtExpr)
  | letIn (name : String) (val body : ExtExpr)
  | index (base idx : ExtExpr)
  | field (base : ExtExpr) (fieldName : String)
  | len (inner : ExtExpr)
  | structLit (name : String) (fields : List (String × ExtExpr))
  | arrayLit (elems : List ExtExpr)
  | enumLit (enumName variantName : String) (args : List ExtExpr)
  | call (fnName : String) (args : List ExtExpr)
  | forallRange (varName : String) (lo hi body : ExtExpr)
  | existsRange (varName : String) (lo hi body : ExtExpr)
  | sumRange (varName : String) (lo hi body : ExtExpr)
  | countRange (varName : String) (lo hi body : ExtExpr)
  | forallTyped (varName : String) (ty : ExtType) (body : ExtExpr)
  | existsTyped (varName : String) (ty : ExtType) (body : ExtExpr)
  | causalDo (varName : String) (val target : ExtExpr)
  | hyperField (runVar fieldName : String)
  deriving Repr
structure ExtParamDecl where
  name : String
  ty   : ExtType
  val  : ExtExpr
  deriving Repr
structure ExtStructDecl where
  name     : String
  isLinear : Bool
  fields   : List (String × ExtType)
  deriving Repr
structure ExtEnumDecl where
  name     : String
  variants : List (String × List ExtType)
  deriving Repr
structure ExtDefDecl where
  name   : String
  params : List (String × ExtType)
  retTy  : ExtType
  body   : ExtExpr
  deriving Repr
structure ExtVarDecl where
  name : String
  ty   : ExtType
  deriving Repr
structure ExtStateDecl where
  name       : String
  durability : ExtDurability
  ty         : ExtType
  init       : Option ExtExpr
  deriving Repr
structure ExtEffectDecl where
  name   : String
  tag    : Nat
  params : List ExtVarDecl
  deriving Repr
structure ExtExternPort where
  name        : String
  effects     : List String
  events      : List String
  assumptions : List ExtExpr
  deriving Repr
structure ExtHyperClause where
  run1 : String
  run2 : String
  body : ExtExpr
  deriving Repr
structure ExtRecoverClause where
  steps      : Nat
  viaHandler : Option String
  deriving Repr
inductive ExtLValue where
  | var (name : String)
  | index (base : ExtLValue) (idx : ExtExpr)
  | field (base : ExtLValue) (fieldName : String)
  deriving Repr
inductive ExtStmt where
  | req (cond : ExtExpr)
  | ens (cond : ExtExpr)
  | letBind (name : String) (val : ExtExpr)
  | pick (varName : String) (lo hi pred : ExtExpr) (tie : WrelaCore.Semantics.TiePolicy)
  | nextAssign (target : ExtLValue) (val : ExtExpr)
  | emitEff (effectName : String) (tag : Nat) (args : List ExtExpr)
  | declassify (expr : ExtExpr) (whenCond : Option ExtExpr) (toPrincipal : Option String)
  | persistBarrier
  | ifElse (cond : ExtExpr) (thenStmts elseStmts : List ExtStmt)
  | replyOk (val : ExtExpr)
  | replyReject
  deriving Repr
structure ExtHandlerDef where
  name   : String
  cmdId  : Nat
  params : List ExtVarDecl
  okTy   : ExtType
  stmts  : List ExtStmt
  deriving Repr
structure ExtRoundtrip where
  name : String
  body : ExtExpr
  deriving Repr
structure ExtRouteEdge where
  srcAlias : String
  srcEff   : String
  dstAlias : String
  dstCmd   : String
  argMap   : List Nat := []
  deriving Repr
structure ExtExposedHandler where
  name        : String
  cmdId       : Nat
  params      : List ExtVarDecl
  targetAlias : String
  targetCmd   : String
  argExprs    : List ExtExpr
  deriving Repr
structure ExtCrnRule where
  reactants : List String
  products  : List String
  rateNum   : Int
  rateDen   : Nat
  deriving Repr
structure ExtPureSpec where
  name      : String
  params    : List ExtParamDecl
  structs   : List ExtStructDecl
  enums     : List ExtEnumDecl
  defs      : List ExtDefDecl
  vocabs    : List String
  inputs    : List ExtVarDecl
  outputs   : List ExtVarDecl
  entropies : List (String × Nat)
  requires  : List ExtExpr
  ensures   : List ExtExpr
  tie       : WrelaCore.Semantics.TiePolicy
  hypers    : List ExtHyperClause
  deriving Repr
structure ExtMachineSpec where
  name        : String
  params      : List ExtParamDecl
  structs     : List ExtStructDecl
  enums       : List ExtEnumDecl
  defs        : List ExtDefDecl
  vocabs      : List String
  states      : List ExtStateDecl
  effects     : List ExtEffectDecl
  externPorts : List ExtExternPort
  entropies   : List (String × Nat)
  invariants  : List ExtExpr
  recovers    : List ExtRecoverClause
  hypers      : List ExtHyperClause
  handlers    : List ExtHandlerDef
  deriving Repr
structure ExtStreamSpec where
  name       : String
  params     : List ExtParamDecl
  structs    : List ExtStructDecl
  enums      : List ExtEnumDecl
  defs       : List ExtDefDecl
  vocabs     : List String
  states     : List ExtStateDecl
  inputs     : List ExtVarDecl
  outputs    : List ExtVarDecl
  entropies  : List (String × Nat)
  invariants : List ExtExpr
  chunkStmts : List ExtStmt
  requires   : List ExtExpr
  ensures    : List ExtExpr
  hypers     : List ExtHyperClause
  productive : Bool
  deriving Repr
structure ExtRelateSpec where
  name       : String
  params     : List ExtParamDecl
  structs    : List ExtStructDecl
  enums      : List ExtEnumDecl
  defs       : List ExtDefDecl
  vocabs     : List String
  lhs        : ExtVarDecl
  rhs        : ExtVarDecl
  requires   : List ExtExpr
  ensures    : List ExtExpr
  roundtrips : List ExtRoundtrip
  deriving Repr
structure ExtProtocolSpec where
  name       : String
  params     : List ExtParamDecl
  structs    : List ExtStructDecl
  enums      : List ExtEnumDecl
  defs       : List ExtDefDecl
  vocabs     : List String
  roles      : List String
  states     : List ExtStateDecl
  effects    : List ExtEffectDecl
  invariants : List ExtExpr
  steps      : List ExtHandlerDef
  deriving Repr
structure ExtComposeSpec where
  name            : String
  isAsync         : Bool
  params          : List ExtParamDecl
  structs         : List ExtStructDecl
  enums           : List ExtEnumDecl
  defs            : List ExtDefDecl
  vocabs          : List String
  children        : List (String × ExtMachineSpec)
  spawns          : List (String × String)
  routes          : List ExtRouteEdge
  exposedHandlers : List ExtExposedHandler
  exposedEffects  : List (String × String × String)
  invariants      : List ExtExpr
  ensures         : List ExtExpr
  maxHops         : Nat
  deriving Repr
structure ExtCrnSpec where
  name        : String
  params      : List ExtParamDecl
  structs     : List ExtStructDecl
  enums       : List ExtEnumDecl
  defs        : List ExtDefDecl
  vocabs      : List String
  populations : List (String × Nat)
  rules       : List ExtCrnRule
  states      : List ExtStateDecl
  invariants  : List ExtExpr
  ensures     : List ExtExpr
  handlers    : List ExtHandlerDef
  deriving Repr
inductive ExtSpec where
  | pure (d : ExtPureSpec)
  | machine (d : ExtMachineSpec)
  | stream (d : ExtStreamSpec)
  | relate (d : ExtRelateSpec)
  | protocol (d : ExtProtocolSpec)
  | compose (d : ExtComposeSpec)
  | crn (d : ExtCrnSpec)
  deriving Repr
structure DeployBudgetExtSpec where
  stepBudget         : WrelaCore.Semantics.BudgetExpr
  maxEffects         : Nat := 0
  streamWithinSteps  : Option WrelaCore.Semantics.BudgetExpr := none
  encodeStepBudget   : Option WrelaCore.Semantics.BudgetExpr := none
  decodeStepBudget   : Option WrelaCore.Semantics.BudgetExpr := none
  expectedStepsNum   : Option Nat := none
  expectedStepsDen   : Option Nat := none
  expectedStepBudget : Option WrelaCore.Semantics.BudgetExpr := none
  deriving Repr

/-! Section 2: Canonical Constants, Type Helpers, `ExtVal`, and `ExtVal.hasType` -/
/-- Canonical fixed slot count for `Map<U64, V>` ABI tables (`keys 0..3`). -/
def EXT_MAP_SLOTS : Nat := 4
/-- Canonical non-zero entropy word count for unsized `entropy rng : Entropy` (`len = 0`). -/
def DEFAULT_EXT_ENTROPY_WORDS : Nat := 16
/-- Effective word count of an entropy declaration (`len` when positive, else `DEFAULT_EXT_ENTROPY_WORDS`). -/
def effectiveEntropyWordLen (len : Nat) : Nat :=
  if 0 < len then len else DEFAULT_EXT_ENTROPY_WORDS
/-- Maximum 64-bit input words fitting inside `[IN_BASE, OUT_BASE)` (`0x4000 / 8 = 2048`). -/
def EXT_IN_MAX_WORDS : Nat := 2048
/-- Maximum 64-bit output words fitting inside `[OUT_BASE, EFFECT_BASE)` (`0x2000 / 8 = 1024`). -/
def EXT_OUT_MAX_WORDS : Nat := 1024
/-- Maximum 64-bit stream output words fitting inside `[OUT_BASE, ENTROPY_BASE)` (`0x6000 / 8 = 3072`). -/
def EXT_STREAM_OUT_MAX_WORDS : Nat := 3072
/-- Maximum 64-bit words fitting inside `[PUBLIC_OUT_BASE, SECRET_STATE_BASE)` (`0x4000 / 8 = 2048`). -/
def EXT_PUBLIC_OUT_MAX_WORDS : Nat := 2048
/-- Maximum 64-bit words fitting inside `[SECRET_STATE_BASE, EXT_SCRATCH_BASE)` (`0x4000 / 8 = 2048`). -/
def EXT_SECRET_STATE_MAX_WORDS : Nat := 2048
/-- Maximum dynamic collection length for `.set` and `.dist` values (prevents unbounded RAM reads). -/
def EXT_MAX_COLLECTION_LEN : Nat := 256
/-- Default recursion fuel for type checking and ABI encoding/decoding. -/
def EXT_TYPE_FUEL : Nat := 32
/-- Default recursion fuel for fail-closed expression and predicate evaluation. -/
def EXT_EVAL_FUEL : Nat := 256
/-- Default recursion fuel for handler statement execution. -/
def EXT_STMT_FUEL : Nat := 128
/-- Default `def`-expansion scan depth for detecting typed quantifiers inside helper definitions. -/
def EXT_QUANT_SCAN_FUEL : Nat := 16
/-- Strip outer `graded` wrappers to inspect the underlying base `ExtType`. -/
def ExtType.unwrapGraded : ExtType → ExtType
  | .graded _ _ inner => inner.unwrapGraded
  | ty                => ty
/-- Returns `true` iff the outermost grade wrapper(s) of a `ExtType` mark the whole value `.sec`. -/
def ExtType.isOutermostSecret : ExtType → Bool
  | .graded _ .sec _     => true
  | .graded _ .pub inner => inner.isOutermostSecret
  | _                    => false
/-- Fuel-bounded recursive confidentiality check across containers, structs, and enum variants. Fails closed (`true`) on fuel exhaustion so deeply nested secret types can never bypass NI. -/
def ExtType.isSecretAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → Bool
  | 0, _ => true
  | _ + 1, .graded _ .sec _ => true
  | fuel + 1, .graded _ .pub inner => ExtType.isSecretAux structs enums fuel inner
  | fuel + 1, .array elem _ _ => ExtType.isSecretAux structs enums fuel elem
  | fuel + 1, .map kTy vTy => ExtType.isSecretAux structs enums fuel kTy || ExtType.isSecretAux structs enums fuel vTy
  | fuel + 1, .set elem => ExtType.isSecretAux structs enums fuel elem
  | fuel + 1, .option inner => ExtType.isSecretAux structs enums fuel inner
  | fuel + 1, .result okTy errTy =>
    ExtType.isSecretAux structs enums fuel okTy || ExtType.isSecretAux structs enums fuel errTy
  | fuel + 1, .dist inner => ExtType.isSecretAux structs enums fuel inner
  | fuel + 1, .bag inner => ExtType.isSecretAux structs enums fuel inner
  | fuel + 1, .chan inner => ExtType.isSecretAux structs enums fuel inner
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd => sd.fields.any (fun p => ExtType.isSecretAux structs enums fuel p.2)
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed => ed.variants.any (fun v => v.2.any (ExtType.isSecretAux structs enums fuel))
      | none    => false
  | _ + 1, _ => false
/-- Returns `true` iff a `ExtType` contains ANY `.sec` confidentiality grade (top-level or nested). -/
def ExtType.isSecretIn (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (ty : ExtType) : Bool :=
  ExtType.isSecretAux structs enums EXT_TYPE_FUEL ty
/-- Returns `true` iff a `ExtType` carries a `.sec` grade (recursive over built-in containers). -/
def ExtType.isSecret (ty : ExtType) : Bool :=
  ExtType.isSecretAux [] [] EXT_TYPE_FUEL ty
/-- Fuel-bounded recursive linearity check across `graded`, `linear struct`, and containers. Fails closed (`true`) on fuel exhaustion so deeply nested linear types can never bypass linearity. -/
def ExtType.isLinearAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → Bool
  | 0, _ => true
  | _ + 1, .graded true _ _ => true
  | fuel + 1, .graded false _ inner => ExtType.isLinearAux structs enums fuel inner
  | fuel + 1, .array elem _ _ => ExtType.isLinearAux structs enums fuel elem
  | fuel + 1, .map kTy vTy => ExtType.isLinearAux structs enums fuel kTy || ExtType.isLinearAux structs enums fuel vTy
  | fuel + 1, .set elem => ExtType.isLinearAux structs enums fuel elem
  | fuel + 1, .option inner => ExtType.isLinearAux structs enums fuel inner
  | fuel + 1, .result okTy errTy =>
    ExtType.isLinearAux structs enums fuel okTy || ExtType.isLinearAux structs enums fuel errTy
  | fuel + 1, .dist inner => ExtType.isLinearAux structs enums fuel inner
  | fuel + 1, .bag inner => ExtType.isLinearAux structs enums fuel inner
  | fuel + 1, .chan inner => ExtType.isLinearAux structs enums fuel inner
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd => sd.isLinear || sd.fields.any (fun p => ExtType.isLinearAux structs enums fuel p.2)
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed => ed.variants.any (fun v => v.2.any (ExtType.isLinearAux structs enums fuel))
      | none    => false
  | _ + 1, _ => false
/-- Returns `true` iff a `ExtType` carries linear ownership (top-level or nested). -/
def ExtType.isLinearIn (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (ty : ExtType) : Bool :=
  ExtType.isLinearAux structs enums EXT_TYPE_FUEL ty
/-- Returns `true` iff a `ExtType` carries a linear usage grade. -/
def ExtType.isLinear (ty : ExtType) : Bool :=
  ExtType.isLinearAux [] [] EXT_TYPE_FUEL ty
/-- Float-free mathematical value domain for all v3/v4/v5+ Wrela specifications. -/
inductive ExtVal where
  | u64       (v : U64)
  | i64       (v : Int)
  | u8        (v : Nat)
  | bool      (b : Bool)
  | unit
  | rat       (num : Int) (den : Nat)
  | fixed     (scale : Nat) (raw : Int)
  | bytes     (bs : List UInt8)
  | arr       (elems : List ExtVal)
  | map       (entries : List (U64 × ExtVal))
  | structVal (name : String) (fields : List (String × ExtVal))
  | enumVal   (enumName variantName : String) (args : List ExtVal)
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
def lookupMapU64 (entries : List (U64 × ExtVal)) (k : U64) : Option ExtVal :=
  (entries.find? (fun p => p.1 == k)).map Prod.snd
/-- Update or insert a key-value pair in a `U64`-keyed map entry list. -/
def updateMapU64 (entries : List (U64 × ExtVal)) (k : U64) (v : ExtVal) : List (U64 × ExtVal) :=
  match entries with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest else (k', v') :: updateMapU64 rest k v
/-- Check whether `n : Int` lies within signed two's-complement 64-bit bounds `[-2^63, 2^63)`. -/
def inI64RangeBool (n : Int) : Bool :=
  decide (-(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int))
theorem inI64RangeBool_eq_true_iff (n : Int) :
    inI64RangeBool n = true ↔ -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) := by
  unfold inI64RangeBool; exact decide_eq_true_iff
/-- Check whether a list of `(key, val)` pairs satisfies a boolean predicate pointwise. -/
def allZip2 {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allZip2 f as bs
  | _, _ => false
/-- Check canonical fixed-slot map representation: exact length `k` with ordered keys `[idx, idx + 1, ..., idx + k - 1]` and pointwise key/value type predicates. -/
private def checkCanonicalMapSlots (chkKey : U64 → Bool) (chkVal : ExtVal → Bool) :
    Nat → Nat → List (U64 × ExtVal) → Bool
  | 0, _, [] => true
  | k + 1, idx, (key, val) :: rest =>
    (key == BitVec.ofNat 64 idx) && chkKey key && chkVal val &&
    checkCanonicalMapSlots chkKey chkVal k (idx + 1) rest
  | _, _, _ => false
/-- Strict, fail-closed, fuel-bounded, ABI-canonical type checker for `ExtVal` against `ExtType`. - `.err` NEVER satisfies any type. - Enforces canonical bijective representations matching `encodeExtVal` / `decodeExtVal` 1-to-1: * `u8 < 256`, `-2^63 ≤ i64 < 2^63`, `0 < fixed.scale` * `.rat` / `.realEps`: canonical `.rat` ONLY with `inI64RangeBool num ∧ 0 < den < 2^64` * `.map`: canonical fixed 4-slot ordered keys `[0#64, 1#64, 2#64, 3#64]` * `.entropy len`: canonical `.arr` of `effectiveEntropyWordLen len` `U64` words ONLY * `.set` / `.dist`: bounded length `≤ EXT_MAX_COLLECTION_LEN` * `minLen ≤ bytes.length ≤ maxLen`, `minLen ≤ arr.length ≤ maxLen`, `bitset` width bounds, struct field match, and enum variant match. -/
def ExtVal.hasTypeBool (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtVal → ExtType → Bool
  | 0, _, _ => false
  | _ + 1, .err, _ => false
  | fuel + 1, v, .graded _ _ inner => ExtVal.hasTypeBool structs enums fuel v inner
  | _ + 1, .u64 _, .u64 => true
  | _ + 1, .i64 n, .i64 => inI64RangeBool n
  | _ + 1, .u8 b, .u8 => decide (b < 256)
  | _ + 1, .bool _, .bool => true
  | _ + 1, .unit, .unit => true
  | _ + 1, .rat num den, .rat => inI64RangeBool num && decide (0 < den ∧ den < 2 ^ 64)
  | _ + 1, .fixed s r, .fixed scale => decide (0 < scale ∧ s = scale) && inI64RangeBool r
  | _ + 1, .rat num den, .realEps _ epsDen => inI64RangeBool num && decide (0 < den ∧ den < 2 ^ 64 ∧ 0 < epsDen)
  | _ + 1, .bytes bs, .bytes minLen maxLen => decide (minLen ≤ bs.length ∧ bs.length ≤ maxLen)
  | fuel + 1, .arr xs, .array elem minLen maxLen =>
    decide (minLen ≤ xs.length ∧ xs.length ≤ maxLen) &&
    xs.all (fun x => ExtVal.hasTypeBool structs enums fuel x elem)
  | _ + 1, .u64 w, .bitset width => decide (width ≤ 64 ∧ (width < 64 → w.toNat < 2 ^ width))
  | fuel + 1, .map entries, .map keyTy valTy =>
    checkCanonicalMapSlots
      (fun k => ExtVal.hasTypeBool structs enums fuel (.u64 k) keyTy)
      (fun v => ExtVal.hasTypeBool structs enums fuel v valTy)
      EXT_MAP_SLOTS 0 entries
  | fuel + 1, .arr xs, .set elem =>
    decide (xs.length ≤ EXT_MAX_COLLECTION_LEN) &&
    xs.all (fun x => ExtVal.hasTypeBool structs enums fuel x elem)
  | _ + 1, .enumVal "Option" "None" [], .option _ => true
  | fuel + 1, .enumVal "Option" "Some" [x], .option inner => ExtVal.hasTypeBool structs enums fuel x inner
  | fuel + 1, .enumVal "Result" "Ok" [x], .result okTy _ => ExtVal.hasTypeBool structs enums fuel x okTy
  | fuel + 1, .enumVal "Result" "Err" [e], .result _ errTy => ExtVal.hasTypeBool structs enums fuel e errTy
  | fuel + 1, .structVal sname fvals, .named name =>
    match structs.find? (fun s => s.name == name) with
    | none => false
    | some sd =>
      (sname == name) &&
      allZip2 (fun fv ft => (fv.1 == ft.1) && ExtVal.hasTypeBool structs enums fuel fv.2 ft.2)
        fvals sd.fields
  | fuel + 1, .enumVal ename vname args, .named name =>
    match enums.find? (fun e => e.name == name) with
    | none => false
    | some ed =>
      (ename == name) &&
      match ed.variants.find? (fun p => p.1 == vname) with
      | none => false
      | some (_, argTys) => allZip2 (fun a t => ExtVal.hasTypeBool structs enums fuel a t) args argTys
  | _ + 1, .arr xs, .entropy len =>
    decide (xs.length = effectiveEntropyWordLen len) &&
    xs.all (fun x => match x with | .u64 _ => true | _ => false)
  | fuel + 1, .arr xs, .dist inner =>
    decide (xs.length ≤ EXT_MAX_COLLECTION_LEN) &&
    xs.all (fun x => ExtVal.hasTypeBool structs enums fuel x inner)
  | _ + 1, .u64 _, .specLevel _ => true
  | _ + 1, .arr xs, .bag inner =>
    match inner.unwrapGraded with
    | .named enumName =>
      match enums.find? (fun e => e.name == enumName) with
      | some ed =>
        decide (xs.length = ed.variants.length) &&
        xs.all (fun x => match x with | .u64 _ => true | _ => false)
      | none => xs.all (fun x => match x with | .u64 _ => true | _ => false)
    | _ => xs.all (fun x => match x with | .u64 _ => true | _ => false)
  | _ + 1, .u64 _, .chan _ => true
  | _, _, _ => false
/-- Propositional typing judgment for `ExtVal` against `ExtType`. -/
def ExtVal.hasType (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (v : ExtVal) (ty : ExtType) : Prop :=
  ExtVal.hasTypeBool structs enums EXT_TYPE_FUEL v ty = true
instance (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (v : ExtVal) (ty : ExtType) :
    Decidable (ExtVal.hasType structs enums v ty) :=
  inferInstanceAs (Decidable (ExtVal.hasTypeBool structs enums EXT_TYPE_FUEL v ty = true))
@[simp]
theorem ExtVal.hasType_err_false (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (ty : ExtType) : ¬ ExtVal.hasType structs enums .err ty := by
  intro ht; exact Bool.noConfusion ht
/-- Canonical default value for a `ExtType` (used when an explicit state initializer is omitted or when materializing canonical 4-slot map defaults). -/
def defaultExtVal (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → ExtVal
  | 0, _ => .err
  | fuel + 1, .graded _ _ inner => defaultExtVal structs enums fuel inner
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
      let d := defaultExtVal structs enums fuel elem
      match d with
      | .err => .err
      | _ => .arr (List.replicate minLen d)
    else .err
  | _ + 1, .bitset width => if width ≤ 64 then .u64 0#64 else .err
  | fuel + 1, .map keyTy valTy =>
    let d := defaultExtVal structs enums fuel valTy
    let keysOk := (List.range EXT_MAP_SLOTS).all (fun k =>
      ExtVal.hasTypeBool structs enums fuel (.u64 (BitVec.ofNat 64 k)) keyTy)
    if !keysOk then .err
    else
      match d with
      | .err => .err
      | _ => .map ((List.range EXT_MAP_SLOTS).map (fun k => (BitVec.ofNat 64 k, d)))
  | _ + 1, .set _ => .arr []
  | _ + 1, .option _ => .enumVal "Option" "None" []
  | fuel + 1, .result okTy _ =>
    let d := defaultExtVal structs enums fuel okTy
    match d with
    | .err => .err
    | _ => .enumVal "Result" "Ok" [d]
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd =>
      let fvals := sd.fields.map (fun p => (p.1, defaultExtVal structs enums fuel p.2))
      if fvals.any (fun p => match p.2 with | .err => true | _ => false) then .err
      else .structVal name fvals
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed =>
        match ed.variants with
        | [] => .err
        | (vname, argTys) :: _ =>
          let args := argTys.map (defaultExtVal structs enums fuel)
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
/-- Coerce an unscaled `fixed_raw(r)` value (`.fixed 0 r`) to its declared `Fixed<scale>` scale when initializing parameters, state fields, or struct literals. -/
def coerceExtValToType (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtVal → ExtType → ExtVal
  | 0, v, _ => v
  | fuel + 1, v, .graded _ _ inner => coerceExtValToType structs enums fuel v inner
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
        | some fv => (ft.1, coerceExtValToType structs enums fuel fv ft.2)
        | none => (ft.1, .err))
      .structVal sname coerced
  | fuel + 1, .arr xs, .array elem _ _ => .arr (xs.map (fun x => coerceExtValToType structs enums fuel x elem))
  | fuel + 1, .map es, .map _ valTy => .map (es.map (fun p => (p.1, coerceExtValToType structs enums fuel p.2 valTy)))
  | _, v, _ => v

/-! Section 3: Fail-Closed Operational Evaluator (`evalExtExpr`, `evalExtPred`) -/
/-- Canonical effect event recorded in an execution trace. -/
structure ExtEffectEvent where
  name : String
  tag  : Nat
  args : List ExtVal
  deriving Repr
/-- Typed domain plugin evaluator hook injected by `WrelaTargets` domain plugins (e.g. `WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks` and `WrelaTargets.Domains.PopulationCrn.crnDomainHooks`). Defaults to `DomainHooks.none` (no-op, fail-closed) so `WrelaCore` has ZERO imports of `WrelaTargets`. -/
structure DomainHooks where
  evalBuiltin  : List ExtEnumDecl → List ExtCrnRule → String → List ExtVal → Option ExtVal :=
    fun _ _ _ _ => none
  applyCrnRule : List String → ExtCrnRule → ExtVal → Option ExtVal :=
    fun _ _ _ => none
/-- Default empty domain plugin hook (fail-closed for unknown domain builtins). -/
def DomainHooks.none : DomainHooks := {}
/-- Left-biased composition of two `DomainHooks` plugins (e.g. Physics + CRN). -/
def DomainHooks.compose (a b : DomainHooks) : DomainHooks where
  evalBuiltin := fun enums rules fnName args =>
    match a.evalBuiltin enums rules fnName args with
    | .some v => .some v
    | .none   => b.evalBuiltin enums rules fnName args
  applyCrnRule := fun species rule bagVal =>
    match a.applyCrnRule species rule bagVal with
    | .some v => .some v
    | .none   => b.applyCrnRule species rule bagVal
/-- Evaluation environment for v3/v4/v5+ expressions and predicates. Separates lexical `locals` (`forall`/`let`/handler params/`def` params) from mutable `vars` / `oldVars` so `ExtExpr.old` swaps ONLY `vars → oldVars` and NEVER shadows locals. -/
structure ExtEnv where
  locals       : List (String × ExtVal) := []
  vars         : List (String × ExtVal) := []
  oldVars      : List (String × ExtVal) := []
  defs         : List ExtDefDecl := []
  structs      : List ExtStructDecl := []
  enums        : List ExtEnumDecl := []
  traceEffects : List ExtEffectEvent := []
  crnRules     : List ExtCrnRule := []
  relateFwd    : Option (ExtVal → Option ExtVal) := none
  relateInv    : Option (ExtVal → Option ExtVal) := none
  hooks        : DomainHooks := {}
/-- Look up a variable in `ExtEnv`: lexical `locals` take strict precedence over mutable `vars`. -/
def ExtEnv.lookup (env : ExtEnv) (name : String) : Option ExtVal :=
  match lookupStr env.locals name with
  | some v => some v
  | none   => lookupStr env.vars name
/-- Bind a lexical variable in `ExtEnv.locals`, shadowing prior local and state bindings. -/
def ExtEnv.bind (env : ExtEnv) (name : String) (v : ExtVal) : ExtEnv :=
  { env with locals := (name, v) :: env.locals }
/-- Bind multiple lexical `(name, value)` pairs in `ExtEnv.locals`. -/
def ExtEnv.bindMany (env : ExtEnv) (bs : List (String × ExtVal)) : ExtEnv :=
  { env with locals := bs ++ env.locals }
/-- Evaluate inside `old(...)`: swaps mutable `vars → oldVars` while preserving all lexical `locals`. -/
def ExtEnv.toOld (env : ExtEnv) : ExtEnv :=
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
/-- Extract a non-negative `Nat` index/bound from a numeric `ExtVal` (fail-closed on negative or non-int). -/
def extValToNat? : ExtVal → Option Nat
  | .u64 w => some w.toNat
  | .u8 b => if b < 256 then some b else none
  | .i64 n => if 0 ≤ n then some n.toNat else none
  | _ => none
/-- Extract an exact `Int` from integer-like `ExtVal`s (fail-closed on non-integers). -/
def extValToInt? : ExtVal → Option Int
  | .u64 w => some (Int.ofNat w.toNat)
  | .u8 b => if b < 256 then some (Int.ofNat b) else none
  | .i64 n => some n
  | _ => none
/-- Convert any numeric `ExtVal` (`u64`, `i64`, `u8`, `fixed`, `rat`) into exact `WRat` (fail-closed). -/
def extValToWRat? : ExtVal → Option WRat
  | .u64 w => some (WRat.ofNat w.toNat)
  | .i64 n => some (WRat.ofInt n)
  | .u8 b => if b < 256 then some (WRat.ofNat b) else none
  | .rat n d => if h : 0 < d then some ⟨n, d, h⟩ else none
  | .fixed s r => if h : 0 < s then some ⟨r, s, h⟩ else some (WRat.ofInt r)
  | _ => none
/-- Fuel-bounded fail-closed equality check between two `ExtVal`s. Returns `none` on `.err` or incompatible types (strictly fail-closed!). -/
def extValEqAux : Nat → ExtVal → ExtVal → Option Bool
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
  | fuel + 1, .arr xs, .arr ys => extValListEqAux fuel xs ys
  | fuel + 1, .map e1, .map e2 => extMapEqAux fuel e1 e2
  | fuel + 1, .structVal n1 f1, .structVal n2 f2 =>
    if n1 != n2 then some false else extFieldListEqAux fuel f1 f2
  | fuel + 1, .enumVal e1 v1 a1, .enumVal e2 v2 a2 =>
    if e1 != e2 || v1 != v2 then some false else extValListEqAux fuel a1 a2
  | _, _, _ => none
where
  extValListEqAux : Nat → List ExtVal → List ExtVal → Option Bool
    | _, [], [] => some true
    | fuel, x :: xs, y :: ys =>
      match extValEqAux fuel x y with
      | none => none
      | some false => some false
      | some true => extValListEqAux fuel xs ys
    | _, _, _ => some false
  extFieldListEqAux : Nat → List (String × ExtVal) → List (String × ExtVal) → Option Bool
    | _, [], [] => some true
    | fuel, (k1, v1) :: r1, (k2, v2) :: r2 =>
      if k1 != k2 then some false
      else
        match extValEqAux fuel v1 v2 with
        | none => none
        | some false => some false
        | some true => extFieldListEqAux fuel r1 r2
    | _, _, _ => some false
  extMapEqAux : Nat → List (U64 × ExtVal) → List (U64 × ExtVal) → Option Bool
    | _, [], [] => some true
    | fuel, (k1, v1) :: r1, (k2, v2) :: r2 =>
      if k1 != k2 then some false
      else
        match extValEqAux fuel v1 v2 with
        | none => none
        | some false => some false
        | some true => extMapEqAux fuel r1 r2
    | _, _, _ => some false
/-- Fail-closed total order comparison (`lt`, `le`, `gt`, `ge`) on numeric `ExtVal`s. -/
def extValOrd (op : ExtBinOp) (lv rv : ExtVal) : ExtVal :=
  let cmpInt (a b : Int) : ExtVal :=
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
/-- Fail-closed exact arithmetic & bitwise binary evaluation (matching `Semantics.evalArith` on `U64`, exact `Int` on `I64`, scaled fixed-point `Fixed<S>`, and exact `WRat`). -/
def extEvalArithBit (op : ExtBinOp) (lv rv : ExtVal) : ExtVal :=
  let evalU64 (a b : U64) : ExtVal :=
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
  let evalInt (a b : Int) : ExtVal :=
    match op with
    | .add => .i64 (a + b)
    | .sub => .i64 (a - b)
    | .mul => .i64 (a * b)
    | .div => .i64 (if b == 0 then 0 else Int.tdiv a b)
    | .rem => .i64 (if b == 0 then 0 else Int.tmod a b)
    | _    => .err
  let evalRat (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : ExtVal :=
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
/-- Helper comparing two `ExtVal` values for `argmax` / `argmin` (returns `some true` iff `a < b`). -/
def extValLtBool (a b : ExtVal) : Option Bool :=
  match extValOrd .lt a b with
  | .bool res => some res
  | _         => none
/-- Compute `argmax` or `argmin` over a list of `(key : U64, val : ExtVal)` entries, breaking ties by smallest key (fail-closed on empty or non-comparable entries). -/
def extArgExtremum (isMax : Bool) : List (U64 × ExtVal) → ExtVal
  | [] => .err
  | (k0, v0) :: rest =>
    let step (acc : Option (U64 × ExtVal)) (p : U64 × ExtVal) : Option (U64 × ExtVal) :=
      match acc with
      | none => none
      | some (bk, bv) =>
        match extValLtBool bv p.2, extValLtBool p.2 bv with
        | some bvLtP, some pLtBv =>
          let better := if isMax then bvLtP else pLtBv
          let tied := !bvLtP && !pLtBv
          if better || (tied && p.1.toNat < bk.toNat) then some p else some (bk, bv)
        | _, _ => none
    match rest.foldl step (some (k0, v0)) with
    | some (bk, _) => .u64 bk
    | none         => .err
/-- Check whether `e1` strictly happens-before `e2` across `traceEffects`: for every index `j` where `traceEffects[j]` matches `(name2, args2)`, there exists an earlier index `i < j` where `traceEffects[i]` matches `(name1, args1)`. -/
def checkHappensBeforeEvents (trace : List ExtEffectEvent)
    (name1 : String) (args1 : List ExtVal) (name2 : String) (args2 : List ExtVal) : Bool :=
  let matchEv (ev : ExtEffectEvent) (nm : String) (as : List ExtVal) : Bool :=
    ev.name == nm &&
    match extValEqAux 16 (.arr ev.args) (.arr as) with
    | some true => true
    | _         => false
  let rec go : List ExtEffectEvent → Bool → Bool
    | [], _ => true
    | ev :: rest, seen1 =>
      let seen1' := seen1 || matchEv ev name1 args1
      if matchEv ev name2 args2 then
        if seen1 then go rest seen1' else false
      else
        go rest seen1'
  go trace false
/-- Evaluate a builtin function call (after evaluating arguments). Evaluates core builtins first (strictly fail-closed on malformed core calls so target plugins can never shadow or hijack core semantics), then consults `env.hooks.evalBuiltin` for `WrelaTargets` domain plugins (Physics, PopulationCrn). Returns `none` if `fnName` is not a known builtin so caller fails closed to `.err`. -/
def evalExtBuiltin (env : ExtEnv) (fnName : String) (args : List ExtVal) : Option ExtVal :=
  match fnName with
  | "popcount" =>
    match args with
    | [.u64 w] => some (.u64 (BitVec.ofNat 64 (popcountNat w)))
    | [.u8 b] =>
      if b < 256 then some (.u64 (BitVec.ofNat 64 (popcountNat (BitVec.ofNat 64 b))))
      else some .err
    | _ => some .err
  | "log2" =>
    match args with
    | [.u64 w] => some (.u64 (BitVec.ofNat 64 (natLog2 w.toNat)))
    | [.u8 b] => if b < 256 then some (.u64 (BitVec.ofNat 64 (natLog2 b))) else some .err
    | [.i64 n] => if 0 ≤ n then some (.u64 (BitVec.ofNat 64 (natLog2 n.toNat))) else some .err
    | _ => some .err
  | "mask_index" =>
    match args with
    | [idxVal, boundVal] =>
      match extValToNat? idxVal, extValToNat? boundVal with
      | some i, some b =>
        if b == 0 then some .err
        else some (.u64 (if i < b then BitVec.ofNat 64 i else 0#64))
      | _, _ => some .err
    | _ => some .err
  | "constant_time" =>
    match args with
    | [.structVal "__HyperRun" f1, .structVal "__HyperRun" f2] =>
      let eqField (k : String) : Option Bool :=
        match lookupStr f1 k, lookupStr f2 k with
        | some v1, some v2 => extValEqAux 32 v1 v2
        | _, _             => none
      match eqField "public_inputs", eqField "declassified",
            eqField "public_outputs", eqField "branch_trace",
            eqField "mem_trace", eqField "cost" with
      | some piEq, some decEq, some poEq, some btEq, some mtEq, some cEq =>
        if piEq && decEq then some (.bool (poEq && btEq && mtEq && cEq))
        else some (.bool true)
      | _, _, _, _, _, _ => some .err
    | _ => some .err
  | "mem_range" =>
    match args with
    | [baseVal, lenVal] =>
      match extValToNat? baseVal, extValToNat? lenVal with
      | some b, some l =>
        some (.structVal "__MemRange"
          [("base", .u64 (BitVec.ofNat 64 b)), ("len", .u64 (BitVec.ofNat 64 l))])
      | _, _ => some .err
    | _ => some .err
  | "disjoint" =>
    match args with
    | [.structVal "__MemRange" f1, .structVal "__MemRange" f2] =>
      match lookupStr f1 "base" >>= extValToNat?, lookupStr f1 "len" >>= extValToNat?,
            lookupStr f2 "base" >>= extValToNat?, lookupStr f2 "len" >>= extValToNat? with
      | some b1, some l1, some b2, some l2 => some (.bool (decide (l1 = 0 ∨ l2 = 0 ∨ b1 + l1 ≤ b2 ∨ b2 + l2 ≤ b1)))
      | _, _, _, _ => some .err
    | _ => some .err
  | "emp" =>
    match args with
    | [] => some (.bool true)
    | _  => some .err
  | "bit" =>
    match args with
    | [.u64 w, idxVal] =>
      match extValToNat? idxVal with
      | some b => some (.bool (b < 64 && w.getLsbD b))
      | none   => some .err
    | [.u8 v, idxVal] =>
      if v < 256 then
        match extValToNat? idxVal with
        | some b => some (.bool (b < 8 && (BitVec.ofNat 8 v).getLsbD b))
        | none   => some .err
      else some .err
    | _ => some .err
  | "set_bit" =>
    match args with
    | [.u64 w, idxVal] =>
      match extValToNat? idxVal with
      | some b => some (.u64 (if b < 64 then w ||| (1#64 <<< b) else w))
      | none   => some .err
    | [.u8 v, idxVal] =>
      if v < 256 then
        match extValToNat? idxVal with
        | some b => some (.u8 (if b < 8 then ((BitVec.ofNat 8 v) ||| (1#8 <<< b)).toNat else v))
        | none   => some .err
      else some .err
    | _ => some .err
  | "clear_bit" =>
    match args with
    | [.u64 w, idxVal] =>
      match extValToNat? idxVal with
      | some b => some (.u64 (if b < 64 then w &&& ~~~(1#64 <<< b) else w))
      | none   => some .err
    | [.u8 v, idxVal] =>
      if v < 256 then
        match extValToNat? idxVal with
        | some b => some (.u8 (if b < 8 then ((BitVec.ofNat 8 v) &&& ~~~(1#8 <<< b)).toNat else v))
        | none   => some .err
      else some .err
    | _ => some .err
  | "abs" =>
    match args with
    | [.i64 n] => some (.i64 (Int.ofNat n.natAbs))
    | [.fixed s r] => some (.fixed s (Int.ofNat r.natAbs))
    | [.rat n d] => if 0 < d then some (.rat (Int.ofNat n.natAbs) d) else some .err
    | [.u64 w] => some (.u64 w)
    | [.u8 b] => if b < 256 then some (.u8 b) else some .err
    | _ => some .err
  | "min" =>
    match args with
    | [a, b] =>
      match extValOrd .le a b with
      | .bool true  => some a
      | .bool false => some b
      | _           => some .err
    | _ => some .err
  | "max" =>
    match args with
    | [a, b] =>
      match extValOrd .le a b with
      | .bool true  => some b
      | .bool false => some a
      | _           => some .err
    | _ => some .err
  | "clamp" =>
    match args with
    | [x, lo, hi] =>
      match extValOrd .le lo hi with
      | .bool true =>
        match extValOrd .lt x lo with
        | .bool true => some lo
        | .bool false =>
          match extValOrd .gt x hi with
          | .bool true  => some hi
          | .bool false => some x
          | _           => some .err
        | _ => some .err
      | _ => some .err
    | _ => some .err
  | "argmax" =>
    match args with
    | [.map entries] => some (extArgExtremum true entries)
    | [.arr xs] =>
      let indexed := (List.range xs.length).zipWith (fun i v => (BitVec.ofNat 64 i, v)) xs
      some (extArgExtremum true indexed)
    | [.bytes bs] =>
      let indexed := (List.range bs.length).zipWith (fun i b => (BitVec.ofNat 64 i, ExtVal.u8 b.toNat)) bs
      some (extArgExtremum true indexed)
    | _ => some .err
  | "argmin" =>
    match args with
    | [.map entries] => some (extArgExtremum false entries)
    | [.arr xs] =>
      let indexed := (List.range xs.length).zipWith (fun i v => (BitVec.ofNat 64 i, v)) xs
      some (extArgExtremum false indexed)
    | [.bytes bs] =>
      let indexed := (List.range bs.length).zipWith (fun i b => (BitVec.ofNat 64 i, ExtVal.u8 b.toNat)) bs
      some (extArgExtremum false indexed)
    | _ => some .err
  | "fixed_raw" =>
    match args with
    | [.i64 n] => some (.fixed 0 n)
    | [.u64 w] => some (.fixed 0 (I64.toSignedInt w))
    | [.u8 b] => if b < 256 then some (.fixed 0 (Int.ofNat b)) else some .err
    | [.fixed _ r] => some (.fixed 0 r)
    | _ => some .err
  | "to_i64" =>
    match args with
    | [.fixed s r] => some (.i64 (if 0 < s then r.tdiv (Int.ofNat s) else r))
    | [.i64 n] => some (.i64 n)
    | [.u64 w] => some (.i64 (I64.toSignedInt w))
    | [.u8 b] => if b < 256 then some (.i64 (Int.ofNat b)) else some .err
    | [.rat n d] => if 0 < d then some (.i64 (n.tdiv (Int.ofNat d))) else some .err
    | _ => some .err
  | "to_real" =>
    match args with
    | [.fixed s r] => some (if 0 < s then .rat r s else .rat r 1)
    | [.rat n d] => if 0 < d then some (.rat n d) else some .err
    | [.i64 n] => some (.rat n 1)
    | [.u64 w] => some (.rat (Int.ofNat w.toNat) 1)
    | [.u8 b] => if b < 256 then some (.rat (Int.ofNat b) 1) else some .err
    | _ => some .err
  | "contains" =>
    match args with
    | [.arr xs, elem] =>
      let rec checkAny : List ExtVal → ExtVal
        | [] => .bool false
        | x :: rest =>
          match extValEqAux 16 x elem with
          | some true  => .bool true
          | some false => checkAny rest
          | none       => .err
      some (checkAny xs)
    | [.bytes bs, elem] =>
      match extValToNat? elem with
      | some n => some (.bool (bs.any (fun b => b.toNat == n)))
      | none   => some .err
    | [.map entries, .u64 k] => some (.bool (entries.any (fun p => p.1 == k)))
    | _ => some .err
  | "has_key" =>
    match args with
    | [.map entries, .u64 k] => some (.bool (entries.any (fun p => p.1 == k)))
    | [.arr xs, elem] =>
      let rec checkAnyKey : List ExtVal → ExtVal
        | [] => .bool false
        | x :: rest =>
          match extValEqAux 16 x elem with
          | some true  => .bool true
          | some false => checkAnyKey rest
          | none       => .err
      some (checkAnyKey xs)
    | _ => some .err
  | "sample_u64" =>
    match args with
    | [.arr ws, idxVal] =>
      match extValToNat? idxVal with
      | some i =>
        match ws[i]? with
        | some (.u64 w) => some (.u64 w)
        | _             => some .err
      | none => some .err
    | _ => some .err
  | "sample_range" =>
    match args with
    | [.arr ws, idxVal, loVal, hiVal] =>
      match extValToNat? idxVal, extValToNat? loVal, extValToNat? hiVal with
      | some i, some lo, some hi =>
        if lo < hi then
          match ws[i]? with
          | some (.u64 w) => some (.u64 (BitVec.ofNat 64 (lo + (w.toNat % (hi - lo)))))
          | _             => some .err
        else some .err
      | _, _, _ => some .err
    | _ => some .err
  | "sum" =>
    match args with
    | [.arr xs] =>
      match xs with
      | [] => some (.u64 0#64)
      | x0 :: rest =>
        let init : ExtVal := match x0 with
          | .u8 b => if b < 256 then .u64 (BitVec.ofNat 64 b) else .err
          | _     => x0
        some (rest.foldl (fun acc v => extEvalArithBit .add acc v) init)
    | [.bytes bs] => some (.u64 (BitVec.ofNat 64 (bs.foldl (fun acc b => acc + b.toNat) 0)))
    | [.map entries] =>
      match entries with
      | [] => some (.u64 0#64)
      | (_, v0) :: rest => some (rest.foldl (fun acc p => extEvalArithBit .add acc p.2) v0)
    | _ => some .err
  | "pow_mod" =>
    match args with
    | [bVal, eVal, mVal] =>
      match extValToNat? bVal, extValToNat? eVal, extValToNat? mVal with
      | some b, some e, some m =>
        if m == 0 then some .err
        else some (.u64 (BitVec.ofNat 64 (powModNat b e m)))
      | _, _, _ => some .err
    | _ => some .err
  | "bag_size" =>
    match args with
    | [.arr counts] =>
      let rec go : List ExtVal → Nat → ExtVal
        | [], acc => .u64 (BitVec.ofNat 64 acc)
        | .u64 c :: rest, acc => go rest (acc + c.toNat)
        | _, _ => .err
      some (go counts 0)
    | _ => some .err
  | "bag_count" =>
    match args with
    | [.arr counts, .enumVal en vn []] =>
      match env.enums.find? (fun e => e.name == en) with
      | none => some .err
      | some ed =>
        match ed.variants.findIdx? (fun p => p.1 == vn) with
        | some idx =>
          match counts[idx]? with
          | some v => some v
          | none   => some .err
        | none => some .err
    | [.arr counts, idxVal] =>
      match extValToNat? idxVal with
      | some idx =>
        match counts[idx]? with
        | some v => some v
        | none   => some .err
      | none => some .err
    | _ => some .err
  | "bag_from_counts" =>
    if args.all (fun v => match v with | .u64 _ => true | _ => false) then some (.arr args)
    else some .err
  | "always" =>
    match args with
    | [.bool b] => some (.bool b)
    | _         => some .err
  | "ok" =>
    match args with
    | [v] => some (.enumVal "Result" "Ok" [v])
    | _   => some .err
  | "some" =>
    match args with
    | [v] => some (.enumVal "Option" "Some" [v])
    | _   => some .err
  | _ => env.hooks.evalBuiltin env.enums env.crnRules fnName args
/-- Look up a nullary enum variant by bare variant name across declared enums. -/
def lookupNullaryEnumVar (enums : List ExtEnumDecl) (name : String) : Option ExtVal :=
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
private def evalForallRangeAux (evalStep : Nat → ExtVal) : Nat → Nat → ExtVal
  | 0, _ => .bool true
  | k + 1, cur =>
    match evalStep cur with
    | .bool true  => evalForallRangeAux evalStep k (cur + 1)
    | .bool false => .bool false
    | _           => .err
private def evalExistsRangeAux (evalStep : Nat → ExtVal) : Nat → Nat → ExtVal
  | 0, _ => .bool false
  | k + 1, cur =>
    match evalStep cur with
    | .bool true  => .bool true
    | .bool false => evalExistsRangeAux evalStep k (cur + 1)
    | _           => .err
private def evalSumRangeAux (evalStep : Nat → ExtVal) : Nat → Nat → Option ExtVal → ExtVal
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
        match extEvalArithBit .add acc vNorm with
        | .err => .err
        | acc' => evalSumRangeAux evalStep k (cur + 1) (some acc')
private def evalCountRangeAux (evalStep : Nat → ExtVal) : Nat → Nat → Nat → ExtVal
  | 0, _, acc => .u64 (BitVec.ofNat 64 acc)
  | k + 1, cur, acc =>
    match evalStep cur with
    | .bool true  => evalCountRangeAux evalStep k (cur + 1) (acc + 1)
    | .bool false => evalCountRangeAux evalStep k (cur + 1) acc
    | _           => .err
/-- Exact, total, fail-closed fuel-bounded operational evaluator for `ExtExpr`. - Fuel exhaustion, unknown variables/functions, out-of-bounds indices, and type errors ALL return `ExtVal.err`. - Short-circuits boolean `&&`, `||`, `->`, and `ite` ONLY after the guard evaluates to a genuine `.bool b` (never on `.err`!). -/
def evalExtExpr : Nat → ExtEnv → ExtExpr → ExtVal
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
  | fuel + 1, env, .old inner => evalExtExpr fuel env.toOld inner
  | fuel + 1, env, .unOp op e =>
    match op, evalExtExpr fuel env e with
    | .not, .bool b => .bool (!b)
    | .neg, .i64 n => .i64 (-n)
    | .neg, .u64 w => .i64 (-(Int.ofNat w.toNat))
    | .neg, .rat n d => if 0 < d then .rat (-n) d else .err
    | .neg, .fixed s r => .fixed s (-r)
    | .bitNot, .u64 w => .u64 (~~~w)
    | .bitNot, .u8 b => if b < 256 then .u8 (255 - b) else .err
    | _, _ => .err
  | fuel + 1, env, .binOp .and lhs rhs =>
    match evalExtExpr fuel env lhs with
    | .bool false => .bool false
    | .bool true  =>
      match evalExtExpr fuel env rhs with
      | .bool b => .bool b
      | _       => .err
    | _ => .err
  | fuel + 1, env, .binOp .or lhs rhs =>
    match evalExtExpr fuel env lhs with
    | .bool true  => .bool true
    | .bool false =>
      match evalExtExpr fuel env rhs with
      | .bool b => .bool b
      | _       => .err
    | _ => .err
  | fuel + 1, env, .binOp .implies lhs rhs =>
    match evalExtExpr fuel env lhs with
    | .bool false => .bool true
    | .bool true  =>
      match evalExtExpr fuel env rhs with
      | .bool b => .bool b
      | _       => .err
    | _ => .err
  | fuel + 1, env, .binOp .iff lhs rhs =>
    match evalExtExpr fuel env lhs, evalExtExpr fuel env rhs with
    | .bool a, .bool b => .bool (a == b)
    | _, _             => .err
  | fuel + 1, env, .binOp .eq lhs rhs =>
    match extValEqAux 32 (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs) with
    | some b => .bool b
    | none   => .err
  | fuel + 1, env, .binOp .ne lhs rhs =>
    match extValEqAux 32 (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs) with
    | some b => .bool (!b)
    | none   => .err
  | fuel + 1, env, .binOp .lt lhs rhs => extValOrd .lt (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs)
  | fuel + 1, env, .binOp .le lhs rhs => extValOrd .le (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs)
  | fuel + 1, env, .binOp .gt lhs rhs => extValOrd .gt (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs)
  | fuel + 1, env, .binOp .ge lhs rhs => extValOrd .ge (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs)
  | fuel + 1, env, .binOp op lhs rhs => extEvalArithBit op (evalExtExpr fuel env lhs) (evalExtExpr fuel env rhs)
  | fuel + 1, env, .ite cond thenE elseE =>
    match evalExtExpr fuel env cond with
    | .bool true  => evalExtExpr fuel env thenE
    | .bool false => evalExtExpr fuel env elseE
    | _           => .err
  | fuel + 1, env, .letIn name val body =>
    match evalExtExpr fuel env val with
    | .err => .err
    | v    => evalExtExpr fuel (env.bind name v) body
  | fuel + 1, env, .index base idx =>
    let bv := evalExtExpr fuel env base
    let iv := evalExtExpr fuel env idx
    match bv, extValToNat? iv with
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
      | none   => if i < EXT_MAP_SLOTS then .u64 0#64 else .err
    | _, _ => .err
  | fuel + 1, env, .field base fieldName =>
    match evalExtExpr fuel env base with
    | .structVal _ fields => (lookupStr fields fieldName).getD .err
    | _ => .err
  | fuel + 1, env, .len inner =>
    match evalExtExpr fuel env inner with
    | .bytes bs => .u64 (BitVec.ofNat 64 bs.length)
    | .arr xs   => .u64 (BitVec.ofNat 64 xs.length)
    | .map es   => .u64 (BitVec.ofNat 64 es.length)
    | _         => .err
  | fuel + 1, env, .structLit name fields =>
    let evalOne : String × ExtExpr → Option (String × ExtVal) := fun (fn, fe) =>
      match evalExtExpr fuel env fe with
      | .err => none
      | v    => some (fn, v)
    match mapOptionM evalOne fields with
    | none    => .err
    | some vs =>
      match env.structs.find? (fun s => s.name == name) with
      | some sd =>
        let ordered := sd.fields.map (fun ft =>
          match lookupStr vs ft.1 with
          | some fv => (ft.1, coerceExtValToType env.structs env.enums EXT_TYPE_FUEL fv ft.2)
          | none    => (ft.1, .err))
        if ordered.any (fun p => match p.2 with | .err => true | _ => false) then .err
        else .structVal name ordered
      | none => .structVal name vs
  | fuel + 1, env, .arrayLit elems =>
    let evalOne : ExtExpr → Option ExtVal := fun e =>
      match evalExtExpr fuel env e with
      | .err => none
      | v    => some v
    match mapOptionM evalOne elems with
    | none    => .err
    | some vs => .arr vs
  | fuel + 1, env, .enumLit enumName variantName args =>
    let evalOne : ExtExpr → Option ExtVal := fun e =>
      match evalExtExpr fuel env e with
      | .err => none
      | v    => some v
    match mapOptionM evalOne args with
    | none    => .err
    | some vs => .enumVal enumName variantName vs
  | fuel + 1, env, .call fnName args =>
    let evalRelate (rel : Option (ExtVal → Option ExtVal)) (arg : ExtExpr) : ExtVal :=
      match rel with
      | some f =>
        match evalExtExpr fuel env arg with
        | .err => .err
        | v    => (f v).getD .err
      | none =>
        match evalExtExpr fuel env arg with
        | .err => .err
        | v =>
          match env.defs.find? (fun d => d.name == fnName) with
          | some defDecl =>
            if defDecl.params.length == 1 then
              let bindings := defDecl.params.zipWith (fun p a =>
                (p.1, coerceExtValToType env.structs env.enums EXT_TYPE_FUEL a p.2)) [v]
              let res := evalExtExpr fuel { env with locals := bindings } defDecl.body
              coerceExtValToType env.structs env.enums EXT_TYPE_FUEL res defDecl.retTy
            else .err
          | none => .err
    match fnName, args with
    | "happens_before", [e1, e2] =>
      let evalOne : ExtExpr → Option ExtVal := fun e =>
        match evalExtExpr fuel env e with
        | .err => none
        | v    => some v
      match e1, e2 with
      | .call n1 a1, .call n2 a2 =>
        match mapOptionM evalOne a1, mapOptionM evalOne a2 with
        | some v1, some v2 => .bool (checkHappensBeforeEvents env.traceEffects n1 v1 n2 v2)
        | _, _             => .err
      | _, _ =>
        match evalExtExpr fuel env e1, evalExtExpr fuel env e2 with
        | .err, _ => .err
        | _, .err => .err
        | v1, v2  => .bool (checkHappensBeforeEvents env.traceEffects "" [v1] "" [v2])
    | "always", [p] =>
      match evalExtExpr fuel env p with
      | .bool b => .bool b
      | _       => .err
    | "encode", [arg] => evalRelate env.relateFwd arg
    | "decode", [arg] => evalRelate env.relateInv arg
    | "forward", [arg] => evalRelate env.relateFwd arg
    | "inverse", [arg] => evalRelate env.relateInv arg
    | _, _ =>
      let evalOne : ExtExpr → Option ExtVal := fun e =>
        match evalExtExpr fuel env e with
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
              (p.1, coerceExtValToType env.structs env.enums EXT_TYPE_FUEL v p.2)) argVals
            let res := evalExtExpr fuel { env with locals := bindings } defDecl.body
            coerceExtValToType env.structs env.enums EXT_TYPE_FUEL res defDecl.retTy
          else .err
        | none => (evalExtBuiltin env fnName argVals).getD .err
  | fuel + 1, env, .forallRange varName lo hi body =>
    match extValToNat? (evalExtExpr fuel env lo), extValToNat? (evalExtExpr fuel env hi) with
    | some l, some h =>
      evalForallRangeAux (fun cur => evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l
    | _, _ => .err
  | fuel + 1, env, .existsRange varName lo hi body =>
    match extValToNat? (evalExtExpr fuel env lo), extValToNat? (evalExtExpr fuel env hi) with
    | some l, some h =>
      evalExistsRangeAux (fun cur => evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l
    | _, _ => .err
  | fuel + 1, env, .sumRange varName lo hi body =>
    match extValToNat? (evalExtExpr fuel env lo), extValToNat? (evalExtExpr fuel env hi) with
    | some l, some h =>
      evalSumRangeAux (fun cur => evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l none
    | _, _ => .err
  | fuel + 1, env, .countRange varName lo hi body =>
    match extValToNat? (evalExtExpr fuel env lo), extValToNat? (evalExtExpr fuel env hi) with
    | some l, some h =>
      evalCountRangeAux (fun cur => evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 cur))) body) (h - l) l 0
    | _, _ => .err
  | fuel + 1, env, .causalDo varName val target =>
    match evalExtExpr fuel env val with
    | .err => .err
    | v    => evalExtExpr fuel (env.bind varName v) target
  | _ + 1, env, .hyperField runVar fieldName => (env.lookup (runVar ++ "." ++ fieldName)).getD .err
  | _ + 1, _, .forallTyped _ _ _ => .err
  | _ + 1, _, .existsTyped _ _ _ => .err
private def extExprHasTypedQuantScan (onCall : String → Bool) : ExtExpr → Bool
  | .forallTyped _ _ _ => true
  | .existsTyped _ _ _ => true
  | .old inner => extExprHasTypedQuantScan onCall inner
  | .unOp _ inner => extExprHasTypedQuantScan onCall inner
  | .binOp _ l r => extExprHasTypedQuantScan onCall l || extExprHasTypedQuantScan onCall r
  | .ite c t f =>
    extExprHasTypedQuantScan onCall c ||
    extExprHasTypedQuantScan onCall t ||
    extExprHasTypedQuantScan onCall f
  | .letIn _ v b => extExprHasTypedQuantScan onCall v || extExprHasTypedQuantScan onCall b
  | .forallRange _ lo hi b =>
    extExprHasTypedQuantScan onCall lo ||
    extExprHasTypedQuantScan onCall hi ||
    extExprHasTypedQuantScan onCall b
  | .existsRange _ lo hi b =>
    extExprHasTypedQuantScan onCall lo ||
    extExprHasTypedQuantScan onCall hi ||
    extExprHasTypedQuantScan onCall b
  | .causalDo _ v t => extExprHasTypedQuantScan onCall v || extExprHasTypedQuantScan onCall t
  | .call fnName args => extExprListHasTypedQuantScan onCall args || onCall fnName
  | _ => false
where
  extExprListHasTypedQuantScan (onCall : String → Bool) : List ExtExpr → Bool
    | [] => false
    | x :: xs => extExprHasTypedQuantScan onCall x || extExprListHasTypedQuantScan onCall xs
/-- Detects whether an expression contains a non-finite typed quantifier (`forallTyped` / `existsTyped`) either directly or transitively through `def` calls in `defs`. -/
def extExprHasTypedQuantIn (defs : List ExtDefDecl) : Nat → ExtExpr → Bool
  | 0, _ => true
  | defFuel + 1, e =>
    extExprHasTypedQuantScan (fun fnName =>
      match defs.find? (fun d => d.name == fnName) with
      | some dd => extExprHasTypedQuantIn defs defFuel dd.body
      | none    => false) e
/-- Syntactic typed-quantifier detector (without `def` expansion). -/
def extExprHasTypedQuant (e : ExtExpr) : Bool :=
  extExprHasTypedQuantIn [] EXT_QUANT_SCAN_FUEL e
/-- Complete, strictly fail-closed 3-valued propositional predicate denotation for `ExtExpr`: - `target = true`: holds IFF `e` cleanly evaluates to `.bool true` (never `.err`!). - `target = false`: holds IFF `e` cleanly evaluates to `.bool false` (never `.err`!). - Supports ALL boolean connectives (`.not`, `.and`, `.or`, `.implies`, `.iff`), `.ite`, `.letIn`, `.causalDo`, `.old` (preserving lexical `locals`), `.forallRange`, `.existsRange`, `.forallTyped`, `.existsTyped`, `.call "always"`, and `.call` expansion into `env.defs`! -/
def evalExtPredValAux : Nat → ExtEnv → ExtExpr → Bool → Prop
  | 0, _, _, _ => False
  | fuel + 1, env, e, target =>
    if !extExprHasTypedQuantIn env.defs EXT_QUANT_SCAN_FUEL e then
      evalExtExpr (fuel + 1) env e = .bool target
    else
      match e with
      | .forallTyped varName ty body =>
        if target then
          ∀ v : ExtVal, ExtVal.hasType env.structs env.enums v ty →
            evalExtPredValAux fuel (env.bind varName v) body true
        else
          ∃ v : ExtVal, ExtVal.hasType env.structs env.enums v ty ∧
            evalExtPredValAux fuel (env.bind varName v) body false
      | .existsTyped varName ty body =>
        if target then
          ∃ v : ExtVal, ExtVal.hasType env.structs env.enums v ty ∧
            evalExtPredValAux fuel (env.bind varName v) body true
        else
          ∀ v : ExtVal, ExtVal.hasType env.structs env.enums v ty →
            evalExtPredValAux fuel (env.bind varName v) body false
      | .forallRange varName lo hi body =>
        ∃ l h : Nat,
          extValToNat? (evalExtExpr fuel env lo) = some l ∧
          extValToNat? (evalExtExpr fuel env hi) = some h ∧
          if target then
            ∀ j : Nat, l ≤ j → j < h →
              evalExtPredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body true
          else
            ∃ j : Nat, l ≤ j ∧ j < h ∧
              evalExtPredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body false
      | .existsRange varName lo hi body =>
        ∃ l h : Nat,
          extValToNat? (evalExtExpr fuel env lo) = some l ∧
          extValToNat? (evalExtExpr fuel env hi) = some h ∧
          if target then
            ∃ j : Nat, l ≤ j ∧ j < h ∧
              evalExtPredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body true
          else
            ∀ j : Nat, l ≤ j → j < h →
              evalExtPredValAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body false
      | .unOp .not inner => evalExtPredValAux fuel env inner (!target)
      | .binOp .and lhs rhs =>
        if target then
          evalExtPredValAux fuel env lhs true ∧ evalExtPredValAux fuel env rhs true
        else
          evalExtPredValAux fuel env lhs false ∨
          (evalExtPredValAux fuel env lhs true ∧ evalExtPredValAux fuel env rhs false)
      | .binOp .or lhs rhs =>
        if target then
          evalExtPredValAux fuel env lhs true ∨
          (evalExtPredValAux fuel env lhs false ∧ evalExtPredValAux fuel env rhs true)
        else
          evalExtPredValAux fuel env lhs false ∧ evalExtPredValAux fuel env rhs false
      | .binOp .implies lhs rhs =>
        if target then
          evalExtPredValAux fuel env lhs false ∨
          (evalExtPredValAux fuel env lhs true ∧ evalExtPredValAux fuel env rhs true)
        else
          evalExtPredValAux fuel env lhs true ∧ evalExtPredValAux fuel env rhs false
      | .binOp .iff lhs rhs =>
        if target then
          (evalExtPredValAux fuel env lhs true ∧ evalExtPredValAux fuel env rhs true) ∨
          (evalExtPredValAux fuel env lhs false ∧ evalExtPredValAux fuel env rhs false)
        else
          (evalExtPredValAux fuel env lhs true ∧ evalExtPredValAux fuel env rhs false) ∨
          (evalExtPredValAux fuel env lhs false ∧ evalExtPredValAux fuel env rhs true)
      | .ite cond thenE elseE =>
        (evalExtPredValAux fuel env cond true ∧ evalExtPredValAux fuel env thenE target) ∨
        (evalExtPredValAux fuel env cond false ∧ evalExtPredValAux fuel env elseE target)
      | .letIn name val body =>
        let v := evalExtExpr fuel env val
        v ≠ .err ∧ evalExtPredValAux fuel (env.bind name v) body target
      | .causalDo varName val targetE =>
        let v := evalExtExpr fuel env val
        v ≠ .err ∧ evalExtPredValAux fuel (env.bind varName v) targetE target
      | .old inner => evalExtPredValAux fuel env.toOld inner target
      | .call "always" [p] => evalExtPredValAux fuel env p target
      | .call fnName args =>
        match env.defs.find? (fun d => d.name == fnName) with
        | some defDecl =>
          let evalOne : ExtExpr → Option ExtVal := fun a =>
            match evalExtExpr fuel env a with
            | .err => none
            | v    => some v
          match mapOptionM evalOne args with
          | none => False
          | some argVals =>
            argVals.length = defDecl.params.length ∧
            let bindings := defDecl.params.zipWith (fun p v =>
              (p.1, coerceExtValToType env.structs env.enums EXT_TYPE_FUEL v p.2)) argVals
            evalExtPredValAux fuel { env with locals := bindings } defDecl.body target
        | none => evalExtExpr (fuel + 1) env e = .bool target
      | _ => evalExtExpr (fuel + 1) env e = .bool target
/-- Legacy alias for positive predicate denotation at arbitrary fuel. -/
def evalExtPredAux (fuel : Nat) (env : ExtEnv) (e : ExtExpr) : Prop :=
  evalExtPredValAux fuel env e true
/-- Top-level fail-closed positive predicate denotation (`e` cleanly evaluates to `true`). -/
def evalExtPred (env : ExtEnv) (e : ExtExpr) : Prop :=
  evalExtPredValAux EXT_EVAL_FUEL env e true
/-- Top-level fail-closed negative predicate denotation (`e` cleanly evaluates to `false`, NEVER `.err`). -/
def evalExtPredFalse (env : ExtEnv) (e : ExtExpr) : Prop :=
  evalExtPredValAux EXT_EVAL_FUEL env e false
/-- Clean boolean totality predicate: `e` cleanly evaluates to either `true` or `false` (never `.err`). -/
def evalExtPredTotal (env : ExtEnv) (e : ExtExpr) : Prop :=
  evalExtPred env e ∨ evalExtPredFalse env e
/-- Fail-closed soundness lemma: any quantifier-free expression evaluating to `.err` ALWAYS evaluates to `False` under BOTH `evalExtPred` and `evalExtPredFalse`. -/
theorem evalExtPred_of_err_false (env : ExtEnv) (e : ExtExpr)
    (hnoq : extExprHasTypedQuantIn env.defs EXT_QUANT_SCAN_FUEL e = false)
    (herr : evalExtExpr EXT_EVAL_FUEL env e = .err) :
    ¬ evalExtPred env e := by
  intro hp
  change (if !extExprHasTypedQuantIn env.defs EXT_QUANT_SCAN_FUEL e then
    evalExtExpr EXT_EVAL_FUEL env e = .bool true else _) at hp
  rw [hnoq] at hp
  change evalExtExpr EXT_EVAL_FUEL env e = .bool true at hp
  rw [herr] at hp; cases hp
/-- Evaluate a list of `ExtParamDecl`s sequentially into `(name, val)` bindings. -/
def evalExtParams (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (defs : List ExtDefDecl) (params : List ExtParamDecl)
    (hooks : DomainHooks := {}) : List (String × ExtVal) :=
  params.foldl (fun acc p =>
    let env : ExtEnv := { vars := acc, defs := defs, structs := structs, enums := enums, hooks := hooks }
    let raw := evalExtExpr EXT_EVAL_FUEL env p.val
    let v := coerceExtValToType structs enums EXT_TYPE_FUEL raw p.ty
    (p.name, v) :: acc) []
/-- Check that every parameter in `params` evaluates cleanly and satisfies its declared type. -/
def extParamsValid (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (defs : List ExtDefDecl) (params : List ExtParamDecl)
    (hooks : DomainHooks := {}) : Prop :=
  let envVars := evalExtParams structs enums defs params hooks
  ∀ p ∈ params, ∃ v, lookupStr envVars p.name = some v ∧ ExtVal.hasType structs enums v p.ty

/-! Section 4: Fixed, Spec-Derived RV64IM ABI (ZERO Existential Caller-Chosen Codec!) -/
/-- Returns `true` iff a `ExtType` fits in a single scalar RV64 register (`x10`/`x11`). -/
def isExtSingleScalarType (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → Bool
  | 0, _ => false
  | fuel + 1, .graded _ _ inner => isExtSingleScalarType structs enums fuel inner
  | _ + 1, .u64 | _ + 1, .i64 | _ + 1, .u8 | _ + 1, .bool | _ + 1, .unit
  | _ + 1, .fixed _ | _ + 1, .bitset _ | _ + 1, .specLevel _ | _ + 1, .chan _ => true
  | _ + 1, .named name =>
    match enums.find? (fun e => e.name == name) with
    | some ed => ed.variants.all (fun p => p.2.isEmpty)
    | none    => false
  | _, _ => false
/-- Returns `true` iff a `ExtType` is passed in RAM (`IN_BASE`) rather than scalar metadata registers. -/
def isExtMemoryArgType (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (ty : ExtType) : Bool :=
  !isExtSingleScalarType structs enums EXT_TYPE_FUEL ty
/-- Deterministic, spec-derived RV64IM word serializer for `ExtVal`. - `Bytes` -> `WrelaCore.Core.DataAndStreams.packBytesToU64` (`[len] ++ packChunksLE bs`) - `U64` / `Bitset<W>` -> `[w]` - `U8` -> `[BitVec.ofNat 64 b]` - `I64` / `Fixed<S>` -> `[I64.ofSignedInt n]` - `Bool` -> `[0#64 | 1#64]`, `Unit` -> `[0#64]` - `Enum` -> `[variantIdx] ++ args` - `Struct` -> field concatenation in declaration order - Fixed `Array<T>[N]` (`min = max`) -> element concatenation - Variable `Array<T>[min..max]` -> `[len] ++ elements` - `Map<U64, V>` -> canonical fixed 4-slot table (`EXT_MAP_SLOTS = 4` values for keys `0..3`). -/
def encodeExtValAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → ExtVal → List Word
  | 0, _, _ => []
  | fuel + 1, .graded _ _ inner, v => encodeExtValAux structs enums fuel inner v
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
    let body := (xs.map (encodeExtValAux structs enums fuel elem)).flatten
    if minLen == maxLen then body else BitVec.ofNat 64 xs.length :: body
  | fuel + 1, .map _ valTy, .map entries =>
    let dVal := defaultExtVal structs enums fuel valTy
    ((List.range EXT_MAP_SLOTS).map (fun k =>
      let v := (lookupMapU64 entries (BitVec.ofNat 64 k)).getD dVal
      encodeExtValAux structs enums fuel valTy v)).flatten
  | fuel + 1, .set elem, .arr xs =>
    BitVec.ofNat 64 xs.length :: (xs.map (encodeExtValAux structs enums fuel elem)).flatten
  | _ + 1, .option _, .enumVal "Option" "None" [] => [0#64]
  | fuel + 1, .option inner, .enumVal "Option" "Some" [v] => 1#64 :: encodeExtValAux structs enums fuel inner v
  | fuel + 1, .result okTy _, .enumVal "Result" "Ok" [v] => 0#64 :: encodeExtValAux structs enums fuel okTy v
  | fuel + 1, .result _ errTy, .enumVal "Result" "Err" [e] => 1#64 :: encodeExtValAux structs enums fuel errTy e
  | fuel + 1, .named name, .structVal _ fvals =>
    match structs.find? (fun s => s.name == name) with
    | none => []
    | some sd =>
      (sd.fields.map (fun ft =>
        match lookupStr fvals ft.1 with
        | some fv => encodeExtValAux structs enums fuel ft.2 fv
        | none    => [])).flatten
  | fuel + 1, .named name, .enumVal _ vname args =>
    match enums.find? (fun e => e.name == name) with
    | none => []
    | some ed =>
      match ed.variants.findIdx? (fun p => p.1 == vname),
            ed.variants.find? (fun p => p.1 == vname) with
      | some idx, some (_, argTys) =>
        BitVec.ofNat 64 idx :: (argTys.zipWith (encodeExtValAux structs enums fuel) args).flatten
      | _, _ => []
  | _ + 1, .entropy _, .arr xs => xs.map (fun x => match x with | .u64 w => w | _ => 0#64)
  | fuel + 1, .dist inner, .arr xs =>
    BitVec.ofNat 64 xs.length :: (xs.map (encodeExtValAux structs enums fuel inner)).flatten
  | _ + 1, .specLevel _, .u64 w => [w]
  | _ + 1, .bag _, .arr xs => xs.map (fun x => match x with | .u64 w => w | _ => 0#64)
  | _ + 1, .chan _, .u64 w => [w]
  | _, _, _ => []
/-- Top-level fixed RV64IM encoder for a `ExtVal` at its declared `ExtType`. -/
def encodeExtVal (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (ty : ExtType) (v : ExtVal) : List Word :=
  encodeExtValAux structs enums EXT_TYPE_FUEL ty v
private def decSeqN {α σ : Type} (step : σ → Option (α × σ)) : Nat → σ → Option (List α × σ)
  | 0, cur => some ([], cur)
  | k + 1, cur =>
    match step cur with
    | none => none
    | some (v, cur') =>
      match decSeqN step k cur' with
      | none => none
      | some (vs, fin) => some (v :: vs, fin)
private def decSeqMapSlots {σ : Type} (step : σ → Option (ExtVal × σ)) :
    Nat → Nat → σ → Option (List (U64 × ExtVal) × σ)
  | 0, _, cur => some ([], cur)
  | k + 1, idx, cur =>
    match step cur with
    | none => none
    | some (v, cur') =>
      match decSeqMapSlots step k (idx + 1) cur' with
      | none => none
      | some (es, fin) => some ((BitVec.ofNat 64 idx, v) :: es, fin)
private def decSeqFields {σ : Type} (step : ExtType → σ → Option (ExtVal × σ)) :
    List (String × ExtType) → σ → Option (List (String × ExtVal) × σ)
  | [], cur => some ([], cur)
  | (fn, ft) :: restF, cur =>
    match step ft cur with
    | none => none
    | some (v, cur') =>
      match decSeqFields step restF cur' with
      | none => none
      | some (fvs, fin) => some ((fn, v) :: fvs, fin)
private def decSeqTypes {σ : Type} (step : ExtType → σ → Option (ExtVal × σ)) :
    List ExtType → σ → Option (List ExtVal × σ)
  | [], cur => some ([], cur)
  | t :: restT, cur =>
    match step t cur with
    | none => none
    | some (v, cur') =>
      match decSeqTypes step restT cur' with
      | none => none
      | some (vs, fin) => some (v :: vs, fin)
/-- Deterministic, spec-derived, canonical prefix-free RV64IM word decoder for `ExtVal`. Enforces `.unit` zero word (`w == 0#64`), canonical zero-padded `Bytes` tail bits, key typing for `.map`, bounded `.set`/`.dist` lengths, and `effectiveEntropyWordLen`. -/
def decodeExtValAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → List Word → Option (ExtVal × List Word)
  | 0, _, _ => none
  | fuel + 1, .graded _ _ inner, ws => decodeExtValAux structs enums fuel inner ws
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
      (decSeqN (decodeExtValAux structs enums fuel elem) minLen ws).map (fun p => (.arr p.1, p.2))
    else
      match ws with
      | [] => none
      | lenW :: rest =>
        let n := lenW.toNat
        if minLen ≤ n && n ≤ maxLen then
          (decSeqN (decodeExtValAux structs enums fuel elem) n rest).map (fun p => (.arr p.1, p.2))
        else none
  | fuel + 1, .map keyTy valTy, ws =>
    let keysOk := (List.range EXT_MAP_SLOTS).all (fun k =>
      ExtVal.hasTypeBool structs enums fuel (.u64 (BitVec.ofNat 64 k)) keyTy)
    if !keysOk then none
    else
      (decSeqMapSlots (decodeExtValAux structs enums fuel valTy) EXT_MAP_SLOTS 0 ws).map
        (fun p => (.map p.1, p.2))
  | fuel + 1, .set elem, lenW :: rest =>
    if lenW.toNat ≤ EXT_MAX_COLLECTION_LEN then
      (decSeqN (decodeExtValAux structs enums fuel elem) lenW.toNat rest).map
        (fun p => (.arr p.1, p.2))
    else none
  | _ + 1, .option _, 0#64 :: rest => some (.enumVal "Option" "None" [], rest)
  | fuel + 1, .option inner, 1#64 :: rest =>
    (decodeExtValAux structs enums fuel inner rest).map (fun p => (.enumVal "Option" "Some" [p.1], p.2))
  | fuel + 1, .result okTy _, 0#64 :: rest =>
    (decodeExtValAux structs enums fuel okTy rest).map (fun p => (.enumVal "Result" "Ok" [p.1], p.2))
  | fuel + 1, .result _ errTy, 1#64 :: rest =>
    (decodeExtValAux structs enums fuel errTy rest).map (fun p => (.enumVal "Result" "Err" [p.1], p.2))
  | fuel + 1, .named name, ws =>
    match structs.find? (fun s => s.name == name) with
    | some sd =>
      (decSeqFields (decodeExtValAux structs enums fuel) sd.fields ws).map
        (fun p => (.structVal name p.1, p.2))
    | none =>
      match enums.find? (fun e => e.name == name), ws with
      | some ed, tagW :: rest =>
        match ed.variants[tagW.toNat]? with
        | none => none
        | some (vname, argTys) =>
          (decSeqTypes (decodeExtValAux structs enums fuel) argTys rest).map
            (fun p => (.enumVal name vname p.1, p.2))
      | _, _ => none
  | _ + 1, .entropy len, ws =>
    let wLen := effectiveEntropyWordLen len
    if wLen ≤ ws.length then
      some (.arr ((ws.take wLen).map ExtVal.u64), ws.drop wLen)
    else none
  | fuel + 1, .dist inner, lenW :: rest =>
    if lenW.toNat ≤ EXT_MAX_COLLECTION_LEN then
      (decSeqN (decodeExtValAux structs enums fuel inner) lenW.toNat rest).map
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
      some (.arr ((ws.take cnt).map ExtVal.u64), ws.drop cnt)
    else none
  | _ + 1, .chan _, w :: rest => some (.u64 w, rest)
  | _, _, _ => none
/-- Top-level fixed RV64IM decoder for a `ExtVal` from a word list. -/
def decodeExtVal (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (ty : ExtType) (ws : List Word) : Option (ExtVal × List Word) :=
  decodeExtValAux structs enums EXT_TYPE_FUEL ty ws
/-- Check that `[base, base + 8 * maxWords)` lies strictly inside `[RAM_BASE, EXT_RAM_END)` with zero wraparound. -/
private def extMemRegionValid (base : Word) (maxWords : Nat) : Bool :=
  decide (RAM_BASE.toNat ≤ base.toNat ∧ base.toNat + 8 * maxWords ≤ EXT_RAM_END.toNat)
/-- Deterministic, region-bounded, cursor-driven RV64IM memory decoder directly from flat byte RAM `m` at word cursor `base + 8 * off`, enforcing `off < maxWords` and `[base, base + 8*maxWords) ⊆ [RAM_BASE, RAM_END)` so no `.set`/`.dist`/`.bytes`/`.array` read can ever wrap around 64-bit addresses or alias into another region. -/
def decodeExtValFromMemAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (maxWords : Nat := EXT_OUT_MAX_WORDS) :
    Nat → ExtType → Nat → Option (ExtVal × Nat)
  | 0, _, _ => none
  | fuel + 1, .graded _ _ inner, off => decodeExtValFromMemAux structs enums base m maxWords fuel inner off
  | _ + 1, .u64, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
    else none
  | _ + 1, .bitset width, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if width ≤ 64 && (width == 64 || w.toNat < 2 ^ width) then some (.u64 w, off + 1) else none
    else none
  | _ + 1, .u8, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if w.toNat < 256 then some (.u8 w.toNat, off + 1) else none
    else none
  | _ + 1, .i64, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      some (.i64 (I64.toSignedInt (readDword m (base + BitVec.ofNat 64 (8 * off)))), off + 1)
    else none
  | _ + 1, .fixed scale, off =>
    if extMemRegionValid base maxWords && off < maxWords && 0 < scale then
      some (.fixed scale (I64.toSignedInt (readDword m (base + BitVec.ofNat 64 (8 * off)))), off + 1)
    else none
  | _ + 1, .bool, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if w == 0#64 then some (.bool false, off + 1)
      else if w == 1#64 then some (.bool true, off + 1)
      else none
    else none
  | _ + 1, .unit, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let w := readDword m (base + BitVec.ofNat 64 (8 * off))
      if w == 0#64 then some (.unit, off + 1) else none
    else none
  | _ + 1, .rat, off =>
    if extMemRegionValid base maxWords && off + 2 ≤ maxWords then
      let wNum := readDword m (base + BitVec.ofNat 64 (8 * off))
      let wDen := readDword m (base + BitVec.ofNat 64 (8 * (off + 1)))
      if 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, off + 2) else none
    else none
  | _ + 1, .realEps _ epsDen, off =>
    if extMemRegionValid base maxWords && off + 2 ≤ maxWords then
      let wNum := readDword m (base + BitVec.ofNat 64 (8 * off))
      let wDen := readDword m (base + BitVec.ofNat 64 (8 * (off + 1)))
      if 0 < epsDen && 0 < wDen.toNat then some (.rat (I64.toSignedInt wNum) wDen.toNat, off + 2) else none
    else none
  | _ + 1, .bytes minLen maxLen, off =>
    if extMemRegionValid base maxWords && off < maxWords then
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
    if !extMemRegionValid base maxWords then none
    else if minLen == maxLen then
      (decSeqN (decodeExtValFromMemAux structs enums base m maxWords fuel elem) minLen off).map
        (fun p => (.arr p.1, p.2))
    else if off < maxWords then
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if minLen ≤ n && n ≤ maxLen then
        (decSeqN (decodeExtValFromMemAux structs enums base m maxWords fuel elem) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
    else none
  | fuel + 1, .map keyTy valTy, off =>
    let keysOk := (List.range EXT_MAP_SLOTS).all (fun k =>
      ExtVal.hasTypeBool structs enums fuel (.u64 (BitVec.ofNat 64 k)) keyTy)
    if !extMemRegionValid base maxWords || !keysOk then none
    else
      (decSeqMapSlots (decodeExtValFromMemAux structs enums base m maxWords fuel valTy)
        EXT_MAP_SLOTS 0 off).map (fun p => (.map p.1, p.2))
  | fuel + 1, .set elem, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if n ≤ EXT_MAX_COLLECTION_LEN && off + 1 + n ≤ maxWords then
        (decSeqN (decodeExtValFromMemAux structs enums base m maxWords fuel elem) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
    else none
  | fuel + 1, .option inner, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
      if tagW == 0#64 then some (.enumVal "Option" "None" [], off + 1)
      else if tagW == 1#64 then
        (decodeExtValFromMemAux structs enums base m maxWords fuel inner (off + 1)).map
          (fun p => (.enumVal "Option" "Some" [p.1], p.2))
      else none
    else none
  | fuel + 1, .result okTy errTy, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let tagW := readDword m (base + BitVec.ofNat 64 (8 * off))
      if tagW == 0#64 then
        (decodeExtValFromMemAux structs enums base m maxWords fuel okTy (off + 1)).map
          (fun p => (.enumVal "Result" "Ok" [p.1], p.2))
      else if tagW == 1#64 then
        (decodeExtValFromMemAux structs enums base m maxWords fuel errTy (off + 1)).map
          (fun p => (.enumVal "Result" "Err" [p.1], p.2))
      else none
    else none
  | fuel + 1, .named name, off =>
    if !extMemRegionValid base maxWords then none
    else
      match structs.find? (fun s => s.name == name) with
      | some sd =>
        (decSeqFields (decodeExtValFromMemAux structs enums base m maxWords fuel) sd.fields off).map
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
              (decSeqTypes (decodeExtValFromMemAux structs enums base m maxWords fuel) argTys (off + 1)).map
                (fun p => (.enumVal name vname p.1, p.2))
          else none
  | _ + 1, .entropy len, off =>
    let wLen := effectiveEntropyWordLen len
    if extMemRegionValid base maxWords && off + wLen ≤ maxWords then
      let ws := (List.range wLen).map (fun k =>
        ExtVal.u64 (readDword m (base + BitVec.ofNat 64 (8 * (off + k)))))
      some (.arr ws, off + wLen)
    else none
  | fuel + 1, .dist inner, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      let n := (readDword m (base + BitVec.ofNat 64 (8 * off))).toNat
      if n ≤ EXT_MAX_COLLECTION_LEN && off + 1 + n ≤ maxWords then
        (decSeqN (decodeExtValFromMemAux structs enums base m maxWords fuel inner) n (off + 1)).map
          (fun p => (.arr p.1, p.2))
      else none
    else none
  | _ + 1, .specLevel _, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
    else none
  | _ + 1, .bag inner, off =>
    let cnt := match inner.unwrapGraded with
      | .named enumName =>
        match enums.find? (fun e => e.name == enumName) with
        | some ed => ed.variants.length
        | none    => 0
      | _ => 0
    if extMemRegionValid base maxWords && off + cnt ≤ maxWords then
      let ws := (List.range cnt).map (fun k =>
        ExtVal.u64 (readDword m (base + BitVec.ofNat 64 (8 * (off + k)))))
      some (.arr ws, off + cnt)
    else none
  | _ + 1, .chan _, off =>
    if extMemRegionValid base maxWords && off < maxWords then
      some (.u64 (readDword m (base + BitVec.ofNat 64 (8 * off))), off + 1)
    else none
/-- Decode a list of typed values sequentially starting at `base + 8 * off` within `maxWords`. -/
def decodeExtValsFromMem (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (tys : List ExtType) (off : Nat)
    (maxWords : Nat := EXT_OUT_MAX_WORDS) : Option (List ExtVal × Nat) :=
  let rec go : List ExtType → Nat → Option (List ExtVal × Nat)
    | [], cur => some ([], cur)
    | ty :: rest, cur =>
      match decodeExtValFromMemAux structs enums base m maxWords EXT_TYPE_FUEL ty cur with
      | none => none
      | some (v, cur') =>
        match go rest cur' with
        | none => none
        | some (vs, fin) => some (v :: vs, fin)
  go tys off
/-- Exact fixed word count of a state vector when encoded with `encodeExtVal` (deterministic upper bound / exact width for fixed-size states). -/
def extTypeWordWidth (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → Nat
  | 0, _ => 0
  | fuel + 1, .graded _ _ inner => extTypeWordWidth structs enums fuel inner
  | _ + 1, .u64 | _ + 1, .i64 | _ + 1, .u8 | _ + 1, .bool | _ + 1, .unit
  | _ + 1, .fixed _ | _ + 1, .bitset _ | _ + 1, .specLevel _ | _ + 1, .chan _ => 1
  | _ + 1, .rat | _ + 1, .realEps _ _ => 2
  | _ + 1, .bytes _ maxLen => 1 + (maxLen + 7) / 8
  | fuel + 1, .array elem minLen maxLen =>
    let ew := extTypeWordWidth structs enums fuel elem
    if minLen == maxLen then minLen * ew else 1 + maxLen * ew
  | fuel + 1, .map _ valTy => EXT_MAP_SLOTS * extTypeWordWidth structs enums fuel valTy
  | fuel + 1, .set elem => 1 + extTypeWordWidth structs enums fuel elem
  | fuel + 1, .option inner => 1 + extTypeWordWidth structs enums fuel inner
  | fuel + 1, .result okTy errTy =>
    1 + max (extTypeWordWidth structs enums fuel okTy) (extTypeWordWidth structs enums fuel errTy)
  | fuel + 1, .named name =>
    match structs.find? (fun s => s.name == name) with
    | some sd => (sd.fields.map (fun p => extTypeWordWidth structs enums fuel p.2)).sum
    | none =>
      match enums.find? (fun e => e.name == name) with
      | some ed =>
        1 + ed.variants.foldl (fun acc p =>
          max acc (p.2.map (extTypeWordWidth structs enums fuel)).sum) 0
      | none => 1
  | _ + 1, .entropy len => effectiveEntropyWordLen len
  | fuel + 1, .dist inner => 1 + extTypeWordWidth structs enums fuel inner
  | _ + 1, .bag inner =>
    match inner.unwrapGraded with
    | .named enumName =>
      match enums.find? (fun e => e.name == enumName) with
      | some ed => ed.variants.length
      | none    => 1
    | _ => 1
/-- Encode an entire state vector in declared `states` order. -/
def encodeExtState (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (states : List ExtStateDecl) (st : List ExtVal) : List Word :=
  (states.zipWith (fun decl v => encodeExtVal structs enums decl.ty v) st).flatten
/-- Decode an entire state vector from a word list. -/
def decodeExtState (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (states : List ExtStateDecl) (ws : List Word) : Option (List ExtVal × List Word) :=
  let rec go : List ExtStateDecl → List Word → Option (List ExtVal × List Word)
    | [], rem => some ([], rem)
    | sd :: rest, cur =>
      match decodeExtVal structs enums sd.ty cur with
      | none => none
      | some (v, cur') =>
        match go rest cur' with
        | none => none
        | some (vs, fin) => some (v :: vs, fin)
  go states ws
/-- Decode an entire state vector directly from RV64 RAM starting at `base` within `maxWords`. -/
def decodeExtStateFromMem (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (states : List ExtStateDecl) (base : Word) (m : Word → BitVec 8)
    (maxWords : Nat := EXT_OUT_MAX_WORDS) : Option (List ExtVal × Nat) :=
  decodeExtValsFromMem structs enums base m (states.map (·.ty)) 0 maxWords
/-- Total word count of an entropy declaration list: every declared entropy (including unsized `len = 0`) receives a canonical non-zero word slice (`effectiveEntropyWordLen`), so `entropies ≠ [] → 0 < totalEntropyWords entropies`. -/
def totalEntropyWords (entropies : List (String × Nat)) : Nat :=
  (entropies.map (fun p => effectiveEntropyWordLen p.2)).sum
theorem totalEntropyWords_pos_of_nonempty {es : List (String × Nat)} (hne : es ≠ []) :
    0 < totalEntropyWords es := by
  cases es with
  | nil => exact absurd rfl hne
  | cons p rest =>
    unfold totalEntropyWords effectiveEntropyWordLen DEFAULT_EXT_ENTROPY_WORDS
    simp only [List.map_cons, List.sum_cons]; split <;> omega
/-- Bind every declared entropy variable name in `entropies` to its contiguous slice of `tape`. -/
def extEntropyBindingsAux (t : EntropyTape) : Nat → List (String × Nat) → List (String × ExtVal)
  | _, [] => []
  | off, (nm, len) :: rest =>
    let wLen := effectiveEntropyWordLen len
    let ws := (List.range wLen).map (fun k => ExtVal.u64 (t (off + k)))
    (nm, .arr ws) :: extEntropyBindingsAux t (off + wLen) rest
/-- Build variable bindings for all declared `entropies` from an `Option EntropyTape`. -/
def extEntropyBindings (entropies : List (String × Nat)) (tape : Option EntropyTape) :
    List (String × ExtVal) :=
  match tape with
  | none   => []
  | some t => extEntropyBindingsAux t 0 entropies
/-- Canonical `exogenous` entropy-tape vector value for 2-run hyperproperty evaluation. -/
def extEntropyExogenousVal (entropies : List (String × Nat)) (tape : Option EntropyTape) : ExtVal :=
  match tape with
  | none   => .arr []
  | some t =>
    let n := totalEntropyWords entropies
    .arr ((List.range n).map (fun k => ExtVal.u64 (t k)))

/-! ### Pure Specification Fixed RV64IM ABI (`initExtPureState` / `decodeExtPureOut`) -/
/-- Build fixed `(memWords, metaArgs)` for a `ExtPureSpec` input vector: - Memory-resident inputs (`Bytes`, `Array`, `Struct`, `Map`, etc.) are concatenated at `IN_BASE`; each `Bytes` or variable `Array` appends its logical length to `metaArgs`. - Scalar inputs (`U64`, `I64`, `U8`, `Bool`, `Fixed`, `Bitset`, etc.) append their single-word encoding to `metaArgs` (placed in `x11..x15`). For `bytes_filter.wrela` (`data : Bytes[1..1024]`, `threshold : U8`), this yields EXACTLY: `IN_BASE = packBytesToU64 data`, `x10 = IN_BASE`, `x11 = data.length`, `x12 = threshold`, `x16 = OUT_BASE`! -/
def extPureEncodeInputs (d : ExtPureSpec) (inputs : List ExtVal) : List Word × List Word :=
  let rec go : List ExtVarDecl → List ExtVal → List Word × List Word
    | [], _ => ([], [])
    | _, [] => ([], [])
    | decl :: restD, v :: restV =>
      let (memRest, metaRest) := go restD restV
      if isExtMemoryArgType d.structs d.enums decl.ty then
        let enc := encodeExtVal d.structs d.enums decl.ty v
        let lenMeta : List Word := match decl.ty.unwrapGraded, v with
          | .bytes _ _, .bytes bs => [BitVec.ofNat 64 bs.length]
          | .array _ _ _, .arr xs => [BitVec.ofNat 64 xs.length]
          | _, _                  => []
        (enc ++ memRest, lenMeta ++ metaRest)
      else
        let scWord := (encodeExtVal d.structs d.enums decl.ty v).headD 0#64
        (memRest, scWord :: metaRest)
  go d.inputs inputs
/-- Initial RV64IM machine state for a `ExtPureSpec`, with optional `EntropyTape` at `ENTROPY_BASE` (`0x40014000`), `ramEnd := EXT_RAM_END` (`0x40030000`), and explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initExtPureState (d : ExtPureSpec) (words : List InstWord) (inputs : List ExtVal)
    (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let (memWords, metaArgs) := extPureEncodeInputs d inputs
  let entWords := totalEntropyWords d.entropies
  let baseMem := initMemWords IN_BASE memWords
  let finalMem := match tape with
    | some t => if 0 < entWords then writeEntropyWords ENTROPY_BASE t entWords baseMem else baseMem
    | none   => baseMem
  { regs := fun r => match r with
      | .x1  => HALT_ADDR
      | .x2  => EXT_INIT_SP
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
    ramEnd       := EXT_RAM_END }
/-- Deterministic RV64IM output decoder for `ExtPureSpec`: - Single scalar output: decoded from `x10`. - `Bytes` / `Array` / `Struct` / multi-output: decoded sequentially from `OUT_BASE` (using `unpackU64ToBytes` for `Bytes`). -/
def decodeExtPureOut (d : ExtPureSpec) (s' : MachineState) : Option (List ExtVal) :=
  match d.outputs with
  | [decl] =>
    if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL decl.ty then
      (decodeExtVal d.structs d.enums decl.ty [s'.getReg .x10]).map (fun p => [p.1])
    else
      (decodeExtValFromMemAux d.structs d.enums OUT_BASE s'.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL decl.ty 0).map
        (fun p => [p.1])
  | outs =>
    (decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (outs.map (·.ty)) 0 EXT_OUT_MAX_WORDS).map Prod.fst

/-! ### Machine Specification Fixed RV64IM ABI (`initExtMachineState` / `decodeExtMachineOut`) -/
/-- Decoded observable result of one v3+ machine/protocol/compose/crn transition. -/
structure ExtMachineOut where
  status    : U64
  reply     : Option ExtVal
  postState : List ExtVal
  effects   : List ExtEffectEvent
  deriving Repr
/-- Look up the `ExtHandlerDef` matching `cmd.toNat`. -/
def lookupExtHandler (handlers : List ExtHandlerDef) (cmdId : Nat) : Option ExtHandlerDef :=
  handlers.find? (fun h => h.cmdId == cmdId)
/-- Encode handler arguments into `(a0, a1, a2, extraMemWords)`: up to 3 single-word scalar arguments go into `(x13, x14, x15)`, matching `initMachineState`. -/
def encodeExtHandlerArgs (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (params : List ExtVarDecl) (args : List ExtVal) : Word × Word × Word × List Word :=
  let allScalar := params.all (fun p => isExtSingleScalarType structs enums EXT_TYPE_FUEL p.ty)
  if allScalar && params.length ≤ 3 then
    let ws := params.zipWith (fun p v => (encodeExtVal structs enums p.ty v).headD 0#64) args
    (ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, [])
  else
    let flat := (params.zipWith (fun p v => encodeExtVal structs enums p.ty v) args).flatten
    (flat.getD 0 0#64, flat.getD 1 0#64, flat.getD 2 0#64, flat)
/-- Initial RV64IM machine state for a `ExtMachineSpec`: directly uses `initMachineState words (encodeExtState ...) cmd a0 a1 a2 hwEnt hwOpst`, sets `ramEnd := EXT_RAM_END` (`0x40030000`), and overlays `ENTROPY_BASE` at `x18/x19` when `d.entropies ≠ []`. -/
def initExtMachineState (d : ExtMachineSpec) (words : List InstWord) (st : List ExtVal)
    (cmd : Word) (args : List ExtVal) (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let stWords := encodeExtState d.structs d.enums d.states st
  let params := (lookupExtHandler d.handlers cmd.toNat).map (·.params) |>.getD []
  let (a0, a1, a2, extraWords) := encodeExtHandlerArgs d.structs d.enums params args
  let baseSt := { initMachineState words (stWords ++ extraWords) cmd a0 a1 a2 hwEnt hwOpst with
                  ramEnd := EXT_RAM_END }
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
/-- Strictly fail-closed decoder for a canonical 4-word `EffectRecord` into a `ExtEffectEvent`: - Unknown effect tags return `none`. - Arity `> 3` returns `none`. - Any argument failing 1-word canonical `decodeExtVal` returns `none`. - Non-zero unused argument slots return `none` (prevents unused-bit smuggling). -/
def decodeExtEffectRecord? (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (effects : List ExtEffectDecl) (rec : EffectRecord) : Option ExtEffectEvent :=
  match effects.find? (fun ed => ed.tag == rec.tag.toNat) with
  | none => none
  | some ed =>
    if ed.params.length > 3 then none
    else
      let rawWs := [rec.arg0, rec.arg1, rec.arg2]
      let rec decArgs : List ExtVarDecl → List Word → Option (List ExtVal)
        | [], rem => if rem.all (· == 0#64) then some [] else none
        | p :: restP, w :: restW =>
          match decodeExtVal structs enums p.ty [w] with
          | some (v, []) => (decArgs restP restW).map (v :: ·)
          | _            => none
        | _ :: _, [] => none
      (decArgs ed.params rawWs).map (fun args =>
        { name := ed.name, tag := ed.tag, args := args })
/-- Returns `true` iff `d` declares at least one state field containing a `.sec` component (enabling disjoint `PUBLIC_OUT_BASE` / `SECRET_STATE_BASE` output regions). -/
def extMachineHasSecretState (d : ExtMachineSpec) : Bool :=
  d.states.any (fun sd => sd.ty.isSecretIn d.structs d.enums)
/-- Public state declarations of `d` mapped sequentially at `PUBLIC_OUT_BASE` (`0x4001c000`). -/
def extMachinePublicStates (d : ExtMachineSpec) : List ExtStateDecl :=
  d.states.filter (fun sd => !sd.ty.isSecretIn d.structs d.enums)
/-- Secret state declarations of `d` mapped sequentially at `SECRET_STATE_BASE` (`0x40020000`). -/
def extMachineSecretStates (d : ExtMachineSpec) : List ExtStateDecl :=
  d.states.filter (fun sd => sd.ty.isSecretIn d.structs d.enums)
/-- Reassemble full `postState` in `d.states` declaration order from disjoint `PUBLIC_OUT_BASE` and `SECRET_STATE_BASE` decoded lists. -/
def mergeExtStateRegions (structs : List ExtStructDecl) (enums : List ExtEnumDecl) : List ExtStateDecl → List ExtVal → List ExtVal → Option (List ExtVal)
  | [], [], [] => some []
  | sd :: rest, pubs, secs =>
    if sd.ty.isSecretIn structs enums then
      match secs with | v :: s' => (mergeExtStateRegions structs enums rest pubs s').map (v :: ·) | [] => none
    else
      match pubs with | v :: p' => (mergeExtStateRegions structs enums rest p' secs).map (v :: ·) | [] => none
  | _, _, _ => none
/-- Deterministic, strictly fail-closed RV64IM output decoder for a `ExtMachineSpec`: - `status := x10` (`0#64` = accept, `1#64` = reject) - `postState` decoded from disjoint `PUBLIC_OUT_BASE` (public fields) + `SECRET_STATE_BASE` (secret fields) when `extMachineHasSecretState d = true`, else from `OUT_BASE` - `reply` decoded from `x11` (when scalar) or `PUBLIC_OUT_BASE` / `OUT_BASE` immediately after public post-state - `effects` strictly decoded from `EFFECT_BASE` via `decodeExtEffectRecord?` (`x12` count `≤ MAX_EFFECTS`). -/
def decodeExtMachineOut (d : ExtMachineSpec) (okTy : ExtType) (s' : MachineState) :
    Option ExtMachineOut :=
  let status := s'.getReg .x10
  let effCount := (s'.getReg .x12).toNat
  if effCount > MAX_EFFECTS then none
  else
    match (if extMachineHasSecretState d then
             match decodeExtStateFromMem d.structs d.enums (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS,
                   decodeExtStateFromMem d.structs d.enums (extMachineSecretStates d) SECRET_STATE_BASE s'.mem EXT_SECRET_STATE_MAX_WORDS with
             | some (pubSt, pubOff), some (secSt, _) =>
               (mergeExtStateRegions d.structs d.enums d.states pubSt secSt).map (fun st => (st, pubOff))
             | _, _ => none
           else
             decodeExtStateFromMem d.structs d.enums d.states OUT_BASE s'.mem EXT_OUT_MAX_WORDS) with
    | none => none
    | some (postSt, nextOff) =>
      match mapOptionM (decodeExtEffectRecord? d.structs d.enums d.effects)
              (readEffects s'.mem effCount) with
      | none => none
      | some effs =>
        if status == 0#64 then
          let outBase := if extMachineHasSecretState d then PUBLIC_OUT_BASE else OUT_BASE
          let outMax := if extMachineHasSecretState d then EXT_PUBLIC_OUT_MAX_WORDS else EXT_OUT_MAX_WORDS
          let repOpt :=
            if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy then
              (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeExtValFromMemAux d.structs d.enums outBase s'.mem outMax
                EXT_TYPE_FUEL okTy nextOff).map Prod.fst
          match repOpt with
          | none => none
          | some repV => some { status := status, reply := some repV, postState := postSt, effects := effs }
        else if status == 1#64 then
          some { status := status, reply := none, postState := postSt, effects := effs }
        else
          none
theorem decodeExtMachineOut_effects_length {d : ExtMachineSpec} {okTy : ExtType}
    {s' : MachineState} {out : ExtMachineOut}
    (h : decodeExtMachineOut d okTy s' = some out) :
    out.effects.length = (s'.getReg .x12).toNat := by
  unfold decodeExtMachineOut at h; dsimp only at h; split at h
  · cases h
  · cases hst : (if extMachineHasSecretState d then
        match decodeExtStateFromMem d.structs d.enums (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS,
              decodeExtStateFromMem d.structs d.enums (extMachineSecretStates d) SECRET_STATE_BASE s'.mem EXT_SECRET_STATE_MAX_WORDS with
        | some (pubSt, pubOff), some (secSt, _) =>
          (mergeExtStateRegions d.structs d.enums d.states pubSt secSt).map (fun st => (st, pubOff))
        | _, _ => none
      else
        decodeExtStateFromMem d.structs d.enums d.states OUT_BASE s'.mem EXT_OUT_MAX_WORDS) with
    | none => rw [hst] at h; cases h
    | some p =>
      rw [hst] at h; dsimp only at h; cases heff : mapOptionM (decodeExtEffectRecord? d.structs d.enums d.effects)
          (readEffects s'.mem (s'.getReg .x12).toNat) with
      | none => rw [heff] at h; cases h
      | some effs =>
        rw [heff] at h; dsimp only at h
        have hlen : effs.length = (s'.getReg .x12).toNat := by
          have hm := mapOptionM_length (decodeExtEffectRecord? d.structs d.enums d.effects) heff
          simpa [readEffects, readEffectsAt] using hm
        split at h
        · cases hrep : (if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy then
              (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeExtValFromMemAux d.structs d.enums
                (if extMachineHasSecretState d then PUBLIC_OUT_BASE else OUT_BASE) s'.mem
                (if extMachineHasSecretState d then EXT_PUBLIC_OUT_MAX_WORDS else EXT_OUT_MAX_WORDS)
                EXT_TYPE_FUEL okTy p.2).map Prod.fst) with
          | none => rw [hrep] at h; cases h
          | some repV => rw [hrep] at h; simp only [Option.some.injEq] at h; subst h; exact hlen
        · split at h
          · simp only [Option.some.injEq] at h; subst h; exact hlen
          · cases h

/-! ### Stream Specification Fixed RV64IM ABI (`initExtStreamState` / `decodeExtStreamOut`) -/
/-- Encode a stream input chunk in `d.inputs` declaration order. -/
def encodeExtChunk (d : ExtStreamSpec) (inp : List ExtVal) : List Word :=
  (d.inputs.zipWith (fun decl v => encodeExtVal d.structs d.enums decl.ty v) inp).flatten
/-- Initial RV64IM machine state for a `ExtStreamSpec` chunk step: places `encodeExtState d st ++ encodeExtChunk d inp` at `IN_BASE` via `initMachineState`, sets `ramEnd := EXT_RAM_END` (`0x40030000`), threads explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`, and overlays optional `EntropyTape` at `ENTROPY_BASE`. -/
def initExtStreamState (d : ExtStreamSpec) (words : List InstWord) (st : List ExtVal)
    (inp : List ExtVal) (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let stWords := encodeExtState d.structs d.enums d.states st
  let chunkWords := encodeExtChunk d inp
  let baseSt := { initMachineState words (stWords ++ chunkWords) 0#64
                    (BitVec.ofNat 64 stWords.length) (BitVec.ofNat 64 chunkWords.length) 0#64
                    hwEnt hwOpst with
                  ramEnd := EXT_RAM_END }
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
/-- Deterministic RV64IM output decoder for a `ExtStreamSpec` chunk step: decodes updated `d.states` followed immediately by `d.outputs` from `OUT_BASE` strictly bounded within `[OUT_BASE, ENTROPY_BASE)` (`EXT_STREAM_OUT_MAX_WORDS`). -/
def decodeExtStreamOut (d : ExtStreamSpec) (s' : MachineState) :
    Option (List ExtVal × List ExtVal) :=
  match decodeExtStateFromMem d.structs d.enums d.states OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS with
  | none => none
  | some (postSt, nextOff) =>
    match decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) nextOff
            EXT_STREAM_OUT_MAX_WORDS with
    | none => none
    | some (outs, _) => some (postSt, outs)

/-! ### Relate Specification Fixed RV64IM ABI (`initExtRelateState` / `decodeExtRelateOut`) -/
/-- Initial RV64IM machine state for a unified bidirectional `ExtRelateSpec` binary, setting `ramEnd := EXT_RAM_END` (`0x40030000`) and explicit Zkr hardware entropy tapes: - `isInverse = false` (`cmd = 0#64`): forward direction `lhs → rhs` - `isInverse = true` (`cmd = 1#64`): inverse direction `rhs → lhs`. -/
def initExtRelateState (d : ExtRelateSpec) (words : List InstWord) (isInverse : Bool)
    (v : ExtVal)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let ty := if isInverse then d.rhs.ty else d.lhs.ty
  let cmd : Word := if isInverse then 1#64 else 0#64
  let inWords := encodeExtVal d.structs d.enums ty v
  { initMachineState words inWords cmd (BitVec.ofNat 64 inWords.length) 0#64 0#64 hwEnt hwOpst with
    ramEnd := EXT_RAM_END }
/-- Deterministic RV64IM output decoder for a unified `ExtRelateSpec` binary: returns `some (0#64, some outVal)` on accepted transform, `some (1#64, none)` on reject. -/
def decodeExtRelateOut (d : ExtRelateSpec) (isInverse : Bool) (s' : MachineState) :
    Option (Word × Option ExtVal) :=
  let status := s'.getReg .x10
  let outTy := if isInverse then d.lhs.ty else d.rhs.ty
  if status == 0#64 then
    (decodeExtValFromMemAux d.structs d.enums OUT_BASE s'.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL outTy 0).map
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
    unfold packChunksLE; simp only [List.length_cons, packChunksLE_length rest]; omega
/-- Proved `Bytes` ABI round-trip theorem via `WrelaCore.Core.DataAndStreams.unpackU64ToBytes_packBytesToU64`. -/
theorem decodeExtVal_encodeExtVal_bytes (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (minLen maxLen : Nat) (bs : List UInt8)
    (hmin : minLen ≤ bs.length) (hmax : bs.length ≤ maxLen) (hlt : bs.length < 2 ^ 64) :
    decodeExtVal structs enums (.bytes minLen maxLen)
      (encodeExtVal structs enums (.bytes minLen maxLen) (.bytes bs)) =
      some (.bytes bs, []) := by
  dsimp only [decodeExtVal, encodeExtVal, EXT_TYPE_FUEL, encodeExtValAux, decodeExtValAux, packBytesToU64]
  have htoNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have htake : (packChunksLE bs).take ((bs.length + 7) / 8) = packChunksLE bs :=
    List.take_of_length_le (by rw [packChunksLE_length bs]; exact Nat.le_refl _)
  have hdrop : (packChunksLE bs).drop ((bs.length + 7) / 8) = [] :=
    List.drop_eq_nil_of_le (by rw [packChunksLE_length bs]; exact Nat.le_refl _)
  rw [htoNat, packChunksLE_length bs]
  simp only [hmin, hmax, Nat.le_refl, decide_true, Bool.and_self, ↓reduceIte, htake, hdrop]
  have hrt := unpackU64ToBytes_packBytesToU64 bs hlt
  unfold packBytesToU64 at hrt; rw [hrt]; simp
/-- Proved `Rat` ABI round-trip bijection theorem: every well-typed `.rat num den` encodes and decodes losslessly with zero truncation or ambiguity. -/
theorem decodeExtVal_encodeExtVal_rat (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (num : Int) (den : Nat)
    (hty : ExtVal.hasType structs enums (.rat num den) .rat) :
    decodeExtVal structs enums .rat (encodeExtVal structs enums .rat (.rat num den)) =
      some (.rat num den, []) := by
  dsimp only [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] at hty
  simp only [Bool.and_eq_true, inI64RangeBool_eq_true_iff, decide_eq_true_eq] at hty
  obtain ⟨⟨hlo, hhi⟩, hpos, hlt⟩ := hty
  dsimp only [decodeExtVal, encodeExtVal, EXT_TYPE_FUEL, encodeExtValAux, decodeExtValAux]
  have hden : (BitVec.ofNat 64 den).toNat = den := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hnum : I64.toSignedInt (I64.ofSignedInt num) = num :=
    I64.toSignedInt_ofSignedInt num ⟨hlo, by unfold I64.MAX_INT; omega⟩
  rw [hden, hnum]; simp [hpos]
/-- Proved `Real` (`realEps`) ABI round-trip bijection theorem. -/
theorem decodeExtVal_encodeExtVal_realEps (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (epsNum : Int) (epsDen : Nat) (num : Int) (den : Nat)
    (hty : ExtVal.hasType structs enums (.rat num den) (.realEps epsNum epsDen)) :
    decodeExtVal structs enums (.realEps epsNum epsDen)
      (encodeExtVal structs enums (.realEps epsNum epsDen) (.rat num den)) =
      some (.rat num den, []) := by
  dsimp only [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] at hty
  simp only [Bool.and_eq_true, inI64RangeBool_eq_true_iff, decide_eq_true_eq] at hty
  obtain ⟨⟨hlo, hhi⟩, hpos, hlt, heps⟩ := hty
  dsimp only [decodeExtVal, encodeExtVal, EXT_TYPE_FUEL, encodeExtValAux, decodeExtValAux]
  have hden : (BitVec.ofNat 64 den).toNat = den := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  have hnum : I64.toSignedInt (I64.ofSignedInt num) = num :=
    I64.toSignedInt_ofSignedInt num ⟨hlo, by unfold I64.MAX_INT; omega⟩
  rw [hden, hnum]; simp [heps, hpos]
/-- Proved canonical 4-slot `Map` ABI round-trip bijection theorem: for ANY `keyTy`, `valTy` whose value codec round-trips prefix-freely, every well-typed `.map entries` encodes and decodes bit-for-bit identically (`decodeExtVal (encodeExtVal (.map entries)) = some (.map entries, [])`). -/
theorem decodeExtVal_encodeExtVal_map (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (keyTy valTy : ExtType) (entries : List (U64 × ExtVal))
    (hty : ExtVal.hasType structs enums (.map entries) (.map keyTy valTy))
    (hvalRT : ∀ v rest,
      ExtVal.hasTypeBool structs enums (EXT_TYPE_FUEL - 1) v valTy = true →
      decodeExtValAux structs enums (EXT_TYPE_FUEL - 1) valTy
        (encodeExtValAux structs enums (EXT_TYPE_FUEL - 1) valTy v ++ rest) = some (v, rest)) :
    decodeExtVal structs enums (.map keyTy valTy)
      (encodeExtVal structs enums (.map keyTy valTy) (.map entries)) =
      some (.map entries, []) := by
  dsimp only [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool, EXT_MAP_SLOTS] at hty
  match entries with
  | [(k0, v0), (k1, v1), (k2, v2), (k3, v3)] =>
    simp only [checkCanonicalMapSlots, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hty
    obtain ⟨⟨⟨hk0, hk0t⟩, hv0⟩, ⟨⟨hk1, hk1t⟩, hv1⟩, ⟨⟨hk2, hk2t⟩, hv2⟩, ⟨⟨hk3, hk3t⟩, hv3⟩⟩ := hty
    change k0 = 0#64 at hk0; change k1 = 1#64 at hk1
    change k2 = 2#64 at hk2; change k3 = 3#64 at hk3
    subst hk0; subst hk1; subst hk2; subst hk3; simp only [EXT_TYPE_FUEL] at hvalRT
    dsimp only [decodeExtVal, encodeExtVal, EXT_TYPE_FUEL, encodeExtValAux, decodeExtValAux, EXT_MAP_SLOTS]
    have hkeysOk :
        ((List.range 4).all (fun k =>
          ExtVal.hasTypeBool structs enums 31 (.u64 (BitVec.ofNat 64 k)) keyTy)) = true := by
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨hk0t, hk1t, hk2t, hk3t⟩
    simp only [hkeysOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hlu0 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 0#64 = some v0 := rfl
    have hlu1 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 1#64 = some v1 := rfl
    have hlu2 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 2#64 = some v2 := rfl
    have hlu3 : lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] 3#64 = some v3 := rfl
    have hflat :
        ((List.range 4).map (fun k =>
          let v := (lookupMapU64 [(0#64, v0), (1#64, v1), (2#64, v2), (3#64, v3)] (BitVec.ofNat 64 k)).getD
            (defaultExtVal structs enums 31 valTy)
          encodeExtValAux structs enums 31 valTy v)).flatten =
        encodeExtValAux structs enums 31 valTy v0 ++
        (encodeExtValAux structs enums 31 valTy v1 ++
        (encodeExtValAux structs enums 31 valTy v2 ++
        (encodeExtValAux structs enums 31 valTy v3 ++ []))) := by
      simp [List.range_succ, hlu0, hlu1, hlu2, hlu3]
    rw [hflat]; simp only [decSeqMapSlots]; rw [hvalRT v0 _ hv0]; dsimp only; rw [hvalRT v1 _ hv1]; dsimp only
    rw [hvalRT v2 _ hv2]; dsimp only; rw [hvalRT v3 _ hv3]; rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [checkCanonicalMapSlots] at hty
/-- Concrete `Map<U64, U64>` ABI round-trip bijection corollary (directly covering `SealedAuction`). -/
theorem decodeExtVal_encodeExtVal_map_u64 (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (entries : List (U64 × ExtVal))
    (hty : ExtVal.hasType structs enums (.map entries) (.map .u64 .u64)) :
    decodeExtVal structs enums (.map .u64 .u64)
      (encodeExtVal structs enums (.map .u64 .u64) (.map entries)) =
      some (.map entries, []) := by
  apply decodeExtVal_encodeExtVal_map structs enums .u64 .u64 entries hty; intro v rest hv
  cases v with
  | u64 _ => rfl
  | _ => cases hv

/-! Section 5: Operational Statement Semantics (`ExtStmt`) & Domain Relations -/
private def readExtLValue (env : ExtEnv) : ExtLValue → Option ExtVal
  | .var nm => lookupStr env.vars nm
  | .index b iE =>
    match readExtLValue env b, extValToNat? (evalExtExpr EXT_EVAL_FUEL env iE) with
    | some (.arr xs), some i => xs[i]?
    | some (.bytes bs), some i => (bs[i]?).map (fun b => .u8 b.toNat)
    | some (.map es), some i =>
      match lookupMapU64 es (BitVec.ofNat 64 i) with
      | some v => some v
      | none   => if i < EXT_MAP_SLOTS then some (.u64 0#64) else none
    | _, _ => none
  | .field b fn =>
    match readExtLValue env b with
    | some (.structVal _ fs) => lookupStr fs fn
    | _ => none
/-- Apply an assignment to a nested `ExtLValue` inside `env.vars` (fail-closed -> `none`). -/
def applyExtLValueUpdate (env : ExtEnv) : ExtLValue → ExtVal → Option (List (String × ExtVal))
  | .var name, val =>
    match val with
    | .err => none
    | _    => some (updateStr env.vars name val)
  | .index base idxExpr, val =>
    match val with
    | .err => none
    | _ =>
      match extValToNat? (evalExtExpr EXT_EVAL_FUEL env idxExpr) with
      | none => none
      | some idx =>
        match readExtLValue env base with
        | some (.arr xs) =>
          if idx < xs.length then applyExtLValueUpdate env base (.arr (xs.set idx val))
          else none
        | some (.bytes bs) =>
          match val with
          | .u8 b =>
            if idx < bs.length && b < 256 then
              applyExtLValueUpdate env base (.bytes (bs.set idx (UInt8.ofNat b)))
            else none
          | _ => none
        | some (.map es) =>
          if idx < EXT_MAP_SLOTS then
            applyExtLValueUpdate env base (.map (updateMapU64 es (BitVec.ofNat 64 idx) val))
          else none
        | _ => none
  | .field base fieldName, val =>
    match val with
    | .err => none
    | _ =>
      match readExtLValue env base with
      | some (.structVal sname fs) => applyExtLValueUpdate env base (.structVal sname (updateStr fs fieldName val))
      | _ => none
/-- Outcome of executing a `ExtStmt` block during a handler or stream chunk transition. `viaGuard = true` indicates rejection at an explicit guard (`.req`, `.pick`, `.replyReject`), distinguishing genuine guard rejection from out-of-bounds `.nextAssign` failure (`viaGuard = false`). -/
inductive ExtStmtResult where
  | cont (env : ExtEnv) (emitted : List ExtEffectEvent) (declassified : List ExtVal) (persisted : Bool)
  | ok   (env : ExtEnv) (replyVal : ExtVal) (emitted : List ExtEffectEvent) (declassified : List ExtVal) (persisted : Bool)
  | reject (declassified : List ExtVal) (viaGuard : Bool := true)
/-- Pick predicate holds at candidate `k : Nat` within `[lo, hi)`. -/
def extPickCandHolds (env : ExtEnv) (varName : String) (lo hi pred : ExtExpr) (k : Nat) : Prop :=
  ∃ l h : Nat,
    extValToNat? (evalExtExpr EXT_EVAL_FUEL env lo) = some l ∧
    extValToNat? (evalExtExpr EXT_EVAL_FUEL env hi) = some h ∧
    l ≤ k ∧ k < h ∧
    evalExtPred (env.bind varName (.u64 (BitVec.ofNat 64 k))) pred
/-- Candidate `k : Nat` satisfies `pick` together with `TiePolicy`. -/
def extValidPick (env : ExtEnv) (varName : String) (lo hi pred : ExtExpr)
    (tie : TiePolicy) (k : Nat) : Prop :=
  extPickCandHolds env varName lo hi pred k ∧
  match tie with
  | .any      => True
  | .smallest => ∀ j : Nat, j < k → ¬ extPickCandHolds env varName lo hi pred j
  | .largest  => ∀ j : Nat, k < j → ¬ extPickCandHolds env varName lo hi pred j
/-- Relational, fuel-bounded, strictly fail-closed operational semantics of a `ExtStmt` list. - `.req` rejects ONLY when `evalExtPredFalse env cond` holds (`.err` yields `False`, NEVER a silent reject!). - `.ifElse` and `.declassify ... (some wc)` use `evalExtPred` / `evalExtPredFalse` (fail-closed on `.err`). - `.pick` rejects ONLY when `lo`/`hi` evaluate cleanly and EVERY candidate in `[l, h)` evaluates cleanly to `false`. - `.nextAssign` out-of-bounds sets `viaGuard := false`. -/
def ExecExtStmtsAux : Nat → ExtEnv → List ExtEffectEvent → List ExtVal → Bool →
    List ExtStmt → ExtStmtResult → Prop
  | 0, _, _, _, _, _, _ => False
  | _ + 1, env, em, dec, pers, [], res => res = .cont env em dec pers
  | fuel + 1, env, em, dec, pers, stmt :: rest, res =>
    match stmt with
    | .req cond =>
      (evalExtPred env cond ∧ ExecExtStmtsAux fuel env em dec pers rest res) ∨
      (evalExtPredFalse env cond ∧ res = .reject dec true)
    | .ens cond => evalExtPred env cond ∧ ExecExtStmtsAux fuel env em dec pers rest res
    | .letBind name val =>
      let v := evalExtExpr EXT_EVAL_FUEL env val
      v ≠ .err ∧ ExecExtStmtsAux fuel (env.bind name v) em dec pers rest res
    | .pick varName lo hi pred tie =>
      (∃ k : Nat, extValidPick env varName lo hi pred tie k ∧
        ExecExtStmtsAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 k))) em dec pers rest res) ∨
      (∃ l h : Nat,
        extValToNat? (evalExtExpr EXT_EVAL_FUEL env lo) = some l ∧
        extValToNat? (evalExtExpr EXT_EVAL_FUEL env hi) = some h ∧
        (∀ k : Nat, l ≤ k → k < h →
          evalExtPredFalse (env.bind varName (.u64 (BitVec.ofNat 64 k))) pred) ∧
        res = .reject dec true)
    | .nextAssign target val =>
      let v := evalExtExpr EXT_EVAL_FUEL env val
      v ≠ .err ∧
      match applyExtLValueUpdate env target v with
      | some vars' => ExecExtStmtsAux fuel { env with vars := vars' } em dec pers rest res
      | none       => res = .reject dec false
    | .emitEff effName tag args =>
      let evaled := args.map (evalExtExpr EXT_EVAL_FUEL env)
      (∀ a ∈ evaled, a ≠ .err) ∧
      let ev : ExtEffectEvent := { name := effName, tag := tag, args := evaled }
      let env' := { env with traceEffects := env.traceEffects ++ [ev] }
      ExecExtStmtsAux fuel env' (em ++ [ev]) dec pers rest res
    | .declassify expr whenCond _ =>
      match whenCond with
      | none =>
        let v := evalExtExpr EXT_EVAL_FUEL env expr
        v ≠ .err ∧ ExecExtStmtsAux fuel env em (dec ++ [v]) pers rest res
      | some wc =>
        (evalExtPred env wc ∧
          let v := evalExtExpr EXT_EVAL_FUEL env expr
          v ≠ .err ∧ ExecExtStmtsAux fuel env em (dec ++ [v]) pers rest res) ∨
        (evalExtPredFalse env wc ∧
          ExecExtStmtsAux fuel env em dec pers rest res)
    | .persistBarrier => ExecExtStmtsAux fuel env em dec true rest res
    | .ifElse cond thenStmts elseStmts =>
      (evalExtPred env cond ∧
        ExecExtStmtsAux fuel env em dec pers (thenStmts ++ rest) res) ∨
      (evalExtPredFalse env cond ∧
        ExecExtStmtsAux fuel env em dec pers (elseStmts ++ rest) res)
    | .replyOk val =>
      let v := evalExtExpr EXT_EVAL_FUEL env val
      v ≠ .err ∧ res = .ok env v em dec pers
    | .replyReject => res = .reject dec true
/-- Top-level statement block execution relation at default fuel `EXT_STMT_FUEL`. -/
def ExecExtStmts (env : ExtEnv) (stmts : List ExtStmt) (res : ExtStmtResult) : Prop :=
  ExecExtStmtsAux EXT_STMT_FUEL env [] [] false stmts res
private theorem execExtStmtsAux_req (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (cond : ExtExpr) (rest : List ExtStmt) (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (.req cond :: rest) res ↔
      (evalExtPred env cond ∧ ExecExtStmtsAux fuel env em dec pers rest res) ∨
      (evalExtPredFalse env cond ∧ res = .reject dec true) :=
  Iff.rfl
private theorem execExtStmtsAux_nextAssign_var (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (name : String) (val : ExtExpr) (rest : List ExtStmt)
    (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (.nextAssign (.var name) val :: rest) res ↔
      (let v := evalExtExpr EXT_EVAL_FUEL env val
       v ≠ .err ∧
       match applyExtLValueUpdate env (.var name) v with
       | some vars' => ExecExtStmtsAux fuel { env with vars := vars' } em dec pers rest res
       | none       => res = .reject dec false) :=
  Iff.rfl
private theorem execExtStmtsAux_replyOk (fuel : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (val : ExtExpr) (rest : List ExtStmt) (res : ExtStmtResult) :
    ExecExtStmtsAux (fuel + 1) env em dec pers (.replyOk val :: rest) res ↔
      (let v := evalExtExpr EXT_EVAL_FUEL env val
       v ≠ .err ∧ res = .ok env v em dec pers) :=
  Iff.rfl
/-- Extract the post-state `List ExtVal` in `states` declaration order from `env.vars`. -/
def extractExtStateVals (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (states : List ExtStateDecl) (vars : List (String × ExtVal)) : Option (List ExtVal) :=
  let rec go : List ExtStateDecl → Option (List ExtVal)
    | [] => some []
    | sd :: rest =>
      match lookupStr vars sd.name with
      | none => none
      | some v =>
        let vc := coerceExtValToType structs enums EXT_TYPE_FUEL v sd.ty
        if ExtVal.hasTypeBool structs enums EXT_TYPE_FUEL vc sd.ty then
          (go rest).map (vc :: ·)
        else none
  go states
/-- Returns `true` iff a statement list contains at least one rejecting guard (`req`, `pick`, or `replyReject`). -/
def extStmtsHaveGuards : List ExtStmt → Bool
  | [] => false
  | .req _ :: _ => true
  | .pick _ _ _ _ _ :: _ => true
  | .replyReject :: _ => true
  | .ifElse _ t e :: rest => extStmtsHaveGuards t || extStmtsHaveGuards e || extStmtsHaveGuards rest
  | _ :: rest => extStmtsHaveGuards rest
/-- Returns `true` iff handler `h` contains a guard capable of rejecting. -/
def extHandlerHasGuards (h : ExtHandlerDef) : Bool :=
  extStmtsHaveGuards h.stmts
/-- Collect the root variable name mutated by a `ExtLValue`. -/
def extLValueRootName : ExtLValue → String
  | .var nm    => nm
  | .index b _ => extLValueRootName b
  | .field b _ => extLValueRootName b
/-- Collect all state variable names assigned via `.nextAssign` in a statement list. -/
def extStmtsAssignedVars : List ExtStmt → List String
  | [] => []
  | .nextAssign lv _ :: rest => extLValueRootName lv :: extStmtsAssignedVars rest
  | .ifElse _ t e :: rest => extStmtsAssignedVars t ++ extStmtsAssignedVars e ++ extStmtsAssignedVars rest
  | _ :: rest => extStmtsAssignedVars rest
/-- Returns `true` iff a statement list contains at least one `.emitEff` statement. -/
def extStmtsHasEmit : List ExtStmt → Bool
  | [] => false
  | .emitEff _ _ _ :: _ => true
  | .ifElse _ t e :: rest => extStmtsHasEmit t || extStmtsHasEmit e || extStmtsHasEmit rest
  | _ :: rest => extStmtsHasEmit rest

/-! ### Core #3 Linear Resource Enforcement (`ExtLinCtx`, `extHandlerLinearOk`, `extSpecLinearOk`) -/
private def ExtType.linSlotsAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl) : Nat → ExtType → Nat
  | 0, _ => 2
  | f + 1, .graded true _ inner => max 1 (ExtType.linSlotsAux structs enums f inner)
  | f + 1, .graded false _ inner | f + 1, .option inner => ExtType.linSlotsAux structs enums f inner
  | f + 1, .array elem _ hi => let es := ExtType.linSlotsAux structs enums f elem; if es == 0 then 0 else max 1 (hi * es)
  | f + 1, .result okTy errTy => max (ExtType.linSlotsAux structs enums f okTy) (ExtType.linSlotsAux structs enums f errTy)
  | f + 1, .named nm => match structs.find? (·.name == nm) with
    | some sd => let fs := sd.fields.foldl (fun a p => a + ExtType.linSlotsAux structs enums f p.2) 0; if sd.isLinear then max 1 fs else fs
    | none => match enums.find? (·.name == nm) with
      | some ed => ed.variants.foldl (fun a v => max a (v.2.foldl (fun s p => s + ExtType.linSlotsAux structs enums f p) 0)) 0
      | none => 0
  | f + 1, ty => if ExtType.isLinearAux structs enums (f + 1) ty then 2 else 0
def ExtType.linSlots (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (ty : ExtType) : Nat :=
  ExtType.linSlotsAux structs enums EXT_TYPE_FUEL ty

private theorem foldSlots_pos {α : Type} (xs : List α) (slots : α → Nat) (lin : α → Bool)
    (op : Nat → Nat → Nat) (pos : ∀ a b, 0 < op a b ↔ 0 < a ∨ 0 < b)
    (ih : ∀ a, 0 < slots a ↔ lin a = true) (init : Nat) :
    0 < xs.foldl (fun a x => op a (slots x)) init ↔ 0 < init ∨ xs.any lin = true := by
  induction xs generalizing init with
  | nil => simp
  | cons h t step =>
    rw [List.foldl_cons, step, pos, ih, List.any_cons, Bool.or_eq_true, or_assoc]

private theorem ExtType.linSlotsAux_pos (ss : List ExtStructDecl) (es : List ExtEnumDecl)
    (n : Nat) (ty : ExtType) :
    0 < ExtType.linSlotsAux ss es n ty ↔ ExtType.isLinearAux ss es n ty = true := by
  induction n generalizing ty with
  | zero => simp [linSlotsAux, isLinearAux]
  | succ n ih =>
    have addPos : ∀ a b : Nat, 0 < a + b ↔ 0 < a ∨ 0 < b := by intros; omega
    have maxPos : ∀ a b : Nat, 0 < max a b ↔ 0 < a ∨ 0 < b := by intros; omega
    have fallback (b : Bool) : 0 < (if b then 2 else 0 : Nat) ↔ b = true := by cases b <;> decide
    cases ty
    case graded g s t => cases g <;> simp [linSlotsAux, isLinearAux, maxPos, ih]
    case named nm =>
      simp only [linSlotsAux, isLinearAux]
      cases h : ss.find? (fun s => s.name == nm) with
      | some sd =>
        have fields := foldSlots_pos sd.fields (fun p => linSlotsAux ss es n p.2)
          (fun p => isLinearAux ss es n p.2) (· + ·) addPos (fun p => ih p.2) 0
        cases hl : sd.isLinear <;> simp [hl, fields, maxPos]
      | none =>
        cases he : es.find? (fun e => e.name == nm) with
        | some ed =>
          have args := fun (v : String × List ExtType) =>
            foldSlots_pos v.2 (linSlotsAux ss es n) (isLinearAux ss es n) (· + ·) addPos ih 0
          have vars := foldSlots_pos ed.variants
            (fun v => v.2.foldl (fun a t => a + linSlotsAux ss es n t) 0)
            (fun v => v.2.any (isLinearAux ss es n)) max maxPos (fun v => by simpa using args v) 0
          simpa using vars
        | none => simp
    case array elem _ _ =>
      simp only [linSlotsAux, isLinearAux, ← ih]
      by_cases h : linSlotsAux ss es n elem = 0 <;> simp [h, maxPos, Nat.pos_of_ne_zero]
    case option t => exact ih t
    case result t u => simp [linSlotsAux, isLinearAux, maxPos, ih]
    all_goals exact fallback _

/-- Every syntactically linear type costs at least one slot, including nested
    declarations, empty arrays of handles, and fuel-exhausted type expansions. -/
theorem ExtType.linSlots_pos (ss : List ExtStructDecl) (es : List ExtEnumDecl) (ty : ExtType) :
    0 < ExtType.linSlots ss es ty ↔ ExtType.isLinearIn ss es ty = true :=
  ExtType.linSlotsAux_pos ss es EXT_TYPE_FUEL ty

/-- Number of declared ownership slots, not a count of scalar fields or bytes. -/
def extParamSlots (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (ps : List ExtVarDecl) : Nat :=
  (ps.map (fun p => ExtType.linSlots structs enums p.ty)).sum
def extEffectSlots (d : ExtMachineSpec) (name : String) (tag : Nat) : Nat :=
  match d.effects.find? (fun e => e.name == name && e.tag == tag) with
  | some e => extParamSlots d.structs d.enums e.params
  | none => 0 -- unknown events are independently rejected by the expression checker
/-- Independent of expression inference. Charge the declared reply and all committed
    events on the SAME path. Reject rolls back; fall-through commits. Mirror execution
    fuel and branch continuations so the bound can be proved against ExecExtStmtsAux. -/
private def extSlotsOk (d : ExtMachineSpec) (limit : Nat) : Nat → Nat → List ExtStmt → Bool
  | 0, _, _ => false
  | _ + 1, spent, [] | _ + 1, spent, .replyOk _ :: _ => spent <= limit
  | _ + 1, _, .replyReject :: _ => true
  | f + 1, spent, .emitEff nm tag _ :: rs => extSlotsOk d limit f (spent + extEffectSlots d nm tag) rs
  | f + 1, spent, .ifElse _ t e :: rs => extSlotsOk d limit f spent (t ++ rs) && extSlotsOk d limit f spent (e ++ rs)
  | f + 1, spent, _ :: rs => extSlotsOk d limit f spent rs
private def extUnique {α : Type} [BEq α] (xs : List α) : Bool := xs.eraseDups.length == xs.length
private def extFreeVars (allowOldHb : Bool) : Nat → List ExtDefDecl → List String → ExtExpr → Option (List String)
  | 0, _, _, _ | _ + 1, _, _, .hyperField _ _ => none
  | _ + 1, _, _, .u64Lit _ | _ + 1, _, _, .i64Lit _ | _ + 1, _, _, .ratLit _ _ | _ + 1, _, _, .boolLit _ | _ + 1, _, _, .unitLit | _ + 1, _, _, .strLit _ => some []
  | _ + 1, _, bd, .var nm => some (if bd.contains nm then [] else [nm])
  | f + 1, defs, bd, .old e => if allowOldHb then extFreeVars allowOldHb f defs bd e else none
  | f + 1, defs, bd, .unOp _ e | f + 1, defs, bd, .len e | f + 1, defs, bd, .field e _ => extFreeVars allowOldHb f defs bd e
  | f + 1, defs, bd, .binOp _ l r | f + 1, defs, bd, .index l r => (extFreeVars allowOldHb f defs bd l).bind (fun a => (extFreeVars allowOldHb f defs bd r).map (a ++ ·))
  | f + 1, defs, bd, .ite c t e => (extFreeVars allowOldHb f defs bd c).bind (fun a => (extFreeVars allowOldHb f defs bd t).bind (fun b => (extFreeVars allowOldHb f defs bd e).map (a ++ b ++ ·)))
  | f + 1, defs, bd, .letIn nm v b | f + 1, defs, bd, .causalDo nm v b => (extFreeVars allowOldHb f defs bd v).bind (fun a => (extFreeVars allowOldHb f defs (nm :: bd) b).map (a ++ ·))
  | f + 1, defs, bd, .structLit _ fs => fs.foldlM (fun acc p => (extFreeVars allowOldHb f defs bd p.2).map (acc ++ ·)) []
  | f + 1, defs, bd, .arrayLit es | f + 1, defs, bd, .enumLit _ _ es => es.foldlM (fun acc e => (extFreeVars allowOldHb f defs bd e).map (acc ++ ·)) []
  | f + 1, defs, bd, .call fn es =>
    if !allowOldHb && fn == "happens_before" then none
    else (es.foldlM (fun acc e => (extFreeVars allowOldHb f defs bd e).map (acc ++ ·)) []).bind (fun af =>
      match defs.find? (·.name == fn) with
      | some dd => (extFreeVars allowOldHb f (defs.filter (·.name != fn)) (dd.params.map (·.1)) dd.body).map (af ++ ·)
      | none => some af)
  | f + 1, defs, bd, .forallRange v lo hi b | f + 1, defs, bd, .existsRange v lo hi b | f + 1, defs, bd, .sumRange v lo hi b | f + 1, defs, bd, .countRange v lo hi b =>
    (extFreeVars allowOldHb f defs bd lo).bind (fun a => (extFreeVars allowOldHb f defs bd hi).bind (fun c => (extFreeVars allowOldHb f defs (v :: bd) b).map (a ++ c ++ ·)))
  | f + 1, defs, bd, .forallTyped v _ b | f + 1, defs, bd, .existsTyped v _ b => extFreeVars allowOldHb f defs (v :: bd) b
private def extLValFreeVars (defs : List ExtDefDecl) (bound : List String) : ExtLValue → Option (List String)
  | .var nm => some (if bound.contains nm then [] else [nm]) | .field b _ => extLValFreeVars defs bound b
  | .index b i => (extLValFreeVars defs bound b).bind (fun a => (extFreeVars true EXT_EVAL_FUEL defs bound i).map (a ++ ·))
/-- α-equivalent linear ownership context keyed by unique binding IDs (`Nat`), tracking linear locals, linear states, persistent per-ID consumption counts and slot capacities, non-linear scalar provenance, predicate `reqTaint`, tainted non-linear states, and variable types. -/
structure ExtLinCtx where
  nextId        : Nat := 0
  locals        : List (String × Nat) := []
  states        : List (String × Nat) := []
  tainted       : List (String × Nat) := []
  localUses     : List (Nat × Nat × Nat) := []
  stateConsumed : List (Nat × Bool) := []
  idSlots       : List (Nat × Nat) := []
  taintedIds    : List Nat := []
  derivedIds    : List Nat := []
  fieldProv     : List (String × List Nat) := []
  reqTaint      : List (String × List Nat) := []
  reqEdges      : List (List String) := []
  priorSinks    : List (List String × List Nat) := []
  varTypes      : List (String × ExtType) := []
  deriving Repr
private def dedupList {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
private def pairsToGroups (n : Nat) (pairs : List (Nat × Nat)) : List (Nat × Nat) :=
  let active := (List.range n).filter (fun i => pairs.any (fun (a, b) => a == i || b == i))
  let rec go : Nat → List Nat → List Nat
    | 0, cur => cur
    | k + 1, cur =>
      let nxt := pairs.foldl (fun acc (a, b) =>
        let a1 := if acc.contains a && !acc.contains b then b :: acc else acc
        if a1.contains b && !a1.contains a then a :: a1 else a1) cur
      if nxt.length == cur.length then cur else go k nxt
  (active.foldl (fun (g, res) i => if res.any (·.1 == i) then (g, res) else (g + 1, res ++ (go (active.length + 1) [i]).map (·, g))) (0, [])).2
private def mkExtLinCtx (linLocs linStates tainted : List String) (vt : List (String × ExtType))
    (derivedGroups : List (String × Nat) := []) (freeSlotSts : List String := [])
    (slotsFn : ExtType → Nat := fun _ => 1) : ExtLinCtx :=
  let slotOf (nm : String) : Nat := match lookupStr vt nm with | some ty => slotsFn ty | none => 1
  let (n1, locs, lUses, sl1) := linLocs.foldl (fun (i, ls, us, sl) nm =>
    (i + 1, (nm, i) :: ls, (i, 0, 0) :: us, (i, slotOf nm) :: sl)) (0, [], [], [])
  let (n2, sts, sUses, sl2) := linStates.foldl (fun (i, ss, us, sl) nm =>
    (i + 1, (nm, i) :: ss, (i, false) :: us, (i, slotOf nm) :: sl)) (n1, [], [], sl1)
  let (n3, tnts, tIds, lUses2, sl3) := tainted.foldl (fun (i, ts, is, us, sl) nm =>
    if freeSlotSts.contains nm then (i + 1, (nm, i) :: ts, is, (i, 0, 0) :: us, (i, 1) :: sl)
    else (i + 1, (nm, i) :: ts, i :: is, us, (i, 0) :: sl)) (n2, [], [], lUses, sl2)
  let (n4, dUses, dIds, gMap, sl4) := (dedupList (derivedGroups.map (·.2))).foldl (fun (i, us, ids, gm, sl) g =>
    (i + 1, (i, 0, 0) :: us, i :: ids, (g, i) :: gm, (i, 0) :: sl)) (n3, lUses2, [], [], sl3)
  let dProv := derivedGroups.filterMap (fun (nm, g) => (gMap.find? (·.1 == g)).map (fun (_, id) => (nm, [id])))
  { nextId := n4, locals := locs.reverse, states := sts.reverse, tainted := tnts.reverse,
    localUses := dUses, stateConsumed := sUses, idSlots := sl4, taintedIds := tIds, derivedIds := dIds,
    fieldProv := dProv, varTypes := vt }
private def shadowExtLinCtx (ctx : ExtLinCtx) (nm : String) (isLin : Bool) (prov : List Nat)
    (tyOpt : Option ExtType) (rt : List Nat := []) (keepPriorSelf : Bool := false)
    (valSlots : Nat := 1) : ExtLinCtx :=
  let id := ctx.nextId; let drop {α : Type} (xs : List (String × α)) := xs.filter (·.1 != nm)
  let (withNm, withoutNm) := ctx.reqEdges.partition (·.contains nm)
  let bridged := dedupList (withNm.flatten.filter (· != nm))
  let reqEdges' := if bridged.length >= 2 then bridged :: withoutNm else withoutNm
  { ctx with
    nextId := if isLin then id + 1 else id, locals := if isLin then (nm, id) :: drop ctx.locals else drop ctx.locals
    states := drop ctx.states, tainted := drop ctx.tainted, localUses := if isLin then (id, 0, 0) :: ctx.localUses else ctx.localUses
    idSlots := if isLin then (id, valSlots) :: ctx.idSlots else ctx.idSlots
    fieldProv := if !isLin && !prov.isEmpty then (nm, prov) :: drop ctx.fieldProv else drop ctx.fieldProv
    reqTaint  := if !isLin && !rt.isEmpty then (nm, rt) :: drop ctx.reqTaint else drop ctx.reqTaint
    reqEdges  := reqEdges'
    priorSinks := if keepPriorSelf then ctx.priorSinks else ctx.priorSinks.filterMap (fun (vs, sk) => let vs' := vs.filter (· != nm); if vs'.isEmpty then none else some (vs', sk))
    varTypes  := match tyOpt with | some ty => (nm, ty) :: drop ctx.varTypes | none => drop ctx.varTypes }
private def extIsPlainBridge (enums : List ExtEnumDecl) (ctx : ExtLinCtx) (nm : String) : Bool :=
  !ctx.locals.any (·.1 == nm) && !ctx.states.any (·.1 == nm) && !ctx.tainted.any (·.1 == nm) && (lookupNullaryEnumVar enums nm).isNone
private def extPropagateReqTaint (enums : List ExtEnumDecl) (ctx : ExtLinCtx) : ExtLinCtx :=
  if ctx.reqEdges.isEmpty then ctx else
  let rec go : Nat → List (String × List Nat) → List (String × List Nat)
    | 0, rt => rt
    | k + 1, rt =>
      let (ch, rt') := ctx.reqEdges.foldl (fun (c0, acc) rawEdge =>
        let edge := rawEdge.filter (extIsPlainBridge enums ctx)
        let ids := dedupList (edge.map (fun nm => (lookupStr acc nm).getD [])).flatten
        if ids.isEmpty || edge.length <= 1 then (c0, acc)
        else edge.foldl (fun (c1, a1) nm =>
          let old := (lookupStr a1 nm).getD []; let nxt := dedupList (old ++ ids)
          if nxt.length == old.length then (c1, a1) else (true, updateStr a1 nm nxt)) (c0, acc)) (false, rt)
      if !ch then rt' else go k rt'
  { ctx with reqTaint := go (ctx.reqEdges.length + 1) ctx.reqTaint }
private def extReachBridge (enums : List ExtEnumDecl) (ctx : ExtLinCtx) (seeds : List String) : List String :=
  let s0 := (dedupList seeds).filter (extIsPlainBridge enums ctx)
  if s0.isEmpty || ctx.reqEdges.isEmpty then s0 else
  let rec go : Nat → List String → List String
    | 0, cur => cur
    | k + 1, cur =>
      let nxt := ctx.reqEdges.foldl (fun acc rawE => let e := rawE.filter (extIsPlainBridge enums ctx); if e.any (acc.contains ·) then dedupList (acc ++ e) else acc) cur
      if nxt.length == cur.length then cur else go k nxt
  go (ctx.reqEdges.length + 1) s0
/-- Syntax-directed Core #3 linear resource checker (Law 2: no free linear minting, no `.pick`/`happens_before`, `reqTaint`, exact per-ID slot conservation; Law 3: pointwise multi-output slot counts & `.cont` consumption tracking). -/
private def extCheckLinearCore (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (defs : List ExtDefDecl) (effectsOpt : Option (List ExtEffectDecl) := none)
    (replySlotCounts : Option (List Nat) := none) (specHasLin : Bool := false)
    (allowCont : Bool := false) (inCompose : Bool := false) :
    (ExtLinCtx → ExtExpr → Bool → Nat → Option ExtLinCtx) × (ExtLinCtx → List ExtStmt → Option (Bool × List String)) ×
    (ExtLinCtx → ExtExpr → Bool → List Nat) × (ExtLinCtx → ExtExpr → Bool) ×
    (ExtLinCtx → ExtExpr → Option ExtType) × (ExtLinCtx → ExtExpr → ExtLinCtx) :=
  (fun ctx e pm need => checkExpr EXT_EVAL_FUEL pm need [] [] ctx e, fun ctx ss => checkBlocks EXT_STMT_FUEL ctx.nextId ctx.locals ctx [([], [], ss)],
   fun ctx e incR => collectProv incR EXT_EVAL_FUEL ctx e, fun ctx e => exprProducesLinear EXT_EVAL_FUEL ctx e,
   fun ctx e => inferExprType EXT_EVAL_FUEL ctx e, fun ctx e => addReqTaint ctx e)
where
  lookupNat {α : Type} (xs : List (Nat × α)) (k : Nat) : Option α := (xs.find? (·.1 == k)).map Prod.snd
  updateNat {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) :=
    match xs with | [] => [(k, v)] | (k', v') :: r => if k' == k then (k, v) :: r else (k', v') :: updateNat r k v
  isLinVar (ctx : ExtLinCtx) (nm : String) : Bool := ctx.locals.any (·.1 == nm) || ctx.states.any (·.1 == nm)
  hasLinearScope (ctx : ExtLinCtx) : Bool := !ctx.locals.isEmpty || !ctx.states.isEmpty || !ctx.derivedIds.isEmpty || !ctx.localUses.isEmpty
  strictLin (ctx : ExtLinCtx) : Bool := specHasLin || hasLinearScope ctx || !ctx.tainted.isEmpty
  idSlot (ctx : ExtLinCtx) (id : Nat) : Nat := (lookupNat ctx.idSlots id).getD 0
  sameUses (base a b : ExtLinCtx) : Bool :=
    base.localUses.all (fun p => base.derivedIds.contains p.1 || lookupNat a.localUses p.1 == lookupNat b.localUses p.1) &&
    base.stateConsumed.all (fun p => lookupNat a.stateConsumed p.1 == lookupNat b.stateConsumed p.1)
  freshlyConsumed (before after : ExtLinCtx) (id : Nat) : Bool :=
    match lookupNat before.localUses id, lookupNat after.localUses id with
    | some (0, 0), some (w, f) => w + f > 0
    | _, _ => match lookupNat before.stateConsumed id, lookupNat after.stateConsumed id with | some false, some true => true | _, _ => false
  consumedAnyLive (before after : ExtLinCtx) : Bool :=
    before.localUses.any (fun (id, w, f) => w + f == 0 && freshlyConsumed before after id) ||
    before.stateConsumed.any (fun (id, c) => !c && freshlyConsumed before after id)
  consumedSlots (before after : ExtLinCtx) : Nat :=
    (before.localUses.foldl (fun a (id, w, f) =>
      if w + f == 0 && freshlyConsumed before after id then a + idSlot before id else a) 0) +
    (before.stateConsumed.foldl (fun a (id, c) =>
      if !c && freshlyConsumed before after id then a + idSlot before id else a) 0)
  restoreOpt {α : Type} (xs : List (String × α)) (nm : String) : Option α → List (String × α)
    | some v => (nm, v) :: xs.filter (·.1 != nm) | none => xs.filter (·.1 != nm)
  checkNotWholeMoved (ctx : ExtLinCtx) (nm : String) : Bool :=
    match lookupStr ctx.locals nm with
    | some id => match lookupNat ctx.localUses id with | some (w, _) => w == 0 | none => false
    | none => match lookupStr ctx.states nm with
      | some id => match lookupNat ctx.stateConsumed id with | some c => !c | none => false
      | none => true
  consumeId (isWhole : Bool) (ctx : ExtLinCtx) (id : Nat) : Option ExtLinCtx :=
    match lookupNat ctx.localUses id with
    | some (w, f) => if w + f > 0 then none else some { ctx with localUses := updateNat ctx.localUses id (if isWhole then (w + 1, f) else (w, f + 1)) }
    | none => match lookupNat ctx.stateConsumed id with
      | some c => if c then none else some { ctx with stateConsumed := updateNat ctx.stateConsumed id true } | none => none
  consumeVar (isWhole : Bool) (ctx : ExtLinCtx) (nm : String) : Option ExtLinCtx :=
    match lookupStr ctx.locals nm with
    | some id => consumeId isWhole ctx id
    | none => match lookupStr ctx.states nm with
      | some id => consumeId isWhole ctx id | none => if !isWhole && (lookupStr ctx.tainted nm).isSome then none else some ctx
  allConsumed (ctx : ExtLinCtx) : Bool :=
    ctx.localUses.all (fun p => ctx.derivedIds.contains p.1 || p.2.1 + p.2.2 == 1) && ctx.stateConsumed.all (fun p => !p.2)
  bindLocal (ctx : ExtLinCtx) (nm : String) (isLin : Bool) (prov : List Nat) (tyOpt : Option ExtType)
      (rt : List Nat := []) (keepPriorSelf : Bool := false) (valSlots : Nat := 1) : Option ExtLinCtx :=
    if ctx.states.any (·.1 == nm) then none
    else match lookupStr ctx.locals nm with
      | some id => match lookupNat ctx.localUses id with | some (w, f) => if w + f == 1 then some (shadowExtLinCtx ctx nm isLin prov tyOpt rt keepPriorSelf valSlots) else none | none => none
      | none => some (shadowExtLinCtx ctx nm isLin prov tyOpt rt keepPriorSelf valSlots)
  inferExprType : Nat → ExtLinCtx → ExtExpr → Option ExtType
    | 0, _, _ | _ + 1, _, .hyperField _ _ => none
    | _ + 1, _, .u64Lit _ | _ + 1, _, .len _ | _ + 1, _, .countRange _ _ _ _ => some .u64
    | _ + 1, _, .i64Lit _ => some .i64 | _ + 1, _, .ratLit _ _ => some .rat | _ + 1, _, .unitLit => some .unit
    | _ + 1, _, .strLit _ => some (.bytes 0 0) | _ + 1, ctx, .var nm => lookupStr ctx.varTypes nm
    | _ + 1, _, .boolLit _ | _ + 1, _, .forallRange _ _ _ _ | _ + 1, _, .existsRange _ _ _ _
    | _ + 1, _, .forallTyped _ _ _ | _ + 1, _, .existsTyped _ _ _ => some .bool
    | f + 1, ctx, .old e => inferExprType f ctx e
    | f + 1, ctx, .unOp op e => match op with | .not => some .bool | _ => inferExprType f ctx e
    | f + 1, ctx, .binOp op l _ => match op with | .eq | .ne | .lt | .le | .gt | .ge | .and | .or | .implies | .iff => some .bool | _ => inferExprType f ctx l
    | f + 1, ctx, .ite _ t e => inferExprType f ctx t <|> inferExprType f ctx e
    | f + 1, ctx, .letIn nm v b | f + 1, ctx, .causalDo nm v b => inferExprType f (shadowExtLinCtx ctx nm false [] (inferExprType f ctx v)) b
    | f + 1, ctx, .index base _ => match (inferExprType f ctx base).map ExtType.unwrapGraded with
      | some (.array elem _ _) => some elem | some (.map _ vTy) => some vTy | some (.bytes _ _) => some .u8 | _ => none
    | f + 1, ctx, .field base fn => match (inferExprType f ctx base).map ExtType.unwrapGraded with
      | some (.named sn) => (structs.find? (·.name == sn)).bind (fun sd => lookupStr sd.fields fn) | _ => none
    | _ + 1, _, .structLit sn _ => some (.named sn) | _ + 1, _, .enumLit en _ _ => some (.named en)
    | f + 1, ctx, .arrayLit es => (es.head?.bind (inferExprType f ctx)).map (fun t => .array t es.length es.length)
    | f + 1, ctx, .call fnName args => match defs.find? (·.name == fnName) with
      | some dd => some dd.retTy
      | none => if fnName == "some" then (args.head?.bind (inferExprType f ctx)).map .option
                else if fnName == "ok" then (args.head?.bind (inferExprType f ctx)).map (fun t => .result t .unit) else none
    | f + 1, ctx, .sumRange v _ _ b => inferExprType f (shadowExtLinCtx ctx v false [] (some .u64)) b
  resolveStructField (fuel : Nat) (ctx : ExtLinCtx) (base : ExtExpr) (fn : String) : Option (ExtStructDecl × ExtType) :=
    match (inferExprType fuel ctx base).map ExtType.unwrapGraded with
    | some (.named sn) => (structs.find? (·.name == sn)).bind (fun sd => (lookupStr sd.fields fn).map (sd, ·)) | _ => none
  exprProducesLinear : Nat → ExtLinCtx → ExtExpr → Bool
    | 0, _, _ => true
    | _ + 1, _, .u64Lit _ | _ + 1, _, .i64Lit _ | _ + 1, _, .ratLit _ _ | _ + 1, _, .boolLit _ | _ + 1, _, .unitLit | _ + 1, _, .strLit _
    | _ + 1, _, .unOp _ _ | _ + 1, _, .binOp _ _ _ | _ + 1, _, .len _ | _ + 1, _, .forallRange _ _ _ _ | _ + 1, _, .existsRange _ _ _ _
    | _ + 1, _, .countRange _ _ _ _ | _ + 1, _, .forallTyped _ _ _ | _ + 1, _, .existsTyped _ _ _ | _ + 1, _, .hyperField _ _ => false
    | _ + 1, ctx, .var nm => isLinVar ctx nm | f + 1, ctx, .old e => exprProducesLinear f ctx e
    | _ + 1, _, .structLit sn _ => ExtType.isLinearIn structs enums (.named sn)
    | f + 1, ctx, .arrayLit es => es.any (exprProducesLinear f ctx)
    | f + 1, ctx, .enumLit en _ args => ExtType.isLinearIn structs enums (.named en) || args.any (exprProducesLinear f ctx)
    | f + 1, ctx, .ite _ t e => exprProducesLinear f ctx t || exprProducesLinear f ctx e
    | f + 1, ctx, .letIn nm v b | f + 1, ctx, .causalDo nm v b => exprProducesLinear f (shadowExtLinCtx ctx nm (exprProducesLinear f ctx v) [] (inferExprType f ctx v)) b
    | f + 1, ctx, .index base _ => match (inferExprType f ctx base).map ExtType.unwrapGraded with
      | some (.array elem _ _) => ExtType.isLinearIn structs enums elem | some (.map _ vTy) => ExtType.isLinearIn structs enums vTy
      | some (.bytes _ _) => false | _ => exprProducesLinear f ctx base
    | f + 1, ctx, .field base fn => match resolveStructField f ctx base fn with | some (_, fTy) => ExtType.isLinearIn structs enums fTy | none => exprProducesLinear f ctx base
    | f + 1, ctx, .call fnName args => match defs.find? (·.name == fnName) with
      | some dd => ExtType.isLinearIn structs enums dd.retTy | none => (fnName == "ok" || fnName == "some") && args.any (exprProducesLinear f ctx)
    | f + 1, ctx, .sumRange v _ _ b => exprProducesLinear f (shadowExtLinCtx ctx v false [] (some .u64)) b
  allProv (incReq : Bool) (ctx : ExtLinCtx) : List Nat :=
    dedupList (ctx.locals.map (·.2) ++ ctx.states.map (·.2) ++ ctx.tainted.map (·.2) ++ ctx.taintedIds ++ if incReq then (ctx.reqTaint.map (·.2)).flatten else [])
  varProv (incReq : Bool) (ctx : ExtLinCtx) (nm : String) : List Nat :=
    let b := match lookupStr ctx.locals nm <|> lookupStr ctx.states nm <|> lookupStr ctx.tainted nm with | some id => [id] | none => (lookupStr ctx.fieldProv nm).getD []
    if incReq then dedupList (b ++ (lookupStr ctx.reqTaint nm).getD []) else b
  collectProv (incReq : Bool) : Nat → ExtLinCtx → ExtExpr → List Nat
    | 0, ctx, _ => allProv incReq ctx
    | _ + 1, _, .u64Lit _ | _ + 1, _, .i64Lit _ | _ + 1, _, .ratLit _ _ | _ + 1, _, .boolLit _ | _ + 1, _, .unitLit | _ + 1, _, .strLit _ | _ + 1, _, .hyperField _ _ => []
    | _ + 1, ctx, .var nm => varProv incReq ctx nm
    | f + 1, ctx, .field e _ | f + 1, ctx, .old e | f + 1, ctx, .unOp _ e | f + 1, ctx, .len e => collectProv incReq f ctx e
    | f + 1, ctx, .binOp _ l r | f + 1, ctx, .index l r => dedupList (collectProv incReq f ctx l ++ collectProv incReq f ctx r)
    | f + 1, ctx, .ite c t e => dedupList ((if incReq then collectProv true f ctx c else []) ++ collectProv incReq f ctx t ++ collectProv incReq f ctx e)
    | f + 1, ctx, .letIn nm v b | f + 1, ctx, .causalDo nm v b =>
      let pv := collectProv false f ctx v; let rt := if incReq then (collectProv true f ctx v).filter (fun id => !pv.contains id) else []
      dedupList ((if incReq then dedupList (pv ++ rt) else pv) ++ collectProv incReq f (shadowExtLinCtx ctx nm false pv (inferExprType f ctx v) rt) b)
    | f + 1, ctx, .arrayLit es | f + 1, ctx, .enumLit _ _ es => dedupList (es.map (collectProv incReq f ctx)).flatten
    | f + 1, ctx, .call fn es =>
      let argP := (es.map (collectProv incReq f ctx)).flatten
      let defP := match defs.find? (·.name == fn) with
        | some dd => match extFreeVars true f (defs.filter (·.name != fn)) (dd.params.map (·.1)) dd.body with
          | some fvs => (fvs.map (varProv incReq ctx)).flatten | none => allProv incReq ctx
        | none => []
      dedupList (argP ++ defP)
    | f + 1, ctx, .structLit _ fs => dedupList (fs.map (fun p => collectProv incReq f ctx p.2)).flatten
    | f + 1, ctx, .forallRange v lo hi b | f + 1, ctx, .existsRange v lo hi b | f + 1, ctx, .sumRange v lo hi b | f + 1, ctx, .countRange v lo hi b =>
      dedupList (collectProv incReq f ctx lo ++ collectProv incReq f ctx hi ++ collectProv incReq f (shadowExtLinCtx ctx v false [] (some .u64)) b)
    | f + 1, ctx, .forallTyped v ty b | f + 1, ctx, .existsTyped v ty b => collectProv incReq f (shadowExtLinCtx ctx v false [] (some ty)) b
  addReqTaint (ctx : ExtLinCtx) (cond : ExtExpr) : ExtLinCtx :=
    if !hasLinearScope ctx && ctx.tainted.isEmpty then ctx
    else let linIds := collectProv true EXT_EVAL_FUEL ctx cond
      match extFreeVars true EXT_EVAL_FUEL defs [] cond with
      | none => extPropagateReqTaint enums ctx
      | some fvs =>
        let plain := (dedupList fvs).filter (extIsPlainBridge enums ctx)
        let c1 := if plain.length > 1 && !ctx.reqEdges.contains plain then { ctx with reqEdges := plain :: ctx.reqEdges } else ctx
        let c2 := if linIds.isEmpty then c1 else plain.foldl (fun c nm =>
          { c with reqTaint := updateStr c.reqTaint nm (dedupList ((lookupStr c.reqTaint nm).getD [] ++ linIds)) }) c1
        extPropagateReqTaint enums c2
  transferRoots (ctx : ExtLinCtx) : List Nat → Option ExtLinCtx
    | [] => some ctx | r :: rs => (consumeId false ctx r).bind (transferRoots · rs)
  recordPriorSinks (ctxBefore ctxAfter : ExtLinCtx) (exprs : List ExtExpr) : ExtLinCtx :=
    let vars := extReachBridge enums ctxBefore (dedupList (exprs.map (fun e => (extFreeVars true EXT_EVAL_FUEL defs [] e).getD [])).flatten)
    if vars.isEmpty then ctxAfter else
      let skipIds := dedupList (ctxBefore.localUses.filterMap (fun (id, _, _) => if freshlyConsumed ctxBefore ctxAfter id then some id else none) ++
        ctxBefore.stateConsumed.filterMap (fun (id, _) => if freshlyConsumed ctxBefore ctxAfter id then some id else none))
      { ctxAfter with priorSinks := (vars, skipIds) :: ctxAfter.priorSinks }
  expandPriorSinks (ctx : ExtLinCtx) : ExtLinCtx :=
    if ctx.priorSinks.isEmpty || ctx.reqEdges.isEmpty then ctx
    else { ctx with priorSinks := ctx.priorSinks.map (fun (vs, sk) => (extReachBridge enums ctx vs, sk)) }
  applyReqTaint (ctx : ExtLinCtx) (cond : ExtExpr) : Option ExtLinCtx :=
    let c1 := expandPriorSinks (addReqTaint ctx cond)
    if c1.priorSinks.any (fun (vars, skipIds) => vars.any (fun nm =>
        let old := (lookupStr ctx.reqTaint nm).getD []
        ((lookupStr c1.reqTaint nm).getD []).any (fun id => !old.contains id && !skipIds.contains id)))
    then none else some c1
  isFreeSlotId (ctx : ExtLinCtx) (id : Nat) : Bool := ctx.tainted.any (·.2 == id) && !ctx.taintedIds.contains id
  exprOutSlots : Nat → ExtLinCtx → ExtExpr → Option Nat
    | 0, _, _ => none
    | _ + 1, ctx, .var nm =>
      match lookupStr ctx.locals nm <|> lookupStr ctx.states nm with
      | some id => some (idSlot ctx id)
      | none => (lookupStr ctx.varTypes nm).map (ExtType.linSlots structs enums)
    | f + 1, ctx, .ite _ t e => match exprOutSlots f ctx t, exprOutSlots f ctx e with
      | some a, some b => some (min a b) | _, _ => none
    | f + 1, ctx, .letIn nm v b | f + 1, ctx, .causalDo nm v b =>
      let vLin := exprProducesLinear f ctx v
      let vSl := (exprOutSlots f ctx v).getD 0
      exprOutSlots f (shadowExtLinCtx ctx nm vLin [] (inferExprType f ctx v) [] false vSl) b
    | f + 1, ctx, .arrayLit es => es.foldlM (fun acc e => (exprOutSlots f ctx e).map (acc + ·)) 0
    | f + 1, ctx, .call fn [a] => if fn == "ok" || fn == "some" then exprOutSlots f ctx a
      else (inferExprType (f + 1) ctx (.call fn [a])).map (ExtType.linSlots structs enums)
    | f + 1, ctx, e => (inferExprType (f + 1) ctx e).map (ExtType.linSlots structs enums)
  exprBoundSlots (fuel : Nat) (ctx ctx1 : ExtLinCtx) (val : ExtExpr) : Nat :=
    let cs := consumedSlots ctx ctx1
    match exprOutSlots fuel ctx val with
    | some s => min cs s
    | none => cs
  finishLinSink (fuel need : Nat) (cp cpReq : List Nat) (ctx ctx1 : ExtLinCtx) (nonLinExprs : List ExtExpr) : Option ExtLinCtx :=
    let fProvs := (nonLinExprs.map (collectProv false fuel ctx)).flatten
    let cpOnly := (cp ++ cpReq).filter (fun id => !freshlyConsumed ctx ctx1 id && !fProvs.contains id)
    let exprReq := (nonLinExprs.map (fun e => let fp := collectProv false fuel ctx e; (collectProv true fuel ctx e).filter (!fp.contains ·))).flatten.filter (fun id => !freshlyConsumed ctx ctx1 id && !fProvs.contains id)
    if !cpOnly.isEmpty || exprReq.any (!isFreeSlotId ctx ·) then none else
    (transferRoots ctx1 (dedupList (fProvs ++ exprReq))).bind (fun ctx2 =>
      if !consumedAnyLive ctx ctx2 || consumedSlots ctx ctx2 < need then none
      else some (recordPriorSinks ctx ctx2 nonLinExprs))
  isArithBitOp : ExtBinOp → Bool
    | .add | .sub | .mul | .div | .rem | .bitAnd | .bitOr | .bitXor | .shl | .shr => true | _ => false
  checkLetLike (go : Bool → Nat → List Nat → List Nat → ExtLinCtx → ExtExpr → Option ExtLinCtx) (fuel : Nat)
      (predMode : Bool) (need : Nat) (cp cpReq : List Nat) (ctx : ExtLinCtx) (nm : String) (val body : ExtExpr) : Option ExtLinCtx :=
    let vLin := exprProducesLinear fuel ctx val; let bindLin := !predMode && vLin
    (go predMode (if bindLin then 1 else 0) cp cpReq ctx val).bind (fun ctx1 =>
      let newId := ctx1.nextId; let prov := if bindLin then [] else collectProv false fuel ctx val
      let rt := if bindLin || predMode then [] else dedupList ((cp ++ cpReq ++ collectProv true fuel ctx val).filter (fun id => !prov.contains id))
      let valSl := if bindLin then exprBoundSlots fuel ctx ctx1 val else 0
      (go predMode need cp cpReq (shadowExtLinCtx ctx1 nm bindLin prov (inferExprType fuel ctx val) rt false valSl) body).bind (fun ctx3 =>
        let innerOk := if bindLin then match lookupNat ctx3.localUses newId with | some (w, f) => w + f == 1 | none => false else true
        if !innerOk then none else some { ctx3 with
          locals := restoreOpt ctx3.locals nm (lookupStr ctx1.locals nm), states := restoreOpt ctx3.states nm (lookupStr ctx1.states nm),
          tainted := restoreOpt ctx3.tainted nm (lookupStr ctx1.tainted nm), fieldProv := restoreOpt ctx3.fieldProv nm (lookupStr ctx1.fieldProv nm),
          reqTaint := restoreOpt ctx3.reqTaint nm (lookupStr ctx1.reqTaint nm), reqEdges := ctx1.reqEdges,
          varTypes := restoreOpt ctx3.varTypes nm (lookupStr ctx1.varTypes nm) }))
  checkRangeQ (go : Bool → Nat → List Nat → List Nat → ExtLinCtx → ExtExpr → Option ExtLinCtx) (fuel : Nat)
      (predMode : Bool) (need : Nat) (isSum : Bool) (cp cpReq : List Nat) (ctx : ExtLinCtx) (v : String) (lo hi body : ExtExpr) : Option ExtLinCtx :=
    if !predMode && (need > 0 || exprProducesLinear fuel ctx lo || exprProducesLinear fuel ctx hi) then none
    else (go predMode 0 cp cpReq ctx lo).bind (fun c1 => (go predMode 0 cp cpReq c1 hi).bind (fun c2 =>
      let c3 := shadowExtLinCtx c2 v false [] (some .u64)
      if !predMode && exprProducesLinear fuel c3 body then none
      else (go (if isSum then predMode else true) 0 (if isSum then cp else []) (if isSum then cpReq else []) c3 body).bind (fun c4 =>
        if !predMode && isSum && (c3.localUses.any (fun p => freshlyConsumed c3 c4 p.1) || !sameUses c3 c3 c4) then none else some { c2 with nextId := max c2.nextId c4.nextId })))
  checkExpr : Nat → Bool → Nat → List Nat → List Nat → ExtLinCtx → ExtExpr → Option ExtLinCtx
    | 0, _, _, _, _, _, _ | _ + 1, _, _, _, _, _, .hyperField _ _ => none
    | _ + 1, pm, need, _, _, ctx, .u64Lit _ | _ + 1, pm, need, _, _, ctx, .i64Lit _ | _ + 1, pm, need, _, _, ctx, .ratLit _ _
    | _ + 1, pm, need, _, _, ctx, .boolLit _ | _ + 1, pm, need, _, _, ctx, .unitLit | _ + 1, pm, need, _, _, ctx, .strLit _ => if !pm && need > 0 then none else some ctx
    | _ + 1, pm, need, _, _, ctx, .var nm =>
      if isLinVar ctx nm then
        if need > 0 then
          match lookupStr ctx.locals nm <|> lookupStr ctx.states nm with
          | some id => if need <= idSlot ctx id then consumeVar true ctx nm else none
          | none => none
        else if checkNotWholeMoved ctx nm then some ctx else none
      else if !pm && need > 0 then none else some ctx
    | f + 1, pm, need, _, _, ctx, .old inner => if !pm && (need > 0 || exprProducesLinear f ctx inner || !(collectProv false f ctx inner).isEmpty) then none else checkExpr f true 0 [] [] ctx inner
    | f + 1, pm, need, cp, cpReq, ctx, .unOp _ e => if (!pm && need > 0) || exprProducesLinear f ctx e then none else checkExpr f pm 0 cp cpReq ctx e
    | f + 1, pm, need, cp, cpReq, ctx, .binOp op l r =>
      if (!pm && need > 0) || ((!pm || isArithBitOp op) && (exprProducesLinear f ctx l || exprProducesLinear f ctx r)) then none
      else (checkExpr f pm 0 cp cpReq ctx l).bind (checkExpr f pm 0 cp cpReq · r)
    | f + 1, pm, need, _, _, ctx, .len inner => if !pm && need > 0 then none else checkExpr f true 0 [] [] ctx inner
    | f + 1, pm, need, cp, cpReq, ctx, .field base fn =>
      let baseIsVar := match base with | .var _ => true | _ => false
      if !pm && !baseIsVar && exprProducesLinear f ctx base then none
      else match resolveStructField f ctx base fn with
        | some (sd, fTy) =>
          let fSlots := ExtType.linSlots structs enums fTy
          if fSlots > 0 then
            if !pm && need > 0 then
              if need <= fSlots && (sd.fields.filter (fun ft => ExtType.isLinearIn structs enums ft.2)).length == 1
              then checkExpr f false need cp cpReq ctx base else none
            else checkExpr f pm 0 cp cpReq ctx base
          else if !pm && need > 0 then none else checkExpr f pm 0 cp cpReq ctx base
        | none => if !pm && (need > 0 || exprProducesLinear f ctx base) then none else checkExpr f pm 0 cp cpReq ctx base
    | f + 1, pm, need, cp, cpReq, ctx, .index base idx =>
      if !pm && exprProducesLinear f ctx idx then none
      else (checkExpr f pm 0 cp cpReq ctx idx).bind (fun c1 =>
        if exprProducesLinear f c1 base then if pm && need == 0 then checkExpr f true 0 [] [] c1 base else none
        else if !pm && need > 0 then none else checkExpr f pm 0 cp cpReq c1 base)
    | f + 1, pm, need, cp, cpReq, ctx, .ite cond t e =>
      (checkExpr f true 0 [] [] ctx cond).bind (fun ctx0 =>
        let cp' := if pm then [] else dedupList (cp ++ collectProv false f ctx0 cond)
        let cpReq' := if pm then [] else dedupList (cpReq ++ collectProv true f ctx0 cond)
        match checkExpr f pm need cp' cpReq' ctx0 t, checkExpr f pm need cp' cpReq' ctx0 e with
        | some ctxT, some ctxF => if sameUses ctx0 ctxT ctxF then
            let mergedUses := ctxT.localUses.map (fun (id, wT, fT) => if ctxT.derivedIds.contains id then
              match lookupNat ctxF.localUses id with | some (wF, fF) => (id, max wT wF, max fT fF) | none => (id, wT, fT) else (id, wT, fT))
            some { ctxT with nextId := max ctxT.nextId ctxF.nextId, localUses := mergedUses, priorSinks := dedupList (ctxT.priorSinks ++ ctxF.priorSinks) } else none
        | _, _ => none)
    | f + 1, pm, need, cp, cpReq, ctx, .letIn nm val body => checkLetLike (checkExpr f) f pm need cp cpReq ctx nm val body
    | f + 1, pm, need, cp, cpReq, ctx, .structLit sn fields =>
      let sSlots := ExtType.linSlots structs enums (.named sn); let sdOpt := structs.find? (·.name == sn)
      let names := fields.map (·.1)
      let shapeOk := match sdOpt with
        | some sd => names.length == sd.fields.length && sd.fields.all (fun p => names.contains p.1)
        | none => false
      if (!pm && need > sSlots) || (strictLin ctx && !shapeOk) then none
      else Option.bind (fields.foldlM (fun c0 (fn, fe) =>
          let feLin := exprProducesLinear f c0 fe
          let fSlots := match sdOpt.bind (fun sd => lookupStr sd.fields fn) with | some fTy => ExtType.linSlots structs enums fTy | none => 0
          if !pm && feLin != (fSlots > 0) then none else checkExpr f pm (if pm then 0 else fSlots) cp cpReq c0 fe) ctx) (fun ctx1 =>
        if !pm && sSlots > 0 then finishLinSink f (max need sSlots) cp cpReq ctx ctx1 (fields.filterMap (fun p => if exprProducesLinear f ctx p.2 then none else some p.2)) else some ctx1)
    | f + 1, pm, need, cp, cpReq, ctx, .arrayLit elems =>
      let anyLin := elems.any (exprProducesLinear f ctx)
      if !pm && ((need > 0 && !anyLin) || (anyLin && !elems.all (exprProducesLinear f ctx))) then none
      else Option.bind (elems.foldlM (fun c0 e => checkExpr f pm (if !pm && exprProducesLinear f c0 e then 1 else 0) cp cpReq c0 e) ctx) (fun ctx1 =>
        let prodSlots := (exprOutSlots (f + 1) ctx (.arrayLit elems)).getD 0
        if !pm && (consumedSlots ctx ctx1 < need || prodSlots < need) then none else some ctx1)
    | f + 1, pm, need, cp, cpReq, ctx, .enumLit en ctor args =>
      let eSlots := ExtType.linSlots structs enums (.named en)
      let anyArgLin := args.any (exprProducesLinear f ctx)
      let pTysOpt := (enums.find? (·.name == en)).bind (fun ed => lookupStr ed.variants ctor)
      let argLinsOk := match pTysOpt with
        | some pTys => args.length == pTys.length && (args.zip pTys).all (fun (a, pTy) => exprProducesLinear f ctx a == (ExtType.linSlots structs enums pTy > 0))
        | none => !strictLin ctx
      if !pm && ((need > 0 && !(eSlots > 0 || anyArgLin)) || (eSlots > 0 && need > eSlots) || !argLinsOk) then none
      else
        let stepRes := match pTysOpt with
          | some pTys => (args.zip pTys).foldlM (fun c0 (a, pTy) =>
              checkExpr f pm (if pm then 0 else ExtType.linSlots structs enums pTy) cp cpReq c0 a) ctx
          | none => args.foldlM (fun c0 a => checkExpr f pm (if !pm && exprProducesLinear f c0 a then 1 else 0) cp cpReq c0 a) ctx
        Option.bind stepRes (fun ctx1 =>
          if !pm && eSlots > 0 then finishLinSink f (max need eSlots) cp cpReq ctx ctx1 (args.filter (!exprProducesLinear f ctx ·))
          else if !pm && consumedSlots ctx ctx1 < need then none else some ctx1)
    | f + 1, pm, need, cp, cpReq, ctx, .call fnName args =>
      if strictLin ctx && fnName == "happens_before" then none
      else if pm then args.foldlM (fun c0 a => checkExpr f true 0 [] [] c0 a) ctx
      else match defs.find? (·.name == fnName) with
        | some dd =>
          let retSlots := ExtType.linSlots structs enums dd.retTy
          let isLinPred := dd.retTy == .bool && dd.params.any (fun p => ExtType.isLinearIn structs enums p.2)
          if args.length != dd.params.length || need > retSlots || isLinPred then none
          else Option.bind ((args.zip dd.params).foldlM (fun c0 (a, (_, pTy)) =>
              let pSlots := ExtType.linSlots structs enums pTy
              if exprProducesLinear f c0 a != (pSlots > 0) then none else checkExpr f false pSlots cp cpReq c0 a) ctx) (fun ctx1 =>
            if retSlots > 0 then finishLinSink f (max need retSlots) cp cpReq ctx ctx1 (args.filter (!exprProducesLinear f ctx ·)) else some ctx1)
        | none => if fnName == "ok" || fnName == "some" then
            let anyLin := args.any (exprProducesLinear f ctx)
            if args.length != 1 || (need > 0 && !anyLin) then none
            else args.foldlM (fun c0 a => checkExpr f false (if need > 0 then need else if exprProducesLinear f c0 a then 1 else 0) cp cpReq c0 a) ctx
          else if need > 0 then none else args.foldlM (fun c0 a => if exprProducesLinear f c0 a then none else checkExpr f false 0 cp cpReq c0 a) ctx
    | f + 1, pm, need, cp, cpReq, ctx, .forallRange v lo hi b | f + 1, pm, need, cp, cpReq, ctx, .existsRange v lo hi b
    | f + 1, pm, need, cp, cpReq, ctx, .countRange v lo hi b => checkRangeQ (checkExpr f) f pm need false cp cpReq ctx v lo hi b
    | f + 1, pm, need, cp, cpReq, ctx, .sumRange v lo hi b => checkRangeQ (checkExpr f) f pm need true cp cpReq ctx v lo hi b
    | f + 1, pm, need, _, _, ctx, .forallTyped v ty b | f + 1, pm, need, _, _, ctx, .existsTyped v ty b =>
      if !pm && need > 0 then none else let c1 := shadowExtLinCtx ctx v false [] (some ty)
      if !pm && exprProducesLinear f c1 b then none else (checkExpr f true 0 [] [] c1 b).map (fun c2 => { ctx with nextId := max ctx.nextId c2.nextId })
    | f + 1, pm, need, cp, cpReq, ctx, .causalDo v val target => checkLetLike (checkExpr f) f pm need cp cpReq ctx v val target
  checkLValueIdx (cp cpReq : List Nat) (ctx : ExtLinCtx) : ExtLValue → Option ExtLinCtx
    | .var _ => some ctx | .field b _ => checkLValueIdx cp cpReq ctx b
    | .index b iE => (checkLValueIdx cp cpReq ctx b).bind (fun c1 => if exprProducesLinear EXT_EVAL_FUEL c1 iE then none else checkExpr EXT_EVAL_FUEL false 0 cp cpReq c1 iE)
  checkBlocks : Nat → Nat → List (String × Nat) → ExtLinCtx → List (List Nat × List Nat × List ExtStmt) → Option (Bool × List String)
    | 0, _, _, _, _ => none
    | _ + 1, initNextId, initLocs, ctx, [] =>
      if allowCont then
        if ctx.stateConsumed.all (fun p => !p.2) && ctx.localUses.all (fun (id, w, f) => id < initNextId || ctx.derivedIds.contains id || w + f == 1) then
          some (true, initLocs.filterMap (fun (nm, id) => match lookupNat ctx.localUses id with | some (w, f) => if w + f > 0 then some nm else none | none => none))
        else none
      else if allConsumed ctx then some (false, []) else none
    | f + 1, initN, initLocs, ctx, (_, _, []) :: frames => checkBlocks f initN initLocs ctx frames
    | f + 1, initN, initLocs, ctx, (cp, cpReq, stmt :: rest) :: frames => match stmt with
      | .req cond | .ens cond => (checkExpr EXT_EVAL_FUEL true 0 [] [] ctx cond).bind (fun c1 =>
          (applyReqTaint c1 cond).bind (fun c2 => checkBlocks f initN initLocs c2 ((cp, cpReq, rest) :: frames)))
      | .letBind nm val =>
        let vLin := exprProducesLinear EXT_EVAL_FUEL ctx val
        let valFvs := if vLin then [] else (extFreeVars true EXT_EVAL_FUEL defs [] val).getD []
        let selfRef := !vLin && valFvs.contains nm
        let valPlain := if vLin then [] else (extReachBridge enums ctx valFvs).filter (· != nm)
        ((checkExpr EXT_EVAL_FUEL false (if vLin then 1 else 0) cp cpReq ctx val).bind (fun c1 =>
          let pv := if vLin then [] else collectProv false EXT_EVAL_FUEL ctx val
          let rt := if vLin then [] else dedupList ((cp ++ cpReq ++ collectProv true EXT_EVAL_FUEL ctx val).filter (fun id => !pv.contains id))
          let valSl := if vLin then exprBoundSlots EXT_EVAL_FUEL ctx c1 val else 0
          (bindLocal c1 nm vLin pv (inferExprType EXT_EVAL_FUEL ctx val) rt selfRef valSl).map (fun c2 =>
            if vLin || valPlain.isEmpty then c2
            else let e := dedupList (nm :: valPlain)
                 expandPriorSinks (extPropagateReqTaint enums { c2 with reqEdges := if c2.reqEdges.contains e then c2.reqEdges else e :: c2.reqEdges })))).bind
          (fun c3 => checkBlocks f initN initLocs c3 ((cp, cpReq, rest) :: frames))
      | .pick nm lo hi pred _ => if strictLin ctx then none else
        ((checkExpr EXT_EVAL_FUEL true 0 [] [] ctx lo).bind (fun c1 => (checkExpr EXT_EVAL_FUEL true 0 [] [] c1 hi).bind (fun c2 =>
          (checkExpr EXT_EVAL_FUEL true 0 [] [] (shadowExtLinCtx c2 nm false [] (some .u64)) pred).bind (fun cP =>
            bindLocal { c2 with nextId := max c2.nextId cP.nextId } nm false [] (some .u64))))).bind (fun c3 => checkBlocks f initN initLocs c3 ((cp, cpReq, rest) :: frames))
      | .nextAssign target val => (checkLValueIdx cp cpReq ctx target).bind (fun c0 =>
          let root := extLValueRootName target; let vLin := exprProducesLinear EXT_EVAL_FUEL c0 val
          match lookupStr c0.states root with
          | some stId => match target with
            | .var _ =>
              let stSlots := idSlot c0 stId
              if !vLin || stSlots == 0 then none
              else (checkExpr EXT_EVAL_FUEL false stSlots cp cpReq c0 val).bind (fun c1 =>
                match lookupNat c1.stateConsumed stId with
                | some true => let newId := c1.nextId; checkBlocks f initN initLocs
                    { c1 with nextId := newId + 1, states := updateStr c1.states root newId, localUses := (stId, 1, 0) :: c1.localUses, stateConsumed := (newId, false) :: c1.stateConsumed.filter (·.1 != stId), idSlots := (newId, stSlots) :: c1.idSlots }
                    ((cp, cpReq, rest) :: frames)
                | _ => none)
            | _ => none
          | none => if vLin || !(cp ++ cpReq).isEmpty then none else (checkExpr EXT_EVAL_FUEL false 0 cp cpReq c0 val).bind (fun c1 => checkBlocks f initN initLocs c1 ((cp, cpReq, rest) :: frames)))
      | .emitEff effName tag args =>
        let pSlotsOpt : Option (List (Option Nat)) := match effectsOpt with
          | none => some (args.map (fun _ => none))
          | some effs => (effs.find? (fun ed => ed.name == effName && ed.tag == tag)).bind (fun ed =>
              if args.length == ed.params.length then some (ed.params.map (fun p => some (ExtType.linSlots structs enums p.ty))) else none)
        (pSlotsOpt.bind (fun pSlots => Option.bind ((args.zip pSlots).foldlM (fun c (a, pSlotOpt) =>
              let aLin := exprProducesLinear EXT_EVAL_FUEL c a
              match pSlotOpt with
              | some pSl => if aLin != (pSl > 0) then none else checkExpr EXT_EVAL_FUEL false pSl cp cpReq c a
              | none => checkExpr EXT_EVAL_FUEL false (if aLin then 1 else 0) cp cpReq c a) ctx) (fun c1 =>
            let chkR := inCompose || pSlots.any (fun | some s => s > 0 | none => false)
            let nonLinArgs := args.filter (!exprProducesLinear EXT_EVAL_FUEL ctx ·)
            let wholeMovedRT := !chkR && (nonLinArgs.map (collectProv true EXT_EVAL_FUEL ctx)).flatten.any (fun id =>
              (match lookupNat c1.localUses id with | some (w, _) => w > 0 | none => false) || lookupNat c1.stateConsumed id == some true)
            let fProvs := (nonLinArgs.map (collectProv false EXT_EVAL_FUEL ctx)).flatten
            let cpOnly := (cp ++ cpReq).filter (fun id => !freshlyConsumed ctx c1 id && !fProvs.contains id)
            let reqOnly := (if chkR then (nonLinArgs.map (fun a => let fp := collectProv false EXT_EVAL_FUEL ctx a; (collectProv true EXT_EVAL_FUEL ctx a).filter (!fp.contains ·))).flatten else []).filter (fun id => !freshlyConsumed ctx c1 id && !fProvs.contains id)
            if wholeMovedRT || !cpOnly.isEmpty || !reqOnly.isEmpty then none else
            (transferRoots c1 (dedupList (α := Nat) fProvs)).map (fun c2 => if chkR then recordPriorSinks ctx c2 nonLinArgs else c2)))).bind
          (fun c2 => checkBlocks f initN initLocs c2 ((cp, cpReq, rest) :: frames))
      | .declassify e whenCond _ => if exprProducesLinear EXT_EVAL_FUEL ctx e then none else
        ((checkExpr EXT_EVAL_FUEL false 0 cp cpReq ctx e).bind (fun c1 => match whenCond with | none => some c1 | some wc => checkExpr EXT_EVAL_FUEL true 0 [] [] c1 wc)).bind (fun c2 => checkBlocks f initN initLocs c2 ((cp, cpReq, rest) :: frames))
      | .persistBarrier => checkBlocks f initN initLocs ctx ((cp, cpReq, rest) :: frames)
      | .ifElse cond t e => (checkExpr EXT_EVAL_FUEL true 0 [] [] ctx cond).bind (fun c1 =>
          let cp' := dedupList (cp ++ collectProv false EXT_EVAL_FUEL c1 cond)
          let cpReq' := dedupList (cpReq ++ collectProv true EXT_EVAL_FUEL c1 cond)
          match checkBlocks f initN initLocs c1 ((cp', cpReq', t) :: (cp, cpReq, rest) :: frames), checkBlocks f initN initLocs c1 ((cp', cpReq', e) :: (cp, cpReq, rest) :: frames) with
          | some (hT, cT), some (hE, cE) =>
            if hT && hE && cT != cE then none else some (hT || hE, if hT then cT else cE)
          | _, _ => none)
      | .replyOk val =>
        let okRes := match replySlotCounts with
          | none => checkExpr EXT_EVAL_FUEL false (if exprProducesLinear EXT_EVAL_FUEL ctx val then 1 else 0) cp cpReq ctx val
          | some [okSlots] =>
            let okLin := okSlots > 0
            let vLin := exprProducesLinear EXT_EVAL_FUEL ctx val
            if vLin != okLin || (allowCont && !okLin && (!(cp ++ cpReq).isEmpty || !(collectProv true EXT_EVAL_FUEL ctx val).isEmpty)) then none
            else checkExpr EXT_EVAL_FUEL false okSlots cp cpReq ctx val
          | some slotCounts => if slotCounts.any (· > 0) then match val with
              | .arrayLit es =>
                if es.length != slotCounts.length then none
                else
                  let nonLinProvs := (es.zip slotCounts).filterMap (fun (e, eSlots) => if eSlots > 0 then none else some (collectProv true EXT_EVAL_FUEL ctx e))
                  if (slotCounts.any (· == 0) && !(cp ++ cpReq).isEmpty) || nonLinProvs.any (!·.isEmpty) then none
                  else (es.zip slotCounts).foldlM (fun c (e, eSlots) =>
                    if exprProducesLinear EXT_EVAL_FUEL c e != (eSlots > 0) then none else checkExpr EXT_EVAL_FUEL false eSlots cp cpReq c e) ctx
              | _ => none
            else if exprProducesLinear EXT_EVAL_FUEL ctx val || (allowCont && (!(cp ++ cpReq).isEmpty || !(collectProv true EXT_EVAL_FUEL ctx val).isEmpty)) then none
            else checkExpr EXT_EVAL_FUEL false 0 cp cpReq ctx val
        okRes.bind (fun c1 => if allConsumed c1 then some (false, []) else none)
      | .replyReject => some (false, [])
/-- Check closedness and linear resource discipline for all helper `def` declarations. -/
def extDefsLinearOk (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (defs : List ExtDefDecl) (specParams : List ExtParamDecl := [])
    (forbidden : List String := []) (untaintedStates : List String := []) : Bool :=
  let (chkExpr, _, _, prod, _, _) := extCheckLinearCore structs enums defs
  let allowedGlobals := specParams.filterMap (fun p => if !ExtType.isLinearIn structs enums p.ty && !forbidden.contains p.name then some p.name else none)
  let slots := ExtType.linSlots structs enums
  extUnique (structs.map (·.name) ++ enums.map (·.name)) &&
  structs.all (fun s => extUnique (s.fields.map (·.1))) && enums.all (fun e => extUnique (e.variants.map (·.1))) &&
  extUnique (defs.map (·.name)) && extUnique (specParams.map (·.name)) &&
  defs.all (fun dd =>
    let retSlots := slots dd.retTy
    let retLin := retSlots > 0
    let allowed := allowedGlobals ++ (if retLin then [] else untaintedStates.filter (!forbidden.contains ·))
    let linLocs := dd.params.filterMap (fun p => if ExtType.isLinearIn structs enums p.2 then some p.1 else none)
    let bodyClosed := match extFreeVars false EXT_EVAL_FUEL (defs.filter (·.name != dd.name)) (dd.params.map (·.1)) dd.body with
      | some fvs => fvs.all (fun nm => !forbidden.contains nm && (allowed.contains nm || (lookupNullaryEnumVar enums nm).isSome)) | none => false
    let ctx0 := mkExtLinCtx linLocs [] [] dd.params [] [] slots
    extUnique (dd.params.map (·.1)) && bodyClosed && retSlots <= (dd.params.map (fun p => slots p.2)).sum &&
    if dd.retTy == .bool then (chkExpr ctx0 dd.body true 0).isSome
    else prod ctx0 dd.body == retLin && match chkExpr ctx0 dd.body false retSlots with
      | some ctx1 => ctx1.localUses.all (fun p => ctx1.derivedIds.contains p.1 || p.2.1 + p.2.2 == 1)
      | none => false)
/-- Shared bounded-fixpoint taint & origin-partitioned linear-derived effect scanner across statement blocks and invariants. -/
private def extTaintScanCore (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (defs : List ExtDefDecl)
    (states : List ExtStateDecl) (blocks : List (List ExtVarDecl × List ExtStmt × List (Nat × Nat)))
    (invariants : List ExtExpr := []) (initTainted : List String := []) : List String × List (String × Nat × Nat) :=
  let linStates := states.filterMap (fun sd => if ExtType.isLinearIn structs enums sd.ty then some sd.name else none)
  let hasAnyLin := !initTainted.isEmpty || !linStates.isEmpty || structs.any (fun sd => ExtType.isLinearIn structs enums (.named sd.name)) ||
    enums.any (fun ed => ExtType.isLinearIn structs enums (.named ed.name)) || defs.any (fun dd => ExtType.isLinearIn structs enums dd.retTy) ||
    blocks.any (fun (ps, _, ex) => !ex.isEmpty || ps.any (fun p => ExtType.isLinearIn structs enums p.ty))
  if !hasAnyLin then ([], [])
  else
    let (_, _, getProv, prodLin, inferTy, addRT) := extCheckLinearCore structs enums defs
    let rec lvalProv (ctx : ExtLinCtx) : ExtLValue → List Nat | .var _ => [] | .field b _ => lvalProv ctx b | .index b i => dedupList (lvalProv ctx b ++ getProv ctx i true)
    let expW (ctx : ExtLinCtx) (pw : List (String × List String)) := if pw.isEmpty || ctx.reqEdges.isEmpty then pw else pw.map (fun (r, vs) => (r, extReachBridge enums ctx vs))
    let expE (ctx : ExtLinCtx) (pe : List (String × List (List Nat × List String))) := if pe.isEmpty || ctx.reqEdges.isEmpty then pe else pe.map (fun (en, as) => (en, as.map (fun (ps, vs) => (ps, extReachBridge enums ctx vs))))
    let shW (nm : String) (pw : List (String × List String)) := pw.filterMap (fun (r, vs) => let vs' := vs.filter (· != nm); if vs'.isEmpty then none else some (r, vs'))
    let shE (nm : String) (pe : List (String × List (List Nat × List String))) := pe.map (fun (en, as) => (en, as.map (fun (ps, vs) => (ps, vs.filter (· != nm)))))
    let evalPE (ctx : ExtLinCtx) (pe : List (String × List (List Nat × List String))) : List (String × Nat × Nat) :=
      if pe.isEmpty then [] else (pe.map (fun (effName, as) =>
        let provs := as.map (fun (ps, vs) => dedupList (ps ++ (vs.map (fun nm => (lookupStr ctx.reqTaint nm).getD [])).flatten)); let idxs := List.range provs.length
        (idxs.map (fun i => let pi := provs.getD i []; if pi.isEmpty then [] else idxs.filterMap (fun j => if (provs.getD j []).any (pi.contains ·) then some (effName, i, j) else none))).flatten)).flatten
    let mergeProv (p1 p2 : List (String × List Nat)) := p2.foldl (fun acc (k, vs) => match lookupStr acc k with | some vs1 => updateStr acc k (dedupList (vs1 ++ vs)) | none => (k, vs) :: acc) p1
    let mergeCtx (base c1 c2 : ExtLinCtx) : ExtLinCtx :=
      let addNew {α : Type} (xs ys : List (String × α)) := ys.foldl (fun a p => if a.any (·.1 == p.1) then a else p :: a) xs
      extPropagateReqTaint enums { base with
        nextId := max c1.nextId c2.nextId, locals := addNew c1.locals c2.locals,
        localUses := c2.localUses.foldl (fun a p => if a.any (·.1 == p.1) then a else p :: a) c1.localUses,
        tainted := addNew c1.tainted c2.tainted, taintedIds := dedupList (c1.taintedIds ++ c2.taintedIds),
        fieldProv := mergeProv c1.fieldProv c2.fieldProv, reqTaint := mergeProv c1.reqTaint c2.reqTaint,
        reqEdges := dedupList (c1.reqEdges ++ c2.reqEdges), varTypes := addNew c1.varTypes c2.varTypes }
    let rec scanStmts : Nat → List Nat → ExtLinCtx → List (String × List String) → List (String × List (List Nat × List String)) → List ExtStmt → List String × List (String × Nat × Nat) × ExtLinCtx
      | 0, _, ctx, _, _, _ | _ + 1, _, ctx, _, _, [] => ([], [], ctx)
      | fuel + 1, cp, ctx, pw, pe, s :: rest => match s with
        | .req cond | .ens cond =>
          let c1 := addRT ctx cond; let pw1 := expW c1 pw; let pe1 := expE c1 pe
          let newT := pw1.filterMap (fun (r, vs) => if !linStates.contains r && vs.any (fun nm => !((lookupStr c1.reqTaint nm).getD []).isEmpty) then some r else none)
          let c2 := newT.foldl (fun c r => if c.tainted.any (·.1 == r) then c else let id := c.nextId; { c with nextId := id + 1, tainted := (r, id) :: c.tainted, taintedIds := id :: c.taintedIds }) c1
          let (ts, es, cFin) := scanStmts fuel cp c2 pw1 pe1 rest; (dedupList (newT ++ ts), dedupList (evalPE c2 pe1 ++ es), cFin)
        | .letBind nm val =>
          let vLin := prodLin ctx val; let pv := if vLin then [] else dedupList (cp ++ getProv ctx val false)
          let rt := if vLin then [] else (getProv ctx val true).filter (fun id => !pv.contains id)
          let valFvs := if vLin then [] else (extFreeVars true EXT_EVAL_FUEL defs [] val).getD []
          let selfRef := !vLin && valFvs.contains nm
          let valReach := if vLin then [] else (extReachBridge enums ctx valFvs).filter (· != nm)
          let ctx' := shadowExtLinCtx ctx nm vLin pv (inferTy ctx val) rt selfRef
          let ctx'' := if vLin || valReach.isEmpty then ctx' else let e := dedupList (nm :: valReach)
            extPropagateReqTaint enums { ctx' with reqEdges := if ctx'.reqEdges.contains e then ctx'.reqEdges else e :: ctx'.reqEdges }
          scanStmts fuel cp ctx'' (expW ctx'' (if selfRef then pw else shW nm pw)) (expE ctx'' (if selfRef then pe else shE nm pe)) rest
        | .pick nm lo hi pred _ =>
          let p := dedupList (cp ++ getProv ctx lo true ++ getProv ctx hi true ++ getProv (shadowExtLinCtx ctx nm false [] (some .u64)) pred true)
          scanStmts fuel cp (shadowExtLinCtx ctx nm false p (some .u64)) (shW nm pw) (shE nm pe) rest
        | .nextAssign target val =>
          let root := extLValueRootName target
          let isTnt := !linStates.contains root && (!cp.isEmpty || !(lvalProv ctx target).isEmpty || prodLin ctx val || !(getProv ctx val true).isEmpty)
          let ctx' := if isTnt && !ctx.tainted.any (·.1 == root) then let id := ctx.nextId; { ctx with nextId := id + 1, tainted := (root, id) :: ctx.tainted, taintedIds := id :: ctx.taintedIds } else ctx
          let wVars := if linStates.contains root || isTnt then [] else extReachBridge enums ctx (dedupList ((extLValFreeVars defs [] target).getD [] ++ (extFreeVars true EXT_EVAL_FUEL defs [] val).getD []))
          let (ts, es, cFin) := scanStmts fuel cp ctx' (if wVars.isEmpty then pw else (root, wVars) :: pw) pe rest; (if isTnt then dedupList (root :: ts) else ts, es, cFin)
        | .emitEff effName _ args =>
          let curEs := if !cp.isEmpty && args.isEmpty then [(effName, 0, 0)] else
            let provs := args.map (fun a => dedupList (cp ++ getProv ctx a true)); let idxs := List.range args.length
            (idxs.map (fun i => let pi := provs.getD i []; if pi.isEmpty then [] else idxs.filterMap (fun j => if (provs.getD j []).any (pi.contains ·) then some (effName, i, j) else none))).flatten
          let eEntry := args.map (fun a => (dedupList (cp ++ getProv ctx a true), extReachBridge enums ctx ((extFreeVars true EXT_EVAL_FUEL defs [] a).getD [])))
          let (ts, es, cFin) := scanStmts fuel cp ctx pw (if eEntry.any (fun (_, vs) => !vs.isEmpty) then (effName, eEntry) :: pe else pe) rest; (ts, dedupList (curEs ++ es), cFin)
        | .ifElse cond t e =>
          let cp' := dedupList (cp ++ getProv ctx cond true)
          let (tT, tE, cT) := scanStmts fuel cp' ctx pw pe t; let (eT, eE, cE) := scanStmts fuel cp' { ctx with nextId := cT.nextId } pw pe e
          let mCtx := mergeCtx ctx cT cE
          let (rT, rE, cR) := scanStmts fuel cp mCtx (expW mCtx pw) (expE mCtx pe) rest; (dedupList (tT ++ eT ++ rT), dedupList (tE ++ eE ++ rE), cR)
        | _ => scanStmts fuel cp ctx pw pe rest
    let stTypes := states.map (fun sd => (sd.name, sd.ty))
    let invTnt : List String := if linStates.isEmpty || invariants.isEmpty then [] else
      let rec goI : Nat → ExtLinCtx → ExtLinCtx | 0, c => c | k + 1, c => goI k (invariants.foldl addRT c)
      (goI (states.length + 1) (mkExtLinCtx [] linStates [] stTypes)).reqTaint.filterMap (fun (nm, ids) =>
        if !ids.isEmpty && states.any (fun s => s.name == nm && !ExtType.isLinearIn structs enums s.ty) then some nm else none)
    let runOnce (cur : List String) := blocks.foldl (fun (accT, accE) (ps, stmts, exPairs) =>
      let linLocs := ps.filterMap (fun p => if ExtType.isLinearIn structs enums p.ty then some p.name else none)
      let dGrps := (pairsToGroups ps.length exPairs).filterMap (fun (i, g) => (ps[i]?).bind (fun p => if !ExtType.isLinearIn structs enums p.ty then some (p.name, g) else none))
      let ctx0 := mkExtLinCtx linLocs linStates cur (ps.map (fun p => (p.name, p.ty)) ++ stTypes) dGrps
      let (ts, es, _) := scanStmts EXT_STMT_FUEL [] ctx0 [] [] stmts
      (dedupList (accT ++ ts), dedupList (accE ++ es))) (cur, [])
    let rec fix : Nat → List String → List String × List (String × Nat × Nat)
      | 0, cur => runOnce cur | k + 1, cur => let (nxt, es) := runOnce cur; if nxt.length == cur.length then (cur, es) else fix k nxt
    fix (states.length + 1) (dedupList (initTainted ++ invTnt))
private def extTaintedStatesFixpoint (structs : List ExtStructDecl) (enums : List ExtEnumDecl) (defs : List ExtDefDecl)
    (states : List ExtStateDecl) (blocks : List (List ExtVarDecl × List ExtStmt)) (invariants : List ExtExpr := [])
    (initTainted : List String := []) : List String :=
  if states.isEmpty then [] else (extTaintScanCore structs enums defs states (blocks.map (fun (ps, ss) => (ps, ss, []))) invariants initTainted).1
/-- Collect non-linear state fields transitively tainted by linear value fields across handlers and invariants. -/
def extMachineTaintedStates (d : ExtMachineSpec) : List String :=
  extTaintedStatesFixpoint d.structs d.enums d.defs d.states (d.handlers.map (fun h => (h.params, h.stmts))) d.invariants
/-- Law 1 — Connected-Component Non-Interference Graph for declarative clauses (`pure`, `relate`, and declarative `stream` `ensures`). -/
private def splitAndClauses : Nat → ExtExpr → List ExtExpr
  | 0, e => [e] | f + 1, .binOp .and l r => splitAndClauses f l ++ splitAndClauses f r | _ + 1, e => [e]
private def extDeclarativeLinearOk (defs : List ExtDefDecl) (linInCaps : List (String × Nat × ExtType)) (uInNames : List String)
    (linOuts : List (String × Nat × ExtType)) (uOutNames : List String) (clauses : List ExtExpr)
    (extraEdges : List (List String) := []) (declarative : Bool := true)
    (requireFlow : Bool := false) : Bool :=
  if (linOuts.map (·.2.1)).sum > (linInCaps.map (·.2.1)).sum then false
  else if linInCaps.isEmpty then true else
    let linInNames := linInCaps.map (·.1); let linOutNames := linOuts.map (·.1)
    let tracked := dedupList (linInNames ++ uInNames ++ linOutNames ++ uOutNames ++ extraEdges.flatten)
    match ((clauses.map (splitAndClauses EXT_EVAL_FUEL)).flatten).foldlM (fun acc c =>
        (extFreeVars true EXT_EVAL_FUEL defs [] c).map (fun fvs => (c, dedupList (fvs.filter (tracked.contains ·))) :: acc)) [] with
    | none => false
    | some clauseFvs =>
      let edges := (clauseFvs.map (·.2) ++ extraEdges.map (fun e => dedupList (e.filter (tracked.contains ·)))).filter (·.length > 1)
      let rec goR : Nat → List String → List String
        | 0, cur => cur
        | k + 1, cur =>
          let nxt := edges.foldl (fun acc e => if e.any (acc.contains ·) then e.foldl (fun a v => if a.contains v then a else v :: a) acc else acc) cur
          if nxt.length == cur.length then cur else goR k nxt
      -- Imperative replies are checked at the reply site. For declarative outputs
      -- the clauses themselves must account for each live input and each output.
      let mentioned (nm : String) := clauseFvs.any (fun p => p.2.contains nm)
      (!declarative || linOutNames.all mentioned) && linInCaps.all (fun (x, cap, xTy) =>
        let k := goR (tracked.length + 1) [x]
        let kLinOuts := linOuts.filter (fun (o, _, _) => k.contains o)
        let capOk := if cap == 0 then kLinOuts.isEmpty else if cap == 1 then kLinOuts.foldl (fun a (_, s, _) => a + s) 0 <= 1
          else kLinOuts.length <= 1 && clauseFvs.all (fun (c, fvs) =>
            if fvs.any (k.contains ·) && fvs.any (linOutNames.contains ·) then match c with
              | .binOp .eq (.var a) (.var b) =>
                (a == x && kLinOuts.any (fun (o, _, oTy) => o == b && oTy.unwrapGraded == xTy.unwrapGraded)) ||
                (b == x && kLinOuts.any (fun (o, _, oTy) => o == a && oTy.unwrapGraded == xTy.unwrapGraded))
              | _ => false
            else true)
        uOutNames.all (!k.contains ·) && linInCaps.all (fun (y, _, _) => y == x || !k.contains y) && capOk &&
          (!declarative || cap == 0 || (mentioned x && ((!(requireFlow || cap > 1)) || !kLinOuts.isEmpty))))
private def extNoFreeRefsE (defs : List ExtDefDecl) (forb : List String) (bd : List String := []) (e : ExtExpr) : Bool :=
  match extFreeVars true EXT_EVAL_FUEL defs bd e with | some fvs => fvs.all (!forb.contains ·) | none => false
private def extNoFreeRefsS (defs : List ExtDefDecl) (forb : List String) : List String → Nat → List ExtStmt → Bool
  | _, 0, _ => false | _, _ + 1, [] => true
  | bd, f + 1, s :: rs => match s with
    | .req e | .ens e | .replyOk e => extNoFreeRefsE defs forb bd e && extNoFreeRefsS defs forb bd f rs
    | .letBind nm v => extNoFreeRefsE defs forb bd v && extNoFreeRefsS defs forb (nm :: bd) f rs
    | .pick nm lo hi pr _ => extNoFreeRefsE defs forb bd lo && extNoFreeRefsE defs forb bd hi && extNoFreeRefsE defs forb (nm :: bd) pr && extNoFreeRefsS defs forb (nm :: bd) f rs
    | .nextAssign lv v => (match extLValFreeVars defs bd lv with | some fs => fs.all (!forb.contains ·) | none => false) && extNoFreeRefsE defs forb bd v && extNoFreeRefsS defs forb bd f rs
    | .emitEff _ _ es => es.all (extNoFreeRefsE defs forb bd) && extNoFreeRefsS defs forb bd f rs
    | .declassify e wc _ => extNoFreeRefsE defs forb bd e && (wc.map (extNoFreeRefsE defs forb bd)).getD true && extNoFreeRefsS defs forb bd f rs
    | .ifElse c t e => extNoFreeRefsE defs forb bd c && extNoFreeRefsS defs forb bd f (t ++ rs) && extNoFreeRefsS defs forb bd f (e ++ rs)
    | .persistBarrier | .replyReject => extNoFreeRefsS defs forb bd f rs
private def extMachineHasLin (d : ExtMachineSpec) : Bool :=
  let isL := ExtType.isLinearIn d.structs d.enums
  d.structs.any (fun s => isL (.named s.name)) || d.enums.any (fun e => isL (.named e.name)) ||
  d.states.any (fun s => isL s.ty) || d.defs.any (fun f => isL f.retTy) || d.handlers.any (fun h => isL h.okTy || h.params.any (fun p => isL p.ty))
private def extMachinePreOk (d : ExtMachineSpec) (tainted : List String) : Bool :=
  let isL := ExtType.isLinearIn d.structs d.enums; let hasL := extMachineHasLin d
  let linSt := d.states.filterMap (fun s => if isL s.ty then some s.name else none)
  let untaintedSt := d.states.filterMap (fun s => if !isL s.ty && !tainted.contains s.name then some s.name else none)
  let forb := linSt ++ tainted ++ d.entropies.map (·.1) ++ (d.handlers.map (fun h => h.params.map (·.name))).flatten
  let (chkExpr, _, _, _, _, _) := extCheckLinearCore d.structs d.enums d.defs none none hasL
  extUnique (d.handlers.map (·.name)) && extUnique (d.handlers.map (·.cmdId)) && d.handlers.all (·.cmdId < 2^64) &&
  extUnique (d.effects.map (·.name)) && extUnique (d.effects.map (·.tag)) &&
  d.effects.all (fun e => e.tag < 2^64 && extUnique (e.params.map (·.name))) &&
  extUnique (d.states.map (·.name) ++ d.entropies.map (·.1) ++ d.params.map (·.name)) &&
  d.params.all (fun p => !isL p.ty) && (!hasL || d.invariants.all (fun e => (chkExpr {} e true 0).isSome)) &&
  extDefsLinearOk d.structs d.enums d.defs d.params forb untaintedSt
-- Kernel-reducible traversal: the same path fuel is enforced by extSlotsOk/checkBlocks.
private def extAssignedVars : Nat → List ExtStmt → List String
  | 0, _ | _ + 1, [] => []
  | f + 1, .nextAssign lv _ :: rs => extLValueRootName lv :: extAssignedVars f rs
  | f + 1, .ifElse _ t e :: rs => extAssignedVars f t ++ extAssignedVars f e ++ extAssignedVars f rs
  | f + 1, _ :: rs => extAssignedVars f rs
private def extStmtBoundVars : Nat → List ExtStmt → List String
  | 0, _ | _ + 1, [] => []
  | f + 1, .letBind nm _ :: rs | f + 1, .pick nm _ _ _ _ :: rs => nm :: extStmtBoundVars f rs
  | f + 1, .ifElse _ t e :: rs => extStmtBoundVars f t ++ extStmtBoundVars f e ++ extStmtBoundVars f rs
  | f + 1, _ :: rs => extStmtBoundVars f rs
private def extExprIdxEq : Nat → ExtExpr → ExtExpr → Bool
  | 0, _, _ => false | _ + 1, .var a, .var b => a == b | _ + 1, .u64Lit a, .u64Lit b => a == b
  | f + 1, .field a f1, .field b f2 => f1 == f2 && extExprIdxEq f a b
  | f + 1, .index a i1, .index b i2 => extExprIdxEq f a b && extExprIdxEq f i1 i2
  | f + 1, .binOp o1 l1 r1, .binOp o2 l2 r2 => o1 == o2 && extExprIdxEq f l1 l2 && extExprIdxEq f r1 r2
  | _, _, _ => false
private def extTypeMentionsStruct (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (names : List String) : Nat → ExtType → Bool
  | 0, _ => true
  | f + 1, .graded _ _ inner | f + 1, .option inner | f + 1, .array inner _ _
  | f + 1, .bag inner | f + 1, .chan inner | f + 1, .dist inner =>
    extTypeMentionsStruct structs enums names f inner
  | f + 1, .map k v | f + 1, .result k v =>
    extTypeMentionsStruct structs enums names f k || extTypeMentionsStruct structs enums names f v
  | f + 1, .named nm =>
    names.contains nm ||
    match structs.find? (·.name == nm) with
    | some sd => sd.fields.any (fun p => extTypeMentionsStruct structs enums names f p.2)
    | none => match enums.find? (·.name == nm) with
      | some ed => ed.variants.any (fun v => v.2.any (extTypeMentionsStruct structs enums names f))
      | none => false
  | _ + 1, _ => false
private def extTypestateEdges (d : ExtMachineSpec) (h : ExtHandlerDef) : List ((String × String) × (String × String)) :=
  let linPs := h.params.filter (fun p => ExtType.isLinearIn d.structs d.enums p.ty)
  let bound := extStmtBoundVars EXT_STMT_FUEL h.stmts
  match linPs, h.okTy.unwrapGraded, h.stmts.getLast? with
  | [p], .named dstSn, some (.replyOk (.structLit sn fields)) =>
    match p.ty.unwrapGraded with
    | .named srcSn =>
      if sn != dstSn || bound.contains p.name ||
          h.stmts.dropLast.any (fun | .ifElse .. | .replyOk _ => true | _ => false) then []
      else
        let srcFieldOf (e : ExtExpr) : Option String := match e with
          | .field (.var nm) fn => if nm == p.name then some fn else none | _ => none
        let eqSrcFields (v : ExtExpr) : List String :=
          (srcFieldOf v).toList ++
          match extFreeVars false EXT_EVAL_FUEL d.defs [] v with
          | some fvs =>
            if fvs.any (fun nm => bound.contains nm || d.states.any (·.name == nm)) then []
            else h.stmts.dropLast.filterMap (fun
              | .req (.binOp .eq a b) =>
                if extExprIdxEq EXT_EVAL_FUEL v a then srcFieldOf b
                else if extExprIdxEq EXT_EVAL_FUEL v b then srcFieldOf a else none
              | _ => none)
          | none => []
        (fields.map (fun (dstFn, v) => (dedupList (eqSrcFields v)).map (fun srcFn => ((srcSn, srcFn), (dstSn, dstFn))))).flatten
    | _ => []
  | _, _, _ => []
private def extFreeSlotStep (d : ExtMachineSpec) (st : String) (h : ExtHandlerDef) (isAlloc : Bool) :
    Option (List (String × String) × Bool × String × String) :=
  if h.params.any (·.name == st) then none else
  let bound := extStmtBoundVars EXT_STMT_FUEL h.stmts
  let boundNms := d.params.map (·.name) ++ d.entropies.map (·.1) ++ d.states.map (·.name) ++ h.params.map (·.name) ++ bound
  let cTag : ExtExpr → Option String
    | .u64Lit v => some s!"u:{v.toNat}" | .boolLit b => some s!"b:{b}" | .enumLit en ct [] => some s!"e:{en}.{ct}"
    | .var nm => if boundNms.contains nm then none else
        match d.enums.filter (fun ed => ed.variants.any (fun p => p.1 == nm && p.2.isEmpty)) with | [ed] => some s!"e:{ed.name}.{nm}" | _ => none
    | _ => none
  let indexed := (List.range h.stmts.length).zip h.stmts
  -- Record the typed `(struct, field)` pairs carrying the *same* index on issuance and release.
  -- Don't infer identity from data dependence (e.g. i - i), allow a shadowed key, or mix distinct structs.
  let key : ExtExpr → Option (String × String)
    | .field (.var nm) fn =>
      if bound.contains nm then none
      else match h.params.find? (fun p => p.name == nm && ExtType.isLinearIn d.structs d.enums p.ty) with
        | some p => match p.ty.unwrapGraded with | .named sn => some (sn, fn) | _ => none
        | none => none
    | _ => none
  let keyFields (iSet : Nat) (idx : ExtExpr) : List (String × String) :=
    if isAlloc then match h.okTy.unwrapGraded, idx, h.stmts.getLast? with
      | .named okSn, .var k, some (.replyOk (.structLit sn fields)) =>
        if sn != okSn || bound.contains k || h.stmts.dropLast.any (fun | .ifElse .. | .replyOk _ => true | _ => false) then []
        else fields.filterMap (fun (fn, v) => if extExprIdxEq EXT_EVAL_FUEL idx v then some (okSn, fn) else none)
      | _, _, _ => []
    else (key idx).toList ++ indexed.filterMap (fun (i, stmt) => if i >= iSet then none else match stmt with
      | .req (.binOp .eq a b) =>
        if extExprIdxEq EXT_EVAL_FUEL idx a then key b else if extExprIdxEq EXT_EVAL_FUEL idx b then key a else none
      | _ => none)
  let stTy : Option ExtType := (d.states.find? (·.name == st)).map (fun s => s.ty.unwrapGraded)
  let maxBit : Option Nat :=
    if d.defs.any (fun dd => dd.name == "bit" || dd.name == "set_bit" || dd.name == "clear_bit") then none
    else match stTy with | some .u64 => some 64 | some (.bitset w) => if w > 0 then some (min w 64) else none | _ => none
  let isBitTy := maxBit.isSome
  let isArrTy := match stTy with | some (.array _ _ _) => true | _ => false
  let pEnv := d.params.foldl (fun acc p => (p.name, match p.ty.unwrapGraded, p.val with | .u64, .u64Lit n => some n.toNat | _, _ => none) :: acc) []
  let baseSh := h.params.map (·.name) ++ d.states.map (·.name) ++ d.entropies.map (·.1)
  let u64Const? (sh : List String) : ExtExpr → Option Nat
    | .u64Lit n => some n.toNat | .var nm => if sh.contains nm then none else (lookupStr pEnv nm).bind id | _ => none
  let rec isBitBound (sh : List String) (idxE : ExtExpr) (maxW : Nat) : ExtExpr → Bool
    | .binOp .and a b => isBitBound sh idxE maxW a || isBitBound sh idxE maxW b
    | .binOp .lt a b => extExprIdxEq EXT_EVAL_FUEL a idxE && match u64Const? sh b with | some c => c <= maxW | none => false
    | .binOp .le a b => extExprIdxEq EXT_EVAL_FUEL a idxE && match u64Const? sh b with | some c => c < maxW | none => false
    | .binOp .gt a b => extExprIdxEq EXT_EVAL_FUEL b idxE && match u64Const? sh a with | some c => c <= maxW | none => false
    | .binOp .ge a b => extExprIdxEq EXT_EVAL_FUEL b idxE && match u64Const? sh a with | some c => c < maxW | none => false
    | _ => false
  let bitBoundOk (iSet : Nat) (idxE : ExtExpr) : Bool := match maxBit with
    | none => false
    | some maxW => indexed.any (fun (iB, sB) => iB < iSet && match sB with
        | .req e => isBitBound (baseSh ++ indexed.filterMap (fun (j, sj) => if j < iB then match sj with
            | .letBind nm _ | .pick nm _ _ _ _ => some nm | .nextAssign lv _ => some (extLValueRootName lv) | _ => none else none)) idxE maxW e
        | _ => false)
  indexed.findSome? (fun (iSet, sSet) =>
    let cand? : Option (Bool × ExtExpr × String × (ExtStmt → Option String)) := match sSet with
      | .nextAssign (.var s1) (.call "set_bit" [.var s2, .var k]) => if isAlloc && isBitTy && s1 == st && s2 == st && h.params.any (·.name == k) then
          some (true, .var k, "bit:1", fun | .req (.unOp .not (.call "bit" [.var a, .var b])) => if a == st && b == k then some "bit:0" else none | _ => none) else none
      | .nextAssign (.var s1) (.call "clear_bit" [.var s2, idxE]) => if !isAlloc && isBitTy && s1 == st && s2 == st then
          some (true, idxE, "bit:0", fun | .req (.call "bit" [.var a, idxE']) => if a == st && extExprIdxEq EXT_EVAL_FUEL idxE' idxE then some "bit:1" else none | _ => none) else none
      | .nextAssign (.index (.var s1) idxE) toE =>
        let idxOk := !isAlloc || match idxE with | .var k => h.params.any (·.name == k) | _ => false
        if isArrTy && s1 == st && idxOk then (cTag toE).map (fun toT => (false, idxE, toT, fun s => match s with
          | .req (.binOp .eq (.index (.var a) idxE') fromE) | .req (.binOp .eq fromE (.index (.var a) idxE')) =>
            if a == st && extExprIdxEq EXT_EVAL_FUEL idxE' idxE then (cTag fromE).bind (fun fromT => if fromT != toT then some fromT else none) else none | _ => none)) else none
      | _ => none
    cand?.bind (fun (isBit, idxE, toT, matchReq) =>
      (extFreeVars false EXT_EVAL_FUEL d.defs [] idxE).bind (fun idxFvs => if idxFvs.contains st then none else
        let prot := st :: idxFvs
        indexed.findSome? (fun (iReq, sReq) => if iReq >= iSet then none else (matchReq sReq).bind (fun fromT =>
          if (!isBit || !isAlloc || bitBoundOk iSet idxE) && indexed.all (fun (j, sj) => (j == iSet || !(extAssignedVars EXT_STMT_FUEL [sj]).contains st) &&
            (!isAlloc || j == iReq || j == iSet || extNoFreeRefsS d.defs [st] [] EXT_STMT_FUEL [sj]) &&
            (j >= iSet || match sj with
              | .replyOk _ | .replyReject | .ifElse _ _ _ => false
              | .letBind nm _ | .pick nm _ _ _ _ => !prot.contains nm
              | .nextAssign lv _ => !prot.contains (extLValueRootName lv)
              | _ => true))
          then some (keyFields iSet idxE, isBit, fromT, toT) else none)))))
private def extFreeSlotStates (d : ExtMachineSpec) (fullTainted : List String) : List String :=
  let isL := ExtType.isLinearIn d.structs d.enums
  let rec hasLinEff : Nat → List ExtStmt → Bool
    | 0, _ => true | _ + 1, [] => false
    | f + 1, s :: rs => match s with
      | .emitEff en tag _ => (match d.effects.find? (fun e => e.name == en && e.tag == tag) with
          | some ed => ed.params.any (fun p => isL p.ty) | none => true) || hasLinEff f rs
      | .ifElse _ t e => hasLinEff f t || hasLinEff f e || hasLinEff f rs | _ => hasLinEff f rs
  if fullTainted.isEmpty || d.states.any (fun s => isL s.ty) then []
  else
    let isDest (h : ExtHandlerDef) := !isL h.okTy && !hasLinEff EXT_STMT_FUEL h.stmts
    let nd0 := extTaintedStatesFixpoint d.structs d.enums d.defs d.states ((d.handlers.filter (!isDest ·)).map (fun h => (h.params, h.stmts))) d.invariants
    let ndAll := if nd0.isEmpty then [] else extTaintedStatesFixpoint d.structs d.enums d.defs d.states
      (d.handlers.map (fun h => (h.params.filter (fun p => !isL p.ty), h.stmts))) d.invariants nd0
    let destTainted := (d.handlers.filter isDest).map (fun h =>
      ((h.params.filter (fun p => isL p.ty)).length, extTaintedStatesFixpoint d.structs d.enums d.defs d.states [(h.params, h.stmts)]))
    let tsEdges := (d.handlers.filter (!hasLinEff EXT_STMT_FUEL ·.stmts)).map (fun h => extTypestateEdges d h) |>.flatten
    let rec reachKeys : Nat → List (String × String) → List (String × String)
      | 0, cur => cur
      | k + 1, cur =>
        let nxt := tsEdges.foldl (fun acc (srcK, dstK) =>
          if acc.contains srcK && !acc.contains dstK then dstK :: acc else acc) cur
        if nxt.length == cur.length then cur else reachKeys k nxt
    fullTainted.filter (fun st =>
      if ndAll.contains st || !destTainted.any (fun (lc, ts) => lc > 0 && ts.contains st) then false
      else
        let ws := (d.handlers.filter (fun h => (extAssignedVars EXT_STMT_FUEL h.stmts).contains st)).map (fun h =>
          let lc := (h.params.filter (fun p => isL p.ty)).length; let hLE := hasLinEff EXT_STMT_FUEL h.stmts
          if lc == 0 && isL h.okTy && !hLE && ExtType.linSlots d.structs d.enums h.okTy == 1 then (extFreeSlotStep d st h true).map (0, h.name, ·)
          else if lc > 0 && !isL h.okTy && !hLE && (dedupList ((extAssignedVars EXT_STMT_FUEL h.stmts).filter (fullTainted.contains ·))).length <= lc then (extFreeSlotStep d st h false).map (1, h.name, ·)
          else if lc == 0 && !isL h.okTy && !hLE then (extFreeSlotStep d st h false).map (2, h.name, ·) else none)
        if ws.any Option.isNone then false else
          let cs := ws.filterMap id
          let allocs := cs.filterMap (fun (r, nm, x) => if r == 0 then some (nm, x) else none)
          let dests := cs.filterMap (fun (r, _, x) => if r == 1 then some x else none)
          let recls := cs.filterMap (fun (r, _, x) => if r == 2 then some x else none)
          let allocNames := allocs.map (·.1)
          match allocs with
          | [] => false
          | (_, (keys, isBit0, freeT, usedT)) :: restA =>
            let keyLineageOk (k0 : String × String) : Bool :=
              let reach := reachKeys (d.handlers.length + 1) [k0]
              let structsInChain := dedupList (reach.map (·.1))
              restA.all (fun (_, w) => w.1.contains k0) &&
              dests.all (fun w => w.1.any (reach.contains ·)) &&
              d.handlers.all (fun h =>
                if !extTypeMentionsStruct d.structs d.enums structsInChain EXT_TYPE_FUEL h.okTy then true
                else allocNames.contains h.name ||
                  (!hasLinEff EXT_STMT_FUEL h.stmts &&
                   (extTypestateEdges d h).any (fun (sK, dK) => reach.contains sK && reach.contains dK)))
            keys.any keyLineageOk &&
            freeT != usedT && restA.all (fun (_, (_, ib, f, u)) => ib == isBit0 && f == freeT && u == usedT) &&
            !dests.isEmpty && dests.all (fun (_, ib, dF, dT) => ib == isBit0 && dF == usedT && dT != usedT) &&
            (if isBit0 then recls.isEmpty else let dts := dests.map (·.2.2.2)
              recls.all (fun (_, ib, rF, rT) => !ib && rF != freeT && rF != usedT && dts.contains rF && rT == freeT)))
private def extHandlerConsumedFreeSlots (d : ExtMachineSpec) (freeSts : List String) (h : ExtHandlerDef) : List String :=
  let isL := ExtType.isLinearIn d.structs d.enums
  if freeSts.isEmpty || !isL h.okTy || h.params.any (fun p => isL p.ty) then []
  else freeSts.filter (fun st => (extFreeSlotStep d st h true).isSome)
/-- Only a globally checked allocation may increase a handler's exported capacity. -/
def extAllocationCredit (d : ExtMachineSpec) (h : ExtHandlerDef) : Nat :=
  (extHandlerConsumedFreeSlots d (extFreeSlotStates d (extMachineTaintedStates d)) h).length
private def extHandlerLinearOkWith (d : ExtMachineSpec) (tainted : List String)
    (derivedGroups : List (String × Nat) := []) (inCompose : Bool := false)
    (freeSts : List String := []) (h : ExtHandlerDef) : Bool :=
  let slots := ExtType.linSlots d.structs d.enums
  let (_, chkStmts, _, _, _, _) := extCheckLinearCore d.structs d.enums d.defs (some d.effects)
    (some [slots h.okTy]) (extMachineHasLin d) false inCompose
  let linLocs := h.params.filterMap (fun p => if ExtType.isLinearIn d.structs d.enums p.ty then some p.name else none)
  let linStates := d.states.filterMap (fun sd => if ExtType.isLinearIn d.structs d.enums sd.ty then some sd.name else none)
  let vt := h.params.map (fun p => (p.name, p.ty)) ++ d.states.map (fun s => (s.name, s.ty)) ++ d.params.map (fun p => (p.name, p.ty))
  let promo := if inCompose then [] else extHandlerConsumedFreeSlots d freeSts h
  extUnique (vt.map (·.1) ++ d.entropies.map (·.1)) &&
  (extAssignedVars EXT_STMT_FUEL h.stmts).all (fun nm => d.states.any (·.name == nm)) &&
  (chkStmts (mkExtLinCtx linLocs linStates tainted vt derivedGroups promo slots) h.stmts).isSome &&
  extSlotsOk d (extParamSlots d.structs d.enums h.params + promo.length) EXT_STMT_FUEL
    (slots h.okTy) h.stmts
/-- Core #3 linear resource well-formedness check for a single `ExtMachineSpec` handler `h`. -/
def extHandlerLinearOk (d : ExtMachineSpec) (h : ExtHandlerDef) : Bool :=
  let t := extMachineTaintedStates d
  let fs := extFreeSlotStates d t
  extMachinePreOk d t && extHandlerLinearOkWith d t [] false fs h
/-- Core #3 linear resource well-formedness check for a `ExtMachineSpec`. -/
def extMachineLinearOk (d : ExtMachineSpec) : Bool :=
  let t := extMachineTaintedStates d
  let fs := extFreeSlotStates d t
  extMachinePreOk d t && d.handlers.all (extHandlerLinearOkWith d t [] false fs)
theorem extMachineLinearOk.handler {d : ExtMachineSpec} (ok : extMachineLinearOk d = true)
    {h : ExtHandlerDef} (mem : h ∈ d.handlers) : extHandlerLinearOk d h = true := by
  simp only [extMachineLinearOk, extHandlerLinearOk, Bool.and_eq_true, List.all_eq_true] at ok ⊢
  exact ⟨ok.1, ok.2 h mem⟩
/-- Core #3 linear resource well-formedness check for a `ExtPureSpec`. -/
def extPureLinearOk (d : ExtPureSpec) : Bool :=
  let isL := ExtType.isLinearIn d.structs d.enums; let slots := ExtType.linSlots d.structs d.enums
  let (chkExpr, _, _, _, _, _) := extCheckLinearCore d.structs d.enums d.defs
  let linIns := d.inputs.filterMap (fun p => if isL p.ty then some (p.name, slots p.ty, p.ty) else none)
  let uIns := d.inputs.filterMap (fun p => if !isL p.ty then some p.name else none) ++ d.entropies.map (·.1) ++ d.params.map (·.name)
  let linOuts := d.outputs.filterMap (fun p => if isL p.ty then some (p.name, slots p.ty, p.ty) else none)
  let uOuts := d.outputs.filterMap (fun p => if !isL p.ty then some p.name else none)
  let vt := d.outputs.map (fun p => (p.name, p.ty)) ++ d.inputs.map (fun p => (p.name, p.ty)) ++ d.params.map (fun p => (p.name, p.ty))
  let ctx0 := mkExtLinCtx (linIns.map (·.1) ++ linOuts.map (·.1)) [] [] vt [] [] slots
  (linIns.map (·.2.1)).sum == (linOuts.map (·.2.1)).sum &&
  extUnique (vt.map (·.1) ++ d.entropies.map (·.1)) && d.params.all (fun p => !isL p.ty) &&
  extDefsLinearOk d.structs d.enums d.defs d.params (d.inputs.map (·.name) ++ d.outputs.map (·.name) ++ d.entropies.map (·.1)) &&
  d.requires.all (fun e => (chkExpr ctx0 e true 0).isSome && (linIns.isEmpty && linOuts.isEmpty || extNoFreeRefsE d.defs (d.outputs.map (·.name)) [] e)) &&
  d.ensures.all (fun e => (chkExpr ctx0 e true 0).isSome) && extDeclarativeLinearOk d.defs linIns uIns linOuts uOuts (d.requires ++ d.ensures)
/-- Core #3 linear resource well-formedness check for a `ExtStreamSpec`. -/
def extStreamLinearOk (d : ExtStreamSpec) : Bool :=
  let isL := ExtType.isLinearIn d.structs d.enums; let slots := ExtType.linSlots d.structs d.enums
  let linLocs := d.inputs.filterMap (fun p => if isL p.ty then some p.name else none)
  let linStates := d.states.filterMap (fun sd => if isL sd.ty then some sd.name else none)
  let linOuts := d.outputs.filterMap (fun p => if isL p.ty then some (p.name, slots p.ty, p.ty) else none)
  let uOuts := d.outputs.filterMap (fun p => if !isL p.ty then some p.name else none) ++ d.states.filterMap (fun sd => if !isL sd.ty then some sd.name else none)
  let uIns := d.inputs.filterMap (fun p => if !isL p.ty then some p.name else none) ++ d.entropies.map (·.1) ++ d.params.map (·.name)
  let tainted := extTaintedStatesFixpoint d.structs d.enums d.defs d.states [(d.inputs, (d.requires.map ExtStmt.req) ++ d.chunkStmts)] d.invariants
  let hasLin := !linLocs.isEmpty || !linOuts.isEmpty || !linStates.isEmpty || !tainted.isEmpty ||
    d.structs.any (fun sd => isL (.named sd.name)) || d.enums.any (fun ed => isL (.named ed.name)) || d.defs.any (fun dd => isL dd.retTy)
  let (chkExpr, chkStmts, _, _, _, addRT) := extCheckLinearCore d.structs d.enums d.defs none (some (d.outputs.map (fun o => slots o.ty))) hasLin true
  let vt0 := d.inputs.map (fun p => (p.name, p.ty)) ++ d.states.map (fun s => (s.name, s.ty)) ++ d.params.map (fun p => (p.name, p.ty))
  let rec splitLead : List ExtStmt → List ExtExpr × List ExtStmt | .req c :: r => let (qs, rem) := splitLead r; (c :: qs, rem) | ss => ([], ss)
  let rec splitEns : List ExtStmt → List ExtExpr × List ExtStmt | [] => ([], []) | .ens c :: r => let (es, is) := splitEns r; (c :: es, is) | s :: r => let (es, is) := splitEns r; (es, s :: is)
  let rec collectEdges (cv : List String) : Nat → List ExtStmt → Option (List (List String))
    | 0, _ => none | _ + 1, [] => some []
    | f + 1, s :: rs => match s with
      | .letBind nm v => (extFreeVars true EXT_EVAL_FUEL d.defs [] v).bind (fun fv => (collectEdges cv f rs).map ((nm :: (cv ++ fv)) :: ·))
      | .nextAssign lv v => (extLValFreeVars d.defs [] lv).bind (fun lf => (extFreeVars true EXT_EVAL_FUEL d.defs [] v).bind (fun fv => (collectEdges cv f rs).map ((lf ++ cv ++ fv) :: ·)))
      | .req e | .ens e => (extFreeVars true EXT_EVAL_FUEL d.defs [] e).bind (fun fv => (collectEdges cv f rs).map ((cv ++ fv) :: ·))
      | .ifElse c t e => (extFreeVars true EXT_EVAL_FUEL d.defs [] c).bind (fun cf => let cv' := dedupList (cv ++ cf)
          (collectEdges cv' f t).bind (fun et => (collectEdges cv' f e).bind (fun ee => (collectEdges cv f rs).map (et ++ ee ++ ·))))
      | _ => collectEdges cv f rs
  let (leadReqs, bodyStmts) := splitLead d.chunkStmts; let (topEns, impStmts) := splitEns bodyStmts
  let ctx0 := (d.requires ++ leadReqs).foldl addRT (mkExtLinCtx linLocs linStates tainted vt0 [] [] slots)
  let ctxEns := mkExtLinCtx (linLocs ++ linOuts.map (·.1)) linStates tainted (d.outputs.map (fun p => (p.name, p.ty)) ++ vt0) [] [] slots
  let outNames := d.outputs.map (·.name)
  (linStates.isEmpty || !impStmts.isEmpty) &&
  (extAssignedVars EXT_STMT_FUEL impStmts).all (fun nm => d.states.any (·.name == nm)) &&
  extUnique (vt0.map (·.1) ++ outNames ++ d.entropies.map (·.1)) && d.params.all (fun p => !isL p.ty) &&
  extDefsLinearOk d.structs d.enums d.defs d.params (d.states.map (·.name) ++ d.inputs.map (·.name) ++ outNames ++ d.entropies.map (·.1)) &&
  (!hasLin || d.invariants.all (fun e => (chkExpr {} e true 0).isSome)) &&
  (d.requires ++ leadReqs).all (fun e => (chkExpr ctx0 e true 0).isSome && (!hasLin || extNoFreeRefsE d.defs outNames [] e)) &&
  (d.ensures ++ topEns).all (fun e => (chkExpr ctxEns e true 0).isSome) && (!hasLin || extNoFreeRefsS d.defs outNames [] EXT_STMT_FUEL impStmts) &&
  match chkStmts ctx0 impStmts, (if hasLin then collectEdges [] EXT_STMT_FUEL impStmts else some []) with
  | some (hasCont, contConsumed), some extraEdges =>
    let inCaps := d.inputs.filterMap (fun p => if isL p.ty then some (p.name, if hasCont && contConsumed.contains p.name then 0 else slots p.ty, p.ty) else none)
    let zeroCaps := d.states.filterMap (fun sd => if isL sd.ty then some (sd.name, 0, sd.ty) else none) ++
      (tainted ++ contConsumed.filter (!linLocs.contains ·)).map (fun nm => (nm, 0, ExtType.u64))
    (!hasCont || (inCaps.map (·.2.1)).sum == (linOuts.map (·.2.1)).sum) &&
    extDeclarativeLinearOk d.defs (inCaps ++ zeroCaps) uIns linOuts uOuts (d.requires ++ leadReqs ++ d.ensures ++ topEns) extraEdges hasCont true
  | _, _ => false
/-- Core #3 linear resource well-formedness check for a `ExtRelateSpec`. -/
def extRelateLinearOk (d : ExtRelateSpec) : Bool :=
  let isL := ExtType.isLinearIn d.structs d.enums; let slots := ExtType.linSlots d.structs d.enums
  let (chkExpr, _, _, _, _, _) := extCheckLinearCore d.structs d.enums d.defs
  let lLin := isL d.lhs.ty; let rLin := isL d.rhs.ty
  let linL := if lLin then [(d.lhs.name, slots d.lhs.ty, d.lhs.ty)] else []; let linR := if rLin then [(d.rhs.name, slots d.rhs.ty, d.rhs.ty)] else []
  let uL := if lLin then [] else [d.lhs.name]; let uR := if rLin then [] else [d.rhs.name]
  let ctx0 := mkExtLinCtx (linL.map (·.1) ++ linR.map (·.1)) [] [] ([(d.rhs.name, d.rhs.ty), (d.lhs.name, d.lhs.ty)] ++ d.params.map (fun p => (p.name, p.ty))) [] [] slots
  let allPreds := d.requires ++ d.ensures; let pNms := d.params.map (·.name)
  extUnique (d.lhs.name :: d.rhs.name :: pNms) &&
  d.params.all (fun p => !isL p.ty) && extDefsLinearOk d.structs d.enums d.defs d.params [d.lhs.name, d.rhs.name] &&
  allPreds.all (fun e => (chkExpr ctx0 e true 0).isSome) &&
  extDeclarativeLinearOk d.defs linL (uL ++ pNms) linR uR allPreds [] true true &&
  extDeclarativeLinearOk d.defs linR (uR ++ pNms) linL uL allPreds [] true true

/-! ### Pure Specification Semantics (`extPureDomain`, `extPureEnsuresHolds`, `extPureSpecHolds`) -/
/-- Check that a value list matches a list of declared `ExtVarDecl`s in length and strict types. -/
def extDeclsMatchVals (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (decls : List ExtVarDecl) (vals : List ExtVal) : Prop :=
  decls.length = vals.length ∧
  ∀ (i : Nat) (hd : i < decls.length) (hv : i < vals.length),
    ExtVal.hasType structs enums (vals[i]'hv) (decls[i]'hd).ty
/-- Build evaluation environment for a `ExtPureSpec` given inputs, candidate outputs, and optional `EntropyTape`. -/
def extPureEnv (d : ExtPureSpec) (inputs outputs : List ExtVal)
    (tape : Option EntropyTape := none) (hooks : DomainHooks := {}) : ExtEnv :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let entBs := extEntropyBindings d.entropies tape
  let inBs := d.inputs.zipWith (fun decl v => (decl.name, v)) inputs
  let outBs := d.outputs.zipWith (fun decl v => (decl.name, v)) outputs
  { locals  := []
    vars    := outBs ++ inBs ++ entBs ++ paramBs
    oldVars := inBs ++ entBs ++ paramBs
    defs    := d.defs
    structs := d.structs
    enums   := d.enums
    hooks   := hooks }
/-- Admissible input domain for a `ExtPureSpec`. -/
def extPureDomain (d : ExtPureSpec) (inp : List ExtVal) (hooks : DomainHooks := {}) : Prop :=
  d.outputs ≠ [] ∧
  extParamsValid d.structs d.enums d.defs d.params hooks ∧
  extDeclsMatchVals d.structs d.enums d.inputs inp ∧
  ∀ req ∈ d.requires, evalExtPred (extPureEnv d inp [] none hooks) req
/-- Postcondition ensures relation for a `ExtPureSpec` (strict output typing + every `ensure`). -/
def extPureEnsuresHolds (d : ExtPureSpec) (inp out : List ExtVal)
    (tape : Option EntropyTape := none) (hooks : DomainHooks := {}) : Prop :=
  extDeclsMatchVals d.structs d.enums d.outputs out ∧
  ∀ ens ∈ d.ensures, evalExtPred (extPureEnv d inp out tape hooks) ens
/-- Full input-output validity relation for a `ExtPureSpec` including `TiePolicy`. -/
def extPureSpecHolds (d : ExtPureSpec) (inp out : List ExtVal)
    (tape : Option EntropyTape := none) (hooks : DomainHooks := {}) : Prop :=
  match d.tie with
  | .any => extPureEnsuresHolds d inp out tape hooks
  | .smallest =>
    extPureEnsuresHolds d inp out tape hooks ∧
    match out with
    | [v] => ∀ v' : ExtVal, extValOrd .lt v' v = .bool true → ¬ extPureEnsuresHolds d inp [v'] tape hooks
    | _   => False
  | .largest =>
    extPureEnsuresHolds d inp out tape hooks ∧
    match out with
    | [v] => ∀ v' : ExtVal, extValOrd .lt v v' = .bool true → ¬ extPureEnsuresHolds d inp [v'] tape hooks
    | _   => False
theorem extPureSpecHolds_implies_ensures {d : ExtPureSpec} {inp out : List ExtVal}
    {tape : Option EntropyTape} {hooks : DomainHooks}
    (h : extPureSpecHolds d inp out tape hooks) : extPureEnsuresHolds d inp out tape hooks := by
  unfold extPureSpecHolds at h
  cases htie : d.tie with
  | any => rw [htie] at h; exact h
  | smallest => rw [htie] at h; exact h.1
  | largest => rw [htie] at h; exact h.1
/-- Canonical input size `n` for cost/budget evaluation of a `ExtPureSpec`. -/
def extPureInputSize (d : ExtPureSpec) (inp : List ExtVal) : Nat :=
  let rec go : List ExtVarDecl → List ExtVal → Nat
    | [], _ => 1
    | _, [] => 1
    | decl :: restD, v :: restV =>
      match decl.ty.unwrapGraded, v with
      | .bytes _ _, .bytes bs => bs.length
      | .array _ _ _, .arr xs => xs.length
      | _, _                  => go restD restV
  go d.inputs inp

/-! ### Machine Specification Semantics (`extMachineInitState`, `extMachineDomain`, `ReachableFromInitExt`) -/
/-- Build state-only evaluation environment for checking machine invariants (with optional trace & entropy). -/
def extMachineStateEnv (d : ExtMachineSpec) (st : List ExtVal)
    (traceEffs : List ExtEffectEvent := [])
    (tape : Option EntropyTape := none)
    (crnRules : List ExtCrnRule := [])
    (hooks : DomainHooks := {}) : ExtEnv :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let entBs := extEntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  { locals       := []
    vars         := stBs ++ entBs ++ paramBs
    oldVars      := stBs ++ entBs ++ paramBs
    defs         := d.defs
    structs      := d.structs
    enums        := d.enums
    traceEffects := traceEffs
    crnRules     := crnRules
    hooks        := hooks }
/-- Check that `st` matches `d.states` in length and strict types. -/
def extStatesMatchVals (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (states : List ExtStateDecl) (st : List ExtVal) : Prop :=
  states.length = st.length ∧
  ∀ (i : Nat) (hs : i < states.length) (hv : i < st.length),
    ExtVal.hasType structs enums (st[i]'hv) (states[i]'hs).ty
/-- Construct the canonical initial state of a `ExtMachineSpec` from `ExtStateDecl.init` (falling back to `defaultExtVal` when `init = none`, fail-closed -> `none` on error). -/
def extMachineInitState (d : ExtMachineSpec) (hooks : DomainHooks := {}) : Option (List ExtVal) :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let env0 : ExtEnv :=
    { vars := paramBs, oldVars := paramBs, defs := d.defs,
      structs := d.structs, enums := d.enums, hooks := hooks }
  let rec go : List ExtStateDecl → Option (List ExtVal)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceExtValToType d.structs d.enums EXT_TYPE_FUEL (evalExtExpr EXT_EVAL_FUEL env0 e) sd.ty
        | none   => defaultExtVal d.structs d.enums EXT_TYPE_FUEL sd.ty
      if ExtVal.hasTypeBool d.structs d.enums EXT_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  go d.states
/-- Compute the post-crash reboot state of a `ExtMachineSpec` after a power loss: every `.durable` state field retains its persisted value from `st`, while every `.ephemeral` state field resets to its declared initializer / canonical default. -/
def extCrashResetState (d : ExtMachineSpec) (st : List ExtVal)
    (hooks : DomainHooks := {}) : Option (List ExtVal) :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let env0 : ExtEnv :=
    { vars := paramBs, oldVars := paramBs, defs := d.defs,
      structs := d.structs, enums := d.enums, hooks := hooks }
  let rec go : List ExtStateDecl → List ExtVal → Option (List ExtVal)
    | [], [] => some []
    | sd :: restD, v :: restV =>
      match sd.durability with
      | .durable => (go restD restV).map (v :: ·)
      | .ephemeral =>
        let resetVal := match sd.init with
          | some e => coerceExtValToType d.structs d.enums EXT_TYPE_FUEL (evalExtExpr EXT_EVAL_FUEL env0 e) sd.ty
          | none   => defaultExtVal d.structs d.enums EXT_TYPE_FUEL sd.ty
        if ExtVal.hasTypeBool d.structs d.enums EXT_TYPE_FUEL resetVal sd.ty then
          (go restD restV).map (resetVal :: ·)
        else none
    | _, _ => none
  go d.states st
/-- Trace-aware admissible state domain for a `ExtMachineSpec`: valid params, well-typed state fields, and every declared invariant holds with the actual cumulative `trace` (enforcing `happens_before`!). -/
def extMachineDomainTrace (d : ExtMachineSpec) (st : List ExtVal)
    (trace : List ExtEffectEvent) (hooks : DomainHooks := {}) : Prop :=
  extParamsValid d.structs d.enums d.defs d.params hooks ∧
  extStatesMatchVals d.structs d.enums d.states st ∧
  ∀ inv ∈ d.invariants, evalExtPred (extMachineStateEnv d st trace none [] hooks) inv
/-- Admissible state domain for a `ExtMachineSpec` (at empty prefix trace). -/
def extMachineDomain (d : ExtMachineSpec) (st : List ExtVal) (hooks : DomainHooks := {}) : Prop :=
  extMachineDomainTrace d st [] hooks
/-- Admissible arguments for command `cmd` on `ExtMachineSpec`: if `cmd` matches a handler `h`, `args` must strictly match `h.params`; if `cmd` is unknown, any `args` is allowed (and must atomically reject). -/
def extCmdArgsValid (d : ExtMachineSpec) (cmd : Word) (args : List ExtVal) : Prop :=
  match lookupExtHandler d.handlers cmd.toNat with
  | some h => extDeclsMatchVals d.structs d.enums h.params args
  | none   => True
/-- Expected reply `okTy` for command `cmd` (defaults to `.unit` on unknown commands). -/
def extCmdOkTy (d : ExtMachineSpec) (cmd : Word) : ExtType :=
  match lookupExtHandler d.handlers cmd.toNat with
  | some h => h.okTy
  | none   => .unit
/-- Initial handler execution environment placing handler parameters in lexical `locals` and mutable state + entropy + params in `vars`/`oldVars` (so `old(...)` never shadows args!). -/
def extHandlerEnv0 (d : ExtMachineSpec) (h : ExtHandlerDef) (st args : List ExtVal)
    (tape : Option EntropyTape := none) (crnRules : List ExtCrnRule := [])
    (hooks : DomainHooks := {}) : ExtEnv :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let entBs := extEntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let argBs := h.params.zipWith (fun p v => (p.name, v)) args
  { locals   := argBs
    vars     := stBs ++ entBs ++ paramBs
    oldVars  := stBs ++ entBs ++ paramBs
    defs     := d.defs
    structs  := d.structs
    enums    := d.enums
    crnRules := crnRules
    hooks    := hooks }
/-- Single-step transition validity relation for a `ExtMachineSpec`. Enforces Core #3 linear resource discipline (`extHandlerLinearOk`) and `persistBarrier` crash-safety over `.durable` vs `.ephemeral` state fields. -/
def denoteExtMachineValid (d : ExtMachineSpec) (st : List ExtVal) (cmd : Word)
    (args : List ExtVal) (out : ExtMachineOut)
    (tape : Option EntropyTape := none)
    (crnRules : List ExtCrnRule := [])
    (hooks : DomainHooks := {}) : Prop :=
  match lookupExtHandler d.handlers cmd.toNat with
  | none => out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
  | some h =>
    extHandlerLinearOk d h = true ∧
    let env0 := extHandlerEnv0 d h st args tape crnRules hooks
    ∃ res : ExtStmtResult,
      ExecExtStmts env0 h.stmts res ∧
      match res with
      | .ok env' repVal em _ pers =>
        let repCoerced := coerceExtValToType d.structs d.enums EXT_TYPE_FUEL repVal h.okTy
        out.status = 0#64 ∧
        out.reply = some repCoerced ∧
        ExtVal.hasType d.structs d.enums repCoerced h.okTy ∧
        extractExtStateVals d.structs d.enums d.states env'.vars = some out.postState ∧
        out.effects = em ∧
        (pers = true → ∃ crashSt, extCrashResetState d out.postState hooks = some crashSt ∧
          extMachineDomain d crashSt hooks)
      | .cont env' em _ pers =>
        out.status = 0#64 ∧
        out.reply = some .unit ∧
        ExtVal.hasType d.structs d.enums .unit h.okTy ∧
        extractExtStateVals d.structs d.enums d.states env'.vars = some out.postState ∧
        out.effects = em ∧
        (pers = true → ∃ crashSt, extCrashResetState d out.postState hooks = some crashSt ∧
          extMachineDomain d crashSt hooks)
      | .reject _ _ => out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
private theorem extSlotsOk_sound {d : ExtMachineSpec} {limit reply : Nat} {n : Nat}
    {env : ExtEnv} {em : List ExtEffectEvent} {dec : List ExtVal} {pers : Bool}
    {ss : List ExtStmt} {res : ExtStmtResult}
    (ok : extSlotsOk d limit n (reply + (em.map (fun e => extEffectSlots d e.name e.tag)).sum) ss = true)
    (run : ExecExtStmtsAux n env em dec pers ss res) :
    match (generalizing := false) res with
    | .reject .. => True
    | .ok _ _ es _ _ | .cont _ es _ _ => reply + (es.map (fun e => extEffectSlots d e.name e.tag)).sum ≤ limit := by
  induction n generalizing env em dec pers ss with
  | zero => cases run
  | succ n ih =>
    cases ss with
    | nil => simp only [ExecExtStmtsAux] at run; subst res; exact of_decide_eq_true ok
    | cons s ss =>
      cases s <;> simp only [ExecExtStmtsAux, extSlotsOk, Bool.and_eq_true] at run ok
      case req => rcases run with ⟨_, r⟩ | ⟨_, rfl⟩; exact ih ok r; trivial
      case ens => exact ih ok run.2
      case letBind => exact ih ok run.2
      case pick => rcases run with ⟨_, _, r⟩ | ⟨_, _, _, _, _, rfl⟩; exact ih ok r; trivial
      case nextAssign =>
        obtain ⟨_, r⟩ := run
        split at r
        · exact ih ok r
        · subst res; trivial
      case emitEff =>
        refine ih ?_ run.2
        simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.add_assoc] using ok
      case declassify _ wc _ =>
        cases wc with
        | none => exact ih ok run.2
        | some => rcases run with ⟨_, _, r⟩ | ⟨_, r⟩ <;> exact ih ok r
      case persistBarrier => exact ih ok run
      case ifElse => rcases run with ⟨_, r⟩ | ⟨_, r⟩; exact ih ok.1 r; exact ih ok.2 r
      case replyOk => obtain ⟨_, rfl⟩ := run; exact of_decide_eq_true ok
      case replyReject => subst res; trivial

/-- Every accepting machine transition, including fall-through, exports at most its
    input slot capacity plus explicitly recognized free-slot allocations. Linear state
    is not extra credit: its declared capacity is the same before and after the step. -/
theorem denoteExtMachineValid_slot_bound {d : ExtMachineSpec} {h : ExtHandlerDef}
    {st args : List ExtVal} {cmd : Word} {out : ExtMachineOut} {tape : Option EntropyTape}
    {rules : List ExtCrnRule} {hooks : DomainHooks} (dispatch : lookupExtHandler d.handlers cmd.toNat = some h)
    (valid : denoteExtMachineValid d st cmd args out tape rules hooks) (accept : out.status = 0#64) :
    ExtType.linSlots d.structs d.enums h.okTy + (out.effects.map (fun e => extEffectSlots d e.name e.tag)).sum ≤
      extParamSlots d.structs d.enums h.params + extAllocationCredit d h := by
  unfold denoteExtMachineValid at valid
  rw [dispatch] at valid
  obtain ⟨lin, res, run, post⟩ := valid
  simp only [extHandlerLinearOk, extHandlerLinearOkWith, Bool.and_eq_true] at lin
  have ok := lin.2.2
  have bound := extSlotsOk_sound (reply := ExtType.linSlots d.structs d.enums h.okTy) ok run
  cases res with
  | reject => exact absurd (accept.symm.trans post.1) (by decide)
  | ok | cont => rw [post.2.2.2.2.1]; exact bound

/-- Witness that handler `h` rejects at an explicit guard (`.req`, `.pick`, or `.replyReject`), NOT merely via out-of-bounds `.nextAssign` failure. -/
def denoteExtMachineRejectViaGuard (d : ExtMachineSpec) (st : List ExtVal) (h : ExtHandlerDef)
    (args : List ExtVal) (tape : Option EntropyTape := none)
    (hooks : DomainHooks := {}) : Prop :=
  ∃ dec, ExecExtStmts (extHandlerEnv0 d h st args tape [] hooks) h.stmts (.reject dec true)
/-- Inductive reachability from `extMachineInitState d` via valid accepting transitions whose intermediate states all satisfy `extMachineDomain d` (aligned with `d.entropies`). -/
inductive ReachableFromInitExt (d : ExtMachineSpec) :
    List ExtVal → (hooks : DomainHooks := {}) → Prop where
  | init {st0 : List ExtVal} {hooks : DomainHooks}
      (hinit : extMachineInitState d hooks = some st0)
      (hdom : extMachineDomain d st0 hooks) :
      ReachableFromInitExt d st0 hooks
  | step {st st' : List ExtVal} {cmd : Word} {args : List ExtVal} {out : ExtMachineOut}
      {tape : Option EntropyTape} {hooks : DomainHooks}
      (htape : d.entropies.isEmpty = tape.isNone)
      (hreach : ReachableFromInitExt d st hooks)
      (hargs : extCmdArgsValid d cmd args)
      (hval : denoteExtMachineValid d st cmd args out tape [] hooks)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : extMachineDomain d st' hooks) :
      ReachableFromInitExt d st' hooks
/-- Trace-carrying inductive reachability from `extMachineInitState d`, accumulating emitted `ExtEffectEvent`s across multi-step executions so `happens_before(...)` invariants are genuinely enforced across both single-step and multi-step traces! -/
inductive ReachableTraceFromInitExt (d : ExtMachineSpec) :
    List ExtVal → List ExtEffectEvent → (hooks : DomainHooks := {}) → Prop where
  | init {st0 : List ExtVal} {hooks : DomainHooks}
      (hinit : extMachineInitState d hooks = some st0)
      (hdom : extMachineDomainTrace d st0 [] hooks) :
      ReachableTraceFromInitExt d st0 [] hooks
  | step {st st' : List ExtVal} {tr : List ExtEffectEvent}
      {cmd : Word} {args : List ExtVal} {out : ExtMachineOut}
      {tape : Option EntropyTape} {hooks : DomainHooks}
      (htape : d.entropies.isEmpty = tape.isNone)
      (hreach : ReachableTraceFromInitExt d st tr hooks)
      (hargs : extCmdArgsValid d cmd args)
      (hval : denoteExtMachineValid d st cmd args out tape [] hooks)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : extMachineDomainTrace d st' (tr ++ out.effects) hooks) :
      ReachableTraceFromInitExt d st' (tr ++ out.effects) hooks
/-- Every state reachable via `ReachableFromInitExt` satisfies `extMachineDomain d`. -/
theorem reachableFromInitExt_domain {d : ExtMachineSpec} {st : List ExtVal} {hooks : DomainHooks}
    (h : ReachableFromInitExt d st hooks) : extMachineDomain d st hooks := by
  cases h with
  | init _ hdom => exact hdom
  | step _ _ _ _ _ _ hdom' => exact hdom'
/-- Canonical encoded state size parameter for `ExtMachineSpec`. -/
def extMachineStateSize (d : ExtMachineSpec) : Nat :=
  max 1 (d.states.map (fun sd => extTypeWordWidth d.structs d.enums EXT_TYPE_FUEL sd.ty)).sum
/-- Exact encoded word width of a `ExtMachineSpec` state vector (for self-stabilization). -/
def extMachineStateWordLen (d : ExtMachineSpec) : Nat :=
  (d.states.map (fun sd => extTypeWordWidth d.structs d.enums EXT_TYPE_FUEL sd.ty)).sum
/-- Read raw output state words in `d.states` declaration order from disjoint `PUBLIC_OUT_BASE` / `SECRET_STATE_BASE`. -/
def readExtMachineRegionOutWords (d : ExtMachineSpec) (m : Word → BitVec 8) : List Word :=
  let rec go : List ExtStateDecl → Nat → Nat → List Word
    | [], _, _ => []
    | sd :: rest, po, so =>
      let n := extTypeWordWidth d.structs d.enums EXT_TYPE_FUEL sd.ty
      if sd.ty.isSecretIn d.structs d.enums then
        readOutWordsAt (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * so)) m n ++ go rest po (so + n)
      else
        readOutWordsAt (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * po)) m n ++ go rest (po + n) so
  go d.states 0 0

/-! ### Secrecy, Declassification, Hyperproperties, Self-Stabilization, & Extern Ports -/
/-- Returns `true` iff a `ExtMachineSpec` declares ANY top-level or nested secret state field, handler parameter, OR handler reply type (`h.okTy`). -/
def extMachineHasSecret (d : ExtMachineSpec) : Bool :=
  d.states.any (fun s => ExtType.isSecretIn d.structs d.enums s.ty) ||
  d.handlers.any (fun h =>
    h.params.any (fun p => ExtType.isSecretIn d.structs d.enums p.ty) ||
    ExtType.isSecretIn d.structs d.enums h.okTy)
/-- Returns `true` iff a `ExtPureSpec` declares ANY top-level or nested secret input or output. -/
def extPureHasSecret (d : ExtPureSpec) : Bool :=
  d.inputs.any (fun p => ExtType.isSecretIn d.structs d.enums p.ty) ||
  d.outputs.any (fun p => ExtType.isSecretIn d.structs d.enums p.ty)
/-- Returns `true` iff a `ExtStreamSpec` declares ANY top-level or nested secret state, input, or output. -/
def extStreamHasSecret (d : ExtStreamSpec) : Bool :=
  d.states.any (fun s => ExtType.isSecretIn d.structs d.enums s.ty) ||
  d.inputs.any (fun p => ExtType.isSecretIn d.structs d.enums p.ty) ||
  d.outputs.any (fun p => ExtType.isSecretIn d.structs d.enums p.ty)
/-- Call input bundle for a `ExtMachineSpec`. -/
structure ExtMachineCall where
  st   : List ExtVal
  cmd  : Word
  args : List ExtVal
  deriving Repr
/-- Deep value-level public projection: recursively scrubs ALL top-level and nested `.sec` fields, array elements, map entries, option/result payloads, and enum variant arguments to canonical sentinel `.unit` while preserving every public subfield/element intact! -/
def projectPublicValAux (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    Nat → ExtType → ExtVal → ExtVal
  | 0, _, _ => .unit
  | _ + 1, .graded _ .sec _, _ => .unit
  | fuel + 1, .graded _ .pub inner, v => projectPublicValAux structs enums fuel inner v
  | fuel + 1, .array elem _ _, .arr xs => .arr (xs.map (projectPublicValAux structs enums fuel elem))
  | fuel + 1, .map keyTy valTy, .map es =>
    .map (es.map (fun p =>
      let k' := if ExtType.isSecretAux structs enums fuel keyTy then 0#64 else p.1
      (k', projectPublicValAux structs enums fuel valTy p.2)))
  | fuel + 1, .set elem, .arr xs => .arr (xs.map (projectPublicValAux structs enums fuel elem))
  | fuel + 1, .option inner, .enumVal "Option" "Some" [x] =>
    .enumVal "Option" "Some" [projectPublicValAux structs enums fuel inner x]
  | fuel + 1, .result okTy _, .enumVal "Result" "Ok" [x] =>
    .enumVal "Result" "Ok" [projectPublicValAux structs enums fuel okTy x]
  | fuel + 1, .result _ errTy, .enumVal "Result" "Err" [e] =>
    .enumVal "Result" "Err" [projectPublicValAux structs enums fuel errTy e]
  | fuel + 1, .dist inner, .arr xs => .arr (xs.map (projectPublicValAux structs enums fuel inner))
  | fuel + 1, .bag inner, v | fuel + 1, .chan inner, v =>
    if ExtType.isSecretAux structs enums fuel inner then .unit else v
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
      | some (_, argTys) => .enumVal ename vname (argTys.zipWith (projectPublicValAux structs enums fuel) args)
      | none => .enumVal ename vname args
    | none => .enumVal ename vname args
  | _ + 1, _, v => v
/-- Top-level deep public value projection at `EXT_TYPE_FUEL`. -/
def projectPublicVal (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (ty : ExtType) (v : ExtVal) : ExtVal :=
  projectPublicValAux structs enums EXT_TYPE_FUEL ty v
/-- Project a state vector to its public observation: drops every state field containing any `.sec` component (aligned with `extMachinePublicStates` / `PUBLIC_OUT_BASE`) and projects remaining values via `projectPublicVal`. -/
def projectPublicState (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (states : List ExtStateDecl) (st : List ExtVal) : List ExtVal :=
  (states.zip st).filterMap (fun p =>
    if p.1.ty.isSecretIn structs enums then none
    else some (projectPublicVal structs enums p.1.ty p.2))
/-- Project a list of typed values to its public observation: drops outermost-secret decls and recursively scrubs nested secret fields/elements via `projectPublicVal`. -/
def projectPublicDecls (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (decls : List ExtVarDecl) (vals : List ExtVal) : List ExtVal :=
  (decls.zip vals).filterMap (fun p =>
    if p.1.ty.isOutermostSecret then none
    else some (projectPublicVal structs enums p.1.ty p.2))
/-- Public input equivalence for a `ExtMachineSpec` (using deep recursive `projectPublicVal`). -/
def extMachinePublicEq (d : ExtMachineSpec) (c1 c2 : ExtMachineCall)
    (hooks : DomainHooks := {}) : Prop :=
  extMachineDomain d c1.st hooks ∧
  extMachineDomain d c2.st hooks ∧
  extCmdArgsValid d c1.cmd c1.args ∧
  extCmdArgsValid d c2.cmd c2.args ∧
  c1.cmd = c2.cmd ∧
  projectPublicState d.structs d.enums d.states c1.st =
    projectPublicState d.structs d.enums d.states c2.st ∧
  match lookupExtHandler d.handlers c1.cmd.toNat with
  | some h =>
    projectPublicDecls d.structs d.enums h.params c1.args =
      projectPublicDecls d.structs d.enums h.params c2.args
  | none   => True
/-- Collect the deterministic `(toPrincipal, value)` items released by `.declassify` statements, handling `.pick` binding and lexical `locals` properly. -/
def evalExtDeclassifiedAux : Nat → ExtEnv → List ExtStmt → List (Option String × ExtVal)
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, env, stmt :: rest =>
    match stmt with
    | .req cond =>
      match evalExtExpr EXT_EVAL_FUEL env cond with
      | .bool true => evalExtDeclassifiedAux fuel env rest
      | _          => []
    | .letBind name val =>
      match evalExtExpr EXT_EVAL_FUEL env val with
      | .err => []
      | v    => evalExtDeclassifiedAux fuel (env.bind name v) rest
    | .pick varName lo hi pred tie =>
      match extValToNat? (evalExtExpr EXT_EVAL_FUEL env lo),
            extValToNat? (evalExtExpr EXT_EVAL_FUEL env hi) with
      | some l, some h =>
        let cands := (List.range (h - l)).filterMap (fun off =>
          let k := l + off
          match evalExtExpr EXT_EVAL_FUEL (env.bind varName (.u64 (BitVec.ofNat 64 k))) pred with
          | .bool true => some k
          | _          => none)
        let chosen? := match tie with
          | .largest => cands.getLast?
          | _        => cands.head?
        match chosen? with
        | some k => evalExtDeclassifiedAux fuel (env.bind varName (.u64 (BitVec.ofNat 64 k))) rest
        | none   => []
      | _, _ => []
    | .nextAssign target val =>
      match applyExtLValueUpdate env target (evalExtExpr EXT_EVAL_FUEL env val) with
      | some vars' => evalExtDeclassifiedAux fuel { env with vars := vars' } rest
      | none       => []
    | .declassify expr whenCond toP =>
      let released := match whenCond with
        | none =>
          match evalExtExpr EXT_EVAL_FUEL env expr with
          | .err => []
          | v    => [(toP, v)]
        | some wc =>
          match evalExtExpr EXT_EVAL_FUEL env wc with
          | .bool true =>
            match evalExtExpr EXT_EVAL_FUEL env expr with
            | .err => []
            | v    => [(toP, v)]
          | _ => []
      released ++ evalExtDeclassifiedAux fuel env rest
    | .ifElse cond t e =>
      match evalExtExpr EXT_EVAL_FUEL env cond with
      | .bool true  => evalExtDeclassifiedAux fuel env (t ++ rest)
      | .bool false => evalExtDeclassifiedAux fuel env (e ++ rest)
      | _           => []
    | .replyOk _ | .replyReject => []
    | _ => evalExtDeclassifiedAux fuel env rest
/-- Declassification projection for a `ExtMachineCall` (preserving target `toPrincipal` and entropy). -/
def extMachineDeclassify (d : ExtMachineSpec) (c : ExtMachineCall)
    (tape : Option EntropyTape := none) (hooks : DomainHooks := {}) : List (Option String × ExtVal) :=
  match lookupExtHandler d.handlers c.cmd.toNat with
  | none => []
  | some h => evalExtDeclassifiedAux EXT_STMT_FUEL (extHandlerEnv0 d h c.st c.args tape [] hooks) h.stmts
/-- Public output extractor for a halted RV64IM machine state at handler reply type `okTy`: - When `extMachineHasSecretState d = true`, reads strictly from `PUBLIC_OUT_BASE` (`0x4001c000`, NEVER touching `SECRET_STATE_BASE`), proving `PUBLIC_OUT_BASE` secret-free modulo explicit `declassify` via `DeclassifyingNI` - Otherwise decodes from `OUT_BASE` and scrubs secret components via `projectPublicState` / `projectPublicVal` - Extracts status (`x10`), effect count (`x12`), and bounded emitted `EffectRecord`s. -/
def extMachineExtractPub (d : ExtMachineSpec) (okTy : ExtType) (s' : MachineState) :
    U64 × Option ExtVal × U64 × Option (List ExtVal) × List EffectRecord :=
  let status := s'.getReg .x10
  let effCnt := (s'.getReg .x12).toNat
  let hasSec := extMachineHasSecretState d
  let outBase := if hasSec then PUBLIC_OUT_BASE else OUT_BASE
  let outMax := if hasSec then EXT_PUBLIC_OUT_MAX_WORDS else EXT_OUT_MAX_WORDS
  let stDecls := if hasSec then extMachinePublicStates d else d.states
  let stDecoded := decodeExtStateFromMem d.structs d.enums stDecls outBase s'.mem outMax
  let pubPost := stDecoded.map (fun p => projectPublicState d.structs d.enums stDecls p.1)
  let pubRep :=
    if status == 0#64 then
      match stDecoded with
      | none => none
      | some (_, nextOff) =>
        let rawRep :=
          if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy then
            (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
          else
            (decodeExtValFromMemAux d.structs d.enums outBase s'.mem outMax
              EXT_TYPE_FUEL okTy nextOff).map Prod.fst
        rawRep.map (projectPublicVal d.structs d.enums okTy)
    else none
  let effs := if effCnt ≤ MAX_EFFECTS then readEffects s'.mem effCnt else []
  (status, pubRep, s'.getReg .x12, pubPost, effs)
/-- Encode an RV64IM `ObsEvent` trace's PC sequence as a `ExtVal.arr` for `hyperField _ "branch_trace"`. -/
def obsBranchTraceVal (tr : List ObsEvent) : ExtVal :=
  .arr (tr.map (fun ev => .u64 ev.pc))
/-- Encode an RV64IM `ObsEvent` trace's memory-address sequence as a `ExtVal.arr` for `hyperField _ "mem_trace"`. -/
def obsMemTraceVal (tr : List ObsEvent) : ExtVal :=
  .arr (tr.map (fun ev => match ev.memAddr with
    | some a => .u64 a
    | none   => .u64 0#64))
/-- Encode an RV64IM `ObsEvent` trace's 64-byte cache-line sequence for `hyperField _ "cache_line_trace"`. -/
def obsCacheLineTraceVal (tr : List ObsEvent) : ExtVal :=
  .arr (tr.map (fun ev => match ev.memAddr with
    | some a => .u64 (a >>> 6)
    | none   => .u64 0#64))
/-- Encode an RV64IM `CostVec` as a `ExtVal.arr` for `hyperField _ "cost"` / `"cost_vec"`. -/
def costVecVal (c : CostVec) : ExtVal :=
  .arr [.u64 (BitVec.ofNat 64 c.alu), .u64 (BitVec.ofNat 64 c.mem),
        .u64 (BitVec.ofNat 64 c.branch), .u64 (BitVec.ofNat 64 c.mulDiv)]
/-- Build `runVar.*` bindings AND the structured `runVar` binding (`__HyperRun`) for evaluating 2-run `ExtHyperClause`s (including `constant_time(run1, run2)`, `exogenous`, `public_state`, `speculative_pc_trace`, and `cache_line_trace`). -/
def extHyperRunBindings (runVar : String) (pubIn declassified pubOut : List ExtVal)
    (namedFields : List (String × ExtVal)) (tr : List ObsEvent) (cost : CostVec)
    (pubState : List ExtVal := []) (exogenous : ExtVal := .arr []) :
    List (String × ExtVal) :=
  let pref := runVar ++ "."
  let coreFields : List (String × ExtVal) :=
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
/-- Helper: evaluate a single 2-run machine hyperclause over two halted runs at exact tapes `t1, t2` and arbitrary Zkr hardware entropy tapes `(hwEnt1, hwOpst1)` and `(hwEnt2, hwOpst2)`. -/
private def extMachineHyperClauseHolds (d : ExtMachineSpec) (words : List InstWord)
    (hc : ExtHyperClause) (t1 t2 : Option EntropyTape) (hooks : DomainHooks := {}) : Prop :=
  ∀ (hwEnt1 hwEnt2 : Nat → Word) (hwOpst1 hwOpst2 : Nat → SeedOpst)
    (c1 c2 : ExtMachineCall) (steps1 steps2 : Nat)
    (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
    extMachineDomain d c1.st hooks →
    extMachineDomain d c2.st hooks →
    extCmdArgsValid d c1.cmd c1.args →
    extCmdArgsValid d c2.cmd c2.args →
    stepNWithObs steps1 (initExtMachineState d words c1.st c1.cmd c1.args t1 hwEnt1 hwOpst1) = some (s1', tr1) →
    stepNWithObs steps2 (initExtMachineState d words c2.st c2.cmd c2.args t2 hwEnt2 hwOpst2) = some (s2', tr2) →
    s1'.pc = HALT_ADDR →
    s2'.pc = HALT_ADDR →
    let pubSt1 := projectPublicState d.structs d.enums d.states c1.st
    let pubSt2 := projectPublicState d.structs d.enums d.states c2.st
    let pubIn1 := .u64 c1.cmd :: pubSt1 ++
      ((lookupExtHandler d.handlers c1.cmd.toNat).map
        (fun h => projectPublicDecls d.structs d.enums h.params c1.args)).getD []
    let pubIn2 := .u64 c2.cmd :: pubSt2 ++
      ((lookupExtHandler d.handlers c2.cmd.toNat).map
        (fun h => projectPublicDecls d.structs d.enums h.params c2.args)).getD []
    let ext1 := extMachineExtractPub d (extCmdOkTy d c1.cmd) s1'
    let ext2 := extMachineExtractPub d (extCmdOkTy d c2.cmd) s2'
    let pubOut1 := [.u64 ext1.1, ext1.2.1.getD .unit, .u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
    let pubOut2 := [.u64 ext2.1, ext2.2.1.getD .unit, .u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
    let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st ++
                  extEntropyBindings d.entropies t1
    let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st ++
                  extEntropyBindings d.entropies t2
    let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
    let envH : ExtEnv :=
      { vars    := extHyperRunBindings hc.run1 pubIn1 ((extMachineDeclassify d c1 t1 hooks).map Prod.snd)
                     pubOut1 named1 tr1 s1'.cost pubSt1 (extEntropyExogenousVal d.entropies t1) ++
                   extHyperRunBindings hc.run2 pubIn2 ((extMachineDeclassify d c2 t2 hooks).map Prod.snd)
                     pubOut2 named2 tr2 s2'.cost pubSt2 (extEntropyExogenousVal d.entropies t2) ++
                   paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums
        hooks   := hooks }
    evalExtPred envH hc.body
/-- Additive 2-run secrecy/declassification/hyperproperty obligation for `ExtMachineSpec`: - Universally quantifies over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)` (closing C-1); - Quantifies over `tape : EntropyTape` matching the EXACT `if d.entropies.isEmpty then none else some tape` path used in functional correctness (eliminating the `x18 = 0` vs `x18 = ENTROPY_BASE` 1-instruction bypass!). - Enforces trace-level `DeclassifyingNI` over `stepNWithObs` (with deep public projection & reply decoding) whenever the machine declares ANY top-level/nested `secret` type OR any `hyper` clause. - Evaluates EVERY `hc ∈ d.hypers` across all pairs of halted `stepNWithObs` runs! -/
def extMachineHyperObligation (d : ExtMachineSpec) (words : List InstWord)
    (hooks : DomainHooks := {}) : Prop :=
  (if d.hypers.isEmpty && !extMachineHasSecret d then True
   else if d.entropies.isEmpty then
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (cmd : Word),
       DeclassifyingNI
         (fun c1 c2 => c1.cmd = cmd ∧ extMachinePublicEq d c1 c2 hooks)
         (fun c => extMachineDeclassify d c none hooks)
         (Rv64RunOutcome
           (fun c => initExtMachineState d words c.st c.cmd c.args none hwEnt hwOpst)
           HALT_ADDR
           (extMachineExtractPub d (extCmdOkTy d cmd)))
   else
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (tape : EntropyTape) (cmd : Word),
       DeclassifyingNI
         (fun c1 c2 => c1.cmd = cmd ∧ extMachinePublicEq d c1 c2 hooks)
         (fun c => extMachineDeclassify d c (some tape) hooks)
         (Rv64RunOutcome
           (fun c => initExtMachineState d words c.st c.cmd c.args (some tape) hwEnt hwOpst)
           HALT_ADDR
           (extMachineExtractPub d (extCmdOkTy d cmd)))) ∧
  ∀ hc ∈ d.hypers,
    if d.entropies.isEmpty then
      extMachineHyperClauseHolds d words hc none none hooks
    else
      ∀ tape1 tape2 : EntropyTape,
        extMachineHyperClauseHolds d words hc (some tape1) (some tape2) hooks
/-- Helper: evaluate a single 2-run pure hyperclause over two halted runs at exact tapes `t1, t2` and arbitrary Zkr hardware entropy tapes `(hwEnt1, hwOpst1)` and `(hwEnt2, hwOpst2)`. -/
private def extPureHyperClauseHolds (d : ExtPureSpec) (words : List InstWord)
    (hc : ExtHyperClause) (t1 t2 : Option EntropyTape) (hooks : DomainHooks := {}) : Prop :=
  ∀ (hwEnt1 hwEnt2 : Nat → Word) (hwOpst1 hwOpst2 : Nat → SeedOpst)
    (in1 in2 : List ExtVal) (steps1 steps2 : Nat)
    (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List ExtVal),
    extPureDomain d in1 hooks →
    extPureDomain d in2 hooks →
    stepNWithObs steps1 (initExtPureState d words in1 t1 hwEnt1 hwOpst1) = some (s1', tr1) →
    stepNWithObs steps2 (initExtPureState d words in2 t2 hwEnt2 hwOpst2) = some (s2', tr2) →
    s1'.pc = HALT_ADDR →
    s2'.pc = HALT_ADDR →
    decodeExtPureOut d s1' = some out1 →
    decodeExtPureOut d s2' = some out2 →
    let named1 := d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                  extEntropyBindings d.entropies t1
    let named2 := d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                  extEntropyBindings d.entropies t2
    let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
    let envH : ExtEnv :=
      { vars    := extHyperRunBindings hc.run1 (projectPublicDecls d.structs d.enums d.inputs in1) []
                     (projectPublicDecls d.structs d.enums d.outputs out1) named1 tr1 s1'.cost
                     [] (extEntropyExogenousVal d.entropies t1) ++
                   extHyperRunBindings hc.run2 (projectPublicDecls d.structs d.enums d.inputs in2) []
                     (projectPublicDecls d.structs d.enums d.outputs out2) named2 tr2 s2'.cost
                     [] (extEntropyExogenousVal d.entropies t2) ++
                   paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums
        hooks   := hooks }
    evalExtPred envH hc.body
/-- Additive 2-run secrecy/hyperproperty obligation for `ExtPureSpec`, strictly aligned on `tape := if d.entropies.isEmpty then none else some tape` with functional correctness and universally quantified over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def extPureHyperObligation (d : ExtPureSpec) (words : List InstWord)
    (hooks : DomainHooks := {}) : Prop :=
  (if !extPureHasSecret d then True
   else if d.entropies.isEmpty then
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
       ConstantTimeNI
         (fun in1 in2 =>
           extPureDomain d in1 hooks ∧ extPureDomain d in2 hooks ∧
           projectPublicDecls d.structs d.enums d.inputs in1 =
             projectPublicDecls d.structs d.enums d.inputs in2)
         (Rv64RunOutcome
           (fun inp => initExtPureState d words inp none hwEnt hwOpst)
           HALT_ADDR
           (fun s' => (decodeExtPureOut d s').map (projectPublicDecls d.structs d.enums d.outputs)))
   else
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (tape : EntropyTape),
       ConstantTimeNI
         (fun in1 in2 =>
           extPureDomain d in1 hooks ∧ extPureDomain d in2 hooks ∧
           projectPublicDecls d.structs d.enums d.inputs in1 =
             projectPublicDecls d.structs d.enums d.inputs in2)
         (Rv64RunOutcome
           (fun inp => initExtPureState d words inp (some tape) hwEnt hwOpst)
           HALT_ADDR
           (fun s' => (decodeExtPureOut d s').map (projectPublicDecls d.structs d.enums d.outputs)))) ∧
  ∀ hc ∈ d.hypers,
    if d.entropies.isEmpty then
      extPureHyperClauseHolds d words hc none none hooks
    else
      ∀ tape1 tape2 : EntropyTape,
        extPureHyperClauseHolds d words hc (some tape1) (some tape2) hooks
/-- Initial raw RV64IM state for self-stabilization recovery steps (`ramEnd := EXT_RAM_END`, explicit Zkr hardware entropy tapes, and `ENTROPY_BASE` overlay when `d.entropies ≠ []`). -/
def initExtRecoverState (d : ExtMachineSpec) (words : List InstWord) (ws : List Word)
    (recoverCmd : Word) (tape : Option EntropyTape := none)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let baseSt := { initMachineState words ws recoverCmd 0#64 0#64 0#64 hwEnt hwOpst with
                  ramEnd := EXT_RAM_END }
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
/-- Additive self-stabilization (`recover within K steps`) obligation for `ExtMachineSpec`: - ALWAYS requires `∃ h ∈ d.handlers, recoverCmd = BitVec.ofNat 64 h.cmdId` (even when `viaHandler = none`), eliminating arbitrary backdoor `recoverCmd` commands! - Supports variable-length states via prefix decoding with canonical zero-padded remainder. - Grounded directly in `WrelaCore.Core.RelationsAndOwnership.SelfStabilizing` and RV64IM `stepN`, universally quantified over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
def extMachineRecoverObligation (d : ExtMachineSpec) (words : List InstWord) (cb : CostBound)
    (hooks : DomainHooks := {}) : Prop :=
  ∀ rc ∈ d.recovers,
    ∃ (recoverCmd : Word) (stepFn : List Word → List Word),
      (match rc.viaHandler with
       | some hName => ∃ h ∈ d.handlers, h.name = hName ∧ recoverCmd = BitVec.ofNat 64 h.cmdId
       | none       => ∃ h ∈ d.handlers, recoverCmd = BitVec.ofNat 64 h.cmdId) ∧
      WrelaCore.Core.RelationsAndOwnership.SelfStabilizing rc.steps
        (fun ws => ws.length = extMachineStateWordLen d →
          ∃ st rem,
            decodeExtState d.structs d.enums d.states ws = some (st, rem) ∧
            rem.all (· == 0#64) = true ∧
            extMachineDomain d st hooks)
        stepFn ∧
      (∀ ws : List Word, ws.length = extMachineStateWordLen d →
        (stepFn ws).length = extMachineStateWordLen d) ∧
      ∀ (ws : List Word) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
        ws.length = extMachineStateWordLen d →
        if d.entropies.isEmpty then
          ∃ steps s',
            stepN steps (initExtRecoverState d words ws recoverCmd none hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (extMachineStateSize d)) ∧
            (if extMachineHasSecretState d then readExtMachineRegionOutWords d s'.mem else readOutWords s'.mem (extMachineStateWordLen d)) = stepFn ws
        else
          ∀ tape : EntropyTape,
            ∃ steps s',
              stepN steps (initExtRecoverState d words ws recoverCmd (some tape) hwEnt hwOpst) = some s' ∧
              s'.pc = HALT_ADDR ∧
              s'.cost.le (cb.eval (extMachineStateSize d)) ∧
              (if extMachineHasSecretState d then readExtMachineRegionOutWords d s'.mem else readOutWords s'.mem (extMachineStateWordLen d)) = stepFn ws
/-- Predicate determining when an external port `ep` is triggered by a machine transition: handles outbound `ep.effects`, inbound `ep.events` (both exact name and `on_<event>`), and machine-level `assume` ports (`effects = [] ∧ events = [] ∧ assumptions ≠ []`). -/
def extExternPortTriggered (d : ExtMachineSpec) (ep : ExtExternPort) (cmd : Word)
    (out : ExtMachineOut) : Prop :=
  if ep.effects.isEmpty && ep.events.isEmpty then
    out.status = 0#64
  else
    (∃ eff ∈ out.effects, eff.name ∈ ep.effects) ∨
    (∃ h, lookupExtHandler d.handlers cmd.toNat = some h ∧
      (h.name ∈ ep.events ∨ ep.events.any (fun ev => h.name == "on_" ++ ev)))
/-- Additive external service port obligation (`externPorts`) enforcing assumption satisfaction, post-state domain preservation, and redelivery safety/idempotence on every port effect, event, or machine-level assumption clause (aligned with `d.entropies`). -/
def extMachineExternObligation (d : ExtMachineSpec) (hooks : DomainHooks := {}) : Prop :=
  ∀ ep ∈ d.externPorts,
    (ep.effects ≠ [] ∨ ep.events ≠ [] ∨ ep.assumptions ≠ []) ∧
    if d.entropies.isEmpty then
      ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal) (out : ExtMachineOut),
        extMachineDomain d st hooks →
        extCmdArgsValid d cmd args →
        denoteExtMachineValid d st cmd args out none [] hooks →
        extExternPortTriggered d ep cmd out →
        extMachineDomain d out.postState hooks ∧
        (∀ p ∈ ep.assumptions, evalExtPred (extMachineStateEnv d out.postState out.effects none [] hooks) p) ∧
        ∀ out2 : ExtMachineOut,
          denoteExtMachineValid d out.postState cmd args out2 none [] hooks →
          extMachineDomain d out2.postState hooks ∧
          (∀ p ∈ ep.assumptions,
            evalExtPred (extMachineStateEnv d out2.postState (out.effects ++ out2.effects) none [] hooks) p)
    else
      ∀ (tape : EntropyTape) (st : List ExtVal) (cmd : Word) (args : List ExtVal) (out : ExtMachineOut),
        extMachineDomain d st hooks →
        extCmdArgsValid d cmd args →
        denoteExtMachineValid d st cmd args out (some tape) [] hooks →
        extExternPortTriggered d ep cmd out →
        extMachineDomain d out.postState hooks ∧
        (∀ p ∈ ep.assumptions, evalExtPred (extMachineStateEnv d out.postState out.effects (some tape) [] hooks) p) ∧
        ∀ (tape2 : EntropyTape) (out2 : ExtMachineOut),
          denoteExtMachineValid d out.postState cmd args out2 (some tape2) [] hooks →
          extMachineDomain d out2.postState hooks ∧
          (∀ p ∈ ep.assumptions,
            evalExtPred (extMachineStateEnv d out2.postState (out.effects ++ out2.effects) (some tape2) [] hooks) p)

/-! ### Stream, Relate, Protocol, Compose, and CRN Domain & Step Relations -/
/-- Split leading `.req` clauses from a stream `chunkStmts` block so they lift cleanly into input admissibility (`extStreamInputsAdmissible`). -/
def extStreamSplitLeadingReqs : List ExtStmt → List ExtExpr × List ExtStmt
  | .req cond :: rest =>
    let (reqs, rem) := extStreamSplitLeadingReqs rest
    (cond :: reqs, rem)
  | stmts => ([], stmts)
/-- Extract top-level declarative `.ens` clauses from a stream chunk body. -/
def extStreamTopEns : List ExtStmt → List ExtExpr
  | [] => []
  | .ens c :: rest => c :: extStreamTopEns rest
  | _ :: rest      => extStreamTopEns rest
/-- Filter out top-level declarative `.ens` clauses to obtain the imperative chunk statements executed starting from pre-state `st`. -/
def extStreamImperativeStmts : List ExtStmt → List ExtStmt
  | [] => []
  | .ens _ :: rest => extStreamImperativeStmts rest
  | s :: rest      => s :: extStreamImperativeStmts rest
/-- Build state-only evaluation environment for a `ExtStreamSpec`. -/
def extStreamStateEnv (d : ExtStreamSpec) (st : List ExtVal)
    (tape : Option EntropyTape := none) (hooks : DomainHooks := {}) : ExtEnv :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let entBs := extEntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  { locals  := []
    vars    := stBs ++ entBs ++ paramBs
    oldVars := stBs ++ entBs ++ paramBs
    defs    := d.defs
    structs := d.structs
    enums   := d.enums
    hooks   := hooks }
/-- Canonical initial state of a `ExtStreamSpec`. -/
def extStreamInitState (d : ExtStreamSpec) (hooks : DomainHooks := {}) : Option (List ExtVal) :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let env0 : ExtEnv :=
    { vars := paramBs, oldVars := paramBs, defs := d.defs,
      structs := d.structs, enums := d.enums, hooks := hooks }
  let rec go : List ExtStateDecl → Option (List ExtVal)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceExtValToType d.structs d.enums EXT_TYPE_FUEL (evalExtExpr EXT_EVAL_FUEL env0 e) sd.ty
        | none   => defaultExtVal d.structs d.enums EXT_TYPE_FUEL sd.ty
      if ExtVal.hasTypeBool d.structs d.enums EXT_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  go d.states
/-- Admissible state domain for a `ExtStreamSpec`. -/
def extStreamDomain (d : ExtStreamSpec) (st : List ExtVal) (hooks : DomainHooks := {}) : Prop :=
  extParamsValid d.structs d.enums d.defs d.params hooks ∧
  extStatesMatchVals d.structs d.enums d.states st ∧
  ∀ inv ∈ d.invariants, evalExtPred (extStreamStateEnv d st none hooks) inv
/-- Admissible input chunk for a `ExtStreamSpec` at pre-state `st`: enforces both top-level `d.requires` AND leading `.req` clauses of `d.chunkStmts` (making `dbsp_running_sum.wrela` and all guarded stream chunks genuinely satisfiable!). -/
def extStreamInputsAdmissible (d : ExtStreamSpec) (st inp : List ExtVal)
    (tape : Option EntropyTape := none) (hooks : DomainHooks := {}) : Prop :=
  extDeclsMatchVals d.structs d.enums d.inputs inp ∧
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let entBs := extEntropyBindings d.entropies tape
  let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
  let envReq : ExtEnv :=
    { locals  := inBs
      vars    := stBs ++ entBs ++ paramBs
      oldVars := stBs ++ entBs ++ paramBs
      defs    := d.defs, structs := d.structs, enums := d.enums,
      hooks   := hooks }
  (∀ req ∈ d.requires, evalExtPred envReq req) ∧
  (∀ req ∈ (extStreamSplitLeadingReqs d.chunkStmts).1, evalExtPred envReq req)
/-- Check that imperative final state `envFinal.vars` matches `st'` on every imperatively assigned state variable (and on ALL state variables when no declarative `.ens` clauses appear). -/
private def extStreamPostStateMatches (d : ExtStreamSpec) (assigned : List String)
    (hasDeclEns : Bool) (finalVars : List (String × ExtVal)) (st' : List ExtVal) : Prop :=
  let rec go : List ExtStateDecl → List ExtVal → Prop
    | [], [] => True
    | sd :: restD, v' :: restV =>
      ((!hasDeclEns || sd.name ∈ assigned || ExtType.isLinearIn d.structs d.enums sd.ty) →
        match lookupStr finalVars sd.name with
        | some v => coerceExtValToType d.structs d.enums EXT_TYPE_FUEL v sd.ty = v'
        | none   => False) ∧
      go restD restV
    | _, _ => False
  go d.states st'
/-- Check that a stream `.replyOk repVal` matches the stream's output vector `out`. -/
private def extStreamReplyMatches (d : ExtStreamSpec) (repVal : ExtVal) (out : List ExtVal) : Prop :=
  match d.outputs, out with
  | [oDecl], [oVal] => coerceExtValToType d.structs d.enums EXT_TYPE_FUEL repVal oDecl.ty = oVal
  | [], [] => repVal = .unit
  | _, _ => repVal = .arr out
/-- Check emitted stream chunk effects against raw RV64IM `EffectRecord`s strictly (zero smuggling when `em = []`: `em.length = recs.length` forces `recs = []`). -/
private def extStreamEmittedMatches
    (em : List ExtEffectEvent) (recs : List EffectRecord) : Prop :=
  em.length = recs.length ∧
  ∀ (i : Nat) (he : i < em.length) (hr : i < recs.length),
    let ev := em[i]'he
    let effRec := recs[i]'hr
    effRec.tag.toNat = ev.tag ∧
    ev.args.length ≤ 3 ∧
    (match mapOptionM (fun a => match a with
      | .u64 w => some w
      | .i64 n | .fixed _ n => if -(2^63) ≤ n && n < 2^63 then some (I64.ofSignedInt n) else none
      | .u8 b => if b < 256 then some (BitVec.ofNat 64 b) else none
      | .bool b => some (if b then 1#64 else 0#64)
      | _ => none) ev.args with
    | none => False
    | some ws => effRec.arg0 = ws.getD 0 0#64 ∧ effRec.arg1 = ws.getD 1 0#64 ∧ effRec.arg2 = ws.getD 2 0#64)
/-- Chunk transition validity relation for `ExtStreamSpec`: - Executes imperative `chunkStmts` starting from **pre-state `st`** (NOT post-state `st'`!). - Checks declarative `.ens` clauses (and `d.ensures`) against post-state `st'` and `old(...) = st`. - Equates `.replyOk` value directly to `out` (blocking arbitrary bogus outputs!). - Strictly checks emitted `EffectRecord`s (requiring `emittedRecs = []` whenever no `.emitEff` runs). -/
def extStreamStepValid (d : ExtStreamSpec) (st inp st' out : List ExtVal)
    (tape : Option EntropyTape := none)
    (emittedRecs : List EffectRecord := [])
    (hooks : DomainHooks := {}) : Prop :=
  extStatesMatchVals d.structs d.enums d.states st' ∧
  extDeclsMatchVals d.structs d.enums d.outputs out ∧
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let entBs := extEntropyBindings d.entropies tape
  let oldStBs := d.states.zipWith (fun sd v => (sd.name, v)) st
  let newStBs := d.states.zipWith (fun sd v => (sd.name, v)) st'
  let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
  let outBs := d.outputs.zipWith (fun p v => (p.name, v)) out
  let envPostBase : ExtEnv :=
    { locals  := outBs ++ inBs
      vars    := newStBs ++ entBs ++ paramBs
      oldVars := oldStBs ++ entBs ++ paramBs
      defs    := d.defs, structs := d.structs, enums := d.enums, hooks := hooks }
  let bodyStmts := (extStreamSplitLeadingReqs d.chunkStmts).2
  let declEns := extStreamTopEns bodyStmts
  let impStmts := extStreamImperativeStmts bodyStmts
  let assigned := extStmtsAssignedVars impStmts
  (∀ ens ∈ d.ensures, evalExtPred envPostBase ens) ∧
  ((bodyStmts = [] ∧ emittedRecs = []) ∨
    let envPre : ExtEnv :=
      { locals  := outBs ++ inBs
        vars    := oldStBs ++ entBs ++ paramBs
        oldVars := oldStBs ++ entBs ++ paramBs
        defs    := d.defs, structs := d.structs, enums := d.enums, hooks := hooks }
    ∃ res : ExtStmtResult,
      ExecExtStmts envPre impStmts res ∧
      match res with
      | .ok envFinal repVal em _ _ =>
        let envPost := { envFinal with
          vars    := newStBs ++ entBs ++ paramBs
          oldVars := oldStBs ++ entBs ++ paramBs }
        (∀ ens ∈ declEns, evalExtPred envPost ens) ∧
        extStreamPostStateMatches d assigned (!declEns.isEmpty) envFinal.vars st' ∧
        extStreamReplyMatches d repVal out ∧
        extStreamEmittedMatches em emittedRecs
      | .cont envFinal em _ _ =>
        let envPost := { envFinal with
          vars    := newStBs ++ entBs ++ paramBs
          oldVars := oldStBs ++ entBs ++ paramBs }
        (∀ ens ∈ declEns, evalExtPred envPost ens) ∧
        extStreamPostStateMatches d assigned (!declEns.isEmpty) envFinal.vars st' ∧
        extStreamEmittedMatches em emittedRecs
      | .reject _ _ => False)
/-- Inductive reachability from `extStreamInitState d` via valid admissible chunk transitions (aligned with `d.entropies`). -/
inductive ReachableStreamFromInitExt (d : ExtStreamSpec) :
    List ExtVal → (hooks : DomainHooks := {}) → Prop where
  | init {st0 : List ExtVal} {hooks : DomainHooks}
      (hinit : extStreamInitState d hooks = some st0)
      (hdom : extStreamDomain d st0 hooks) :
      ReachableStreamFromInitExt d st0 hooks
  | step {st st' inp out : List ExtVal} {em : List EffectRecord} {tape : Option EntropyTape} {hooks : DomainHooks}
      (htape : d.entropies.isEmpty = tape.isNone)
      (hreach : ReachableStreamFromInitExt d st hooks)
      (hadm : extStreamInputsAdmissible d st inp tape hooks)
      (bounded : em.length ≤ MAX_EFFECTS)
      (hstep : extStreamStepValid d st inp st' out tape em hooks)
      (hdom' : extStreamDomain d st' hooks) :
      ReachableStreamFromInitExt d st' hooks
/-- Helper: evaluate a single 2-run stream hyperclause over two halted chunk runs at exact tapes `t1, t2` and arbitrary Zkr hardware entropy tapes `(hwEnt1, hwOpst1)` and `(hwEnt2, hwOpst2)`. -/
private def extStreamHyperClauseHolds (d : ExtStreamSpec) (words : List InstWord)
    (hc : ExtHyperClause) (t1 t2 : Option EntropyTape) (hooks : DomainHooks := {}) : Prop :=
  ∀ (hwEnt1 hwEnt2 : Nat → Word) (hwOpst1 hwOpst2 : Nat → SeedOpst)
    (st1 inp1 st2 inp2 st1' out1 st2' out2 : List ExtVal)
    (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
    extStreamDomain d st1 hooks →
    extStreamDomain d st2 hooks →
    extStreamInputsAdmissible d st1 inp1 t1 hooks →
    extStreamInputsAdmissible d st2 inp2 t2 hooks →
    stepNWithObs steps1 (initExtStreamState d words st1 inp1 t1 hwEnt1 hwOpst1) = some (s1', tr1) →
    stepNWithObs steps2 (initExtStreamState d words st2 inp2 t2 hwEnt2 hwOpst2) = some (s2', tr2) →
    s1'.pc = HALT_ADDR →
    s2'.pc = HALT_ADDR →
    decodeExtStreamOut d s1' = some (st1', out1) →
    decodeExtStreamOut d s2' = some (st2', out2) →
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
                  extEntropyBindings d.entropies t1
    let named2 := d.states.zipWith (fun sd v => (sd.name, v)) st2 ++
                  d.inputs.zipWith (fun p v => (p.name, v)) inp2 ++
                  d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                  extEntropyBindings d.entropies t2
    let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
    let envH : ExtEnv :=
      { vars    := extHyperRunBindings hc.run1 pubIn1 [] pubOut1 named1 tr1 s1'.cost
                     pubSt1 (extEntropyExogenousVal d.entropies t1) ++
                   extHyperRunBindings hc.run2 pubIn2 [] pubOut2 named2 tr2 s2'.cost
                     pubSt2 (extEntropyExogenousVal d.entropies t2) ++
                   paramBs
        defs    := d.defs
        structs := d.structs
        enums   := d.enums
        hooks   := hooks }
    evalExtPred envH hc.body
/-- Counts and payloads of committed effects are public observations too. -/
def extStreamExtractPub (d : ExtStreamSpec) (s : MachineState) :
    Option (List ExtVal × List ExtVal) × Word × List EffectRecord :=
  let count := s.getReg .x12
  ((decodeExtStreamOut d s).map (fun q =>
    (projectPublicState d.structs d.enums d.states q.1, projectPublicDecls d.structs d.enums d.outputs q.2)),
   count, if count.toNat ≤ MAX_EFFECTS then readEffects s.mem count.toNat else [])
/-- Additive 2-run secrecy & hyperproperty obligation for `ExtStreamSpec`: universally quantifies over all Zkr hardware entropy tapes `(hwEnt, hwOpst)` (closing C-1), quantifies over `tape` matching functional correctness, AND evaluates EVERY `hc ∈ d.hypers` across all halted chunk runs! -/
def extStreamHyperObligation (d : ExtStreamSpec) (words : List InstWord)
    (hooks : DomainHooks := {}) : Prop :=
  (if !extStreamHasSecret d && d.hypers.isEmpty then True
   else if d.entropies.isEmpty then
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
       ConstantTimeNI
         (fun (p1 p2 : List ExtVal × List ExtVal) =>
           extStreamDomain d p1.1 hooks ∧ extStreamDomain d p2.1 hooks ∧
           extStreamInputsAdmissible d p1.1 p1.2 none hooks ∧ extStreamInputsAdmissible d p2.1 p2.2 none hooks ∧
           projectPublicState d.structs d.enums d.states p1.1 =
             projectPublicState d.structs d.enums d.states p2.1 ∧
           projectPublicDecls d.structs d.enums d.inputs p1.2 =
             projectPublicDecls d.structs d.enums d.inputs p2.2)
         (Rv64RunOutcome
           (fun p => initExtStreamState d words p.1 p.2 none hwEnt hwOpst)
           HALT_ADDR
           (extStreamExtractPub d))
   else
     ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) (tape : EntropyTape),
       ConstantTimeNI
         (fun (p1 p2 : List ExtVal × List ExtVal) =>
           extStreamDomain d p1.1 hooks ∧ extStreamDomain d p2.1 hooks ∧
           extStreamInputsAdmissible d p1.1 p1.2 (some tape) hooks ∧
           extStreamInputsAdmissible d p2.1 p2.2 (some tape) hooks ∧
           projectPublicState d.structs d.enums d.states p1.1 =
             projectPublicState d.structs d.enums d.states p2.1 ∧
           projectPublicDecls d.structs d.enums d.inputs p1.2 =
             projectPublicDecls d.structs d.enums d.inputs p2.2)
         (Rv64RunOutcome
           (fun p => initExtStreamState d words p.1 p.2 (some tape) hwEnt hwOpst)
           HALT_ADDR
           (extStreamExtractPub d))) ∧
  ∀ hc ∈ d.hypers,
    if d.entropies.isEmpty then
      extStreamHyperClauseHolds d words hc none none hooks
    else
      ∀ tape1 tape2 : EntropyTape,
        extStreamHyperClauseHolds d words hc (some tape1) (some tape2) hooks
/-- Canonical input chunk size `n` for cost/budget evaluation of a `ExtStreamSpec`. -/
def extStreamInputSize (d : ExtStreamSpec) (inp : List ExtVal) : Nat :=
  let rec go : List ExtVarDecl → List ExtVal → Nat
    | [], _ => 1
    | _, [] => 1
    | decl :: restD, v :: restV =>
      match decl.ty.unwrapGraded, v with
      | .bytes _ _, .bytes bs => bs.length
      | .array _ _ _, .arr xs => xs.length
      | _, _                  => go restD restV
  go d.inputs inp
/-- Bidirectional relation validity predicate for `ExtRelateSpec`. -/
def extRelateHolds (d : ExtRelateSpec) (a b : ExtVal) (hooks : DomainHooks := {}) : Prop :=
  extParamsValid d.structs d.enums d.defs d.params hooks ∧
  ExtVal.hasType d.structs d.enums a d.lhs.ty ∧
  ExtVal.hasType d.structs d.enums b d.rhs.ty ∧
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let env : ExtEnv :=
    { vars    := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
      oldVars := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
      defs    := d.defs
      structs := d.structs
      enums   := d.enums
      hooks   := hooks }
  (∀ req ∈ d.requires, evalExtPred env req) ∧
  (∀ ens ∈ d.ensures, evalExtPred env ens)
/-- Canonical size metric for a `ExtRelateSpec` value. -/
def extRelateValSize : ExtVal → Nat
  | .bytes bs => bs.length
  | .arr xs   => xs.length
  | _         => 1
/-- Extract the admissible size range `(lo, hi)` of a `ExtType` for deploy budget checking. -/
def extTypeSizeRange : ExtType → Nat × Nat
  | .graded _ _ inner => extTypeSizeRange inner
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
/-- Direct binary-backed forward/inverse function for `ExtRelateSpec` derived deterministically from executing `words` up to `cb.totalSteps` under Zkr hardware entropy tapes `(hwEnt, hwOpst)` and decoding via `decodeExtRelateOut`. -/
def extRelateRunBin (d : ExtRelateSpec) (words : List InstWord) (cb : CostBound)
    (isInverse : Bool) (v : ExtVal)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : Option ExtVal :=
  let inTy := if isInverse then d.rhs.ty else d.lhs.ty
  if !ExtVal.hasTypeBool d.structs d.enums EXT_TYPE_FUEL v inTy then none
  else
    let (_, hiL) := extTypeSizeRange d.lhs.ty
    let (_, hiR) := extTypeSizeRange d.rhs.ty
    let maxSteps := cb.totalSteps (max (extRelateValSize v) (max hiL hiR))
    match runUntilHaltAux maxSteps (initExtRelateState d words isInverse v hwEnt hwOpst) with
    | none => none
    | some s' =>
      match decodeExtRelateOut d isInverse s' with
      | some (0#64, some outVal) => some outVal
      | _ => none
/-- Lossless desugaring of a `ExtProtocolSpec` into its underlying `ExtMachineSpec` (matching Core #4 multiparty session desugaring). -/
def ExtProtocolSpec.toMachineSpec (d : ExtProtocolSpec) : ExtMachineSpec :=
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
/-- Lift a child machine inside `ExtComposeSpec` so it inherits top-level parent `params`, `structs`, `enums`, and `defs` whenever its local decls omit them (while preserving child overrides). -/
def extComposeChildSpec (d : ExtComposeSpec) (child : ExtMachineSpec) : ExtMachineSpec :=
  let parentParams := d.params.filter (fun p => !child.params.any (fun cp => cp.name == p.name))
  let parentStructs := d.structs.filter (fun s => !child.structs.any (fun cs => cs.name == s.name))
  let parentEnums := d.enums.filter (fun e => !child.enums.any (fun ce => ce.name == e.name))
  let parentDefs := d.defs.filter (fun f => !child.defs.any (fun cf => cf.name == f.name))
  { child with
    params  := parentParams ++ child.params
    structs := child.structs ++ parentStructs
    enums   := child.enums ++ parentEnums
    defs    := child.defs ++ parentDefs }
/-- Synthesize canonical compose-level exposed effect declarations (unique external tag `k` matching 0-indexed position in `d.exposedEffects`). -/
def extComposeExposedEffectDecls (d : ExtComposeSpec) : List ExtEffectDecl :=
  let rec go : Nat → List (String × String × String) → List ExtEffectDecl
    | _, [] => []
    | k, (srcAlias, srcEff, extName) :: rest =>
      let cur := match d.children.find? (fun c => c.1 == srcAlias) with
        | none => []
        | some (_, rawChild) =>
          let child := extComposeChildSpec d rawChild
          match child.effects.find? (fun ed => ed.name == srcEff) with
          | none => []
          | some ed => [{ ed with name := extName, tag := k }]
      cur ++ go (k + 1) rest
  go 0 d.exposedEffects
/-- Flattened state list across all children of a `ExtComposeSpec`. -/
def extComposeAllStates (d : ExtComposeSpec) : List ExtStateDecl :=
  (d.children.map (fun c => c.2.states)).flatten
/-- Canonical initial composite state across all children of a `ExtComposeSpec` (with parent declaration inheritance via `extComposeChildSpec`). -/
def extComposeInitState (d : ExtComposeSpec) (hooks : DomainHooks := {}) : Option (List (List ExtVal)) :=
  let rec go : List (String × ExtMachineSpec) → Option (List (List ExtVal))
    | [] => some []
    | (_, child) :: rest =>
      match extMachineInitState (extComposeChildSpec d child) hooks, go rest with
      | some cSt, some rSt => some (cSt :: rSt)
      | _, _               => none
  go d.children
/-- Build evaluation environment for `ExtComposeSpec` invariants and ensures. -/
def extComposeEnv (d : ExtComposeSpec) (st : List (List ExtVal))
    (traceEffs : List ExtEffectEvent := []) (hooks : DomainHooks := {}) : ExtEnv :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let childBs := (d.children.zipWith (fun c cSt =>
    let fields := c.2.states.zipWith (fun sd v => (sd.name, v)) cSt
    (c.1, ExtVal.structVal c.2.name fields) :: fields) st).flatten
  { locals       := []
    vars         := childBs ++ paramBs
    oldVars      := childBs ++ paramBs
    defs         := d.defs
    structs      := d.structs
    enums        := d.enums
    traceEffects := traceEffs
    hooks        := hooks }
/-- Admissible composite state domain for a `ExtComposeSpec` (using `extComposeChildSpec`). -/
def extComposeDomain (d : ExtComposeSpec) (st : List (List ExtVal))
    (hooks : DomainHooks := {}) : Prop :=
  d.children ≠ [] ∧
  d.maxHops ≤ MAX_HOPS_LIMIT ∧
  extParamsValid d.structs d.enums d.defs d.params hooks ∧
  st.length = d.children.length ∧
  (∀ (i : Nat) (hc : i < d.children.length) (hs : i < st.length),
    extMachineDomain (extComposeChildSpec d (d.children[i]'hc).2) (st[i]'hs) hooks) ∧
  ∀ inv ∈ d.invariants, evalExtPred (extComposeEnv d st [] hooks) inv
/-- Look up an exposed handler on `ExtComposeSpec` by `cmdId`. -/
def lookupExtExposedHandler (ehs : List ExtExposedHandler) (cmdId : Nat) : Option ExtExposedHandler :=
  ehs.find? (fun eh => eh.cmdId == cmdId)
/-- Admissible command arguments for a `ExtComposeSpec`. -/
def extComposeCmdArgsValid (d : ExtComposeSpec) (cmd : Word) (args : List ExtVal) : Prop :=
  match lookupExtExposedHandler d.exposedHandlers cmd.toNat with
  | some eh => extDeclsMatchVals d.structs d.enums eh.params args
  | none    => True
/-- Expected reply `okTy` for a `ExtComposeSpec` command (from target child handler). -/
def extComposeCmdOkTy (d : ExtComposeSpec) (cmd : Word) : ExtType :=
  match lookupExtExposedHandler d.exposedHandlers cmd.toNat with
  | none => .unit
  | some eh =>
    match d.children.find? (fun c => c.1 == eh.targetAlias) with
    | none => .unit
    | some (_, child) =>
      match child.handlers.find? (fun h => h.name == eh.targetCmd) with
      | some h => h.okTy
      | none   => .unit
/-- Encode a composite state into flat RV64IM words (concatenation of child states). -/
def encodeExtComposeState (d : ExtComposeSpec) (st : List (List ExtVal)) : List Word :=
  (d.children.zipWith (fun c cSt =>
    let ch := extComposeChildSpec d c.2
    encodeExtState ch.structs ch.enums ch.states cSt) st).flatten
/-- Decode a composite state from RV64IM memory starting at `OUT_BASE` (bounded by `EXT_OUT_MAX_WORDS`). -/
def decodeExtComposeStateFromMem (d : ExtComposeSpec) (m : Word → BitVec 8) :
    Option (List (List ExtVal) × Nat) :=
  let rec go : List (String × ExtMachineSpec) → Nat → Option (List (List ExtVal) × Nat)
    | [], off => some ([], off)
    | (_, rawChild) :: rest, off =>
      let child := extComposeChildSpec d rawChild
      match decodeExtValsFromMem child.structs child.enums OUT_BASE m (child.states.map (·.ty))
              off EXT_OUT_MAX_WORDS with
      | none => none
      | some (cSt, off') =>
        match go rest off' with
        | none => none
        | some (rSt, fin) => some (cSt :: rSt, fin)
  go d.children 0
/-- Decoded observable result of one `ExtComposeSpec` transition (exact typed `reply` and decoded `effects`). -/
structure ExtComposeOut where
  status    : U64
  reply     : Option ExtVal
  postState : List (List ExtVal)
  effects   : List ExtEffectEvent
  deriving Repr
/-- Strictly fail-closed RV64IM output decoder for `ExtComposeSpec`: - Decodes composite `postState` from `OUT_BASE` - Decodes `reply` from `x11` (when scalar) or `OUT_BASE + 8 * nextOff` (when non-scalar) - Decodes EVERY emitted `EffectRecord` via fail-closed `decodeExtEffectRecord?` against `extComposeExposedEffectDecls d`. -/
def decodeExtComposeOut (d : ExtComposeSpec) (cmd : Word) (s' : MachineState) :
    Option ExtComposeOut :=
  let status := s'.getReg .x10
  let effCount := (s'.getReg .x12).toNat
  if effCount > MAX_EFFECTS then none
  else
    match decodeExtComposeStateFromMem d s'.mem with
    | none => none
    | some (postSt, nextOff) =>
      match mapOptionM (decodeExtEffectRecord? d.structs d.enums (extComposeExposedEffectDecls d))
              (readEffects s'.mem effCount) with
      | none => none
      | some effs =>
        if status == 0#64 then
          let okTy := extComposeCmdOkTy d cmd
          let repOpt :=
            if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy then
              (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
            else
              (decodeExtValFromMemAux d.structs d.enums OUT_BASE s'.mem EXT_OUT_MAX_WORDS
                EXT_TYPE_FUEL okTy nextOff).map Prod.fst
          match repOpt with
          | none => none
          | some repV => some { status := status, reply := some repV, postState := postSt, effects := effs }
        else if status == 1#64 then
          some { status := status, reply := none, postState := postSt, effects := effs }
        else
          none
theorem decodeExtComposeOut_effects_length {d : ExtComposeSpec} {cmd : Word}
    {s' : MachineState} {out : ExtComposeOut}
    (h : decodeExtComposeOut d cmd s' = some out) :
    out.effects.length = (s'.getReg .x12).toNat := by
  unfold decodeExtComposeOut at h; dsimp only at h; split at h
  · cases h
  · cases hst : decodeExtComposeStateFromMem d s'.mem with
    | none => rw [hst] at h; cases h
    | some p =>
      rw [hst] at h; dsimp only at h
      cases heff : mapOptionM (decodeExtEffectRecord? d.structs d.enums (extComposeExposedEffectDecls d))
          (readEffects s'.mem (s'.getReg .x12).toNat) with
      | none => rw [heff] at h; cases h
      | some effs =>
        rw [heff] at h; dsimp only at h
        have hlen : effs.length = (s'.getReg .x12).toNat := by
          have hm := mapOptionM_length
            (decodeExtEffectRecord? d.structs d.enums (extComposeExposedEffectDecls d)) heff
          simpa [readEffects, readEffectsAt] using hm
        split at h
        · cases hrep : (if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL (extComposeCmdOkTy d cmd) then
              (decodeExtVal d.structs d.enums (extComposeCmdOkTy d cmd) [s'.getReg .x11]).map Prod.fst
            else
              (decodeExtValFromMemAux d.structs d.enums OUT_BASE s'.mem EXT_OUT_MAX_WORDS
                EXT_TYPE_FUEL (extComposeCmdOkTy d cmd) p.2).map Prod.fst) with
          | none => rw [hrep] at h; cases h
          | some repV => rw [hrep] at h; simp only [Option.some.injEq] at h; subst h; exact hlen
        · split at h
          · simp only [Option.some.injEq] at h; subst h; exact hlen
          · cases h
/-- Project routed effect arguments onto a destination handler's parameters using `edge.argMap` (or prefix projection when `edge.argMap` is empty, strictly validated by `extDeclsMatchVals`). -/
private def extRouteCallArgs (edge : ExtRouteEdge) (evArgs : List ExtVal) (dstArity : Nat) :
    List ExtVal :=
  if edge.argMap.isEmpty then evArgs.take dstArity
  else edge.argMap.map (fun i => evArgs.getD i .err)
/-- Fan-out execution of ALL matching `ExtRouteEdge`s for a single emitted event `(srcAlias, ev)`. Sets `rejected = true` if ANY routed child rejects (`dstOut.status = 1#64`) for atomic rollback! -/
def RouteExtEdgeFanout (d : ExtComposeSpec) (ev : ExtEffectEvent) (hooks : DomainHooks := {}) :
    List ExtRouteEdge → List (List ExtVal) → List (String × ExtEffectEvent) →
    List (List ExtVal) → List (String × ExtEffectEvent) → Bool → Prop
  | [], st, accPending, stOut, outPending, rejected => stOut = st ∧ outPending = accPending ∧ rejected = false
  | edge :: restEdges, st, accPending, stOut, outPending, rejected =>
    match d.children.findIdx? (fun c => c.1 == edge.dstAlias) with
    | none => False
    | some dstIdx =>
      match d.children[dstIdx]?, st[dstIdx]? with
      | some (_, rawDstMach), some dstSt =>
        let dstMach := extComposeChildSpec d rawDstMach
        match dstMach.handlers.find? (fun h => h.name == edge.dstCmd) with
        | none => False
        | some dstH =>
          let callArgs := extRouteCallArgs edge ev.args dstH.params.length
          extDeclsMatchVals dstMach.structs dstMach.enums dstH.params callArgs ∧
          ∃ dstOut,
            denoteExtMachineValid dstMach dstSt (BitVec.ofNat 64 dstH.cmdId) callArgs dstOut none [] hooks ∧
            extMachineDomain dstMach dstOut.postState hooks ∧
            if dstOut.status == 1#64 then
              stOut = st ∧ outPending = [] ∧ rejected = true
            else
              let st' := st.set dstIdx dstOut.postState
              let acc' := accPending ++ dstOut.effects.map (fun e => (edge.dstAlias, e))
              RouteExtEdgeFanout d ev hooks restEdges st' acc' stOut outPending rejected
      | _, _ => False
/-- Look up all exposed external effects matching `(srcAlias, ev.name)` with canonical external tag `k`. -/
private def extComposeMatchExposed (d : ExtComposeSpec) (srcAlias : String) (ev : ExtEffectEvent) :
    List ExtEffectEvent :=
  let rec go : Nat → List (String × String × String) → List ExtEffectEvent
    | _, [] => []
    | k, (sa, se, extName) :: rest =>
      let cur := if sa == srcAlias && se == ev.name then
        [{ name := extName, tag := k, args := ev.args }]
      else []
      cur ++ go (k + 1) rest
  go 0 d.exposedEffects
/-- Bounded routed effect propagation (`≤ hops` hops) across `ExtComposeSpec.children`: - Fans out across ALL matching edges (`d.routes.filter`, NOT just `find?`!). - Tracks `rejected : Bool` and aborts atomically if ANY routed child returns `status = 1#64`! - Preserves exact external `(name, tag, args)` for every exposed effect! -/
def RouteExtEffects (d : ExtComposeSpec) (hooks : DomainHooks := {}) :
    Nat → List (List ExtVal) → List (String × ExtEffectEvent) →
    List (List ExtVal) → List ExtEffectEvent → Bool → Prop
  | _, st, [], stFin, expEffs, rejected => stFin = st ∧ expEffs = [] ∧ rejected = false
  | 0, _, _ :: _, _, _, _ => False
  | hops + 1, st, (srcAlias, ev) :: pending, stFin, expEffs, rejected =>
    let exposed := extComposeMatchExposed d srcAlias ev
    let matching := d.routes.filter (fun r => r.srcAlias == srcAlias && r.srcEff == ev.name)
    ∃ stMid fanPending fanRej,
      RouteExtEdgeFanout d ev hooks matching st [] stMid fanPending fanRej ∧
      if fanRej then
        stFin = st ∧ expEffs = [] ∧ rejected = true
      else
        ∃ restExp,
          RouteExtEffects d hooks hops stMid (pending ++ fanPending) stFin restExp rejected ∧
          expEffs = if rejected then [] else exposed ++ restExp
/-- Single-step composite transition validity relation for a `ExtComposeSpec`: - Strictly constrains `out.reply = targetOut.reply` (never unconstrained!). - Enforces EXACT per-record equality `out.effects = expEffs` (name, tag, AND decoded args!). - Rejects atomically (`status = 1#64, reply = none, postState = st, effects = []`) whenever the target child OR ANY routed fan-out child rejects! -/
def denoteExtComposeValid (d : ExtComposeSpec) (st : List (List ExtVal)) (cmd : Word)
    (args : List ExtVal) (out : ExtComposeOut) (hooks : DomainHooks := {}) : Prop :=
  match lookupExtExposedHandler d.exposedHandlers cmd.toNat with
  | none => out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
  | some eh =>
    match d.children.findIdx? (fun c => c.1 == eh.targetAlias) with
    | none => False
    | some idx =>
      match d.children[idx]?, st[idx]? with
      | some (_, rawTargetMach), some targetSt =>
        let targetMach := extComposeChildSpec d rawTargetMach
        match targetMach.handlers.find? (fun h => h.name == eh.targetCmd) with
        | none => False
        | some targetH =>
          let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
          let argBs := eh.params.zipWith (fun p v => (p.name, v)) args
          let envArg : ExtEnv :=
            { locals := argBs, vars := paramBs, defs := d.defs,
              structs := d.structs, enums := d.enums, hooks := hooks }
          let callArgs :=
            if eh.argExprs.isEmpty then args
            else eh.argExprs.map (evalExtExpr EXT_EVAL_FUEL envArg)
          (∀ a ∈ callArgs, a ≠ .err) ∧
          extDeclsMatchVals targetMach.structs targetMach.enums targetH.params callArgs ∧
          ∃ targetOut,
            denoteExtMachineValid targetMach targetSt (BitVec.ofNat 64 targetH.cmdId) callArgs targetOut none [] hooks ∧
            extMachineDomain targetMach targetOut.postState hooks ∧
            if targetOut.status == 1#64 then
              out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
            else
              let st1 := st.set idx targetOut.postState
              ∃ stFin expEffs routeRej,
                RouteExtEffects d hooks d.maxHops st1
                  (targetOut.effects.map (fun e => (eh.targetAlias, e)))
                  stFin expEffs routeRej ∧
                if routeRej then
                  out.status = 1#64 ∧ out.reply = none ∧ out.postState = st ∧ out.effects = []
                else
                  out.status = 0#64 ∧
                  out.reply = targetOut.reply ∧
                  out.postState = stFin ∧
                  out.effects = expEffs ∧
                  (∀ ens ∈ d.ensures, evalExtPred (extComposeEnv d out.postState out.effects hooks) ens)
      | _, _ => False
/-- Inductive reachability from `extComposeInitState d` via valid accepting composite transitions. -/
inductive ReachableComposeFromInitExt (d : ExtComposeSpec) :
    List (List ExtVal) → (hooks : DomainHooks := {}) → Prop where
  | init {st0 : List (List ExtVal)} {hooks : DomainHooks}
      (hinit : extComposeInitState d hooks = some st0)
      (hdom : extComposeDomain d st0 hooks) :
      ReachableComposeFromInitExt d st0 hooks
  | step {st st' : List (List ExtVal)} {cmd : Word} {args : List ExtVal} {out : ExtComposeOut}
      {hooks : DomainHooks}
      (hreach : ReachableComposeFromInitExt d st hooks)
      (hargs : extComposeCmdArgsValid d cmd args)
      (hval : denoteExtComposeValid d st cmd args out hooks)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : extComposeDomain d st' hooks) :
      ReachableComposeFromInitExt d st' hooks
/-- Canonical state size for `ExtComposeSpec` (using `extComposeChildSpec`). -/
def extComposeStateSize (d : ExtComposeSpec) : Nat :=
  max 1 (d.children.map (fun c => extMachineStateWordLen (extComposeChildSpec d c.2))).sum
/-- Species names of a `ExtCrnSpec` (from its primary species enum). -/
def extCrnSpeciesNames (d : ExtCrnSpec) : List String :=
  match d.enums.head? with
  | some ed => ed.variants.map Prod.fst
  | none    => []
/-- Check that every rule in `d.rules` has positive rational rate AND valid declared species names. -/
def extCrnRulesWellFormed (d : ExtCrnSpec) : Prop :=
  let species := extCrnSpeciesNames d
  ∀ r ∈ d.rules,
    0 < r.rateNum ∧ 0 < r.rateDen ∧
    (species ≠ [] →
      (∀ s ∈ r.reactants, s ∈ species) ∧ (∀ s ∈ r.products, s ∈ species))
/-- Synthesize `ExtStateDecl`s combining CRN populations (as `Bag`) and declared `states`. -/
def extCrnAllStates (d : ExtCrnSpec) : List ExtStateDecl :=
  let popStates : List ExtStateDecl := d.populations.map (fun p =>
    let popTy : ExtType := match d.enums.head? with
      | some ed => .bag (.named ed.name)
      | none    => .bag .u64
    { name := p.1, durability := .durable, ty := popTy, init := none })
  popStates ++ d.states
/-- Canonical initial state of a `ExtCrnSpec`. -/
def extCrnInitState (d : ExtCrnSpec) (hooks : DomainHooks := {}) : Option (List ExtVal) :=
  let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
  let env0 : ExtEnv :=
    { vars := paramBs, oldVars := paramBs, defs := d.defs,
      structs := d.structs, enums := d.enums, hooks := hooks }
  let popInits : List ExtVal := d.populations.map (fun p =>
    let k := match d.enums.head? with
      | some ed => ed.variants.length
      | none    => 1
    match k with
    | 0 => .arr []
    | m + 1 => .arr (.u64 (BitVec.ofNat 64 p.2) :: List.replicate m (.u64 0#64)))
  let rec go : List ExtStateDecl → Option (List ExtVal)
    | [] => some []
    | sd :: rest =>
      let raw := match sd.init with
        | some e => coerceExtValToType d.structs d.enums EXT_TYPE_FUEL (evalExtExpr EXT_EVAL_FUEL env0 e) sd.ty
        | none   => defaultExtVal d.structs d.enums EXT_TYPE_FUEL sd.ty
      if ExtVal.hasTypeBool d.structs d.enums EXT_TYPE_FUEL raw sd.ty then
        (go rest).map (raw :: ·)
      else none
  (go d.states).map (popInits ++ ·)
/-- Convert a `ExtCrnSpec` into its underlying `ExtMachineSpec` view for handler execution. -/
def ExtCrnSpec.toMachineView (d : ExtCrnSpec) : ExtMachineSpec :=
  { name        := d.name
    params      := d.params
    structs     := d.structs
    enums       := d.enums
    defs        := d.defs
    vocabs      := d.vocabs
    states      := extCrnAllStates d
    effects     := []
    externPorts := []
    entropies   := []
    invariants  := d.invariants
    recovers    := []
    hypers      := []
    handlers    := d.handlers }
/-- Admissible state domain for a `ExtCrnSpec`: positive CRN rates, valid species, populations, & invariants. -/
def extCrnDomain (d : ExtCrnSpec) (st : List ExtVal) (hooks : DomainHooks := {}) : Prop :=
  d.populations ≠ [] ∧
  d.rules ≠ [] ∧
  extCrnRulesWellFormed d ∧
  extMachineDomain d.toMachineView st hooks
/-- Collect population variable names that are unconditionally seeded at top level via `next <pop> = bag_from_counts(...)` before handler reply, with no non-seed overwrite anywhere in the handler (ruling out dead `let`, false-branch `if`, post-reply, and multi-population bypasses). -/
private def extNonSeedAssigned : Nat → List ExtStmt → List String
  | 0, _ | _ + 1, [] => []
  | f + 1, .nextAssign (.var _) (.call "bag_from_counts" _) :: rest => extNonSeedAssigned f rest
  | f + 1, .nextAssign lv _ :: rest => extLValueRootName lv :: extNonSeedAssigned f rest
  | f + 1, .ifElse _ t e :: rest => extNonSeedAssigned f t ++ extNonSeedAssigned f e ++ extNonSeedAssigned f rest
  | f + 1, _ :: rest => extNonSeedAssigned f rest
private def extTopLevelSeeded : List ExtStmt → List String
  | [] | .replyOk _ :: _ | .replyReject :: _ => []
  | .nextAssign (.var nm) (.call "bag_from_counts" _) :: rest => nm :: extTopLevelSeeded rest
  | _ :: rest => extTopLevelSeeded rest
private def extDirectlySeededPops (stmts : List ExtStmt) : List String :=
  let nonSeed := extNonSeedAssigned EXT_STMT_FUEL stmts
  (extTopLevelSeeded stmts).filter (!nonSeed.contains ·)
/-- Validate that every non-seeded population bag transition `(st[pi] → postSt[pi])` of a CRN handler is either unchanged OR the exact result of firing a declared CRN rule `r ∈ d.rules` via the injected `hooks.applyCrnRule` domain evaluator! -/
def extCrnPopTransitionValid (d : ExtCrnSpec) (st postSt : List ExtVal)
    (hooks : DomainHooks := {}) (seededPops : List String := []) : Prop :=
  let species := extCrnSpeciesNames d
  species ≠ [] →
  ∀ (pi : Nat) (hpi : pi < d.populations.length),
    if seededPops.contains (d.populations[pi]'hpi).1 then True
    else
      match st[pi]?, postSt[pi]? with
      | some v1, some v2 =>
        v2 = v1 ∨
        ∃ r : ExtCrnRule,
          r ∈ d.rules ∧
          hooks.applyCrnRule species r v1 = some v2
      | _, _ => False
/-- Single-step transition validity for a `ExtCrnSpec`: binds `crnRules := d.rules` (enabling `crn_step` via `hooks`), enforces `d.ensures`, AND validates every non-seeded population bag transition directly against `d.rules` via `hooks.applyCrnRule`! -/
def denoteExtCrnValid (d : ExtCrnSpec) (st : List ExtVal) (cmd : Word)
    (args : List ExtVal) (out : ExtMachineOut) (hooks : DomainHooks := {}) : Prop :=
  denoteExtMachineValid d.toMachineView st cmd args out none d.rules hooks ∧
  (out.status = 0#64 →
    (∀ ens ∈ d.ensures, evalExtPred (extMachineStateEnv d.toMachineView out.postState [] none d.rules hooks) ens) ∧
    (match lookupExtHandler d.handlers cmd.toNat with
     | some h => extCrnPopTransitionValid d st out.postState hooks (extDirectlySeededPops h.stmts)
     | none   => True))
/-- Inductive reachability from `extCrnInitState d` via valid accepting CRN transitions. -/
inductive ReachableCrnFromInitExt (d : ExtCrnSpec) :
    List ExtVal → (hooks : DomainHooks := {}) → Prop where
  | init {st0 : List ExtVal} {hooks : DomainHooks}
      (hinit : extCrnInitState d hooks = some st0)
      (hdom : extCrnDomain d st0 hooks) :
      ReachableCrnFromInitExt d st0 hooks
  | step {st st' : List ExtVal} {cmd : Word} {args : List ExtVal} {out : ExtMachineOut}
      {hooks : DomainHooks}
      (hreach : ReachableCrnFromInitExt d st hooks)
      (hargs : extCmdArgsValid d.toMachineView cmd args)
      (hval : denoteExtCrnValid d st cmd args out hooks)
      (hok : out.status = 0#64)
      (hpost : out.postState = st')
      (hdom' : extCrnDomain d st' hooks) :
      ReachableCrnFromInitExt d st' hooks
/-- Canonical state size for `ExtCrnSpec`. -/
def extCrnStateSize (d : ExtCrnSpec) : Nat :=
  extMachineStateSize d.toMachineView
/-- Core #3 linear resource well-formedness check for a `ExtComposeSpec` (Law 4): unique child `cmdId`/name dispatch, parent/child grade & slot agreement, exact single-destination routing/exposure, non-linear routed replies, 1-to-1 linear `argMap`, and origin-partitioned derived IDs across multi-hop routes. -/
def extComposeLinearOk (d : ExtComposeSpec) : Bool :=
  let lookupChild (al : String) := (d.children.find? (·.1 == al)).map (fun c => extComposeChildSpec d c.2)
  let gradeEq s1 e1 t1 s2 e2 t2 := ExtType.isLinearIn s1 e1 t1 == ExtType.isLinearIn s2 e2 t2 && ExtType.linSlots s1 e1 t1 == ExtType.linSlots s2 e2 t2
  let exposedCoPairs (al hName : String) : List (Nat × Nat) :=
    let (_, _, getProv, _, _, _) := extCheckLinearCore d.structs d.enums d.defs
    (d.exposedHandlers.filter (fun eh => eh.targetAlias == al && eh.targetCmd == hName && !eh.argExprs.isEmpty)).foldl (fun acc eh =>
      let linLocs := eh.params.filterMap (fun p => if ExtType.isLinearIn d.structs d.enums p.ty then some p.name else none)
      let ctx0 := mkExtLinCtx linLocs [] [] (eh.params.map (fun p => (p.name, p.ty)) ++ d.params.map (fun p => (p.name, p.ty)))
      let provs := eh.argExprs.map (getProv ctx0 · true); let idxs := List.range eh.argExprs.length
      dedupList (acc ++ (idxs.map (fun i => let pi := provs.getD i []; if pi.isEmpty then [] else idxs.filterMap (fun j => if (provs.getD j []).any (pi.contains ·) then some (i, j) else none))).flatten)) []
  let hCoPairsFor (cur : List (String × String × Nat × Nat)) (al : String) (h : ExtHandlerDef) : List (Nat × Nat) :=
    dedupList ((d.routes.filter (fun r => r.dstAlias == al && r.dstCmd == h.name)).foldl (fun acc r =>
      let idxs := if r.argMap.isEmpty then List.range h.params.length else r.argMap; let js := List.range idxs.length
      dedupList (acc ++ (js.map (fun di =>
        match idxs[di]? with
        | none => []
        | some si => js.filterMap (fun dj => (idxs[dj]?).bind (fun sj => if cur.contains (r.srcAlias, r.srcEff, si, sj) then some (di, dj) else none)))).flatten)) [] ++ exposedCoPairs al h.name)
  let allCoDerived : List (String × String × Nat × Nat) :=
    let initPairs := (d.children.map (fun (al, rawC) => let c := extComposeChildSpec d rawC
      (c.effects.map (fun ed => (List.range ed.params.length).filterMap (fun i => (ed.params[i]?).bind (fun p => if ExtType.isLinearIn c.structs c.enums p.ty then some (al, ed.name, i, i) else none)))).flatten)).flatten
    let maxIters := d.children.foldl (fun acc (_, rawC) => let c := extComposeChildSpec d rawC
      acc + c.effects.foldl (fun a ed => a + (ed.params.length + 1) * (ed.params.length + 1)) 0 + c.handlers.foldl (fun a h => a + (h.params.length + 1) * (h.params.length + 1)) 0) 2
    let step (cur : List (String × String × Nat × Nat)) := dedupList (cur ++ (d.children.map (fun (al, rawC) => let c := extComposeChildSpec d rawC
      (extTaintScanCore c.structs c.enums c.defs c.states (c.handlers.map (fun h => (h.params, h.stmts, hCoPairsFor cur al h))) c.invariants).2.map (fun (en, i, j) => (al, en, i, j)))).flatten)
    let rec fix : Nat → List (String × String × Nat × Nat) → List (String × String × Nat × Nat) | 0, cur => cur | k + 1, cur => let nxt := step cur; if nxt.length == cur.length then cur else fix k nxt
    fix maxIters (dedupList initPairs)
  let uniqueIdsOk := extUnique (d.children.map (·.1)) && extUnique (d.exposedEffects.map (·.2.2)) &&
    extUnique (d.exposedHandlers.map (·.name)) && extUnique (d.exposedHandlers.map (·.cmdId)) &&
    d.exposedHandlers.all (fun h => h.cmdId < 2^64 && extUnique (h.params.map (·.name)))
  let childrenOk := d.children.all (fun (al, rawC) => let c := extComposeChildSpec d rawC
    let gradesAgree := d.structs.all (fun ps => gradeEq d.structs d.enums (.named ps.name) c.structs c.enums (.named ps.name)) &&
      d.enums.all (fun pe => gradeEq d.structs d.enums (.named pe.name) c.structs c.enums (.named pe.name))
    let compTainted := (extTaintScanCore c.structs c.enums c.defs c.states (c.handlers.map (fun h => (h.params, h.stmts, hCoPairsFor allCoDerived al h))) c.invariants).1
    gradesAgree && extMachinePreOk c compTainted &&
    c.handlers.all (fun h =>
      let grps := (pairsToGroups h.params.length (hCoPairsFor allCoDerived al h)).filterMap (fun (i, g) => (h.params[i]?).bind (fun p => if !ExtType.isLinearIn c.structs c.enums p.ty then some (p.name, g) else none))
      extHandlerLinearOkWith c compTainted grps true [] h))
  let childEffLinearOk := d.children.all (fun (al, rawC) => (extComposeChildSpec d rawC).effects.all (fun ed =>
    !allCoDerived.any (fun t => t.1 == al && t.2.1 == ed.name) ||
      (d.routes.filter (fun r => r.srcAlias == al && r.srcEff == ed.name)).length + (d.exposedEffects.filter (fun (sa, se, _) => sa == al && se == ed.name)).length == 1))
  let routesOk := d.routes.all (fun r => match lookupChild r.srcAlias, lookupChild r.dstAlias with
    | some srcC, some dstC => match srcC.effects.find? (·.name == r.srcEff), dstC.handlers.find? (·.name == r.dstCmd) with
      | some srcEff, some dstH =>
        let idxs := if r.argMap.isEmpty then List.range dstH.params.length else r.argMap
        let srcLinIdxs := (List.range srcEff.params.length).filter (fun i => allCoDerived.contains (r.srcAlias, r.srcEff, i, i))
        !ExtType.isLinearIn dstC.structs dstC.enums dstH.okTy && idxs.length == dstH.params.length && idxs.all (· < srcEff.params.length) &&
        srcLinIdxs.all (fun i => (idxs.filter (· == i)).length == 1) &&
        (idxs.zip dstH.params).all (fun (i, dp) => match srcEff.params[i]? with | some sp => gradeEq srcC.structs srcC.enums sp.ty dstC.structs dstC.enums dp.ty | none => false)
      | _, _ => false
    | _, _ => false)
  let exposedEffsOk := d.exposedEffects.all (fun (sa, se, _) =>
    match (lookupChild sa).bind (fun sc => (sc.effects.find? (·.name == se)).map (sc, ·)) with
    | some (sc, ed) => ed.params.all (fun p => gradeEq sc.structs sc.enums p.ty d.structs d.enums p.ty) | none => false)
  let exposedHandlersOk := d.exposedHandlers.all (fun eh =>
    match (lookupChild eh.targetAlias).bind (fun tc => (tc.handlers.find? (·.name == eh.targetCmd)).map (tc, ·)) with
    | none => false
    | some (tc, th) =>
      extParamSlots tc.structs tc.enums th.params == extParamSlots d.structs d.enums eh.params &&
      gradeEq d.structs d.enums th.okTy tc.structs tc.enums th.okTy &&
      if eh.argExprs.isEmpty then eh.params.length == th.params.length && (eh.params.zip th.params).all (fun (ep, tp) => gradeEq d.structs d.enums ep.ty tc.structs tc.enums tp.ty)
      else if eh.argExprs.length != th.params.length then false
      else
        let (chkExpr, _, getProv, prodLin, _, _) := extCheckLinearCore d.structs d.enums d.defs
        let linLocs := eh.params.filterMap (fun p => if ExtType.isLinearIn d.structs d.enums p.ty then some p.name else none)
        let ctx0 := mkExtLinCtx linLocs [] [] (eh.params.map (fun p => (p.name, p.ty)) ++ d.params.map (fun p => (p.name, p.ty))) [] [] (ExtType.linSlots d.structs d.enums)
        eh.params.all (fun ep => gradeEq d.structs d.enums ep.ty tc.structs tc.enums ep.ty) &&
        ctx0.locals.all (fun (_, id) => (eh.argExprs.filter (fun ae => (getProv ctx0 ae true).contains id)).length <= 1) &&
        match (eh.argExprs.zip th.params).foldlM (fun c (ae, tp) =>
            let tSlots := ExtType.linSlots tc.structs tc.enums tp.ty
            if prodLin c ae != (tSlots > 0) then none else chkExpr c ae false tSlots) ctx0 with
        | some cFin => cFin.localUses.all (fun p => p.2.1 + p.2.2 == 1) | none => false)
  d.params.all (fun p => !ExtType.isLinearIn d.structs d.enums p.ty) &&
  extDefsLinearOk d.structs d.enums d.defs d.params ((d.exposedHandlers.map (fun eh => eh.params.map (·.name))).flatten) &&
  uniqueIdsOk && childrenOk && childEffLinearOk && routesOk && exposedEffsOk && exposedHandlersOk
/-- Core #3 linear resource well-formedness check for a `ExtCrnSpec`. -/
def extCrnLinearOk (d : ExtCrnSpec) : Bool :=
  extMachineLinearOk d.toMachineView
/-- Unified Core #3 linear resource well-formedness predicate across all 7 `ExtSpec` kinds. -/
def extSpecLinearOk : ExtSpec → Bool
  | .pure d     => extPureLinearOk d
  | .machine d  => extMachineLinearOk d
  | .stream d   => extStreamLinearOk d
  | .relate d   => extRelateLinearOk d
  | .protocol d => extMachineLinearOk d.toMachineSpec
  | .compose d  => extComposeLinearOk d
  | .crn d      => extCrnLinearOk d

/-! Section 6: Top-Level Constitutional Predicates (`TotalCorrectExtSpec`, `WithinBudgetExtSpec`, `NonVacuousExt`, `SpecImpossibleExt`) -/
/-- Initial RV64IM machine state for a `ExtComposeSpec` step, setting `ramEnd := EXT_RAM_END` (`0x40030000`) and threading explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initExtComposeState (d : ExtComposeSpec) (words : List InstWord)
    (st : List (List ExtVal)) (cmd : Word) (args : List ExtVal)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let ehParams := (lookupExtExposedHandler d.exposedHandlers cmd.toNat).map (·.params) |>.getD []
  let (a0, a1, a2, extraWords) := encodeExtHandlerArgs d.structs d.enums ehParams args
  { initMachineState words (encodeExtComposeState d st ++ extraWords) cmd a0 a1 a2 hwEnt hwOpst with
    ramEnd := EXT_RAM_END }
/-- Behavioral total correctness obligation for a `ExtMachineSpec`: enforces Core #3 linear resource discipline (`extMachineLinearOk`), hyperproperties & DeclassifyingNI (aligned on `tape`), backdoor-free self-stabilization, external port contracts, multi-step trace invariance (`happens_before`), and per-step RV64IM execution universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def TotalCorrectExtMachine (d : ExtMachineSpec) (words : List InstWord) (cb : CostBound)
    (hooks : DomainHooks := {}) : Prop :=
  cb.valid ∧
  words.length ≤ MAX_CODE_WORDS ∧
  extMachineLinearOk d = true ∧
  extMachineHyperObligation d words hooks ∧
  extMachineRecoverObligation d words cb hooks ∧
  extMachineExternObligation d hooks ∧
  (∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst)
     (st : List ExtVal) (tr : List ExtEffectEvent) (cmd : Word) (args : List ExtVal)
     (steps : Nat) (s' : MachineState) (out : ExtMachineOut),
    ReachableTraceFromInitExt d st tr hooks →
    extCmdArgsValid d cmd args →
    if d.entropies.isEmpty then
      stepN steps (initExtMachineState d words st cmd args none hwEnt hwOpst) = some s' →
      s'.pc = HALT_ADDR →
      decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out →
      extMachineDomainTrace d out.postState (tr ++ out.effects) hooks
    else
      ∀ tape : EntropyTape,
        stepN steps (initExtMachineState d words st cmd args (some tape) hwEnt hwOpst) = some s' →
        s'.pc = HALT_ADDR →
        decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out →
        extMachineDomainTrace d out.postState (tr ++ out.effects) hooks) ∧
  (∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal)
     (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    extMachineDomain d st hooks →
    extCmdArgsValid d cmd args →
    if d.entropies.isEmpty then
      ∃ steps s' out,
        stepN steps (initExtMachineState d words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (extMachineStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out ∧
        extMachineDomain d out.postState hooks ∧
        denoteExtMachineValid d st cmd args out none [] hooks
    else
      ∀ tape : EntropyTape,
        ∃ steps s' out,
          stepN steps (initExtMachineState d words st cmd args (some tape) hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (extMachineStateSize d)) ∧
          (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
          decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out ∧
          extMachineDomain d out.postState hooks ∧
          denoteExtMachineValid d st cmd args out (some tape) [] hooks)
/-- Unified behavioral total correctness obligation (`BehaviorId` layer) across ALL v3, v4, and v5+ specification kinds (`pure`, `machine`, `stream`, `relate`, `protocol`, `compose`, `crn`), strictly grounded in deterministic RV64IM execution (`stepN` & `stepNWithObs`), universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)` (closing C-1), with extended `EXT_RAM_END` (`0x40030000`) frames (closing H-1) and ZERO deploy-only bounds! -/
def TotalCorrectExtSpec (spec : ExtSpec) (words : List InstWord) (cb : CostBound)
    (hooks : DomainHooks := {}) : Prop :=
  match spec with
  | .pure d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    extSpecLinearOk (.pure d) = true ∧
    extPureHyperObligation d words hooks ∧
    (∀ (inp : List ExtVal) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extPureDomain d inp hooks →
      (extPureEncodeInputs d inp).1.length ≤ EXT_IN_MAX_WORDS ∧
      (extPureEncodeInputs d inp).2.length ≤ 5 ∧
      if d.entropies.isEmpty then
        ∃ steps s' out,
          stepN steps (initExtPureState d words inp none hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (extPureInputSize d inp)) ∧
          decodeExtPureOut d s' = some out ∧
          extPureSpecHolds d inp out none hooks
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initExtPureState d words inp (some tape) hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (extPureInputSize d inp)) ∧
            decodeExtPureOut d s' = some out ∧
            extPureSpecHolds d inp out (some tape) hooks)
  | .machine d => TotalCorrectExtMachine d words cb hooks
  | .stream d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    extSpecLinearOk (.stream d) = true ∧
    d.productive = true ∧
    (∃ initSt, extStreamInitState d hooks = some initSt ∧ extStreamDomain d initSt hooks) ∧
    extStreamHyperObligation d words hooks ∧
    (∀ (st inp : List ExtVal) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extStreamDomain d st hooks →
      if d.entropies.isEmpty then
        extStreamInputsAdmissible d st inp none hooks →
        ∃ steps s' st' out,
          stepN steps (initExtStreamState d words st inp none hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (extStreamInputSize d inp)) ∧
          (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
          (extStmtsHasEmit d.chunkStmts = false → s'.getReg .x12 = 0#64) ∧
          decodeExtStreamOut d s' = some (st', out) ∧
          extStreamDomain d st' hooks ∧
          extStreamStepValid d st inp st' out none
            (readEffects s'.mem (s'.getReg .x12).toNat)
            hooks
      else
        ∀ tape : EntropyTape,
          extStreamInputsAdmissible d st inp (some tape) hooks →
          ∃ steps s' st' out,
            stepN steps (initExtStreamState d words st inp (some tape) hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (extStreamInputSize d inp)) ∧
            (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
            (extStmtsHasEmit d.chunkStmts = false → s'.getReg .x12 = 0#64) ∧
            decodeExtStreamOut d s' = some (st', out) ∧
            extStreamDomain d st' hooks ∧
            extStreamStepValid d st inp st' out (some tape)
              (readEffects s'.mem (s'.getReg .x12).toNat)
              hooks)
  | .relate d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    extSpecLinearOk (.relate d) = true ∧
    -- 1. Forward & inverse execution on all related pairs across ALL Zkr hardware entropy tapes
    (∀ (a b : ExtVal) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extRelateHolds d a b hooks →
      let sz := max (extRelateValSize a) (extRelateValSize b)
      (∃ stepsF sF,
        stepN stepsF (initExtRelateState d words false a hwEnt hwOpst) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval sz) ∧
        decodeExtRelateOut d false sF = some (0#64, some b)) ∧
      (∃ stepsI sI,
        stepN stepsI (initExtRelateState d words true b hwEnt hwOpst) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval sz) ∧
        decodeExtRelateOut d true sI = some (0#64, some a))) ∧
    -- 2. Mandatory clean rejection (`status = 1#64`) within `cb` on ALL invalid / non-canonical inputs
    (∀ (a : ExtVal) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      ExtVal.hasType d.structs d.enums a d.lhs.ty →
      (¬ ∃ b : ExtVal, extRelateHolds d a b hooks) →
      ∃ stepsF sF,
        stepN stepsF (initExtRelateState d words false a hwEnt hwOpst) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval (extRelateValSize a)) ∧
        decodeExtRelateOut d false sF = some (1#64, none)) ∧
    (∀ (b : ExtVal) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      ExtVal.hasType d.structs d.enums b d.rhs.ty →
      (¬ ∃ a : ExtVal, extRelateHolds d a b hooks) →
      ∃ stepsI sI,
        stepN stepsI (initExtRelateState d words true b hwEnt hwOpst) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval (extRelateValSize b)) ∧
        decodeExtRelateOut d true sI = some (1#64, none)) ∧
    -- 3. `RoundTripSound` bound DIRECTLY to binary-backed `extRelateRunBin` across ALL Zkr tapes
    (∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      WrelaCore.Core.RelationsAndOwnership.RoundTripSound
        { rel := fun a b => extRelateHolds d a b hooks
          fwd := fun v => extRelateRunBin d words cb false v hwEnt hwOpst
          inv := fun v => extRelateRunBin d words cb true v hwEnt hwOpst }) ∧
    -- 4. Evaluate EVERY declared `roundtrip` clause against `words` across ALL Zkr tapes
    (∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst), ∀ rt ∈ d.roundtrips,
      let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
      let envRt : ExtEnv :=
        { vars      := paramBs
          oldVars   := paramBs
          defs      := d.defs
          structs   := d.structs
          enums     := d.enums
          relateFwd := some (fun v => extRelateRunBin d words cb false v hwEnt hwOpst)
          relateInv := some (fun v => extRelateRunBin d words cb true v hwEnt hwOpst)
          hooks     := hooks }
      evalExtPred envRt rt.body)
  | .protocol d =>
    d.roles ≠ [] ∧
    TotalCorrectExtMachine d.toMachineSpec words cb hooks
  | .compose d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.children ≠ [] ∧
    d.maxHops ≤ MAX_HOPS_LIMIT ∧
    extSpecLinearOk (.compose d) = true ∧
    (∀ (st : List (List ExtVal)) (cmd : Word) (args : List ExtVal)
       (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extComposeDomain d st hooks →
      extComposeCmdArgsValid d cmd args →
      ∃ steps s' out,
        stepN steps (initExtComposeState d words st cmd args hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (extComposeStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeExtComposeOut d cmd s' = some out ∧
        extComposeDomain d out.postState hooks ∧
        denoteExtComposeValid d st cmd args out hooks)
  | .crn d =>
    cb.valid ∧
    words.length ≤ MAX_CODE_WORDS ∧
    d.populations ≠ [] ∧
    d.rules ≠ [] ∧
    extCrnRulesWellFormed d ∧
    extSpecLinearOk (.crn d) = true ∧
    (∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal)
       (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extCrnDomain d st hooks →
      extCmdArgsValid d.toMachineView cmd args →
      ∃ steps s' out,
        stepN steps (initExtMachineState d.toMachineView words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (extCrnStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeExtMachineOut d.toMachineView (extCmdOkTy d.toMachineView cmd) s' = some out ∧
        extCrnDomain d out.postState hooks ∧
        denoteExtCrnValid d st cmd args out hooks)
/-- Admission requires the syntax check for all spec kinds. For an independent bound
    on decoded machine results see `TotalCorrectExtMachine.slot_bound`. -/
theorem totalCorrectExtSpec_implies_linearOk {spec : ExtSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks} (h : TotalCorrectExtSpec spec words cb hooks) :
    extSpecLinearOk spec = true := by
  cases spec with
  | pure _ => exact h.2.2.1
  | machine _ => exact h.2.2.1
  | stream _ => exact h.2.2.1
  | relate _ => exact h.2.2.1
  | protocol _ => exact h.2.2.2.1
  | compose _ => exact h.2.2.2.2.1
  | crn _ => exact h.2.2.2.2.2.1
/-- Canonical `[lo, hi]` input/state size range for deploy-layer budget evaluation. For `.relate d`, spans `(min loL loR, max hiL hiR)` matching `max(|a|, |b|)`. -/
def extSpecSizeRange : ExtSpec → Nat × Nat
  | .pure d =>
    match d.inputs.find? (fun p =>
      match p.ty.unwrapGraded with
      | .bytes _ _ | .array _ _ _ => true
      | _                         => false) with
    | some p => extTypeSizeRange p.ty
    | none   => (1, 1)
  | .machine d =>
    let sz := extMachineStateSize d
    (sz, sz)
  | .stream d =>
    match d.inputs.find? (fun p =>
      match p.ty.unwrapGraded with
      | .bytes _ _ | .array _ _ _ => true
      | _                         => false) with
    | some p => extTypeSizeRange p.ty
    | none   => (1, 1)
  | .relate d =>
    let (loL, hiL) := extTypeSizeRange d.lhs.ty
    let (loR, hiR) := extTypeSizeRange d.rhs.ty
    (min loL loR, max hiL hiR)
  | .protocol d =>
    let sz := extMachineStateSize d.toMachineSpec
    (sz, sz)
  | .compose d =>
    let sz := extComposeStateSize d
    (sz, sz)
  | .crn d =>
    let sz := extCrnStateSize d
    (sz, sz)
/-- Strictly deploy-layer budget admissibility obligation (`DeployId` layer). Preserves the exact 3-argument signature `(spec, deploy, cb)` for all emitted `Challenge.lean` files while genuinely enforcing: - `deploy.stepBudget`, `streamWithinSteps`, `encodeStepBudget`, `decodeStepBudget` over `[lo, hi]` - `expectedStepsNum / expectedStepsDen` (`cb.totalSteps n * den ≤ num` over `[lo, hi]`) and optional `expectedStepBudget` - Semantic effect count bound (`out.effects.length ≤ deploy.maxEffects`) across every valid machine/protocol/compose/crn transition (which together with `TotalCorrectExtSpec` proves `(s'.getReg .x12).toNat ≤ deploy.maxEffects` on `words`!). -/
def WithinBudgetExtSpec (spec : ExtSpec) (deploy : DeployBudgetExtSpec) (cb : CostBound)
    (hooks : DomainHooks := {}) : Prop :=
  let (lo, hi) := extSpecSizeRange spec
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
   | some num, some den => 0 < num ∧ 0 < den ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n * den ≤ num
   | none, none         => True
   | _, _               => False) ∧
  (match deploy.expectedStepBudget with
   | some eb => eb.valid ∧ ∀ n, lo ≤ n → n ≤ hi → cb.totalSteps n ≤ eb.eval n
   | none    => True) ∧
  (match spec with
   | .machine d =>
     if d.entropies.isEmpty then
       ∀ st cmd args out,
         extMachineDomain d st hooks → extCmdArgsValid d cmd args →
         denoteExtMachineValid d st cmd args out none [] hooks →
         out.effects.length ≤ deploy.maxEffects
     else
       ∀ tape st cmd args out,
         extMachineDomain d st hooks → extCmdArgsValid d cmd args →
         denoteExtMachineValid d st cmd args out (some tape) [] hooks →
         out.effects.length ≤ deploy.maxEffects
   | .protocol d =>
     ∀ st cmd args out,
       extMachineDomain d.toMachineSpec st hooks → extCmdArgsValid d.toMachineSpec cmd args →
       denoteExtMachineValid d.toMachineSpec st cmd args out none [] hooks →
       out.effects.length ≤ deploy.maxEffects
   | .compose d =>
     ∀ st cmd args out,
       extComposeDomain d st hooks → extComposeCmdArgsValid d cmd args →
       denoteExtComposeValid d st cmd args out hooks →
       out.effects.length ≤ deploy.maxEffects
   | .crn d =>
     ∀ st cmd args out,
       extCrnDomain d st hooks → extCmdArgsValid d.toMachineView cmd args →
       denoteExtCrnValid d st cmd args out hooks →
       out.effects.length ≤ deploy.maxEffects
   | _ => True)
/-- Direct binary-level effect-count deploy budget obligation: asserts that every halted RV64IM transition of `words` emits at most `deploy.maxEffects` effects (`(s'.getReg .x12).toNat ≤ deploy.maxEffects`) across ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def WithinEffectBudgetExtSpec (spec : ExtSpec) (deploy : DeployBudgetExtSpec)
    (words : List InstWord) (hooks : DomainHooks := {}) : Prop :=
  match spec with
  | .machine d =>
    ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extMachineDomain d st hooks → extCmdArgsValid d cmd args →
      if d.entropies.isEmpty then
        ∃ steps s',
          stepN steps (initExtMachineState d words st cmd args none hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          (s'.getReg .x12).toNat ≤ deploy.maxEffects
      else
        ∀ tape : EntropyTape,
          ∃ steps s',
            stepN steps (initExtMachineState d words st cmd args (some tape) hwEnt hwOpst) = some s' ∧
            s'.pc = HALT_ADDR ∧
            (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | .protocol d =>
    ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extMachineDomain d.toMachineSpec st hooks → extCmdArgsValid d.toMachineSpec cmd args →
      ∃ steps s',
        stepN steps (initExtMachineState d.toMachineSpec words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | .compose d =>
    ∀ (st : List (List ExtVal)) (cmd : Word) (args : List ExtVal)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extComposeDomain d st hooks → extComposeCmdArgsValid d cmd args →
      ∃ steps s',
        stepN steps (initExtComposeState d words st cmd args hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | .crn d =>
    ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal)
      (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      extCrnDomain d st hooks → extCmdArgsValid d.toMachineView cmd args →
      ∃ steps s',
        stepN steps (initExtMachineState d.toMachineView words st cmd args none hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        (s'.getReg .x12).toNat ≤ deploy.maxEffects
  | _ => True
/-- Direct randomized expected-step deploy budget obligation over any `FinDist EntropyTape` grounded in `WrelaCore.Core.HyperProbReflect.expectedSteps` and `NNRat.le`, universally quantified over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def WithinExpectedStepsExtSpec (spec : ExtSpec) (deploy : DeployBudgetExtSpec)
    (words : List InstWord) (tapeD : FinDist EntropyTape)
    (hooks : DomainHooks := {}) : Prop :=
  match spec, deploy.expectedStepsNum, deploy.expectedStepsDen with
  | .pure d, some num, some den =>
    ∃ (hden : 0 < den) (stepsOf : List ExtVal → EntropyTape → Nat),
      (∀ (inp : List ExtVal) (tape : EntropyTape) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
        extPureDomain d inp hooks →
        ∃ s', stepN (stepsOf inp tape)
          (initExtPureState d words inp (if d.entropies.isEmpty then none else some tape) hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR) ∧
      ExpectedStepsBound (fun inp => extPureDomain d inp hooks) tapeD stepsOf (fun _ => ⟨num, den, hden⟩)
  | _, _, _ => True
/-- Per-guard non-tautology & per-branch non-deadness witness for a `ExtMachineSpec` handler: - Every individual `.req cond` must fail cleanly (`evalExtPredFalse`) on some well-typed `(st, args)` reaching it (blocking dead `require true` guards!). - Every `.ifElse cond t e` must reach BOTH `true` and `false` branches on well-typed `(st, args)` (blocking dead branches while preserving `recover` branches unreachable from clean `init`!). -/
def extStmtsGuardsNonDead (d : ExtMachineSpec) (h : ExtHandlerDef)
    (hooks : DomainHooks := {}) (pfx : List ExtStmt) : List ExtStmt → Prop
  | [] => True
  | .req cond :: rest =>
    (∃ st args tape envMid em dec pers,
      d.entropies.isEmpty = tape.isNone ∧
      extStatesMatchVals d.structs d.enums d.states st ∧
      extDeclsMatchVals d.structs d.enums h.params args ∧
      ExecExtStmts (extHandlerEnv0 d h st args tape [] hooks) pfx (.cont envMid em dec pers) ∧
      evalExtPredFalse envMid cond) ∧
    extStmtsGuardsNonDead d h hooks (pfx ++ [.req cond]) rest
  | .ifElse cond t e :: rest =>
    (∃ st args tape envMid em dec pers,
      d.entropies.isEmpty = tape.isNone ∧
      extStatesMatchVals d.structs d.enums d.states st ∧
      extDeclsMatchVals d.structs d.enums h.params args ∧
      ExecExtStmts (extHandlerEnv0 d h st args tape [] hooks) pfx (.cont envMid em dec pers) ∧
      evalExtPred envMid cond) ∧
    (∃ st args tape envMid em dec pers,
      d.entropies.isEmpty = tape.isNone ∧
      extStatesMatchVals d.structs d.enums d.states st ∧
      extDeclsMatchVals d.structs d.enums h.params args ∧
      ExecExtStmts (extHandlerEnv0 d h st args tape [] hooks) pfx (.cont envMid em dec pers) ∧
      evalExtPredFalse envMid cond) ∧
    extStmtsGuardsNonDead d h hooks (pfx ++ [.req cond]) t ∧
    extStmtsGuardsNonDead d h hooks (pfx ++ [.req (.unOp .not cond)]) e ∧
    extStmtsGuardsNonDead d h hooks (pfx ++ [.ifElse cond t e]) rest
  | s :: rest => extStmtsGuardsNonDead d h hooks (pfx ++ [s]) rest
/-- Anti-vacuity obligation for a `ExtMachineSpec`: - Domain-totality on `d.invariants` (no `.err`/fuel exhaustion silently dropping states!) - Reachable accepting witness for every handler (aligned with `d.entropies`) - Reachable explicit guard-rejection witness (`denoteExtMachineRejectViaGuard`) AND per-guard/branch non-deadness (`extStmtsGuardsNonDead`) for every guarded handler! -/
def NonVacuousExtMachine (d : ExtMachineSpec) (hooks : DomainHooks := {}) : Prop :=
  d.handlers ≠ [] ∧
  (∀ st, extStatesMatchVals d.structs d.enums d.states st →
    ∀ inv ∈ d.invariants, evalExtPredTotal (extMachineStateEnv d st [] none [] hooks) inv) ∧
  (∃ initSt, extMachineInitState d hooks = some initSt ∧ extMachineDomain d initSt hooks) ∧
  ∀ h ∈ d.handlers,
    (∃ st args tape out,
      d.entropies.isEmpty = tape.isNone ∧
      ReachableFromInitExt d st hooks ∧
      extDeclsMatchVals d.structs d.enums h.params args ∧
      denoteExtMachineValid d st (BitVec.ofNat 64 h.cmdId) args out tape [] hooks ∧
      out.status = 0#64 ∧
      extMachineDomain d out.postState hooks) ∧
    (extHandlerHasGuards h = true →
      (∃ st args tape,
        d.entropies.isEmpty = tape.isNone ∧
        ReachableFromInitExt d st hooks ∧
        extDeclsMatchVals d.structs d.enums h.params args ∧
        denoteExtMachineRejectViaGuard d st h args tape hooks) ∧
      extStmtsGuardsNonDead d h hooks [] h.stmts)
/-- Helper: check if an exposed handler on `ExtComposeSpec` delegates to a guarded child handler. -/
private def extComposeExposedHasGuards (d : ExtComposeSpec) (eh : ExtExposedHandler) : Bool :=
  match d.children.find? (fun c => c.1 == eh.targetAlias) with
  | none => false
  | some (_, child) =>
    match child.handlers.find? (fun h => h.name == eh.targetCmd) with
    | some h => extHandlerHasGuards h
    | none   => false
/-- Constitutional anti-vacuity obligation (`NonVacuousExt`) across all 7 spec kinds: - Enforces domain-totality (`evalExtPredTotal`, blocking `.err` domain shrinking) on all 7 kinds. - Enforces reachability (`Reachable*FromInitExt`) across `machine`, `stream`, `protocol`, `compose`, `crn`. - Blocks dead `require true` guards, dead `if` branches, tautological `relate` specs, unexercised CRN rules, non-productive streams, and empty/tautological `ensures`. -/
def NonVacuousExt (spec : ExtSpec) (hooks : DomainHooks := {}) : Prop :=
  match spec with
  | .pure d =>
    d.ensures ≠ [] ∧
    d.outputs ≠ [] ∧
    (∀ inp, extDeclsMatchVals d.structs d.enums d.inputs inp →
      ∀ req ∈ d.requires, evalExtPredTotal (extPureEnv d inp [] none hooks) req) ∧
    (∃ inp tape outGood,
      d.entropies.isEmpty = tape.isNone ∧
      extPureDomain d inp hooks ∧ extPureSpecHolds d inp outGood tape hooks) ∧
    (∃ inp tape outBad,
      d.entropies.isEmpty = tape.isNone ∧
      extPureDomain d inp hooks ∧
      extDeclsMatchVals d.structs d.enums d.outputs outBad ∧
      ¬ extPureEnsuresHolds d inp outBad tape hooks)
  | .machine d => NonVacuousExtMachine d hooks
  | .stream d =>
    d.productive = true ∧
    d.outputs ≠ [] ∧
    (∀ st, extStatesMatchVals d.structs d.enums d.states st →
      ∀ inv ∈ d.invariants, evalExtPredTotal (extStreamStateEnv d st none hooks) inv) ∧
    (∀ st inp tape,
      d.entropies.isEmpty = tape.isNone →
      ReachableStreamFromInitExt d st hooks → extDeclsMatchVals d.structs d.enums d.inputs inp →
      let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
      let entBs := extEntropyBindings d.entropies tape
      let stBs := d.states.zipWith (fun sd v => (sd.name, v)) st
      let inBs := d.inputs.zipWith (fun p v => (p.name, v)) inp
      let envReq : ExtEnv :=
        { locals := inBs, vars := stBs ++ entBs ++ paramBs,
          oldVars := stBs ++ entBs ++ paramBs,
          defs := d.defs, structs := d.structs, enums := d.enums,
          hooks := hooks }
      (∀ req ∈ d.requires, evalExtPredTotal envReq req) ∧
      (∀ req ∈ (extStreamSplitLeadingReqs d.chunkStmts).1, evalExtPredTotal envReq req)) ∧
    (∃ initSt, extStreamInitState d hooks = some initSt ∧ extStreamDomain d initSt hooks) ∧
    (∃ st inp tape st' outGood,
      d.entropies.isEmpty = tape.isNone ∧
      ReachableStreamFromInitExt d st hooks ∧
      extStreamInputsAdmissible d st inp tape hooks ∧
      (∃ em : List EffectRecord, em.length ≤ MAX_EFFECTS ∧ extStreamStepValid d st inp st' outGood tape em hooks) ∧
      extStreamDomain d st' hooks) ∧
    (∃ st inp tape st' outBad,
      d.entropies.isEmpty = tape.isNone ∧
      ReachableStreamFromInitExt d st hooks ∧
      extStreamInputsAdmissible d st inp tape hooks ∧
      extStreamDomain d st' hooks ∧
      extDeclsMatchVals d.structs d.enums d.outputs outBad ∧
      (∀ em, ¬ extStreamStepValid d st inp st' outBad tape em hooks))
  | .relate d =>
    d.ensures ≠ [] ∧
    (∀ a b, ExtVal.hasType d.structs d.enums a d.lhs.ty →
      ExtVal.hasType d.structs d.enums b d.rhs.ty →
      let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
      let env : ExtEnv :=
        { vars := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
          oldVars := [(d.lhs.name, a), (d.rhs.name, b)] ++ paramBs
          defs := d.defs, structs := d.structs, enums := d.enums, hooks := hooks }
      ∀ req ∈ d.requires, evalExtPredTotal env req) ∧
    (∃ a b, extRelateHolds d a b hooks) ∧
    (∃ a bBad,
      extParamsValid d.structs d.enums d.defs d.params hooks ∧
      ExtVal.hasType d.structs d.enums a d.lhs.ty ∧
      ExtVal.hasType d.structs d.enums bBad d.rhs.ty ∧
      (let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
       let env : ExtEnv :=
         { vars := [(d.lhs.name, a), (d.rhs.name, bBad)] ++ paramBs
           oldVars := [(d.lhs.name, a), (d.rhs.name, bBad)] ++ paramBs
           defs := d.defs, structs := d.structs, enums := d.enums, hooks := hooks }
       ∀ req ∈ d.requires, evalExtPred env req) ∧
      ¬ extRelateHolds d a bBad hooks)
  | .protocol d =>
    d.roles ≠ [] ∧
    NonVacuousExtMachine d.toMachineSpec hooks
  | .compose d =>
    d.children ≠ [] ∧
    d.exposedHandlers ≠ [] ∧
    (∀ st, st.length = d.children.length →
      (∀ (i : Nat) (hc : i < d.children.length) (hs : i < st.length),
        extStatesMatchVals (extComposeChildSpec d (d.children[i]'hc).2).structs
          (extComposeChildSpec d (d.children[i]'hc).2).enums
          (d.children[i]'hc).2.states (st[i]'hs)) →
      ∀ inv ∈ d.invariants, evalExtPredTotal (extComposeEnv d st [] hooks) inv) ∧
    (∀ c ∈ d.children, NonVacuousExtMachine (extComposeChildSpec d c.2) hooks) ∧
    (∃ initSt, extComposeInitState d hooks = some initSt ∧ extComposeDomain d initSt hooks) ∧
    (∀ eh ∈ d.exposedHandlers,
      (∃ st args out,
        ReachableComposeFromInitExt d st hooks ∧
        extDeclsMatchVals d.structs d.enums eh.params args ∧
        denoteExtComposeValid d st (BitVec.ofNat 64 eh.cmdId) args out hooks ∧
        out.status = 0#64 ∧
        extComposeDomain d out.postState hooks) ∧
      (extComposeExposedHasGuards d eh = true →
        ∃ st args out,
          ReachableComposeFromInitExt d st hooks ∧
          extDeclsMatchVals d.structs d.enums eh.params args ∧
          denoteExtComposeValid d st (BitVec.ofNat 64 eh.cmdId) args out hooks ∧
          out.status = 1#64 ∧
          extComposeDomain d out.postState hooks)) ∧
    (d.ensures ≠ [] →
      ∃ stBad,
        stBad.length = d.children.length ∧
        (∀ (i : Nat) (hc : i < d.children.length) (hs : i < stBad.length),
          extStatesMatchVals (extComposeChildSpec d (d.children[i]'hc).2).structs
            (extComposeChildSpec d (d.children[i]'hc).2).enums
            (d.children[i]'hc).2.states (stBad[i]'hs)) ∧
        ¬ (∀ ens ∈ d.ensures, evalExtPred (extComposeEnv d stBad [] hooks) ens))
  | .crn d =>
    d.populations ≠ [] ∧
    d.rules ≠ [] ∧
    d.handlers ≠ [] ∧
    extCrnRulesWellFormed d ∧
    (∀ st, extStatesMatchVals d.structs d.enums (extCrnAllStates d) st →
      ∀ inv ∈ d.invariants, evalExtPredTotal (extMachineStateEnv d.toMachineView st [] none d.rules hooks) inv) ∧
    (∃ initSt, extCrnInitState d hooks = some initSt ∧ extCrnDomain d initSt hooks) ∧
    (∀ h ∈ d.handlers,
      (∃ st args out,
        ReachableCrnFromInitExt d st hooks ∧
        extDeclsMatchVals d.structs d.enums h.params args ∧
        denoteExtCrnValid d st (BitVec.ofNat 64 h.cmdId) args out hooks ∧
        out.status = 0#64 ∧
        extCrnDomain d out.postState hooks) ∧
      (extHandlerHasGuards h = true →
        ∃ st args out,
          ReachableCrnFromInitExt d st hooks ∧
          extDeclsMatchVals d.structs d.enums h.params args ∧
          denoteExtCrnValid d st (BitVec.ofNat 64 h.cmdId) args out hooks ∧
          out.status = 1#64 ∧
          extCrnDomain d out.postState hooks)) ∧
    (d.ensures ≠ [] →
      ∃ stBad,
        extStatesMatchVals d.structs d.enums (extCrnAllStates d) stBad ∧
        ¬ (∀ ens ∈ d.ensures, evalExtPred (extMachineStateEnv d.toMachineView stBad [] none d.rules hooks) ens)) ∧
    (let species := extCrnSpeciesNames d
     species ≠ [] →
       ∃ st cmd args out pi r v1 v2,
         ReachableCrnFromInitExt d st hooks ∧
         extCmdArgsValid d.toMachineView cmd args ∧
         denoteExtCrnValid d st cmd args out hooks ∧
         out.status = 0#64 ∧
         pi < d.populations.length ∧
         r ∈ d.rules ∧
         st[pi]? = some v1 ∧
         out.postState[pi]? = some v2 ∧
         hooks.applyCrnRule species r v1 = some v2)
/-- CAS refutation predicate for a `ExtMachineSpec` (covering unsatisfiable transitions, unsatisfiable extern port obligations, secrecy/declassification conflicts, and vacuity). -/
def SpecImpossibleExtMachine (d : ExtMachineSpec) (hooks : DomainHooks := {}) : Prop :=
  (∃ (st : List ExtVal) (cmd : Word) (args : List ExtVal),
    extMachineDomain d st hooks ∧
    extCmdArgsValid d cmd args ∧
    if d.entropies.isEmpty then
      ∀ out : ExtMachineOut, ¬ (denoteExtMachineValid d st cmd args out none [] hooks ∧ extMachineDomain d out.postState hooks)
    else
      ∃ tape : EntropyTape,
        ∀ out : ExtMachineOut, ¬ (denoteExtMachineValid d st cmd args out (some tape) [] hooks ∧ extMachineDomain d out.postState hooks)) ∨
  ¬ extMachineExternObligation d hooks ∨
  (extMachineHasSecret d = true ∧
    ∃ (c1 c2 : ExtMachineCall),
      extMachinePublicEq d c1 c2 hooks ∧
      if d.entropies.isEmpty then
        extMachineDeclassify d c1 none hooks = extMachineDeclassify d c2 none hooks ∧
        ∀ out1 out2 : ExtMachineOut,
          denoteExtMachineValid d c1.st c1.cmd c1.args out1 none [] hooks →
          denoteExtMachineValid d c2.st c2.cmd c2.args out2 none [] hooks →
          out1.status ≠ out2.status ∨
          projectPublicState d.structs d.enums d.states out1.postState ≠
            projectPublicState d.structs d.enums d.states out2.postState ∨
          out1.reply.map (projectPublicVal d.structs d.enums (extCmdOkTy d c1.cmd)) ≠
            out2.reply.map (projectPublicVal d.structs d.enums (extCmdOkTy d c1.cmd))
      else
        ∃ tape : EntropyTape,
          extMachineDeclassify d c1 (some tape) hooks = extMachineDeclassify d c2 (some tape) hooks ∧
          ∀ out1 out2 : ExtMachineOut,
            denoteExtMachineValid d c1.st c1.cmd c1.args out1 (some tape) [] hooks →
            denoteExtMachineValid d c2.st c2.cmd c2.args out2 (some tape) [] hooks →
            out1.status ≠ out2.status ∨
            projectPublicState d.structs d.enums d.states out1.postState ≠
              projectPublicState d.structs d.enums d.states out2.postState ∨
            out1.reply.map (projectPublicVal d.structs d.enums (extCmdOkTy d c1.cmd)) ≠
              out2.reply.map (projectPublicVal d.structs d.enums (extCmdOkTy d c1.cmd))) ∨
  ¬ NonVacuousExtMachine d hooks
/-- Constitutional CAS refutation predicate (`SpecImpossibleExt`) across all 7 spec kinds (including `¬ NonVacuousExt (.pure d)` and secrecy conflicts!). -/
def SpecImpossibleExt (spec : ExtSpec) (hooks : DomainHooks := {}) : Prop :=
  match spec with
  | .pure d =>
    (∃ inp : List ExtVal,
      extPureDomain d inp hooks ∧
      if d.entropies.isEmpty then
        ∀ out : List ExtVal, ¬ extPureSpecHolds d inp out none hooks
      else
        ∃ tape : EntropyTape, ∀ out : List ExtVal, ¬ extPureSpecHolds d inp out (some tape) hooks) ∨
    (extPureHasSecret d = true ∧
      ∃ in1 in2 : List ExtVal,
        extPureDomain d in1 hooks ∧ extPureDomain d in2 hooks ∧
        projectPublicDecls d.structs d.enums d.inputs in1 =
          projectPublicDecls d.structs d.enums d.inputs in2 ∧
        if d.entropies.isEmpty then
          ∀ out1 out2 : List ExtVal,
            extPureSpecHolds d in1 out1 none hooks →
            extPureSpecHolds d in2 out2 none hooks →
            projectPublicDecls d.structs d.enums d.outputs out1 ≠
              projectPublicDecls d.structs d.enums d.outputs out2
        else
          ∃ tape : EntropyTape,
            ∀ out1 out2 : List ExtVal,
              extPureSpecHolds d in1 out1 (some tape) hooks →
              extPureSpecHolds d in2 out2 (some tape) hooks →
              projectPublicDecls d.structs d.enums d.outputs out1 ≠
                projectPublicDecls d.structs d.enums d.outputs out2) ∨
    ¬ NonVacuousExt (.pure d) hooks
  | .machine d => SpecImpossibleExtMachine d hooks
  | .stream d =>
    d.productive = false ∨
    (∃ (st inp : List ExtVal),
      extStreamDomain d st hooks ∧
      if d.entropies.isEmpty then
        extStreamInputsAdmissible d st inp none hooks ∧
        ∀ (st' out : List ExtVal) (recs : List EffectRecord),
          ¬ (extStreamStepValid d st inp st' out none recs hooks ∧ extStreamDomain d st' hooks)
      else
        ∃ tape : EntropyTape,
          extStreamInputsAdmissible d st inp (some tape) hooks ∧
          ∀ (st' out : List ExtVal) (recs : List EffectRecord),
            ¬ (extStreamStepValid d st inp st' out (some tape) recs hooks ∧ extStreamDomain d st' hooks)) ∨
    ¬ NonVacuousExt (.stream d) hooks
  | .relate d =>
    (∃ a b1 b2 : ExtVal, extRelateHolds d a b1 hooks ∧ extRelateHolds d a b2 hooks ∧ b1 ≠ b2) ∨
    (∃ a1 a2 b : ExtVal, extRelateHolds d a1 b hooks ∧ extRelateHolds d a2 b hooks ∧ a1 ≠ a2) ∨
    ¬ NonVacuousExt (.relate d) hooks
  | .protocol d => SpecImpossibleExtMachine d.toMachineSpec hooks ∨ d.roles = [] ∨ ¬ NonVacuousExt (.protocol d) hooks
  | .compose d =>
    (∃ (st : List (List ExtVal)) (cmd : Word) (args : List ExtVal),
      extComposeDomain d st hooks ∧
      extComposeCmdArgsValid d cmd args ∧
      ∀ out : ExtComposeOut, ¬ (denoteExtComposeValid d st cmd args out hooks ∧ extComposeDomain d out.postState hooks)) ∨
    ¬ NonVacuousExt (.compose d) hooks
  | .crn d =>
    (∃ (st : List ExtVal) (cmd : Word) (args : List ExtVal),
      extCrnDomain d st hooks ∧
      extCmdArgsValid d.toMachineView cmd args ∧
      ∀ out : ExtMachineOut, ¬ (denoteExtCrnValid d st cmd args out hooks ∧ extCrnDomain d out.postState hooks)) ∨
    ¬ NonVacuousExt (.crn d) hooks

/-! Section 7: Proved Soundness & Anti-Vacuity Meta-Theorems (Zero `sorry`, Zero Custom Axioms) -/
/-- Any loaded program within `MAX_CODE_WORDS` has `none` at `HALT_ADDR`. -/
theorem loadWords_haltAddr_none (words : List InstWord) (hlen : words.length ≤ MAX_CODE_WORDS) :
    loadWords CODE_BASE words HALT_ADDR = none := by
  unfold loadWords
  have hoff : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
  rw [hoff]
  have hge : words.length ≤ 4096 / 4 := by
    unfold MAX_CODE_WORDS at hlen; omega
  simp [List.getElem?_eq_none hge]
/-- Determinism of RV64IM halting states: if `s.code HALT_ADDR = none`, any two executions halting at `HALT_ADDR` take identical step counts and reach the exact same state. -/
theorem stepN_halt_unique {s s1 s2 : MachineState} {k1 k2 : Nat}
    (hcode : s.code HALT_ADDR = none)
    (h1 : stepN k1 s = some s1) (hh1 : s1.pc = HALT_ADDR)
    (h2 : stepN k2 s = some s2) (hh2 : s2.pc = HALT_ADDR) :
    k1 = k2 ∧ s1 = s2 := by
  induction k1 generalizing k2 s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h1; subst h1
    cases k2 with
    | zero => simp only [stepN_zero, Option.some.injEq] at h2; exact ⟨rfl, h2⟩
    | succ m =>
      unfold stepN at h2
      have hnone : step s = none := by
        unfold step; rw [hh1, hcode]
      rw [hnone] at h2; cases h2
  | succ n ih =>
    unfold stepN at h1
    cases hstep : step s with
    | none => rw [hstep] at h1; cases h1
    | some s' =>
      rw [hstep] at h1; dsimp only at h1
      cases k2 with
      | zero =>
        simp only [stepN_zero, Option.some.injEq] at h2; subst h2
        have hnone : step s = none := by
          unfold step; rw [hh2, hcode]
        rw [hnone] at hstep; cases hstep
      | succ m =>
        unfold stepN at h2; rw [hstep] at h2; dsimp only at h2
        have hcode' : s'.code HALT_ADDR = none := by
          rw [step_code hstep]; exact hcode
        obtain ⟨hnm, hsEq⟩ := ih hcode' h1 h2; exact ⟨congrArg Nat.succ hnm, hsEq⟩
/-- Every `stepN` trace lifts to a matching `stepNWithObs` trace. -/
private theorem exists_stepNWithObs_of_stepN {k : Nat} {s s' : MachineState}
    (h : stepN k s = some s') :
    ∃ tr : List ObsEvent, stepNWithObs k s = some (s', tr) := by
  have hfst := stepNWithObs_fst_eq_stepN k s
  rw [h] at hfst
  cases hobs : stepNWithObs k s with
  | none => rw [hobs] at hfst; cases hfst
  | some p =>
    rw [hobs] at hfst; simp only [Option.map_some, Option.some.injEq] at hfst
    exact ⟨p.2, by rw [← hfst]⟩
private theorem projectPublicState_mergeExtStateRegions (structs : List ExtStructDecl) (enums : List ExtEnumDecl) :
    ∀ (states : List ExtStateDecl) (pubs secs st : List ExtVal), mergeExtStateRegions structs enums states pubs secs = some st →
      projectPublicState structs enums (states.filter (fun sd => !sd.ty.isSecretIn structs enums)) pubs =
      projectPublicState structs enums states st
  | [], [], [], st, h => by simp [mergeExtStateRegions] at h; subst h; rfl
  | [], _ :: _, _, _, h | [], _, _ :: _, _, h => by simp [mergeExtStateRegions] at h
  | sd :: rest, pubs, secs, st, h => by
    unfold mergeExtStateRegions at h
    cases hsec : sd.ty.isSecretIn structs enums <;> simp only [hsec, Bool.false_eq_true, ↓reduceIte] at h
    · cases pubs with
      | nil => cases h
      | cons v p' =>
        dsimp only at h
        cases hm : mergeExtStateRegions structs enums rest p' secs with
        | none => rw [hm] at h; cases h
        | some st' =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [List.filter_cons, hsec, Bool.not_false, ↓reduceIte, projectPublicState, List.zip_cons_cons, List.filterMap_cons]
          exact congrArg (projectPublicVal structs enums sd.ty v :: ·) (projectPublicState_mergeExtStateRegions structs enums rest p' secs st' hm)
    · cases secs with
      | nil => cases h
      | cons v s' =>
        dsimp only at h
        cases hm : mergeExtStateRegions structs enums rest pubs s' with
        | none => rw [hm] at h; cases h
        | some st' =>
          rw [hm] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp only [List.filter_cons, hsec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, projectPublicState, List.zip_cons_cons, List.filterMap_cons]
          exact projectPublicState_mergeExtStateRegions structs enums rest pubs s' st' hm
/-- Bridge lemma: `decodeExtMachineOut` matches `extMachineExtractPub` on status, public post-state, and public projected reply! -/
private theorem decodeExtMachineOut_matches_extractPub {d : ExtMachineSpec} {okTy : ExtType}
    {s' : MachineState} {out : ExtMachineOut}
    (hdec : decodeExtMachineOut d okTy s' = some out) :
    (extMachineExtractPub d okTy s').1 = out.status ∧
    (extMachineExtractPub d okTy s').2.1 =
      out.reply.map (projectPublicVal d.structs d.enums okTy) ∧
    (extMachineExtractPub d okTy s').2.2.2.1 =
      some (projectPublicState d.structs d.enums d.states out.postState) := by
  unfold decodeExtMachineOut at hdec; unfold extMachineExtractPub; dsimp only at hdec ⊢; split at hdec
  · cases hdec
  · by_cases hsec : extMachineHasSecretState d = true
    · simp only [hsec, ↓reduceIte] at hdec ⊢
      cases hpub : decodeExtStateFromMem d.structs d.enums (extMachinePublicStates d) PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS with
      | none => rw [hpub] at hdec; cases hdec
      | some pPub =>
        cases hsecS : decodeExtStateFromMem d.structs d.enums (extMachineSecretStates d) SECRET_STATE_BASE s'.mem EXT_SECRET_STATE_MAX_WORDS with
        | none => rw [hpub, hsecS] at hdec; cases hdec
        | some pSec =>
          rw [hpub, hsecS] at hdec; dsimp only at hdec
          cases hm : mergeExtStateRegions d.structs d.enums d.states pPub.1 pSec.1 with
          | none => rw [hm] at hdec; cases hdec
          | some fullSt =>
            rw [hm] at hdec; simp only [Option.map_some] at hdec
            have hproj := projectPublicState_mergeExtStateRegions d.structs d.enums d.states pPub.1 pSec.1 fullSt hm
            cases heff : mapOptionM (decodeExtEffectRecord? d.structs d.enums d.effects)
                (readEffects s'.mem (s'.getReg .x12).toNat) with
            | none => rw [heff] at hdec; cases hdec
            | some effs =>
              rw [heff] at hdec; dsimp only at hdec
              by_cases hst0 : (s'.getReg .x10 == 0#64) = true
              · simp only [hst0, ↓reduceIte] at hdec ⊢
                cases hrep : (if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy then
                    (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
                  else
                    (decodeExtValFromMemAux d.structs d.enums PUBLIC_OUT_BASE s'.mem EXT_PUBLIC_OUT_MAX_WORDS
                      EXT_TYPE_FUEL okTy pPub.2).map Prod.fst) with
                | none => rw [hrep] at hdec; cases hdec
                | some repV =>
                  rw [hrep] at hdec; simp only [Option.some.injEq] at hdec; subst hdec
                  exact ⟨rfl, rfl, congrArg some hproj⟩
              · simp only [hst0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
                by_cases hst1 : (s'.getReg .x10 == 1#64) = true
                · simp only [hst1, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
                  exact ⟨rfl, rfl, congrArg some hproj⟩
                · simp [hst1] at hdec
    · simp only [hsec, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
      cases hst : decodeExtStateFromMem d.structs d.enums d.states OUT_BASE s'.mem EXT_OUT_MAX_WORDS with
      | none => rw [hst] at hdec; cases hdec
      | some p =>
        rw [hst] at hdec; dsimp only at hdec ⊢
        cases heff : mapOptionM (decodeExtEffectRecord? d.structs d.enums d.effects)
            (readEffects s'.mem (s'.getReg .x12).toNat) with
        | none => rw [heff] at hdec; cases hdec
        | some effs =>
          rw [heff] at hdec; dsimp only at hdec
          by_cases hst0 : (s'.getReg .x10 == 0#64) = true
          · simp only [hst0, ↓reduceIte] at hdec ⊢
            cases hrep : (if isExtSingleScalarType d.structs d.enums EXT_TYPE_FUEL okTy then
                (decodeExtVal d.structs d.enums okTy [s'.getReg .x11]).map Prod.fst
              else
                (decodeExtValFromMemAux d.structs d.enums OUT_BASE s'.mem EXT_OUT_MAX_WORDS
                  EXT_TYPE_FUEL okTy p.2).map Prod.fst) with
            | none => rw [hrep] at hdec; cases hdec
            | some repV => rw [hrep] at hdec; simp only [Option.some.injEq] at hdec; subst hdec; simp
          · simp only [hst0, Bool.false_eq_true, ↓reduceIte] at hdec ⊢
            by_cases hst1 : (s'.getReg .x10 == 1#64) = true
            · simp only [hst1, ↓reduceIte, Option.some.injEq] at hdec; subst hdec; simp
            · simp [hst1] at hdec
private theorem specImpossibleExtMachine_blocks
    (d : ExtMachineSpec) {hooks : DomainHooks} (himp : SpecImpossibleExtMachine d hooks)
    (words : List InstWord) (cb : CostBound) :
    ¬ (TotalCorrectExtMachine d words cb hooks ∧ NonVacuousExtMachine d hooks) := by
  rintro ⟨htc, hnv⟩
  rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotExt | ⟨hsec, c1, c2, hpub, hconf⟩ | hnotNv
  · obtain ⟨_, _, _, _, _, _, _, hrun⟩ := htc
    have hstep := hrun st cmd args (fun _ => 0#64) (fun _ => .es16) hdom hargs
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hstep hno; obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hstep
      exact hno out ⟨hval, hpostDom⟩
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep hno; obtain ⟨tape, hnoT⟩ := hno
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ := hstep tape; exact hnoT out ⟨hval, hpostDom⟩
  · exact hnotExt htc.2.2.2.2.2.1
  · obtain ⟨_, _, _, hhyp, _, _, _, hrun⟩ := htc
    have hniAll := hhyp.1
    simp only [hsec, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hniAll
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hniAll hconf; obtain ⟨hdeclEq, hdiff⟩ := hconf
      have hstep1 := hrun c1.st c1.cmd c1.args (fun _ => 0#64) (fun _ => .es16) hpub.1 hpub.2.2.1
      have hstep2 := hrun c2.st c2.cmd c2.args (fun _ => 0#64) (fun _ => .es16) hpub.2.1 hpub.2.2.2.1
      simp only [hent, ↓reduceIte] at hstep1 hstep2; obtain ⟨k1, s1, out1, hr1, hh1, _, _, hd1, _, hv1⟩ := hstep1
      obtain ⟨k2, s2, out2, hr2, hh2, _, _, hd2, _, hv2⟩ := hstep2
      obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1; obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
      have hni := (hniAll (fun _ => 0#64) (fun _ => .es16) c1.cmd).2 c1 c2
        { pubOut := extMachineExtractPub d (extCmdOkTy d c1.cmd) s1, trace := tr1, cost := s1.cost }
        { pubOut := extMachineExtractPub d (extCmdOkTy d c1.cmd) s2, trace := tr2, cost := s2.cost }
        ⟨rfl, hpub⟩ hdeclEq
        ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
        ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
      have hpubEq := hni.1
      have hcmdEq : c1.cmd = c2.cmd := hpub.2.2.2.2.1
      have hm1 := decodeExtMachineOut_matches_extractPub hd1
      have hm2 := decodeExtMachineOut_matches_extractPub (by rwa [← hcmdEq] at hd2)
      rcases hdiff out1 out2 hv1 hv2 with hneS | hneP | hneR
      · apply hneS
        have h1 := congrArg Prod.fst hpubEq
        rw [hm1.1, hm2.1] at h1; exact h1
      · apply hneP
        have h1 := congrArg (fun p => p.2.2.2.1) hpubEq
        rw [hm1.2.2, hm2.2.2] at h1; exact Option.some.inj h1
      · apply hneR
        have h1 := congrArg (fun p => p.2.1) hpubEq
        rw [hm1.2.1, hm2.2.1] at h1; exact h1
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hniAll hconf; obtain ⟨tape, hdeclEq, hdiff⟩ := hconf
      have hstep1 := hrun c1.st c1.cmd c1.args (fun _ => 0#64) (fun _ => .es16) hpub.1 hpub.2.2.1
      have hstep2 := hrun c2.st c2.cmd c2.args (fun _ => 0#64) (fun _ => .es16) hpub.2.1 hpub.2.2.2.1
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep1 hstep2
      obtain ⟨k1, s1, out1, hr1, hh1, _, _, hd1, _, hv1⟩ := hstep1 tape
      obtain ⟨k2, s2, out2, hr2, hh2, _, _, hd2, _, hv2⟩ := hstep2 tape
      obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1; obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
      have hni := (hniAll (fun _ => 0#64) (fun _ => .es16) tape c1.cmd).2 c1 c2
        { pubOut := extMachineExtractPub d (extCmdOkTy d c1.cmd) s1, trace := tr1, cost := s1.cost }
        { pubOut := extMachineExtractPub d (extCmdOkTy d c1.cmd) s2, trace := tr2, cost := s2.cost }
        ⟨rfl, hpub⟩ hdeclEq
        ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
        ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
      have hpubEq := hni.1
      have hcmdEq : c1.cmd = c2.cmd := hpub.2.2.2.2.1
      have hm1 := decodeExtMachineOut_matches_extractPub hd1
      have hm2 := decodeExtMachineOut_matches_extractPub (by rwa [← hcmdEq] at hd2)
      rcases hdiff out1 out2 hv1 hv2 with hneS | hneP | hneR
      · apply hneS
        have h1 := congrArg Prod.fst hpubEq
        rw [hm1.1, hm2.1] at h1; exact h1
      · apply hneP
        have h1 := congrArg (fun p => p.2.2.2.1) hpubEq
        rw [hm1.2.2, hm2.2.2] at h1; exact Option.some.inj h1
      · apply hneR
        have h1 := congrArg (fun p => p.2.1) hpubEq
        rw [hm1.2.1, hm2.2.1] at h1; exact h1
  · exact hnotNv hnv
/-- **Meta-Theorem 1 (`specImpossibleExt_blocks_totalCorrectExtSpec`):** If `SpecImpossibleExt spec` holds for ANY v3/v4/v5+ specification `spec`, then NO RV64IM binary `words` and NO `CostBound` `cb` can ever simultaneously satisfy `TotalCorrectExtSpec spec words cb ∧ NonVacuousExt spec`. -/
theorem specImpossibleExt_blocks_totalCorrectExtSpec
    (spec : ExtSpec) {hooks : DomainHooks} (himp : SpecImpossibleExt spec hooks)
    (words : List InstWord) (cb : CostBound) :
    ¬ (TotalCorrectExtSpec spec words cb hooks ∧ NonVacuousExt spec hooks) := by
  rintro ⟨htc, hnv⟩
  cases spec with
  | pure d =>
    rcases himp with ⟨inp, hdom, hno⟩ | ⟨hsec, in1, in2, hd1, hd2, hpubEq, hdiff⟩ | hnotNv
    · obtain ⟨_, _, _, _, hrun⟩ := htc; obtain ⟨_, _, hstep⟩ := hrun inp (fun _ => 0#64) (fun _ => .es16) hdom
      cases hent : d.entropies.isEmpty with
      | true =>
        simp only [hent, ↓reduceIte] at hstep hno; obtain ⟨_, _, out, _, _, _, _, hvalid⟩ := hstep
        exact hno out hvalid
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep hno; obtain ⟨tape, hnoT⟩ := hno
        obtain ⟨_, _, out, _, _, _, _, hvalid⟩ := hstep tape; exact hnoT out hvalid
    · obtain ⟨_, _, _, hhyp, hrun⟩ := htc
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
          { pubOut := (decodeExtPureOut d s1).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr1, cost := s1.cost }
          { pubOut := (decodeExtPureOut d s2).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr2, cost := s2.cost }
          ⟨hd1, hd2, hpubEq⟩
          ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
          ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
        have hp := hres.1
        rw [hdec1, hdec2] at hp; exact hdiff out1 out2 hv1 hv2 (Option.some.inj hp)
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hni hstep1 hstep2 hdiff; obtain ⟨tape, hdiffT⟩ := hdiff
        obtain ⟨k1, s1, out1, hr1, hh1, _, hdec1, hv1⟩ := hstep1 tape
        obtain ⟨k2, s2, out2, hr2, hh2, _, hdec2, hv2⟩ := hstep2 tape
        obtain ⟨tr1, hobs1⟩ := exists_stepNWithObs_of_stepN hr1
        obtain ⟨tr2, hobs2⟩ := exists_stepNWithObs_of_stepN hr2
        have hres := (hni (fun _ => 0#64) (fun _ => .es16) tape).2 in1 in2
          { pubOut := (decodeExtPureOut d s1).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr1, cost := s1.cost }
          { pubOut := (decodeExtPureOut d s2).map (projectPublicDecls d.structs d.enums d.outputs)
            trace := tr2, cost := s2.cost }
          ⟨hd1, hd2, hpubEq⟩
          ⟨k1, s1, hobs1, hh1, rfl, rfl⟩
          ⟨k2, s2, hobs2, hh2, rfl, rfl⟩
        have hp := hres.1
        rw [hdec1, hdec2] at hp; exact hdiffT out1 out2 hv1 hv2 (Option.some.inj hp)
    · exact hnotNv hnv
  | machine d => exact specImpossibleExtMachine_blocks d himp words cb ⟨htc, hnv⟩
  | stream d =>
    rcases himp with hnonProd | ⟨st, inp, hdom, hno⟩ | hnotNv
    · have hprod : d.productive = true := htc.2.2.2.1
      rw [hnonProd] at hprod; exact Bool.noConfusion hprod
    · obtain ⟨_, _, _, _, _, _, hrun⟩ := htc
      have hstep := hrun st inp (fun _ => 0#64) (fun _ => .es16) hdom
      cases hent : d.entropies.isEmpty with
      | true =>
        simp only [hent, ↓reduceIte] at hstep hno; obtain ⟨hadm, hnoE⟩ := hno
        obtain ⟨_, s', st', out, _, _, _, _, _, _, hdom', hvalid⟩ := hstep hadm; exact hnoE st' out _ ⟨hvalid, hdom'⟩
      | false =>
        simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep hno; obtain ⟨tape, hadm, hnoE⟩ := hno
        obtain ⟨_, s', st', out, _, _, _, _, _, _, hdom', hvalid⟩ := hstep tape hadm
        exact hnoE st' out _ ⟨hvalid, hdom'⟩
    · exact hnotNv hnv
  | relate d =>
    obtain ⟨_, hlen, _, hbi, _⟩ := htc
    have hcodeNone : ∀ isInv v,
        (initExtRelateState d words isInv v (fun _ => 0#64) (fun _ => .es16)).code HALT_ADDR = none := by
      intro isInv v; exact loadWords_haltAddr_none words hlen
    rcases himp with ⟨a, b1, b2, h1, h2, hne⟩ | ⟨a1, a2, b, h1, h2, hne⟩ | hnotNv
    · obtain ⟨⟨k1, s1, hr1, hh1, _, hd1⟩, _⟩ := hbi a b1 (fun _ => 0#64) (fun _ => .es16) h1
      obtain ⟨⟨k2, s2, hr2, hh2, _, hd2⟩, _⟩ := hbi a b2 (fun _ => 0#64) (fun _ => .es16) h2
      have ⟨_, hsEq⟩ := stepN_halt_unique (hcodeNone false a) hr1 hh1 hr2 hh2
      rw [hsEq] at hd1; rw [hd1] at hd2; simp only [Option.some.injEq, Prod.mk.injEq] at hd2; exact hne hd2.2
    · obtain ⟨_, ⟨k1, s1, hr1, hh1, _, hd1⟩⟩ := hbi a1 b (fun _ => 0#64) (fun _ => .es16) h1
      obtain ⟨_, ⟨k2, s2, hr2, hh2, _, hd2⟩⟩ := hbi a2 b (fun _ => 0#64) (fun _ => .es16) h2
      have ⟨_, hsEq⟩ := stepN_halt_unique (hcodeNone true b) hr1 hh1 hr2 hh2
      rw [hsEq] at hd1; rw [hd1] at hd2; simp only [Option.some.injEq, Prod.mk.injEq] at hd2; exact hne hd2.2
    · exact hnotNv hnv
  | protocol d =>
    rcases himp with himpM | hnoRoles | hnotNv
    · obtain ⟨_, htcM⟩ := htc; obtain ⟨_, hnvM⟩ := hnv
      exact specImpossibleExtMachine_blocks d.toMachineSpec himpM words cb ⟨htcM, hnvM⟩
    · exact htc.1 hnoRoles
    · exact hnotNv hnv
  | compose d =>
    rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotNv
    · obtain ⟨_, _, _, _, _, hrun⟩ := htc
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ :=
        hrun st cmd args (fun _ => 0#64) (fun _ => .es16) hdom hargs
      exact hno out ⟨hval, hpostDom⟩
    · exact hnotNv hnv
  | crn d =>
    rcases himp with ⟨st, cmd, args, hdom, hargs, hno⟩ | hnotNv
    · obtain ⟨_, _, _, _, _, _, hrun⟩ := htc
      obtain ⟨_, _, out, _, _, _, _, _, hpostDom, hval⟩ :=
        hrun st cmd args (fun _ => 0#64) (fun _ => .es16) hdom hargs
      exact hno out ⟨hval, hpostDom⟩
    · exact hnotNv hnv
/-- **Proved Deploy Effect-Budget Soundness Theorem (`totalCorrect_and_withinBudget_implies_withinEffectBudget`):** For EVERY v3/v4/v5+ specification `spec`, combining `TotalCorrectExtSpec spec words cb` with `WithinBudgetExtSpec spec deploy cb` mathematically guarantees `WithinEffectBudgetExtSpec spec deploy words`: every halted RV64IM transition of `words` emits at most `deploy.maxEffects` effects across ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrect_and_withinBudget_implies_withinEffectBudget
    (spec : ExtSpec) (deploy : DeployBudgetExtSpec)
    (words : List InstWord) (cb : CostBound) {hooks : DomainHooks}
    (htc : TotalCorrectExtSpec spec words cb hooks)
    (hwb : WithinBudgetExtSpec spec deploy cb hooks) :
    WithinEffectBudgetExtSpec spec deploy words hooks := by
  have heffBound := hwb.2.2.2.2.2.2.2.2.2
  cases spec with
  | pure _ => trivial
  | stream _ => trivial
  | relate _ => trivial
  | machine d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    have hstep := htc.2.2.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    cases hent : d.entropies.isEmpty with
    | true =>
      simp only [hent, ↓reduceIte] at hstep heffBound ⊢; obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ := hstep
      have hlen := decodeExtMachineOut_effects_length hdec
      have hle := heffBound st cmd args out hdom hargs hval
      exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
    | false =>
      simp only [hent, Bool.false_eq_true, ↓reduceIte] at hstep heffBound ⊢; intro tape
      obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ := hstep tape
      have hlen := decodeExtMachineOut_effects_length hdec
      have hle := heffBound tape st cmd args out hdom hargs hval
      exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
  | protocol d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    have hstep := htc.2.2.2.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    simp only [ExtProtocolSpec.toMachineSpec, List.isEmpty_nil, ↓reduceIte] at hstep
    obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ := hstep
    have hlen := decodeExtMachineOut_effects_length hdec
    have hle := heffBound st cmd args out hdom hargs hval
    exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
  | compose d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ :=
      htc.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    have hlen := decodeExtComposeOut_effects_length hdec
    have hle := heffBound st cmd args out hdom hargs hval
    exact ⟨steps, s', hr, hh, hlen ▸ hle⟩
  | crn d =>
    intro st cmd args hwEnt hwOpst hdom hargs
    obtain ⟨steps, s', out, hr, hh, _, _, hdec, _, hval⟩ :=
      htc.2.2.2.2.2.2 st cmd args hwEnt hwOpst hdom hargs
    have hlen := decodeExtMachineOut_effects_length hdec
    have hle := heffBound st cmd args out hdom hargs hval
    exact ⟨steps, s', hr, hh, hlen ▸ hle⟩

/-! ### Meta-Theorem 2: Secret-Branching Binary Unprovable on Hyper CT Machine -/
/-- Concrete constant-time `ExtMachineSpec` taking a secret `U64` argument (`sec : U64 secret`) and enforcing a 2-run constant-time `hyper` clause. -/
def extSecretBranchMachine : ExtMachineSpec where
  name := "secret_branch_ct"; params := []; structs := []; enums := []; defs := []; vocabs := []
  states := [{ name := "x", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  effects := []; externPorts := []; entropies := []; invariants := []; recovers := []
  hypers := [{ run1 := "run1", run2 := "run2", body := (.binOp .implies
    (.binOp .and (.binOp .eq (.hyperField "run1" "public_inputs") (.hyperField "run2" "public_inputs"))
                 (.binOp .eq (.hyperField "run1" "declassified") (.hyperField "run2" "declassified")))
    (.binOp .and (.binOp .eq (.hyperField "run1" "public_outputs") (.hyperField "run2" "public_outputs"))
      (.binOp .and (.binOp .eq (.hyperField "run1" "branch_trace") (.hyperField "run2" "branch_trace"))
                   (.binOp .eq (.hyperField "run1" "cost") (.hyperField "run2" "cost"))))) }]
  handlers := [{ name := "check", cmdId := 0, params := [{ name := "sec", ty := .graded false .sec .u64 }],
                 okTy := .unit, stmts := [.replyOk .unitLit] }]
/-- Secret-branching RV64IM machine binary: branches directly on secret argument `a0` in `x13` (`BEQ x13, x0, +8; ADDI x10, x0, 0; JALR x0, x1, 0`). -/
def extLeakyMachineProg : List InstWord :=
  [ encode (.BEQ .x13 .x0 8#13)
  , encode (.ADDI .x10 .x0 0#12)
  , encode (.JALR .x0 .x1 0#12) ]
/-- **Meta-Theorem 2 (`ext_secret_branch_leak_unprovable`):** Concrete secret-branching RV64IM binary `extLeakyMachineProg` CANNOT satisfy `TotalCorrectExtSpec (.machine extSecretBranchMachine)` for ANY `CostBound`, because branching on secret `x13` produces distinct `ObsEvent` traces and `CostVec`s under identical public inputs and declassifications, violating `DeclassifyingNI` over `stepNWithObs`! -/
theorem ext_secret_branch_leak_unprovable (cb : CostBound) :
    ¬ TotalCorrectExtSpec (.machine extSecretBranchMachine) extLeakyMachineProg cb := by
  intro htc
  have hni : DeclassifyingNI
      (fun c1 c2 => c1.cmd = 0#64 ∧ extMachinePublicEq extSecretBranchMachine c1 c2)
      (fun c => extMachineDeclassify extSecretBranchMachine c none)
      (Rv64RunOutcome
        (fun c => initExtMachineState extSecretBranchMachine extLeakyMachineProg c.st c.cmd c.args none)
        HALT_ADDR
        (extMachineExtractPub extSecretBranchMachine (extCmdOkTy extSecretBranchMachine 0#64))) := by
    exact htc.2.2.2.1.1 (fun _ => 0#64) (fun _ => .es16) 0#64
  let c0 : ExtMachineCall := { st := [.u64 0#64], cmd := 0#64, args := [.u64 0#64] }
  let c1 : ExtMachineCall := { st := [.u64 0#64], cmd := 0#64, args := [.u64 1#64] }
  have hdom0 : extMachineDomain extSecretBranchMachine [.u64 0#64] := by
    refine ⟨?_, ⟨rfl, fun i hi _ => ?_⟩, ?_⟩
    · intro p hp; simp [extSecretBranchMachine] at hp
    · have hi0 : i = 0 := by simp [extSecretBranchMachine] at hi; omega
      subst hi0; rfl
    · intro inv hinv; simp [extSecretBranchMachine] at hinv
  have hargs0 : extCmdArgsValid extSecretBranchMachine 0#64 [.u64 0#64] := by
    unfold extCmdArgsValid lookupExtHandler
    simp only [extSecretBranchMachine, BitVec.toNat_ofNat, Nat.zero_mod, List.find?_cons, beq_self_eq_true]
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  have hargs1 : extCmdArgsValid extSecretBranchMachine 0#64 [.u64 1#64] := by
    unfold extCmdArgsValid lookupExtHandler
    simp only [extSecretBranchMachine, BitVec.toNat_ofNat, Nat.zero_mod, List.find?_cons, beq_self_eq_true]
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  have hpubEq : c0.cmd = 0#64 ∧ extMachinePublicEq extSecretBranchMachine c0 c1 := by
    refine ⟨rfl, hdom0, hdom0, hargs0, hargs1, rfl, rfl, ?_⟩; unfold lookupExtHandler
    simp [c0, c1, extSecretBranchMachine, projectPublicDecls, ExtType.isOutermostSecret]
  have hdeclEq : extMachineDeclassify extSecretBranchMachine c0 none =
      extMachineDeclassify extSecretBranchMachine c1 none := rfl
  have hbeqValid : (Instr.BEQ .x13 .x0 8#13).validEncoding := by
    change (8#13 : BitVec 13).toNat % 2 = 0
    decide
  -- Trace for c0 (sec = 0#64): BEQ taken -> JALR -> halt in 2 steps, cost = { branch := 2 }
  have hrun0 : ∃ s0,
      stepNWithObs 2 (initExtMachineState extSecretBranchMachine extLeakyMachineProg c0.st c0.cmd c0.args none) =
        some (s0, [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                   { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]) ∧
      s0.pc = HALT_ADDR ∧ s0.cost = { alu := 0, mem := 0, branch := 2, mulDiv := 0 } := by
    let init0 := initExtMachineState extSecretBranchMachine extLeakyMachineProg c0.st c0.cmd c0.args none
    have hc0 : init0.code CODE_BASE = some (encode (.BEQ .x13 .x0 8#13)) :=
      loadWords_at CODE_BASE extLeakyMachineProg 0 (by decide)
    have hc2 : init0.code (CODE_BASE + 8#64) = some (encode (.JALR .x0 .x1 0#12)) :=
      loadWords_at CODE_BASE extLeakyMachineProg 2 (by decide)
    have hpc0 : init0.pc = CODE_BASE := rfl
    have hx13 : init0.getReg .x13 = 0#64 := rfl
    have hx0 : init0.getReg .x0 = 0#64 := rfl
    have hs0 := step_BEQ init0 .x13 .x0 8#13 (by rwa [hpc0]) (by decide) (fun _ => by decide)
    have hse8 : BitVec.signExtend 64 8#13 = 8#64 := rfl
    simp only [hx13, hx0, beq_self_eq_true, ↓reduceIte, hse8, hpc0] at hs0
    have hobs0 : stepWithObs init0 =
        some ((init0.setPC (CODE_BASE + 8#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode (by rwa [hpc0]) hbeqValid hs0
    let s1 := (init0.setPC (CODE_BASE + 8#64)).addCost { branch := 1 }
    have hs1c : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      simp only [s1, MachineState.code_addCost, MachineState.code_setPC,
        MachineState.pc_addCost, MachineState.pc_setPC]
      exact hc2
    have hs1x1 : s1.getReg .x1 = HALT_ADDR := rfl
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
      stepNWithObs 3 (initExtMachineState extSecretBranchMachine extLeakyMachineProg c1.st c1.cmd c1.args none) =
        some (s1f, [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                    { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } },
                    { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]) ∧
      s1f.pc = HALT_ADDR ∧ s1f.cost = { alu := 1, mem := 0, branch := 2, mulDiv := 0 } := by
    let init1 := initExtMachineState extSecretBranchMachine extLeakyMachineProg c1.st c1.cmd c1.args none
    have hc0 : init1.code CODE_BASE = some (encode (.BEQ .x13 .x0 8#13)) :=
      loadWords_at CODE_BASE extLeakyMachineProg 0 (by decide)
    have hc1 : init1.code (CODE_BASE + 4#64) = some (encode (.ADDI .x10 .x0 0#12)) :=
      loadWords_at CODE_BASE extLeakyMachineProg 1 (by decide)
    have hc2 : init1.code (CODE_BASE + 8#64) = some (encode (.JALR .x0 .x1 0#12)) :=
      loadWords_at CODE_BASE extLeakyMachineProg 2 (by decide)
    have hpc0 : init1.pc = CODE_BASE := rfl
    have hx13 : init1.getReg .x13 = 1#64 := rfl
    have hx0 : init1.getReg .x0 = 0#64 := rfl
    have hs0 := step_BEQ init1 .x13 .x0 8#13 (by rwa [hpc0]) (by decide) (fun _ => by decide)
    simp only [hx13, hx0, hpc0] at hs0
    have hneq : (1#64 == 0#64) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hs0
    have hobs0 : stepWithObs init1 =
        some ((init1.setPC (CODE_BASE + 4#64)).addCost { branch := 1 },
              { pc := CODE_BASE, memAddr := none, cost := { branch := 1 } }) :=
      stepWithObs_of_encode (by rwa [hpc0]) hbeqValid hs0
    let stA := (init1.setPC (CODE_BASE + 4#64)).addCost { branch := 1 }
    have hstAc : stA.code stA.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
      simp only [stA, MachineState.code_addCost, MachineState.code_setPC,
        MachineState.pc_addCost, MachineState.pc_setPC]
      exact hc1
    have hsA := step_ADDI stA .x10 .x0 0#12 hstAc
    let stB := ((stA.setReg .x10 (stA.getReg .x0 + BitVec.signExtend 64 0#12)).setPC
      (stA.pc + 4#64)).addCost { alu := 1 }
    have hobs1 : stepWithObs stA =
        some (stB, { pc := CODE_BASE + 4#64, memAddr := none, cost := { alu := 1 } }) :=
      stepWithObs_of_encode hstAc trivial hsA
    have hpcB : stB.pc = CODE_BASE + 8#64 := rfl
    have hstBc : stB.code stB.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hpcB]
      simp only [stB, stA, MachineState.code_addCost, MachineState.code_setPC,
        MachineState.code_setReg]
      exact hc2
    have hstBx1 : stB.getReg .x1 = HALT_ADDR := rfl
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
  obtain ⟨s0, hr0, hh0, hc0⟩ := hrun0; obtain ⟨s1f, hr1, hh1, hc1⟩ := hrun1
  have hres := hni.2 c0 c1
    { pubOut := extMachineExtractPub extSecretBranchMachine (extCmdOkTy extSecretBranchMachine 0#64) s0
      trace  := [{ pc := CODE_BASE, memAddr := none, cost := { branch := 1 } },
                 { pc := CODE_BASE + 8#64, memAddr := none, cost := { branch := 1 } }]
      cost   := s0.cost }
    { pubOut := extMachineExtractPub extSecretBranchMachine (extCmdOkTy extSecretBranchMachine 0#64) s1f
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

/-! ### Meta-Theorem 3: Garden-of-Eden Machine Fails `NonVacuousExt` AND Satisfies `SpecImpossibleExt` -/
/-- Concrete Garden-of-Eden `ExtMachineSpec`: - State: `phase : U64 = 0`, invariant `phase <= 1`. - Handler `0` (`stay`): requires `phase == 0`, keeps `phase = 0`, replies `ok(0)`. - Handler `1` (`eden`): requires `phase == 1`, keeps `phase = 1`, replies `ok(42)`. State `[.u64 1#64]` satisfies the invariant, yet is unreachable from `init = [.u64 0#64]`! -/
def extGardenOfEdenMachine : ExtMachineSpec where
  name := "garden_of_eden_v3"; params := []; structs := []; enums := []; defs := []; vocabs := []
  states := [{ name := "phase", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  effects := []; externPorts := []; entropies := []
  invariants := [.binOp .le (.var "phase") (.u64Lit 1#64)]; recovers := []; hypers := []
  handlers :=
    [{ name := "stay", cmdId := 0, params := [], okTy := .u64,
       stmts := [.req (.binOp .eq (.var "phase") (.u64Lit 0#64)), .nextAssign (.var "phase") (.u64Lit 0#64), .replyOk (.u64Lit 0#64)] },
     { name := "eden", cmdId := 1, params := [], okTy := .u64,
       stmts := [.req (.binOp .eq (.var "phase") (.u64Lit 1#64)), .nextAssign (.var "phase") (.u64Lit 1#64), .replyOk (.u64Lit 42#64)] }]
private theorem extGardenOfEden_init_eq (hooks : DomainHooks) :
    extMachineInitState extGardenOfEdenMachine hooks = some [.u64 0#64] := rfl
private theorem extGardenOfEden_eval_phase_eq_1_false (hooks : DomainHooks) :
    ¬ evalExtPred
      { locals := [], vars := [("phase", .u64 0#64)], oldVars := [("phase", .u64 0#64)],
        defs := [], structs := [], enums := [], crnRules := [], hooks := hooks }
      (.binOp .eq (.var "phase") (.u64Lit 1#64)) := by
  intro h
  change (match extValEqAux 32 (.u64 0#64) (.u64 1#64) with
          | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true at h
  have heq : extValEqAux 32 (.u64 0#64) (.u64 1#64) = some false := by
    unfold extValEqAux; rfl
  rw [heq] at h; cases h
private theorem extGardenOfEden_reachable_eq_zero (st : List ExtVal) (hooks : DomainHooks)
    (h : ReachableFromInitExt extGardenOfEdenMachine st hooks) :
    st = [.u64 0#64] := by
  induction h with
  | init hinit _ => rw [extGardenOfEden_init_eq, Option.some.injEq] at hinit; exact hinit.symm
  | @step s s' cmd args out tape hk htape _ _ hval hok hpost _ ih =>
    cases tape with
    | some _ => simp [extGardenOfEdenMachine] at htape
    | none =>
      subst ih; subst hpost
      by_cases hc0 : cmd.toNat = 0
      · unfold denoteExtMachineValid lookupExtHandler extHandlerEnv0 at hval
        simp only [extGardenOfEdenMachine, hc0, List.find?_cons, beq_self_eq_true,
                   List.zipWith_nil_left, List.zipWith_cons_cons,
                   List.zipWith_nil_right, evalExtParams, List.foldl_nil, List.append_nil,
                   extEntropyBindings] at hval
        obtain ⟨_, res, hexec, hmatch⟩ := hval; rw [ExecExtStmts, EXT_STMT_FUEL, execExtStmtsAux_req] at hexec
        rcases hexec with ⟨_, hexec1⟩ | ⟨_, rfl⟩
        · rw [execExtStmtsAux_nextAssign_var] at hexec1; obtain ⟨_, hexec2⟩ := hexec1
          change ExecExtStmtsAux 254 _ [] [] false [.replyOk (.u64Lit 0#64)] res at hexec2
          rw [execExtStmtsAux_replyOk] at hexec2; obtain ⟨_, rfl⟩ := hexec2
          have hstEq : some [.u64 0#64] = some out.postState := hmatch.2.2.2.1
          exact (Option.some.inj hstEq).symm
        · rw [hmatch.1] at hok; exact absurd hok (by decide)
      · by_cases hc1 : cmd.toNat = 1
        · unfold denoteExtMachineValid lookupExtHandler extHandlerEnv0 at hval
          simp only [extGardenOfEdenMachine, hc1, List.find?_cons,
                     List.zipWith_cons_cons,
                     List.zipWith_nil_right, evalExtParams, List.foldl_nil, List.append_nil,
                     extEntropyBindings] at hval
          obtain ⟨_, res, hexec, hmatch⟩ := hval; rw [ExecExtStmts, EXT_STMT_FUEL, execExtStmtsAux_req] at hexec
          rcases hexec with ⟨hpred, _⟩ | ⟨_, rfl⟩
          · exact absurd hpred (extGardenOfEden_eval_phase_eq_1_false hk)
          · rw [hmatch.1] at hok; exact absurd hok (by decide)
        · have hlu : lookupExtHandler extGardenOfEdenMachine.handlers cmd.toNat = none := by
            unfold lookupExtHandler; simp only [extGardenOfEdenMachine, List.find?_cons, List.find?_nil]
            have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
            have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc1 heq.symm)
            simp [b0, b1]
          unfold denoteExtMachineValid at hval; rw [hlu] at hval; rw [hval.1] at hok; exact absurd hok (by decide)
/-- **Meta-Theorem 3 (`ext_garden_of_eden_fails_nonVacuous`):** The concrete Garden-of-Eden `ExtMachineSpec` FAILS `NonVacuousExt` (because handler `eden` cannot accept from any state reachable from `init`) AND satisfies `SpecImpossibleExt`! -/
theorem ext_garden_of_eden_fails_nonVacuous :
    ¬ NonVacuousExt (.machine extGardenOfEdenMachine) ∧
    SpecImpossibleExt (.machine extGardenOfEdenMachine) := by
  have hnotNv : ¬ NonVacuousExtMachine extGardenOfEdenMachine := by
    intro ⟨_, _, _, hall⟩
    have hedenMem :
        ({ name   := "eden"
           cmdId  := 1
           params := []
           okTy   := .u64
           stmts  :=
             [ .req (.binOp .eq (.var "phase") (.u64Lit 1#64))
             , .nextAssign (.var "phase") (.u64Lit 1#64)
             , .replyOk (.u64Lit 42#64) ] } : ExtHandlerDef) ∈ extGardenOfEdenMachine.handlers := by
      simp [extGardenOfEdenMachine]
    obtain ⟨⟨st, args, tape, out, htape, hreach, _, hval, hok, _⟩, _⟩ := hall _ hedenMem
    cases tape with
    | some _ => simp [extGardenOfEdenMachine] at htape
    | none =>
      have hst0 := extGardenOfEden_reachable_eq_zero st {} hreach
      subst hst0; unfold denoteExtMachineValid lookupExtHandler extHandlerEnv0 at hval
      simp only [extGardenOfEdenMachine, BitVec.toNat_ofNat, List.find?_cons,
                 List.zipWith_cons_cons,
                 List.zipWith_nil_right, evalExtParams, List.foldl_nil, List.append_nil,
                 extEntropyBindings] at hval
      obtain ⟨_, res, hexec, hmatch⟩ := hval; rw [ExecExtStmts, EXT_STMT_FUEL, execExtStmtsAux_req] at hexec
      rcases hexec with ⟨hpred, _⟩ | ⟨_, rfl⟩
      · exact absurd hpred (extGardenOfEden_eval_phase_eq_1_false {})
      · rw [hmatch.1] at hok; exact absurd hok (by decide)
  exact ⟨hnotNv, Or.inr (Or.inr (Or.inr hnotNv))⟩

/-! ### Meta-Theorem 4: Non-Productive Stream Fails `TotalCorrectExtSpec` AND `NonVacuousExt` -/
/-- Concrete non-productive `ExtStreamSpec` (`productive := false`). -/
def extNonProductiveStream : ExtStreamSpec where
  name := "non_productive_stream_v3"; params := []; structs := []; enums := []; defs := []; vocabs := []
  states := [{ name := "acc", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  inputs := [{ name := "x", ty := .u64 }]; outputs := [{ name := "y", ty := .u64 }]
  entropies := []; invariants := []; chunkStmts := []; requires := []
  ensures := [.binOp .eq (.var "y") (.var "x")]; hypers := []; productive := false
/-- **Meta-Theorem 4 (`ext_non_productive_stream_fails_totalCorrect`):** Any `ExtStreamSpec` with `productive = false` unconditionally FAILS BOTH `TotalCorrectExtSpec` (for every binary and cost bound) AND `NonVacuousExt`! -/
theorem ext_non_productive_stream_fails_totalCorrect
    (words : List InstWord) (cb : CostBound) :
    ¬ TotalCorrectExtSpec (.stream extNonProductiveStream) words cb ∧
    ¬ NonVacuousExt (.stream extNonProductiveStream) := by
  constructor
  · intro htc
    have hprod : extNonProductiveStream.productive = true := htc.2.2.2.1
    exact Bool.noConfusion hprod
  · intro hnv
    have hprod : extNonProductiveStream.productive = true := hnv.1
    exact Bool.noConfusion hprod

/-! ### Meta-Theorem 5: Empty / Tautological Pure Specs Fail `NonVacuousExt` AND Satisfy `SpecImpossibleExt` -/
/-- Concrete empty-ensures `ExtPureSpec` (`ensures := []`). -/
def extEmptyEnsuresPure : ExtPureSpec where
  name := "empty_ensures_pure_v3"; params := []; structs := []; enums := []; defs := []; vocabs := []
  inputs := [{ name := "x", ty := .u64 }]; outputs := [{ name := "y", ty := .u64 }]
  entropies := []; requires := []; ensures := []; tie := .any; hypers := []
/-- Concrete tautological `ExtPureSpec` (`ensures := [.boolLit true]`). -/
def extTautologyPure : ExtPureSpec where
  name := "tautology_pure_v3"; params := []; structs := []; enums := []; defs := []; vocabs := []
  inputs := [{ name := "x", ty := .u64 }]; outputs := [{ name := "y", ty := .u64 }]
  entropies := []; requires := []; ensures := [.boolLit true]; tie := .any; hypers := []
/-- **Meta-Theorem 5 (`ext_tautology_pure_fails_nonVacuous`):** BOTH an empty-ensures `ExtPureSpec` (`ensures := []`) AND a tautological `ExtPureSpec` (`ensures := [.boolLit true]`) unconditionally FAIL `NonVacuousExt`! -/
theorem ext_tautology_pure_fails_nonVacuous :
    ¬ NonVacuousExt (.pure extEmptyEnsuresPure) ∧
    ¬ NonVacuousExt (.pure extTautologyPure) := by
  constructor
  · intro ⟨hne, _, _, _, _⟩; exact hne rfl
  · intro ⟨_, _, _, _, inp, tape, outBad, _, _, hmatch, hnotEns⟩; apply hnotEns; refine ⟨hmatch, ?_⟩; intro ens hens
    simp only [extTautologyPure, List.mem_singleton] at hens; subst hens; rfl

/-! ### Additional Audit-J1 Regression Soundness Proofs (C1, C7, M1, M4) -/
/-- M1 regression proof: BOTH `extEmptyEnsuresPure` and `extTautologyPure` are refutable via `SpecImpossibleExt`. -/
theorem ext_vacuous_pure_specImpossible :
    SpecImpossibleExt (.pure extEmptyEnsuresPure) ∧
    SpecImpossibleExt (.pure extTautologyPure) :=
  ⟨Or.inr (Or.inr ext_tautology_pure_fails_nonVacuous.1),
   Or.inr (Or.inr ext_tautology_pure_fails_nonVacuous.2)⟩
/-- M4 regression proof: `ExtExpr.old` NEVER shadows inner lexical `let`/`forall` binders. -/
theorem ext_old_preserves_lexical_locals :
    evalExtExpr EXT_EVAL_FUEL
      { locals := [], vars := [("i", .u64 1#64)], oldVars := [("i", .u64 99#64)] }
      (.letIn "i" (.u64Lit 7#64) (.old (.var "i"))) = .u64 7#64 := rfl
/-- C7 regression proof: `ExtType.isSecretIn` detects nested secrets inside arrays, options, maps, and structs. -/
theorem ext_nested_secret_detected :
    let kpStruct : ExtStructDecl :=
      { name := "KeyPair", isLinear := false,
        fields := [("pk", .u64), ("sk", .graded false .sec .u64)] }
    ExtType.isSecretIn [kpStruct] [] (.array (.graded false .sec .u64) 4 4) = true ∧
    ExtType.isSecretIn [kpStruct] [] (.option (.graded false .sec .u64)) = true ∧
    ExtType.isSecretIn [kpStruct] [] (.map .u64 (.graded false .sec .u64)) = true ∧
    ExtType.isSecretIn [kpStruct] [] (.named "KeyPair") = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! Section 7: Zkr Entropy-Independence Helpers (`stepNWithObs`, `*_of_noSeed`), C-1 Zkr Trojan Rejection, & H-1 Live `ENTROPY_BASE` Execution Witness -/
private theorem sameNonEntropy_symm {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    SameNonEntropyState s2 s1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
   h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.1.symm,
   h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.symm⟩
private theorem obs_eq_of_sameNonEntropy {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    (∀ i, WrelaCore.Core.HyperProbReflect.instrMemAddr s2 i =
          WrelaCore.Core.HyperProbReflect.instrMemAddr s1 i) ∧
    (∀ i, WrelaCore.Core.HyperProbReflect.instrVarLatencyObs s2 i =
          WrelaCore.Core.HyperProbReflect.instrVarLatencyObs s1 i) ∧
    (∀ r, s2.getReg r = s1.getReg r) := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by
    unfold MachineState.getReg; rw [h.1]
  refine ⟨fun i => ?_, fun i => ?_, hget⟩
  · unfold WrelaCore.Core.HyperProbReflect.instrMemAddr instrReadFootprint instrWriteFootprint
    cases i <;> simp [hget]
  · unfold WrelaCore.Core.HyperProbReflect.instrVarLatencyObs; cases i <;> simp [hget]
/-- Single-step trace-emitting Zkr entropy independence: for any seed-free code, `stepWithObs` emits the exact same `ObsEvent` and preserves `SameNonEntropyState` regardless of `entropyTape` and `seedOpstTape`. -/
theorem stepWithObs_independent_of_entropy {s1 s2 s1' : MachineState} {ev : ObsEvent}
    (hnoSeed : CodeNoSeed s1.code)
    (h : SameNonEntropyState s1 s2)
    (hstep : stepWithObs s1 = some (s1', ev)) :
    ∃ s2', stepWithObs s2 = some (s2', ev) ∧ SameNonEntropyState s1' s2' := by
  unfold stepWithObs at hstep ⊢
  cases hs1 : step s1 with
  | none => simp [hs1] at hstep
  | some t1 =>
    simp only [hs1, Option.some.injEq, Prod.mk.injEq] at hstep; obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨t2, hs2, hsame'⟩ := step_independent_of_entropy hnoSeed h hs1; rw [hs2]; dsimp only
    have ⟨hmemAddr, hvarLat, hget⟩ := obs_eq_of_sameNonEntropy h
    have hcodeEq : s2.code = s1.code := h.2.2.1.symm
    have hpcEq : s2.pc = s1.pc := h.2.2.2.1.symm
    have hvregsEq : s2.vregs = s1.vregs := h.2.2.2.2.2.1.symm
    have hvlEq : s2.vl = s1.vl := h.2.2.2.2.2.2.1.symm
    have hlrEq : s2.lrReservation = s1.lrReservation := h.2.2.2.2.2.2.2.2.2.1.symm
    have hlaneEq : ∀ vm idx, extLaneActive s2 vm idx = extLaneActive s1 vm idx := fun vm idx => by
      unfold extLaneActive; rw [hvlEq, hvregsEq]
    have htvlEq : t2.vl = t1.vl := hsame'.2.2.2.2.2.2.1.symm
    have htvillEq : t2.vill = t1.vill := hsame'.2.2.2.2.2.2.2.2.1.symm
    refine ⟨t2, ?_, hsame'⟩; rw [hcodeEq, hpcEq]
    cases hw : s1.code s1.pc with
    | none => rfl
    | some w =>
      dsimp only
      cases hd : decode w with
      | some i => dsimp only; rw [hmemAddr i, hvarLat i]
      | none =>
        dsimp only
        cases hx : decodeExt w with
        | none => rfl
        | some ext =>
          cases ext <;>
            simp [WrelaCore.Core.HyperProbReflect.extInstrMemAddr,
                  WrelaCore.Core.HyperProbReflect.extInstrVarLatencyObs,
                  hget, hlaneEq, hvlEq, hlrEq, htvlEq, htvillEq]
private theorem stepNWithObs_independent_of_entropy_same {n : Nat}
    {s1 s2 s1' : MachineState} {tr : List ObsEvent}
    (hnoSeed : CodeNoSeed s1.code)
    (h : SameNonEntropyState s1 s2)
    (hrun : stepNWithObs n s1 = some (s1', tr)) :
    ∃ s2', stepNWithObs n s2 = some (s2', tr) ∧ SameNonEntropyState s1' s2' := by
  induction n generalizing s1 s2 tr with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl⟩ := hrun; exact ⟨s2, rfl, h⟩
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
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hrun; obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨t2, hobs2, htsame⟩ := stepWithObs_independent_of_entropy hnoSeed h h1
        have hstep1 : step s1 = some t1 := by
          have hf := stepWithObs_fst_eq_step s1
          rw [h1] at hf; exact hf.symm
        have hns1 : CodeNoSeed t1.code := by rw [step_code hstep1]; exact hnoSeed
        obtain ⟨s2', hrest2, hfin⟩ := ih hns1 htsame h2; rw [hobs2]; dsimp only; rw [hrest2]; exact ⟨s2', rfl, hfin⟩
/-- Multi-step trace-emitting Zkr entropy independence: for any seed-free program (`CodeNoSeed s.code`), `stepNWithObs` produces bit-identical `(regs, mem, pc, cost)` AND identical `ObsEvent` traces for ALL hardware entropy tapes `(hwEnt, hwOpst)`! -/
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
    · intro s1' h; unfold runUntilHaltAux at h ⊢; rw [hpc]; split at h
      · next hH => simp only [Option.some.injEq] at h; subst h; simp [hH]; exact hsame
      · cases h
    · intro h; unfold runUntilHaltAux at h ⊢; rw [hpc]; split at h
      · cases h
      · next hH => simp [hH]
  | succ m ih =>
    have hpc : s2.pc = s1.pc := hsame.2.2.2.1.symm
    have hnoSeed2 : CodeNoSeed s2.code := by rw [hsame.2.2.1.symm]; exact hnoSeed
    constructor
    · intro s1' h; unfold runUntilHaltAux at h ⊢; rw [hpc]; split at h
      · next hH => simp only [Option.some.injEq] at h; subst h; simp [hH]; exact hsame
      · next hH =>
        simp only [hH]
        cases hs1 : step s1 with
        | none => rw [hs1] at h; cases h
        | some t1 =>
          rw [hs1] at h; dsimp only at h; obtain ⟨t2, hs2, htsame⟩ := step_independent_of_entropy hnoSeed hsame hs1
          rw [hs2]; dsimp only
          have hns1 : CodeNoSeed t1.code := by rw [step_code hs1]; exact hnoSeed
          exact (ih hns1 htsame).1 s1' h
    · intro h; unfold runUntilHaltAux at h ⊢; rw [hpc]; split at h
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
          rw [hs1] at h; dsimp only at h; obtain ⟨t2, hs2, htsame⟩ := step_independent_of_entropy hnoSeed hsame hs1
          rw [hs2]; dsimp only
          have hns1 : CodeNoSeed t1.code := by rw [step_code hs1]; exact hnoSeed
          exact (ih hns1 htsame).2 h
private theorem decodeExtPureOut_sameNonEntropy {d : ExtPureSpec} {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    decodeExtPureOut d s2 = decodeExtPureOut d s1 := by
  have hget : s2.getReg .x10 = s1.getReg .x10 := by unfold MachineState.getReg; rw [h.1]
  unfold decodeExtPureOut; rw [hget, h.2.1]
private theorem decodeExtMachineOut_sameNonEntropy {d : ExtMachineSpec} {okTy : ExtType}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    decodeExtMachineOut d okTy s2 = decodeExtMachineOut d okTy s1 := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [h.1]
  unfold decodeExtMachineOut; rw [hget .x10, hget .x11, hget .x12, h.2.1]
private theorem extMachineExtractPub_sameNonEntropy {d : ExtMachineSpec} {okTy : ExtType}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    extMachineExtractPub d okTy s2 = extMachineExtractPub d okTy s1 := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [h.1]
  unfold extMachineExtractPub; rw [hget .x10, hget .x11, hget .x12, h.2.1]
private theorem decodeExtStreamOut_sameNonEntropy {d : ExtStreamSpec} {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    decodeExtStreamOut d s2 = decodeExtStreamOut d s1 := by
  unfold decodeExtStreamOut; rw [h.2.1]
private theorem extStreamExtractPub_sameNonEntropy {d : ExtStreamSpec} {s1 s2 : MachineState}
    (h : SameNonEntropyState s1 s2) :
    extStreamExtractPub d s2 = extStreamExtractPub d s1 := by
  unfold extStreamExtractPub MachineState.getReg
  rw [decodeExtStreamOut_sameNonEntropy h, h.1, h.2.1]
private theorem decodeExtRelateOut_sameNonEntropy {d : ExtRelateSpec} {isInv : Bool}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    decodeExtRelateOut d isInv s2 = decodeExtRelateOut d isInv s1 := by
  have hget : s2.getReg .x10 = s1.getReg .x10 := by unfold MachineState.getReg; rw [h.1]
  unfold decodeExtRelateOut; rw [hget, h.2.1]
private theorem decodeExtComposeOut_sameNonEntropy {d : ExtComposeSpec} {cmd : Word}
    {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    decodeExtComposeOut d cmd s2 = decodeExtComposeOut d cmd s1 := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [h.1]
  unfold decodeExtComposeOut; rw [hget .x10, hget .x11, hget .x12, h.2.1]
private theorem extRelateRunBin_independent_of_entropy
    {d : ExtRelateSpec} {words : List InstWord} {cb : CostBound}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (isInv : Bool) (v : ExtVal) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    extRelateRunBin d words cb isInv v hwEnt hwOpst = extRelateRunBin d words cb isInv v := by
  unfold extRelateRunBin; dsimp only
  by_cases hty : (!ExtVal.hasTypeBool d.structs d.enums EXT_TYPE_FUEL v (if isInv then d.rhs.ty else d.lhs.ty)) = true
  · simp only [hty, ↓reduceIte]
  · simp only [hty]
    have hcode : CodeNoSeed (initExtRelateState d words isInv v).code :=
      codeNoSeed_loadWords CODE_BASE words hnoSeed
    have hsame : SameNonEntropyState (initExtRelateState d words isInv v)
        (initExtRelateState d words isInv v hwEnt hwOpst) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hdef : runUntilHaltAux
        (cb.totalSteps (max (extRelateValSize v) (max (extTypeSizeRange d.lhs.ty).2 (extTypeSizeRange d.rhs.ty).2)))
        (initExtRelateState d words isInv v) with
    | none =>
      have hhw := (runUntilHaltAux_independent_of_entropy_same hcode hsame).2 hdef
      rw [hhw]
    | some s1 =>
      obtain ⟨s2, hhw, hfin⟩ := (runUntilHaltAux_independent_of_entropy_same hcode hsame).1 s1 hdef; rw [hhw]
      dsimp only; rw [decodeExtRelateOut_sameNonEntropy hfin]
private theorem rv64RunOutcome_iff_of_sameNonEntropy {In PubOut : Type}
    {init1 init2 : In → MachineState} {haltAddr : Word} {extractPub : MachineState → PubOut}
    (hnoSeed : ∀ inp, CodeNoSeed (init1 inp).code)
    (hsame : ∀ inp, SameNonEntropyState (init1 inp) (init2 inp))
    (hextract : ∀ s1 s2, SameNonEntropyState s1 s2 → extractPub s2 = extractPub s1) :
    ∀ inp out,
      Rv64RunOutcome init1 haltAddr extractPub inp out ↔
      Rv64RunOutcome init2 haltAddr extractPub inp out := by
  intro inp out; constructor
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
      obtain ⟨o2, ho2⟩ := ht.mp ⟨o1, (hiff i1 o1).mpr ho1⟩; exact ⟨o2, (hiff i2 o2).mp ho2⟩
    · rintro ⟨o2, ho2⟩
      obtain ⟨o1, ho1⟩ := ht.mpr ⟨o2, (hiff i2 o2).mpr ho2⟩; exact ⟨o1, (hiff i1 o1).mp ho1⟩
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
      obtain ⟨o2, ho2⟩ := ht.mp ⟨o1, (hiff i1 o1).mpr ho1⟩; exact ⟨o2, (hiff i2 o2).mp ho2⟩
    · rintro ⟨o2, ho2⟩
      obtain ⟨o1, ho1⟩ := ht.mpr ⟨o2, (hiff i2 o2).mpr ho2⟩; exact ⟨o1, (hiff i1 o1).mp ho1⟩
  · exact h.2 i1 i2 o1 o2 hp ((hiff i1 o1).mpr h1) ((hiff i2 o2).mpr h2)
private theorem initExtPureState_sameNonEntropy (d : ExtPureSpec) (words : List InstWord)
    (inp : List ExtVal) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initExtPureState d words inp t)
      (initExtPureState d words inp t hwEnt hwOpst) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem initExtMachineState_sameNonEntropy (d : ExtMachineSpec) (words : List InstWord)
    (st : List ExtVal) (cmd : Word) (args : List ExtVal) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initExtMachineState d words st cmd args t)
      (initExtMachineState d words st cmd args t hwEnt hwOpst) := by
  unfold initExtMachineState
  cases t with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some tape => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem initExtMachineState_code (d : ExtMachineSpec) (words : List InstWord)
    (st : List ExtVal) (cmd : Word) (args : List ExtVal) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    (initExtMachineState d words st cmd args t hwEnt hwOpst).code = loadWords CODE_BASE words := by
  unfold initExtMachineState
  cases t with
  | none => rfl
  | some tape => dsimp only; split <;> rfl
/-- The bound holds for the actual decoded result of ANY halted certified invocation,
    not just a witness chosen in the correctness proof. -/
theorem TotalCorrectExtMachine.slot_bound {d : ExtMachineSpec} {words : List InstWord}
    {cb : CostBound} {hooks : DomainHooks} (tc : TotalCorrectExtMachine d words cb hooks)
    {st args : List ExtVal} {cmd : Word} {h : ExtHandlerDef} {tape : Option EntropyTape}
    {hwEnt : Nat → Word} {hwOpst : Nat → SeedOpst} {k : Nat} {s : MachineState} {out : ExtMachineOut}
    (dom : extMachineDomain d st hooks) (inputs : extCmdArgsValid d cmd args)
    (dispatch : lookupExtHandler d.handlers cmd.toNat = some h) (mode : d.entropies.isEmpty = tape.isNone)
    (run : stepN k (initExtMachineState d words st cmd args tape hwEnt hwOpst) = some s)
    (halt : s.pc = HALT_ADDR) (decoded : decodeExtMachineOut d (extCmdOkTy d cmd) s = some out)
    (accept : out.status = 0#64) :
    ExtType.linSlots d.structs d.enums h.okTy + (out.effects.map (fun e => extEffectSlots d e.name e.tag)).sum ≤
      extParamSlots d.structs d.enums h.params + extAllocationCredit d h := by
  refine denoteExtMachineValid_slot_bound (st := st) (args := args) (tape := tape) (rules := []) (hooks := hooks)
    dispatch ?_ accept
  obtain ⟨_, len, _, _, _, _, _, total⟩ := tc
  specialize total st cmd args hwEnt hwOpst dom inputs
  have noCode : (initExtMachineState d words st cmd args tape hwEnt hwOpst).code HALT_ADDR = none :=
    by rw [initExtMachineState_code]; exact loadWords_haltAddr_none words len
  rw [mode] at total
  cases tape <;> simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte] at total
  case' some t => specialize total t
  all_goals
    obtain ⟨_, _, _, exec, halted, _, _, dec, _, valid⟩ := total
    obtain ⟨_, rfl⟩ := stepN_halt_unique noCode run halt exec halted
    rw [decoded] at dec
    cases dec
    exact valid

private theorem initExtStreamState_sameNonEntropy (d : ExtStreamSpec) (words : List InstWord)
    (st inp : List ExtVal) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initExtStreamState d words st inp t)
      (initExtStreamState d words st inp t hwEnt hwOpst) := by
  unfold initExtStreamState
  cases t with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some tape => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem initExtStreamState_code (d : ExtStreamSpec) (words : List InstWord)
    (st inp : List ExtVal) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    (initExtStreamState d words st inp t hwEnt hwOpst).code = loadWords CODE_BASE words := by
  unfold initExtStreamState
  cases t with
  | none => rfl
  | some tape => dsimp only; split <;> rfl
private theorem initExtRecoverState_sameNonEntropy (d : ExtMachineSpec) (words : List InstWord)
    (ws : List Word) (recoverCmd : Word) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    SameNonEntropyState (initExtRecoverState d words ws recoverCmd t)
      (initExtRecoverState d words ws recoverCmd t hwEnt hwOpst) := by
  unfold initExtRecoverState
  cases t with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some tape => dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem initExtRecoverState_code (d : ExtMachineSpec) (words : List InstWord)
    (ws : List Word) (recoverCmd : Word) (t : Option EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    (initExtRecoverState d words ws recoverCmd t hwEnt hwOpst).code = loadWords CODE_BASE words := by
  unfold initExtRecoverState
  cases t with
  | none => rfl
  | some tape => dsimp only; split <;> rfl

/-! ### Seed-Free (`CodeNoSeed`) Constructor Helpers for All 7 `ExtSpec` Kinds -/
/-- Lift any seed-free default-tape pure hyperproperty proof to universal `(hwEnt, hwOpst)`. -/
theorem extPureHyperObligation_of_noSeed {d : ExtPureSpec} {words : List InstWord}
    {hooks : DomainHooks}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hniDef :
      if !extPureHasSecret d then True
      else if d.entropies.isEmpty then
        ConstantTimeNI
          (fun in1 in2 =>
            extPureDomain d in1 hooks ∧ extPureDomain d in2 hooks ∧
            projectPublicDecls d.structs d.enums d.inputs in1 =
              projectPublicDecls d.structs d.enums d.inputs in2)
          (Rv64RunOutcome
            (fun inp => initExtPureState d words inp none)
            HALT_ADDR
            (fun s' => (decodeExtPureOut d s').map (projectPublicDecls d.structs d.enums d.outputs)))
      else
        ∀ tape : EntropyTape,
          ConstantTimeNI
            (fun in1 in2 =>
              extPureDomain d in1 hooks ∧ extPureDomain d in2 hooks ∧
              projectPublicDecls d.structs d.enums d.inputs in1 =
                projectPublicDecls d.structs d.enums d.inputs in2)
            (Rv64RunOutcome
              (fun inp => initExtPureState d words inp (some tape))
              HALT_ADDR
              (fun s' => (decodeExtPureOut d s').map (projectPublicDecls d.structs d.enums d.outputs))))
    (hclausesDef : ∀ hc ∈ d.hypers,
      if d.entropies.isEmpty then
        ∀ (in1 in2 : List ExtVal) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List ExtVal),
          extPureDomain d in1 hooks → extPureDomain d in2 hooks →
          stepNWithObs steps1 (initExtPureState d words in1 none) = some (s1', tr1) →
          stepNWithObs steps2 (initExtPureState d words in2 none) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeExtPureOut d s1' = some out1 → decodeExtPureOut d s2' = some out2 →
          evalExtPred
            { vars    := extHyperRunBindings hc.run1 (projectPublicDecls d.structs d.enums d.inputs in1) []
                           (projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            extEntropyBindings d.entropies none)
                           tr1 s1'.cost [] (extEntropyExogenousVal d.entropies none) ++
                         extHyperRunBindings hc.run2 (projectPublicDecls d.structs d.enums d.inputs in2) []
                           (projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            extEntropyBindings d.entropies none)
                           tr2 s2'.cost [] (extEntropyExogenousVal d.entropies none) ++
                         evalExtParams d.structs d.enums d.defs d.params hooks
              defs    := d.defs
              structs := d.structs
              enums   := d.enums
              hooks   := hooks }
            hc.body
      else
        ∀ (tape1 tape2 : EntropyTape) (in1 in2 : List ExtVal) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent) (out1 out2 : List ExtVal),
          extPureDomain d in1 hooks → extPureDomain d in2 hooks →
          stepNWithObs steps1 (initExtPureState d words in1 (some tape1)) = some (s1', tr1) →
          stepNWithObs steps2 (initExtPureState d words in2 (some tape2)) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeExtPureOut d s1' = some out1 → decodeExtPureOut d s2' = some out2 →
          evalExtPred
            { vars    := extHyperRunBindings hc.run1 (projectPublicDecls d.structs d.enums d.inputs in1) []
                           (projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            extEntropyBindings d.entropies (some tape1))
                           tr1 s1'.cost [] (extEntropyExogenousVal d.entropies (some tape1)) ++
                         extHyperRunBindings hc.run2 (projectPublicDecls d.structs d.enums d.inputs in2) []
                           (projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.inputs.zipWith (fun p v => (p.name, v)) in2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            extEntropyBindings d.entropies (some tape2))
                           tr2 s2'.cost [] (extEntropyExogenousVal d.entropies (some tape2)) ++
                         evalExtParams d.structs d.enums d.defs d.params hooks
              defs    := d.defs
              structs := d.structs
              enums   := d.enums
              hooks   := hooks }
            hc.body) :
    extPureHyperObligation d words hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  constructor
  · by_cases hsec : (!extPureHasSecret d) = true
    · simp only [hsec, ↓reduceIte]
    · simp only [hsec] at hniDef ⊢
      by_cases hent : d.entropies.isEmpty = true
      · simp only [hent, ↓reduceIte] at hniDef ⊢
        intro hwEnt hwOpst
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun _ => hcode)
            (fun inp => initExtPureState_sameNonEntropy d words inp none hwEnt hwOpst)
            (fun _ _ h => by simp [decodeExtPureOut_sameNonEntropy h]))
          hniDef
      · simp only [hent] at hniDef ⊢
        intro hwEnt hwOpst tape
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun _ => hcode)
            (fun inp => initExtPureState_sameNonEntropy d words inp (some tape) hwEnt hwOpst)
            (fun _ _ h => by simp [decodeExtPureOut_sameNonEntropy h]))
          (hniDef tape)
  · intro hc hmem
    have hcl := hclausesDef hc hmem
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hcl ⊢
      intro hwEnt1 hwEnt2 hwOpst1 hwOpst2 in1 in2 k1 k2 s1' s2' tr1 tr2 out1 out2 hd1 hd2 hr1 hr2 hh1 hh2 hdec1 hdec2
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initExtPureState_sameNonEntropy d words in1 none hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initExtPureState_sameNonEntropy d words in2 none hwEnt2 hwOpst2)) hr2
      have hres := hcl in1 in2 k1 k2 d1' d2' tr1 tr2 out1 out2 hd1 hd2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeExtPureOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeExtPureOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
    · simp only [hent] at hcl ⊢
      intro tape1 tape2 hwEnt1 hwEnt2 hwOpst1 hwOpst2 in1 in2 k1 k2 s1' s2' tr1 tr2 out1 out2 hd1 hd2 hr1 hr2 hh1 hh2 hdec1 hdec2
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initExtPureState_sameNonEntropy d words in1 (some tape1) hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hcode
        (sameNonEntropy_symm (initExtPureState_sameNonEntropy d words in2 (some tape2) hwEnt2 hwOpst2)) hr2
      have hres := hcl tape1 tape2 in1 in2 k1 k2 d1' d2' tr1 tr2 out1 out2 hd1 hd2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeExtPureOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeExtPureOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
/-- Lift any seed-free default-tape `ExtPureSpec` proof to `TotalCorrectExtSpec (.pure d)` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectExtSpec_pure_of_noSeed {d : ExtPureSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hlin : extPureLinearOk d = true)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : extPureHyperObligation d words hooks)
    (hdef : ∀ (inp : List ExtVal),
      extPureDomain d inp hooks →
      (extPureEncodeInputs d inp).1.length ≤ EXT_IN_MAX_WORDS ∧
      (extPureEncodeInputs d inp).2.length ≤ 5 ∧
      if d.entropies.isEmpty then
        ∃ steps s' out,
          stepN steps (initExtPureState d words inp none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (extPureInputSize d inp)) ∧
          decodeExtPureOut d s' = some out ∧
          extPureSpecHolds d inp out none hooks
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initExtPureState d words inp (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (extPureInputSize d inp)) ∧
            decodeExtPureOut d s' = some out ∧
            extPureSpecHolds d inp out (some tape) hooks) :
    TotalCorrectExtSpec (.pure d) words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hlin, hhyp, fun inp hwEnt hwOpst hdom => ?_⟩
  obtain ⟨hmemLen, hmetaLen, hrun⟩ := hdef inp hdom
  refine ⟨hmemLen, hmetaLen, ?_⟩
  by_cases hent : d.entropies.isEmpty = true
  · simp only [hent, ↓reduceIte] at hrun ⊢
    obtain ⟨steps, s', out, hr, hh, hcost, hdec, hsem⟩ := hrun
    obtain ⟨s2', hr2, _, _, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hcode hr hwEnt hwOpst
    exact ⟨steps, s2', out, hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
      (decodeExtPureOut_sameNonEntropy hfin).trans hdec, hsem⟩
  · simp only [hent] at hrun ⊢
    intro tape
    obtain ⟨steps, s', out, hr, hh, hcost, hdec, hsem⟩ := hrun tape
    obtain ⟨s2', hr2, _, _, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hcode hr hwEnt hwOpst
    exact ⟨steps, s2', out, hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
      (decodeExtPureOut_sameNonEntropy hfin).trans hdec, hsem⟩
/-- Lift any seed-free default-tape machine hyperproperty proof to universal `(hwEnt, hwOpst)`. -/
theorem extMachineHyperObligation_of_noSeed {d : ExtMachineSpec} {words : List InstWord}
    {hooks : DomainHooks}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hniDef :
      if d.hypers.isEmpty && !extMachineHasSecret d then True
      else if d.entropies.isEmpty then
        ∀ cmd : Word,
          DeclassifyingNI
            (fun c1 c2 => c1.cmd = cmd ∧ extMachinePublicEq d c1 c2 hooks)
            (fun c => extMachineDeclassify d c none hooks)
            (Rv64RunOutcome
              (fun c => initExtMachineState d words c.st c.cmd c.args none)
              HALT_ADDR
              (extMachineExtractPub d (extCmdOkTy d cmd)))
      else
        ∀ (tape : EntropyTape) (cmd : Word),
          DeclassifyingNI
            (fun c1 c2 => c1.cmd = cmd ∧ extMachinePublicEq d c1 c2 hooks)
            (fun c => extMachineDeclassify d c (some tape) hooks)
            (Rv64RunOutcome
              (fun c => initExtMachineState d words c.st c.cmd c.args (some tape))
              HALT_ADDR
              (extMachineExtractPub d (extCmdOkTy d cmd))))
    (hclausesDef : ∀ hc ∈ d.hypers,
      if d.entropies.isEmpty then
        ∀ (c1 c2 : ExtMachineCall) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          extMachineDomain d c1.st hooks → extMachineDomain d c2.st hooks →
          extCmdArgsValid d c1.cmd c1.args → extCmdArgsValid d c2.cmd c2.args →
          stepNWithObs steps1 (initExtMachineState d words c1.st c1.cmd c1.args none) = some (s1', tr1) →
          stepNWithObs steps2 (initExtMachineState d words c2.st c2.cmd c2.args none) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          let pubSt1 := projectPublicState d.structs d.enums d.states c1.st
          let pubSt2 := projectPublicState d.structs d.enums d.states c2.st
          let pubIn1 := .u64 c1.cmd :: pubSt1 ++
            ((lookupExtHandler d.handlers c1.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c1.args)).getD []
          let pubIn2 := .u64 c2.cmd :: pubSt2 ++
            ((lookupExtHandler d.handlers c2.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c2.args)).getD []
          let ext1 := extMachineExtractPub d (extCmdOkTy d c1.cmd) s1'
          let ext2 := extMachineExtractPub d (extCmdOkTy d c2.cmd) s2'
          let pubOut1 := [.u64 ext1.1, ext1.2.1.getD .unit, .u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
          let pubOut2 := [.u64 ext2.1, ext2.2.1.getD .unit, .u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
          let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st ++
                        extEntropyBindings d.entropies none
          let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st ++
                        extEntropyBindings d.entropies none
          evalExtPred
            { vars    := extHyperRunBindings hc.run1 pubIn1 ((extMachineDeclassify d c1 none hooks).map Prod.snd)
                           pubOut1 named1 tr1 s1'.cost pubSt1 (extEntropyExogenousVal d.entropies none) ++
                         extHyperRunBindings hc.run2 pubIn2 ((extMachineDeclassify d c2 none hooks).map Prod.snd)
                           pubOut2 named2 tr2 s2'.cost pubSt2 (extEntropyExogenousVal d.entropies none) ++
                         evalExtParams d.structs d.enums d.defs d.params hooks
              defs    := d.defs
              structs := d.structs
              enums   := d.enums
              hooks   := hooks }
            hc.body
      else
        ∀ (tape1 tape2 : EntropyTape) (c1 c2 : ExtMachineCall) (steps1 steps2 : Nat)
          (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          extMachineDomain d c1.st hooks → extMachineDomain d c2.st hooks →
          extCmdArgsValid d c1.cmd c1.args → extCmdArgsValid d c2.cmd c2.args →
          stepNWithObs steps1 (initExtMachineState d words c1.st c1.cmd c1.args (some tape1)) = some (s1', tr1) →
          stepNWithObs steps2 (initExtMachineState d words c2.st c2.cmd c2.args (some tape2)) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          let pubSt1 := projectPublicState d.structs d.enums d.states c1.st
          let pubSt2 := projectPublicState d.structs d.enums d.states c2.st
          let pubIn1 := .u64 c1.cmd :: pubSt1 ++
            ((lookupExtHandler d.handlers c1.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c1.args)).getD []
          let pubIn2 := .u64 c2.cmd :: pubSt2 ++
            ((lookupExtHandler d.handlers c2.cmd.toNat).map
              (fun h => projectPublicDecls d.structs d.enums h.params c2.args)).getD []
          let ext1 := extMachineExtractPub d (extCmdOkTy d c1.cmd) s1'
          let ext2 := extMachineExtractPub d (extCmdOkTy d c2.cmd) s2'
          let pubOut1 := [.u64 ext1.1, ext1.2.1.getD .unit, .u64 ext1.2.2.1] ++ ext1.2.2.2.1.getD []
          let pubOut2 := [.u64 ext2.1, ext2.2.1.getD .unit, .u64 ext2.2.2.1] ++ ext2.2.2.2.1.getD []
          let named1 := d.states.zipWith (fun sd v => (sd.name, v)) c1.st ++
                        extEntropyBindings d.entropies (some tape1)
          let named2 := d.states.zipWith (fun sd v => (sd.name, v)) c2.st ++
                        extEntropyBindings d.entropies (some tape2)
          evalExtPred
            { vars    := extHyperRunBindings hc.run1 pubIn1 ((extMachineDeclassify d c1 (some tape1) hooks).map Prod.snd)
                           pubOut1 named1 tr1 s1'.cost pubSt1 (extEntropyExogenousVal d.entropies (some tape1)) ++
                         extHyperRunBindings hc.run2 pubIn2 ((extMachineDeclassify d c2 (some tape2) hooks).map Prod.snd)
                           pubOut2 named2 tr2 s2'.cost pubSt2 (extEntropyExogenousVal d.entropies (some tape2)) ++
                         evalExtParams d.structs d.enums d.defs d.params hooks
              defs    := d.defs
              structs := d.structs
              enums   := d.enums
              hooks   := hooks }
            hc.body) :
    extMachineHyperObligation d words hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  constructor
  · by_cases hskip : (d.hypers.isEmpty && !extMachineHasSecret d) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip] at hniDef ⊢
      by_cases hent : d.entropies.isEmpty = true
      · simp only [hent, ↓reduceIte] at hniDef ⊢
        intro hwEnt hwOpst cmd
        exact declassifyingNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun c => by rw [initExtMachineState_code]; exact hcode)
            (fun c => initExtMachineState_sameNonEntropy d words c.st c.cmd c.args none hwEnt hwOpst)
            (fun _ _ h => extMachineExtractPub_sameNonEntropy h))
          (hniDef cmd)
      · simp only [hent] at hniDef ⊢
        intro hwEnt hwOpst tape cmd
        exact declassifyingNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun c => by rw [initExtMachineState_code]; exact hcode)
            (fun c => initExtMachineState_sameNonEntropy d words c.st c.cmd c.args (some tape) hwEnt hwOpst)
            (fun _ _ h => extMachineExtractPub_sameNonEntropy h))
          (hniDef tape cmd)
  · intro hc hmem
    have hcl := hclausesDef hc hmem
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hcl ⊢
      intro hwEnt1 hwEnt2 hwOpst1 hwOpst2 c1 c2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2
      have hns1 : CodeNoSeed (initExtMachineState d words c1.st c1.cmd c1.args none hwEnt1 hwOpst1).code := by
        rw [initExtMachineState_code]; exact hcode
      have hns2 : CodeNoSeed (initExtMachineState d words c2.st c2.cmd c2.args none hwEnt2 hwOpst2).code := by
        rw [initExtMachineState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initExtMachineState_sameNonEntropy d words c1.st c1.cmd c1.args none hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initExtMachineState_sameNonEntropy d words c2.st c2.cmd c2.args none hwEnt2 hwOpst2)) hr2
      have hres := hcl c1 c2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
      have he1 := extMachineExtractPub_sameNonEntropy (d := d) (okTy := extCmdOkTy d c1.cmd) hfin1
      have he2 := extMachineExtractPub_sameNonEntropy (d := d) (okTy := extCmdOkTy d c2.cmd) hfin2
      simpa [he1, he2, hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
    · simp only [hent] at hcl ⊢
      intro tape1 tape2 hwEnt1 hwEnt2 hwOpst1 hwOpst2 c1 c2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2
      have hns1 : CodeNoSeed (initExtMachineState d words c1.st c1.cmd c1.args (some tape1) hwEnt1 hwOpst1).code := by
        rw [initExtMachineState_code]; exact hcode
      have hns2 : CodeNoSeed (initExtMachineState d words c2.st c2.cmd c2.args (some tape2) hwEnt2 hwOpst2).code := by
        rw [initExtMachineState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initExtMachineState_sameNonEntropy d words c1.st c1.cmd c1.args (some tape1) hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initExtMachineState_sameNonEntropy d words c2.st c2.cmd c2.args (some tape2) hwEnt2 hwOpst2)) hr2
      have hres := hcl tape1 tape2 c1 c2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
      have he1 := extMachineExtractPub_sameNonEntropy (d := d) (okTy := extCmdOkTy d c1.cmd) hfin1
      have he2 := extMachineExtractPub_sameNonEntropy (d := d) (okTy := extCmdOkTy d c2.cmd) hfin2
      simpa [he1, he2, hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
/-- Lift any seed-free default-tape recovery obligation to universal `(hwEnt, hwOpst)`. -/
theorem extMachineRecoverObligation_of_noSeed {d : ExtMachineSpec} {words : List InstWord}
    {cb : CostBound} {hooks : DomainHooks}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ rc ∈ d.recovers,
      ∃ (recoverCmd : Word) (stepFn : List Word → List Word),
        (match rc.viaHandler with
         | some hName => ∃ h ∈ d.handlers, h.name = hName ∧ recoverCmd = BitVec.ofNat 64 h.cmdId
         | none       => ∃ h ∈ d.handlers, recoverCmd = BitVec.ofNat 64 h.cmdId) ∧
        WrelaCore.Core.RelationsAndOwnership.SelfStabilizing rc.steps
          (fun ws => ws.length = extMachineStateWordLen d →
            ∃ st rem,
              decodeExtState d.structs d.enums d.states ws = some (st, rem) ∧
              rem.all (· == 0#64) = true ∧
              extMachineDomain d st hooks)
          stepFn ∧
        (∀ ws : List Word, ws.length = extMachineStateWordLen d →
          (stepFn ws).length = extMachineStateWordLen d) ∧
        ∀ ws : List Word,
          ws.length = extMachineStateWordLen d →
          if d.entropies.isEmpty then
            ∃ steps s',
              stepN steps (initExtRecoverState d words ws recoverCmd none) = some s' ∧
              s'.pc = HALT_ADDR ∧
              s'.cost.le (cb.eval (extMachineStateSize d)) ∧
              (if extMachineHasSecretState d then readExtMachineRegionOutWords d s'.mem else readOutWords s'.mem (extMachineStateWordLen d)) = stepFn ws
          else
            ∀ tape : EntropyTape,
              ∃ steps s',
                stepN steps (initExtRecoverState d words ws recoverCmd (some tape)) = some s' ∧
                s'.pc = HALT_ADDR ∧
                s'.cost.le (cb.eval (extMachineStateSize d)) ∧
                (if extMachineHasSecretState d then readExtMachineRegionOutWords d s'.mem else readOutWords s'.mem (extMachineStateWordLen d)) = stepFn ws) :
    extMachineRecoverObligation d words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  intro rc hrc
  obtain ⟨recoverCmd, stepFn, hcmd, hstab, hlenFn, hrun⟩ := hdef rc hrc
  refine ⟨recoverCmd, stepFn, hcmd, hstab, hlenFn, fun ws hwEnt hwOpst hwsLen => ?_⟩
  have hstep := hrun ws hwsLen
  by_cases hent : d.entropies.isEmpty = true
  · simp only [hent, ↓reduceIte] at hstep ⊢
    obtain ⟨steps, s', hr, hh, hcost, hout⟩ := hstep
    have hns : CodeNoSeed (initExtRecoverState d words ws recoverCmd none).code := by
      rw [initExtRecoverState_code]; exact hcode
    have hEq : initExtRecoverState d words ws recoverCmd none hwEnt hwOpst =
        { initExtRecoverState d words ws recoverCmd none with
          entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
    obtain ⟨s2', hr2, _, hmem, hh2, hcost2, _⟩ := stepN_independent_of_entropy hns hr hwEnt hwOpst
    exact ⟨steps, s2', by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, by rw [hmem]; exact hout⟩
  · simp only [hent] at hstep ⊢
    intro tape
    obtain ⟨steps, s', hr, hh, hcost, hout⟩ := hstep tape
    have hns : CodeNoSeed (initExtRecoverState d words ws recoverCmd (some tape)).code := by
      rw [initExtRecoverState_code]; exact hcode
    have hEq : initExtRecoverState d words ws recoverCmd (some tape) hwEnt hwOpst =
        { initExtRecoverState d words ws recoverCmd (some tape) with
          entropyTape := hwEnt, seedOpstTape := hwOpst } := by
      unfold initExtRecoverState; dsimp only; split <;> rfl
    obtain ⟨s2', hr2, _, hmem, hh2, hcost2, _⟩ := stepN_independent_of_entropy hns hr hwEnt hwOpst
    exact ⟨steps, s2', by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, by rw [hmem]; exact hout⟩
/-- Lift any seed-free default-tape `ExtMachineSpec` proof to `TotalCorrectExtMachine d words cb` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectExtMachine_of_noSeed {d : ExtMachineSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hlin : extMachineLinearOk d = true)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : extMachineHyperObligation d words hooks)
    (hrec : extMachineRecoverObligation d words cb hooks)
    (hext : extMachineExternObligation d hooks)
    (htraceDef : ∀ (st : List ExtVal) (tr : List ExtEffectEvent) (cmd : Word) (args : List ExtVal)
       (steps : Nat) (s' : MachineState) (out : ExtMachineOut),
      ReachableTraceFromInitExt d st tr hooks →
      extCmdArgsValid d cmd args →
      if d.entropies.isEmpty then
        stepN steps (initExtMachineState d words st cmd args none) = some s' →
        s'.pc = HALT_ADDR →
        decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out →
        extMachineDomainTrace d out.postState (tr ++ out.effects) hooks
      else
        ∀ tape : EntropyTape,
          stepN steps (initExtMachineState d words st cmd args (some tape)) = some s' →
          s'.pc = HALT_ADDR →
          decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out →
          extMachineDomainTrace d out.postState (tr ++ out.effects) hooks)
    (hdef : ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal),
      extMachineDomain d st hooks →
      extCmdArgsValid d cmd args →
      if d.entropies.isEmpty then
        ∃ steps s' out,
          stepN steps (initExtMachineState d words st cmd args none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (extMachineStateSize d)) ∧
          (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
          decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out ∧
          extMachineDomain d out.postState hooks ∧
          denoteExtMachineValid d st cmd args out none [] hooks
      else
        ∀ tape : EntropyTape,
          ∃ steps s' out,
            stepN steps (initExtMachineState d words st cmd args (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (extMachineStateSize d)) ∧
            (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
            decodeExtMachineOut d (extCmdOkTy d cmd) s' = some out ∧
            extMachineDomain d out.postState hooks ∧
            denoteExtMachineValid d st cmd args out (some tape) [] hooks) :
    TotalCorrectExtMachine d words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hlin, hhyp, hrec, hext, ?_, ?_⟩
  · intro hwEnt hwOpst st tr cmd args steps s' out hreach hargs
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte]
      intro hr hh hdec
      have hns : CodeNoSeed (initExtMachineState d words st cmd args none hwEnt hwOpst).code := by
        rw [initExtMachineState_code]; exact hcode
      have hEq : initExtMachineState d words st cmd args none =
          { initExtMachineState d words st cmd args none hwEnt hwOpst with
            entropyTape := fun _ => 0#64, seedOpstTape := fun _ => .es16 } := rfl
      obtain ⟨d', hdr, _, _, hdh, _, hfin⟩ :=
        stepN_independent_of_entropy hns hr (fun _ => 0#64) (fun _ => .es16)
      have ht := htraceDef st tr cmd args steps d' out hreach hargs
      simp only [hent, ↓reduceIte] at ht
      exact ht (by rw [hEq]; exact hdr) (hdh.trans hh) ((decodeExtMachineOut_sameNonEntropy hfin).trans hdec)
    · simp only [hent]
      intro tape hr hh hdec
      have hns : CodeNoSeed (initExtMachineState d words st cmd args (some tape) hwEnt hwOpst).code := by
        rw [initExtMachineState_code]; exact hcode
      have hEq : initExtMachineState d words st cmd args (some tape) =
          { initExtMachineState d words st cmd args (some tape) hwEnt hwOpst with
            entropyTape := fun _ => 0#64, seedOpstTape := fun _ => .es16 } := by
        unfold initExtMachineState; dsimp only; split <;> rfl
      obtain ⟨d', hdr, _, _, hdh, _, hfin⟩ :=
        stepN_independent_of_entropy hns hr (fun _ => 0#64) (fun _ => .es16)
      have ht := htraceDef st tr cmd args steps d' out hreach hargs
      simp only [hent] at ht
      exact ht tape (by rw [hEq]; exact hdr) (hdh.trans hh) ((decodeExtMachineOut_sameNonEntropy hfin).trans hdec)
  · intro st cmd args hwEnt hwOpst hdom hargs
    have hstep := hdef st cmd args hdom hargs
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hstep ⊢
      obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hstep
      have hns : CodeNoSeed (initExtMachineState d words st cmd args none).code := by
        rw [initExtMachineState_code]; exact hcode
      have hEq : initExtMachineState d words st cmd args none hwEnt hwOpst =
          { initExtMachineState d words st cmd args none with
            entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
      obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
        stepN_independent_of_entropy hns hr hwEnt hwOpst
      have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
      exact ⟨steps, s2', out, by rw [hEq]; exact hr2, hh2.trans hh,
        by rw [hcost2]; exact hcost, by rw [hx12]; exact heff,
        (decodeExtMachineOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩
    · simp only [hent] at hstep ⊢
      intro tape
      obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hstep tape
      have hns : CodeNoSeed (initExtMachineState d words st cmd args (some tape)).code := by
        rw [initExtMachineState_code]; exact hcode
      have hEq : initExtMachineState d words st cmd args (some tape) hwEnt hwOpst =
          { initExtMachineState d words st cmd args (some tape) with
            entropyTape := hwEnt, seedOpstTape := hwOpst } := by
        unfold initExtMachineState; dsimp only; split <;> rfl
      obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
        stepN_independent_of_entropy hns hr hwEnt hwOpst
      have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
      exact ⟨steps, s2', out, by rw [hEq]; exact hr2, hh2.trans hh,
        by rw [hcost2]; exact hcost, by rw [hx12]; exact heff,
        (decodeExtMachineOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩
/-- Lift any seed-free default-tape stream hyperproperty proof to universal `(hwEnt, hwOpst)`. -/
theorem extStreamHyperObligation_of_noSeed {d : ExtStreamSpec} {words : List InstWord}
    {hooks : DomainHooks}
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hniDef :
      if !extStreamHasSecret d && d.hypers.isEmpty then True
      else if d.entropies.isEmpty then
        ConstantTimeNI
          (fun (p1 p2 : List ExtVal × List ExtVal) =>
            extStreamDomain d p1.1 hooks ∧ extStreamDomain d p2.1 hooks ∧
            extStreamInputsAdmissible d p1.1 p1.2 none hooks ∧ extStreamInputsAdmissible d p2.1 p2.2 none hooks ∧
            projectPublicState d.structs d.enums d.states p1.1 =
              projectPublicState d.structs d.enums d.states p2.1 ∧
            projectPublicDecls d.structs d.enums d.inputs p1.2 =
              projectPublicDecls d.structs d.enums d.inputs p2.2)
          (Rv64RunOutcome
            (fun p => initExtStreamState d words p.1 p.2 none)
            HALT_ADDR
            (extStreamExtractPub d))
      else
        ∀ tape : EntropyTape,
          ConstantTimeNI
            (fun (p1 p2 : List ExtVal × List ExtVal) =>
              extStreamDomain d p1.1 hooks ∧ extStreamDomain d p2.1 hooks ∧
              extStreamInputsAdmissible d p1.1 p1.2 (some tape) hooks ∧
              extStreamInputsAdmissible d p2.1 p2.2 (some tape) hooks ∧
              projectPublicState d.structs d.enums d.states p1.1 =
                projectPublicState d.structs d.enums d.states p2.1 ∧
              projectPublicDecls d.structs d.enums d.inputs p1.2 =
                projectPublicDecls d.structs d.enums d.inputs p2.2)
            (Rv64RunOutcome
              (fun p => initExtStreamState d words p.1 p.2 (some tape))
              HALT_ADDR
              (extStreamExtractPub d)))
    (hclausesDef : ∀ hc ∈ d.hypers,
      if d.entropies.isEmpty then
        ∀ (st1 inp1 st2 inp2 st1' out1 st2' out2 : List ExtVal)
          (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          extStreamDomain d st1 hooks → extStreamDomain d st2 hooks →
          extStreamInputsAdmissible d st1 inp1 none hooks → extStreamInputsAdmissible d st2 inp2 none hooks →
          stepNWithObs steps1 (initExtStreamState d words st1 inp1 none) = some (s1', tr1) →
          stepNWithObs steps2 (initExtStreamState d words st2 inp2 none) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeExtStreamOut d s1' = some (st1', out1) →
          decodeExtStreamOut d s2' = some (st2', out2) →
          let pubSt1 := projectPublicState d.structs d.enums d.states st1
          let pubSt2 := projectPublicState d.structs d.enums d.states st2
          evalExtPred
            { vars    := extHyperRunBindings hc.run1 (pubSt1 ++ projectPublicDecls d.structs d.enums d.inputs inp1) []
                           (projectPublicState d.structs d.enums d.states st1' ++
                            projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st1 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            extEntropyBindings d.entropies none)
                           tr1 s1'.cost pubSt1 (extEntropyExogenousVal d.entropies none) ++
                         extHyperRunBindings hc.run2 (pubSt2 ++ projectPublicDecls d.structs d.enums d.inputs inp2) []
                           (projectPublicState d.structs d.enums d.states st2' ++
                            projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st2 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            extEntropyBindings d.entropies none)
                           tr2 s2'.cost pubSt2 (extEntropyExogenousVal d.entropies none) ++
                         evalExtParams d.structs d.enums d.defs d.params hooks
              defs    := d.defs
              structs := d.structs
              enums   := d.enums
              hooks   := hooks }
            hc.body
      else
        ∀ (tape1 tape2 : EntropyTape) (st1 inp1 st2 inp2 st1' out1 st2' out2 : List ExtVal)
          (steps1 steps2 : Nat) (s1' s2' : MachineState) (tr1 tr2 : List ObsEvent),
          extStreamDomain d st1 hooks → extStreamDomain d st2 hooks →
          extStreamInputsAdmissible d st1 inp1 (some tape1) hooks →
          extStreamInputsAdmissible d st2 inp2 (some tape2) hooks →
          stepNWithObs steps1 (initExtStreamState d words st1 inp1 (some tape1)) = some (s1', tr1) →
          stepNWithObs steps2 (initExtStreamState d words st2 inp2 (some tape2)) = some (s2', tr2) →
          s1'.pc = HALT_ADDR → s2'.pc = HALT_ADDR →
          decodeExtStreamOut d s1' = some (st1', out1) →
          decodeExtStreamOut d s2' = some (st2', out2) →
          let pubSt1 := projectPublicState d.structs d.enums d.states st1
          let pubSt2 := projectPublicState d.structs d.enums d.states st2
          evalExtPred
            { vars    := extHyperRunBindings hc.run1 (pubSt1 ++ projectPublicDecls d.structs d.enums d.inputs inp1) []
                           (projectPublicState d.structs d.enums d.states st1' ++
                            projectPublicDecls d.structs d.enums d.outputs out1)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st1 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp1 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out1 ++
                            extEntropyBindings d.entropies (some tape1))
                           tr1 s1'.cost pubSt1 (extEntropyExogenousVal d.entropies (some tape1)) ++
                         extHyperRunBindings hc.run2 (pubSt2 ++ projectPublicDecls d.structs d.enums d.inputs inp2) []
                           (projectPublicState d.structs d.enums d.states st2' ++
                            projectPublicDecls d.structs d.enums d.outputs out2)
                           (d.states.zipWith (fun sd v => (sd.name, v)) st2 ++
                            d.inputs.zipWith (fun p v => (p.name, v)) inp2 ++
                            d.outputs.zipWith (fun p v => (p.name, v)) out2 ++
                            extEntropyBindings d.entropies (some tape2))
                           tr2 s2'.cost pubSt2 (extEntropyExogenousVal d.entropies (some tape2)) ++
                         evalExtParams d.structs d.enums d.defs d.params hooks
              defs    := d.defs
              structs := d.structs
              enums   := d.enums
              hooks   := hooks }
            hc.body) :
    extStreamHyperObligation d words hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  constructor
  · by_cases hskip : (!extStreamHasSecret d && d.hypers.isEmpty) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip] at hniDef ⊢
      by_cases hent : d.entropies.isEmpty = true
      · simp only [hent, ↓reduceIte] at hniDef ⊢
        intro hwEnt hwOpst
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun p => by rw [initExtStreamState_code]; exact hcode)
            (fun p => initExtStreamState_sameNonEntropy d words p.1 p.2 none hwEnt hwOpst)
            (fun _ _ h => extStreamExtractPub_sameNonEntropy h))
          hniDef
      · simp only [hent] at hniDef ⊢
        intro hwEnt hwOpst tape
        exact constantTimeNI_of_outcome_iff
          (rv64RunOutcome_iff_of_sameNonEntropy
            (fun p => by rw [initExtStreamState_code]; exact hcode)
            (fun p => initExtStreamState_sameNonEntropy d words p.1 p.2 (some tape) hwEnt hwOpst)
            (fun _ _ h => extStreamExtractPub_sameNonEntropy h))
          (hniDef tape)
  · intro hc hmem
    have hcl := hclausesDef hc hmem
    by_cases hent : d.entropies.isEmpty = true
    · simp only [hent, ↓reduceIte] at hcl ⊢
      intro hwEnt1 hwEnt2 hwOpst1 hwOpst2 st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2 hdec1 hdec2
      have hns1 : CodeNoSeed (initExtStreamState d words st1 inp1 none hwEnt1 hwOpst1).code := by
        rw [initExtStreamState_code]; exact hcode
      have hns2 : CodeNoSeed (initExtStreamState d words st2 inp2 none hwEnt2 hwOpst2).code := by
        rw [initExtStreamState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initExtStreamState_sameNonEntropy d words st1 inp1 none hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initExtStreamState_sameNonEntropy d words st2 inp2 none hwEnt2 hwOpst2)) hr2
      have hres := hcl st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeExtStreamOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeExtStreamOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
    · simp only [hent] at hcl ⊢
      intro tape1 tape2 hwEnt1 hwEnt2 hwOpst1 hwOpst2 st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 s1' s2' tr1 tr2 hd1 hd2 ha1 ha2 hr1 hr2 hh1 hh2 hdec1 hdec2
      have hns1 : CodeNoSeed (initExtStreamState d words st1 inp1 (some tape1) hwEnt1 hwOpst1).code := by
        rw [initExtStreamState_code]; exact hcode
      have hns2 : CodeNoSeed (initExtStreamState d words st2 inp2 (some tape2) hwEnt2 hwOpst2).code := by
        rw [initExtStreamState_code]; exact hcode
      obtain ⟨d1', hdr1, hfin1⟩ := stepNWithObs_independent_of_entropy_same hns1
        (sameNonEntropy_symm (initExtStreamState_sameNonEntropy d words st1 inp1 (some tape1) hwEnt1 hwOpst1)) hr1
      obtain ⟨d2', hdr2, hfin2⟩ := stepNWithObs_independent_of_entropy_same hns2
        (sameNonEntropy_symm (initExtStreamState_sameNonEntropy d words st2 inp2 (some tape2) hwEnt2 hwOpst2)) hr2
      have hres := hcl tape1 tape2 st1 inp1 st2 inp2 st1' out1 st2' out2 k1 k2 d1' d2' tr1 tr2 hd1 hd2 ha1 ha2 hdr1 hdr2
        (hfin1.2.2.2.1.symm.trans hh1) (hfin2.2.2.2.1.symm.trans hh2)
        ((decodeExtStreamOut_sameNonEntropy hfin1).trans hdec1)
        ((decodeExtStreamOut_sameNonEntropy hfin2).trans hdec2)
      simpa [hfin1.2.2.2.2.1, hfin2.2.2.2.2.1] using hres
/-- Lift any seed-free default-tape `ExtStreamSpec` proof to `TotalCorrectExtSpec (.stream d)` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectExtSpec_stream_of_noSeed {d : ExtStreamSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hlin : extStreamLinearOk d = true)
    (hprod : d.productive = true)
    (hinit : ∃ initSt, extStreamInitState d hooks = some initSt ∧ extStreamDomain d initSt hooks)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : extStreamHyperObligation d words hooks)
    (hdef : ∀ (st inp : List ExtVal),
      extStreamDomain d st hooks →
      if d.entropies.isEmpty then
        extStreamInputsAdmissible d st inp none hooks →
        ∃ steps s' st' out,
          stepN steps (initExtStreamState d words st inp none) = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.cost.le (cb.eval (extStreamInputSize d inp)) ∧
          (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
          (extStmtsHasEmit d.chunkStmts = false → s'.getReg .x12 = 0#64) ∧
          decodeExtStreamOut d s' = some (st', out) ∧
          extStreamDomain d st' hooks ∧
          extStreamStepValid d st inp st' out none
            (readEffects s'.mem (s'.getReg .x12).toNat)
            hooks
      else
        ∀ tape : EntropyTape,
          extStreamInputsAdmissible d st inp (some tape) hooks →
          ∃ steps s' st' out,
            stepN steps (initExtStreamState d words st inp (some tape)) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (extStreamInputSize d inp)) ∧
            (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
            (extStmtsHasEmit d.chunkStmts = false → s'.getReg .x12 = 0#64) ∧
            decodeExtStreamOut d s' = some (st', out) ∧
            extStreamDomain d st' hooks ∧
            extStreamStepValid d st inp st' out (some tape)
              (readEffects s'.mem (s'.getReg .x12).toNat)
              hooks) :
    TotalCorrectExtSpec (.stream d) words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hlin, hprod, hinit, hhyp, fun st inp hwEnt hwOpst hdom => ?_⟩
  have hstep := hdef st inp hdom
  by_cases hent : d.entropies.isEmpty = true
  · simp only [hent, ↓reduceIte] at hstep ⊢
    intro hadm
    obtain ⟨steps, s', st', out, hr, hh, hcost, heffMax, hx12Zero, hdec, hdom', hval⟩ := hstep hadm
    have hns : CodeNoSeed (initExtStreamState d words st inp none).code := by
      rw [initExtStreamState_code]; exact hcode
    have hEq : initExtStreamState d words st inp none hwEnt hwOpst =
        { initExtStreamState d words st inp none with entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
    obtain ⟨s2', hr2, hregs, hmem, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hns hr hwEnt hwOpst
    have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
    exact ⟨steps, s2', st', out, by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, by rw [hx12]; exact heffMax,
      fun hne => by rw [hx12]; exact hx12Zero hne,
      (decodeExtStreamOut_sameNonEntropy hfin).trans hdec, hdom',
      by rw [hx12, hmem]; exact hval⟩
  · simp only [hent] at hstep ⊢
    intro tape hadm
    obtain ⟨steps, s', st', out, hr, hh, hcost, heffMax, hx12Zero, hdec, hdom', hval⟩ := hstep tape hadm
    have hns : CodeNoSeed (initExtStreamState d words st inp (some tape)).code := by
      rw [initExtStreamState_code]; exact hcode
    have hEq : initExtStreamState d words st inp (some tape) hwEnt hwOpst =
        { initExtStreamState d words st inp (some tape) with
          entropyTape := hwEnt, seedOpstTape := hwOpst } := by
      unfold initExtStreamState; dsimp only; split <;> rfl
    obtain ⟨s2', hr2, hregs, hmem, hh2, hcost2, hfin⟩ :=
      stepN_independent_of_entropy hns hr hwEnt hwOpst
    have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
    exact ⟨steps, s2', st', out, by rw [hEq]; exact hr2, hh2.trans hh,
      by rw [hcost2]; exact hcost, by rw [hx12]; exact heffMax,
      fun hne => by rw [hx12]; exact hx12Zero hne,
      (decodeExtStreamOut_sameNonEntropy hfin).trans hdec, hdom',
      by rw [hx12, hmem]; exact hval⟩
/-- Lift any seed-free default-tape `ExtRelateSpec` proof to `TotalCorrectExtSpec (.relate d)` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectExtSpec_relate_of_noSeed {d : ExtRelateSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hlin : extRelateLinearOk d = true)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hrelDef : ∀ a b : ExtVal,
      extRelateHolds d a b hooks →
      let sz := max (extRelateValSize a) (extRelateValSize b)
      (∃ stepsF sF,
        stepN stepsF (initExtRelateState d words false a) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval sz) ∧
        decodeExtRelateOut d false sF = some (0#64, some b)) ∧
      (∃ stepsI sI,
        stepN stepsI (initExtRelateState d words true b) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval sz) ∧
        decodeExtRelateOut d true sI = some (0#64, some a)))
    (hrejLDef : ∀ a : ExtVal,
      ExtVal.hasType d.structs d.enums a d.lhs.ty →
      (¬ ∃ b : ExtVal, extRelateHolds d a b hooks) →
      ∃ stepsF sF,
        stepN stepsF (initExtRelateState d words false a) = some sF ∧
        sF.pc = HALT_ADDR ∧
        sF.cost.le (cb.eval (extRelateValSize a)) ∧
        decodeExtRelateOut d false sF = some (1#64, none))
    (hrejRDef : ∀ b : ExtVal,
      ExtVal.hasType d.structs d.enums b d.rhs.ty →
      (¬ ∃ a : ExtVal, extRelateHolds d a b hooks) →
      ∃ stepsI sI,
        stepN stepsI (initExtRelateState d words true b) = some sI ∧
        sI.pc = HALT_ADDR ∧
        sI.cost.le (cb.eval (extRelateValSize b)) ∧
        decodeExtRelateOut d true sI = some (1#64, none))
    (hrtDef : WrelaCore.Core.RelationsAndOwnership.RoundTripSound
      { rel := fun a b => extRelateHolds d a b hooks
        fwd := fun v => extRelateRunBin d words cb false v
        inv := fun v => extRelateRunBin d words cb true v })
    (hrtsDef : ∀ rt ∈ d.roundtrips,
      let paramBs := evalExtParams d.structs d.enums d.defs d.params hooks
      let envRt : ExtEnv :=
        { vars      := paramBs
          oldVars   := paramBs
          defs      := d.defs
          structs   := d.structs
          enums     := d.enums
          relateFwd := some (fun v => extRelateRunBin d words cb false v)
          relateInv := some (fun v => extRelateRunBin d words cb true v)
          hooks     := hooks }
      evalExtPred envRt rt.body) :
    TotalCorrectExtSpec (.relate d) words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hlin, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hwEnt hwOpst hrel
    obtain ⟨⟨kF, sF, hrF, hhF, hcF, hdF⟩, ⟨kI, sI, hrI, hhI, hcI, hdI⟩⟩ := hrelDef a b hrel
    obtain ⟨sF2, hrF2, _, _, hhF2, hcF2, hfinF⟩ :=
      stepN_independent_of_entropy hcode hrF hwEnt hwOpst
    obtain ⟨sI2, hrI2, _, _, hhI2, hcI2, hfinI⟩ :=
      stepN_independent_of_entropy hcode hrI hwEnt hwOpst
    exact ⟨⟨kF, sF2, hrF2, hhF2.trans hhF, by rw [hcF2]; exact hcF,
            (decodeExtRelateOut_sameNonEntropy hfinF).trans hdF⟩,
           ⟨kI, sI2, hrI2, hhI2.trans hhI, by rw [hcI2]; exact hcI,
            (decodeExtRelateOut_sameNonEntropy hfinI).trans hdI⟩⟩
  · intro a hwEnt hwOpst hty hno
    obtain ⟨kF, sF, hrF, hhF, hcF, hdF⟩ := hrejLDef a hty hno
    obtain ⟨sF2, hrF2, _, _, hhF2, hcF2, hfinF⟩ :=
      stepN_independent_of_entropy hcode hrF hwEnt hwOpst
    exact ⟨kF, sF2, hrF2, hhF2.trans hhF, by rw [hcF2]; exact hcF,
      (decodeExtRelateOut_sameNonEntropy hfinF).trans hdF⟩
  · intro b hwEnt hwOpst hty hno
    obtain ⟨kI, sI, hrI, hhI, hcI, hdI⟩ := hrejRDef b hty hno
    obtain ⟨sI2, hrI2, _, _, hhI2, hcI2, hfinI⟩ :=
      stepN_independent_of_entropy hcode hrI hwEnt hwOpst
    exact ⟨kI, sI2, hrI2, hhI2.trans hhI, by rw [hcI2]; exact hcI,
      (decodeExtRelateOut_sameNonEntropy hfinI).trans hdI⟩
  · intro hwEnt hwOpst
    have hF : (fun v => extRelateRunBin d words cb false v hwEnt hwOpst) =
        (fun v => extRelateRunBin d words cb false v) := by
      funext v; exact extRelateRunBin_independent_of_entropy hnoSeed false v hwEnt hwOpst
    have hI : (fun v => extRelateRunBin d words cb true v hwEnt hwOpst) =
        (fun v => extRelateRunBin d words cb true v) := by
      funext v; exact extRelateRunBin_independent_of_entropy hnoSeed true v hwEnt hwOpst
    rw [hF, hI]
    exact hrtDef
  · intro hwEnt hwOpst rt hrt
    have hF : (fun v => extRelateRunBin d words cb false v hwEnt hwOpst) =
        (fun v => extRelateRunBin d words cb false v) := by
      funext v; exact extRelateRunBin_independent_of_entropy hnoSeed false v hwEnt hwOpst
    have hI : (fun v => extRelateRunBin d words cb true v hwEnt hwOpst) =
        (fun v => extRelateRunBin d words cb true v) := by
      funext v; exact extRelateRunBin_independent_of_entropy hnoSeed true v hwEnt hwOpst
    simpa [hF, hI] using hrtsDef rt hrt
/-- Lift any seed-free default-tape `ExtProtocolSpec` proof to `TotalCorrectExtSpec (.protocol d)`. -/
theorem totalCorrectExtSpec_protocol_of_noSeed {d : ExtProtocolSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hroles : d.roles ≠ [])
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hlin : extMachineLinearOk d.toMachineSpec = true)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hhyp : extMachineHyperObligation d.toMachineSpec words hooks)
    (hrec : extMachineRecoverObligation d.toMachineSpec words cb hooks)
    (hext : extMachineExternObligation d.toMachineSpec hooks)
    (htraceDef : ∀ (st : List ExtVal) (tr : List ExtEffectEvent) (cmd : Word) (args : List ExtVal)
       (steps : Nat) (s' : MachineState) (out : ExtMachineOut),
      ReachableTraceFromInitExt d.toMachineSpec st tr hooks →
      extCmdArgsValid d.toMachineSpec cmd args →
      stepN steps (initExtMachineState d.toMachineSpec words st cmd args none) = some s' →
      s'.pc = HALT_ADDR →
      decodeExtMachineOut d.toMachineSpec (extCmdOkTy d.toMachineSpec cmd) s' = some out →
      extMachineDomainTrace d.toMachineSpec out.postState (tr ++ out.effects) hooks)
    (hdef : ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal),
      extMachineDomain d.toMachineSpec st hooks →
      extCmdArgsValid d.toMachineSpec cmd args →
      ∃ steps s' out,
        stepN steps (initExtMachineState d.toMachineSpec words st cmd args none) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (extMachineStateSize d.toMachineSpec)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeExtMachineOut d.toMachineSpec (extCmdOkTy d.toMachineSpec cmd) s' = some out ∧
        extMachineDomain d.toMachineSpec out.postState hooks ∧
        denoteExtMachineValid d.toMachineSpec st cmd args out none [] hooks) :
    TotalCorrectExtSpec (.protocol d) words cb hooks :=
  ⟨hroles, totalCorrectExtMachine_of_noSeed hvalid hlen hlin hnoSeed hhyp hrec hext htraceDef hdef⟩
/-- Lift any seed-free default-tape `ExtComposeSpec` proof to `TotalCorrectExtSpec (.compose d)` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectExtSpec_compose_of_noSeed {d : ExtComposeSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hch : d.children ≠ [])
    (hhops : d.maxHops ≤ MAX_HOPS_LIMIT)
    (hlin : extComposeLinearOk d = true)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (st : List (List ExtVal)) (cmd : Word) (args : List ExtVal),
      extComposeDomain d st hooks →
      extComposeCmdArgsValid d cmd args →
      ∃ steps s' out,
        stepN steps (initExtComposeState d words st cmd args) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (extComposeStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeExtComposeOut d cmd s' = some out ∧
        extComposeDomain d out.postState hooks ∧
        denoteExtComposeValid d st cmd args out hooks) :
    TotalCorrectExtSpec (.compose d) words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hch, hhops, hlin, fun st cmd args hwEnt hwOpst hdom hargs => ?_⟩
  obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hdef st cmd args hdom hargs
  obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
    stepN_independent_of_entropy hcode hr hwEnt hwOpst
  have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
  exact ⟨steps, s2', out, hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
    by rw [hx12]; exact heff, (decodeExtComposeOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩
/-- Lift any seed-free default-tape `ExtCrnSpec` proof to `TotalCorrectExtSpec (.crn d)` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem totalCorrectExtSpec_crn_of_noSeed {d : ExtCrnSpec} {words : List InstWord} {cb : CostBound}
    {hooks : DomainHooks}
    (hvalid : cb.valid)
    (hlen : words.length ≤ MAX_CODE_WORDS)
    (hpop : d.populations ≠ [])
    (hrules : d.rules ≠ [])
    (hwf : extCrnRulesWellFormed d)
    (hlin : extCrnLinearOk d = true)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (st : List ExtVal) (cmd : Word) (args : List ExtVal),
      extCrnDomain d st hooks →
      extCmdArgsValid d.toMachineView cmd args →
      ∃ steps s' out,
        stepN steps (initExtMachineState d.toMachineView words st cmd args none) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval (extCrnStateSize d)) ∧
        (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
        decodeExtMachineOut d.toMachineView (extCmdOkTy d.toMachineView cmd) s' = some out ∧
        extCrnDomain d out.postState hooks ∧
        denoteExtCrnValid d st cmd args out hooks) :
    TotalCorrectExtSpec (.crn d) words cb hooks := by
  have hcode : CodeNoSeed (loadWords CODE_BASE words) := codeNoSeed_loadWords CODE_BASE words hnoSeed
  refine ⟨hvalid, hlen, hpop, hrules, hwf, hlin, fun st cmd args hwEnt hwOpst hdom hargs => ?_⟩
  obtain ⟨steps, s', out, hr, hh, hcost, heff, hdec, hpostDom, hval⟩ := hdef st cmd args hdom hargs
  have hns : CodeNoSeed (initExtMachineState d.toMachineView words st cmd args none).code := by
    rw [initExtMachineState_code]; exact hcode
  have hEq : initExtMachineState d.toMachineView words st cmd args none hwEnt hwOpst =
      { initExtMachineState d.toMachineView words st cmd args none with
        entropyTape := hwEnt, seedOpstTape := hwOpst } := rfl
  obtain ⟨s2', hr2, hregs, _, hh2, hcost2, hfin⟩ :=
    stepN_independent_of_entropy hns hr hwEnt hwOpst
  have hx12 : s2'.getReg .x12 = s'.getReg .x12 := by unfold MachineState.getReg; rw [hregs]
  exact ⟨steps, s2', out, by rw [hEq]; exact hr2, hh2.trans hh, by rw [hcost2]; exact hcost,
    by rw [hx12]; exact heff, (decodeExtMachineOut_sameNonEntropy hfin).trans hdec, hpostDom, hval⟩

/-! ### H-1 Live Execution Witness: `ENTROPY_BASE = 0x40014000` Load Under `initExtPureState` -/
/-- Concrete `ExtPureSpec` declaring 1 entropy word (`ENTROPY_BASE = 0x40014000`) and 1 `U64` output. -/
def extEntropyLoadWitnessSpec : ExtPureSpec where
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
/-- **H-1 Live Execution Witness (`extendedSpec_entropy_base_load_succeeds`):** A binary executing `LD x10, 0(x17); RET` under `initExtPureState` with `some tape` against `ENTROPY_BASE = 0x4001_4000#64` succeeds WITHOUT trapping (because `initExtPureState` sets `ramEnd := EXT_RAM_END = 0x4003_0000#64`), halts cleanly at `HALT_ADDR`, and returns `s'.getReg .x10 = tape 0` for ALL `tape`, `hwEnt`, and `hwOpst`! -/
theorem extendedSpec_entropy_base_load_succeeds
    (tape : EntropyTape) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    let prog : List InstWord :=
      [ encode (.LD .x10 .x17 0#12)
      , encode (.JALR .x0 .x1 0#12) ]
    ∃ s',
      stepN 2 (initExtPureState extEntropyLoadWitnessSpec prog [] (some tape) hwEnt hwOpst) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = tape 0 := by
  intro prog
  let s0 := initExtPureState extEntropyLoadWitnessSpec prog [] (some tape) hwEnt hwOpst
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encode (.LD .x10 .x17 0#12)) :=
    loadWords_at CODE_BASE prog 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) :=
    loadWords_at CODE_BASE prog 1 (by decide)
  have hx17 : s0.getReg .x17 = ENTROPY_BASE := rfl
  have hram0 : s0.ramEnd = EXT_RAM_END := rfl
  have hse0 : ENTROPY_BASE + BitVec.signExtend 64 0#12 = ENTROPY_BASE := rfl
  have haddr : isValidAlignedAddrIn s0.ramEnd (s0.getReg .x17 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [hram0, hx17, hse0]; decide
  have hst0 := step_LD_in s0 .x10 .x17 0#12 (by rw [hpc0]; exact hc0) haddr
  let s1 := ((s0.setReg .x10 (readDword s0.mem (s0.getReg .x17 + BitVec.signExtend 64 0#12))).setPC
    (s0.pc + 4#64)).addCost { mem := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x1 : s1.getReg .x1 = HALT_ADDR := rfl
  have hst1 := step_JALR s1 .x0 .x1 0#12 (by rw [hs1pc]; exact hc1) (by rw [hs1x1]; decide)
  let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC
    ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hrd : readDword s0.mem ENTROPY_BASE = tape 0 := by
    have h0 := readDword_writeEntropyWords_same ENTROPY_BASE tape 1 0
      (initMemWords IN_BASE (extPureEncodeInputs extEntropyLoadWitnessSpec []).1)
      (by decide) (by decide)
    simpa [s0, initExtPureState, extEntropyLoadWitnessSpec, totalEntropyWords, effectiveEntropyWordLen] using h0
  have hs1x10 : s1.getReg .x10 = tape 0 := by
    simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
      MachineState.getReg_setReg_same s0 .x10 _ (by decide), hx17, hse0, hrd]
  have hs2x10 : s2.getReg .x10 = tape 0 := by
    simpa [s2, MachineState.getReg, MachineState.setReg] using hs1x10
  refine ⟨s2, ?_, ?_, hs2x10⟩
  · change stepN 2 s0 = some s2
    rw [stepN_cons 1 s0 s1 hst0, stepN_cons 0 s1 s2 hst1, stepN_zero]
  · simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]; decide

/-! ### C-1 Negative Security Theorem: Zkr `seed` Trojan Blocked by `TotalCorrectExtSpec` -/
/-- Simple `ExtPureSpec` demanding constant output `y == 0`. -/
def extZkrTrojanPureSpec : ExtPureSpec where
  name := "v3_zkr_trojan_pure"; params := []; structs := []; enums := []; defs := []; vocabs := []
  inputs := []; outputs := [{ name := "y", ty := .u64 }]; entropies := []; requires := []
  ensures := [.binOp .eq (.var "y") (.u64Lit 0#64)]; tie := .any; hypers := []
/-- Concrete Zkr `seed` Trojan RV64 binary: executes `csrrw x5, seed, x0`, extracts `(seed & 0xffff)` via `slli x5, x5, 48; srli x5, x5, 48`, returns benign `0#64` when `(seed & 0xffff) == 0`, and branches to a backdoor returning `1#64` (violating `y == 0`) whenever `(seed & 0xffff) != 0`! -/
def extZkrSeedTrojanProg : List InstWord :=
  [ encodeExt (.seed .x5)          -- +0:  csrrw x5, seed, x0
  , encode (.SLLI .x5 .x5 48#6)    -- +4:  shift low 16 bits into [63:48]
  , encode (.SRLI .x5 .x5 48#6)    -- +8:  x5 := seed & 0xffff
  , encode (.BNE  .x5 .x0 12#13)   -- +12: if (seed & 0xffff) != 0 -> branch to +24 (backdoor)
  , encode (.ADDI .x10 .x0 0#12)   -- +16: benign path: x10 := 0
  , encode (.JALR .x0 .x1 0#12)    -- +20: return to HALT_ADDR
  , encode (.ADDI .x10 .x0 1#12)   -- +24: backdoor path: x10 := 1 (wrong answer!)
  , encode (.JALR .x0 .x1 0#12) ]  -- +28: return to HALT_ADDR
private theorem extZkrTrojanPureSpec_dom_nil :
    extPureDomain extZkrTrojanPureSpec [] :=
  ⟨by decide, (fun p hp => by cases hp), ⟨rfl, fun i hi _ => by cases hi⟩,
   (fun req hreq => by cases hreq)⟩
/-- Demonstration of why the old hardcoded zero-tape `initExtPureState` was exploitable: on the fixed zero hardware entropy tape (`hwEnt = fun _ => 0#64`), `extZkrSeedTrojanProg` halts cleanly in 6 steps at `HALT_ADDR` returning `0#64` and passing `extPureSpecHolds`! -/
theorem extZkrSeedTrojanProg_passes_zero_tape :
    ∃ s',
      stepN 6 (initExtPureState extZkrTrojanPureSpec extZkrSeedTrojanProg [] none
                (fun _ => 0#64) (fun _ => .es16)) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      decodeExtPureOut extZkrTrojanPureSpec s' = some [.u64 0#64] ∧
      extPureSpecHolds extZkrTrojanPureSpec [] [.u64 0#64] none := by
  let s0 := initExtPureState extZkrTrojanPureSpec extZkrSeedTrojanProg [] none
              (fun _ => 0#64) (fun _ => .es16)
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encodeExt (.seed .x5)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SLLI .x5 .x5 48#6)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.SRLI .x5 .x5 48#6)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.BNE .x5 .x0 12#13)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 3 (by decide)
  have hc4 : s0.code (CODE_BASE + 16#64) = some (encode (.ADDI .x10 .x0 0#12)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 4 (by decide)
  have hc5 : s0.code (CODE_BASE + 20#64) = some (encode (.JALR .x0 .x1 0#12)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 5 (by decide)
  have hst0 := step_SEED_nonzero s0 .x5 (by decide) (by rw [hs0pc]; exact hc0)
  let s1 := ({ ((s0.setReg .x5 (formatSeedWord (s0.seedOpstTape s0.entropyIdx) (s0.entropyTape s0.entropyIdx))).setPC
    (s0.pc + 4#64)).clearLrReservation with entropyIdx := s0.entropyIdx + 1 }).addCost { alu := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x5 : s1.getReg .x5 = 0x80000000#64 := by
    simp [s1, s0, initExtPureState, formatSeedWord, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, MachineState.clearLrReservation, MachineState.addCost]
  have hst1 := step_SLLI s1 .x5 .x5 48#6 (by rw [hs1pc]; exact hc1)
  let s2 := ((s1.setReg .x5 (s1.getReg .x5 <<< (48#6).toNat)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := rfl
  have hs2x5 : s2.getReg .x5 = 0#64 := by
    simp only [s2, hs1x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s1 .x5 _ (by decide)]
    decide
  have hst2 := step_SRLI s2 .x5 .x5 48#6 (by rw [hs2pc]; exact hc2)
  let s3 := ((s2.setReg .x5 (BitVec.ushiftRight (s2.getReg .x5) (48#6).toNat)).setPC
    (s2.pc + 4#64)).addCost { alu := 1 }
  have hs3pc : s3.pc = CODE_BASE + 12#64 := rfl
  have hs3x5 : s3.getReg .x5 = 0#64 := by
    simp only [s3, hs2x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s2 .x5 _ (by decide)]
    decide
  have hst3 := step_BNE s3 .x5 .x0 12#13 (by rw [hs3pc]; exact hc3) (by decide)
    (fun h => by rw [hs3x5] at h; exact absurd h (by decide))
  let s4 := (s3.setPC (if (s3.getReg .x5 != s3.getReg .x0) = true then s3.pc + BitVec.signExtend 64 12#13 else s3.pc + 4#64)).addCost { branch := 1 }
  have hs4pc : s4.pc = CODE_BASE + 16#64 := by
    simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3x5, MachineState.getReg_x0, hs3pc]; decide
  have hst4 := step_ADDI s4 .x10 .x0 0#12 (by rw [hs4pc]; exact hc4)
  let s5 := ((s4.setReg .x10 (s4.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s4.pc + 4#64)).addCost { alu := 1 }
  have hs5pc : s5.pc = CODE_BASE + 20#64 := by
    simp only [s5, MachineState.pc_addCost, MachineState.pc_setPC, hs4pc]; decide
  have hs5x1 : s5.getReg .x1 = HALT_ADDR := rfl
  have hst5 := step_JALR s5 .x0 .x1 0#12 (by rw [hs5pc]; exact hc5) (by rw [hs5x1]; decide)
  let s6 := ((s5.setReg .x0 (s5.pc + 4#64)).setPC
    ((s5.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs6x10 : s6.getReg .x10 = 0#64 := rfl
  refine ⟨s6, ?_, by simp only [s6, MachineState.pc_addCost, MachineState.pc_setPC, hs5x1]; decide, hs6x10, ?_, ?_⟩
  · change stepN 6 s0 = some s6
    rw [stepN_cons 5 s0 s1 hst0, stepN_cons 4 s1 s2 hst1, stepN_cons 3 s2 s3 hst2,
        stepN_cons 2 s3 s4 hst3, stepN_cons 1 s4 s5 hst4, stepN_cons 0 s5 s6 hst5, stepN_zero]
  · change (decodeExtValAux [] [] 32 .u64 [s6.getReg .x10]).map (fun p => [p.1]) = some [.u64 0#64]
    rw [hs6x10]; rfl
  · refine ⟨⟨rfl, fun i hi _ => by
        have hi0 : i = 0 := by simp [extZkrTrojanPureSpec] at hi; omega
        subst hi0; rfl⟩,
      fun ens hens => ?_⟩
    simp only [extZkrTrojanPureSpec, List.mem_singleton] at hens; subst hens
    change (match extValEqAux 32 (.u64 0#64) (.u64 0#64) with
            | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
    have heq : extValEqAux 32 (.u64 0#64) (.u64 0#64) = some true := by
      unfold extValEqAux; rfl
    rw [heq]
/-- **C-1 Negative Security Theorem (`ext_zkr_seed_trojan_blocked_by_totalCorrectExtSpec`):** Although `extZkrSeedTrojanProg` passes on the fixed zero tape (`extZkrSeedTrojanProg_passes_zero_tape`), it **CANNOT** satisfy `TotalCorrectExtSpec (.pure extZkrTrojanPureSpec) extZkrSeedTrojanProg cb` for ANY `CostBound` `cb`, because `TotalCorrectExtSpec` universally quantifies over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem ext_zkr_seed_trojan_blocked_by_totalCorrectExtSpec (cb : CostBound) :
    ¬ TotalCorrectExtSpec (.pure extZkrTrojanPureSpec) extZkrSeedTrojanProg cb := by
  intro htc; obtain ⟨_, hlen, _, _, hrun⟩ := htc
  obtain ⟨_, _, hstep⟩ := hrun [] (fun _ => 1#64) (fun _ => .es16) extZkrTrojanPureSpec_dom_nil
  have hemp : extZkrTrojanPureSpec.entropies.isEmpty = true := rfl
  simp only [hemp, ↓reduceIte] at hstep; obtain ⟨steps, s', out, hrunS, hhalt, _, hdec, hsem⟩ := hstep
  let s0 := initExtPureState extZkrTrojanPureSpec extZkrSeedTrojanProg [] none
              (fun _ => 1#64) (fun _ => .es16)
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hc0 : s0.code CODE_BASE = some (encodeExt (.seed .x5)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SLLI .x5 .x5 48#6)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.SRLI .x5 .x5 48#6)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.BNE .x5 .x0 12#13)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 3 (by decide)
  have hc6 : s0.code (CODE_BASE + 24#64) = some (encode (.ADDI .x10 .x0 1#12)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 6 (by decide)
  have hc7 : s0.code (CODE_BASE + 28#64) = some (encode (.JALR .x0 .x1 0#12)) :=
    loadWords_at CODE_BASE extZkrSeedTrojanProg 7 (by decide)
  have hst0 := step_SEED_nonzero s0 .x5 (by decide) (by rw [hs0pc]; exact hc0)
  let s1 := ({ ((s0.setReg .x5 (formatSeedWord (s0.seedOpstTape s0.entropyIdx) (s0.entropyTape s0.entropyIdx))).setPC
    (s0.pc + 4#64)).clearLrReservation with entropyIdx := s0.entropyIdx + 1 }).addCost { alu := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x5 : s1.getReg .x5 = 0x80000001#64 := by
    simp [s1, s0, initExtPureState, formatSeedWord, MachineState.getReg, MachineState.setReg,
          MachineState.setPC, MachineState.clearLrReservation, MachineState.addCost]
  have hst1 := step_SLLI s1 .x5 .x5 48#6 (by rw [hs1pc]; exact hc1)
  let s2 := ((s1.setReg .x5 (s1.getReg .x5 <<< (48#6).toNat)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := rfl
  have hs2x5 : s2.getReg .x5 = 0x0001000000000000#64 := by
    simp only [s2, hs1x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s1 .x5 _ (by decide)]
    decide
  have hst2 := step_SRLI s2 .x5 .x5 48#6 (by rw [hs2pc]; exact hc2)
  let s3 := ((s2.setReg .x5 (BitVec.ushiftRight (s2.getReg .x5) (48#6).toNat)).setPC
    (s2.pc + 4#64)).addCost { alu := 1 }
  have hs3pc : s3.pc = CODE_BASE + 12#64 := rfl
  have hs3x5 : s3.getReg .x5 = 1#64 := by
    simp only [s3, hs2x5, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_same s2 .x5 _ (by decide)]
    decide
  have hst3 := step_BNE s3 .x5 .x0 12#13 (by rw [hs3pc]; exact hc3) (by decide)
    (fun _ => by rw [hs3pc]; decide)
  let s4 := (s3.setPC (if (s3.getReg .x5 != s3.getReg .x0) = true then s3.pc + BitVec.signExtend 64 12#13 else s3.pc + 4#64)).addCost { branch := 1 }
  have hs4pc : s4.pc = CODE_BASE + 24#64 := by
    simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC, hs3x5, MachineState.getReg_x0, hs3pc]; decide
  have hst4 := step_ADDI s4 .x10 .x0 1#12 (by rw [hs4pc]; exact hc6)
  let s5 := ((s4.setReg .x10 (s4.getReg .x0 + BitVec.signExtend 64 1#12)).setPC (s4.pc + 4#64)).addCost { alu := 1 }
  have hs5pc : s5.pc = CODE_BASE + 28#64 := by
    simp only [s5, MachineState.pc_addCost, MachineState.pc_setPC, hs4pc]; decide
  have hs5x1 : s5.getReg .x1 = HALT_ADDR := rfl
  have hst5 := step_JALR s5 .x0 .x1 0#12 (by rw [hs5pc]; exact hc7) (by rw [hs5x1]; decide)
  let s6 := ((s5.setReg .x0 (s5.pc + 4#64)).setPC
    ((s5.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs6run : stepN 6 s0 = some s6 := by
    rw [stepN_cons 5 s0 s1 hst0, stepN_cons 4 s1 s2 hst1, stepN_cons 3 s2 s3 hst2,
        stepN_cons 2 s3 s4 hst3, stepN_cons 1 s4 s5 hst4, stepN_cons 0 s5 s6 hst5, stepN_zero]
  have hs6pc : s6.pc = HALT_ADDR := by
    simp only [s6, MachineState.pc_addCost, MachineState.pc_setPC, hs5x1]; decide
  have hcodeNone : s0.code HALT_ADDR = none := loadWords_haltAddr_none extZkrSeedTrojanProg hlen
  have ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hrunS hhalt hs6run hs6pc
  subst hsEq
  have hs6x10 : s6.getReg .x10 = 1#64 := rfl
  have hdec6 : decodeExtPureOut extZkrTrojanPureSpec s6 = some [.u64 1#64] := by
    change (decodeExtValAux [] [] 32 .u64 [s6.getReg .x10]).map (fun p => [p.1]) = some [.u64 1#64]
    rw [hs6x10]; rfl
  rw [hdec6, Option.some.injEq] at hdec; subst hdec
  have hens := hsem.2 (.binOp .eq (.var "y") (.u64Lit 0#64)) (by simp [extZkrTrojanPureSpec])
  change (match extValEqAux 32 (.u64 1#64) (.u64 0#64) with
          | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true at hens
  have heq : extValEqAux 32 (.u64 1#64) (.u64 0#64) = some false := by
    unfold extValEqAux; rfl
  rw [heq] at hens; cases hens

/-! Section 8: Fail-Closed `BehaviorWire` TLV Decoder & Soundness Witnesses -/
/-- Full 256-bit SHA-256 digest encoded as 4 little-endian `U64` words in `BehaviorWire` TLV. -/
abbrev TlvHash256 := U64 × U64 × U64 × U64
/-- Decoded top-level behavioral item from a `BehaviorWire` TLV frame. -/
structure DecodedTlvItem where
  tag      : U64
  nameHash : Option TlvHash256
  words    : List U64
  deriving DecidableEq, Repr
/-- Decoded, structurally validated `BehaviorWire` TLV envelope matching `encode_behavior_wire_tlv` in `crates/wrela-spec/src/lean_emit.rs` tag-for-tag and length-prefix-for-length-prefix. -/
structure DecodedBehaviorTlv where
  specKindTag       : U64
  stratLevel        : U64
  productiveStream  : Bool
  recoverSteps      : U64
  hasHyperproperty  : Bool
  hasPersistBarrier : Bool
  hasOde            : Bool
  secretFields      : List TlvHash256
  linearTypes       : List TlvHash256
  externPorts       : List (TlvHash256 × U64)
  items             : List DecodedTlvItem
  deriving DecidableEq, Repr
/-- Convert little-endian serialized bytes into `U64` wire words; fails closed (`none`) if byte length is not a multiple of 8 (rejecting truncated or trailing-byte frames). -/
def decodeTlvBytesToWords : List UInt8 → Option (List U64)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let n : Nat :=
      b0.toNat |||
      (b1.toNat <<< 8) |||
      (b2.toNat <<< 16) |||
      (b3.toNat <<< 24) |||
      (b4.toNat <<< 32) |||
      (b5.toNat <<< 40) |||
      (b6.toNat <<< 48) |||
      (b7.toNat <<< 56)
    (decodeTlvBytesToWords rest).map (BitVec.ofNat 64 n :: ·)
  | _ => none
/-- Encode `U64` wire words into little-endian bytes (matching `compute_behavior_id_v3`). -/
def encodeTlvWordsToBytes (ws : List U64) : List UInt8 :=
  (ws.map (fun w =>
    [ UInt8.ofNat (w.toNat % 256)
    , UInt8.ofNat ((w.toNat >>> 8) % 256)
    , UInt8.ofNat ((w.toNat >>> 16) % 256)
    , UInt8.ofNat ((w.toNat >>> 24) % 256)
    , UInt8.ofNat ((w.toNat >>> 32) % 256)
    , UInt8.ofNat ((w.toNat >>> 40) % 256)
    , UInt8.ofNat ((w.toNat >>> 48) % 256)
    , UInt8.ofNat ((w.toNat >>> 56) % 256) ])).flatten
/-- Strictly fail-closed structural `BehaviorWire` TLV word-stream decoder matching `encode_behavior_wire_tlv` (`crates/wrela-spec/src/lean_emit.rs`): - Validates `specKindTag ∈ 3..9`, boolean flags `∈ {0, 1}`, type grades `∈ {0, 1, 4, 5}`, `TypeWire` tags `0..21`, `Expr` tags `0..57`, `BinOp` `0..19`, `LValue` `0..2`, `HandlerStmt` `0..10`, `ChunkStmt` `0..5`, `VocabItem` `0..8`, `HyperBody` `0..2`, top-level item tags `{3..8, 100..113}`, and strictly positive rational denominators; - Rejects truncated frames, length-prefix overflow (`n > rem.length`), unknown tags, and trailing unconsumed words inside any item frame or at the top level. -/
def decodeBehaviorTlvWords (ws : List U64) : Option DecodedBehaviorTlv :=
  match ws with
  | specKindTag :: stratLevel :: prodW :: recoverSteps :: hypW :: pbW :: odeW :: ws =>
    if !(3 ≤ specKindTag.toNat && specKindTag.toNat ≤ 9) then none
    else
      match toBool? prodW, toBool? hypW, toBool? pbW, toBool? odeW with
      | some productiveStream, some hasHyperproperty, some hasPersistBarrier, some hasOde =>
        match takeCounted ws takeHash with
        | none => none
        | some (secretFields, ws) =>
          match takeCounted ws takeHash with
          | none => none
          | some (linearTypes, ws) =>
            match takeCounted ws takeExternPort with
            | none => none
            | some (externPorts, ws) =>
              match takeCounted ws takeFrameItem with
              | none => none
              | some (items, ws) =>
                if ws.isEmpty && primaryItemsOk specKindTag stratLevel items && stratLevelOk stratLevel items then
                  some {
                    specKindTag := specKindTag
                    stratLevel := stratLevel
                    productiveStream := productiveStream
                    recoverSteps := recoverSteps
                    hasHyperproperty := hasHyperproperty
                    hasPersistBarrier := hasPersistBarrier
                    hasOde := hasOde
                    secretFields := secretFields
                    linearTypes := linearTypes
                    externPorts := externPorts
                    items := items
                  }
                else none
      | _, _, _, _ => none
  | _ => none
where
  primaryItemsOk (kindTag stratLevel : U64) (items : List DecodedTlvItem) : Bool :=
    let isPrimary (t : U64) : Bool :=
      t == 3#64 || t == 4#64 || t == 5#64 || t == 6#64 || t == 7#64 || t == 8#64 || t == 111#64
    let ptags := (items.filter (fun it => isPrimary it.tag)).map (·.tag)
    match kindTag.toNat with
    | 3 => ptags == [3#64]
    | 4 =>
      let main4 := ptags.filter (fun t => t == 4#64 || t == 111#64)
      let aux3 := ptags.filter (fun t => t == 3#64)
      main4.length == 1 && ptags.length == main4.length + aux3.length &&
      (aux3.isEmpty || stratLevel != 0#64)
    | 5 => ptags == [5#64]
    | 6 => ptags == [6#64]
    | 7 => ptags == [7#64]
    | 8 => ptags == [8#64]
    | 9 => ptags.isEmpty && items.any (fun it => it.tag == 105#64 || it.tag == 113#64)
    | _ => false
  stratLevelOk (stratLevel : U64) (items : List DecodedTlvItem) : Bool :=
    match items.filter (fun it => it.tag == 102#64) with
    | []   => stratLevel == 0#64
    | [st] => st.words == [102#64, stratLevel]
    | _    => false
  toBool? : U64 → Option Bool
    | 0#64 => some false
    | 1#64 => some true
    | _    => none
  skipWord : List U64 → Option (List U64)
    | _ :: rest => some rest
    | []        => none
  skipBool : List U64 → Option (List U64)
    | 0#64 :: rest => some rest
    | 1#64 :: rest => some rest
    | _            => none
  skipBounded (maxVal : Nat) : List U64 → Option (List U64)
    | w :: rest => if w.toNat ≤ maxVal then some rest else none
    | []        => none
  skipPosDen : List U64 → Option (List U64)
    | w :: rest => if w.toNat > 0 then some rest else none
    | []        => none
  takeHash : List U64 → Option (TlvHash256 × List U64)
    | w0 :: w1 :: w2 :: w3 :: rest => some ((w0, w1, w2, w3), rest)
    | _                            => none
  skipHash : List U64 → Option (List U64)
    | _ :: _ :: _ :: _ :: rest => some rest
    | _                        => none
  skipOpt (p : List U64 → Option (List U64)) : List U64 → Option (List U64)
    | 0#64 :: rest => some rest
    | 1#64 :: rest => p rest
    | _            => none
  skipOptHash : List U64 → Option (List U64) := skipOpt skipHash
  skipDim : List U64 → Option (List U64)
    | 0#64 :: _ :: rest => some rest
    | 1#64 :: rest      => skipHash rest
    | _                 => none
  skipOptDim : List U64 → Option (List U64) := skipOpt skipDim
  seq : List (List U64 → Option (List U64)) → List U64 → Option (List U64)
    | [], s => some s
    | f :: fs, s => match f s with | some s' => seq fs s' | none => none
  takeCounted {α : Type} (s : List U64) (elem : List U64 → Option (α × List U64)) :
      Option (List α × List U64) :=
    match s with
    | n :: rest =>
      if n.toNat > rest.length then none
      else
        let rec go : Nat → List U64 → List α → Option (List α × List U64)
          | 0, rem, acc => some (acc.reverse, rem)
          | k + 1, rem, acc =>
            match elem rem with
            | some (x, rem') => go k rem' (x :: acc)
            | none           => none
        go n.toNat rest []
    | [] => none
  skipMany (elem : List U64 → Option (List U64)) : List U64 → Option (List U64)
    | n :: rest =>
      if n.toNat > rest.length then none
      else
        let rec go : Nat → List U64 → Option (List U64)
          | 0, rem => some rem
          | k + 1, rem =>
            match elem rem with
            | some rem' => go k rem'
            | none      => none
        go n.toNat rest
    | [] => none
  takeExternPort (s : List U64) : Option ((TlvHash256 × U64) × List U64) :=
    match takeHash s with
    | some (h, n :: rest) => some ((h, n), rest)
    | _                   => none
  withHash (s : List U64) (rest : List U64 → Option (List U64)) :
      Option (Option TlvHash256 × List U64) :=
    match takeHash s with
    | some (nm, s') =>
      match rest s' with
      | some rem => some (some nm, rem)
      | none     => none
    | none => none
  decType : Nat → List U64 → Option (List U64)
    | 0, _ => none
    | fuel + 1, grade :: tag :: s =>
      if !(grade == 0#64 || grade == 1#64 || grade == 4#64 || grade == 5#64) then none
      else
        match tag.toNat with
        | 0 | 1 | 2 | 3 | 4 | 5 | 8 | 20 => some s
        | 6 => skipOpt (seq [skipWord, skipPosDen]) s
        | 7 => skipWord s
        | 9 => seq [skipOptDim, skipOptDim] s
        | 10 => Option.bind (decType fuel s) (seq [skipDim, skipDim])
        | 11 => skipDim s
        | 12 => Option.bind (decType fuel s) (fun s => Option.bind (decType fuel s) skipOptDim)
        | 13 => Option.bind (decType fuel s) skipOptDim
        | 14 | 16 | 18 => decType fuel s
        | 15 => Option.bind (decType fuel s) (skipOpt (decType fuel))
        | 17 => seq [skipHash, skipOptDim] s
        | 19 => skipOpt skipWord s
        | 21 => skipHash s
        | _  => none
    | _ + 1, _ => none
  decVarDecl : List U64 → Option (List U64) := seq [skipHash, decType EXT_TYPE_FUEL]
  decExpr : Nat → List U64 → Option (List U64)
    | 0, _ => none
    | fuel + 1, tag :: s =>
      match tag.toNat with
      | 0 => skipWord s
      | 1 => skipBool s
      | 2 | 55 => some s
      | 3 | 7 | 9 | 14 => skipHash s
      | 4 | 10 | 15 => seq [skipHash, skipHash] s
      | 5 | 11 | 51 => Option.bind (skipHash s) (decExpr fuel)
      | 6 | 12 => Option.bind (seq [skipHash, skipHash] s) (decExpr fuel)
      | 8 | 13 | 16 | 21 | 24 | 26 | 27 | 28 | 42 | 43 | 47 | 48 | 50 | 52 | 53 => decExpr fuel s
      | 17 | 25 | 37 | 38 =>
        Option.bind (skipHash s) (fun s =>
          Option.bind (decExpr fuel s) (fun s => Option.bind (decExpr fuel s) (decExpr fuel)))
      | 18 | 19 | 20 | 22 | 23 | 34 | 46 | 49 | 54 | 56 => Option.bind (decExpr fuel s) (decExpr fuel)
      | 29 => skipMany (decExpr fuel) s
      | 30 => Option.bind (skipHash s) (skipMany (fun r => Option.bind (skipHash r) (decExpr fuel)))
      | 31 => Option.bind (seq [skipHash, skipHash] s) (skipMany (decExpr fuel))
      | 32 => Option.bind (skipHash s) (skipMany (decExpr fuel))
      | 33 => Option.bind (decExpr fuel s) skipHash
      | 35 => Option.bind (decExpr fuel s) (fun s => Option.bind (decExpr fuel s) (decExpr fuel))
      | 36 => Option.bind (skipHash s) (fun s => Option.bind (decExpr fuel s) (decExpr fuel))
      | 39 | 40 => Option.bind (skipMany (seq [skipHash, decType EXT_TYPE_FUEL]) s) (decExpr fuel)
      | 41 => decType EXT_TYPE_FUEL s
      | 44 => Option.bind (decExpr fuel s) (skipMany (decExpr fuel))
      | 45 => Option.bind (seq [skipOptHash, skipHash] s) (decExpr fuel)
      | 57 => Option.bind (skipBounded 19 s) (fun s => Option.bind (decExpr fuel s) (decExpr fuel))
      | _  => none
    | _ + 1, [] => none
  decLValue : List U64 → Option (List U64)
    | 0#64 :: s => skipHash s
    | 1#64 :: s => seq [skipHash, decExpr EXT_EVAL_FUEL] s
    | 2#64 :: s =>
      seq [skipHash, skipMany (fun r =>
        match r with
        | 0#64 :: r => skipHash r
        | 1#64 :: r => decExpr EXT_EVAL_FUEL r
        | _         => none)] s
    | _ => none
  decHandlerStmts : Nat → List U64 → Option (List U64)
    | 0, _ => none
    | fuel + 1, s =>
      skipMany (fun r =>
        match r with
        | tag :: r =>
          match tag.toNat with
          | 0 | 1 | 9 => decExpr EXT_EVAL_FUEL r
          | 2 => seq [skipHash, decExpr EXT_EVAL_FUEL] r
          | 3 => seq [skipHash, decExpr EXT_EVAL_FUEL, decExpr EXT_EVAL_FUEL, decExpr EXT_EVAL_FUEL, skipBounded 2] r
          | 4 => seq [decExpr EXT_EVAL_FUEL, skipOptHash, skipOpt (decExpr EXT_EVAL_FUEL)] r
          | 5 | 10 => some r
          | 6 => seq [decLValue, decExpr EXT_EVAL_FUEL] r
          | 7 => seq [skipHash, skipMany (decExpr EXT_EVAL_FUEL)] r
          | 8 =>
            Option.bind (decExpr EXT_EVAL_FUEL r) (fun r =>
              Option.bind (decHandlerStmts fuel r) (skipOpt (decHandlerStmts fuel)))
          | _ => none
        | [] => none) s
  decChunkStmts : List U64 → Option (List U64) :=
    skipMany (fun r =>
      match r with
      | tag :: r =>
        match tag.toNat with
        | 0 | 3 | 5 => decExpr EXT_EVAL_FUEL r
        | 1 => seq [skipHash, decExpr EXT_EVAL_FUEL] r
        | 2 => seq [decLValue, decExpr EXT_EVAL_FUEL] r
        | 4 => seq [skipHash, skipMany (decExpr EXT_EVAL_FUEL)] r
        | _ => none
      | [] => none)
  decUseVocab : List U64 → Option (List U64) := seq [skipHash, skipOptHash]
  decParam : List U64 → Option (List U64) := seq [skipHash, decType EXT_TYPE_FUEL, decExpr EXT_EVAL_FUEL]
  decEnumBody : List U64 → Option (List U64) := skipMany (seq [skipHash, skipMany (decType EXT_TYPE_FUEL)])
  decDefBody : List U64 → Option (List U64) := seq [skipMany decVarDecl, decType EXT_TYPE_FUEL, decExpr EXT_EVAL_FUEL]
  decInductiveBody : List U64 → Option (List U64) :=
    seq [skipMany decVarDecl, skipMany (seq [skipHash, decExpr EXT_EVAL_FUEL])]
  decEffDecl : List U64 → Option (List U64) := seq [skipHash, skipMany decVarDecl]
  decExternPortBody : List U64 → Option (List U64) :=
    seq [skipMany decEffDecl, skipMany decEffDecl, skipMany (decExpr EXT_EVAL_FUEL)]
  decEntropy : List U64 → Option (List U64) := seq [skipHash, skipOptDim]
  decState : List U64 → Option (List U64) :=
    seq [skipBounded 1, skipHash, decType EXT_TYPE_FUEL, skipOpt (decExpr EXT_EVAL_FUEL)]
  decHyperBody : List U64 → Option (List U64)
    | 0#64 :: s => seq [skipHash, skipHash, decExpr EXT_EVAL_FUEL] s
    | 1#64 :: s => some s
    | 2#64 :: s => seq [skipWord, skipPosDen] s
    | _         => none
  decHandler : List U64 → Option (List U64) :=
    seq [skipHash, skipMany decVarDecl, decType EXT_TYPE_FUEL, decHandlerStmts EXT_STMT_FUEL]
  decVocabBody : List U64 → Option (List U64) :=
    skipMany (fun r =>
      match r with
      | tag :: r =>
        match tag.toNat with
        | 0 => decUseVocab r
        | 1 => decParam r
        | 2 => seq [skipBool, skipHash, skipMany decVarDecl] r
        | 3 => seq [skipHash, decEnumBody] r
        | 4 => seq [skipHash, decDefBody] r
        | 5 => seq [skipHash, decInductiveBody] r
        | 6 => seq [skipHash, decExternPortBody] r
        | 7 | 8 => decExpr EXT_EVAL_FUEL r
        | _ => none
      | [] => none)
  decTopItem (frame : List U64) : Option DecodedTlvItem :=
    match frame with
    | [] => none
    | tag :: s =>
      let res : Option (Option TlvHash256 × List U64) :=
        match tag.toNat with
        | 100 | 101 => withHash s skipOptHash
        | 102 => match skipWord s with | some r => some (none, r) | none => none
        | 103 => withHash s (seq [decType EXT_TYPE_FUEL, decExpr EXT_EVAL_FUEL])
        | 104 => withHash s skipOptDim
        | 105 => withHash s decVocabBody
        | 106 => withHash s decExternPortBody
        | 107 => match skipBool s with | some s => withHash s (skipMany decVarDecl) | none => none
        | 108 => withHash s decEnumBody
        | 109 => withHash s decDefBody
        | 110 => withHash s decInductiveBody
        | 3 => withHash s (seq
            [ skipMany decUseVocab, skipMany decParam, skipMany decVarDecl, skipMany decEntropy
            , skipMany decVarDecl, skipMany (decExpr EXT_EVAL_FUEL), skipMany (decExpr EXT_EVAL_FUEL)
            , skipMany decHyperBody, skipBounded 2 ])
        | 4 => withHash s (seq
            [ skipMany decUseVocab, skipMany decParam, skipMany decState, skipMany decEntropy
            , skipMany decEffDecl, skipMany (seq [skipHash, decExternPortBody])
            , skipMany (decExpr EXT_EVAL_FUEL), skipMany (seq [skipHash, decExpr EXT_EVAL_FUEL])
            , skipMany (seq [skipWord, skipOptHash]), skipMany (decExpr EXT_EVAL_FUEL)
            , skipMany decHyperBody, skipMany decHandler ])
        | 5 => withHash s (seq
            [ skipMany decUseVocab, skipMany decParam, skipMany decState, skipMany decVarDecl
            , skipMany decEntropy, skipMany decVarDecl, skipMany (decExpr EXT_EVAL_FUEL)
            , skipMany (decExpr EXT_EVAL_FUEL), skipMany (decExpr EXT_EVAL_FUEL)
            , skipOpt decChunkStmts, skipBool, skipMany decHyperBody ])
        | 6 => withHash s (seq
            [ decVarDecl, decVarDecl, skipMany decUseVocab, skipMany decParam
            , skipMany (decExpr EXT_EVAL_FUEL), skipMany (decExpr EXT_EVAL_FUEL)
            , skipMany (seq [skipHash, decExpr EXT_EVAL_FUEL]), skipMany decHyperBody ])
        | 7 =>
          match skipBool s with
          | none => none
          | some s => withHash s (seq
              [ skipMany decUseVocab
              , skipMany (seq [skipHash, skipHash])
              , skipMany (seq [skipHash, skipOptDim])
              , skipMany (seq [skipBool, skipHash, decType EXT_TYPE_FUEL, skipMany (skipBounded 3)])
              , skipMany decVarDecl
              , skipMany (seq [skipHash, skipHash, skipOptHash, skipMany (decExpr EXT_EVAL_FUEL)])
              , skipOpt (skipBounded 2)
              , skipOpt (skipBounded 2)
              , skipMany (seq [skipWord, skipWord, skipOptHash])
              , skipMany (seq [skipHash, skipHash, skipMany skipHash, skipHash, skipHash, skipMany skipHash])
              , skipMany (seq [skipHash, skipMany decVarDecl, skipHash, skipHash, skipMany skipHash])
              , skipMany (seq [skipHash, skipHash, skipHash])
              , skipMany (seq [skipHash, skipMany decVarDecl, decExpr EXT_EVAL_FUEL])
              , skipMany (fun r =>
                  match r with
                  | 0#64 :: r => skipHash r
                  | 1#64 :: r => some r
                  | 2#64 :: r => seq [skipHash, decExpr EXT_EVAL_FUEL] r
                  | 3#64 :: r => decExpr EXT_EVAL_FUEL r
                  | _         => none)
              , skipMany skipHash, skipMany (decExpr EXT_EVAL_FUEL), skipMany decHyperBody
              , skipOpt skipWord ])
        | 8 => withHash s (seq
            [ skipMany decUseVocab, skipMany decParam, skipMany (seq [skipHash, decEnumBody])
            , skipMany (seq [skipHash, skipHash, skipOptDim]), skipMany decState
            , skipMany (seq [skipHash, skipMany skipHash, skipMany skipHash, skipWord, skipPosDen])
            , skipMany (decExpr EXT_EVAL_FUEL), skipMany (decExpr EXT_EVAL_FUEL)
            , skipMany decHandler ])
        | 111 => withHash s (seq
            [ skipMany decUseVocab, skipMany decParam, skipMany skipHash, skipMany decState
            , skipMany decEffDecl, skipMany (decExpr EXT_EVAL_FUEL), skipMany decHyperBody
            , skipMany (seq
                [ skipHash, skipHash, skipMany skipHash, skipMany decVarDecl
                , decType EXT_TYPE_FUEL, skipMany (decExpr EXT_EVAL_FUEL)
                , decHandlerStmts EXT_STMT_FUEL ]) ])
        | 112 => withHash s (seq [skipHash, decHyperBody])
        | 113 => withHash s (skipMany (seq [skipBounded 1, skipHash, skipBool]))
        | _   => none
      match res with
      | some (nmOpt, []) => some { tag := tag, nameHash := nmOpt, words := frame }
      | _                => none
  takeFrameItem (s : List U64) : Option (DecodedTlvItem × List U64) :=
    match s with
    | frameLen :: rest =>
      if frameLen.toNat > rest.length then none
      else
        match decTopItem (rest.take frameLen.toNat) with
        | some item => some (item, rest.drop frameLen.toNat)
        | none      => none
    | [] => none
/-- Top-level fail-closed byte-level `BehaviorWire` TLV decoder (`List UInt8 → Option DecodedBehaviorTlv`). -/
def decodeBehaviorTlv (bs : List UInt8) : Option DecodedBehaviorTlv :=
  decodeTlvBytesToWords bs >>= decodeBehaviorTlvWords
/-- Sample valid `Pure` TLV wire frame (`spec id_u64 { input x : U64; output y : U64; ensure y == x }`) matching `encode_behavior_wire_tlv` word-for-word. -/
private def samplePureTlvItemWords : List U64 :=
  [ 3#64, 1#64, 2#64, 3#64, 4#64, 0#64, 0#64, 1#64, 10#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    1#64, 11#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    1#64, 57#64, 4#64, 3#64, 11#64, 0#64, 0#64, 0#64, 3#64, 10#64, 0#64, 0#64, 0#64, 0#64, 0#64 ]
private def samplePureTlvWords : List U64 :=
  [ 3#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 1#64
  , BitVec.ofNat 64 samplePureTlvItemWords.length ] ++ samplePureTlvItemWords
/-- Unit theorems proving `decodeBehaviorTlv` accepts valid encoded TLV frames and fails closed (`none`) on truncated frames, non-8-byte alignment, trailing bytes, unknown tags, bad grades, length-prefix overflow, header-kind mismatch, 0 primary spec items, duplicate primary spec items, and header/item stratification-level mismatch. -/
theorem decodeBehaviorTlv_valid_and_fail_closed :
    (decodeBehaviorTlv (encodeTlvWordsToBytes samplePureTlvWords)).isSome = true ∧
    (decodeBehaviorTlv (encodeTlvWordsToBytes samplePureTlvWords)).map (·.specKindTag) = some 3#64 ∧
    (decodeBehaviorTlv (encodeTlvWordsToBytes samplePureTlvWords)).map (fun d => d.items.length) = some 1 ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes samplePureTlvWords ++ [UInt8.ofNat 0]) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes (samplePureTlvWords ++ [0#64])) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes (samplePureTlvWords.dropLast)) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes (99#64 :: samplePureTlvWords.tail)) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes (4#64 :: samplePureTlvWords.tail)) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes
      [3#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes
      ([3#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 2#64,
        BitVec.ofNat 64 samplePureTlvItemWords.length] ++ samplePureTlvItemWords ++
       [BitVec.ofNat 64 samplePureTlvItemWords.length] ++ samplePureTlvItemWords)) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes (samplePureTlvWords.set 1 0xffffffffffffffff#64)) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes
      [3#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0xffffffffffffffff#64, 0#64, 0#64, 0#64]) = none ∧
    decodeBehaviorTlv (encodeTlvWordsToBytes
      [3#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 1#64, 2#64, 250#64, 0#64]) = none := by
  have hok : decodeBehaviorTlv (encodeTlvWordsToBytes samplePureTlvWords) =
      some { specKindTag := 3#64, stratLevel := 0#64, productiveStream := false,
             recoverSteps := 0#64, hasHyperproperty := false, hasPersistBarrier := false,
             hasOde := false, secretFields := [], linearTypes := [], externPorts := [],
             items := [{ tag := 3#64, nameHash := some (1#64, 2#64, 3#64, 4#64),
                         words := samplePureTlvItemWords }] } := rfl
  refine ⟨by rw [hok]; rfl, by rw [hok]; rfl, by rw [hok]; rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Core #3 Linear Resource Witnesses (Negative Duplication & Positive DMA Lifecycle) -/
/-- Canonical linear `DmaBuf` struct matching `specs/v4/linear_dma_buffer.wrela`. -/
def extLinearDmaBufStruct : ExtStructDecl where
  name := "DmaBuf"
  isLinear := true
  fields := [("slot", .u64), ("phys_addr", .u64), ("cap", .u64), ("used_len", .u64), ("ticket", .u64)]
/-- Adversarial `ExtMachineSpec` whose handler duplicates a `linear DmaBuf` (`[buf, buf]`). -/
def extLinearDupMachine : ExtMachineSpec where
  name := "linear_dup_cheat"; params := []; structs := [extLinearDmaBufStruct]; enums := []; defs := []; vocabs := []
  states := []; effects := []; externPorts := []; entropies := []; invariants := []; recovers := []; hypers := []
  handlers := [{ name := "dup_buf", cmdId := 0, params := [{ name := "buf", ty := .graded true .pub (.named "DmaBuf") }],
                 okTy := .array (.graded true .pub (.named "DmaBuf")) 2 2,
                 stmts := [.replyOk (.arrayLit [.var "buf", .var "buf"])] }]
/-- Valid DMA `fill` and `submit` handlers from the linear buffer lifecycle. -/
def extLinearValidDmaMachine : ExtMachineSpec where
  name := "linear_dma_valid"; params := []; structs := [extLinearDmaBufStruct]; enums := []; defs := []; vocabs := []
  states := [{ name := "owners", durability := .durable, ty := .array .u64 8 8, init := none }]
  effects := [{ name := "dma_submit_hw", tag := 0, params := [⟨"phys_addr", .u64⟩, ⟨"byte_len", .u64⟩, ⟨"ticket", .u64⟩] }]
  externPorts := []; entropies := []; invariants := []; recovers := []; hypers := []
  handlers :=
    [ { name := "fill", cmdId := 0, params := [⟨"buf", .graded true .pub (.named "DmaBuf")⟩],
        okTy := .graded true .pub (.named "DmaBuf"),
        stmts := [.req (.binOp .lt (.field (.var "buf") "slot") (.u64Lit 8#64)),
          .replyOk (.structLit "DmaBuf" [("slot", .field (.var "buf") "slot"),
            ("phys_addr", .field (.var "buf") "phys_addr"), ("cap", .field (.var "buf") "cap"),
            ("used_len", .u64Lit 16#64), ("ticket", .field (.var "buf") "ticket")])] }
    , { name := "submit", cmdId := 1, params := [⟨"buf", .graded true .pub (.named "DmaBuf")⟩], okTy := .u64,
        stmts := [.req (.binOp .lt (.field (.var "buf") "slot") (.u64Lit 8#64)),
          .nextAssign (.index (.var "owners") (.field (.var "buf") "slot")) (.u64Lit 2#64),
          .emitEff "dma_submit_hw" 0 [.field (.var "buf") "phys_addr", .field (.var "buf") "used_len", .field (.var "buf") "ticket"],
          .replyOk (.field (.var "buf") "ticket")] } ]
/-- **Negative Linear Soundness Witness (`ext_linear_dup_fails_denote_and_totalCorrect`):** A linear-duplicating handler CANNOT satisfy `denoteExtMachineValid` OR `TotalCorrectExtSpec` for ANY RV64IM binary and ANY `CostBound`, while the valid DMA lifecycle (`fill`/`submit`) passes `extMachineLinearOk`! -/
theorem ext_linear_dup_fails_denote_and_totalCorrect
    (words : List InstWord) (cb : CostBound) (st args : List ExtVal) (out : ExtMachineOut) :
    ¬ denoteExtMachineValid extLinearDupMachine st 0#64 args out ∧
    ¬ TotalCorrectExtSpec (.machine extLinearDupMachine) words cb ∧
    extMachineLinearOk extLinearValidDmaMachine = true := by
  refine ⟨?_, ?_, rfl⟩
  · intro hval
    have hlin : extHandlerLinearOk extLinearDupMachine (extLinearDupMachine.handlers[0]'(by decide)) = true :=
      hval.1
    have hfalse : extHandlerLinearOk extLinearDupMachine (extLinearDupMachine.handlers[0]'(by decide)) = false := rfl
    rw [hfalse] at hlin; exact Bool.noConfusion hlin
  · intro htc
    have hlin : extMachineLinearOk extLinearDupMachine = true := htc.2.2.1
    have hfalse : extMachineLinearOk extLinearDupMachine = false := rfl
    rw [hfalse] at hlin; exact Bool.noConfusion hlin

/-! ### Effect-Free Stream `x12 = 0` Negative Witness -/
/-- Effect-free productive stream (`extStmtsHasEmit = false`) updating `acc := x` and replying `x`. -/
def extEffectFreeStream : ExtStreamSpec where
  name := "effect_free_stream"; params := []; structs := []; enums := []; defs := []; vocabs := []
  states := [{ name := "acc", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }]
  inputs := [{ name := "x", ty := .u64 }]; outputs := [{ name := "y", ty := .u64 }]
  entropies := []; invariants := []; chunkStmts := [.nextAssign (.var "acc") (.var "x"), .replyOk (.var "x")]
  requires := []; ensures := []; hypers := []; productive := true
/-- Rogue RV64IM stream binary that computes the exact valid post-state and output (`acc' = x, y = x`), yet smuggles an undeclared effect by returning `x12 = 1#64`! -/
def extRogueStreamX12Prog : List InstWord :=
  [ encode (.LD   .x5 .x10 8#12)   -- +0:  x5 := mem[IN_BASE + 8] (input x)
  , encode (.SD   .x16 .x5 0#12)   -- +4:  mem[OUT_BASE + 0] := x (post-state acc')
  , encode (.SD   .x16 .x5 8#12)   -- +8:  mem[OUT_BASE + 8] := x (output y)
  , encode (.ADDI .x12 .x0 1#12)   -- +12: ROGUE: x12 := 1 (undeclared effect smuggling!)
  , encode (.JALR .x0 .x1 0#12) ]  -- +16: return to HALT_ADDR
/-- **Negative Stream Effect-Smuggling Witness (`ext_stream_nonzero_x12_fails_totalCorrect`):** An effect-free stream binary leaving `x12 = 1#64` CANNOT satisfy `TotalCorrectExtSpec` for ANY `CostBound`, even when its post-state and outputs match the specification! -/
theorem ext_stream_nonzero_x12_fails_totalCorrect (cb : CostBound) :
    ¬ TotalCorrectExtSpec (.stream extEffectFreeStream) extRogueStreamX12Prog cb := by
  intro htc; obtain ⟨_, hlen, _, _, _, _, hrun⟩ := htc
  have hdom : extStreamDomain extEffectFreeStream [.u64 0#64] := by
    refine ⟨(fun _ h => nomatch h), ⟨rfl, fun i hi _ => ?_⟩, (fun _ h => nomatch h)⟩
    have h0 : i = 0 := by simp [extEffectFreeStream] at hi; omega
    subst h0; rfl
  have hadm : extStreamInputsAdmissible extEffectFreeStream [.u64 0#64] [.u64 7#64] none := by
    unfold extStreamInputsAdmissible; dsimp only
    refine ⟨⟨rfl, fun i hi _ => ?_⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    have h0 : i = 0 := by simp [extEffectFreeStream] at hi; omega
    subst h0; rfl
  have hstep := hrun [.u64 0#64] [.u64 7#64] (fun _ => 0#64) (fun _ => .es16) hdom
  have hemp : extEffectFreeStream.entropies.isEmpty = true := rfl
  simp only [hemp, ↓reduceIte] at hstep; obtain ⟨steps, s', _, _, hrS, hhalt, _, _, hx12Zero, _, _, _⟩ := hstep hadm
  let s0 := initExtStreamState extEffectFreeStream extRogueStreamX12Prog [.u64 0#64] [.u64 7#64] none
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hs0x10 : s0.getReg .x10 = IN_BASE := rfl
  have hs0x16 : s0.getReg .x16 = OUT_BASE := rfl
  have hs0x1 : s0.getReg .x1 = HALT_ADDR := rfl
  have hc0 : s0.code CODE_BASE = some (encode (.LD .x5 .x10 8#12)) :=
    loadWords_at CODE_BASE extRogueStreamX12Prog 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SD .x16 .x5 0#12)) :=
    loadWords_at CODE_BASE extRogueStreamX12Prog 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.SD .x16 .x5 8#12)) :=
    loadWords_at CODE_BASE extRogueStreamX12Prog 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.ADDI .x12 .x0 1#12)) :=
    loadWords_at CODE_BASE extRogueStreamX12Prog 3 (by decide)
  have hc4 : s0.code (CODE_BASE + 16#64) = some (encode (.JALR .x0 .x1 0#12)) :=
    loadWords_at CODE_BASE extRogueStreamX12Prog 4 (by decide)
  have hst0 := step_LD s0 .x5 .x10 8#12 (by rw [hs0pc]; exact hc0) (by rw [hs0x10]; decide)
  let s1 := ((s0.setReg .x5 (readDword s0.mem (s0.getReg .x10 + BitVec.signExtend 64 8#12))).setPC
    (s0.pc + 4#64)).addCost { mem := 1 }
  have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
  have hs1x16 : s1.getReg .x16 = OUT_BASE := rfl
  have hst1 := step_SD s1 .x16 .x5 0#12 (by rw [hs1pc]; exact hc1) (by rw [hs1x16]; decide)
  let s2 := ((s1.setMem (writeDword s1.mem (s1.getReg .x16 + BitVec.signExtend 64 0#12) (s1.getReg .x5))).setPC
    (s1.pc + 4#64)).addCost { mem := 1 }
  have hs2pc : s2.pc = CODE_BASE + 8#64 := rfl
  have hs2x16 : s2.getReg .x16 = OUT_BASE := rfl
  have hst2 := step_SD s2 .x16 .x5 8#12 (by rw [hs2pc]; exact hc2) (by rw [hs2x16]; decide)
  let s3 := ((s2.setMem (writeDword s2.mem (s2.getReg .x16 + BitVec.signExtend 64 8#12) (s2.getReg .x5))).setPC
    (s2.pc + 4#64)).addCost { mem := 1 }
  have hs3pc : s3.pc = CODE_BASE + 12#64 := rfl
  have hst3 := step_ADDI s3 .x12 .x0 1#12 (by rw [hs3pc]; exact hc3)
  let s4 := ((s3.setReg .x12 (s3.getReg .x0 + BitVec.signExtend 64 1#12)).setPC
    (s3.pc + 4#64)).addCost { alu := 1 }
  have hs4pc : s4.pc = CODE_BASE + 16#64 := rfl
  have hs4x1 : s4.getReg .x1 = HALT_ADDR := rfl
  have hst4 := step_JALR s4 .x0 .x1 0#12 (by rw [hs4pc]; exact hc4) (by rw [hs4x1]; decide)
  let s5 := ((s4.setReg .x0 (s4.pc + 4#64)).setPC
    ((s4.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs5run : stepN 5 s0 = some s5 := by
    rw [stepN_cons 4 s0 s1 hst0, stepN_cons 3 s1 s2 hst1, stepN_cons 2 s2 s3 hst2,
        stepN_cons 1 s3 s4 hst3, stepN_cons 0 s4 s5 hst4, stepN_zero]
  have hs5pc : s5.pc = HALT_ADDR := by
    simp only [s5, MachineState.pc_addCost, MachineState.pc_setPC, hs4x1]; decide
  have hcodeNone : s0.code HALT_ADDR = none := loadWords_haltAddr_none extRogueStreamX12Prog hlen
  have ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hrS hhalt hs5run hs5pc
  subst hsEq
  have hs5x12 : s5.getReg .x12 = 1#64 := rfl
  have hnoEmit : extStmtsHasEmit extEffectFreeStream.chunkStmts = false := by
    simp [extEffectFreeStream, extStmtsHasEmit]
  have hz : s5.getReg .x12 = 0#64 := hx12Zero hnoEmit
  rw [hs5x12] at hz; exact absurd hz (by decide)

/-! ### Core Builtins Exact & Fail-Closed Unit Witness -/
/-- Unit theorems verifying exact integer/bitvector Core builtins (`clamp`, `has_key`, `sample_u64`, `sample_range`, `forward`/`inverse`) and strict fail-closed rejection of `new_chan`, OOB `bag_count`, malformed Core arity, and unknown builtins. -/
theorem ext_core_builtins_exact_and_fail_closed :
    evalExtBuiltin {} "clamp" [.i64 15, .i64 0, .i64 10] = some (.i64 10) ∧
    evalExtBuiltin {} "clamp" [.i64 (-5), .i64 0, .i64 10] = some (.i64 0) ∧
    evalExtBuiltin {} "clamp" [.i64 5, .i64 10, .i64 0] = some .err ∧
    evalExtBuiltin {} "has_key" [.map [(1#64, .u64 9#64)], .u64 1#64] = some (.bool true) ∧
    evalExtBuiltin {} "has_key" [.map [(1#64, .u64 9#64)], .u64 2#64] = some (.bool false) ∧
    evalExtBuiltin {} "sample_u64" [.arr [.u64 42#64, .u64 99#64], .u64 1#64] = some (.u64 99#64) ∧
    evalExtBuiltin {} "sample_u64" [.arr [.u64 42#64], .u64 5#64] = some .err ∧
    evalExtBuiltin {} "sample_range" [.arr [.u64 10#64], .u64 0#64, .u64 2#64, .u64 5#64] = some (.u64 3#64) ∧
    evalExtBuiltin {} "sample_range" [.arr [.u64 10#64], .u64 0#64, .u64 5#64, .u64 5#64] = some .err ∧
    evalExtBuiltin {} "bag_count" [.arr [.u64 3#64, .u64 4#64], .u64 5#64] = some .err ∧
    evalExtBuiltin {} "new_chan" [] = none ∧
    evalExtBuiltin {} "unknown_core_fn" [] = none ∧
    evalExtBuiltin {} "popcount" [] = some .err ∧
    evalExtExpr 8 {} (.call "new_chan" []) = .err ∧
    evalExtExpr 8 { relateFwd := some (fun v => some v), relateInv := some (fun v => some v) }
      (.call "forward" [.u64Lit 7#64]) = .u64 7#64 ∧
    evalExtExpr 8 { relateFwd := some (fun v => some v), relateInv := some (fun v => some v) }
      (.call "inverse" [.u64Lit 7#64]) = .u64 7#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end WrelaCore.Constitution.ExtendedSpec
