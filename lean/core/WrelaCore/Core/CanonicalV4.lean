/-
  WrelaCore.Core.CanonicalV4: Wave 1 (PX-13A) Frozen Canonical v4 AST, Strict Lexer,
  TLV Decoder/Unprinter (`WrelaRoundtripV4Bundle`), Pure Declarative Expression
  Semantics, Relational Contract Projection, and RV64 Constitutional Obligation Bridge.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
  - Reuses `WrelaCore.Grammar.sha256Words` and `WrelaCore.Grammar.WTok` (zero duplicated SHA-256).
-/
import WrelaCore.Grammar
import WrelaCore.Isa.Rv64
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.BoundedValues

namespace WrelaCore.Core.CanonicalV4

open WrelaCore.Grammar
open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues

/-! ============================================================================
    1. Frozen Canonical v4 Constants & Structural Caps
    ============================================================================ -/

def CANON_V4_TLV_VERSION : Nat := 4
def CANON_V4_CHECKER_VERSION : Nat := 1
def CANON_V4_MAX_BYTES : Nat := 262144
def CANON_V4_MAX_DEPTH : Nat := 64
def CANON_V4_MAX_IDENT_LEN : Nat := 128
def CANON_V4_MAX_STR_LEN : Nat := 4096
def CANON_V4_MAX_LIST_LEN : Nat := 1024
def CANON_V4_MAX_EFFECTS_PER_STEP : Nat := 64
def CANON_V4_EVAL_FUEL : Nat := 256

def CANON_V4_MAGIC_BEH : List UInt8 := [0x57, 0x52, 0x4C, 0x34, 0x42, 0x45, 0x48, 0x00]
def CANON_V4_MAGIC_DEP : List UInt8 := [0x57, 0x52, 0x4C, 0x34, 0x44, 0x45, 0x50, 0x00]

/-! ============================================================================
    2. Canonical v4 Normalized AST Data Types
    ============================================================================ -/

inductive CanonV4BinOp where
  | iff    -- 0: <->
  | imp    -- 1: ->
  | or     -- 2: ||
  | and    -- 3: &&
  | eq     -- 4: ==
  | ne     -- 5: !=
  | lt     -- 6: <
  | le     -- 7: <=
  | gt     -- 8: >
  | ge     -- 9: >=
  | bitOr  -- 10: |
  | bitXor -- 11: ^
  | bitAnd -- 12: &
  | shl    -- 13: <<
  | shr    -- 14: >>
  | add    -- 15: +
  | sub    -- 16: -
  | mul    -- 17: *
  | div    -- 18: /
  | mod    -- 19: %
  deriving DecidableEq, BEq, Repr

def CanonV4BinOp.toCode : CanonV4BinOp → UInt8
  | .iff    => 0
  | .imp    => 1
  | .or     => 2
  | .and    => 3
  | .eq     => 4
  | .ne     => 5
  | .lt     => 6
  | .le     => 7
  | .gt     => 8
  | .ge     => 9
  | .bitOr  => 10
  | .bitXor => 11
  | .bitAnd => 12
  | .shl    => 13
  | .shr    => 14
  | .add    => 15
  | .sub    => 16
  | .mul    => 17
  | .div    => 18
  | .mod    => 19

def CanonV4BinOp.ofCode : UInt8 → Option CanonV4BinOp
  | 0  => some .iff
  | 1  => some .imp
  | 2  => some .or
  | 3  => some .and
  | 4  => some .eq
  | 5  => some .ne
  | 6  => some .lt
  | 7  => some .le
  | 8  => some .gt
  | 9  => some .ge
  | 10 => some .bitOr
  | 11 => some .bitXor
  | 12 => some .bitAnd
  | 13 => some .shl
  | 14 => some .shr
  | 15 => some .add
  | 16 => some .sub
  | 17 => some .mul
  | 18 => some .div
  | 19 => some .mod
  | _  => none

inductive CanonV4UnOp where
  | not    -- 0: !
  | neg    -- 1: -
  | bitNot -- 2: ~
  deriving DecidableEq, BEq, Repr

def CanonV4UnOp.ofCode : UInt8 → Option CanonV4UnOp
  | 0 => some .not
  | 1 => some .neg
  | 2 => some .bitNot
  | _ => none

def CanonV4UnOp.toTok : CanonV4UnOp → WTok
  | .not    => .pun 0x21
  | .neg    => .op 16
  | .bitNot => .pun 0x7E

inductive CanonV4QuantKind where
  | forallQ -- 0
  | existsQ -- 1
  | sumQ    -- 2
  | countQ  -- 3
  deriving DecidableEq, BEq, Repr

def CanonV4QuantKind.ofCode : UInt8 → Option CanonV4QuantKind
  | 0 => some .forallQ
  | 1 => some .existsQ
  | 2 => some .sumQ
  | 3 => some .countQ
  | _ => none

def CanonV4QuantKind.keyword : CanonV4QuantKind → String
  | .forallQ => "forall"
  | .existsQ => "exists"
  | .sumQ    => "sum"
  | .countQ  => "count"

inductive CanonV4TiePolicy where
  | any           -- 0
  | smallest      -- 1
  | largest       -- 2
  | lexicographic -- 3
  | unique        -- 4
  deriving DecidableEq, BEq, Repr

def CanonV4TiePolicy.ofCode : UInt8 → Option CanonV4TiePolicy
  | 0 => some .any
  | 1 => some .smallest
  | 2 => some .largest
  | 3 => some .lexicographic
  | 4 => some .unique
  | _ => none

def CanonV4TiePolicy.keyword : CanonV4TiePolicy → String
  | .any           => "any"
  | .smallest      => "smallest"
  | .largest       => "largest"
  | .lexicographic => "lexicographic"
  | .unique        => "unique"

inductive CanonV4Durability where
  | durable   -- 0
  | ephemeral -- 1
  | secret    -- 2
  deriving DecidableEq, BEq, Repr

def CanonV4Durability.ofCode : UInt8 → Option CanonV4Durability
  | 0 => some .durable
  | 1 => some .ephemeral
  | 2 => some .secret
  | _ => none

def CanonV4Durability.keyword : CanonV4Durability → String
  | .durable   => "durable"
  | .ephemeral => "ephemeral"
  | .secret    => "secret"

inductive CanonV4MemoryMode where
  | privateV1       -- 0
  | sharedRegionsV1 -- 1
  deriving DecidableEq, BEq, Repr

def CanonV4MemoryMode.ofCode : UInt8 → Option CanonV4MemoryMode
  | 0 => some .privateV1
  | 1 => some .sharedRegionsV1
  | _ => none

def CanonV4MemoryMode.keyword : CanonV4MemoryMode → String
  | .privateV1       => "private_v1"
  | .sharedRegionsV1 => "shared_regions_v1"

inductive CanonV4Type where
  | unit
  | bool
  | u8
  | u64
  | i64
  | int
  | rat
  | bitVec (width : Nat)
  | seq    (elem : CanonV4Type) (minLen maxLen : Nat)
  | map    (keyTy valTy : CanonV4Type) (maxCap : Nat)
  | result (okTy errTy : CanonV4Type)
  | option (inner : CanonV4Type)
  | named  (name : String)
  | linear (inner : CanonV4Type)
  | secret (inner : CanonV4Type)
  deriving DecidableEq, BEq, Repr

inductive CanonV4Expr where
  | unitLit
  | boolLit (b : Bool)
  | u64Lit  (v : Nat)
  | i64Lit  (v : Int)
  | ratLit  (num : Int) (den : Nat)
  | strLit  (s : String)
  | var     (name : String)
  | old     (name : String)
  | next    (name : String)
  | field   (base : CanonV4Expr) (fname : String)
  | index   (base : CanonV4Expr) (idx : CanonV4Expr)
  | call    (func : String) (args : List CanonV4Expr)
  | unOp    (op : CanonV4UnOp) (arg : CanonV4Expr)
  | binOp   (op : CanonV4BinOp) (lhs rhs : CanonV4Expr)
  | letE    (name : String) (val body : CanonV4Expr)
  | ifE     (cond thenE elseE : CanonV4Expr)
  | matchE  (scrut : CanonV4Expr) (arms : List (String × List String × CanonV4Expr))
  | quant   (kind : CanonV4QuantKind) (varName : String) (lo hi body : CanonV4Expr)
  deriving BEq, Repr

structure CanonV4Param where
  name : String
  ty   : CanonV4Type
  deriving BEq, Repr

structure CanonV4StateField where
  durability : CanonV4Durability
  name       : String
  ty         : CanonV4Type
  initExpr   : CanonV4Expr
  deriving BEq, Repr

structure CanonV4EffectCall where
  name : String
  args : List CanonV4Expr
  deriving BEq, Repr

structure CanonV4Handler where
  name     : String
  params   : List CanonV4Param
  okTy     : CanonV4Type
  errTy    : CanonV4Type
  dom      : CanonV4Expr
  accept   : CanonV4Expr
  changes  : List String
  emits    : List CanonV4EffectCall
  ensure   : CanonV4Expr
  deriving BEq, Repr

structure CanonV4Release where
  name    : String
  handler : String
  whenE   : CanonV4Expr
  revealE : CanonV4Expr
  deriving BEq, Repr

structure CanonV4Pure where
  name   : String
  params : List CanonV4Param
  retTy  : CanonV4Type
  dom    : CanonV4Expr
  accept : CanonV4Expr
  ensure : CanonV4Expr
  tie    : CanonV4TiePolicy
  deriving BEq, Repr

structure CanonV4Transition where
  name       : String
  states     : List CanonV4StateField
  handlers   : List CanonV4Handler
  invariants : List CanonV4Expr
  conserves  : List CanonV4Expr
  releases   : List CanonV4Release
  deriving BEq, Repr

structure CanonV4BiRel where
  name   : String
  aName  : String
  aTy    : CanonV4Type
  bName  : String
  bTy    : CanonV4Type
  domFwd : CanonV4Expr
  domInv : CanonV4Expr
  canonA : CanonV4Expr
  canonB : CanonV4Expr
  rel    : CanonV4Expr
  deriving BEq, Repr

structure CanonV4Child where
  aliasName     : String
  behaviorIdHex : String
  deriving BEq, Repr

structure CanonV4Route where
  srcAlias : String
  srcEff   : String
  dstAlias : String
  dstCmd   : String
  deriving BEq, Repr

structure CanonV4Compose where
  name       : String
  children   : List CanonV4Child
  routes     : List CanonV4Route
  invariants : List CanonV4Expr
  deriving BEq, Repr

inductive CanonV4Behavior where
  | pure       (p : CanonV4Pure)
  | transition (t : CanonV4Transition)
  | birel      (b : CanonV4BiRel)
  | compose    (c : CanonV4Compose)
  deriving BEq, Repr

structure CanonV4StepBudget where
  linNum   : Nat
  linDen   : Nat
  logMul   : Nat
  quadMul  : Nat
  constVal : Nat
  deriving DecidableEq, BEq, Repr

def CanonV4StepBudget.toAxisBound (b : CanonV4StepBudget) : AxisBound :=
  { linNum   := b.linNum
    linDen   := b.linDen
    logMul   := b.logMul
    quadMul  := b.quadMul
    constVal := b.constVal }

structure CanonV4Deploy where
  checkerVersion   : Nat
  target           : String
  stepBudget       : CanonV4StepBudget
  maxEffects       : Nat
  maxMemBytes      : Nat
  memoryMode       : CanonV4MemoryMode
  extraConstraints : List (String × String)
  deriving DecidableEq, BEq, Repr

structure CanonV4Bundle where
  behavior : CanonV4Behavior
  deploy   : Option CanonV4Deploy
  deriving BEq, Repr

/-! ============================================================================
    3. Strict Printable-ASCII Canonical v4 Lexer (`lexCanonV4`)
    ============================================================================ -/

/-- Intermediate unhashed token stream allowing `lexCanonV4` and `unprintBehV4`/`unprintDepV4`
    to share a single `hashTok` projection to `WrelaCore.Grammar.WTok` (reusing `sha256Words`). -/
inductive RawV4Tok where
  | word (bs : List UInt8)
  | num  (v : Word)
  | str  (bs : List UInt8)
  | op   (code : UInt8)
  | pun  (code : UInt8)
  deriving DecidableEq, BEq, Repr

/-- Project a `RawV4Tok` to `WrelaCore.Grammar.WTok` via `WrelaCore.Grammar.sha256Words`. -/
def hashRawV4Tok : RawV4Tok → WTok
  | .word bs => .word (sha256Words bs)
  | .num v   => .num v
  | .str bs  => .str (sha256Words bs)
  | .op c    => .op c
  | .pun c   => .pun c

/-- Canonical token helper hashing ASCII identifier bytes via `WrelaCore.Grammar.sha256Words`. -/
def tokIdent (s : String) : WTok :=
  .word (sha256Words (asciiBytes s))

/-- Canonical token helper hashing ASCII string bytes via `WrelaCore.Grammar.sha256Words`. -/
def tokStr (s : String) : WTok :=
  .str (sha256Words (asciiBytes s))

private def rawIdent (s : String) : RawV4Tok := .word (asciiBytes s)
private def rawStr (s : String) : RawV4Tok := .str (asciiBytes s)

private def rawUnOpTok : CanonV4UnOp → RawV4Tok
  | .not    => .pun 0x21
  | .neg    => .op 16
  | .bitNot => .pun 0x7E

private def scanOpPunRaw (cs : List UInt8) : Option (RawV4Tok × List UInt8) :=
  match scanOpPun cs with
  | some (.op c, rest)  => some (.op c, rest)
  | some (.pun c, rest) => some (.pun c, rest)
  | _ => none

/-- Pre-expanded ASCII byte lists for the 13 forbidden floating-point keywords
    (exact mirror of `WrelaCore.Grammar.forbiddenFloatBytes`). -/
private def forbiddenFloatBytesV4 : List (List UInt8) :=
  [ [0x4E, 0x61, 0x4E],                               -- "NaN"
    [0x6E, 0x61, 0x6E],                               -- "nan"
    [0x4E, 0x41, 0x4E],                               -- "NAN"
    [0x69, 0x6E, 0x66],                               -- "inf"
    [0x49, 0x6E, 0x66],                               -- "Inf"
    [0x49, 0x4E, 0x46],                               -- "INF"
    [0x49, 0x6E, 0x66, 0x69, 0x6E, 0x69, 0x74, 0x79], -- "Infinity"
    [0x66, 0x33, 0x32],                               -- "f32"
    [0x66, 0x36, 0x34],                               -- "f64"
    [0x46, 0x33, 0x32],                               -- "F32"
    [0x46, 0x36, 0x34],                               -- "F64"
    [0x66, 0x6C, 0x6F, 0x61, 0x74],                   -- "float"
    [0x64, 0x6F, 0x75, 0x62, 0x6C, 0x65] ]            -- "double"

private def isLeadingDotFloat (c : UInt8) (tl : List UInt8) : Bool :=
  c == 0x2E && match tl with | d :: _ => isAsciiDigit d | [] => false

/-- Single step of the Canonical v4 lexer: consumes either skipped whitespace/comment (`none`)
    or one `RawV4Tok` (`some tok`) alongside the strictly shorter remaining byte list. -/
def lexRawV4Step (c : UInt8) (tl : List UInt8) : Option (Option RawV4Tok × List UInt8) :=
  if isWsByte c then
    some (none, tl)
  else if c == 0x23 then -- `#` line comment
    some (none, skipLineComment tl)
  else if c == 0x2F && tl.head? == some 0x2F then -- `//` line comment
    some (none, skipLineComment tl.tail)
  else if c < 0x20 || c > 0x7E then
    none
  else if isIdentStart c then
    match scanIdent (c :: tl) with
    | some (wBytes, after) =>
      if wBytes.length == 0 || wBytes.length > CANON_V4_MAX_IDENT_LEN then none
      else if forbiddenFloatBytesV4.contains wBytes then none
      else some (some (.word wBytes), after)
    | none => none
  else if isAsciiDigit c then
    match scanNumber (c :: tl) with
    | some (v, after) => some (some (.num v), after)
    | none => none
  else if isLeadingDotFloat c tl then
    none -- leading-dot float `.5` rejected
  else if c == 0x22 then
    match scanString tl with
    | some (sBytes, after) =>
      if sBytes.length > CANON_V4_MAX_STR_LEN then none
      else some (some (.str sBytes), after)
    | none => none
  else if c == 0x27 then -- `'` punctuation
    some (some (.pun 0x27), tl)
  else
    match scanOpPunRaw (c :: tl) with
    | some (tok, after) => some (some tok, after)
    | none => none

/-- Fuel-indexed Canonical v4 lexer loop emitting `RawV4Tok`. -/
def lexRawV4Go : Nat → List UInt8 → List RawV4Tok → Option (List RawV4Tok)
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | f + 1, c :: tl, acc =>
    match lexRawV4Step c tl with
    | none => none
    | some (none, rest) => lexRawV4Go f rest acc
    | some (some tok, rest) => lexRawV4Go f rest (tok :: acc)

/-- Top-level unhashed Canonical v4 lexer enforcing `CANON_V4_MAX_BYTES`. -/
def lexRawV4 (src : List UInt8) : Option (List RawV4Tok) :=
  if src.length > CANON_V4_MAX_BYTES then none
  else lexRawV4Go (src.length + 1) src []

/-- Top-level Canonical v4 lexer emitting `WrelaCore.Grammar.WTok` (hashed via `sha256Words`). -/
def lexCanonV4 (src : List UInt8) : Option (List WTok) :=
  (lexRawV4 src).map (List.map hashRawV4Tok)

/-! ============================================================================
    4. Strict Binary TLV Decoder (`decodeBehV4Tlv`, `decodeDepV4Tlv`)
    ============================================================================ -/

private def bytesToString (bs : List UInt8) : String :=
  String.ofList (bs.map (fun b => Char.ofNat b.toNat))

private def isLowerHexByte (b : UInt8) : Bool :=
  (0x30 ≤ b && b ≤ 0x39) || (0x61 ≤ b && b ≤ 0x66)

private def isValidStrByte (b : UInt8) : Bool :=
  b == 0x09 || b == 0x0A || (0x20 ≤ b && b ≤ 0x7E)

private def isValidIdentBytes (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | c0 :: rest =>
    bs.length ≤ CANON_V4_MAX_IDENT_LEN &&
    isIdentStart c0 &&
    rest.all isIdentCont &&
    !(forbiddenFloatBytesV4.contains bs)

private def readU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b :: rest => some (b, rest)
  | [] => none

private def readBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: rest => some (false, rest)
  | 1 :: rest => some (true, rest)
  | _ => none

private def readU32LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216, rest)
  | _ => none

private def readU64LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    some (b0.toNat +
          b1.toNat * (2 ^ 8) +
          b2.toNat * (2 ^ 16) +
          b3.toNat * (2 ^ 24) +
          b4.toNat * (2 ^ 32) +
          b5.toNat * (2 ^ 40) +
          b6.toNat * (2 ^ 48) +
          b7.toNat * (2 ^ 56), rest)
  | _ => none

private def readI64LE (bs : List UInt8) : Option (Int × List UInt8) := do
  let (u, rest) ← readU64LE bs
  let v : Int := if u < 2 ^ 63 then (u : Int) else (u : Int) - (2 ^ 64 : Int)
  some (v, rest)

private def takeExact (n : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let rec go (k : Nat) (rem acc : List UInt8) : Option (List UInt8 × List UInt8) :=
    match k, rem with
    | 0, r => some (acc.reverse, r)
    | k' + 1, b :: tl => go k' tl (b :: acc)
    | _ + 1, [] => none
  go n bs []

private def readIdent (bs : List UInt8) : Option (String × List UInt8) := do
  let (len, rest) ← readU32LE bs
  if len == 0 || len > CANON_V4_MAX_IDENT_LEN then none
  else
    let (raw, rest2) ← takeExact len rest
    if isValidIdentBytes raw then some (bytesToString raw, rest2)
    else none

private def readStr (bs : List UInt8) : Option (String × List UInt8) := do
  let (len, rest) ← readU32LE bs
  if len > CANON_V4_MAX_STR_LEN then none
  else
    let (raw, rest2) ← takeExact len rest
    if raw.all isValidStrByte then some (bytesToString raw, rest2)
    else none

private def readHex64 (bs : List UInt8) : Option (String × List UInt8) := do
  let (len, rest) ← readU32LE bs
  if len != 64 then none
  else
    let (raw, rest2) ← takeExact 64 rest
    if raw.all isLowerHexByte then some (bytesToString raw, rest2)
    else none

private def readList {α : Type} (f : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) := do
  let (count, rest) ← readU32LE bs
  if count > CANON_V4_MAX_LIST_LEN then none
  else
    let rec go (k : Nat) (rem : List UInt8) (acc : List α) : Option (List α × List UInt8) :=
      match k with
      | 0 => some (acc.reverse, rem)
      | k' + 1 => do
        let (x, rem2) ← f rem
        go k' rem2 (x :: acc)
    go count rest []

private def readMagic (expected : List UInt8) (bs : List UInt8) : Option (List UInt8) := do
  let (got, rest) ← takeExact expected.length bs
  if got == expected then some rest else none

private def decodeType : Nat → List UInt8 → Option (CanonV4Type × List UInt8)
  | 0, _ => none
  | d + 1, bs => do
    let (tag, rest) ← readU8 bs
    match tag.toNat with
    | 0 => some (.unit, rest)
    | 1 => some (.bool, rest)
    | 2 => some (.u8, rest)
    | 3 => some (.u64, rest)
    | 4 => some (.i64, rest)
    | 5 => some (.int, rest)
    | 6 => some (.rat, rest)
    | 7 => do
      let (w, rest2) ← readU64LE rest
      if 1 ≤ w && w ≤ 256 then some (.bitVec w, rest2) else none
    | 8 => do
      let (elem, r1) ← decodeType d rest
      let (mn, r2) ← readU64LE r1
      let (mx, r3) ← readU64LE r2
      if mn ≤ mx then some (.seq elem mn mx, r3) else none
    | 9 => do
      let (k, r1) ← decodeType d rest
      let (v, r2) ← decodeType d r1
      let (cap, r3) ← readU64LE r2
      if 1 ≤ cap then some (.map k v cap, r3) else none
    | 10 => do
      let (okT, r1) ← decodeType d rest
      let (errT, r2) ← decodeType d r1
      some (.result okT errT, r2)
    | 11 => do
      let (inn, r1) ← decodeType d rest
      some (.option inn, r1)
    | 12 => do
      let (nm, r1) ← readIdent rest
      some (.named nm, r1)
    | 13 => do
      let (inn, r1) ← decodeType d rest
      some (.linear inn, r1)
    | 14 => do
      let (inn, r1) ← decodeType d rest
      some (.secret inn, r1)
    | _ => none

private def decodeExpr : Nat → List UInt8 → Option (CanonV4Expr × List UInt8)
  | 0, _ => none
  | d + 1, bs => do
    let (tag, rest) ← readU8 bs
    match tag.toNat with
    | 0 => some (.unitLit, rest)
    | 1 => do
      let (b, r1) ← readBool rest
      some (.boolLit b, r1)
    | 2 => do
      let (v, r1) ← readU64LE rest
      some (.u64Lit v, r1)
    | 3 => do
      let (v, r1) ← readI64LE rest
      some (.i64Lit v, r1)
    | 4 => do
      let (num, r1) ← readI64LE rest
      let (den, r2) ← readU64LE r1
      if den == 0 then none
      else if num == 0 && den != 1 then none
      else if Nat.gcd num.natAbs den != 1 then none
      else some (.ratLit num den, r2)
    | 5 => do
      let (s, r1) ← readStr rest
      some (.strLit s, r1)
    | 6 => do
      let (nm, r1) ← readIdent rest
      some (.var nm, r1)
    | 7 => do
      let (nm, r1) ← readIdent rest
      some (.old nm, r1)
    | 8 => do
      let (nm, r1) ← readIdent rest
      some (.next nm, r1)
    | 9 => do
      let (base, r1) ← decodeExpr d rest
      let (fnm, r2) ← readIdent r1
      some (.field base fnm, r2)
    | 10 => do
      let (base, r1) ← decodeExpr d rest
      let (idx, r2) ← decodeExpr d r1
      some (.index base idx, r2)
    | 11 => do
      let (fnm, r1) ← readIdent rest
      let (args, r2) ← readList (decodeExpr d) r1
      some (.call fnm args, r2)
    | 12 => do
      let (opB, r1) ← readU8 rest
      let op ← CanonV4UnOp.ofCode opB
      let (arg, r2) ← decodeExpr d r1
      some (.unOp op arg, r2)
    | 13 => do
      let (opB, r1) ← readU8 rest
      let op ← CanonV4BinOp.ofCode opB
      let (lhs, r2) ← decodeExpr d r1
      let (rhs, r3) ← decodeExpr d r2
      some (.binOp op lhs rhs, r3)
    | 14 => do
      let (nm, r1) ← readIdent rest
      let (val, r2) ← decodeExpr d r1
      let (body, r3) ← decodeExpr d r2
      some (.letE nm val body, r3)
    | 15 => do
      let (c, r1) ← decodeExpr d rest
      let (t, r2) ← decodeExpr d r1
      let (e, r3) ← decodeExpr d r2
      some (.ifE c t e, r3)
    | 16 => do
      let (scrut, r1) ← decodeExpr d rest
      let (arms, r2) ← readList (fun r => do
        let (ctor, ra) ← readIdent r
        let (binds, rb) ← readList readIdent ra
        let (body, rc) ← decodeExpr d rb
        some ((ctor, binds, body), rc)) r1
      if arms.isEmpty then none
      else some (.matchE scrut arms, r2)
    | 17 => do
      let (kB, r1) ← readU8 rest
      let kind ← CanonV4QuantKind.ofCode kB
      let (vnm, r2) ← readIdent r1
      let (lo, r3) ← decodeExpr d r2
      let (hi, r4) ← decodeExpr d r3
      let (body, r5) ← decodeExpr d r4
      some (.quant kind vnm lo hi body, r5)
    | _ => none

private def decodeParam (bs : List UInt8) : Option (CanonV4Param × List UInt8) := do
  let (nm, r1) ← readIdent bs
  let (ty, r2) ← decodeType CANON_V4_MAX_DEPTH r1
  some ({ name := nm, ty }, r2)

private def decodeStateField (bs : List UInt8) : Option (CanonV4StateField × List UInt8) := do
  let (durB, r1) ← readU8 bs
  let durability ← CanonV4Durability.ofCode durB
  let (nm, r2) ← readIdent r1
  let (ty, r3) ← decodeType CANON_V4_MAX_DEPTH r2
  let (initExpr, r4) ← decodeExpr CANON_V4_MAX_DEPTH r3
  some ({ durability, name := nm, ty, initExpr }, r4)

private def decodeEffectCall (bs : List UInt8) : Option (CanonV4EffectCall × List UInt8) := do
  let (nm, r1) ← readIdent bs
  let (args, r2) ← readList (decodeExpr CANON_V4_MAX_DEPTH) r1
  some ({ name := nm, args }, r2)

def noDupStrings : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupStrings xs

private def decodeHandler (bs : List UInt8) : Option (CanonV4Handler × List UInt8) := do
  let (nm, r1) ← readIdent bs
  let (params, r2) ← readList decodeParam r1
  if !noDupStrings (params.map (·.name)) then none
  else
    let (okTy, r3) ← decodeType CANON_V4_MAX_DEPTH r2
    let (errTy, r4) ← decodeType CANON_V4_MAX_DEPTH r3
    let (dom, r5) ← decodeExpr CANON_V4_MAX_DEPTH r4
    let (accept, r6) ← decodeExpr CANON_V4_MAX_DEPTH r5
    let (changes, r7) ← readList readIdent r6
    let (emits, r8) ← readList decodeEffectCall r7
    if emits.length > CANON_V4_MAX_EFFECTS_PER_STEP then none
    else
      let (ensure, r9) ← decodeExpr CANON_V4_MAX_DEPTH r8
      some ({ name := nm, params, okTy, errTy, dom, accept, changes, emits, ensure }, r9)

private def decodeRelease (bs : List UInt8) : Option (CanonV4Release × List UInt8) := do
  let (nm, r1) ← readIdent bs
  let (hnm, r2) ← readIdent r1
  let (whenE, r3) ← decodeExpr CANON_V4_MAX_DEPTH r2
  let (revealE, r4) ← decodeExpr CANON_V4_MAX_DEPTH r3
  some ({ name := nm, handler := hnm, whenE, revealE }, r4)

private def decodeChild (bs : List UInt8) : Option (CanonV4Child × List UInt8) := do
  let (aliasName, r1) ← readIdent bs
  let (behaviorIdHex, r2) ← readHex64 r1
  some ({ aliasName, behaviorIdHex }, r2)

private def decodeRoute (bs : List UInt8) : Option (CanonV4Route × List UInt8) := do
  let (srcAlias, r1) ← readIdent bs
  let (srcEff, r2) ← readIdent r1
  let (dstAlias, r3) ← readIdent r2
  let (dstCmd, r4) ← readIdent r3
  some ({ srcAlias, srcEff, dstAlias, dstCmd }, r4)

private def decodeBehV4Body (r2 : List UInt8) : Option (CanonV4Behavior × List UInt8) := do
  let (kind, r3) ← readU8 r2
  match kind.toNat with
  | 0 => do
    let (nm, s1) ← readIdent r3
    let (params, s2) ← readList decodeParam s1
    if !noDupStrings (params.map (·.name)) then none
    else
      let (retTy, s3) ← decodeType CANON_V4_MAX_DEPTH s2
      let (dom, s4) ← decodeExpr CANON_V4_MAX_DEPTH s3
      let (accept, s5) ← decodeExpr CANON_V4_MAX_DEPTH s4
      let (ensure, s6) ← decodeExpr CANON_V4_MAX_DEPTH s5
      let (tieB, s7) ← readU8 s6
      let tie ← CanonV4TiePolicy.ofCode tieB
      some (.pure { name := nm, params, retTy, dom, accept, ensure, tie }, s7)
  | 1 => do
    let (nm, s1) ← readIdent r3
    let (states, s2) ← readList decodeStateField s1
    if !noDupStrings (states.map (·.name)) then none
    else
      let (handlers, s3) ← readList decodeHandler s2
      if !noDupStrings (handlers.map (·.name)) then none
      else
        let (invariants, s4) ← readList (decodeExpr CANON_V4_MAX_DEPTH) s3
        let (conserves, s5) ← readList (decodeExpr CANON_V4_MAX_DEPTH) s4
        let (releases, s6) ← readList decodeRelease s5
        some (.transition { name := nm, states, handlers, invariants, conserves, releases }, s6)
  | 2 => do
    let (nm, s1) ← readIdent r3
    let (aName, s2) ← readIdent s1
    let (aTy, s3) ← decodeType CANON_V4_MAX_DEPTH s2
    let (bName, s4) ← readIdent s3
    if aName == bName then none
    else
      let (bTy, s5) ← decodeType CANON_V4_MAX_DEPTH s4
      let (domFwd, s6) ← decodeExpr CANON_V4_MAX_DEPTH s5
      let (domInv, s7) ← decodeExpr CANON_V4_MAX_DEPTH s6
      let (canonA, s8) ← decodeExpr CANON_V4_MAX_DEPTH s7
      let (canonB, s9) ← decodeExpr CANON_V4_MAX_DEPTH s8
      let (rel, s10) ← decodeExpr CANON_V4_MAX_DEPTH s9
      some (.birel { name := nm, aName, aTy, bName, bTy, domFwd, domInv, canonA, canonB, rel }, s10)
  | 3 => do
    let (nm, s1) ← readIdent r3
    let (children, s2) ← readList decodeChild s1
    if !noDupStrings (children.map (·.aliasName)) then none
    else
      let (routes, s3) ← readList decodeRoute s2
      let (invariants, s4) ← readList (decodeExpr CANON_V4_MAX_DEPTH) s3
      some (.compose { name := nm, children, routes, invariants }, s4)
  | _ => none

/-- Decode the structured payload of a Canonical v4 Behavior TLV (`WRL4BEH\0`), returning
    the decoded behavior alongside any remaining trailing bytes. -/
def decodeBehV4Payload (bs : List UInt8) : Option (CanonV4Behavior × List UInt8) :=
  match readMagic CANON_V4_MAGIC_BEH bs with
  | none => none
  | some r0 =>
    match readU64LE r0 with
    | none => none
    | some (ver, r1) =>
      if ver != CANON_V4_TLV_VERSION then none
      else match readU64LE r1 with
        | none => none
        | some (chkVer, r2) =>
          if chkVer != CANON_V4_CHECKER_VERSION then none
          else decodeBehV4Body r2

/-- Decode a Canonical v4 Behavior TLV (`WRL4BEH\0`), enforcing magic, `tlv_version == 4`,
    `checker_version == 1`, size/depth caps, and zero trailing bytes. -/
def decodeBehV4Tlv (bs : List UInt8) : Option CanonV4Behavior :=
  if bs.length > CANON_V4_MAX_BYTES then none
  else
    match decodeBehV4Payload bs with
    | some (beh, []) => some beh
    | _ => none

private def strictlyAscendingKeys : List (String × String) → Bool
  | [] => true
  | [_] => true
  | (k1, _) :: (k2, v2) :: rest =>
    decide (k1 < k2) && strictlyAscendingKeys ((k2, v2) :: rest)

private def decodeDepV4Body (chkVer : Nat) (r2 : List UInt8) : Option (CanonV4Deploy × List UInt8) := do
  let (target, r3) ← readIdent r2
  let (linNum, r4) ← readU64LE r3
  let (linDen, r5) ← readU64LE r4
  if linDen == 0 then none
  let (logMul, r6) ← readU64LE r5
  let (quadMul, r7) ← readU64LE r6
  let (constVal, r8) ← readU64LE r7
  let (maxEffects, r9) ← readU64LE r8
  let (maxMemBytes, r10) ← readU64LE r9
  let (mmB, r11) ← readU8 r10
  let memoryMode ← CanonV4MemoryMode.ofCode mmB
  let (extras, rem) ← readList (fun r => do
    let (k, ra) ← readIdent r
    let (v, rb) ← readStr ra
    some ((k, v), rb)) r11
  if !strictlyAscendingKeys extras then none
  some
    ({ checkerVersion   := chkVer
       target           := target
       stepBudget       := { linNum, linDen, logMul, quadMul, constVal }
       maxEffects       := maxEffects
       maxMemBytes      := maxMemBytes
       memoryMode       := memoryMode
       extraConstraints := extras }, rem)

/-- Decode the structured payload of a Canonical v4 Deploy TLV (`WRL4DEP\0`), returning
    the decoded deploy descriptor alongside any remaining trailing bytes. -/
def decodeDepV4Payload (bs : List UInt8) : Option (CanonV4Deploy × List UInt8) :=
  match readMagic CANON_V4_MAGIC_DEP bs with
  | none => none
  | some r0 =>
    match readU64LE r0 with
    | none => none
    | some (ver, r1) =>
      if ver != CANON_V4_TLV_VERSION then none
      else match readU64LE r1 with
        | none => none
        | some (chkVer, r2) =>
          if chkVer != CANON_V4_CHECKER_VERSION then none
          else decodeDepV4Body chkVer r2

/-- Decode a Canonical v4 Deploy TLV (`WRL4DEP\0`), enforcing magic, `tlv_version == 4`,
    `checker_version == 1`, `linDen ≥ 1`, strictly ascending extra constraint keys,
    size cap, and zero trailing bytes. -/
def decodeDepV4Tlv (bs : List UInt8) : Option CanonV4Deploy :=
  if bs.length > CANON_V4_MAX_BYTES then none
  else
    match decodeDepV4Payload bs with
    | some (dep, []) => some dep
    | _ => none

/-! ============================================================================
    5. Deterministic Canonical v4 TLV Unprinter & `WrelaRoundtripV4Bundle`
    ============================================================================ -/

private def joinSepRaw (sep : List RawV4Tok) : List (List RawV4Tok) → List RawV4Tok
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinSepRaw sep xs

private def unprintSignedIntRaw (v : Int) : List RawV4Tok :=
  if v ≥ 0 then
    [.num (BitVec.ofNat 64 v.toNat)]
  else
    [.op 16, .num (BitVec.ofNat 64 v.natAbs)]

def unprintTypeRaw : CanonV4Type → List RawV4Tok
  | .unit => [rawIdent "Unit"]
  | .bool => [rawIdent "Bool"]
  | .u8   => [rawIdent "U8"]
  | .u64  => [rawIdent "U64"]
  | .i64  => [rawIdent "I64"]
  | .int  => [rawIdent "Int"]
  | .rat  => [rawIdent "Rat"]
  | .bitVec w =>
    [rawIdent "BitVec", .op 6, .num (BitVec.ofNat 64 w), .op 8]
  | .seq elem mn mx =>
    [rawIdent "Seq", .op 6] ++ unprintTypeRaw elem ++
    [.op 8, .pun 0x5B, .num (BitVec.ofNat 64 mn), .pun PUN_DOTDOT,
     .num (BitVec.ofNat 64 mx), .pun 0x5D]
  | .map k v cap =>
    [rawIdent "Map", .op 6] ++ unprintTypeRaw k ++ [.pun 0x2C] ++ unprintTypeRaw v ++
    [.op 8, .pun 0x5B, .num (BitVec.ofNat 64 cap), .pun 0x5D]
  | .result okT errT =>
    [rawIdent "Result", .op 6] ++ unprintTypeRaw okT ++ [.pun 0x2C] ++ unprintTypeRaw errT ++ [.op 8]
  | .option inn =>
    [rawIdent "Option", .op 6] ++ unprintTypeRaw inn ++ [.op 8]
  | .named nm => [rawIdent nm]
  | .linear inn => rawIdent "linear" :: unprintTypeRaw inn
  | .secret inn => rawIdent "secret" :: unprintTypeRaw inn

def unprintExprRawGo : Nat → CanonV4Expr → List RawV4Tok
  | 0, _ => []
  | d + 1, e =>
    match e with
    | .unitLit => [.pun 0x28, .pun 0x29]
    | .boolLit true => [rawIdent "true"]
    | .boolLit false => [rawIdent "false"]
    | .u64Lit v => [.num (BitVec.ofNat 64 v)]
    | .i64Lit v => [rawIdent "i64", .pun 0x28] ++ unprintSignedIntRaw v ++ [.pun 0x29]
    | .ratLit num den =>
      [rawIdent "rat", .pun 0x28] ++ unprintSignedIntRaw num ++
      [.op 18, .num (BitVec.ofNat 64 den), .pun 0x29]
    | .strLit s => [rawStr s]
    | .var nm => [rawIdent nm]
    | .old nm => [rawIdent "old", .pun 0x28, rawIdent nm, .pun 0x29]
    | .next nm => [rawIdent "next", .pun 0x28, rawIdent nm, .pun 0x29]
    | .field base fnm => unprintExprRawGo d base ++ [.pun 0x2E, rawIdent fnm]
    | .index base idx =>
      unprintExprRawGo d base ++ [.pun 0x5B] ++ unprintExprRawGo d idx ++ [.pun 0x5D]
    | .call fnm args =>
      [rawIdent fnm, .pun 0x28] ++
      joinSepRaw [.pun 0x2C] (args.map (unprintExprRawGo d)) ++
      [.pun 0x29]
    | .unOp op arg =>
      [.pun 0x28, rawUnOpTok op] ++ unprintExprRawGo d arg ++ [.pun 0x29]
    | .binOp op lhs rhs =>
      [.pun 0x28] ++ unprintExprRawGo d lhs ++ [.op op.toCode] ++ unprintExprRawGo d rhs ++ [.pun 0x29]
    | .letE nm val body =>
      [rawIdent "let", .pun 0x28, rawIdent nm, .pun 0x3D] ++
      unprintExprRawGo d val ++ [.pun 0x29, rawIdent "in", .pun 0x28] ++
      unprintExprRawGo d body ++ [.pun 0x29]
    | .ifE c t el =>
      [rawIdent "if", .pun 0x28] ++ unprintExprRawGo d c ++
      [.pun 0x29, rawIdent "then", .pun 0x28] ++ unprintExprRawGo d t ++
      [.pun 0x29, rawIdent "else", .pun 0x28] ++ unprintExprRawGo d el ++ [.pun 0x29]
    | .matchE scrut arms =>
      let armToks := arms.foldl (fun acc (ctor, binds, body) =>
        acc ++ [rawIdent ctor, .pun 0x28] ++
        joinSepRaw [.pun 0x2C] (binds.map (fun b => [rawIdent b])) ++
        [.pun 0x29, .op 1] ++ unprintExprRawGo d body ++ [.pun 0x3B]) []
      [rawIdent "match", .pun 0x28] ++ unprintExprRawGo d scrut ++
      [.pun 0x29, .pun 0x7B] ++ armToks ++ [.pun 0x7D]
    | .quant kind vnm lo hi body =>
      [rawIdent kind.keyword, .pun 0x28, rawIdent vnm, rawIdent "in"] ++
      unprintExprRawGo d lo ++ [.pun PUN_DOTDOT] ++ unprintExprRawGo d hi ++
      [.pun 0x3A] ++ unprintExprRawGo d body ++ [.pun 0x29]

def unprintExprRaw (e : CanonV4Expr) : List RawV4Tok :=
  unprintExprRawGo (CANON_V4_MAX_DEPTH + 1) e

private def unprintParamsRaw (ps : List CanonV4Param) : List RawV4Tok :=
  joinSepRaw [.pun 0x2C] (ps.map (fun p => [rawIdent p.name, .pun 0x3A] ++ unprintTypeRaw p.ty))

private def unprintStateFieldRaw (sf : CanonV4StateField) : List RawV4Tok :=
  [rawIdent "state", rawIdent sf.durability.keyword, rawIdent sf.name, .pun 0x3A] ++
  unprintTypeRaw sf.ty ++ [.pun 0x3D] ++ unprintExprRaw sf.initExpr ++ [.pun 0x3B]

private def unprintEffectCallRaw (ec : CanonV4EffectCall) : List RawV4Tok :=
  [rawIdent ec.name, .pun 0x28] ++
  joinSepRaw [.pun 0x2C] (ec.args.map unprintExprRaw) ++ [.pun 0x29]

private def unprintHandlerRaw (h : CanonV4Handler) : List RawV4Tok :=
  [rawIdent "on", rawIdent h.name, .pun 0x28] ++ unprintParamsRaw h.params ++
  [.pun 0x29, .op 1, rawIdent "Result", .op 6] ++ unprintTypeRaw h.okTy ++
  [.pun 0x2C] ++ unprintTypeRaw h.errTy ++ [.op 8, .pun 0x7B, rawIdent "dom"] ++
  unprintExprRaw h.dom ++ [.pun 0x3B, rawIdent "accept", rawIdent "iff"] ++
  unprintExprRaw h.accept ++ [.pun 0x3B, rawIdent "changes", rawIdent "only"] ++
  joinSepRaw [.pun 0x2C] (h.changes.map (fun f => [rawIdent f])) ++
  [.pun 0x3B, rawIdent "emit"] ++
  joinSepRaw [.pun 0x2C] (h.emits.map unprintEffectCallRaw) ++
  [.pun 0x3B, rawIdent "ensure"] ++ unprintExprRaw h.ensure ++ [.pun 0x3B, .pun 0x7D]

private def unprintReleaseRaw (r : CanonV4Release) : List RawV4Tok :=
  [rawIdent "release", rawIdent r.name, rawIdent "on", rawIdent r.handler, rawIdent "when"] ++
  unprintExprRaw r.whenE ++ [rawIdent "reveal"] ++ unprintExprRaw r.revealE ++ [.pun 0x3B]

/-- Unhashed canonical behavior token stream (projected to `WTok` via `hashRawV4Tok`). -/
def unprintBehV4Raw (beh : CanonV4Behavior) : List RawV4Tok :=
  let header := [rawIdent "canonical_v4"]
  header ++ match beh with
  | .pure p =>
    [rawIdent "pure", rawIdent p.name, .pun 0x28] ++ unprintParamsRaw p.params ++
    [.pun 0x29, .op 1] ++ unprintTypeRaw p.retTy ++
    [.pun 0x7B, rawIdent "dom"] ++ unprintExprRaw p.dom ++
    [.pun 0x3B, rawIdent "accept", rawIdent "iff"] ++ unprintExprRaw p.accept ++
    [.pun 0x3B, rawIdent "ensure"] ++ unprintExprRaw p.ensure ++
    [.pun 0x3B, rawIdent "tie", rawIdent p.tie.keyword, .pun 0x3B, .pun 0x7D]
  | .transition t =>
    let stToks := t.states.foldl (fun acc sf => acc ++ unprintStateFieldRaw sf) []
    let hToks := t.handlers.foldl (fun acc h => acc ++ unprintHandlerRaw h) []
    let invToks := t.invariants.foldl (fun acc inv =>
      acc ++ [rawIdent "invariant"] ++ unprintExprRaw inv ++ [.pun 0x3B]) []
    let consToks := t.conserves.foldl (fun acc c =>
      acc ++ [rawIdent "conserve"] ++ unprintExprRaw c ++ [.pun 0x3B]) []
    let relToks := t.releases.foldl (fun acc r => acc ++ unprintReleaseRaw r) []
    [rawIdent "transition", rawIdent t.name, .pun 0x7B] ++
    stToks ++ hToks ++ invToks ++ consToks ++ relToks ++ [.pun 0x7D]
  | .birel b =>
    [rawIdent "birel", rawIdent b.name, .pun 0x28, rawIdent b.aName, .pun 0x3A] ++
    unprintTypeRaw b.aTy ++ [.op 0, rawIdent b.bName, .pun 0x3A] ++
    unprintTypeRaw b.bTy ++ [.pun 0x29, .pun 0x7B, rawIdent "dom_fwd"] ++
    unprintExprRaw b.domFwd ++ [.pun 0x3B, rawIdent "dom_inv"] ++
    unprintExprRaw b.domInv ++ [.pun 0x3B, rawIdent "canon_a"] ++
    unprintExprRaw b.canonA ++ [.pun 0x3B, rawIdent "canon_b"] ++
    unprintExprRaw b.canonB ++ [.pun 0x3B, rawIdent "rel"] ++
    unprintExprRaw b.rel ++ [.pun 0x3B, .pun 0x7D]
  | .compose c =>
    let chToks := c.children.foldl (fun acc ch =>
      acc ++ [rawIdent "child", rawIdent ch.aliasName, .pun 0x3A,
              rawStr ch.behaviorIdHex, .pun 0x3B]) []
    let rtToks := c.routes.foldl (fun acc rt =>
      acc ++ [rawIdent "route", rawIdent rt.srcAlias, .pun 0x2E, rawIdent rt.srcEff,
              .op 1, rawIdent rt.dstAlias, .pun 0x2E, rawIdent rt.dstCmd, .pun 0x3B]) []
    let invToks := c.invariants.foldl (fun acc inv =>
      acc ++ [rawIdent "invariant"] ++ unprintExprRaw inv ++ [.pun 0x3B]) []
    [rawIdent "compose", rawIdent c.name, .pun 0x7B] ++
    chToks ++ rtToks ++ invToks ++ [.pun 0x7D]

/-- Unhashed canonical deploy token stream (projected to `WTok` via `hashRawV4Tok`). -/
def unprintDepV4Raw (dep : CanonV4Deploy) : List RawV4Tok :=
  let b := dep.stepBudget
  let extraToks := dep.extraConstraints.foldl (fun acc (k, v) =>
    acc ++ [rawIdent "constraint", rawIdent k, .pun 0x3D, rawStr v, .pun 0x3B]) []
  [ rawIdent "deploy", .pun 0x7B,
    rawIdent "checker_version", .num (BitVec.ofNat 64 dep.checkerVersion), .pun 0x3B,
    rawIdent "target", rawIdent dep.target, .pun 0x3B,
    rawIdent "budget", rawIdent "steps", .op 7,
      .num (BitVec.ofNat 64 b.linNum), .op 18, .num (BitVec.ofNat 64 b.linDen),
      .op 17, rawIdent "n", .op 15,
      .num (BitVec.ofNat 64 b.logMul), .op 17, rawIdent "log2", .pun 0x28, rawIdent "n", .pun 0x29, .op 15,
      .num (BitVec.ofNat 64 b.quadMul), .op 17, rawIdent "n", .op 11, .num 2#64, .op 15,
      .num (BitVec.ofNat 64 b.constVal), .pun 0x3B,
    rawIdent "max_effects", .op 7, .num (BitVec.ofNat 64 dep.maxEffects), .pun 0x3B,
    rawIdent "max_mem_bytes", .op 7, .num (BitVec.ofNat 64 dep.maxMemBytes), .pun 0x3B,
    rawIdent "memory_mode", rawIdent dep.memoryMode.keyword, .pun 0x3B
  ] ++ extraToks ++ [.pun 0x7D]

/-- Deterministically unprint a decoded `CanonV4Behavior` into its unique `WTok` stream. -/
def unprintBehV4 (beh : CanonV4Behavior) : List WTok :=
  (unprintBehV4Raw beh).map hashRawV4Tok

/-- Deterministically unprint a decoded `CanonV4Deploy` into its unique `WTok` stream. -/
def unprintDepV4 (dep : CanonV4Deploy) : List WTok :=
  (unprintDepV4Raw dep).map hashRawV4Tok

/-- Top-level Canonical v4 source-to-TLV round-trip checker:
    verifies magic, `tlv_version == 4`, `checker_version == 1`, structural bounds,
    zero trailing bytes, and exact token-stream equality against `lexCanonV4 src`.
    When `depTlv` is empty, verifies behavior-only canonical source; otherwise verifies
    `unprintBehV4 beh ++ unprintDepV4 dep`. -/
def WrelaRoundtripV4Bundle (src behTlv depTlv : List UInt8) : Bool :=
  if src.length > CANON_V4_MAX_BYTES ||
     behTlv.length > CANON_V4_MAX_BYTES ||
     depTlv.length > CANON_V4_MAX_BYTES then
    false
  else
    match lexCanonV4 src, decodeBehV4Tlv behTlv with
    | some srcToks, some beh =>
      if depTlv.isEmpty then
        srcToks == unprintBehV4 beh
      else
        match decodeDepV4Tlv depTlv with
        | some dep => srcToks == (unprintBehV4 beh ++ unprintDepV4 dep)
        | none => false
    | _, _ => false

/-! ============================================================================
    6. Pure Total Declarative Expression Evaluator (`evalV4Expr`)
    ============================================================================ -/

/-- Pure declarative semantic values (strictly float-free, total, side-effect-free). -/
inductive CanonV4Val where
  | unit
  | bool (b : Bool)
  | u64  (v : Nat)
  | i64   (v : Int)
  | int   (v : Int)
  | rat   (num : Int) (den : Nat)
  | str   (s : String)
  | seq   (xs : List CanonV4Val)
  | ok    (v : CanonV4Val)
  | err   (e : CanonV4Val)
  | noneV
  | someV (v : CanonV4Val)
  deriving BEq, Repr

abbrev CanonV4Env := List (String × CanonV4Val)

def envLookup (env : CanonV4Env) (k : String) : Option CanonV4Val :=
  match env with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else envLookup rest k

def envBind (env : CanonV4Env) (k : String) (v : CanonV4Val) : CanonV4Env :=
  (k, v) :: env

def u64InRange (n : Nat) : Bool := n < 2 ^ 64
def i64InRange (z : Int) : Bool := -(2 ^ 63 : Int) ≤ z && z < (2 ^ 63 : Int)

/-- Lift a `(num, den)` pair into a normalized `CanonRat` if `den > 0` (fail-closed otherwise). -/
def toCanonRat? (num : Int) (den : Nat) : Option CanonRat :=
  if hden : 0 < den then some (CanonRat.normalize num den hden) else none

mutual
  /-- Strict, fail-closed typed equality on `CanonV4Val`.
      Matches ONLY identical type constructors (`u64`/`u64`, `i64`/`i64`, `bool`/`bool`,
      `unit`/`unit`, `int`/`int`, `str`/`str`, `rat`/`rat` via exact cross-multiplication
      requiring `d1 > 0 ∧ d2 > 0`, `seq`/`seq` elementwise, `Result` `ok`/`err`, and
      `Option` `someV`/`noneV`), returning `none` on ANY type mismatch! -/
  def evalValEq : CanonV4Val → CanonV4Val → Option Bool
    | .unit, .unit => some true
    | .bool a, .bool b => some (a == b)
    | .u64 a, .u64 b => some (a == b)
    | .i64 a, .i64 b => some (a == b)
    | .int a, .int b => some (a == b)
    | .rat n1 d1, .rat n2 d2 =>
      if d1 > 0 && d2 > 0 then some (n1 * (d2 : Int) == n2 * (d1 : Int)) else none
    | .str a, .str b => some (a == b)
    | .seq xs, .seq ys => evalValListEq xs ys
    | .ok a, .ok b => evalValEq a b
    | .err a, .err b => evalValEq a b
    | .ok _, .err _ => some false
    | .err _, .ok _ => some false
    | .someV a, .someV b => evalValEq a b
    | .noneV, .noneV => some true
    | .someV _, .noneV => some false
    | .noneV, .someV _ => some false
    | _, _ => none

  /-- Strict elementwise equality on `CanonV4Val` lists (fail-closed on element type mismatch). -/
  def evalValListEq : List CanonV4Val → List CanonV4Val → Option Bool
    | [], [] => some true
    | x :: xs, y :: ys =>
      match evalValEq x y, evalValListEq xs ys with
      | some b1, some b2 => some (b1 && b2)
      | _, _ => none
    | _, _ => some false
end

def evalBinOp (op : CanonV4BinOp) (lv rv : CanonV4Val) : Option CanonV4Val :=
  match op, lv, rv with
  | .iff, .bool a, .bool b => some (.bool (a == b))
  | .imp, .bool a, .bool b => some (.bool (!a || b))
  | .or,  .bool a, .bool b => some (.bool (a || b))
  | .and, .bool a, .bool b => some (.bool (a && b))
  | .eq,  a,       b       => (evalValEq a b).map CanonV4Val.bool
  | .ne,  a,       b       => (evalValEq a b).map (fun eqB => CanonV4Val.bool (!eqB))
  | .lt,  .u64 a,  .u64 b  => some (.bool (a < b))
  | .le,  .u64 a,  .u64 b  => some (.bool (a ≤ b))
  | .gt,  .u64 a,  .u64 b  => some (.bool (a > b))
  | .ge,  .u64 a,  .u64 b  => some (.bool (a ≥ b))
  | .lt,  .i64 a,  .i64 b  => some (.bool (a < b))
  | .le,  .i64 a,  .i64 b  => some (.bool (a ≤ b))
  | .gt,  .i64 a,  .i64 b  => some (.bool (a > b))
  | .ge,  .i64 a,  .i64 b  => some (.bool (a ≥ b))
  | .lt,  .int a,  .int b  => some (.bool (a < b))
  | .le,  .int a,  .int b  => some (.bool (a ≤ b))
  | .gt,  .int a,  .int b  => some (.bool (a > b))
  | .ge,  .int a,  .int b  => some (.bool (a ≥ b))
  | .lt,  .rat n1 d1, .rat n2 d2 =>
    if d1 > 0 && d2 > 0 then some (.bool (n1 * (d2 : Int) < n2 * (d1 : Int))) else none
  | .le,  .rat n1 d1, .rat n2 d2 =>
    if d1 > 0 && d2 > 0 then some (.bool (n1 * (d2 : Int) ≤ n2 * (d1 : Int))) else none
  | .gt,  .rat n1 d1, .rat n2 d2 =>
    if d1 > 0 && d2 > 0 then some (.bool (n1 * (d2 : Int) > n2 * (d1 : Int))) else none
  | .ge,  .rat n1 d1, .rat n2 d2 =>
    if d1 > 0 && d2 > 0 then some (.bool (n1 * (d2 : Int) ≥ n2 * (d1 : Int))) else none
  | .add, .u64 a,  .u64 b  => if u64InRange (a + b) then some (.u64 (a + b)) else none
  | .sub, .u64 a,  .u64 b  => if a ≥ b then some (.u64 (a - b)) else none
  | .mul, .u64 a,  .u64 b  => if u64InRange (a * b) then some (.u64 (a * b)) else none
  | .div, .u64 a,  .u64 b  => if b == 0 then none else some (.u64 (a / b))
  | .mod, .u64 a,  .u64 b  => if b == 0 then none else some (.u64 (a % b))
  | .bitOr,  .u64 a, .u64 b => some (.u64 ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b).toNat))
  | .bitXor, .u64 a, .u64 b => some (.u64 ((BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b).toNat))
  | .bitAnd, .u64 a, .u64 b => some (.u64 ((BitVec.ofNat 64 a &&& BitVec.ofNat 64 b).toNat))
  | .shl,    .u64 a, .u64 b =>
    if b < 64 then some (.u64 ((BitVec.ofNat 64 a <<< b).toNat)) else none
  | .shr,    .u64 a, .u64 b =>
    if b < 64 then some (.u64 ((BitVec.ofNat 64 a >>> b).toNat)) else none
  | .add, .i64 a, .i64 b => if i64InRange (a + b) then some (.i64 (a + b)) else none
  | .sub, .i64 a, .i64 b => if i64InRange (a - b) then some (.i64 (a - b)) else none
  | .mul, .i64 a, .i64 b => if i64InRange (a * b) then some (.i64 (a * b)) else none
  | .div, .i64 a, .i64 b =>
    if b == 0 || (a == -(2 ^ 63 : Int) && b == -1) then none else some (.i64 (a.tdiv b))
  | .mod, .i64 a, .i64 b =>
    if b == 0 then none else some (.i64 (a.tmod b))
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if b == 0 then none else some (.int (a.tdiv b))
  | .mod, .int a, .int b => if b == 0 then none else some (.int (a.tmod b))
  | .add, .rat n1 d1, .rat n2 d2 =>
    match toCanonRat? n1 d1, toCanonRat? n2 d2 with
    | some r1, some r2 => let r := CanonRat.add r1 r2; some (.rat r.num r.den)
    | _, _ => none
  | .sub, .rat n1 d1, .rat n2 d2 =>
    match toCanonRat? n1 d1, toCanonRat? n2 d2 with
    | some r1, some r2 => let r := CanonRat.sub r1 r2; some (.rat r.num r.den)
    | _, _ => none
  | .mul, .rat n1 d1, .rat n2 d2 =>
    match toCanonRat? n1 d1, toCanonRat? n2 d2 with
    | some r1, some r2 => let r := CanonRat.mul r1 r2; some (.rat r.num r.den)
    | _, _ => none
  | .div, .rat n1 d1, .rat n2 d2 =>
    match toCanonRat? n1 d1, toCanonRat? n2 d2 with
    | some r1, some r2 =>
      match CanonRat.div r1 r2 with
      | .ok r => some (.rat r.num r.den)
      | .error _ => none
    | _, _ => none
  | _, _, _ => none

def evalUnOp (op : CanonV4UnOp) (v : CanonV4Val) : Option CanonV4Val :=
  match op, v with
  | .not,    .bool b => some (.bool (!b))
  | .neg,    .i64 z  => if i64InRange (-z) then some (.i64 (-z)) else none
  | .neg,    .int z  => some (.int (-z))
  | .neg,    .rat n d =>
    match toCanonRat? n d with
    | some r => let rn := CanonRat.neg r; some (.rat rn.num rn.den)
    | none => none
  | .bitNot, .u64 u  => some (.u64 ((~~~(BitVec.ofNat 64 u)).toNat))
  | _, _ => none

def evalBuiltinCall (fnm : String) (args : List CanonV4Val) : Option CanonV4Val :=
  match fnm, args with
  | "len",  [.seq xs] => some (.u64 xs.length)
  | "min",  [.u64 a, .u64 b] => some (.u64 (Nat.min a b))
  | "max",  [.u64 a, .u64 b] => some (.u64 (Nat.max a b))
  | "ok",   [v] => some (.ok v)
  | "Ok",   [v] => some (.ok v)
  | "err",  [e] => some (.err e)
  | "Err",  [e] => some (.err e)
  | "some", [v] => some (.someV v)
  | "Some", [v] => some (.someV v)
  | "none", []  => some .noneV
  | "None", []  => some .noneV
  | _, _ => none

/-- Pure, total, declarative expression evaluator parameterized by `fuel`.
    Zero imperative statement execution; division by zero, non-canonical rationals,
    type mismatches, and overflow return `none`. -/
def evalV4Expr (fuel : Nat) (oldEnv curEnv nextEnv : CanonV4Env) (e : CanonV4Expr) :
    Option CanonV4Val :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match e with
    | .unitLit => some .unit
    | .boolLit b => some (.bool b)
    | .u64Lit v => if u64InRange v then some (.u64 v) else none
    | .i64Lit v => if i64InRange v then some (.i64 v) else none
    | .ratLit num den =>
      match CanonRat.mkChecked num den with
      | .ok r => some (.rat r.num r.den)
      | .error _ => none
    | .strLit s => some (.str s)
    | .var nm => envLookup curEnv nm
    | .old nm => envLookup oldEnv nm
    | .next nm => envLookup nextEnv nm
    | .field base fnm =>
      match base with
      | .var nm =>
        match envLookup curEnv (nm ++ "." ++ fnm) with
        | some v => some v
        | none =>
          match evalV4Expr f oldEnv curEnv nextEnv base with
          | some (.seq xs) => if fnm == "len" then some (.u64 xs.length) else none
          | _ => none
      | .old nm => envLookup oldEnv (nm ++ "." ++ fnm)
      | .next nm => envLookup nextEnv (nm ++ "." ++ fnm)
      | _ =>
        match evalV4Expr f oldEnv curEnv nextEnv base with
        | some (.seq xs) => if fnm == "len" then some (.u64 xs.length) else none
        | _ => none
    | .index base idx =>
      match evalV4Expr f oldEnv curEnv nextEnv base, evalV4Expr f oldEnv curEnv nextEnv idx with
      | some (.seq xs), some (.u64 i) => xs[i]?
      | _, _ => none
    | .call fnm args =>
      match args.mapM (evalV4Expr f oldEnv curEnv nextEnv) with
      | some vs => evalBuiltinCall fnm vs
      | none => none
    | .unOp op arg =>
      match evalV4Expr f oldEnv curEnv nextEnv arg with
      | some v => evalUnOp op v
      | none => none
    | .binOp op lhs rhs =>
      match evalV4Expr f oldEnv curEnv nextEnv lhs, evalV4Expr f oldEnv curEnv nextEnv rhs with
      | some lv, some rv => evalBinOp op lv rv
      | _, _ => none
    | .letE nm val body =>
      match evalV4Expr f oldEnv curEnv nextEnv val with
      | some v => evalV4Expr f oldEnv (envBind curEnv nm v) nextEnv body
      | none => none
    | .ifE cond t el =>
      match evalV4Expr f oldEnv curEnv nextEnv cond with
      | some (.bool true)  => evalV4Expr f oldEnv curEnv nextEnv t
      | some (.bool false) => evalV4Expr f oldEnv curEnv nextEnv el
      | _ => none
    | .matchE scrut arms =>
      match evalV4Expr f oldEnv curEnv nextEnv scrut with
      | some (.ok v) =>
        match arms.find? (fun (c, _, _) => c == "Ok") with
        | some (_, [b], body) => evalV4Expr f oldEnv (envBind curEnv b v) nextEnv body
        | some (_, [], body) => evalV4Expr f oldEnv curEnv nextEnv body
        | _ => none
      | some (.err e) =>
        match arms.find? (fun (c, _, _) => c == "Err") with
        | some (_, [b], body) => evalV4Expr f oldEnv (envBind curEnv b e) nextEnv body
        | some (_, [], body) => evalV4Expr f oldEnv curEnv nextEnv body
        | _ => none
      | some (.someV v) =>
        match arms.find? (fun (c, _, _) => c == "Some") with
        | some (_, [b], body) => evalV4Expr f oldEnv (envBind curEnv b v) nextEnv body
        | some (_, [], body) => evalV4Expr f oldEnv curEnv nextEnv body
        | _ => none
      | some .noneV =>
        match arms.find? (fun (c, _, _) => c == "None") with
        | some (_, [], body) => evalV4Expr f oldEnv curEnv nextEnv body
        | _ => none
      | _ => none
    | .quant kind vnm lo hi body =>
      match evalV4Expr f oldEnv curEnv nextEnv lo, evalV4Expr f oldEnv curEnv nextEnv hi with
      | some (.u64 loN), some (.u64 hiN) =>
        if hiN < loN || hiN - loN > CANON_V4_MAX_LIST_LEN then none
        else
          let idxs := (List.range (hiN - loN)).map (fun k => loN + k)
          match kind with
          | .forallQ =>
            (idxs.foldlM (fun (acc : Bool) i =>
              if !acc then some false
              else
                match evalV4Expr f oldEnv (envBind curEnv vnm (.u64 i)) nextEnv body with
                | some (.bool b) => some b
                | _ => none) true).map CanonV4Val.bool
          | .existsQ =>
            (idxs.foldlM (fun (acc : Bool) i =>
              if acc then some true
              else
                match evalV4Expr f oldEnv (envBind curEnv vnm (.u64 i)) nextEnv body with
                | some (.bool b) => some b
                | _ => none) false).map CanonV4Val.bool
          | .sumQ =>
            (idxs.foldlM (fun acc i =>
              match evalV4Expr f oldEnv (envBind curEnv vnm (.u64 i)) nextEnv body with
              | some (.u64 v) => if u64InRange (acc + v) then some (acc + v) else none
              | _ => none) 0).map CanonV4Val.u64
          | .countQ =>
            (idxs.foldlM (fun acc i =>
              match evalV4Expr f oldEnv (envBind curEnv vnm (.u64 i)) nextEnv body with
              | some (.bool true)  => some (acc + 1)
              | some (.bool false) => some acc
              | _ => none) 0).map CanonV4Val.u64
      | _, _ => none

/-- Boolean proposition semantics of a pure Canonical v4 expression. -/
def evalV4Prop (oldEnv curEnv nextEnv : CanonV4Env) (e : CanonV4Expr) : Prop :=
  evalV4Expr CANON_V4_EVAL_FUEL oldEnv curEnv nextEnv e = some (.bool true)

/-! ============================================================================
    7. Denotational Projection to `WrelaCore.Core.RelationalContract`
    ============================================================================ -/

def bindParams (params : List CanonV4Param) (vals : List CanonV4Val) : Option CanonV4Env :=
  if params.length != vals.length then none
  else some (params.zip vals |>.map (fun (p, v) => (p.name, v)))

def evalEffectCalls (oldEnv curEnv nextEnv : CanonV4Env)
    (calls : List CanonV4EffectCall) : Option (List (String × List CanonV4Val)) :=
  let rec go : List CanonV4EffectCall → Option (List (String × List CanonV4Val))
    | [] => some []
    | c :: tl => do
      let rec evalArgs : List CanonV4Expr → Option (List CanonV4Val)
        | [] => some []
        | a :: rest => do
          let v ← evalV4Expr CANON_V4_EVAL_FUEL oldEnv curEnv nextEnv a
          let vs ← evalArgs rest
          some (v :: vs)
      let vs ← evalArgs c.args
      let restEffs ← go tl
      some ((c.name, vs) :: restEffs)
  go calls

/-- Explicit mapping from `compose` child aliases to resolved child behaviors. -/
abbrev CanonV4ChildMap := List (String × CanonV4Behavior)

/-- Look up a resolved `.transition` child behavior by alias in `childMap`. -/
def lookupChildBehavior (childMap : CanonV4ChildMap) (aliasName : String) :
    Option CanonV4Transition :=
  match childMap.find? (fun p => p.1 == aliasName) with
  | some (_, .transition t) => some t
  | _ => none

/-- Standalone denotational projection of a single `CanonV4Transition` to `TransitionContract`.
    Enforces fail-closed `conserve` (`∃ v, eval pre = some v ∧ eval post = some v`). -/
def transitionContractOf (t : CanonV4Transition) :
    TransitionContract CanonV4Env (String × List CanonV4Val) CanonV4Val CanonV4Val (String × List CanonV4Val) where
  init := fun s =>
    s.length = t.states.length ∧
    ∀ sf ∈ t.states, ∃ v, evalV4Expr CANON_V4_EVAL_FUEL [] [] [] sf.initExpr = some v ∧
      envLookup s sf.name = some v
  inv := fun s =>
    ∀ invE ∈ t.invariants, evalV4Prop s s s invE
  dom := fun s inp =>
    ∃ h ∈ t.handlers, h.name = inp.1 ∧
      ∃ pEnv, bindParams h.params inp.2 = some pEnv ∧
        evalV4Prop s (pEnv ++ s) s h.dom
  accept := fun s inp =>
    ∃ h ∈ t.handlers, h.name = inp.1 ∧
      ∃ pEnv, bindParams h.params inp.2 = some pEnv ∧
        evalV4Prop s (pEnv ++ s) s h.accept
  step := fun s inp s' out effs =>
    ∃ h ∈ t.handlers, h.name = inp.1 ∧
      ∃ pEnv, bindParams h.params inp.2 = some pEnv ∧
        (∀ sf ∈ t.states, sf.name ∉ h.changes → envLookup s' sf.name = envLookup s sf.name) ∧
        match out with
        | .ok v =>
          evalV4Prop s (pEnv ++ s) s h.accept ∧
          evalEffectCalls s (envBind (pEnv ++ s) "result" v) s' h.emits = some effs ∧
          evalV4Prop s (envBind (pEnv ++ s) "result" v) s' h.ensure ∧
          (∀ c ∈ t.conserves,
            ∃ cv, evalV4Expr CANON_V4_EVAL_FUEL s s s c = some cv ∧
                  evalV4Expr CANON_V4_EVAL_FUEL s' s' s' c = some cv)
        | .reject _ =>
          ¬ evalV4Prop s (pEnv ++ s) s h.accept ∧ s' = s ∧ effs = []

/-- Project a single child's local `CanonV4Env` out of a flattened composed `CanonV4Env`
    keyed by `aliasName ++ "." ++ sf.name`. -/
def composeProjectChildEnv (aliasName : String) (t : CanonV4Transition) (s : CanonV4Env) :
    CanonV4Env :=
  t.states.filterMap (fun sf =>
    (envLookup s (aliasName ++ "." ++ sf.name)).map (fun v => (sf.name, v)))

/-- Replace a single child's state fields in a flattened composed `CanonV4Env` while leaving
    all other children's fields untouched. -/
def composeUpdateChild (aliasName : String) (t : CanonV4Transition)
    (s : CanonV4Env) (childPost : CanonV4Env) : CanonV4Env :=
  let prefixStr := aliasName ++ "."
  let updated := t.states.filterMap (fun sf =>
    (envLookup childPost sf.name).map (fun v => (prefixStr ++ sf.name, v)))
  let others := s.filter (fun (k, _) => !(k.startsWith prefixStr))
  updated ++ others

/-- Collect the ordered flattened state field schema `(aliasName, sf)` across all children. -/
def composeAllStateFields (c : CanonV4Compose) (childMap : CanonV4ChildMap) :
    Option (List (String × CanonV4StateField)) :=
  c.children.foldlM (fun acc ch =>
    match lookupChildBehavior childMap ch.aliasName with
    | some t => some (acc ++ t.states.map (fun sf => (ch.aliasName, sf)))
    | none => none) []

/-- Collect the ordered flattened command dispatch table `(aliasName, t, h)` across all children. -/
def composeAllCommands (c : CanonV4Compose) (childMap : CanonV4ChildMap) :
    Option (List (String × CanonV4Transition × CanonV4Handler)) :=
  c.children.foldlM (fun acc ch =>
    match lookupChildBehavior childMap ch.aliasName with
    | some t => some (acc ++ t.handlers.map (fun h => (ch.aliasName, t, h)))
    | none => none) []

/-- Collect the ordered declared unrouted (visible) effects across all children for RV64 tag mapping. -/
def composeVisibleEffects (c : CanonV4Compose) (childMap : CanonV4ChildMap) :
    Option (List CanonV4EffectCall) :=
  c.children.foldlM (fun acc ch =>
    match lookupChildBehavior childMap ch.aliasName with
    | some t =>
      let effs := t.handlers.foldl (fun eAcc h =>
        eAcc ++ (h.emits.filter (fun ec =>
          !(c.routes.any (fun r => r.srcAlias == ch.aliasName && r.srcEff == ec.name)))).map
            (fun ec => { name := ch.aliasName ++ "." ++ ec.name, args := ec.args })) []
      some (acc ++ effs)
    | none => none) []

/-- Strict structural and routing well-formedness for a `CanonV4Compose` behavior under `childMap`:
    1. Non-empty child list with unique aliases.
    2. Every declared child `(alias, bid)` resolves in `childMap` to a `.transition t` with ≥ 1 handler.
    3. Every route `r ∈ c.routes` resolves a declared source child + emitted effect AND a declared
       destination child + handler.
    4. Routing is deterministic per `(srcAlias, srcEff)`.
    5. Routing is strictly acyclic (admits a strict topological rank order `rank src < rank dst`). -/
def composeWellFormed (c : CanonV4Compose) (childMap : CanonV4ChildMap) : Prop :=
  c.children.length > 0 ∧
  noDupStrings (c.children.map (·.aliasName)) = true ∧
  (∀ ch ∈ c.children, ∃ t, lookupChildBehavior childMap ch.aliasName = some t ∧ t.handlers.length > 0) ∧
  (∀ r ∈ c.routes,
    (∃ chS ∈ c.children, chS.aliasName = r.srcAlias) ∧
    (∃ chD ∈ c.children, chD.aliasName = r.dstAlias) ∧
    (∃ tS, lookupChildBehavior childMap r.srcAlias = some tS ∧
      ∃ hS ∈ tS.handlers, ∃ ec ∈ hS.emits, ec.name = r.srcEff) ∧
    (∃ tD, lookupChildBehavior childMap r.dstAlias = some tD ∧
      ∃ hD ∈ tD.handlers, hD.name = r.dstCmd)) ∧
  (∀ r1 ∈ c.routes, ∀ r2 ∈ c.routes,
    r1.srcAlias = r2.srcAlias → r1.srcEff = r2.srcEff → r1 = r2) ∧
  (∃ rank : String → Nat, ∀ r ∈ c.routes, rank r.srcAlias < rank r.dstAlias)

/-- Synchronous routed effect dispatch over `c.routes` with atomic rejection propagation.
    Unrouted effects are emitted in order as visible effects; any downstream rejection
    immediately terminates with `.reject e` and `[]` so the caller rolls back atomically. -/
inductive ComposeExecRoutes (c : CanonV4Compose) (childMap : CanonV4ChildMap) :
    Nat → CanonV4Env → List (String × String × List CanonV4Val) →
    CanonV4Env → Outcome Unit CanonV4Val → List (String × List CanonV4Val) → Prop where
  | done (fuel : Nat) (s : CanonV4Env) :
      ComposeExecRoutes c childMap fuel s [] s (.ok ()) []
  | unroutedOk {fuel : Nat} {s s' : CanonV4Env} {srcA effName : String}
      {effArgs : List CanonV4Val} {rest : List (String × String × List CanonV4Val)}
      {visTail : List (String × List CanonV4Val)} :
      (∀ r ∈ c.routes, ¬ (r.srcAlias = srcA ∧ r.srcEff = effName)) →
      ComposeExecRoutes c childMap fuel s rest s' (.ok ()) visTail →
      ComposeExecRoutes c childMap (fuel + 1) s ((srcA, effName, effArgs) :: rest)
        s' (.ok ()) ((srcA ++ "." ++ effName, effArgs) :: visTail)
  | unroutedReject {fuel : Nat} {s sDrop : CanonV4Env} {srcA effName : String}
      {effArgs : List CanonV4Val} {rest : List (String × String × List CanonV4Val)}
      {e : CanonV4Val} :
      (∀ r ∈ c.routes, ¬ (r.srcAlias = srcA ∧ r.srcEff = effName)) →
      ComposeExecRoutes c childMap fuel s rest sDrop (.reject e) [] →
      ComposeExecRoutes c childMap (fuel + 1) s ((srcA, effName, effArgs) :: rest)
        sDrop (.reject e) []
  | routedOk {fuel : Nat} {s s' : CanonV4Env} {srcA effName : String}
      {effArgs : List CanonV4Val} {rest : List (String × String × List CanonV4Val)}
      {r : CanonV4Route} {tDst : CanonV4Transition}
      {dstPost : CanonV4Env} {vDst : CanonV4Val} {dstEffs : List (String × List CanonV4Val)}
      {out : Outcome Unit CanonV4Val} {visEffs : List (String × List CanonV4Val)} :
      r ∈ c.routes →
      r.srcAlias = srcA →
      r.srcEff = effName →
      lookupChildBehavior childMap r.dstAlias = some tDst →
      (transitionContractOf tDst).dom (composeProjectChildEnv r.dstAlias tDst s) (r.dstCmd, effArgs) →
      (transitionContractOf tDst).step (composeProjectChildEnv r.dstAlias tDst s) (r.dstCmd, effArgs) dstPost (.ok vDst) dstEffs →
      (transitionContractOf tDst).inv dstPost →
      ComposeExecRoutes c childMap fuel (composeUpdateChild r.dstAlias tDst s dstPost)
        (dstEffs.map (fun (en, ea) => (r.dstAlias, en, ea)) ++ rest) s' out visEffs →
      ComposeExecRoutes c childMap (fuel + 1) s ((srcA, effName, effArgs) :: rest)
        s' out visEffs
  | routedReject {fuel : Nat} {s : CanonV4Env} {srcA effName : String}
      {effArgs : List CanonV4Val} {rest : List (String × String × List CanonV4Val)}
      {r : CanonV4Route} {tDst : CanonV4Transition} {e : CanonV4Val} :
      r ∈ c.routes →
      r.srcAlias = srcA →
      r.srcEff = effName →
      lookupChildBehavior childMap r.dstAlias = some tDst →
      (transitionContractOf tDst).dom (composeProjectChildEnv r.dstAlias tDst s) (r.dstCmd, effArgs) →
      (transitionContractOf tDst).step (composeProjectChildEnv r.dstAlias tDst s) (r.dstCmd, effArgs)
        (composeProjectChildEnv r.dstAlias tDst s) (.reject e) [] →
      ComposeExecRoutes c childMap (fuel + 1) s ((srcA, effName, effArgs) :: rest)
        s (.reject e) []

/-- Denotational projection of `CanonV4Compose` under resolved `childMap`.
    Fails closed (`False`) whenever `composeWellFormed c childMap` fails (e.g., empty children,
    unbound child in `childMap`, invalid route, or cyclic route). Enforces synchronous routed
    composition, atomic rollback on downstream rejection, and composed invariants on actual state! -/
def composeContractOf (c : CanonV4Compose) (childMap : CanonV4ChildMap) :
    TransitionContract CanonV4Env (String × List CanonV4Val) CanonV4Val CanonV4Val (String × List CanonV4Val) where
  init := fun s =>
    composeWellFormed c childMap ∧
    (∃ fields, composeAllStateFields c childMap = some fields ∧ s.length = fields.length) ∧
    (∀ ch ∈ c.children, ∀ t, lookupChildBehavior childMap ch.aliasName = some t →
      (transitionContractOf t).init (composeProjectChildEnv ch.aliasName t s)) ∧
    (∀ invE ∈ c.invariants, evalV4Prop s s s invE)
  inv := fun s =>
    composeWellFormed c childMap ∧
    (∀ ch ∈ c.children, ∀ t, lookupChildBehavior childMap ch.aliasName = some t →
      (transitionContractOf t).inv (composeProjectChildEnv ch.aliasName t s)) ∧
    (∀ invE ∈ c.invariants, evalV4Prop s s s invE)
  dom := fun s inp =>
    composeWellFormed c childMap ∧
    ∃ ch ∈ c.children, ∃ t, lookupChildBehavior childMap ch.aliasName = some t ∧
      ∃ h ∈ t.handlers, inp.1 = ch.aliasName ++ "." ++ h.name ∧
        (transitionContractOf t).dom (composeProjectChildEnv ch.aliasName t s) (h.name, inp.2)
  accept := fun s inp =>
    composeWellFormed c childMap ∧
    ∃ ch ∈ c.children, ∃ t, lookupChildBehavior childMap ch.aliasName = some t ∧
      ∃ h ∈ t.handlers, inp.1 = ch.aliasName ++ "." ++ h.name ∧
        let srcPre := composeProjectChildEnv ch.aliasName t s
        (transitionContractOf t).accept srcPre (h.name, inp.2) ∧
        (∃ srcPost v srcEffs s' effs,
          (transitionContractOf t).step srcPre (h.name, inp.2) srcPost (.ok v) srcEffs ∧
          (transitionContractOf t).inv srcPost ∧
          ComposeExecRoutes c childMap CANON_V4_EVAL_FUEL
            (composeUpdateChild ch.aliasName t s srcPost)
            (srcEffs.map (fun (en, ea) => (ch.aliasName, en, ea)))
            s' (.ok ()) effs ∧
          (∀ invE ∈ c.invariants, evalV4Prop s s' s' invE))
  step := fun s inp s' out effs =>
    composeWellFormed c childMap ∧
    ∃ ch ∈ c.children, ∃ t, lookupChildBehavior childMap ch.aliasName = some t ∧
      ∃ h ∈ t.handlers, inp.1 = ch.aliasName ++ "." ++ h.name ∧
        let srcPre := composeProjectChildEnv ch.aliasName t s
        -- Case 1: entry child rejects -> state unchanged, zero effects
        ((∃ e, (transitionContractOf t).step srcPre (h.name, inp.2) srcPre (.reject e) [] ∧
            s' = s ∧ out = .reject e ∧ effs = []) ∨
         -- Case 2: entry child accepts, synchronous routed chain accepts, composed invariants hold
         (∃ srcPost v srcEffs,
            (transitionContractOf t).step srcPre (h.name, inp.2) srcPost (.ok v) srcEffs ∧
            (transitionContractOf t).inv srcPost ∧
            ComposeExecRoutes c childMap CANON_V4_EVAL_FUEL
              (composeUpdateChild ch.aliasName t s srcPost)
              (srcEffs.map (fun (en, ea) => (ch.aliasName, en, ea)))
              s' (.ok ()) effs ∧
            out = .ok v ∧
            (∀ invE ∈ c.invariants, evalV4Prop s s' s' invE)) ∨
         -- Case 3: entry child accepts, downstream routed child rejects -> ATOMIC ROLLBACK
         (∃ srcPost v srcEffs sDrop e,
            (transitionContractOf t).step srcPre (h.name, inp.2) srcPost (.ok v) srcEffs ∧
            ComposeExecRoutes c childMap CANON_V4_EVAL_FUEL
              (composeUpdateChild ch.aliasName t s srcPost)
              (srcEffs.map (fun (en, ea) => (ch.aliasName, en, ea)))
              sDrop (.reject e) [] ∧
            s' = s ∧ out = .reject e ∧ effs = []))

/-- Denotational projection from `CanonV4Behavior` to `RelationalContract.TransitionContract`.
    For `.compose c`, requires explicit resolved `childMap` (failing closed when unbound). -/
def toTransitionContract (beh : CanonV4Behavior) (childMap : CanonV4ChildMap := []) :
    TransitionContract CanonV4Env (String × List CanonV4Val) CanonV4Val CanonV4Val (String × List CanonV4Val) :=
  match beh with
  | .pure p =>
    { init   := fun s => s = []
      inv    := fun s => s = []
      dom    := fun _ inp =>
        inp.1 = p.name ∧
        ∃ pEnv, bindParams p.params inp.2 = some pEnv ∧ evalV4Prop [] pEnv [] p.dom
      accept := fun _ inp =>
        inp.1 = p.name ∧
        ∃ pEnv, bindParams p.params inp.2 = some pEnv ∧ evalV4Prop [] pEnv [] p.accept
      step   := fun s inp s' out effs =>
        s' = s ∧ effs = [] ∧ inp.1 = p.name ∧
        ∃ pEnv, bindParams p.params inp.2 = some pEnv ∧
          match out with
          | .ok v =>
            evalV4Prop [] pEnv [] p.accept ∧
            evalV4Prop [] (envBind pEnv "result" v) [] p.ensure
          | .reject _ => ¬ evalV4Prop [] pEnv [] p.accept }
  | .transition t => transitionContractOf t
  | .birel b =>
    { init   := fun s => s = []
      inv    := fun s => s = []
      dom    := fun _ inp =>
        (inp.1 = "fwd" ∧ ∃ a, inp.2 = [a] ∧ evalV4Prop [] [(b.aName, a)] [] b.domFwd) ∨
        (inp.1 = "inv" ∧ ∃ y, inp.2 = [y] ∧ evalV4Prop [] [(b.bName, y)] [] b.domInv)
      accept := fun _ inp =>
        (inp.1 = "fwd" ∧ ∃ a, inp.2 = [a] ∧ evalV4Prop [] [(b.aName, a)] [] b.domFwd) ∨
        (inp.1 = "inv" ∧ ∃ y, inp.2 = [y] ∧ evalV4Prop [] [(b.bName, y)] [] b.domInv)
      step   := fun s inp s' out effs =>
        s' = s ∧ effs = [] ∧
        match out with
        | .ok v =>
          (inp.1 = "fwd" ∧ ∃ a, inp.2 = [a] ∧
            evalV4Prop [] [(b.aName, a)] [] b.domFwd ∧
            evalV4Prop [] [(b.bName, v)] [] b.domInv ∧
            evalV4Prop [] [(b.bName, v)] [] b.canonB ∧
            evalV4Prop [] [(b.aName, a), (b.bName, v)] [] b.rel) ∨
          (inp.1 = "inv" ∧ ∃ y, inp.2 = [y] ∧
            evalV4Prop [] [(b.bName, y)] [] b.domInv ∧
            evalV4Prop [] [(b.aName, v)] [] b.domFwd ∧
            evalV4Prop [] [(b.aName, v)] [] b.canonA ∧
            evalV4Prop [] [(b.aName, v), (b.bName, y)] [] b.rel)
        | .reject _ =>
          (inp.1 = "fwd" ∧ ∃ a, inp.2 = [a] ∧ ¬ evalV4Prop [] [(b.aName, a)] [] b.domFwd) ∨
          (inp.1 = "inv" ∧ ∃ y, inp.2 = [y] ∧ ¬ evalV4Prop [] [(b.bName, y)] [] b.domInv) }
  | .compose c => composeContractOf c childMap

/-- Direct denotational projection from `CanonV4BiRel` to `RelationalContract.BiRelContract`. -/
def toBiRelContract (b : CanonV4BiRel)
    (encode : CanonV4Val → Outcome CanonV4Val CanonV4Val)
    (decode : CanonV4Val → Outcome CanonV4Val CanonV4Val) :
    BiRelContract CanonV4Val CanonV4Val CanonV4Val CanonV4Val where
  rel    := fun a y => evalV4Prop [] [(b.aName, a), (b.bName, y)] [] b.rel
  domFwd := fun a => evalV4Prop [] [(b.aName, a)] [] b.domFwd
  domInv := fun y => evalV4Prop [] [(b.bName, y)] [] b.domInv
  canonA := fun a => evalV4Prop [] [(b.aName, a)] [] b.canonA
  canonB := fun y => evalV4Prop [] [(b.bName, y)] [] b.canonB
  encode := encode
  decode := decode

/-! ============================================================================
    8. Concrete RV64 Constitutional Obligations (`RelocatableFrame`-Parameterized)
    ============================================================================ -/

/-- Lift an RV64 `Word` into a `CanonV4Val.u64`. -/
def wordToV4Val (w : Word) : CanonV4Val := .u64 w.toNat

/-- Decode a flat RV64 state word vector into a `CanonV4Env` aligned with `states`. -/
def wordsToStateEnv (states : List CanonV4StateField) (ws : List Word) : CanonV4Env :=
  (states.zip ws).map (fun (sf, w) => (sf.name, wordToV4Val w))

/-- Decode a flat RV64 composed state word vector into a `CanonV4Env` keyed by `alias.field`. -/
def composeWordsToEnv (fields : List (String × CanonV4StateField)) (ws : List Word) : CanonV4Env :=
  (fields.zip ws).map (fun ((al, sf), w) => (al ++ "." ++ sf.name, wordToV4Val w))

/-- Project a single RV64 `EffectRecord` against a handler's declared `emits` list:
    `eff.tag.toNat` indexes into `emits`; undeclared tags or arity > 3 return `none` (fail-closed!). -/
def rv64EffectToV4? (emits : List CanonV4EffectCall) (eff : EffectRecord) :
    Option (String × List CanonV4Val) :=
  match emits[eff.tag.toNat]? with
  | none => none
  | some ec =>
    if ec.args.length ≤ 3 then
      some (ec.name, ([eff.arg0, eff.arg1, eff.arg2].take ec.args.length).map wordToV4Val)
    else
      none

/-- Project a list of RV64 `EffectRecord`s against a handler's declared `emits` list (fail-closed). -/
def rv64EffectsToV4? (emits : List CanonV4EffectCall) (effs : List EffectRecord) :
    Option (List (String × List CanonV4Val)) :=
  effs.mapM (rv64EffectToV4? emits)

/-- RV64 scalar parameter types representable in a single 64-bit register word. -/
def isRv64ScalarParamType : CanonV4Type → Bool
  | .unit | .bool | .u8 | .u64 | .i64 => true
  | .bitVec w => w ≤ 64
  | _ => false

/-- RV64 pure parameter types representable in the flat RV64 pure ABI (`x11..x15` + `inp.arrays`). -/
def isRv64PureParamType : CanonV4Type → Bool
  | .unit | .bool | .u8 | .u64 | .i64 => true
  | .bitVec w => w ≤ 64
  | .seq elem _ _ => isRv64ScalarParamType elem
  | _ => false

/-- Extract Canonical v4 argument values from a `PureInput` aligned with `params`:
    `Seq` parameters consume the next array from `inp.arrays` (checking `[minLen, maxLen]`),
    while scalar parameters consume the next word from `inp.scalars`. -/
def pureInputToV4Args : List CanonV4Param → List (List Word) → List Word → Option (List CanonV4Val)
  | [], [], [] => some []
  | p :: ps, arrs, scals =>
    match p.ty with
    | .seq _ mn mx =>
      match arrs with
      | a :: arrs' =>
        if mn ≤ a.length && a.length ≤ mx then
          (pureInputToV4Args ps arrs' scals).map (fun rest => .seq (a.map wordToV4Val) :: rest)
        else none
      | [] => none
    | _ =>
      match scals with
      | w :: scals' =>
        (pureInputToV4Args ps arrs scals').map (fun rest => wordToV4Val w :: rest)
      | [] => none
  | _, _, _ => none

/-- Single-call RV64 execution predicate for a `birel` binary (`dirWord = 0` for fwd, `1` for inv). -/
def rv64BiRelExecutes (frame : RelocatableFrame) (words : List InstWord) (bound : CostBound)
    (dirWord argWord : Word)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst)
    (out : Outcome CanonV4Val CanonV4Val) : Prop :=
  let inp : PureInput := { arrays := [], scalars := [dirWord, argWord] }
  ∃ steps s',
    stepN steps (initPureStateAtFrame frame words inp entropyTape seedOpstTape) = some s' ∧
    s'.pc = frame.haltAddr ∧
    s'.cost.le (bound.eval 1) ∧
    out = (if s'.getReg .x11 == 0#64 then .ok (wordToV4Val (s'.getReg .x10))
           else .reject (wordToV4Val (s'.getReg .x10)))

/-- Concrete RV64 constitutional total-correctness obligation for a Canonical v4 behavior,
    parameterized cleanly over `RelocatableFrame` (ready for `PX-20` `TargetMachine`) and
    explicit `childMap` for `.compose`.
    Universally quantified over ALL valid inputs AND ALL Zkr hardware entropy tapes
    (`entropyTape`, `seedOpstTape`). Strictly independent of `CanonV4Deploy`! -/
def TotalCorrectV4Rv64 (frame : RelocatableFrame) (beh : CanonV4Behavior)
    (words : List InstWord) (bound : CostBound)
    (childMap : CanonV4ChildMap := []) : Prop :=
  bound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  match beh with
  | .pure p =>
    p.params.length ≤ 5 ∧
    (∀ param ∈ p.params, isRv64PureParamType param.ty = true) ∧
    ∀ (inp : PureInput) (argVals : List CanonV4Val)
      (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      pureInputToV4Args p.params inp.arrays inp.scalars = some argVals →
      (toTransitionContract (.pure p)).dom [] (p.name, argVals) →
      (inp.arrays.map List.length).sum ≤ frame.maxArrayLen →
      ∃ steps s',
        stepN steps (initPureStateAtFrame frame words inp entropyTape seedOpstTape) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize inp.arrays)) ∧
        let out : Outcome CanonV4Val CanonV4Val :=
          if s'.getReg .x11 == 0#64 then .ok (wordToV4Val (s'.getReg .x10))
          else .reject (wordToV4Val (s'.getReg .x10))
        (toTransitionContract (.pure p)).step [] (p.name, argVals) [] out []
  | .transition t =>
    t.handlers.length > 0 ∧
    t.states.length ≤ frame.maxArrayLen ∧
    (∀ h ∈ t.handlers,
      h.params.length ≤ 3 ∧
      (∀ param ∈ h.params, isRv64ScalarParamType param.ty = true) ∧
      (∀ ec ∈ h.emits, ec.args.length ≤ 3)) ∧
    ∀ (st : List Word) (hIdx : Nat) (hh : hIdx < t.handlers.length)
      (a0 a1 a2 : Word)
      (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      let h := t.handlers[hIdx]'hh
      let sEnv := wordsToStateEnv t.states st
      let args := ([a0, a1, a2].take h.params.length).map wordToV4Val
      st.length = t.states.length →
      (toTransitionContract (.transition t)).inv sEnv →
      (toTransitionContract (.transition t)).dom sEnv (h.name, args) →
      ∃ steps s' effs,
        stepN steps (initMachineStateAtFrame frame words st (BitVec.ofNat 64 hIdx) a0 a1 a2
          entropyTape seedOpstTape) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval t.states.length) ∧
        (s'.getReg .x12).toNat ≤ CANON_V4_MAX_EFFECTS_PER_STEP ∧
        let postWords := readOutWordsAt frame.outBase s'.mem t.states.length
        let sEnv' := wordsToStateEnv t.states postWords
        let out : Outcome CanonV4Val CanonV4Val :=
          if s'.getReg .x10 == 0#64 then .ok (wordToV4Val (s'.getReg .x11))
          else .reject (wordToV4Val (s'.getReg .x11))
        rv64EffectsToV4? h.emits (readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat) = some effs ∧
        (toTransitionContract (.transition t)).inv sEnv' ∧
        (toTransitionContract (.transition t)).step sEnv (h.name, args) sEnv' out effs
  | .birel b =>
    isRv64ScalarParamType b.aTy = true ∧
    isRv64ScalarParamType b.bTy = true ∧
    -- Single-step forward & inverse soundness + bounded rejection outside domFwd/domInv
    (∀ (dirWord argWord : Word)
       (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      dirWord = 0#64 ∨ dirWord = 1#64 →
      let dirName := if dirWord == 0#64 then "fwd" else "inv"
      ∃ out,
        rv64BiRelExecutes frame words bound dirWord argWord entropyTape seedOpstTape out ∧
        (toTransitionContract (.birel b)).step [] (dirName, [wordToV4Val argWord]) [] out []) ∧
    -- Forward-then-inverse round-trip law on canonical domFwd across ALL entropy tapes
    (∀ (aWord bWord : Word)
       (e1 e2 : Nat → Word) (so1 so2 : Nat → SeedOpst),
      evalV4Prop [] [(b.aName, wordToV4Val aWord)] [] b.domFwd →
      evalV4Prop [] [(b.aName, wordToV4Val aWord)] [] b.canonA →
      rv64BiRelExecutes frame words bound 0#64 aWord e1 so1 (.ok (wordToV4Val bWord)) →
      rv64BiRelExecutes frame words bound 1#64 bWord e2 so2 (.ok (wordToV4Val aWord))) ∧
    -- Inverse-then-forward round-trip law on canonical domInv across ALL entropy tapes
    (∀ (bWord aWord : Word)
       (e1 e2 : Nat → Word) (so1 so2 : Nat → SeedOpst),
      evalV4Prop [] [(b.bName, wordToV4Val bWord)] [] b.domInv →
      evalV4Prop [] [(b.bName, wordToV4Val bWord)] [] b.canonB →
      rv64BiRelExecutes frame words bound 1#64 bWord e1 so1 (.ok (wordToV4Val aWord)) →
      rv64BiRelExecutes frame words bound 0#64 aWord e2 so2 (.ok (wordToV4Val bWord)))
  | .compose c =>
    composeWellFormed c childMap ∧
    ∃ allFields allCmds visDecls,
      composeAllStateFields c childMap = some allFields ∧
      composeAllCommands c childMap = some allCmds ∧
      composeVisibleEffects c childMap = some visDecls ∧
      allFields.length ≤ frame.maxArrayLen ∧
      allCmds.length > 0 ∧
      (∀ entry ∈ allCmds,
        entry.2.2.params.length ≤ 3 ∧
        (∀ param ∈ entry.2.2.params, isRv64ScalarParamType param.ty = true) ∧
        (∀ ec ∈ entry.2.2.emits, ec.args.length ≤ 3)) ∧
      ∀ (st : List Word) (cmdIdx : Nat) (hcmd : cmdIdx < allCmds.length)
        (a0 a1 a2 : Word)
        (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
        let entry := allCmds[cmdIdx]'hcmd
        let aliasName := entry.1
        let h := entry.2.2
        let sEnv := composeWordsToEnv allFields st
        let args := ([a0, a1, a2].take h.params.length).map wordToV4Val
        st.length = allFields.length →
        (toTransitionContract (.compose c) childMap).inv sEnv →
        (toTransitionContract (.compose c) childMap).dom sEnv (aliasName ++ "." ++ h.name, args) →
        ∃ steps s' effs,
          stepN steps (initMachineStateAtFrame frame words st (BitVec.ofNat 64 cmdIdx) a0 a1 a2
            entropyTape seedOpstTape) = some s' ∧
          s'.pc = frame.haltAddr ∧
          s'.cost.le (bound.eval allFields.length) ∧
          (s'.getReg .x12).toNat ≤ CANON_V4_MAX_EFFECTS_PER_STEP ∧
          let postWords := readOutWordsAt frame.outBase s'.mem allFields.length
          let sEnv' := composeWordsToEnv allFields postWords
          let out : Outcome CanonV4Val CanonV4Val :=
            if s'.getReg .x10 == 0#64 then .ok (wordToV4Val (s'.getReg .x11))
            else .reject (wordToV4Val (s'.getReg .x11))
          rv64EffectsToV4? visDecls (readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat) = some effs ∧
          (toTransitionContract (.compose c) childMap).inv sEnv' ∧
          (toTransitionContract (.compose c) childMap).step sEnv (aliasName ++ "." ++ h.name, args) sEnv' out effs

/-- Accepted RV64 deployment target profiles. -/
def RV64_ACCEPTED_TARGETS : List String :=
  ["rv64im", "rv64im_compact_v1", "rv64im_standard_v1", "rv64im_zbb", "rv64imv", "rv64ima_zkr"]

def isAcceptedRv64Target (target : String) : Bool :=
  RV64_ACCEPTED_TARGETS.contains target

/-- Fail-closed checker for deployment `extraConstraints` on RV64.
    Unknown constraint keys or unsatisfied values evaluate to `False`. -/
def SatisfiesExtraConstraint (dep : CanonV4Deploy) (words : List InstWord)
    (kv : String × String) : Prop :=
  match kv.1, kv.2 with
  | "audit_tier", "v4" => True
  | "isa_profile", v => v = dep.target ∧ isAcceptedRv64Target v = true
  | "no_seed", "true" => ∀ w ∈ words, isSeedWord w = false
  | "max_code_words", v => ∃ k : Nat, v = toString k ∧ words.length ≤ k
  | _, _ => False

/-- Verify that every handler's declared effect count fits within `dep.maxEffects`. -/
def behaviorFitsMaxEffects (beh : CanonV4Behavior) (maxEffects : Nat)
    (childMap : CanonV4ChildMap := []) : Prop :=
  match beh with
  | .pure _ => True
  | .birel _ => True
  | .transition t => ∀ h ∈ t.handlers, h.emits.length ≤ maxEffects
  | .compose c =>
    ∀ ch ∈ c.children, ∀ t, lookupChildBehavior childMap ch.aliasName = some t →
      ∀ h ∈ t.handlers, h.emits.length ≤ maxEffects

/-- Concrete RV64 deployment budget, target, memory-mode, effect-cap, and extra-constraint
    compliance obligation (`WithinBudgetV4Rv64`). Strictly binds EVERY field of `CanonV4Deploy`! -/
def WithinBudgetV4Rv64 (beh : CanonV4Behavior) (dep : CanonV4Deploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat) (childMap : CanonV4ChildMap := []) : Prop :=
  dep.checkerVersion = CANON_V4_CHECKER_VERSION ∧
  isAcceptedRv64Target dep.target = true ∧
  dep.memoryMode = .privateV1 ∧
  1 ≤ dep.stepBudget.linDen ∧
  bound.valid ∧
  words.length ≤ MAX_CODE_WORDS ∧
  4096 ≤ dep.maxMemBytes ∧
  dep.maxMemBytes ≤ 64 * 1024 * 1024 ∧
  words.length * 4 ≤ dep.maxMemBytes ∧
  dep.maxEffects ≤ CANON_V4_MAX_EFFECTS_PER_STEP ∧
  behaviorFitsMaxEffects beh dep.maxEffects childMap ∧
  (∀ n, minN ≤ n → n ≤ maxN → bound.totalSteps n ≤ dep.stepBudget.toAxisBound.eval n) ∧
  (∀ kv ∈ dep.extraConstraints, SatisfiesExtraConstraint dep words kv)

/-- Non-vacuity obligation for a Canonical v4 behavior (`NonVacuousV4`):
    requires an inhabited initial state and a reachable accepted witness (blocking vacuity).
    For `.compose c`, uses the resolved `childMap` (failing closed when unbound!). -/
def NonVacuousV4 (beh : CanonV4Behavior) (childMap : CanonV4ChildMap := []) : Prop :=
  match beh with
  | .birel b =>
    ∃ a y,
      evalV4Prop [] [(b.aName, a)] [] b.domFwd ∧
      evalV4Prop [] [(b.aName, a)] [] b.canonA ∧
      evalV4Prop [] [(b.bName, y)] [] b.domInv ∧
      evalV4Prop [] [(b.bName, y)] [] b.canonB ∧
      evalV4Prop [] [(b.aName, a), (b.bName, y)] [] b.rel
  | other =>
    NonVacuousContract (toTransitionContract other childMap)

/-! ============================================================================
    9. Proved Separation, Invariance & Soundness Theorems (Zero `sorry`)
    ============================================================================ -/

/-- Behavioral-Deployment Separation Theorem: changing the `CanonV4Deploy` block of a
    `CanonV4Bundle` leaves BOTH `TotalCorrectV4Rv64` and `NonVacuousV4` strictly identical! -/
theorem totalCorrectV4_deploy_invariant
    (frame : RelocatableFrame) (beh : CanonV4Behavior)
    (dep1 dep2 : Option CanonV4Deploy)
    (words : List InstWord) (bound : CostBound)
    (childMap : CanonV4ChildMap := []) :
    let b1 : CanonV4Bundle := { behavior := beh, deploy := dep1 }
    let b2 : CanonV4Bundle := { behavior := beh, deploy := dep2 }
    (TotalCorrectV4Rv64 frame b1.behavior words bound childMap ↔
     TotalCorrectV4Rv64 frame b2.behavior words bound childMap) ∧
    (NonVacuousV4 b1.behavior childMap ↔ NonVacuousV4 b2.behavior childMap) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Concrete witness proving `WithinBudgetV4Rv64` is strictly sensitive to deployment
    constraint changes (tightening/dropping step budget invalidates compliance). -/
theorem withinBudgetV4_sensitive_to_deploy_drop :
    ∃ (beh : CanonV4Behavior) (depLoose depTight : CanonV4Deploy)
      (words : List InstWord) (bound : CostBound),
      WithinBudgetV4Rv64 beh depLoose words bound 0 16 ∧
      ¬ WithinBudgetV4Rv64 beh depTight words bound 0 16 := by
  let beh : CanonV4Behavior := .pure
    { name   := "id_u64"
      params := [{ name := "x", ty := .u64 }]
      retTy  := .u64
      dom    := .boolLit true
      accept := .boolLit true
      ensure := .binOp .eq (.var "result") (.var "x")
      tie    := .any }
  let depLoose : CanonV4Deploy :=
    { checkerVersion   := CANON_V4_CHECKER_VERSION
      target           := "rv64im"
      stepBudget       := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }
      maxEffects       := 4
      maxMemBytes      := 4096
      memoryMode       := .privateV1
      extraConstraints := [] }
  let depTight : CanonV4Deploy :=
    { depLoose with
      stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 } }
  let words : List InstWord := [0x00000013#32]
  let bound : CostBound :=
    { alu    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }
      mem    := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
      branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
      mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }
  refine ⟨beh, depLoose, depTight, words, bound, ?_, ?_⟩
  · refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
            by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
    · intro n _ _
      simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
            CanonV4StepBudget.toAxisBound, ceilDiv, depLoose, bound]
      omega
    · intro kv hkv; cases hkv
  · intro hTight
    have h0 := hTight.2.2.2.2.2.2.2.2.2.2.2.1 0 (Nat.le_refl 0) (by decide)
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonV4StepBudget.toAxisBound, ceilDiv, depTight, bound] at h0

/-- Any deployment descriptor with `checkerVersion ≠ CANON_V4_CHECKER_VERSION` is
    unconditionally rejected by `WithinBudgetV4Rv64`. -/
theorem withinBudgetV4_rejects_bad_checker_version
    (beh : CanonV4Behavior) (dep : CanonV4Deploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat)
    (hBad : dep.checkerVersion ≠ CANON_V4_CHECKER_VERSION) :
    ¬ WithinBudgetV4Rv64 beh dep words bound minN maxN :=
  fun h => hBad h.1

/-- Tightening `maxEffects` below a transition handler's declared emissions FAILS `WithinBudgetV4Rv64`. -/
theorem withinBudgetV4_rejects_tight_maxEffects
    (t : CanonV4Transition) (h : CanonV4Handler) (hh : h ∈ t.handlers)
    (dep : CanonV4Deploy) (words : List InstWord) (bound : CostBound) (minN maxN : Nat)
    (hTight : dep.maxEffects < h.emits.length) :
    ¬ WithinBudgetV4Rv64 (.transition t) dep words bound minN maxN := by
  intro hOk
  have hFits := hOk.2.2.2.2.2.2.2.2.2.2.1 h hh
  omega

/-- An unsupported RV64 target (e.g., `"quantum"`) unconditionally FAILS `WithinBudgetV4Rv64`. -/
theorem withinBudgetV4_rejects_wrong_target
    (beh : CanonV4Behavior) (dep : CanonV4Deploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat)
    (hQuantum : dep.target = "quantum") :
    ¬ WithinBudgetV4Rv64 beh dep words bound minN maxN := by
  intro hOk
  have hTgt := hOk.2.1
  rw [hQuantum] at hTgt
  cases hTgt

/-- `memoryMode = .sharedRegionsV1` unconditionally FAILS `WithinBudgetV4Rv64` on RV64. -/
theorem withinBudgetV4_rejects_shared_memory_mode
    (beh : CanonV4Behavior) (dep : CanonV4Deploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat)
    (hShared : dep.memoryMode = .sharedRegionsV1) :
    ¬ WithinBudgetV4Rv64 beh dep words bound minN maxN := by
  intro hOk
  have hMm := hOk.2.2.1
  rw [hShared] at hMm
  cases hMm

/-- Any unknown or unsatisfied `extraConstraint` unconditionally FAILS `WithinBudgetV4Rv64`. -/
theorem withinBudgetV4_rejects_unsatisfied_extraConstraint
    (beh : CanonV4Behavior) (dep : CanonV4Deploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat)
    (hExtra : ("unknown_gate", "strict") ∈ dep.extraConstraints) :
    ¬ WithinBudgetV4Rv64 beh dep words bound minN maxN := by
  intro hOk
  exact hOk.2.2.2.2.2.2.2.2.2.2.2.2 ("unknown_gate", "strict") hExtra

/-! ### Negative & Positive Semantic Soundness Theorems (Blocking #1–#5 + Polish #9–#10) -/

/-- Blocking #2: Type-mismatched equality/inequality (`1 != true`) returns `none` and NEVER
    evaluates to `True`! -/
theorem evalV4Expr_ne_type_mismatch_fails :
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.binOp .ne (.u64Lit 1) (.boolLit true)) = none ∧
    ¬ evalV4Prop [] [] [] (.binOp .ne (.u64Lit 1) (.boolLit true)) := by
  constructor
  · rfl
  · intro h
    unfold evalV4Prop at h
    cases h

/-- Blocking #2: Non-canonical rational literals (`2/4`, `0/2`, `1/0`) fail closed to `none`,
    while exact rational arithmetic & comparisons normalize cleanly via `CanonRat`. -/
theorem evalV4Expr_rat_strict_and_exact :
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.ratLit 2 4) = none ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.ratLit 0 2) = none ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.ratLit 1 0) = none ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.binOp .add (.ratLit 1 2) (.ratLit 1 6)) = some (.rat 2 3) ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.binOp .div (.ratLit 1 2) (.ratLit 0 1)) = none ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.binOp .lt (.ratLit (-3) 4) (.ratLit 1 2)) = some (.bool true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Polish #9: `Option` (`Some`/`None`) constructor and `matchE` evaluation matching
    `fixture_v4_expr_showcase`. -/
theorem evalV4Expr_option_match_showcase :
    let matchE := CanonV4Expr.matchE (.var "result")
      [ ("Some", ["r"], .binOp .eq (.var "r") (.ratLit (-3) 4)),
        ("None", [], .boolLit false) ]
    evalV4Expr CANON_V4_EVAL_FUEL [] [("result", .someV (.rat (-3) 4))] [] matchE = some (.bool true) ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [("result", .noneV)] [] matchE = some (.bool false) ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.call "Some" [.ratLit (-3) 4]) = some (.someV (.rat (-3) 4)) ∧
    evalV4Expr CANON_V4_EVAL_FUEL [] [] [] (.call "None" []) = some .noneV := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Blocking #3: A failing `conserve (1 / 0)` clause NEVER satisfies conservation (`none ≠ none`!)
    and blocks any `.ok` transition step! -/
theorem conserve_div_by_zero_fails (s s' : CanonV4Env) :
    let c := CanonV4Expr.binOp .div (.u64Lit 1) (.u64Lit 0)
    ¬ ∃ v, evalV4Expr CANON_V4_EVAL_FUEL s s s c = some v ∧
           evalV4Expr CANON_V4_EVAL_FUEL s' s' s' c = some v := by
  intro c
  rintro ⟨v, hEval, _⟩
  cases hEval

/-- Reference `v4_seats` transition behavior used for positive effect-projection and compose witnesses. -/
def witnessSeatsTransition : CanonV4Transition :=
  { name := "v4_seats"
    states :=
      [ { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 },
        { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 } ]
    handlers :=
      [ { name := "reserve"
          params := [{ name := "seat", ty := .u64 }]
          okTy := .u64
          errTy := .u64
          dom := .binOp .lt (.var "seat") (.var "capacity")
          accept := .binOp .lt (.var "taken") (.var "capacity")
          changes := ["taken"]
          emits := [{ name := "seat_reserved", args := [.var "seat"] }]
          ensure := .binOp .and
            (.binOp .eq (.var "result") (.var "seat"))
            (.binOp .eq (.next "taken") (.binOp .add (.old "taken") (.u64Lit 1))) } ]
    invariants := [.binOp .le (.var "taken") (.var "capacity")]
    conserves := [.var "capacity"]
    releases := [] }

/-- Reference `v4_ledger` transition behavior for composed-routing witnesses. -/
def witnessLedgerTransition : CanonV4Transition :=
  { name := "v4_ledger"
    states :=
      [ { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 } ]
    handlers :=
      [ { name := "charge"
          params := [{ name := "seat", ty := .u64 }]
          okTy := .u64
          errTy := .u64
          dom := .boolLit true
          accept := .binOp .ge (.var "balance") (.u64Lit 1)
          changes := ["balance"]
          emits := []
          ensure := .binOp .and
            (.binOp .eq (.var "result") (.var "seat"))
            (.binOp .eq (.next "balance") (.binOp .sub (.old "balance") (.u64Lit 1))) } ]
    invariants := [.boolLit true]
    conserves := []
    releases := [] }

/-- Blocking #4A: Positive theorem verifying a real RV64 `EffectRecord` with `tag = 0#64`
    projects cleanly to `("seat_reserved", [.u64 seat.toNat])` for `witnessSeatsTransition`
    (`fixture_v4_seats`), while an undeclared tag (`tag = 1#64`) fails closed to `none`. -/
theorem rv64EffectToV4_seats_witness (seat : Word) :
    let h := witnessSeatsTransition.handlers[0]'(by decide)
    rv64EffectToV4? h.emits { tag := 0#64, arg0 := seat, arg1 := 0#64, arg2 := 0#64 } =
      some ("seat_reserved", [.u64 seat.toNat]) ∧
    rv64EffectToV4? h.emits { tag := 1#64, arg0 := seat, arg1 := 0#64, arg2 := 0#64 } = none := by
  exact ⟨rfl, rfl⟩

/-- Blocking #4B: A 4-parameter transition handler unconditionally FAILS `TotalCorrectV4Rv64`
    (even with `words = []`!), blocking vacuous ABI arity overflow. -/
theorem totalCorrectV4_rejects_4param_handler (bound : CostBound) :
    let t4 : CanonV4Transition :=
      { name := "too_many_params"
        states := []
        handlers :=
          [ { name := "op"
              params :=
                [ { name := "a", ty := .u64 }, { name := "b", ty := .u64 },
                  { name := "c", ty := .u64 }, { name := "d", ty := .u64 } ]
              okTy := .u64, errTy := .u64
              dom := .boolLit true, accept := .boolLit true
              changes := [], emits := [], ensure := .boolLit true } ]
        invariants := [], conserves := [], releases := [] }
    ¬ TotalCorrectV4Rv64 standardFrame (.transition t4) [] bound := by
  intro t4 hTot
  have hArity := hTot.2.2.2.2.1 (t4.handlers[0]'(by decide)) (by simp [t4])
  have hLe : (4 : Nat) ≤ 3 := hArity.1
  omega

/-- Blocking #4B: A 6-parameter pure behavior unconditionally FAILS `TotalCorrectV4Rv64`! -/
theorem totalCorrectV4_rejects_6param_pure (bound : CostBound) :
    let p6 : CanonV4Pure :=
      { name := "too_many_pure_params"
        params :=
          [ { name := "a", ty := .u64 }, { name := "b", ty := .u64 },
            { name := "c", ty := .u64 }, { name := "d", ty := .u64 },
            { name := "e", ty := .u64 }, { name := "f", ty := .u64 } ]
        retTy := .u64, dom := .boolLit true, accept := .boolLit true
        ensure := .boolLit true, tie := .any }
    ¬ TotalCorrectV4Rv64 standardFrame (.pure p6) [] bound := by
  intro p6 hTot
  have hLe : (6 : Nat) ≤ 5 := hTot.2.2.1
  omega

/-- Reference `CostBound` permitting constant overhead up to 16 instructions per axis. -/
def unitBound : CostBound :=
  { alu    := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }
    mem    := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 } }

/-- Reference `CanonV4Compose` pairing `seats` and `ledger` via `seats.seat_reserved -> ledger.charge`. -/
def witnessComposePair : CanonV4Compose :=
  { name := "v4_compose_pair"
    children :=
      [ { aliasName := "seats",
          behaviorIdHex := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" },
        { aliasName := "ledger",
          behaviorIdHex := "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210" } ]
    routes :=
      [ { srcAlias := "seats", srcEff := "seat_reserved",
          dstAlias := "ledger", dstCmd := "charge" } ]
    invariants := [.binOp .le (.field (.var "seats") "taken") (.field (.var "seats") "capacity")] }

def witnessComposeChildMap : CanonV4ChildMap :=
  [ ("seats", .transition witnessSeatsTransition),
    ("ledger", .transition witnessLedgerTransition) ]

/-- Blocking #1 (unbound fail-closed): A 1-instruction `ret` binary (`[0x00008067#32]`)
    CANNOT satisfy `TotalCorrectV4Rv64 standardFrame (.compose witnessComposePair) [0x00008067#32] unitBound`
    when `childMap` is omitted/empty! -/
theorem ret_binary_fails_compose_unbound :
    ¬ TotalCorrectV4Rv64 standardFrame (.compose witnessComposePair) [0x00008067#32] unitBound := by
  intro hTot
  have hWf := hTot.2.2.1
  have hSeats := hWf.2.2.1
    { aliasName := "seats",
      behaviorIdHex := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" }
    (by simp [witnessComposePair])
  rcases hSeats with ⟨t, ht, _⟩
  cases ht

/-- Blocking #1 (bound non-vacuity): Even with `witnessComposeChildMap` binding every child
    and route cleanly, the 1-instruction `ret` binary (`[0x00008067#32]`) STILL CANNOT satisfy
    `TotalCorrectV4Rv64 standardFrame (.compose witnessComposePair) [0x00008067#32] unitBound witnessComposeChildMap`! -/
theorem ret_binary_fails_compose_bound :
    ¬ TotalCorrectV4Rv64 standardFrame (.compose witnessComposePair) [0x00008067#32] unitBound
        witnessComposeChildMap := by
  intro hTot
  rcases hTot.2.2 with ⟨hWf, allFields, allCmds, visDecls, hFields, hCmds, _, _, _, _, hExec⟩
  have hFieldsEq : allFields =
      [ ("seats", { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 }),
        ("seats", { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 }),
        ("ledger", { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 }) ] := by
    have hEval : composeAllStateFields witnessComposePair witnessComposeChildMap =
        some [ ("seats", { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 }),
               ("seats", { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 }),
               ("ledger", { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 }) ] := rfl
    rw [hEval] at hFields
    exact Option.some.inj hFields.symm
  have hCmdsEq : allCmds =
      [ ("seats", witnessSeatsTransition, witnessSeatsTransition.handlers[0]'(by decide)),
        ("ledger", witnessLedgerTransition, witnessLedgerTransition.handlers[0]'(by decide)) ] := by
    have hEval : composeAllCommands witnessComposePair witnessComposeChildMap =
        some [ ("seats", witnessSeatsTransition, witnessSeatsTransition.handlers[0]'(by decide)),
               ("ledger", witnessLedgerTransition, witnessLedgerTransition.handlers[0]'(by decide)) ] := rfl
    rw [hEval] at hCmds
    exact Option.some.inj hCmds.symm
  subst hFieldsEq
  subst hCmdsEq
  let st : List Word := [0#64, 64#64, 100#64]
  have hStLen : st.length = 3 := rfl
  have hInv : (toTransitionContract (.compose witnessComposePair) witnessComposeChildMap).inv
      (composeWordsToEnv
        [ ("seats", { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 }),
          ("seats", { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 }),
          ("ledger", { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 }) ]
        st) := by
    refine ⟨hWf, ?_, ?_⟩
    · intro ch hch t ht
      simp [witnessComposePair] at hch
      rcases hch with rfl | rfl
      · have : t = witnessSeatsTransition := Option.some.inj ht.symm
        subst this
        intro invE hinvE
        simp [witnessSeatsTransition] at hinvE
        subst hinvE
        rfl
      · have : t = witnessLedgerTransition := Option.some.inj ht.symm
        subst this
        intro invE hinvE
        simp [witnessLedgerTransition] at hinvE
        subst hinvE
        rfl
    · intro invE hinvE
      simp [witnessComposePair] at hinvE
      subst hinvE
      rfl
  have hDom : (toTransitionContract (.compose witnessComposePair) witnessComposeChildMap).dom
      (composeWordsToEnv
        [ ("seats", { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 }),
          ("seats", { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 }),
          ("ledger", { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 }) ]
        st)
      ("seats.reserve", [.u64 5]) := by
    refine ⟨hWf,
      { aliasName := "seats",
        behaviorIdHex := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" },
      by simp [witnessComposePair],
      witnessSeatsTransition, rfl,
      witnessSeatsTransition.handlers[0]'(by decide), by simp [witnessSeatsTransition], rfl,
      witnessSeatsTransition.handlers[0]'(by decide), by simp [witnessSeatsTransition], rfl,
      [("seat", .u64 5)], rfl, rfl⟩
  obtain ⟨steps, s', effs, hStepN, hPc, _, _, _, _, hStep⟩ :=
    hExec st 0 (by decide) 5#64 0#64 0#64 (fun _ => 0#64) (fun _ => .es16) hStLen hInv hDom
  let s0 := initMachineStateAtFrame standardFrame [0x00008067#32] st 0#64 5#64 0#64 0#64
    (fun _ => 0#64) (fun _ => .es16)
  have hs1 : step s0 = some
      (((s0.setReg .x0 (s0.pc + 4#64)).setPC
        ((s0.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }) :=
    step_JALR s0 .x0 .x1 0#12 (by decide) (by decide)
  let s1 := ((s0.setReg .x0 (s0.pc + 4#64)).setPC
    ((s0.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs1None : step s1 = none := by
    unfold step
    have hNone : s1.code s1.pc = none := by decide
    rw [hNone]
  have hs'Eq : s' = s1 := by
    cases steps with
    | zero =>
      simp [stepN] at hStepN
      subst hStepN
      have hne : standardFrame.codeBase ≠ standardFrame.haltAddr := by decide
      exact absurd hPc hne
    | succ k =>
      rw [stepN_cons k s0 s1 hs1] at hStepN
      cases k with
      | zero =>
        simp [stepN] at hStepN
        exact hStepN.symm
      | succ k' =>
        simp [stepN, hs1None] at hStepN
  subst hs'Eq
  -- For `ret`, `x10 = standardFrame.inBase ≠ 0`, so `out = .reject _`, AND `readOutWordsAt` reads `[0, 0, 0] ≠ [0, 64, 100]`!
  have hx10Ne : (s1.getReg .x10 == 0#64) = false := by decide
  simp only [hx10Ne, Bool.false_eq_true, ↓reduceIte] at hStep
  rcases hStep with ⟨_, ch, hch, t, ht, h, hh, hNm, hCases⟩
  -- Both Case 1 and Case 3 require `sEnv' = sEnv`, which fails because `postWords[1] = 0 ≠ 64`!
  have hRead1 : readDword s1.mem (standardFrame.outBase + BitVec.ofNat 64 (8 * 1)) = 0#64 := by decide
  have hCapPost : envLookup
      (composeWordsToEnv
        [ ("seats", { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 }),
          ("seats", { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 }),
          ("ledger", { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 }) ]
        (readOutWordsAt standardFrame.outBase s1.mem 3)) "seats.capacity" = some (.u64 0) := by
    simp [readOutWordsAt, List.range, List.range.loop, composeWordsToEnv, envLookup, wordToV4Val, hRead1]
  have hCapPre : envLookup
      (composeWordsToEnv
        [ ("seats", { durability := .durable, name := "taken", ty := .u64, initExpr := .u64Lit 0 }),
          ("seats", { durability := .durable, name := "capacity", ty := .u64, initExpr := .u64Lit 64 }),
          ("ledger", { durability := .durable, name := "balance", ty := .u64, initExpr := .u64Lit 100 }) ]
        st) "seats.capacity" = some (.u64 64) := rfl
  rcases hCases with ⟨_, _, hEqS, _, _⟩ | ⟨_, _, _, _, _, _, hOutEq, _⟩ | ⟨_, _, _, _, _, _, _, hEqS, _, _⟩
  · have hLook := congrArg (fun env => envLookup env "seats.capacity") hEqS
    dsimp only [List.length] at hLook
    rw [hCapPost, hCapPre] at hLook
    cases hLook
  · cases hOutEq
  · have hLook := congrArg (fun env => envLookup env "seats.capacity") hEqS
    dsimp only [List.length] at hLook
    rw [hCapPost, hCapPre] at hLook
    cases hLook

/-- Blocking #5: A non-round-tripping codec binary (`encode(2) = ok 0`, `decode(0) = ok 0`,
    implemented by `[addi x10, x0, 0; addi x11, x0, 0; ret]`) CANNOT satisfy
    `TotalCorrectV4Rv64 standardFrame (.birel ...)`, even when `rel` relates `(2, 0)` and `(0, 0)`! -/
theorem totalCorrectV4_birel_rejects_non_roundtrip :
    let b : CanonV4BiRel :=
      { name   := "parity_lossy"
        aName  := "a"
        aTy    := .u64
        bName  := "y"
        bTy    := .u64
        domFwd := .binOp .lt (.var "a") (.u64Lit 4)
        domInv := .binOp .lt (.var "y") (.u64Lit 4)
        canonA := .binOp .lt (.var "a") (.u64Lit 4)
        canonB := .binOp .lt (.var "y") (.u64Lit 4)
        rel    := .binOp .eq
                    (.binOp .mod (.var "a") (.u64Lit 2))
                    (.binOp .mod (.var "y") (.u64Lit 2)) }
    -- RV64IM: `addi x10, x0, 0; addi x11, x0, 0; jalr x0, x1, 0` (always returns `ok 0`)
    let badWords : List InstWord := [0x00000513#32, 0x00000593#32, 0x00008067#32]
    ¬ TotalCorrectV4Rv64 standardFrame (.birel b) badWords unitBound := by
  intro b badWords hTot
  have hRtFwd := hTot.2.2.2.2.2.1
  let e0 : Nat → Word := fun _ => 0#64
  let so0 : Nat → SeedOpst := fun _ => .es16
  let s0e := initPureStateAtFrame standardFrame badWords { arrays := [], scalars := [0#64, 2#64] } e0 so0
  let s1e := ((s0e.setReg .x10 (s0e.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0e.pc + 4#64)).addCost { alu := 1 }
  let s2e := ((s1e.setReg .x11 (s1e.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s1e.pc + 4#64)).addCost { alu := 1 }
  let s3e := ((s2e.setReg .x0 (s2e.pc + 4#64)).setPC
    ((s2e.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hEncStep : stepN 3 s0e = some s3e := by
    rw [stepN_cons 2 s0e s1e (step_ADDI s0e .x10 .x0 0#12 (by decide))]
    rw [stepN_cons 1 s1e s2e (step_ADDI s1e .x11 .x0 0#12 (by decide))]
    rw [stepN_cons 0 s2e s3e (step_JALR s2e .x0 .x1 0#12 (by decide) (by decide))]
    rfl
  have hEnc2 : rv64BiRelExecutes standardFrame badWords unitBound 0#64 2#64 e0 so0 (.ok (wordToV4Val 0#64)) := by
    refine ⟨3, s3e, hEncStep, by decide, ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
    have hx10e : s3e.getReg .x10 = 0#64 := by decide
    have hx11e : s3e.getReg .x11 = 0#64 := by decide
    simp [hx10e, hx11e]
  have hDec0 := hRtFwd 2#64 0#64 e0 e0 so0 so0 rfl rfl hEnc2
  rcases hDec0 with ⟨steps, s', hStepN, hPc, _, hOutEq⟩
  let s0 := initPureStateAtFrame standardFrame badWords { arrays := [], scalars := [1#64, 0#64] } e0 so0
  let s1 := ((s0.setReg .x10 (s0.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s0.pc + 4#64)).addCost { alu := 1 }
  let s2 := ((s1.setReg .x11 (s1.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s1.pc + 4#64)).addCost { alu := 1 }
  let s3 := ((s2.setReg .x0 (s2.pc + 4#64)).setPC
    ((s2.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hs1 : step s0 = some s1 := step_ADDI s0 .x10 .x0 0#12 (by decide)
  have hs2 : step s1 = some s2 := step_ADDI s1 .x11 .x0 0#12 (by decide)
  have hs3 : step s2 = some s3 := step_JALR s2 .x0 .x1 0#12 (by decide) (by decide)
  have hpc1 : s1.pc ≠ standardFrame.haltAddr := by decide
  have hpc2 : s2.pc ≠ standardFrame.haltAddr := by decide
  have hx10 : s3.getReg .x10 = 0#64 := by decide
  have hx11 : s3.getReg .x11 = 0#64 := by decide
  have hs3None : step s3 = none := by
    unfold step
    have hNone : s3.code s3.pc = none := by decide
    rw [hNone]
  have hs'Eq : s' = s3 := by
    cases steps with
    | zero =>
      simp [stepN] at hStepN; subst hStepN
      exact absurd hPc (by decide)
    | succ k1 =>
      rw [stepN_cons k1 s0 s1 hs1] at hStepN
      cases k1 with
      | zero => simp [stepN] at hStepN; subst hStepN; exact absurd hPc hpc1
      | succ k2 =>
        rw [stepN_cons k2 s1 s2 hs2] at hStepN
        cases k2 with
        | zero => simp [stepN] at hStepN; subst hStepN; exact absurd hPc hpc2
        | succ k3 =>
          rw [stepN_cons k3 s2 s3 hs3] at hStepN
          cases k3 with
          | zero => simp [stepN] at hStepN; exact hStepN.symm
          | succ k4 => simp [stepN, hs3None] at hStepN
  subst hs'Eq
  simp only [hx10, hx11, beq_self_eq_true, ↓reduceIte, wordToV4Val] at hOutEq
  cases hOutEq

/-- Blocking #5 (bridge to `BiRelContract.Sound`): Any deterministic `Word → Outcome Word CanonV4Val`
    realized by an RV64 binary satisfying `TotalCorrectV4Rv64 frame (.birel b)` together with a
    canonical `U64` witness directly yields `BiRelContract.Sound`! -/
theorem totalCorrectV4_birel_implies_biRelSound
    (frame : RelocatableFrame) (b : CanonV4BiRel)
    (words : List InstWord) (bound : CostBound)
    (hTot : TotalCorrectV4Rv64 frame (.birel b) words bound)
    (encode decode : Word → Outcome Word CanonV4Val)
    (hEnc : ∀ w, rv64BiRelExecutes frame words bound 0#64 w (fun _ => 0#64) (fun _ => .es16)
      ((encode w).mapOk wordToV4Val))
    (hDec : ∀ w, rv64BiRelExecutes frame words bound 1#64 w (fun _ => 0#64) (fun _ => .es16)
      ((decode w).mapOk wordToV4Val))
    (hDet : ∀ dir arg out1 out2,
      rv64BiRelExecutes frame words bound dir arg (fun _ => 0#64) (fun _ => .es16) out1 →
      rv64BiRelExecutes frame words bound dir arg (fun _ => 0#64) (fun _ => .es16) out2 →
      out1 = out2)
    (hWit : ∃ a y : Word,
      evalV4Prop [] [(b.aName, wordToV4Val a)] [] b.domFwd ∧
      evalV4Prop [] [(b.aName, wordToV4Val a)] [] b.canonA ∧
      evalV4Prop [] [(b.bName, wordToV4Val y)] [] b.domInv ∧
      evalV4Prop [] [(b.bName, wordToV4Val y)] [] b.canonB ∧
      evalV4Prop [] [(b.aName, wordToV4Val a), (b.bName, wordToV4Val y)] [] b.rel) :
    BiRelContract.Sound
      ({ rel    := fun a y => evalV4Prop [] [(b.aName, wordToV4Val a), (b.bName, wordToV4Val y)] [] b.rel
         domFwd := fun a => evalV4Prop [] [(b.aName, wordToV4Val a)] [] b.domFwd
         domInv := fun y => evalV4Prop [] [(b.bName, wordToV4Val y)] [] b.domInv
         canonA := fun a => evalV4Prop [] [(b.aName, wordToV4Val a)] [] b.canonA
         canonB := fun y => evalV4Prop [] [(b.bName, wordToV4Val y)] [] b.canonB
         encode := encode
         decode := decode } : BiRelContract Word Word CanonV4Val CanonV4Val) := by
  have hStep := hTot.2.2.2.2.1
  have hRtFwd := hTot.2.2.2.2.2.1
  have hRtInv := hTot.2.2.2.2.2.2
  refine ⟨hWit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hdom
    dsimp only at hdom ⊢
    obtain ⟨out, hexec, hst⟩ := hStep 0#64 a (fun _ => 0#64) (fun _ => .es16) (Or.inl rfl)
    have hEq := hDet 0#64 a out ((encode a).mapOk wordToV4Val) hexec (hEnc a)
    rw [hEq] at hst
    cases he : encode a with
    | ok y =>
      rw [he] at hst
      dsimp only [Outcome.mapOk, toTransitionContract] at hst
      rcases hst with ⟨_, _, hDisj⟩
      rcases hDisj with ⟨_, a', ha', _, hdi, hcb, hrel⟩ | ⟨hContra, _⟩
      · injection ha' with haEq
        rw [← haEq] at hrel
        exact ⟨y, rfl, hrel, hdi, hcb⟩
      · exact absurd hContra (by decide)
    | reject e =>
      rw [he] at hst
      dsimp only [Outcome.mapOk, toTransitionContract] at hst
      rcases hst with ⟨_, _, hDisj⟩
      rcases hDisj with ⟨_, a', ha', hnd⟩ | ⟨hContra, _⟩
      · injection ha' with haEq
        rw [← haEq] at hnd
        exact absurd hdom hnd
      · exact absurd hContra (by decide)
  · intro a hndom
    dsimp only at hndom ⊢
    obtain ⟨out, hexec, hst⟩ := hStep 0#64 a (fun _ => 0#64) (fun _ => .es16) (Or.inl rfl)
    have hEq := hDet 0#64 a out ((encode a).mapOk wordToV4Val) hexec (hEnc a)
    rw [hEq] at hst
    cases he : encode a with
    | reject e => exact ⟨e, rfl⟩
    | ok y =>
      rw [he] at hst
      dsimp only [Outcome.mapOk, toTransitionContract] at hst
      rcases hst with ⟨_, _, hDisj⟩
      rcases hDisj with ⟨_, a', ha', hdf, _, _, _⟩ | ⟨hContra, _⟩
      · injection ha' with haEq
        rw [← haEq] at hdf
        exact absurd hdf hndom
      · exact absurd hContra (by decide)
  · intro y hdom
    dsimp only at hdom ⊢
    obtain ⟨out, hexec, hst⟩ := hStep 1#64 y (fun _ => 0#64) (fun _ => .es16) (Or.inr rfl)
    have hEq := hDet 1#64 y out ((decode y).mapOk wordToV4Val) hexec (hDec y)
    rw [hEq] at hst
    cases hd : decode y with
    | ok a =>
      rw [hd] at hst
      dsimp only [Outcome.mapOk, toTransitionContract] at hst
      rcases hst with ⟨_, _, hDisj⟩
      rcases hDisj with ⟨hContra, _⟩ | ⟨_, y', hy', _, hdf, hca, hrel⟩
      · exact absurd hContra (by decide)
      · injection hy' with hyEq
        rw [← hyEq] at hrel
        exact ⟨a, rfl, hrel, hdf, hca⟩
    | reject e =>
      rw [hd] at hst
      dsimp only [Outcome.mapOk, toTransitionContract] at hst
      rcases hst with ⟨_, _, hDisj⟩
      rcases hDisj with ⟨hContra, _⟩ | ⟨_, y', hy', hnd⟩
      · exact absurd hContra (by decide)
      · injection hy' with hyEq
        rw [← hyEq] at hnd
        exact absurd hdom hnd
  · intro y hndom
    dsimp only at hndom ⊢
    obtain ⟨out, hexec, hst⟩ := hStep 1#64 y (fun _ => 0#64) (fun _ => .es16) (Or.inr rfl)
    have hEq := hDet 1#64 y out ((decode y).mapOk wordToV4Val) hexec (hDec y)
    rw [hEq] at hst
    cases hd : decode y with
    | reject e => exact ⟨e, rfl⟩
    | ok a =>
      rw [hd] at hst
      dsimp only [Outcome.mapOk, toTransitionContract] at hst
      rcases hst with ⟨_, _, hDisj⟩
      rcases hDisj with ⟨hContra, _⟩ | ⟨_, y', hy', hdi, _, _, _⟩
      · exact absurd hContra (by decide)
      · injection hy' with hyEq
        rw [← hyEq] at hdi
        exact absurd hdi hndom
  · intro a y hdom hcan henc
    dsimp only at hdom hcan henc ⊢
    have hExecEnc : rv64BiRelExecutes frame words bound 0#64 a (fun _ => 0#64) (fun _ => .es16)
        (.ok (wordToV4Val y)) := by
      have h := hEnc a; rw [henc] at h; exact h
    have hExecDec := hRtFwd a y (fun _ => 0#64) (fun _ => 0#64) (fun _ => .es16) (fun _ => .es16)
      hdom hcan hExecEnc
    have hEq := hDet 1#64 y ((decode y).mapOk wordToV4Val) (.ok (wordToV4Val a)) (hDec y) hExecDec
    cases hd : decode y with
    | reject e => rw [hd] at hEq; cases hEq
    | ok a' =>
      rw [hd] at hEq
      have hNat : a'.toNat = a.toNat := by
        injection hEq with hv
        injection hv
      exact congrArg Outcome.ok (BitVec.eq_of_toNat_eq hNat)
  · intro y a hdom hcan hdec
    dsimp only at hdom hcan hdec ⊢
    have hExecDec : rv64BiRelExecutes frame words bound 1#64 y (fun _ => 0#64) (fun _ => .es16)
        (.ok (wordToV4Val a)) := by
      have h := hDec y; rw [hdec] at h; exact h
    have hExecEnc := hRtInv y a (fun _ => 0#64) (fun _ => 0#64) (fun _ => .es16) (fun _ => .es16)
      hdom hcan hExecDec
    have hEq := hDet 0#64 a ((encode a).mapOk wordToV4Val) (.ok (wordToV4Val y)) (hEnc a) hExecEnc
    cases he : encode a with
    | reject e => rw [he] at hEq; cases hEq
    | ok y' =>
      rw [he] at hEq
      have hNat : y'.toNat = y.toNat := by
        injection hEq with hv
        injection hv
      exact congrArg Outcome.ok (BitVec.eq_of_toNat_eq hNat)

/-- Polish #10: Duplicate parameter, state, handler, or child alias names in Behavior TLVs are
    unconditionally rejected by `decodeBehV4Tlv` (exact parity with `canon_v4_roundtrip.rs`). -/
theorem decodeBehV4Tlv_rejects_duplicate_names :
    -- Pure behavior with duplicate parameter `x`
    decodeBehV4Tlv
      [ 0x57, 0x52, 0x4C, 0x34, 0x42, 0x45, 0x48, 0x00,
        0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00,
        0x01, 0x00, 0x00, 0x00, 0x66,
        0x02, 0x00, 0x00, 0x00,
        0x01, 0x00, 0x00, 0x00, 0x78, 0x03,
        0x01, 0x00, 0x00, 0x00, 0x78, 0x03,
        0x03, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x00 ] = none ∧
    -- Transition behavior with duplicate state `s`
    decodeBehV4Tlv
      [ 0x57, 0x52, 0x4C, 0x34, 0x42, 0x45, 0x48, 0x00,
        0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x01,
        0x01, 0x00, 0x00, 0x00, 0x74,
        0x02, 0x00, 0x00, 0x00,
        0x00, 0x01, 0x00, 0x00, 0x00, 0x73, 0x03, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x01, 0x00, 0x00, 0x00, 0x73, 0x03, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00,
        0x00, 0x00, 0x00, 0x00 ] = none := by
  exact ⟨rfl, rfl⟩

/-! ### Lexer & Round-Trip Soundness Lemmas -/

private theorem skipLineComment_length_le :
    ∀ cs : List UInt8, (skipLineComment cs).length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: rest => by
    unfold skipLineComment
    split
    · exact Nat.le_succ _
    · exact Nat.le_trans (skipLineComment_length_le rest) (Nat.le_succ _)

private theorem skipLineComment_append_nl (comment rest : List UInt8)
    (hNoNl : ∀ b ∈ comment, b ≠ 0x0A) :
    skipLineComment (comment ++ [0x0A] ++ rest) = rest := by
  induction comment with
  | nil => rfl
  | cons b tl ih =>
    have hb : b ≠ 0x0A := hNoNl b (by simp)
    have hEq : (b == 0x0A) = false := beq_false_of_ne hb
    change skipLineComment (b :: (tl ++ [0x0A] ++ rest)) = rest
    unfold skipLineComment
    simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hNoNl x (by simp [hx]))

private theorem scanIdent_go_length_le (rem acc : List UInt8) :
    ∀ w after, scanIdent.go rem acc = some (w, after) → after.length ≤ rem.length := by
  induction rem generalizing acc with
  | nil =>
    intro w after h
    simp [scanIdent.go] at h
    rcases h with ⟨_, rfl⟩
    exact Nat.le_refl 0
  | cons c tl ih =>
    intro w after h
    unfold scanIdent.go at h
    split at h
    · exact Nat.le_trans (ih (c :: acc) w after h) (Nat.le_succ _)
    · split at h
      · cases h
      · injection h with hpair
        have ha : after = c :: tl := (Prod.mk.inj hpair).2.symm
        subst ha
        exact Nat.le_refl _

private theorem scanIdent_length_lt (c : UInt8) (tl : List UInt8) (hc : isIdentStart c = true) :
    ∀ w after, scanIdent (c :: tl) = some (w, after) → after.length < (c :: tl).length := by
  intro w after h
  unfold scanIdent at h
  unfold scanIdent.go at h
  have hcont : isIdentCont c = true := by simp [isIdentCont, hc]
  simp only [hcont, ↓reduceIte] at h
  have hle := scanIdent_go_length_le tl [c] w after h
  exact Nat.lt_succ_of_le hle

private theorem scanNumber_go_length_lt (rem : List UInt8) (val count : Nat) (isHex : Bool) (base : Nat) :
    ∀ v after,
      scanNumber.go isHex base rem val count = some (v, after) →
      (count = 0 → after.length < rem.length) ∧ after.length ≤ rem.length := by
  induction rem generalizing val count with
  | nil =>
    intro v after h
    unfold scanNumber.go at h
    split at h
    · cases h
    · injection h with hpair
      have ha : after = [] := (Prod.mk.inj hpair).2.symm
      subst ha
      refine ⟨fun hc0 => by simp_all, Nat.le_refl 0⟩
  | cons c tl ih =>
    intro v after h
    unfold scanNumber.go at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · have hrec := ih _ (count + 1) v after h
        exact ⟨fun _ => Nat.lt_succ_of_le hrec.2, Nat.le_trans hrec.2 (Nat.le_succ _)⟩
    · split at h
      · cases h
      · injection h with hpair
        have ha : after = c :: tl := (Prod.mk.inj hpair).2.symm
        subst ha
        refine ⟨fun hc0 => by simp_all, Nat.le_refl _⟩

private theorem ite_none_eq_some {α : Type} {p : Prop} [Decidable p] {a : Option α} {x : α}
    (h : (if p then none else a) = some x) : a = some x := by
  by_cases hp : p
  · simp [hp] at h
  · simp [hp] at h; exact h

private theorem scanNumber_tail_ne_dot (isHex : Bool) (val : Nat) (r0 : UInt8) (rt : List UInt8)
    (hr0 : r0 ≠ 0x2E) :
    (match r0 :: rt with
      | 0x2E :: 0x2E :: _ => some (BitVec.ofNat 64 val, r0 :: rt)
      | 0x2E :: _ => none
      | nx :: tl' =>
        if nx ≥ 0x80 then none
        else if isHex && (nx == 0x70 || nx == 0x50) then none
        else if !isHex && (nx == 0x65 || nx == 0x45) &&
            (match tl' with | d :: _ => isAsciiDigit d | [] => false) then none
        else if !isHex && (nx == 0x65 || nx == 0x45) &&
            (match tl' with | s :: d :: _ => (s == 0x2B || s == 0x2D) && isAsciiDigit d | _ => false) then none
        else if isIdentCont nx then none
        else some (BitVec.ofNat 64 val, r0 :: rt)
      | [] => some (BitVec.ofNat 64 val, [])) =
    (if r0 ≥ 0x80 then none
     else if isHex && (r0 == 0x70 || r0 == 0x50) then none
     else if !isHex && (r0 == 0x65 || r0 == 0x45) &&
         (match rt with | d :: _ => isAsciiDigit d | [] => false) then none
     else if !isHex && (r0 == 0x65 || r0 == 0x45) &&
         (match rt with | s :: d :: _ => (s == 0x2B || s == 0x2D) && isAsciiDigit d | _ => false) then none
     else if isIdentCont r0 then none
     else some (BitVec.ofNat 64 val, r0 :: rt)) := by
  split
  · rename_i heq; cases heq; exact absurd rfl hr0
  · rename_i heq; cases heq; exact absurd rfl hr0
  · rename_i _ _ _ _ heq; cases heq; rfl
  · rename_i heq; cases heq

private theorem scanNumber_tail_eq (isHex : Bool) (val : Nat) (rest : List UInt8)
    (v : Word) (after : List UInt8)
    (h : (match rest with
         | 0x2E :: 0x2E :: _ => some (BitVec.ofNat 64 val, rest)
         | 0x2E :: _ => none
         | nx :: tl' =>
           if nx ≥ 0x80 then none
           else if isHex && (nx == 0x70 || nx == 0x50) then none
           else if !isHex && (nx == 0x65 || nx == 0x45) &&
               (match tl' with | d :: _ => isAsciiDigit d | [] => false) then none
           else if !isHex && (nx == 0x65 || nx == 0x45) &&
               (match tl' with | s :: d :: _ => (s == 0x2B || s == 0x2D) && isAsciiDigit d | _ => false) then none
           else if isIdentCont nx then none
           else some (BitVec.ofNat 64 val, rest)
         | [] => some (BitVec.ofNat 64 val, [])) = some (v, after)) :
    after = rest := by
  cases rest with
  | nil =>
    injection h with hp
    exact (Prod.mk.inj hp).2.symm
  | cons r0 rt =>
    by_cases hr0 : r0 = 0x2E
    · subst hr0
      cases rt with
      | nil => cases h
      | cons r1 rt1 =>
        by_cases hr1 : r1 = 0x2E
        · subst hr1
          injection h with hp
          exact (Prod.mk.inj hp).2.symm
        · have hmatch : (match (0x2E : UInt8) :: r1 :: rt1 with
              | 0x2E :: 0x2E :: _ => some (BitVec.ofNat 64 val, (0x2E : UInt8) :: r1 :: rt1)
              | 0x2E :: _ => none
              | nx :: tl' =>
                if nx ≥ 0x80 then none
                else if isHex && (nx == 0x70 || nx == 0x50) then none
                else if !isHex && (nx == 0x65 || nx == 0x45) &&
                    (match tl' with | d :: _ => isAsciiDigit d | [] => false) then none
                else if !isHex && (nx == 0x65 || nx == 0x45) &&
                    (match tl' with | s :: d :: _ => (s == 0x2B || s == 0x2D) && isAsciiDigit d | _ => false) then none
                else if isIdentCont nx then none
                else some (BitVec.ofNat 64 val, (0x2E : UInt8) :: r1 :: rt1)
              | [] => some (BitVec.ofNat 64 val, [])) = none := by
            split
            · rename_i heq; cases heq; exact absurd rfl hr1
            · rfl
            · rename_i _ _ hnot2 hnot1 heq; cases heq; exact absurd rfl hnot1
            · rename_i heq; cases heq
          rw [hmatch] at h
          cases h
    · rw [scanNumber_tail_ne_dot isHex val r0 rt hr0] at h
      have h1 := ite_none_eq_some h
      have h2 := ite_none_eq_some h1
      have h3 := ite_none_eq_some h2
      have h4 := ite_none_eq_some h3
      have h5 := ite_none_eq_some h4
      injection h5 with hp
      exact (Prod.mk.inj hp).2.symm

private theorem scanNumber_prefix_len (cs : List UInt8) :
    (match cs with
      | 0x30 :: 0x78 :: tl => (true, 16, tl)
      | 0x30 :: 0x58 :: tl => (true, 16, tl)
      | _ => (false, 10, cs)).2.2.length ≤ cs.length := by
  split <;> simp [List.length_cons] <;> omega

private theorem scanNumber_length_lt (cs : List UInt8) :
    ∀ v after, scanNumber cs = some (v, after) → after.length < cs.length := by
  intro v after h
  unfold scanNumber at h
  have hbl := scanNumber_prefix_len cs
  let triple := (match cs with
    | 0x30 :: 0x78 :: tl => (true, 16, tl)
    | 0x30 :: 0x58 :: tl => (true, 16, tl)
    | _ => (false, 10, cs))
  change (match scanNumber.go triple.1 triple.2.1 triple.2.2 0 0 with
    | none => none
    | some (val, rest) =>
      match rest with
      | 0x2E :: 0x2E :: _ => some (BitVec.ofNat 64 val, rest)
      | 0x2E :: _ => none
      | nx :: tl' =>
        if nx ≥ 0x80 then none
        else if triple.1 && (nx == 0x70 || nx == 0x50) then none
        else if !triple.1 && (nx == 0x65 || nx == 0x45) &&
            (match tl' with | d :: _ => isAsciiDigit d | [] => false) then none
        else if !triple.1 && (nx == 0x65 || nx == 0x45) &&
            (match tl' with | s :: d :: _ => (s == 0x2B || s == 0x2D) && isAsciiDigit d | _ => false) then none
        else if isIdentCont nx then none
        else some (BitVec.ofNat 64 val, rest)
      | [] => some (BitVec.ofNat 64 val, [])) = some (v, after) at h
  cases hgo : scanNumber.go triple.1 triple.2.1 triple.2.2 0 0 with
  | none => rw [hgo] at h; cases h
  | some p =>
    rcases p with ⟨val, rest⟩
    rw [hgo] at h
    have hlt := (scanNumber_go_length_lt triple.2.2 0 0 triple.1 triple.2.1 val rest hgo).1 rfl
    have heq := scanNumber_tail_eq triple.1 val rest v after h
    rw [heq]
    exact Nat.lt_of_lt_of_le hlt hbl

private theorem scanString_go_length_le_aux :
    ∀ (n : Nat) (rem acc : List UInt8), rem.length ≤ n →
      ∀ s after, scanString.go rem acc = some (s, after) → after.length ≤ rem.length := by
  intro n
  induction n with
  | zero =>
    intro rem acc hlen s after h
    cases rem with
    | nil => cases h
    | cons _ _ => simp at hlen
  | succ n' ih =>
    intro rem acc hlen s after h
    cases rem with
    | nil => cases h
    | cons c tl =>
      have htl : tl.length ≤ n' := Nat.le_of_succ_le_succ hlen
      unfold scanString.go at h
      have h1 := ite_none_eq_some h
      by_cases hq : (c == 0x22) = true
      · simp only [hq, ite_true] at h1
        injection h1 with hp
        have ha : after = tl := (Prod.mk.inj hp).2.symm
        subst ha
        exact Nat.le_succ _
      · simp only [hq, Bool.false_eq_true, ite_false] at h1
        by_cases hbs : (c == 0x5C) = true
        · simp only [hbs, ite_true] at h1
          cases tl with
          | nil => cases h1
          | cons c2 tl2 =>
            have htl2 : tl2.length ≤ n' := by simp at htl; omega
            have hle2 : after.length ≤ tl2.length := by
              by_cases h1c : c2 = 0x22
              · subst h1c; exact ih tl2 (0x22 :: acc) htl2 s after h1
              · by_cases h2c : c2 = 0x5C
                · subst h2c; exact ih tl2 (0x5C :: acc) htl2 s after h1
                · by_cases h3c : c2 = 0x6E
                  · subst h3c; exact ih tl2 (0x0A :: acc) htl2 s after h1
                  · by_cases h4c : c2 = 0x74
                    · subst h4c; exact ih tl2 (0x09 :: acc) htl2 s after h1
                    · split at h1
                      · rename_i _ heq; cases heq; exact absurd rfl h1c
                      · rename_i _ heq; cases heq; exact absurd rfl h2c
                      · rename_i _ heq; cases heq; exact absurd rfl h3c
                      · rename_i _ heq; cases heq; exact absurd rfl h4c
                      · cases h1
            simp [List.length_cons]
            omega
        · simp only [hbs, Bool.false_eq_true, ite_false] at h1
          exact Nat.le_trans (ih tl (c :: acc) htl s after h1) (Nat.le_succ _)

private theorem scanString_go_length_le (rem acc : List UInt8) :
    ∀ s after, scanString.go rem acc = some (s, after) → after.length ≤ rem.length :=
  scanString_go_length_le_aux rem.length rem acc (Nat.le_refl _)

private theorem scanOpPun_length_lt (cs : List UInt8) :
    ∀ tok after, scanOpPun cs = some (tok, after) → after.length < cs.length := by
  intro tok after h
  unfold scanOpPun at h
  split at h
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · cases h; simp [List.length_cons]; omega
  · split at h <;> cases h <;> simp [List.length_cons]
  · cases h

private theorem scanOpPunRaw_length_lt (cs : List UInt8) :
    ∀ tok after, scanOpPunRaw cs = some (tok, after) → after.length < cs.length := by
  intro tok after h
  unfold scanOpPunRaw at h
  cases hsc : scanOpPun cs with
  | none => rw [hsc] at h; cases h
  | some p =>
    rcases p with ⟨t, rest⟩
    rw [hsc] at h
    cases t with
    | op _ =>
      injection h with hp
      have ha : after = rest := (Prod.mk.inj hp).2.symm
      subst ha
      exact scanOpPun_length_lt cs _ _ hsc
    | pun _ =>
      injection h with hp
      have ha : after = rest := (Prod.mk.inj hp).2.symm
      subst ha
      exact scanOpPun_length_lt cs _ _ hsc
    | word _ => cases h
    | num _ => cases h
    | str _ => cases h
    | child _ _ => cases h

private theorem lexRawV4Step_length_lt (c : UInt8) (tl : List UInt8) :
    ∀ opt rest, lexRawV4Step c tl = some (opt, rest) → rest.length < (c :: tl).length := by
  intro opt rest h
  unfold lexRawV4Step at h
  by_cases hws : isWsByte c = true
  · simp only [hws, ite_true] at h
    injection h with hp; have ha := (Prod.mk.inj hp).2.symm; subst ha; simp
  · simp only [hws] at h
    by_cases hhash : (c == 0x23) = true
    · simp only [hhash, ite_true] at h
      injection h with hp; have ha := (Prod.mk.inj hp).2.symm; subst ha
      exact Nat.lt_succ_of_le (skipLineComment_length_le tl)
    · simp only [hhash] at h
      by_cases hslash : (c == 0x2F && tl.head? == some 0x2F) = true
      · simp only [hslash, ite_true] at h
        injection h with hp; have ha := (Prod.mk.inj hp).2.symm; subst ha
        have h1 := skipLineComment_length_le tl.tail
        have h2 : tl.tail.length ≤ tl.length := by cases tl <;> simp
        exact Nat.lt_succ_of_le (Nat.le_trans h1 h2)
      · simp only [hslash] at h
        have h1 := ite_none_eq_some h
        by_cases hid : isIdentStart c = true
        · simp only [hid, ite_true] at h1
          cases hsc : scanIdent (c :: tl) with
          | none => rw [hsc] at h1; cases h1
          | some p =>
            rcases p with ⟨wBytes, after⟩
            rw [hsc] at h1
            have h2 := ite_none_eq_some (ite_none_eq_some h1)
            injection h2 with hp; have ha : after = rest := (Prod.mk.inj hp).2; subst ha
            exact scanIdent_length_lt c tl hid wBytes after hsc
        · simp only [hid] at h1
          by_cases hdig : isAsciiDigit c = true
          · simp only [hdig, ite_true] at h1
            cases hsc : scanNumber (c :: tl) with
            | none => rw [hsc] at h1; cases h1
            | some p =>
              rcases p with ⟨v, after⟩
              rw [hsc] at h1
              injection h1 with hp; have ha : after = rest := (Prod.mk.inj hp).2; subst ha
              exact scanNumber_length_lt (c :: tl) v after hsc
          · simp only [hdig] at h1
            have h2 := ite_none_eq_some h1
            by_cases hq : (c == 0x22) = true
            · simp only [hq, ite_true] at h2
              cases hsc : scanString tl with
              | none => rw [hsc] at h2; cases h2
              | some p =>
                rcases p with ⟨sBytes, after⟩
                rw [hsc] at h2
                have h3 := ite_none_eq_some h2
                injection h3 with hp; have ha : after = rest := (Prod.mk.inj hp).2; subst ha
                exact Nat.lt_succ_of_le (scanString_go_length_le tl [] sBytes after hsc)
            · simp only [hq] at h2
              by_cases htk : (c == 0x27) = true
              · simp only [htk, ite_true] at h2
                injection h2 with hp; have ha := (Prod.mk.inj hp).2.symm; subst ha; simp
              · simp only [htk] at h2
                cases hsc : scanOpPunRaw (c :: tl) with
                | none => rw [hsc] at h2; cases h2
                | some p =>
                  rcases p with ⟨tok, after⟩
                  rw [hsc] at h2
                  injection h2 with hp; have ha : after = rest := (Prod.mk.inj hp).2; subst ha
                  exact scanOpPunRaw_length_lt (c :: tl) tok after hsc

/-- Fuel monotonicity: for any two fuel values strictly exceeding `rem.length`,
    `lexRawV4Go` produces the exact same result. -/
theorem lexRawV4Go_fuel_mono :
    ∀ (n : Nat) (rem : List UInt8) (f1 f2 : Nat) (acc : List RawV4Tok),
      rem.length ≤ n → rem.length < f1 → rem.length < f2 →
      lexRawV4Go f1 rem acc = lexRawV4Go f2 rem acc := by
  intro n
  induction n with
  | zero =>
    intro rem f1 f2 acc hlen _ _
    cases rem with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons _ _ => simp at hlen
  | succ n' ih =>
    intro rem f1 f2 acc hlen hf1 hf2
    cases rem with
    | nil => cases f1 <;> cases f2 <;> rfl
    | cons c tl =>
      cases f1 with
      | zero => simp at hf1
      | succ f1' =>
        cases f2 with
        | zero => simp at hf2
        | succ f2' =>
          have htl : tl.length ≤ n' := Nat.le_of_succ_le_succ hlen
          have hf1' : tl.length < f1' := Nat.lt_of_succ_lt_succ hf1
          have hf2' : tl.length < f2' := Nat.lt_of_succ_lt_succ hf2
          unfold lexRawV4Go
          cases hst : lexRawV4Step c tl with
          | none => rfl
          | some p =>
            rcases p with ⟨opt, rest⟩
            have hlt := lexRawV4Step_length_lt c tl opt rest hst
            have hle : rest.length ≤ tl.length := Nat.le_of_lt_succ hlt
            cases opt with
            | none =>
              exact ih rest f1' f2' acc
                (Nat.le_trans hle htl)
                (Nat.lt_of_le_of_lt hle hf1')
                (Nat.lt_of_le_of_lt hle hf2')
            | some tok =>
              exact ih rest f1' f2' (tok :: acc)
                (Nat.le_trans hle htl)
                (Nat.lt_of_le_of_lt hle hf1')
                (Nat.lt_of_le_of_lt hle hf2')

/-- Prepending any `# ... \n` line comment (within `CANON_V4_MAX_BYTES`) leaves
    `lexCanonV4` strictly invariant! -/
theorem lexCanonV4_hash_comment_invariant
    (comment src : List UInt8)
    (hNoNl : ∀ b ∈ comment, b ≠ 0x0A)
    (hLen : (([0x23] ++ comment ++ [0x0A]) ++ src).length ≤ CANON_V4_MAX_BYTES) :
    lexCanonV4 (([0x23] ++ comment ++ [0x0A]) ++ src) = lexCanonV4 src := by
  have hSrcLen : src.length ≤ CANON_V4_MAX_BYTES := by
    simp only [List.length_append, List.length_singleton] at hLen
    omega
  have h1 : ¬ (([0x23] ++ comment ++ [0x0A]) ++ src).length > CANON_V4_MAX_BYTES := Nat.not_lt.mpr hLen
  have h2 : ¬ src.length > CANON_V4_MAX_BYTES := Nat.not_lt.mpr hSrcLen
  unfold lexCanonV4
  apply congrArg (Option.map (List.map hashRawV4Tok))
  unfold lexRawV4
  simp only [h1, h2, ↓reduceIte]
  have hcons : ([0x23] ++ comment ++ [0x0A]) ++ src = 0x23 :: (comment ++ [0x0A] ++ src) := by
    simp [List.append_assoc]
  rw [hcons]
  change lexRawV4Go (0x23 :: (comment ++ [0x0A] ++ src)).length
      (skipLineComment (comment ++ [0x0A] ++ src)) [] =
    lexRawV4Go (src.length + 1) src []
  rw [skipLineComment_append_nl comment src hNoNl]
  apply lexRawV4Go_fuel_mono src.length src
    (0x23 :: (comment ++ [0x0A] ++ src)).length
    (src.length + 1) [] (Nat.le_refl _) _ (Nat.lt_succ_self _)
  simp [List.length_append]
  omega

/-- Prepending any `// ... \n` line comment (within `CANON_V4_MAX_BYTES`) leaves
    `lexCanonV4` strictly invariant! -/
theorem lexCanonV4_slash_comment_invariant
    (comment src : List UInt8)
    (hNoNl : ∀ b ∈ comment, b ≠ 0x0A)
    (hLen : (([0x2F, 0x2F] ++ comment ++ [0x0A]) ++ src).length ≤ CANON_V4_MAX_BYTES) :
    lexCanonV4 (([0x2F, 0x2F] ++ comment ++ [0x0A]) ++ src) = lexCanonV4 src := by
  have hSrcLen : src.length ≤ CANON_V4_MAX_BYTES := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hLen
    omega
  have h1 : ¬ (([0x2F, 0x2F] ++ comment ++ [0x0A]) ++ src).length > CANON_V4_MAX_BYTES :=
    Nat.not_lt.mpr hLen
  have h2 : ¬ src.length > CANON_V4_MAX_BYTES := Nat.not_lt.mpr hSrcLen
  unfold lexCanonV4
  apply congrArg (Option.map (List.map hashRawV4Tok))
  unfold lexRawV4
  simp only [h1, h2, ↓reduceIte]
  have hcons : ([0x2F, 0x2F] ++ comment ++ [0x0A]) ++ src =
      0x2F :: 0x2F :: (comment ++ [0x0A] ++ src) := by
    simp [List.append_assoc]
  rw [hcons]
  change lexRawV4Go (0x2F :: 0x2F :: (comment ++ [0x0A] ++ src)).length
      (skipLineComment (comment ++ [0x0A] ++ src)) [] =
    lexRawV4Go (src.length + 1) src []
  rw [skipLineComment_append_nl comment src hNoNl]
  apply lexRawV4Go_fuel_mono src.length src
    (0x2F :: 0x2F :: (comment ++ [0x0A] ++ src)).length
    (src.length + 1) [] (Nat.le_refl _) _ (Nat.lt_succ_self _)
  simp [List.length_append]
  omega

/-- Comment Invariance Theorem: prepending a `# ... \n` or `// ... \n` line comment
    leaves `WrelaRoundtripV4Bundle` strictly invariant! -/
theorem roundtripV4_comment_invariant
    (comment src behTlv depTlv : List UInt8)
    (hNoNl : ∀ b ∈ comment, b ≠ 0x0A)
    (hLenHash : (([0x23] ++ comment ++ [0x0A]) ++ src).length ≤ CANON_V4_MAX_BYTES)
    (hLenSlash : (([0x2F, 0x2F] ++ comment ++ [0x0A]) ++ src).length ≤ CANON_V4_MAX_BYTES) :
    WrelaRoundtripV4Bundle (([0x23] ++ comment ++ [0x0A]) ++ src) behTlv depTlv =
      WrelaRoundtripV4Bundle src behTlv depTlv ∧
    WrelaRoundtripV4Bundle (([0x2F, 0x2F] ++ comment ++ [0x0A]) ++ src) behTlv depTlv =
      WrelaRoundtripV4Bundle src behTlv depTlv := by
  have hSrcLen : src.length ≤ CANON_V4_MAX_BYTES := by
    simp only [List.length_append, List.length_singleton] at hLenHash
    omega
  have hHash := lexCanonV4_hash_comment_invariant comment src hNoNl hLenHash
  have hSlash := lexCanonV4_slash_comment_invariant comment src hNoNl hLenSlash
  constructor
  · unfold WrelaRoundtripV4Bundle
    simp only [decide_eq_false (Nat.not_lt.mpr hLenHash), decide_eq_false (Nat.not_lt.mpr hSrcLen),
               Bool.false_or, hHash]
  · unfold WrelaRoundtripV4Bundle
    simp only [decide_eq_false (Nat.not_lt.mpr hLenSlash), decide_eq_false (Nat.not_lt.mpr hSrcLen),
               Bool.false_or, hSlash]

private def encodeU64LEBytes (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / (2 ^ 8)) % 256),
    UInt8.ofNat ((v / (2 ^ 16)) % 256),
    UInt8.ofNat ((v / (2 ^ 24)) % 256),
    UInt8.ofNat ((v / (2 ^ 32)) % 256),
    UInt8.ofNat ((v / (2 ^ 40)) % 256),
    UInt8.ofNat ((v / (2 ^ 48)) % 256),
    UInt8.ofNat ((v / (2 ^ 56)) % 256) ]

private theorem uint8_toNat_ofNat_mod (k : Nat) : (UInt8.ofNat (k % 256)).toNat = k % 256 := by
  have hlt : k % 256 < 256 := Nat.mod_lt k (by decide)
  change (k % 256) % 256 = k % 256
  exact Nat.mod_eq_of_lt hlt

private theorem base256_fold (v p : Nat) :
    ((v / p) % 256) * p + (v / (p * 256)) * (p * 256) = (v / p) * p := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm p 256, ← Nat.mul_assoc, ← Nat.add_mul,
      Nat.mul_comm ((v / p) / 256) 256, Nat.add_comm, Nat.div_add_mod]

private theorem readU64LE_encode (v : Nat) (hv : v < 2 ^ 64) (rest : List UInt8) :
    readU64LE (encodeU64LEBytes v ++ rest) = some (v, rest) := by
  simp only [encodeU64LEBytes, List.cons_append, List.nil_append, readU64LE, uint8_toNat_ofNat_mod]
  congr 1
  congr 1
  have h7 : (v / 2 ^ 56) % 256 = v / 2 ^ 56 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact hv))
  rw [h7]
  have f6 := base256_fold v (2 ^ 48)
  have f5 := base256_fold v (2 ^ 40)
  have f4 := base256_fold v (2 ^ 32)
  have f3 := base256_fold v (2 ^ 24)
  have f2 := base256_fold v (2 ^ 16)
  have f1 := base256_fold v (2 ^ 8)
  have f0 : v % 256 + (v / 256) * 256 = v := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  change v % 256 + (v / 2 ^ 8) % 256 * 2 ^ 8 + (v / 2 ^ 16) % 256 * 2 ^ 16 +
         (v / 2 ^ 24) % 256 * 2 ^ 24 + (v / 2 ^ 32) % 256 * 2 ^ 32 +
         (v / 2 ^ 40) % 256 * 2 ^ 40 + (v / 2 ^ 48) % 256 * 2 ^ 48 +
         (v / 2 ^ 56) * 2 ^ 56 = v
  simp only [Nat.add_assoc]
  rw [show (2 ^ 56 : Nat) = 2 ^ 48 * 256 from rfl, f6]
  rw [show (2 ^ 48 : Nat) = 2 ^ 40 * 256 from rfl, f5]
  rw [show (2 ^ 40 : Nat) = 2 ^ 32 * 256 from rfl, f4]
  rw [show (2 ^ 32 : Nat) = 2 ^ 24 * 256 from rfl, f3]
  rw [show (2 ^ 24 : Nat) = 2 ^ 16 * 256 from rfl, f2]
  rw [show (2 ^ 16 : Nat) = 2 ^ 8 * 256 from rfl, f1]
  exact f0

/-- Any Behavior TLV with `checker_version ≠ 1` is unconditionally rejected by
    `decodeBehV4Tlv` and `WrelaRoundtripV4Bundle`! -/
theorem roundtripV4_rejects_bad_checker_version
    (src depTlv payload : List UInt8) (badChkVer : Nat)
    (hRange : badChkVer < 2 ^ 64)
    (hBad : badChkVer ≠ CANON_V4_CHECKER_VERSION) :
    let behTlv := CANON_V4_MAGIC_BEH ++ encodeU64LEBytes CANON_V4_TLV_VERSION ++
                  encodeU64LEBytes badChkVer ++ payload
    decodeBehV4Tlv behTlv = none ∧ WrelaRoundtripV4Bundle src behTlv depTlv = false := by
  intro behTlv
  have hPay : decodeBehV4Payload behTlv = none := by
    unfold decodeBehV4Payload
    have hMagic : readMagic CANON_V4_MAGIC_BEH behTlv =
        some (encodeU64LEBytes CANON_V4_TLV_VERSION ++ (encodeU64LEBytes badChkVer ++ payload)) := by
      simp only [behTlv, List.append_assoc]
      rfl
    rw [hMagic]
    dsimp only
    rw [readU64LE_encode CANON_V4_TLV_VERSION (by decide) _]
    dsimp only
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [readU64LE_encode badChkVer hRange payload]
    dsimp only
    have hBne : (badChkVer != CANON_V4_CHECKER_VERSION) = true := bne_iff_ne.mpr hBad
    simp only [hBne, ↓reduceIte]
  have hDec : decodeBehV4Tlv behTlv = none := by
    unfold decodeBehV4Tlv
    split
    · rfl
    · rw [hPay]
  refine ⟨hDec, ?_⟩
  unfold WrelaRoundtripV4Bundle
  split
  · rfl
  · rw [hDec]
    cases lexCanonV4 src <;> rfl

/-- Any Behavior TLV with `tlv_version ≠ 4` (e.g., v2/v3 TLVs) is unconditionally rejected! -/
theorem roundtripV4_rejects_bad_tlv_version
    (src depTlv payload : List UInt8) (badVer : Nat)
    (hRange : badVer < 2 ^ 64)
    (hBad : badVer ≠ CANON_V4_TLV_VERSION) :
    let behTlv := CANON_V4_MAGIC_BEH ++ encodeU64LEBytes badVer ++ payload
    decodeBehV4Tlv behTlv = none ∧ WrelaRoundtripV4Bundle src behTlv depTlv = false := by
  intro behTlv
  have hPay : decodeBehV4Payload behTlv = none := by
    unfold decodeBehV4Payload
    have hMagic : readMagic CANON_V4_MAGIC_BEH behTlv =
        some (encodeU64LEBytes badVer ++ payload) := by
      simp only [behTlv, List.append_assoc]
      rfl
    rw [hMagic]
    dsimp only
    rw [readU64LE_encode badVer hRange payload]
    dsimp only
    have hBne : (badVer != CANON_V4_TLV_VERSION) = true := bne_iff_ne.mpr hBad
    simp only [hBne, ↓reduceIte]
  have hDec : decodeBehV4Tlv behTlv = none := by
    unfold decodeBehV4Tlv
    split
    · rfl
    · rw [hPay]
  refine ⟨hDec, ?_⟩
  unfold WrelaRoundtripV4Bundle
  split
  · rfl
  · rw [hDec]
    cases lexCanonV4 src <;> rfl

/-- Any Deploy TLV with `checker_version ≠ 1` is unconditionally rejected by
    `decodeDepV4Tlv`! -/
theorem decodeDepV4Tlv_rejects_bad_checker_version
    (payload : List UInt8) (badChkVer : Nat)
    (hRange : badChkVer < 2 ^ 64)
    (hBad : badChkVer ≠ CANON_V4_CHECKER_VERSION) :
    decodeDepV4Tlv (CANON_V4_MAGIC_DEP ++ encodeU64LEBytes CANON_V4_TLV_VERSION ++
                    encodeU64LEBytes badChkVer ++ payload) = none := by
  let depTlv := CANON_V4_MAGIC_DEP ++ encodeU64LEBytes CANON_V4_TLV_VERSION ++
                encodeU64LEBytes badChkVer ++ payload
  change decodeDepV4Tlv depTlv = none
  have hPay : decodeDepV4Payload depTlv = none := by
    unfold decodeDepV4Payload
    have hMagic : readMagic CANON_V4_MAGIC_DEP depTlv =
        some (encodeU64LEBytes CANON_V4_TLV_VERSION ++ (encodeU64LEBytes badChkVer ++ payload)) := by
      simp only [depTlv, List.append_assoc]
      rfl
    rw [hMagic]
    dsimp only
    rw [readU64LE_encode CANON_V4_TLV_VERSION (by decide) _]
    dsimp only
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [readU64LE_encode badChkVer hRange payload]
    dsimp only
    have hBne : (badChkVer != CANON_V4_CHECKER_VERSION) = true := bne_iff_ne.mpr hBad
    simp only [hBne, ↓reduceIte]
  unfold decodeDepV4Tlv
  split
  · rfl
  · rw [hPay]

/-- Oversize inputs (`> 256 KiB`) are unconditionally rejected by `WrelaRoundtripV4Bundle`. -/
theorem roundtripV4_rejects_oversize
    (src behTlv depTlv : List UInt8)
    (hOver : src.length > CANON_V4_MAX_BYTES ∨
             behTlv.length > CANON_V4_MAX_BYTES ∨
             depTlv.length > CANON_V4_MAX_BYTES) :
    WrelaRoundtripV4Bundle src behTlv depTlv = false := by
  unfold WrelaRoundtripV4Bundle
  rcases hOver with h1 | h2 | h3
  · simp only [decide_eq_true h1, Bool.true_or, ↓reduceIte]
  · simp only [decide_eq_true h2, Bool.or_true, Bool.true_or, ↓reduceIte]
  · simp only [decide_eq_true h3, Bool.or_true, ↓reduceIte]

private def encodeU32LEBytes (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / (2 ^ 8)) % 256),
    UInt8.ofNat ((v / (2 ^ 16)) % 256),
    UInt8.ofNat ((v / (2 ^ 24)) % 256) ]

/-- Concrete minimal valid Canonical v4 `pure` behavior TLV (`pure id_u64(x : U64) -> U64`). -/
def witnessPureV4Src : List UInt8 :=
  asciiBytes "canonical_v4 pure id_u64(x : U64) -> U64 { dom true; accept iff true; ensure (result == x); tie any; }"

def witnessPureV4BehTlv : List UInt8 :=
  [ -- magic "WRL4BEH\0"
    0x57, 0x52, 0x4C, 0x34, 0x42, 0x45, 0x48, 0x00,
    -- tlv_version = 4 (u64 LE)
    0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- checker_version = 1 (u64 LE)
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- kind = 0 (pure)
    0x00,
    -- name = "id_u64" (len=6)
    0x06, 0x00, 0x00, 0x00, 0x69, 0x64, 0x5F, 0x75, 0x36, 0x34,
    -- params = [("x", U64)] (count=1)
    0x01, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x78, 0x03,
    -- retTy = U64 (3)
    0x03,
    -- dom = true (tag 1, 1)
    0x01, 0x01,
    -- accept = true (tag 1, 1)
    0x01, 0x01,
    -- ensure = (result == x) (binOp=13, eq=4, var "result", var "x")
    0x0D, 0x04,
    0x06, 0x06, 0x00, 0x00, 0x00, 0x72, 0x65, 0x73, 0x75, 0x6C, 0x74,
    0x06, 0x01, 0x00, 0x00, 0x00, 0x78,
    -- tie = any (0)
    0x00 ]

def witnessPureV4DepTlv : List UInt8 :=
  [ -- magic "WRL4DEP\0"
    0x57, 0x52, 0x4C, 0x34, 0x44, 0x45, 0x50, 0x00,
    -- tlv_version = 4 (u64 LE)
    0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- checker_version = 1 (u64 LE)
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- target = "rv64im" (len=6)
    0x06, 0x00, 0x00, 0x00, 0x72, 0x76, 0x36, 0x34, 0x69, 0x6D,
    -- linNum=4, linDen=1, logMul=0, quadMul=0, constVal=64
    0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- maxEffects=0, maxMemBytes=4096 (0x1000)
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    -- memory_mode = private_v1 (0), extraConstraints = [] (0)
    0x00, 0x00, 0x00, 0x00, 0x00 ]

def witnessPureV4WithDepSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure id_u64(x : U64) -> U64 { dom true; accept iff true; ensure (result == x); tie any; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

def witnessPureV4BehAst : CanonV4Behavior :=
  .pure
    { name   := "id_u64"
      params := [{ name := "x", ty := .u64 }]
      retTy  := .u64
      dom    := .boolLit true
      accept := .boolLit true
      ensure := .binOp .eq (.var "result") (.var "x")
      tie    := .any }

def witnessPureV4DepAst : CanonV4Deploy :=
  { checkerVersion   := 1
    target           := "rv64im"
    stepBudget       := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }
    maxEffects       := 0
    maxMemBytes      := 4096
    memoryMode       := .privateV1
    extraConstraints := [] }

/-- Universal trailing-byte rejection for Behavior TLVs: any payload leaving ≥ 1 trailing byte
    is unconditionally rejected by `decodeBehV4Tlv` and `WrelaRoundtripV4Bundle`. -/
theorem decodeBehV4Tlv_rejects_trailing
    (src depTlv bs : List UInt8) (b : UInt8) (extra : List UInt8)
    (hPay : (decodeBehV4Payload bs).map Prod.snd = some (b :: extra)) :
    decodeBehV4Tlv bs = none ∧ WrelaRoundtripV4Bundle src bs depTlv = false := by
  have hDec : decodeBehV4Tlv bs = none := by
    unfold decodeBehV4Tlv
    split
    · rfl
    · cases hP : decodeBehV4Payload bs with
      | none => rfl
      | some p =>
        rcases p with ⟨beh, rem⟩
        rw [hP] at hPay
        injection hPay with hrem
        dsimp only at hrem
        rw [hrem]
  refine ⟨hDec, ?_⟩
  unfold WrelaRoundtripV4Bundle
  split
  · rfl
  · rw [hDec]
    cases lexCanonV4 src <;> rfl

/-- Universal trailing-byte rejection for Deploy TLVs: any payload leaving ≥ 1 trailing byte
    is unconditionally rejected by `decodeDepV4Tlv` and `WrelaRoundtripV4Bundle`. -/
theorem decodeDepV4Tlv_rejects_trailing
    (src behTlv bs : List UInt8) (b : UInt8) (extra : List UInt8)
    (hPay : (decodeDepV4Payload bs).map Prod.snd = some (b :: extra)) :
    decodeDepV4Tlv bs = none ∧ WrelaRoundtripV4Bundle src behTlv bs = false := by
  have hDec : decodeDepV4Tlv bs = none := by
    unfold decodeDepV4Tlv
    split
    · rfl
    · cases hP : decodeDepV4Payload bs with
      | none => rfl
      | some p =>
        rcases p with ⟨dep, rem⟩
        rw [hP] at hPay
        injection hPay with hrem
        dsimp only at hrem
        rw [hrem]
  refine ⟨hDec, ?_⟩
  unfold WrelaRoundtripV4Bundle
  split
  · rfl
  · rw [hDec]
    cases bs with
    | nil => cases hPay
    | cons _ _ =>
      cases lexCanonV4 src <;> cases decodeBehV4Tlv behTlv <;> rfl

section WitnessTheorems
set_option maxRecDepth 32768

/-- Concrete trailing-byte witness: appending a trailing byte to either `witnessPureV4BehTlv`
    or `witnessPureV4DepTlv` is rejected by `decodeBehV4Tlv`, `decodeDepV4Tlv`, and
    `WrelaRoundtripV4Bundle`! -/
theorem roundtripV4_rejects_trailing_bytes :
    decodeBehV4Tlv (witnessPureV4BehTlv ++ [0x00]) = none ∧
    decodeDepV4Tlv (witnessPureV4DepTlv ++ [0x00]) = none ∧
    WrelaRoundtripV4Bundle witnessPureV4Src (witnessPureV4BehTlv ++ [0x00]) [] = false ∧
    WrelaRoundtripV4Bundle witnessPureV4WithDepSrc witnessPureV4BehTlv (witnessPureV4DepTlv ++ [0x00]) = false := by
  have hB := decodeBehV4Tlv_rejects_trailing witnessPureV4Src [] (witnessPureV4BehTlv ++ [0x00])
    0x00 [] (by decide)
  have hD := decodeDepV4Tlv_rejects_trailing witnessPureV4WithDepSrc witnessPureV4BehTlv
    (witnessPureV4DepTlv ++ [0x00]) 0x00 [] (by decide)
  exact ⟨hB.1, hD.1, hB.2, hD.2⟩

private theorem wtok_beq_self (x : WTok) : (x == x) = true := by
  cases x with
  | word d => rcases d with ⟨w0, w1, w2, w3⟩; simp [BEq.beq, instBEqWTok.beq]
  | num v => simp [BEq.beq, instBEqWTok.beq]
  | str d => rcases d with ⟨w0, w1, w2, w3⟩; simp [BEq.beq, instBEqWTok.beq]
  | child a b =>
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    simp [BEq.beq, instBEqWTok.beq]
  | op c => simp [BEq.beq, instBEqWTok.beq]
  | pun c => simp [BEq.beq, instBEqWTok.beq]

private theorem wtok_list_beq_self : ∀ (xs : List WTok), (xs == xs) = true
  | [] => rfl
  | x :: xs => by
    change (x == x && xs == xs) = true
    rw [wtok_beq_self x, wtok_list_beq_self xs]
    rfl

/-- Exact symbolic round-trip equivalence: `lexCanonV4` of `witnessPureV4Src` matches
    `unprintBehV4 witnessPureV4BehAst` without unfolding `sha256Words`. -/
theorem roundtripV4_accepts_pure_witness :
    WrelaRoundtripV4Bundle witnessPureV4Src witnessPureV4BehTlv [] = true := by
  have hDec : decodeBehV4Tlv witnessPureV4BehTlv = some witnessPureV4BehAst := rfl
  have hRaw : lexRawV4 witnessPureV4Src = some (unprintBehV4Raw witnessPureV4BehAst) := rfl
  have hLex : lexCanonV4 witnessPureV4Src = some (unprintBehV4 witnessPureV4BehAst) := by
    unfold lexCanonV4 unprintBehV4
    rw [hRaw]
    rfl
  unfold WrelaRoundtripV4Bundle
  have hSz : (witnessPureV4Src.length > CANON_V4_MAX_BYTES ||
              witnessPureV4BehTlv.length > CANON_V4_MAX_BYTES ||
              ([] : List UInt8).length > CANON_V4_MAX_BYTES) = false := rfl
  rw [hSz]
  simp only [Bool.false_eq_true, ↓reduceIte, hLex, hDec, List.isEmpty_nil]
  exact wtok_list_beq_self _

/-- Non-vacuity witness: `witnessPureV4WithDepSrc` + both TLVs passes `WrelaRoundtripV4Bundle`. -/
theorem roundtripV4_accepts_pure_with_deploy_witness :
    WrelaRoundtripV4Bundle witnessPureV4WithDepSrc witnessPureV4BehTlv witnessPureV4DepTlv = true := by
  have hDecB : decodeBehV4Tlv witnessPureV4BehTlv = some witnessPureV4BehAst := rfl
  have hDecD : decodeDepV4Tlv witnessPureV4DepTlv = some witnessPureV4DepAst := rfl
  have hRaw : lexRawV4 witnessPureV4WithDepSrc =
      some (unprintBehV4Raw witnessPureV4BehAst ++ unprintDepV4Raw witnessPureV4DepAst) := rfl
  have hLex : lexCanonV4 witnessPureV4WithDepSrc =
      some (unprintBehV4 witnessPureV4BehAst ++ unprintDepV4 witnessPureV4DepAst) := by
    unfold lexCanonV4 unprintBehV4 unprintDepV4
    rw [hRaw]
    simp [List.map_append]
  unfold WrelaRoundtripV4Bundle
  have hSz : (witnessPureV4WithDepSrc.length > CANON_V4_MAX_BYTES ||
              witnessPureV4BehTlv.length > CANON_V4_MAX_BYTES ||
              witnessPureV4DepTlv.length > CANON_V4_MAX_BYTES) = false := rfl
  rw [hSz]
  have hNonEmpty : witnessPureV4DepTlv.isEmpty = false := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, hLex, hDecB, hDecD, hNonEmpty]
  exact wtok_list_beq_self _

end WitnessTheorems

end WrelaCore.Core.CanonicalV4
