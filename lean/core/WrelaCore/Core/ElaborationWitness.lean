/-
  WrelaCore.Core.ElaborationWitness: Wave 1 (PX-15) Independent Tier 0A Source-Side
  Authoring Elaboration Witness Checker (`wrela.elab_witness.v1`).

  Trust & Soundness Discipline:
  - ZERO trust in frontend ASTs or frontend hashes: starts strictly from raw authored
    source bytes (`authoredSrc : List UInt8`), raw pinned import bytes
    (`importPins : List (String × List UInt8)`), canonical source bytes (`canonSrc`),
    behavior TLV (`behTlv`), deploy TLV (`depTlv`), and explicit `ElabWitness`.
  - Independently lexes and parses `authoredSrc`, validates pinned imports (names,
    acyclicity, raw SHA-256, canonical semantic tokens), replays all supported
    PX-14 authoring expansion rules hygienically, audits the linear `ElabStep`
    trace, and proves `WrelaRoundtripV4Bundle canonSrc behTlv depTlv = true`.
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
-/
import WrelaCore.Grammar
import WrelaCore.Core.CanonicalV4

namespace WrelaCore.Core.ElaborationWitness

open WrelaCore.Grammar
open WrelaCore.Core.CanonicalV4

/-! ============================================================================
    1. Frozen Constants & Structural Caps (`wrela.elab_witness.v1`)
    ============================================================================ -/

def ELAB_WITNESS_SCHEMA_VERSION : String := "wrela.elab_witness.v1"
def ELAB_MAX_BYTES : Nat := CANON_V4_MAX_BYTES
def ELAB_MAX_TEMPLATE_DEPTH : Nat := 32
def ELAB_MAX_INSTANTIATIONS : Nat := 64
def ELAB_MAX_PARSE_DEPTH : Nat := 64
def ELAB_EXPR_PARSE_FUEL : Nat := 128
def ELAB_MAX_STEPS : Nat := 2048
def ELAB_MAX_PKG_NAME_LEN : Nat := 128

private def hexNibble (c : Char) : Nat :=
  let n := c.toNat
  if 0x30 ≤ n && n ≤ 0x39 then n - 0x30
  else if 0x61 ≤ n && n ≤ 0x66 then n - 0x61 + 10
  else if 0x41 ≤ n && n ≤ 0x46 then n - 0x41 + 10
  else 0

private def hexBytesGo : List Char → List UInt8
  | c1 :: c2 :: rest =>
    UInt8.ofNat (hexNibble c1 * 16 + hexNibble c2) :: hexBytesGo rest
  | _ => []

/-- Compact single-node binary byte literal decoder (lowercase hex pairs) for TLV payloads. -/
def hexBytes (s : String) : List UInt8 :=
  hexBytesGo s.toList

/-! ============================================================================
    2. Public Witness Data Types (`ElabImportPin`, `ElabStep`, `ElabWitness`)
    ============================================================================ -/

/-- Pinned import package with raw source bytes and declared direct dependencies. -/
structure ElabImportPin where
  pkgName  : String
  rawBytes : List UInt8
  deps     : List String
  deriving DecidableEq, BEq, Repr

/-- Compile-time template argument (strictly types or constant integers; never executable code). -/
inductive ElabTemplateArg where
  | tyArg    (ty : CanonV4Type)
  | constArg (val : Nat)
  deriving DecidableEq, BEq, Repr

/-- Explicit, linearly checkable elaboration derivation steps (`wrela.elab_witness.v1`). -/
inductive ElabStep where
  | parseAuthored
      (declName : String)
      (declKind : String)
  | resolveImport
      (requestedName : String)
      (pkgName : String)
      (expectedTokens : List (List UInt8))
  | instantiateTemplate
      (templateName : String)
      (aliasName : String)
      (args : List ElabTemplateArg)
      (depth : Nat)
      (alphaRenames : List (String × String))
  | desugarRefinement
      (aliasName : String)
      (targetName : String)
      (predicateTokens : List RawV4Tok)
  | desugarView
      (viewName : String)
      (kind : String)
  | desugarFrameConserveMonoAssume
      (clauseKind : String)
      (detail : String)
  | emitCanonical
      (canonBeh : CanonV4Behavior)
      (canonDep : Option CanonV4Deploy)
  deriving BEq, Repr

/-- Complete linearly checkable derivation witness for `wrela.elab_witness.v1`. -/
structure ElabWitness where
  schemaVersion : String
  imports       : List ElabImportPin
  steps         : List ElabStep
  deriving BEq, Repr

/-! ============================================================================
    3. Pinned Import Package Validation, Semantic Tokenizer & Digests
    ============================================================================ -/

private def isLowerAscii (b : UInt8) : Bool := 0x61 ≤ b && b ≤ 0x7A
private def isPkgSegCont (b : UInt8) : Bool := isLowerAscii b || isAsciiDigit b || b == 0x5F

/-- Validates a dotted Wrela spec package name `[a-z][a-z0-9_]*(\.[a-z][a-z0-9_]*)*`
    (exact mirror of Tier 0A `validate_spec_package_name`). -/
def isValidPkgName (s : String) : Bool :=
  let bs := asciiBytes s
  if bs.isEmpty || bs.length > ELAB_MAX_PKG_NAME_LEN then false
  else
    let rec go (rem : List UInt8) (inSeg : Bool) (segLen : Nat) : Bool :=
      match rem with
      | [] => inSeg && segLen ≤ 64
      | b :: tl =>
        if b == 0x2E then
          if !inSeg || segLen > 64 then false else go tl false 0
        else if !inSeg then
          if isLowerAscii b then go tl true 1 else false
        else
          if isPkgSegCont b && segLen < 64 then go tl true (segLen + 1) else false
    go bs false 0

/-- Normalize authored import paths: `std.std` -> `std`, others preserved verbatim. -/
def normalizeImportPkgName (requested : String) : String :=
  if requested == "std.std" then "std" else requested

private def skipSpecComment : List UInt8 → List UInt8
  | [] => []
  | b :: tl => if b == 0x0A then tl else skipSpecComment tl

private def scanSpecString (rem : List UInt8) (acc : List UInt8) : Option (List UInt8 × List UInt8) :=
  match rem with
  | [] => none
  | 0x5C :: b :: tl => scanSpecString tl (b :: 0x5C :: acc)
  | 0x5C :: [] => none
  | 0x22 :: tl => some ((0x22 :: acc).reverse, tl)
  | b :: tl => scanSpecString tl (b :: acc)

private def scanSpecWord (rem : List UInt8) (acc : List UInt8) : List UInt8 × List UInt8 :=
  match rem with
  | b :: tl => if isIdentCont b then scanSpecWord tl (b :: acc) else (acc.reverse, rem)
  | [] => (acc.reverse, [])

private def scanSpecNum (rem : List UInt8) (acc : List UInt8) : List UInt8 × List UInt8 :=
  match rem with
  | 0x2E :: 0x2E :: tl => (acc.reverse, 0x2E :: 0x2E :: tl)
  | b :: tl =>
    if isIdentCont b || b == 0x2E then scanSpecNum tl (b :: acc)
    else (acc.reverse, rem)
  | [] => (acc.reverse, [])

private def isTwoByteSpecOp (a b : UInt8) : Bool :=
  (a == 0x2D && b == 0x3E) || (a == 0x3D && b == 0x3D) ||
  (a == 0x21 && b == 0x3D) || (a == 0x3C && b == 0x3D) ||
  (a == 0x3E && b == 0x3D) || (a == 0x3C && b == 0x3C) ||
  (a == 0x3E && b == 0x3E) || (a == 0x26 && b == 0x26) ||
  (a == 0x7C && b == 0x7C) || (a == 0x3A && b == 0x3A) ||
  (a == 0x2E && b == 0x2E) || (a == 0x2B && b == 0x3D) ||
  (a == 0x2D && b == 0x3D)

private def specTokRawGo : Nat → List UInt8 → List (Bool × List UInt8) → Option (List (Bool × List UInt8))
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | f + 1, c :: tl, acc =>
    if isWsByte c then specTokRawGo f tl acc
    else if c == 0x23 then specTokRawGo f (skipSpecComment tl) acc
    else if c == 0x2F && tl.head? == some 0x2F then specTokRawGo f (skipSpecComment tl.tail) acc
    else if c == 0x22 then
      match scanSpecString tl [0x22] with
      | some (s, rest) => specTokRawGo f rest ((true, s) :: acc)
      | none => none
    else if isIdentStart c then
      let (w, rest) := scanSpecWord tl [c]
      specTokRawGo f rest ((false, w) :: acc)
    else if isAsciiDigit c then
      let (n, rest) := scanSpecNum tl [c]
      specTokRawGo f rest ((false, n) :: acc)
    else
      match tl with
      | 0x2D :: 0x3E :: r2 =>
        if c == 0x3C then specTokRawGo f r2 ((false, [0x3C, 0x2D, 0x3E]) :: acc)
        else specTokRawGo f tl ((false, [c]) :: acc)
      | b :: r1 =>
        if isTwoByteSpecOp c b then specTokRawGo f r1 ((false, [c, b]) :: acc)
        else specTokRawGo f tl ((false, [c]) :: acc)
      | [] => specTokRawGo f [] ((false, [c]) :: acc)

private def labelKwBytes : List UInt8 := [0x6C, 0x61, 0x62, 0x65, 0x6C] -- "label"

private def stripLabelClauses : Nat → List (Bool × List UInt8) → List (List UInt8)
  | 0, _ => []
  | _, [] => []
  | f + 1, (false, w) :: (true, bs) :: rest2 =>
    if w == labelKwBytes then stripLabelClauses f rest2
    else w :: bs :: stripLabelClauses f rest2
  | f + 1, (false, w) :: rest => w :: stripLabelClauses f rest
  | f + 1, (true, bs) :: rest => bs :: stripLabelClauses f rest

/-- Exact Lean mirror of Tier 0A `tokenize_canonical_spec_source`: strips whitespace,
    `#`/`//` comments, and cosmetic `label "..."` metadata clauses, preserving all
    semantic tokens verbatim. Rejects empty or malformed package sources. -/
def tokenizeSpecPackageSemantic (rawBytes : List UInt8) : Option (List (List UInt8)) :=
  if rawBytes.length > ELAB_MAX_BYTES then none
  else
    match specTokRawGo (rawBytes.length + 1) rawBytes [] with
    | none => none
    | some raw =>
      let toks := stripLabelClauses (raw.length + 1) raw
      if toks.isEmpty then none else some toks

/-- Raw SHA-256 digest of a pinned import package's bytes (computed directly in Lean). -/
def ElabImportPin.rawSha256 (p : ElabImportPin) : Digest :=
  sha256Words p.rawBytes

private def encodeU64LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 16777216) % 256),
    UInt8.ofNat ((v / 4294967296) % 256),
    UInt8.ofNat ((v / 1099511627776) % 256),
    UInt8.ofNat ((v / 281474976710656) % 256),
    UInt8.ofNat ((v / 72057594037927936) % 256) ]

/-- Canonical semantic token digest of a pinned import package (invariant to whitespace,
    comments, and `label "..."` metadata; sensitive to every semantic token). -/
def ElabImportPin.semanticTokenDigest (p : ElabImportPin) : Option Digest :=
  (tokenizeSpecPackageSemantic p.rawBytes).map fun toks =>
    let payload := toks.foldl (fun acc t => acc ++ encodeU64LE t.length ++ t)
      (asciiBytes "wrela.spec_stdlib_semantic.v1" ++ encodeU64LE toks.length)
    sha256Words payload

/-- Verify pinned imports form a valid, duplicate-free, acyclic topological DAG with
    valid package names and valid non-empty semantic tokens. -/
def verifyImportPinsAcyclic (pins : List ElabImportPin) : Bool :=
  let rec go (rem : List ElabImportPin) (seen : List String) : Bool :=
    match rem with
    | [] => true
    | p :: tl =>
      if !isValidPkgName p.pkgName then false
      else if seen.contains p.pkgName then false
      else if !(p.deps.all (fun d => seen.contains d)) then false
      else
        match tokenizeSpecPackageSemantic p.rawBytes with
        | some _ => go tl (p.pkgName :: seen)
        | none => false
  go pins []

/-! ============================================================================
    4. Independent Authoring Lexer (`lexAuthoredV4`)
    ============================================================================ -/

inductive AuthTok where
  | word (s : String)
  | num  (v : Nat)
  | str  (s : String)
  | op   (op : CanonV4BinOp)
  | dotDot
  | colonColon
  | pun  (c : UInt8)
  deriving DecidableEq, BEq, Repr

private def bytesToStr (bs : List UInt8) : String :=
  String.ofList (bs.map (fun b => Char.ofNat b.toNat))

private def authForbiddenFloats : List (List UInt8) :=
  [ [0x4E, 0x61, 0x4E], [0x6E, 0x61, 0x6E], [0x4E, 0x41, 0x4E],
    [0x69, 0x6E, 0x66], [0x49, 0x6E, 0x66], [0x49, 0x4E, 0x46],
    [0x49, 0x6E, 0x66, 0x69, 0x6E, 0x69, 0x74, 0x79],
    [0x66, 0x33, 0x32], [0x66, 0x36, 0x34], [0x46, 0x33, 0x32],
    [0x46, 0x36, 0x34], [0x66, 0x6C, 0x6F, 0x61, 0x74],
    [0x64, 0x6F, 0x75, 0x62, 0x6C, 0x65] ]

private def rawV4TokToAuthTok : RawV4Tok → Option AuthTok
  | .word bs => some (.word (bytesToStr bs))
  | .num v   => some (.num v.toNat)
  | .str bs  => some (.str (bytesToStr bs))
  | .op c    => (CanonV4BinOp.ofCode c).map AuthTok.op
  | .pun 1   => some .dotDot
  | .pun 2   => some .colonColon
  | .pun 3   => none -- `+-` unsupported in v4 authoring
  | .pun c   => some (.pun c)

/-- Independent authoring lexer starting strictly from raw `authoredSrc : List UInt8`.
    Rejects non-ASCII, floats (`NaN`, `inf`, `f32`, `1.5`, `1e3`, `.5`), oversize
    identifiers/strings, and invalid escapes. -/
def lexAuthoredV4 (src : List UInt8) : Option (List AuthTok) :=
  match lexRawV4 src with
  | none => none
  | some rawToks => rawToks.mapM rawV4TokToAuthTok

/-! ============================================================================
    5. Authoring Surface AST (Covering All Supported PX-14 Constructs)
    ============================================================================ -/

inductive AConstExpr where
  | lit (v : Nat)
  | var (name : String)
  | add (a b : AConstExpr)
  | sub (a b : AConstExpr)
  | mul (a b : AConstExpr)
  deriving DecidableEq, BEq, Repr

inductive ATemplateParam where
  | tyParam    (name : String)
  | constParam (name : String)
  deriving DecidableEq, BEq, Repr

inductive ASortDir where
  | asc
  | desc
  deriving DecidableEq, BEq, Repr

structure AOrderKey where
  field : String
  dir   : ASortDir
  deriving DecidableEq, BEq, Repr

inductive AOrderTie where
  | fieldAsc  (f : String)
  | fieldDesc (f : String)
  | lexicographic
  | smallest
  | largest
  | unique
  | any
  deriving DecidableEq, BEq, Repr

inductive AOptDir where
  | minimize
  | maximize
  deriving DecidableEq, BEq, Repr

inductive ABestEmpty where
  | noneVal
  | reject (code : String)
  deriving DecidableEq, BEq, Repr

mutual
  inductive AType where
    | unit
    | bool
    | u8
    | u64
    | i64
    | int
    | rat
    | bitVec (w : AConstExpr)
    | bytes  (lo hi : AConstExpr)
    | seq    (elem : AType) (lo hi : AConstExpr)
    | map    (k v : AType) (cap : AConstExpr)
    | set    (elem : AType) (cap : AConstExpr)
    | result (ok err : AType)
    | option (inner : AType)
    | linear (inner : AType)
    | secret (inner : AType)
    | named  (name : String) (args : List ATemplateArg)
    | refined (base : AType) (pred : AExpr)
    deriving BEq, Repr

  inductive ATemplateArg where
    | ty    (t : AType)
    | const (c : AConstExpr)
    deriving BEq, Repr

  inductive AExpr where
    | unitLit
    | boolLit (b : Bool)
    | u64Lit  (v : Nat)
    | i64Lit  (v : Int)
    | ratLit  (num : Int) (den : Nat)
    | strLit  (s : String)
    | var     (name : String)
    | old     (name : String)
    | next    (name : String)
    | prime   (name : String)
    | field   (base : AExpr) (fname : String)
    | index   (base : AExpr) (idx : AExpr)
    | call    (func : String) (args : List AExpr)
    | unOp    (op : CanonV4UnOp) (arg : AExpr)
    | binOp   (op : CanonV4BinOp) (lhs rhs : AExpr)
    | letE    (name : String) (val body : AExpr)
    | ifE     (cond thenE elseE : AExpr)
    | matchE  (scrut : AExpr) (arms : List (String × List String × AExpr))
    | quant   (kind : CanonV4QuantKind) (varName : String) (lo hi body : AExpr)
    | comp    (elemE : AExpr) (varName : String) (src : AExpr) (flt : Option AExpr)
    | aggComp (kind : CanonV4QuantKind) (elemE : AExpr) (varName : String)
              (src : AExpr) (rangeHi : Option AExpr) (flt : Option AExpr) (groupBy : Option AExpr)
    | orderBy (src : AExpr) (keys : List AOrderKey) (tie : Option AOrderTie)
    | best    (varName : String) (domTy : AType) (explicitRange : Option (AExpr × AExpr))
              (wherePred : AExpr) (dir : AOptDir) (objs : List AExpr)
              (tie : CanonV4TiePolicy) (empty : Option ABestEmpty)
    | distinct (src : AExpr)
    | groupBy  (varName : String) (src : AExpr) (keyE : AExpr)
    deriving BEq, Repr
end

structure ATypeAlias where
  name       : String
  params     : List ATemplateParam
  baseTy     : AType
  refinement : Option AExpr
  deriving BEq, Repr

structure AParam where
  name : String
  ty   : AType
  deriving BEq, Repr

structure AViewDecl where
  name   : String
  params : List AParam
  body   : AExpr
  deriving BEq, Repr

structure AStateField where
  durability : CanonV4Durability
  name       : String
  ty         : AType
  initExpr   : AExpr
  deriving BEq, Repr

structure AEffectCall where
  name : String
  args : List AExpr
  deriving BEq, Repr

structure AHandler where
  name    : String
  params  : List AParam
  okTy    : AType
  errTy   : AType
  lets    : List (String × AExpr)
  doms    : List AExpr
  accept  : Option AExpr
  changes : Option (List String)
  emits   : List AEffectCall
  ensures : List AExpr
  assumes : List AExpr
  deriving BEq, Repr

structure ARelease where
  name    : String
  handler : String
  whenE   : AExpr
  revealE : AExpr
  deriving BEq, Repr

structure APure where
  name    : String
  params  : List AParam
  retTy   : AType
  lets    : List (String × AExpr)
  doms    : List AExpr
  accept  : Option AExpr
  ensures : List AExpr
  assumes : List AExpr
  tie     : Option CanonV4TiePolicy
  deriving BEq, Repr

structure AInstantiate where
  templateName    : String
  args            : List ATemplateArg
  aliasName       : String
  extraInvariants : List AExpr
  extraEnsures    : List AExpr
  extraAssumes    : List AExpr
  extraViews      : List AViewDecl
  deploy          : Option CanonV4Deploy
  deriving BEq, Repr

structure ATransition where
  name           : String
  localTypes     : List ATypeAlias
  views          : List AViewDecl
  states         : List AStateField
  handlers       : List AHandler
  invariants     : List AExpr
  conserves      : List AExpr
  uniques        : List AExpr
  preserves      : List AExpr
  nondecreasings : List AExpr
  nonincreasings : List AExpr
  assumes        : List AExpr
  releases       : List ARelease
  nestedInsts    : List AInstantiate
  deriving BEq, Repr

structure ABiRel where
  name   : String
  aName  : String
  aTy    : AType
  bName  : String
  bTy    : AType
  domFwd : AExpr
  domInv : AExpr
  canonA : AExpr
  canonB : AExpr
  rel    : AExpr
  deriving BEq, Repr

structure ACompose where
  name       : String
  children   : List CanonV4Child
  routes     : List CanonV4Route
  invariants : List AExpr
  deriving BEq, Repr

inductive ABehavior where
  | pure       (p : APure)
  | transition (t : ATransition)
  | birel      (b : ABiRel)
  | compose    (c : ACompose)
  deriving BEq, Repr

structure ATemplate where
  name   : String
  params : List ATemplateParam
  body   : ABehavior
  deriving BEq, Repr

structure AFile where
  isCanonicalHeader : Bool
  imports           : List String
  typeAliases       : List ATypeAlias
  views             : List AViewDecl
  templates         : List ATemplate
  instantiations    : List AInstantiate
  behaviors         : List ABehavior
  deploy            : Option CanonV4Deploy
  deriving BEq, Repr

/-! ============================================================================
    6. Independent Total Recursive-Descent Parser (`parseAuthoredV4`)
    ============================================================================ -/


private def pIdent : List AuthTok → Option (String × List AuthTok)
  | .word s :: rest => some (s, rest)
  | _ => none

private def pKw (kw : String) : List AuthTok → Option (List AuthTok)
  | .word s :: rest => if s == kw then some rest else none
  | _ => none

private def pPun (c : UInt8) : List AuthTok → Option (List AuthTok)
  | .pun b :: rest => if b == c then some rest else none
  | _ => none

private def pOp (op : CanonV4BinOp) : List AuthTok → Option (List AuthTok)
  | .op o :: rest => if o == op then some rest else none
  | _ => none

private def pNum : List AuthTok → Option (Nat × List AuthTok)
  | .num v :: rest => some (v, rest)
  | _ => none

private def pStr : List AuthTok → Option (String × List AuthTok)
  | .str s :: rest => some (s, rest)
  | _ => none

private def skipOptSemi : List AuthTok → List AuthTok
  | .pun 0x3B :: rest => rest
  | ts => ts

private def pConstAddLoop (pSub : List AuthTok → Option (AConstExpr × List AuthTok)) :
    Nat → AConstExpr → List AuthTok → Option (AConstExpr × List AuthTok)
  | 0, _, _ => none
  | f + 1, acc, .op .add :: r => do
    let (rhs, r2) ← pSub r
    pConstAddLoop pSub f (.add acc rhs) r2
  | f + 1, acc, .op .sub :: r => do
    let (rhs, r2) ← pSub r
    pConstAddLoop pSub f (.sub acc rhs) r2
  | _, acc, rem => some (acc, rem)

private def pConstMulLoop (pSub : List AuthTok → Option (AConstExpr × List AuthTok)) :
    Nat → AConstExpr → List AuthTok → Option (AConstExpr × List AuthTok)
  | 0, _, _ => none
  | f + 1, acc, .op .mul :: r => do
    let (rhs, r2) ← pSub r
    pConstMulLoop pSub f (.mul acc rhs) r2
  | _, acc, rem => some (acc, rem)

mutual
  private def pConstExpr : Nat → List AuthTok → Option (AConstExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pConstMul d ts
      pConstAddLoop (pConstMul d) 16 lhs r1

  private def pConstMul : Nat → List AuthTok → Option (AConstExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pConstAtom d ts
      pConstMulLoop (pConstAtom d) 16 lhs r1

  private def pConstAtom : Nat → List AuthTok → Option (AConstExpr × List AuthTok)
    | 0, _ => none
    | _ + 1, .num v :: rest => some (.lit v, rest)
    | _ + 1, .word s :: rest => some (.var s, rest)
    | d + 1, .pun 0x28 :: rest => do
      let (e, r1) ← pConstExpr d rest
      let r2 ← pPun 0x29 r1
      some (e, r2)
    | _, _ => none
end

private def pTiePolicy : List AuthTok → Option (CanonV4TiePolicy × List AuthTok)
  | .word "any" :: r => some (.any, r)
  | .word "smallest" :: r => some (.smallest, r)
  | .word "largest" :: r => some (.largest, r)
  | .word "lexicographic" :: r => some (.lexicographic, r)
  | .word "unique" :: r => some (.unique, r)
  | _ => none

private def pOrderTie : List AuthTok → Option (AOrderTie × List AuthTok)
  | .word "lexicographic" :: r => some (.lexicographic, r)
  | .word "smallest" :: r => some (.smallest, r)
  | .word "largest" :: r => some (.largest, r)
  | .word "unique" :: r => some (.unique, r)
  | .word "any" :: r => some (.any, r)
  | .word s :: r =>
    if s.endsWith "_asc" && s.length > 4 then
      some (.fieldAsc (String.ofList (s.toList.take (s.toList.length - 4))), r)
    else if s.endsWith "_desc" && s.length > 5 then
      some (.fieldDesc (String.ofList (s.toList.take (s.toList.length - 5))), r)
    else
      match r with
      | .word "asc" :: r2 => some (.fieldAsc s, r2)
      | .word "desc" :: r2 => some (.fieldDesc s, r2)
      | _ => some (.fieldAsc s, r)
  | _ => none

private def pTemplateParams (ts : List AuthTok) : Option ((List ATemplateParam) × List AuthTok) := do
  let r0 ← pOp .lt ts
  let rec go (f : Nat) (rem : List AuthTok) (acc : List ATemplateParam) : Option ((List ATemplateParam) × List AuthTok) :=
    match f with
    | 0 => none
    | f' + 1 =>
      match rem with
      | .op .gt :: rEnd => some (acc.reverse, rEnd)
      | .word "const" :: .word nm :: .pun 0x3A :: .word "U64" :: r1 =>
        match r1 with
        | .pun 0x2C :: r2 => go f' r2 (.constParam nm :: acc)
        | .op .gt :: rEnd => some ((.constParam nm :: acc).reverse, rEnd)
        | _ => none
      | .word nm :: r1 =>
        let r1' := match r1 with
          | .pun 0x3A :: .word "Type" :: r2 => r2
          | _ => r1
        match r1' with
        | .pun 0x2C :: r2 => go f' r2 (.tyParam nm :: acc)
        | .op .gt :: rEnd => some ((.tyParam nm :: acc).reverse, rEnd)
        | _ => none
      | _ => none
  go 64 r0 []

private def isOrderKeyEnd : List AuthTok → Bool
  | .pun 0x29 :: _ | .pun 0x2C :: _ => true
  | _ => false

private def parseCommaSep {α : Type} (fuel : Nat) (closeTok : AuthTok)
    (elem : List AuthTok → Option (α × List AuthTok)) (ts : List AuthTok) : Option ((List α) × List AuthTok) :=
  match ts with
  | t :: rest =>
    if t == closeTok then some ([], rest)
    else
      let rec go (f : Nat) (rem : List AuthTok) (acc : List α) : Option ((List α) × List AuthTok) :=
        match f with
        | 0 => none
        | f' + 1 => do
          let (x, r1) ← elem rem
          match r1 with
          | .pun 0x2C :: r2 => go f' r2 (x :: acc)
          | t' :: rEnd => if t' == closeTok then some ((x :: acc).reverse, rEnd) else none
          | [] => none
      go fuel ts []
  | [] => none

private def parseExprList (fuel : Nat) (closeTok : AuthTok)
    (pE : List AuthTok → Option (AExpr × List AuthTok)) (ts : List AuthTok) : Option ((List AExpr) × List AuthTok) :=
  parseCommaSep fuel closeTok pE ts

private def isQuantKw : String → Option CanonV4QuantKind
  | "forall" => some .forallQ
  | "exists" => some .existsQ
  | "sum"    => some .sumQ
  | "count"  => some .countQ
  | _        => none

private def pOrderKeys (ts : List AuthTok) : Option ((List AOrderKey) × List AuthTok) :=
  match ts with
  | .pun 0x28 :: r =>
    let rec go (f : Nat) (rem : List AuthTok) (acc : List AOrderKey) : Option ((List AOrderKey) × List AuthTok) :=
      match f with
      | 0 => none
      | f' + 1 => do
        let (fld, r1) ← pIdent rem
        let (dir, r2) := match r1 with
          | .word "asc" :: ra => (ASortDir.asc, ra)
          | .word "desc" :: ra => (ASortDir.desc, ra)
          | _ => (ASortDir.asc, r1)
        match r2 with
        | .pun 0x2C :: r3 => go f' r3 ({ field := fld, dir } :: acc)
        | .pun 0x29 :: rEnd => some (({ field := fld, dir } :: acc).reverse, rEnd)
        | _ => none
    go 32 r []
  | .word fld :: r1 =>
    let (dir, r2) := match r1 with
      | .word "asc" :: ra => (ASortDir.asc, ra)
      | .word "desc" :: ra => (ASortDir.desc, ra)
      | _ => (ASortDir.asc, r1)
    some ([{ field := fld, dir }], r2)
  | _ => none

private def parseBinOpLoop (ops : List CanonV4BinOp)
    (pSub : List AuthTok → Option (AExpr × List AuthTok)) :
    Nat → AExpr → List AuthTok → Option (AExpr × List AuthTok)
  | 0, _, _ => none
  | f + 1, acc, .op op :: r =>
    if ops.contains op then do
      let (rhs, r2) ← pSub r
      parseBinOpLoop ops pSub f (.binOp op acc rhs) r2
    else some (acc, .op op :: r)
  | _, acc, rem => some (acc, rem)

private def parseMulLoop (pSub : List AuthTok → Option (AExpr × List AuthTok)) :
    Nat → AExpr → List AuthTok → Option (AExpr × List AuthTok)
  | 0, _, _ => none
  | f + 1, acc, .op .mul :: r => do
    let (rhs, r2) ← pSub r
    parseMulLoop pSub f (.binOp .mul acc rhs) r2
  | f + 1, acc, .op .div :: r => do
    let (rhs, r2) ← pSub r
    match acc, rhs with
    | .u64Lit n, .u64Lit den =>
      if den == 0 then none
      else
        let g := Nat.gcd n den
        parseMulLoop pSub f (.ratLit ((n / g : Nat) : Int) (den / g)) r2
    | _, _ => parseMulLoop pSub f (.binOp .div acc rhs) r2
  | f + 1, acc, .op .mod :: r => do
    let (rhs, r2) ← pSub r
    parseMulLoop pSub f (.binOp .mod acc rhs) r2
  | _, acc, rem => some (acc, rem)

private def parsePostfixLoop (pE : List AuthTok → Option (AExpr × List AuthTok)) :
    Nat → AExpr → List AuthTok → Option (AExpr × List AuthTok)
  | 0, _, _ => none
  | f + 1, acc, .pun 0x2E :: .word fnm :: r =>
    parsePostfixLoop pE f (.field acc fnm) r
  | f + 1, acc, .pun 0x5B :: r => do
    let (idx, r2) ← pE r
    let r3 ← pPun 0x5D r2
    parsePostfixLoop pE f (.index acc idx) r3
  | _, acc, rem => some (acc, rem)

private def parseTemplateArgsLoop
    (pC : List AuthTok → Option (AConstExpr × List AuthTok))
    (pT : List AuthTok → Option (AType × List AuthTok)) :
    Nat → List AuthTok → List ATemplateArg → Option ((List ATemplateArg) × List AuthTok)
  | 0, _, _ => none
  | _, .op .gt :: rEnd, acc => some (acc.reverse, rEnd)
  | f + 1, rem, acc => do
    let (arg, r1) ←
      match rem with
      | .num _ :: _ | .pun 0x28 :: _ => do
        let (ce, ra) ← pC rem
        some (.const ce, ra)
      | _ => do
        let (ty, ra) ← pT rem
        some (.ty ty, ra)
    match r1 with
    | .pun 0x2C :: r2 => parseTemplateArgsLoop pC pT f r2 (arg :: acc)
    | .op .gt :: rEnd => some ((arg :: acc).reverse, rEnd)
    | _ => none

private def parseMatchArmsLoop (pE : List AuthTok → Option (AExpr × List AuthTok)) :
    Nat → List AuthTok → List (String × List String × AExpr) →
    Option ((List (String × List String × AExpr)) × List AuthTok)
  | 0, _, _ => none
  | _, .pun 0x7D :: rEnd, acc => if acc.isEmpty then none else some (acc.reverse, rEnd)
  | f + 1, .word ctor :: r1, acc => do
    let (binds, r2) ← match r1 with
      | .pun 0x28 :: rb => parseCommaSep 16 (.pun 0x29) pIdent rb
      | _ => some ([], r1)
    let r3 ← pOp .imp r2
    let (bd, r4) ← pE r3
    parseMatchArmsLoop pE f (skipOptSemi r4) ((ctor, binds, bd) :: acc)
  | _, _, _ => none

mutual
  private def pType : Nat → List AuthTok → Option (AType × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (base, r1) ← pTypeBase d ts
      match r1 with
      | .word "where" :: r2 => do
        let (pred, r3) ← pExpr d r2
        some (.refined base pred, r3)
      | _ => some (base, r1)

  private def pTypeBase : Nat → List AuthTok → Option (AType × List AuthTok)
    | 0, _ => none
    | _ + 1, .word "Unit" :: r => some (.unit, r)
    | _ + 1, .word "Bool" :: r => some (.bool, r)
    | _ + 1, .word "U8" :: r => some (.u8, r)
    | _ + 1, .word "U64" :: r => some (.u64, r)
    | _ + 1, .word "I64" :: r => some (.i64, r)
    | _ + 1, .word "Int" :: r => some (.int, r)
    | _ + 1, .word "Rat" :: r => some (.rat, r)
    | d + 1, .word "BitVec" :: .op .lt :: r => do
      let (w, r1) ← pConstExpr d r
      let r2 ← pOp .gt r1
      some (.bitVec w, r2)
    | d + 1, .word "Bytes" :: .pun 0x5B :: r => do
      let (lo, r1) ← pConstExpr d r
      match r1 with
      | .dotDot :: r2 => do
        let (hi, r3) ← pConstExpr d r2
        let r4 ← pPun 0x5D r3
        some (.bytes lo hi, r4)
      | .pun 0x5D :: r2 => some (.bytes lo lo, r2)
      | _ => none
    | d + 1, .word "Seq" :: .op .lt :: r => do
      let (el, r1) ← pType d r
      let r2 ← pOp .gt r1
      let r3 ← pPun 0x5B r2
      let (lo, r4) ← pConstExpr d r3
      match r4 with
      | .dotDot :: r5 => do
        let (hi, r6) ← pConstExpr d r5
        let r7 ← pPun 0x5D r6
        some (.seq el lo hi, r7)
      | .pun 0x5D :: r5 => some (.seq el lo lo, r5)
      | _ => none
    | d + 1, .word "Map" :: .op .lt :: r => do
      let (k, r1) ← pType d r
      let r2 ← pPun 0x2C r1
      let (v, r3) ← pType d r2
      let r4 ← pOp .gt r3
      let r5 ← pPun 0x5B r4
      let (cap, r6) ← pConstExpr d r5
      let r7 ← pPun 0x5D r6
      some (.map k v cap, r7)
    | d + 1, .word "Set" :: .op .lt :: r => do
      let (el, r1) ← pType d r
      let r2 ← pOp .gt r1
      let r3 ← pPun 0x5B r2
      let (cap, r4) ← pConstExpr d r3
      let r5 ← pPun 0x5D r4
      some (.set el cap, r5)
    | d + 1, .word "Result" :: .op .lt :: r => do
      let (okT, r1) ← pType d r
      let r2 ← pPun 0x2C r1
      let (errT, r3) ← pType d r2
      let r4 ← pOp .gt r3
      some (.result okT errT, r4)
    | d + 1, .word "Option" :: .op .lt :: r => do
      let (inn, r1) ← pType d r
      let r2 ← pOp .gt r1
      some (.option inn, r2)
    | d + 1, .word "linear" :: r => do
      let (inn, r1) ← pType d r
      some (.linear inn, r1)
    | d + 1, .word "secret" :: r => do
      let (inn, r1) ← pType d r
      some (.secret inn, r1)
    | d + 1, .word nm :: .op .lt :: r => do
      let (args, r1) ← pTemplateArgs d r
      some (.named nm args, r1)
    | _ + 1, .word nm :: r => some (.named nm [], r)
    | _, _ => none

  private def pTemplateArgs : Nat → List AuthTok → Option ((List ATemplateArg) × List AuthTok)
    | 0, _ => none
    | d + 1, ts => parseTemplateArgsLoop (pConstExpr d) (pType d) 64 ts []

  private def pExpr : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => pOrderBy d ts

  private def pOrderBy : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (e, r1) ← pIff d ts
      match r1 with
      | .word "order" :: .word "by" :: r2 => do
        let (keys, r3) ← pOrderKeys r2
        let (tie, r4) ← match r3 with
          | .word "tie" :: r3' => do
            let (t, r3'') ← pOrderTie r3'
            some (some t, r3'')
          | _ => some (none, r3)
        some (.orderBy e keys tie, r4)
      | _ => some (e, r1)

  private def pIff : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pImp d ts
      parseBinOpLoop [.iff] (pImp d) 32 lhs r1

  private def pImp : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pOr d ts
      match r1 with
      | .op .imp :: r2 => do
        let (rhs, r3) ← pImp d r2
        some (.binOp .imp lhs rhs, r3)
      | _ => some (lhs, r1)

  private def pOr : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pAnd d ts
      parseBinOpLoop [.or] (pAnd d) 32 lhs r1

  private def pAnd : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pCmp d ts
      parseBinOpLoop [.and] (pCmp d) 32 lhs r1

  private def pCmp : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pBitOr d ts
      match r1 with
      | .op op :: r2 =>
        if op == .eq || op == .ne || op == .lt || op == .le || op == .gt || op == .ge then do
          let (rhs, r3) ← pBitOr d r2
          some (.binOp op lhs rhs, r3)
        else some (lhs, r1)
      | _ => some (lhs, r1)

  private def pBitOr : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pBitXor d ts
      parseBinOpLoop [.bitOr] (pBitXor d) 32 lhs r1

  private def pBitXor : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pBitAnd d ts
      parseBinOpLoop [.bitXor] (pBitAnd d) 32 lhs r1

  private def pBitAnd : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pShift d ts
      parseBinOpLoop [.bitAnd] (pShift d) 32 lhs r1

  private def pShift : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pAdd d ts
      parseBinOpLoop [.shl, .shr] (pAdd d) 32 lhs r1

  private def pAdd : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pMul d ts
      parseBinOpLoop [.add, .sub] (pMul d) 32 lhs r1

  private def pMul : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (lhs, r1) ← pUnary d ts
      parseMulLoop (pUnary d) 32 lhs r1

  private def pUnary : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, .pun 0x21 :: r => do
      let (e, r1) ← pUnary d r
      some (.unOp .not e, r1)
    | d + 1, .pun 0x7E :: r => do
      let (e, r1) ← pUnary d r
      some (.unOp .bitNot e, r1)
    | d + 1, .op .sub :: r => do
      let (e, r1) ← pUnary d r
      some (.unOp .neg e, r1)
    | d + 1, ts => pPostfix d ts

  private def pPostfix : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (base, r1) ← pAtom d ts
      parsePostfixLoop (pExpr d) 32 base r1

  private def pAtom : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | _ + 1, .pun 0x28 :: .pun 0x29 :: r => some (.unitLit, r)
    | _ + 1, .word "true" :: r => some (.boolLit true, r)
    | _ + 1, .word "false" :: r => some (.boolLit false, r)
    | _ + 1, .num v :: r => some (.u64Lit v, r)
    | _ + 1, .str s :: r => some (.strLit s, r)
    | _ + 1, .word "i64" :: .pun 0x28 :: .op .sub :: .num v :: .pun 0x29 :: r =>
      some (.i64Lit (-(v : Int)), r)
    | _ + 1, .word "i64" :: .pun 0x28 :: .num v :: .pun 0x29 :: r =>
      some (.i64Lit (v : Int), r)
    | _ + 1, .word "rat" :: .pun 0x28 :: r => do
      let (neg, r1) := match r with | .op .sub :: ra => (true, ra) | _ => (false, r)
      let (n, r2) ← pNum r1
      let r3 ← pOp .div r2
      let (den, r4) ← pNum r3
      let r5 ← pPun 0x29 r4
      if den == 0 then none
      else
        let g := Nat.gcd n den
        let numI : Int := if neg then -((n / g : Nat) : Int) else ((n / g : Nat) : Int)
        let denN := if n == 0 then 1 else den / g
        some (.ratLit numI denN, r5)
    | _ + 1, .word "old" :: .pun 0x28 :: .word nm :: .pun 0x29 :: r => some (.old nm, r)
    | _ + 1, .word "next" :: .pun 0x28 :: .word nm :: .pun 0x29 :: r => some (.next nm, r)
    | d + 1, .word "distinct" :: .pun 0x28 :: r => do
      let (src, r1) ← pExpr d r
      let r2 ← pPun 0x29 r1
      some (.distinct src, r2)
    | d + 1, .word "let" :: .word nm :: .pun 0x3D :: r => do
      let (v, r1) ← pExpr d r
      let r2 ← pKw "in" r1
      let (b, r3) ← pExpr d r2
      some (.letE nm v b, r3)
    | d + 1, .word "if" :: r => do
      let (c, r1) ← pExpr d r
      let r2 ← pKw "then" r1
      let (t, r3) ← pExpr d r2
      let r4 ← pKw "else" r3
      let (e, r5) ← pExpr d r4
      some (.ifE c t e, r5)
    | d + 1, .word "match" :: r => do
      let (sc, r1) ← match r with
        | .pun 0x28 :: ra => do
          let (e, rb) ← pExpr d ra
          let rc ← pPun 0x29 rb
          some (e, rc)
        | _ => pExpr d r
      let r2 ← pPun 0x7B r1
      let (arms, r3) ← pMatchArms d r2
      some (.matchE sc arms, r3)
    | d + 1, .word "best" :: .pun 0x7B :: r => pBest d r
    | d + 1, .pun 0x5B :: r => do
      let (el, r1) ← pExpr d r
      let r2 ← pKw "for" r1
      let (v, r3) ← pIdent r2
      let r4 ← pKw "in" r3
      let (src, r5) ← pExpr d r4
      let (flt, r6) ← match r5 with
        | .word "where" :: rf => do
          let (fE, rf2) ← pExpr d rf
          some (some fE, rf2)
        | _ => some (none, r5)
      let r7 ← pPun 0x5D r6
      some (.comp el v src flt, r7)
    | d + 1, .pun 0x28 :: r => do
      let (e, r1) ← pExpr d r
      let r2 ← pPun 0x29 r1
      some (e, r2)
    | d + 1, .word kw :: r =>
      match isQuantKw kw, r with
      | some qk, .pun 0x28 :: _ => pQuantOrAgg d qk r
      | some qk, .word _ :: .word "in" :: _ => pQuantOrAgg d qk r
      | _, _ =>
        match r with
        | .pun 0x28 :: r1 => do
          let (args, r2) ← parseExprList 64 (.pun 0x29) (pExpr d) r1
          some (.call kw args, r2)
        | .pun 0x27 :: r1 => some (.prime kw, r1)
        | _ => some (.var kw, r)
    | _, _ => none

  private def pQuantOrAgg : Nat → CanonV4QuantKind → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _, _ => none
    | d + 1, qk, .pun 0x28 :: r =>
      match r with
      | .word v :: .word "in" :: r1 => do
        let (lo, r2) ← pExpr d r1
        match r2 with
        | .dotDot :: r3 => do
          let (hi, r4) ← pExpr d r3
          let r5 ← pPun 0x3A r4
          let (bd, r6) ← pExpr d r5
          let r7 ← pPun 0x29 r6
          some (.quant qk v lo hi bd, r7)
        | _ => none
      | _ =>
        if qk == .sumQ || qk == .countQ then do
          let (el, r1) ← pExpr d r
          let r2 ← pKw "for" r1
          let (v, r3) ← pIdent r2
          let r4 ← pKw "in" r3
          let (src, r5) ← pExpr d r4
          let (rhi, r6) ← match r5 with
            | .dotDot :: rh => do
              let (hi, rh2) ← pExpr d rh
              some (some hi, rh2)
            | _ => some (none, r5)
          let (flt, r7) ← match r6 with
            | .word "where" :: rf => do
              let (fE, rf2) ← pExpr d rf
              some (some fE, rf2)
            | _ => some (none, r6)
          let (grp, r8) ← match r7 with
            | .word "group" :: .word "by" :: rg => do
              let (gE, rg2) ← pExpr d rg
              some (some gE, rg2)
            | _ => some (none, r7)
          let r9 ← pPun 0x29 r8
          some (.aggComp qk el v src rhi flt grp, r9)
        else none
    | d + 1, qk, .word v :: .word "in" :: r => do
      let (lo, r1) ← pExpr d r
      match r1 with
      | .dotDot :: r2 => do
        let (hi, r3) ← pExpr d r2
        let r4 ← pPun 0x3A r3
        let (bd, r5) ← pExpr d r4
        some (.quant qk v lo hi bd, r5)
      | _ => none
    | _, _, _ => none

  private def pBest : Nat → List AuthTok → Option (AExpr × List AuthTok)
    | 0, _ => none
    | d + 1, ts => do
      let (v, r1) ← pIdent ts
      let (domTy, expRange, r2) ← match r1 with
        | .pun 0x3A :: rt => do
          let (ty, rt2) ← pType d rt
          some (ty, none, rt2)
        | .word "in" :: rr => do
          let (lo, rr1) ← pExpr d rr
          match rr1 with
          | .dotDot :: rr2 => do
            let (hi, rr3) ← pExpr d rr2
            some (.u64, some (lo, hi), rr3)
          | _ => none
        | _ => none
      let (wp, r3) ← match r2 with
        | .word "where" :: rw => pExpr d rw
        | _ => some (.boolLit true, r2)
      let (dir, r4) ← match r3 with
        | .word "minimize" :: rm => some (AOptDir.minimize, rm)
        | .word "maximize" :: rm => some (AOptDir.maximize, rm)
        | _ => none
      let (objs, r5) ← match r4 with
        | .pun 0x28 :: ro => parseExprList 16 (.pun 0x29) (pExpr d) ro
        | _ => do
          let (o1, ro) ← pExpr d r4
          some ([o1], ro)
      let r6 ← pKw "tie" r5
      let (tie, r7) ← pTiePolicy r6
      let (empty, r8) ← match r7 with
        | .word "empty" :: .word "None" :: re => some (some .noneVal, re)
        | .word "empty" :: .word "Reject" :: .pun 0x28 :: .word code :: .pun 0x29 :: re =>
          some (some (.reject code), re)
        | .word "empty" :: .word code :: re => some (some (.reject code), re)
        | _ => some (none, r7)
      let r9 ← pPun 0x7D r8
      some (.best v domTy expRange wp dir objs tie empty, r9)

  private def pMatchArms : Nat → List AuthTok → Option ((List (String × List String × AExpr) × List AuthTok))
    | 0, _ => none
    | d + 1, ts => parseMatchArmsLoop (pExpr d) 64 ts []
end

private def pParam (ts : List AuthTok) : Option (AParam × List AuthTok) := do
  let (nm, r1) ← pIdent ts
  let r2 ← pPun 0x3A r1
  let (ty, r3) ← pType ELAB_EXPR_PARSE_FUEL r2
  some ({ name := nm, ty }, r3)

private def pParams (ts : List AuthTok) : Option ((List AParam) × List AuthTok) := do
  let r0 ← pPun 0x28 ts
  parseCommaSep 64 (.pun 0x29) pParam r0

private def pTypeAlias (ts : List AuthTok) : Option (ATypeAlias × List AuthTok) := do
  let r0 ← pKw "type" ts
  let (nm, r1) ← pIdent r0
  let (params, r2) ← match r1 with
    | .op .lt :: _ => pTemplateParams r1
    | _ => some ([], r1)
  let r3 ← pPun 0x3D r2
  let (ty, r4) ← pType ELAB_EXPR_PARSE_FUEL r3
  let r5 := skipOptSemi r4
  match ty with
  | .refined base pred => some ({ name := nm, params, baseTy := base, refinement := some pred }, r5)
  | base => some ({ name := nm, params, baseTy := base, refinement := none }, r5)

private def pViewDecl (ts : List AuthTok) : Option (AViewDecl × List AuthTok) := do
  let r0 ← pKw "view" ts
  let (nm, r1) ← pIdent r0
  let (params, r2) ← pParams r1
  let r3 ← pPun 0x3D r2
  let (body, r4) ← pExpr ELAB_EXPR_PARSE_FUEL r3
  some ({ name := nm, params, body }, skipOptSemi r4)

private def isLowerHex64 (s : String) : Bool :=
  let bs := asciiBytes s
  bs.length == 64 && bs.all (fun b => (0x30 ≤ b && b ≤ 0x39) || (0x61 ≤ b && b ≤ 0x66))

private def insertSortedKV (kv : String × String) : List (String × String) → List (String × String)
  | [] => [kv]
  | x :: xs => if kv.1 < x.1 then kv :: x :: xs else x :: insertSortedKV kv xs

private def pStepBudget (ts : List AuthTok) : Option (CanonV4StepBudget × List AuthTok) := do
  let (linNum, r1) ← pNum ts
  let (linDen, hasDiv, r2) ← match r1 with
    | .op .div :: r1' => do
      let (d, r1'') ← pNum r1'
      if d == 0 then none else some (d, true, r1'')
    | _ => some (1, false, r1)
  match r2 with
  | .op .mul :: .word "n" :: r3 =>
    let rec go (f : Nat) (rem : List AuthTok)
        (logM quadM constM : Option Nat) : Option (CanonV4StepBudget × List AuthTok) :=
      match f, rem with
      | 0, _ => none
      | f' + 1, .op .add :: .num coeff :: rTerm =>
        match rTerm with
        | .op .mul :: .word "log2" :: .pun 0x28 :: .word "n" :: .pun 0x29 :: rNext =>
          if logM.isSome then none else go f' rNext (some coeff) quadM constM
        | .op .mul :: .word "n" :: .op .bitXor :: .num 2 :: rNext =>
          if quadM.isSome then none else go f' rNext logM (some coeff) constM
        | .op .mul :: _ => none
        | rNext =>
          if constM.isSome then none else go f' rNext logM quadM (some coeff)
      | _, rem' =>
        some ({ linNum, linDen, logMul := logM.getD 0, quadMul := quadM.getD 0,
                constVal := constM.getD 0 }, rem')
    go 8 r3 none none none
  | .op .mul :: _ => none
  | _ =>
    if hasDiv then none
    else some ({ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := linNum }, r2)

private def pDeploy (ts : List AuthTok) : Option (CanonV4Deploy × List AuthTok) := do
  let r0 ← pKw "deploy" ts
  let r1 ← pPun 0x7B r0
  let rec go (f : Nat) (rem : List AuthTok)
      (chkVer : Option Nat) (tgt : Option String) (bud : Option CanonV4StepBudget)
      (maxEff maxMem : Option Nat) (mm : Option CanonV4MemoryMode)
      (extras : List (String × String)) : Option (CanonV4Deploy × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | _, .pun 0x7D :: rEnd =>
      match tgt, bud with
      | some t, some b =>
        let cv := chkVer.getD CANON_V4_CHECKER_VERSION
        if cv != CANON_V4_CHECKER_VERSION || b.linDen == 0 then none
        else some ({ checkerVersion := cv, target := t, stepBudget := b,
                     maxEffects := maxEff.getD 0, maxMemBytes := maxMem.getD 65536,
                     memoryMode := mm.getD .privateV1, extraConstraints := extras }, rEnd)
      | _, _ => none
    | f' + 1, .word "checker_version" :: .num v :: r =>
      if chkVer.isSome then none
      else go f' (skipOptSemi r) (some v) tgt bud maxEff maxMem mm extras
    | f' + 1, .word "target" :: .word t :: r =>
      if tgt.isSome then none
      else go f' (skipOptSemi r) chkVer (some t) bud maxEff maxMem mm extras
    | f' + 1, .word "budget" :: .word "steps" :: .op .le :: r => do
      if bud.isSome then none
      else do
        let (b, r') ← pStepBudget r
        go f' (skipOptSemi r') chkVer tgt (some b) maxEff maxMem mm extras
    | f' + 1, .word "max_effects" :: .op .le :: .num v :: r =>
      if maxEff.isSome then none
      else go f' (skipOptSemi r) chkVer tgt bud (some v) maxMem mm extras
    | f' + 1, .word "max_mem_bytes" :: .op .le :: .num v :: r =>
      if maxMem.isSome then none
      else go f' (skipOptSemi r) chkVer tgt bud maxEff (some v) mm extras
    | f' + 1, .word "memory_mode" :: .word "private_v1" :: r =>
      if mm.isSome then none
      else go f' (skipOptSemi r) chkVer tgt bud maxEff maxMem (some .privateV1) extras
    | f' + 1, .word "memory_mode" :: .word "shared_regions_v1" :: r =>
      if mm.isSome then none
      else go f' (skipOptSemi r) chkVer tgt bud maxEff maxMem (some .sharedRegionsV1) extras
    | f' + 1, .word "constraint" :: .word k :: .pun 0x3D :: .str v :: r =>
      if extras.any (fun p => p.1 == k) then none
      else go f' (skipOptSemi r) chkVer tgt bud maxEff maxMem mm (insertSortedKV (k, v) extras)
    | _, _ => none
  go 64 r1 none none none none none none []

private def pPure (ts : List AuthTok) : Option (APure × List AuthTok) := do
  let r0 ← match ts with
    | .word "pure" :: r => some r
    | .word "spec" :: r => some r
    | _ => none
  let (nm, r1) ← pIdent r0
  let (params, r2) ← pParams r1
  let r3 ← pOp .imp r2
  let (retTy, r4) ← pType ELAB_EXPR_PARSE_FUEL r3
  let r5 ← pPun 0x7B r4
  let rec go (f : Nat) (rem : List AuthTok)
      (lets : List (String × AExpr)) (doms : List AExpr) (acc : Option AExpr)
      (ens : List AExpr) (asms : List AExpr) (tie : Option CanonV4TiePolicy) : Option (APure × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | _, .pun 0x7D :: rEnd =>
      some ({ name := nm, params, retTy, lets := lets.reverse, doms := doms.reverse,
              accept := acc, ensures := ens.reverse, assumes := asms.reverse, tie }, rEnd)
    | f' + 1, .word "let" :: .word ln :: .pun 0x3D :: r => do
      let (v, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') ((ln, v) :: lets) doms acc ens asms tie
    | f' + 1, .word "dom" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets (e :: doms) acc ens asms tie
    | f' + 1, .word "require" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets (e :: doms) acc ens asms tie
    | f' + 1, .word "accept" :: .word "iff" :: r => do
      if acc.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') lets doms (some e) ens asms tie
    | f' + 1, .word "ensure" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets doms acc (e :: ens) asms tie
    | f' + 1, .word "assume" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets doms acc ens (e :: asms) tie
    | f' + 1, .word "tie" :: r => do
      if tie.isSome then none
      else do
        let (tp, r') ← pTiePolicy r
        go f' (skipOptSemi r') lets doms acc ens asms (some tp)
    | _, _ => none
  go 128 r5 [] [] none [] [] none

private def pIdentListNoParen (ts : List AuthTok) : List String × List AuthTok :=
  let rec go (f : Nat) (rem : List AuthTok) (acc : List String) : List String × List AuthTok :=
    match f, rem with
    | 0, _ => (acc.reverse, rem)
    | f' + 1, .word nm :: .pun 0x2C :: r => go f' r (nm :: acc)
    | _, .word nm :: r =>
      if nm == "dom" || nm == "require" || nm == "accept" || nm == "emit" || nm == "ensure" ||
         nm == "assume" || nm == "let" || nm == "changes" then
        (acc.reverse, rem)
      else ((nm :: acc).reverse, r)
    | _, _ => (acc.reverse, rem)
  go 64 ts []

private def pHandler (ts : List AuthTok) : Option (AHandler × List AuthTok) := do
  let r0 ← pKw "on" ts
  let (nm, r1) ← pIdent r0
  let (params, r2) ← pParams r1
  let r3 ← pOp .imp r2
  let r4 ← pKw "Result" r3
  let r5 ← pOp .lt r4
  let (okTy, r6) ← pType ELAB_EXPR_PARSE_FUEL r5
  let r7 ← pPun 0x2C r6
  let (errTy, r8) ← pType ELAB_EXPR_PARSE_FUEL r7
  let r9 ← pOp .gt r8
  let r10 ← pPun 0x7B r9
  let rec go (f : Nat) (rem : List AuthTok)
      (lets : List (String × AExpr)) (doms : List AExpr) (acc : Option AExpr)
      (ch : Option (List String)) (ems : List AEffectCall)
      (ens : List AExpr) (asms : List AExpr) : Option (AHandler × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | _, .pun 0x7D :: rEnd =>
      some ({ name := nm, params, okTy, errTy, lets := lets.reverse, doms := doms.reverse,
              accept := acc, changes := ch, emits := ems.reverse,
              ensures := ens.reverse, assumes := asms.reverse }, rEnd)
    | f' + 1, .word "let" :: .word ln :: .pun 0x3D :: r => do
      let (v, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') ((ln, v) :: lets) doms acc ch ems ens asms
    | f' + 1, .word "dom" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets (e :: doms) acc ch ems ens asms
    | f' + 1, .word "require" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets (e :: doms) acc ch ems ens asms
    | f' + 1, .word "accept" :: .word "iff" :: r => do
      if acc.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') lets doms (some e) ch ems ens asms
    | f' + 1, .word "changes" :: .word "only" :: .word "none" :: r =>
      if ch.isSome then none
      else go f' (skipOptSemi r) lets doms acc (some []) ems ens asms
    | f' + 1, .word "changes" :: .word "only" :: r =>
      if ch.isSome then none
      else
        let (names, r') := pIdentListNoParen r
        go f' (skipOptSemi r') lets doms acc (some names) ems ens asms
    | f' + 1, .word "emit" :: .pun 0x3B :: r =>
      go f' r lets doms acc ch ems ens asms
    | f' + 1, .word "emit" :: .word "none" :: r =>
      go f' (skipOptSemi r) lets doms acc ch ems ens asms
    | f' + 1, .word "emit" :: .word enm :: .pun 0x28 :: r => do
      let (args, r') ← parseExprList 32 (.pun 0x29) (pExpr ELAB_EXPR_PARSE_FUEL) r
      go f' (skipOptSemi r') lets doms acc ch ({ name := enm, args } :: ems) ens asms
    | f' + 1, .word "ensure" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets doms acc ch ems (e :: ens) asms
    | f' + 1, .word "assume" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') lets doms acc ch ems ens (e :: asms)
    | _, _ => none
  go 128 r10 [] [] none none [] [] []

private def pInstantiate (ts : List AuthTok) : Option (AInstantiate × List AuthTok) := do
  let r0 ← pKw "instantiate" ts
  let (tname, r1) ← pIdent r0
  let r2 ← pOp .lt r1
  let (args, r3) ← pTemplateArgs ELAB_EXPR_PARSE_FUEL r2
  let r4 ← pKw "as" r3
  let (aname, r5) ← pIdent r4
  match r5 with
  | .pun 0x7B :: r6 =>
    let rec go (f : Nat) (rem : List AuthTok)
        (invs ens asms : List AExpr) (views : List AViewDecl)
        (dep : Option CanonV4Deploy) : Option (AInstantiate × List AuthTok) :=
      match f, rem with
      | 0, _ => none
      | _, .pun 0x7D :: rEnd =>
        some ({ templateName := tname, args, aliasName := aname,
                extraInvariants := invs.reverse, extraEnsures := ens.reverse,
                extraAssumes := asms.reverse, extraViews := views.reverse, deploy := dep }, rEnd)
      | f' + 1, .word "deploy" :: _ => do
        if dep.isSome then none
        else do
          let (d, r') ← pDeploy rem
          go f' (skipOptSemi r') invs ens asms views (some d)
      | f' + 1, .word "invariant" :: r => do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') (e :: invs) ens asms views dep
      | f' + 1, .word "ensure" :: r => do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') invs (e :: ens) asms views dep
      | f' + 1, .word "assume" :: r => do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') invs ens (e :: asms) views dep
      | f' + 1, .word "view" :: _ => do
        let (v, r') ← pViewDecl rem
        go f' (skipOptSemi r') invs ens asms (v :: views) dep
      | _, _ => none
    go 64 r6 [] [] [] [] none
  | _ =>
    some ({ templateName := tname, args, aliasName := aname,
            extraInvariants := [], extraEnsures := [], extraAssumes := [],
            extraViews := [], deploy := none }, skipOptSemi r5)

private def pTransitionBody (nm : String) (ts : List AuthTok) : Option (ATransition × List AuthTok) := do
  let r0 ← pPun 0x7B ts
  let rec go (f : Nat) (rem : List AuthTok)
      (ltys : List ATypeAlias) (vs : List AViewDecl) (sts : List AStateField)
      (hs : List AHandler) (invs cons uni pres nd ni asms : List AExpr)
      (rels : List ARelease) (ninsts : List AInstantiate) : Option (ATransition × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | _, .pun 0x7D :: rEnd =>
      some ({ name := nm, localTypes := ltys.reverse, views := vs.reverse,
              states := sts.reverse, handlers := hs.reverse,
              invariants := invs.reverse, conserves := cons.reverse,
              uniques := uni.reverse, preserves := pres.reverse,
              nondecreasings := nd.reverse, nonincreasings := ni.reverse,
              assumes := asms.reverse, releases := rels.reverse,
              nestedInsts := ninsts.reverse }, rEnd)
    | f' + 1, .word "type" :: _ => do
      let (ta, r') ← pTypeAlias rem
      go f' r' (ta :: ltys) vs sts hs invs cons uni pres nd ni asms rels ninsts
    | f' + 1, .word "view" :: _ => do
      let (v, r') ← pViewDecl rem
      go f' r' ltys (v :: vs) sts hs invs cons uni pres nd ni asms rels ninsts
    | f' + 1, .word "state" :: r => do
      let (dur, r1) ← match r with
        | .word "durable" :: ra => some (CanonV4Durability.durable, ra)
        | .word "ephemeral" :: ra => some (CanonV4Durability.ephemeral, ra)
        | .word "secret" :: ra => some (CanonV4Durability.secret, ra)
        | _ => some (CanonV4Durability.durable, r)
      let (snm, r2) ← pIdent r1
      let r3 ← pPun 0x3A r2
      let (ty, r4) ← pType ELAB_EXPR_PARSE_FUEL r3
      let r5 ← pPun 0x3D r4
      let (ie, r6) ← pExpr ELAB_EXPR_PARSE_FUEL r5
      go f' (skipOptSemi r6) ltys vs ({ durability := dur, name := snm, ty, initExpr := ie } :: sts)
        hs invs cons uni pres nd ni asms rels ninsts
    | f' + 1, .word "on" :: _ => do
      let (h, r') ← pHandler rem
      go f' (skipOptSemi r') ltys vs sts (h :: hs) invs cons uni pres nd ni asms rels ninsts
    | f' + 1, .word "invariant" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') ltys vs sts hs (e :: invs) cons uni pres nd ni asms rels ninsts
    | f' + 1, .word "conserve" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') ltys vs sts hs invs (e :: cons) uni pres nd ni asms rels ninsts
    | f' + 1, .word "unique" :: .pun 0x28 :: r => do
      let (e, r1) ← pExpr ELAB_EXPR_PARSE_FUEL r
      let r2 ← pPun 0x29 r1
      go f' (skipOptSemi r2) ltys vs sts hs invs cons (e :: uni) pres nd ni asms rels ninsts
    | f' + 1, .word "preserves" :: .pun 0x28 :: r => do
      let (e, r1) ← pExpr ELAB_EXPR_PARSE_FUEL r
      let r2 ← pPun 0x29 r1
      go f' (skipOptSemi r2) ltys vs sts hs invs cons uni (e :: pres) nd ni asms rels ninsts
    | f' + 1, .word "nondecreasing" :: .pun 0x28 :: r => do
      let (e, r1) ← pExpr ELAB_EXPR_PARSE_FUEL r
      let r2 ← pPun 0x29 r1
      go f' (skipOptSemi r2) ltys vs sts hs invs cons uni pres (e :: nd) ni asms rels ninsts
    | f' + 1, .word "nonincreasing" :: .pun 0x28 :: r => do
      let (e, r1) ← pExpr ELAB_EXPR_PARSE_FUEL r
      let r2 ← pPun 0x29 r1
      go f' (skipOptSemi r2) ltys vs sts hs invs cons uni pres nd (e :: ni) asms rels ninsts
    | f' + 1, .word "assume" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') ltys vs sts hs invs cons uni pres nd ni (e :: asms) rels ninsts
    | f' + 1, .word "release" :: .word rnm :: .word "on" :: .word hnm :: .word "when" :: r => do
      let (we, r1) ← pExpr ELAB_EXPR_PARSE_FUEL r
      let r2 ← pKw "reveal" r1
      let (re, r3) ← pExpr ELAB_EXPR_PARSE_FUEL r2
      go f' (skipOptSemi r3) ltys vs sts hs invs cons uni pres nd ni asms
        ({ name := rnm, handler := hnm, whenE := we, revealE := re } :: rels) ninsts
    | f' + 1, .word "instantiate" :: _ => do
      let (ni_, r') ← pInstantiate rem
      go f' r' ltys vs sts hs invs cons uni pres nd ni asms rels (ni_ :: ninsts)
    | _, _ => none
  go 128 r0 [] [] [] [] [] [] [] [] [] [] [] [] []

private def pTransition (ts : List AuthTok) : Option (ATransition × List AuthTok) := do
  let r0 ← match ts with
    | .word "transition" :: r => some r
    | .word "machine" :: r => some r
    | _ => none
  let (nm, r1) ← pIdent r0
  pTransitionBody nm r1

private def pBiRel (ts : List AuthTok) : Option (ABiRel × List AuthTok) := do
  let r0 ← match ts with
    | .word "birel" :: r => some r
    | .word "relate" :: r => some r
    | _ => none
  let (nm, r1) ← pIdent r0
  let r2 ← pPun 0x28 r1
  let (aName, r3) ← pIdent r2
  let r4 ← pPun 0x3A r3
  let (aTy, r5) ← pType ELAB_EXPR_PARSE_FUEL r4
  let r6 ← pOp .iff r5
  let (bName, r7) ← pIdent r6
  let r8 ← pPun 0x3A r7
  let (bTy, r9) ← pType ELAB_EXPR_PARSE_FUEL r8
  let r10 ← pPun 0x29 r9
  let r11 ← pPun 0x7B r10
  let rec go (f : Nat) (rem : List AuthTok)
      (df di ca cb rl : Option AExpr) : Option (ABiRel × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | _, .pun 0x7D :: rEnd =>
      match df, di, ca, cb, rl with
      | some f', some i', some a', some b', some r' =>
        some ({ name := nm, aName, aTy, bName, bTy, domFwd := f', domInv := i',
                canonA := a', canonB := b', rel := r' }, rEnd)
      | _, _, _, _, _ => none
    | f' + 1, .word "dom_fwd" :: r => do
      if df.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') (some e) di ca cb rl
    | f' + 1, .word "dom_inv" :: r => do
      if di.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') df (some e) ca cb rl
    | f' + 1, .word "canon_a" :: r => do
      if ca.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') df di (some e) cb rl
    | f' + 1, .word "canon_b" :: r => do
      if cb.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') df di ca (some e) rl
    | f' + 1, .word "rel" :: r => do
      if rl.isSome then none
      else do
        let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
        go f' (skipOptSemi r') df di ca cb (some e)
    | _, _ => none
  go 32 r11 none none none none none

private def pCompose (ts : List AuthTok) : Option (ACompose × List AuthTok) := do
  let r0 ← pKw "compose" ts
  let (nm, r1) ← pIdent r0
  let r2 ← pPun 0x7B r1
  let rec go (f : Nat) (rem : List AuthTok)
      (chs : List CanonV4Child) (rts : List CanonV4Route)
      (invs : List AExpr) : Option (ACompose × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | _, .pun 0x7D :: rEnd =>
      some ({ name := nm, children := chs.reverse, routes := rts.reverse,
              invariants := invs.reverse }, rEnd)
    | f' + 1, .word "child" :: .word al :: .pun 0x3A :: .str hex :: r =>
      if !isLowerHex64 hex then none
      else go f' (skipOptSemi r) ({ aliasName := al, behaviorIdHex := hex } :: chs) rts invs
    | f' + 1, .word "route" :: .word sa :: .pun 0x2E :: .word se :: .op .imp ::
              .word da :: .pun 0x2E :: .word dc :: r =>
      go f' (skipOptSemi r) chs
        ({ srcAlias := sa, srcEff := se, dstAlias := da, dstCmd := dc } :: rts) invs
    | f' + 1, .word "invariant" :: r => do
      let (e, r') ← pExpr ELAB_EXPR_PARSE_FUEL r
      go f' (skipOptSemi r') chs rts (e :: invs)
    | _, _ => none
  go 64 r2 [] [] []

private def pBehavior (ts : List AuthTok) : Option (ABehavior × List AuthTok) :=
  match ts with
  | .word "pure" :: _ | .word "spec" :: _ => (pPure ts).map (fun (p, r) => (.pure p, r))
  | .word "transition" :: _ | .word "machine" :: _ => (pTransition ts).map (fun (t, r) => (.transition t, r))
  | .word "birel" :: _ | .word "relate" :: _ => (pBiRel ts).map (fun (b, r) => (.birel b, r))
  | .word "compose" :: _ => (pCompose ts).map (fun (c, r) => (.compose c, r))
  | _ => none

private def pTemplate (ts : List AuthTok) : Option (ATemplate × List AuthTok) := do
  let r0 ← pKw "template" ts
  match r0 with
  | .op .lt :: _ => do
    -- `template <T, const N : U64> machine/spec/pure/birel/relate/compose Name { ... }`
    let (params, r1) ← pTemplateParams r0
    let (beh, r2) ← pBehavior r1
    let nm := match beh with
      | .pure p => p.name
      | .transition t => t.name
      | .birel b => b.name
      | .compose c => c.name
    some ({ name := nm, params, body := beh }, r2)
  | .word nm :: r1 => do
    -- `template Name<T, const N : U64> { ... }`
    let (params, r2) ← pTemplateParams r1
    match r2 with
    | .pun 0x7B :: .word kw :: _ =>
      if kw == "pure" || kw == "spec" || kw == "transition" || kw == "machine" ||
         kw == "birel" || kw == "relate" || kw == "compose" then do
        let (beh, r3) ← pBehavior (r2.tail)
        let r4 ← pPun 0x7D r3
        some ({ name := nm, params, body := beh }, r4)
      else do
        let (tr, r3) ← pTransitionBody nm r2
        some ({ name := nm, params, body := .transition tr }, r3)
    | _ => none
  | _ => none

private def pImportPath (ts : List AuthTok) : Option (String × List AuthTok) := do
  let (first, r1) ← pIdent ts
  let rec go (f : Nat) (acc : String) (rem : List AuthTok) : Option (String × List AuthTok) :=
    match f, rem with
    | 0, _ => none
    | f' + 1, .pun 0x2E :: .word seg :: r => go f' (acc ++ "." ++ seg) r
    | _, _ => some (acc, skipOptSemi rem)
  go 16 first r1

/-- Total top-level authoring parser. Explicitly rejects ANY unsupported surface construct,
    duplicate singleton `deploy` block, or unexpected trailing token by returning `none`. -/
def parseAuthoredV4 (toks : List AuthTok) : Option AFile :=
  let (isCanon, rest0) := match toks with
    | .word "canonical_v4" :: r => (true, r)
    | _ => (false, toks)
  let rec go (f : Nat) (rem : List AuthTok)
      (imps : List String) (tals : List ATypeAlias) (vs : List AViewDecl)
      (tmpls : List ATemplate) (insts : List AInstantiate) (behs : List ABehavior)
      (dep : Option CanonV4Deploy) : Option AFile :=
    match f, rem with
    | 0, _ => none
    | _, [] =>
      some { isCanonicalHeader := isCanon, imports := imps.reverse,
             typeAliases := tals.reverse, views := vs.reverse,
             templates := tmpls.reverse, instantiations := insts.reverse,
             behaviors := behs.reverse, deploy := dep }
    | f' + 1, .word "import" :: r => do
      let (imp, r') ← pImportPath r
      go f' r' (imp :: imps) tals vs tmpls insts behs dep
    | f' + 1, .word "type" :: _ => do
      let (ta, r') ← pTypeAlias rem
      go f' r' imps (ta :: tals) vs tmpls insts behs dep
    | f' + 1, .word "view" :: _ => do
      let (v, r') ← pViewDecl rem
      go f' r' imps tals (v :: vs) tmpls insts behs dep
    | f' + 1, .word "template" :: _ => do
      let (tm, r') ← pTemplate rem
      go f' r' imps tals vs (tm :: tmpls) insts behs dep
    | f' + 1, .word "instantiate" :: _ => do
      let (inst, r') ← pInstantiate rem
      go f' r' imps tals vs tmpls (inst :: insts) behs dep
    | f' + 1, .word "deploy" :: _ => do
      if dep.isSome then none
      else do
        let (d, r') ← pDeploy rem
        go f' r' imps tals vs tmpls insts behs (some d)
    | f' + 1, _ => do
      let (b, r') ← pBehavior rem
      go f' r' imps tals vs tmpls insts (b :: behs) dep
  go 256 rest0 [] [] [] [] [] [] none

/-! ============================================================================
    7. Independent Hygienic Elaboration Engine (Total Replay in Lean)
    ============================================================================ -/

private structure ElabState where
  hygSeq       : Nat := 0
  instCount    : Nat := 0
  activeStack  : List String := []
  activeViews  : List String := []
  tieOverride  : Option CanonV4TiePolicy := none
  typeAliases  : List ATypeAlias := []
  views        : List AViewDecl := []
  templates    : List ATemplate := []
  instRecords  : List (String × String × List ElabTemplateArg × Nat) := []
  usedRefines  : Bool := false
  usedViews    : Bool := false
  usedFrames   : Bool := false
  deriving Repr

private def freshName (st : ElabState) (base tag : String) : String × ElabState :=
  let seq := st.hygSeq + 1
  (base ++ "__" ++ tag ++ "_" ++ toString seq, { st with hygSeq := seq })

private def lookupAlias (st : ElabState) (nm : String) : Option ATypeAlias :=
  st.typeAliases.find? (fun a => a.name == nm)

private def lookupView (st : ElabState) (nm : String) : Option AViewDecl :=
  st.views.find? (fun v => v.name == nm)

private def lookupTemplate (st : ElabState) (nm : String) : Option ATemplate :=
  st.templates.find? (fun t => t.name == nm)

private def lookupConst (env : List (String × Nat)) (nm : String) : Option Nat :=
  (env.find? (fun p => p.1 == nm)).map Prod.snd

private def lookupType (env : List (String × AType)) (nm : String) : Option AType :=
  (env.find? (fun p => p.1 == nm)).map Prod.snd

private def evalAConst (env : List (String × Nat)) : AConstExpr → Option Nat
  | .lit v => some v
  | .var nm => lookupConst env nm
  | .add a b => do
    let va ← evalAConst env a
    let vb ← evalAConst env b
    let s := va + vb
    if s < 2 ^ 64 then some s else none
  | .sub a b => do
    let va ← evalAConst env a
    let vb ← evalAConst env b
    if va ≥ vb then some (va - vb) else none
  | .mul a b => do
    let va ← evalAConst env a
    let vb ← evalAConst env b
    let p := va * vb
    if p < 2 ^ 64 then some p else none

private def beqList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as_, b :: bs => eq a b && beqList eq as_ bs
  | _, _ => false

/-- Pure structural equality on `CanonV4Expr` (zero `WellFounded.fix`, reduces by `rfl`). -/
private def beqCanonV4Expr : Nat → CanonV4Expr → CanonV4Expr → Bool
  | 0, _, _ => false
  | d + 1, e1, e2 =>
    match e1, e2 with
    | .unitLit, .unitLit => true
    | .boolLit a, .boolLit b => a == b
    | .u64Lit a, .u64Lit b => a == b
    | .i64Lit a, .i64Lit b => a == b
    | .ratLit n1 d1, .ratLit n2 d2 => n1 == n2 && d1 == d2
    | .strLit a, .strLit b => a == b
    | .var a, .var b => a == b
    | .old a, .old b => a == b
    | .next a, .next b => a == b
    | .field b1 f1, .field b2 f2 => f1 == f2 && beqCanonV4Expr d b1 b2
    | .index b1 i1, .index b2 i2 => beqCanonV4Expr d b1 b2 && beqCanonV4Expr d i1 i2
    | .call f1 a1, .call f2 a2 => f1 == f2 && beqList (beqCanonV4Expr d) a1 a2
    | .unOp o1 a1, .unOp o2 a2 => o1 == o2 && beqCanonV4Expr d a1 a2
    | .binOp o1 l1 r1, .binOp o2 l2 r2 => o1 == o2 && beqCanonV4Expr d l1 l2 && beqCanonV4Expr d r1 r2
    | .letE n1 v1 b1, .letE n2 v2 b2 => n1 == n2 && beqCanonV4Expr d v1 v2 && beqCanonV4Expr d b1 b2
    | .ifE c1 t1 f1, .ifE c2 t2 f2 => beqCanonV4Expr d c1 c2 && beqCanonV4Expr d t1 t2 && beqCanonV4Expr d f1 f2
    | .matchE s1 a1, .matchE s2 a2 =>
      beqCanonV4Expr d s1 s2 &&
      beqList (fun x y => x.1 == y.1 && x.2.1 == y.2.1 && beqCanonV4Expr d x.2.2 y.2.2) a1 a2
    | .quant k1 v1 l1 h1 b1, .quant k2 v2 l2 h2 b2 =>
      k1 == k2 && v1 == v2 && beqCanonV4Expr d l1 l2 && beqCanonV4Expr d h1 h2 && beqCanonV4Expr d b1 b2
    | _, _ => false

private def beqExpr (a b : CanonV4Expr) : Bool :=
  beqCanonV4Expr CANON_V4_MAX_DEPTH a b

private def beqCanonV4Beh (a b : CanonV4Behavior) : Bool :=
  match a, b with
  | .pure p1, .pure p2 =>
    p1.name == p2.name && p1.params == p2.params && p1.retTy == p2.retTy &&
    beqExpr p1.dom p2.dom && beqExpr p1.accept p2.accept && beqExpr p1.ensure p2.ensure &&
    p1.tie == p2.tie
  | .transition t1, .transition t2 =>
    t1.name == t2.name &&
    beqList (fun s1 s2 => s1.durability == s2.durability && s1.name == s2.name &&
                          s1.ty == s2.ty && beqExpr s1.initExpr s2.initExpr) t1.states t2.states &&
    beqList (fun h1 h2 =>
      h1.name == h2.name && h1.params == h2.params && h1.okTy == h2.okTy && h1.errTy == h2.errTy &&
      beqExpr h1.dom h2.dom && beqExpr h1.accept h2.accept && h1.changes == h2.changes &&
      beqList (fun e1 e2 => e1.name == e2.name && beqList beqExpr e1.args e2.args) h1.emits h2.emits &&
      beqExpr h1.ensure h2.ensure) t1.handlers t2.handlers &&
    beqList beqExpr t1.invariants t2.invariants &&
    beqList beqExpr t1.conserves t2.conserves &&
    beqList (fun r1 r2 => r1.name == r2.name && r1.handler == r2.handler &&
                          beqExpr r1.whenE r2.whenE && beqExpr r1.revealE r2.revealE) t1.releases t2.releases
  | .birel b1, .birel b2 =>
    b1.name == b2.name && b1.aName == b2.aName && b1.aTy == b2.aTy &&
    b1.bName == b2.bName && b1.bTy == b2.bTy &&
    beqExpr b1.domFwd b2.domFwd && beqExpr b1.domInv b2.domInv &&
    beqExpr b1.canonA b2.canonA && beqExpr b1.canonB b2.canonB && beqExpr b1.rel b2.rel
  | .compose c1, .compose c2 =>
    c1.name == c2.name && c1.children == c2.children && c1.routes == c2.routes &&
    beqList beqExpr c1.invariants c2.invariants
  | _, _ => false

private def conjoinCanonExprs : List CanonV4Expr → CanonV4Expr
  | [] => .boolLit true
  | e :: es =>
    es.foldl (fun acc nxt =>
      match acc, nxt with
      | .boolLit true, _ => nxt
      | _, .boolLit true => acc
      | _, _ => .binOp .and acc nxt) e

private def conjoinAExprs : List AExpr → AExpr
  | [] => .boolLit true
  | e :: es =>
    es.foldl (fun acc nxt =>
      match acc, nxt with
      | .boolLit true, _ => nxt
      | _, .boolLit true => acc
      | _, _ => .binOp .and acc nxt) e

private def canonMentionsVar : Nat → CanonV4Expr → String → Bool
  | 0, _, _ => false
  | d + 1, e, t =>
    match e with
    | .var v => v == t
    | .field b _ => canonMentionsVar d b t
    | .index b ix => canonMentionsVar d b t || canonMentionsVar d ix t
    | .call _ args => args.any (fun a => canonMentionsVar d a t)
    | .unOp _ a => canonMentionsVar d a t
    | .binOp _ l r => canonMentionsVar d l t || canonMentionsVar d r t
    | .letE n v b => canonMentionsVar d v t || (n != t && canonMentionsVar d b t)
    | .ifE c a b => canonMentionsVar d c t || canonMentionsVar d a t || canonMentionsVar d b t
    | .matchE sc arms =>
      canonMentionsVar d sc t || arms.any (fun (_, bs, bd) => !(bs.contains t) && canonMentionsVar d bd t)
    | .quant _ v lo hi b =>
      canonMentionsVar d lo t || canonMentionsVar d hi t || (v != t && canonMentionsVar d b t)
    | _ => false

private def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← mapOpt f xs
    some (y :: ys)

private def dropConst (cenv : List (String × Nat)) (nm : String) : List (String × Nat) :=
  cenv.filter (·.1 != nm)

private def dropConsts (cenv : List (String × Nat)) (nms : List String) : List (String × Nat) :=
  cenv.filter (fun p => !(nms.contains p.1))

/-- Shift state variable references on a lowered `CanonV4Expr` into `next(...)` or `old(...)`
    for relational conservation and monotonicity laws. Fails closed (`none`) on fuel exhaustion. -/
private def shiftCanonStateRefs : Nat → List String → Bool → CanonV4Expr → Option CanonV4Expr
  | 0, _, _, _ => none
  | d + 1, states, isNext, e =>
    match e with
    | .var nm => some (if states.contains nm then (if isNext then .next nm else .old nm) else .var nm)
    | .field b fn => do
      let b' ← shiftCanonStateRefs d states isNext b
      some (.field b' fn)
    | .index b ix => do
      let b' ← shiftCanonStateRefs d states isNext b
      let ix' ← shiftCanonStateRefs d states isNext ix
      some (.index b' ix')
    | .call fn args => do
      let args' ← mapOpt (shiftCanonStateRefs d states isNext) args
      some (.call fn args')
    | .unOp op a => do
      let a' ← shiftCanonStateRefs d states isNext a
      some (.unOp op a')
    | .binOp op l r => do
      let l' ← shiftCanonStateRefs d states isNext l
      let r' ← shiftCanonStateRefs d states isNext r
      some (.binOp op l' r')
    | .letE n v b => do
      let v' ← shiftCanonStateRefs d states isNext v
      let states' := states.filter (fun s => s != n)
      let b' ← shiftCanonStateRefs d states' isNext b
      some (.letE n v' b')
    | .ifE c t el => do
      let c' ← shiftCanonStateRefs d states isNext c
      let t' ← shiftCanonStateRefs d states isNext t
      let el' ← shiftCanonStateRefs d states isNext el
      some (.ifE c' t' el')
    | .matchE sc arms => do
      let sc' ← shiftCanonStateRefs d states isNext sc
      let arms' ← mapOpt (fun (c, bs, bd) => do
        let states' := states.filter (fun s => !(bs.contains s))
        let bd' ← shiftCanonStateRefs d states' isNext bd
        some (c, bs, bd')) arms
      some (.matchE sc' arms')
    | .quant k v lo hi bd => do
      let states' := states.filter (fun s => s != v)
      let lo' ← shiftCanonStateRefs d states isNext lo
      let hi' ← shiftCanonStateRefs d states isNext hi
      let bd' ← shiftCanonStateRefs d states' isNext bd
      some (.quant k v lo' hi' bd')
    | other => some other

/-- Rename state references during nested mixin instantiation. Fails closed (`none`) on fuel exhaustion. -/
private def renameCanonStateRefs : Nat → List (String × String) → CanonV4Expr → Option CanonV4Expr
  | 0, _, _ => none
  | d + 1, rmap, e =>
    match e with
    | .var nm => some (match rmap.find? (·.1 == nm) with | some (_, n') => .var n' | none => .var nm)
    | .old nm => some (match rmap.find? (·.1 == nm) with | some (_, n') => .old n' | none => .old nm)
    | .next nm => some (match rmap.find? (·.1 == nm) with | some (_, n') => .next n' | none => .next nm)
    | .field b fn => do
      let b' ← renameCanonStateRefs d rmap b
      some (.field b' fn)
    | .index b ix => do
      let b' ← renameCanonStateRefs d rmap b
      let ix' ← renameCanonStateRefs d rmap ix
      some (.index b' ix')
    | .call fn args => do
      let args' ← mapOpt (renameCanonStateRefs d rmap) args
      some (.call fn args')
    | .unOp op a => do
      let a' ← renameCanonStateRefs d rmap a
      some (.unOp op a')
    | .binOp op l r => do
      let l' ← renameCanonStateRefs d rmap l
      let r' ← renameCanonStateRefs d rmap r
      some (.binOp op l' r')
    | .letE n v b => do
      let rmap' := rmap.filter (·.1 != n)
      let v' ← renameCanonStateRefs d rmap v
      let b' ← renameCanonStateRefs d rmap' b
      some (.letE n v' b')
    | .ifE c t el => do
      let c' ← renameCanonStateRefs d rmap c
      let t' ← renameCanonStateRefs d rmap t
      let el' ← renameCanonStateRefs d rmap el
      some (.ifE c' t' el')
    | .matchE sc arms => do
      let sc' ← renameCanonStateRefs d rmap sc
      let arms' ← mapOpt (fun (c, bs, bd) => do
        let rmap' := rmap.filter (fun p => !(bs.contains p.1))
        let bd' ← renameCanonStateRefs d rmap' bd
        some (c, bs, bd')) arms
      some (.matchE sc' arms')
    | .quant k v lo hi bd => do
      let rmap' := rmap.filter (·.1 != v)
      let lo' ← renameCanonStateRefs d rmap lo
      let hi' ← renameCanonStateRefs d rmap hi
      let bd' ← renameCanonStateRefs d rmap' bd
      some (.quant k v lo' hi' bd')
    | other => some other

/-- Capture-avoiding variable alpha-renaming inside `AExpr`. Fails closed (`none`) on fuel exhaustion. -/
private def alphaRenameAExpr : Nat → String → String → AExpr → Option AExpr
  | 0, _, _, _ => none
  | d + 1, oldN, newN, e =>
    match e with
    | .var nm => some (if nm == oldN then .var newN else .var nm)
    | .field b fn => do
      let b' ← alphaRenameAExpr d oldN newN b
      some (.field b' fn)
    | .index b ix => do
      let b' ← alphaRenameAExpr d oldN newN b
      let ix' ← alphaRenameAExpr d oldN newN ix
      some (.index b' ix')
    | .call fn args => do
      let args' ← mapOpt (alphaRenameAExpr d oldN newN) args
      some (.call fn args')
    | .unOp op a => do
      let a' ← alphaRenameAExpr d oldN newN a
      some (.unOp op a')
    | .binOp op l r => do
      let l' ← alphaRenameAExpr d oldN newN l
      let r' ← alphaRenameAExpr d oldN newN r
      some (.binOp op l' r')
    | .letE n v b => do
      let v' ← alphaRenameAExpr d oldN newN v
      let b' ← if n == oldN then some b else alphaRenameAExpr d oldN newN b
      some (.letE n v' b')
    | .ifE c t el => do
      let c' ← alphaRenameAExpr d oldN newN c
      let t' ← alphaRenameAExpr d oldN newN t
      let el' ← alphaRenameAExpr d oldN newN el
      some (.ifE c' t' el')
    | .matchE sc arms => do
      let sc' ← alphaRenameAExpr d oldN newN sc
      let arms' ← mapOpt (fun (c, bs, bd) => do
        let bd' ← if bs.contains oldN then some bd else alphaRenameAExpr d oldN newN bd
        some (c, bs, bd')) arms
      some (.matchE sc' arms')
    | .quant k v lo hi bd => do
      let lo' ← alphaRenameAExpr d oldN newN lo
      let hi' ← alphaRenameAExpr d oldN newN hi
      let bd' ← if v == oldN then some bd else alphaRenameAExpr d oldN newN bd
      some (.quant k v lo' hi' bd')
    | .comp el v src flt => do
      let el' ← if v == oldN then some el else alphaRenameAExpr d oldN newN el
      let src' ← alphaRenameAExpr d oldN newN src
      let flt' ← match flt with
        | none => some none
        | some f =>
          if v == oldN then some (some f)
          else (alphaRenameAExpr d oldN newN f).map some
      some (.comp el' v src' flt')
    | .aggComp k el v src rhi flt grp => do
      let el' ← if v == oldN then some el else alphaRenameAExpr d oldN newN el
      let src' ← alphaRenameAExpr d oldN newN src
      let rhi' ← match rhi with
        | none => some none
        | some h => (alphaRenameAExpr d oldN newN h).map some
      let flt' ← match flt with
        | none => some none
        | some f =>
          if v == oldN then some (some f)
          else (alphaRenameAExpr d oldN newN f).map some
      let grp' ← match grp with
        | none => some none
        | some g =>
          if v == oldN then some (some g)
          else (alphaRenameAExpr d oldN newN g).map some
      some (.aggComp k el' v src' rhi' flt' grp')
    | .orderBy src ks tie => do
      let src' ← alphaRenameAExpr d oldN newN src
      some (.orderBy src' ks tie)
    | .best v ty rng wp dir objs tie emp => do
      let rng' ← match rng with
        | none => some none
        | some (lo, hi) => do
          let lo' ← alphaRenameAExpr d oldN newN lo
          let hi' ← alphaRenameAExpr d oldN newN hi
          some (some (lo', hi'))
      let wp' ← if v == oldN then some wp else alphaRenameAExpr d oldN newN wp
      let objs' ← mapOpt (fun o => if v == oldN then some o else alphaRenameAExpr d oldN newN o) objs
      some (.best v ty rng' wp' dir objs' tie emp)
    | .distinct src => do
      let src' ← alphaRenameAExpr d oldN newN src
      some (.distinct src')
    | .groupBy v src k => do
      let src' ← alphaRenameAExpr d oldN newN src
      let k' ← if v == oldN then some k else alphaRenameAExpr d oldN newN k
      some (.groupBy v src' k')
    | other => some other

/-- Collect free variable names of an `AExpr`. -/
private def freeVarsAExpr : Nat → List String → AExpr → List String
  | 0, _, _ => []
  | d + 1, bound, e =>
    match e with
    | .var nm => if bound.contains nm then [] else [nm]
    | .field b _ => freeVarsAExpr d bound b
    | .index b ix => freeVarsAExpr d bound b ++ freeVarsAExpr d bound ix
    | .call _ args => args.foldl (fun acc a => acc ++ freeVarsAExpr d bound a) []
    | .unOp _ a => freeVarsAExpr d bound a
    | .binOp _ l r => freeVarsAExpr d bound l ++ freeVarsAExpr d bound r
    | .letE n v b => freeVarsAExpr d bound v ++ freeVarsAExpr d (n :: bound) b
    | .ifE c t el => freeVarsAExpr d bound c ++ freeVarsAExpr d bound t ++ freeVarsAExpr d bound el
    | .matchE sc arms =>
      freeVarsAExpr d bound sc ++
        arms.foldl (fun acc (_, bs, bd) => acc ++ freeVarsAExpr d (bs ++ bound) bd) []
    | .quant _ v lo hi bd =>
      freeVarsAExpr d bound lo ++ freeVarsAExpr d bound hi ++ freeVarsAExpr d (v :: bound) bd
    | .comp el v src flt =>
      freeVarsAExpr d bound src ++ freeVarsAExpr d (v :: bound) el ++
        (match flt with | some f => freeVarsAExpr d (v :: bound) f | none => [])
    | .aggComp _ el v src rhi flt grp =>
      freeVarsAExpr d bound src ++
        (match rhi with | some h => freeVarsAExpr d bound h | none => []) ++
        freeVarsAExpr d (v :: bound) el ++
        (match flt with | some f => freeVarsAExpr d (v :: bound) f | none => []) ++
        (match grp with | some g => freeVarsAExpr d (v :: bound) g | none => [])
    | .orderBy src _ _ => freeVarsAExpr d bound src
    | .best v _ rng wp _ objs _ _ =>
      (match rng with | some (l, h) => freeVarsAExpr d bound l ++ freeVarsAExpr d bound h | none => []) ++
      freeVarsAExpr d (v :: bound) wp ++
      objs.foldl (fun acc o => acc ++ freeVarsAExpr d (v :: bound) o) []
    | .distinct src => freeVarsAExpr d bound src
    | .groupBy v src k => freeVarsAExpr d bound src ++ freeVarsAExpr d (v :: bound) k
    | _ => []

/-- Collect all internal binder names inside an `AExpr` (for capture detection). -/
private def internalBindersAExpr : Nat → AExpr → List String
  | 0, _ => []
  | d + 1, e =>
    match e with
    | .field b _ => internalBindersAExpr d b
    | .index b ix => internalBindersAExpr d b ++ internalBindersAExpr d ix
    | .call _ args => args.foldl (fun acc a => acc ++ internalBindersAExpr d a) []
    | .unOp _ a => internalBindersAExpr d a
    | .binOp _ l r => internalBindersAExpr d l ++ internalBindersAExpr d r
    | .letE n v b => n :: (internalBindersAExpr d v ++ internalBindersAExpr d b)
    | .ifE c t el => internalBindersAExpr d c ++ internalBindersAExpr d t ++ internalBindersAExpr d el
    | .matchE sc arms =>
      internalBindersAExpr d sc ++ arms.foldl (fun acc (_, bs, bd) => acc ++ bs ++ internalBindersAExpr d bd) []
    | .quant _ v lo hi bd => v :: (internalBindersAExpr d lo ++ internalBindersAExpr d hi ++ internalBindersAExpr d bd)
    | .comp el v src flt =>
      v :: (internalBindersAExpr d src ++ internalBindersAExpr d el ++
        match flt with | some f => internalBindersAExpr d f | none => [])
    | .aggComp _ el v src rhi flt grp =>
      v :: (internalBindersAExpr d src ++
        (match rhi with | some h => internalBindersAExpr d h | none => []) ++
        internalBindersAExpr d el ++
        (match flt with | some f => internalBindersAExpr d f | none => []) ++
        (match grp with | some g => internalBindersAExpr d g | none => []))
    | .orderBy src _ _ => internalBindersAExpr d src
    | .best v _ rng wp _ objs _ _ =>
      v :: ((match rng with | some (l, h) => internalBindersAExpr d l ++ internalBindersAExpr d h | none => []) ++
        internalBindersAExpr d wp ++ objs.foldl (fun acc o => acc ++ internalBindersAExpr d o) [])
    | .distinct src => internalBindersAExpr d src
    | .groupBy v src k => v :: (internalBindersAExpr d src ++ internalBindersAExpr d k)
    | _ => []

/-- Hygienic capture-avoiding substitution of variables in `AExpr`. Fails closed (`none`) on fuel exhaustion. -/
private def hygienicSubst : Nat → ElabState → List (String × AExpr) → List String → AExpr → Option (AExpr × ElabState)
  | 0, _, _, _, _ => none
  | d + 1, st, smap, replFvs, e =>
    match e with
    | .var nm =>
      match smap.find? (·.1 == nm) with
      | some (_, repl) => some (repl, st)
      | none => some (e, st)
    | .field b fn => do
      let (b', st1) ← hygienicSubst d st smap replFvs b
      some (.field b' fn, st1)
    | .index b ix => do
      let (b', st1) ← hygienicSubst d st smap replFvs b
      let (ix', st2) ← hygienicSubst d st1 smap replFvs ix
      some (.index b' ix', st2)
    | .call fn args => do
      let (args', st1) ← args.foldlM (fun (acc, s) a => do
        let (a', s') ← hygienicSubst d s smap replFvs a
        some (a' :: acc, s')) ([], st)
      some (.call fn args'.reverse, st1)
    | .unOp op a => do
      let (a', st1) ← hygienicSubst d st smap replFvs a
      some (.unOp op a', st1)
    | .binOp op l r => do
      let (l', st1) ← hygienicSubst d st smap replFvs l
      let (r', st2) ← hygienicSubst d st1 smap replFvs r
      some (.binOp op l' r', st2)
    | .letE n v b => do
      let (v', st1) ← hygienicSubst d st smap replFvs v
      let smap' := smap.filter (·.1 != n)
      if replFvs.contains n then do
        let (fr, st2) := freshName st1 n "hyg"
        let bRen ← alphaRenameAExpr d n fr b
        let (b', st3) ← hygienicSubst d st2 smap' replFvs bRen
        some (.letE fr v' b', st3)
      else do
        let (b', st2) ← hygienicSubst d st1 smap' replFvs b
        some (.letE n v' b', st2)
    | .ifE c t el => do
      let (c', st1) ← hygienicSubst d st smap replFvs c
      let (t', st2) ← hygienicSubst d st1 smap replFvs t
      let (el', st3) ← hygienicSubst d st2 smap replFvs el
      some (.ifE c' t' el', st3)
    | .matchE sc arms => do
      let (sc', st1) ← hygienicSubst d st smap replFvs sc
      let (arms', st2) ← arms.foldlM (fun (acc, s) (ctor, bs, bd) => do
        let smap' := smap.filter (fun p => !(bs.contains p.1))
        let (bs', bdRen, s1) ← bs.foldlM (fun (ba, bcur, sx) b => do
          if replFvs.contains b then do
            let (fr, sx') := freshName sx b "hyg"
            let bcur' ← alphaRenameAExpr d b fr bcur
            some (fr :: ba, bcur', sx')
          else some (b :: ba, bcur, sx)) ([], bd, s)
        let (bd', s2) ← hygienicSubst d s1 smap' replFvs bdRen
        some ((ctor, bs'.reverse, bd') :: acc, s2)) ([], st1)
      some (.matchE sc' arms'.reverse, st2)
    | .quant k v lo hi bd => do
      let (lo', st1) ← hygienicSubst d st smap replFvs lo
      let (hi', st2) ← hygienicSubst d st1 smap replFvs hi
      let smap' := smap.filter (·.1 != v)
      if replFvs.contains v then do
        let (fr, st3) := freshName st2 v "hyg"
        let bdRen ← alphaRenameAExpr d v fr bd
        let (bd', st4) ← hygienicSubst d st3 smap' replFvs bdRen
        some (.quant k fr lo' hi' bd', st4)
      else do
        let (bd', st3) ← hygienicSubst d st2 smap' replFvs bd
        some (.quant k v lo' hi' bd', st3)
    | .comp el v src flt => do
      let (src', st1) ← hygienicSubst d st smap replFvs src
      let smap' := smap.filter (·.1 != v)
      let (v', el0, flt0, st2) ←
        if replFvs.contains v then do
          let (fr, s') := freshName st1 v "hyg"
          let elR ← alphaRenameAExpr d v fr el
          let fltR ← match flt with
            | none => some none
            | some f => (alphaRenameAExpr d v fr f).map some
          some (fr, elR, fltR, s')
        else some (v, el, flt, st1)
      let (el', st3) ← hygienicSubst d st2 smap' replFvs el0
      let (flt', st4) ← match flt0 with
        | some f => do
          let (f', s') ← hygienicSubst d st3 smap' replFvs f
          some (some f', s')
        | none => some (none, st3)
      some (.comp el' v' src' flt', st4)
    | .aggComp k el v src rhi flt grp => do
      let (src', st1) ← hygienicSubst d st smap replFvs src
      let (rhi', st2) ← match rhi with
        | some h => do
          let (h', s') ← hygienicSubst d st1 smap replFvs h
          some (some h', s')
        | none => some (none, st1)
      let smap' := smap.filter (·.1 != v)
      let (v', el0, flt0, grp0, st3) ←
        if replFvs.contains v then do
          let (fr, s') := freshName st2 v "hyg"
          let elR ← alphaRenameAExpr d v fr el
          let fltR ← match flt with
            | none => some none
            | some f => (alphaRenameAExpr d v fr f).map some
          let grpR ← match grp with
            | none => some none
            | some g => (alphaRenameAExpr d v fr g).map some
          some (fr, elR, fltR, grpR, s')
        else some (v, el, flt, grp, st2)
      let (el', st4) ← hygienicSubst d st3 smap' replFvs el0
      let (flt', st5) ← match flt0 with
        | some f => do
          let (f', s') ← hygienicSubst d st4 smap' replFvs f
          some (some f', s')
        | none => some (none, st4)
      let (grp', st6) ← match grp0 with
        | some g => do
          let (g', s') ← hygienicSubst d st5 smap' replFvs g
          some (some g', s')
        | none => some (none, st5)
      some (.aggComp k el' v' src' rhi' flt' grp', st6)
    | .orderBy src ks tie => do
      let (src', st1) ← hygienicSubst d st smap replFvs src
      some (.orderBy src' ks tie, st1)
    | .best v ty rng wp dir objs tie emp => do
      let (rng', st1) ← match rng with
        | some (lo, hi) => do
          let (lo', s1) ← hygienicSubst d st smap replFvs lo
          let (hi', s2) ← hygienicSubst d s1 smap replFvs hi
          some (some (lo', hi'), s2)
        | none => some (none, st)
      let smap' := smap.filter (·.1 != v)
      let (v', wp0, objs0, st2) ←
        if replFvs.contains v then do
          let (fr, s') := freshName st1 v "hyg"
          let wpR ← alphaRenameAExpr d v fr wp
          let objsR ← mapOpt (alphaRenameAExpr d v fr) objs
          some (fr, wpR, objsR, s')
        else some (v, wp, objs, st1)
      let (wp', st3) ← hygienicSubst d st2 smap' replFvs wp0
      let (objs', st4) ← objs0.foldlM (fun (acc, s) o => do
        let (o', s') ← hygienicSubst d s smap' replFvs o
        some (o' :: acc, s')) ([], st3)
      some (.best v' ty rng' wp' dir objs'.reverse tie emp, st4)
    | .distinct src => do
      let (src', st1) ← hygienicSubst d st smap replFvs src
      some (.distinct src', st1)
    | .groupBy v src k => do
      let (src', st1) ← hygienicSubst d st smap replFvs src
      let smap' := smap.filter (·.1 != v)
      let (v', k0, st2) ←
        if replFvs.contains v then do
          let (fr, s') := freshName st1 v "hyg"
          let kR ← alphaRenameAExpr d v fr k
          some (fr, kR, s')
        else some (v, k, st1)
      let (k', st3) ← hygienicSubst d st2 smap' replFvs k0
      some (.groupBy v' src' k', st3)
    | other => some (other, st)

private def substAExpr (st : ElabState) (smap : List (String × AExpr)) (e : AExpr) : Option (AExpr × ElabState) :=
  let fvs := smap.foldl (fun acc (_, v) => acc ++ freeVarsAExpr ELAB_MAX_PARSE_DEPTH [] v) []
  hygienicSubst ELAB_MAX_PARSE_DEPTH st smap fvs e

private def resolveATypeEnv : Nat → List (String × AType) → AType → AType
  | 0, _, t => t
  | d + 1, tenv, t =>
    match t with
    | .named nm [] => match lookupType tenv nm with | some r => r | none => t
    | .seq el lo hi => .seq (resolveATypeEnv d tenv el) lo hi
    | .map k v c => .map (resolveATypeEnv d tenv k) (resolveATypeEnv d tenv v) c
    | .set el c => .set (resolveATypeEnv d tenv el) c
    | .result ok er => .result (resolveATypeEnv d tenv ok) (resolveATypeEnv d tenv er)
    | .option inn => .option (resolveATypeEnv d tenv inn)
    | .linear inn => .linear (resolveATypeEnv d tenv inn)
    | .secret inn => .secret (resolveATypeEnv d tenv inn)
    | .refined b p => .refined (resolveATypeEnv d tenv b) p
    | other => other

/-- Extract finite refinement upper bound `self < UB` from a domain type (for `best`). -/
private def extractUpperBound (st : ElabState) (ty : AType) : Option AExpr :=
  let rec fromPred : AExpr → Option AExpr
    | .binOp .lt (.var "self") hi => some hi
    | .binOp .le (.var "self") hi => some (.binOp .add hi (.u64Lit 1))
    | .binOp .and l r => (fromPred l).orElse (fun _ => fromPred r)
    | _ => none
  match ty with
  | .refined _ p => fromPred p
  | .named nm [] =>
    match lookupAlias st nm with
    | some al => al.refinement.bind fromPred
    | none => none
  | _ => none

/-- Expand a depth-bounded chain of `view` calls on an expression (rejecting cycles). -/
private def expandViewChain : Nat → ElabState → AExpr → Option (List String × AExpr × ElabState)
  | 0, _, _ => none
  | d + 1, st, e =>
    match e with
    | .call fn args =>
      match lookupView st fn with
      | none => some ([], e, st)
      | some vd =>
        if st.activeViews.contains fn || args.length != vd.params.length then none
        else do
          let smap := (vd.params.map (·.name)).zip args
          let (body', st1) ← substAExpr { st with activeViews := fn :: st.activeViews, usedViews := true } smap vd.body
          let (more, finalE, st2) ← expandViewChain d st1 body'
          some (fn :: more, finalE, { st2 with activeViews := st.activeViews })
    | _ => some ([], e, st)

private def bindAliasArgs (tenv : List (String × AType)) (cenv : List (String × Nat)) :
    List ATemplateParam → List ATemplateArg → List (String × AType) → List (String × Nat) →
    Option (List (String × AType) × List (String × Nat))
  | [], [], ta, ca => some (ta, ca)
  | .tyParam pn :: ps, .ty aty :: as_, ta, ca =>
    bindAliasArgs tenv cenv ps as_ ((pn, resolveATypeEnv ELAB_MAX_PARSE_DEPTH tenv aty) :: ta) ca
  | .constParam pn :: ps, .const ce :: as_, ta, ca => do
    let v ← evalAConst cenv ce
    bindAliasArgs tenv cenv ps as_ ta ((pn, v) :: ca)
  | .constParam pn :: ps, .ty (.named vn []) :: as_, ta, ca => do
    let v ← lookupConst cenv vn
    bindAliasArgs tenv cenv ps as_ ta ((pn, v) :: ca)
  | _, _, _, _ => none

/-- Lower an authoring `AType` into `(CanonV4Type, List AExpr)` (lifted refinement predicates
    and dependent bounds), matching `authoring_v4.rs::lower_type`. -/
private def lowerAType : Nat → ElabState → List (String × AType) → List (String × Nat) →
    List String → AType → Option (CanonV4Type × List AExpr × ElabState)
  | 0, _, _, _, _, _ => none
  | d + 1, st, tenv, cenv, vis, ty =>
    match ty with
    | .unit => some (.unit, [], st)
    | .bool => some (.bool, [], st)
    | .u8 => some (.u8, [], st)
    | .u64 => some (.u64, [], st)
    | .i64 => some (.i64, [], st)
    | .int => some (.int, [], st)
    | .rat => some (.rat, [], st)
    | .bitVec w => do
      let wv ← evalAConst cenv w
      if 1 ≤ wv && wv ≤ 256 then some (.bitVec wv, [], st) else none
    | .bytes lo hi => do
      let l ← evalAConst cenv lo
      let h ← evalAConst cenv hi
      if l ≤ h then some (.seq .u8 l h, [], st) else none
    | .seq el lo hi => do
      let (cel, elRefs, st1) ← lowerAType d st tenv cenv vis el
      let (seqRefs, st2) ←
        if elRefs.isEmpty then some ([], st1)
        else do
          let (iv, s1) := freshName st1 "i" "ref"
          let pred := conjoinAExprs elRefs
          let (body, s2) ← substAExpr s1 [("self", .index (.var "self") (.var iv))] pred
          some ([.quant .forallQ iv (.u64Lit 0) (.call "len" [.var "self"]) body],
                { s2 with usedRefines := true })
      match lo, hi with
      | .var lv, .var hv =>
        if (lookupConst cenv lv).isNone && lv == hv then
          if vis.contains lv then
            let lenEq := AExpr.binOp .eq (.call "len" [.var "self"]) (.var lv)
            some (.seq cel 0 1024, lenEq :: seqRefs, { st2 with usedRefines := true })
          else none
        else do
          let l ← evalAConst cenv lo
          let h ← evalAConst cenv hi
          if l ≤ h then some (.seq cel l h, seqRefs, st2) else none
      | _, _ => do
        let l ← evalAConst cenv lo
        let h ← evalAConst cenv hi
        if l ≤ h then some (.seq cel l h, seqRefs, st2) else none
    | .map k v cap => do
      let (ck, kr, st1) ← lowerAType d st tenv cenv vis k
      let (cv, vr, st2) ← lowerAType d st1 tenv cenv vis v
      if !kr.isEmpty || !vr.isEmpty then none
      else do
        let c ← evalAConst cenv cap
        if c ≥ 1 then some (.map ck cv c, [], st2) else none
    | .set el cap => do
      let (cel, er, st1) ← lowerAType d st tenv cenv vis el
      if !er.isEmpty then none
      else do
        let c ← evalAConst cenv cap
        if c ≥ 1 then some (.map cel .unit c, [], st1) else none
    | .result okT errT => do
      let (co, okR, st1) ← lowerAType d st tenv cenv vis okT
      let (ce, errR, st2) ← lowerAType d st1 tenv cenv vis errT
      if okR.isEmpty && errR.isEmpty then some (.result co ce, [], st2)
      else do
        let (ov, s1) := freshName st2 "v" "ref"
        let (ev, s2) := freshName s1 "e" "ref"
        let (okB, s3) ←
          if okR.isEmpty then some (.boolLit true, s2)
          else substAExpr s2 [("self", .var ov)] (conjoinAExprs okR)
        let (errB, s4) ←
          if errR.isEmpty then some (.boolLit true, s3)
          else substAExpr s3 [("self", .var ev)] (conjoinAExprs errR)
        let m := AExpr.matchE (.var "self") [("Ok", [ov], okB), ("Err", [ev], errB)]
        some (.result co ce, [m], { s4 with usedRefines := true })
    | .option inn => do
      let (ci, innR, st1) ← lowerAType d st tenv cenv vis inn
      if innR.isEmpty then some (.option ci, [], st1)
      else do
        let (vv, s1) := freshName st1 "v" "ref"
        let (someB, s2) ← substAExpr s1 [("self", .var vv)] (conjoinAExprs innR)
        let m := AExpr.matchE (.var "self") [("Some", [vv], someB), ("None", [], .boolLit true)]
        some (.option ci, [m], { s2 with usedRefines := true })
    | .linear inn => do
      let (ci, r, st1) ← lowerAType d st tenv cenv vis inn
      some (.linear ci, r, st1)
    | .secret inn => do
      let (ci, r, st1) ← lowerAType d st tenv cenv vis inn
      some (.secret ci, r, st1)
    | .refined base pred => do
      let (cb, br, st1) ← lowerAType d st tenv cenv vis base
      let cSubst := cenv.map fun (k, v) => (k, AExpr.u64Lit v)
      let (predSub, st2) ← substAExpr st1 cSubst pred
      some (cb, br ++ [predSub], { st2 with usedRefines := true })
    | .named nm args =>
      if args.isEmpty then
        match lookupType tenv nm with
        | some bound => lowerAType d st [] cenv vis bound
        | none =>
          match lookupAlias st nm with
          | some al =>
            if !al.params.isEmpty then none
            else do
              let (cb, br, st1) ← lowerAType d st [] cenv vis al.baseTy
              match al.refinement with
              | some p => do
                let cSubst := cenv.map fun (k, v) => (k, AExpr.u64Lit v)
                let (pSub, st2) ← substAExpr st1 cSubst p
                let fvs := freeVarsAExpr ELAB_MAX_PARSE_DEPTH [] pSub
                if fvs.any (fun fv => fv != "self" && !(vis.contains fv)) then none
                else some (cb, br ++ [pSub], { st2 with usedRefines := true })
              | none => some (cb, br, st1)
          | none => some (.named nm, [], st)
      else
        match lookupAlias st nm with
        | none => none
        | some al =>
          if al.params.length != args.length then none
          else do
            let (newT, newC) ← bindAliasArgs tenv cenv al.params args tenv cenv
            let (cb, br, st1) ← lowerAType d st newT newC vis al.baseTy
            match al.refinement with
            | some p => do
              let cSubst := newC.map fun (k, v) => (k, AExpr.u64Lit v)
              let (pSub, st2) ← substAExpr st1 cSubst p
              let fvs := freeVarsAExpr ELAB_MAX_PARSE_DEPTH [] pSub
              if fvs.any (fun fv => fv != "self" && !(vis.contains fv)) then none
              else some (cb, br ++ [pSub], { st2 with usedRefines := true })
            | none => some (cb, br, st1)

private def lowerExprListWith (recLower : ElabState → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) : List AExpr → List CanonV4Expr → Option (List CanonV4Expr × ElabState)
  | [], acc => some (acc.reverse, st)
  | a :: rest, acc => do
    let (ca, st1) ← recLower st a
    lowerExprListWith recLower st1 rest (ca :: acc)

private def lowerArmsWith (recLower : ElabState → List String → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) :
    List (String × List String × AExpr) → List (String × List String × CanonV4Expr) →
    Option (List (String × List String × CanonV4Expr) × ElabState)
  | [], acc => some (acc.reverse, st)
  | (c, bs, bd) :: rest, acc => do
    let (cbd, st1) ← recLower st bs bd
    lowerArmsWith recLower st1 rest ((c, bs, cbd) :: acc)

private def lowerEqCompWith (recLower : ElabState → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) (lhs el : AExpr) (v : String) (src : AExpr) (flt : Option AExpr) :
    Option (CanonV4Expr × ElabState) := do
  let (resC, st1) ← recLower { st with usedViews := true } lhs
  let (srcC, st2) ← recLower st1 src
  let lenRes := CanonV4Expr.call "len" [resC]
  let lenSrc := CanonV4Expr.call "len" [srcC]
  match flt with
  | some f => do
    let (i1, st3) := freshName st2 "i" "comp"
    let (k1, st4) := freshName st3 "k" "comp"
    let (i2, st5) := freshName st4 "i" "comp"
    let (j1, st6) := freshName st5 "j" "comp"
    let (pi1A, s1) ← substAExpr st6 [(v, .index src (.var i1))] f
    let (pi1, s2) ← recLower s1 pi1A
    let (pi2A, s3) ← substAExpr s2 [(v, .index src (.var i2))] f
    let (pi2, s4) ← recLower s3 pi2A
    let (pj1A, s5) ← substAExpr s4 [(v, .index src (.var j1))] f
    let (pj1, s6) ← recLower s5 pj1A
    let (ei2A, s7) ← substAExpr s6 [(v, .index src (.var i2))] el
    let (ei2, s8) ← recLower s7 ei2A
    let lenEq := CanonV4Expr.binOp .eq lenRes (.quant .countQ i1 (.u64Lit 0) lenSrc pi1)
    let pfxEq := CanonV4Expr.binOp .eq (.quant .countQ j1 (.u64Lit 0) (.var i2) pj1) (.var k1)
    let valEq := CanonV4Expr.binOp .eq (.index resC (.var k1)) ei2
    let stable := CanonV4Expr.quant .forallQ k1 (.u64Lit 0) lenRes
      (.quant .existsQ i2 (.u64Lit 0) lenSrc (.binOp .and valEq (.binOp .and pi2 pfxEq)))
    some (.binOp .and lenEq stable, s8)
  | none => do
    let (k1, st3) := freshName st2 "k" "comp"
    let (elA, s1) ← substAExpr st3 [(v, .index src (.var k1))] el
    let (elC, s2) ← recLower s1 elA
    let lenEq := CanonV4Expr.binOp .eq lenRes lenSrc
    let mapEq := CanonV4Expr.quant .forallQ k1 (.u64Lit 0) lenRes
      (.binOp .eq (.index resC (.var k1)) elC)
    some (.binOp .and lenEq mapEq, s2)

private def lowerEqOrderByWith (recLower : ElabState → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) (lhs src : AExpr) (ks : List AOrderKey) (tieOpt : Option AOrderTie) :
    Option (CanonV4Expr × ElabState) := do
  let tie ← tieOpt
  let (resC, st1) ← recLower { st with usedViews := true } lhs
  let lenRes := CanonV4Expr.call "len" [resC]
  let (baseSrc, fltOpt, compVar) := match src with
    | .comp (.var ev) v inner flt => if ev == v then (inner, flt, some v) else (src, none, none)
    | _ => (src, none, none)
  let (srcC, st2) ← recLower st1 baseSrc
  let lenSrc := CanonV4Expr.call "len" [srcC]
  let (iCnt, st3) := freshName st2 "i" "ord"
  let (kM, st4) := freshName st3 "k" "ord"
  let (aM, st5) := freshName st4 "a" "ord"
  let (bM, st6) := freshName st5 "b" "ord"
  let (lenEq, msEq, st7) ← match fltOpt, compVar with
    | some flt, some cv => do
      let (piA, s1) ← substAExpr st6 [(cv, .index baseSrc (.var iCnt))] flt
      let (piC, s2) ← recLower s1 piA
      let (pkA, s3) ← substAExpr s2 [(cv, .index lhs (.var kM))] flt
      let (pkC, s4) ← recLower s3 pkA
      let (pbA, s5) ← substAExpr s4 [(cv, .index baseSrc (.var bM))] flt
      let (pbC, s6) ← recLower s5 pbA
      let le := CanonV4Expr.binOp .eq lenRes (.quant .countQ iCnt (.u64Lit 0) lenSrc piC)
      let resK := CanonV4Expr.index resC (.var kM)
      let cntRes := CanonV4Expr.quant .countQ aM (.u64Lit 0) lenRes
        (.binOp .eq (.index resC (.var aM)) resK)
      let cntSrc := CanonV4Expr.quant .countQ bM (.u64Lit 0) lenSrc
        (.binOp .and pbC (.binOp .eq (.index srcC (.var bM)) resK))
      let ms := CanonV4Expr.quant .forallQ kM (.u64Lit 0) lenRes
        (.binOp .and pkC (.binOp .eq cntRes cntSrc))
      some (le, ms, s6)
    | _, _ =>
      let le := CanonV4Expr.binOp .eq lenRes lenSrc
      let resK := CanonV4Expr.index resC (.var kM)
      let cntRes := CanonV4Expr.quant .countQ aM (.u64Lit 0) lenRes
        (.binOp .eq (.index resC (.var aM)) resK)
      let cntSrc := CanonV4Expr.quant .countQ bM (.u64Lit 0) lenSrc
        (.binOp .eq (.index srcC (.var bM)) resK)
      let ms := CanonV4Expr.quant .forallQ kM (.u64Lit 0) lenRes (.binOp .eq cntRes cntSrc)
      some (le, ms, st6)
  let (iOrd, st8) := freshName st7 "i" "ord"
  let (jOrd, st9) := freshName st8 "j" "ord"
  let ei := CanonV4Expr.index resC (.var iOrd)
  let ej := CanonV4Expr.index resC (.var jOrd)
  let tiePred := match tie with
    | .fieldAsc f => CanonV4Expr.binOp .le (.field ei f) (.field ej f)
    | .fieldDesc f => CanonV4Expr.binOp .ge (.field ei f) (.field ej f)
    | .lexicographic | .smallest => CanonV4Expr.binOp .le ei ej
    | .largest => CanonV4Expr.binOp .ge ei ej
    | .unique => CanonV4Expr.boolLit false
    | .any => CanonV4Expr.boolLit true
  let ordPred := ks.reverse.foldl (fun acc key =>
    let ki := CanonV4Expr.field ei key.field
    let kj := CanonV4Expr.field ej key.field
    let sop := match key.dir with | .asc => CanonV4BinOp.lt | .desc => CanonV4BinOp.gt
    CanonV4Expr.binOp .or (.binOp sop ki kj) (.binOp .and (.binOp .eq ki kj) acc)) tiePred
  let sorted := CanonV4Expr.quant .forallQ iOrd (.u64Lit 0) lenRes
    (.quant .forallQ jOrd (.binOp .add (.var iOrd) (.u64Lit 1)) lenRes ordPred)
  some (.binOp .and (.binOp .and lenEq msEq) sorted, st9)

private def lowerEqBestWith (recLower : ElabState → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) (lhs : AExpr) (v : String) (domTy : AType) (expRng : Option (AExpr × AExpr))
    (wp : AExpr) (dir : AOptDir) (objs : List AExpr)
    (tie : CanonV4TiePolicy) (empOpt : Option ABestEmpty) : Option (CanonV4Expr × ElabState) := do
  let emp ← empOpt
  let st0 := { st with usedViews := true, tieOverride := some tie }
  let (loC, hiC, st1) ← match expRng with
    | some (lo, hi) => do
      let (l, s1) ← recLower st0 lo
      let (h, s2) ← recLower s1 hi
      some (l, h, s2)
    | none => do
      let ub ← extractUpperBound st0 domTy
      let (h, s1) ← recLower st0 ub
      some (.u64Lit 0, h, s1)
  let (resC, st2) ← recLower st1 lhs
  let (pEx, st3) := freshName st2 v "best"
  let (selV, st4) := freshName st3 v "sel"
  let (qV, st5) := freshName st4 "q" "best"
  let (pExA, s1) ← substAExpr st5 [(v, .var pEx)] wp
  let (pExC, s2) ← recLower s1 pExA
  let (pSelA, s3) ← substAExpr s2 [(v, .var selV)] wp
  let (pSelC, s4) ← recLower s3 pSelA
  let (pQA, s5) ← substAExpr s4 [(v, .var qV)] wp
  let (pQC, s6) ← recLower s5 pQA
  let exFeas := CanonV4Expr.quant .existsQ pEx loC hiC pExC
  let tieCmp := match tie with
    | .lexicographic | .smallest => CanonV4Expr.binOp .le (.var selV) (.var qV)
    | .largest => CanonV4Expr.binOp .ge (.var selV) (.var qV)
    | .unique => CanonV4Expr.binOp .eq (.var selV) (.var qV)
    | .any => CanonV4Expr.boolLit true
  let sop := match dir with | .minimize => CanonV4BinOp.lt | .maximize => CanonV4BinOp.gt
  let (optCmp, s7) ← objs.reverse.foldlM (fun (acc, s) obj => do
    let (oSelA, sa) ← substAExpr s [(v, .var selV)] obj
    let (oSelC, sb) ← recLower sa oSelA
    let (oQA, sc) ← substAExpr sb [(v, .var qV)] obj
    let (oQC, sd) ← recLower sc oQA
    some (CanonV4Expr.binOp .or (.binOp sop oSelC oQC) (.binOp .and (.binOp .eq oSelC oQC) acc), sd))
    (tieCmp, s6)
  let inBnd := CanonV4Expr.binOp .and (.binOp .ge (.var selV) loC) (.binOp .lt (.var selV) hiC)
  let optSel := CanonV4Expr.binOp .and (.binOp .and inBnd pSelC)
    (.quant .forallQ qV loC hiC (.binOp .imp pQC optCmp))
  match emp with
  | .noneVal =>
    let (unV, s8) := freshName s7 v "unused"
    some (.ifE exFeas
      (.matchE resC [("Some", [selV], optSel), ("None", [], .boolLit false)])
      (.matchE resC [("None", [], .boolLit true), ("Some", [unV], .boolLit false)]), s8)
  | .reject _ =>
    some (.ifE exFeas (.letE selV resC optSel) (.boolLit false), s7)

private def lowerEqDistinctWith (recLower : ElabState → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) (lhs src : AExpr) : Option (CanonV4Expr × ElabState) := do
  let (resC, st1) ← recLower { st with usedViews := true } lhs
  let (srcC, st2) ← recLower st1 src
  let lenRes := CanonV4Expr.call "len" [resC]
  let lenSrc := CanonV4Expr.call "len" [srcC]
  let (i1, st3) := freshName st2 "i" "dist"
  let (j1, st4) := freshName st3 "j" "dist"
  let (k1, st5) := freshName st4 "k" "dist"
  let (m1, st6) := freshName st5 "m" "dist"
  let (m2, st7) := freshName st6 "m" "dist"
  let (k2, st8) := freshName st7 "k" "dist"
  let noDups := CanonV4Expr.quant .forallQ i1 (.u64Lit 0) lenRes
    (.quant .forallQ j1 (.binOp .add (.var i1) (.u64Lit 1)) lenRes
      (.binOp .ne (.index resC (.var i1)) (.index resC (.var j1))))
  let fwd := CanonV4Expr.quant .forallQ k1 (.u64Lit 0) lenSrc
    (.quant .existsQ m1 (.u64Lit 0) lenRes
      (.binOp .eq (.index resC (.var m1)) (.index srcC (.var k1))))
  let rev := CanonV4Expr.quant .forallQ m2 (.u64Lit 0) lenRes
    (.quant .existsQ k2 (.u64Lit 0) lenSrc
      (.binOp .eq (.index resC (.var m2)) (.index srcC (.var k2))))
  some (conjoinCanonExprs [noDups, fwd, rev], st8)

private def lowerEqGroupedAggWith (recLower : ElabState → AExpr → Option (CanonV4Expr × ElabState))
    (st : ElabState) (lhs : AExpr) (k : CanonV4QuantKind) (el : AExpr) (v : String) (src : AExpr)
    (flt : Option AExpr) (keyE : AExpr) : Option (CanonV4Expr × ElabState) := do
  let (resC, st1) ← recLower { st with usedViews := true } lhs
  let (srcC, st2) ← recLower st1 src
  let lenSrc := CanonV4Expr.call "len" [srcC]
  let (outI, st3) := freshName st2 "g" "grp"
  let (inJ, st4) := freshName st3 "j" "grp"
  let (koA, s1) ← substAExpr st4 [(v, .index src (.var outI))] keyE
  let (koC, s2) ← recLower s1 koA
  let (kiA, s3) ← substAExpr s2 [(v, .index src (.var inJ))] keyE
  let (kiC, s4) ← recLower s3 kiA
  let keyEq := CanonV4Expr.binOp .eq kiC koC
  let (cond, s5) ← match flt with
    | some f => do
      let (fA, sa) ← substAExpr s4 [(v, .index src (.var inJ))] f
      let (fC, sb) ← recLower sa fA
      some (.binOp .and keyEq fC, sb)
    | none => some (keyEq, s4)
  let (inBody, s6) ← match k with
    | .sumQ => do
      let (eA, sa) ← substAExpr s5 [(v, .index src (.var inJ))] el
      let (eC, sb) ← recLower sa eA
      some (.ifE cond eC (.u64Lit 0), sb)
    | _ => some (cond, s5)
  some (.quant .forallQ outI (.u64Lit 0) lenSrc
    (.binOp .eq (.index resC koC) (.quant k inJ (.u64Lit 0) lenSrc inBody)), s6)

/-- Lower an authoring `AExpr` into normalized `CanonV4Expr`, expanding views,
    comprehensions, `order by ... tie`, `best`, `distinct`, `group by` (both map-equality
    and indexed `...[k]`), primes, and compile-time const bindings (with lexical shadowing!).
    Pure structural recursion on fuel `d : Nat` (zero mutual WF!). -/
private def lowerAExpr : Nat → ElabState → List (String × Nat) → List String →
    AExpr → Option (CanonV4Expr × ElabState)
  | 0, _, _, _, _ => none
  | d + 1, st, cenv, states, e =>
    let recL (s : ElabState) (ex : AExpr) := lowerAExpr d s cenv states ex
    match e with
    | .binOp .eq lhs rhs =>
      match expandViewChain ELAB_MAX_TEMPLATE_DEPTH st rhs with
      | none => none
      | some (chain, rhs', stV) =>
        let stIn := { stV with activeViews := chain ++ stV.activeViews }
        let res? : Option (CanonV4Expr × ElabState) :=
          match rhs' with
          | .comp el v src flt => lowerEqCompWith recL stIn lhs el v src flt
          | .orderBy src ks tie => lowerEqOrderByWith recL stIn lhs src ks tie
          | .best v ty rng wp dir objs tie emp =>
            lowerEqBestWith recL stIn lhs v ty rng wp dir objs tie emp
          | .distinct src => lowerEqDistinctWith recL stIn lhs src
          | .aggComp k el v src none flt (some grp) =>
            lowerEqGroupedAggWith recL stIn lhs k el v src flt grp
          | _ =>
            if !chain.isEmpty then do
              let (cl, st1) ← recL stIn lhs
              let (cr, st2) ← recL st1 rhs'
              some (.binOp .eq cl cr, st2)
            else do
              let (cl, st1) ← recL st lhs
              let (cr, st2) ← recL st1 rhs
              some (.binOp .eq cl cr, st2)
        res?.map fun (ce, stOut) => (ce, { stOut with activeViews := st.activeViews })
    | .unitLit => some (.unitLit, st)
    | .boolLit b => some (.boolLit b, st)
    | .u64Lit v => some (.u64Lit v, st)
    | .i64Lit v => some (.i64Lit v, st)
    | .ratLit n den => some (.ratLit n den, st)
    | .strLit s => some (.strLit s, st)
    | .var nm =>
      match lookupConst cenv nm with
      | some v => some (.u64Lit v, st)
      | none => some (.var nm, st)
    | .old nm => some (.old nm, st)
    | .next nm => some (.next nm, st)
    | .prime nm => if states.contains nm then some (.next nm, st) else none
    | .field b fn => do
      let (cb, st1) ← recL st b
      some (.field cb fn, st1)
    | .index (.aggComp k el v src none flt (some keyE)) ix => do
      -- Indexed `group by`: `sum(e.val for e in xs [where p] group by e.key)[k]`
      let (keyVal, st1) ← recL st ix
      let (srcC, st2) ← recL st1 src
      let (iv, st3) := freshName st2 "i" "grp"
      let smap := [(v, AExpr.index src (.var iv))]
      let recInner (s : ElabState) (ex : AExpr) := lowerAExpr d s (dropConst cenv iv) states ex
      let (keySub, st4) ← substAExpr st3 smap keyE
      let (keySubC, st5) ← recInner st4 keySub
      let keyMatch := CanonV4Expr.binOp .eq keySubC keyVal
      let (cond, st6) ← match flt with
        | some f => do
          let (fSub, s1) ← substAExpr st5 smap f
          let (fC, s2) ← recInner s1 fSub
          some (.binOp .and keyMatch fC, s2)
        | none => some (keyMatch, st5)
      let (bodyC, st7) ← match k with
        | .sumQ => do
          let (elSub, s1) ← substAExpr st6 smap el
          let (elC, s2) ← recInner s1 elSub
          some (.ifE cond elC (.u64Lit 0), s2)
        | _ => some (cond, st6)
      some (.quant k iv (.u64Lit 0) (.call "len" [srcC]) bodyC, { st7 with usedViews := true })
    | .index b ix => do
      let (cb, st1) ← recL st b
      let (ci, st2) ← recL st1 ix
      some (.index cb ci, st2)
    | .call fn args =>
      match lookupView st fn with
      | some _ => do
        let (chain, expE, st1) ← expandViewChain ELAB_MAX_TEMPLATE_DEPTH st e
        let (ce, st2) ← recL { st1 with activeViews := chain ++ st1.activeViews } expE
        some (ce, { st2 with activeViews := st.activeViews })
      | none => do
        let (cargs, st1) ← lowerExprListWith recL st args []
        some (.call fn cargs, st1)
    | .unOp op a => do
      let (ca, st1) ← recL st a
      some (.unOp op ca, st1)
    | .binOp op l r => do
      let (cl, st1) ← recL st l
      let (cr, st2) ← recL st1 r
      some (.binOp op cl cr, st2)
    | .letE nm v b => do
      let (cv, st1) ← recL st v
      let (cb, st2) ← lowerAExpr d st1 (dropConst cenv nm) states b
      some (.letE nm cv cb, st2)
    | .ifE c t el => do
      let (cc, st1) ← recL st c
      let (ct, st2) ← recL st1 t
      let (ce, st3) ← recL st2 el
      some (.ifE cc ct ce, st3)
    | .matchE sc arms => do
      let (csc, st1) ← recL st sc
      let (carms, st2) ← lowerArmsWith (fun s bs ex => lowerAExpr d s (dropConsts cenv bs) states ex) st1 arms []
      some (.matchE csc carms, st2)
    | .quant k v lo hi bd => do
      let (clo, st1) ← recL st lo
      let (chi, st2) ← recL st1 hi
      let (cbd, st3) ← lowerAExpr d st2 (dropConst cenv v) states bd
      some (.quant k v clo chi cbd, st3)
    | .aggComp k el v src (some hi) flt none => do
      let (clo, st1) ← recL st src
      let (chi, st2) ← recL st1 hi
      let innerCenv := dropConst cenv v
      let (cel, st3) ← lowerAExpr d st2 innerCenv states el
      let (body, st4) ← match flt with
        | some f => do
          let (cf, s') ← lowerAExpr d st3 innerCenv states f
          if k == .sumQ then some (.ifE cf cel (.u64Lit 0), s')
          else some (cf, s')
        | none => some (cel, st3)
      some (.quant k v clo chi body, { st4 with usedViews := true })
    | .aggComp k el v src none flt none => do
      let (csrc, st1) ← recL st src
      let (iv, st2) := freshName st1 "i" "agg"
      let smap := [(v, AExpr.index src (.var iv))]
      let innerCenv := dropConst cenv iv
      let (elS, st3) ← substAExpr st2 smap el
      let (cel, st4) ← lowerAExpr d st3 innerCenv states elS
      let (body, st5) ← match flt with
        | some f => do
          let (fS, s1) ← substAExpr st4 smap f
          let (cf, s2) ← lowerAExpr d s1 innerCenv states fS
          if k == .sumQ then some (.ifE cf cel (.u64Lit 0), s2)
          else some (cf, s2)
        | none =>
          if k == .countQ then some (.boolLit true, st4)
          else some (cel, st4)
      some (.quant k iv (.u64Lit 0) (.call "len" [csrc]) body, { st5 with usedViews := true })
    | _ => none

private def lowerACompose (st : ElabState) (cenv : List (String × Nat))
    (c : ACompose) : Option (CanonV4Behavior × ElabState) := do
  let (invs, st1) ← c.invariants.foldlM (fun (acc, s) iv => do
    let (ci, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH s cenv [] iv
    some (acc ++ [ci], s')) ([], st)
  some (.compose { name := c.name, children := c.children, routes := c.routes, invariants := invs }, st1)

/-- Lower `APure` to `CanonV4Behavior.pure` (with lexical `const` shadowing by parameters and `let`s). -/
private def lowerAPure (st : ElabState) (tenv : List (String × AType)) (cenv : List (String × Nat))
    (p : APure) : Option (CanonV4Behavior × ElabState) := do
  let vis0 := cenv.map Prod.fst
  let (cparams, refDoms, vis1, cenv1, st1) ← p.params.foldlM (fun (ps, rds, vis, ce, s) pm => do
    let (cty, refs, s1) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH s tenv ce vis pm.ty
    let ce' := dropConst ce pm.name
    let (rds', s2) ← refs.foldlM (fun (ra, sx) r => do
      let (instR, sx1) ← substAExpr sx [("self", .var pm.name)] r
      let (cr, sx2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH sx1 ce' [] instR
      some (ra ++ [cr], sx2)) (rds, s1)
    some (ps ++ [{ name := pm.name, ty := cty }], rds', pm.name :: vis, ce', s2)) ([], [], vis0, cenv, st)
  if !noDupStrings (cparams.map (·.name)) then none
  else do
    let (retTy, retRefs, st2) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH st1 tenv cenv1 vis1 p.retTy
    let (domDoms, st3) ← p.doms.foldlM (fun (acc, s) dm => do
      let (cd, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH s cenv1 [] dm
      some (acc ++ [cd], s')) (refDoms, st2)
    let (allDoms, st4) ← p.assumes.foldlM (fun (acc, s) am => do
      let (ca, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } cenv1 [] am
      some (acc ++ [ca], s')) (domDoms, st3)
    let dom := conjoinCanonExprs allDoms
    let (loweredLets, letCenv, st4b) ← p.lets.foldlM (fun (acc, ce, s) (ln, lv) => do
      let (clv, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH s ce [] lv
      some (acc ++ [(ln, clv)], dropConst ce ln, s')) ([], cenv1, st4)
    let (accRaw, st5) ← match p.accept with
      | some a => lowerAExpr ELAB_MAX_PARSE_DEPTH st4b letCenv [] a
      | none => some (.boolLit true, st4b)
    let (retEns, st6) ← retRefs.foldlM (fun (acc, s) rr => do
      let (ir, s1) ← substAExpr s [("self", .var "result")] rr
      let (cr, s2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s1 letCenv [] ir
      some (acc ++ [cr], s2)) ([], st5)
    let (allEns, st7) ← p.ensures.foldlM (fun (acc, s) en => do
      let (ce, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH s letCenv [] en
      some (acc ++ [ce], s')) (retEns, st6)
    let ensRaw := conjoinCanonExprs allEns
    let (accept, ensure) := loweredLets.reverse.foldl (fun (ac, en) (ln, clv) =>
      let ac' := if canonMentionsVar ELAB_MAX_PARSE_DEPTH ac ln then .letE ln clv ac else ac
      (ac', .letE ln clv en)) (accRaw, ensRaw)
    let tie := p.tie.orElse (fun _ => st7.tieOverride) |>.getD .unique
    some (.pure { name := p.name, params := cparams, retTy, dom, accept, ensure, tie }, st7)

/-- Lower `ABiRel` to `CanonV4Behavior.birel`. -/
private def lowerABiRel (st : ElabState) (tenv : List (String × AType)) (cenv : List (String × Nat))
    (b : ABiRel) : Option (CanonV4Behavior × ElabState) := do
  let vis := cenv.map Prod.fst
  let (aTy, aRefs, st1) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH st tenv cenv vis b.aTy
  let cenvA := dropConst cenv b.aName
  let (bTy, bRefs, st2) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH st1 tenv cenvA (b.aName :: vis) b.bTy
  let cenvAB := dropConst cenvA b.bName
  let (aRefCs, st3) ← aRefs.foldlM (fun (acc, s) r => do
    let (ir, s1) ← substAExpr s [("self", .var b.aName)] r
    let (cr, s2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s1 cenvAB [] ir
    some (acc ++ [cr], s2)) ([], st2)
  let (bRefCs, st4) ← bRefs.foldlM (fun (acc, s) r => do
    let (ir, s1) ← substAExpr s [("self", .var b.bName)] r
    let (cr, s2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s1 cenvAB [] ir
    some (acc ++ [cr], s2)) ([], st3)
  let (df, st5) ← lowerAExpr ELAB_MAX_PARSE_DEPTH st4 cenvAB [] b.domFwd
  let (di, st6) ← lowerAExpr ELAB_MAX_PARSE_DEPTH st5 cenvAB [] b.domInv
  let (ca, st7) ← lowerAExpr ELAB_MAX_PARSE_DEPTH st6 cenvAB [] b.canonA
  let (cb, st8) ← lowerAExpr ELAB_MAX_PARSE_DEPTH st7 cenvAB [] b.canonB
  let (rl, st9) ← lowerAExpr ELAB_MAX_PARSE_DEPTH st8 cenvAB [] b.rel
  some (.birel { name := b.name, aName := b.aName, aTy, bName := b.bName, bTy,
                 domFwd := conjoinCanonExprs (aRefCs ++ [df]),
                 domInv := conjoinCanonExprs (bRefCs ++ [di]),
                 canonA := ca, canonB := cb, rel := rl }, st9)

private def renameBehaviorAlias (aliasNm : String) : ABehavior → ABehavior
  | .pure p => .pure { p with name := aliasNm }
  | .transition t => .transition { t with name := aliasNm }
  | .birel b => .birel { b with name := aliasNm }
  | .compose c => .compose { c with name := aliasNm }

private def collectBehaviorBinders : ABehavior → List String
  | .pure p =>
    (p.lets.map Prod.fst) ++
    p.doms.foldl (fun a e => a ++ internalBindersAExpr ELAB_MAX_PARSE_DEPTH e) [] ++
    (match p.accept with | some e => internalBindersAExpr ELAB_MAX_PARSE_DEPTH e | none => []) ++
    p.ensures.foldl (fun a e => a ++ internalBindersAExpr ELAB_MAX_PARSE_DEPTH e) []
  | .transition t =>
    t.handlers.foldl (fun acc h =>
      acc ++ h.lets.map Prod.fst ++
      h.ensures.foldl (fun a e => a ++ internalBindersAExpr ELAB_MAX_PARSE_DEPTH e) []) []
  | .birel _ | .compose _ => []

private def collectBehaviorPublicNames : ABehavior → List String
  | .pure p => "result" :: p.params.map (·.name)
  | .transition t => "result" :: t.states.map (·.name)
  | .birel b => [b.aName, b.bName]
  | .compose _ => []

private def bindInstArgs (st : ElabState) (outerT : List (String × AType))
    (outerC : List (String × Nat)) (vis : List String) :
    List ATemplateParam → List ATemplateArg →
    List (String × AType) → List (String × Nat) → List ElabTemplateArg →
    Option (List (String × AType) × List (String × Nat) × List ElabTemplateArg × ElabState)
  | [], [], ta, ca, ea => some (ta, ca, ea.reverse, st)
  | .tyParam pn :: ps, .ty aty :: as_, ta, ca, ea => do
    let resTy := resolveATypeEnv ELAB_MAX_PARSE_DEPTH outerT aty
    let (cty, _, st1) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH st [] outerC vis resTy
    bindInstArgs st1 outerT outerC vis ps as_ ((pn, resTy) :: ta) ca (.tyArg cty :: ea)
  | .constParam pn :: ps, .const ce :: as_, ta, ca, ea => do
    let v ← evalAConst outerC ce
    bindInstArgs st outerT outerC vis ps as_ ta ((pn, v) :: ca) (.constArg v :: ea)
  | .constParam pn :: ps, .ty (.named vn []) :: as_, ta, ca, ea => do
    let v ← lookupConst outerC vn
    bindInstArgs st outerT outerC vis ps as_ ta ((pn, v) :: ca) (.constArg v :: ea)
  | _, _, _, _, _ => none

private def mergeInstExtras (beh : ABehavior) (inst : AInstantiate) : Option ABehavior :=
  match beh with
  | .pure p =>
    if !inst.extraInvariants.isEmpty || !inst.extraViews.isEmpty then none
    else some (.pure { p with ensures := p.ensures ++ inst.extraEnsures,
                              assumes := p.assumes ++ inst.extraAssumes })
  | .transition t =>
    if !inst.extraEnsures.isEmpty then none
    else some (.transition { t with invariants := t.invariants ++ inst.extraInvariants,
                                    assumes := t.assumes ++ inst.extraAssumes,
                                    views := t.views ++ inst.extraViews })
  | .birel b =>
    if !inst.extraInvariants.isEmpty || !inst.extraEnsures.isEmpty ||
       !inst.extraAssumes.isEmpty || !inst.extraViews.isEmpty then none
    else some (.birel b)
  | .compose c =>
    if !inst.extraEnsures.isEmpty || !inst.extraAssumes.isEmpty || !inst.extraViews.isEmpty then none
    else some (.compose { c with invariants := c.invariants ++ inst.extraInvariants })

private def lowerNestedInstsWith
    (recExpand : ElabState → List (String × Nat) → List String → AInstantiate → Option (CanonV4Behavior × ElabState))
    (cs : List CanonV4StateField) (hs : List CanonV4Handler) (invs cons : List CanonV4Expr)
    (rels : List CanonV4Release) (snms vis : List String) (cenv : List (String × Nat)) (s : ElabState) :
    List AInstantiate →
    Option (List CanonV4StateField × List CanonV4Handler × List CanonV4Expr × List CanonV4Expr ×
            List CanonV4Release × List String × List String × List (String × Nat) × ElabState)
  | [] => some (cs, hs, invs, cons, rels, snms, vis, cenv, s)
  | ni :: rest => do
    let (subB, s1) ← recExpand s cenv vis ni
    match subB with
    | .transition subTr => do
      let pfx := ni.aliasName ++ "_"
      let rmap := subTr.states.map (fun sf => (sf.name, pfx ++ sf.name))
      let newStates := subTr.states.map (fun sf => { sf with name := pfx ++ sf.name })
      let newHs ← mapOpt (fun h => do
        let dom' ← renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap h.dom
        let acc' ← renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap h.accept
        let emits' ← mapOpt (fun ec => do
          let args' ← mapOpt (renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap) ec.args
          some { ec with args := args' }) h.emits
        let ens' ← renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap h.ensure
        some { name := pfx ++ h.name, params := h.params, okTy := h.okTy, errTy := h.errTy,
               dom := dom', accept := acc',
               changes := h.changes.map (fun c => (rmap.find? (·.1 == c)).map Prod.snd |>.getD c),
               emits := emits', ensure := ens' }) subTr.handlers
      let newInvs ← mapOpt (renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap) subTr.invariants
      let newCons ← mapOpt (renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap) subTr.conserves
      let newRels ← mapOpt (fun r => do
        let w' ← renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap r.whenE
        let rev' ← renameCanonStateRefs ELAB_MAX_PARSE_DEPTH rmap r.revealE
        some { name := pfx ++ r.name, handler := pfx ++ r.handler, whenE := w', revealE := rev' }) subTr.releases
      let newSnms := newStates.map (·.name)
      let cenv' := dropConsts cenv newSnms
      lowerNestedInstsWith recExpand
        (cs ++ newStates) (hs ++ newHs) (invs ++ newInvs) (cons ++ newCons) (rels ++ newRels)
        (snms ++ newSnms) (newSnms ++ vis) cenv' s1 rest
    | _ => none

mutual
  private def lowerATransition : Nat → ElabState → List (String × AType) → List (String × Nat) →
      ATransition → Option (CanonV4Behavior × ElabState)
    | 0, _, _, _, _ => none
    | d + 1, st, tenv, cenv, tr => do
      let savedAliases := st.typeAliases
      let savedViews := st.views
      let st0 := { st with typeAliases := tr.localTypes ++ st.typeAliases, views := tr.views ++ st.views }
      let vis0 := cenv.map Prod.fst
      let (cstates, stInvs, stNames, vis1, trCenv1, st1) ← tr.states.foldlM
        (fun (cs, invs, snms, vis, ce, s) sf => do
          let (cty, refs, s1) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH s tenv ce vis sf.ty
          let (cinit, s2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s1 ce snms sf.initExpr
          let ce' := dropConst ce sf.name
          let snms' := snms ++ [sf.name]
          let vis' := sf.name :: vis
          let (invs', s3) ← refs.foldlM (fun (ia, sx) r => do
            let (ir, sx1) ← substAExpr sx [("self", .var sf.name)] r
            let (cr, sx2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH sx1 ce' snms' ir
            some (ia ++ [cr], sx2)) (invs, s2)
          some (cs ++ [{ durability := sf.durability, name := sf.name, ty := cty, initExpr := cinit }],
                invs', snms', vis', ce', s3))
        ([], [], [], vis0, cenv, st0)
      let (cstates2, mHandlers, mInvs, mCons, mRels, stNames2, vis2, trCenv2, st2) ←
        lowerNestedInstsWith (fun s ce vis ni => expandAInst d s tenv ce vis ni)
          cstates [] stInvs [] [] stNames vis1 trCenv1 st1 tr.nestedInsts
      -- Transition-level assumptions
      let (trAsms, st3) ← tr.assumes.foldlM (fun (acc, s) a => do
        let (ca, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } trCenv2 stNames2 a
        some (acc ++ [ca], s')) ([], st2)
      -- Monotonicity (`nondecreasing`, `nonincreasing`)
      let (ndClauses, st4) ← tr.nondecreasings.foldlM (fun (acc, s) nd => do
        let (base, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } trCenv2 stNames2 nd
        let nx ← shiftCanonStateRefs ELAB_MAX_PARSE_DEPTH stNames2 true base
        let ol ← shiftCanonStateRefs ELAB_MAX_PARSE_DEPTH stNames2 false base
        if beqExpr nx ol then none else some (acc ++ [.binOp .ge nx ol], s')) ([], st3)
      let (monoClauses, st5) ← tr.nonincreasings.foldlM (fun (acc, s) ni => do
        let (base, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } trCenv2 stNames2 ni
        let nx ← shiftCanonStateRefs ELAB_MAX_PARSE_DEPTH stNames2 true base
        let ol ← shiftCanonStateRefs ELAB_MAX_PARSE_DEPTH stNames2 false base
        if beqExpr nx ol then none else some (acc ++ [.binOp .le nx ol], s')) (ndClauses, st4)
      -- Handlers
      let (handlers, st6) ← tr.handlers.foldlM (fun (hs, s) h => do
        let (cparams, domParts0, hVis, hCenv, s1) ← h.params.foldlM (fun (ps, dps, hv, ce, sx) pm => do
          let (cty, refs, sx1) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH sx tenv ce hv pm.ty
          let ce' := dropConst ce pm.name
          let (dps', sx2) ← refs.foldlM (fun (da, sy) r => do
            let (ir, sy1) ← substAExpr sy [("self", .var pm.name)] r
            let (cr, sy2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH sy1 ce' stNames2 ir
            some (da ++ [cr], sy2)) (dps, sx1)
          some (ps ++ [{ name := pm.name, ty := cty }], dps', pm.name :: hv, ce', sx2)) ([], trAsms, vis2, trCenv2, s)
        if !noDupStrings (cparams.map (·.name)) then none
        else do
          let (okTy, okRefs, s2) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH s1 tenv hCenv hVis h.okTy
          let (errTy, errRefs, s3) ← lowerAType ELAB_MAX_TEMPLATE_DEPTH s2 tenv hCenv hVis h.errTy
          if !errRefs.isEmpty then none
          else do
            let (domParts1, s4) ← h.doms.foldlM (fun (acc, sx) dm => do
              let (cd, sx') ← lowerAExpr ELAB_MAX_PARSE_DEPTH sx hCenv stNames2 dm
              some (acc ++ [cd], sx')) (domParts0, s3)
            let (domParts2, s5) ← h.assumes.foldlM (fun (acc, sx) am => do
              let (ca, sx') ← lowerAExpr ELAB_MAX_PARSE_DEPTH { sx with usedFrames := true } hCenv stNames2 am
              some (acc ++ [ca], sx')) (domParts1, s4)
            let dom := conjoinCanonExprs domParts2
            let (hLoweredLets, hLetCenv, s5b) ← h.lets.foldlM (fun (acc, ce, sx) (ln, lv) => do
              let (clv, sx') ← lowerAExpr ELAB_MAX_PARSE_DEPTH sx ce stNames2 lv
              some (acc ++ [(ln, clv)], dropConst ce ln, sx')) ([], hCenv, s5)
            let (accRaw, s6) ← match h.accept with
              | some a => lowerAExpr ELAB_MAX_PARSE_DEPTH s5b hLetCenv stNames2 a
              | none => some (.boolLit true, s5b)
            let changes := h.changes.getD []
            if !(changes.all (fun ch => stNames2.contains ch)) || !noDupStrings changes then none
            else do
              let s7 := { s6 with usedFrames := true }
              let (cemits, s8) ← h.emits.foldlM (fun (ea, sx) ec => do
                let (cargs, sx') ← ec.args.foldlM (fun (aa, sy) a => do
                  let (ca, sy') ← lowerAExpr ELAB_MAX_PARSE_DEPTH sy hLetCenv stNames2 a
                  some (aa ++ [ca], sy')) ([], sx)
                some (ea ++ [{ name := ec.name, args := cargs }], sx')) ([], s7)
              let (ens0, s9) ← okRefs.foldlM (fun (acc, sx) rr => do
                let (ir, sx1) ← substAExpr sx [("self", .var "result")] rr
                let (cr, sx2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH sx1 hLetCenv stNames2 ir
                some (acc ++ [cr], sx2)) ([], s8)
              let (ens1, s10) ← h.ensures.foldlM (fun (acc, sx) en => do
                let (ce, sx') ← lowerAExpr ELAB_MAX_PARSE_DEPTH sx hLetCenv stNames2 en
                some (acc ++ [ce], sx')) (ens0, s9)
              let ensRaw := conjoinCanonExprs (ens1 ++ monoClauses)
              let (accept, ensure) := hLoweredLets.reverse.foldl (fun (ac, en) (ln, clv) =>
                let ac' := if canonMentionsVar ELAB_MAX_PARSE_DEPTH ac ln then .letE ln clv ac else ac
                (ac', .letE ln clv en)) (accRaw, ensRaw)
              some (hs ++ [{ name := h.name, params := cparams, okTy, errTy,
                             dom, accept, changes, emits := cemits, ensure }], s10))
        (mHandlers, st5)
      -- Invariants, preserves, uniques
      let (invs1, st7) ← tr.invariants.foldlM (fun (acc, s) iv => do
        let (ci, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH s trCenv2 stNames2 iv
        some (acc ++ [ci], s')) (mInvs, st6)
      let (invs2, st8) ← tr.preserves.foldlM (fun (acc, s) pr => do
        let (cp, s') ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } trCenv2 stNames2 pr
        some (acc ++ [cp], s')) (invs1, st7)
      let (invs3, st9) ← tr.uniques.foldlM (fun (acc, s) uq => do
        let (cu, s1) ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } trCenv2 stNames2 uq
        let (iu, s2) := freshName s1 "i" "uniq"
        let (ju, s3) := freshName s2 "j" "uniq"
        let lenU := CanonV4Expr.call "len" [cu]
        let uInv := CanonV4Expr.quant .forallQ iu (.u64Lit 0) lenU
          (.quant .forallQ ju (.binOp .add (.var iu) (.u64Lit 1)) lenU
            (.binOp .ne (.index cu (.var iu)) (.index cu (.var ju))))
        some (acc ++ [uInv], s3)) (invs2, st8)
      -- Relational conservation (strictly rejects reflexive tautologies!)
      let (cons1, st10) ← tr.conserves.foldlM (fun (acc, s) c => do
        let s' := { s with usedFrames := true }
        match c with
        | .binOp .eq _ _ => do
          let (cl, s1) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s' trCenv2 stNames2 c
          match cl with
          | .binOp .eq l r => if beqExpr l r then none else some (acc ++ [cl], s1)
          | _ => none
        | _ => do
          let (base, s1) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s' trCenv2 stNames2 c
          let nx ← shiftCanonStateRefs ELAB_MAX_PARSE_DEPTH stNames2 true base
          let ol ← shiftCanonStateRefs ELAB_MAX_PARSE_DEPTH stNames2 false base
          if beqExpr nx ol then none else some (acc ++ [.binOp .eq nx ol], s1)) (mCons, st9)
      -- Releases
      let (rels1, st11) ← tr.releases.foldlM (fun (acc, s) r => do
        let (cw, s1) ← lowerAExpr ELAB_MAX_PARSE_DEPTH { s with usedFrames := true } trCenv2 stNames2 r.whenE
        let (cr, s2) ← lowerAExpr ELAB_MAX_PARSE_DEPTH s1 trCenv2 stNames2 r.revealE
        some (acc ++ [{ name := r.name, handler := r.handler, whenE := cw, revealE := cr }], s2))
        (mRels, st10)
      if !noDupStrings (cstates2.map (·.name)) || !noDupStrings (handlers.map (·.name)) then none
      else
        some (.transition { name := tr.name, states := cstates2, handlers,
                            invariants := invs3, conserves := cons1, releases := rels1 },
              { st11 with typeAliases := savedAliases, views := savedViews })

  private def expandAInst : Nat → ElabState → List (String × AType) → List (String × Nat) →
      List String → AInstantiate → Option (CanonV4Behavior × ElabState)
    | 0, _, _, _, _, _ => none
    | d + 1, st, outerT, outerC, callerScope, inst => do
      let depth := st.activeStack.length + 1
      if st.activeStack.contains inst.templateName then none
      else if depth > ELAB_MAX_TEMPLATE_DEPTH then none
      else if st.instCount + 1 > ELAB_MAX_INSTANTIATIONS then none
      else do
        let tmpl ← lookupTemplate st inst.templateName
        if tmpl.params.length != inst.args.length then none
        else do
          let (tEnv, cEnv, elabArgs, stA) ← bindInstArgs st outerT outerC callerScope tmpl.params inst.args [] [] []
          -- Capture check: caller extras must not reference template-internal binders not in public scope
          let intBinders := collectBehaviorBinders tmpl.body
          let pubNames := collectBehaviorPublicNames tmpl.body ++ callerScope ++ cEnv.map Prod.fst
          let extraExprs := inst.extraInvariants ++ inst.extraEnsures ++ inst.extraAssumes
          let hasCapture := extraExprs.any fun ex =>
            (freeVarsAExpr ELAB_MAX_PARSE_DEPTH [] ex).any fun fv =>
              intBinders.contains fv && !(pubNames.contains fv)
          if hasCapture then none
          else do
            let stPush := { stA with
              instCount := stA.instCount + 1,
              activeStack := inst.templateName :: stA.activeStack,
              instRecords := stA.instRecords ++ [(inst.templateName, inst.aliasName, elabArgs, depth)] }
            let bodyRenamed := renameBehaviorAlias inst.aliasName tmpl.body
            let bodyMerged ← mergeInstExtras bodyRenamed inst
            let (beh, stDone) ← match bodyMerged with
              | .pure p => lowerAPure stPush tEnv cEnv p
              | .transition t => lowerATransition d stPush tEnv cEnv t
              | .birel b => lowerABiRel stPush tEnv cEnv b
              | .compose c => lowerACompose stPush cEnv c
            some (beh, { stDone with activeStack := st.activeStack })
end

private def behaviorDeclKind : CanonV4Behavior → String
  | .pure _ => "pure"
  | .transition _ => "transition"
  | .birel _ => "birel"
  | .compose _ => "compose"

private def behaviorName : CanonV4Behavior → String
  | .pure p => p.name
  | .transition t => t.name
  | .birel b => b.name
  | .compose c => c.name

/-- Independently parse and elaborate `authoredSrc : List UInt8` from scratch in Lean,
    returning `(expectedBeh, expectedDep, authFile, finalState)`. -/
private def elaborateAuthoredFromBytes (authoredSrc : List UInt8) :
    Option (CanonV4Behavior × Option CanonV4Deploy × AFile × ElabState) := do
  if authoredSrc.length > ELAB_MAX_BYTES then none
  else do
    let toks ← lexAuthoredV4 authoredSrc
    let file ← parseAuthoredV4 toks
    let st0 : ElabState := {
      typeAliases := file.typeAliases,
      views := file.views,
      templates := file.templates
    }
    match file.behaviors, file.instantiations with
    | [beh], [] => do
      let (cbeh, st1) ← match beh with
        | .pure p => lowerAPure st0 [] [] p
        | .transition t => lowerATransition ELAB_MAX_TEMPLATE_DEPTH st0 [] [] t
        | .birel b => lowerABiRel st0 [] [] b
        | .compose c => lowerACompose st0 [] c
      some (cbeh, file.deploy, file, st1)
    | [], [inst] => do
      if inst.deploy.isSome && file.deploy.isSome then none
      else do
        let (cbeh, st1) ← expandAInst ELAB_MAX_TEMPLATE_DEPTH st0 [] [] [] inst
        let dep := inst.deploy.orElse (fun _ => file.deploy)
        some (cbeh, dep, file, st1)
    | _, _ => none

/-! ============================================================================
    8. Linear Derivation Witness Checker & Constitutional Theorem Predicate
    ============================================================================ -/

private def checkImportStep (pins : List ElabImportPin) (reqNm pkgNm : String)
    (expToks : List (List UInt8)) : Bool :=
  normalizeImportPkgName reqNm == pkgNm &&
  match pins.find? (fun p => p.pkgName == pkgNm) with
  | none => false
  | some pin =>
    match tokenizeSpecPackageSemantic pin.rawBytes with
    | some actualToks => actualToks == expToks
    | none => false

/-- Exact transitive closure of `file.imports` over `pin.deps` (given `pins` is already
    topologically ordered by `verifyImportPinsAcyclic`, one reverse pass visits every
    dependent before its dependencies). -/
private def reachableImportPkgs (pins : List ElabImportPin) (fileImports : List String) : List String :=
  pins.reverse.foldl
    (fun need p => if need.contains p.pkgName then p.deps ++ need else need)
    (fileImports.map normalizeImportPkgName)

/-- Linearly verify all `ElabStep`s in `witness.steps` against the independently
    elaborated `(expectedBeh, expectedDep, file, st)` and pinned imports, failing closed
    if ANY phantom/unimported package appears in `pins`. -/
def verifyWitnessSteps (file : AFile) (st : ElabState) (pins : List ElabImportPin)
    (expectedBeh : CanonV4Behavior) (expectedDep : Option CanonV4Deploy)
    (steps : List ElabStep) : Bool :=
  if steps.isEmpty || steps.length > ELAB_MAX_STEPS then false
  else
    let parseOk := match steps.head? with
      | some (.parseAuthored nm kd) =>
        nm == behaviorName expectedBeh &&
        (kd == behaviorDeclKind expectedBeh || kd == "template_inst")
      | _ => false
    let emitOk := match steps.getLast? with
      | some (.emitCanonical b d) => beqCanonV4Beh b expectedBeh && d == expectedDep
      | _ => false
    let reachable := reachableImportPkgs pins file.imports
    let noPhantomPins := pins.all (fun p => reachable.contains p.pkgName)
    let importsOk := file.imports.all fun req =>
      let norm := normalizeImportPkgName req
      pins.any (fun p => p.pkgName == norm) &&
      steps.any (fun s => match s with
        | .resolveImport r pk toks => r == req && checkImportStep pins r pk toks
        | _ => false)
    let allResolveStepsValid := steps.all fun s =>
      match s with
      | .resolveImport r pk toks => checkImportStep pins r pk toks
      | .instantiateTemplate _ _ _ depth _ => depth > 0 && depth ≤ ELAB_MAX_TEMPLATE_DEPTH
      | .emitCanonical b d => beqCanonV4Beh b expectedBeh && d == expectedDep
      | _ => true
    let instsOk := st.instRecords.all fun (tnm, anm, args, depth) =>
      steps.any (fun s => match s with
        | .instantiateTemplate t a a' d _ =>
          t == tnm && a == anm && a' == args && d == depth && d ≤ ELAB_MAX_TEMPLATE_DEPTH
        | _ => false)
    parseOk && emitOk && importsOk && noPhantomPins && allResolveStepsValid && instsOk

private def beqByteList : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as_, b :: bs => a == b && beqByteList as_ bs
  | _, _ => false

private theorem beqByteList_eq : ∀ {a b : List UInt8}, beqByteList a b = true → a = b
  | [], [], _ => rfl
  | a :: as_, b :: bs, h => by
    unfold beqByteList at h
    have hAnd := Bool.and_eq_true_iff.mp h
    rw [eq_of_beq hAnd.1, beqByteList_eq hAnd.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private def beqRawV4Tok : RawV4Tok → RawV4Tok → Bool
  | .word a, .word b => beqByteList a b
  | .num a, .num b => a == b
  | .str a, .str b => beqByteList a b
  | .op a, .op b => a == b
  | .pun a, .pun b => a == b
  | _, _ => false

private theorem beqRawV4Tok_eq : ∀ {a b : RawV4Tok}, beqRawV4Tok a b = true → a = b
  | .word a, .word b, h => congrArg RawV4Tok.word (beqByteList_eq h)
  | .num a, .num b, h => congrArg RawV4Tok.num (eq_of_beq h)
  | .str a, .str b, h => congrArg RawV4Tok.str (beqByteList_eq h)
  | .op a, .op b, h => congrArg RawV4Tok.op (eq_of_beq h)
  | .pun a, .pun b, h => congrArg RawV4Tok.pun (eq_of_beq h)
  | .word _, .num _, h | .word _, .str _, h | .word _, .op _, h | .word _, .pun _, h
  | .num _, .word _, h | .num _, .str _, h | .num _, .op _, h | .num _, .pun _, h
  | .str _, .word _, h | .str _, .num _, h | .str _, .op _, h | .str _, .pun _, h
  | .op _, .word _, h | .op _, .num _, h | .op _, .str _, h | .op _, .pun _, h
  | .pun _, .word _, h | .pun _, .num _, h | .pun _, .str _, h | .pun _, .op _, h => by cases h

private def beqRawV4TokList : List RawV4Tok → List RawV4Tok → Bool
  | [], [] => true
  | a :: as_, b :: bs => beqRawV4Tok a b && beqRawV4TokList as_ bs
  | _, _ => false

private theorem beqRawV4TokList_eq : ∀ {a b : List RawV4Tok}, beqRawV4TokList a b = true → a = b
  | [], [], _ => rfl
  | a :: as_, b :: bs, h => by
    unfold beqRawV4TokList at h
    have hAnd := Bool.and_eq_true_iff.mp h
    rw [beqRawV4Tok_eq hAnd.1, beqRawV4TokList_eq hAnd.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private def eqOptRawV4TokList : Option (List RawV4Tok) → List RawV4Tok → Bool
  | some xs, ys => beqRawV4TokList xs ys
  | none, _ => false

private theorem eqOptRawV4TokList_eq {ox : Option (List RawV4Tok)} {ys : List RawV4Tok}
    (h : eqOptRawV4TokList ox ys = true) : ox = some ys := by
  cases ox with
  | none => cases h
  | some xs => exact congrArg some (beqRawV4TokList_eq h)

/-- Raw-token deterministic elaboration & dual-wire checker (zero SHA-256 reduction needed
    to prove soundness via `checkAuthoredElaborationRaw_sound`!). -/
def checkAuthoredElaborationRaw
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (witness : ElabWitness) : Bool :=
  if witness.schemaVersion != ELAB_WITNESS_SCHEMA_VERSION then false
  else if authoredSrc.length > ELAB_MAX_BYTES ||
          canonSrc.length > CANON_V4_MAX_BYTES ||
          behTlv.length > CANON_V4_MAX_BYTES ||
          depTlv.length > CANON_V4_MAX_BYTES then false
  else if witness.imports.map (fun p => (p.pkgName, p.rawBytes)) != importPins then false
  else if !verifyImportPinsAcyclic witness.imports then false
  else
    match elaborateAuthoredFromBytes authoredSrc with
    | none => false
    | some (expBeh, expDep, file, st) =>
      if !verifyWitnessSteps file st witness.imports expBeh expDep witness.steps then false
      else
        match decodeBehV4Tlv behTlv with
        | none => false
        | some decBeh =>
          if !beqCanonV4Beh decBeh expBeh then false
          else
            match expDep with
            | none =>
              depTlv.isEmpty &&
              eqOptRawV4TokList (lexRawV4 canonSrc) (unprintBehV4Raw decBeh)
            | some edep =>
              if depTlv.isEmpty then false
              else
                match decodeDepV4Tlv depTlv with
                | none => false
                | some decDep =>
                  decDep == edep &&
                  eqOptRawV4TokList (lexRawV4 canonSrc) (unprintBehV4Raw decBeh ++ unprintDepV4Raw decDep)

/-- Constitutional Tier 0A Elaboration Soundness Predicate (`PX-15`):
    establishes simultaneously that:
    1. Starting strictly from raw `authoredSrc` and raw `importPins`, independent Lean
       lexing, parsing, import-pin checking, hygienic elaboration replay, and linear
       witness auditing match `(canonSrc, behTlv, depTlv)` exactly;
    2. Both wires pass `WrelaRoundtripV4Bundle canonSrc behTlv depTlv = true`;
    3. Every pinned import in `witness.imports` binds the exact raw bytes in `importPins`
       with matching `sha256Words` digest and valid canonical semantic token digest. -/
def AuthoredElaborationSound
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (witness : ElabWitness) : Prop :=
  checkAuthoredElaborationRaw authoredSrc importPins canonSrc behTlv depTlv witness = true ∧
  WrelaRoundtripV4Bundle canonSrc behTlv depTlv = true ∧
  (∀ p ∈ witness.imports,
    ∃ raw, (p.pkgName, raw) ∈ importPins ∧
      ElabImportPin.rawSha256 p = sha256Words raw ∧
      (ElabImportPin.semanticTokenDigest p).isSome = true)

/-! ============================================================================
    9. Core Soundness Theorems (Zero `sorry`, Zero SHA-256 Kernel Reduction!)
    ============================================================================ -/

private theorem wtok_beq_refl (x : WTok) : (x == x) = true := by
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

private theorem wtok_list_beq_refl : ∀ (xs : List WTok), (xs == xs) = true
  | [] => rfl
  | x :: xs => by
    change (x == x && xs == xs) = true
    rw [wtok_beq_refl x, wtok_list_beq_refl xs]
    rfl

private theorem verifyImportPinsAcyclic_go_toks :
    ∀ (pins : List ElabImportPin) (seen : List String),
      verifyImportPinsAcyclic.go pins seen = true →
      ∀ p ∈ pins, (tokenizeSpecPackageSemantic p.rawBytes).isSome = true
  | [], _, _, _, hp => by cases hp
  | p :: tl, seen, h, q, hq => by
    unfold verifyImportPinsAcyclic.go at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases hTok : tokenizeSpecPackageSemantic p.rawBytes with
          | none => rw [hTok] at h; cases h
          | some toks =>
            rw [hTok] at h
            rcases List.mem_cons.mp hq with rfl | htl
            · simp [hTok]
            · exact verifyImportPinsAcyclic_go_toks tl (p.pkgName :: seen) h q htl

private theorem map_pair_beq_mem
    {pins : List ElabImportPin} {importPins : List (String × List UInt8)}
    (heq : pins.map (fun p => (p.pkgName, p.rawBytes)) = importPins)
    {p : ElabImportPin} (hp : p ∈ pins) :
    (p.pkgName, p.rawBytes) ∈ importPins := by
  rw [← heq]
  exact List.mem_map_of_mem hp

/-- Master Soundness Bridge: `checkAuthoredElaborationRaw = true` implies full
    `AuthoredElaborationSound` (including `WrelaRoundtripV4Bundle = true` AND exact
    `sha256Words` / semantic token digest binding for every pinned import) WITHOUT
    ever requiring SHA-256 reduction in client `Solution.lean` proofs! -/
theorem checkAuthoredElaborationRaw_sound
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (witness : ElabWitness)
    (h : checkAuthoredElaborationRaw authoredSrc importPins canonSrc behTlv depTlv witness = true) :
    AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv witness := by
  refine ⟨h, ?_, ?_⟩
  · -- Prove `WrelaRoundtripV4Bundle canonSrc behTlv depTlv = true`
    have hCopy := h
    unfold checkAuthoredElaborationRaw at hCopy
    split at hCopy
    · cases hCopy
    · split at hCopy
      · cases hCopy
      · rename_i hNotOver
        have hRtNotOver :
            (canonSrc.length > CANON_V4_MAX_BYTES ||
             behTlv.length > CANON_V4_MAX_BYTES ||
             depTlv.length > CANON_V4_MAX_BYTES) = false := by
          cases h1 : decide (authoredSrc.length > ELAB_MAX_BYTES) <;>
          cases h2 : decide (canonSrc.length > CANON_V4_MAX_BYTES) <;>
          cases h3 : decide (behTlv.length > CANON_V4_MAX_BYTES) <;>
          cases h4 : decide (depTlv.length > CANON_V4_MAX_BYTES) <;>
          simp_all
        split at hCopy
        · cases hCopy
        · split at hCopy
          · cases hCopy
          · cases hElab : elaborateAuthoredFromBytes authoredSrc with
            | none => rw [hElab] at hCopy; cases hCopy
            | some res =>
              rcases res with ⟨expBeh, expDep, file, st⟩
              rw [hElab] at hCopy
              dsimp only at hCopy
              split at hCopy
              · cases hCopy
              · cases hDecB : decodeBehV4Tlv behTlv with
                | none => rw [hDecB] at hCopy; cases hCopy
                | some decBeh =>
                  rw [hDecB] at hCopy
                  dsimp only at hCopy
                  split at hCopy
                  · cases hCopy
                  · cases expDep with
                    | none =>
                      dsimp only at hCopy
                      have hAnd := Bool.and_eq_true_iff.mp hCopy
                      have hDepEmpty : depTlv.isEmpty = true := hAnd.1
                      have hLexRaw : lexRawV4 canonSrc = some (unprintBehV4Raw decBeh) :=
                        eqOptRawV4TokList_eq hAnd.2
                      have hLexCanon : lexCanonV4 canonSrc = some (unprintBehV4 decBeh) := by
                        unfold lexCanonV4 unprintBehV4
                        rw [hLexRaw]
                        rfl
                      unfold WrelaRoundtripV4Bundle
                      rw [hRtNotOver]
                      simp only [Bool.false_eq_true, ↓reduceIte, hLexCanon, hDecB, hDepEmpty]
                      exact wtok_list_beq_refl _
                    | some edep =>
                      dsimp only at hCopy
                      split at hCopy
                      · cases hCopy
                      · rename_i hDepNotEmpty
                        have hDepFalse : depTlv.isEmpty = false := by
                          cases hE : depTlv.isEmpty <;> simp_all
                        cases hDecD : decodeDepV4Tlv depTlv with
                        | none => rw [hDecD] at hCopy; cases hCopy
                        | some decDep =>
                          rw [hDecD] at hCopy
                          dsimp only at hCopy
                          have hAnd := Bool.and_eq_true_iff.mp hCopy
                          have hLexRaw : lexRawV4 canonSrc =
                              some (unprintBehV4Raw decBeh ++ unprintDepV4Raw decDep) :=
                            eqOptRawV4TokList_eq hAnd.2
                          have hLexCanon : lexCanonV4 canonSrc =
                              some (unprintBehV4 decBeh ++ unprintDepV4 decDep) := by
                            unfold lexCanonV4 unprintBehV4 unprintDepV4
                            rw [hLexRaw]
                            simp [List.map_append]
                          unfold WrelaRoundtripV4Bundle
                          rw [hRtNotOver]
                          simp only [Bool.false_eq_true, ↓reduceIte, hLexCanon, hDecB, hDepFalse,
                                     hDecD]
                          exact wtok_list_beq_refl _
  · -- Prove exact `sha256Words` and `semanticTokenDigest` binding for every pinned import
    have hCopy := h
    unfold checkAuthoredElaborationRaw at hCopy
    split at hCopy
    · cases hCopy
    · split at hCopy
      · cases hCopy
      · split at hCopy
        · cases hCopy
        · rename_i hPinsNotNe
          have hPinsEq : witness.imports.map (fun p => (p.pkgName, p.rawBytes)) = importPins := by
            have hB : (witness.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) = true := by
              cases hEq : (witness.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) <;>
                simp_all [bne]
            exact eq_of_beq hB
          split at hCopy
          · cases hCopy
          · rename_i hAcycNotFalse
            have hAcyc : verifyImportPinsAcyclic witness.imports = true := by
              cases hA : verifyImportPinsAcyclic witness.imports <;> simp_all
            intro p hp
            have hTok := verifyImportPinsAcyclic_go_toks witness.imports [] hAcyc p hp
            refine ⟨p.rawBytes, map_pair_beq_mem hPinsEq hp, rfl, ?_⟩
            unfold ElabImportPin.semanticTokenDigest
            cases hT : tokenizeSpecPackageSemantic p.rawBytes with
            | none => rw [hT] at hTok; cases hTok
            | some _ => rfl

/-- Projection theorem: `AuthoredElaborationSound` ALWAYS implies `WrelaRoundtripV4Bundle = true`
    (binding BOTH behavior AND deploy wires!). -/
theorem authoredElab_implies_roundtripV4
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (witness : ElabWitness)
    (h : AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv witness) :
    WrelaRoundtripV4Bundle canonSrc behTlv depTlv = true :=
  h.2.1

/-- Fast decoupled proof combinator for client `Solution.lean` proofs: breaks the
    6-kernel reflection check into 6 tiny independent `rfl` obligations (header/pins,
    authored elaboration + witness steps, behavior TLV decode, deploy TLV decode,
    non-empty deploy TLV, and raw canonical token unprint match) so even large specs
    elaborate cleanly under default kernel recursion and heartbeat limits across all 6 kernels. -/
theorem checkAuthoredElaborationRaw_sound_with_dep
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (witness : ElabWitness)
    (expBeh : CanonV4Behavior) (expDep : CanonV4Deploy)
    (hHdr : (witness.schemaVersion == ELAB_WITNESS_SCHEMA_VERSION &&
             !(authoredSrc.length > ELAB_MAX_BYTES ||
               canonSrc.length > CANON_V4_MAX_BYTES ||
               behTlv.length > CANON_V4_MAX_BYTES ||
               depTlv.length > CANON_V4_MAX_BYTES) &&
             (witness.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) &&
             verifyImportPinsAcyclic witness.imports) = true)
    (hElabCheck :
      (match elaborateAuthoredFromBytes authoredSrc with
       | some (eb, some ed, f, s) =>
         beqCanonV4Beh expBeh eb && (expDep == ed) &&
         verifyWitnessSteps f s witness.imports eb (some ed) witness.steps
       | _ => false) = true)
    (hDecB : decodeBehV4Tlv behTlv = some expBeh)
    (hDecD : decodeDepV4Tlv depTlv = some expDep)
    (hNonE : depTlv.isEmpty = false)
    (hToks : eqOptRawV4TokList (lexRawV4 canonSrc)
               (unprintBehV4Raw expBeh ++ unprintDepV4Raw expDep) = true) :
    AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv witness := by
  apply checkAuthoredElaborationRaw_sound
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHdr
  obtain ⟨⟨⟨hVer, hLen⟩, hPins⟩, hAcyc⟩ := hHdr
  unfold checkAuthoredElaborationRaw
  have hVerNe : (witness.schemaVersion != ELAB_WITNESS_SCHEMA_VERSION) = false := by
    simp [bne, hVer]
  have hPinsNe : (witness.imports.map (fun p => (p.pkgName, p.rawBytes)) != importPins) = false := by
    simp [bne, hPins]
  simp only [hVerNe, hLen, hPinsNe, hAcyc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hElab : elaborateAuthoredFromBytes authoredSrc with
  | none => rw [hElab] at hElabCheck; cases hElabCheck
  | some res =>
    rcases res with ⟨eb, edOpt, f, s⟩
    rw [hElab] at hElabCheck
    cases edOpt with
    | none => cases hElabCheck
    | some ed =>
      dsimp only at hElabCheck
      simp only [Bool.and_eq_true] at hElabCheck
      obtain ⟨⟨hBehEq, hDepEq⟩, hSteps⟩ := hElabCheck
      simp only [hSteps, hDecB, hBehEq, hNonE, hDecD, hDepEq, hToks,
                 Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte]

/-! ============================================================================
    10. Universal Anti-Tamper Helpers & Non-Vacuity / Adversarial Theorems
    ============================================================================ -/

private theorem checkRaw_false_of_elaborate_none
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (hNone : elaborateAuthoredFromBytes authoredSrc = none) :
    ∀ w : ElabWitness, ¬ AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv w := by
  intro w hSound
  have hRaw := hSound.1
  unfold checkAuthoredElaborationRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · split at hRaw
      · cases hRaw
      · split at hRaw
        · cases hRaw
        · rw [hNone] at hRaw
          cases hRaw

private theorem checkRaw_false_of_beh_mismatch
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (expBeh decBeh : CanonV4Behavior) (expDep : Option CanonV4Deploy)
    (file : AFile) (st : ElabState)
    (hElab : elaborateAuthoredFromBytes authoredSrc = some (expBeh, expDep, file, st))
    (hDecB : decodeBehV4Tlv behTlv = some decBeh)
    (hNe : beqCanonV4Beh decBeh expBeh = false) :
    ∀ w : ElabWitness, ¬ AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv w := by
  intro w hSound
  have hRaw := hSound.1
  unfold checkAuthoredElaborationRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · split at hRaw
      · cases hRaw
      · split at hRaw
        · cases hRaw
        · rw [hElab] at hRaw
          dsimp only at hRaw
          split at hRaw
          · cases hRaw
          · rw [hDecB] at hRaw
            dsimp only at hRaw
            rw [hNe] at hRaw
            cases hRaw

private theorem checkRaw_false_of_dep_mismatch
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (expBeh : CanonV4Behavior) (expDep decDep : CanonV4Deploy)
    (file : AFile) (st : ElabState)
    (hElab : elaborateAuthoredFromBytes authoredSrc = some (expBeh, some expDep, file, st))
    (hDecD : decodeDepV4Tlv depTlv = some decDep)
    (hNe : (decDep == expDep) = false) :
    ∀ w : ElabWitness, ¬ AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv w := by
  intro w hSound
  have hRaw := hSound.1
  unfold checkAuthoredElaborationRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · split at hRaw
      · cases hRaw
      · split at hRaw
        · cases hRaw
        · rw [hElab] at hRaw
          dsimp only at hRaw
          split at hRaw
          · cases hRaw
          · cases hB : decodeBehV4Tlv behTlv with
            | none => rw [hB] at hRaw; cases hRaw
            | some db =>
              rw [hB] at hRaw
              dsimp only at hRaw
              split at hRaw
              · cases hRaw
              · split at hRaw
                · cases hRaw
                · rw [hDecD] at hRaw
                  dsimp only at hRaw
                  rw [hNe] at hRaw
                  cases hRaw

private theorem checkRaw_false_of_missing_import_pin
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (expBeh : CanonV4Behavior) (expDep : Option CanonV4Deploy)
    (file : AFile) (st : ElabState)
    (req : String)
    (hElab : elaborateAuthoredFromBytes authoredSrc = some (expBeh, expDep, file, st))
    (hReq : req ∈ file.imports)
    (hMiss : ∀ p ∈ importPins, p.1 ≠ normalizeImportPkgName req) :
    ∀ w : ElabWitness, ¬ AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv w := by
  intro w hSound
  have hRaw := hSound.1
  unfold checkAuthoredElaborationRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · split at hRaw
      · cases hRaw
      · rename_i hPinsNotNe
        have hPinsEq : w.imports.map (fun p => (p.pkgName, p.rawBytes)) = importPins := by
          have hB : (w.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) = true := by
            cases hEq : (w.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) <;>
              simp_all [bne]
          exact eq_of_beq hB
        split at hRaw
        · cases hRaw
        · rw [hElab] at hRaw
          dsimp only at hRaw
          split at hRaw
          · cases hRaw
          · rename_i hStepsNotFalse
            have hSteps : verifyWitnessSteps file st w.imports expBeh expDep w.steps = true := by
              cases hS : verifyWitnessSteps file st w.imports expBeh expDep w.steps <;> simp_all
            unfold verifyWitnessSteps at hSteps
            split at hSteps
            · cases hSteps
            · simp only [Bool.and_eq_true] at hSteps
              have hImpsAll := hSteps.1.1.1.2
              have hReqOk := List.all_eq_true.mp hImpsAll req hReq
              have hAnyPin := (Bool.and_eq_true_iff.mp hReqOk).1
              obtain ⟨pin, hPinMem, hPinEq⟩ := List.any_eq_true.mp hAnyPin
              have hMemPair : (pin.pkgName, pin.rawBytes) ∈ importPins :=
                map_pair_beq_mem hPinsEq hPinMem
              exact hMiss (pin.pkgName, pin.rawBytes) hMemPair (eq_of_beq hPinEq)

private theorem reachableImportPkgs_nil :
    ∀ (pins : List ElabImportPin), reachableImportPkgs pins [] = [] := by
  intro pins
  unfold reachableImportPkgs
  simp only [List.map_nil]
  suffices h : ∀ (l : List ElabImportPin),
      l.foldl (fun need p => if need.contains p.pkgName then p.deps ++ need else need) [] = [] from
    h pins.reverse
  intro l
  induction l with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.foldl_cons]
    exact ih

private theorem checkRaw_false_of_phantom_import_pin
    (authoredSrc : List UInt8)
    (importPins : List (String × List UInt8))
    (canonSrc behTlv depTlv : List UInt8)
    (expBeh : CanonV4Behavior) (expDep : Option CanonV4Deploy)
    (file : AFile) (st : ElabState)
    (hElab : elaborateAuthoredFromBytes authoredSrc = some (expBeh, expDep, file, st))
    (hNoImps : file.imports = [])
    (hNonEmptyPins : importPins ≠ []) :
    ∀ w : ElabWitness, ¬ AuthoredElaborationSound authoredSrc importPins canonSrc behTlv depTlv w := by
  intro w hSound
  have hRaw := hSound.1
  unfold checkAuthoredElaborationRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · split at hRaw
      · cases hRaw
      · rename_i hPinsNotNe
        have hPinsEq : w.imports.map (fun p => (p.pkgName, p.rawBytes)) = importPins := by
          have hB : (w.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) = true := by
            cases hEq : (w.imports.map (fun p => (p.pkgName, p.rawBytes)) == importPins) <;>
              simp_all [bne]
          exact eq_of_beq hB
        split at hRaw
        · cases hRaw
        · rw [hElab] at hRaw
          dsimp only at hRaw
          split at hRaw
          · cases hRaw
          · rename_i hStepsNotFalse
            have hSteps : verifyWitnessSteps file st w.imports expBeh expDep w.steps = true := by
              cases hS : verifyWitnessSteps file st w.imports expBeh expDep w.steps <;> simp_all
            unfold verifyWitnessSteps at hSteps
            split at hSteps
            · cases hSteps
            · simp only [Bool.and_eq_true] at hSteps
              have hNoPhantom := hSteps.1.1.2
              rw [hNoImps, reachableImportPkgs_nil] at hNoPhantom
              cases hW : w.imports with
              | nil =>
                rw [hW] at hPinsEq
                exact hNonEmptyPins hPinsEq.symm
              | cons p tl =>
                rw [hW] at hNoPhantom
                simp only [List.all_cons, List.contains_nil, Bool.false_and] at hNoPhantom
                cases hNoPhantom

/-! ### Minimal Canonical v4 Binary TLV Encoders (for Self-Contained Anti-Tamper Witnesses) -/

private def encU32LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256), UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat ((v / 65536) % 256), UInt8.ofNat ((v / 16777216) % 256) ]

private def encStr (s : String) : List UInt8 :=
  let bs := asciiBytes s
  encU32LE bs.length ++ bs

private def encList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  encU32LE xs.length ++ xs.foldl (fun acc x => acc ++ f x) []

private def encType : CanonV4Type → List UInt8
  | .unit => [0]
  | .bool => [1]
  | .u8 => [2]
  | .u64 => [3]
  | .i64 => [4]
  | .int => [5]
  | .rat => [6]
  | .bitVec w => [7] ++ encodeU64LE w
  | .seq el lo hi => [8] ++ encType el ++ encodeU64LE lo ++ encodeU64LE hi
  | .map k v cap => [9] ++ encType k ++ encType v ++ encodeU64LE cap
  | .result ok er => [10] ++ encType ok ++ encType er
  | .option inn => [11] ++ encType inn
  | .named nm => [12] ++ encStr nm
  | .linear inn => [13] ++ encType inn
  | .secret inn => [14] ++ encType inn

private def encUnOp : CanonV4UnOp → UInt8
  | .not => 0 | .neg => 1 | .bitNot => 2

private def encQuantKind : CanonV4QuantKind → UInt8
  | .forallQ => 0 | .existsQ => 1 | .sumQ => 2 | .countQ => 3

private def encTie : CanonV4TiePolicy → UInt8
  | .any => 0 | .smallest => 1 | .largest => 2 | .lexicographic => 3 | .unique => 4

private def encDur : CanonV4Durability → UInt8
  | .durable => 0 | .ephemeral => 1 | .secret => 2

private def encMemMode : CanonV4MemoryMode → UInt8
  | .privateV1 => 0 | .sharedRegionsV1 => 1

private def encExprGo : Nat → CanonV4Expr → List UInt8
  | 0, _ => []
  | d + 1, e =>
    match e with
    | .unitLit => [0]
    | .boolLit b => [1, if b then 1 else 0]
    | .u64Lit v => [2] ++ encodeU64LE v
    | .i64Lit z =>
      let u : Nat := if z ≥ 0 then z.toNat else (2 ^ 64 - (-z).toNat)
      [3] ++ encodeU64LE u
    | .ratLit n den =>
      let u : Nat := if n ≥ 0 then n.toNat else (2 ^ 64 - (-n).toNat)
      [4] ++ encodeU64LE u ++ encodeU64LE den
    | .strLit s => [5] ++ encStr s
    | .var nm => [6] ++ encStr nm
    | .old nm => [7] ++ encStr nm
    | .next nm => [8] ++ encStr nm
    | .field b fn => [9] ++ encExprGo d b ++ encStr fn
    | .index b ix => [10] ++ encExprGo d b ++ encExprGo d ix
    | .call fn args => [11] ++ encStr fn ++ encList (encExprGo d) args
    | .unOp op a => [12, encUnOp op] ++ encExprGo d a
    | .binOp op l r => [13, op.toCode] ++ encExprGo d l ++ encExprGo d r
    | .letE nm v b => [14] ++ encStr nm ++ encExprGo d v ++ encExprGo d b
    | .ifE c t el => [15] ++ encExprGo d c ++ encExprGo d t ++ encExprGo d el
    | .matchE sc arms =>
      [16] ++ encExprGo d sc ++ encList (fun (c, bs, bd) => encStr c ++ encList encStr bs ++ encExprGo d bd) arms
    | .quant k v lo hi bd =>
      [17, encQuantKind k] ++ encStr v ++ encExprGo d lo ++ encExprGo d hi ++ encExprGo d bd

private def encExpr (e : CanonV4Expr) : List UInt8 :=
  encExprGo CANON_V4_MAX_DEPTH e

private def encParam (p : CanonV4Param) : List UInt8 :=
  encStr p.name ++ encType p.ty

private def encBehTlv (beh : CanonV4Behavior) : List UInt8 :=
  let hdr := CANON_V4_MAGIC_BEH ++ encodeU64LE CANON_V4_TLV_VERSION ++ encodeU64LE CANON_V4_CHECKER_VERSION
  match beh with
  | .pure p =>
    hdr ++ [0] ++ encStr p.name ++ encList encParam p.params ++ encType p.retTy ++
    encExpr p.dom ++ encExpr p.accept ++ encExpr p.ensure ++ [encTie p.tie]
  | .transition t =>
    hdr ++ [1] ++ encStr t.name ++
    encList (fun s => [encDur s.durability] ++ encStr s.name ++ encType s.ty ++ encExpr s.initExpr) t.states ++
    encList (fun h =>
      encStr h.name ++ encList encParam h.params ++ encType h.okTy ++ encType h.errTy ++
      encExpr h.dom ++ encExpr h.accept ++ encList encStr h.changes ++
      encList (fun e => encStr e.name ++ encList encExpr e.args) h.emits ++ encExpr h.ensure) t.handlers ++
    encList encExpr t.invariants ++ encList encExpr t.conserves ++
    encList (fun r => encStr r.name ++ encStr r.handler ++ encExpr r.whenE ++ encExpr r.revealE) t.releases
  | .birel b =>
    hdr ++ [2] ++ encStr b.name ++ encStr b.aName ++ encType b.aTy ++ encStr b.bName ++ encType b.bTy ++
    encExpr b.domFwd ++ encExpr b.domInv ++ encExpr b.canonA ++ encExpr b.canonB ++ encExpr b.rel
  | .compose c =>
    hdr ++ [3] ++ encStr c.name ++
    encList (fun ch => encStr ch.aliasName ++ encStr ch.behaviorIdHex) c.children ++
    encList (fun rt => encStr rt.srcAlias ++ encStr rt.srcEff ++ encStr rt.dstAlias ++ encStr rt.dstCmd) c.routes ++
    encList encExpr c.invariants

private def encDepTlv (dep : CanonV4Deploy) : List UInt8 :=
  CANON_V4_MAGIC_DEP ++ encodeU64LE CANON_V4_TLV_VERSION ++ encodeU64LE dep.checkerVersion ++
  encStr dep.target ++
  encodeU64LE dep.stepBudget.linNum ++ encodeU64LE dep.stepBudget.linDen ++
  encodeU64LE dep.stepBudget.logMul ++ encodeU64LE dep.stepBudget.quadMul ++
  encodeU64LE dep.stepBudget.constVal ++
  encodeU64LE dep.maxEffects ++ encodeU64LE dep.maxMemBytes ++
  [encMemMode dep.memoryMode] ++
  encList (fun (k, v) => encStr k ++ encStr v) dep.extraConstraints

/-! ### Self-Contained Witness Fixtures & All 8 Anti-Tamper Theorems -/

section AntiTamperTheorems
set_option maxRecDepth 65536

private def stdPinBytes : List UInt8 :=
  asciiBytes "vocab StdCore { def min_u64(a : U64, b : U64) -> U64 = if a <= b then a else b }"

private def stdPinToks : List (List UInt8) :=
  (tokenizeSpecPackageSemantic stdPinBytes).getD []

private def stdPin : ElabImportPin :=
  { pkgName := "std", rawBytes := stdPinBytes, deps := [] }

private def authoredGenericMinSrc : List UInt8 :=
  asciiBytes
    ("import std.std\n" ++
     "template MinPair<T> {\n" ++
     "  pure min_pair(a : T, b : T) -> T {\n" ++
     "    dom true\n" ++
     "    accept iff true\n" ++
     "    ensure (result <= a) && ((result <= b) && ((result == a) || (result == b)))\n" ++
     "    tie smallest\n" ++
     "  }\n" ++
     "}\n" ++
     "instantiate MinPair<U64> as v4_min_u64 {\n" ++
     "  deploy {\n" ++
     "    checker_version 1;\n" ++
     "    target rv64im;\n" ++
     "    budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n" ++
     "    max_effects <= 0;\n" ++
     "    max_mem_bytes <= 4096;\n" ++
     "    memory_mode private_v1;\n" ++
     "  }\n" ++
     "}\n")

private def expectedGenericMinBeh : CanonV4Behavior :=
  .pure
    { name := "v4_min_u64"
      params := [{ name := "a", ty := .u64 }, { name := "b", ty := .u64 }]
      retTy := .u64
      dom := .boolLit true
      accept := .boolLit true
      ensure := .binOp .and (.binOp .le (.var "result") (.var "a"))
                  (.binOp .and (.binOp .le (.var "result") (.var "b"))
                    (.binOp .or (.binOp .eq (.var "result") (.var "a"))
                                (.binOp .eq (.var "result") (.var "b"))))
      tie := .smallest }

private def expectedGenericMinDep : CanonV4Deploy :=
  { checkerVersion := 1
    target := "rv64im"
    stepBudget := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }
    maxEffects := 0
    maxMemBytes := 4096
    memoryMode := .privateV1
    extraConstraints := [] }

private def canonGenericMinSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure v4_min_u64(a : U64, b : U64) -> U64 { dom true; accept iff true; " ++
     "ensure ((result <= a) && ((result <= b) && ((result == a) || (result == b)))); tie smallest; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def genericMinWitness : ElabWitness :=
  { schemaVersion := ELAB_WITNESS_SCHEMA_VERSION
    imports := [stdPin]
    steps := [
      .parseAuthored "v4_min_u64" "template_inst",
      .resolveImport "std.std" "std" stdPinToks,
      .instantiateTemplate "MinPair" "v4_min_u64" [.tyArg .u64] 1 [],
      .emitCanonical expectedGenericMinBeh (some expectedGenericMinDep)
    ] }

private def authoredRefinedTransitionSrc : List UInt8 :=
  asciiBytes
    ("type Seat = U64 where self < 64\n" ++
     "machine vault {\n" ++
     "  state secret key : U64 = 7\n" ++
     "  state durable count : U64 = 0\n" ++
     "  assume count < 64\n" ++
     "  conserve key\n" ++
     "  on step(s : Seat) -> Result<U64, U64> {\n" ++
     "    dom true\n" ++
     "    accept iff count < 64\n" ++
     "    changes only count\n" ++
     "    ensure count' == old(count) + 1\n" ++
     "  }\n" ++
     "}\n" ++
     "deploy {\n" ++
     "  checker_version 1;\n" ++
     "  target rv64im;\n" ++
     "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n" ++
     "  max_effects <= 0;\n" ++
     "  max_mem_bytes <= 4096;\n" ++
     "  memory_mode private_v1;\n" ++
     "}\n")

private def expectedVaultBeh : CanonV4Behavior :=
  .transition
    { name := "vault"
      states := [
        { durability := .secret, name := "key", ty := .u64, initExpr := .u64Lit 7 },
        { durability := .durable, name := "count", ty := .u64, initExpr := .u64Lit 0 }
      ]
      handlers := [{
        name := "step"
        params := [{ name := "s", ty := .u64 }]
        okTy := .u64
        errTy := .u64
        dom := .binOp .and (.binOp .lt (.var "count") (.u64Lit 64))
                           (.binOp .lt (.var "s") (.u64Lit 64))
        accept := .binOp .lt (.var "count") (.u64Lit 64)
        changes := ["count"]
        emits := []
        ensure := .binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1))
      }]
      invariants := []
      conserves := [.binOp .eq (.next "key") (.old "key")]
      releases := [] }

private def canonVaultSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 transition vault { state secret key : U64 = 7; state durable count : U64 = 0; " ++
     "on step(s : U64) -> Result<U64, U64> { dom ((count < 64) && (s < 64)); accept iff (count < 64); " ++
     "changes only count; emit; ensure (next(count) == (old(count) + 1)); } " ++
     "conserve (next(key) == old(key)); } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def vaultWitness : ElabWitness :=
  { schemaVersion := ELAB_WITNESS_SCHEMA_VERSION
    imports := []
    steps := [
      .parseAuthored "vault" "transition",
      .desugarRefinement "Seat" "s" [],
      .desugarFrameConserveMonoAssume "changes_only" "count",
      .desugarFrameConserveMonoAssume "conserve" "key",
      .desugarFrameConserveMonoAssume "assume" "count < 64",
      .emitCanonical expectedVaultBeh (some expectedGenericMinDep)
    ] }

/-- Non-vacuity positive witness: generic `MinPair<U64>` with pinned `import std.std` passes
    `AuthoredElaborationSound` (and therefore `WrelaRoundtripV4Bundle = true`)! -/
theorem authoredElab_accepts_generic_min_witness :
    AuthoredElaborationSound authoredGenericMinSrc [("std", stdPinBytes)]
      canonGenericMinSrc (encBehTlv expectedGenericMinBeh) (encDepTlv expectedGenericMinDep)
      genericMinWitness :=
  checkAuthoredElaborationRaw_sound_with_dep
    _ _ _ _ _ _ expectedGenericMinBeh expectedGenericMinDep rfl rfl rfl rfl rfl rfl

/-- Non-vacuity positive witness: refined transition with `secret`, `assume`, `conserve`,
    `changes only`, and `deploy` passes `AuthoredElaborationSound`! -/
theorem authoredElab_accepts_refined_transition_witness :
    AuthoredElaborationSound authoredRefinedTransitionSrc []
      canonVaultSrc (encBehTlv expectedVaultBeh) (encDepTlv expectedGenericMinDep)
      vaultWitness :=
  checkAuthoredElaborationRaw_sound_with_dep
    _ _ _ _ _ _ expectedVaultBeh expectedGenericMinDep rfl rfl rfl rfl rfl rfl

private theorem roundtrip_of_enc (src : List UInt8) (beh : CanonV4Behavior) (dep : CanonV4Deploy)
    (hLen : (src.length > CANON_V4_MAX_BYTES || (encBehTlv beh).length > CANON_V4_MAX_BYTES ||
             (encDepTlv dep).length > CANON_V4_MAX_BYTES) = false)
    (hDecB : decodeBehV4Tlv (encBehTlv beh) = some beh)
    (hDecD : decodeDepV4Tlv (encDepTlv dep) = some dep)
    (hNonE : (encDepTlv dep).isEmpty = false)
    (hRaw : eqOptRawV4TokList (lexRawV4 src) (unprintBehV4Raw beh ++ unprintDepV4Raw dep) = true) :
    WrelaRoundtripV4Bundle src (encBehTlv beh) (encDepTlv dep) = true := by
  have hLexRaw := eqOptRawV4TokList_eq hRaw
  have hLex : lexCanonV4 src = some (unprintBehV4 beh ++ unprintDepV4 dep) := by
    unfold lexCanonV4 unprintBehV4 unprintDepV4
    rw [hLexRaw]
    simp [List.map_append]
  unfold WrelaRoundtripV4Bundle
  rw [hLen]
  simp only [Bool.false_eq_true, ↓reduceIte, hLex, hDecB, hNonE, hDecD]
  exact wtok_list_beq_refl _

private theorem genericMin_elab_beh :
    (elaborateAuthoredFromBytes authoredGenericMinSrc).map Prod.fst = some expectedGenericMinBeh := rfl

private theorem genericMin_elab_dep :
    (elaborateAuthoredFromBytes authoredGenericMinSrc).map (fun x => x.2.1) = some (some expectedGenericMinDep) := rfl

private theorem genericMin_elab_imports :
    (elaborateAuthoredFromBytes authoredGenericMinSrc).map (fun x => x.2.2.1.imports) = some ["std.std"] := rfl

private theorem vault_elab_beh :
    (elaborateAuthoredFromBytes authoredRefinedTransitionSrc).map Prod.fst = some expectedVaultBeh := rfl

/-- Anti-Tamper 1 (Comparison Mutation): mutating `<=` -> `<` in BOTH `canonSrc` AND `behTlv`
    still passes `WrelaRoundtripV4Bundle`, yet FAILS `AuthoredElaborationSound` for EVERY witness `w`! -/
theorem authoredElab_rejects_comparison_mutation :
    let mutBeh : CanonV4Behavior := .pure
      { name := "v4_min_u64"
        params := [{ name := "a", ty := .u64 }, { name := "b", ty := .u64 }]
        retTy := .u64, dom := .boolLit true, accept := .boolLit true
        ensure := .binOp .and (.binOp .lt (.var "result") (.var "a"))
                    (.binOp .and (.binOp .le (.var "result") (.var "b"))
                      (.binOp .or (.binOp .eq (.var "result") (.var "a"))
                                  (.binOp .eq (.var "result") (.var "b"))))
        tie := .smallest }
    let mutCanon := asciiBytes
      ("canonical_v4 pure v4_min_u64(a : U64, b : U64) -> U64 { dom true; accept iff true; " ++
       "ensure ((result < a) && ((result <= b) && ((result == a) || (result == b)))); tie smallest; } " ++
       "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
       "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")
    WrelaRoundtripV4Bundle mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) = true ∧
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredGenericMinSrc [("std", stdPinBytes)]
          mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) w := by
  intro mutBeh mutCanon
  refine ⟨roundtrip_of_enc _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  cases hElab : elaborateAuthoredFromBytes authoredGenericMinSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb mutBeh ed f s hElab rfl
      (by have : eb = expectedGenericMinBeh := by
            have h0 := genericMin_elab_beh
            rw [hElab] at h0; injection h0
          subst this; rfl)

/-- Anti-Tamper 2 (Tie Policy Mutation): mutating `tie smallest` -> `tie any` in BOTH `canonSrc`
    AND `behTlv` still passes `WrelaRoundtripV4Bundle`, yet FAILS `AuthoredElaborationSound` `∀ w`! -/
theorem authoredElab_rejects_tie_mutation :
    let mutBeh : CanonV4Behavior := .pure
      { name := "v4_min_u64"
        params := [{ name := "a", ty := .u64 }, { name := "b", ty := .u64 }]
        retTy := .u64, dom := .boolLit true, accept := .boolLit true
        ensure := .binOp .and (.binOp .le (.var "result") (.var "a"))
                    (.binOp .and (.binOp .le (.var "result") (.var "b"))
                      (.binOp .or (.binOp .eq (.var "result") (.var "a"))
                                  (.binOp .eq (.var "result") (.var "b"))))
        tie := .any }
    let mutCanon := asciiBytes
      ("canonical_v4 pure v4_min_u64(a : U64, b : U64) -> U64 { dom true; accept iff true; " ++
       "ensure ((result <= a) && ((result <= b) && ((result == a) || (result == b)))); tie any; } " ++
       "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
       "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")
    WrelaRoundtripV4Bundle mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) = true ∧
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredGenericMinSrc [("std", stdPinBytes)]
          mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) w := by
  intro mutBeh mutCanon
  refine ⟨roundtrip_of_enc _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  cases hElab : elaborateAuthoredFromBytes authoredGenericMinSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb mutBeh ed f s hElab rfl
      (by have : eb = expectedGenericMinBeh := by
            have h0 := genericMin_elab_beh
            rw [hElab] at h0; injection h0
          subst this; rfl)

/-- Anti-Tamper 3 (Refinement Bound Mutation): mutating `< 64` -> `< 32` in BOTH `canonSrc`
    AND `behTlv` still passes `WrelaRoundtripV4Bundle`, yet FAILS `AuthoredElaborationSound` `∀ w`! -/
theorem authoredElab_rejects_bound_mutation :
    let mutBeh : CanonV4Behavior := .transition
      { name := "vault"
        states := [
          { durability := .secret, name := "key", ty := .u64, initExpr := .u64Lit 7 },
          { durability := .durable, name := "count", ty := .u64, initExpr := .u64Lit 0 }
        ]
        handlers := [{
          name := "step", params := [{ name := "s", ty := .u64 }], okTy := .u64, errTy := .u64
          dom := .binOp .and (.binOp .lt (.var "count") (.u64Lit 64))
                             (.binOp .lt (.var "s") (.u64Lit 32))
          accept := .binOp .lt (.var "count") (.u64Lit 64)
          changes := ["count"], emits := []
          ensure := .binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1))
        }]
        invariants := [], conserves := [.binOp .eq (.next "key") (.old "key")], releases := [] }
    let mutCanon := asciiBytes
      ("canonical_v4 transition vault { state secret key : U64 = 7; state durable count : U64 = 0; " ++
       "on step(s : U64) -> Result<U64, U64> { dom ((count < 64) && (s < 32)); accept iff (count < 64); " ++
       "changes only count; emit; ensure (next(count) == (old(count) + 1)); } " ++
       "conserve (next(key) == old(key)); } " ++
       "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
       "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")
    WrelaRoundtripV4Bundle mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) = true ∧
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredRefinedTransitionSrc []
          mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) w := by
  intro mutBeh mutCanon
  refine ⟨roundtrip_of_enc _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  cases hElab : elaborateAuthoredFromBytes authoredRefinedTransitionSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb mutBeh ed f s hElab rfl
      (by have : eb = expectedVaultBeh := by
            have h0 := vault_elab_beh
            rw [hElab] at h0; injection h0
          subst this; rfl)

/-- Anti-Tamper 4 (Assumption Mutation): dropping `assume count < 64` in BOTH `canonSrc`
    AND `behTlv` still passes `WrelaRoundtripV4Bundle`, yet FAILS `AuthoredElaborationSound` `∀ w`! -/
theorem authoredElab_rejects_assumption_mutation :
    let mutBeh : CanonV4Behavior := .transition
      { name := "vault"
        states := [
          { durability := .secret, name := "key", ty := .u64, initExpr := .u64Lit 7 },
          { durability := .durable, name := "count", ty := .u64, initExpr := .u64Lit 0 }
        ]
        handlers := [{
          name := "step", params := [{ name := "s", ty := .u64 }], okTy := .u64, errTy := .u64
          dom := .binOp .lt (.var "s") (.u64Lit 64)
          accept := .binOp .lt (.var "count") (.u64Lit 64)
          changes := ["count"], emits := []
          ensure := .binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1))
        }]
        invariants := [], conserves := [.binOp .eq (.next "key") (.old "key")], releases := [] }
    let mutCanon := asciiBytes
      ("canonical_v4 transition vault { state secret key : U64 = 7; state durable count : U64 = 0; " ++
       "on step(s : U64) -> Result<U64, U64> { dom (s < 64); accept iff (count < 64); " ++
       "changes only count; emit; ensure (next(count) == (old(count) + 1)); } " ++
       "conserve (next(key) == old(key)); } " ++
       "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
       "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")
    WrelaRoundtripV4Bundle mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) = true ∧
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredRefinedTransitionSrc []
          mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) w := by
  intro mutBeh mutCanon
  refine ⟨roundtrip_of_enc _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  cases hElab : elaborateAuthoredFromBytes authoredRefinedTransitionSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb mutBeh ed f s hElab rfl
      (by have : eb = expectedVaultBeh := by
            have h0 := vault_elab_beh
            rw [hElab] at h0; injection h0
          subst this; rfl)

/-- Anti-Tamper 5 (Ownership / Frame / Secret Mutation): weakening `secret` -> `durable` and
    widening `changes only count` -> `changes only count, key` in BOTH `canonSrc` AND `behTlv`
    still passes `WrelaRoundtripV4Bundle`, yet FAILS `AuthoredElaborationSound` `∀ w`! -/
theorem authoredElab_rejects_ownership_frame_mutation :
    let mutBeh : CanonV4Behavior := .transition
      { name := "vault"
        states := [
          { durability := .durable, name := "key", ty := .u64, initExpr := .u64Lit 7 },
          { durability := .durable, name := "count", ty := .u64, initExpr := .u64Lit 0 }
        ]
        handlers := [{
          name := "step", params := [{ name := "s", ty := .u64 }], okTy := .u64, errTy := .u64
          dom := .binOp .and (.binOp .lt (.var "count") (.u64Lit 64))
                             (.binOp .lt (.var "s") (.u64Lit 64))
          accept := .binOp .lt (.var "count") (.u64Lit 64)
          changes := ["count", "key"], emits := []
          ensure := .binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1))
        }]
        invariants := [], conserves := [.binOp .eq (.next "key") (.old "key")], releases := [] }
    let mutCanon := asciiBytes
      ("canonical_v4 transition vault { state durable key : U64 = 7; state durable count : U64 = 0; " ++
       "on step(s : U64) -> Result<U64, U64> { dom ((count < 64) && (s < 64)); accept iff (count < 64); " ++
       "changes only count, key; emit; ensure (next(count) == (old(count) + 1)); } " ++
       "conserve (next(key) == old(key)); } " ++
       "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
       "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")
    WrelaRoundtripV4Bundle mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) = true ∧
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredRefinedTransitionSrc []
          mutCanon (encBehTlv mutBeh) (encDepTlv expectedGenericMinDep) w := by
  intro mutBeh mutCanon
  refine ⟨roundtrip_of_enc _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  cases hElab : elaborateAuthoredFromBytes authoredRefinedTransitionSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb mutBeh ed f s hElab rfl
      (by have : eb = expectedVaultBeh := by
            have h0 := vault_elab_beh
            rw [hElab] at h0; injection h0
          subst this; rfl)

/-- Anti-Tamper 6 (Import Pin Mutation): tampering the pinned import package name (`"std"` -> `"evil"`)
    FAILS `AuthoredElaborationSound` `∀ w`, AND tampering the pinned import bytes relative to the
    witness's pinned semantic tokens ALSO FAILS `AuthoredElaborationSound`! -/
theorem authoredElab_rejects_import_mutation :
    (∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredGenericMinSrc [("evil", stdPinBytes)]
          canonGenericMinSrc (encBehTlv expectedGenericMinBeh) (encDepTlv expectedGenericMinDep) w) ∧
    let tamperedBytes := asciiBytes "vocab StdCore { def min_u64(a : U64, b : U64) -> U64 = a }"
    let tamperedWitness : ElabWitness :=
      { genericMinWitness with imports := [{ pkgName := "std", rawBytes := tamperedBytes, deps := [] }] }
    ¬ AuthoredElaborationSound authoredGenericMinSrc [("std", tamperedBytes)]
        canonGenericMinSrc (encBehTlv expectedGenericMinBeh) (encDepTlv expectedGenericMinDep)
        tamperedWitness := by
  constructor
  · cases hElab : elaborateAuthoredFromBytes authoredGenericMinSrc with
    | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
    | some r =>
      rcases r with ⟨eb, ed, f, s⟩
      have hImp : "std.std" ∈ f.imports := by
        have h0 := genericMin_elab_imports
        rw [hElab] at h0
        injection h0 with hEq
        dsimp only at hEq
        rw [hEq]
        exact List.Mem.head _
      exact checkRaw_false_of_missing_import_pin _ _ _ _ _ eb ed f s "std.std" hElab hImp
        (by intro p hp; simp at hp; rcases hp with rfl; decide)
  · dsimp only
    intro hSound
    have hRaw := hSound.1
    have hF : checkAuthoredElaborationRaw authoredGenericMinSrc
        [("std", asciiBytes "vocab StdCore { def min_u64(a : U64, b : U64) -> U64 = a }")]
        canonGenericMinSrc (encBehTlv expectedGenericMinBeh) (encDepTlv expectedGenericMinDep)
        { genericMinWitness with
          imports := [{ pkgName := "std",
                        rawBytes := asciiBytes "vocab StdCore { def min_u64(a : U64, b : U64) -> U64 = a }",
                        deps := [] }] } = false := rfl
    rw [hF] at hRaw
    cases hRaw

private def relaxedGenericMinDep : CanonV4Deploy :=
  { expectedGenericMinDep with
    stepBudget := { linNum := 8, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }

private def relaxedGenericMinCanon : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure v4_min_u64(a : U64, b : U64) -> U64 { dom true; accept iff true; " ++
     "ensure ((result <= a) && ((result <= b) && ((result == a) || (result == b)))); tie smallest; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 8/1*n + 0*log2(n) + 0*n^2 + 128; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

/-- Anti-Tamper 7 (Deploy Budget Mutation): relaxing `steps <= 4/1*n + 64` -> `8/1*n + 128`
    in BOTH `canonSrc` AND `depTlv` still passes `WrelaRoundtripV4Bundle`, yet FAILS
    `AuthoredElaborationSound` for EVERY witness `w`! -/
theorem authoredElab_rejects_deploy_budget_mutation :
    WrelaRoundtripV4Bundle relaxedGenericMinCanon
      (encBehTlv expectedGenericMinBeh) (encDepTlv relaxedGenericMinDep) = true ∧
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredGenericMinSrc [("std", stdPinBytes)]
          relaxedGenericMinCanon (encBehTlv expectedGenericMinBeh) (encDepTlv relaxedGenericMinDep) w := by
  refine ⟨roundtrip_of_enc _ _ _ rfl rfl rfl rfl rfl, ?_⟩
  cases hElab : elaborateAuthoredFromBytes authoredGenericMinSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    have hEd : ed = some expectedGenericMinDep := by
      have h0 := genericMin_elab_dep
      rw [hElab] at h0; injection h0
    subst hEd
    exact checkRaw_false_of_dep_mismatch _ _ _ _ _ eb expectedGenericMinDep relaxedGenericMinDep f s hElab rfl rfl

/-- Anti-Tamper 8 (Unsupported Surface Form): any unsupported authored construct
    (e.g. `while` imperative loop or unbacked keyword) is EXPLICITLY REJECTED `∀ w`! -/
theorem authoredElab_rejects_unsupported_surface_form :
    let badAuthored := asciiBytes
      "pure bad(x : U64) -> U64 { while x > 0 { x = x - 1; } ensure result == x }"
    ∀ (pins : List (String × List UInt8)) (canon beh dep : List UInt8) (w : ElabWitness),
      ¬ AuthoredElaborationSound badAuthored pins canon beh dep w := by
  dsimp only
  intro pins canon beh dep w
  exact checkRaw_false_of_elaborate_none _ pins canon beh dep rfl w

/-! ### Additional Security & Parity Audit Theorems (Blocking #3-#7) -/

private def authoredConstShadowSrc : List UInt8 :=
  asciiBytes
    ("template T<const N : U64> {\n" ++
     "  pure f(x : U64) -> U64 {\n" ++
     "    dom true\n" ++
     "    accept iff true\n" ++
     "    ensure (forall N in 0..5: N < 5)\n" ++
     "    tie unique\n" ++
     "  }\n" ++
     "}\n" ++
     "instantiate T<3> as bad_shadow {\n" ++
     "  deploy {\n" ++
     "    checker_version 1;\n" ++
     "    target rv64im;\n" ++
     "    budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n" ++
     "    max_effects <= 0;\n" ++
     "    max_mem_bytes <= 4096;\n" ++
     "    memory_mode private_v1;\n" ++
     "  }\n" ++
     "}\n")

private def expectedConstShadowBeh : CanonV4Behavior :=
  .pure
    { name := "bad_shadow"
      params := [{ name := "x", ty := .u64 }]
      retTy := .u64
      dom := .boolLit true
      accept := .boolLit true
      ensure := .quant .forallQ "N" (.u64Lit 0) (.u64Lit 5) (.binOp .lt (.var "N") (.u64Lit 5))
      tie := .unique }

private def corruptedConstShadowBeh : CanonV4Behavior :=
  .pure
    { name := "bad_shadow"
      params := [{ name := "x", ty := .u64 }]
      retTy := .u64
      dom := .boolLit true
      accept := .boolLit true
      ensure := .quant .forallQ "N" (.u64Lit 0) (.u64Lit 5) (.binOp .lt (.u64Lit 3) (.u64Lit 5))
      tie := .unique }

private def canonConstShadowGoodSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure bad_shadow(x : U64) -> U64 { dom true; accept iff true; " ++
     "ensure forall (N in 0..5: (N < 5)); tie unique; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def canonConstShadowBadSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure bad_shadow(x : U64) -> U64 { dom true; accept iff true; " ++
     "ensure forall (N in 0..5: (3 < 5)); tie unique; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def constShadowWitness : ElabWitness :=
  { schemaVersion := ELAB_WITNESS_SCHEMA_VERSION
    imports := []
    steps := [
      .parseAuthored "bad_shadow" "template_inst",
      .instantiateTemplate "T" "bad_shadow" [.constArg 3] 1 [],
      .emitCanonical expectedConstShadowBeh (some expectedGenericMinDep)
    ] }

private theorem constShadow_elab_beh :
    (elaborateAuthoredFromBytes authoredConstShadowSrc).map Prod.fst = some expectedConstShadowBeh := rfl

/-- Audit #3 (Const Shadowing): `forall N in 0..5: N < 5` inside `template T<const N : U64>`
    MUST shadow `const N`: REJECTS corrupted `forall (N in 0..5: (3 < 5))` `∀ w` and
    ACCEPTS `forall (N in 0..5: (N < 5))`! -/
theorem authoredElab_rejects_const_shadow_corruption :
    (∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredConstShadowSrc []
          canonConstShadowBadSrc (encBehTlv corruptedConstShadowBeh) (encDepTlv expectedGenericMinDep) w) ∧
    AuthoredElaborationSound authoredConstShadowSrc []
      canonConstShadowGoodSrc (encBehTlv expectedConstShadowBeh) (encDepTlv expectedGenericMinDep)
      constShadowWitness := by
  constructor
  · cases hElab : elaborateAuthoredFromBytes authoredConstShadowSrc with
    | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
    | some r =>
      rcases r with ⟨eb, ed, f, s⟩
      exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb corruptedConstShadowBeh ed f s hElab rfl
        (by have : eb = expectedConstShadowBeh := by
              have h0 := constShadow_elab_beh
              rw [hElab] at h0; injection h0
            subst this; rfl)
  · exact checkAuthoredElaborationRaw_sound_with_dep
      _ _ _ _ _ _ expectedConstShadowBeh expectedGenericMinDep rfl rfl rfl rfl rfl rfl

private def authoredGenericRefinementSrc : List UInt8 :=
  asciiBytes
    ("type Bounded<const MAX : U64> = U64 where self <= MAX;\n" ++
     "pure f(x : Bounded<10>) -> U64 {\n" ++
     "  dom true\n" ++
     "  accept iff true\n" ++
     "  ensure result == x\n" ++
     "  tie unique\n" ++
     "}\n" ++
     "deploy {\n" ++
     "  checker_version 1;\n" ++
     "  target rv64im;\n" ++
     "  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n" ++
     "  max_effects <= 0;\n" ++
     "  max_mem_bytes <= 4096;\n" ++
     "  memory_mode private_v1;\n" ++
     "}\n")

private def expectedBoundedBeh : CanonV4Behavior :=
  .pure
    { name := "f"
      params := [{ name := "x", ty := .u64 }]
      retTy := .u64
      dom := .binOp .le (.var "x") (.u64Lit 10)
      accept := .boolLit true
      ensure := .binOp .eq (.var "result") (.var "x")
      tie := .unique }

private def corruptedBoundedBeh : CanonV4Behavior :=
  .pure
    { name := "f"
      params := [{ name := "x", ty := .u64 }]
      retTy := .u64
      dom := .binOp .le (.var "x") (.var "MAX")
      accept := .boolLit true
      ensure := .binOp .eq (.var "result") (.var "x")
      tie := .unique }

private def canonBoundedGoodSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure f(x : U64) -> U64 { dom (x <= 10); accept iff true; " ++
     "ensure (result == x); tie unique; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def canonBoundedBadSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure f(x : U64) -> U64 { dom (x <= MAX); accept iff true; " ++
     "ensure (result == x); tie unique; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def boundedWitness : ElabWitness :=
  { schemaVersion := ELAB_WITNESS_SCHEMA_VERSION
    imports := []
    steps := [
      .parseAuthored "f" "pure",
      .desugarRefinement "Bounded" "x" [],
      .emitCanonical expectedBoundedBeh (some expectedGenericMinDep)
    ] }

private theorem bounded_elab_beh :
    (elaborateAuthoredFromBytes authoredGenericRefinementSrc).map Prod.fst = some expectedBoundedBeh := rfl

/-- Audit #4 (Generic Refined Type Alias Const Substitution): `type Bounded<const MAX : U64> = U64 where self <= MAX`
    instantiated as `Bounded<10>` MUST substitute `MAX := 10`: REJECTS `dom (x <= MAX)` `∀ w` and
    ACCEPTS `dom (x <= 10)`! -/
theorem authoredElab_generic_refinement_substitutes_const :
    (∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredGenericRefinementSrc []
          canonBoundedBadSrc (encBehTlv corruptedBoundedBeh) (encDepTlv expectedGenericMinDep) w) ∧
    AuthoredElaborationSound authoredGenericRefinementSrc []
      canonBoundedGoodSrc (encBehTlv expectedBoundedBeh) (encDepTlv expectedGenericMinDep)
      boundedWitness := by
  constructor
  · cases hElab : elaborateAuthoredFromBytes authoredGenericRefinementSrc with
    | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
    | some r =>
      rcases r with ⟨eb, ed, f, s⟩
      exact checkRaw_false_of_beh_mismatch _ _ _ _ _ eb corruptedBoundedBeh ed f s hElab rfl
        (by have : eb = expectedBoundedBeh := by
              have h0 := bounded_elab_beh
              rw [hElab] at h0; injection h0
            subst this; rfl)
  · exact checkAuthoredElaborationRaw_sound_with_dep
      _ _ _ _ _ _ expectedBoundedBeh expectedGenericMinDep rfl rfl rfl rfl rfl rfl

/-- Audit #5 (Duplicate Singleton Clauses): duplicate `accept iff` or duplicate `tie` clauses
    MUST fail closed (`none`) and be rejected `∀ pins canon beh dep w`! -/
theorem authoredElab_rejects_duplicate_singleton_clause :
    let dupAcceptSrc := asciiBytes
      ("pure dup_acc(x : U64) -> U64 { dom true; accept iff x < 10; accept iff true; " ++
       "ensure result == x; tie unique; }")
    let dupTieSrc := asciiBytes
      ("pure dup_tie(x : U64) -> U64 { dom true; accept iff true; " ++
       "ensure result == x; tie smallest; tie any; }")
    (∀ (pins : List (String × List UInt8)) (canon beh dep : List UInt8) (w : ElabWitness),
      ¬ AuthoredElaborationSound dupAcceptSrc pins canon beh dep w) ∧
    (∀ (pins : List (String × List UInt8)) (canon beh dep : List UInt8) (w : ElabWitness),
      ¬ AuthoredElaborationSound dupTieSrc pins canon beh dep w) := by
  dsimp only
  constructor
  · intro pins canon beh dep w
    exact checkRaw_false_of_elaborate_none _ pins canon beh dep rfl w
  · intro pins canon beh dep w
    exact checkRaw_false_of_elaborate_none _ pins canon beh dep rfl w

private theorem bounded_elab_imports :
    (elaborateAuthoredFromBytes authoredGenericRefinementSrc).map (fun x => x.2.2.1.imports) = some [] := rfl

/-- Audit #6 (Phantom Unimported Package Pin): an authored spec with ZERO `import` statements
    MUST reject `importPins = [("phantom", stdPinBytes)]` for EVERY witness `w`! -/
theorem authoredElab_rejects_phantom_import_pin :
    ∀ w : ElabWitness,
      ¬ AuthoredElaborationSound authoredGenericRefinementSrc [("phantom", stdPinBytes)]
          canonBoundedGoodSrc (encBehTlv expectedBoundedBeh) (encDepTlv expectedGenericMinDep) w := by
  cases hElab : elaborateAuthoredFromBytes authoredGenericRefinementSrc with
  | none => exact checkRaw_false_of_elaborate_none _ _ _ _ _ hElab
  | some r =>
    rcases r with ⟨eb, ed, f, s⟩
    have hNoImps : f.imports = [] := by
      have h0 := bounded_elab_imports
      rw [hElab] at h0
      injection h0
    exact checkRaw_false_of_phantom_import_pin _ _ _ _ _ eb ed f s hElab hNoImps (by decide)

private def authoredCountAggSrc : List UInt8 :=
  asciiBytes
    ("pure cnt_pos(xs : Seq<U64>[0..16]) -> U64 {\n" ++
     "  require len(xs) <= 16\n" ++
     "  accept iff true\n" ++
     "  ensure (result == count(x for x in xs where x > 0)) && (count(x for x in xs) == len(xs))\n" ++
     "  tie unique\n" ++
     "}\n" ++
     "deploy {\n" ++
     "  checker_version 1;\n" ++
     "  target rv64im;\n" ++
     "  budget steps <= 256;\n" ++
     "  max_effects <= 0;\n" ++
     "  max_mem_bytes <= 4096;\n" ++
     "  memory_mode private_v1;\n" ++
     "}\n")

private def expectedCountAggBeh : CanonV4Behavior :=
  .pure
    { name := "cnt_pos"
      params := [{ name := "xs", ty := .seq .u64 0 16 }]
      retTy := .u64
      dom := .binOp .le (.call "len" [.var "xs"]) (.u64Lit 16)
      accept := .boolLit true
      ensure := .binOp .and
        (.binOp .eq (.var "result")
          (.quant .countQ "i__agg_1" (.u64Lit 0) (.call "len" [.var "xs"])
            (.binOp .gt (.index (.var "xs") (.var "i__agg_1")) (.u64Lit 0))))
        (.binOp .eq
          (.quant .countQ "i__agg_2" (.u64Lit 0) (.call "len" [.var "xs"]) (.boolLit true))
          (.call "len" [.var "xs"]))
      tie := .unique }

private def expectedConstBudgetDep : CanonV4Deploy :=
  { checkerVersion := 1
    target := "rv64im"
    stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 256 }
    maxEffects := 0
    maxMemBytes := 4096
    memoryMode := .privateV1
    extraConstraints := [] }

private def canonCountAggSrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure cnt_pos(xs : Seq<U64>[0..16]) -> U64 { dom (len(xs) <= 16); accept iff true; " ++
     "ensure ((result == count (i__agg_1 in 0..len(xs): (xs[i__agg_1] > 0))) && " ++
     "(count (i__agg_2 in 0..len(xs): true) == len(xs))); tie unique; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 0/1*n + 0*log2(n) + 0*n^2 + 256; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def countAggWitness : ElabWitness :=
  { schemaVersion := ELAB_WITNESS_SCHEMA_VERSION
    imports := []
    steps := [
      .parseAuthored "cnt_pos" "pure",
      .emitCanonical expectedCountAggBeh (some expectedConstBudgetDep)
    ] }

/-- Audit #7A (Parity for `count(x for x in xs [where p])`, `require`, and constant `budget steps <= 256`):
    positive witness proving `AuthoredElaborationSound` accepts filtered & unfiltered `count`! -/
theorem authoredElab_accepts_count_agg_parity :
    AuthoredElaborationSound authoredCountAggSrc []
      canonCountAggSrc (encBehTlv expectedCountAggBeh) (encDepTlv expectedConstBudgetDep)
      countAggWitness :=
  checkAuthoredElaborationRaw_sound_with_dep
    _ _ _ _ _ _ expectedCountAggBeh expectedConstBudgetDep rfl rfl rfl rfl rfl rfl

private def authoredIndexedGroupBySrc : List UInt8 :=
  asciiBytes
    ("pure grp_sum(xs : Seq<U64>[0..16], k : U64) -> U64 {\n" ++
     "  dom true\n" ++
     "  accept iff true\n" ++
     "  ensure result == sum(e.val for e in xs group by e.key)[k]\n" ++
     "  tie unique\n" ++
     "}\n" ++
     "deploy {\n" ++
     "  checker_version 1;\n" ++
     "  target rv64im;\n" ++
     "  budget steps <= 256;\n" ++
     "  max_effects <= 0;\n" ++
     "  max_mem_bytes <= 4096;\n" ++
     "  memory_mode private_v1;\n" ++
     "}\n")

private def expectedIndexedGroupByBeh : CanonV4Behavior :=
  .pure
    { name := "grp_sum"
      params := [{ name := "xs", ty := .seq .u64 0 16 }, { name := "k", ty := .u64 }]
      retTy := .u64
      dom := .boolLit true
      accept := .boolLit true
      ensure := .binOp .eq (.var "result")
        (.quant .sumQ "i__grp_1" (.u64Lit 0) (.call "len" [.var "xs"])
          (.ifE (.binOp .eq (.field (.index (.var "xs") (.var "i__grp_1")) "key") (.var "k"))
            (.field (.index (.var "xs") (.var "i__grp_1")) "val")
            (.u64Lit 0)))
      tie := .unique }

private def canonIndexedGroupBySrc : List UInt8 :=
  asciiBytes
    ("canonical_v4 pure grp_sum(xs : Seq<U64>[0..16], k : U64) -> U64 { dom true; accept iff true; " ++
     "ensure (result == sum (i__grp_1 in 0..len(xs): if ((xs[i__grp_1].key == k)) then (xs[i__grp_1].val) else (0))); " ++
     "tie unique; } " ++
     "deploy { checker_version 1; target rv64im; budget steps <= 0/1*n + 0*log2(n) + 0*n^2 + 256; " ++
     "max_effects <= 0; max_mem_bytes <= 4096; memory_mode private_v1; }")

private def indexedGroupByWitness : ElabWitness :=
  { schemaVersion := ELAB_WITNESS_SCHEMA_VERSION
    imports := []
    steps := [
      .parseAuthored "grp_sum" "pure",
      .emitCanonical expectedIndexedGroupByBeh (some expectedConstBudgetDep)
    ] }

/-- Audit #7B (Parity for indexed `group by`: `sum(e.val for e in xs group by e.key)[k]`):
    positive witness proving `AuthoredElaborationSound` accepts keyed `group by` aggregation! -/
theorem authoredElab_accepts_indexed_group_by_parity :
    AuthoredElaborationSound authoredIndexedGroupBySrc []
      canonIndexedGroupBySrc (encBehTlv expectedIndexedGroupByBeh) (encDepTlv expectedConstBudgetDep)
      indexedGroupByWitness :=
  checkAuthoredElaborationRaw_sound_with_dep
    _ _ _ _ _ _ expectedIndexedGroupByBeh expectedConstBudgetDep rfl rfl rfl rfl rfl rfl

end AntiTamperTheorems

end WrelaCore.Core.ElaborationWitness

