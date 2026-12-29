import WrelaCore.Isa.Rv64

/-!
# WrelaCore.Grammar — Pure SHA-256 and Canonical Lexical Primitives

Shared pure, kernel-reducible FIPS 180-4 SHA-256 (`sha256Words`), canonical token
elements (`WTok`), ASCII character classifiers, and forbidden floating-point keywords
used by `WrelaCore.Core.Canonical` and `WrelaCore.Core.ElaborationWitness`.

Soundness discipline:
- Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
  zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
  zero IEEE-754 floats.
- Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
-/

namespace WrelaCore.Grammar

open WrelaCore.Isa.Rv64

/-! ## Section 1: Core Token Types and Punctuation Codes -/

/-- 32-byte SHA-256 digest packed as four little-endian 64-bit `Word`s. -/
abbrev Digest := Word × Word × Word × Word

/-- Canonical Wrela lexical token stream element. -/
inductive WTok where
  | word (h : Digest)
  | num  (v : Word)
  | str  (h : Digest)
  | op   (code : UInt8)
  | pun  (code : UInt8)
  deriving DecidableEq, BEq, Repr

/-- Multi-character punctuation codes (single-char punct uses its ASCII byte). -/
def PUN_DOTDOT : UInt8 := 1
def PUN_COLONCOLON : UInt8 := 2
def PUN_PLUSMINUS : UInt8 := 3

/-- Pure kernel-reducible ASCII byte conversion for constant strings. -/
def asciiBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-! ## Section 2: Pure FIPS 180-4 SHA-256 (`sha256Words`) -/

/-- Standard FIPS 180-4 SHA-256 round constants `K[0..63]`. -/
def sha256K : List (BitVec 32) :=
  [ 0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
    0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
    0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
    0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
    0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
    0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
    0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
    0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
    0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
    0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
    0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
    0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
    0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
    0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
    0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
    0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32 ]

/-- 32-bit right rotation for SHA-256. -/
def rotr32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  (x >>> n) ||| (x <<< (32 - n))

/-- Pack a big-endian 32-bit word into byte-swapped 32-bit little-endian lane. -/
def bswap32 (x : BitVec 32) : BitVec 32 :=
  let b0 := (x >>> 24) &&& 0xFF#32
  let b1 := (x >>> 16) &&& 0xFF#32
  let b2 := (x >>> 8)  &&& 0xFF#32
  let b3 := x &&& 0xFF#32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Combine two SHA-256 big-endian state words into one little-endian 64-bit `Word`. -/
def packDigestWord (hi lo : BitVec 32) : Word :=
  BitVec.ofNat 64 ((bswap32 hi).toNat + (bswap32 lo).toNat * (2 ^ 32))

/-- Pad byte list to a multiple of 64 bytes per FIPS 180-4 §5.1.1. -/
def sha256Pad (bytes : List UInt8) : List UInt8 :=
  let bitLen : Nat := bytes.length * 8
  let rem := (bytes.length + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  let lenBytes : List UInt8 :=
    [ UInt8.ofNat (bitLen / (2 ^ 56) % 256),
      UInt8.ofNat (bitLen / (2 ^ 48) % 256),
      UInt8.ofNat (bitLen / (2 ^ 40) % 256),
      UInt8.ofNat (bitLen / (2 ^ 32) % 256),
      UInt8.ofNat (bitLen / (2 ^ 24) % 256),
      UInt8.ofNat (bitLen / (2 ^ 16) % 256),
      UInt8.ofNat (bitLen / (2 ^ 8)  % 256),
      UInt8.ofNat (bitLen % 256) ]
  bytes ++ [0x80] ++ List.replicate zeroCount 0 ++ lenBytes

/-- Expand 16 big-endian 32-bit block words into the 64-word SHA-256 schedule. -/
def sha256Schedule (w0 : List (BitVec 32)) : List (BitVec 32) :=
  let rec go (fuel : Nat) (revW : List (BitVec 32)) : List (BitVec 32) :=
    match fuel with
    | 0 => revW.reverse
    | f + 1 =>
      let wm2  := revW.getD 1  0#32
      let wm7  := revW.getD 6  0#32
      let wm15 := revW.getD 14 0#32
      let wm16 := revW.getD 15 0#32
      let s0 := rotr32 wm15 7  ^^^ rotr32 wm15 18 ^^^ (wm15 >>> 3)
      let s1 := rotr32 wm2  17 ^^^ rotr32 wm2  19 ^^^ (wm2  >>> 10)
      let wt := wm16 + s0 + wm7 + s1
      go f (wt :: revW)
  go 48 w0.reverse

/-- Eight-word SHA-256 state tuple. -/
structure ShaState where
  h0 : BitVec 32
  h1 : BitVec 32
  h2 : BitVec 32
  h3 : BitVec 32
  h4 : BitVec 32
  h5 : BitVec 32
  h6 : BitVec 32
  h7 : BitVec 32
  deriving DecidableEq, BEq, Repr

/-- Standard SHA-256 initial state vector. -/
def sha256Init : ShaState :=
  { h0 := 0x6a09e667#32, h1 := 0xbb67ae85#32, h2 := 0x3c6ef372#32, h3 := 0xa54ff53a#32,
    h4 := 0x510e527f#32, h5 := 0x9b05688c#32, h6 := 0x1f83d9ab#32, h7 := 0x5be0cd19#32 }

/-- Compress one 64-byte SHA-256 block. -/
def sha256Compress (st : ShaState) (block : List UInt8) : ShaState :=
  let rec readW16 (k : Nat) (rest : List UInt8) (acc : List (BitVec 32)) : List (BitVec 32) :=
    match k, rest with
    | 0, _ => acc.reverse
    | k' + 1, b0 :: b1 :: b2 :: b3 :: tl =>
      let w := BitVec.ofNat 32
        (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)
      readW16 k' tl (w :: acc)
    | _, _ => acc.reverse
  let rec rounds (ks ws : List (BitVec 32)) (s : ShaState) : ShaState :=
    match ks, ws with
    | k :: kt, w :: wt =>
      let s1 := rotr32 s.h4 6 ^^^ rotr32 s.h4 11 ^^^ rotr32 s.h4 25
      let ch := (s.h4 &&& s.h5) ^^^ (~~~s.h4 &&& s.h6)
      let t1 := s.h7 + s1 + ch + k + w
      let s0 := rotr32 s.h0 2 ^^^ rotr32 s.h0 13 ^^^ rotr32 s.h0 22
      let maj := (s.h0 &&& s.h1) ^^^ (s.h0 &&& s.h2) ^^^ (s.h1 &&& s.h2)
      let t2 := s0 + maj
      rounds kt wt
        { h0 := t1 + t2, h1 := s.h0, h2 := s.h1, h3 := s.h2,
          h4 := s.h3 + t1, h5 := s.h4, h6 := s.h5, h7 := s.h6 }
    | _, _ => s
  let w64 := sha256Schedule (readW16 16 block [])
  let r := rounds sha256K w64 st
  { h0 := st.h0 + r.h0, h1 := st.h1 + r.h1, h2 := st.h2 + r.h2, h3 := st.h3 + r.h3,
    h4 := st.h4 + r.h4, h5 := st.h5 + r.h5, h6 := st.h6 + r.h6, h7 := st.h7 + r.h7 }

/-- Pure FIPS 180-4 SHA-256 returning 4 little-endian 64-bit words. -/
def sha256Words (bytes : List UInt8) : Digest :=
  let rec loop (fuel : Nat) (rem : List UInt8) (st : ShaState) : ShaState :=
    match fuel with
    | 0 => st
    | f + 1 =>
      if rem.isEmpty then st
      else loop f (rem.drop 64) (sha256Compress st (rem.take 64))
  let padded := sha256Pad bytes
  let final := loop (padded.length / 64 + 1) padded sha256Init
  (packDigestWord final.h0 final.h1,
   packDigestWord final.h2 final.h3,
   packDigestWord final.h4 final.h5,
   packDigestWord final.h6 final.h7)

/-! ## Section 3: Strict Printable-ASCII Lexical Classifiers -/

/-- All 13 forbidden floating-point keywords rejected unconditionally by the canonical lexer. -/
def forbiddenFloatBytes : List (List UInt8) :=
  [ "NaN", "nan", "NAN", "inf", "Inf", "INF", "Infinity",
    "f32", "f64", "F32", "F64", "float", "double" ].map asciiBytes

def isWsByte (c : UInt8) : Bool :=
  c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D

def isAsciiAlpha (c : UInt8) : Bool :=
  (0x41 ≤ c && c ≤ 0x5A) || (0x61 ≤ c && c ≤ 0x7A)

def isAsciiDigit (c : UInt8) : Bool :=
  0x30 ≤ c && c ≤ 0x39

def isIdentStart (c : UInt8) : Bool :=
  isAsciiAlpha c || c == 0x5F

def isIdentCont (c : UInt8) : Bool :=
  isIdentStart c || isAsciiDigit c

def hexDigitVal (c : UInt8) : Option Nat :=
  if 0x30 ≤ c && c ≤ 0x39 then some (c.toNat - 0x30)
  else if 0x61 ≤ c && c ≤ 0x66 then some (c.toNat - 0x61 + 10)
  else if 0x41 ≤ c && c ≤ 0x46 then some (c.toNat - 0x41 + 10)
  else none

/-- Scan a single-line comment (`#`, `//`) up to `\n` or EOF. -/
def skipLineComment : List UInt8 → List UInt8
  | [] => []
  | c :: rest => if c == 0x0A then rest else skipLineComment rest

/-- Scan an identifier starting after verifying `isIdentStart`. -/
def scanIdent (cs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let rec go (rem acc : List UInt8) : Option (List UInt8 × List UInt8) :=
    match rem with
    | c :: tl =>
      if isIdentCont c then go tl (c :: acc)
      else if c ≥ 0x80 then none
      else some (acc.reverse, rem)
    | [] => some (acc.reverse, [])
  go cs []

/-- Scan a decimal or hexadecimal unsigned 64-bit integer; strictly rejects all
    floating-point literals (`3.14`, `1e5`, `1e-3`, `0x1p2`) and overflow. -/
def scanNumber (cs : List UInt8) : Option (Word × List UInt8) :=
  let (isHex, base, body) :=
    match cs with
    | 0x30 :: 0x78 :: tl => (true, 16, tl)
    | 0x30 :: 0x58 :: tl => (true, 16, tl)
    | _ => (false, 10, cs)
  let rec go (rem : List UInt8) (val : Nat) (count : Nat) : Option (Nat × List UInt8) :=
    match rem with
    | c :: tl =>
      let dv :=
        if isAsciiDigit c then some (c.toNat - 0x30)
        else if isHex then hexDigitVal c
        else none
      match dv with
      | some d =>
        let nextVal := val * base + d
        if nextVal ≥ 2 ^ 64 then none
        else go tl nextVal (count + 1)
      | none =>
        if count == 0 then none
        else some (val, rem)
    | [] =>
      if count == 0 then none
      else some (val, [])
  match go body 0 0 with
  | none => none
  | some (val, rest) =>
    match rest with
    | 0x2E :: 0x2E :: _ => some (BitVec.ofNat 64 val, rest) -- `0..n` range OK
    | 0x2E :: _ => none                                      -- float literal `3.14` REJECTED
    | nx :: tl =>
      if nx ≥ 0x80 then none
      else if isHex && (nx == 0x70 || nx == 0x50) then none  -- hex float `0x1p2` REJECTED
      else if !isHex && (nx == 0x65 || nx == 0x45) &&
          (match tl with
           | d :: _ => isAsciiDigit d
           | [] => false) then none                          -- sci float `1e5` REJECTED
      else if !isHex && (nx == 0x65 || nx == 0x45) &&
          (match tl with
           | s :: d :: _ => (s == 0x2B || s == 0x2D) && isAsciiDigit d
           | _ => false) then none                           -- sci float `1e-5` REJECTED
      else if isIdentCont nx then none                       -- invalid int suffix
      else some (BitVec.ofNat 64 val, rest)
    | [] => some (BitVec.ofNat 64 val, [])

/-- Scan a printable-ASCII string literal `"..."` supporting `\"`, `\\`, `\n`, `\t`. -/
def scanString (cs : List UInt8) : Option (List UInt8 × List UInt8) :=
  let rec go (rem acc : List UInt8) : Option (List UInt8 × List UInt8) :=
    match rem with
    | [] => none
    | c :: tl =>
      if c < 0x20 || c > 0x7E then none
      else if c == 0x22 then some (acc.reverse, tl)
      else if c == 0x5C then
        match tl with
        | 0x22 :: tl2 => go tl2 (0x22 :: acc)
        | 0x5C :: tl2 => go tl2 (0x5C :: acc)
        | 0x6E :: tl2 => go tl2 (0x0A :: acc)
        | 0x74 :: tl2 => go tl2 (0x09 :: acc)
        | _ => none
      else go tl (c :: acc)
  go cs []

/-- Decode one operator or punctuation token from non-empty byte stream. -/
def scanOpPun : List UInt8 → Option (WTok × List UInt8)
  | 0x3C :: 0x2D :: 0x3E :: tl => some (.op 0, tl)          -- `<->`
  | 0x2D :: 0x3E :: tl => some (.op 1, tl)                  -- `->`
  | 0x7C :: 0x7C :: tl => some (.op 2, tl)                  -- `||`
  | 0x26 :: 0x26 :: tl => some (.op 3, tl)                  -- `&&`
  | 0x3D :: 0x3D :: tl => some (.op 4, tl)                  -- `==`
  | 0x21 :: 0x3D :: tl => some (.op 5, tl)                  -- `!=`
  | 0x3C :: 0x3D :: tl => some (.op 7, tl)                  -- `<=`
  | 0x3E :: 0x3D :: tl => some (.op 9, tl)                  -- `>=`
  | 0x3C :: 0x3C :: tl => some (.op 13, tl)                 -- `<<`
  | 0x3E :: 0x3E :: tl => some (.op 14, tl)                 -- `>>`
  | 0x2E :: 0x2E :: tl => some (.pun PUN_DOTDOT, tl)        -- `..`
  | 0x3A :: 0x3A :: tl => some (.pun PUN_COLONCOLON, tl)    -- `::`
  | 0x2B :: 0x2D :: tl => some (.pun PUN_PLUSMINUS, tl)     -- `+-`
  | c :: tl =>
    match c.toNat with
    | 0x3C => some (.op 6, tl)   -- `<`
    | 0x3E => some (.op 8, tl)   -- `>`
    | 0x7C => some (.op 10, tl)  -- `|`
    | 0x5E => some (.op 11, tl)  -- `^`
    | 0x26 => some (.op 12, tl)  -- `&`
    | 0x2B => some (.op 15, tl)  -- `+`
    | 0x2D => some (.op 16, tl)  -- `-`
    | 0x2A => some (.op 17, tl)  -- `*`
    | 0x2F => some (.op 18, tl)  -- `/`
    | 0x25 => some (.op 19, tl)  -- `%`
    | 0x21 | 0x7E | 0x3D | 0x3A | 0x2C | 0x2E | 0x3B
    | 0x7B | 0x7D | 0x28 | 0x29 | 0x5B | 0x5D => some (.pun c, tl)
    | _ => none
  | [] => none

end WrelaCore.Grammar
