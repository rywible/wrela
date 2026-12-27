import WrelaCore.Isa.Rv64
import WrelaCore.Constitution.Bridge
import WrelaCore.Constitution.ExtendedSpec

/-!
# WrelaCore.Grammar — Formal Lexer, TLV Unprinter, and Round-Trip Contract
The source checker is a mathematical specification, independent of the
candidate RV64IM implementation. It lexes source bytes, unprints the behavior
and deploy TLVs, and compares canonicalized source items. Identifier and string
tokens contain the SHA-256 digest used by the wire format.

`RoundtripBinarySound` is the obligation for a candidate, not evidence that a
particular binary satisfies it. It quantifies over every in-bounds bundle and
both entropy tapes, and requires termination, a cost bound, and the exact
Boolean verdict. The examples at the end exercise the specification only.
-/

namespace WrelaCore.Grammar

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

/-! ## Section 1: Core Token Types, Precedence, and RV64IM Memory Layout -/

/-- 32-byte SHA-256 digest packed as four little-endian 64-bit `Word`s. -/
abbrev Digest := Word × Word × Word × Word

/-- Canonical Wrela lexical token stream element. -/
inductive WTok where
  | word (h : Digest)
  | num  (v : Word)
  | str  (h : Digest)
  /-- Internal annotation, never emitted by the source lexer. -/
  | child (alias behaviorId : Digest)
  | op   (code : UInt8)
  | pun  (code : UInt8)
  deriving DecidableEq, BEq, Repr

/-- Multi-character punctuation codes (single-char punct uses its ASCII byte). -/
def PUN_DOTDOT : UInt8 := 1
def PUN_COLONCOLON : UInt8 := 2
def PUN_PLUSMINUS : UInt8 := 3

/-- Extended RV64IM frame. Code starts above HALT_ADDR and is bounded
    to one 256 KiB segment, within JAL range. The first 512 MiB of RAM hold
    the input, bytecode, VM stack, and bump arena. The RV64 call stack grows
    down from a separate 4 MiB region; its top must not alias data RAM. -/
def ROUNDTRIP_CODE_BASE : Word := 0x80002000#64
def ROUNDTRIP_MAX_CODE_WORDS : Nat := 65536
def ROUNDTRIP_RAM_END : Word := 0x60400000#64
def ROUNDTRIP_INIT_SP : Word := 0x603FFFF0#64
def ROUNDTRIP_IN_CAP : Nat := 0x00040000

/-- Operator precedence table `(prec, isRightAssoc)` for binary op codes `0..19`. -/
def binPrec (op : UInt8) : Nat × Bool :=
  match op.toNat with
  | 0  => (1, false)   -- `<->`
  | 1  => (2, true)    -- `->`
  | 2  => (3, false)   -- `||`
  | 3  => (4, false)   -- `&&`
  | 4 | 5 | 6 | 7 | 8 | 9 => (5, false) -- `== != < <= > >=`
  | 10 => (6, false)   -- `|`
  | 11 => (7, false)   -- `^`
  | 12 => (8, false)   -- `&`
  | 13 | 14 => (9, false)  -- `<< >>`
  | 15 | 16 => (10, false) -- `+ -`
  | 17 | 18 | 19 => (11, false) -- `* / %`
  | _  => (0, false)

/-- Pure kernel-reducible ASCII byte conversion for constant keyword strings. -/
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

/-- Digest of an ASCII keyword string. -/
def kwDigest (s : String) : Digest :=
  match s with
  | "Array" => (0xb6fb3ebed039cff0#64, 0x7eff004140c26af8#64, 0x68a046d9de175c05#64, 0x11a803ca896fd608#64)
  | "B" => (0xf4441502e5707edf#64, 0x89379e4ae6be4b83#64, 0x62df7014e84bbcfe#64, 0x5c0a3203db6dad9c#64)
  | "Bag" => (0xb9b0acf261c953b0#64, 0x721f13f3a8294c75#64, 0xb31858c582de6587#64, 0xc82b4e6e265c4a79#64)
  | "Bitset" => (0x76d888f8667cf720#64, 0x032da66d1cfaa92b#64, 0x9af6d351999d369f#64, 0x1c3fda1d4ffe9d0b#64)
  | "Bool" => (0x19f7a7a1f011f449#64, 0xd7f9b9726f422449#64, 0xbbd2d2ea3d5b9e3f#64, 0x6c3e929f4c61c895#64)
  | "Bytes" => (0xdedecc1f3000804d#64, 0xd6856b8f39227906#64, 0x49bab807c4a3494c#64, 0x2b561027dd6f1981#64)
  | "Cert" => (0x97c66b3c9c7981a4#64, 0x5d8f72dcfb117e03#64, 0x289c2d2c90f7025b#64, 0x0143c90c0874ee39#64)
  | "Chan" => (0xcbd4734c07ba26fe#64, 0x587923cc50adbde1#64, 0xadf23a85588e567a#64, 0xde0301d0bd5189d0#64)
  | "Dist" => (0x3d2563b6cea17aa1#64, 0xc2e700f5f607b459#64, 0x71185332c7c8feef#64, 0x91848c8ac31162b7#64)
  | "Entropy" => (0x5c07a5f6816884bb#64, 0xb724d7218fbb7b96#64, 0x8fd34fe0e026b6de#64, 0x466402d16e3eaeca#64)
  | "Fixed" => (0x900ba0bc93fc4612#64, 0x54417b7b2faffcd0#64, 0x5ec252e57c81086f#64, 0x5ac68191a1dcc7ab#64)
  | "GiB" => (0x7263b4841b56a166#64, 0xcb10253604699c53#64, 0x7c27e3c2fb6913b4#64, 0x6bf2927e275511a5#64)
  | "I64" => (0xf396cbd62de0c7c1#64, 0x2d3aadf249216227#64, 0x8560f4cdb0d72f65#64, 0x8a404444d09a4175#64)
  | "KiB" => (0x6b45d5d08d1bee97#64, 0x924705bd2f443549#64, 0x9b1b4c6b73c245cb#64, 0x01dd019e0f8f8456#64)
  | "Map" => (0xb724c415006b17be#64, 0x4a01c38b3f349f8e#64, 0xb60090ebc21c707a#64, 0x8fcbbe7dd604bcac#64)
  | "MiB" => (0xdf96645e8dcba6de#64, 0x49420165344a2a60#64, 0x2884f73fd6a162fd#64, 0x0117f3c0cc47567d#64)
  | "Option" => (0x68a6a17ebaacaa45#64, 0x73654c03f4cf79da#64, 0x878b86bb9993abc6#64, 0x75eab6d04f847e8f#64)
  | "Rat" => (0x0e7d4a2f3eae06d6#64, 0xbfa4149c23ff5520#64, 0x4546b9d3347beeaa#64, 0x5223177bafcda18b#64)
  | "Real" => (0xcc83b73777e35fe5#64, 0xbb5009377ab71b82#64, 0xe76eab86f3dc516a#64, 0x2e41ba098480310d#64)
  | "Reject" => (0x5f737707364a60ab#64, 0xe4fa4f7dec3a99e2#64, 0x92984c0a5b51f115#64, 0x617bc0d5d33f6069#64)
  | "Result" => (0xef31474fe8507d6e#64, 0x2167a2cff87c1874#64, 0x74000b6b86d8ee84#64, 0xa24b0f4ea6f472a7#64)
  | "Set" => (0x5fc0b307adf3f6b6#64, 0xff57d2e3f2bbbba0#64, 0xc9e2fb3ea8313e1e#64, 0xe0944f5908d09c36#64)
  | "Spec" => (0x586d01d73713dc9b#64, 0x5cad903aca64e125#64, 0xeea1a19693b313b0#64, 0xeea1d65edcf82463#64)
  | "TiB" => (0x4d61da5d43ecc115#64, 0x47198ca9c6526bb0#64, 0xbeb3c8d682ce050b#64, 0x630f01938768af7e#64)
  | "U64" => (0x181e5445229eb884#64, 0xc2d87935fa0f865e#64, 0x27d169ec117c7d33#64, 0xfafdfb52c01bc4b5#64)
  | "U8" => (0x81db41128ad37334#64, 0x087f3daff4ae81b8#64, 0xa2c1e832a8f0c386#64, 0x6dfe726db8e6e87f#64)
  | "Unit" => (0x13fcbff16059544e#64, 0xe16329f97e122640#64, 0x10a6b24bb284ec36#64, 0x0ba44348a631073c#64)
  | "a" => (0xcabd1bca128197ca#64, 0x4ddc239ab331c2fa#64, 0x724e7c14f8ef86a7#64, 0xbb48eeaf857780b9#64)
  | "accountable" => (0x33c0901aa40a3880#64, 0xc5e422ed2648c1dc#64, 0x08071f5a93d1b897#64, 0xa82e912c0e0bea33#64)
  | "all" => (0x9c93b66403eff55e#64, 0xb3f793b3341fa64c#64, 0xaf7a641986bed168#64, 0x29b69a9195b3d583#64)
  | "always" => (0xe73a19aa476cdc9c#64, 0x8e118fa8576cabfd#64, 0xd39520c854e2db0a#64, 0xdd4b31c1e5f53195#64)
  | "among" => (0x4d6ce0a3131d6c76#64, 0x5b2b2d07cd90fcfc#64, 0xda8eeec31ef85612#64, 0x9599863930d1873a#64)
  | "any" => (0xa1b171732acda7d6#64, 0x4ff79f979631545d#64, 0xd587f1eb237002db#64, 0xfd775c0511be29d3#64)
  | "as" => (0xa0abedcb7f9fbff4#64, 0xa3f4d8598c102f39#64, 0x387748b6ef38388b#64, 0xe8adc27544b57101#64)
  | "assume" => (0xa318a800ae5de082#64, 0x8b5ec9febe1d6782#64, 0x2cf07b9a658b68fd#64, 0x5bca9a31afe7e2f3#64)
  | "async" => (0x73bbf2d234634a2d#64, 0x835e5bafcc06c1c1#64, 0xda604227be7aa4c5#64, 0x52d4996128336adc#64)
  | "asynchronous" => (0x3cb3d85002530fea#64, 0xe1a384c10021e607#64, 0xae971fda9b3f979b#64, 0x0c6da29045d383ad#64)
  | "at_most" => (0x2b0bd86ffdf1af5c#64, 0xeb368543c38f4d4d#64, 0x332876bde2eb578c#64, 0xd79175e03a178712#64)
  | "bit" => (0x4c7e380a2e3c01d0#64, 0x48c9b0f4c562696e#64, 0xe55a42ebb9fb601d#64, 0x4f06c0b2cef8a2cd#64)
  | "budget" => (0x94a322d68e6af90a#64, 0x6ee44e2839a2b2e8#64, 0xbb9181c30e7b7a9a#64, 0xd68d1171b17185d0#64)
  | "byzantine" => (0x176eb90fe29a815a#64, 0xebdd82b338da66ba#64, 0x21ee2efdc756991c#64, 0x34d9b94668826a95#64)
  | "case" => (0x74861e0a16d4fcbb#64, 0x47be48ae9222c6da#64, 0xc19e8f07d72a2685#64, 0x06fa70ce54a2741b#64)
  | "channel" => (0x59468bcd6865e369#64, 0x546711becf9f9b38#64, 0xb4bf6881e721647f#64, 0x4601dbfd2fdada39#64)
  | "cheri_rv64" => (0xf25ff48bd0ed7ef9#64, 0x5760b87b573ea97c#64, 0xad698c0d6b92827e#64, 0x1eaec39dce71b5c4#64)
  | "chunk" => (0x5489b27183f6876c#64, 0xcf7ceeaf92bb7e70#64, 0xa8fec81ef7c674fb#64, 0x5b58894210f68ca9#64)
  | "clear_bit" => (0xf52404ecd2326d0c#64, 0x0da2540fa2a9bbb8#64, 0xd66cb552d168d131#64, 0xc82d22a4ca48ee65#64)
  | "common_knowledge" => (0x8f8c5d97063014b2#64, 0x9bbe29f9c80e5cf7#64, 0x91de60b980e3d3c6#64, 0x55c56ee7aa45eb06#64)
  | "compose" => (0x7f5cb734f69a66db#64, 0x8baac2b6f3008429#64, 0xd1233ec8ba9849a5#64, 0xcf0cb5c4adeab40a#64)
  | "confidence" => (0x9a2e597cd03901ff#64, 0xbb249fee63bd29e9#64, 0x91886d7bf9e65a55#64, 0x80be2641941382af#64)
  | "constant_time" => (0xc55721ffae39dac9#64, 0x4663b8b2a2c33ff2#64, 0x024e456d1ca5b311#64, 0x78dc56a2ff64d9f9#64)
  | "coord" => (0x06bdd062640a3fe2#64, 0xf5c745e7324cc24b#64, 0xf02ab6b77123f6b0#64, 0x6b4a7f573b716fe6#64)
  | "core" => (0x708c2b46fdf5450d#64, 0xffbcc11a0210fbbf#64, 0x6875af1f9bf2583f#64, 0x2c81427d42955059#64)
  | "count" => (0x2978932b3a49356c#64, 0x64f93ae2395c81c9#64, 0x04c17d0a43e584bc#64, 0xe3592bdec0bb00c7#64)
  | "crash_recovery" => (0xd41a59900cb6842f#64, 0x57a6bb5592ee5cd0#64, 0x73f19b02bc630cde#64, 0x1fefaed0e675b8c2#64)
  | "crash_stop" => (0x5dfb1fc02f28f6d6#64, 0x44701fcb30fc4846#64, 0xc1d0d63cd24abf63#64, 0xc3972047a2a7f17d#64)
  | "critic" => (0x9c40cbc7083511db#64, 0x92cbebea7526a48e#64, 0x2bad2a8d921ea27d#64, 0x404db6d9d6051fb8#64)
  | "crn" => (0xe5d73d11b5a24cdd#64, 0x40fbc48d087d33fe#64, 0x4b0b32ddfc9cb45a#64, 0x42c1e0fa65bbc49c#64)
  | "d" => (0x8916f043733eac18#64, 0x112635f9930e510c#64, 0x29644365f5e3d969#64, 0xe4f8f43409af0f83#64)
  | "dataflow" => (0x53d35abba00d3fe4#64, 0x92bacb9cc173a1c4#64, 0xfb05457f18f512ac#64, 0x9ed50ff3b05e3ccd#64)
  | "dataset" => (0x25a5763662fd77b2#64, 0xc9c8af55b19e9bc2#64, 0x2dfbea4c81810601#64, 0x7625239a7bf42776#64)
  | "days" => (0x85a4719d4e0051ab#64, 0xbc729efb55f660f1#64, 0x69b27841caf5f8de#64, 0x1cd16f457194b438#64)
  | "declassify" => (0x36d7aeb84aba41e0#64, 0xfbc56a30dc8029dd#64, 0xc6ab062945d17241#64, 0xbd2c26a5d61ff4d3#64)
  | "decode" => (0x75dc69c717143a71#64, 0x4885f47fac90c084#64, 0xbf3f80bb116a481f#64, 0x54289f768942c59e#64)
  | "def" => (0x16aa9820ac7983cb#64, 0x0bda518a93e32950#64, 0xf49567fd08c0cfce#64, 0x345b6cf947861701#64)
  | "default" => (0x7d6819cec1eea837#64, 0x29a6dc5190e22f13#64, 0x41a18b95c4e264d1#64, 0x8f68f0333a13f4d5#64)
  | "defaults" => (0x88c6d7c81de8370f#64, 0x092e2a61f1c9559a#64, 0xe8ac9fc23e36c0d2#64, 0x807f34ffe13f187a#64)
  | "deploy" => (0x0c1b781bc155bdb7#64, 0xdfdaf9576eaa43cc#64, 0x097ee2d4d1e96006#64, 0xae54d407a443ee79#64)
  | "diff_private" => (0xd72689ba67d769ef#64, 0x407b00702b882e91#64, 0xa1352a8540e03887#64, 0xf8bac56a419a6148#64)
  | "disjoint" => (0xa76037de9495a742#64, 0x9483437f7e043f5d#64, 0x67c2493043c1ea67#64, 0x1ff1e57dcc51a7dd#64)
  | "do" => (0x99f96eaea2520bac#64, 0x8891e131fb08bc99#64, 0x06044261a48500bf#64, 0xbe58140e147e678e#64)
  | "dt" => (0x70d5b2a367dbfbfe#64, 0x1f930749d69fc2a0#64, 0x2f3bf5cd93cc4093#64, 0x24608aac74064c72#64)
  | "duplicating" => (0xa27838d74c2d0545#64, 0xbc16c8d05f8c2a59#64, 0xe6a6aae5b25cf49a#64, 0xef0f859ac8d3ebaf#64)
  | "durable" => (0xa004326debb9da54#64, 0x47ed9681140028b4#64, 0x79254380f958d285#64, 0xb80702dbd9f02eb6#64)
  | "effect" => (0xdfb7176a4276b5dc#64, 0xf1a102cb07709013#64, 0x37609fc6c62fc1df#64, 0x8e883bd059caab17#64)
  | "effects" => (0x6a2706bba8d38a88#64, 0xfc9b079c8d382478#64, 0x12a869bd0cbb2271#64, 0x5755184862ce3233#64)
  | "else" => (0x7ca46dd3c430d57d#64, 0x1efaf18e719633d3#64, 0x7f1d55ee917d0f8c#64, 0x54b4ed65aa731cdc#64)
  | "emit" => (0xc8d8e291a0d47d96#64, 0x1a98be0e80ab877a#64, 0xa934f27b447c1530#64, 0x7379adfdbed66352#64)
  | "emp" => (0xd02e8aa4c06d589d#64, 0x34895097a6e03948#64, 0xe945fae279d3e838#64, 0xaa0db0abb3c5824e#64)
  | "encode" => (0xba9ad5998f8ed1b7#64, 0xf8560b96a40deddb#64, 0x4e92275b3f51c8fc#64, 0xc1c5fbf763a70cf8#64)
  | "endpoint" => (0xa93e6fd9c87bbfb6#64, 0x76e7a83d3bc832d1#64, 0x375756483801420e#64, 0x9efdd381a9d6b42d#64)
  | "ensure" => (0x011481942525ce27#64, 0x72a3910fbe5187f9#64, 0x3ee3f7dfabd25136#64, 0x84916c0b472d0899#64)
  | "entropy" => (0x0a91dd532f1a6767#64, 0x1e0a6adb0e84358b#64, 0x7fca782153e51a75#64, 0x927931ee3e825b02#64)
  | "enum" => (0x64ad5fa048eaebf3#64, 0xfcce2a8c6fdccea0#64, 0x292b6940a4fb2cde#64, 0xa0d8a9271f560af1#64)
  | "ephemeral" => (0xd2e9edaf5c424183#64, 0xf1effdfdae99054b#64, 0x7e21075bd76e52c1#64, 0x818b49b7c0f89bb9#64)
  | "erased_bits" => (0xafda1d3a6f90e4fb#64, 0x9b364728296c5992#64, 0x604afd49a9892589#64, 0xc779774fff26381e#64)
  | "event" => (0x78e00ad70bf8e1b8#64, 0x741b7351a455784c#64, 0x633fd24977b6dd5f#64, 0x5b57e9752b08e97b#64)
  | "eventually" => (0x69a4f5cbc282bfc8#64, 0xeaae5cab864858c5#64, 0x2c5af2bca7e7d879#64, 0x3457a11763589544#64)
  | "exists" => (0xe5f6887dc9ab5aad#64, 0x296e7a4cc3ffea6d#64, 0x9967a504db129e2e#64, 0x8d89a94cb6cf73d7#64)
  | "expected" => (0x008b7eb8d43da2ce#64, 0xe993efaaccb99fd1#64, 0xf370203e35c75373#64, 0xf4df9539eb5af0ba#64)
  | "expected_steps" => (0x486cd3dcb71deab5#64, 0x8dbc902c0c053cee#64, 0x126616a889e9c73e#64, 0x70648df730bcd611#64)
  | "expose" => (0x75f386bb666eb9f3#64, 0xcbd101ad243e420f#64, 0x2a084dbfc05d8007#64, 0xbbd0eb03cd25ae45#64)
  | "extern" => (0xe9d159f186c9586d#64, 0xcb52053bee484deb#64, 0x9c20c7ef158ceb3a#64, 0x090f7cb887434e94#64)
  | "failure_domains" => (0x8e237fdf9d753d3f#64, 0x2e0210d429f43159#64, 0xae2f52c9845d7f22#64, 0x52186f8d0888bf6a#64)
  | "fair" => (0xcd8e1ea1d2c96918#64, 0x334011a806aa89e8#64, 0xc589420aea19c808#64, 0x38132c811deb900b#64)
  | "false" => (0x8ad18d9065f1bcfc#64, 0x76018127fff7499e#64, 0x132235b4639f8edb#64, 0xaaf8245224641674#64)
  | "fault_model" => (0x811fae7b0918f864#64, 0x945d2c4ba36121ea#64, 0xb90f52302afa3e89#64, 0x29744af9857276b0#64)
  | "faulty" => (0xa3abd2600e60c19e#64, 0x7fc33e16b84dd899#64, 0xa632cb9600d67cc6#64, 0x95ee970728520a6f#64)
  | "forall" => (0xf53d168654e4c9ef#64, 0x97b8f8c027d48812#64, 0xedf286e7c1086c22#64, 0xe7e63c1b7038f599#64)
  | "forward" => (0x937c8233408ec09d#64, 0x983f1ef6c2ab8cf4#64, 0x13a5cf1b7f1ab517#64, 0xe762d1c5cb7d53a7#64)
  | "from" => (0xbe859989457a8575#64, 0x96b3b6901e944d4c#64, 0xf0aa37744c2ac9d6#64, 0x9d3721fe892010bf#64)
  | "happens_before" => (0x6698a5f1492c15d9#64, 0x55fd8c8881558282#64, 0xf7110fc71e28fd6e#64, 0xab9b076bac91e29a#64)
  | "hours" => (0xa28fbdf4b1144340#64, 0xc0dd51d84ca842ff#64, 0xe3df124eb66fc711#64, 0x7cced83eb0018174#64)
  | "hybrid_ode" => (0x98d66e1b51f7899a#64, 0xba60c7011a5ccd4c#64, 0x2213220e7d157464#64, 0x7f47b342eace4ad7#64)
  | "hyper" => (0x538816f8e335e291#64, 0xd69b951a758ed9b4#64, 0x1cb06293ba33b9ef#64, 0xbfbbb84846969575#64)
  | "hyperproperty" => (0xd2182a924ccc778e#64, 0xd83fff11dcbe9a5d#64, 0x4f77af1c1bf656aa#64, 0x77de5933ec311196#64)
  | "i64" => (0x48832274b3de911a#64, 0xfdeff600b5c3667d#64, 0x68434b6d0e17f17e#64, 0xda4f35f0c3c39efe#64)
  | "id" => (0xbeb3e60c274561a5#64, 0x674839b712d01dbd#64, 0xc68b4896d418d67d#64, 0xdd4735ce43cba308#64)
  | "if" => (0x7e224f9d31685f93#64, 0xb885df0d4ad5bf02#64, 0x5eaa77422ae442a2#64, 0x4e92101769abeaf5#64)
  | "import" => (0x878d578648f642d9#64, 0x9f2dd98e362e3147#64, 0x920f6f55458d2a6b#64, 0xaf151d91fe44244e#64)
  | "in" => (0x9d900f4d53672958#64, 0x421392e6f9976b19#64, 0x2da56fb487ea7a77#64, 0xcf8cfbb19d3865f1#64)
  | "incentive_compatible" => (0x801e7a842e6c96b6#64, 0x5c5e7bd71759b3ea#64, 0xd84a2847ccba1a7f#64, 0x0054c8164eed8a29#64)
  | "inductive" => (0xe3d3ef3963cd9732#64, 0xf71e0d25594feeac#64, 0x652ad8eb52b5b2ed#64, 0xdb898888a01519a1#64)
  | "input" => (0x128ad0e85b6d6cc9#64, 0x6bfa07b2c1cdb5e7#64, 0x883d80864c973024#64, 0x202c99fd765e6791#64)
  | "invariant" => (0x8a453521d9d24ac9#64, 0x30af162bb6bbae0f#64, 0xe0a228119f17b612#64, 0x6bd73a2b1748389a#64)
  | "inverse" => (0xc7bd9426cdac0577#64, 0x72788d55e2c192c2#64, 0x402db469a74f6562#64, 0x1f536c40d5b45176#64)
  | "ising_pbit" => (0x7fbf6d206f8437db#64, 0x7abc2c489e773820#64, 0xc4cb5428c557b196#64, 0x650705a45405850d#64)
  | "jitter" => (0x5aa1c21b72dcc716#64, 0xd4edd8aad93b931c#64, 0x1339a320bbd2364a#64, 0xa0ce9558eb68e237#64)
  | "knows" => (0x1421bfd1f6141ffa#64, 0xbe698d5ea5c933a5#64, 0x91f7a90224106bc1#64, 0x8f2f582ee3f5ed8f#64)
  | "label" => (0x2f805cb5e880ca1a#64, 0x1b0e99a20d74437b#64, 0xb53ed923b3bb3557#64, 0xe22540b09583daeb#64)
  | "largest" => (0x1dd03a57bc115124#64, 0x06a630648f257768#64, 0x0dec7a2017430171#64, 0x67d65e96d0a63764#64)
  | "largest_index" => (0x1f2c3a7232aecf18#64, 0x0d24eb302b31ee81#64, 0xf42aea09b292de0c#64, 0x779e61be2cc08e88#64)
  | "len" => (0xaa84f8a6aa9ffa71#64, 0x20b27714a2cef411#64, 0xcace057ffaa4484a#64, 0x4cfbefee50120ad0#64)
  | "let" => (0xc225706d10d45456#64, 0x35d25afcf4588857#64, 0x2f8d3b5cb89650c2#64, 0x1dbb4635ae64a0b8#64)
  | "level" => (0x7d567d289c778100#64, 0xde2eccc0f422a69c#64, 0xf0a586f2c70c9b81#64, 0xd61a1978013c8c1d#64)
  | "linear" => (0x5451b3ed80e52f7f#64, 0xd3d61db4d4a31f04#64, 0x30f62f5dc8f0aead#64, 0xa3cdee0e524b1d9f#64)
  | "local_ring" => (0xfc85c747f1d0a2c4#64, 0xd4ad3645ac85027c#64, 0x119a581d0eb2e4b3#64, 0x86cbe30f516e51d5#64)
  | "log2" => (0x15869f1d07a5aa73#64, 0x0a9ed8cb6914d550#64, 0x964cd96f4871536e#64, 0x1751bdef1c1d2875#64)
  | "lossy" => (0xee4369669f2a0280#64, 0xd0bdd70066e8f386#64, 0x82fe2e16bfeb135c#64, 0xd12a22ba9cb0da21#64)
  | "machine" => (0x13cbf9b7350a02bc#64, 0x533c8ec634b5e782#64, 0x754ff19b119b841d#64, 0xc1ccc345ccd6eadd#64)
  | "max" => (0x84392f31403aaf9b#64, 0x032f0f04d1da469f#64, 0xe9418c23a1ff1c9f#64, 0xb639adcf155367db#64)
  | "max_hops" => (0x173a849951f85fc2#64, 0x09ea429c15b5095c#64, 0x357268ce9b65d43c#64, 0xf5c1b673002d3dc4#64)
  | "max_size" => (0x8718f575fa065350#64, 0xfa69ae364a7cd454#64, 0xab162cfe5b01fa82#64, 0xc0d761adfb8cc0b9#64)
  | "max_wire_length" => (0xdfc51deaaac6c9f5#64, 0xbdef59e7ebafa5f1#64, 0x470cf2a51895e4b4#64, 0x0073b0b005fd5109#64)
  | "maximize" => (0x5199ddb327917115#64, 0x6aa36e54ae51f1bc#64, 0x5b1439fb60b2a615#64, 0xd829dda4a8701652#64)
  | "metric" => (0x9af27ea7cee9b4b8#64, 0x5548ddad138f955e#64, 0xa8c360a0042f5dc3#64, 0x349a4cfd55c9f869#64)
  | "min" => (0x605e189df6a66f1f#64, 0xf91b3630734ed086#64, 0x1711e50c8d3b1a00#64, 0xc5c190eb34dc5510#64)
  | "min_samples" => (0xbc9ba47eb6931c36#64, 0x39856a0d02ec0a8b#64, 0xebda0c8fa0007f42#64, 0x436826ef373f744e#64)
  | "minimize" => (0xdf8f729ff5a07958#64, 0xf0b361c1bcee8fcf#64, 0x336f463a8e74507b#64, 0xbca3230c5508ebaa#64)
  | "ms" => (0x8f0c581dcec385f7#64, 0x6812cf148adbc122#64, 0x6113465dff7942e4#64, 0x7815b1e819afbfdb#64)
  | "nash_equilibrium" => (0x3d66797b39fb4f9c#64, 0x5e9ec28fc6618d13#64, 0x855a900b21b75164#64, 0xe9ef9760c7fcac48#64)
  | "neighborhood" => (0x04c58f3afe1d365b#64, 0x81f054ee470b82c9#64, 0x3386bbc4ea702b36#64, 0xfdb226d4ea7792ad#64)
  | "network_model" => (0xf76d80fb2d31069d#64, 0xa2e03b0da7bf251e#64, 0x4309e017f13eccb3#64, 0xdb8a0970ebe09c69#64)
  | "new" => (0xd5695e2f0e7a5011#64, 0x6e7bbda1620aa4df#64, 0x9b7cc685cd6b7ee5#64, 0x37c421ff6fb33184#64)
  | "next" => (0x1e3f54c8a9c9c1c6#64, 0x5e62f14c0680d94c#64, 0x4f46b20307a961eb#64, 0xb3082568219f03ff#64)
  | "nodes" => (0x78bf9629cb8e9745#64, 0xa152b4e15bed7ef0#64, 0xdbaea3ed932a2fdd#64, 0x792acb6ce39ef366#64)
  | "none" => (0x566d3f9cbfed0b14#64, 0x988708a72b6d84a9#64, 0x132348c2a04d3f68#64, 0xfefde47956a0e636#64)
  | "ns" => (0xd11f1f02e0a6fb7b#64, 0x136f2160fefe3d18#64, 0xa2f2808778650314#64, 0x2caab2081ffcd86f#64)
  | "ode" => (0xc189cb5a48ade587#64, 0x9720fa742f598887#64, 0x0f0fd42237370416#64, 0x74093c93a88fc3b2#64)
  | "of" => (0x5cc14ec63b1d3928#64, 0xb7a64ab0260409bb#64, 0x0b23115fc83c9c64#64, 0x24365ed1025e10b0#64)
  | "ok" => (0xce165c207b368926#64, 0x8b8b2b940042ed32#64, 0x9fbcd970fc2d261e#64, 0xdff1a49996c477bc#64)
  | "old" => (0x7ef6fa36576ba0cb#64, 0x3994ae1e567bb054#64, 0x0a917d7a514c775e#64, 0xd4fbcc63129e3654#64)
  | "on" => (0xb1af2527851ed3b8#64, 0x2b5b09b6ba536de2#64, 0x3ee15b27c94917ff#64, 0x09ec31ed565ac0d1#64)
  | "on_divergence_or_reject" => (0x5d53ee9e9bb69447#64, 0xc802cb08d624928f#64, 0x50d708482effe97f#64, 0x4b94b5bbd1b83efe#64)
  | "on_reject" => (0x08de16aec4a7f767#64, 0x1d3a01013908cedc#64, 0x769ddf1f4f32f604#64, 0x390fd313e4e6b49f#64)
  | "optimize" => (0x7c14396723926fe4#64, 0xfd676991ce660ef7#64, 0xb99d3a56af6fd7aa#64, 0x74e5a1240a37087c#64)
  | "otlp" => (0x40bb3f88c0a71fe8#64, 0xc56dcb4568105264#64, 0x0fa1f427bc57ec63#64, 0x10077bd072ab027d#64)
  | "output" => (0x5fe08506b58beee0#64, 0x95ae0342d07ef4a0#64, 0x9228bdf555d0df3f#64, 0x3a8c4f25046518ea#64)
  | "over" => (0xe5128e367ea4b65f#64, 0x3d6a6e798092b1d8#64, 0x7d962eed91e36f14#64, 0x2f9c0ffb5bc5955f#64)
  | "owns" => (0xc08f3aee8582faaa#64, 0x719ea6ac3924fc13#64, 0x34b35528eb8d06b8#64, 0x122c944be811e5f2#64)
  | "param" => (0x2a41568b7cacaacc#64, 0x3079a517f66c391c#64, 0x38f8aa41daa8cdf8#64, 0xb2160b38d6ec1220#64)
  | "pareto" => (0x208aa9c97855e480#64, 0x48f9a894544cfd18#64, 0x7be8ca8568ef0667#64, 0xbab0e53119f33f41#64)
  | "partial_synchrony" => (0x4fbb102f1f98565e#64, 0x0065d9745f8cd766#64, 0xbd1a349759002a01#64, 0xf3e031d7a4fb04f5#64)
  | "persist_barrier" => (0x1770f96a72d6e4ff#64, 0x32ed60c8306d9ab4#64, 0x038941f8194290e2#64, 0x181cb00d97b05544#64)
  | "pick" => (0xf791e9866c3ce38c#64, 0x30d73cd6793499b4#64, 0xa564fd274287fc39#64, 0xa9d731cdfdb4f2e1#64)
  | "placement" => (0xcacb595412fb8014#64, 0x62845dacfb13ff6c#64, 0xeb66e406f91cd920#64, 0x8b13780835ef4228#64)
  | "popcount" => (0x190ab45ca80e2810#64, 0x7730133b2eaf480a#64, 0xa9f41f4ff272bfbc#64, 0xf402b122c511aafc#64)
  | "population" => (0xe5a0d03e4ddc9e4f#64, 0x8ef6a8b9551f1a74#64, 0x510930cc9d08f6ff#64, 0xf10bd4c009d7ab2e#64)
  | "port" => (0x2597cb3fa397d3f8#64, 0xcff33b651e5096db#64, 0x992b4839565c45a4#64, 0x59d63416222bc236#64)
  | "principal" => (0x1e6b7e025037e069#64, 0x3c6127d221bd959f#64, 0xfeb7bf9e79ec2400#64, 0xda9b3f15e1711328#64)
  | "prob" => (0xfb8b173b9900d0eb#64, 0x73e83edb19946157#64, 0xf49bb7dcb56d6b0d#64, 0xfb096e1d087e1320#64)
  | "productive" => (0x877468e7d094c360#64, 0xdc55159011ada835#64, 0x07bd9887f88a6af6#64, 0xe869d5c23caf01c0#64)
  | "protocol" => (0x121b35307a8ca82e#64, 0xf62acecd06fcdca4#64, 0xc26664171684b1ea#64, 0xbf45f774efb60c50#64)
  | "public" => (0xfa9461d775f3a1ef#64, 0xe641e6976a55a351#64, 0x9d9746d414f98516#64, 0xd7ff33431a550aa5#64)
  | "quantum" => (0x955c99467acfb78f#64, 0xb6ef50a7ccd46ada#64, 0xd570a0ac71b74669#64, 0xb43732a30ca88e94#64)
  | "queries" => (0xd860d400f43d1907#64, 0xe4e961d2bce7a9de#64, 0x130360e83620c88c#64, 0xfd482be2f0b64d5c#64)
  | "rat" => (0x5ee5ec46c2ce5099#64, 0xe23601f39e92c946#64, 0xc015776315b0015c#64, 0x36e88a2007f0aad4#64)
  | "rate" => (0xe9c8e5799d7749c5#64, 0x215e1c5fdab6a6c9#64, 0x58f8529831b95e07#64, 0xf54e5e85ee27b2ac#64)
  | "recover" => (0xcbf8e042f51539ec#64, 0x019a38b0fb32186c#64, 0x797fe3826a8be41f#64, 0x76070223bf74e240#64)
  | "refines" => (0x41aa8fc1a487fff1#64, 0xfffdea096b140bc2#64, 0xa193e7d97de508b1#64, 0x62cd2e12d50fdf7b#64)
  | "region" => (0x5616f41b98d297c6#64, 0x2b54c1debccf169a#64, 0x05b9d277ccf39853#64, 0xf6f6ec469ca99a81#64)
  | "reject" => (0xe665ba490a994e08#64, 0xd00e5e7853689222#64, 0x268a79bf7ffc635c#64, 0x9fced7e35e2b24e8#64)
  | "relate" => (0x477ec499f41886e7#64, 0xf2b21c7f97029d0b#64, 0x5d8d788af82789c3#64, 0x36685b7959ad271b#64)
  | "reliable" => (0xb7dea2a3fe5d4720#64, 0xb7f11b4faabfb42b#64, 0x857e5adb2569d27e#64, 0xe8d33e063344f568#64)
  | "reordering" => (0x590799e8fec7787d#64, 0x7e0ab656a09205ac#64, 0x251b62565db96fae#64, 0x24404830a90f1a23#64)
  | "replays" => (0x5d8f01a0361fb09f#64, 0x3ab44b79c63d08bb#64, 0xeb815325c75160d5#64, 0xcc68eb0888c714db#64)
  | "replicas" => (0xfc0fb4614c07823f#64, 0xd4431fb3c182af44#64, 0x6cbf9d443b9203c9#64, 0xe8c228b2b6210b66#64)
  | "reply" => (0x8acfe68786b18257#64, 0x96b1b52d2dc32f48#64, 0x9c060c8a451c82d8#64, 0xb57b6e445339cf6a#64)
  | "require" => (0x1cfa1b1a24cfd0c4#64, 0x2a9df8e824cff48b#64, 0x2fdb9aa384a286b7#64, 0x54c1734ea17edfc8#64)
  | "retention" => (0xe1a61d402401228e#64, 0x16b38eb4868a28a0#64, 0xcf99939b2acd54d2#64, 0xe85302bc2f7aa0c9#64)
  | "role" => (0x772a87dc888d164b#64, 0x422d6ab335bcc253#64, 0xf278af5bf57a4849#64, 0xda62e92fae8cf347#64)
  | "roundtrip" => (0x911162cace8d39af#64, 0xefe1a233438346de#64, 0x8c573a32acc9e162#64, 0x00a94853213b32e7#64)
  | "route" => (0x59c98ac006e4848a#64, 0x758f59062422474f#64, 0x044b04f8555ce198#64, 0x7609e7dec9283e81#64)
  | "rule" => (0x6b2cef479b946973#64, 0xc7ed9c65eebb6fa2#64, 0xa521d3175ca72361#64, 0x4280945ef31e8d2d#64)
  | "rv64_priv" => (0x015839ca927b59e3#64, 0x2e66d92c1e148a22#64, 0x9230c4f1cddb8782#64, 0xcac1202b3692a368#64)
  | "rv64im" => (0x137bdbb80f103c95#64, 0x46178f94c26b1d06#64, 0xb4eb440e1dcd4efc#64, 0xb78fc5106bbeeb48#64)
  | "rv64im_zbb" => (0xd2801aee7bf2c2df#64, 0xb567bdca4bb60e49#64, 0x993f16034b81003c#64, 0xa0af6964e7c58310#64)
  | "rv64ima_zkr" => (0xcd391bfb016f5275#64, 0x52001dd33d773086#64, 0x8adeae4c5d881980#64, 0xc1db001d0c68c820#64)
  | "rv64imv" => (0x62a421477e113f7e#64, 0x7e9dfadab2af79c1#64, 0x7b51ab9c05042255#64, 0x89bf8b24abde0214#64)
  | "s" => (0xbd72c57487713a04#64, 0x5ccdbfb1bead258a#64, 0x9c9fcfce11ae5602#64, 0x89afbe520e5d923f#64)
  | "secret" => (0xe3a31d7b530db82b#64, 0x865685aa6103d38b#64, 0xf6fe6271cdeae0bd#64, 0x5ba227f57be95fa2#64)
  | "set_bit" => (0xdbcac67b98c94ad4#64, 0x6bb29b5e246d6d47#64, 0x90829124496d75b7#64, 0x5265f57d1a5456b3#64)
  | "simt" => (0x807ad26184a157e0#64, 0xa39a90f5f282b65a#64, 0xd438c09143baa08e#64, 0x4a969af90d3cd58c#64)
  | "sink" => (0x3bfd53c1f2ba7819#64, 0x67fa124b3a3f63f3#64, 0xf1ba6b05c67d5082#64, 0x48254a7f59a60969#64)
  | "smallest" => (0xa2d4e38532a3cd3c#64, 0x6379e86bb4b001f7#64, 0x50a589c1071b5f6d#64, 0x835a240e1f18b87f#64)
  | "smallest_index" => (0x4643069cba4daccc#64, 0x8a3ff868b0e70317#64, 0xdcf20802a3142d01#64, 0x2b551d5607f26b2e#64)
  | "spawn" => (0xb046498a36fb4aa0#64, 0x94baeecee3f8eb69#64, 0x5a7b7c47db4d11ff#64, 0x434d54525d3c135e#64)
  | "spec" => (0x9d9e1afdaa2ef0d4#64, 0xfa478eca7209d1e7#64, 0xe2c1c9c32558987a#64, 0x194f3ecb8326c749#64)
  | "spiking" => (0x8d33db10f6329248#64, 0xc17e5fc94cfaf8f3#64, 0x7ccb2643f09e58ed#64, 0xb9090f4b1a7226a2#64)
  | "state" => (0x5e7653ca3597a64b#64, 0xa26e6cb5ed09a7d6#64, 0xb3a6293b3a19b736#64, 0x4e0e34f4f046c390#64)
  | "step" => (0xb4078ecf41cc643e#64, 0xdb8baf4ebcd73639#64, 0xb9c7441fecbc2a8e#64, 0x1ac4eb270c0aac15#64)
  | "steps" => (0xfc5739862a5e59b7#64, 0xdd35d340d55e226c#64, 0xc2512403d39d851e#64, 0xa6ef9d32b0ce1be1#64)
  | "stratified" => (0xc273e26878ce9741#64, 0x24bf324ccaa2498b#64, 0x096d686e4ce7e5fd#64, 0x423cdd5c15d0279f#64)
  | "stream" => (0xeb641f7b713ea8dc#64, 0x0a335a41a7571014#64, 0x2efa3e70511f36d1#64, 0x048a894700f47647#64)
  | "struct" => (0x61d3f1d4a14bb804#64, 0x0b1da4e2cd97c9b3#64, 0x769edabc604bc76b#64, 0x701e6eddb4c9f451#64)
  | "sum" => (0x53983028effff509#64, 0x1b6ee5d0984a5c26#64, 0x3519d802b4b622e5#64, 0x6afc64301005fd94#64)
  | "synchronous" => (0xe78f69d69367c9c1#64, 0x6c3337d1fa6695f3#64, 0xdaab2e95a96c650f#64, 0xe7bbd2f775a1cc84#64)
  | "target" => (0x6e20afbc0540a034#64, 0xdb9f7d63d90b99ec#64, 0xbfaed4c0a0e02567#64, 0x5ceb56c9f4173f00#64)
  | "telemetry" => (0x01c68a0475110916#64, 0xe3c040162b71e44b#64, 0xbee044c94f2f27a3#64, 0xbe34b261888f24e3#64)
  | "then" => (0xf527f960126faf21#64, 0x94d1a5a45cffb3b9#64, 0x0d2477597aa4a193#64, 0x2735a647bc31ca8d#64)
  | "tie" => (0xaace463fba5e596f#64, 0xca63b33ca9b0d09f#64, 0x509869d2ed6fc6d6#64, 0x52b8e5d9858d5c11#64)
  | "to" => (0x8f03e5ffbfa13e66#64, 0x57424cf167f60c3f#64, 0x212a7fce772df5ef#64, 0x39ea166628e9728f#64)
  | "topology" => (0x5cca1fe326b8e2e6#64, 0xb6dc30f1485c1236#64, 0x76878aff98e661f9#64, 0xe6e89208cf90f2a1#64)
  | "transport" => (0x661f007580ea9466#64, 0x74fcdaaff120da28#64, 0x33c6af8b09e263a7#64, 0xad6adb92475357b0#64)
  | "true" => (0x7c3f626c1ba4beb5#64, 0xeb58aedc24bff109#64, 0x6b96ad90dd0c3cab#64, 0x2be16748b4453ac4#64)
  | "unbounded" => (0x147146065d68cf75#64, 0xd1450fe0d27e4595#64, 0x65cb7adfc5773a0a#64, 0x0e0eabd5c698d03f#64)
  | "under" => (0xc89937608a7467d7#64, 0x3f3b582aa0db1953#64, 0x872e2bf8e58ae2db#64, 0x2ce604f16cb66b2d#64)
  | "until" => (0xdacab984de00322e#64, 0xbfb825ef11019083#64, 0xeb9c5c145ef4cba9#64, 0x88f1ef320b33873b#64)
  | "us" => (0xbac6e5fca2b2ad79#64, 0x4e2d537ff2e55f21#64, 0xe1095e6a4bacdb7e#64, 0x2146904a08083aef#64)
  | "use" => (0xc3cf976eaf42b1a3#64, 0x7a4683ab09e423bb#64, 0x2b63c07ded6dd1f7#64, 0x8bce493e02a9a6e6#64)
  | "utility" => (0x7699b9d428ccff57#64, 0x587da0651ecf3c0e#64, 0x18b49d8d13d87552#64, 0xa87854cd63cfcd18#64)
  | "via" => (0x3cc2961ff47a324d#64, 0xba91150ec8c8136b#64, 0x4fb61fe6291b24bd#64, 0xbc66d6f380a40e1c#64)
  | "vocab" => (0x85df9d5949253e27#64, 0xcc4dfb5d38244c9b#64, 0x76c1c29469e6e823#64, 0xc095a7772f600cb9#64)
  | "when" => (0x25d6ae4052a7ea15#64, 0xdb3adf0522143ebe#64, 0x50f4322b805170bb#64, 0xd8b68285be7602e4#64)
  | "where" => (0x11fc650cc11181b4#64, 0x45979fb1afed6893#64, 0x4746f4b390ee5917#64, 0x5347aa47ca358136#64)
  | "with" => (0x1f46deac63b59506#64, 0xc735cfbcaed9f8c2#64, 0x67e0d8b858c46a59#64, 0x78155f4e7bfb02c6#64)
  | "within" => (0xda8e6811603706f1#64, 0x241eccac77eb9c07#64, 0x09d2f683c31b76b0#64, 0xf256a09a705e06d1#64)
  | "wrela_collector" => (0xf8da9bd57d7782d8#64, 0x3ae3ae80e9758254#64, 0xad07f152b95d90e6#64, 0xdc6952572167eb0f#64)
  | "y" => (0x88ff543836e4fca1#64, 0x00d675788e4bff8c#64, 0xf78c2a41902368c2#64, 0xfab04811b1d0379b#64)
  | _ => sha256Words (asciiBytes s)

/-- Canonical keyword token. -/
def tokKw (s : String) : WTok :=
  .word (kwDigest s)

/-! ## Section 3: Strict Printable-ASCII Lexer (`WrelaLex`) -/

/-- All 13 forbidden floating-point keywords rejected unconditionally by `WrelaLex`. -/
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

/-- Scan a single-line comment (`#`, `//`, `--`) up to `\n` or EOF. -/
def skipLineComment : List UInt8 → List UInt8
  | [] => []
  | c :: rest => if c == 0x0A then rest else skipLineComment rest

/-- Scan a block comment `/* ... */`; returns `none` if unclosed. -/
def skipBlockComment : List UInt8 → Option (List UInt8)
  | [] => none
  | [_] => none
  | c0 :: c1 :: rest =>
    if c0 == 0x2A && c1 == 0x2F then some rest
    else skipBlockComment (c1 :: rest)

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

/-- Strict printable-ASCII `.wrela` lexer.
    Strips whitespace and comments (`#`, `//`, `--`, `/* ... */`), hashes
    identifiers and strings via `sha256Words`, and strictly rejects ALL
    floating-point literals/keywords and non-ASCII/control code bytes. -/
def lexWithNames (bytes : List UInt8) : Option (List WTok × List (Digest × List UInt8)) :=
  let rec go (fuel : Nat) (rem : List UInt8) (acc : List WTok)
      (names : List (Digest × List UInt8)) : Option (List WTok × List (Digest × List UInt8)) :=
    match fuel, rem with
    | _, [] => some (acc.reverse, names)
    | 0, _ => none
    | f + 1, c :: tl =>
      if isWsByte c then
        go f tl acc names
      else if c == 0x23 then -- `#` comment
        go f (skipLineComment tl) acc names
      else if c == 0x2F && tl.head? == some 0x2F then -- `//` comment
        go f (skipLineComment tl.tail) acc names
      else if c == 0x2D && tl.head? == some 0x2D then -- `--` comment
        go f (skipLineComment tl.tail) acc names
      else if c == 0x2F && tl.head? == some 0x2A then -- `/* ... */` block comment
        match skipBlockComment tl.tail with
        | some after => go f after acc names
        | none => none
      else if c < 0x20 || c > 0x7E then
        none
      else if isIdentStart c then
        match scanIdent (c :: tl) with
        | some (wBytes, after) =>
          if forbiddenFloatBytes.contains wBytes then none
          else
            let d := sha256Words wBytes
            go f after (.word d :: acc) ((d, wBytes) :: names)
        | none => none
      else if isAsciiDigit c then
        match scanNumber (c :: tl) with
        | some (v, after) => go f after (.num v :: acc) names
        | none => none
      else if c == 0x2E && (match tl with | d :: _ => isAsciiDigit d | [] => false) then
        none -- leading-dot float `.5` REJECTED
      else if c == 0x22 then
        match scanString tl with
        | some (sBytes, after) => go f after (.str (sha256Words sBytes) :: acc) names
        | none => none
      else
        match scanOpPun (c :: tl) with
        | some (tok, after) => go f after (tok :: acc) names
        | none => none
  go (bytes.length + 1) bytes [] []

def WrelaLex (bytes : List UInt8) : Option (List WTok) :=
  (lexWithNames bytes).map Prod.fst

/-! ## Section 4: Canonical `ExtendedSpec` + `DeploySpec` TLV Unprinter (`WrelaUnprint`) -/

/-- Decode little-endian 8-byte words; rejects unaligned byte buffers. -/
def bytesToWordsLE (bytes : List UInt8) : Option (List Word) :=
  let rec go (rem : List UInt8) (acc : List Word) : Option (List Word) :=
    match rem with
    | [] => some acc.reverse
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tl =>
      let w := BitVec.ofNat 64
        (b0.toNat +
         b1.toNat * 2 ^ 8 +
         b2.toNat * 2 ^ 16 +
         b3.toNat * 2 ^ 24 +
         b4.toNat * 2 ^ 32 +
         b5.toNat * 2 ^ 40 +
         b6.toNat * 2 ^ 48 +
         b7.toNat * 2 ^ 56)
      go tl (w :: acc)
    | _ => none
  go bytes []

/-- Exact 64-bit Euclidean GCD bounded by 128 steps (Lamé's bound for `u64` is 93). -/
def gcdU64 (a b : Nat) : Nat :=
  let rec go (fuel x y : Nat) : Nat :=
    match fuel with
    | 0 => if x == 0 then 1 else x
    | f + 1 => if y == 0 then x else go f y (x % y)
  go 128 a b

/-- Exact floor log2 for 64-bit unsigned integers (`log2 0 = 0`). -/
def log2U64 (n : Nat) : Nat :=
  let rec go (fuel x acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if x < 2 then acc else go f (x / 2) (acc + 1)
  go 64 n 0

def U64_MAX : Nat := 2 ^ 64 - 1

def satAdd64 (a b : Nat) : Nat :=
  min (a + b) U64_MAX

def satMul64 (a b : Nat) : Nat :=
  min (a * b) U64_MAX

/-- Canonical unsigned rational check (`d > 0`, `0/1` if zero, else `gcd(n, d) = 1`). -/
def isCanonURat (n d : Word) : Bool :=
  d.toNat > 0 && (if n.toNat == 0 then d.toNat == 1 else gcdU64 n.toNat d.toNat == 1)

/-- Canonical signed two's-complement rational check. -/
def isCanonRat (u d : Word) : Bool :=
  let absN := if u.toNat ≥ 2 ^ 63 then 2 ^ 64 - u.toNat else u.toNat
  d.toNat > 0 && (if absN == 0 then d.toNat == 1 else gcdU64 absN d.toNat == 1)

/-- Five-word lowered `Budget5` tuple `(linNum, linDen, logMul, quadMul, constVal)`. -/
structure Budget5 where
  ln : Word
  ld : Word
  lm : Word
  qm : Word
  cv : Word
  deriving DecidableEq, BEq, Repr

/-- Canonical named target digests (`tag 0` indices `0..11`). -/
def canonTargetDigests : List Digest :=
  [ "rv64im", "rv64im_zbb", "rv64imv", "rv64ima_zkr", "simt", "dataflow",
    "ising_pbit", "cheri_rv64", "rv64_priv", "hybrid_ode", "spiking", "quantum" ].map kwDigest

/-- Built-in call digests forbidden under generic `Expr` Tag 32 (`Call`). -/
def builtinCallDigests : List Digest :=
  [ "len", "old", "sum", "bit", "set_bit", "clear_bit", "popcount", "min", "max",
    "log2", "prob", "expected", "happens_before", "always", "eventually", "until",
    "fair", "knows", "common_knowledge", "owns", "region", "disjoint" ].map kwDigest

def canonDirDigests : List Digest :=
  [ "forward", "inverse", "encode", "decode" ].map kwDigest

def canonReplayDigests : List Digest :=
  [ "none", "on_divergence_or_reject", "on_reject", "all" ].map kwDigest

def canonSinkDigests : List Digest :=
  [ "local_ring", "otlp", "wrela_collector" ].map kwDigest

/-- Cursor-based TLV reader combinators over `List Word`. -/
abbrev TlvM (α : Type) := List Word → Option (α × List Word)

def tlvU64 : TlvM Word
  | w :: tl => some (w, tl)
  | [] => none

def tlvBool : TlvM Bool
  | w :: tl =>
    if w == 0#64 then some (false, tl)
    else if w == 1#64 then some (true, tl)
    else none
  | [] => none

def tlvDig : TlvM Digest
  | w0 :: w1 :: w2 :: w3 :: tl => some ((w0, w1, w2, w3), tl)
  | _ => none

def tlvOptDig (ws : List Word) : Option (Option Digest × List Word) :=
  match tlvBool ws with
  | some (false, r) => some (none, r)
  | some (true, r) =>
    match tlvDig r with
    | some (d, r2) => some (some d, r2)
    | none => none
  | none => none

def tlvRatToks (ws : List Word) : Option (List WTok × List Word) :=
  match ws with
  | n :: d :: tl =>
    if isCanonRat n d then some ([.num n, .op 18, .num d], tl)
    else none
  | _ => none

def tlvDimToks (ws : List Word) : Option (List WTok × List Word) :=
  match ws with
  | t :: tl =>
    if t == 0#64 then
      match tlvU64 tl with
      | some (v, r) => some ([.num v], r)
      | none => none
    else if t == 1#64 then
      match tlvDig tl with
      | some (d, r) => some ([.word d], r)
      | none => none
    else none
  | [] => none

def tlvOptBrk (ws : List Word) : Option (List WTok × List Word) :=
  match tlvBool ws with
  | some (false, r) => some ([], r)
  | some (true, r) =>
    match tlvDimToks r with
    | some (dt, r2) => some ([.pun 0x5B] ++ dt ++ [.pun 0x5D], r2)
    | none => none
  | none => none

/-- Repeat a TLV reader `n` times, concatenating token outputs in linear time. -/
def tlvRepN (n : Nat) (f : TlvM (List WTok)) (ws : List Word) : Option (List WTok × List Word) :=
  let rec go (k : Nat) (cur : List Word) (accRev : List WTok) : Option (List WTok × List Word) :=
    match k with
    | 0 => some (accRev.reverse, cur)
    | k' + 1 =>
      match f cur with
      | some (ts, nxt) => go k' nxt (ts.reverseAux accRev)
      | none => none
  go n ws []

def tlvRep (f : TlvM (List WTok)) (ws : List Word) : Option (List WTok × List Word) :=
  match tlvU64 ws with
  | some (cnt, r) =>
    if cnt.toNat > r.length + 1 then none
    else tlvRepN cnt.toNat f r
  | none => none

def tlvSep (sep : WTok) (f : TlvM (List WTok)) (ws : List Word) : Option (List WTok × List Word) :=
  match tlvU64 ws with
  | some (cnt, r) =>
    if cnt.toNat > r.length + 1 then none
    else
      let rec go (k : Nat) (first : Bool) (cur : List Word) (accRev : List WTok) :
          Option (List WTok × List Word) :=
        match k with
        | 0 => some (accRev.reverse, cur)
        | k' + 1 =>
          match f cur with
          | some (ts, nxt) =>
            let acc' := if first then ts.reverseAux accRev else ts.reverseAux (sep :: accRev)
            go k' false nxt acc'
          | none => none
      go cnt.toNat true r []
  | none => none

def tlvWList (sep : WTok) : TlvM (List WTok) :=
  tlvSep sep (fun ws => match tlvDig ws with | some (d, r) => some ([.word d], r) | none => none)

/-- Unprint a canonical graded `Type` TLV into tokens (bounded by structural depth `fuel`). -/
def unprintTy (fuel : Nat) (ws : List Word) : Option (List WTok × List Word) :=
  match fuel, ws with
  | 0, _ => none
  | f + 1, g :: t :: tl =>
    if (g &&& ~~~5#64) != 0#64 then none
    else
      let pre : List WTok := if (g &&& 4#64) != 0#64 then [tokKw "linear"] else []
      let post : List WTok := if (g &&& 1#64) != 0#64 then [tokKw "secret"] else []
      let bodyRes : Option (List WTok × List Word) :=
        match t.toNat with
        | 0  => some ([tokKw "U64"], tl)
        | 1  => some ([tokKw "Bool"], tl)
        | 2  => some ([tokKw "Unit"], tl)
        | 3  => some ([tokKw "U8"], tl)
        | 4  => some ([tokKw "I64"], tl)
        | 5  => some ([tokKw "Rat"], tl)
        | 8  => some ([tokKw "Entropy"], tl)
        | 20 => some ([tokKw "Cert"], tl)
        | 6 =>
          match tlvBool tl with
          | some (false, r) => some ([tokKw "Real"], r)
          | some (true, r) =>
            match tlvRatToks r with
            | some (rt, r2) => some ([tokKw "Real", .pun PUN_PLUSMINUS] ++ rt, r2)
            | none => none
          | none => none
        | 7 =>
          match tlvU64 tl with
          | some (s, r) => some ([tokKw "Fixed", .op 6, .num s, .op 8], r)
          | none => none
        | 9 =>
          match tlvBool tl with
          | some (false, r) =>
            match tlvBool r with
            | some (false, r2) => some ([tokKw "Bytes"], r2)
            | _ => none
          | some (true, r) =>
            match tlvDimToks r with
            | some (lo, r1) =>
              match tlvBool r1 with
              | some (true, r2) =>
                match tlvDimToks r2 with
                | some (hi, r3) =>
                  some ([tokKw "Bytes", .pun 0x5B] ++ lo ++ [.pun PUN_DOTDOT] ++ hi ++ [.pun 0x5D], r3)
                | none => none
              | _ => none
            | none => none
          | none => none
        | 10 =>
          match unprintTy f tl with
          | some (et, r1) =>
            match tlvDimToks r1 with
            | some (lo, r2) =>
              match tlvDimToks r2 with
              | some (hi, r3) =>
                some ([tokKw "Array", .op 6] ++ et ++ [.op 8, .pun 0x5B] ++
                      lo ++ [.pun PUN_DOTDOT] ++ hi ++ [.pun 0x5D], r3)
              | none => none
            | none => none
          | none => none
        | 11 =>
          match tlvDimToks tl with
          | some (dm, r) => some ([tokKw "Bitset", .op 6] ++ dm ++ [.op 8], r)
          | none => none
        | 12 =>
          match unprintTy f tl with
          | some (kt, r1) =>
            match unprintTy f r1 with
            | some (vt, r2) =>
              match tlvOptBrk r2 with
              | some (ob, r3) =>
                some ([tokKw "Map", .op 6] ++ kt ++ [.pun 0x2C] ++ vt ++ [.op 8] ++ ob, r3)
              | none => none
            | none => none
          | none => none
        | 13 =>
          match unprintTy f tl with
          | some (et, r1) =>
            match tlvOptBrk r1 with
            | some (ob, r2) => some ([tokKw "Set", .op 6] ++ et ++ [.op 8] ++ ob, r2)
            | none => none
          | none => none
        | 14 | 16 | 18 =>
          let nm := if t.toNat == 14 then "Option" else if t.toNat == 16 then "Dist" else "Chan"
          match unprintTy f tl with
          | some (et, r1) => some ([tokKw nm, .op 6] ++ et ++ [.op 8], r1)
          | none => none
        | 15 =>
          match unprintTy f tl with
          | some (okT, r1) =>
            match tlvBool r1 with
            | some (false, r2) =>
              some ([tokKw "Result", .op 6] ++ okT ++ [.pun 0x2C, tokKw "Reject", .op 8], r2)
            | some (true, r2) =>
              match unprintTy f r2 with
              | some (erT, r3) =>
                some ([tokKw "Result", .op 6] ++ okT ++ [.pun 0x2C] ++ erT ++ [.op 8], r3)
              | none => none
            | none => none
          | none => none
        | 17 =>
          match tlvDig tl with
          | some (sp, r1) =>
            match tlvOptBrk r1 with
            | some (ob, r2) => some ([tokKw "Bag", .op 6, .word sp, .op 8] ++ ob, r2)
            | none => none
          | none => none
        | 19 =>
          match tlvBool tl with
          | some (false, r) => some ([tokKw "Spec"], r)
          | some (true, r) =>
            match tlvU64 r with
            | some (lv, r2) => some ([tokKw "Spec", .op 6, .num lv, .op 8], r2)
            | none => none
          | none => none
        | 21 =>
          match tlvDig tl with
          | some (d, r) => some ([.word d], r)
          | none => none
        | _ => none
      match bodyRes with
      | some (bt, r) => some (pre ++ bt ++ post, r)
      | none => none
  | _, _ => none

def tlvVDecl (ws : List Word) : Option (List WTok × List Word) :=
  match tlvDig ws with
  | some (d, r1) =>
    match unprintTy 64 r1 with
    | some (tt, r2) => some ([.word d, .pun 0x3A] ++ tt, r2)
    | none => none
  | none => none

def tlvVList : TlvM (List WTok) :=
  tlvSep (.pun 0x2C) tlvVDecl

/-- Peek the top-level operator precedence of the next `Expr` TLV without allocating an AST. -/
def peekExprPrec : List Word → Nat
  | 57#64 :: op :: _ => (binPrec (UInt8.ofNat op.toNat)).1
  | t :: _ =>
    match t.toNat with
    | 35 | 36 | 37 | 38 | 39 | 40 => 0
    | 26 | 27 | 28 => 12
    | 4 | 5 | 6 | 33 | 34 => 13
    | _ => 14
  | [] => 14

/-- Canonicality tag checks on peeked child expressions (tags 8, 13, 16, 33, 34). -/
def peekIsVar : List Word → Bool
  | 3#64 :: _ => true
  | _ => false

def peekIsFieldVar : List Word → Bool
  | 4#64 :: _ => true
  | _ => false

def peekIsIdxVarOrField : List Word → Bool
  | 5#64 :: _ => true
  | 6#64 :: _ => true
  | _ => false

/-- Built-in function tag metadata `(name, arity)`. -/
def builtinExprTag (t : Nat) : Option (String × Nat) :=
  match t with
  | 18 => some ("bit", 2)
  | 19 => some ("set_bit", 2)
  | 20 => some ("clear_bit", 2)
  | 21 => some ("popcount", 1)
  | 22 => some ("min", 2)
  | 23 => some ("max", 2)
  | 24 => some ("log2", 1)
  | 42 => some ("prob", 1)
  | 43 => some ("expected", 1)
  | 46 => some ("happens_before", 2)
  | 47 => some ("always", 1)
  | 48 => some ("eventually", 1)
  | 49 => some ("until", 2)
  | 50 => some ("fair", 1)
  | 52 => some ("common_knowledge", 1)
  | 53 => some ("owns", 1)
  | 54 => some ("region", 2)
  | 56 => some ("disjoint", 2)
  | _  => none

/-- Streaming zero-allocation canonical `Expr` TLV unprinter with minimal
    operator-precedence parenthesization and strict canonicality checks. -/
def unprintExpr (fuel : Nat) (ws : List Word) : Option (List WTok × List Word) :=
  match fuel, ws with
  | 0, _ => none
  | f + 1, t :: tl =>
    let child (minP : Nat) (cur : List Word) : Option (List WTok × List Word) :=
      let cp := peekExprPrec cur
      match unprintExpr f cur with
      | some (ts, r) =>
        if cp < minP then some ([.pun 0x28] ++ ts ++ [.pun 0x29], r)
        else some (ts, r)
      | none => none
    let exprCsv (cur : List Word) : Option (List WTok × List Word) :=
      tlvSep (.pun 0x2C) (unprintExpr f) cur
    match t.toNat with
    | 0 =>
      match tlvU64 tl with
      | some (v, r) => some ([.num v], r)
      | none => none
    | 1 =>
      match tlvBool tl with
      | some (b, r) => some ([tokKw (if b then "true" else "false")], r)
      | none => none
    | 2 => some ([.pun 0x28, .pun 0x29], tl)
    | 3 =>
      match tlvDig tl with
      | some (d, r) => some ([.word d], r)
      | none => none
    | 4 =>
      match tlvDig tl with
      | some (a, r1) =>
        match tlvDig r1 with
        | some (fld, r2) => some ([.word a, .pun 0x2E, .word fld], r2)
        | none => none
      | none => none
    | 5 =>
      match tlvDig tl with
      | some (a, r1) =>
        match unprintExpr f r1 with
        | some (ix, r2) => some ([.word a, .pun 0x5B] ++ ix ++ [.pun 0x5D], r2)
        | none => none
      | none => none
    | 6 =>
      match tlvDig tl with
      | some (a, r1) =>
        match tlvDig r1 with
        | some (fld, r2) =>
          match unprintExpr f r2 with
          | some (ix, r3) => some ([.word a, .pun 0x2E, .word fld, .pun 0x5B] ++ ix ++ [.pun 0x5D], r3)
          | none => none
        | none => none
      | none => none
    | 7 | 9 | 14 =>
      let nm := if t.toNat == 7 then "len" else if t.toNat == 9 then "old" else "sum"
      match tlvDig tl with
      | some (d, r) => some ([tokKw nm, .pun 0x28, .word d, .pun 0x29], r)
      | none => none
    | 8 =>
      if peekIsVar tl then none
      else match unprintExpr f tl with
        | some (et, r) => some ([tokKw "len", .pun 0x28] ++ et ++ [.pun 0x29], r)
        | none => none
    | 13 =>
      if peekIsVar tl || peekIsFieldVar tl || peekIsIdxVarOrField tl then none
      else match unprintExpr f tl with
        | some (et, r) => some ([tokKw "old", .pun 0x28] ++ et ++ [.pun 0x29], r)
        | none => none
    | 16 =>
      if peekIsVar tl || peekIsFieldVar tl then none
      else match unprintExpr f tl with
        | some (et, r) => some ([tokKw "sum", .pun 0x28] ++ et ++ [.pun 0x29], r)
        | none => none
    | 10 | 15 =>
      let nm := if t.toNat == 10 then "old" else "sum"
      match tlvDig tl with
      | some (a, r1) =>
        match tlvDig r1 with
        | some (fld, r2) => some ([tokKw nm, .pun 0x28, .word a, .pun 0x2E, .word fld, .pun 0x29], r2)
        | none => none
      | none => none
    | 11 =>
      match tlvDig tl with
      | some (a, r1) =>
        match unprintExpr f r1 with
        | some (ix, r2) =>
          some ([tokKw "old", .pun 0x28, .word a, .pun 0x5B] ++ ix ++ [.pun 0x5D, .pun 0x29], r2)
        | none => none
      | none => none
    | 12 =>
      match tlvDig tl with
      | some (a, r1) =>
        match tlvDig r1 with
        | some (fld, r2) =>
          match unprintExpr f r2 with
          | some (ix, r3) =>
            some ([tokKw "old", .pun 0x28, .word a, .pun 0x2E, .word fld, .pun 0x5B] ++
                  ix ++ [.pun 0x5D, .pun 0x29], r3)
          | none => none
        | none => none
      | none => none
    | 17 | 25 =>
      let nm := if t.toNat == 17 then "sum" else "count"
      match tlvDig tl with
      | some (v, r1) =>
        match unprintExpr f r1 with
        | some (lo, r2) =>
          match unprintExpr f r2 with
          | some (hi, r3) =>
            match unprintExpr f r3 with
            | some (bd, r4) =>
              some ([tokKw nm, .pun 0x28, .word v, tokKw "in"] ++ lo ++ [.pun PUN_DOTDOT] ++
                    hi ++ [.pun 0x3A] ++ bd ++ [.pun 0x29], r4)
            | none => none
          | none => none
        | none => none
      | none => none
    | 26 | 27 | 28 =>
      let utok : WTok := if t.toNat == 26 then .pun 0x21 else if t.toNat == 27 then .op 16 else .pun 0x7E
      match child 12 tl with
      | some (xt, r) => some (utok :: xt, r)
      | none => none
    | 29 =>
      match exprCsv tl with
      | some (es, r) => some ([.pun 0x5B] ++ es ++ [.pun 0x5D], r)
      | none => none
    | 30 =>
      match tlvDig tl with
      | some (nm, r1) =>
        let fldR : TlvM (List WTok) := fun cur =>
          match tlvDig cur with
          | some (fn, ra) =>
            match unprintExpr f ra with
            | some (fv, rb) => some ([.word fn, .pun 0x3A] ++ fv, rb)
            | none => none
          | none => none
        match tlvSep (.pun 0x2C) fldR r1 with
        | some (fs, r2) => some ([.word nm, .pun 0x7B] ++ fs ++ [.pun 0x7D], r2)
        | none => none
      | none => none
    | 31 =>
      match tlvDig tl with
      | some (en, r1) =>
        match tlvDig r1 with
        | some (va, r2) =>
          match tlvU64 r2 with
          | some (cnt, r3) =>
            if cnt == 0#64 then some ([.word en, .pun PUN_COLONCOLON, .word va], r3)
            else match tlvSep (.pun 0x2C) (unprintExpr f) r2 with
              | some (args, r4) =>
                some ([.word en, .pun PUN_COLONCOLON, .word va, .pun 0x28] ++ args ++ [.pun 0x29], r4)
              | none => none
          | none => none
        | none => none
      | none => none
    | 32 =>
      match tlvDig tl with
      | some (nm, r1) =>
        if builtinCallDigests.contains nm then none
        else match exprCsv r1 with
          | some (args, r2) => some ([.word nm, .pun 0x28] ++ args ++ [.pun 0x29], r2)
          | none => none
      | none => none
    | 33 =>
      if peekIsVar tl then none
      else match child 13 tl with
        | some (bt, r1) =>
          match tlvDig r1 with
          | some (fld, r2) => some (bt ++ [.pun 0x2E, .word fld], r2)
          | none => none
        | none => none
    | 34 =>
      if peekIsVar tl || peekIsFieldVar tl then none
      else match child 13 tl with
        | some (bt, r1) =>
          match unprintExpr f r1 with
          | some (ix, r2) => some (bt ++ [.pun 0x5B] ++ ix ++ [.pun 0x5D], r2)
          | none => none
        | none => none
    | 35 =>
      match unprintExpr f tl with
      | some (c, r1) =>
        match unprintExpr f r1 with
        | some (th, r2) =>
          match unprintExpr f r2 with
          | some (el, r3) =>
            some ([tokKw "if"] ++ c ++ [tokKw "then"] ++ th ++ [tokKw "else"] ++ el, r3)
          | none => none
        | none => none
      | none => none
    | 36 =>
      match tlvDig tl with
      | some (v, r1) =>
        match unprintExpr f r1 with
        | some (val, r2) =>
          match unprintExpr f r2 with
          | some (bd, r3) =>
            some ([tokKw "let", .word v, .pun 0x3D] ++ val ++ [tokKw "in"] ++ bd, r3)
          | none => none
        | none => none
      | none => none
    | 37 | 38 =>
      let qk := if t.toNat == 37 then "forall" else "exists"
      match tlvDig tl with
      | some (v, r1) =>
        match unprintExpr f r1 with
        | some (lo, r2) =>
          match unprintExpr f r2 with
          | some (hi, r3) =>
            match unprintExpr f r3 with
            | some (bd, r4) =>
              some ([tokKw qk, .word v, tokKw "in"] ++ lo ++ [.pun PUN_DOTDOT] ++
                    hi ++ [.pun 0x3A] ++ bd, r4)
            | none => none
          | none => none
        | none => none
      | none => none
    | 39 | 40 =>
      let qk := if t.toNat == 39 then "forall" else "exists"
      match tlvVList tl with
      | some (bs, r1) =>
        match unprintExpr f r1 with
        | some (bd, r2) => some ([tokKw qk] ++ bs ++ [.pun 0x3A] ++ bd, r2)
        | none => none
      | none => none
    | 41 =>
      match unprintTy 64 tl with
      | some (tt, r) => some ([tokKw "new", tokKw "Chan", .op 6] ++ tt ++ [.op 8], r)
      | none => none
    | 44 =>
      match unprintExpr f tl with
      | some (e0, r1) =>
        match exprCsv r1 with
        | some (es, r2) => some ([tokKw "Dist", .pun 0x28] ++ e0 ++ [tokKw "over"] ++ es ++ [.pun 0x29], r2)
        | none => none
      | none => none
    | 45 =>
      match tlvOptDig tl with
      | some (or1, r1) =>
        match tlvDig r1 with
        | some (v, r2) =>
          match unprintExpr f r2 with
          | some (val, r3) =>
            let pre : List WTok := match or1 with | some rn => [.word rn, .pun 0x2C] | none => []
            some ([tokKw "do", .pun 0x28] ++ pre ++ [.word v, .pun 0x3D] ++ val ++ [.pun 0x29], r3)
          | none => none
        | none => none
      | none => none
    | 51 =>
      match tlvDig tl with
      | some (pr, r1) =>
        match unprintExpr f r1 with
        | some (e1, r2) =>
          some ([tokKw "knows", .pun 0x28, .word pr, .pun 0x2C] ++ e1 ++ [.pun 0x29], r2)
        | none => none
      | none => none
    | 55 => some ([tokKw "emp"], tl)
    | 57 =>
      match tlvU64 tl with
      | some (opW, r1) =>
        if opW.toNat > 19 then none
        else
          let opB := UInt8.ofNat opW.toNat
          let (p, ra) := binPrec opB
          let lp := if p == 5 || ra then p + 1 else p
          let rp := if ra then p else p + 1
          match child lp r1 with
          | some (lt, r2) =>
            match child rp r2 with
            | some (rt, r3) => some (lt ++ [.op opB] ++ rt, r3)
            | none => none
          | none => none
      | none => none
    | k =>
      match builtinExprTag k with
      | some (nm, 1) =>
        match unprintExpr f tl with
        | some (a0, r) => some ([tokKw nm, .pun 0x28] ++ a0 ++ [.pun 0x29], r)
        | none => none
      | some (nm, 2) =>
        match unprintExpr f tl with
        | some (a0, r1) =>
          match unprintExpr f r1 with
          | some (a1, r2) =>
            some ([tokKw nm, .pun 0x28] ++ a0 ++ [.pun 0x2C] ++ a1 ++ [.pun 0x29], r2)
          | none => none
        | none => none
      | _ => none
  | _, [] => none

def tlvExpr : TlvM (List WTok) := unprintExpr 64

def tlvKwExprs (k : String) : TlvM (List WTok) :=
  tlvRep (fun ws => match tlvExpr ws with | some (ts, r) => some (tokKw k :: ts, r) | none => none)

def unprintLVal (ws : List Word) : Option (List WTok × List Word) :=
  match ws with
  | 0#64 :: tl =>
    match tlvDig tl with | some (d, r) => some ([.word d], r) | none => none
  | 1#64 :: tl =>
    match tlvDig tl with
    | some (d, r1) =>
      match tlvExpr r1 with
      | some (ix, r2) => some ([.word d, .pun 0x5B] ++ ix ++ [.pun 0x5D], r2)
      | none => none
    | none => none
  | 2#64 :: tl =>
    match tlvDig tl with
    | some (d, r1) =>
      match tlvU64 r1 with
      | some (cnt, r2) =>
        if cnt == 0#64 || cnt.toNat > r2.length then none
        else
          let rec go (idx rem : Nat) (cur : List Word) (accRev : List WTok) :
              Option (List WTok × List Word) :=
            match rem with
            | 0 => some (accRev.reverse, cur)
            | m + 1 =>
              match cur with
              | 0#64 :: rt =>
                match tlvDig rt with
                | some (fld, rt2) => go (idx + 1) m rt2 (.word fld :: .pun 0x2E :: accRev)
                | none => none
              | 1#64 :: rt =>
                if cnt == 1#64 && idx == 0 then none
                else match tlvExpr rt with
                  | some (ix, rt2) => go (idx + 1) m rt2 (.pun 0x5D :: ix.reverseAux (.pun 0x5B :: accRev))
                  | none => none
              | _ => none
          go 0 cnt.toNat r2 [.word d]
      | none => none
    | none => none
  | _ => none

def unprintHStmts (fuel : Nat) (braces : Bool) (ws : List Word) : Option (List WTok × List Word) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    let oneStmt : TlvM (List WTok) := fun cur =>
      match cur with
      | t :: tl =>
        match t.toNat with
        | 0 => match tlvExpr tl with | some (e, r) => some (tokKw "require" :: e, r) | none => none
        | 1 => match tlvExpr tl with | some (e, r) => some (tokKw "ensure" :: e, r) | none => none
        | 2 =>
          match tlvDig tl with
          | some (d, r1) =>
            match tlvExpr r1 with
            | some (e, r2) => some ([tokKw "let", .word d, .pun 0x3D] ++ e, r2)
            | none => none
          | none => none
        | 3 =>
          match tlvDig tl with
          | some (v, r1) =>
            match tlvExpr r1 with
            | some (lo, r2) =>
              match tlvExpr r2 with
              | some (hi, r3) =>
                match tlvExpr r3 with
                | some (pr, r4) =>
                  match tlvU64 r4 with
                  | some (tk, r5) =>
                    match tk.toNat with
                    | 0 => some ([tokKw "pick", .word v, tokKw "in"] ++ lo ++ [.pun PUN_DOTDOT] ++
                                 hi ++ [tokKw "where"] ++ pr ++ [tokKw "tie", tokKw "any"], r5)
                    | 1 => some ([tokKw "pick", .word v, tokKw "in"] ++ lo ++ [.pun PUN_DOTDOT] ++
                                 hi ++ [tokKw "where"] ++ pr ++ [tokKw "tie", tokKw "smallest"], r5)
                    | 2 => some ([tokKw "pick", .word v, tokKw "in"] ++ lo ++ [.pun PUN_DOTDOT] ++
                                 hi ++ [tokKw "where"] ++ pr ++ [tokKw "tie", tokKw "largest"], r5)
                    | _ => none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | 4 =>
          match tlvExpr tl with
          | some (e, r1) =>
            match tlvOptDig r1 with
            | some (od, r2) =>
              match tlvBool r2 with
              | some (hasW, r3) =>
                let toT := match od with | some d => [tokKw "to", .word d] | none => []
                if hasW then
                  match tlvExpr r3 with
                  | some (we, r4) => some ([tokKw "declassify"] ++ e ++ toT ++ [tokKw "when"] ++ we, r4)
                  | none => none
                else some ([tokKw "declassify"] ++ e ++ toT, r3)
              | none => none
            | none => none
          | none => none
        | 5 => some ([tokKw "persist_barrier"], tl)
        | 6 =>
          match unprintLVal tl with
          | some (lv, r1) =>
            match tlvExpr r1 with
            | some (e, r2) => some ([tokKw "next"] ++ lv ++ [.pun 0x3D] ++ e, r2)
            | none => none
          | none => none
        | 7 =>
          match tlvDig tl with
          | some (pt, r1) =>
            match tlvSep (.pun 0x2C) tlvExpr r1 with
            | some (args, r2) => some ([tokKw "emit", .word pt, .pun 0x28] ++ args ++ [.pun 0x29], r2)
            | none => none
          | none => none
        | 8 =>
          match tlvExpr tl with
          | some (cond, r1) =>
            match unprintHStmts f true r1 with
            | some (th, r2) =>
              match tlvBool r2 with
              | some (false, r3) => some ([tokKw "if"] ++ cond ++ th, r3)
              | some (true, r3) =>
                match unprintHStmts f true r3 with
                | some (el, r4) => some ([tokKw "if"] ++ cond ++ th ++ [tokKw "else"] ++ el, r4)
                | none => none
              | none => none
            | none => none
          | none => none
        | 9 =>
          match tlvExpr tl with
          | some (e, r) => some ([tokKw "reply", tokKw "ok", .pun 0x28] ++ e ++ [.pun 0x29], r)
          | none => none
        | 10 => some ([tokKw "reply", tokKw "reject"], tl)
        | _ => none
      | [] => none
    match tlvRep oneStmt ws with
    | some (ts, r) =>
      if braces then some ([.pun 0x7B] ++ ts ++ [.pun 0x7D], r)
      else some (ts, r)
    | none => none

/-- Helper TLV item-component unprinters. -/
def tlvUseVocab (ws : List Word) : Option (List WTok × List Word) :=
  match tlvDig ws with
  | some (d, r1) =>
    match tlvOptDig r1 with
    | some (none, r2) => some ([tokKw "use", tokKw "vocab", .word d], r2)
    | some (some al, r2) => some ([tokKw "use", tokKw "vocab", .word d, tokKw "as", .word al], r2)
    | none => none
  | none => none

def tlvParam (ws : List Word) : Option (List WTok × List Word) :=
  match tlvVDecl ws with
  | some (vd, r1) =>
    match tlvExpr r1 with
    | some (e, r2) => some ([tokKw "param"] ++ vd ++ [.pun 0x3D] ++ e, r2)
    | none => none
  | none => none

def tlvStruct (ws : List Word) : Option (List WTok × List Word) :=
  match tlvBool ws with
  | some (lin, r1) =>
    match tlvDig r1 with
    | some (nm, r2) =>
      match tlvVList r2 with
      | some (fs, r3) =>
        let pre := if lin then [tokKw "linear"] else []
        some (pre ++ [tokKw "struct", .word nm, .pun 0x7B] ++ fs ++ [.pun 0x7D], r3)
      | none => none
    | none => none
  | none => none

def tlvEnum (ws : List Word) : Option (List WTok × List Word) :=
  let oneVar : TlvM (List WTok) := fun cur =>
    match tlvDig cur with
    | some (vn, r1) =>
      match tlvU64 r1 with
      | some (m, r2) =>
        if m == 0#64 then some ([.word vn], r2)
        else match tlvSep (.pun 0x2C) (unprintTy 64) r1 with
          | some (ts, r3) => some ([.word vn, .pun 0x28] ++ ts ++ [.pun 0x29], r3)
          | none => none
      | none => none
    | none => none
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvSep (.pun 0x2C) oneVar r1 with
    | some (vs, r2) => some ([tokKw "enum", .word nm, .pun 0x7B] ++ vs ++ [.pun 0x7D], r2)
    | none => none
  | none => none

def tlvDef (ws : List Word) : Option (List WTok × List Word) :=
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvVList r1 with
    | some (ps, r2) =>
      match unprintTy 64 r2 with
      | some (rt, r3) =>
        match tlvExpr r3 with
        | some (bd, r4) =>
          some ([tokKw "def", .word nm, .pun 0x28] ++ ps ++ [.pun 0x29, .op 1] ++ rt ++
                [.pun 0x3D] ++ bd, r4)
        | none => none
      | none => none
    | none => none
  | none => none

def tlvInd (ws : List Word) : Option (List WTok × List Word) :=
  let oneCase : TlvM (List WTok) := fun cur =>
    match tlvDig cur with
    | some (cn, r1) =>
      match tlvExpr r1 with
      | some (e, r2) => some ([tokKw "case", .word cn, .pun 0x3A] ++ e, r2)
      | none => none
    | none => none
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvVList r1 with
    | some (ps, r2) =>
      match tlvRep oneCase r2 with
      | some (cs, r3) =>
        some ([tokKw "inductive", .word nm, .pun 0x28] ++ ps ++ [.pun 0x29, .pun 0x7B] ++
              cs ++ [.pun 0x7D], r3)
      | none => none
    | none => none
  | none => none

def tlvEff (ws : List Word) : Option (List WTok × List Word) :=
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvVList r1 with
    | some (ps, r2) => some ([tokKw "effect", .word nm, .pun 0x28] ++ ps ++ [.pun 0x29], r2)
    | none => none
  | none => none

def tlvExtPort (ws : List Word) : Option (List WTok × List Word) :=
  let oneEv : TlvM (List WTok) := fun cur =>
    match tlvDig cur with
    | some (nm, r1) =>
      match tlvVList r1 with
      | some (ps, r2) => some ([tokKw "event", .word nm, .pun 0x28] ++ ps ++ [.pun 0x29], r2)
      | none => none
    | none => none
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvRep tlvEff r1 with
    | some (efs, r2) =>
      match tlvRep oneEv r2 with
      | some (evs, r3) =>
        match tlvKwExprs "assume" r3 with
        | some (ass, r4) =>
          some ([tokKw "extern", tokKw "port", .word nm, .pun 0x7B] ++
                efs ++ evs ++ ass ++ [.pun 0x7D], r4)
        | none => none
      | none => none
    | none => none
  | none => none

def tlvEntropy (ws : List Word) : Option (List WTok × List Word) :=
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvOptBrk r1 with
    | some (ob, r2) => some ([tokKw "entropy", .word nm, .pun 0x3A, tokKw "Entropy"] ++ ob, r2)
    | none => none
  | none => none

def tlvState (ws : List Word) : Option (List WTok × List Word) :=
  match tlvU64 ws with
  | some (dk, r1) =>
    let dkw := if dk == 0#64 then some "durable" else if dk == 1#64 then some "ephemeral" else none
    match dkw with
    | none => none
    | some kw =>
      match tlvVDecl r1 with
      | some (vd, r2) =>
        match tlvBool r2 with
        | some (false, r3) => some ([tokKw "state", tokKw kw] ++ vd, r3)
        | some (true, r3) =>
          match tlvExpr r3 with
          | some (ie, r4) => some ([tokKw "state", tokKw kw] ++ vd ++ [.pun 0x3D] ++ ie, r4)
          | none => none
        | none => none
      | none => none
  | none => none

def tlvHyperBody (ws : List Word) : Option (List WTok × List Word) :=
  match ws with
  | 0#64 :: tl =>
    match tlvDig tl with
    | some (r1, ra) =>
      match tlvDig ra with
      | some (r2, rb) =>
        match tlvExpr rb with
        | some (e, rc) =>
          some ([tokKw "forall", .word r1, .pun 0x2C, .word r2, .pun 0x3A] ++ e, rc)
        | none => none
      | none => none
    | none => none
  | 1#64 :: tl => some ([tokKw "constant_time"], tl)
  | 2#64 :: tl =>
    match tlvRatToks tl with
    | some (rt, r) => some ([tokKw "diff_private", .pun 0x28] ++ rt ++ [.pun 0x29], r)
    | none => none
  | _ => none

def tlvHypers : TlvM (List WTok) :=
  tlvRep (fun ws => match tlvHyperBody ws with | some (ts, r) => some (tokKw "hyper" :: ts, r) | none => none)

def tlvHandler (ws : List Word) : Option (List WTok × List Word) :=
  match tlvDig ws with
  | some (nm, r1) =>
    match tlvVList r1 with
    | some (ps, r2) =>
      match unprintTy 64 r2 with
      | some (okT, r3) =>
        match unprintHStmts 64 true r3 with
        | some (bd, r4) =>
          some ([tokKw "on", .word nm, .pun 0x28] ++ ps ++
                [.pun 0x29, .op 1, tokKw "Result", .op 6] ++ okT ++
                [.pun 0x2C, tokKw "Reject", .op 8] ++ bd, r4)
        | none => none
      | none => none
    | none => none
  | none => none

/-- Sequence a list of token-producing TLV readers cleanly. -/
def tlvSeq (fs : List (TlvM (List WTok))) (ws : List Word) : Option (List WTok × List Word) :=
  let rec go (rem : List (TlvM (List WTok))) (cur : List Word) (accRev : List WTok) :
      Option (List WTok × List Word) :=
    match rem with
    | [] => some (accRev.reverse, cur)
    | f :: ft =>
      match f cur with
      | some (ts, nxt) => go ft nxt (ts.reverseAux accRev)
      | none => none
  go fs ws []

def tlvEmit (ts : List WTok) : TlvM (List WTok) :=
  fun ws => some (ts, ws)

def tlvWordTok : TlvM (List WTok) :=
  fun ws => match tlvDig ws with | some (d, r) => some ([.word d], r) | none => none

def tlvNumTok : TlvM (List WTok) :=
  fun ws => match tlvU64 ws with | some (v, r) => some ([.num v], r) | none => none

def tlvEnumKw (kws : List String) : TlvM (List WTok) :=
  fun ws =>
    match tlvU64 ws with
    | some (k, r) =>
      match kws[k.toNat]? with
      | some s => some ([tokKw s], r)
      | none => none
    | none => none

/-- Unprint a single top-level `BehaviorWire` item (tags `3..8, 100..113`),
    ensuring every word of the item frame is consumed with zero trailing words. -/
def unprintBehItem (itemWs : List Word) : Option (Word × List WTok) :=
  match itemWs with
  | [] => none
  | tag :: tl =>
    let res : Option (List WTok × List Word) :=
      match tag.toNat with
      | 100 =>
        match tlvDig tl with
        | some (d, r1) =>
          match tlvOptDig r1 with
          | some (none, r2) => some ([tokKw "import", .word d], r2)
          | some (some al, r2) => some ([tokKw "import", .word d, tokKw "as", .word al], r2)
          | none => none
        | none => none
      | 101 => tlvUseVocab tl
      | 102 =>
        match tlvU64 tl with
        | some (lv, r) => some ([tokKw "stratified", tokKw "level", .num lv], r)
        | none => none
      | 103 => tlvParam tl
      | 104 => tlvSeq [tlvEmit [tokKw "principal"], tlvWordTok, tlvOptBrk] tl
      | 105 =>
        let vitem : TlvM (List WTok) := fun cur =>
          match cur with
          | vt :: r =>
            match vt.toNat with
            | 0 => tlvUseVocab r
            | 1 => tlvParam r
            | 2 => tlvStruct r
            | 3 => tlvEnum r
            | 4 => tlvDef r
            | 5 => tlvInd r
            | 6 => tlvExtPort r
            | 7 => match tlvExpr r with | some (e, r2) => some (tokKw "assume" :: e, r2) | none => none
            | 8 => match tlvExpr r with | some (e, r2) => some (tokKw "invariant" :: e, r2) | none => none
            | _ => none
          | [] => none
        tlvSeq [tlvEmit [tokKw "vocab"], tlvWordTok, tlvEmit [.pun 0x7B],
                tlvRep vitem, tlvEmit [.pun 0x7D]] tl
      | 106 => tlvExtPort tl
      | 107 => tlvStruct tl
      | 108 => tlvEnum tl
      | 109 => tlvDef tl
      | 110 => tlvInd tl
      | 112 =>
        tlvSeq [tlvEmit [tokKw "hyperproperty"], tlvWordTok, tlvEmit [tokKw "on"],
                tlvWordTok, tlvEmit [.pun 0x7B], tlvHyperBody, tlvEmit [.pun 0x7D]] tl
      | 113 =>
        let dentry : TlvM (List WTok) := fun cur =>
          tlvSeq [tlvEnumKw ["core", "default"], tlvWordTok, tlvEmit [.pun 0x3D],
                  fun w => match tlvBool w with
                    | some (b, r) => some ([tokKw (if b then "true" else "false")], r)
                    | none => none] cur
        tlvSeq [tlvEmit [tokKw "defaults"], tlvWordTok, tlvEmit [.pun 0x7B],
                tlvRep dentry, tlvEmit [.pun 0x7D]] tl
      | 3 =>
        tlvSeq
          [ tlvEmit [tokKw "spec"], tlvWordTok, tlvEmit [.pun 0x7B],
            tlvRep tlvUseVocab, tlvRep tlvParam,
            tlvRep (tlvSeq [tlvEmit [tokKw "input"], tlvVDecl]),
            tlvRep tlvEntropy,
            tlvRep (tlvSeq [tlvEmit [tokKw "output"], tlvVDecl]),
            tlvKwExprs "require", tlvKwExprs "ensure", tlvHypers,
            tlvEmit [tokKw "tie"], tlvEnumKw ["any", "smallest_index", "largest_index"],
            tlvEmit [.pun 0x7D] ] tl
      | 4 =>
        let odeR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "ode"], tlvWordTok, tlvEmit [.op 4], tlvExpr]
        let recR : TlvM (List WTok) := fun cur =>
          match tlvU64 cur with
          | some (st, r1) =>
            match tlvOptDig r1 with
            | some (none, r2) => some ([tokKw "recover", .num st], r2)
            | some (some v, r2) => some ([tokKw "recover", .num st, tokKw "via", .word v], r2)
            | none => none
          | none => none
        tlvSeq
          [ tlvEmit [tokKw "machine"], tlvWordTok, tlvEmit [.pun 0x7B],
            tlvRep tlvUseVocab, tlvRep tlvParam, tlvRep tlvState, tlvRep tlvEntropy,
            tlvRep tlvEff, tlvRep tlvExtPort, tlvKwExprs "assume",
            tlvRep odeR, tlvRep recR, tlvKwExprs "invariant", tlvHypers,
            tlvRep tlvHandler, tlvEmit [.pun 0x7D] ] tl
      | 5 =>
        let chunkStmt : TlvM (List WTok) := fun cur =>
          match cur with
          | ct :: r =>
            match ct.toNat with
            | 0 => tlvSeq [tlvEmit [tokKw "require"], tlvExpr] r
            | 1 => tlvSeq [tlvEmit [tokKw "let"], tlvWordTok, tlvEmit [.pun 0x3D], tlvExpr] r
            | 2 => tlvSeq [tlvEmit [tokKw "next"], unprintLVal, tlvEmit [.pun 0x3D], tlvExpr] r
            | 3 => tlvSeq [tlvEmit [tokKw "ensure"], tlvExpr] r
            | 4 => tlvSeq [tlvEmit [tokKw "emit"], tlvWordTok, tlvEmit [.pun 0x28],
                           tlvSep (.pun 0x2C) tlvExpr, tlvEmit [.pun 0x29]] r
            | 5 => tlvSeq [tlvEmit [tokKw "reply"], tlvExpr] r
            | _ => none
          | [] => none
        let optChunk : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (false, r) => some ([], r)
          | some (true, r) =>
            tlvSeq [tlvEmit [tokKw "on", tokKw "chunk", .pun 0x7B],
                    tlvRep chunkStmt, tlvEmit [.pun 0x7D]] r
          | none => none
        let prodR : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (b, r) => some ([tokKw "productive", .num (if b then 1#64 else 0#64)], r)
          | none => none
        tlvSeq
          [ tlvEmit [tokKw "stream"], tlvWordTok, tlvEmit [.pun 0x7B],
            tlvRep tlvUseVocab, tlvRep tlvParam, tlvRep tlvState,
            tlvRep (tlvSeq [tlvEmit [tokKw "input"], tlvVDecl]),
            tlvRep tlvEntropy,
            tlvRep (tlvSeq [tlvEmit [tokKw "output"], tlvVDecl]),
            tlvKwExprs "invariant", tlvKwExprs "require", tlvKwExprs "ensure",
            optChunk, prodR, tlvHypers, tlvEmit [.pun 0x7D] ] tl
      | 6 =>
        tlvSeq
          [ tlvEmit [tokKw "relate"], tlvWordTok, tlvEmit [.pun 0x28],
            tlvVDecl, tlvEmit [.pun 0x2C], tlvVDecl, tlvEmit [.pun 0x29, .pun 0x7B],
            tlvRep tlvUseVocab, tlvRep tlvParam,
            tlvKwExprs "require", tlvKwExprs "ensure",
            tlvRep (tlvSeq [tlvEmit [tokKw "roundtrip"], tlvWordTok, tlvEmit [.pun 0x3A], tlvExpr]),
            tlvHypers, tlvEmit [.pun 0x7D] ] tl
      | 111 =>
        let stepR : TlvM (List WTok) :=
          tlvSeq
            [ tlvEmit [tokKw "step"], tlvWordTok, tlvEmit [tokKw "from"], tlvWordTok,
              tlvEmit [tokKw "to"], tlvWList (.pun 0x2C),
              tlvEmit [.pun 0x28], tlvVList, tlvEmit [.pun 0x29, .op 1, tokKw "Result", .op 6],
              unprintTy 64, tlvEmit [.pun 0x2C, tokKw "Reject", .op 8, .pun 0x7B],
              tlvKwExprs "when", unprintHStmts 64 false, tlvEmit [.pun 0x7D] ]
        tlvSeq
          [ tlvEmit [tokKw "protocol"], tlvWordTok, tlvEmit [.pun 0x7B],
            tlvRep tlvUseVocab, tlvRep tlvParam,
            tlvRep (tlvSeq [tlvEmit [tokKw "role"], tlvWordTok]),
            tlvRep tlvState, tlvRep tlvEff, tlvKwExprs "invariant", tlvHypers,
            tlvRep stepR, tlvEmit [.pun 0x7D] ] tl
      | 8 =>
        let popR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "population"], tlvWordTok, tlvEmit [.pun 0x3A, tokKw "Bag", .op 6],
                  tlvWordTok, tlvEmit [.op 8], tlvOptBrk]
        let ruleR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "rule"], tlvWordTok, tlvEmit [.pun 0x3A],
                  tlvWList (.op 15), tlvEmit [.op 1], tlvWList (.op 15),
                  tlvEmit [tokKw "rate"], tlvRatToks]
        tlvSeq
          [ tlvEmit [tokKw "crn"], tlvWordTok, tlvEmit [.pun 0x7B],
            tlvRep tlvUseVocab, tlvRep tlvParam, tlvRep tlvEnum,
            tlvRep popR, tlvRep tlvState, tlvRep ruleR,
            tlvKwExprs "invariant", tlvKwExprs "ensure", tlvRep tlvHandler,
            tlvEmit [.pun 0x7D] ] tl
      | 7 =>
        let optAsync : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (b, r) => some (if b then [tokKw "async"] else [], r)
          | none => none
        let useComp : TlvM (List WTok) := fun cur =>
          match tlvDig cur with
          | some (al, r1) =>
            match tlvDig r1 with
            | some (bid, r2) => some ([tokKw "use", .word al, .child al bid], r2)
            | none => none
          | none => none
        let chanR : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (ac, r1) =>
            let acT := if ac then [tokKw "async"] else []
            tlvSeq [tlvEmit [tokKw "channel"], tlvWordTok, tlvEmit (.pun 0x3A :: acT ++ [tokKw "Chan", .op 6]),
                    unprintTy 64, tlvEmit [.op 8],
                    tlvRep (tlvEnumKw ["lossy", "duplicating", "reordering", "reliable"])] r1
          | none => none
        let newChanR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "new"], tlvWordTok, tlvEmit [.pun 0x3A, tokKw "Chan", .op 6],
                  unprintTy 64, tlvEmit [.op 8]]
        let spawnR : TlvM (List WTok) := fun cur =>
          match tlvDig cur with
          | some (al, r1) =>
            match tlvDig r1 with
            | some (mn, r2) =>
              match tlvOptDig r2 with
              | some (some bid, r3) =>
                match tlvSep (.pun 0x2C) tlvExpr r3 with
                | some (args, r4) =>
                  some ([tokKw "spawn", .word al, .pun 0x3A, .word mn, .pun 0x28] ++
                        args ++ [.pun 0x29, .child al bid], r4)
                | none => none
              | _ => none
            | none => none
          | none => none
        let optFm : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (false, r) => some ([], r)
          | some (true, r) =>
            tlvSeq [tlvEmit [tokKw "fault_model"],
                    tlvEnumKw ["crash_stop", "crash_recovery", "byzantine"]] r
          | none => none
        let optNm : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (false, r) => some ([], r)
          | some (true, r) =>
            tlvSeq [tlvEmit [tokKw "network_model"],
                    tlvEnumKw ["synchronous", "partial_synchrony", "asynchronous"]] r
          | none => none
        let atMostR : TlvM (List WTok) := fun cur =>
          match tlvU64 cur with
          | some (f0, r1) =>
            match tlvU64 r1 with
            | some (t0, r2) =>
              match tlvOptDig r2 with
              | some (none, r3) => some ([tokKw "at_most", .num f0, tokKw "of", .num t0], r3)
              | some (some am, r3) =>
                some ([tokKw "at_most", .num f0, tokKw "of", .num t0, tokKw "among", .word am], r3)
              | none => none
            | none => none
          | none => none
        let routeR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "route"], tlvWordTok, tlvEmit [.pun 0x2E], tlvWordTok,
                  tlvEmit [.pun 0x28], tlvWList (.pun 0x2C), tlvEmit [.pun 0x29, .op 1],
                  tlvWordTok, tlvEmit [.pun 0x2E], tlvWordTok,
                  tlvEmit [.pun 0x28], tlvWList (.pun 0x2C), tlvEmit [.pun 0x29]]
        let expHandR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "expose", tokKw "on"], tlvWordTok, tlvEmit [.pun 0x28],
                  tlvVList, tlvEmit [.pun 0x29, .op 1], tlvWordTok, tlvEmit [.pun 0x2E],
                  tlvWordTok, tlvEmit [.pun 0x28], tlvWList (.pun 0x2C), tlvEmit [.pun 0x29]]
        let expEffR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "expose", tokKw "effect"], tlvWordTok, tlvEmit [.pun 0x2E],
                  tlvWordTok, tlvEmit [tokKw "as"], tlvWordTok]
        let utilR : TlvM (List WTok) :=
          tlvSeq [tlvEmit [tokKw "utility"], tlvWordTok, tlvEmit [.pun 0x28],
                  tlvVList, tlvEmit [.pun 0x29, .pun 0x3D], tlvExpr]
        let compEnsR : TlvM (List WTok) := fun cur =>
          match cur with
          | 0#64 :: r =>
            tlvSeq [tlvEmit [tokKw "ensure", tokKw "incentive_compatible", .pun 0x28],
                    tlvWordTok, tlvEmit [.pun 0x29]] r
          | 1#64 :: r => some ([tokKw "ensure", tokKw "nash_equilibrium"], r)
          | 2#64 :: r =>
            tlvSeq [tlvEmit [tokKw "ensure", tokKw "accountable", .pun 0x28],
                    tlvWordTok, tlvEmit [.pun 0x2C], tlvExpr, tlvEmit [.pun 0x29]] r
          | 3#64 :: r => tlvSeq [tlvEmit [tokKw "ensure"], tlvExpr] r
          | _ => none
        let optHops : TlvM (List WTok) := fun cur =>
          match tlvBool cur with
          | some (false, r) => some ([], r)
          | some (true, r) => tlvSeq [tlvEmit [tokKw "max_hops"], tlvNumTok] r
          | none => none
        tlvSeq
          [ optAsync, tlvEmit [tokKw "compose"], tlvWordTok, tlvEmit [.pun 0x7B],
            tlvRep tlvUseVocab, tlvRep useComp,
            tlvRep (tlvSeq [tlvEmit [tokKw "principal"], tlvWordTok, tlvOptBrk]),
            tlvRep chanR, tlvRep newChanR, tlvRep spawnR,
            optFm, optNm, tlvRep atMostR, tlvRep routeR, tlvRep expHandR,
            tlvRep expEffR, tlvRep utilR, tlvRep compEnsR,
            tlvRep (tlvSeq [tlvEmit [tokKw "refines"], tlvWordTok]),
            tlvKwExprs "invariant", tlvHypers, optHops, tlvEmit [.pun 0x7D] ] tl
      | _ => none
    match res with
    | some (toks, []) => some (tag, toks)
    | _ => none

/-- Decode `Budget5` enforcing canonical unsigned rational `(ln, ld)`. -/
def tlvBudget5 : TlvM Budget5
  | ln :: ld :: lm :: qm :: cv :: tl =>
    if isCanonURat ln ld then some ({ ln, ld, lm, qm, cv }, tl)
    else none
  | _ => none

def tlvBDim (ws : List Word) : Option ((Bool × Digest) × List Word) :=
  match ws with
  | 0#64 :: tl => match tlvDig tl with | some (d, r) => some ((true, d), r) | none => none
  | 1#64 :: tl => match tlvDig tl with | some (d, r) => some ((false, d), r) | none => none
  | _ => none

def emitBDim (isLen : Bool) (d : Digest) : List WTok :=
  if isLen then [tokKw "len", .pun 0x28, .word d, .pun 0x29] else [.word d]

/-- Unprint canonical `BTerm` list enforcing reduced rationals and canonical tags `0..7`. -/
def tlvBTerms : TlvM (List WTok) :=
  tlvSep (.op 15) (fun cur =>
    match cur with
    | t :: tl =>
      match t.toNat with
      | 0 =>
        match tl with
        | n :: d :: r =>
          if !isCanonURat n d then none
          else match tlvDig r with
            | some (a, r2) => some ([.num n, .op 18, .num d, .op 17] ++ emitBDim true a, r2)
            | none => none
        | _ => none
      | 1 =>
        match tlvU64 tl with
        | some (c, r1) =>
          match tlvDig r1 with
          | some (a, r2) =>
            match tlvDig r2 with
            | some (b, r3) =>
              some ([.num c, .op 17] ++ emitBDim true a ++ [.op 17] ++ emitBDim true b, r3)
            | none => none
          | none => none
        | none => none
      | 2 =>
        match tlvU64 tl with
        | some (c, r1) =>
          match tlvDig r1 with
          | some (a, r2) =>
            some ([.num c, .op 17, tokKw "log2", .pun 0x28] ++ emitBDim true a ++ [.pun 0x29], r2)
          | none => none
        | none => none
      | 3 => match tlvU64 tl with | some (c, r) => some ([.num c], r) | none => none
      | 4 =>
        match tl with
        | n :: d :: r =>
          if !isCanonURat n d then none
          else match tlvBDim r with
            | some ((il, dm), r2) =>
              if il then none
              else some ([.num n, .op 18, .num d, .op 17] ++ emitBDim false dm, r2)
            | none => none
        | _ => none
      | 5 =>
        match tlvU64 tl with
        | some (c, r1) =>
          match tlvBDim r1 with
          | some ((i1, d1), r2) =>
            match tlvBDim r2 with
            | some ((i2, d2), r3) =>
              if i1 && i2 then none
              else some ([.num c, .op 17] ++ emitBDim i1 d1 ++ [.op 17] ++ emitBDim i2 d2, r3)
            | none => none
          | none => none
        | none => none
      | 6 =>
        match tlvU64 tl with
        | some (c, r1) =>
          match tlvBDim r1 with
          | some ((il, dm), r2) =>
            if il then none
            else some ([.num c, .op 17, tokKw "log2", .pun 0x28] ++ emitBDim false dm ++ [.pun 0x29], r2)
          | none => none
        | none => none
      | 7 =>
        match tl with
        | n :: d :: r =>
          if !isCanonURat n d then none
          else match tlvBDim r with
            | some ((i1, d1), r2) =>
              match tlvBDim r2 with
              | some ((i2, d2), r3) =>
                some ([.num n, .op 18, .num d, .op 17] ++ emitBDim i1 d1 ++
                      [.op 17, tokKw "log2", .pun 0x28] ++ emitBDim i2 d2 ++ [.pun 0x29], r3)
              | none => none
            | none => none
        | _ => none
      | _ => none
    | [] => none)

def tlvTargetName (ws : List Word) : Option (Digest × List Word) :=
  match ws with
  | 0#64 :: idx :: tl =>
    match canonTargetDigests[idx.toNat]? with
    | some d => some (d, tl)
    | none => none
  | 1#64 :: tl =>
    match tlvDig tl with
    | some (d, r) => if canonTargetDigests.contains d then none else some (d, r)
    | none => none
  | _ => none

def tlvTargetOpts (leadComma : Bool) (ws : List Word) : Option ((Bool × List WTok) × List Word) :=
  let oneOpt : TlvM (List WTok) := fun cur =>
    match tlvDig cur with
    | some (k, r1) =>
      match r1 with
      | vt :: r2 =>
        match vt.toNat with
        | 0 => match tlvDig r2 with | some (s, r3) => some ([.word k, .pun 0x3D, .str s], r3) | none => none
        | 1 => match tlvBool r2 with
          | some (b, r3) => some ([.word k, .pun 0x3D, tokKw (if b then "true" else "false")], r3)
          | none => none
        | 2 => match tlvDig r2 with | some (idD, r3) => some ([.word k, .pun 0x3D, tokKw "id", .word idD], r3) | none => none
        | 3 => match tlvU64 r2 with | some (v, r3) => some ([.word k, .pun 0x3D, tokKw "ns", .num v], r3) | none => none
        | 4 => match tlvU64 r2 with | some (v, r3) => some ([.word k, .pun 0x3D, tokKw "B", .num v], r3) | none => none
        | 5 => match tlvU64 r2 with | some (v, r3) => some ([.word k, .pun 0x3D, tokKw "i64", .num v], r3) | none => none
        | _ => none
      | [] => none
    | none => none
  match tlvU64 ws with
  | some (cnt, r) =>
    if cnt == 0#64 then some ((false, []), r)
    else match tlvSep (.pun 0x2C) oneOpt ws with
      | some (ts, r2) =>
        let out := if leadComma then .pun 0x2C :: ts else ts
        some ((true, out), r2)
      | none => none
  | none => none

/-- Unprint a single `DeploySpec` clause (tags `1..15`) enforcing strict canonicality. -/
def unprintDeployClause (ws : List Word) : Option (List WTok × List Word) :=
  match ws with
  | [] => none
  | t :: tl =>
    match t.toNat with
    | 15 => tlvSeq [tlvEmit [tokKw "budget", tokKw "steps", .op 7], tlvBTerms] tl
    | 1  => tlvSeq [tlvEmit [tokKw "budget", tokKw "effects", .op 7], tlvNumTok] tl
    | 2  => tlvSeq [tlvEmit [tokKw "budget", tokKw "expected_steps", .op 7], tlvBTerms] tl
    | 3  => tlvSeq [tlvEmit [tokKw "budget", tokKw "queries", .op 7], tlvNumTok] tl
    | 4  => tlvSeq [tlvEmit [tokKw "budget", tokKw "len", .pun 0x28], tlvWordTok,
                    tlvEmit [.pun 0x29, .op 7], tlvNumTok] tl
    | 12 => tlvSeq [tlvEmit [tokKw "budget", tokKw "erased_bits", .op 7], tlvNumTok] tl
    | 14 =>
      match tlvU64 tl with
      | some (dt, r1) =>
        let dirRes : Option (Digest × List Word) :=
          if dt.toNat < 4 then
            match canonDirDigests[dt.toNat]? with | some d => some (d, r1) | none => none
          else if dt == 4#64 then
            match tlvDig r1 with
            | some (d, r2) => if canonDirDigests.contains d then none else some (d, r2)
            | none => none
          else none
        match dirRes with
        | some (d, r2) =>
          tlvSeq [tlvEmit [tokKw "budget", .word d, .pun 0x2E, tokKw "steps", .op 7], tlvBTerms] r2
        | none => none
      | none => none
    | 5 =>
      match tlvTargetName tl with
      | some (tn, r1) =>
        match tlvTargetOpts true r1 with
        | some ((_, ot), r2) =>
          some ([tokKw "target", .pun 0x28, .word tn] ++ ot ++ [.pun 0x29], r2)
        | none => none
      | none => none
    | 6 =>
      match tl with
      | k :: n :: r1 =>
        let kn := k.toNat
        let nn := n.toNat
        if kn > 2 || (kn != 2 && nn != 1) || (kn == 2 && nn == 0) || nn > r1.length then none
        else
          let rec readObjs (rem : Nat) (first : Bool) (cur : List Word) (accRev : List WTok) :
              Option (List WTok × List Word) :=
            match rem with
            | 0 => some (accRev.reverse, cur)
            | m + 1 =>
              match tlvBool cur with
              | some (mx, ra) =>
                if kn != 2 && mx != (kn == 1) then none
                else match tlvDig ra with
                  | some (obj, rb) =>
                    let acc1 := if kn == 2 && !first then .pun 0x2C :: accRev else accRev
                    let dirKw := tokKw (if mx then "maximize" else "minimize")
                    readObjs m false rb (.word obj :: dirKw :: acc1)
                  | none => none
              | none => none
          match readObjs nn true r1 [] with
          | some (objs, r2) =>
            if kn == 2 then
              some ([tokKw "optimize", tokKw "pareto", .pun 0x28] ++ objs ++ [.pun 0x29], r2)
            else some (tokKw "optimize" :: objs, r2)
          | none => none
      | _ => none
    | 7 =>
      let optDs : TlvM (List WTok) := fun cur =>
        match tlvOptDig cur with
        | some (none, r) => some ([], r)
        | some (some d, r) => some ([tokKw "dataset", .str d], r)
        | none => none
      let optMs : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) => tlvSeq [tlvEmit [tokKw "min_samples"], tlvNumTok] r
        | none => none
      let optCf : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) => tlvSeq [tlvEmit [tokKw "confidence"], tlvRatToks] r
        | none => none
      let metR : TlvM (List WTok) :=
        tlvSeq [tlvEmit [tokKw "metric"], tlvWordTok, tlvEmit [.pun 0x3D], tlvExpr]
      tlvSeq [tlvEmit [tokKw "critic"], tlvWordTok, tlvEmit [.pun 0x7B],
              optDs, optMs, optCf, tlvRep metR, tlvEmit [.pun 0x7D]] tl
    | 8 =>
      match tlvDig tl with
      | some (m, r1) =>
        match tlvU64 r1 with
        | some (co, r2) =>
          if co.toNat > 5 then none
          else
            let mvR : TlvM (List WTok) := fun cur =>
              match cur with
              | 0#64 :: ra => tlvSeq [tlvEmit [tokKw "ns"], tlvNumTok] ra
              | 1#64 :: ra => tlvSeq [tlvEmit [tokKw "B"], tlvNumTok] ra
              | 2#64 :: ra => tlvSeq [tlvEmit [tokKw "rat"], tlvRatToks] ra
              | _ => none
            let optCf : TlvM (List WTok) := fun cur =>
              match tlvBool cur with
              | some (false, r) => some ([], r)
              | some (true, r) => tlvSeq [tlvEmit [tokKw "confidence"], tlvRatToks] r
              | none => none
            let optUn : TlvM (List WTok) := fun cur =>
              match tlvOptDig cur with
              | some (none, r) => some ([], r)
              | some (some u, r) => some ([tokKw "under", .word u], r)
              | none => none
            tlvSeq [tlvEmit [tokKw "require", .word m, .op (UInt8.ofNat (co.toNat + 4))],
                    mvR, optCf, optUn] r2
        | none => none
      | none => none
    | 9 =>
      let optU (k : String) : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) => tlvSeq [tlvEmit [tokKw k], tlvNumTok] r
        | none => none
      let optRep : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) =>
          match tlvU64 r with
          | some (rt, r2) =>
            if rt.toNat < 4 then
              match canonReplayDigests[rt.toNat]? with
              | some d => some ([tokKw "replays", .word d], r2)
              | none => none
            else if rt == 4#64 then
              match tlvDig r2 with
              | some (d, r3) =>
                if canonReplayDigests.contains d then none
                else some ([tokKw "replays", .word d], r3)
              | none => none
            else none
          | none => none
        | none => none
      let optSnk : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) =>
          match tlvU64 r with
          | some (st, r2) =>
            if st.toNat < 3 then
              match canonSinkDigests[st.toNat]? with
              | some d => some ([tokKw "sink", .word d], r2)
              | none => none
            else if st == 3#64 then
              match tlvDig r2 with
              | some (d, r3) =>
                if canonSinkDigests.contains d then none
                else some ([tokKw "sink", .word d], r3)
              | none => none
            else none
          | none => none
        | none => none
      let optEp : TlvM (List WTok) := fun cur =>
        match tlvOptDig cur with
        | some (none, r) => some ([], r)
        | some (some e, r) => some ([tokKw "endpoint", .str e], r)
        | none => none
      tlvSeq [tlvEmit [tokKw "telemetry", .pun 0x7B],
              optU "retention", optU "max_size", optRep, optSnk, optEp,
              tlvEmit [.pun 0x7D]] tl
    | 10 =>
      tlvRep (tlvSeq [tlvEnumKw ["within", "jitter"], tlvNumTok]) tl
    | 11 =>
      let optU (k : String) : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) => tlvSeq [tlvEmit [tokKw k], tlvNumTok] r
        | none => none
      let optBlk (k : String) (elem : TlvM (List WTok)) : TlvM (List WTok) := fun cur =>
        match tlvU64 cur with
        | some (0#64, r) => some ([], r)
        | some (_, _) =>
          tlvSeq [tlvEmit [tokKw k, .pun 0x7B], tlvRep elem, tlvEmit [.pun 0x7D]] cur
        | none => none
      let repElem : TlvM (List WTok) :=
        tlvSeq [tlvWordTok, tlvEmit [.pun 0x3A], tlvNumTok]
      let optFd : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) =>
          match tlvDig r with
          | some (d, r2) =>
            match tlvTargetOpts false r2 with
            | some ((hasO, ot), r3) =>
              let oToks := if hasO then [.pun 0x28] ++ ot ++ [.pun 0x29] else []
              some ([tokKw "failure_domains", .word d] ++ oToks, r3)
            | none => none
          | none => none
        | none => none
      let plElem : TlvM (List WTok) := fun cur =>
        match tlvDig cur with
        | some (r0, r1) =>
          match tlvTargetName r1 with
          | some (tn, r2) =>
            match tlvTargetOpts true r2 with
            | some ((_, ot), r3) =>
              some ([.word r0, .op 1, tokKw "target", .pun 0x28, .word tn] ++ ot ++ [.pun 0x29], r3)
            | none => none
          | none => none
        | none => none
      let trElem : TlvM (List WTok) := fun cur =>
        match tlvDig cur with
        | some (a, r1) =>
          match tlvDig r1 with
          | some (b, r2) =>
            match tlvTargetOpts false r2 with
            | some ((hasO, ot), r3) =>
              let oToks := if hasO then [.pun 0x28] ++ ot ++ [.pun 0x29] else []
              some ([.word a, .op 1, .word b] ++ oToks, r3)
            | none => none
          | none => none
        | none => none
      let optCoord : TlvM (List WTok) := fun cur =>
        match tlvBool cur with
        | some (false, r) => some ([], r)
        | some (true, r) => tlvSeq [tlvEmit [tokKw "coord"], tlvNumTok, tlvNumTok] r
        | none => none
      tlvSeq [tlvEmit [tokKw "topology", .pun 0x7B],
              optU "nodes", optBlk "replicas" repElem, optFd,
              optBlk "placement" plElem, optBlk "transport" trElem,
              optCoord, optU "neighborhood", optU "max_wire_length",
              tlvEmit [.pun 0x7D]] tl
    | _ => none

/-- Use the same envelope decoder as the constitutional behavior spec.
    Keep the header available for source correspondence checks. -/
structure DecodedBeh where
  header : ExtendedSpec.DecodedBehaviorTlv
  items : List (Word × List WTok)
  deriving DecidableEq, Repr

def DecodedBeh.kind (b : DecodedBeh) : Word := b.header.specKindTag

def unprintBehWire (behBytes : List UInt8) : Option DecodedBeh := do
  let header ← ExtendedSpec.decodeBehaviorTlv behBytes
  let items ← header.items.mapM fun frame => unprintBehItem frame.words
  return { header, items }

/-- Decoded `DeployWire` structure produced by `unprintDepWire`. -/
structure DecodedDep where
  pbud    : Budget5
  peff    : Word
  sw5     : Option Budget5
  streams : List (Digest × List WTok)
  cbuds   : List (Budget5 × Word)
  inls    : List (Digest × List WTok)
  deps    : List (List WTok)
  deriving DecidableEq, BEq, Repr

/-- Unprint a complete `DeployWire` TLV byte buffer with exact framing checks. -/
def unprintDepWire (kind : Word) (depBytes : List UInt8) : Option DecodedDep :=
  match bytesToWordsLE depBytes with
  | none => none
  | some (0#64 :: r0) =>
    match tlvBudget5 r0 with
    | some (pbud, 1#64 :: peff :: r1) =>
      -- Optional Tag 13 (stream within budgets)
      let tag13Res : Option ((Option Budget5 × List (Digest × List WTok)) × List Word) :=
        match r1 with
        | 13#64 :: rt =>
          if kind != 5#64 then none
          else
            let swRes : Option (Option Budget5 × List Word) :=
              match tlvBool rt with
              | some (false, ra) => some (none, ra)
              | some (true, ra) =>
                match tlvBudget5 ra with
                | some (b, rb) => some (some b, rb)
                | none => none
              | none => none
            match swRes with
            | none => none
            | some (sw5, ra) =>
              match tlvU64 ra with
              | none => none
              | some (scnt, rb) =>
                if scnt.toNat > rb.length then none
                else
                  let rec readStreams (k : Nat) (cur : List Word) (acc : List (Digest × List WTok)) :
                      Option (List (Digest × List WTok) × List Word) :=
                    match k with
                    | 0 => some (acc.reverse, cur)
                    | k' + 1 =>
                      match tlvDig cur with
                      | some (sn, rc) =>
                        match tlvBTerms rc with
                        | some (bt, rd) => readStreams k' rd ((sn, bt) :: acc)
                        | none => none
                      | none => none
                  match readStreams scnt.toNat rb [] with
                  | some (ss, rc) => if ss.isEmpty && sw5.isNone then none else some ((sw5, ss), rc)
                  | none => none
        | _ => some ((none, []), r1)
      match tag13Res with
      | none => none
      | some ((sw5, streams), r2) =>
        -- Compose child budgets (only when kind == 7)
        let cbudRes : Option (List (Budget5 × Word) × List Word) :=
          if kind != 7#64 then some ([], r2)
          else match tlvU64 r2 with
            | none => none
            | some (ccnt, ra) =>
              if ccnt.toNat > ra.length then none
              else
                let rec readCB (k : Nat) (cur : List Word) (acc : List (Budget5 × Word)) :
                    Option (List (Budget5 × Word) × List Word) :=
                  match k with
                  | 0 => some (acc.reverse, cur)
                  | k' + 1 =>
                    match cur with
                    | 0#64 :: rb =>
                      match tlvBudget5 rb with
                      | some (cb, 1#64 :: ce :: rc) => readCB k' rc ((cb, ce) :: acc)
                      | _ => none
                    | _ => none
                readCB ccnt.toNat ra []
        match cbudRes with
        | none => none
        | some (cbuds, r3) =>
          -- Inline budget blocks
          let inlRes : Option (List (Digest × List WTok) × List Word) :=
            match tlvU64 r3 with
            | none => none
            | some (icnt, ra) =>
              if icnt.toNat > ra.length then none
              else
                let rec readInl (k : Nat) (cur : List Word) (acc : List (Digest × List WTok)) :
                    Option (List (Digest × List WTok) × List Word) :=
                  match k with
                  | 0 => some (acc.reverse, cur)
                  | k' + 1 =>
                    match tlvDig cur with
                    | some (tg, rb) =>
                      match tlvRep unprintDeployClause rb with
                      | some (cts, rc) => readInl k' rc ((tg, cts) :: acc)
                      | none => none
                    | none => none
                readInl icnt.toNat ra []
          match inlRes with
          | none => none
          | some (inls, r4) =>
            -- Deploy blocks
            match tlvU64 r4 with
            | none => none
            | some (dcnt, r5) =>
              if dcnt.toNat > r5.length then none
              else
                let rec readDeps (k : Nat) (cur : List Word) (acc : List (List WTok)) :
                    Option (List (List WTok) × List Word) :=
                  match k with
                  | 0 => some (acc.reverse, cur)
                  | k' + 1 =>
                    match tlvDig cur with
                    | some (dn, ra) =>
                      match tlvU64 ra with
                      | some (cc, rb) =>
                        if cc.toNat > rb.length then none
                        else
                          let rec readClauses (m : Nat) (c2 : List Word) (cAcc : List WTok) :
                              Option (List WTok × List Word) :=
                            match m with
                            | 0 => some (cAcc, c2)
                            | m' + 1 =>
                              match tlvU64 c2 with
                              | some (clen, rc) =>
                                if clen.toNat > rc.length then none
                                else match unprintDeployClause (rc.take clen.toNat) with
                                  | some (ctoks, []) => readClauses m' (rc.drop clen.toNat) (cAcc ++ ctoks)
                                  | _ => none
                              | none => none
                          match readClauses cc.toNat rb [] with
                          | some (ctoks, rc) =>
                            let blk := [tokKw "deploy", .word dn, .pun 0x7B] ++ ctoks ++ [.pun 0x7D]
                            readDeps k' rc (blk :: acc)
                          | none => none
                      | none => none
                    | none => none
                match readDeps dcnt.toNat r5 [] with
                | some (deps, []) => some { pbud, peff, sw5, streams, cbuds, inls, deps }
                | _ => none
    | _ => none
  | _ => none

/-- Deterministic canonical unprinter covering BOTH `ExtendedSpec` TLV (`behaviorTlv`)
    and `DeploySpec` TLV (`deployTlv`) into a single canonical token stream. -/
def WrelaUnprint (behaviorTlv deployTlv : List UInt8) : Option (List WTok) :=
  match unprintBehWire behaviorTlv with
  | none => none
  | some beh =>
    match unprintDepWire beh.kind deployTlv with
    | none => none
    | some dep =>
      let behToks := beh.items.foldl (fun acc it => acc ++ it.2) []
      let inlToks := dep.inls.foldl (fun acc x => acc ++ x.2) []
      let depToks := dep.deps.foldl (fun acc d => acc ++ d) []
      some (behToks ++ inlToks ++ depToks)

/-! ## Section 5: Canonical Token Normalization & `WrelaRoundtrip` -/

def genericTypeKws : List WTok :=
  [ "Array", "Map", "Set", "Option", "Result", "Dist", "Chan",
    "Bitset", "Bag", "Fixed", "Spec" ].map tokKw

def exprPrefixKws : List WTok :=
  [ "require", "ensure", "invariant", "assume", "if", "then", "else",
    "in", "where", "when", "reply", "declassify", "metric", "utility" ].map tokKw

def unaryCtxKws : List WTok :=
  exprPrefixKws ++ ([ "over", "rate", "confidence", "accountable" ].map tokKw)

def durMul (t : WTok) : Option Nat :=
  if t == tokKw "ns" then some 1
  else if t == tokKw "us" then some 1000
  else if t == tokKw "ms" then some 1000000
  else if t == tokKw "s" then some 1000000000
  else if t == tokKw "min" then some 60000000000
  else if t == tokKw "hours" then some 3600000000000
  else if t == tokKw "days" then some 86400000000000
  else none

def szMul (t : WTok) : Option Nat :=
  if t == tokKw "B" then some 1
  else if t == tokKw "KiB" then some 1024
  else if t == tokKw "MiB" then some (1024 * 1024)
  else if t == tokKw "GiB" then some (1024 * 1024 * 1024)
  else if t == tokKw "TiB" then some (1024 * 1024 * 1024 * 1024)
  else none

def normURatPair (n d : Nat) : Option (Word × Word) :=
  if d == 0 then none
  else if n == 0 then some (0#64, 1#64)
  else
    let g := gcdU64 n d
    some (BitVec.ofNat 64 (n / g), BitVec.ofNat 64 (d / g))

def normSignedRat (neg : Bool) (n d : Nat) : Option (Word × Word) :=
  if d == 0 then none
  else if neg && n > 2 ^ 63 then none
  else if !neg && n ≥ 2 ^ 63 then none
  else if n == 0 then some (0#64, 1#64)
  else
    let g := gcdU64 n d
    let an := n / g
    let u := if neg then (2 ^ 64 - an) % 2 ^ 64 else an
    some (BitVec.ofNat 64 u, BitVec.ofNat 64 (d / g))

def parseNormRat (toks : List WTok) : Option ((Word × Word) × List WTok) :=
  let (neg, rest1) :=
    match toks with
    | .op 16 :: tl => (true, tl)
    | _ => (false, toks)
  match rest1 with
  | .num v :: .op 18 :: .num d :: tl =>
    match normSignedRat neg v.toNat d.toNat with
    | some r => some (r, tl)
    | none => none
  | .num v :: tl =>
    match normSignedRat neg v.toNat 1 with
    | some r => some (r, tl)
    | none => none
  | _ => none

/-- Split `>>` into `> >` strictly inside generic type `< ... >` brackets. -/
def splitAngleGt (toks : List WTok) : List WTok :=
  let rec go (rem : List WTok) (ang : Nat) (acc : List WTok) : List WTok :=
    match rem with
    | [] => acc.reverse
    | t :: .op 6 :: tl =>
      if genericTypeKws.contains t then go tl (ang + 1) (.op 6 :: t :: acc)
      else if ang > 0 then go (.op 6 :: tl) ang (t :: acc)
      else go (.op 6 :: tl) 0 (t :: acc)
    | t :: tl =>
      if ang > 0 then
        if t == .op 6 then go tl (ang + 1) (t :: acc)
        else if t == .op 8 then go tl (ang - 1) (t :: acc)
        else if t == .op 14 then go tl (ang - 2) (.op 8 :: .op 8 :: acc)
        else if t == .pun 0x7B || t == .pun 0x3B then go tl 0 (t :: acc)
        else go tl ang (t :: acc)
      else go tl 0 (t :: acc)
  go toks 0 []

/-- Find index of matching closing delimiter starting at opening delimiter index `0`. -/
def splitAtMatching (opT clT : WTok) (toks : List WTok) : Option (List WTok × List WTok) :=
  let rec go (rem : List WTok) (depth : Nat) (acc : List WTok) : Option (List WTok × List WTok) :=
    match rem with
    | [] => none
    | t :: tl =>
      let d' := if t == opT then depth + 1 else if t == clT then depth - 1 else depth
      if d' == 0 then some ((t :: acc).reverse, tl)
      else go tl d' (t :: acc)
  match toks with
  | t :: tl => if t == opT then go tl 1 [t] else none
  | [] => none

/-- Precedence-minimal expression parenthesis normalizer matching `WrelaUnprint`. -/
def isUnaryCtx (prev : Option WTok) : Bool :=
  match prev with
  | none => true
  | some (.op _) => true
  | some (.pun p) =>
    p == 0x28 || p == 0x5B || p == 0x7B || p == 0x2C || p == 0x3A || p == 0x3D ||
    p == PUN_DOTDOT || p == PUN_PLUSMINUS
  | some t => unaryCtxKws.contains t

def innerMinPrec (sub : List WTok) : Option Nat :=
  match sub with
  | [] => none
  | h :: _ =>
    if h == tokKw "forall" || h == tokKw "exists" || h == tokKw "if" || h == tokKw "let" then
      some 0
    else
      let rec go (rem : List WTok) (prev : Option WTok) (dp db dc : Nat) (mp : Nat) (idx : Nat) :
          Option Nat :=
        match rem with
        | [] => some mp
        | tk :: tl =>
          if tk == .pun 0x28 then go tl (some tk) (dp + 1) db dc mp (idx + 1)
          else if tk == .pun 0x29 then go tl (some tk) (dp - 1) db dc mp (idx + 1)
          else if tk == .pun 0x5B then
            let mp' := if dp == 0 && db == 0 && dc == 0 && idx > 0 then min mp 13 else mp
            go tl (some tk) dp (db + 1) dc mp' (idx + 1)
          else if tk == .pun 0x5D then go tl (some tk) dp (db - 1) dc mp (idx + 1)
          else if tk == .pun 0x7B then go tl (some tk) dp db (dc + 1) mp (idx + 1)
          else if tk == .pun 0x7D then go tl (some tk) dp db (dc - 1) mp (idx + 1)
          else if dp == 0 && db == 0 && dc == 0 then
            if tk == .pun 0x2C then none
            else match tk with
              | .op c =>
                let p := if c == 16 && isUnaryCtx prev then 12 else (binPrec c).1
                go tl (some tk) dp db dc (min mp p) (idx + 1)
              | .pun 0x21 | .pun 0x7E => go tl (some tk) dp db dc (min mp 12) (idx + 1)
              | .pun 0x2E => go tl (some tk) dp db dc (min mp 13) (idx + 1)
              | _ =>
                if tk == tokKw "forall" || tk == tokKw "exists" ||
                   tk == tokKw "if" || tk == tokKw "let" then
                  go tl (some tk) dp db dc 0 (idx + 1)
                else go tl (some tk) dp db dc mp (idx + 1)
          else go tl (some tk) dp db dc mp (idx + 1)
      go sub none 0 0 0 14 0

def needLeftPrec (prev prev2 : Option WTok) : Nat :=
  match prev with
  | none => 0
  | some (.op c) =>
    if c == 16 && isUnaryCtx prev2 then 12
    else
      let (p, ra) := binPrec c
      if ra then p else p + 1
  | some (.pun 0x21) | some (.pun 0x7E) => 12
  | _ => 0

def needRightPrec (nxt : Option WTok) : Nat :=
  match nxt with
  | none => 0
  | some (.op c) =>
    let (p, ra) := binPrec c
    if p == 5 || ra then p + 1 else p
  | some (.pun 0x2E) | some (.pun 0x5B) => 13
  | _ => 0

/-- Token rope enabling strictly `O(n)` worst-case parenthesis normalization. -/
inductive TokChunk where
  | empty
  | single (t : WTok)
  | cat (a b : TokChunk)

def flattenChunk (c : TokChunk) : List WTok :=
  let rec go (fuel : Nat) (work : List TokChunk) (acc : List WTok) : List WTok :=
    match fuel, work with
    | _, [] => acc.reverse
    | 0, _ => acc.reverse
    | f + 1, .empty :: rest => go f rest acc
    | f + 1, .single t :: rest => go f rest (t :: acc)
    | f + 1, .cat a b :: rest => go f (a :: b :: rest) acc
  let rec size : TokChunk → Nat
    | .empty => 1
    | .single _ => 1
    | .cat a b => 1 + size a + size b
  go (size c + 1) [c] []

structure ParenFrame where
  isCall    : Bool
  prev      : Option WTok
  prev2     : Option WTok
  minPrec   : Nat
  hasComma  : Bool
  hasTokens : Bool
  lastTok   : Option WTok
  prevLast  : Option WTok
  bDepth    : Nat
  cDepth    : Nat
  chunk     : TokChunk

/-- Single-pass `O(n)` precedence-minimal parenthesis stripper matching `WrelaUnprint`. -/
def stripRedundantParens (toks : List WTok) : List WTok :=
  let mkRoot : ParenFrame :=
    { isCall := false, prev := none, prev2 := none, minPrec := 14, hasComma := false,
      hasTokens := false, lastTok := none, prevLast := none, bDepth := 0, cDepth := 0,
      chunk := .empty }
  let pushTok (fr : ParenFrame) (tk : WTok) : ParenFrame :=
    let atTop := fr.bDepth == 0 && fr.cDepth == 0
    let bDepth' :=
      if tk == .pun 0x5B then fr.bDepth + 1
      else if tk == .pun 0x5D then fr.bDepth - 1
      else fr.bDepth
    let cDepth' :=
      if tk == .pun 0x7B then fr.cDepth + 1
      else if tk == .pun 0x7D then fr.cDepth - 1
      else fr.cDepth
    let hasComma' := fr.hasComma || (atTop && tk == .pun 0x2C)
    let minPrec' :=
      if !atTop then fr.minPrec
      else if tk == .pun 0x5B then
        if fr.hasTokens then min fr.minPrec 13 else fr.minPrec
      else if tk == .pun 0x5D || tk == .pun 0x7B || tk == .pun 0x7D || tk == .pun 0x2C then
        fr.minPrec
      else match tk with
        | .op c =>
          let p := if c == 16 && isUnaryCtx fr.lastTok then 12 else (binPrec c).1
          min fr.minPrec p
        | .pun 0x21 | .pun 0x7E => min fr.minPrec 12
        | .pun 0x2E => min fr.minPrec 13
        | _ =>
          if tk == tokKw "forall" || tk == tokKw "exists" ||
             tk == tokKw "if" || tk == tokKw "let" then 0
          else fr.minPrec
    { fr with
      minPrec := minPrec', hasComma := hasComma', hasTokens := true,
      prevLast := fr.lastTok, lastTok := some tk,
      bDepth := bDepth', cDepth := cDepth',
      chunk := .cat fr.chunk (.single tk) }
  let rec buildAfter (rev : List WTok) (nxtNonClose : Option WTok) (acc : List (Option WTok)) :
      List (Option WTok) :=
    match rev with
    | [] => acc
    | tk :: tl =>
      let acc' := nxtNonClose :: acc
      let nxt' := if tk == .pun 0x29 then nxtNonClose else some tk
      buildAfter tl nxt' acc'
  let afters := buildAfter toks.reverse none []
  let rec go (rem : List WTok) (afs : List (Option WTok)) (cur : ParenFrame) (st : List ParenFrame) : List WTok :=
    match rem with
    | [] =>
      let rec flush (top : ParenFrame) (rest : List ParenFrame) : TokChunk :=
        match rest with
        | [] => top.chunk
        | outer :: tail =>
          flush { outer with chunk := .cat outer.chunk (.cat (.single (.pun 0x28)) top.chunk) } tail
      flattenChunk (flush cur st)
    | tk :: tl =>
      let (af, afTl) := match afs with | a :: t => (a, t) | [] => (none, [])
      if tk == .pun 0x28 then
        let isCall := match cur.lastTok with
          | some (.word _) => !exprPrefixKws.contains (cur.lastTok.getD (.pun 0))
          | _ => false
        let child : ParenFrame :=
          { isCall := isCall, prev := cur.lastTok, prev2 := cur.prevLast,
            minPrec := 14, hasComma := false, hasTokens := false,
            lastTok := none, prevLast := none, bDepth := 0, cDepth := 0, chunk := .empty }
        go tl afTl child (cur :: st)
      else if tk == .pun 0x29 then
        match st with
        | [] => go tl afTl (pushTok cur tk) []
        | outer :: st' =>
          let nxt := tl.head?
          let canStrip :=
            !cur.isCall && cur.hasTokens && !cur.hasComma &&
            cur.bDepth == 0 && cur.cDepth == 0 &&
            (let nr := needRightPrec nxt
             let nl :=
               if cur.minPrec == 0 && nr == 0 && needRightPrec af == 0 then 0
               else needLeftPrec cur.prev cur.prev2
             cur.minPrec ≥ max nl nr)
          if canStrip then
            let atOuterTop := outer.bDepth == 0 && outer.cDepth == 0
            let mp' := if atOuterTop then min outer.minPrec cur.minPrec else outer.minPrec
            let prevL' := match cur.prevLast with
              | some _ => cur.prevLast
              | none => outer.lastTok
            let outer' : ParenFrame :=
              { outer with
                minPrec := mp', hasTokens := true,
                prevLast := prevL', lastTok := cur.lastTok,
                chunk := .cat outer.chunk cur.chunk }
            go tl afTl outer' st'
          else
            let wrapped := .cat (.single (.pun 0x28)) (.cat cur.chunk (.single (.pun 0x29)))
            let outer' : ParenFrame :=
              { outer with
                hasTokens := true,
                prevLast := outer.lastTok, lastTok := some (.pun 0x29),
                chunk := .cat outer.chunk wrapped }
            go tl afTl outer' st'
      else
        go tl afTl (pushTok cur tk) st
  go toks afters mkRoot []

/-- Peephole surface-syntax normalization pass (strip `;`, `label S`, `public`,
    trailing `,`, normalize `ode`/`recover`/`reply ok()`/`assume S:`/`hyper S`/
    `Real +-`/`diff_private`/`rate`/`Bytes[D]`/`Array<..>[D]`/`} else if`). -/
def normSimplePass (rawToks : List WTok) : Option (List WTok) :=
  let step1 := splitAngleGt (rawToks.filter (fun t => t != .pun 0x3B))
  let rec pass1 (fuel : Nat) (rem acc : List WTok) : Option (List WTok) :=
    match fuel, rem with
    | _, [] => some acc.reverse
    | 0, _ => none
    | f + 1, t :: tl =>
      if t == tokKw "label" then
        match tl with
        | .str _ :: tl2 => pass1 f tl2 acc
        | _ => pass1 f tl (t :: acc)
      else if t == .pun 0x2C && (tl.head? == some (.pun 0x29) || tl.head? == some (.pun 0x7D)) then
        pass1 f tl acc
      else if t == tokKw "public" then
        pass1 f tl acc
      else if t == tokKw "assume" then
        match tl with
        | .str _ :: .pun 0x3A :: tl2 => pass1 f tl2 (t :: acc)
        | _ => pass1 f tl (t :: acc)
      else if t == tokKw "hyper" then
        match tl with
        | .str _ :: tl2 => pass1 f tl2 (t :: acc)
        | _ => pass1 f tl (t :: acc)
      else if t == tokKw "ode" then
        match tl with
        | dTok :: .pun 0x28 :: vTok :: .pun 0x29 :: .op 18 :: dtTok :: tl2 =>
          if dTok == tokKw "d" && dtTok == tokKw "dt" then
            pass1 f tl2 (vTok :: tokKw "ode" :: acc)
          else pass1 f tl (t :: acc)
        | _ => pass1 f tl (t :: acc)
      else if t == tokKw "recover" then
        match tl with
        | wTok :: nTok :: sTok :: tl2 =>
          if wTok == tokKw "within" && sTok == tokKw "steps" then
            match tl2 with
            | viaTok :: fnTok :: .pun 0x28 :: .pun 0x29 :: tl3 =>
              if viaTok == tokKw "via" then
                pass1 f tl3 (fnTok :: tokKw "via" :: nTok :: tokKw "recover" :: acc)
              else pass1 f tl2 (nTok :: tokKw "recover" :: acc)
            | _ => pass1 f tl2 (nTok :: tokKw "recover" :: acc)
          else pass1 f tl (t :: acc)
        | _ => pass1 f tl (t :: acc)
      else if t == tokKw "reply" then
        match tl with
        | okTok :: .pun 0x28 :: .pun 0x29 :: tl2 =>
          if okTok == tokKw "ok" then
            pass1 f tl2 (.pun 0x29 :: .pun 0x29 :: .pun 0x28 :: .pun 0x28 :: okTok :: t :: acc)
          else pass1 f tl (t :: acc)
        | _ => pass1 f tl (t :: acc)
      else if t == tokKw "Real" && tl.head? == some (.pun PUN_PLUSMINUS) then
        match parseNormRat tl.tail with
        | some ((rn, rd), tl2) =>
          pass1 f tl2 (.num rd :: .op 18 :: .num rn :: .pun PUN_PLUSMINUS :: t :: acc)
        | none => none
      else if t == tokKw "diff_private" && tl.head? == some (.pun 0x28) then
        match parseNormRat tl.tail with
        | some ((rn, rd), .pun 0x29 :: tl2) =>
          pass1 f tl2 (.pun 0x29 :: .num rd :: .op 18 :: .num rn :: .pun 0x28 :: t :: acc)
        | _ => none
      else if t == tokKw "rate" then
        match parseNormRat tl with
        | some ((rn, rd), tl2) => pass1 f tl2 (.num rd :: .op 18 :: .num rn :: t :: acc)
        | none => none
      else pass1 f tl (t :: acc)
  let rec expandBytes (rem acc : List WTok) : List WTok :=
    match rem with
    | [] => acc.reverse
    | t :: .pun 0x5B :: dim :: .pun 0x5D :: tl =>
      if t == tokKw "Bytes" then
        expandBytes tl (.pun 0x5D :: dim :: .pun PUN_DOTDOT :: dim :: .pun 0x5B :: t :: acc)
      else expandBytes (.pun 0x5B :: dim :: .pun 0x5D :: tl) (t :: acc)
    | t :: tl => expandBytes tl (t :: acc)
  let isArrayAngleClose (revAcc : List WTok) : Bool :=
    let rec back (rem : List WTok) (d : Nat) : Bool :=
      match rem with
      | [] => false
      | x :: tl =>
        if x == .op 8 then back tl (d + 1)
        else if x == .op 6 then
          if d == 1 then tl.head? == some (tokKw "Array")
          else back tl (d - 1)
        else back tl d
    back revAcc 0
  let rec expandArray (rem acc : List WTok) : List WTok :=
    match rem with
    | [] => acc.reverse
    | .op 8 :: .pun 0x5B :: dim :: .pun 0x5D :: tl =>
      let acc' := .op 8 :: acc
      if isArrayAngleClose acc' then
        expandArray tl (.pun 0x5D :: dim :: .pun PUN_DOTDOT :: dim :: .pun 0x5B :: acc')
      else expandArray (.pun 0x5B :: dim :: .pun 0x5D :: tl) acc'
    | t :: tl => expandArray tl (t :: acc)
  let rec closePending (d : Nat) (pend : List Nat) (acc : List WTok) : List Nat × List WTok :=
    match pend with
    | p :: pt => if p == d then closePending d pt (.pun 0x7D :: acc) else (pend, acc)
    | [] => ([], acc)
  let rec wrapElseIf (rem : List WTok) (depth : Nat) (prevBrace : Bool)
      (pend finalElse : List Nat) (acc : List WTok) : Option (List WTok) :=
    match rem with
    | [] =>
      let (pend', acc') := if prevBrace then closePending depth pend acc else (pend, acc)
      if pend'.isEmpty then some acc'.reverse else none
    | t :: tl =>
      if prevBrace && t == tokKw "else" && tl.head? == some (tokKw "if") then
        wrapElseIf tl depth false (depth :: pend) finalElse (.pun 0x7B :: t :: acc)
      else if prevBrace && pend.head? == some depth && t == tokKw "else" then
        match tl with
        | .pun 0x7B :: tl2 =>
          wrapElseIf tl2 (depth + 1) false pend (depth :: finalElse) (.pun 0x7B :: t :: acc)
        | _ => none
      else
        let (pend1, acc1) := if prevBrace then closePending depth pend acc else (pend, acc)
        if t == .pun 0x7B then
          wrapElseIf tl (depth + 1) false pend1 finalElse (t :: acc1)
        else if t == .pun 0x7D then
          if depth == 0 then
            if pend1.isEmpty then wrapElseIf tl 0 true pend1 finalElse (t :: acc1)
            else none
          else
            let d' := depth - 1
            let acc2 := t :: acc1
            match finalElse with
            | fe :: fet =>
              if fe == d' then
                let (pend2, acc3) := closePending d' pend1 acc2
                wrapElseIf tl d' true pend2 fet acc3
              else
                wrapElseIf tl d' true pend1 finalElse acc2
            | [] =>
              wrapElseIf tl d' true pend1 [] acc2
        else
          wrapElseIf tl depth false pend1 finalElse (t :: acc1)
  match pass1 (step1.length + 1) step1 [] with
  | none => none
  | some p1 =>
    let p2 := expandArray (expandBytes p1 []) []
    wrapElseIf p2 0 false [] [] []

inductive BudgetDim where
  | len (name : Digest)
  | param (name : Digest)
  deriving DecidableEq, BEq, Repr

inductive BudgetTerm where
  | const (c : Word)
  | linear (n d : Word) (a : BudgetDim)
  | quad (c : Word) (a b : BudgetDim)
  | log (c : Word) (a : BudgetDim)
  | nlog (n d : Word) (a b : BudgetDim)
  deriving DecidableEq, BEq, Repr

def BudgetDim.tokens : BudgetDim → List WTok
  | .len a => emitBDim true a
  | .param a => emitBDim false a

def BudgetTerm.tokens : BudgetTerm → List WTok
  | .const c => [.num c]
  | .linear n d a => [.num n, .op 18, .num d, .op 17] ++ a.tokens
  | .quad c a b => [.num c, .op 17] ++ a.tokens ++ [.op 17] ++ b.tokens
  | .log c a => [.num c, .op 17, tokKw "log2", .pun 0x28] ++ a.tokens ++ [.pun 0x29]
  | .nlog n d a b =>
    [.num n, .op 18, .num d, .op 17] ++ a.tokens ++
    [.op 17, tokKw "log2", .pun 0x28] ++ b.tokens ++ [.pun 0x29]

def parseBudgetDim : List WTok → Option (BudgetDim × List WTok)
  | .word w :: rest =>
    if w == kwDigest "len" then
      match rest with
      | .pun 0x28 :: .word a :: .pun 0x29 :: tl => some (.len a, tl)
      | _ => none
    else some (.param w, rest)
  | _ => none

def parseLogDim (ts : List WTok) : Option (BudgetDim × List WTok) := do
  let .pun 0x28 :: args := ts | none
  let (a, .pun 0x29 :: rest) ← parseBudgetDim args | none
  return (a, rest)

/-- Dispatch on the identifier, not just a following '(': both len and log2
    introduce calls and either may occur after a multiplication sign. -/
def parseBudgetTerm (ts : List WTok) : Option (BudgetTerm × List WTok) := do
  let .num c :: tl := ts | none
  let (n, d, divided, args) ← match tl with
    | .op 18 :: .num den :: .op 17 :: args => do
      let (n, d) ← normURatPair c.toNat den.toNat
      pure (n, d, true, args)
    | .op 18 :: _ => none
    | .op 17 :: args => pure (c, 1#64, false, args)
    | _ => return (.const c, tl)
  if !divided && args.head? == some (tokKw "log2") then
    let (a, rest) ← parseLogDim args.tail
    return (.log n a, rest)
  let (a, after) ← parseBudgetDim args
  match after with
  | .op 17 :: rhs =>
    if rhs.head? == some (tokKw "log2") then
      let (b, rest) ← parseLogDim rhs.tail
      return (.nlog n d a b, rest)
    guard (!divided)
    let (b, rest) ← parseBudgetDim rhs
    return (.quad n a b, rest)
  | _ => return (.linear n d a, after)

def parseBudgetTerms (ts : List WTok) : Option (List BudgetTerm × List WTok) :=
  let rec go (fuel : Nat) (cur : List WTok) (acc : List BudgetTerm) :=
    match fuel with
    | 0 => none
    | f + 1 => do
      let (t, rest) ← parseBudgetTerm cur
      match rest with
      | .op 15 :: tail => go f tail (t :: acc)
      | _ => return ((t :: acc).reverse, rest)
  go ts.length ts []

def joinStreamTerms (terms : List BudgetTerm) : List WTok :=
  let rec go (first : Bool) (rem : List BudgetTerm) (accRev : List WTok) : List WTok :=
    match rem with
    | [] => accRev.reverse
    | t :: tl =>
      let acc' := if first then t.tokens.reverseAux accRev else t.tokens.reverseAux (.op 15 :: accRev)
      go false tl acc'
  go true terms []

def parseBExprToks (ts : List WTok) : Option (List WTok × List WTok) :=
  match parseBudgetTerms ts with
  | some (terms, rest) => some (joinStreamTerms terms, rest)
  | none => none


/-- Parse `budget ...` clause returning `(kindCode, canonicalTokens, rest)`.
    `kindCode`: 0=steps, 1=effects, 2=other. -/
def parseBudgetClause (toks : List WTok) : Option (Nat × List WTok × List WTok) :=
  match toks with
  | bTok :: kTok :: tl =>
    if bTok != tokKw "budget" then none
    else if kTok == tokKw "steps" then
      match tl with
      | .op 7 :: r1 =>
        match parseBExprToks r1 with
        | some (bt, r2) => some (0, [bTok, kTok, .op 7] ++ bt, r2)
        | none => none
      | _ => none
    else if kTok == tokKw "expected_steps" then
      match tl with
      | .op 7 :: r1 =>
        match parseBExprToks r1 with
        | some (bt, r2) => some (2, [bTok, kTok, .op 7] ++ bt, r2)
        | none => none
      | _ => none
    else if kTok == tokKw "effects" then
      match tl with
      | .op 7 :: .num v :: r1 => some (1, [bTok, kTok, .op 7, .num v], r1)
      | _ => none
    else if kTok == tokKw "queries" || kTok == tokKw "erased_bits" then
      match tl with
      | .op 7 :: .num v :: r1 => some (2, [bTok, kTok, .op 7, .num v], r1)
      | _ => none
    else if kTok == tokKw "len" then
      match tl with
      | .pun 0x28 :: w :: .pun 0x29 :: .op 7 :: .num v :: r1 =>
        some (2, [bTok, kTok, .pun 0x28, w, .pun 0x29, .op 7, .num v], r1)
      | _ => none
    else
      match tl with
      | .pun 0x2E :: sTok :: .op 7 :: r1 =>
        if sTok != tokKw "steps" then none
        else match parseBExprToks r1 with
          | some (bt, r2) => some (2, [bTok, kTok, .pun 0x2E, sTok, .op 7] ++ bt, r2)
          | none => none
      | _ => none
  | _ => none

def normTargetOpts (leadComma : Bool) (toks : List WTok) : Option (List WTok × List WTok) :=
  let rec go (fuel : Nat) (first : Bool) (cur accRev : List WTok) : Option (List WTok × List WTok) :=
    match fuel, cur with
    | 0, _ => none
    | _, .pun 0x29 :: _ => some (accRev.reverse, cur)
    | f + 1, k :: .pun 0x3D :: v :: tl =>
      let acc1 := if !first || leadComma then .pun 0x2C :: accRev else accRev
      let valRes : Option (List WTok × List WTok) :=
        match v with
        | .str _ => some ([v], tl)
        | .op 16 =>
          match tl with
          | .num x :: tl2 =>
            let neg := BitVec.ofNat 64 ((2 ^ 64 - x.toNat) % 2 ^ 64)
            some ([tokKw "i64", .num neg], tl2)
          | _ => none
        | .num x =>
          match tl with
          | u :: tl2 =>
            match durMul u with
            | some m => some ([tokKw "ns", .num (BitVec.ofNat 64 (satMul64 x.toNat m))], tl2)
            | none =>
              match szMul u with
              | some m => some ([tokKw "B", .num (BitVec.ofNat 64 (satMul64 x.toNat m))], tl2)
              | none => some ([tokKw "i64", .num x], tl)
          | [] => some ([tokKw "i64", .num x], [])
        | .word _ =>
          if v == tokKw "true" || v == tokKw "false" then some ([v], tl)
          else some ([tokKw "id", v], tl)
        | _ => none
      match valRes with
      | none => none
      | some (vt, r1) =>
        let r2 := match r1 with | .pun 0x2C :: r => r | _ => r1
        go f false r2 (vt.reverseAux (.pun 0x3D :: k :: acc1))
    | _, _ => none
  go (toks.length + 1) true toks []

/-- Accumulated reversed buckets while canonicalizing a `deploy` block. -/
structure DeployAcc where
  bsRev  : List WTok := []
  tgRev  : List WTok := []
  opRev  : List WTok := []
  crRev  : List WTok := []
  rqRev  : List WTok := []
  tl     : List WTok := []
  dlRev  : List WTok := []
  tp     : List WTok := []
  nSteps : Nat := 0
  nEff   : Nat := 0

/-- Canonicalize a `deploy Name { ... }` block into canonical TLV bucket order. -/
def normDeployBlock (toks : List WTok) : Option (WTok × List WTok × Nat × Nat) :=
  match toks with
  | dTok :: nm :: .pun 0x7B :: rest =>
    if dTok != tokKw "deploy" then none
    else match rest.reverse with
      | .pun 0x7D :: revBody =>
        let body := revBody.reverse
        let rec go (fuel : Nat) (cur : List WTok) (acc : DeployAcc) :
            Option (List WTok × Nat × Nat) :=
          match fuel, cur with
          | _, [] =>
            let all := [dTok, nm, .pun 0x7B] ++ acc.bsRev.reverse ++ acc.tgRev.reverse ++
              acc.opRev.reverse ++ acc.crRev.reverse ++ acc.rqRev.reverse ++ acc.tl ++
              acc.dlRev.reverse ++ acc.tp ++ [.pun 0x7D]
            some (all, acc.nSteps, acc.nEff)
          | 0, _ => none
          | f + 1, t :: r =>
            if t == tokKw "budget" then
              match parseBudgetClause (t :: r) with
              | some (bk, bt, r2) =>
                go f r2 { acc with
                  bsRev := bt.reverseAux acc.bsRev
                  nSteps := if bk == 0 then acc.nSteps + 1 else acc.nSteps
                  nEff   := if bk == 1 then acc.nEff + 1 else acc.nEff }
              | none => none
            else if t == tokKw "within" then
              match r with
              | .num v :: u :: r2 =>
                match durMul u with
                | some m =>
                  go f r2 { acc with
                    dlRev := .num (BitVec.ofNat 64 (satMul64 v.toNat m)) :: t :: acc.dlRev }
                | none => none
              | _ => none
            else if t == tokKw "jitter" then
              match r with
              | .op 7 :: .num v :: u :: r2 =>
                match durMul u with
                | some m =>
                  go f r2 { acc with
                    dlRev := .num (BitVec.ofNat 64 (satMul64 v.toNat m)) :: t :: acc.dlRev }
                | none => none
              | _ => none
            else if t == tokKw "target" then
              match r with
              | .pun 0x28 :: tn :: .pun 0x29 :: r2 =>
                go f r2 { acc with tgRev := .pun 0x29 :: tn :: .pun 0x28 :: t :: acc.tgRev }
              | .pun 0x28 :: tn :: .pun 0x2C :: r2 =>
                match normTargetOpts true r2 with
                | some (ot, .pun 0x29 :: r3) =>
                  go f r3 { acc with
                    tgRev := .pun 0x29 :: ot.reverseAux (tn :: .pun 0x28 :: t :: acc.tgRev) }
                | _ => none
              | _ => none
            else if t == tokKw "optimize" then
              match r with
              | pTok :: r1 =>
                if pTok == tokKw "pareto" then
                  match splitAtMatching (.pun 0x28) (.pun 0x29) r1 with
                  | some (pblk, r2) =>
                    go f r2 { acc with opRev := pblk.reverseAux (pTok :: t :: acc.opRev) }
                  | none => none
                else match r1 with
                  | obj :: r2 =>
                    go f r2 { acc with opRev := obj :: pTok :: t :: acc.opRev }
                  | [] => none
              | [] => none
            else if t == tokKw "critic" then
              match r with
              | cn :: r1 =>
                match splitAtMatching (.pun 0x7B) (.pun 0x7D) r1 with
                | some (cblk, r2) =>
                  let inner := (cblk.drop 1).dropLast
                  let rec scanC (cf : Nat) (sc : List WTok) (ds ms : Option WTok)
                      (conf : Option (Word × Word)) (mtRev : List WTok) : Option (List WTok) :=
                    match cf, sc with
                    | _, [] =>
                      let dT := match ds with | some x => [tokKw "dataset", x] | none => []
                      let mT := match ms with | some x => [tokKw "min_samples", x] | none => []
                      let cT := match conf with | some (rn, rd) => [tokKw "confidence", .num rn, .op 18, .num rd] | none => []
                      some ([t, cn, .pun 0x7B] ++ dT ++ mT ++ cT ++ mtRev.reverse ++ [.pun 0x7D])
                    | 0, _ => none
                    | cf' + 1, ct :: cr1 =>
                      if ct == tokKw "dataset" then
                        match cr1 with | .pun 0x3D :: s :: cr2 => scanC cf' cr2 (some s) ms conf mtRev | _ => none
                      else if ct == tokKw "min_samples" then
                        match cr1 with | .pun 0x3D :: v :: cr2 => scanC cf' cr2 ds (some v) conf mtRev | _ => none
                      else if ct == tokKw "confidence" then
                        match cr1 with
                        | .op 9 :: cr2 =>
                          match parseNormRat cr2 with
                          | some (rat, cr3) => scanC cf' cr3 ds ms (some rat) mtRev
                          | none => none
                        | _ => none
                      else if ct == tokKw "metric" then
                        match cr1 with
                        | mn :: .pun 0x3D :: cr2 =>
                          let rec takeExpr (er accE : List WTok) : List WTok × List WTok :=
                            match er with
                            | [] => (accE.reverse, [])
                            | x :: xt =>
                              if x == tokKw "dataset" || x == tokKw "min_samples" ||
                                 x == tokKw "confidence" || x == tokKw "metric" then
                                (accE.reverse, x :: xt)
                              else takeExpr xt (x :: accE)
                          let (me, cr3) := takeExpr cr2 []
                          scanC cf' cr3 ds ms conf (me.reverseAux (.pun 0x3D :: mn :: ct :: mtRev))
                        | _ => none
                      else none
                  match scanC (inner.length + 1) inner none none none [] with
                  | some ctoks => go f r2 { acc with crRev := ctoks.reverseAux acc.crRev }
                  | none => none
                | none => none
              | [] => none
            else if t == tokKw "require" then
              match r with
              | m :: .op co :: r1 =>
                if co.toNat < 4 || co.toNat > 9 then none
                else
                  let valRes : Option (List WTok × List WTok) :=
                    match r1 with
                    | .num v :: u :: r2 =>
                      match durMul u with
                      | some mul => some ([tokKw "ns", .num (BitVec.ofNat 64 (satMul64 v.toNat mul))], r2)
                      | none =>
                        match szMul u with
                        | some mul => some ([tokKw "B", .num (BitVec.ofNat 64 (satMul64 v.toNat mul))], r2)
                        | none =>
                          match parseNormRat r1 with
                          | some ((rn, rd), r3) => some ([tokKw "rat", .num rn, .op 18, .num rd], r3)
                          | none => none
                    | _ =>
                      match parseNormRat r1 with
                      | some ((rn, rd), r3) => some ([tokKw "rat", .num rn, .op 18, .num rd], r3)
                      | none => none
                  match valRes with
                  | none => none
                  | some (vt, r2) =>
                    let cfRes : Option (List WTok × List WTok) :=
                      match r2 with
                      | wT :: cT :: .op 9 :: r3 =>
                        if wT == tokKw "with" && cT == tokKw "confidence" then
                          match parseNormRat r3 with
                          | some ((rn, rd), r4) => some ([cT, .num rn, .op 18, .num rd], r4)
                          | none => none
                        else some ([], r2)
                      | _ => some ([], r2)
                    match cfRes with
                    | none => none
                    | some (cft, r3) =>
                      let (unt, r4) :=
                        match r3 with
                        | uT :: un :: r4 =>
                          if uT == tokKw "under" then ([uT, un], r4) else ([], r3)
                        | _ => ([], r3)
                      let rq1 := unt.reverseAux (cft.reverseAux (vt.reverseAux (.op co :: m :: t :: acc.rqRev)))
                      go f r4 { acc with rqRev := rq1 }
              | _ => none
            else if t == tokKw "telemetry" then
              if !acc.tl.isEmpty then none
              else match splitAtMatching (.pun 0x7B) (.pun 0x7D) r with
                | none => none
                | some (tblk, r2) =>
                  let inner := (tblk.drop 1).dropLast
                  let rec scanT (tf : Nat) (sc : List WTok) (ret msz rep snk ep : Option WTok) :
                      Option (List WTok) :=
                    match tf, sc with
                    | _, [] =>
                      let optF (k : String) (v : Option WTok) := match v with | some x => [tokKw k, x] | none => []
                      some ([t, .pun 0x7B] ++ optF "retention" ret ++ optF "max_size" msz ++
                            optF "replays" rep ++ optF "sink" snk ++ optF "endpoint" ep ++ [.pun 0x7D])
                    | 0, _ => none
                    | tf' + 1, tt :: tr =>
                      if tt == tokKw "retention" then
                        match tr with
                        | .pun 0x3D :: .num v :: u :: tr2 =>
                          match durMul u with
                          | some mul => scanT tf' tr2 (some (.num (BitVec.ofNat 64 (satMul64 v.toNat mul)))) msz rep snk ep
                          | none => none
                        | _ => none
                      else if tt == tokKw "max_size" then
                        match tr with
                        | .pun 0x3D :: .num v :: u :: tr2 =>
                          match szMul u with
                          | some mul => scanT tf' tr2 ret (some (.num (BitVec.ofNat 64 (satMul64 v.toNat mul)))) rep snk ep
                          | none => none
                        | _ => none
                      else if tt == tokKw "replays" then
                        match tr with | .pun 0x3D :: v :: tr2 => scanT tf' tr2 ret msz (some v) snk ep | _ => none
                      else if tt == tokKw "sink" then
                        match tr with
                        | .pun 0x3D :: v :: .pun 0x28 :: s :: .pun 0x29 :: tr2 =>
                          scanT tf' tr2 ret msz rep (some v) (some s)
                        | .pun 0x3D :: v :: tr2 => scanT tf' tr2 ret msz rep (some v) ep
                        | _ => none
                      else none
                  match scanT (inner.length + 1) inner none none none none none with
                  | some ttoks => go f r2 { acc with tl := ttoks }
                  | none => none
            else if t == tokKw "topology" then
              if !acc.tp.isEmpty then none
              else match splitAtMatching (.pun 0x7B) (.pun 0x7D) r with
                | none => none
                | some (pblk, r2) =>
                  let inner := (pblk.drop 1).dropLast
                  let rec scanP (pf : Nat) (sc : List WTok)
                      (nd nb mw : Option WTok) (co : Option (WTok × WTok))
                      (rpRev fdRev plRev trRev : List WTok) : Option (List WTok) :=
                    match pf, sc with
                    | _, [] =>
                      let optF (k : String) (v : Option WTok) := match v with | some x => [tokKw k, x] | none => []
                      let blkF (k : String) (v : List WTok) := if v.isEmpty then [] else [tokKw k, .pun 0x7B] ++ v ++ [.pun 0x7D]
                      let coT := match co with | some (x, y) => [tokKw "coord", x, y] | none => []
                      some ([t, .pun 0x7B] ++ optF "nodes" nd ++ blkF "replicas" rpRev.reverse ++ fdRev.reverse ++
                            blkF "placement" plRev.reverse ++ blkF "transport" trRev.reverse ++ coT ++
                            optF "neighborhood" nb ++ optF "max_wire_length" mw ++ [.pun 0x7D])
                    | 0, _ => none
                    | pf' + 1, pt :: pr =>
                      if pt == tokKw "nodes" then
                        match pr with | .pun 0x3D :: v :: pr2 => scanP pf' pr2 (some v) nb mw co rpRev fdRev plRev trRev | _ => none
                      else if pt == tokKw "replicas" then
                        match pr with
                        | .pun 0x3D :: pr1 =>
                          match splitAtMatching (.pun 0x7B) (.pun 0x7D) pr1 with
                          | some (rb, pr2) =>
                            let rec readRp (rr accR : List WTok) : Option (List WTok) :=
                              match rr with
                              | [] => some accR
                              | k :: .pun 0x3A :: v :: .pun 0x2C :: rt => readRp rt (v :: .pun 0x3A :: k :: accR)
                              | k :: .pun 0x3A :: v :: rt => readRp rt (v :: .pun 0x3A :: k :: accR)
                              | _ => none
                            match readRp ((rb.drop 1).dropLast) rpRev with
                            | some rpRev' => scanP pf' pr2 nd nb mw co rpRev' fdRev plRev trRev
                            | none => none
                          | none => none
                        | _ => none
                      else if pt == tokKw "failure_domains" then
                        match pr with
                        | .pun 0x3D :: dn :: .pun 0x28 :: pr2 =>
                          match normTargetOpts false pr2 with
                          | some (ot, .pun 0x29 :: pr3) =>
                            let fdRev' :=
                              if ot.isEmpty then dn :: pt :: fdRev
                              else .pun 0x29 :: ot.reverseAux (.pun 0x28 :: dn :: pt :: fdRev)
                            scanP pf' pr3 nd nb mw co rpRev fdRev' plRev trRev
                          | _ => none
                        | .pun 0x3D :: dn :: pr2 => scanP pf' pr2 nd nb mw co rpRev (dn :: pt :: fdRev) plRev trRev
                        | _ => none
                      else if pt == tokKw "placement" then
                        match splitAtMatching (.pun 0x7B) (.pun 0x7D) pr with
                        | some (pb, pr2) =>
                          let rec readPl (plf : Nat) (rr accP : List WTok) : Option (List WTok) :=
                            match plf, rr with
                            | _, [] => some accP
                            | 0, _ => none
                            | plf' + 1, rn :: .op 1 :: tgT :: .pun 0x28 :: tn :: .pun 0x29 :: rt =>
                              if tgT == tokKw "target" then
                                readPl plf' rt (.pun 0x29 :: tn :: .pun 0x28 :: tgT :: .op 1 :: rn :: accP)
                              else none
                            | plf' + 1, rn :: .op 1 :: tgT :: .pun 0x28 :: tn :: .pun 0x2C :: rt =>
                              if tgT == tokKw "target" then
                                match normTargetOpts true rt with
                                | some (ot, .pun 0x29 :: rt2) =>
                                  readPl plf' rt2 (.pun 0x29 :: ot.reverseAux (tn :: .pun 0x28 :: tgT :: .op 1 :: rn :: accP))
                                | _ => none
                              else none
                            | _, _ => none
                          let pi := (pb.drop 1).dropLast
                          match readPl (pi.length + 1) pi plRev with
                          | some plRev' => scanP pf' pr2 nd nb mw co rpRev fdRev plRev' trRev
                          | none => none
                        | none => none
                      else if pt == tokKw "transport" then
                        match splitAtMatching (.pun 0x7B) (.pun 0x7D) pr with
                        | some (tb, pr2) =>
                          let rec readTr (trf : Nat) (rr accT : List WTok) : Option (List WTok) :=
                            match trf, rr with
                            | _, [] => some accT
                            | 0, _ => none
                            | trf' + 1, a :: .op 1 :: b :: .pun 0x28 :: rt =>
                              match normTargetOpts false rt with
                              | some (ot, .pun 0x29 :: rt2) =>
                                let accT' :=
                                  if ot.isEmpty then b :: .op 1 :: a :: accT
                                  else .pun 0x29 :: ot.reverseAux (.pun 0x28 :: b :: .op 1 :: a :: accT)
                                readTr trf' rt2 accT'
                              | _ => none
                            | trf' + 1, a :: .op 1 :: b :: rt =>
                              readTr trf' rt (b :: .op 1 :: a :: accT)
                            | _, _ => none
                          let ti := (tb.drop 1).dropLast
                          match readTr (ti.length + 1) ti trRev with
                          | some trRev' => scanP pf' pr2 nd nb mw co rpRev fdRev plRev trRev'
                          | none => none
                        | none => none
                      else if pt == tokKw "coord" then
                        match pr with
                        | .pun 0x3D :: .pun 0x28 :: x :: .pun 0x2C :: y :: .pun 0x29 :: pr2 =>
                          scanP pf' pr2 nd nb mw (some (x, y)) rpRev fdRev plRev trRev
                        | _ => none
                      else if pt == tokKw "neighborhood" then
                        match pr with
                        | .pun 0x28 :: v :: .pun 0x29 :: pr2 => scanP pf' pr2 nd (some v) mw co rpRev fdRev plRev trRev
                        | _ => none
                      else if pt == tokKw "max_wire_length" then
                        match pr with
                        | .pun 0x3D :: v :: pr2 => scanP pf' pr2 nd nb (some v) co rpRev fdRev plRev trRev
                        | _ => none
                      else none
                  match scanP (inner.length + 1) inner none none none none [] [] [] [] with
                  | some ptoks => go f r2 { acc with tp := ptoks }
                  | none => none
            else none
        match go (body.length + 1) body {} with
        | some (out, ns, ne) => some (nm, out, ns, ne)
        | none => none
      | _ => none
  | _ => none

/-- Clause bucket index lookup for block canonicalization (`0..19`). -/
def blockClauseBucket (t : WTok) : Option Nat :=
  if t == tokKw "use" then some 0
  else if t == tokKw "param" then some 1
  else if t == tokKw "enum" || t == tokKw "role" || t == tokKw "principal" then some 2
  else if t == tokKw "population" || t == tokKw "channel" then some 3
  else if t == tokKw "new" || t == tokKw "state" then some 4
  else if t == tokKw "input" || t == tokKw "spawn" then some 5
  else if t == tokKw "entropy" || t == tokKw "fault_model" then some 6
  else if t == tokKw "network_model" || t == tokKw "output" then some 7
  else if t == tokKw "effect" || t == tokKw "at_most" then some 8
  else if t == tokKw "extern" || t == tokKw "route" then some 9
  else if t == tokKw "assume" || t == tokKw "expose" then some 10
  else if t == tokKw "ode" then some 11
  else if t == tokKw "recover" || t == tokKw "utility" then some 12
  else if t == tokKw "rule" then some 13
  else if t == tokKw "refines" || t == tokKw "invariant" then some 14
  else if t == tokKw "require" then some 15
  else if t == tokKw "ensure" then some 16
  else if t == tokKw "roundtrip" || t == tokKw "within" then some 17
  else if t == tokKw "hyper" || t == tokKw "tie" || t == tokKw "max_hops" || t == tokKw "budget" then some 18
  else if t == tokKw "on" || t == tokKw "step" then some 19
  else none

def externClauseBucket (t : WTok) : Option Nat :=
  if t == tokKw "effect" then some 0
  else if t == tokKw "event" then some 1
  else if t == tokKw "assume" then some 2
  else none

/-- Metadata extracted while canonicalizing a block (`spec`, `machine`, `compose`, etc.). -/
structure BlockMeta where
  toks      : List WTok
  clauses   : List (List WTok)
  withinTerms : Option (List BudgetTerm)
  reqVocabs : List WTok
  usesComp  : List (WTok × WTok)
  nSteps    : Nat
  nEff      : Nat
  deriving DecidableEq, BEq, Repr

/-- Prepend `ts` in reverse onto reversed bucket `idx` in linear time. -/
def addBucket (bs : List (List WTok)) (idx : Nat) (ts : List WTok) : List (List WTok) :=
  let rec go (k : Nat) (rem : List (List WTok)) : List (List WTok) :=
    match rem with
    | [] => []
    | b :: bt => (if k == idx then ts.reverseAux b else b) :: go (k + 1) bt
  go 0 bs

/-- Split a block body into depth-0 clauses cleanly. -/
def splitBlockClauses (kindKw : WTok) (isExt : Bool) (body : List WTok) : List (List WTok) :=
  let rec go (rem cur : List WTok) (dp db dc : Nat) (acc : List (List WTok)) : List (List WTok) :=
    match rem with
    | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
    | tk :: tl =>
      let baseStart :=
        dp == 0 && db == 0 && dc == 0 &&
        (if isExt then (externClauseBucket tk).isSome else (blockClauseBucket tk).isSome)
      let isNewNonClause :=
        tk == tokKw "new" &&
        !(kindKw == tokKw "compose" && (match tl with | _ :: .pun 0x3A :: _ => true | _ => false))
      let isAfterExpose :=
        (tk == tokKw "effect" || tk == tokKw "on") && cur.head? == some (tokKw "expose")
      let isStart := baseStart && !isNewNonClause && !isAfterExpose
      let (acc', cur') :=
        if isStart && !cur.isEmpty then (cur.reverse :: acc, [tk])
        else (acc, tk :: cur)
      let dp' := if tk == .pun 0x28 then dp + 1 else if tk == .pun 0x29 then dp - 1 else dp
      let db' := if tk == .pun 0x5B then db + 1 else if tk == .pun 0x5D then db - 1 else db
      let dc' := if tk == .pun 0x7B then dc + 1 else if tk == .pun 0x7D then dc - 1 else dc
      go tl cur' dp' db' dc' acc'
  go body [] 0 0 0 []

/-- Accumulated state while bucketing clauses inside a single block. -/
structure BlockAcc where
  buckets    : List (List WTok)
  tieVal     : Option WTok
  maxHops    : Option WTok
  hasWithin  : Bool
  withinTerms : Option (List BudgetTerm)
  reqVocabs  : List WTok
  usesComp   : List (WTok × WTok)
  nSteps     : Nat
  nEff       : Nat

/-- Canonicalize clauses inside a block (`extern`, `spec`, `machine`, `stream`,
    `relate`, `protocol`, `crn`, `compose`) into canonical TLV bucket order. -/
def normBlockClauses (fuel : Nat) (kindKw : WTok) (toks : List WTok) : Option BlockMeta :=
  match fuel with
  | 0 => none
  | f + 1 =>
    let rec splitHead (rem acc : List WTok) : Option (List WTok × List WTok) :=
      match rem with
      | [] => none
      | t :: tl =>
        if t == .pun 0x7B then some ((t :: acc).reverse, tl)
        else splitHead tl (t :: acc)
    match splitHead toks [] with
    | none => none
    | some (head, afterBrace) =>
      match afterBrace.reverse with
      | .pun 0x7D :: revBody =>
        let body := revBody.reverse
        let isExt := kindKw == tokKw "extern"
        let clauses := splitBlockClauses kindKw isExt body
        let stepOne (st : BlockAcc) (cl : List WTok) : Option BlockAcc :=
          match cl with
          | [] => some st
          | k0 :: ktl =>
            if isExt then
              match externClauseBucket k0 with
              | some bi => some { st with buckets := addBucket st.buckets bi cl }
              | none => none
            else if k0 == tokKw "tie" then
              match ktl with
              | [tv] =>
                if kindKw != tokKw "spec" || st.tieVal.isSome ||
                   (tv != tokKw "any" && tv != tokKw "smallest_index" && tv != tokKw "largest_index") then none
                else some { st with tieVal := some tv }
              | _ => none
            else if k0 == tokKw "max_hops" then
              match ktl with
              | [.num mh] =>
                if kindKw != tokKw "compose" || st.maxHops.isSome then none
                else some { st with maxHops := some (.num mh) }
              | _ => none
            else if k0 == tokKw "within" then
              if kindKw != tokKw "stream" || st.hasWithin then none
              else match ktl.reverse with
                | sTok :: revArgs =>
                  if sTok != tokKw "steps" then none
                  else let args := revArgs.reverse
                    if args == [tokKw "unbounded"] then
                      some { st with hasWithin := true }
                    else match parseBudgetTerms args with
                      | some (terms, []) => some { st with hasWithin := true, withinTerms := some terms }
                      | _ => none
                | [] => none
            else if k0 == tokKw "budget" then
              if kindKw != tokKw "spec" && kindKw != tokKw "machine" && kindKw != tokKw "compose" then none
              else match parseBudgetClause cl with
                | some (bk, _, []) =>
                  some { st with
                    nSteps := if bk == 0 then st.nSteps + 1 else st.nSteps
                    nEff   := if bk == 1 then st.nEff + 1 else st.nEff }
                | _ => none
            else if k0 == tokKw "use" then
              match ktl with
              | vTok :: vn :: _ =>
                if vTok == tokKw "vocab" then
                  some { st with
                    buckets := addBucket st.buckets 0 cl
                    reqVocabs := vn :: st.reqVocabs }
                else if kindKw == tokKw "compose" then
                  match ktl with
                  | [al, .pun 0x3A, mn] =>
                    some { st with
                      buckets := addBucket st.buckets 1 [tokKw "use", al]
                      usesComp := (al, mn) :: st.usesComp }
                  | _ => none
                else none
              | _ => none
            else if k0 == tokKw "extern" then
              match normBlockClauses f (tokKw "extern") cl with
              | some em => some { st with buckets := addBucket st.buckets 9 em.toks }
              | none => none
            else if k0 == tokKw "expose" then
              match ktl with
              | efT :: _a :: .pun 0x2E :: b :: [] =>
                if efT == tokKw "effect" then
                  some { st with buckets := addBucket st.buckets 11 (cl ++ [tokKw "as", b]) }
                else some { st with buckets := addBucket st.buckets 10 cl }
              | efT :: _ =>
                let bi := if efT == tokKw "effect" then 11 else 10
                some { st with buckets := addBucket st.buckets bi cl }
              | [] => none
            else if k0 == tokKw "at_most" then
              let cl2 := cl.filter (fun x => x != tokKw "faulty")
              some { st with buckets := addBucket st.buckets 8 cl2 }
            else if k0 == tokKw "utility" then
              let cl2 := match ktl with
                | pn :: .pun 0x3D :: restU => k0 :: pn :: .pun 0x28 :: .pun 0x29 :: .pun 0x3D :: restU
                | _ => cl
              some { st with buckets := addBucket st.buckets 12 cl2 }
            else if k0 == tokKw "spawn" && kindKw == tokKw "compose" then
              match ktl with
              | al :: .pun 0x3A :: mn :: _ =>
                some { st with
                  buckets := addBucket st.buckets 5 cl
                  usesComp := (al, mn) :: st.usesComp }
              | _ => none
            else if k0 == tokKw "ensure" && kindKw == tokKw "compose" then
              some { st with buckets := addBucket st.buckets 13 cl }
            else if k0 == tokKw "invariant" && kindKw == tokKw "compose" then
              some { st with buckets := addBucket st.buckets 15 cl }
            else if k0 == tokKw "on" && kindKw == tokKw "stream" && ktl.head? == some (tokKw "chunk") then
              some { st with buckets := addBucket st.buckets 17 cl }
            else
              match blockClauseBucket k0 with
              | some bi => some { st with buckets := addBucket st.buckets bi cl }
              | none => none
        let initAcc : BlockAcc :=
          { buckets := List.replicate (if isExt then 3 else 20) []
            tieVal := none, maxHops := none, hasWithin := false, withinTerms := none
            reqVocabs := [], usesComp := [], nSteps := 0, nEff := 0 }
        match clauses.foldlM stepOne initAcc with
        | none => none
        | some finalAcc =>
          let rec concatB (idx : Nat) (remB : List (List WTok)) (accRev : List WTok) : List WTok :=
            match remB with
            | [] => accRev.reverse
            | b :: bt =>
              let acc' :=
                if kindKw == tokKw "stream" && idx == 18 then
                  .num (if finalAcc.withinTerms.isSome then 1#64 else 0#64) :: tokKw "productive" :: accRev
                else accRev
              concatB (idx + 1) bt (b ++ acc')
          let mid := concatB 0 finalAcc.buckets head.reverse
          let mid2 :=
            if kindKw == tokKw "spec" then
              mid ++ [tokKw "tie", finalAcc.tieVal.getD (tokKw "any")]
            else if kindKw == tokKw "compose" then
              mid ++ [tokKw "max_hops", finalAcc.maxHops.getD (.num 8#64)]
            else mid
          some { toks := mid2 ++ [.pun 0x7D], reqVocabs := finalAcc.reqVocabs.reverse,
                 clauses, withinTerms := finalAcc.withinTerms,
                 usesComp := finalAcc.usesComp.reverse, nSteps := finalAcc.nSteps, nEff := finalAcc.nEff }
      | _ => none

def topStartKws : List WTok :=
  [ "defaults", "import", "use", "stratified", "param", "principal", "vocab",
    "extern", "linear", "struct", "enum", "def", "inductive", "hyperproperty",
    "deploy", "spec", "machine", "stream", "relate", "protocol", "crn",
    "compose", "async" ].map tokKw

def splitTopItems (toks : List WTok) : List (List WTok) :=
  let rec go (rem cur : List WTok) (dp db dc : Nat) (acc : List (List WTok)) : List (List WTok) :=
    match rem with
    | [] => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
    | tk :: tl =>
      let baseStart := dp == 0 && db == 0 && dc == 0 && topStartKws.contains tk
      let contPair :=
        (tk == tokKw "struct" && cur == [tokKw "linear"]) ||
        (tk == tokKw "compose" && cur == [tokKw "async"]) ||
        (tk == tokKw "vocab" && cur == [tokKw "use"])
      let isStart := baseStart && !contPair
      let (acc', cur') :=
        if isStart && !cur.isEmpty then (cur.reverse :: acc, [tk])
        else (acc, tk :: cur)
      let dp' := if tk == .pun 0x28 then dp + 1 else if tk == .pun 0x29 then dp - 1 else dp
      let db' := if tk == .pun 0x5B then db + 1 else if tk == .pun 0x5D then db - 1 else db
      let dc' := if tk == .pun 0x7B then dc + 1 else if tk == .pun 0x7D then dc - 1 else dc
      go tl cur' dp' db' dc' acc'
  go toks [] 0 0 0 []

def extractVocabUses (vtoks : List WTok) : List WTok :=
  let rec go (rem acc : List WTok) : List WTok :=
    match rem with
    | u :: v :: nm :: tl =>
      if u == tokKw "use" && v == tokKw "vocab" then go tl (nm :: acc)
      else go (v :: nm :: tl) acc
    | _ => acc.reverse
  go vtoks []

def normVocabBlock (it : List WTok) : Option (WTok × List WTok) :=
  match it with
  | vTok :: nm :: .pun 0x7B :: rest =>
    if vTok != tokKw "vocab" then none
    else match rest.reverse with
      | .pun 0x7D :: revBody =>
        let subs := splitTopItems revBody.reverse
        let rec procList (rem : List (List WTok)) (accRev : List WTok) : Option (List WTok) :=
          match rem with
          | [] => some ((.pun 0x7D :: accRev).reverse)
          | s :: st =>
            if s.head? == some (tokKw "extern") then
              match normBlockClauses 4 (tokKw "extern") s with
              | some em => procList st (em.toks.reverseAux accRev)
              | none => none
            else procList st (s.reverseAux accRev)
        match procList subs [.pun 0x7B, nm, vTok] with
        | some out => some (nm, out)
        | none => none
      | _ => none
  | _ => none

/-- Normalized top-level source item classification. -/
inductive NormTop where
  | deploy (nm : WTok) (toks : List WTok) (nSteps nEff : Nat)
  | block  (kindKw nm : WTok) (bmeta : BlockMeta)
  | vocab  (nm : WTok) (toks : List WTok)
  | other  (toks : List WTok)
  deriving DecidableEq, BEq, Repr

/-- Clauses are collected before reordering; a budget or stream deadline
    cannot disappear merely because it has no surface tokens in BehaviorWire. -/
def blockData (tops : List NormTop) : List (WTok × WTok × BlockMeta) :=
  tops.filterMap fun t => match t with
    | .block k nm bm => some (k, nm, bm)
    | _ => none

def clausesFor (key : String) (b : BlockMeta) : List (List WTok) :=
  b.clauses.filter (fun c => c.head? == some (tokKw key))

/-- Expand only declarations for the metadata pass. A referenced vocabulary
    contributes type information even when it is not in the main source. -/
def vocabDecls (ts : List WTok) : List (List WTok) :=
  splitTopItems ((ts.drop 3).dropLast)

def sourceDecls (tops : List NormTop) : List (List WTok) :=
  tops.flatMap fun t => match t with
    | .vocab _ ts => vocabDecls ts
    | .other ts => [ts]
    | .block k _ b => if k == tokKw "extern" then [b.toks] else []
    | _ => []

/-- Transitive closure on named fields. Each non-final pass discovers at
    least one struct. Cycles without a secret seed cannot invent one. -/
def secretStructs (decls : List (List WTok)) : List WTok :=
  let defs := decls.filterMap fun ts =>
    let ts := if ts.head? == some (tokKw "linear") then ts.tail else ts
    match ts with
    | k :: n :: .pun 0x7b :: body =>
      if k != tokKw "struct" then none else
        let refs := (body.zip body.tail).filterMap fun (p, t) =>
          if p == .pun 0x3a || p == .op 6 || p == .pun 0x2c || p == tokKw "linear" then some t else none
        some (n, body.contains (tokKw "secret"), refs)
    | _ => none
  let rec close (fuel : Nat) (known : List WTok) : List WTok :=
    match fuel with
    | 0 => known
    | f+1 =>
      let next := defs.foldl (fun acc (n, direct, refs) =>
        if !acc.contains n && (direct || refs.any acc.contains) then n :: acc else acc) known
      if next.length == known.length then known else close f next
  close defs.length []

def secretNames (secretTypes : List WTok) (b : BlockMeta) (pureSpec : Bool) : List Digest :=
  (clausesFor (if pureSpec then "input" else "state") b).filterMap fun c =>
    match c.drop (if pureSpec then 1 else 2) with
    | .word n :: .pun 0x3a :: rest =>
      let ty := rest.takeWhile (· != .pun 0x3d)
      if ty.contains (tokKw "secret") || ty.any secretTypes.contains then some n else none
    | _ => none

/-- Composed state uses SHA-256 of the spelling "alias.field", not a
    concatenation of two digests. Resolve both names from the same lex pass. -/
def sourceSecrets (names : List (Digest × List UInt8)) (tops : List NormTop)
    (structs : List WTok) (kind : Word) (child : Option WTok) : Option (List Digest) := do
  let blocks := blockData tops
  let machine := fun nm => blocks.find? fun (k, n, _) => k == tokKw "machine" && n == nm
  if let some nm := child then
    let (_, _, b) ← machine nm
    return (secretNames structs b false).eraseDups
  if kind == 9#64 then return []
  let k := match kind.toNat with
    | 3 => "spec" | 4 => "machine" | 5 => "stream" | 6 => "relate" | 7 => "compose" | _ => "crn"
  let (_, _, b) ← blocks.find? fun (t, _, _) =>
    t == tokKw k || (kind == 4#64 && t == tokKw "protocol")
  if kind != 7#64 then return (secretNames structs b (kind == 3#64)).eraseDups
  let parts ← b.usesComp.mapM fun (al, nm) => do
    let .word d := al | none
    let a ← names.lookup d
    let (_, _, mb) ← machine nm
    (secretNames structs mb false).mapM fun field => do
      let f ← names.lookup field
      return sha256Words (a ++ [0x2e] ++ f)
  return parts.flatten.eraseDups

def declaredPorts (decls : List (List WTok)) : List (Digest × Word) :=
  decls.filterMap fun ts => match ts with
    | k :: p :: .word n :: .pun 0x7b :: body =>
      if k == tokKw "extern" && p == tokKw "port" then
        let cs := splitBlockClauses k true body.dropLast
        some (n, BitVec.ofNat 64 (cs.countP fun c => c.head? == some (tokKw "assume")))
      else none
    | _ => none

def sourcePorts (names : List (Digest × List UInt8)) (tops : List NormTop)
    (decls external : List (List WTok)) (child : Option WTok) : Option (List (Digest × Word)) := do
  let ms := (blockData tops).filter fun (k, nm, _) =>
    k == tokKw "machine" && (child.isNone || child == some nm)
  let localPorts ← ms.mapM fun (_, nm, b) => do
    let ports := declaredPorts (clausesFor "extern" b)
    let count := (clausesFor "assume" b).length
    if count == 0 then return ports
    let .word d := nm | none
    let n ← names.lookup d
    return ports ++ [(sha256Words (n ++ asciiBytes "_assumptions"), BitVec.ofNat 64 count)]
  let base := declaredPorts decls ++ localPorts.flatten
  if child.isNone then return base
  return (declaredPorts external).foldl (fun acc p =>
    if acc.any (fun q => q.1 == p.1) then acc else acc ++ [p]) base

def linearDecls (decls : List (List WTok)) : List Digest :=
  decls.filterMap fun ts => match ts with
    | k :: s :: .word n :: _ =>
      if k == tokKw "linear" && s == tokKw "struct" then some n else none
    | _ => none

/-- Only named type roots contribute to this header. Do not collect linear
    annotations from nested generic arguments, handler bodies, or expressions. -/
def linearRoot (known : List Digest) (ty : List WTok) : Option Digest := do
  let explicit := ty.head? == some (tokKw "linear")
  let .word d :: _ := (if explicit then ty.tail else ty) | none
  if known.contains d then return d
  if !explicit || genericTypeKws.contains (.word d) ||
      ["U64", "Bool", "Unit", "U8", "I64", "Rat", "Entropy", "Cert", "Real", "Bytes"].any
        (fun k => kwDigest k == d) then none else some d

def sourceLinear (tops : List NormTop) (decls external : List (List WTok))
    (child : Option WTok) : List Digest :=
  let localTypes := linearDecls decls
  let imported := linearDecls external
  let known := localTypes ++ imported
  let params := fun (ts : List WTok) =>
    let rec go (rest : List WTok) (acc : List Digest) : List Digest :=
      match rest with
      | [] => acc.reverse
      | t :: tl =>
        match if t == .pun 0x3a then linearRoot known tl else none with
        | some d => go tl (d :: acc)
        | none => go tl acc
    go ts []
  let fromBlocks := (blockData tops).flatMap fun (k, nm, b) =>
    if child.isSome && (k != tokKw "machine" || child != some nm) then []
    else if k == tokKw "spec" || k == tokKw "stream" then
      (clausesFor "input" b ++ clausesFor "output" b).filterMap fun c => linearRoot known (c.drop 3)
    else if k == tokKw "machine" then
      let states := (clausesFor "state" b).filterMap fun c => linearRoot known (c.drop 4)
      let effects := (clausesFor "effect" b).flatMap params
      let handlers := (clausesFor "on" b).flatMap fun c =>
        match splitAtMatching (.pun 0x28) (.pun 0x29) (c.drop 2) with
        | none => []
        | some (ps, ret) => (linearRoot known (ret.drop 3)).toList ++ params ps
      states ++ effects ++ handlers
    else []
  (localTypes ++ fromBlocks ++ (if child.isSome then imported else [])).eraseDups

def headerListsMatch (tops : List NormTop) (ext : List (List WTok))
    (names : List (Digest × List UInt8)) (h : ExtendedSpec.DecodedBehaviorTlv)
    (child : Option WTok := none) : Bool :=
  let decls := sourceDecls tops
  let external := ext.flatMap vocabDecls
  let structs := secretStructs (decls ++ external)
  sourceSecrets names tops structs h.specKindTag child == some h.secretFields &&
  sourcePorts names tops decls external child == some h.externPorts &&
  sourceLinear tops decls external child == h.linearTypes

def behaviorFlagsMatch (tops : List NormTop) (h : ExtendedSpec.DecodedBehaviorTlv)
    (child : Option WTok := none) : Bool :=
  let blocks := (blockData tops).filter fun (k, nm, _) =>
    child.isNone || (k == tokKw "machine" && child == some nm)
  let anyClause := fun k => blocks.any fun (_, _, b) => !(clausesFor k b).isEmpty
  let hyper := tops.any fun t => match t with
    | .other ts => ts.head? == some (tokKw "hyperproperty") && (child.isNone || ts[3]? == child)
    | _ => false
  let recovery := blocks.flatMap fun (_, _, b) =>
    (clausesFor "recover" b).filterMap fun c => match c with
      | _ :: .num n :: _ => some n.toNat
      | _ => none
  (!child.isSome || blocks.length == 1) &&
  h.productiveStream == blocks.any (fun (_, _, b) => b.withinTerms.isSome) &&
  h.recoverSteps.toNat == recovery.min?.getD 0 &&
  h.hasHyperproperty == (hyper || anyClause "hyper") &&
  h.hasOde == anyClause "ode" &&
  h.hasPersistBarrier == blocks.any (fun (_, _, b) =>
    b.clauses.any fun c => (c.head? == some (tokKw "on") || c.head? == some (tokKw "step")) &&
      c.contains (tokKw "persist_barrier"))

abbrev Dimensions := List (BudgetDim × Nat)

def collectParam (env : Dimensions) (ts : List WTok) : Dimensions :=
  match ts with
  | k :: .word name :: .pun 0x3a :: ty :: .pun 0x3d :: .num v :: [] =>
    if k == tokKw "param" && ty == tokKw "U64" then (.param name, v.toNat) :: env else env
  | _ => env

def fixedLengths (params : Dimensions) (b : BlockMeta) : Dimensions :=
  let value := fun t => match t with
    | WTok.num n => some n.toNat
    | .word nm => params.lookup (.param nm)
    | _ => none
  b.clauses.filterMap fun c => do
    let (name, ty) ← match c with
      | k :: .word nm :: .pun 0x3a :: ty =>
        if k == tokKw "input" then some (nm, ty) else none
      | k :: _ :: .word nm :: .pun 0x3a :: ty =>
        if k == tokKw "state" then some (nm, ty) else none
      | _ => none
    let decl := ty.takeWhile (· != .pun 0x3d)
    guard (decl.contains (tokKw "Array") || decl.contains (tokKw "Bytes"))
    let .pun 0x5d :: hi :: .pun 1 :: lo :: .pun 0x5b :: _ := decl.reverse | none
    let n ← value lo
    guard (value hi == some n)
    return (.len name, n)

structure Coefficients where
  num : Nat := 0
  den : Nat := 1
  log : Nat := 0
  quad : Nat := 0
  base : Nat := 0

/-- Sum linear coefficients with exact 64-bit saturating bounds matching `canonical.rs`. -/
def lowerBudget (env : Dimensions) (terms : List BudgetTerm) : Budget5 :=
  let ceilDiv := fun n d : Nat =>
    let d' := max 1 d
    if n == 0 then 0 else (n - 1) / d' + 1
  let add (acc : Coefficients) (term : BudgetTerm) : Coefficients :=
    let plus := fun v => { acc with base := satAdd64 acc.base v }
    match term with
    | .const c => plus c.toNat
    | .linear n d (.len _) =>
      let d' := max 1 d.toNat
      let num := satAdd64 (satMul64 acc.num d') (satMul64 n.toNat acc.den)
      let den := max 1 (satMul64 acc.den d')
      let g := gcdU64 num den
      { acc with num := num / g, den := max 1 (den / g) }
    | .linear n d a => plus (ceilDiv (satMul64 n.toNat ((env.lookup a).getD 0)) d.toNat)
    | .quad c a b =>
      match env.lookup a, env.lookup b with
      | some x, some y => plus (satMul64 (satMul64 c.toNat x) y)
      | _, _ => { acc with quad := satAdd64 acc.quad c.toNat }
    | .log c (.len _) => { acc with log := satAdd64 acc.log c.toNat }
    | .log c a => plus (satMul64 c.toNat (log2U64 ((env.lookup a).getD 0)))
    | .nlog n d a b =>
      match env.lookup a, env.lookup b with
      | some x, some y => plus (ceilDiv (satMul64 (satMul64 n.toNat x) (log2U64 y)) d.toNat)
      | _, _ => { acc with quad := satAdd64 acc.quad (max 1 (ceilDiv n.toNat d.toNat)) }
  let c := terms.foldl add {}
  let word := fun n => BitVec.ofNat 64 (min n U64_MAX)
  ⟨word c.num, word c.den, word c.log, word c.quad, word c.base⟩

structure BudgetClauses where
  steps : Option (List BudgetTerm) := none
  fallback : Option (List BudgetTerm) := none
  effects : Option Word := none
  inlineV3 : Bool := false

def readBudgets (ts : List WTok) (init : BudgetClauses) : Option BudgetClauses :=
  let rec go (fuel : Nat) (cur : List WTok) (acc : BudgetClauses) : Option BudgetClauses :=
    if cur.head? != some (tokKw "budget") then some acc
    else match fuel with
      | 0 => none
      | n + 1 =>
        match parseBudgetClause cur with
        | none => none
        | some (kind, clause, rest) =>
          let next := { acc with inlineV3 := acc.inlineV3 || kind == 2 }
          if kind == 1 then
            if acc.effects.isSome then none
            else match clause[3]? with
              | some (WTok.num v) => go n rest { next with effects := some v }
              | _ => none
          else if kind == 0 || clause[1]? == some (tokKw "expected_steps") || clause[2]? == some (.pun 0x2e) then
            match parseBudgetTerms (clause.drop (if clause[2]? == some (.pun 0x2e) then 5 else 3)) with
            | some (terms, []) =>
              if kind == 0 then
                if acc.steps.isSome then none
                else go n rest { next with steps := some terms }
              else
                let fb := match next.fallback with | some x => some x | none => some terms
                go n rest { next with fallback := fb }
            | _ => none
          else go n rest next
  go ts.length ts init

/-- Find the unique deploy clause tokens for block `nm` (`none` on duplicate deploy). -/
def findDeployFor (tops : List NormTop) (nm : WTok) : Option (Option (List WTok)) :=
  let rec go (rem : List NormTop) (found : Option (List WTok)) : Option (Option (List WTok)) :=
    match rem with
    | [] => some found
    | .deploy name dt _ _ :: tl =>
      if nm == name then
        match found with
        | none => go tl (some (dt.drop 3))
        | some _ => none
      else go tl found
    | _ :: tl => go tl found
  go tops none

def blockBudgets (tops : List NormTop) (nm : WTok) (b : BlockMeta) :
    Option (BudgetClauses × Bool × List WTok) :=
  let inlineToks := (clausesFor "budget" b).flatten
  match readBudgets inlineToks {} with
  | none => none
  | some own =>
    match findDeployFor tops nm with
    | none => none
    | some depOpt =>
      match readBudgets (depOpt.getD []) own with
      | none => none
      | some all => some (all, own.inlineV3, inlineToks)

def deployFieldsMatch (tops : List NormTop) (kind : Word) (d : DecodedDep) : Bool :=
  let blocks := blockData tops
  let key := match kind.toNat with
    | 3 => "spec" | 4 => "machine" | 5 => "stream" | 6 => "relate"
    | 7 => "compose" | 8 => "crn" | _ => "vocab"
  let pureDefault : Budget5 := ⟨64, 1, 0, 0, 256⟩
  let machineDefault : Budget5 := ⟨0, 1, 0, 0, 1024⟩
  let primary := blocks.find? (fun (k, _, _) =>
    k == tokKw key || (kind == 4#64 && k == tokKw "protocol"))
  let primaryName := primary.map (fun x => x.2.1)
  let params := tops.foldl (fun env t => match t with
    | .other ts => collectParam env ts
    | _ => env) ([] : Dimensions)
  let rec scanBlocks (rem : List (WTok × WTok × BlockMeta))
      (inlsRev : List (Digest × List WTok)) (streamsRev : List (Digest × List WTok)) :
      Option (List (Digest × List WTok) × List (Digest × List WTok)) :=
    match rem with
    | [] => some (inlsRev.reverse, streamsRev.reverse)
    | (_, nm, b) :: tl =>
      match nm with
      | .word name =>
        match blockBudgets tops nm b with
        | none => none
        | some (_, v3, ts) =>
          let inls' := if v3 || (!ts.isEmpty && primaryName != some nm) then (name, ts) :: inlsRev else inlsRev
          let streams' := match b.withinTerms with
            | some terms => (name, joinStreamTerms terms) :: streamsRev
            | none => streamsRev
          scanBlocks tl inls' streams'
      | _ => none
  match scanBlocks blocks [] [] with
  | none => false
  | some (inls, streams) =>
    if d.inls != inls || d.streams != streams then false
    else match primary with
      | none => kind == 9#64 && d.pbud == pureDefault && d.peff == 0#64 && d.sw5.isNone
      | some (_, nm, b) =>
        let localParams := b.clauses.foldl collectParam params
        let env := fixedLengths localParams b ++ localParams
        let sw := b.withinTerms.map (lowerBudget env)
        if d.sw5 != sw then false
        else
          let defaultSteps := match kind.toNat with
            | 3 | 6 => pureDefault
            | 7 => (⟨0, 1, 0, 0, 4096⟩ : Budget5)
            | _ => sw.getD machineDefault
          match blockBudgets tops nm b with
          | none => false
          | some (bud, _, _) =>
            let picked := match bud.steps with | some x => some x | none => bud.fallback
            let expected := (picked.map (lowerBudget env)).getD defaultSteps
            if d.pbud != expected then false
            else
              let extended := tops.any fun t => match t with
                | .deploy .. => false
                | .block k _ bm =>
                  !["machine", "spec", "compose"].any (fun s => tokKw s == k) ||
                  ["use", "ode", "hyper", "recover", "extern", "assume", "entropy"].any
                    (fun s => !(clausesFor s bm).isEmpty && !(s == "use" && k == tokKw "compose"))
                | _ => true
              let effectCount := fun bm =>
                if extended then (clausesFor "effect" bm).length
                else (clausesFor "on" bm).foldl (fun n c => max n (c.count (tokKw "emit"))) 0
              let rec scanChildren (rem : List (WTok × WTok))
                  (accRev : List (Budget5 × Word)) (maxEff : Nat) :
                  Option (List (Budget5 × Word) × Nat) :=
                match rem with
                | [] => some (accRev.reverse, maxEff)
                | (_, machine) :: tl =>
                  match blocks.find? (fun (k, n, _) => k == tokKw "machine" && n == machine) with
                  | none => none
                  | some (_, _, child) =>
                    match blockBudgets tops machine child with
                    | none => none
                    | some (cb, _, _) =>
                      let cp := child.clauses.foldl collectParam params
                      let cPicked := match cb.steps with | some x => some x | none => cb.fallback
                      let steps := (cPicked.map (lowerBudget cp)).getD machineDefault
                      let effects := cb.effects.getD (BitVec.ofNat 64 (effectCount child))
                      scanChildren tl ((steps, effects) :: accRev) (max maxEff effects.toNat)
              match scanChildren b.usesComp [] 0 with
              | none => false
              | some (childBudgets, maxEffects) =>
                if d.cbuds != childBudgets then false
                else
                  let defaultEffects :=
                    if kind == 4#64 && key == "machine" && b.toks.head? == some (tokKw "machine") then
                      effectCount b
                    else if kind == 7#64 && !extended &&
                        (clausesFor "expose" b).any (fun c => c[1]? == some (tokKw "effect")) then
                      let hops := match (clausesFor "max_hops" b).head? with
                        | some [_, .num h] => h.toNat
                        | _ => 8
                      min 64 (max 1 maxEffects * (hops + 1))
                    else 0
                  d.peff == bud.effects.getD (BitVec.ofNat 64 defaultEffects)

/-- Complete multi-file round-trip input bundle passed to `wrela_roundtrip.bin`. -/
structure RoundtripInput where
  srcBytes  : List UInt8
  vocabSrcs : List (List UInt8)
  behTlv    : List UInt8
  depTlv    : List UInt8
  childTlvs : List (Digest × List UInt8)
  /-- Supplied by the host from the same pinned defaults used for the parent ID. -/
  defaults : List UInt8 := []
  deriving DecidableEq, BEq, Repr

/-- Match Hasher.update_domain and update_len_prefixed: the lengths inside
    the hash transcript are big endian, unlike TLV and the outer ABI. -/
def childBehaviorId (defaults child : List UInt8) : Digest :=
  let field (tag : UInt8) (bs : List UInt8) : List UInt8 :=
    let n := bs.length
    tag ::
      UInt8.ofNat (n / 2 ^ 56 % 256) :: UInt8.ofNat (n / 2 ^ 48 % 256) ::
      UInt8.ofNat (n / 2 ^ 40 % 256) :: UInt8.ofNat (n / 2 ^ 32 % 256) ::
      UInt8.ofNat (n / 2 ^ 24 % 256) :: UInt8.ofNat (n / 2 ^ 16 % 256) ::
      UInt8.ofNat (n / 2 ^ 8  % 256) :: UInt8.ofNat (n % 256) :: bs
  sha256Words (field 0 (asciiBytes "wrela.behavior.v3") ++ field 1 defaults ++ field 1 child)

def WTok.childBinding : WTok → Option (Digest × Digest)
  | .child alias bid => some (alias, bid)
  | _ => none

def allDistinctDigests : List Digest → Bool
  | [] => true
  | d :: tl => !tl.contains d && allDistinctDigests tl

def childBindingsMatch (inp : RoundtripInput) (b : DecodedBeh) : Bool :=
  let actual := b.items.flatMap (fun item => item.2.filterMap WTok.childBinding)
  let aliases := inp.childTlvs.map Prod.fst
  allDistinctDigests aliases &&
  actual == inp.childTlvs.map (fun (al, bytes) => (al, childBehaviorId inp.defaults bytes))

/-- Full canonical round-trip certification predicate covering main `.wrela`
    source, lazy transitive `vocab` resolution (with cycle and unresolved
    rejection), `ExtendedSpec` TLV, `DeploySpec` TLV, and `compose` child TLVs. -/
def WrelaRoundtripBundle (inp : RoundtripInput) : Bool :=
  match lexWithNames inp.srcBytes with
  | none => false
  | some (rawToks, names) =>
    match normSimplePass rawToks with
    | none => false
    | some simpToks =>
      let lt := stripRedundantParens simpToks
      let rawTops := splitTopItems lt
      if rawTops.isEmpty then false
      else
        let rec normTops (rem : List (List WTok)) (acc : List NormTop)
            (inlV : List (WTok × List WTok)) (reqsRev : List WTok) :
            Option (List NormTop × List (WTok × List WTok) × List WTok) :=
          match rem with
          | [] => some (acc.reverse, inlV, reqsRev.reverse)
          | it :: rest =>
            match it with
            | [] => normTops rest acc inlV reqsRev
            | k0 :: ktl =>
              if k0 == tokKw "deploy" then
                match normDeployBlock it with
                | some (nm, dtoks, ns, ne) => normTops rest (.deploy nm dtoks ns ne :: acc) inlV reqsRev
                | none => none
              else if k0 == tokKw "async" then
                match ktl with
                | cTok :: nm :: _ =>
                  if cTok != tokKw "compose" then none
                  else match normBlockClauses 4 (tokKw "compose") it with
                    | some bm => normTops rest (.block (tokKw "compose") nm bm :: acc) inlV (bm.reqVocabs.reverseAux reqsRev)
                    | none => none
                | _ => none
              else if k0 == tokKw "spec" || k0 == tokKw "machine" || k0 == tokKw "stream" ||
                      k0 == tokKw "relate" || k0 == tokKw "protocol" || k0 == tokKw "crn" ||
                      k0 == tokKw "compose" || k0 == tokKw "extern" then
                let nmOpt := if k0 == tokKw "extern" then ktl[1]? else ktl[0]?
                match nmOpt with
                | none => none
                | some nm =>
                  match normBlockClauses 4 k0 it with
                  | some bm => normTops rest (.block k0 nm bm :: acc) inlV (bm.reqVocabs.reverseAux reqsRev)
                  | none => none
              else if k0 == tokKw "vocab" then
                match normVocabBlock it with
                | some (nm, vtoks) =>
                  normTops rest (.vocab nm vtoks :: acc) ((nm, vtoks) :: inlV)
                    ((extractVocabUses vtoks).reverseAux reqsRev)
                | none => none
              else if k0 == tokKw "import" then
                match ktl with
                | vn :: _ => normTops rest (.other it :: acc) inlV (vn :: reqsRev)
                | [] => none
              else if k0 == tokKw "use" then
                match ktl with
                | vTok :: vn :: _ =>
                  if vTok != tokKw "vocab" then none
                  else normTops rest (.other it :: acc) inlV (vn :: reqsRev)
                | _ => none
              else normTops rest (.other it :: acc) inlV reqsRev
        match normTops rawTops [] [] [] with
        | none => false
        | some (tops, inlV, reqs) =>
          -- Lazy vocab lexing (ONLY if `reqs` is non-empty!)
          let extVRes : Option (List (WTok × List WTok)) :=
            if reqs.isEmpty then some []
            else
              let rec lexVocs (vs : List (List UInt8)) (acc : List (WTok × List WTok)) :
                  Option (List (WTok × List WTok)) :=
                match vs with
                | [] => some acc
                | vb :: vtl =>
                  match WrelaLex vb with
                  | none => none
                  | some vrt =>
                    match normSimplePass vrt with
                    | none => none
                    | some vst =>
                      let vtops := splitTopItems (stripRedundantParens vst)
                      let rec addV (its : List (List WTok)) (aRev : List (WTok × List WTok)) :
                          Option (List (WTok × List WTok)) :=
                        match its with
                        | [] => some aRev
                        | vi :: vitl =>
                          if vi.head? == some (tokKw "vocab") then
                            match normVocabBlock vi with
                            | some (nm, vt) =>
                              let a' := if aRev.any (fun p => p.1 == nm) then aRev else (nm, vt) :: aRev
                              addV vitl a'
                            | none => none
                          else addV vitl aRev
                      match addV vtops acc with
                      | some acc' => lexVocs vtl acc'
                      | none => none
              match lexVocs inp.vocabSrcs [] with
              | some revV => some revV.reverse
              | none => none
          match extVRes with
          | none => false
          | some extV =>
            -- Transitive DFS over `reqs` with strict cycle & unresolved rejection (pure structural on `fuel`)
            let rec dfs (fuel : Nat) (vn : WTok) (ving ved : List WTok) (ordRev : List (List WTok)) :
                Option (List WTok × List (List WTok)) :=
              match fuel with
              | 0 => none
              | f + 1 =>
                if ved.contains vn then some (ved, ordRev)
                else if ving.contains vn then none -- cyclic `use vocab` REJECTED
                else
                  let found :=
                    match inlV.find? (fun (p : WTok × List WTok) => p.1 == vn) with
                    | some p => some (p.2, true)
                    | none =>
                      match extV.find? (fun (p : WTok × List WTok) => p.1 == vn) with
                      | some p => some (p.2, false)
                      | none => none
                  match found with
                  | none => none -- unresolved `use vocab` REJECTED
                  | some (vtoks, isInl) =>
                    let deps := extractVocabUses vtoks
                    let stepDep (st : Option (List WTok × List (List WTok))) (d : WTok) :
                        Option (List WTok × List (List WTok)) :=
                      match st with
                      | none => none
                      | some (vCur, oCur) => dfs f d (vn :: ving) vCur oCur
                    match deps.foldl stepDep (some (ved, ordRev)) with
                    | none => none
                    | some (ved', ord') =>
                      let ord'' := if isInl then ord' else vtoks :: ord'
                      some (vn :: ved', ord'')
            let rec resolveAll (rs seen ved : List WTok) (ordRev : List (List WTok)) :
                Option (List (List WTok)) :=
              match rs with
              | [] => some ordRev.reverse
              | r :: rtl =>
                if seen.contains r then resolveAll rtl seen ved ordRev
                else match dfs (inlV.length + extV.length + 2) r [] ved ordRev with
                  | some (ved', ord') => resolveAll rtl (r :: seen) ved' ord'
                  | none => none
            match resolveAll reqs [] [] [] with
            | none => false
            | some resolvedExt =>
              -- Unprint parent `behTlv` and `depTlv`
              match unprintBehWire inp.behTlv with
              | none => false
              | some decBeh =>
                match unprintDepWire decBeh.kind inp.depTlv with
                | none => false
                | some decDep =>
                  let compUses : List (WTok × WTok) :=
                    tops.foldl (fun acc t =>
                      match t with
                      | .block k _ bm => if k == tokKw "compose" then bm.usesComp.reverseAux acc else acc
                      | _ => acc) [] |>.reverse
                  let compUsedNames : List WTok := compUses.map Prod.snd
                  let expBehItems : List (List WTok) :=
                    (tops.foldl (fun acc t =>
                      match t with
                      | .deploy _ _ _ _ => acc
                      | .block k nm bm =>
                        if k == tokKw "machine" && compUsedNames.contains nm then acc
                        else bm.toks :: acc
                      | .vocab _ vt => vt :: acc
                      | .other ot => ot :: acc) []).reverse ++ resolvedExt
                  let tlvBehItems := decBeh.items.map fun p =>
                    stripRedundantParens (p.2.filter fun t => t.childBinding.isNone)
                  let srcDeploys :=
                    (tops.foldl (fun acc t =>
                      match t with | .deploy _ dt _ _ => dt :: acc | _ => acc) []).reverse
                  let tlvDeploys := decDep.deps.map stripRedundantParens
                  -- Check no duplicate `budget steps` / `budget effects` across block + deploy
                  let noDupBudgets :=
                    tops.all (fun t =>
                      match t with
                      | .block _ nm bm =>
                        let (ds, de) := tops.foldl (fun (a, b) d =>
                          match d with
                          | .deploy dnm _ dns dne => if dnm == nm then (a + dns, b + dne) else (a, b)
                          | _ => (a, b)) (bm.nSteps, bm.nEff)
                        ds ≤ 1 && de ≤ 1
                      | _ => true)
                  if expBehItems != tlvBehItems || srcDeploys != tlvDeploys || !noDupBudgets ||
                     !childBindingsMatch inp decBeh || !behaviorFlagsMatch tops decBeh.header ||
                     !headerListsMatch tops resolvedExt names decBeh.header ||
                     !deployFieldsMatch tops decBeh.kind decDep then
                    false
                  else if compUses.isEmpty then
                    inp.childTlvs.isEmpty
                  else if compUses.length != inp.childTlvs.length then
                    false
                  else
                    -- Verify every compose child machine TLV token-for-token
                    let rec checkChildren (us : List (WTok × WTok))
                        (cs : List (Digest × List UInt8)) : Bool :=
                      match us, cs with
                      | [], [] => true
                      | (al, mn) :: utl, (cal, cb) :: ctl =>
                        if al != .word cal then false
                        else match unprintBehWire cb with
                          | none => false
                          | some cBeh =>
                            let expC : List (List WTok) :=
                              (tops.foldl (fun acc t =>
                                match t with
                                | .other ot =>
                                  if ot.head? == some (tokKw "hyperproperty") then
                                    if ot[3]? == some mn then ot :: acc else acc
                                  else if ot.head? == some (tokKw "defaults") then acc
                                  else ot :: acc
                                | .vocab _ vt => vt :: acc
                                | .block k nm bm =>
                                  if k == tokKw "extern" then bm.toks :: acc
                                  else if k == tokKw "machine" && nm == mn then bm.toks :: acc
                                  else acc
                                | .deploy _ _ _ _ => acc) []).reverse ++ resolvedExt
                            let cTlv := cBeh.items.map (fun p => stripRedundantParens p.2)
                            cBeh.kind == 4#64 && behaviorFlagsMatch tops cBeh.header (some mn) &&
                              headerListsMatch tops resolvedExt names cBeh.header (some mn) &&
                              expC == cTlv && checkChildren utl ctl
                      | _, _ => false
                    checkChildren compUses inp.childTlvs

/-- Single-file canonical round-trip predicate on `(srcBytes, behTlv, depTlv)`. -/
def WrelaRoundtrip (srcBytes behTlv depTlv : List UInt8) : Bool :=
  WrelaRoundtripBundle
    { srcBytes := srcBytes, vocabSrcs := [], behTlv := behTlv, depTlv := depTlv, childTlvs := [] }

/-! ## Section 6: RV64IM Input Wire Framing & `RoundtripBinarySound` Contract -/

def encodeU64LE (v : Word) : List UInt8 :=
  [ UInt8.ofNat (v.toNat % 256),
    UInt8.ofNat (v.toNat / 2 ^ 8  % 256),
    UInt8.ofNat (v.toNat / 2 ^ 16 % 256),
    UInt8.ofNat (v.toNat / 2 ^ 24 % 256),
    UInt8.ofNat (v.toNat / 2 ^ 32 % 256),
    UInt8.ofNat (v.toNat / 2 ^ 40 % 256),
    UInt8.ofNat (v.toNat / 2 ^ 48 % 256),
    UInt8.ofNat (v.toNat / 2 ^ 56 % 256) ]

def pad8 (bs : List UInt8) : List UInt8 :=
  let r := bs.length % 8
  if r == 0 then bs else bs ++ List.replicate (8 - r) 0

/-- Deterministic little-endian framing of `RoundtripInput` placed at `IN_BASE`. -/
def encodeRoundtripInput (inp : RoundtripInput) : List UInt8 :=
  let hdr :=
    encodeU64LE (BitVec.ofNat 64 inp.srcBytes.length) ++
    encodeU64LE (BitVec.ofNat 64 inp.behTlv.length) ++
    encodeU64LE (BitVec.ofNat 64 inp.depTlv.length) ++
    encodeU64LE (BitVec.ofNat 64 inp.vocabSrcs.length) ++
    encodeU64LE (BitVec.ofNat 64 inp.childTlvs.length) ++
    encodeU64LE (BitVec.ofNat 64 inp.defaults.length)
  let vocs := inp.vocabSrcs.foldl (fun acc v =>
    acc ++ encodeU64LE (BitVec.ofNat 64 v.length) ++ pad8 v) []
  let chs := inp.childTlvs.foldl (fun acc (d, cb) =>
    acc ++ encodeU64LE d.1 ++ encodeU64LE d.2.1 ++ encodeU64LE d.2.2.1 ++ encodeU64LE d.2.2.2 ++
    encodeU64LE (BitVec.ofNat 64 cb.length) ++ pad8 cb) []
  hdr ++ pad8 inp.srcBytes ++ pad8 inp.behTlv ++ pad8 inp.depTlv ++ vocs ++ chs ++ pad8 inp.defaults

/-- Input validity predicate bounding framed input size to `ROUNDTRIP_IN_CAP` (256 KiB). -/
def RoundtripInput.valid (inp : RoundtripInput) : Prop :=
  (encodeRoundtripInput inp).length ≤ ROUNDTRIP_IN_CAP

instance (inp : RoundtripInput) : Decidable inp.valid :=
  inferInstanceAs (Decidable ((encodeRoundtripInput inp).length ≤ ROUNDTRIP_IN_CAP))

/-- Byte-level memory initializer for `IN_BASE` in `initRoundtripState`. -/
def initMemBytes (base : Word) (bs : List UInt8) : Word → BitVec 8 :=
  fun addr =>
    let off := (addr - base).toNat
    match bs[off]? with
    | some b => BitVec.ofNat 8 b.toNat
    | none => 0#8

/-- Initial RV64IM register file for `wrela_roundtrip.bin`. -/
def initRoundtripRegs (totalBytes : Nat) : Reg → Word
  | .x1  => HALT_ADDR
  | .x2  => ROUNDTRIP_INIT_SP
  | .x10 => IN_BASE
  | .x11 => BitVec.ofNat 64 totalBytes
  | _    => 0#64

/-- Initial RV64IM `MachineState` for executing `wrela_roundtrip.bin` on `inp`. -/
def initRoundtripState (words : List InstWord) (inp : RoundtripInput)
    (entropyTape : Nat → Word := fun _ => 0#64)
    (seedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let wire := encodeRoundtripInput inp
  { regs         := initRoundtripRegs wire.length
    mem          := initMemBytes IN_BASE wire
    code         := loadWords ROUNDTRIP_CODE_BASE words
    pc           := ROUNDTRIP_CODE_BASE
    cost         := CostVec.zero
    ramEnd       := ROUNDTRIP_RAM_END
    entropyTape  := entropyTape
    seedOpstTape := seedOpstTape }

/-- Constitutional soundness contract for 6-kernel admission of `wrela_roundtrip.bin`
    into `.cas/heads/roundtrip`. -/
def RoundtripBinarySound (words : List InstWord) (bound : CostBound) : Prop :=
  bound.valid ∧
  words.length ≤ ROUNDTRIP_MAX_CODE_WORDS ∧
  ∀ (inp : RoundtripInput),
    inp.valid →
    ∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ steps s',
        stepN steps (initRoundtripState words inp entropyTape seedOpstTape) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (bound.eval (encodeRoundtripInput inp).length) ∧
        s'.getReg .x10 = (if WrelaRoundtripBundle inp then 1#64 else 0#64)

/-! ## Section 7: Proved Soundness & Cheat-Rejection Theorems -/

set_option maxRecDepth 16384 in
/-- Sanity check: `sha256Words []` matches the FIPS 180-4 empty-message digest. -/
theorem sha256Words_empty :
    sha256Words [] =
      (0x141cfc9842c4b0e3#64, 0x24b96f99c8f4fb9a#64,
       0x4c939b64e441ae27#64, 0x55b852781b9995a4#64) :=
  rfl

/-- Unambiguous deterministic lexing: `WrelaLex` maps each byte stream to at most
    one canonical token stream. -/
theorem wrelaLex_deterministic (bytes : List UInt8) (t1 t2 : List WTok)
    (h1 : WrelaLex bytes = some t1) (h2 : WrelaLex bytes = some t2) :
    t1 = t2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- Unambiguous deterministic unprinting. -/
theorem wrelaUnprint_deterministic (b d : List UInt8) (t1 t2 : List WTok)
    (h1 : WrelaUnprint b d = some t1) (h2 : WrelaUnprint b d = some t2) :
    t1 = t2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- `WrelaLex` strictly rejects floating-point literal `3.14`. -/
theorem wrelaLex_rejects_float_3_14 :
    WrelaLex (asciiBytes "require a < 3.14") = none :=
  rfl

/-- `WrelaLex` strictly rejects scientific floating-point literal `1e5`. -/
theorem wrelaLex_rejects_float_1e5 :
    WrelaLex (asciiBytes "require a < 1e5") = none :=
  rfl

/-- `WrelaLex` strictly rejects leading-dot floating-point literal `.5`. -/
theorem wrelaLex_rejects_leading_dot_float :
    WrelaLex (asciiBytes "require a < .5") = none :=
  rfl

/-- `WrelaLex` strictly rejects non-ASCII code bytes (UTF-8 `aé`). -/
theorem wrelaLex_rejects_non_ascii :
    WrelaLex [0x61, 0xC3, 0xA9] = none :=
  rfl

/-- Helper: encode a list of little-endian 64-bit words to bytes for concrete witnesses. -/
def wordsToBytesLE (ws : List Word) : List UInt8 :=
  ws.foldl (fun acc w => acc ++ encodeU64LE w) []

def digestWords (d : Digest) : List Word :=
  [d.1, d.2.1, d.2.2.1, d.2.2.2]

/-- Minimal valid spec source for concrete non-vacuity and tamper witnesses. -/
def witnessSpecSrc : List UInt8 :=
  asciiBytes "spec s { input a : U64 output y : U64 require a < 10 ensure y == a } deploy s { target(rv64im) }"

/-- Build minimal `BehaviorWire` bytes parameterized by comparison operator (`6` = `<`, `7` = `<=`). -/
def mkWitnessBehTlv (cmpOp : Word) : List UInt8 :=
  let ds := digestWords (kwDigest "s")
  let da := digestWords (kwDigest "a")
  let dy := digestWords (kwDigest "y")
  -- Item tag 3 (`spec s`): 0 vocabs, 0 params, 1 input (a:U64), 0 entropies, 1 output (y:U64),
  -- 1 require (a <cmpOp> 10), 1 ensure (y == a), 0 hypers, tie=0 (any)
  let itemBody : List Word :=
    [3#64] ++ ds ++ [0#64, 0#64, 1#64] ++ da ++ [0#64, 0#64, 0#64, 1#64] ++ dy ++ [0#64, 0#64,
     1#64, 57#64, cmpOp, 3#64] ++ da ++ [0#64, 10#64,
     1#64, 57#64, 4#64, 3#64] ++ dy ++ [3#64] ++ da ++ [0#64, 0#64]
  let hdr : List Word :=
    [3#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
     1#64, BitVec.ofNat 64 itemBody.length] ++ itemBody
  wordsToBytesLE hdr

/-- Build minimal `DeployWire` bytes parameterized by target index (`0` = `rv64im`, `1` = `rv64im_zbb`). -/
def mkWitnessDepTlv (tgtIdx : Word) : List UInt8 :=
  let ds := digestWords (kwDigest "s")
  let clause : List Word := [5#64, 0#64, tgtIdx, 0#64]
  let ws : List Word :=
    [0#64, 64#64, 1#64, 0#64, 0#64, 256#64, 1#64, 0#64,
     0#64, 1#64] ++ ds ++ [1#64, BitVec.ofNat 64 clause.length] ++ clause
  wordsToBytesLE ws

section WitnessTheorems
set_option maxRecDepth 16384

/-- Concrete operator regression: changing `<` to `<=` changes the printed witness. -/
theorem wrelaUnprint_lt_ne_le :
    WrelaUnprint (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 0#64) ≠
    WrelaUnprint (mkWitnessBehTlv 7#64) (mkWitnessDepTlv 0#64) := by
  intro h
  have hEq : (WrelaUnprint (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 0#64) ==
              WrelaUnprint (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 0#64)) = true := rfl
  have hNe : (WrelaUnprint (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 0#64) ==
              WrelaUnprint (mkWitnessBehTlv 7#64) (mkWitnessDepTlv 0#64)) = false := rfl
  rw [← h, hEq] at hNe
  exact Bool.noConfusion hNe

/-- Non-vacuity witness: the honest minimal spec passes `WrelaRoundtrip`. -/
theorem wrelaRoundtrip_accepts_witness :
    WrelaRoundtrip witnessSpecSrc (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 0#64) = true :=
  rfl

/-- Cheat #1 soundness: tampering `<` (op 6) to `<=` (op 7) in `behavior.tlv` fails `WrelaRoundtrip`. -/
theorem wrelaRoundtrip_rejects_lt_to_le_tamper :
    WrelaRoundtrip witnessSpecSrc (mkWitnessBehTlv 7#64) (mkWitnessDepTlv 0#64) = false :=
  rfl

/-- Deploy sensitivity: tampering `target(rv64im)` to `target(rv64im_zbb)` in `deploy.tlv` fails `WrelaRoundtrip`. -/
theorem wrelaRoundtrip_rejects_deploy_tamper :
    WrelaRoundtrip witnessSpecSrc (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 1#64) = false :=
  rfl

/-- Float witness: a spec containing float literal `3.14` fails `WrelaRoundtrip`. -/
theorem wrelaRoundtrip_rejects_float_3_14 :
    WrelaRoundtrip
      (asciiBytes "spec s { input a : U64 output y : U64 require a < 3.14 ensure y == a }")
      (mkWitnessBehTlv 6#64) (mkWitnessDepTlv 0#64) = false :=
  rfl

/-- Cheat #2 impossibility: NO RV64IM binary that returns `x10 = 1#64` on a float-`3.14`
    source input can satisfy `RoundtripBinarySound`. -/
theorem roundtripBinarySound_rejects_float_cheat (words : List InstWord) (bound : CostBound)
    (hAcceptsFloat :
      let inp : RoundtripInput :=
        { srcBytes  := asciiBytes "spec s { input a : U64 output y : U64 require a < 3.14 ensure y == a }"
          vocabSrcs := []
          behTlv    := mkWitnessBehTlv 6#64
          depTlv    := mkWitnessDepTlv 0#64
          childTlvs := [] }
      ∀ steps s',
        stepN steps (initRoundtripState words inp) = some s' →
        s'.pc = HALT_ADDR →
        s'.getReg .x10 = 1#64) :
    ¬ RoundtripBinarySound words bound := by
  intro hSound
  let inp : RoundtripInput :=
    { srcBytes  := asciiBytes "spec s { input a : U64 output y : U64 require a < 3.14 ensure y == a }"
      vocabSrcs := []
      behTlv    := mkWitnessBehTlv 6#64
      depTlv    := mkWitnessDepTlv 0#64
      childTlvs := [] }
  have hValid : inp.valid := by decide
  obtain ⟨steps, s', hStep, hPc, _, hX10⟩ :=
    hSound.2.2 inp hValid (fun _ => 0#64) (fun _ => .es16)
  have hOne : s'.getReg .x10 = 1#64 := hAcceptsFloat steps s' hStep hPc
  have hFalse : WrelaRoundtripBundle inp = false := wrelaRoundtrip_rejects_float_3_14
  rw [hFalse] at hX10
  simp only [Bool.false_eq_true, ↓reduceIte] at hX10
  rw [hOne] at hX10
  exact absurd hX10 (by decide)

/-- Cheat #3 impossibility: NO RV64IM binary that ignores `deploy.tlv` tampering
    (returning `x10 = 1#64` on a mismatched `deploy.tlv`) can satisfy `RoundtripBinarySound`. -/
theorem roundtripBinarySound_rejects_nodeploy_cheat (words : List InstWord) (bound : CostBound)
    (hIgnoresDeploy :
      let inp : RoundtripInput :=
        { srcBytes  := witnessSpecSrc
          vocabSrcs := []
          behTlv    := mkWitnessBehTlv 6#64
          depTlv    := mkWitnessDepTlv 1#64
          childTlvs := [] }
      ∀ steps s',
        stepN steps (initRoundtripState words inp) = some s' →
        s'.pc = HALT_ADDR →
        s'.getReg .x10 = 1#64) :
    ¬ RoundtripBinarySound words bound := by
  intro hSound
  let inp : RoundtripInput :=
    { srcBytes  := witnessSpecSrc
      vocabSrcs := []
      behTlv    := mkWitnessBehTlv 6#64
      depTlv    := mkWitnessDepTlv 1#64
      childTlvs := [] }
  have hValid : inp.valid := by decide
  obtain ⟨steps, s', hStep, hPc, _, hX10⟩ :=
    hSound.2.2 inp hValid (fun _ => 0#64) (fun _ => .es16)
  have hOne : s'.getReg .x10 = 1#64 := hIgnoresDeploy steps s' hStep hPc
  have hFalse : WrelaRoundtripBundle inp = false := wrelaRoundtrip_rejects_deploy_tamper
  rw [hFalse] at hX10
  simp only [Bool.false_eq_true, ↓reduceIte] at hX10
  rw [hOne] at hX10
  exact absurd hX10 (by decide)

end WitnessTheorems

end WrelaCore.Grammar
