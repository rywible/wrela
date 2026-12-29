/-
  WrelaTargets.Isa.WasmTarget: Tier 0B Designated `wasm_int` Private-ABI Target
  Binding, Verified Fixed Frame-Adapter Profile, and Law-Carrying `TargetMachine`
  Instantiation.

  Provides:
  1. Page-aligned private linear-memory layout (`WasmPrivateLayout`) with 8 pairwise
     disjoint, bounds-checked half-open regions (`header`, `state`, `input`, `output`,
     `effect`, `entropy`, `secret`, `scratch`), plus concrete `compactPrivateLayout`
     and `standardPrivateLayout` (36 pages, 1 MiB input/output).
  2. Canonical binary framing wire ABI codecs (`encodeWasmFrameHeader`,
     `decodeWasmFrameHeader`, `encodeWasmPureFrame`, `decodeWasmPureReply`,
     `encodeWasmMachineFrame`, `decodeWasmMachineReply`) with proved round-trip laws,
     length bounds, malformed-frame rejections, and secret-region exclusion from public
     output frames.
  3. Algebraic linear-memory region read/write/store lemmas enabling fast symbolic
     universal proofs without expanding multi-megabyte arrays in the Lean kernel.
  4. Designated private-ABI application contract (`WasmAppContract`,
     `validatePrivateApp`, `TotalCorrectWasmPrivate`, `WithinBudgetWasmPrivate`,
     `NonVacuousWasmPrivate`) binding exact raw `.wasm` bytes (import-free, single
     non-shared exported `"memory"`, exact `"handle_frame"` / `"wrela_entry"` signature).
  5. Separate restricted fixed frame-adapter profile (`WasmFrameAdapterProfile`,
     `decodeAdapterModule`, `validateFixedAdapter`) strictly for the host-pinned
     `frame_adapter.wasm` (permitting ONLY `wasi_snapshot_preview1.{fd_read, fd_write,
     proc_exit}` + `app.{memory, handle_frame}`, re-exporting `app.memory` as `"memory"`),
     with `app_cannot_use_adapter_profile` and forbidden-WASI refutations.
  6. Explicit host launch policy (`WasmHostLaunchPolicy`) and projection theorem
     (`adapter_transport_projection_sound`) proving exact equivalence between preloaded
     framed adapter transport and direct `Wasm.execModule` on the raw application bytes.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom `axiom` (only `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide`, ZERO `bv_decide`, ZERO `unsafe`, ZERO `partial`,
      ZERO `implemented_by`, ZERO `Float`.
-/
import WrelaCore.Core.Canonical
import WrelaCore.TargetMachine
import WrelaTargets.Isa.Wasm

namespace WrelaTargets.Isa.WasmTarget

open WrelaTargets.Isa.Wasm

/-! ## 1. Profile Constants & Page-Aligned Private Memory Layout -/

/-- Version identifier for the designated `wasm_int` private-ABI target binding. -/
def WASM_TARGET_ABI_VERSION : Nat := 1

/-- Canonical 4-byte framing magic in little-endian (`0x57524631`). -/
def WASM_FRAME_MAGIC : BitVec 32 := 0x57524631#32

/-- Canonical request frame header length in bytes (`[magic, mode, in_len, state_len]`). -/
def WASM_REQ_HEADER_BYTES : Nat := 16

/-- Canonical response frame header length in bytes (`[magic, status, out_len, state_len, eff_len]`). -/
def WASM_RESP_HEADER_BYTES : Nat := 20

/-- Minimum header-region size accommodating req header (0x00..0x0F), resp header (0x20..0x33),
    and adapter WASI iovec/nread scratch (0x40..0x53). -/
def WASM_HEADER_MIN_BYTES : Nat := 96

/-- Execution profile discriminator separating import-free private applications from the
    host-pinned fixed WASI frame adapter. -/
inductive WasmExecProfile where
  | wasm_int_private
  | wasm_frame_adapter
  deriving DecidableEq, BEq, Repr

/-- Half-open linear memory byte interval `[base, base + len)`. -/
structure MemRegion where
  base : Nat
  len  : Nat
  deriving DecidableEq, BEq, Repr

def MemRegion.endAddr (r : MemRegion) : Nat := r.base + r.len

def MemRegion.contains (r : MemRegion) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr < r.base + r.len

def MemRegion.Disjoint (a b : MemRegion) : Prop :=
  a.endAddr ≤ b.base ∨ b.endAddr ≤ a.base

def MemRegion.Within (r : MemRegion) (limit : Nat) : Prop :=
  r.endAddr ≤ limit

def MemRegion.disjointBool (a b : MemRegion) : Bool :=
  decide (a.endAddr ≤ b.base) || decide (b.endAddr ≤ a.base)

def MemRegion.withinBool (r : MemRegion) (limit : Nat) : Bool :=
  decide (r.endAddr ≤ limit)

theorem MemRegion.disjointBool_eq_true_iff (a b : MemRegion) :
    a.disjointBool b = true ↔ a.Disjoint b := by
  simp [MemRegion.disjointBool, MemRegion.Disjoint]

theorem MemRegion.withinBool_eq_true_iff (r : MemRegion) (limit : Nat) :
    r.withinBool limit = true ↔ r.Within limit := by
  simp [MemRegion.withinBool, MemRegion.Within]

theorem MemRegion.disjoint_symm {a b : MemRegion} (h : a.Disjoint b) : b.Disjoint a :=
  h.elim Or.inr Or.inl

theorem MemRegion.disjoint_no_overlap {a b : MemRegion} (h : a.Disjoint b) (addr : Nat) :
    ¬ (a.contains addr ∧ b.contains addr) := by
  rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
  unfold MemRegion.Disjoint MemRegion.endAddr at h
  omega

theorem MemRegion.disjoint_not_contains {a b : MemRegion} (h : a.Disjoint b) {addr : Nat}
    (ha : a.contains addr) : ¬ b.contains addr :=
  fun hb => MemRegion.disjoint_no_overlap h addr ⟨ha, hb⟩

/-- Pairwise disjointness over a list of half-open memory regions. -/
def PairwiseDisjoint : List MemRegion → Prop
  | [] => True
  | r :: rs => (∀ r' ∈ rs, r.Disjoint r') ∧ PairwiseDisjoint rs

def pairwiseDisjointBool : List MemRegion → Bool
  | [] => true
  | r :: rs => rs.all (fun r' => r.disjointBool r') && pairwiseDisjointBool rs

theorem pairwiseDisjointBool_eq_true_iff (rs : List MemRegion) :
    pairwiseDisjointBool rs = true ↔ PairwiseDisjoint rs := by
  induction rs with
  | nil => simp [pairwiseDisjointBool, PairwiseDisjoint]
  | cons r rest ih =>
    simp only [pairwiseDisjointBool, PairwiseDisjoint, Bool.and_eq_true, List.all_eq_true, ih]
    constructor
    · rintro ⟨hall, hrest⟩
      exact ⟨fun r' hr' => (MemRegion.disjointBool_eq_true_iff r r').mp (hall r' hr'), hrest⟩
    · rintro ⟨hall, hrest⟩
      exact ⟨fun r' hr' => (MemRegion.disjointBool_eq_true_iff r r').mpr (hall r' hr'), hrest⟩

/-- Page-aligned private-ABI linear memory layout with 8 disjoint half-open regions. -/
structure WasmPrivateLayout where
  pages         : Nat
  headerRegion  : MemRegion
  stateRegion   : MemRegion
  inputRegion   : MemRegion
  outputRegion  : MemRegion
  effectRegion  : MemRegion
  entropyRegion : MemRegion
  secretRegion  : MemRegion
  scratchRegion : MemRegion
  deriving DecidableEq, BEq, Repr

def WasmPrivateLayout.memBytes (l : WasmPrivateLayout) : Nat :=
  l.pages * WASM_PAGE_SIZE

def WasmPrivateLayout.regions (l : WasmPrivateLayout) : List MemRegion :=
  [ l.headerRegion
  , l.stateRegion
  , l.inputRegion
  , l.outputRegion
  , l.effectRegion
  , l.entropyRegion
  , l.secretRegion
  , l.scratchRegion ]

/-- Constitutional validity predicate for a page-aligned private Wasm memory layout:
    bounded non-zero page count, minimum framing header size, every region inside
    `memBytes`, and all 8 regions pairwise disjoint. -/
structure WasmPrivateLayout.Valid (l : WasmPrivateLayout) : Prop where
  pagesPos        : 1 ≤ l.pages
  pagesBounded    : l.pages ≤ MAX_WASM_PAGES
  headerMinBytes  : WASM_HEADER_MIN_BYTES ≤ l.headerRegion.len
  headerBaseZero  : l.headerRegion.base = 0
  allWithinMem    : ∀ r ∈ l.regions, r.Within l.memBytes
  allDisjoint     : PairwiseDisjoint l.regions

def WasmPrivateLayout.checkValid (l : WasmPrivateLayout) : Bool :=
  decide (1 ≤ l.pages) &&
  decide (l.pages ≤ MAX_WASM_PAGES) &&
  decide (WASM_HEADER_MIN_BYTES ≤ l.headerRegion.len) &&
  decide (l.headerRegion.base = 0) &&
  l.regions.all (fun r => r.withinBool l.memBytes) &&
  pairwiseDisjointBool l.regions

theorem WasmPrivateLayout.checkValid_eq_true_iff (l : WasmPrivateLayout) :
    l.checkValid = true ↔ l.Valid := by
  unfold WasmPrivateLayout.checkValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
             MemRegion.withinBool_eq_true_iff, pairwiseDisjointBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro hv
    exact ⟨⟨⟨⟨⟨hv.pagesPos, hv.pagesBounded⟩, hv.headerMinBytes⟩, hv.headerBaseZero⟩,
            hv.allWithinMem⟩, hv.allDisjoint⟩

/-- Compact 2-page (128 KiB) private-ABI layout. -/
def compactPrivateLayout : WasmPrivateLayout :=
  { pages         := 2
    headerRegion  := { base := 0x00000, len := 0x01000 }
    stateRegion   := { base := 0x01000, len := 0x01000 }
    inputRegion   := { base := 0x02000, len := 0x04000 }
    outputRegion  := { base := 0x06000, len := 0x04000 }
    effectRegion  := { base := 0x0A000, len := 0x02000 }
    entropyRegion := { base := 0x0C000, len := 0x02000 }
    secretRegion  := { base := 0x0E000, len := 0x02000 }
    scratchRegion := { base := 0x10000, len := 0x10000 } }

/-- Standard 36-page (2.25 MiB) private-ABI layout supporting 1 MiB input & 1 MiB output
    frames with pinned framing addresses plus dedicated entropy, secret, and
    scratch regions. -/
def standardPrivateLayout : WasmPrivateLayout :=
  { pages         := 36
    headerRegion  := { base := 0x000000, len := 0x001000 }
    stateRegion   := { base := 0x001000, len := 0x001000 }
    inputRegion   := { base := 0x002000, len := 0x100000 }
    outputRegion  := { base := 0x104000, len := 0x100000 }
    effectRegion  := { base := 0x206000, len := 0x004000 }
    entropyRegion := { base := 0x20A000, len := 0x004000 }
    secretRegion  := { base := 0x20E000, len := 0x004000 }
    scratchRegion := { base := 0x212000, len := 0x02E000 } }

theorem compactPrivateLayout_valid : compactPrivateLayout.Valid :=
  (compactPrivateLayout.checkValid_eq_true_iff).mp (by decide)

theorem standardPrivateLayout_valid : standardPrivateLayout.Valid :=
  (standardPrivateLayout.checkValid_eq_true_iff).mp (by decide)

/-! ### Derived Disjointness & Bounds Corollaries for Any Valid Layout -/

theorem WasmPrivateLayout.Valid.header_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.headerRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.state_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.stateRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.input_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.inputRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.output_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.outputRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.effect_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.effectRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.entropy_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.entropyRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.secret_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.secretRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.scratch_within {l : WasmPrivateLayout} (hv : l.Valid) :
    l.scratchRegion.Within l.memBytes :=
  hv.allWithinMem _ (by simp [WasmPrivateLayout.regions])

theorem WasmPrivateLayout.Valid.header_disjoint_secret {l : WasmPrivateLayout} (hv : l.Valid) :
    l.headerRegion.Disjoint l.secretRegion :=
  hv.allDisjoint.1 _ (by simp)

theorem WasmPrivateLayout.Valid.state_disjoint_secret {l : WasmPrivateLayout} (hv : l.Valid) :
    l.stateRegion.Disjoint l.secretRegion :=
  hv.allDisjoint.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.input_disjoint_secret {l : WasmPrivateLayout} (hv : l.Valid) :
    l.inputRegion.Disjoint l.secretRegion :=
  hv.allDisjoint.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.output_disjoint_secret {l : WasmPrivateLayout} (hv : l.Valid) :
    l.outputRegion.Disjoint l.secretRegion :=
  hv.allDisjoint.2.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.effect_disjoint_secret {l : WasmPrivateLayout} (hv : l.Valid) :
    l.effectRegion.Disjoint l.secretRegion :=
  hv.allDisjoint.2.2.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.entropy_disjoint_secret {l : WasmPrivateLayout} (hv : l.Valid) :
    l.entropyRegion.Disjoint l.secretRegion :=
  hv.allDisjoint.2.2.2.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.secret_disjoint_scratch {l : WasmPrivateLayout} (hv : l.Valid) :
    l.secretRegion.Disjoint l.scratchRegion :=
  hv.allDisjoint.2.2.2.2.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.state_disjoint_input {l : WasmPrivateLayout} (hv : l.Valid) :
    l.stateRegion.Disjoint l.inputRegion :=
  hv.allDisjoint.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.input_disjoint_output {l : WasmPrivateLayout} (hv : l.Valid) :
    l.inputRegion.Disjoint l.outputRegion :=
  hv.allDisjoint.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.input_disjoint_entropy {l : WasmPrivateLayout} (hv : l.Valid) :
    l.inputRegion.Disjoint l.entropyRegion :=
  hv.allDisjoint.2.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.state_disjoint_entropy {l : WasmPrivateLayout} (hv : l.Valid) :
    l.stateRegion.Disjoint l.entropyRegion :=
  hv.allDisjoint.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.state_disjoint_output {l : WasmPrivateLayout} (hv : l.Valid) :
    l.stateRegion.Disjoint l.outputRegion :=
  hv.allDisjoint.2.1 _ (by simp)

theorem WasmPrivateLayout.Valid.output_disjoint_effect {l : WasmPrivateLayout} (hv : l.Valid) :
    l.outputRegion.Disjoint l.effectRegion :=
  hv.allDisjoint.2.2.2.1 _ (by simp)

/-! ## 2. Canonical Binary Framing ABI Codecs & Proved Laws -/

/-- Explicit ABI wire decoding/encoding errors. -/
inductive AbiErr where
  | badMagic (got : BitVec 32)
  | wrongMode (expected actual : BitVec 32)
  | badHeaderLength (expected actual : Nat)
  | truncated
  | trailingBytes
  | inputTooLarge (len cap : Nat)
  | stateTooLarge (len cap : Nat)
  | outputTooLarge (len cap : Nat)
  | effectTooLarge (len cap : Nat)
  | nonZeroStateInPureFrame (len : Nat)
  deriving DecidableEq, BEq, Repr

/-- Encode a 32-bit value in canonical little-endian byte order (4 bytes). -/
def encodeU32LE (v : BitVec 32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

/-- Decode 4 little-endian bytes into a `BitVec 32`. -/
def decodeU32LE : List UInt8 → Except AbiErr (BitVec 32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let n := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
    .ok (BitVec.ofNat 32 n, rest)
  | _ => .error .truncated

/-- Encode a 64-bit value in canonical little-endian byte order (8 bytes). -/
def encodeU64LE (v : BitVec 64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 4294967296) % 256)
  , UInt8.ofNat ((n / 1099511627776) % 256)
  , UInt8.ofNat ((n / 281474976710656) % 256)
  , UInt8.ofNat ((n / 72057594037927936) % 256) ]

/-- Decode 8 little-endian bytes into a `BitVec 64`. -/
def decodeU64LE : List UInt8 → Except AbiErr (BitVec 64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let n := b0.toNat
           + b1.toNat * 256
           + b2.toNat * 65536
           + b3.toNat * 16777216
           + b4.toNat * 4294967296
           + b5.toNat * 1099511627776
           + b6.toNat * 281474976710656
           + b7.toNat * 72057594037927936
    .ok (BitVec.ofNat 64 n, rest)
  | _ => .error .truncated

private theorem uint8_ofNat_mod256_toNat (k : Nat) :
    (UInt8.ofNat (k % 256)).toNat = k % 256 := by
  have h : k % 256 < 256 := Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt h]

theorem encodeU32LE_length (v : BitVec 32) : (encodeU32LE v).length = 4 := rfl

theorem encodeU64LE_length (v : BitVec 64) : (encodeU64LE v).length = 8 := rfl

theorem decodeU32LE_encodeU32LE (v : BitVec 32) (rest : List UInt8) :
    decodeU32LE (encodeU32LE v ++ rest) = .ok (v, rest) := by
  unfold encodeU32LE decodeU32LE
  simp only [List.cons_append, List.nil_append, uint8_ofNat_mod256_toNat]
  have hv : v.toNat < 2 ^ 32 := v.isLt
  have hrec : v.toNat % 256 + v.toNat / 256 % 256 * 256 +
              v.toNat / 65536 % 256 * 65536 + v.toNat / 16777216 % 256 * 16777216 = v.toNat := by
    omega
  rw [hrec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem decodeU64LE_encodeU64LE (v : BitVec 64) (rest : List UInt8) :
    decodeU64LE (encodeU64LE v ++ rest) = .ok (v, rest) := by
  unfold encodeU64LE decodeU64LE
  simp only [List.cons_append, List.nil_append, uint8_ofNat_mod256_toNat]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  have hrec : v.toNat % 256 +
              v.toNat / 256 % 256 * 256 +
              v.toNat / 65536 % 256 * 65536 +
              v.toNat / 16777216 % 256 * 16777216 +
              v.toNat / 4294967296 % 256 * 4294967296 +
              v.toNat / 1099511627776 % 256 * 1099511627776 +
              v.toNat / 281474976710656 % 256 * 281474976710656 +
              v.toNat / 72057594037927936 % 256 * 72057594037927936 = v.toNat := by
    omega
  rw [hrec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Canonical 16-byte private-ABI request frame header. -/
structure WasmFrameHeader where
  magic    : BitVec 32 := WASM_FRAME_MAGIC
  mode     : BitVec 32
  inLen    : BitVec 32
  stateLen : BitVec 32
  deriving DecidableEq, BEq, Repr

def encodeWasmFrameHeader (h : WasmFrameHeader) : List UInt8 :=
  encodeU32LE h.magic ++ encodeU32LE h.mode ++ encodeU32LE h.inLen ++ encodeU32LE h.stateLen

def decodeWasmFrameHeaderPrefix (bs : List UInt8) :
    Except AbiErr (WasmFrameHeader × List UInt8) := do
  let (magic, r1) ← decodeU32LE bs
  if magic != WASM_FRAME_MAGIC then
    .error (.badMagic magic)
  else do
    let (mode, r2) ← decodeU32LE r1
    let (inLen, r3) ← decodeU32LE r2
    let (stateLen, r4) ← decodeU32LE r3
    return ({ magic := magic, mode := mode, inLen := inLen, stateLen := stateLen }, r4)

def decodeWasmFrameHeader (bs : List UInt8) : Except AbiErr WasmFrameHeader :=
  if bs.length != WASM_REQ_HEADER_BYTES then
    .error (.badHeaderLength WASM_REQ_HEADER_BYTES bs.length)
  else do
    let (hdr, rest) ← decodeWasmFrameHeaderPrefix bs
    if !rest.isEmpty then .error .trailingBytes
    else return hdr

theorem encodeWasmFrameHeader_length (h : WasmFrameHeader) :
    (encodeWasmFrameHeader h).length = WASM_REQ_HEADER_BYTES := by
  simp [encodeWasmFrameHeader, encodeU32LE_length, WASM_REQ_HEADER_BYTES]

theorem decodeWasmFrameHeaderPrefix_encode (h : WasmFrameHeader) (rest : List UInt8)
    (hmagic : h.magic = WASM_FRAME_MAGIC) :
    decodeWasmFrameHeaderPrefix (encodeWasmFrameHeader h ++ rest) = .ok (h, rest) := by
  cases h with
  | mk magic mode inLen stateLen =>
    dsimp only at hmagic
    subst hmagic
    unfold encodeWasmFrameHeader decodeWasmFrameHeaderPrefix
    simp only [List.append_assoc]
    rw [decodeU32LE_encodeU32LE WASM_FRAME_MAGIC]
    simp only [bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [decodeU32LE_encodeU32LE mode]
    dsimp only
    rw [decodeU32LE_encodeU32LE inLen]
    dsimp only
    rw [decodeU32LE_encodeU32LE stateLen]
    rfl

theorem decodeWasmFrameHeader_encodeWasmFrameHeader (h : WasmFrameHeader)
    (hmagic : h.magic = WASM_FRAME_MAGIC) :
    decodeWasmFrameHeader (encodeWasmFrameHeader h) = .ok h := by
  unfold decodeWasmFrameHeader
  rw [encodeWasmFrameHeader_length]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hp := decodeWasmFrameHeaderPrefix_encode h [] hmagic
  simp only [List.append_nil] at hp
  rw [hp]
  rfl

theorem decodeWasmFrameHeader_rejects_bad_magic (h : WasmFrameHeader)
    (hbad : h.magic ≠ WASM_FRAME_MAGIC) :
    decodeWasmFrameHeader (encodeWasmFrameHeader h) = .error (.badMagic h.magic) := by
  unfold decodeWasmFrameHeader
  rw [encodeWasmFrameHeader_length]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold encodeWasmFrameHeader decodeWasmFrameHeaderPrefix
  simp only [List.append_assoc]
  rw [decodeU32LE_encodeU32LE h.magic]
  have hbne : (h.magic != WASM_FRAME_MAGIC) = true := bne_iff_ne.mpr hbad
  simp [bind, Except.bind, hbne]

theorem decodeWasmFrameHeader_rejects_wrong_length (bs : List UInt8)
    (hlen : bs.length ≠ WASM_REQ_HEADER_BYTES) :
    decodeWasmFrameHeader bs = .error (.badHeaderLength WASM_REQ_HEADER_BYTES bs.length) := by
  unfold decodeWasmFrameHeader
  have hbne : (bs.length != WASM_REQ_HEADER_BYTES) = true := bne_iff_ne.mpr hlen
  simp [hbne]

/-- Canonical 20-byte private-ABI response frame header. -/
structure WasmRespHeader where
  magic    : BitVec 32 := WASM_FRAME_MAGIC
  status   : BitVec 32
  outLen   : BitVec 32
  stateLen : BitVec 32
  effLen   : BitVec 32
  deriving DecidableEq, BEq, Repr

def encodeWasmRespHeader (h : WasmRespHeader) : List UInt8 :=
  encodeU32LE h.magic ++ encodeU32LE h.status ++ encodeU32LE h.outLen ++
  encodeU32LE h.stateLen ++ encodeU32LE h.effLen

def decodeWasmRespHeaderPrefix (bs : List UInt8) :
    Except AbiErr (WasmRespHeader × List UInt8) := do
  let (magic, r1) ← decodeU32LE bs
  if magic != WASM_FRAME_MAGIC then
    .error (.badMagic magic)
  else do
    let (status, r2) ← decodeU32LE r1
    let (outLen, r3) ← decodeU32LE r2
    let (stateLen, r4) ← decodeU32LE r3
    let (effLen, r5) ← decodeU32LE r4
    return ({ magic := magic, status := status, outLen := outLen,
              stateLen := stateLen, effLen := effLen }, r5)

theorem encodeWasmRespHeader_length (h : WasmRespHeader) :
    (encodeWasmRespHeader h).length = WASM_RESP_HEADER_BYTES := by
  simp [encodeWasmRespHeader, encodeU32LE_length, WASM_RESP_HEADER_BYTES]

theorem decodeWasmRespHeaderPrefix_encode (h : WasmRespHeader) (rest : List UInt8)
    (hmagic : h.magic = WASM_FRAME_MAGIC) :
    decodeWasmRespHeaderPrefix (encodeWasmRespHeader h ++ rest) = .ok (h, rest) := by
  cases h with
  | mk magic status outLen stateLen effLen =>
    dsimp only at hmagic
    subst hmagic
    unfold encodeWasmRespHeader decodeWasmRespHeaderPrefix
    simp only [List.append_assoc]
    rw [decodeU32LE_encodeU32LE WASM_FRAME_MAGIC]
    simp only [bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [decodeU32LE_encodeU32LE status]
    dsimp only
    rw [decodeU32LE_encodeU32LE outLen]
    dsimp only
    rw [decodeU32LE_encodeU32LE stateLen]
    dsimp only
    rw [decodeU32LE_encodeU32LE effLen]
    rfl

def splitExactAbi (n : Nat) (bs : List UInt8) :
    Except AbiErr (List UInt8 × List UInt8) :=
  if bs.length < n then .error .truncated
  else .ok (bs.take n, bs.drop n)

private theorem splitExactAbi_append (xs rest : List UInt8) :
    splitExactAbi xs.length (xs ++ rest) = .ok (xs, rest) := by
  simp [splitExactAbi]

/-- Pure-mode request frame (`mode = 0`, `stateLen = 0`). -/
structure WasmPureFrame where
  payload : List UInt8
  deriving DecidableEq, BEq, Repr

def encodeWasmPureFrame (layout : WasmPrivateLayout) (f : WasmPureFrame) :
    Except AbiErr (List UInt8) :=
  if f.payload.length > layout.inputRegion.len then
    .error (.inputTooLarge f.payload.length layout.inputRegion.len)
  else if f.payload.length ≥ 2 ^ 32 then
    .error (.inputTooLarge f.payload.length (2 ^ 32 - 1))
  else
    let hdr : WasmFrameHeader :=
      { magic := WASM_FRAME_MAGIC
        mode := 0#32
        inLen := BitVec.ofNat 32 f.payload.length
        stateLen := 0#32 }
    .ok (encodeWasmFrameHeader hdr ++ f.payload)

def decodeWasmPureFrame (layout : WasmPrivateLayout) (bs : List UInt8) :
    Except AbiErr WasmPureFrame := do
  let (hdr, r1) ← decodeWasmFrameHeaderPrefix bs
  if hdr.mode != 0#32 then
    .error (.wrongMode 0#32 hdr.mode)
  else if hdr.stateLen != 0#32 then
    .error (.nonZeroStateInPureFrame hdr.stateLen.toNat)
  else if hdr.inLen.toNat > layout.inputRegion.len then
    .error (.inputTooLarge hdr.inLen.toNat layout.inputRegion.len)
  else do
    let (payload, r2) ← splitExactAbi hdr.inLen.toNat r1
    if !r2.isEmpty then .error .trailingBytes
    else return { payload := payload }

/-- Pure-mode response frame (`stateLen = 0`). -/
structure WasmPureReply where
  status  : BitVec 32
  output  : List UInt8
  effects : List UInt8
  deriving DecidableEq, BEq, Repr

def encodeWasmPureReply (layout : WasmPrivateLayout) (r : WasmPureReply) :
    Except AbiErr (List UInt8) :=
  if r.output.length > layout.outputRegion.len then
    .error (.outputTooLarge r.output.length layout.outputRegion.len)
  else if r.output.length ≥ 2 ^ 32 then
    .error (.outputTooLarge r.output.length (2 ^ 32 - 1))
  else if r.effects.length > layout.effectRegion.len then
    .error (.effectTooLarge r.effects.length layout.effectRegion.len)
  else if r.effects.length ≥ 2 ^ 32 then
    .error (.effectTooLarge r.effects.length (2 ^ 32 - 1))
  else
    let hdr : WasmRespHeader :=
      { magic := WASM_FRAME_MAGIC
        status := r.status
        outLen := BitVec.ofNat 32 r.output.length
        stateLen := 0#32
        effLen := BitVec.ofNat 32 r.effects.length }
    .ok (encodeWasmRespHeader hdr ++ r.output ++ r.effects)

def decodeWasmPureReply (layout : WasmPrivateLayout) (bs : List UInt8) :
    Except AbiErr WasmPureReply := do
  let (hdr, r1) ← decodeWasmRespHeaderPrefix bs
  if hdr.stateLen != 0#32 then
    .error (.nonZeroStateInPureFrame hdr.stateLen.toNat)
  else if hdr.outLen.toNat > layout.outputRegion.len then
    .error (.outputTooLarge hdr.outLen.toNat layout.outputRegion.len)
  else if hdr.effLen.toNat > layout.effectRegion.len then
    .error (.effectTooLarge hdr.effLen.toNat layout.effectRegion.len)
  else do
    let (outBytes, r2) ← splitExactAbi hdr.outLen.toNat r1
    let (effBytes, r3) ← splitExactAbi hdr.effLen.toNat r2
    if !r3.isEmpty then .error .trailingBytes
    else return { status := hdr.status, output := outBytes, effects := effBytes }

/-- Machine-mode request frame (`mode = 1`, explicit public state + input). -/
structure WasmMachineFrame where
  state : List UInt8
  input : List UInt8
  deriving DecidableEq, BEq, Repr

def encodeWasmMachineFrame (layout : WasmPrivateLayout) (f : WasmMachineFrame) :
    Except AbiErr (List UInt8) :=
  if f.state.length > layout.stateRegion.len then
    .error (.stateTooLarge f.state.length layout.stateRegion.len)
  else if f.state.length ≥ 2 ^ 32 then
    .error (.stateTooLarge f.state.length (2 ^ 32 - 1))
  else if f.input.length > layout.inputRegion.len then
    .error (.inputTooLarge f.input.length layout.inputRegion.len)
  else if f.input.length ≥ 2 ^ 32 then
    .error (.inputTooLarge f.input.length (2 ^ 32 - 1))
  else
    let hdr : WasmFrameHeader :=
      { magic := WASM_FRAME_MAGIC
        mode := 1#32
        inLen := BitVec.ofNat 32 f.input.length
        stateLen := BitVec.ofNat 32 f.state.length }
    .ok (encodeWasmFrameHeader hdr ++ f.state ++ f.input)

def decodeWasmMachineFrame (layout : WasmPrivateLayout) (bs : List UInt8) :
    Except AbiErr WasmMachineFrame := do
  let (hdr, r1) ← decodeWasmFrameHeaderPrefix bs
  if hdr.mode != 1#32 then
    .error (.wrongMode 1#32 hdr.mode)
  else if hdr.stateLen.toNat > layout.stateRegion.len then
    .error (.stateTooLarge hdr.stateLen.toNat layout.stateRegion.len)
  else if hdr.inLen.toNat > layout.inputRegion.len then
    .error (.inputTooLarge hdr.inLen.toNat layout.inputRegion.len)
  else do
    let (stBytes, r2) ← splitExactAbi hdr.stateLen.toNat r1
    let (inBytes, r3) ← splitExactAbi hdr.inLen.toNat r2
    if !r3.isEmpty then .error .trailingBytes
    else return { state := stBytes, input := inBytes }

/-- Machine-mode response frame (public postState + output + effects; NEVER secretRegion). -/
structure WasmMachineReply where
  status    : BitVec 32
  postState : List UInt8
  output    : List UInt8
  effects   : List UInt8
  deriving DecidableEq, BEq, Repr

def encodeWasmMachineReply (layout : WasmPrivateLayout) (r : WasmMachineReply) :
    Except AbiErr (List UInt8) :=
  if r.postState.length > layout.stateRegion.len then
    .error (.stateTooLarge r.postState.length layout.stateRegion.len)
  else if r.postState.length ≥ 2 ^ 32 then
    .error (.stateTooLarge r.postState.length (2 ^ 32 - 1))
  else if r.output.length > layout.outputRegion.len then
    .error (.outputTooLarge r.output.length layout.outputRegion.len)
  else if r.output.length ≥ 2 ^ 32 then
    .error (.outputTooLarge r.output.length (2 ^ 32 - 1))
  else if r.effects.length > layout.effectRegion.len then
    .error (.effectTooLarge r.effects.length layout.effectRegion.len)
  else if r.effects.length ≥ 2 ^ 32 then
    .error (.effectTooLarge r.effects.length (2 ^ 32 - 1))
  else
    let hdr : WasmRespHeader :=
      { magic := WASM_FRAME_MAGIC
        status := r.status
        outLen := BitVec.ofNat 32 r.output.length
        stateLen := BitVec.ofNat 32 r.postState.length
        effLen := BitVec.ofNat 32 r.effects.length }
    .ok (encodeWasmRespHeader hdr ++ r.postState ++ r.output ++ r.effects)

def decodeWasmMachineReply (layout : WasmPrivateLayout) (bs : List UInt8) :
    Except AbiErr WasmMachineReply := do
  let (hdr, r1) ← decodeWasmRespHeaderPrefix bs
  if hdr.stateLen.toNat > layout.stateRegion.len then
    .error (.stateTooLarge hdr.stateLen.toNat layout.stateRegion.len)
  else if hdr.outLen.toNat > layout.outputRegion.len then
    .error (.outputTooLarge hdr.outLen.toNat layout.outputRegion.len)
  else if hdr.effLen.toNat > layout.effectRegion.len then
    .error (.effectTooLarge hdr.effLen.toNat layout.effectRegion.len)
  else do
    let (stBytes, r2) ← splitExactAbi hdr.stateLen.toNat r1
    let (outBytes, r3) ← splitExactAbi hdr.outLen.toNat r2
    let (effBytes, r4) ← splitExactAbi hdr.effLen.toNat r3
    if !r4.isEmpty then .error .trailingBytes
    else return { status := hdr.status, postState := stBytes, output := outBytes, effects := effBytes }

private theorem bv32_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem decodeWasmPureFrame_encodeWasmPureFrame (layout : WasmPrivateLayout) (f : WasmPureFrame)
    (hcap : f.payload.length ≤ layout.inputRegion.len) (hu32 : f.payload.length < 2 ^ 32) :
    ∃ bs, encodeWasmPureFrame layout f = .ok bs ∧
      bs.length = WASM_REQ_HEADER_BYTES + f.payload.length ∧
      decodeWasmPureFrame layout bs = .ok f := by
  have hnot1 : ¬ (f.payload.length > layout.inputRegion.len) := by omega
  have hnot2 : ¬ (f.payload.length ≥ 2 ^ 32) := by omega
  let hdr : WasmFrameHeader :=
    { magic := WASM_FRAME_MAGIC, mode := 0#32, inLen := BitVec.ofNat 32 f.payload.length, stateLen := 0#32 }
  refine ⟨encodeWasmFrameHeader hdr ++ f.payload, ?_, ?_, ?_⟩
  · simp [encodeWasmPureFrame, hnot1, hnot2, hdr]
  · simp [encodeWasmFrameHeader_length]
  · unfold decodeWasmPureFrame
    rw [decodeWasmFrameHeaderPrefix_encode hdr f.payload rfl]
    simp only [bind, Except.bind, hdr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               bv32_ofNat_toNat_of_lt hu32, hnot1]
    have hs := splitExactAbi_append f.payload []
    simp only [List.append_nil] at hs
    rw [hs]
    rfl

theorem decodeWasmPureReply_encodeWasmPureReply (layout : WasmPrivateLayout) (r : WasmPureReply)
    (hout : r.output.length ≤ layout.outputRegion.len) (hout32 : r.output.length < 2 ^ 32)
    (heff : r.effects.length ≤ layout.effectRegion.len) (heff32 : r.effects.length < 2 ^ 32) :
    ∃ bs, encodeWasmPureReply layout r = .ok bs ∧
      bs.length = WASM_RESP_HEADER_BYTES + r.output.length + r.effects.length ∧
      decodeWasmPureReply layout bs = .ok r := by
  have hn1 : ¬ (r.output.length > layout.outputRegion.len) := by omega
  have hn2 : ¬ (r.output.length ≥ 2 ^ 32) := by omega
  have hn3 : ¬ (r.effects.length > layout.effectRegion.len) := by omega
  have hn4 : ¬ (r.effects.length ≥ 2 ^ 32) := by omega
  let hdr : WasmRespHeader :=
    { magic := WASM_FRAME_MAGIC, status := r.status,
      outLen := BitVec.ofNat 32 r.output.length, stateLen := 0#32,
      effLen := BitVec.ofNat 32 r.effects.length }
  refine ⟨encodeWasmRespHeader hdr ++ r.output ++ r.effects, ?_, ?_, ?_⟩
  · simp [encodeWasmPureReply, hn1, hn2, hn3, hn4, hdr]
  · simp [encodeWasmRespHeader_length, Nat.add_assoc]
  · unfold decodeWasmPureReply
    rw [List.append_assoc, decodeWasmRespHeaderPrefix_encode hdr (r.output ++ r.effects) rfl]
    simp only [bind, Except.bind, hdr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               bv32_ofNat_toNat_of_lt hout32, bv32_ofNat_toNat_of_lt heff32, hn1, hn3]
    rw [splitExactAbi_append r.output r.effects]
    dsimp only
    have hs := splitExactAbi_append r.effects []
    simp only [List.append_nil] at hs
    rw [hs]
    rfl

theorem decodeWasmMachineFrame_encodeWasmMachineFrame (layout : WasmPrivateLayout)
    (f : WasmMachineFrame)
    (hst : f.state.length ≤ layout.stateRegion.len) (hst32 : f.state.length < 2 ^ 32)
    (hin : f.input.length ≤ layout.inputRegion.len) (hin32 : f.input.length < 2 ^ 32) :
    ∃ bs, encodeWasmMachineFrame layout f = .ok bs ∧
      bs.length = WASM_REQ_HEADER_BYTES + f.state.length + f.input.length ∧
      decodeWasmMachineFrame layout bs = .ok f := by
  have hn1 : ¬ (f.state.length > layout.stateRegion.len) := by omega
  have hn2 : ¬ (f.state.length ≥ 2 ^ 32) := by omega
  have hn3 : ¬ (f.input.length > layout.inputRegion.len) := by omega
  have hn4 : ¬ (f.input.length ≥ 2 ^ 32) := by omega
  let hdr : WasmFrameHeader :=
    { magic := WASM_FRAME_MAGIC, mode := 1#32,
      inLen := BitVec.ofNat 32 f.input.length, stateLen := BitVec.ofNat 32 f.state.length }
  refine ⟨encodeWasmFrameHeader hdr ++ f.state ++ f.input, ?_, ?_, ?_⟩
  · simp [encodeWasmMachineFrame, hn1, hn2, hn3, hn4, hdr]
  · simp [encodeWasmFrameHeader_length, Nat.add_assoc]
  · unfold decodeWasmMachineFrame
    rw [List.append_assoc, decodeWasmFrameHeaderPrefix_encode hdr (f.state ++ f.input) rfl]
    simp only [bind, Except.bind, hdr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
               bv32_ofNat_toNat_of_lt hst32, bv32_ofNat_toNat_of_lt hin32, hn1, hn3]
    rw [splitExactAbi_append f.state f.input]
    dsimp only
    have hs := splitExactAbi_append f.input []
    simp only [List.append_nil] at hs
    rw [hs]
    rfl

theorem decodeWasmMachineReply_encodeWasmMachineReply (layout : WasmPrivateLayout)
    (r : WasmMachineReply)
    (hst : r.postState.length ≤ layout.stateRegion.len) (hst32 : r.postState.length < 2 ^ 32)
    (hout : r.output.length ≤ layout.outputRegion.len) (hout32 : r.output.length < 2 ^ 32)
    (heff : r.effects.length ≤ layout.effectRegion.len) (heff32 : r.effects.length < 2 ^ 32) :
    ∃ bs, encodeWasmMachineReply layout r = .ok bs ∧
      bs.length = WASM_RESP_HEADER_BYTES + r.postState.length + r.output.length + r.effects.length ∧
      decodeWasmMachineReply layout bs = .ok r := by
  have hn1 : ¬ (r.postState.length > layout.stateRegion.len) := by omega
  have hn2 : ¬ (r.postState.length ≥ 2 ^ 32) := by omega
  have hn3 : ¬ (r.output.length > layout.outputRegion.len) := by omega
  have hn4 : ¬ (r.output.length ≥ 2 ^ 32) := by omega
  have hn5 : ¬ (r.effects.length > layout.effectRegion.len) := by omega
  have hn6 : ¬ (r.effects.length ≥ 2 ^ 32) := by omega
  let hdr : WasmRespHeader :=
    { magic := WASM_FRAME_MAGIC, status := r.status,
      outLen := BitVec.ofNat 32 r.output.length,
      stateLen := BitVec.ofNat 32 r.postState.length,
      effLen := BitVec.ofNat 32 r.effects.length }
  refine ⟨encodeWasmRespHeader hdr ++ r.postState ++ r.output ++ r.effects, ?_, ?_, ?_⟩
  · simp [encodeWasmMachineReply, hn1, hn2, hn3, hn4, hn5, hn6, hdr]
  · simp [encodeWasmRespHeader_length, Nat.add_assoc]
  · unfold decodeWasmMachineReply
    rw [List.append_assoc, List.append_assoc,
        decodeWasmRespHeaderPrefix_encode hdr (r.postState ++ (r.output ++ r.effects)) rfl]
    simp only [bind, Except.bind, hdr,
               bv32_ofNat_toNat_of_lt hst32, bv32_ofNat_toNat_of_lt hout32,
               bv32_ofNat_toNat_of_lt heff32, hn1, hn3, hn5, ↓reduceIte]
    rw [splitExactAbi_append r.postState (r.output ++ r.effects)]
    dsimp only
    rw [splitExactAbi_append r.output r.effects]
    dsimp only
    have hs := splitExactAbi_append r.effects []
    simp only [List.append_nil] at hs
    rw [hs]
    rfl

/-- Trailing bytes after a canonical pure frame are strictly rejected. -/
theorem decodeWasmPureFrame_rejects_trailing (layout : WasmPrivateLayout) (f : WasmPureFrame)
    (extra : UInt8) (tail : List UInt8)
    (hcap : f.payload.length ≤ layout.inputRegion.len) (hu32 : f.payload.length < 2 ^ 32) :
    let hdr : WasmFrameHeader :=
      { magic := WASM_FRAME_MAGIC, mode := 0#32,
        inLen := BitVec.ofNat 32 f.payload.length, stateLen := 0#32 }
    decodeWasmPureFrame layout (encodeWasmFrameHeader hdr ++ f.payload ++ (extra :: tail)) =
      .error .trailingBytes := by
  intro hdr
  have hn1 : ¬ (f.payload.length > layout.inputRegion.len) := by omega
  unfold decodeWasmPureFrame
  rw [List.append_assoc, decodeWasmFrameHeaderPrefix_encode hdr (f.payload ++ (extra :: tail)) rfl]
  simp only [bind, Except.bind, hdr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
             bv32_ofNat_toNat_of_lt hu32, hn1]
  rw [splitExactAbi_append f.payload (extra :: tail)]
  rfl

/-- Oversized pure frames exceeding `layout.inputRegion.len` are strictly rejected. -/
theorem encodeWasmPureFrame_rejects_oversized (layout : WasmPrivateLayout) (f : WasmPureFrame)
    (hover : layout.inputRegion.len < f.payload.length) :
    encodeWasmPureFrame layout f = .error (.inputTooLarge f.payload.length layout.inputRegion.len) := by
  unfold encodeWasmPureFrame
  have h : f.payload.length > layout.inputRegion.len := hover
  simp [h]

/-- Pure-mode decoder strictly rejects machine-mode frames (`mode = 1`). -/
theorem decodeWasmPureFrame_rejects_machine_mode (layout : WasmPrivateLayout)
    (inLen stateLen : BitVec 32) (body : List UInt8) :
    decodeWasmPureFrame layout
      (encodeWasmFrameHeader { magic := WASM_FRAME_MAGIC, mode := 1#32, inLen := inLen, stateLen := stateLen } ++ body) =
      .error (.wrongMode 0#32 1#32) := by
  unfold decodeWasmPureFrame
  rw [decodeWasmFrameHeaderPrefix_encode _ body rfl]
  simp [bind, Except.bind]

/-! ## 3. Algebraic Linear-Memory Region Operations & Secret-Region Exclusion -/

/-- Write a list of bytes starting at `base` into linear memory `mem` (in-bounds only;
    preserves `mem.pages` and `mem.bytes.size`). -/
def writeBytes (mem : WasmMem) (base : Nat) : List UInt8 → WasmMem
  | [] => mem
  | b :: rest =>
    writeBytes { mem with bytes := mem.bytes.set! base b } (base + 1) rest

/-- Read `len` consecutive bytes starting at `base` from linear memory `mem`. -/
def readBytes (mem : WasmMem) (base : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => mem.bytes.getD base 0 :: readBytes mem (base + 1) n

theorem readBytes_length (mem : WasmMem) (base len : Nat) :
    (readBytes mem base len).length = len := by
  induction len generalizing base with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

theorem writeBytes_pages (mem : WasmMem) (base : Nat) (bs : List UInt8) :
    (writeBytes mem base bs).pages = mem.pages := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons b rest ih => exact ih _ _

theorem writeBytes_size (mem : WasmMem) (base : Nat) (bs : List UInt8) :
    (writeBytes mem base bs).bytes.size = mem.bytes.size := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons b rest ih =>
    simp only [writeBytes]
    rw [ih]
    simp [Array.set!, Array.size_setIfInBounds]

private theorem array_getD_setBang_ne (arr : Array UInt8) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (arr.set! i v).getD j 0 = arr.getD j 0 := by
  simp only [Array.set!, Array.setIfInBounds, Array.getD]
  split
  · rename_i hi
    by_cases hj : j < arr.size
    · simp [hj, Array.getElem_set_ne hi hj hne]
    · simp [hj]
  · rfl

private theorem array_getD_setBang_eq (arr : Array UInt8) (i : Nat) (v : UInt8) (hi : i < arr.size) :
    (arr.set! i v).getD i 0 = v := by
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte, Array.getD]
  simp [hi, Array.getElem_set_self]

theorem writeBytes_getD_outside (mem : WasmMem) (base : Nat) (bs : List UInt8) (idx : Nat)
    (hout : idx < base ∨ base + bs.length ≤ idx) :
    (writeBytes mem base bs).bytes.getD idx 0 = mem.bytes.getD idx 0 := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons b rest ih =>
    simp only [writeBytes]
    have hne : base ≠ idx := by simp only [List.length_cons] at hout; omega
    have hout' : idx < base + 1 ∨ (base + 1) + rest.length ≤ idx := by
      simp only [List.length_cons] at hout; omega
    rw [ih _ _ hout']
    exact array_getD_setBang_ne mem.bytes base idx b hne

theorem writeBytes_getD_inside (mem : WasmMem) (base : Nat) (bs : List UInt8) (k : Nat)
    (hfit : base + bs.length ≤ mem.bytes.size) (hk : k < bs.length) :
    (writeBytes mem base bs).bytes.getD (base + k) 0 = bs.getD k 0 := by
  induction bs generalizing mem base k with
  | nil => simp at hk
  | cons b rest ih =>
    simp only [writeBytes]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      rw [writeBytes_getD_outside _ (base + 1) rest base (Or.inl (by omega))]
      exact array_getD_setBang_eq mem.bytes base b (by simp at hfit; omega)
    | succ k' =>
      have hfit' : (base + 1) + rest.length ≤ (mem.bytes.set! base b).size := by
        simp only [Array.set!, Array.size_setIfInBounds]
        simp only [List.length_cons] at hfit; omega
      have hidx : base + (k' + 1) = (base + 1) + k' := by omega
      rw [hidx]
      have hk' : k' < rest.length := by simp at hk; omega
      rw [ih { mem with bytes := mem.bytes.set! base b } (base + 1) k' hfit' hk']
      simp

theorem readBytes_eq_of_pointwise (m1 m2 : WasmMem) (base len : Nat)
    (h : ∀ k, k < len → m1.bytes.getD (base + k) 0 = m2.bytes.getD (base + k) 0) :
    readBytes m1 base len = readBytes m2 base len := by
  induction len generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes]
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 1
    apply ih (base + 1)
    intro k hk
    have h1 := h (k + 1) (Nat.succ_lt_succ hk)
    have hidx : base + (k + 1) = (base + 1) + k := by omega
    rw [← hidx]
    exact h1

theorem readBytes_writeBytes_exact (mem : WasmMem) (base : Nat) (bs : List UInt8)
    (hfit : base + bs.length ≤ mem.bytes.size) :
    readBytes (writeBytes mem base bs) base bs.length = bs := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, writeBytes, readBytes]
    have h0 := writeBytes_getD_outside { mem with bytes := mem.bytes.set! base b } (base + 1) rest base (Or.inl (by omega))
    rw [h0, array_getD_setBang_eq mem.bytes base b (by simp at hfit; omega)]
    congr 1
    apply ih
    simp only [Array.set!, Array.size_setIfInBounds]
    simp only [List.length_cons] at hfit
    omega

theorem readBytes_writeBytes_disjoint (mem : WasmMem) (wBase rBase rLen : Nat) (bs : List UInt8)
    (hdisj : wBase + bs.length ≤ rBase ∨ rBase + rLen ≤ wBase) :
    readBytes (writeBytes mem wBase bs) rBase rLen = readBytes mem rBase rLen := by
  apply readBytes_eq_of_pointwise
  intro k hk
  apply writeBytes_getD_outside
  omega

/-- Two linear memories agree on every byte inside region `r`. -/
def MemAgreeOn (r : MemRegion) (m1 m2 : WasmMem) : Prop :=
  ∀ addr, r.contains addr → m1.bytes.getD addr 0 = m2.bytes.getD addr 0

/-- Two linear memories agree on every byte outside region `r`. -/
def MemAgreeOutside (r : MemRegion) (m1 m2 : WasmMem) : Prop :=
  ∀ addr, ¬ r.contains addr → m1.bytes.getD addr 0 = m2.bytes.getD addr 0

theorem readBytes_eq_of_agreeOutside {r : MemRegion} {m1 m2 : WasmMem}
    (hagree : MemAgreeOutside r m1 m2) (q : MemRegion) (hdisj : q.Disjoint r)
    (len : Nat) (hlen : len ≤ q.len) :
    readBytes m1 q.base len = readBytes m2 q.base len := by
  apply readBytes_eq_of_pointwise
  intro k hk
  apply hagree
  apply MemRegion.disjoint_not_contains hdisj
  exact ⟨by omega, by omega⟩

/-! ### Exact `storeBytesNat` / `loadBytesNat` Algebraic Lemmas -/

private theorem storeBytesNat_go_size (ea w : Nat) :
    ∀ (i remVal : Nat) (arr : Array UInt8),
      (WasmMem.storeBytesNat.go ea w i remVal arr).size = arr.size := by
  intro i remVal arr
  induction h : w - i generalizing i remVal arr with
  | zero =>
    unfold WasmMem.storeBytesNat.go
    have hnot : ¬ (i < w) := by omega
    simp [hnot]
  | succ k ih =>
    unfold WasmMem.storeBytesNat.go
    have hlt : i < w := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (remVal / 256) _ (by omega)]
    simp [Array.set!, Array.size_setIfInBounds]

private theorem storeBytesNat_go_getD_outside (ea w : Nat) (idx : Nat) :
    ∀ (i remVal : Nat) (arr : Array UInt8),
      (idx < ea + i ∨ ea + w ≤ idx) →
      (WasmMem.storeBytesNat.go ea w i remVal arr).getD idx 0 = arr.getD idx 0 := by
  intro i remVal arr hout
  induction h : w - i generalizing i remVal arr with
  | zero =>
    unfold WasmMem.storeBytesNat.go
    have hnot : ¬ (i < w) := by omega
    simp [hnot]
  | succ k ih =>
    unfold WasmMem.storeBytesNat.go
    have hlt : i < w := by omega
    simp only [hlt, ↓reduceIte]
    have hne : ea + i ≠ idx := by omega
    rw [ih (i + 1) (remVal / 256) _ (by omega) (by omega)]
    exact array_getD_setBang_ne arr (ea + i) idx _ hne

theorem storeBytesNat_size {mem mem' : WasmMem} {ea w v : Nat}
    (h : mem.storeBytesNat ea w v = .ok mem') :
    mem'.bytes.size = mem.bytes.size ∧ mem'.pages = mem.pages := by
  unfold WasmMem.storeBytesNat at h
  split at h
  · injection h with hEq
    subst hEq
    exact ⟨storeBytesNat_go_size ea w 0 v mem.bytes, rfl⟩
  · cases h

theorem storeBytesNat_getD_outside {mem mem' : WasmMem} {ea w v idx : Nat}
    (h : mem.storeBytesNat ea w v = .ok mem')
    (hout : idx < ea ∨ ea + w ≤ idx) :
    mem'.bytes.getD idx 0 = mem.bytes.getD idx 0 := by
  unfold WasmMem.storeBytesNat at h
  split at h
  · injection h with hEq
    subst hEq
    exact storeBytesNat_go_getD_outside ea w idx 0 v mem.bytes (by simpa using hout)
  · cases h

theorem storeBytesNat_readBytes_disjoint {mem mem' : WasmMem} {ea w v rBase rLen : Nat}
    (h : mem.storeBytesNat ea w v = .ok mem')
    (hdisj : ea + w ≤ rBase ∨ rBase + rLen ≤ ea) :
    readBytes mem' rBase rLen = readBytes mem rBase rLen := by
  apply readBytes_eq_of_pointwise
  intro k hk
  exact storeBytesNat_getD_outside h (by omega)

/-- Exact 8-byte little-endian `loadBytesNat` formula in terms of `getD`. -/
theorem loadBytesNat_8 (mem : WasmMem) (ea : Nat) (hfit : ea + 8 ≤ mem.bytes.size) :
    mem.loadBytesNat ea 8 =
      .ok ((mem.bytes.getD ea 0).toNat
         + (mem.bytes.getD (ea + 1) 0).toNat * 256
         + (mem.bytes.getD (ea + 2) 0).toNat * 65536
         + (mem.bytes.getD (ea + 3) 0).toNat * 16777216
         + (mem.bytes.getD (ea + 4) 0).toNat * 4294967296
         + (mem.bytes.getD (ea + 5) 0).toNat * 1099511627776
         + (mem.bytes.getD (ea + 6) 0).toNat * 281474976710656
         + (mem.bytes.getD (ea + 7) 0).toNat * 72057594037927936) := by
  unfold WasmMem.loadBytesNat
  simp only [hfit, ↓reduceIte, WasmMem.loadBytesNat.go, Nat.add_zero]
  apply congrArg Except.ok
  omega

/-- Loading 8 bytes from a region written with `encodeU64LE x` yields exact `x.toNat`. -/
theorem loadBytesNat_8_writeBytes_u64 (mem : WasmMem) (ea : Nat) (x : BitVec 64)
    (hfit : ea + 8 ≤ mem.bytes.size) :
    (writeBytes mem ea (encodeU64LE x)).loadBytesNat ea 8 = .ok x.toNat := by
  have hsz : (writeBytes mem ea (encodeU64LE x)).bytes.size = mem.bytes.size :=
    writeBytes_size mem ea (encodeU64LE x)
  rw [loadBytesNat_8 _ ea (by omega)]
  have hlen : (encodeU64LE x).length = 8 := rfl
  have hfit' : ea + (encodeU64LE x).length ≤ mem.bytes.size := by rw [hlen]; exact hfit
  have h0 := writeBytes_getD_inside mem ea (encodeU64LE x) 0 hfit' (by rw [hlen]; omega)
  have h1 := writeBytes_getD_inside mem ea (encodeU64LE x) 1 hfit' (by rw [hlen]; omega)
  have h2 := writeBytes_getD_inside mem ea (encodeU64LE x) 2 hfit' (by rw [hlen]; omega)
  have h3 := writeBytes_getD_inside mem ea (encodeU64LE x) 3 hfit' (by rw [hlen]; omega)
  have h4 := writeBytes_getD_inside mem ea (encodeU64LE x) 4 hfit' (by rw [hlen]; omega)
  have h5 := writeBytes_getD_inside mem ea (encodeU64LE x) 5 hfit' (by rw [hlen]; omega)
  have h6 := writeBytes_getD_inside mem ea (encodeU64LE x) 6 hfit' (by rw [hlen]; omega)
  have h7 := writeBytes_getD_inside mem ea (encodeU64LE x) 7 hfit' (by rw [hlen]; omega)
  rw [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have e0 : (encodeU64LE x).getD 0 0 = UInt8.ofNat (x.toNat % 256) := rfl
  have e1 : (encodeU64LE x).getD 1 0 = UInt8.ofNat ((x.toNat / 256) % 256) := rfl
  have e2 : (encodeU64LE x).getD 2 0 = UInt8.ofNat ((x.toNat / 65536) % 256) := rfl
  have e3 : (encodeU64LE x).getD 3 0 = UInt8.ofNat ((x.toNat / 16777216) % 256) := rfl
  have e4 : (encodeU64LE x).getD 4 0 = UInt8.ofNat ((x.toNat / 4294967296) % 256) := rfl
  have e5 : (encodeU64LE x).getD 5 0 = UInt8.ofNat ((x.toNat / 1099511627776) % 256) := rfl
  have e6 : (encodeU64LE x).getD 6 0 = UInt8.ofNat ((x.toNat / 281474976710656) % 256) := rfl
  have e7 : (encodeU64LE x).getD 7 0 = UInt8.ofNat ((x.toNat / 72057594037927936) % 256) := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  simp only [uint8_ofNat_mod256_toNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  apply congrArg Except.ok
  omega

/-- Storing an 8-byte `BitVec 64` via `storeBytesNat` succeeds when in-bounds and produces
    exact `encodeU64LE x` on `readBytes`. -/
theorem storeBytesNat_8_u64_readBytes (mem : WasmMem) (ea : Nat) (x : BitVec 64)
    (hfit : ea + 8 ≤ mem.bytes.size) :
    ∃ mem', mem.storeBytesNat ea 8 x.toNat = .ok mem' ∧
      mem'.bytes.size = mem.bytes.size ∧
      mem'.pages = mem.pages ∧
      readBytes mem' ea 8 = encodeU64LE x ∧
      (∀ idx, idx < ea ∨ ea + 8 ≤ idx → mem'.bytes.getD idx 0 = mem.bytes.getD idx 0) := by
  refine ⟨{ mem with bytes := WasmMem.storeBytesNat.go ea 8 0 x.toNat mem.bytes }, ?_, ?_, rfl, ?_, ?_⟩
  · unfold WasmMem.storeBytesNat
    simp [hfit]
  · exact storeBytesNat_go_size ea 8 0 x.toNat mem.bytes
  · -- Unfold the 8 deterministic store steps and read each of the 8 bytes
    let a0 := mem.bytes
    let a1 := a0.set! (ea + 0) (UInt8.ofNat (x.toNat % 256))
    let a2 := a1.set! (ea + 1) (UInt8.ofNat (x.toNat / 256 % 256))
    let a3 := a2.set! (ea + 2) (UInt8.ofNat (x.toNat / 65536 % 256))
    let a4 := a3.set! (ea + 3) (UInt8.ofNat (x.toNat / 16777216 % 256))
    let a5 := a4.set! (ea + 4) (UInt8.ofNat (x.toNat / 4294967296 % 256))
    let a6 := a5.set! (ea + 5) (UInt8.ofNat (x.toNat / 1099511627776 % 256))
    let a7 := a6.set! (ea + 6) (UInt8.ofNat (x.toNat / 281474976710656 % 256))
    let a8 := a7.set! (ea + 7) (UInt8.ofNat (x.toNat / 72057594037927936 % 256))
    have hgo : WasmMem.storeBytesNat.go ea 8 0 x.toNat mem.bytes = a8 := by
      have s0 : WasmMem.storeBytesNat.go ea 8 0 x.toNat a0 = WasmMem.storeBytesNat.go ea 8 1 (x.toNat / 256) a1 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        rfl
      have s1 : WasmMem.storeBytesNat.go ea 8 1 (x.toNat / 256) a1 = WasmMem.storeBytesNat.go ea 8 2 (x.toNat / 65536) a2 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (1 : Nat) < 8 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
      have s2 : WasmMem.storeBytesNat.go ea 8 2 (x.toNat / 65536) a2 = WasmMem.storeBytesNat.go ea 8 3 (x.toNat / 16777216) a3 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (2 : Nat) < 8 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
      have s3 : WasmMem.storeBytesNat.go ea 8 3 (x.toNat / 16777216) a3 = WasmMem.storeBytesNat.go ea 8 4 (x.toNat / 4294967296) a4 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (3 : Nat) < 8 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
      have s4 : WasmMem.storeBytesNat.go ea 8 4 (x.toNat / 4294967296) a4 = WasmMem.storeBytesNat.go ea 8 5 (x.toNat / 1099511627776) a5 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (4 : Nat) < 8 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
      have s5 : WasmMem.storeBytesNat.go ea 8 5 (x.toNat / 1099511627776) a5 = WasmMem.storeBytesNat.go ea 8 6 (x.toNat / 281474976710656) a6 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (5 : Nat) < 8 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
      have s6 : WasmMem.storeBytesNat.go ea 8 6 (x.toNat / 281474976710656) a6 = WasmMem.storeBytesNat.go ea 8 7 (x.toNat / 72057594037927936) a7 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (6 : Nat) < 8 by decide, ↓reduceIte, Nat.div_div_eq_div_mul]; rfl
      have s7 : WasmMem.storeBytesNat.go ea 8 7 (x.toNat / 72057594037927936) a7 = WasmMem.storeBytesNat.go ea 8 8 (x.toNat / 72057594037927936 / 256) a8 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp only [show (7 : Nat) < 8 by decide, ↓reduceIte]; rfl
      have s8 : WasmMem.storeBytesNat.go ea 8 8 (x.toNat / 72057594037927936 / 256) a8 = a8 := by
        conv => lhs; unfold WasmMem.storeBytesNat.go
        simp
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8]
    rw [hgo]
    have hsz1 : a1.size = mem.bytes.size := by simp [a1, a0, Array.size_setIfInBounds]
    have hsz2 : a2.size = mem.bytes.size := by simp [a2, Array.size_setIfInBounds, hsz1]
    have hsz3 : a3.size = mem.bytes.size := by simp [a3, Array.size_setIfInBounds, hsz2]
    have hsz4 : a4.size = mem.bytes.size := by simp [a4, Array.size_setIfInBounds, hsz3]
    have hsz5 : a5.size = mem.bytes.size := by simp [a5, Array.size_setIfInBounds, hsz4]
    have hsz6 : a6.size = mem.bytes.size := by simp [a6, Array.size_setIfInBounds, hsz5]
    have hsz7 : a7.size = mem.bytes.size := by simp [a7, Array.size_setIfInBounds, hsz6]
    simp only [readBytes, encodeU64LE]
    have g0 : a8.getD ea 0 = UInt8.ofNat (x.toNat % 256) := by
      dsimp only [a8, a7, a6, a5, a4, a3, a2, a1]
      rw [array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega)]
      simpa [a0] using array_getD_setBang_eq mem.bytes ea _ (by omega)
    have g1 : a8.getD (ea + 1) 0 = UInt8.ofNat (x.toNat / 256 % 256) := by
      dsimp only [a8, a7, a6, a5, a4, a3, a2]
      rw [array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega)]
      exact array_getD_setBang_eq a1 (ea + 1) _ (by omega)
    have g2 : a8.getD (ea + 1 + 1) 0 = UInt8.ofNat (x.toNat / 65536 % 256) := by
      have hidx : ea + 1 + 1 = ea + 2 := by omega
      rw [hidx]; dsimp only [a8, a7, a6, a5, a4, a3]
      rw [array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega)]
      exact array_getD_setBang_eq a2 (ea + 2) _ (by omega)
    have g3 : a8.getD (ea + 1 + 1 + 1) 0 = UInt8.ofNat (x.toNat / 16777216 % 256) := by
      have hidx : ea + 1 + 1 + 1 = ea + 3 := by omega
      rw [hidx]; dsimp only [a8, a7, a6, a5, a4]
      rw [array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega)]
      exact array_getD_setBang_eq a3 (ea + 3) _ (by omega)
    have g4 : a8.getD (ea + 1 + 1 + 1 + 1) 0 = UInt8.ofNat (x.toNat / 4294967296 % 256) := by
      have hidx : ea + 1 + 1 + 1 + 1 = ea + 4 := by omega
      rw [hidx]; dsimp only [a8, a7, a6, a5]
      rw [array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega),
          array_getD_setBang_ne _ _ _ _ (by omega)]
      exact array_getD_setBang_eq a4 (ea + 4) _ (by omega)
    have g5 : a8.getD (ea + 1 + 1 + 1 + 1 + 1) 0 = UInt8.ofNat (x.toNat / 1099511627776 % 256) := by
      have hidx : ea + 1 + 1 + 1 + 1 + 1 = ea + 5 := by omega
      rw [hidx]; dsimp only [a8, a7, a6]
      rw [array_getD_setBang_ne _ _ _ _ (by omega), array_getD_setBang_ne _ _ _ _ (by omega)]
      exact array_getD_setBang_eq a5 (ea + 5) _ (by omega)
    have g6 : a8.getD (ea + 1 + 1 + 1 + 1 + 1 + 1) 0 = UInt8.ofNat (x.toNat / 281474976710656 % 256) := by
      have hidx : ea + 1 + 1 + 1 + 1 + 1 + 1 = ea + 6 := by omega
      rw [hidx]; dsimp only [a8, a7]
      rw [array_getD_setBang_ne _ _ _ _ (by omega)]
      exact array_getD_setBang_eq a6 (ea + 6) _ (by omega)
    have g7 : a8.getD (ea + 1 + 1 + 1 + 1 + 1 + 1 + 1) 0 = UInt8.ofNat (x.toNat / 72057594037927936 % 256) := by
      have hidx : ea + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ea + 7 := by omega
      rw [hidx]; dsimp only [a8]
      exact array_getD_setBang_eq a7 (ea + 7) _ (by omega)
    rw [g0, g1, g2, g3, g4, g5, g6, g7]
  · intro idx hout
    exact storeBytesNat_go_getD_outside ea 8 idx 0 x.toNat mem.bytes (by simpa using hout)

/-- Stage public state, input payload, and explicit entropy into a private layout memory.
    Never modifies `secretRegion`. -/
def preparePrivateMem (layout : WasmPrivateLayout) (baseMem : WasmMem)
    (stateBytes inputBytes entropyBytes : List UInt8) : WasmMem :=
  let m1 := writeBytes baseMem layout.stateRegion.base stateBytes
  let m2 := writeBytes m1 layout.inputRegion.base inputBytes
  writeBytes m2 layout.entropyRegion.base entropyBytes

theorem preparePrivateMem_size (layout : WasmPrivateLayout) (baseMem : WasmMem)
    (stateBytes inputBytes entropyBytes : List UInt8) :
    (preparePrivateMem layout baseMem stateBytes inputBytes entropyBytes).bytes.size =
      baseMem.bytes.size := by
  simp [preparePrivateMem, writeBytes_size]

theorem preparePrivateMem_pages (layout : WasmPrivateLayout) (baseMem : WasmMem)
    (stateBytes inputBytes entropyBytes : List UInt8) :
    (preparePrivateMem layout baseMem stateBytes inputBytes entropyBytes).pages =
      baseMem.pages := by
  simp [preparePrivateMem, writeBytes_pages]

/-- Preparing public state, input, and entropy regions NEVER alters any byte in `secretRegion`. -/
theorem preparePrivateMem_preserves_secret {layout : WasmPrivateLayout} (hv : layout.Valid)
    (baseMem : WasmMem) (stateBytes inputBytes entropyBytes : List UInt8)
    (hst : stateBytes.length ≤ layout.stateRegion.len)
    (hin : inputBytes.length ≤ layout.inputRegion.len)
    (hent : entropyBytes.length ≤ layout.entropyRegion.len) :
    readBytes (preparePrivateMem layout baseMem stateBytes inputBytes entropyBytes)
      layout.secretRegion.base layout.secretRegion.len =
    readBytes baseMem layout.secretRegion.base layout.secretRegion.len := by
  unfold preparePrivateMem
  have h1 := hv.entropy_disjoint_secret
  have h2 := hv.input_disjoint_secret
  have h3 := hv.state_disjoint_secret
  unfold MemRegion.Disjoint MemRegion.endAddr at h1 h2 h3
  rw [readBytes_writeBytes_disjoint _ _ _ _ _ (by omega)]
  rw [readBytes_writeBytes_disjoint _ _ _ _ _ (by omega)]
  rw [readBytes_writeBytes_disjoint _ _ _ _ _ (by omega)]

/-- Extract the public machine reply strictly from `stateRegion`, `outputRegion`, and
    `effectRegion` — `secretRegion` is structurally excluded. -/
def extractPublicReplyMem (layout : WasmPrivateLayout) (mem : WasmMem)
    (status : BitVec 32) (stateLen outLen effLen : Nat) : WasmMachineReply :=
  { status    := status
    postState := readBytes mem layout.stateRegion.base stateLen
    output    := readBytes mem layout.outputRegion.base outLen
    effects   := readBytes mem layout.effectRegion.base effLen }

/-- **Secret-Region Exclusion Theorem**: For any valid private layout, arbitrary mutations
    inside `secretRegion` NEVER affect the extracted public reply or its encoded wire frame! -/
theorem public_reply_independent_of_secret_region {layout : WasmPrivateLayout} (hv : layout.Valid)
    {m1 m2 : WasmMem} (hagree : MemAgreeOutside layout.secretRegion m1 m2)
    (status : BitVec 32) (stateLen outLen effLen : Nat)
    (hst : stateLen ≤ layout.stateRegion.len)
    (hout : outLen ≤ layout.outputRegion.len)
    (heff : effLen ≤ layout.effectRegion.len) :
    extractPublicReplyMem layout m1 status stateLen outLen effLen =
      extractPublicReplyMem layout m2 status stateLen outLen effLen ∧
    encodeWasmMachineReply layout (extractPublicReplyMem layout m1 status stateLen outLen effLen) =
      encodeWasmMachineReply layout (extractPublicReplyMem layout m2 status stateLen outLen effLen) := by
  have heq : extractPublicReplyMem layout m1 status stateLen outLen effLen =
      extractPublicReplyMem layout m2 status stateLen outLen effLen := by
    unfold extractPublicReplyMem
    rw [readBytes_eq_of_agreeOutside hagree layout.stateRegion hv.state_disjoint_secret stateLen hst]
    rw [readBytes_eq_of_agreeOutside hagree layout.outputRegion hv.output_disjoint_secret outLen hout]
    rw [readBytes_eq_of_agreeOutside hagree layout.effectRegion hv.effect_disjoint_secret effLen heff]
  exact ⟨heq, congrArg (encodeWasmMachineReply layout) heq⟩

/-! ## 4. Designated Private Application Contract (`WasmAppContract`) -/

/-- Permitted scalar entry signatures for designated private-ABI `wasm_int` applications. -/
inductive WasmEntrySig where
  | i32PairToI32
  | i64PairToI64
  deriving DecidableEq, BEq, Repr

def WasmEntrySig.toFuncType : WasmEntrySig → FuncType
  | .i32PairToI32 => { params := [.i32, .i32], results := [.i32] }
  | .i64PairToI64 => { params := [.i64, .i64], results := [.i64] }

/-- Designated private-ABI `wasm_int` application target contract. -/
structure WasmAppContract where
  profile        : WasmExecProfile := .wasm_int_private
  layout         : WasmPrivateLayout
  entryName      : String := "handle_frame"
  entrySig       : WasmEntrySig := .i32PairToI32
  expectedDigest : Option (List UInt8) := none
  fuelLimit      : Nat
  costBound      : WasmCostVec
  deriving DecidableEq, BEq, Repr

/-- Explicit structural rejection categories for `validatePrivateApp`. -/
inductive WasmAppValidationErr where
  | wrongProfile
  | invalidLayout
  | invalidEntryName (name : String)
  | digestMismatch
  | decodeFailed (err : DecodeErr)
  | validateFailed (err : ValidateErr)
  | missingMemory
  | memoryPagesMismatch (expected actualMin actualMax : Nat)
  | missingMemoryExport
  | missingEntryExport (name : String)
  | wrongEntrySignature (expected actual : FuncType)
  | unexpectedExport (name : String)
  deriving DecidableEq, BEq, Repr

/-- Validate exact raw `.wasm` bytes against a designated private-ABI `WasmAppContract`.
    Strictly enforces:
    - `profile == .wasm_int_private` (cannot use adapter profile)
    - valid pairwise-disjoint `WasmPrivateLayout`
    - designated entry name (`"handle_frame"` or `"wrela_entry"`)
    - optional pinned artifact digest match
    - `Wasm.decodeModule` (strictly import-free, no start/table/global/data/multi-memory/
      shared-memory/float/SIMD/atomics/`memory.grow`/`call_indirect`/trailing bytes)
    - `Wasm.validateModule` (full stack, control, alignment, local/func bounds)
    - exact fixed bounded non-shared memory `(pages, pages)` matching `c.layout.pages`
    - exports strictly `{"memory" -> mem 0, c.entryName -> func fidx}` with exact signature. -/
def checkAllowedAppExports (entryName : String) :
    List Export → Except WasmAppValidationErr Unit
  | [] => .ok ()
  | e :: rest =>
    if e.name ≠ "memory" ∧ e.name ≠ entryName then
      .error (.unexpectedExport e.name)
    else
      checkAllowedAppExports entryName rest

def validatePrivateAppBody (c : WasmAppContract) (rawBytes : List UInt8) :
    Except WasmAppValidationErr ValidatedModule :=
  match Wasm.decodeModule rawBytes with
  | .error e => .error (.decodeFailed e)
  | .ok m =>
    match Wasm.validateModule m with
    | .error e => .error (.validateFailed e)
    | .ok vm =>
      match m.memory with
      | none => .error .missingMemory
      | some lim =>
        if lim.minPages ≠ c.layout.pages ∨ lim.maxPages ≠ c.layout.pages then
          .error (.memoryPagesMismatch c.layout.pages lim.minPages lim.maxPages)
        else
          match checkAllowedAppExports c.entryName m.exports with
          | .error e => .error e
          | .ok () =>
            match m.exports.find? (fun e => e.name == "memory") with
            | some { desc := .mem 0, .. } =>
              match Wasm.findExportedFunc m c.entryName with
              | none => .error (.missingEntryExport c.entryName)
              | some fidx =>
                match Wasm.funcTypeOf? m fidx with
                | none => .error (.missingEntryExport c.entryName)
                | some actualTy =>
                  if actualTy ≠ c.entrySig.toFuncType then
                    .error (.wrongEntrySignature c.entrySig.toFuncType actualTy)
                  else
                    .ok vm
            | _ => .error .missingMemoryExport

def validatePrivateApp (c : WasmAppContract) (rawBytes : List UInt8)
    (actualDigest : Option (List UInt8) := none) :
    Except WasmAppValidationErr ValidatedModule :=
  if c.profile ≠ .wasm_int_private then
    .error .wrongProfile
  else if !c.layout.checkValid then
    .error .invalidLayout
  else if c.entryName ≠ "handle_frame" ∧ c.entryName ≠ "wrela_entry" then
    .error (.invalidEntryName c.entryName)
  else
    match c.expectedDigest with
    | some expD =>
      match actualDigest with
      | some actD =>
        if actD ≠ expD then .error .digestMismatch
        else validatePrivateAppBody c rawBytes
      | none => .error .digestMismatch
    | none => validatePrivateAppBody c rawBytes

/-- **Profile Separation Theorem**: A private application CANNOT request the restricted
    fixed frame-adapter profile (`wasm_frame_adapter`). -/
theorem app_cannot_use_adapter_profile (c : WasmAppContract) (rawBytes : List UInt8)
    (actualDigest : Option (List UInt8))
    (hprof : c.profile = .wasm_frame_adapter) :
    validatePrivateApp c rawBytes actualDigest = .error .wrongProfile := by
  unfold validatePrivateApp
  simp [hprof]

/-- Helper: `Wasm.validateModule m = .ok vm` always yields `vm.mod = m`. -/
private theorem validateModule_mod_eq {m : WasmModule} {vm : ValidatedModule}
    (hval : Wasm.validateModule m = .ok vm) : vm.mod = m := by
  unfold Wasm.validateModule at hval
  simp only [bind, Except.bind, pure, Except.pure] at hval
  split at hval
  · cases hval
  · split at hval
    · cases hval
    · split at hval
      · split at hval
        · cases hval
        · split at hval
          · cases hval
          · split at hval
            · cases hval
            · injection hval with hEq; rw [← hEq]
      · split at hval
        · cases hval
        · split at hval
          · cases hval
          · split at hval
            · cases hval
            · split at hval
              · cases hval
              · split at hval
                · cases hval
                · injection hval with hEq; rw [← hEq]

private theorem validatePrivateAppBody_implies {c : WasmAppContract} {rawBytes : List UInt8}
    {vm : ValidatedModule}
    (h : validatePrivateAppBody c rawBytes = .ok vm) :
    Wasm.decodeModule rawBytes = .ok vm.mod ∧ Wasm.validateModule vm.mod = .ok vm := by
  unfold validatePrivateAppBody at h
  cases hdec : Wasm.decodeModule rawBytes with
  | error _ => rw [hdec] at h; cases h
  | ok m =>
    rw [hdec] at h; dsimp only at h
    cases hval : Wasm.validateModule m with
    | error _ => rw [hval] at h; cases h
    | ok vm' =>
      rw [hval] at h; dsimp only at h
      have hmod : vm'.mod = m := validateModule_mod_eq hval
      have hvmEq : vm' = vm := by
        cases hm : m.memory with
        | none => rw [hm] at h; cases h
        | some lim =>
          rw [hm] at h; dsimp only at h
          split at h
          · cases h
          · cases hchk : checkAllowedAppExports c.entryName m.exports with
            | error _ => rw [hchk] at h; cases h
            | ok _ =>
              rw [hchk] at h; dsimp only at h
              cases hme : m.exports.find? (fun e => e.name == "memory") with
              | none => rw [hme] at h; cases h
              | some me =>
                rw [hme] at h
                cases me with
                | mk mename medesc =>
                  cases medesc with
                  | func _ => cases h
                  | mem idx =>
                    cases idx with
                    | succ _ => cases h
                    | zero =>
                      cases hfe : Wasm.findExportedFunc m c.entryName with
                      | none => rw [hfe] at h; cases h
                      | some fidx =>
                        rw [hfe] at h; dsimp only at h
                        cases hft : Wasm.funcTypeOf? m fidx with
                        | none => rw [hft] at h; cases h
                        | some aty =>
                          rw [hft] at h; dsimp only at h
                          by_cases hty : aty = c.entrySig.toFuncType
                          · simp only [hty, ne_eq, not_true_eq_false, ↓reduceIte] at h
                            injection h
                          · simp only [hty, ne_eq, not_false_eq_true, ↓reduceIte] at h
                            cases h
      subst hvmEq
      rw [hmod]
      exact ⟨rfl, hval⟩

/-- Successful `validatePrivateApp` strictly implies valid layout, canonical `Wasm.decodeModule`,
    and full `Wasm.validateModule` on the exact raw `.wasm` bytes. -/
theorem validatePrivateApp_implies_decode_and_validate {c : WasmAppContract}
    {rawBytes : List UInt8} {actualDigest : Option (List UInt8)} {vm : ValidatedModule}
    (h : validatePrivateApp c rawBytes actualDigest = .ok vm) :
    c.profile = .wasm_int_private ∧
    c.layout.Valid ∧
    Wasm.decodeModule rawBytes = .ok vm.mod ∧
    Wasm.validateModule vm.mod = .ok vm := by
  unfold validatePrivateApp at h
  cases hprof : c.profile with
  | wasm_frame_adapter => simp [hprof] at h
  | wasm_int_private =>
    simp only [hprof, ne_eq, not_true_eq_false, ↓reduceIte] at h
    cases hlay : c.layout.checkValid with
    | false => simp [hlay] at h
    | true =>
      have hlayV : c.layout.Valid := (c.layout.checkValid_eq_true_iff).mp hlay
      simp only [hlay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · refine ⟨rfl, hlayV, ?_⟩
        cases hexp : c.expectedDigest with
        | none =>
          rw [hexp] at h
          exact validatePrivateAppBody_implies h
        | some expD =>
          rw [hexp] at h
          cases hact : actualDigest with
          | none => rw [hact] at h; cases h
          | some actD =>
            rw [hact] at h
            by_cases hne : actD = expD
            · simp only [hne, not_true_eq_false, ↓reduceIte] at h
              exact validatePrivateAppBody_implies h
            · simp only [hne, not_false_eq_true, ↓reduceIte] at h
              cases h

/-- `validatePrivateApp` strictly rejects any module with a digest mismatch. -/
theorem validatePrivateApp_rejects_digest_mismatch (c : WasmAppContract)
    (rawBytes expD actD : List UInt8)
    (hprof : c.profile = .wasm_int_private)
    (hlay : c.layout.Valid)
    (hname : c.entryName = "handle_frame" ∨ c.entryName = "wrela_entry")
    (hexp : c.expectedDigest = some expD)
    (hne : actD ≠ expD) :
    validatePrivateApp c rawBytes (some actD) = .error .digestMismatch := by
  unfold validatePrivateApp
  have hlayB : c.layout.checkValid = true := (c.layout.checkValid_eq_true_iff).mpr hlay
  have hnameNot : ¬ (c.entryName ≠ "handle_frame" ∧ c.entryName ≠ "wrela_entry") := by
    rcases hname with h | h <;> simp [h]
  simp only [hprof, hlayB, hnameNot, hexp, hne, ne_eq, not_true_eq_false,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte, not_false_eq_true]

/-- `validatePrivateApp` strictly rejects any module containing an import section (section ID 2). -/
theorem validatePrivateApp_rejects_imports (c : WasmAppContract) (payload : List UInt8)
    (hprof : c.profile = .wasm_int_private)
    (hlay : c.layout.Valid)
    (hname : c.entryName = "handle_frame" ∨ c.entryName = "wrela_entry")
    (hdig : c.expectedDigest = none) :
    validatePrivateApp c (WASM_MAGIC ++ WASM_VERSION ++ (0x02 :: payload)) =
      .error (.decodeFailed .forbiddenImportSection) := by
  unfold validatePrivateApp validatePrivateAppBody
  have hlayB : c.layout.checkValid = true := (c.layout.checkValid_eq_true_iff).mpr hlay
  have hnameNot : ¬ (c.entryName ≠ "handle_frame" ∧ c.entryName ≠ "wrela_entry") := by
    rcases hname with h | h <;> simp [h]
  rw [decode_rejects_imports]
  simp only [hprof, hlayB, hnameNot, hdig, ne_eq, not_true_eq_false,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- `validatePrivateApp` strictly rejects any module containing a start section (section ID 8). -/
theorem validatePrivateApp_rejects_start_section (c : WasmAppContract) (payload : List UInt8)
    (hprof : c.profile = .wasm_int_private)
    (hlay : c.layout.Valid)
    (hname : c.entryName = "handle_frame" ∨ c.entryName = "wrela_entry")
    (hdig : c.expectedDigest = none) :
    validatePrivateApp c (WASM_MAGIC ++ WASM_VERSION ++ (0x08 :: payload)) =
      .error (.decodeFailed .forbiddenStartSection) := by
  unfold validatePrivateApp validatePrivateAppBody
  have hlayB : c.layout.checkValid = true := (c.layout.checkValid_eq_true_iff).mpr hlay
  have hnameNot : ¬ (c.entryName ≠ "handle_frame" ∧ c.entryName ≠ "wrela_entry") := by
    rcases hname with h | h <;> simp [h]
  have hstart := (decode_rejects_forbidden_features payload).2.2.1
  rw [hstart]
  simp only [hprof, hlayB, hnameNot, hdig, ne_eq, not_true_eq_false,
             Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Unpack packed private-ABI `handle_frame` return value:
    - If `ret.toInt < 0`: error status `ret`, `outLen = 0`, `effLen = 0`.
    - Otherwise: `status = 0`, `outLen = ret &&& 0x00FFFFFF`, `effLen = ret >>> 24`. -/
def unpackFrameRet (ret : BitVec 32) : BitVec 32 × Nat × Nat :=
  if ret.toInt < 0 then
    (ret, 0, 0)
  else
    let outLen := (ret &&& 0x00FFFFFF#32).toNat
    let effLen := (BitVec.ushiftRight ret 24).toNat
    (0#32, outLen, effLen)

/-- Logical behavioral specification for a designated private-ABI `wasm_int` application. -/
structure WasmPrivateBehavior where
  /-- Valid `(stateBytes, inputBytes, entropyBytes)` input domain. -/
  InputDomain             : List UInt8 → List UInt8 → List UInt8 → Prop
  /-- `mode` argument passed as arg0 to `handle_frame(mode, in_len)`. -/
  modeArg                 : List UInt8 → List UInt8 → BitVec 32
  /-- `in_len` argument passed as arg1 to `handle_frame(mode, in_len)`. -/
  inLenArg                : List UInt8 → List UInt8 → BitVec 32
  /-- Required post-execution relation `(state, input, entropy, retVal, postState, output, effects)`. -/
  ExpectedResult          : List UInt8 → List UInt8 → List UInt8 →
                            BitVec 32 → List UInt8 → List UInt8 → List UInt8 → Prop

/-- **Total Functional & Secret-Isolation Correctness (`TotalCorrectWasmPrivate`)**:
    Binds exact raw `.wasm` bytes via `validatePrivateApp`, quantifies universally over
    all valid `(state, input, entropy)` frames and arbitrary initial linear memories of
    size `layout.memBytes`, and proves termination, exact reply/state/effects, region
    bounds, unconditional secret-region preservation, and unconditional two-run secret
    noninterference. -/
def TotalCorrectWasmPrivate (c : WasmAppContract) (spec : WasmPrivateBehavior)
    (rawBytes : List UInt8) (actualDigest : Option (List UInt8) := none) : Prop :=
  ∃ vm,
    validatePrivateApp c rawBytes actualDigest = .ok vm ∧
    (∀ (stateBytes inputBytes entropyBytes : List UInt8) (initMem : WasmMem),
      initMem.pages = c.layout.pages →
      initMem.bytes.size = c.layout.memBytes →
      stateBytes.length ≤ c.layout.stateRegion.len →
      inputBytes.length ≤ c.layout.inputRegion.len →
      entropyBytes.length ≤ c.layout.entropyRegion.len →
      spec.InputDomain stateBytes inputBytes entropyBytes →
      let m0 := preparePrivateMem c.layout initMem stateBytes inputBytes entropyBytes
      ∃ retVal finalMem cost,
        Wasm.execModule vm.mod c.entryName
          [.i32 (spec.modeArg stateBytes inputBytes), .i32 (spec.inLenArg stateBytes inputBytes)]
          m0 c.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
        finalMem.bytes.size = c.layout.memBytes ∧
        let (_, outLen, effLen) := unpackFrameRet retVal
        outLen ≤ c.layout.outputRegion.len ∧
        effLen ≤ c.layout.effectRegion.len ∧
        spec.ExpectedResult stateBytes inputBytes entropyBytes retVal
          (readBytes finalMem c.layout.stateRegion.base stateBytes.length)
          (readBytes finalMem c.layout.outputRegion.base outLen)
          (readBytes finalMem c.layout.effectRegion.base effLen) ∧
        readBytes finalMem c.layout.secretRegion.base c.layout.secretRegion.len =
          readBytes initMem c.layout.secretRegion.base c.layout.secretRegion.len) ∧
    (∀ (stateBytes inputBytes entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
      mem1.pages = c.layout.pages → mem1.bytes.size = c.layout.memBytes →
      mem2.pages = c.layout.pages → mem2.bytes.size = c.layout.memBytes →
      MemAgreeOutside c.layout.secretRegion mem1 mem2 →
      stateBytes.length ≤ c.layout.stateRegion.len →
      inputBytes.length ≤ c.layout.inputRegion.len →
      entropyBytes.length ≤ c.layout.entropyRegion.len →
      spec.InputDomain stateBytes inputBytes entropyBytes →
      let m1 := preparePrivateMem c.layout mem1 stateBytes inputBytes entropyBytes
      let m2 := preparePrivateMem c.layout mem2 stateBytes inputBytes entropyBytes
      ∀ ret1 f1 c1 ret2 f2 c2,
        Wasm.execModule vm.mod c.entryName
          [.i32 (spec.modeArg stateBytes inputBytes), .i32 (spec.inLenArg stateBytes inputBytes)]
          m1 c.fuelLimit = .ok [.i32 ret1] f1 c1 →
        Wasm.execModule vm.mod c.entryName
          [.i32 (spec.modeArg stateBytes inputBytes), .i32 (spec.inLenArg stateBytes inputBytes)]
          m2 c.fuelLimit = .ok [.i32 ret2] f2 c2 →
        ret1 = ret2 ∧
        let (st1, oLen1, eLen1) := unpackFrameRet ret1
        let (st2, oLen2, eLen2) := unpackFrameRet ret2
        extractPublicReplyMem c.layout f1 st1 stateBytes.length oLen1 eLen1 =
          extractPublicReplyMem c.layout f2 st2 stateBytes.length oLen2 eLen2)

/-- **Resource Budget Compliance (`WithinBudgetWasmPrivate`)**:
    Every valid input terminates within `c.fuelLimit` and stays component-wise within
    the declared `WasmCostVec` ceiling `c.costBound`. -/
def WithinBudgetWasmPrivate (c : WasmAppContract) (spec : WasmPrivateBehavior)
    (rawBytes : List UInt8) (actualDigest : Option (List UInt8) := none) : Prop :=
  ∃ vm,
    validatePrivateApp c rawBytes actualDigest = .ok vm ∧
    ∀ (stateBytes inputBytes entropyBytes : List UInt8) (initMem : WasmMem),
      initMem.pages = c.layout.pages →
      initMem.bytes.size = c.layout.memBytes →
      stateBytes.length ≤ c.layout.stateRegion.len →
      inputBytes.length ≤ c.layout.inputRegion.len →
      entropyBytes.length ≤ c.layout.entropyRegion.len →
      spec.InputDomain stateBytes inputBytes entropyBytes →
      let m0 := preparePrivateMem c.layout initMem stateBytes inputBytes entropyBytes
      ∃ retVal finalMem cost,
        Wasm.execModule vm.mod c.entryName
          [.i32 (spec.modeArg stateBytes inputBytes), .i32 (spec.inLenArg stateBytes inputBytes)]
          m0 c.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
        cost.le c.costBound

/-- **Anti-Vacuity Judgment (`NonVacuousWasmPrivate`)**:
    The contract has a valid layout, an inhabited bounded input domain, and a satisfiable
    expected outcome (plus a second distinct input witness preventing degenerate singleton specs). -/
def NonVacuousWasmPrivate (c : WasmAppContract) (spec : WasmPrivateBehavior) : Prop :=
  c.layout.Valid ∧
  ∃ s1 i1 e1 r1 ps1 o1 ef1,
    s1.length ≤ c.layout.stateRegion.len ∧
    i1.length ≤ c.layout.inputRegion.len ∧
    e1.length ≤ c.layout.entropyRegion.len ∧
    spec.InputDomain s1 i1 e1 ∧
    spec.ExpectedResult s1 i1 e1 r1 ps1 o1 ef1 ∧
  ∃ s2 i2 e2 r2 ps2 o2 ef2,
    (s1, i1, e1) ≠ (s2, i2, e2) ∧
    s2.length ≤ c.layout.stateRegion.len ∧
    i2.length ≤ c.layout.inputRegion.len ∧
    e2.length ≤ c.layout.entropyRegion.len ∧
    spec.InputDomain s2 i2 e2 ∧
    spec.ExpectedResult s2 i2 e2 r2 ps2 o2 ef2

/-! ## 4.1 Canonical Wasm Admission Predicates (`TotalCorrectWasmCanon`, `WithinBudgetWasmCanon`) -/

/-- Project a 5-axis `WasmCostVec` into the 4-axis `WrelaCore.Isa.Rv64.CostVec` by folding
    `call` overhead into `branch`, preserving exact total step count:
    `(wasmCostToCoreCostVec c).total = c.alu + c.mem + c.branch + c.mulDiv + c.call`. -/
def wasmCostToCoreCostVec (c : WasmCostVec) : WrelaCore.Isa.Rv64.CostVec :=
  { alu    := c.alu
    mem    := c.mem
    branch := c.branch + c.call
    mulDiv := c.mulDiv }

theorem wasmCostToCoreCostVec_total (c : WasmCostVec) :
    (wasmCostToCoreCostVec c).total = c.alu + c.mem + c.branch + c.mulDiv + c.call := by
  simp only [wasmCostToCoreCostVec, WrelaCore.Isa.Rv64.CostVec.total]
  omega

/-- Check that a 5-axis `WasmCostVec` fits component-wise within a 4-axis
    `WrelaCore.Constitution.CostBound` evaluated at size `n` (with `call` accounted into `branch`). -/
def wasmCostWithinBound (c : WasmCostVec)
    (bound : WrelaCore.Constitution.CostBound) (n : Nat) : Prop :=
  (wasmCostToCoreCostVec c).le (bound.eval n)

/-- Canonical scalar types representable as a single 64-bit little-endian word in private Wasm memory. -/
def isWasmScalarType : WrelaCore.Core.Canonical.CanonType → Bool
  | .unit | .bool | .u8 | .u64 | .i64 => true
  | .bitVec w => w ≤ 64
  | _ => false

/-- Encode a list of 64-bit words in canonical little-endian byte order (8 bytes per word). -/
def encodeWordsLE (ws : List (BitVec 64)) : List UInt8 :=
  ws.flatMap encodeU64LE

theorem encodeWordsLE_length (ws : List (BitVec 64)) :
    (encodeWordsLE ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [encodeWordsLE, List.flatMap_cons, List.length_append, encodeU64LE_length,
               List.length_cons] at ih ⊢
    omega

/-- Decode an exact sequence of `k` 64-bit little-endian words from `bs`, failing closed on
    truncation or trailing bytes. -/
def decodeWordsLE : Nat → List UInt8 → Option (List (BitVec 64))
  | 0, [] => some []
  | k + 1, bs =>
    match decodeU64LE bs with
    | .ok (w, rest) => (decodeWordsLE k rest).map (w :: ·)
    | .error _ => none
  | _, _ => none

theorem decodeWordsLE_encodeWordsLE (ws : List (BitVec 64)) :
    decodeWordsLE ws.length (encodeWordsLE ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, encodeWordsLE, List.flatMap_cons, decodeWordsLE]
    rw [decodeU64LE_encodeU64LE w (List.flatMap encodeU64LE rest)]
    dsimp only
    change (decodeWordsLE rest.length (encodeWordsLE rest)).map (w :: ·) = some (w :: rest)
    rw [ih]
    rfl

/-- Decode a canonical 64-bit scalar `Outcome` from `handle_frame`'s return value and `outputRegion`
    bytes: negative `retVal` maps to `.reject`, while non-negative `retVal` requires an exact
    8-byte little-endian `u64` in `outBytes`. -/
def decodeWasmScalarOutcome (retVal : BitVec 32) (outBytes : List UInt8) :
    Option (WrelaCore.Core.RelationalContract.Outcome
      WrelaCore.Core.Canonical.CanonVal WrelaCore.Core.Canonical.CanonVal) :=
  if retVal.toInt < 0 then
    some (.reject (WrelaCore.Core.Canonical.wordToCanonVal (BitVec.ofNat 64 retVal.toNat)))
  else
    match decodeU64LE outBytes with
    | .ok (w, []) => some (.ok (WrelaCore.Core.Canonical.wordToCanonVal w))
    | _ => none

/-- Decode canonical 32-byte Wasm effect records (`[tag, arg0, arg1, arg2]` each `u64_le`)
    against a handler's declared `emits` list (fail-closed on undeclared tag, excess arity,
    or malformed/trailing bytes). -/
def decodeWasmEffects? (emits : List WrelaCore.Core.Canonical.CanonEffectCall)
    (effBytes : List UInt8) :
    Option (List (String × List WrelaCore.Core.Canonical.CanonVal)) :=
  if effBytes.length % 32 != 0 then
    none
  else
    let rec go : Nat → List UInt8 → Option (List (String × List WrelaCore.Core.Canonical.CanonVal))
      | 0, [] => some []
      | n + 1, bs =>
        match decodeU64LE bs with
        | .error _ => none
        | .ok (tag, r1) =>
          match decodeU64LE r1 with
          | .error _ => none
          | .ok (a0, r2) =>
            match decodeU64LE r2 with
            | .error _ => none
            | .ok (a1, r3) =>
              match decodeU64LE r3 with
              | .error _ => none
              | .ok (a2, r4) =>
                match emits[tag.toNat]? with
                | none => none
                | some ec =>
                  if ec.args.length ≤ 3 then
                    (go n r4).map (fun rest =>
                      (ec.name,
                        ([a0, a1, a2].take ec.args.length).map
                          WrelaCore.Core.Canonical.wordToCanonVal) :: rest)
                  else
                    none
      | _, _ => none
    go (effBytes.length / 32) effBytes

/-- Fail-closed checker for deployment `extraConstraints` on `wasm_int`.
    Unknown constraint keys or unsatisfied values evaluate strictly to `False`. -/
def SatisfiesWasmExtraConstraint (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract) (rawBytesOpt : Option (List UInt8))
    (kv : String × String) : Prop :=
  match kv.1, kv.2 with
  | "audit_tier", "canonical" => True
  | "isa_profile", v => v = dep.target ∧ v = "wasm_int"
  | "max_mem_bytes", v => ∃ k : Nat, v = toString k ∧ contract.layout.memBytes ≤ k
  | "max_code_bytes", v =>
    ∃ k : Nat, v = toString k ∧
      match rawBytesOpt with
      | some raw => raw.length ≤ k
      | none     => 0 < k
  | _, _ => False

/-- Single-call canonical `birel` Wasm execution predicate (`dirMode = 0#32` for fwd, `1#32` for inv)
    enforcing dynamic `contract.costBound`, `bound`, unconditional secret preservation, and exact
    scalar outcome decoding. -/
def wasmBiRelExecutes (contract : WasmAppContract) (vm : ValidatedModule)
    (bound : WrelaCore.Constitution.CostBound) (minN maxN : Nat)
    (dirMode : BitVec 32) (argWord : BitVec 64)
    (entropyBytes : List UInt8) (initMem : WasmMem)
    (out : WrelaCore.Core.RelationalContract.Outcome
      WrelaCore.Core.Canonical.CanonVal WrelaCore.Core.Canonical.CanonVal) : Prop :=
  let inputBytes := encodeU64LE argWord
  let m0 := preparePrivateMem contract.layout initMem [] inputBytes entropyBytes
  ∃ retVal finalMem cost,
    Wasm.execModule vm.mod contract.entryName
      [.i32 dirMode, .i32 8#32] m0 contract.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
    finalMem.bytes.size = contract.layout.memBytes ∧
    cost.le contract.costBound ∧
    wasmCostWithinBound cost bound 1 ∧
    wasmCostWithinBound cost bound minN ∧
    wasmCostWithinBound cost bound maxN ∧
    let (_, outLen, effLen) := unpackFrameRet retVal
    outLen ≤ contract.layout.outputRegion.len ∧
    effLen = 0 ∧
    decodeWasmScalarOutcome retVal
      (readBytes finalMem contract.layout.outputRegion.base outLen) = some out ∧
    readBytes finalMem contract.layout.secretRegion.base contract.layout.secretRegion.len =
      readBytes initMem contract.layout.secretRegion.base contract.layout.secretRegion.len

/-- **Canonical Wasm Total Correctness & Unconditional Secret-Isolation Obligation
    (`TotalCorrectWasmCanon`)**:
    Directly binds `beh : CanonBehavior`, `dep : CanonDeploy`, `contract : WasmAppContract`,
    exact raw `.wasm` bytes, exact 32-byte `expectedDigest` (failing closed on `none`!), and
    `bound : CostBound` across `minN..=maxN`.
    - Validates `rawBytes` via `validatePrivateApp` (import-free, single non-shared bounded
      memory matching `contract.layout`, exact `handle_frame : (i32, i32) -> i32` signature).
    - Deterministically derives the behavioral input/output/state/effect/rejection obligation
      DIRECTLY from `WrelaCore.Core.Canonical.toTransitionContract beh` (handling `.pure`,
      `.transition`, and `.birel`, and failing closed `False` on unsupported forms such as
      `.compose` or non-scalar parameters).
    - Enforces dynamic execution cost against BOTH `contract.costBound` AND `bound`
      (accounting `call` into `branch`).
    - Enforces UNCONDITIONAL secret-region preservation AND two-run secret noninterference
      (zero boolean opt-out). -/
def TotalCorrectWasmCanon
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (rawBytes : List UInt8)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) : Prop :=
  ∃ expD,
    expectedDigest = some expD ∧
    expD.length = 32 ∧
    contract.expectedDigest = some expD ∧
    ∃ vm,
      validatePrivateApp contract rawBytes (some expD) = .ok vm ∧
      contract.entryName = "handle_frame" ∧
      contract.entrySig = .i32PairToI32 ∧
      bound.valid ∧
      minN ≤ maxN ∧
      (∀ kv ∈ dep.extraConstraints, SatisfiesWasmExtraConstraint dep contract (some rawBytes) kv) ∧
      match beh with
      | .pure p =>
        if p.params.all (fun param => isWasmScalarType param.ty) then
          (∀ param ∈ p.params, isWasmScalarType param.ty = true) ∧
          isWasmScalarType p.retTy = true ∧
          p.params.length * 8 ≤ contract.layout.inputRegion.len ∧
          8 ≤ contract.layout.outputRegion.len ∧
          (∀ (argWords : List (BitVec 64)) (entropyBytes : List UInt8) (initMem : WasmMem),
            argWords.length = p.params.length →
            initMem.pages = contract.layout.pages →
            initMem.bytes.size = contract.layout.memBytes →
            entropyBytes.length ≤ contract.layout.entropyRegion.len →
            let argVals := argWords.map WrelaCore.Core.Canonical.wordToCanonVal
            (WrelaCore.Core.Canonical.toTransitionContract (.pure p)).dom [] (p.name, argVals) →
            let inputBytes := encodeWordsLE argWords
            let m0 := preparePrivateMem contract.layout initMem [] inputBytes entropyBytes
            ∃ retVal finalMem cost out,
              Wasm.execModule vm.mod contract.entryName
                [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
                m0 contract.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
              finalMem.bytes.size = contract.layout.memBytes ∧
              cost.le contract.costBound ∧
              wasmCostWithinBound cost bound minN ∧
              wasmCostWithinBound cost bound maxN ∧
              let (_, outLen, effLen) := unpackFrameRet retVal
              outLen ≤ contract.layout.outputRegion.len ∧
              effLen = 0 ∧
              decodeWasmScalarOutcome retVal
                (readBytes finalMem contract.layout.outputRegion.base outLen) = some out ∧
              (WrelaCore.Core.Canonical.toTransitionContract (.pure p)).step
                [] (p.name, argVals) [] out [] ∧
              readBytes finalMem contract.layout.secretRegion.base contract.layout.secretRegion.len =
                readBytes initMem contract.layout.secretRegion.base contract.layout.secretRegion.len) ∧
          (∀ (argWords : List (BitVec 64)) (entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
            argWords.length = p.params.length →
            mem1.pages = contract.layout.pages → mem1.bytes.size = contract.layout.memBytes →
            mem2.pages = contract.layout.pages → mem2.bytes.size = contract.layout.memBytes →
            MemAgreeOutside contract.layout.secretRegion mem1 mem2 →
            entropyBytes.length ≤ contract.layout.entropyRegion.len →
            let argVals := argWords.map WrelaCore.Core.Canonical.wordToCanonVal
            (WrelaCore.Core.Canonical.toTransitionContract (.pure p)).dom [] (p.name, argVals) →
            let inputBytes := encodeWordsLE argWords
            let m1 := preparePrivateMem contract.layout mem1 [] inputBytes entropyBytes
            let m2 := preparePrivateMem contract.layout mem2 [] inputBytes entropyBytes
            ∀ ret1 f1 c1 ret2 f2 c2,
              Wasm.execModule vm.mod contract.entryName
                [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
                m1 contract.fuelLimit = .ok [.i32 ret1] f1 c1 →
              Wasm.execModule vm.mod contract.entryName
                [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
                m2 contract.fuelLimit = .ok [.i32 ret2] f2 c2 →
              ret1 = ret2 ∧
              let (st1, oLen1, eLen1) := unpackFrameRet ret1
              let (st2, oLen2, eLen2) := unpackFrameRet ret2
              extractPublicReplyMem contract.layout f1 st1 0 oLen1 eLen1 =
                extractPublicReplyMem contract.layout f2 st2 0 oLen2 eLen2)
        else
          match p.params with
          | [{ name := _, ty := .seq elemTy mn mx }] =>
            isWasmScalarType elemTy = true ∧
            isWasmScalarType p.retTy = true ∧
            mn ≤ mx ∧
            mx * 8 ≤ contract.layout.inputRegion.len ∧
            8 ≤ contract.layout.outputRegion.len ∧
            (∀ (xs : List (BitVec 64)) (entropyBytes : List UInt8) (initMem : WasmMem),
              mn ≤ xs.length →
              xs.length ≤ mx →
              initMem.pages = contract.layout.pages →
              initMem.bytes.size = contract.layout.memBytes →
              entropyBytes.length ≤ contract.layout.entropyRegion.len →
              let argVals := [WrelaCore.Core.Canonical.CanonVal.seq
                (xs.map WrelaCore.Core.Canonical.wordToCanonVal)]
              (WrelaCore.Core.Canonical.toTransitionContract (.pure p)).dom [] (p.name, argVals) →
              let inputBytes := encodeWordsLE xs
              let m0 := preparePrivateMem contract.layout initMem [] inputBytes entropyBytes
              ∃ retVal finalMem cost out,
                Wasm.execModule vm.mod contract.entryName
                  [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
                  m0 contract.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
                finalMem.bytes.size = contract.layout.memBytes ∧
                cost.le contract.costBound ∧
                wasmCostWithinBound cost bound xs.length ∧
                let (_, outLen, effLen) := unpackFrameRet retVal
                outLen ≤ contract.layout.outputRegion.len ∧
                effLen = 0 ∧
                decodeWasmScalarOutcome retVal
                  (readBytes finalMem contract.layout.outputRegion.base outLen) = some out ∧
                (WrelaCore.Core.Canonical.toTransitionContract (.pure p)).step
                  [] (p.name, argVals) [] out [] ∧
                readBytes finalMem contract.layout.secretRegion.base contract.layout.secretRegion.len =
                  readBytes initMem contract.layout.secretRegion.base contract.layout.secretRegion.len) ∧
            (∀ (xs : List (BitVec 64)) (entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
              mn ≤ xs.length →
              xs.length ≤ mx →
              mem1.pages = contract.layout.pages → mem1.bytes.size = contract.layout.memBytes →
              mem2.pages = contract.layout.pages → mem2.bytes.size = contract.layout.memBytes →
              MemAgreeOutside contract.layout.secretRegion mem1 mem2 →
              entropyBytes.length ≤ contract.layout.entropyRegion.len →
              let argVals := [WrelaCore.Core.Canonical.CanonVal.seq
                (xs.map WrelaCore.Core.Canonical.wordToCanonVal)]
              (WrelaCore.Core.Canonical.toTransitionContract (.pure p)).dom [] (p.name, argVals) →
              let inputBytes := encodeWordsLE xs
              let m1 := preparePrivateMem contract.layout mem1 [] inputBytes entropyBytes
              let m2 := preparePrivateMem contract.layout mem2 [] inputBytes entropyBytes
              ∀ ret1 f1 c1 ret2 f2 c2,
                Wasm.execModule vm.mod contract.entryName
                  [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
                  m1 contract.fuelLimit = .ok [.i32 ret1] f1 c1 →
                Wasm.execModule vm.mod contract.entryName
                  [.i32 0#32, .i32 (BitVec.ofNat 32 inputBytes.length)]
                  m2 contract.fuelLimit = .ok [.i32 ret2] f2 c2 →
                ret1 = ret2 ∧
                let (st1, oLen1, eLen1) := unpackFrameRet ret1
                let (st2, oLen2, eLen2) := unpackFrameRet ret2
                extractPublicReplyMem contract.layout f1 st1 0 oLen1 eLen1 =
                  extractPublicReplyMem contract.layout f2 st2 0 oLen2 eLen2)
          | _ => False
      | .transition t =>
        t.handlers.length > 0 ∧
        t.states.length * 8 ≤ contract.layout.stateRegion.len ∧
        8 ≤ contract.layout.outputRegion.len ∧
        (∀ sf ∈ t.states, isWasmScalarType sf.ty = true) ∧
        (∀ h ∈ t.handlers,
          h.params.length * 8 ≤ contract.layout.inputRegion.len ∧
          (∀ param ∈ h.params, isWasmScalarType param.ty = true) ∧
          isWasmScalarType h.okTy = true ∧
          (∀ ec ∈ h.emits, ec.args.length ≤ 3)) ∧
        (∀ (stWords : List (BitVec 64)) (hIdx : Nat) (hh : hIdx < t.handlers.length)
           (argWords : List (BitVec 64)) (entropyBytes : List UInt8) (initMem : WasmMem),
          let h := t.handlers[hIdx]'hh
          stWords.length = t.states.length →
          argWords.length = h.params.length →
          initMem.pages = contract.layout.pages →
          initMem.bytes.size = contract.layout.memBytes →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          let sEnv := WrelaCore.Core.Canonical.wordsToStateEnv t.states stWords
          let argVals := argWords.map WrelaCore.Core.Canonical.wordToCanonVal
          (WrelaCore.Core.Canonical.toTransitionContract (.transition t)).inv sEnv →
          (WrelaCore.Core.Canonical.toTransitionContract (.transition t)).dom sEnv (h.name, argVals) →
          let stateBytes := encodeWordsLE stWords
          let inputBytes := encodeWordsLE argWords
          let m0 := preparePrivateMem contract.layout initMem stateBytes inputBytes entropyBytes
          ∃ retVal finalMem cost out postWords effs,
            Wasm.execModule vm.mod contract.entryName
              [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
              m0 contract.fuelLimit = .ok [.i32 retVal] finalMem cost ∧
            finalMem.bytes.size = contract.layout.memBytes ∧
            cost.le contract.costBound ∧
            wasmCostWithinBound cost bound t.states.length ∧
            let (_, outLen, effLen) := unpackFrameRet retVal
            outLen ≤ contract.layout.outputRegion.len ∧
            effLen ≤ contract.layout.effectRegion.len ∧
            effLen / 32 ≤ dep.maxEffects ∧
            effLen / 32 ≤ WrelaCore.Core.Canonical.CANON_MAX_EFFECTS_PER_STEP ∧
            decodeWordsLE t.states.length
              (readBytes finalMem contract.layout.stateRegion.base stateBytes.length) = some postWords ∧
            decodeWasmScalarOutcome retVal
              (readBytes finalMem contract.layout.outputRegion.base outLen) = some out ∧
            decodeWasmEffects? h.emits
              (readBytes finalMem contract.layout.effectRegion.base effLen) = some effs ∧
            let sEnv' := WrelaCore.Core.Canonical.wordsToStateEnv t.states postWords
            (WrelaCore.Core.Canonical.toTransitionContract (.transition t)).inv sEnv' ∧
            (WrelaCore.Core.Canonical.toTransitionContract (.transition t)).step
              sEnv (h.name, argVals) sEnv' out effs ∧
            readBytes finalMem contract.layout.secretRegion.base contract.layout.secretRegion.len =
              readBytes initMem contract.layout.secretRegion.base contract.layout.secretRegion.len) ∧
        (∀ (stWords : List (BitVec 64)) (hIdx : Nat) (hh : hIdx < t.handlers.length)
           (argWords : List (BitVec 64)) (entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
          let h := t.handlers[hIdx]'hh
          stWords.length = t.states.length →
          argWords.length = h.params.length →
          mem1.pages = contract.layout.pages → mem1.bytes.size = contract.layout.memBytes →
          mem2.pages = contract.layout.pages → mem2.bytes.size = contract.layout.memBytes →
          MemAgreeOutside contract.layout.secretRegion mem1 mem2 →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          let sEnv := WrelaCore.Core.Canonical.wordsToStateEnv t.states stWords
          let argVals := argWords.map WrelaCore.Core.Canonical.wordToCanonVal
          (WrelaCore.Core.Canonical.toTransitionContract (.transition t)).inv sEnv →
          (WrelaCore.Core.Canonical.toTransitionContract (.transition t)).dom sEnv (h.name, argVals) →
          let stateBytes := encodeWordsLE stWords
          let inputBytes := encodeWordsLE argWords
          let m1 := preparePrivateMem contract.layout mem1 stateBytes inputBytes entropyBytes
          let m2 := preparePrivateMem contract.layout mem2 stateBytes inputBytes entropyBytes
          ∀ ret1 f1 c1 ret2 f2 c2,
            Wasm.execModule vm.mod contract.entryName
              [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
              m1 contract.fuelLimit = .ok [.i32 ret1] f1 c1 →
            Wasm.execModule vm.mod contract.entryName
              [.i32 (BitVec.ofNat 32 (hIdx + 1)), .i32 (BitVec.ofNat 32 inputBytes.length)]
              m2 contract.fuelLimit = .ok [.i32 ret2] f2 c2 →
            ret1 = ret2 ∧
            let (st1, oLen1, eLen1) := unpackFrameRet ret1
            let (st2, oLen2, eLen2) := unpackFrameRet ret2
            extractPublicReplyMem contract.layout f1 st1 stateBytes.length oLen1 eLen1 =
              extractPublicReplyMem contract.layout f2 st2 stateBytes.length oLen2 eLen2)
      | .birel b =>
        isWasmScalarType b.aTy = true ∧
        isWasmScalarType b.bTy = true ∧
        8 ≤ contract.layout.inputRegion.len ∧
        8 ≤ contract.layout.outputRegion.len ∧
        (∀ (dirMode : BitVec 32) (argWord : BitVec 64)
           (entropyBytes : List UInt8) (initMem : WasmMem),
          (dirMode = 0#32 ∨ dirMode = 1#32) →
          initMem.pages = contract.layout.pages →
          initMem.bytes.size = contract.layout.memBytes →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          let dirName := if dirMode == 0#32 then "fwd" else "inv"
          ∃ out,
            wasmBiRelExecutes contract vm bound minN maxN dirMode argWord entropyBytes initMem out ∧
            (WrelaCore.Core.Canonical.toTransitionContract (.birel b)).step
              [] (dirName, [WrelaCore.Core.Canonical.wordToCanonVal argWord]) [] out []) ∧
        (∀ (aWord bWord : BitVec 64) (e1 e2 : List UInt8) (m1 m2 : WasmMem),
          m1.pages = contract.layout.pages → m1.bytes.size = contract.layout.memBytes →
          m2.pages = contract.layout.pages → m2.bytes.size = contract.layout.memBytes →
          e1.length ≤ contract.layout.entropyRegion.len →
          e2.length ≤ contract.layout.entropyRegion.len →
          WrelaCore.Core.Canonical.evalProp [] [(b.aName, WrelaCore.Core.Canonical.wordToCanonVal aWord)] [] b.domFwd →
          WrelaCore.Core.Canonical.evalProp [] [(b.aName, WrelaCore.Core.Canonical.wordToCanonVal aWord)] [] b.canonA →
          wasmBiRelExecutes contract vm bound minN maxN 0#32 aWord e1 m1
            (.ok (WrelaCore.Core.Canonical.wordToCanonVal bWord)) →
          wasmBiRelExecutes contract vm bound minN maxN 1#32 bWord e2 m2
            (.ok (WrelaCore.Core.Canonical.wordToCanonVal aWord))) ∧
        (∀ (bWord aWord : BitVec 64) (e1 e2 : List UInt8) (m1 m2 : WasmMem),
          m1.pages = contract.layout.pages → m1.bytes.size = contract.layout.memBytes →
          m2.pages = contract.layout.pages → m2.bytes.size = contract.layout.memBytes →
          e1.length ≤ contract.layout.entropyRegion.len →
          e2.length ≤ contract.layout.entropyRegion.len →
          WrelaCore.Core.Canonical.evalProp [] [(b.bName, WrelaCore.Core.Canonical.wordToCanonVal bWord)] [] b.domInv →
          WrelaCore.Core.Canonical.evalProp [] [(b.bName, WrelaCore.Core.Canonical.wordToCanonVal bWord)] [] b.canonB →
          wasmBiRelExecutes contract vm bound minN maxN 1#32 bWord e1 m1
            (.ok (WrelaCore.Core.Canonical.wordToCanonVal aWord)) →
          wasmBiRelExecutes contract vm bound minN maxN 0#32 aWord e2 m2
            (.ok (WrelaCore.Core.Canonical.wordToCanonVal bWord))) ∧
        (∀ (dirMode : BitVec 32) (argWord : BitVec 64)
           (entropyBytes : List UInt8) (mem1 mem2 : WasmMem),
          (dirMode = 0#32 ∨ dirMode = 1#32) →
          mem1.pages = contract.layout.pages → mem1.bytes.size = contract.layout.memBytes →
          mem2.pages = contract.layout.pages → mem2.bytes.size = contract.layout.memBytes →
          MemAgreeOutside contract.layout.secretRegion mem1 mem2 →
          entropyBytes.length ≤ contract.layout.entropyRegion.len →
          let inputBytes := encodeU64LE argWord
          let m1 := preparePrivateMem contract.layout mem1 [] inputBytes entropyBytes
          let m2 := preparePrivateMem contract.layout mem2 [] inputBytes entropyBytes
          ∀ ret1 f1 c1 ret2 f2 c2,
            Wasm.execModule vm.mod contract.entryName [.i32 dirMode, .i32 8#32] m1 contract.fuelLimit =
              .ok [.i32 ret1] f1 c1 →
            Wasm.execModule vm.mod contract.entryName [.i32 dirMode, .i32 8#32] m2 contract.fuelLimit =
              .ok [.i32 ret2] f2 c2 →
            ret1 = ret2 ∧
            let (st1, oLen1, eLen1) := unpackFrameRet ret1
            let (st2, oLen2, eLen2) := unpackFrameRet ret2
            extractPublicReplyMem contract.layout f1 st1 0 oLen1 eLen1 =
              extractPublicReplyMem contract.layout f2 st2 0 oLen2 eLen2)
      | .compose _ => False

/-- **Canonical Wasm Deployment & Budget Compliance Obligation (`WithinBudgetWasmCanon`)**:
    Strictly binds EVERY field of `dep : CanonDeploy`, `contract : WasmAppContract`, and
    `bound : CostBound` across ALL `minN ≤ n ≤ maxN` (accounting `call` into `branch` via
    `WasmCostVec.withinCostBound` and failing closed on unknown/violated `extraConstraints`). -/
def WithinBudgetWasmCanon
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) : Prop :=
  dep.checkerVersion = WrelaCore.Core.Canonical.CANON_CHECKER_VERSION ∧
  dep.target = "wasm_int" ∧
  dep.memoryMode = .privateMem ∧
  contract.profile = .wasm_int_private ∧
  contract.layout.Valid ∧
  1 ≤ dep.stepBudget.linDen ∧
  bound.valid ∧
  minN ≤ maxN ∧
  contract.layout.memBytes ≤ dep.maxMemBytes ∧
  dep.maxEffects ≤ WrelaCore.Core.Canonical.CANON_MAX_EFFECTS_PER_STEP ∧
  WrelaCore.Core.Canonical.behaviorFitsMaxEffects beh dep.maxEffects ∧
  (∀ n, minN ≤ n → n ≤ maxN →
    wasmCostWithinBound contract.costBound bound n ∧
    bound.totalSteps n ≤ dep.stepBudget.toAxisBound.eval n) ∧
  (∀ kv ∈ dep.extraConstraints, SatisfiesWasmExtraConstraint dep contract none kv)

/-- Fail-closed: `TotalCorrectWasmCanon` strictly rejects `expectedDigest = none`. -/
theorem totalCorrectWasmCanon_rejects_none_digest
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (rawBytes : List UInt8)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat) :
    ¬ TotalCorrectWasmCanon beh dep contract rawBytes bound minN maxN none := by
  rintro ⟨_, hEq, _⟩
  cases hEq

/-- Fail-closed: `TotalCorrectWasmCanon` strictly rejects unsupported `.compose` behaviors. -/
theorem totalCorrectWasmCanon_rejects_compose
    (c : WrelaCore.Core.Canonical.CanonCompose)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (rawBytes : List UInt8)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (expectedDigest : Option (List UInt8)) :
    ¬ TotalCorrectWasmCanon (.compose c) dep contract rawBytes bound minN maxN expectedDigest := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, hFalse⟩
  exact hFalse

/-- Fail-closed: `WithinBudgetWasmCanon` strictly rejects non-`wasm_int` targets. -/
theorem withinBudgetWasmCanon_rejects_wrong_target
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (hNe : dep.target ≠ "wasm_int") :
    ¬ WithinBudgetWasmCanon beh dep contract bound minN maxN :=
  fun h => hNe h.2.1

/-- Fail-closed: `WithinBudgetWasmCanon` strictly rejects `.sharedRegions` memory mode. -/
theorem withinBudgetWasmCanon_rejects_shared_memory
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (hShared : dep.memoryMode = .sharedRegions) :
    ¬ WithinBudgetWasmCanon beh dep contract bound minN maxN := by
  intro h
  have hMm := h.2.2.1
  rw [hShared] at hMm
  cases hMm

/-- Fail-closed: `WithinBudgetWasmCanon` strictly rejects `checkerVersion ≠ CANON_CHECKER_VERSION`. -/
theorem withinBudgetWasmCanon_rejects_bad_checker_version
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (hBad : dep.checkerVersion ≠ WrelaCore.Core.Canonical.CANON_CHECKER_VERSION) :
    ¬ WithinBudgetWasmCanon beh dep contract bound minN maxN :=
  fun h => hBad h.1

/-- Fail-closed: `WithinBudgetWasmCanon` strictly rejects layouts exceeding `dep.maxMemBytes`. -/
theorem withinBudgetWasmCanon_rejects_oversize_layout
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (hOver : dep.maxMemBytes < contract.layout.memBytes) :
    ¬ WithinBudgetWasmCanon beh dep contract bound minN maxN := by
  intro h
  have hLe := h.2.2.2.2.2.2.2.2.1
  omega

/-- Fail-closed: `WithinBudgetWasmCanon` strictly rejects unknown `extraConstraints`. -/
theorem withinBudgetWasmCanon_rejects_unknown_extra_constraint
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (bound : WrelaCore.Constitution.CostBound)
    (minN maxN : Nat)
    (hExtra : ("unknown_gate", "strict") ∈ dep.extraConstraints) :
    ¬ WithinBudgetWasmCanon beh dep contract bound minN maxN :=
  fun h => h.2.2.2.2.2.2.2.2.2.2.2.2 ("unknown_gate", "strict") hExtra

/-- Fail-closed: `WithinBudgetWasmCanon` rejects a zero `CostBound` (`0,0,0,0,0,0,0,0`)
    whenever ANY axis of `contract.costBound` (including `call`!) is non-zero. -/
theorem withinBudgetWasmCanon_rejects_zero_cost_when_nonzero_contract
    (beh : WrelaCore.Core.Canonical.CanonBehavior)
    (dep : WrelaCore.Core.Canonical.CanonDeploy)
    (contract : WasmAppContract)
    (minN maxN : Nat)
    (hNz : 0 < contract.costBound.alu ∨ 0 < contract.costBound.mem ∨
           0 < contract.costBound.branch ∨ 0 < contract.costBound.mulDiv ∨
           0 < contract.costBound.call) :
    let zeroAxis : WrelaCore.Constitution.AxisBound :=
      { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    let zeroBound : WrelaCore.Constitution.CostBound :=
      { alu := zeroAxis, mem := zeroAxis, branch := zeroAxis, mulDiv := zeroAxis }
    ¬ WithinBudgetWasmCanon beh dep contract zeroBound minN maxN := by
  intro zeroAxis zeroBound h
  have hMinLeMax := h.2.2.2.2.2.2.2.1
  have hAtMin := (h.2.2.2.2.2.2.2.2.2.2.2.1 minN (Nat.le_refl minN) hMinLeMax).1
  unfold wasmCostWithinBound wasmCostToCoreCostVec WrelaCore.Isa.Rv64.CostVec.le at hAtMin
  have hCeil0 : WrelaCore.Semantics.ceilDiv 0 1 = 0 := rfl
  simp only [WrelaCore.Constitution.CostBound.eval, WrelaCore.Constitution.AxisBound.eval,
             zeroBound, zeroAxis, Nat.zero_mul, Nat.add_zero, hCeil0] at hAtMin
  rcases hAtMin with ⟨hA, hM, hB, hD⟩
  rcases hNz with h1 | h2 | h3 | h4 | h5 <;> omega

/-! ## 5. Separate Restricted Fixed Frame-Adapter Profile (`WasmFrameAdapterProfile`) -/

/-- Restricted import descriptors permitted ONLY inside the fixed frame adapter decoder. -/
inductive AdapterImportDesc where
  | func (typeIdx : Nat)
  | mem  (lim : MemLimits)
  deriving DecidableEq, BEq, Repr

structure AdapterImport where
  modName   : String
  fieldName : String
  desc      : AdapterImportDesc
  deriving DecidableEq, BEq, Repr

/-- Decoded fixed frame-adapter module AST.
    Structurally forbids own memory section (id 5), start section (id 8), table (id 4),
    global (id 6), elem (id 9), and data (id 11/12). -/
structure AdapterModule where
  types   : List FuncType
  imports : List AdapterImport
  funcs   : List Nat
  exports : List Export
  codes   : List FuncBody
  deriving BEq, Repr

def decodeAdapterImport (bs : List UInt8) : Except DecodeErr (AdapterImport × List UInt8) := do
  let (modName, r1) ← Wasm.decodeName bs
  let (fieldName, r2) ← Wasm.decodeName r1
  match r2 with
  | [] => .error .truncated
  | 0x00 :: r3 =>
    let (tidx, r4) ← Wasm.decodeU32Leb r3
    return ({ modName := modName, fieldName := fieldName, desc := .func tidx }, r4)
  | 0x02 :: r3 =>
    let (lim, r4) ← Wasm.decodeMemLimits r3
    return ({ modName := modName, fieldName := fieldName, desc := .mem lim }, r4)
  | b :: _ => .error (.invalidExportKind b)

/-- Strict canonical section decoder for the fixed frame adapter.
    Allows ONLY sections `1 (Type), 2 (Import), 3 (Func), 7 (Export), 10 (Code)` in
    strictly ascending order. Reuses `Wasm.decodeFuncBody` (rejecting floats, SIMD,
    atomics, `memory.grow`, `call_indirect`, non-canonical LEB128) and `Wasm.decodeMemLimits`
    (rejecting shared memory, memory64, unbounded memory). -/
def decodeAdapterSections (fuel : Nat) (prevId : Nat) (m : AdapterModule) (bs : List UInt8) :
    Except DecodeErr AdapterModule :=
  match bs with
  | [] => .ok m
  | secId :: r0 =>
    match fuel with
    | 0 => .error .trailingBytes
    | fuel' + 1 =>
      match secId with
      | 4 => .error .forbiddenTableSection
      | 5 => .error .multiMemoryForbidden
      | 6 => .error .forbiddenGlobalSection
      | 8 => .error .forbiddenStartSection
      | 9 => .error .forbiddenElemSection
      | 11 => .error .forbiddenDataSection
      | 12 => .error .forbiddenDataSection
      | 1 | 2 | 3 | 7 | 10 =>
        if secId.toNat ≤ prevId then
          .error (.outOfOrderSection secId)
        else do
          let (secLen, r1) ← Wasm.decodeU32Leb r0
          let (payload, rRest) ← Wasm.takeExact secLen r1
          let m' ←
            match secId with
            | 1 => do
              let (ts, rem) ← Wasm.decodeVec Wasm.decodeFuncType payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with types := ts }
            | 2 => do
              let (imps, rem) ← Wasm.decodeVec decodeAdapterImport payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with imports := imps }
            | 3 => do
              let (fs, rem) ← Wasm.decodeVec Wasm.decodeU32Leb payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with funcs := fs }
            | 7 => do
              let (es, rem) ← Wasm.decodeVec Wasm.decodeExport payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with exports := es }
            | _ => do -- secId == 10
              let (cs, rem) ← Wasm.decodeVec Wasm.decodeFuncBody payload
              if !rem.isEmpty then .error .sectionSizeMismatch
              else .ok { m with codes := cs }
          decodeAdapterSections fuel' secId.toNat m' rRest
      | other => .error (.unsupportedSection other)

def decodeAdapterModule (bs : List UInt8) : Except DecodeErr AdapterModule :=
  if bs.length < 8 then
    .error .truncated
  else if bs.take 4 != WASM_MAGIC then
    .error .badMagic
  else if (bs.drop 4).take 4 != WASM_VERSION then
    .error .badVersion
  else
    decodeAdapterSections 6 0 { types := [], imports := [], funcs := [], exports := [], codes := [] }
      (bs.drop 8)

/-- Restricted profile strictly for the host-pinned fixed `frame_adapter.wasm`. -/
structure WasmFrameAdapterProfile where
  profile             : WasmExecProfile := .wasm_frame_adapter
  layout              : WasmPrivateLayout
  pinnedAdapterDigest : List UInt8
  deriving DecidableEq, BEq, Repr

inductive AdapterValidationErr where
  | wrongProfile
  | invalidLayout
  | digestMismatch
  | decodeFailed (err : DecodeErr)
  | forbiddenImport (modName fieldName : String)
  | missingRequiredImport (modName fieldName : String)
  | wrongImportType (modName fieldName : String)
  | duplicateImport (modName fieldName : String)
  | missingMemoryReexport
  | missingStartExport
  | wrongStartSignature (actual : FuncType)
  | unexpectedExport (name : String)
  | invalidExportCount (actual : Nat)
  | funcCodeCountMismatch
  | bodyValidationFailed (err : ValidateErr)
  deriving DecidableEq, BEq, Repr

def fdReadWriteType : FuncType := { params := [.i32, .i32, .i32, .i32], results := [.i32] }
def procExitType : FuncType := { params := [.i32], results := [] }
def handleFrameType : FuncType := { params := [.i32, .i32], results := [.i32] }
def startFuncType : FuncType := { params := [], results := [] }

def checkAllowedAdapterImport (layout : WasmPrivateLayout) (types : List FuncType)
    (imp : AdapterImport) : Except AdapterValidationErr Unit :=
  match imp.modName, imp.fieldName, imp.desc with
  | "wasi_snapshot_preview1", "fd_read", .func tidx =>
    if types[tidx]? == some fdReadWriteType then .ok ()
    else .error (.wrongImportType imp.modName imp.fieldName)
  | "wasi_snapshot_preview1", "fd_write", .func tidx =>
    if types[tidx]? == some fdReadWriteType then .ok ()
    else .error (.wrongImportType imp.modName imp.fieldName)
  | "wasi_snapshot_preview1", "proc_exit", .func tidx =>
    if types[tidx]? == some procExitType then .ok ()
    else .error (.wrongImportType imp.modName imp.fieldName)
  | "app", "memory", .mem lim =>
    if lim.minPages == layout.pages && lim.maxPages == layout.pages then .ok ()
    else .error (.wrongImportType imp.modName imp.fieldName)
  | "app", "handle_frame", .func tidx =>
    if types[tidx]? == some handleFrameType then .ok ()
    else .error (.wrongImportType imp.modName imp.fieldName)
  | "wasi_snapshot_preview1", "fd_read", _
  | "wasi_snapshot_preview1", "fd_write", _
  | "wasi_snapshot_preview1", "proc_exit", _
  | "app", "memory", _
  | "app", "handle_frame", _ =>
    .error (.wrongImportType imp.modName imp.fieldName)
  | m, f, _ =>
    .error (.forbiddenImport m f)

def checkNoDuplicateImports (seen : List (String × String)) :
    List AdapterImport → Except AdapterValidationErr Unit
  | [] => .ok ()
  | imp :: rest =>
    let key := (imp.modName, imp.fieldName)
    if seen.contains key then .error (.duplicateImport imp.modName imp.fieldName)
    else checkNoDuplicateImports (key :: seen) rest

def hasImport (imps : List AdapterImport) (m f : String) : Bool :=
  imps.any (fun i => i.modName == m && i.fieldName == f)

def importedFuncTypes (imps : List AdapterImport) : List Nat :=
  imps.filterMap (fun i => match i.desc with | .func tidx => some tidx | .mem _ => none)

/-- Validate exact raw `.wasm` bytes of the host-pinned fixed frame adapter against
    `WasmFrameAdapterProfile`. Strictly enforces:
    - `profile == .wasm_frame_adapter`
    - valid `WasmPrivateLayout`
    - fail-closed exact digest match against `pinnedAdapterDigest` (`actualDigest = none`
      returns `.error .digestMismatch`)
    - canonical `decodeAdapterModule` (no start section, no own memory, no floats/SIMD/
      atomics/`memory.grow`/tables/globals/data)
    - imports strictly equal to the 5 allowlisted capabilities:
      `wasi_snapshot_preview1.{fd_read, fd_write, proc_exit}` + `app.{memory, handle_frame}`
    - unique, in-bounds exports of exact length 2:
      `{"memory" -> mem 0, "_start" -> func sidx : () -> ()}`
    - full Wasm stack & control type validation of all adapter function bodies. -/
def validateFixedAdapter (prof : WasmFrameAdapterProfile) (rawBytes : List UInt8)
    (actualDigest : Option (List UInt8) := none) :
    Except AdapterValidationErr AdapterModule := do
  if prof.profile ≠ .wasm_frame_adapter then
    .error .wrongProfile
  else if !prof.layout.checkValid then
    .error .invalidLayout
  else do
    match actualDigest with
    | none => .error .digestMismatch
    | some actD =>
      if actD ≠ prof.pinnedAdapterDigest then .error .digestMismatch else pure ()
    let am ←
      match decodeAdapterModule rawBytes with
      | .ok m => .ok m
      | .error e => .error (.decodeFailed e)
    if am.funcs.length ≠ am.codes.length then
      .error .funcCodeCountMismatch
    else do
      checkNoDuplicateImports [] am.imports
      for imp in am.imports do
        checkAllowedAdapterImport prof.layout am.types imp
      -- Require all 5 exact imports
      for (modN, fldN) in [ ("wasi_snapshot_preview1", "fd_read")
                          , ("wasi_snapshot_preview1", "fd_write")
                          , ("wasi_snapshot_preview1", "proc_exit")
                          , ("app", "memory")
                          , ("app", "handle_frame") ] do
        if !hasImport am.imports modN fldN then
          .error (.missingRequiredImport modN fldN)
      -- Check exports strictly unique, exact length 2, in-bounds, and
      -- {"memory" -> mem 0, "_start" -> func sidx : () -> ()}.
      match Wasm.checkUniqueExports [] am.exports with
      | .ok () => pure ()
      | .error ve => .error (.bodyValidationFailed ve)
      for e in am.exports do
        if e.name ≠ "memory" ∧ e.name ≠ "_start" then
          .error (.unexpectedExport e.name)
      if am.exports.length ≠ 2 then
        .error (.invalidExportCount am.exports.length)
      -- Build synthetic WasmModule view (imported func types prepended + imported mem 0)
      -- to reuse Wasm.validateExport and Wasm.validateFuncList on every adapter export/body.
      let allFuncTypes := importedFuncTypes am.imports ++ am.funcs
      let synMod : WasmModule :=
        { types := am.types
          funcs := allFuncTypes
          memory := some { minPages := prof.layout.pages, maxPages := prof.layout.pages }
          exports := am.exports
          codes := [] }
      for e in am.exports do
        match Wasm.validateExport synMod e with
        | .ok () => pure ()
        | .error ve => .error (.bodyValidationFailed ve)
      match am.exports.find? (fun e => e.name == "memory") with
      | some { desc := .mem 0, .. } => pure ()
      | _ => .error .missingMemoryReexport
      match am.exports.find? (fun e => e.name == "_start") with
      | some { desc := .func sidx, .. } =>
        match Wasm.funcTypeOf? synMod sidx with
        | none => .error .missingStartExport
        | some sty =>
          if sty ≠ startFuncType then
            .error (.wrongStartSignature sty)
          else do
            match Wasm.validateFuncList synMod am.funcs am.codes with
            | .ok () => return am
            | .error ve => .error (.bodyValidationFailed ve)
      | _ => .error .missingStartExport

/-- Missing adapter digest fails closed with `.digestMismatch` (never skips digest pinning). -/
theorem adapter_rejects_missing_digest (prof : WasmFrameAdapterProfile)
    (rawBytes : List UInt8)
    (hprof : prof.profile = .wasm_frame_adapter)
    (hlay : prof.layout.Valid) :
    validateFixedAdapter prof rawBytes none = .error .digestMismatch := by
  unfold validateFixedAdapter
  have hlayB : prof.layout.checkValid = true := (prof.layout.checkValid_eq_true_iff).mpr hlay
  simp [hprof, hlayB, bind, Except.bind]

/-- An adapter profile validator strictly rejects the private application profile. -/
theorem adapter_cannot_use_app_profile (prof : WasmFrameAdapterProfile)
    (rawBytes : List UInt8) (actualDigest : Option (List UInt8))
    (hprof : prof.profile = .wasm_int_private) :
    validateFixedAdapter prof rawBytes actualDigest = .error .wrongProfile := by
  unfold validateFixedAdapter
  simp [hprof]

/-- Any adapter with a mismatched SHA-256 digest is strictly rejected. -/
theorem adapter_rejects_digest_mismatch (prof : WasmFrameAdapterProfile)
    (rawBytes actD : List UInt8)
    (hprof : prof.profile = .wasm_frame_adapter)
    (hlay : prof.layout.Valid)
    (hne : actD ≠ prof.pinnedAdapterDigest) :
    validateFixedAdapter prof rawBytes (some actD) = .error .digestMismatch := by
  unfold validateFixedAdapter
  have hlayB : prof.layout.checkValid = true := (prof.layout.checkValid_eq_true_iff).mpr hlay
  simp [hprof, hlayB, hne, bind, Except.bind]

/-- Any forbidden WASI capability import (`path_open`, `clock_time_get`, `random_get`,
    `environ_get`, `sock_recv`, etc.) is strictly rejected by `checkAllowedAdapterImport`. -/
theorem adapter_rejects_forbidden_wasi_import (layout : WasmPrivateLayout)
    (types : List FuncType) (fieldName : String) (desc : AdapterImportDesc)
    (h1 : fieldName ≠ "fd_read") (h2 : fieldName ≠ "fd_write") (h3 : fieldName ≠ "proc_exit") :
    checkAllowedAdapterImport layout types
      { modName := "wasi_snapshot_preview1", fieldName := fieldName, desc := desc } =
      .error (.forbiddenImport "wasi_snapshot_preview1" fieldName) := by
  unfold checkAllowedAdapterImport
  split <;> simp_all

/-! ## 6. Host Launch Policy & Adapter Transport Projection Theorem -/

/-- Pinned host sandbox and Wasmtime preload launch policy. -/
structure WasmHostLaunchPolicy where
  sandboxTool         : String := "bwrap"
  sandboxFlags        : List String :=
    [ "--unshare-all", "--cap-drop", "ALL", "--new-session", "--die-with-parent", "--clearenv" ]
  seccompFd           : Nat := 3
  engineTool          : String := "wasmtime"
  engineFlags         : List String :=
    [ "run"
    , "-C", "cache=n"
    , "-C", "parallel-compilation=n"
    , "-W", "simd=n"
    , "-W", "relaxed-simd=n"
    , "-W", "threads=n"
    , "-W", "shared-memory=n"
    , "-W", "multi-memory=n"
    , "-W", "memory64=n"
    , "-S", "inherit-network=n"
    , "-S", "inherit-env=n"
    , "-S", "tcp=n"
    , "-S", "udp=n"
    , "-S", "allow-ip-name-lookup=n" ]
  preloadModuleName   : String := "app"
  pinnedAdapterDigest : List UInt8
  deriving DecidableEq, BEq, Repr

/-- Explicit host-assumption validity predicate encoding every host operational requirement:
    `bwrap` isolation, `--seccomp <fd>=3` (preserving stdin=0/stdout=1), `wasmtime --preload app=...`,
    disabled cache, disabled parallel compilation, disabled SIMD + relaxed-SIMD, disabled threads +
    shared-memory, and a 32-byte pinned adapter SHA-256 digest. -/
def WasmHostLaunchPolicy.Valid (p : WasmHostLaunchPolicy) : Prop :=
  p.sandboxTool = "bwrap" ∧
  "--unshare-all" ∈ p.sandboxFlags ∧
  "--clearenv" ∈ p.sandboxFlags ∧
  "--die-with-parent" ∈ p.sandboxFlags ∧
  3 ≤ p.seccompFd ∧
  p.engineTool = "wasmtime" ∧
  "cache=n" ∈ p.engineFlags ∧
  "parallel-compilation=n" ∈ p.engineFlags ∧
  "simd=n" ∈ p.engineFlags ∧
  "relaxed-simd=n" ∈ p.engineFlags ∧
  "threads=n" ∈ p.engineFlags ∧
  "shared-memory=n" ∈ p.engineFlags ∧
  p.preloadModuleName = "app" ∧
  p.pinnedAdapterDigest.length = 32

def WasmHostLaunchPolicy.checkValid (p : WasmHostLaunchPolicy) : Bool :=
  decide (p.sandboxTool = "bwrap") &&
  decide ("--unshare-all" ∈ p.sandboxFlags) &&
  decide ("--clearenv" ∈ p.sandboxFlags) &&
  decide ("--die-with-parent" ∈ p.sandboxFlags) &&
  decide (3 ≤ p.seccompFd) &&
  decide (p.engineTool = "wasmtime") &&
  decide ("cache=n" ∈ p.engineFlags) &&
  decide ("parallel-compilation=n" ∈ p.engineFlags) &&
  decide ("simd=n" ∈ p.engineFlags) &&
  decide ("relaxed-simd=n" ∈ p.engineFlags) &&
  decide ("threads=n" ∈ p.engineFlags) &&
  decide ("shared-memory=n" ∈ p.engineFlags) &&
  decide (p.preloadModuleName = "app") &&
  decide (p.pinnedAdapterDigest.length = 32)

theorem WasmHostLaunchPolicy.checkValid_eq_true_iff (p : WasmHostLaunchPolicy) :
    p.checkValid = true ↔ p.Valid := by
  unfold WasmHostLaunchPolicy.checkValid WasmHostLaunchPolicy.Valid
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩

def defaultWasmtimeLaunchPolicy (adapterSha256 : List UInt8) : WasmHostLaunchPolicy :=
  { pinnedAdapterDigest := adapterSha256 }

theorem defaultWasmtimeLaunchPolicy_valid (adapterSha256 : List UInt8)
    (hlen : adapterSha256.length = 32) :
    (defaultWasmtimeLaunchPolicy adapterSha256).Valid := by
  simp only [defaultWasmtimeLaunchPolicy, WasmHostLaunchPolicy.Valid]
  refine ⟨trivial, by decide, by decide, by decide, by decide, trivial,
          by decide, by decide, by decide, by decide, by decide, by decide, trivial, hlen⟩

/-- Operational errors returned by the preloaded framed adapter transport model. -/
inductive AdapterTransportErr where
  | badHostPolicy
  | badApp (err : WasmAppValidationErr)
  | badAdapter (err : AdapterValidationErr)
  | layoutMismatch
  | entryLinkMismatch
  | adapterDigestUnpinned
  | abiErr (err : AbiErr)
  | appTrapped (kind : TrapKind)
  | appOutOfFuel
  | invalidReturnShape
  | outputBoundsExceeded (outLen effLen : Nat)
  deriving DecidableEq, BEq, Repr

/-- Formal operational semantics of the preloaded fixed frame-adapter transport under the
    pinned host assumptions:
    1. Enforces `policy.checkValid`, matching private memory layouts, exact adapter link
       contract (`appContract.entryName == "handle_frame" ∧ appContract.entrySig == .i32PairToI32`),
       and pinned adapter digest agreement between profile and host launch policy.
    2. Validates the private app bytes (`validatePrivateApp`) and fixed adapter bytes
       (`validateFixedAdapter`, failing closed if `adapterDigest = none`).
    3. Decodes the 16B request header + state + input from stdin bytes.
    4. Stages state into `stateRegion` (`0x001000`) and input into `inputRegion` (`0x002000`)
       (leaving `secretRegion` untouched).
    5. Invokes preloaded `app.handle_frame(mode, in_len)` via `Wasm.execModule`.
    6. Packs and writes the 20B response header + public `postState` + `output` + `effects`
       onto stdout wire bytes (strictly excluding `secretRegion`).

    **`headerRegion` projection boundary note**: `runAdapterTransport` models the logical
    framing transport abstraction directly over `stateRegion`, `inputRegion`, `outputRegion`,
    and `effectRegion` without writing request/response headers or WASI iovec/nread scratch
    bytes into `headerRegion` (`[0, headerRegion.len)`). On a concrete Wasmtime host,
    `frame_adapter.wasm` uses `headerRegion` exclusively as adapter-owned transport scratch.
    Because `WasmPrivateLayout.Valid` enforces pairwise disjointness between `headerRegion`
    and all 7 application regions (`state`, `input`, `output`, `effect`, `entropy`, `secret`,
    `scratch`), any compliant private application that does not read adapter-owned
    `headerRegion` bytes executes identically under direct `Wasm.execModule` and preloaded
    `frame_adapter.wasm` (final memories agree outside adapter-owned `headerRegion`). -/
def runAdapterTransport
    (appContract : WasmAppContract)
    (adapterProf : WasmFrameAdapterProfile)
    (policy : WasmHostLaunchPolicy)
    (appBytes adapterBytes : List UInt8)
    (appDigest adapterDigest : Option (List UInt8))
    (initMem : WasmMem)
    (stdinBytes : List UInt8) :
    Except AdapterTransportErr (List UInt8 × WasmMem × WasmCostVec) :=
  if !policy.checkValid then
    .error .badHostPolicy
  else if adapterProf.layout ≠ appContract.layout then
    .error .layoutMismatch
  else if appContract.entryName ≠ "handle_frame" ∨ appContract.entrySig ≠ .i32PairToI32 then
    .error .entryLinkMismatch
  else if adapterProf.pinnedAdapterDigest ≠ policy.pinnedAdapterDigest then
    .error .adapterDigestUnpinned
  else
    match validatePrivateApp appContract appBytes appDigest with
    | .error e => .error (.badApp e)
    | .ok vm =>
      match validateFixedAdapter adapterProf adapterBytes adapterDigest with
      | .error e => .error (.badAdapter e)
      | .ok _ =>
        let layout := appContract.layout
        match decodeWasmFrameHeaderPrefix stdinBytes with
        | .error e => .error (.abiErr e)
        | .ok (hdr, r1) =>
          let stLen := hdr.stateLen.toNat
          let inLen := hdr.inLen.toNat
          if stLen > layout.stateRegion.len then
            .error (.abiErr (.stateTooLarge stLen layout.stateRegion.len))
          else if inLen > layout.inputRegion.len then
            .error (.abiErr (.inputTooLarge inLen layout.inputRegion.len))
          else
            match splitExactAbi stLen r1 with
            | .error e => .error (.abiErr e)
            | .ok (stBytes, r2) =>
              match splitExactAbi inLen r2 with
              | .error e => .error (.abiErr e)
              | .ok (inBytes, r3) =>
                if !r3.isEmpty then
                  .error (.abiErr .trailingBytes)
                else
                  let m1 := writeBytes initMem layout.stateRegion.base stBytes
                  let m2 := writeBytes m1 layout.inputRegion.base inBytes
                  match Wasm.execModule vm.mod appContract.entryName
                          [.i32 hdr.mode, .i32 hdr.inLen] m2 appContract.fuelLimit with
                  | .trap tk _ _ => .error (.appTrapped tk)
                  | .outOfFuel _ _ => .error .appOutOfFuel
                  | .ok [.i32 retVal] finalMem cost =>
                    let (status, outLen, effLen) := unpackFrameRet retVal
                    if retVal.toInt < 0 then
                      let errReply : WasmMachineReply :=
                        { status := status, postState := [], output := [], effects := [] }
                      match encodeWasmMachineReply layout errReply with
                      | .ok wire => .ok (wire, finalMem, cost)
                      | .error e => .error (.abiErr e)
                    else if outLen > layout.outputRegion.len || effLen > layout.effectRegion.len then
                      .error (.outputBoundsExceeded outLen effLen)
                    else
                      let pubReply := extractPublicReplyMem layout finalMem status stLen outLen effLen
                      match encodeWasmMachineReply layout pubReply with
                      | .ok wire => .ok (wire, finalMem, cost)
                      | .error e => .error (.abiErr e)
                  | .ok _ _ _ => .error .invalidReturnShape

/-- Any invalid host launch policy is strictly rejected by `runAdapterTransport`. -/
theorem runAdapterTransport_rejects_bad_host_policy
    (appContract : WasmAppContract)
    (adapterProf : WasmFrameAdapterProfile)
    (policy : WasmHostLaunchPolicy)
    (appBytes adapterBytes : List UInt8)
    (appDigest adapterDigest : Option (List UInt8))
    (initMem : WasmMem)
    (stdinBytes : List UInt8)
    (hBad : ¬ policy.Valid) :
    runAdapterTransport appContract adapterProf policy appBytes adapterBytes
      appDigest adapterDigest initMem stdinBytes = .error .badHostPolicy := by
  have hFalse : policy.checkValid = false := by
    cases h : policy.checkValid with
    | false => rfl
    | true => exact False.elim (hBad ((policy.checkValid_eq_true_iff).mp h))
  unfold runAdapterTransport
  simp [hFalse]

/-- Any application contract whose entry symbol/signature does not match the fixed adapter's
    `app.handle_frame : (i32, i32) -> (i32)` link interface is strictly rejected. -/
theorem runAdapterTransport_rejects_entry_link_mismatch
    (appContract : WasmAppContract)
    (adapterProf : WasmFrameAdapterProfile)
    (policy : WasmHostLaunchPolicy)
    (appBytes adapterBytes : List UInt8)
    (appDigest adapterDigest : Option (List UInt8))
    (initMem : WasmMem)
    (stdinBytes : List UInt8)
    (hPolicy : policy.Valid)
    (hLayoutEq : adapterProf.layout = appContract.layout)
    (hMismatch : appContract.entryName ≠ "handle_frame" ∨ appContract.entrySig ≠ .i32PairToI32) :
    runAdapterTransport appContract adapterProf policy appBytes adapterBytes
      appDigest adapterDigest initMem stdinBytes = .error .entryLinkMismatch := by
  have hPolicyB : policy.checkValid = true := (policy.checkValid_eq_true_iff).mpr hPolicy
  unfold runAdapterTransport
  simp only [hPolicyB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             hLayoutEq, ne_eq, not_true_eq_false, hMismatch]

/-- **Host-Assumption & Adapter Transport Projection Theorem (`adapter_transport_projection_sound`)**:
    Under the explicit pinned host launch assumptions (`bwrap` + `seccomp <fd>=3` +
    `wasmtime --preload app=<app.wasm> -C cache=n -C parallel-compilation=n -W simd=n
    -W relaxed-simd=n -W threads=n -W shared-memory=n`) and exact fixed-adapter link
    binding (`entryName = "handle_frame" ∧ entrySig = .i32PairToI32`), invoking the
    validated fixed frame adapter on framed stdin/stdout bytes computes the EXACT same
    logical reply, post-state, effects, final memory (modulo adapter-owned `headerRegion`
    scratch on concrete Wasmtime hosts, which is pairwise disjoint from all 7 application
    regions), and cost as direct `Wasm.execModule` on the raw `app.wasm` bytes — and
    decodes back cleanly via `decodeWasmMachineReply` (and `decodeWasmPureReply` when
    `stateBytes = []`), with zero secret-region leakage. -/
theorem adapter_transport_projection_sound
    (appContract : WasmAppContract)
    (adapterProf : WasmFrameAdapterProfile)
    (policy : WasmHostLaunchPolicy)
    (appBytes adapterBytes : List UInt8)
    (appDigest adapterDigest : Option (List UInt8))
    (vm : ValidatedModule) (am : AdapterModule)
    (hPolicy : policy.Valid)
    (hEntryName : appContract.entryName = "handle_frame")
    (hEntrySig : appContract.entrySig = .i32PairToI32)
    (hApp : validatePrivateApp appContract appBytes appDigest = .ok vm)
    (hAdapter : validateFixedAdapter adapterProf adapterBytes adapterDigest = .ok am)
    (hLayoutEq : adapterProf.layout = appContract.layout)
    (hDigestPin : adapterProf.pinnedAdapterDigest = policy.pinnedAdapterDigest)
    (initMem : WasmMem)
    (mode : BitVec 32) (stateBytes inputBytes : List UInt8)
    (hstCap : stateBytes.length ≤ appContract.layout.stateRegion.len)
    (hst32 : stateBytes.length < 2 ^ 32)
    (hinCap : inputBytes.length ≤ appContract.layout.inputRegion.len)
    (hin32 : inputBytes.length < 2 ^ 32)
    (retVal : BitVec 32) (finalMem : WasmMem) (cost : WasmCostVec)
    (hDirect :
      let m0 := writeBytes (writeBytes initMem appContract.layout.stateRegion.base stateBytes)
                  appContract.layout.inputRegion.base inputBytes
      Wasm.execModule vm.mod appContract.entryName
        [.i32 mode, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 appContract.fuelLimit =
        .ok [.i32 retVal] finalMem cost)
    (hNonNeg : ¬ (retVal.toInt < 0))
    (houtCap : (unpackFrameRet retVal).2.1 ≤ appContract.layout.outputRegion.len)
    (hout32 : (unpackFrameRet retVal).2.1 < 2 ^ 32)
    (heffCap : (unpackFrameRet retVal).2.2 ≤ appContract.layout.effectRegion.len)
    (heff32 : (unpackFrameRet retVal).2.2 < 2 ^ 32) :
    let reqHdr : WasmFrameHeader :=
      { magic := WASM_FRAME_MAGIC, mode := mode,
        inLen := BitVec.ofNat 32 inputBytes.length,
        stateLen := BitVec.ofNat 32 stateBytes.length }
    let stdinBytes := encodeWasmFrameHeader reqHdr ++ stateBytes ++ inputBytes
    let expectedReply :=
      extractPublicReplyMem appContract.layout finalMem 0#32
        stateBytes.length (unpackFrameRet retVal).2.1 (unpackFrameRet retVal).2.2
    ∃ stdoutBytes,
      runAdapterTransport appContract adapterProf policy appBytes adapterBytes
        appDigest adapterDigest initMem stdinBytes = .ok (stdoutBytes, finalMem, cost) ∧
      decodeWasmMachineReply appContract.layout stdoutBytes = .ok expectedReply ∧
      (∀ (mAlt : WasmMem),
        MemAgreeOutside appContract.layout.secretRegion finalMem mAlt →
        extractPublicReplyMem appContract.layout mAlt 0#32
          stateBytes.length (unpackFrameRet retVal).2.1 (unpackFrameRet retVal).2.2 =
          expectedReply) := by
  have hPolicyB : policy.checkValid = true := (policy.checkValid_eq_true_iff).mpr hPolicy
  have hLayoutValid : appContract.layout.Valid :=
    (validatePrivateApp_implies_decode_and_validate hApp).2.1
  intro reqHdr stdinBytes expectedReply
  have hstLenEq : expectedReply.postState.length = stateBytes.length := by
    simp [expectedReply, extractPublicReplyMem, readBytes_length]
  have houtLenEq : expectedReply.output.length = (unpackFrameRet retVal).2.1 := by
    simp [expectedReply, extractPublicReplyMem, readBytes_length]
  have heffLenEq : expectedReply.effects.length = (unpackFrameRet retVal).2.2 := by
    simp [expectedReply, extractPublicReplyMem, readBytes_length]
  have hEnc := decodeWasmMachineReply_encodeWasmMachineReply appContract.layout expectedReply
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases hEnc with ⟨stdoutBytes, hEncOk, _, hDecOk⟩
  refine ⟨stdoutBytes, ?_, hDecOk, ?_⟩
  · unfold runAdapterTransport
    have hNoLinkMismatch : ¬ (appContract.entryName ≠ "handle_frame" ∨ appContract.entrySig ≠ .i32PairToI32) := by
      simp [hEntryName, hEntrySig]
    simp only [hPolicyB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               hLayoutEq, hNoLinkMismatch, hDigestPin, ne_eq, eq_self, not_true_eq_false,
               hApp, hAdapter]
    have hpre : decodeWasmFrameHeaderPrefix stdinBytes = .ok (reqHdr, stateBytes ++ inputBytes) := by
      simpa [stdinBytes, List.append_assoc] using
        decodeWasmFrameHeaderPrefix_encode reqHdr (stateBytes ++ inputBytes) rfl
    rw [hpre]
    simp only [reqHdr, bv32_ofNat_toNat_of_lt hst32, bv32_ofNat_toNat_of_lt hin32]
    have hnotSt : ¬ (stateBytes.length > appContract.layout.stateRegion.len) := by omega
    have hnotIn : ¬ (inputBytes.length > appContract.layout.inputRegion.len) := by omega
    simp only [hnotSt, hnotIn, ↓reduceIte]
    rw [splitExactAbi_append stateBytes inputBytes]
    dsimp only
    have hsplitIn := splitExactAbi_append inputBytes []
    simp only [List.append_nil] at hsplitIn
    rw [hsplitIn]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only at hDirect
    rw [hDirect]
    have hUnpack : (unpackFrameRet retVal).1 = 0#32 := by
      unfold unpackFrameRet; simp [hNonNeg]
    have hnotBounds :
        (decide ((unpackFrameRet retVal).2.1 > appContract.layout.outputRegion.len) ||
         decide ((unpackFrameRet retVal).2.2 > appContract.layout.effectRegion.len)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hNonNeg, ↓reduceIte, hnotBounds, Bool.false_eq_true, hUnpack]
    rw [hEncOk]
  · intro mAlt hAgree
    have hSec := public_reply_independent_of_secret_region hLayoutValid hAgree 0#32
      stateBytes.length (unpackFrameRet retVal).2.1 (unpackFrameRet retVal).2.2
      hstCap houtCap heffCap
    exact hSec.1.symm

/-- Negative-status projection theorem: when `handle_frame` returns a negative error code,
    the fixed adapter cleanly emits a 20-byte error response header with zero payload/state/effects. -/
theorem adapter_transport_error_status_sound
    (appContract : WasmAppContract)
    (adapterProf : WasmFrameAdapterProfile)
    (policy : WasmHostLaunchPolicy)
    (appBytes adapterBytes : List UInt8)
    (appDigest adapterDigest : Option (List UInt8))
    (vm : ValidatedModule) (am : AdapterModule)
    (hPolicy : policy.Valid)
    (hEntryName : appContract.entryName = "handle_frame")
    (hEntrySig : appContract.entrySig = .i32PairToI32)
    (hApp : validatePrivateApp appContract appBytes appDigest = .ok vm)
    (hAdapter : validateFixedAdapter adapterProf adapterBytes adapterDigest = .ok am)
    (hLayoutEq : adapterProf.layout = appContract.layout)
    (hDigestPin : adapterProf.pinnedAdapterDigest = policy.pinnedAdapterDigest)
    (initMem : WasmMem)
    (mode : BitVec 32) (stateBytes inputBytes : List UInt8)
    (hstCap : stateBytes.length ≤ appContract.layout.stateRegion.len)
    (hst32 : stateBytes.length < 2 ^ 32)
    (hinCap : inputBytes.length ≤ appContract.layout.inputRegion.len)
    (hin32 : inputBytes.length < 2 ^ 32)
    (retVal : BitVec 32) (finalMem : WasmMem) (cost : WasmCostVec)
    (hDirect :
      let m0 := writeBytes (writeBytes initMem appContract.layout.stateRegion.base stateBytes)
                  appContract.layout.inputRegion.base inputBytes
      Wasm.execModule vm.mod appContract.entryName
        [.i32 mode, .i32 (BitVec.ofNat 32 inputBytes.length)] m0 appContract.fuelLimit =
        .ok [.i32 retVal] finalMem cost)
    (hNeg : retVal.toInt < 0) :
    let reqHdr : WasmFrameHeader :=
      { magic := WASM_FRAME_MAGIC, mode := mode,
        inLen := BitVec.ofNat 32 inputBytes.length,
        stateLen := BitVec.ofNat 32 stateBytes.length }
    let stdinBytes := encodeWasmFrameHeader reqHdr ++ stateBytes ++ inputBytes
    let errReply : WasmMachineReply :=
      { status := retVal, postState := [], output := [], effects := [] }
    ∃ stdoutBytes,
      runAdapterTransport appContract adapterProf policy appBytes adapterBytes
        appDigest adapterDigest initMem stdinBytes = .ok (stdoutBytes, finalMem, cost) ∧
      stdoutBytes.length = WASM_RESP_HEADER_BYTES ∧
      decodeWasmMachineReply appContract.layout stdoutBytes = .ok errReply := by
  have hPolicyB : policy.checkValid = true := (policy.checkValid_eq_true_iff).mpr hPolicy
  intro reqHdr stdinBytes errReply
  have hEnc := decodeWasmMachineReply_encodeWasmMachineReply appContract.layout errReply
    (by simp [errReply]) (by simp [errReply]) (by simp [errReply]) (by simp [errReply])
    (by simp [errReply]) (by simp [errReply])
  rcases hEnc with ⟨stdoutBytes, hEncOk, hLen, hDecOk⟩
  refine ⟨stdoutBytes, ?_, by simpa [errReply] using hLen, hDecOk⟩
  unfold runAdapterTransport
  have hNoLinkMismatch : ¬ (appContract.entryName ≠ "handle_frame" ∨ appContract.entrySig ≠ .i32PairToI32) := by
    simp [hEntryName, hEntrySig]
  simp only [hPolicyB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             hLayoutEq, hNoLinkMismatch, hDigestPin, ne_eq, eq_self, not_true_eq_false,
             hApp, hAdapter]
  have hpre : decodeWasmFrameHeaderPrefix stdinBytes = .ok (reqHdr, stateBytes ++ inputBytes) := by
    simpa [stdinBytes, List.append_assoc] using
      decodeWasmFrameHeaderPrefix_encode reqHdr (stateBytes ++ inputBytes) rfl
  rw [hpre]
  simp only [reqHdr, bv32_ofNat_toNat_of_lt hst32, bv32_ofNat_toNat_of_lt hin32]
  have hnotSt : ¬ (stateBytes.length > appContract.layout.stateRegion.len) := by omega
  have hnotIn : ¬ (inputBytes.length > appContract.layout.inputRegion.len) := by omega
  simp only [hnotSt, hnotIn, ↓reduceIte]
  rw [splitExactAbi_append stateBytes inputBytes]
  dsimp only
  have hsplitIn := splitExactAbi_append inputBytes []
  simp only [List.append_nil] at hsplitIn
  rw [hsplitIn]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only at hDirect
  rw [hDirect]
  have hUnpack : (unpackFrameRet retVal).1 = retVal := by
    unfold unpackFrameRet; simp [hNeg]
  simp only [hNeg, ↓reduceIte, hUnpack]
  rw [hEncOk]

/-- Helper: lift a kernel-decidable error-equality check to an `Except.error` equality. -/
theorem except_eq_error_of_check {ε α : Type} [DecidableEq ε] {x : Except ε α} {e : ε}
    (h : (match x with | .error e' => decide (e' = e) | .ok _ => false) = true) :
    x = .error e := by
  cases x with
  | ok _ => cases h
  | error e' => simp only [decide_eq_true_eq] at h; rw [h]

/-! ## 7. Law-Carrying `WrelaCore.TargetMachine` Instantiation for `wasm_int` -/

/-- Target-level execution input bundle for `WrelaCore.TargetMachine` over `wasm_int`. -/
structure WasmCoreInput where
  mode         : BitVec 32
  stateBytes   : List UInt8
  inputBytes   : List UInt8
  entropyBytes : List UInt8
  initMem      : WasmMem
  deriving BEq, Repr

/-- Target-level execution output bundle returned by clean halting `wasm_int` runs. -/
structure WasmCoreOutput where
  vals : List Val
  mem  : WasmMem
  deriving DecidableEq, BEq, Repr

/-- Small-step state machine wrapping `Wasm.ExecState` and terminal outcomes so
    `WrelaCore.TargetMachine.MachineSemantics.ofStep` and `ObservationModel.ofStepObs`
    derive all execution laws (`runFuel_zero`, `runFuel_one`, `runFuel_add`, `halt_stable`,
    `runFuel_mono_halt`, `exec_deterministic`, `eraseObs_fuel_eq`, `eraseObs_eq_exec`)
    across all 5 `WrelaCore.TargetMachine.ExecOutcome` variants. -/
inductive WasmCoreState where
  | running      (m : WasmModule) (st : ExecState)
  | haltedOk     (vals : List Val) (mem : WasmMem) (cost : WasmCostVec)
  | haltedReject (code : Nat) (cost : WasmCostVec)
  | trapped      (kind : TrapKind) (mem : WasmMem) (cost : WasmCostVec)
  deriving BEq, Repr

def WasmCoreState.costOf : WasmCoreState → WasmCostVec
  | .running _ st        => st.cost
  | .haltedOk _ _ cost   => cost
  | .haltedReject _ cost => cost
  | .trapped _ _ cost    => cost

def wasmClassifyCoreState :
    WasmCoreState → Option (WrelaCore.TargetMachine.ExecOutcome WasmCoreOutput WasmCostVec)
  | .running _ _           => none
  | .haltedOk vals mem c   => some (.haltOk { vals := vals, mem := mem } c)
  | .haltedReject code c   => some (.haltReject code c)
  | .trapped kind _ _      => some (.fault (reprStr kind))

def liftWasmObsControl : List WasmObsEvent → Nat
  | [] => 0
  | .branch true :: _  => 1
  | .branch false :: _ => 2
  | .ret :: _          => 3
  | .br d :: _         => 10 + d
  | .call f :: _       => 1000 + f
  | _ :: rest          => liftWasmObsControl rest

def liftWasmObsRanges : List WasmObsEvent → List (Nat × Nat)
  | [] => []
  | .memLoad ea w :: rest  => (ea, w) :: liftWasmObsRanges rest
  | .memStore ea w :: rest => (ea, w) :: liftWasmObsRanges rest
  | _ :: rest              => liftWasmObsRanges rest

def liftWasmObsVarLat : List WasmObsEvent → Option (Nat × Nat)
  | [] => none
  | .divRem32 _ _ a b :: _ => some (a.toNat, b.toNat)
  | .divRem64 _ _ a b :: _ => some (a.toNat, b.toNat)
  | _ :: rest              => liftWasmObsVarLat rest

def liftWasmObsEvents (evs : List WasmObsEvent) (cost : WasmCostVec) (isTrap : Bool) :
    WrelaCore.TargetMachine.TargetObsEvent WasmCostVec where
  controlDecision := liftWasmObsControl evs
  touchedRanges   := liftWasmObsRanges evs
  varLatencyOps   := liftWasmObsVarLat evs
  trapped         := isTrap
  stepCost        := cost

/-- Single observed step wrapping `Wasm.stepWasmObs` directly (zero duplicated evaluators). -/
def wasmStepCoreObs :
    WasmCoreState → Option (WasmCoreState × WrelaCore.TargetMachine.TargetObsEvent WasmCostVec)
  | .running m st =>
    match stepWasmObs m st with
    | .cont st' evs =>
      some (.running m st', liftWasmObsEvents evs st'.cost false)
    | .halt vals mem cost evs =>
      match vals with
      | [.i32 retVal] =>
        if retVal.toInt < 0 then
          some (.haltedReject retVal.toNat cost, liftWasmObsEvents evs cost false)
        else
          some (.haltedOk vals mem cost, liftWasmObsEvents evs cost false)
      | _ =>
        some (.haltedOk vals mem cost, liftWasmObsEvents evs cost false)
    | .trap kind mem cost evs =>
      some (.trapped kind mem cost, liftWasmObsEvents evs cost true)
  | .haltedOk _ _ _    => none
  | .haltedReject _ _  => none
  | .trapped _ _ _     => none

/-- Single unobserved step defined as the exact first projection of `wasmStepCoreObs`. -/
def wasmStepCore (s : WasmCoreState) : Option WasmCoreState :=
  (wasmStepCoreObs s).map Prod.fst

theorem wasmStepCoreObs_fst_eq_step (s : WasmCoreState) :
    (wasmStepCoreObs s).map Prod.fst = wasmStepCore s := rfl

theorem wasmHaltStable (s : WasmCoreState)
    (o : WrelaCore.TargetMachine.ExecOutcome WasmCoreOutput WasmCostVec)
    (h : wasmClassifyCoreState s = some o) :
    o.isTerminal = true ∧ wasmStepCore s = none := by
  cases s with
  | running _ _ => cases h
  | haltedOk _ _ _ =>
    injection h with hEq; subst hEq
    exact ⟨rfl, rfl⟩
  | haltedReject _ _ =>
    injection h with hEq; subst hEq
    exact ⟨rfl, rfl⟩
  | trapped _ _ _ =>
    injection h with hEq; subst hEq
    exact ⟨rfl, rfl⟩

/-- Initialize a `WasmCoreState` from a `WasmAppContract`, decoded `WasmModule`, and
    `WasmCoreInput` (staging public state, input, and entropy into linear memory). -/
def wasmInitCoreState (c : WasmAppContract) (m : WasmModule) (inp : WasmCoreInput) : WasmCoreState :=
  let m0 := preparePrivateMem c.layout inp.initMem inp.stateBytes inp.inputBytes inp.entropyBytes
  match findExportedFunc m c.entryName with
  | none => .trapped .invalidState m0 WasmCostVec.zero
  | some fidx =>
    let args : List Val :=
      match c.entrySig with
      | .i32PairToI32 => [.i32 inp.mode, .i32 (BitVec.ofNat 32 inp.inputBytes.length)]
      | .i64PairToI64 => [.i64 (BitVec.ofNat 64 inp.mode.toNat), .i64 (BitVec.ofNat 64 inp.inputBytes.length)]
    match initExecState m fidx args m0 with
    | none => .trapped .invalidState m0 WasmCostVec.zero
    | some st0 => .running m st0

/-- Law-carrying `WrelaCore.TargetMachine.MachineSemantics` for `wasm_int` private apps.
    Automatically satisfies `runFuel_zero`, `runFuel_one`, `runFuel_add`, `halt_stable`,
    `runFuel_mono_halt`, `exec_terminal_iff`, `exec_diverge_iff`, `exec_not_timeout`,
    and `exec_deterministic` across all 5 `ExecOutcome` variants. -/
def wasmMachineSemantics (c : WasmAppContract) :
    WrelaCore.TargetMachine.MachineSemantics
      WasmCoreState WasmModule WasmCoreInput WasmCoreOutput WasmCostVec :=
  WrelaCore.TargetMachine.MachineSemantics.ofStep
    (wasmInitCoreState c)
    wasmStepCore
    wasmClassifyCoreState
    (fun _ => "wasm_invalid_step")
    wasmHaltStable

/-- Law-carrying `WrelaCore.TargetMachine.ObservationModel` over the single observed step
    `wasmStepCoreObs` (proved `eraseObs_fuel_eq` and `eraseObs_eq_exec`). -/
def wasmObservationModel (c : WasmAppContract) :
    WrelaCore.TargetMachine.ObservationModel
      WasmCoreState WasmModule WasmCoreInput WasmCoreOutput WasmCostVec
      (WrelaCore.TargetMachine.TargetObsTrace WasmCostVec)
      (wasmMachineSemantics c) :=
  WrelaCore.TargetMachine.ObservationModel.ofStepObs
    "wrela.obs.wasm_int_ct_ranges"
    (wasmInitCoreState c)
    wasmStepCore
    wasmStepCoreObs
    wasmStepCoreObs_fst_eq_step
    wasmClassifyCoreState
    (fun _ => "wasm_invalid_step")
    WasmCoreState.costOf
    WasmCostVec.zero
    (fun s => { controlDecision := 0, touchedRanges := [], varLatencyOps := none,
                trapped := true, stepCost := s.costOf })
    wasmHaltStable

/-- Component-wise addition monotonicity for 5-axis `WasmCostVec`. -/
theorem WasmCostVec.add_le_add {a b c d : WasmCostVec} (hac : a.le c) (hbd : b.le d) :
    (a.add b).le (c.add d) :=
  ⟨Nat.add_le_add hac.1 hbd.1,
   Nat.add_le_add hac.2.1 hbd.2.1,
   Nat.add_le_add hac.2.2.1 hbd.2.2.1,
   Nat.add_le_add hac.2.2.2.1 hbd.2.2.2.1,
   Nat.add_le_add hac.2.2.2.2 hbd.2.2.2.2⟩

/-- Law-carrying `WrelaCore.TargetMachine.ResourceModel` for 5-axis `WasmCostVec`. -/
def wasmResourceModel : WrelaCore.TargetMachine.ResourceModel WasmCostVec WasmCostVec where
  costModelId       := "wrela.cost.wasm_int_5axis"
  zero              := WasmCostVec.zero
  add               := WasmCostVec.add
  le                := WasmCostVec.le
  budgetValid       := fun _ => True
  budgetEval        := fun b _ => b
  withinBudget      := fun b _ c => c.le b
  add_assoc         := cost_add_assoc
  zero_add          := cost_zero_left
  add_zero          := cost_zero_right
  le_refl           := WasmCostVec.le_refl
  le_trans          := fun _ _ _ => WasmCostVec.le_trans
  cost_monotone     := fun _ _ _ _ => WasmCostVec.add_le_add
  le_add_right      := WasmCostVec.le_add_right
  withinBudget_mono := fun _ _ _ _ hle hcb => WasmCostVec.le_trans hle hcb

/-- Project a `WasmPrivateLayout` into `WrelaCore.TargetMachine.MemoryLayout` with separate
    Harvard code space above linear memory (`[memBytes, memBytes + maxCodeBytes)`), linear
    memory RAM `[0, memBytes)`, and all 7 data sub-regions (`input`, `output`, `effects`,
    `entropy`, `secret`, `scratch`, `state` as `stack`). -/
def WasmPrivateLayout.toCoreMemoryLayout (layoutId : String) (l : WasmPrivateLayout)
    (maxCodeBytes : Nat := 262144) : WrelaCore.TargetMachine.MemoryLayout where
  layoutId       := layoutId
  code           := { base := l.memBytes, len := maxCodeBytes }
  ram            := { base := 0, len := l.memBytes }
  stack          := { base := l.stateRegion.base, len := l.stateRegion.len }
  scratch        := { base := l.scratchRegion.base, len := l.scratchRegion.len }
  input          := { base := l.inputRegion.base, len := l.inputRegion.len }
  output         := { base := l.outputRegion.base, len := l.outputRegion.len }
  effects        := { base := l.effectRegion.base, len := l.effectRegion.len }
  entropy        := { base := l.entropyRegion.base, len := l.entropyRegion.len }
  secret         := { base := l.secretRegion.base, len := l.secretRegion.len }
  maxCodeBytes   := maxCodeBytes
  maxFrameBytes  := min l.inputRegion.len l.outputRegion.len
  maxArrayLen    := (min l.inputRegion.len l.outputRegion.len) / 8
  alignBytes     := 16
  addrSpaceLimit := 2 ^ 64

def compactCoreMemoryLayout : WrelaCore.TargetMachine.MemoryLayout :=
  compactPrivateLayout.toCoreMemoryLayout "wasm_int_compact_128k"

def standardCoreMemoryLayout : WrelaCore.TargetMachine.MemoryLayout :=
  standardPrivateLayout.toCoreMemoryLayout "wasm_int_standard_36p"

theorem compactCoreMemoryLayout_valid : compactCoreMemoryLayout.Valid :=
  (WrelaCore.TargetMachine.MemoryLayout.checkValid_eq_true_iff compactCoreMemoryLayout).mp (by decide)

theorem standardCoreMemoryLayout_valid : standardCoreMemoryLayout.Valid :=
  (WrelaCore.TargetMachine.MemoryLayout.checkValid_eq_true_iff standardCoreMemoryLayout).mp (by decide)

/-! ### 7.1 Canonical `ProgramEncoding` with Unconditional Trailing-Byte Rejection -/

private theorem decodeU32LebAux_append (step acc : Nat) (bs suf : List UInt8)
    (v : Nat) (r : List UInt8)
    (h : decodeU32LebAux step acc bs = .ok (v, r)) :
    decodeU32LebAux step acc (bs ++ suf) = .ok (v, r ++ suf) := by
  induction hrem : 5 - step generalizing step acc bs with
  | zero =>
    unfold decodeU32LebAux at h ⊢
    cases bs with
    | nil => cases h
    | cons b rest =>
      have hge : step ≥ 4 := by omega
      simp only [List.cons_append, hge, ↓reduceIte] at h ⊢
      by_cases h1 : b.toNat ≥ 128
      · simp [h1] at h
      · simp only [h1, ↓reduceIte] at h ⊢
        by_cases h2 : (b.toNat == 0) = true
        · simp [h2] at h
        · simp only [h2] at h ⊢
          by_cases h3 : b.toNat ≥ 16
          · simp [h3] at h
          · simp only [h3, ↓reduceIte] at h ⊢
            injection h with hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            rfl
  | succ k ih =>
    unfold decodeU32LebAux at h ⊢
    cases bs with
    | nil => cases h
    | cons b rest =>
      simp only [List.cons_append]
      by_cases hge : step ≥ 4
      · simp only [hge, ↓reduceIte] at h ⊢
        by_cases h1 : b.toNat ≥ 128
        · simp [h1] at h
        · simp only [h1, ↓reduceIte] at h ⊢
          by_cases h2 : (b.toNat == 0) = true
          · simp [h2] at h
          · simp only [h2] at h ⊢
            by_cases h3 : b.toNat ≥ 16
            · simp [h3] at h
            · simp only [h3, ↓reduceIte] at h ⊢
              injection h with hp
              rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              rfl
      · simp only [hge, ↓reduceIte] at h ⊢
        by_cases hlt : b.toNat < 128
        · simp only [hlt, ↓reduceIte] at h ⊢
          by_cases h0 : (decide (step > 0) && (b.toNat == 0)) = true
          · simp [h0] at h
          · simp only [h0] at h ⊢
            injection h with hp
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            rfl
        · simp only [hlt, ↓reduceIte] at h ⊢
          exact ih (step + 1) (acc + (b.toNat - 128) * 2 ^ (7 * step)) rest h (by omega)

private theorem decodeU32Leb_append {bs suf r : List UInt8} {v : Nat}
    (h : decodeU32Leb bs = .ok (v, r)) :
    decodeU32Leb (bs ++ suf) = .ok (v, r ++ suf) :=
  decodeU32LebAux_append 0 0 bs suf v r h

private theorem takeExact_append_suffix {n : Nat} {bs suf payload rest : List UInt8}
    (h : takeExact n bs = .ok (payload, rest)) :
    takeExact n (bs ++ suf) = .ok (payload, rest ++ suf) := by
  unfold takeExact at h ⊢
  by_cases hlt : bs.length < n
  · simp [hlt] at h
  · have hle : n ≤ bs.length := by omega
    have hnot : ¬ (bs ++ suf).length < n := by simp; omega
    simp only [hlt, ↓reduceIte] at h
    injection h with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    simp only [hnot, ↓reduceIte, List.take_append_of_le_length hle, List.drop_append_of_le_length hle]

private theorem decodeSections_invalid_id (fuel' prevId : Nat) (acc : WasmModule)
    (secId : UInt8) (r0 : List UInt8)
    (h1 : secId ≠ 1) (h3 : secId ≠ 3) (h5 : secId ≠ 5) (h7 : secId ≠ 7) (h10 : secId ≠ 10) :
    (decodeSections (fuel' + 1) prevId acc (secId :: r0)).isOk = false := by
  unfold decodeSections
  dsimp only
  split <;> first | rfl | contradiction

private theorem decodeSections_append_trailing_of_codes
    (fuel prevId : Nat) (acc : WasmModule) (bs : List UInt8) (m : WasmModule)
    (b : UInt8) (extra : List UInt8)
    (h : decodeSections fuel prevId acc bs = .ok m)
    (hacc : acc.codes = [])
    (hnonempty : m.codes ≠ []) :
    (decodeSections fuel prevId acc (bs ++ (b :: extra))).isOk = false := by
  induction fuel generalizing prevId acc bs with
  | zero =>
    cases bs with
    | nil =>
      simp only [decodeSections, Except.ok.injEq] at h
      subst h; exact absurd hacc hnonempty
    | cons _ _ => simp [decodeSections] at h
  | succ fuel' ih =>
    cases bs with
    | nil =>
      simp only [decodeSections, Except.ok.injEq] at h
      subst h; exact absurd hacc hnonempty
    | cons secId r0 =>
      simp only [List.cons_append]
      by_cases hs1 : secId = 1
      · subst hs1
        unfold decodeSections at h ⊢
        simp only [bind, Except.bind, show (1 : UInt8).toNat = 1 from rfl] at h ⊢
        by_cases hord : 1 ≤ prevId
        · simp [hord] at h
        · simp only [hord, ↓reduceIte] at h ⊢
          cases hleb : decodeU32Leb r0 with
          | error _ => rw [hleb] at h; cases h
          | ok p1 =>
            rcases p1 with ⟨secLen, r1⟩
            rw [hleb] at h; rw [decodeU32Leb_append hleb]; dsimp only at h ⊢
            cases htk : takeExact secLen r1 with
            | error _ => rw [htk] at h; cases h
            | ok p2 =>
              rcases p2 with ⟨payload, rRest⟩
              rw [htk] at h; rw [takeExact_append_suffix htk]; dsimp only at h ⊢
              cases hd : decodeVec decodeFuncType payload with
              | error _ => rw [hd] at h; cases h
              | ok p3 =>
                rcases p3 with ⟨ts, rem⟩
                rw [hd] at h; dsimp only at h ⊢
                cases hrem : rem.isEmpty with
                | false => simp [hrem] at h
                | true =>
                  simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact ih 1 { acc with types := ts } rRest h hacc
      · by_cases hs3 : secId = 3
        · subst hs3
          unfold decodeSections at h ⊢
          simp only [bind, Except.bind, show (3 : UInt8).toNat = 3 from rfl] at h ⊢
          by_cases hord : 3 ≤ prevId
          · simp [hord] at h
          · simp only [hord, ↓reduceIte] at h ⊢
            cases hleb : decodeU32Leb r0 with
            | error _ => rw [hleb] at h; cases h
            | ok p1 =>
              rcases p1 with ⟨secLen, r1⟩
              rw [hleb] at h; rw [decodeU32Leb_append hleb]; dsimp only at h ⊢
              cases htk : takeExact secLen r1 with
              | error _ => rw [htk] at h; cases h
              | ok p2 =>
                rcases p2 with ⟨payload, rRest⟩
                rw [htk] at h; rw [takeExact_append_suffix htk]; dsimp only at h ⊢
                cases hd : decodeVec decodeU32Leb payload with
                | error _ => rw [hd] at h; cases h
                | ok p3 =>
                  rcases p3 with ⟨fs, rem⟩
                  rw [hd] at h; dsimp only at h ⊢
                  cases hrem : rem.isEmpty with
                  | false => simp [hrem] at h
                  | true =>
                    simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    exact ih 3 { acc with funcs := fs } rRest h hacc
        · by_cases hs5 : secId = 5
          · subst hs5
            unfold decodeSections at h ⊢
            simp only [bind, Except.bind, show (5 : UInt8).toNat = 5 from rfl] at h ⊢
            by_cases hord : 5 ≤ prevId
            · simp [hord] at h
            · simp only [hord, ↓reduceIte] at h ⊢
              cases hleb : decodeU32Leb r0 with
              | error _ => rw [hleb] at h; cases h
              | ok p1 =>
                rcases p1 with ⟨secLen, r1⟩
                rw [hleb] at h; rw [decodeU32Leb_append hleb]; dsimp only at h ⊢
                cases htk : takeExact secLen r1 with
                | error _ => rw [htk] at h; cases h
                | ok p2 =>
                  rcases p2 with ⟨payload, rRest⟩
                  rw [htk] at h; rw [takeExact_append_suffix htk]; dsimp only at h ⊢
                  cases hd : decodeVec decodeMemLimits payload with
                  | error _ => rw [hd] at h; cases h
                  | ok p3 =>
                    rcases p3 with ⟨ms, rem⟩
                    rw [hd] at h; dsimp only at h ⊢
                    cases hrem : rem.isEmpty with
                    | false => simp [hrem] at h
                    | true =>
                      simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases ms with
                      | nil => exact ih 5 { acc with memory := none } rRest h hacc
                      | cons lim restM =>
                        cases restM with
                        | nil => exact ih 5 { acc with memory := some lim } rRest h hacc
                        | cons _ _ => cases h
          · by_cases hs7 : secId = 7
            · subst hs7
              unfold decodeSections at h ⊢
              simp only [bind, Except.bind, show (7 : UInt8).toNat = 7 from rfl] at h ⊢
              by_cases hord : 7 ≤ prevId
              · simp [hord] at h
              · simp only [hord, ↓reduceIte] at h ⊢
                cases hleb : decodeU32Leb r0 with
                | error _ => rw [hleb] at h; cases h
                | ok p1 =>
                  rcases p1 with ⟨secLen, r1⟩
                  rw [hleb] at h; rw [decodeU32Leb_append hleb]; dsimp only at h ⊢
                  cases htk : takeExact secLen r1 with
                  | error _ => rw [htk] at h; cases h
                  | ok p2 =>
                    rcases p2 with ⟨payload, rRest⟩
                    rw [htk] at h; rw [takeExact_append_suffix htk]; dsimp only at h ⊢
                    cases hd : decodeVec decodeExport payload with
                    | error _ => rw [hd] at h; cases h
                    | ok p3 =>
                      rcases p3 with ⟨es, rem⟩
                      rw [hd] at h; dsimp only at h ⊢
                      cases hrem : rem.isEmpty with
                      | false => simp [hrem] at h
                      | true =>
                        simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        exact ih 7 { acc with exports := es } rRest h hacc
            · by_cases hs10 : secId = 10
              · subst hs10
                unfold decodeSections at h ⊢
                simp only [bind, Except.bind, show (10 : UInt8).toNat = 10 from rfl] at h ⊢
                by_cases hord : 10 ≤ prevId
                · simp [hord] at h
                · simp only [hord, ↓reduceIte] at h ⊢
                  cases hleb : decodeU32Leb r0 with
                  | error _ => rw [hleb] at h; cases h
                  | ok p1 =>
                    rcases p1 with ⟨secLen, r1⟩
                    rw [hleb] at h; rw [decodeU32Leb_append hleb]; dsimp only at h ⊢
                    cases htk : takeExact secLen r1 with
                    | error _ => rw [htk] at h; cases h
                    | ok p2 =>
                      rcases p2 with ⟨payload, rRest⟩
                      rw [htk] at h; rw [takeExact_append_suffix htk]; dsimp only at h ⊢
                      cases hd : decodeVec decodeFuncBody payload with
                      | error _ => rw [hd] at h; cases h
                      | ok p3 =>
                        rcases p3 with ⟨cs, rem⟩
                        rw [hd] at h; dsimp only at h ⊢
                        cases hrem : rem.isEmpty with
                        | false => simp [hrem] at h
                        | true =>
                          simp only [hrem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          cases rRest with
                          | nil =>
                            simp only [List.nil_append]
                            exact decode_rejects_trailing_bytes fuel' { acc with codes := cs } b extra
                          | cons x xs =>
                            have hbad := decode_rejects_trailing_bytes fuel' { acc with codes := cs } x xs
                            rw [h] at hbad
                            cases hbad
              · have hbad := decodeSections_invalid_id fuel' prevId acc secId r0 hs1 hs3 hs5 hs7 hs10
                rw [h] at hbad
                cases hbad

private theorem decodeModule_append_trailing_of_codes
    {bs : List UInt8} {m : WasmModule} (b : UInt8) (extra : List UInt8)
    (h : decodeModule bs = .ok m) (hnonempty : m.codes ≠ []) :
    (decodeModule (bs ++ (b :: extra))).isOk = false := by
  unfold decodeModule at h ⊢
  by_cases hlt : bs.length < 8
  · simp [hlt] at h
  · have hle8 : 8 ≤ bs.length := by omega
    have hnotLt : ¬ (bs ++ (b :: extra)).length < 8 := by simp; omega
    simp only [hlt, ↓reduceIte] at h
    simp only [hnotLt, ↓reduceIte,
               List.take_append_of_le_length (show 4 ≤ bs.length by omega),
               List.drop_append_of_le_length (show 4 ≤ bs.length by omega),
               List.drop_append_of_le_length hle8]
    have htake4 : ((bs.drop 4) ++ (b :: extra)).take 4 = (bs.drop 4).take 4 :=
      List.take_append_of_le_length (by simp; omega)
    rw [htake4]
    by_cases hmag : (bs.take 4 != WASM_MAGIC) = true
    · simp [hmag] at h
    · simp only [hmag] at h ⊢
      by_cases hver : ((bs.drop 4).take 4 != WASM_VERSION) = true
      · simp [hver] at h
      · simp only [hver] at h ⊢
        exact decodeSections_append_trailing_of_codes 6 0
          { types := [], funcs := [], memory := none, exports := [], codes := [] }
          (bs.drop 8) m b extra h rfl hnonempty

private theorem validateModule_funcs_len_eq {m : WasmModule} {vm : ValidatedModule}
    (hval : validateModule m = .ok vm) :
    m.funcs.length = m.codes.length := by
  unfold validateModule at hval
  by_cases hne : m.funcs.length ≠ m.codes.length
  · have hb : (m.funcs.length != m.codes.length) = true := bne_iff_ne.mpr hne
    simp [hb] at hval
  · exact Classical.byContradiction hne

private theorem validatePrivateAppBody_entry_and_mem {c : WasmAppContract} {rawBytes : List UInt8}
    {vm : ValidatedModule}
    (h : validatePrivateAppBody c rawBytes = .ok vm) :
    (findExportedFunc vm.mod c.entryName).isSome = true ∧
    vm.mod.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages } ∧
    vm.mod.codes ≠ [] := by
  have ⟨hdec, hval⟩ := validatePrivateAppBody_implies h
  have hlenEq := validateModule_funcs_len_eq hval
  unfold validatePrivateAppBody at h
  rw [hdec] at h; dsimp only at h
  rw [hval] at h; dsimp only at h
  cases hm : vm.mod.memory with
  | none => rw [hm] at h; cases h
  | some lim =>
    rw [hm] at h; dsimp only at h
    by_cases hlim : lim.minPages ≠ c.layout.pages ∨ lim.maxPages ≠ c.layout.pages
    · simp [hlim] at h
    · simp only [hlim, ↓reduceIte] at h
      have hlimEq : lim = { minPages := c.layout.pages, maxPages := c.layout.pages } := by
        cases lim with
        | mk mn mx =>
          dsimp only at hlim
          congr 1 <;> omega
      cases hchk : checkAllowedAppExports c.entryName vm.mod.exports with
      | error _ => rw [hchk] at h; cases h
      | ok _ =>
        rw [hchk] at h; dsimp only at h
        cases hme : vm.mod.exports.find? (fun e => e.name == "memory") with
        | none => rw [hme] at h; cases h
        | some me =>
          rw [hme] at h
          cases me with
          | mk _ medesc =>
            cases medesc with
            | func _ => cases h
            | mem idx =>
              cases idx with
              | succ _ => cases h
              | zero =>
                cases hfe : findExportedFunc vm.mod c.entryName with
                | none => rw [hfe] at h; cases h
                | some fidx =>
                  rw [hfe] at h; dsimp only at h
                  cases hft : funcTypeOf? vm.mod fidx with
                  | none => rw [hft] at h; cases h
                  | some _ =>
                    refine ⟨by simp, by rw [hlimEq], ?_⟩
                    intro hnil
                    rw [hnil] at hlenEq
                    unfold funcTypeOf? at hft
                    have hfnil : vm.mod.funcs = [] := List.eq_nil_of_length_eq_zero hlenEq
                    rw [hfnil] at hft
                    simp at hft

private theorem validatePrivateApp_entry_and_mem {c : WasmAppContract} {rawBytes : List UInt8}
    {vm : ValidatedModule}
    (h : validatePrivateApp c rawBytes none = .ok vm) :
    (findExportedFunc vm.mod c.entryName).isSome = true ∧
    vm.mod.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages } ∧
    vm.mod.codes ≠ [] := by
  unfold validatePrivateApp at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases hexp : c.expectedDigest with
        | some _ => rw [hexp] at h; cases h
        | none => rw [hexp] at h; exact validatePrivateAppBody_entry_and_mem h

/-- Canonical raw-byte decoder for `wasmProgramEncoding`: accepts exact raw `.wasm` bytes
    that pass `validatePrivateApp` AND match canonical `encodeModule` byte-for-byte. -/
def wasmDecodeCanonical (c : WasmAppContract) (bs : List UInt8) : Option WasmModule :=
  match validatePrivateApp c bs none with
  | .ok vm => if encodeModule vm.mod == bs then some vm.mod else none
  | .error _ => none

/-- Law-carrying `WrelaCore.TargetMachine.ProgramEncoding` for `wasm_int` private apps
    (strictly enforcing canonical `encodeModule` uniqueness, validation correspondence,
    unconditional trailing-byte rejection, and entry-point/memory consistency). -/
def wasmProgramEncoding (profileId : String) (c : WasmAppContract) :
    WrelaCore.TargetMachine.ProgramEncoding WasmModule where
  profileId       := profileId
  encode          := encodeModule
  decode          := wasmDecodeCanonical c
  validate        := fun m => ∃ vm, validatePrivateApp c (encodeModule m) none = .ok vm ∧ vm.mod = m
  validBytes      := fun bs => (wasmDecodeCanonical c bs).isSome = true
  entryConsistent := fun m =>
    (findExportedFunc m c.entryName).isSome = true ∧
    m.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages }
  decode_encode := by
    intro m ⟨vm, hval, hmod⟩
    unfold wasmDecodeCanonical
    rw [hval]
    dsimp only
    rw [hmod]
    simp
  encode_decode := by
    intro bs p h
    unfold wasmDecodeCanonical at h
    cases hv : validatePrivateApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeModule vm.mod = bs
      · have hb : (encodeModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        rw [← h, heq]
      · have hb : (encodeModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h
  decode_implies_valid := by
    intro bs p h
    refine ⟨?_, by simp [h]⟩
    unfold wasmDecodeCanonical at h
    cases hv : validatePrivateApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeModule vm.mod = bs
      · have hb : (encodeModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨vm, by rw [heq]; exact hv, rfl⟩
      · have hb : (encodeModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h
  validBytes_iff := fun _ => Iff.rfl
  rejects_trailing := by
    intro bs p b extra h
    unfold wasmDecodeCanonical at h ⊢
    cases hv : validatePrivateApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      have ⟨_, _, hdec, _⟩ := validatePrivateApp_implies_decode_and_validate hv
      have ⟨_, _, hcodes⟩ := validatePrivateApp_entry_and_mem hv
      have hbad := decodeModule_append_trailing_of_codes b extra hdec hcodes
      cases hv2 : validatePrivateApp c (bs ++ (b :: extra)) none with
      | error _ => rfl
      | ok vm2 =>
        have ⟨_, _, hdec2, _⟩ := validatePrivateApp_implies_decode_and_validate hv2
        rw [hdec2] at hbad
        cases hbad
  decode_entry_consistent := by
    intro bs p h
    unfold wasmDecodeCanonical at h
    cases hv : validatePrivateApp c bs none with
    | error _ => rw [hv] at h; cases h
    | ok vm =>
      rw [hv] at h
      by_cases heq : encodeModule vm.mod = bs
      · have hb : (encodeModule vm.mod == bs) = true := beq_iff_eq.mpr heq
        simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        have ⟨hfe, hmem, _⟩ := validatePrivateApp_entry_and_mem hv
        exact ⟨hfe, hmem⟩
      · have hb : (encodeModule vm.mod == bs) = false := beq_false_of_ne heq
        simp [hb] at h

/-! ### 7.2 Law-Carrying `ExternalABI` (Totality, Framing Bounds & Checkpoint Trailing Rejection) -/

/-- Encode a canonical length-prefixed byte slice `[len: u32_le] ++ bytes` within `cap`. -/
def encodeLenPrefixedBytes (cap : Nat) (bs : List UInt8) : Option (List UInt8) :=
  if bs.length ≤ cap ∧ bs.length < 2 ^ 32 then
    some (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs)
  else
    none

/-- Decode a canonical length-prefixed byte slice within `cap`, rejecting trailing bytes. -/
def decodeLenPrefixedBytes (cap : Nat) (raw : List UInt8) : Option (List UInt8) :=
  match decodeU32LE raw with
  | .error _ => none
  | .ok (lenBv, rest) =>
    let n := lenBv.toNat
    if n ≤ cap then
      match splitExactAbi n rest with
      | .error _ => none
      | .ok (payload, rem) =>
        if rem.isEmpty then some payload else none
    else
      none

private theorem decodeLenPrefixedBytes_encode (cap : Nat) (bs : List UInt8)
    (hcap : bs.length ≤ cap) (hu32 : bs.length < 2 ^ 32) :
    encodeLenPrefixedBytes cap bs = some (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs) ∧
    decodeLenPrefixedBytes cap (encodeU32LE (BitVec.ofNat 32 bs.length) ++ bs) = some bs := by
  refine ⟨by simp [encodeLenPrefixedBytes, hcap, hu32], ?_⟩
  unfold decodeLenPrefixedBytes
  rw [decodeU32LE_encodeU32LE]
  simp only [bv32_ofNat_toNat_of_lt hu32, hcap, ↓reduceIte]
  have hs := splitExactAbi_append bs []
  simp only [List.append_nil] at hs
  rw [hs]
  rfl

private theorem decodeLenPrefixedBytes_valid {cap : Nat} {raw bs : List UInt8}
    (h : decodeLenPrefixedBytes cap raw = some bs) :
    bs.length ≤ cap := by
  unfold decodeLenPrefixedBytes at h
  cases hd : decodeU32LE raw with
  | error _ => rw [hd] at h; cases h
  | ok p =>
    rcases p with ⟨lenBv, rest⟩
    rw [hd] at h; dsimp only at h
    by_cases hle : lenBv.toNat ≤ cap
    · simp only [hle, ↓reduceIte] at h
      cases hs : splitExactAbi lenBv.toNat rest with
      | error _ => rw [hs] at h; cases h
      | ok p2 =>
        rcases p2 with ⟨payload, rem⟩
        rw [hs] at h; dsimp only at h
        split at h
        · injection h with hEq; subst hEq
          unfold splitExactAbi at hs
          split at hs
          · cases hs
          · injection hs with hp
            rcases Prod.mk.inj hp with ⟨rfl, _⟩
            rw [List.length_take]
            omega
        · cases h
    · simp [hle] at h

private theorem decodeU32LE_append {bs suf rest : List UInt8} {v : BitVec 32}
    (h : decodeU32LE bs = .ok (v, rest)) :
    decodeU32LE (bs ++ suf) = .ok (v, rest ++ suf) := by
  cases bs with
  | nil => cases h
  | cons b0 r0 =>
    cases r0 with
    | nil => cases h
    | cons b1 r1 =>
      cases r1 with
      | nil => cases h
      | cons b2 r2 =>
        cases r2 with
        | nil => cases h
        | cons b3 rest' =>
          simp only [List.cons_append, decodeU32LE, Except.ok.injEq, Prod.mk.injEq] at h ⊢
          exact ⟨h.1, by rw [h.2]⟩

private theorem decodeLenPrefixedBytes_rejects_trailing {cap : Nat} {bs payload : List UInt8}
    (b : UInt8) (extra : List UInt8)
    (h : decodeLenPrefixedBytes cap bs = some payload) :
    decodeLenPrefixedBytes cap (bs ++ (b :: extra)) = none := by
  unfold decodeLenPrefixedBytes at h ⊢
  cases hd : decodeU32LE bs with
  | error _ => rw [hd] at h; cases h
  | ok p =>
    rcases p with ⟨lenBv, rest⟩
    rw [hd] at h
    rw [decodeU32LE_append hd]
    dsimp only at h ⊢
    by_cases hle : lenBv.toNat ≤ cap
    · simp only [hle, ↓reduceIte] at h ⊢
      unfold splitExactAbi at h ⊢
      by_cases hlt : rest.length < lenBv.toNat
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h
        have hnot2 : ¬ (rest ++ (b :: extra)).length < lenBv.toNat := by simp; omega
        simp only [hnot2, ↓reduceIte]
        cases hrem : (rest.drop lenBv.toNat).isEmpty with
        | false => simp [hrem] at h
        | true =>
          have hdropNil : rest.drop lenBv.toNat = [] := List.isEmpty_iff.mp hrem
          have hdropEq : (rest ++ (b :: extra)).drop lenBv.toNat = b :: extra := by
            rw [List.drop_append_of_le_length (by omega), hdropNil, List.nil_append]
          rw [hdropEq]
          rfl
    · simp [hle] at h

/-- Law-carrying `WrelaCore.TargetMachine.ExternalABI` for `wasm_int` private framing:
    total on all bounded logical inputs/outputs/states/effects/checkpoints, bounded wire
    framing, oversize rejection, well-formedness on decode, and unconditional checkpoint
    trailing-byte rejection. -/
def wasmExternalABI (abiId : String) (layout : WasmPrivateLayout)
    (hinPos : 0 < layout.inputRegion.len)
    (houtPos : 0 < layout.outputRegion.len)
    (hin32 : layout.inputRegion.len < 2 ^ 32)
    (hout32 : layout.outputRegion.len < 2 ^ 32)
    (hst32 : layout.stateRegion.len < 2 ^ 32)
    (heff32 : layout.effectRegion.len < 2 ^ 32) :
    WrelaCore.TargetMachine.ExternalABI
      WasmPureFrame WasmPureReply (List UInt8) (List UInt8)
      (List UInt8) (List UInt8) (List UInt8) (List UInt8) where
  abiId             := abiId
  maxInBytes        := layout.inputRegion.len
  maxOutBytes       := layout.outputRegion.len
  validLogicalIn    := fun f => f.payload.length + WASM_REQ_HEADER_BYTES ≤ layout.inputRegion.len
  validLogicalOut   := fun r =>
    r.output.length + r.effects.length + WASM_RESP_HEADER_BYTES ≤ layout.outputRegion.len ∧
    r.effects.length ≤ layout.effectRegion.len
  validLogicalState := fun s => s.length ≤ layout.stateRegion.len
  validLogicalEff   := fun e => e.length ≤ layout.effectRegion.len
  encodeIn := fun f =>
    if f.payload.length + WASM_REQ_HEADER_BYTES ≤ layout.inputRegion.len then
      match encodeWasmPureFrame layout f with
      | .ok bs => some bs
      | .error _ => none
    else none
  decodeIn := fun raw =>
    if raw.length ≤ layout.inputRegion.len then
      match decodeWasmPureFrame layout raw with
      | .ok f =>
        if f.payload.length + WASM_REQ_HEADER_BYTES ≤ layout.inputRegion.len then some f else none
      | .error _ => none
    else none
  rawInBytes := List.length
  encodeOut := fun r =>
    if r.output.length + r.effects.length + WASM_RESP_HEADER_BYTES ≤ layout.outputRegion.len ∧
       r.effects.length ≤ layout.effectRegion.len then
      match encodeWasmPureReply layout r with
      | .ok bs => some bs
      | .error _ => none
    else none
  decodeOut := fun raw =>
    if raw.length ≤ layout.outputRegion.len then
      match decodeWasmPureReply layout raw with
      | .ok r =>
        if r.output.length + r.effects.length + WASM_RESP_HEADER_BYTES ≤ layout.outputRegion.len ∧
           r.effects.length ≤ layout.effectRegion.len then some r else none
      | .error _ => none
    else none
  rawOutBytes       := List.length
  encodeState       := encodeLenPrefixedBytes layout.stateRegion.len
  decodeState       := decodeLenPrefixedBytes layout.stateRegion.len
  encodeEff         := encodeLenPrefixedBytes layout.effectRegion.len
  decodeEff         := decodeLenPrefixedBytes layout.effectRegion.len
  encodeCheckpoint  := encodeLenPrefixedBytes layout.stateRegion.len
  decodeCheckpoint  := decodeLenPrefixedBytes layout.stateRegion.len
  maxInBytes_pos    := hinPos
  maxOutBytes_pos   := houtPos
  in_total := by
    intro f hf
    have hrt := decodeWasmPureFrame_encodeWasmPureFrame layout f (by omega) (by omega)
    rcases hrt with ⟨bs, hEnc, _, _⟩
    simp [hf, hEnc]
  out_total := by
    intro r ⟨hr1, hr2⟩
    have hrt := decodeWasmPureReply_encodeWasmPureReply layout r (by omega) (by omega) hr2 (by omega)
    rcases hrt with ⟨bs, hEnc, _, _⟩
    simp [hr1, hr2, hEnc]
  state_total := by
    intro s hs
    have hrt := decodeLenPrefixedBytes_encode layout.stateRegion.len s hs (by omega)
    simp [hrt.1]
  eff_total := by
    intro e he
    have hrt := decodeLenPrefixedBytes_encode layout.effectRegion.len e he (by omega)
    simp [hrt.1]
  checkpoint_total := by
    intro s hs
    have hrt := decodeLenPrefixedBytes_encode layout.stateRegion.len s hs (by omega)
    simp [hrt.1]
  in_roundtrip := by
    intro f raw hf hEnc
    have hrt := decodeWasmPureFrame_encodeWasmPureFrame layout f (by omega) (by omega)
    rcases hrt with ⟨bs, hEnc', hLen, hDec⟩
    simp only [hf, ↓reduceIte, hEnc', Option.some.injEq] at hEnc
    subst hEnc
    refine ⟨by omega, ?_⟩
    have hfit : bs.length ≤ layout.inputRegion.len := by omega
    simp [hfit, hDec, hf]
  in_rejects_oversize := by
    intro raw hOver
    have hnot : ¬ (raw.length ≤ layout.inputRegion.len) := by omega
    simp [hnot]
  decodeIn_valid := by
    intro raw f h
    by_cases hlen : raw.length ≤ layout.inputRegion.len
    · simp only [hlen, ↓reduceIte] at h
      cases hd : decodeWasmPureFrame layout raw with
      | error _ => rw [hd] at h; cases h
      | ok f' =>
        rw [hd] at h
        by_cases hv : f'.payload.length + WASM_REQ_HEADER_BYTES ≤ layout.inputRegion.len
        · simp only [hv, ↓reduceIte, Option.some.injEq] at h
          subst h; exact hv
        · simp [hv] at h
    · simp [hlen] at h
  out_roundtrip := by
    intro r raw ⟨hr1, hr2⟩ hEnc
    have hrt := decodeWasmPureReply_encodeWasmPureReply layout r (by omega) (by omega) hr2 (by omega)
    rcases hrt with ⟨bs, hEnc', hLen, hDec⟩
    simp only [hr1, hr2, and_self, ↓reduceIte, hEnc', Option.some.injEq] at hEnc
    subst hEnc
    refine ⟨by omega, ?_⟩
    have hfit : bs.length ≤ layout.outputRegion.len := by omega
    simp [hfit, hDec, hr1, hr2]
  out_rejects_oversize := by
    intro raw hOver
    have hnot : ¬ (raw.length ≤ layout.outputRegion.len) := by omega
    simp [hnot]
  decodeOut_valid := by
    intro raw r h
    by_cases hlen : raw.length ≤ layout.outputRegion.len
    · simp only [hlen, ↓reduceIte] at h
      cases hd : decodeWasmPureReply layout raw with
      | error _ => rw [hd] at h; cases h
      | ok r' =>
        rw [hd] at h
        by_cases hv :
            r'.output.length + r'.effects.length + WASM_RESP_HEADER_BYTES ≤ layout.outputRegion.len ∧
            r'.effects.length ≤ layout.effectRegion.len
        · simp only [hv.1, hv.2, and_self, ↓reduceIte, Option.some.injEq] at h
          subst h; exact hv
        · simp [hv] at h
    · simp [hlen] at h
  state_roundtrip := by
    intro s raw hs hEnc
    have hrt := decodeLenPrefixedBytes_encode layout.stateRegion.len s hs (by omega)
    rw [hrt.1] at hEnc
    injection hEnc with hEq; subst hEq
    exact hrt.2
  decodeState_valid := fun _ _ h => decodeLenPrefixedBytes_valid h
  eff_roundtrip := by
    intro e raw he hEnc
    have hrt := decodeLenPrefixedBytes_encode layout.effectRegion.len e he (by omega)
    rw [hrt.1] at hEnc
    injection hEnc with hEq; subst hEq
    exact hrt.2
  decodeEff_valid := fun _ _ h => decodeLenPrefixedBytes_valid h
  checkpoint_roundtrip := by
    intro s bs hs hEnc
    have hrt := decodeLenPrefixedBytes_encode layout.stateRegion.len s hs (by omega)
    rw [hrt.1] at hEnc
    injection hEnc with hEq; subst hEq
    exact hrt.2
  decodeCheckpoint_valid := fun _ _ h => decodeLenPrefixedBytes_valid h
  checkpoint_rejects_trailing := fun _ _ b extra h =>
    decodeLenPrefixedBytes_rejects_trailing b extra h

/-- Contract driver projecting Wrela canonical behaviors & deploy budgets onto `wasm_int`. -/
def wasmContractDriver (targetId : String) (c : WasmAppContract) :
    WrelaCore.TargetMachine.TargetContractDriver
      WasmCoreInput WasmCoreOutput WasmCostVec WasmModule (List UInt8) where
  defaultEnv       := []
  pureSupported    := fun p => p.params.length ≤ 2
  pureCall         := fun inp env =>
    let payload := inp.scalars.flatMap encodeU64LE
    { mode := 0#32, stateBytes := [], inputBytes := payload, entropyBytes := env,
      initMem := WasmMem.empty c.layout.pages }
  pureOut          := fun out =>
    match out.vals with
    | [.i32 retVal] =>
      if retVal.toInt < 0 then
        .reject (WrelaCore.Core.Canonical.wordToCanonVal (BitVec.ofNat 64 retVal.toNat))
      else
        match decodeU64LE (readBytes out.mem c.layout.outputRegion.base 8) with
        | .ok (v, _) => .ok (WrelaCore.Core.Canonical.wordToCanonVal v)
        | .error _   => .reject (WrelaCore.Core.Canonical.wordToCanonVal 0#64)
    | _ => .reject (WrelaCore.Core.Canonical.wordToCanonVal 0#64)
  transSupported   := fun t => t.handlers.length > 0
  transCall        := fun st hIdx a0 a1 a2 env =>
    let stBytes := st.flatMap encodeU64LE
    let inBytes := [a0, a1, a2].flatMap encodeU64LE
    { mode := BitVec.ofNat 32 (hIdx + 1), stateBytes := stBytes, inputBytes := inBytes,
      entropyBytes := env, initMem := WasmMem.empty c.layout.pages }
  transOut         := fun _ _ _ => none
  biRelSupported   := fun _ => True
  biRelCall        := fun dirWord argWord env =>
    { mode := BitVec.ofNat 32 dirWord.toNat, stateBytes := [], inputBytes := encodeU64LE argWord,
      entropyBytes := env, initMem := WasmMem.empty c.layout.pages }
  biRelOut         := fun out =>
    match decodeU64LE (readBytes out.mem c.layout.outputRegion.base 8) with
    | .ok (v, _) => .ok (WrelaCore.Core.Canonical.wordToCanonVal v)
    | .error _   => .reject (WrelaCore.Core.Canonical.wordToCanonVal 0#64)
  composeSupported := fun _ _ _ _ => False
  composeOut       := fun _ _ _ => none
  budgetTotalSteps := fun b _ => b.alu + b.mem + b.branch + b.mulDiv + b.call
  acceptsDeploy    := fun dep m =>
    dep.target = targetId ∧
    dep.memoryMode = .privateMem ∧
    m.memory = some { minPages := c.layout.pages, maxPages := c.layout.pages } ∧
    c.layout.memBytes ≤ dep.maxMemBytes

/-- Assemble a complete law-carrying `WrelaCore.TargetMachine.TargetMachine` for the
    standard 36-page `wasm_int` private-ABI profile (`wasm_int_standard_36p`). -/
def standardWasmTargetMachine (c : WasmAppContract)
    (_hLay : c.layout = standardPrivateLayout) :
    WrelaCore.TargetMachine.TargetMachine
      WasmCoreState WasmModule WasmCoreInput WasmCoreOutput WasmCostVec WasmCostVec
      (WrelaCore.TargetMachine.TargetObsTrace WasmCostVec)
      WasmPureFrame WasmPureReply (List UInt8) (List UInt8)
      (List UInt8) (List UInt8) (List UInt8) (List UInt8)
      (List UInt8) where
  targetId      := "wasm_int_standard_36p"
  sem           := wasmMachineSemantics c
  progEnc       := wasmProgramEncoding "wasm_int_standard_36p" c
  layout        := standardCoreMemoryLayout
  layoutValid   := standardCoreMemoryLayout_valid
  abi           := wasmExternalABI "wrela.abi.wasm_int_standard_36p" standardPrivateLayout
                     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  abiFitsLayout := ⟨by decide, by decide⟩
  obs           := wasmObservationModel c
  res           := wasmResourceModel
  driver        := wasmContractDriver "wasm_int_standard_36p" c

/-- Explicit witness confirming `standardWasmTargetMachine` satisfies `MachineSemantics.runFuel_one`,
    `ExternalABI` totality, and `ObservationModel.eraseObs_fuel_eq` with zero modifications
    to `WrelaCore`. -/
theorem standardWasmTargetMachine_laws (c : WasmAppContract)
    (hLay : c.layout = standardPrivateLayout) :
    let tm := standardWasmTargetMachine c hLay
    (∀ s, tm.sem.runFuel 1 s = tm.sem.step s) ∧
    (∀ f, tm.abi.validLogicalIn f → (tm.abi.encodeIn f).isSome = true) ∧
    (∀ r, tm.abi.validLogicalOut r → (tm.abi.encodeOut r).isSome = true) ∧
    (∀ s, tm.abi.validLogicalState s → (tm.abi.encodeCheckpoint s).isSome = true) ∧
    (∀ k prog inp, tm.obs.eraseObs (tm.obs.execFuelObs k prog inp) = tm.sem.execFuel k prog inp) :=
  ⟨(standardWasmTargetMachine c hLay).sem.runFuel_one,
   (standardWasmTargetMachine c hLay).abi.in_total,
   (standardWasmTargetMachine c hLay).abi.out_total,
   (standardWasmTargetMachine c hLay).abi.checkpoint_total,
   (standardWasmTargetMachine c hLay).obs.eraseObs_fuel_eq⟩

end WrelaTargets.Isa.WasmTarget
