/-
  Wrela.Constitution.SpecBridge: Unified v3+v4 Constitutional Bridge connecting the
  8 Core Primitives, parameterized v3/v4 memory & code frames, and Vocab.Physics
  to RV64IM architectural execution (`Wrela.Isa.Rv64`) without modifying any v2
  constitutional constants (`MAX_CODE_WORDS = 1020`, `MAX_ARRAY_LEN = 1024`).

  Provides unified machine-level proof obligations and soundness theorems:
    1. Parameterized v3+v4 frames (`MAX_V3_CODE_WORDS = 4096`, `MAX_V3_ARRAY_LEN = 4096`,
       `ENTROPY_BASE`, `BYTES_OUT_BASE`) with proved alignment and region disjointness
    2. `TotalCorrectStream` (RV64IM execution ↔ `ProductiveStream` + DBSP `len(delta)` bounds)
    3. `TotalCorrectBiRel` (paired forward/inverse RV64IM binaries ↔ `BiRel` + `RoundTripSound`)
    4. `TotalCorrectConstantTime` (`stepNWithObs` ↔ `ConstantTimeNI` / `DeclassifyingNI` + `TotalCorrect`)
    5. `TotalCorrectRandomized` (entropy-tape RV64IM execution ↔ `ExpectedStepsBound` + `FinDist`)
    6. `TotalCorrectSelfStab` (RV64IM machine recovery execution ↔ `SelfStabilizing K`)
    7. `TotalCorrectPhysics` (fixed-point RV64IM binaries ↔ `Vocab.OpticsPBR`/`Acoustics`/`CelStyle`)
    8. `v2_embed_into_v3_bridge` (lossless v2 `TotalCorrect` → `TotalCorrectV3` embedding)

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/
import Wrela.Semantics
import Wrela.Constitution.Bridge
import Wrela.Constitution.Lift
import Wrela.Core.DataAndStreams
import Wrela.Core.RelationsAndOwnership
import Wrela.Core.HyperProbReflect
import Wrela.Vocab.Physics

namespace Wrela.Constitution.SpecBridge

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.Lift
open Wrela.Core.DataAndStreams
open Wrela.Core.RelationsAndOwnership
open Wrela.Core.HyperProbReflect
open Wrela.Vocab

/-! ============================================================================
    Section 1: Parameterized v3+v4 Memory & Code Frames (Preserving v2 Bounds)
    ============================================================================ -/

/-- Extended v3+v4 maximum RV64IM instruction word count (`16 KiB` code region),
    strictly extending v2's preserved `MAX_CODE_WORDS = 1020`. -/
def MAX_V3_CODE_WORDS : Nat := 4096

/-- Extended v3+v4 maximum array / byte-buffer element count (`4096`),
    strictly extending v2's preserved `MAX_ARRAY_LEN = 1024`. -/
def MAX_V3_ARRAY_LEN : Nat := 4096

/-- Maximum pre-populated 64-bit entropy-tape words per v3+ randomized invocation (`2 KiB`). -/
def MAX_V3_ENTROPY_WORDS : Nat := 256

/-- Maximum dynamic output payload length in bytes at `BYTES_OUT_BASE` (`4 KiB`). -/
def MAX_V3_BYTES_LEN : Nat := 4096

/-- Backward-compatible alias for `MAX_V3_BYTES_LEN`. -/
abbrev MAX_V3_BYTES_OUT : Nat := MAX_V3_BYTES_LEN

/-- Extended v3+v4 code base (`16 KiB` code region `[0x80000000, 0x80004000)`). -/
def V3_CODE_BASE : Word := 0x80000000#64

/-- Extended v3+v4 halt address strictly past `V3_CODE_BASE + 4 * MAX_V3_CODE_WORDS` (`0x80004000`). -/
def V3_HALT_ADDR : Word := 0x80004000#64

/-- Extended v3+v4 flat RAM base (`0x40000000`). -/
def V3_RAM_BASE : Word := 0x40000000#64

/-- Extended v3+v4 flat RAM exclusive end (`0x40030000` — full `192 KiB` non-overlapping window). -/
def V3_RAM_END : Word := 0x40030000#64

/-- Extended v3+v4 input region base (`32 KiB` = `8 * MAX_V3_ARRAY_LEN`: `[0x40000000, 0x40008000)`). -/
def V3_IN_BASE : Word := 0x40000000#64

/-- Extended v3+v4 output region base (`32 KiB` = `8 * MAX_V3_ARRAY_LEN`: `[0x40008000, 0x40010000)`). -/
def V3_OUT_BASE : Word := 0x40008000#64

/-- Extended v3+v4 effect log base (`16 KiB`: `[0x40010000, 0x40014000)`). -/
def V3_EFFECT_BASE : Word := 0x40010000#64

/-- Dedicated 8-byte-aligned v3+v4 RAM base for mapped `EntropyTape` words
    (`16 KiB`: `[0x40014000, 0x40018000)` — strictly disjoint from ALL v2 and v3+v4
    `IN`, `OUT`, `EFFECT`, `BYTES_OUT`, `SCRATCH`, and `CODE..HALT` regions!). -/
def ENTROPY_BASE : Word := 0x40014000#64

/-- Dedicated 8-byte-aligned v3+v4 RAM base for dynamic length-prefixed byte buffers
    (`16 KiB`: `[0x40018000, 0x4001c000)`: 8-byte `U64` length header at `BYTES_OUT_BASE`,
    followed by up to `MAX_V3_BYTES_LEN = 4096` payload bytes at `BYTES_OUT_BASE + 8`). -/
def BYTES_OUT_BASE : Word := 0x40018000#64

/-- Extended v3+v4 scratch + stack region base (`80 KiB`: `[0x4001c000, 0x40030000)`). -/
def V3_SCRATCH_BASE : Word := 0x4001c000#64

/-- Extended v3+v4 initial stack pointer (`0x4002fff0`, 16-byte aligned inside `V3_SCRATCH_BASE..V3_RAM_END`). -/
def V3_INIT_SP : Word := 0x4002fff0#64

/-- Check that `[addr, addr + size)` lies inside the extended `192 KiB` v3+v4 RAM window
    `[V3_RAM_BASE, V3_RAM_END)` and is naturally aligned. -/
def isValidV3AlignedAddr (addr : Word) (size : Nat) : Bool :=
  decide (V3_RAM_BASE.toNat ≤ addr.toNat) &&
  decide (addr.toNat + size ≤ V3_RAM_END.toNat) &&
  (addr.toNat % size == 0)

theorem isValidV3AlignedAddr_eq_true (addr : Word) (size : Nat) :
    isValidV3AlignedAddr addr size = true ↔
      V3_RAM_BASE.toNat ≤ addr.toNat ∧
      addr.toNat + size ≤ V3_RAM_END.toNat ∧
      addr.toNat % size = 0 := by
  simp [isValidV3AlignedAddr, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- `isValidV3AlignedAddr` matches `Rv64.isValidAlignedAddrIn V3_RAM_END` identically. -/
theorem isValidV3AlignedAddr_eq_in (addr : Word) (size : Nat) :
    isValidV3AlignedAddr addr size = isValidAlignedAddrIn V3_RAM_END addr size := by
  have hram : effectiveRamEnd V3_RAM_END = V3_RAM_END.toNat := by decide
  simp [isValidV3AlignedAddr, isValidAlignedAddrIn, V3_RAM_BASE, RAM_BASE, hram]

/-- Parameterized v3+v4 execution frame extending `RelocatableFrame` with entropy-tape,
    dynamic byte-output regions, explicit code/array capacity bounds, and an explicit
    exclusive RAM upper bound `ramEnd` (defaulting to `V3_RAM_END = 0x40030000`). -/
structure V3Frame where
  base         : RelocatableFrame
  entropyBase  : Word
  bytesOutBase : Word
  maxCodeWords : Nat
  maxArrayLen  : Nat
  ramEnd       : Word := V3_RAM_END
  deriving DecidableEq, BEq, Repr

/-- Standard v2-compatible v3+v4 execution frame: keeps `base := standardFrame` verbatim
    (including `HALT_ADDR = 0x80001000`, `maxCodeWords = MAX_CODE_WORDS = 1020`, and
    `maxArrayLen = MAX_ARRAY_LEN = 1024` so NO binary or array can ever collide with
    `HALT_ADDR` or `OUT_BASE`!) while placing `ENTROPY_BASE` (`0x40014000`) and
    `BYTES_OUT_BASE` (`0x40018000`) strictly disjoint from v2 RAM `[0x40000000, 0x40010000)`
    inside the extended `V3_RAM_END = 0x40030000` RAM window. -/
def standardV3Frame : V3Frame :=
  { base         := standardFrame
    entropyBase  := ENTROPY_BASE
    bytesOutBase := BYTES_OUT_BASE
    maxCodeWords := MAX_CODE_WORDS
    maxArrayLen  := MAX_ARRAY_LEN
    ramEnd       := V3_RAM_END }

/-- Extended full-capacity v3+v4 base `RelocatableFrame` with genuinely non-overlapping
    192 KiB RAM regions for full `MAX_V3_ARRAY_LEN = 4096` (`32 KiB`) arrays and full
    `MAX_V3_CODE_WORDS = 4096` (`16 KiB`) binaries (`V3_HALT_ADDR = 0x80004000`). -/
def extendedV3BaseFrame : RelocatableFrame :=
  { codeBase     := V3_CODE_BASE
    haltAddr     := V3_HALT_ADDR
    inBase       := V3_IN_BASE
    outBase      := V3_OUT_BASE
    effectBase   := V3_EFFECT_BASE
    scratchBase  := V3_SCRATCH_BASE
    spInit       := V3_INIT_SP
    maxCodeWords := MAX_V3_CODE_WORDS
    maxArrayLen  := MAX_V3_ARRAY_LEN }

/-- Extended full-capacity v3+v4 execution frame (`4096`-word code, `4096`-word arrays,
    `ramEnd = V3_RAM_END = 0x40030000`, all 7 regions strictly pairwise disjoint!). -/
def extendedV3Frame : V3Frame :=
  { base         := extendedV3BaseFrame
    entropyBase  := ENTROPY_BASE
    bytesOutBase := BYTES_OUT_BASE
    maxCodeWords := MAX_V3_CODE_WORDS
    maxArrayLen  := MAX_V3_ARRAY_LEN
    ramEnd       := V3_RAM_END }

/-- Initial RV64IM machine state for pure specifications at a `V3Frame`,
    setting `ramEnd := frame.ramEnd` (`V3_RAM_END = 0x40030000` by default)
    and threading explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initV3PureStateAtFrame (frame : V3Frame) (words : List InstWord) (inp : PureInput)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { initPureStateAtFrame frame.base words inp hwEnt hwOpst with ramEnd := frame.ramEnd }

/-- Initial RV64IM machine state for machine specifications at a `V3Frame`,
    setting `ramEnd := frame.ramEnd` (`V3_RAM_END = 0x40030000` by default)
    and threading explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initV3MachineStateAtFrame (frame : V3Frame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { initMachineStateAtFrame frame.base words st cmd a0 a1 a2 hwEnt hwOpst with
    ramEnd := frame.ramEnd }

/-- Constitutional backward-compatibility invariant: v2 bounds `MAX_CODE_WORDS = 1020` and
    `MAX_ARRAY_LEN = 1024` are untouched and strictly bounded by v3+v4 capacities. -/
theorem v2_constants_preserved :
    MAX_CODE_WORDS = 1020 ∧
    MAX_ARRAY_LEN = 1024 ∧
    MAX_CODE_WORDS ≤ MAX_V3_CODE_WORDS ∧
    MAX_ARRAY_LEN ≤ MAX_V3_ARRAY_LEN := by
  unfold MAX_CODE_WORDS MAX_ARRAY_LEN MAX_V3_CODE_WORDS MAX_V3_ARRAY_LEN
  omega

/-- Every mapped entropy-tape slot `ENTROPY_BASE + 8 * k` (`k < MAX_V3_ENTROPY_WORDS`) is a
    valid 8-byte-aligned address in the extended v3+v4 RAM window `[V3_RAM_BASE, V3_RAM_END)`. -/
theorem entropyBase_valid_dword (k : Nat) (hk : k < MAX_V3_ENTROPY_WORDS) :
    isValidV3AlignedAddr (ENTROPY_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidV3AlignedAddr_eq_true]
  unfold MAX_V3_ENTROPY_WORDS at hk
  simp only [ENTROPY_BASE, V3_RAM_BASE, V3_RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The dynamic byte-output length header word at `BYTES_OUT_BASE` is a valid 8-byte-aligned
    address in `[V3_RAM_BASE, V3_RAM_END)`. -/
theorem bytesOutBase_header_valid_dword :
    isValidV3AlignedAddr BYTES_OUT_BASE 8 = true := by
  rw [isValidV3AlignedAddr_eq_true]
  simp only [BYTES_OUT_BASE, V3_RAM_BASE, V3_RAM_END]
  decide

/-- Every dynamic byte-output payload address `BYTES_OUT_BASE + 8 + k` (`k < MAX_V3_BYTES_LEN`)
    is a valid 1-byte-aligned address in `[V3_RAM_BASE, V3_RAM_END)`. -/
theorem bytesOutBase_valid_byte (k : Nat) (hk : k < MAX_V3_BYTES_LEN) :
    isValidV3AlignedAddr (BYTES_OUT_BASE + 8#64 + BitVec.ofNat 64 k) 1 = true := by
  rw [isValidV3AlignedAddr_eq_true]
  unfold MAX_V3_BYTES_LEN at hk
  simp only [BYTES_OUT_BASE, V3_RAM_BASE, V3_RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `V3_HALT_ADDR` satisfies RV64I 4-byte instruction alignment (`IALIGN = 32`). -/
theorem v3HaltAddr_aligned : isAlignedPC V3_HALT_ADDR = true := by
  decide

private theorem memDisjoint_of_range_lt {b1 b2 : Word} {l1 l2 : Nat}
    (h : b1.toNat + l1 ≤ b2.toNat) :
    MemDisjoint (inAddrRange b1 l1) (inAddrRange b2 l2) := by
  intro a ha
  unfold inAddrRange at ha ⊢
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
  omega

/-- **Full-Capacity v3+v4 Memory-Region Disjointness (`§2.7`):**
    Proves ALL pairwise region disjointness obligations for the **FULL** `extendedV3Frame`
    capacity — `4 * MAX_V3_CODE_WORDS` (`16 KiB`) code + `V3_HALT_ADDR` strictly past code,
    `8 * MAX_V3_ARRAY_LEN` (`32 KiB`) `IN`, `8 * MAX_V3_ARRAY_LEN` (`32 KiB`) `OUT`,
    `16 KiB` `EFFECT`, `16 KiB` `ENTROPY`, `16 KiB` `BYTES_OUT`, and `80 KiB` `SCRATCH`
    (containing `V3_INIT_SP`) — ZERO overlaps anywhere! -/
theorem v3_regions_disjoint :
    let codeReg    := inAddrRange V3_CODE_BASE (4 * MAX_V3_CODE_WORDS)
    let inReg      := inAddrRange V3_IN_BASE (8 * MAX_V3_ARRAY_LEN)
    let outReg     := inAddrRange V3_OUT_BASE (8 * MAX_V3_ARRAY_LEN)
    let effReg     := inAddrRange V3_EFFECT_BASE 0x4000
    let entReg     := inAddrRange ENTROPY_BASE 0x4000
    let bytesReg   := inAddrRange BYTES_OUT_BASE 0x4000
    let scratchReg := inAddrRange V3_SCRATCH_BASE 0x14000
    -- Halt address strictly outside full 4096-word code region, and SP strictly inside scratch
    codeReg V3_HALT_ADDR = false ∧
    scratchReg V3_INIT_SP = true ∧
    -- Capacity sanity: every sub-region holds its full declared maximum
    32 * MAX_EFFECTS ≤ 0x4000 ∧
    8 * MAX_V3_ENTROPY_WORDS ≤ 0x4000 ∧
    8 + MAX_V3_BYTES_LEN ≤ 0x4000 ∧
    -- All 15 pairwise RAM region disjointness obligations (IN < OUT < EFFECT < ENTROPY < BYTES_OUT < SCRATCH)
    MemDisjoint inReg outReg ∧
    MemDisjoint inReg effReg ∧
    MemDisjoint inReg entReg ∧
    MemDisjoint inReg bytesReg ∧
    MemDisjoint inReg scratchReg ∧
    MemDisjoint outReg effReg ∧
    MemDisjoint outReg entReg ∧
    MemDisjoint outReg bytesReg ∧
    MemDisjoint outReg scratchReg ∧
    MemDisjoint effReg entReg ∧
    MemDisjoint effReg bytesReg ∧
    MemDisjoint effReg scratchReg ∧
    MemDisjoint entReg bytesReg ∧
    MemDisjoint entReg scratchReg ∧
    MemDisjoint bytesReg scratchReg ∧
    -- All 6 RAM regions strictly disjoint from full 16 KiB CODE + HALT region
    MemDisjoint inReg codeReg ∧
    MemDisjoint outReg codeReg ∧
    MemDisjoint effReg codeReg ∧
    MemDisjoint entReg codeReg ∧
    MemDisjoint bytesReg codeReg ∧
    MemDisjoint scratchReg codeReg := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide)⟩

/-- Pairwise disjointness for `standardV3Frame` (v2-compatible frame):
    `CODE` (`4 * MAX_CODE_WORDS`), `HALT_ADDR`, `IN` (`8 * MAX_ARRAY_LEN`), `OUT` (`8 * MAX_ARRAY_LEN`),
    `EFFECT` (`32 * MAX_EFFECTS`), v2 `SCRATCH` (`[0x40008000, 0x40010000)`), `ENTROPY` (`16 KiB`),
    and `BYTES_OUT` (`16 KiB`) are ALL strictly pairwise disjoint with zero overlaps! -/
theorem standardV3Frame_regions_disjoint :
    let codeReg    := inAddrRange standardV3Frame.base.codeBase (4 * standardV3Frame.maxCodeWords)
    let inReg      := inAddrRange standardV3Frame.base.inBase (8 * standardV3Frame.maxArrayLen)
    let outReg     := inAddrRange standardV3Frame.base.outBase (8 * standardV3Frame.maxArrayLen)
    let effReg     := inAddrRange standardV3Frame.base.effectBase (32 * MAX_EFFECTS)
    let scratchReg := inAddrRange standardV3Frame.base.scratchBase 0x8000
    let entReg     := inAddrRange standardV3Frame.entropyBase 0x4000
    let bytesReg   := inAddrRange standardV3Frame.bytesOutBase 0x4000
    codeReg standardV3Frame.base.haltAddr = false ∧
    scratchReg standardV3Frame.base.spInit = true ∧
    MemDisjoint inReg outReg ∧
    MemDisjoint inReg effReg ∧
    MemDisjoint inReg scratchReg ∧
    MemDisjoint inReg entReg ∧
    MemDisjoint inReg bytesReg ∧
    MemDisjoint outReg effReg ∧
    MemDisjoint outReg scratchReg ∧
    MemDisjoint outReg entReg ∧
    MemDisjoint outReg bytesReg ∧
    MemDisjoint effReg scratchReg ∧
    MemDisjoint effReg entReg ∧
    MemDisjoint effReg bytesReg ∧
    MemDisjoint scratchReg entReg ∧
    MemDisjoint scratchReg bytesReg ∧
    MemDisjoint entReg bytesReg ∧
    MemDisjoint bytesReg codeReg := by
  refine ⟨by decide, by decide,
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide)⟩

/-- Read a dynamic length-prefixed byte buffer from `bytesOutBase`, **failing closed** (`none`)
    whenever the header `U64` length strictly exceeds `MAX_V3_BYTES_LEN` (never silently truncating!). -/
def readBytesOutAt (bytesOutBase : Word) (m : Word → BitVec 8) : Option Bytes :=
  let rawLen := (readDword m bytesOutBase).toNat
  if rawLen > MAX_V3_BYTES_LEN then
    none
  else
    some ((List.range rawLen).map (fun k =>
      UInt8.ofBitVec (m (bytesOutBase + 8#64 + BitVec.ofNat 64 k))))

/-- Fail-closed guarantee (§2.7): any header length `> MAX_V3_BYTES_LEN` returns `none`. -/
theorem readBytesOutAt_none_of_gt (bytesOutBase : Word) (m : Word → BitVec 8)
    (hgt : (readDword m bytesOutBase).toNat > MAX_V3_BYTES_LEN) :
    readBytesOutAt bytesOutBase m = none := by
  unfold readBytesOutAt
  simp [hgt]

/-- Sound length bound on every accepted `readBytesOutAt` buffer. -/
theorem readBytesOutAt_some_length_le (bytesOutBase : Word) (m : Word → BitVec 8)
    (bs : Bytes) (hs : readBytesOutAt bytesOutBase m = some bs) :
    bs.length ≤ MAX_V3_BYTES_LEN := by
  unfold readBytesOutAt at hs
  dsimp only at hs
  split at hs
  · cases hs
  · next hle =>
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [List.length_map, List.length_range]
    omega

/-- Overlay `count` contiguous 64-bit words `[tape 0, ..., tape (count - 1)]` from an
    `EntropyTape` into `[entropyBase, entropyBase + 8 * count)` while leaving every byte
    outside untouched. -/
def writeEntropyWords (entropyBase : Word) (tape : EntropyTape) (count : Nat)
    (m : Word → BitVec 8) : Word → BitVec 8 :=
  fun addr =>
    if inAddrRange entropyBase (8 * count) addr then
      initMemWords entropyBase ((List.range count).map tape) addr
    else
      m addr

/-- Writing entropy-tape words leaves every byte outside `[entropyBase, entropyBase + 8 * count)`
    strictly untouched. -/
theorem writeEntropyWords_preserves_outside (entropyBase : Word) (tape : EntropyTape)
    (count : Nat) (m : Word → BitVec 8) :
    FramePreserves (inAddrRange entropyBase (8 * count)) m
      (writeEntropyWords entropyBase tape count m) := by
  intro a ha
  unfold writeEntropyWords
  simp [ha]

/-- Reading back word `k < count` from `writeEntropyWords` at `entropyBase + 8 * k`
    recovers `tape k` bit-for-bit. -/
theorem readDword_writeEntropyWords_same (entropyBase : Word) (tape : EntropyTape)
    (count k : Nat) (m : Word → BitVec 8)
    (hk : k < count) (hbound : entropyBase.toNat + 8 * count ≤ 2 ^ 64) :
    readDword (writeEntropyWords entropyBase tape count m)
      (entropyBase + BitVec.ofNat 64 (8 * k)) = tape k := by
  have hbyte : ∀ j : Nat, j < 8 →
      writeEntropyWords entropyBase tape count m
        (entropyBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) =
      initMemWords entropyBase ((List.range count).map tape)
        (entropyBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
    intro j hj
    unfold writeEntropyWords
    have hin : inAddrRange entropyBase (8 * count)
        (entropyBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) = true := by
      unfold inAddrRange
      simp only [decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp [hin]
  have h0 : writeEntropyWords entropyBase tape count m (entropyBase + BitVec.ofNat 64 (8 * k)) =
      initMemWords entropyBase ((List.range count).map tape) (entropyBase + BitVec.ofNat 64 (8 * k)) := by
    have hb := hbyte 0 (by decide)
    simpa using hb
  have h1 := hbyte 1 (by decide)
  have h2 := hbyte 2 (by decide)
  have h3 := hbyte 3 (by decide)
  have h4 := hbyte 4 (by decide)
  have h5 := hbyte 5 (by decide)
  have h6 := hbyte 6 (by decide)
  have h7 := hbyte 7 (by decide)
  have hrd : readDword (writeEntropyWords entropyBase tape count m)
      (entropyBase + BitVec.ofNat 64 (8 * k)) =
      readDword (initMemWords entropyBase ((List.range count).map tape))
        (entropyBase + BitVec.ofNat 64 (8 * k)) := by
    unfold readDword
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hrd]
  have hlen : ((List.range count).map tape).length = count := by simp
  have hrdInit := readDword_initMemWords entropyBase ((List.range count).map tape) k
    (by rw [hlen]; exact hk) (by rw [hlen]; omega)
  rw [hrdInit]
  simp

/-! ============================================================================
    Section 2: `TotalCorrectStream` (Core #1: Productive Streams + DBSP Bounds)
    ============================================================================ -/

/-- Architectural ABI adapter connecting an abstract stream `(S, I, O)` to flat-memory
    RV64IM state/chunk words and a change-proportional `deltaLen` metric. -/
structure StreamAbiAdapter (S I O : Type) where
  encodeState : S → List Word
  encodeChunk : I → List Word
  decodeState : MachineState → S
  decodeOut   : MachineState → O
  deltaLen    : I → Nat

/-- Initial RV64IM machine state for executing one stream chunk inside `frame`,
    with `ramEnd := frame.ramEnd` and explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`.
    Register ABI:
    - `x1 = frame.base.haltAddr`, `x2 = frame.base.spInit`
    - `x10 = frame.base.inBase` (holds `stWords ++ chunkWords`)
    - `x11 = stWords.length`, `x12 = chunkWords.length`
    - `x16 = frame.base.outBase`, `x17 = frame.bytesOutBase`. -/
def initStreamChunkState (frame : V3Frame) (words : List InstWord)
    (stWords chunkWords : List Word)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { regs := fun r => match r with
      | .x1  => frame.base.haltAddr
      | .x2  => frame.base.spInit
      | .x10 => frame.base.inBase
      | .x11 => BitVec.ofNat 64 stWords.length
      | .x12 => BitVec.ofNat 64 chunkWords.length
      | .x16 => frame.base.outBase
      | .x17 => frame.bytesOutBase
      | _    => 0#64
    mem          := initMemWords frame.base.inBase (stWords ++ chunkWords)
    code         := loadWords frame.base.codeBase words
    pc           := frame.base.codeBase
    cost         := CostVec.zero
    entropyTape  := hwEnt
    seedOpstTape := hwOpst
    ramEnd       := frame.ramEnd }

/-- Unified constitutional obligation linking RV64IM `stepN` execution to a coinductive
    `ProductiveStream` specification with explicit state invariant `spec.stateInv`, per-chunk
    `spec.chunkBound inp`, change-proportional DBSP (`len(delta)`) bounds, and universal
    quantification over Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def TotalCorrectStream {S I O : Type}
    (frame : V3Frame)
    (spec : StreamSpec S I O)
    (abi : StreamAbiAdapter S I O)
    (words : List InstWord)
    (bound : CostBound)
    (dbspSlope dbspOverhead : Nat) : Prop :=
  bound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  ProductiveStream spec ∧
  (∀ dLen : Nat, bound.totalSteps dLen ≤ dbspSlope * dLen + dbspOverhead) ∧
  ∀ (st : S) (inp : I) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    spec.stateInv st →
    ∃ (steps : Nat) (s' : MachineState) (st' : S) (out : O) (specTicks : Nat),
      stepN steps (initStreamChunkState frame words (abi.encodeState st) (abi.encodeChunk inp) hwEnt hwOpst) =
        some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (bound.eval (abi.deltaLen inp)) ∧
      specTicks ≤ spec.chunkBound inp ∧
      runChunkFuel spec st inp (spec.chunkBound inp) = some (st', out, specTicks) ∧
      spec.stateInv st' ∧
      abi.decodeState s' = st' ∧
      abi.decodeOut s' = out

/-- Helper lifting any seed-free default-tape stream proof to universal Zkr entropy
    quantification in `TotalCorrectStream` via `stepN_independent_of_entropy`. -/
theorem totalCorrectStream_of_noSeed {S I O : Type}
    {frame : V3Frame} {spec : StreamSpec S I O} {abi : StreamAbiAdapter S I O}
    {words : List InstWord} {bound : CostBound} {dbspSlope dbspOverhead : Nat}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hprod : ProductiveStream spec)
    (hdbsp : ∀ dLen : Nat, bound.totalSteps dLen ≤ dbspSlope * dLen + dbspOverhead)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdecSt : ∀ s1 s2, SameNonEntropyState s1 s2 → abi.decodeState s2 = abi.decodeState s1)
    (hdecOut : ∀ s1 s2, SameNonEntropyState s1 s2 → abi.decodeOut s2 = abi.decodeOut s1)
    (hdef : ∀ (st : S) (inp : I),
      spec.stateInv st →
      ∃ (steps : Nat) (s' : MachineState) (st' : S) (out : O) (specTicks : Nat),
        stepN steps (initStreamChunkState frame words (abi.encodeState st) (abi.encodeChunk inp)) =
          some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (abi.deltaLen inp)) ∧
        specTicks ≤ spec.chunkBound inp ∧
        runChunkFuel spec st inp (spec.chunkBound inp) = some (st', out, specTicks) ∧
        spec.stateInv st' ∧
        abi.decodeState s' = st' ∧
        abi.decodeOut s' = out) :
    TotalCorrectStream frame spec abi words bound dbspSlope dbspOverhead := by
  refine ⟨hvalid, hlen, hprod, hdbsp, fun st inp hwEnt hwOpst hinv => ?_⟩
  obtain ⟨steps, s', st', out, ticks, hrun, hhalt, hcost, hticks, hspec, hinv', hdst, hdout⟩ :=
    hdef st inp hinv
  have hcode : CodeNoSeed (initStreamChunkState frame words (abi.encodeState st) (abi.encodeChunk inp)).code :=
    codeNoSeed_loadWords frame.base.codeBase words hnoSeed
  obtain ⟨s2', hrun2, _, _, hpc2, hcost2, hsame⟩ :=
    stepN_independent_of_entropy hcode hrun hwEnt hwOpst
  exact ⟨steps, s2', st', out, ticks, hrun2, hpc2.trans hhalt,
    by rw [hcost2]; exact hcost, hticks, hspec, hinv',
    (hdecSt _ _ hsame).trans hdst, (hdecOut _ _ hsame).trans hdout⟩

/-- Every RV64IM binary satisfying `TotalCorrectStream` enforces the change-proportional
    DBSP step budget `DBSPCostBound (fun d => bound.totalSteps d.length) dbspSlope dbspOverhead`
    AND executes every individual chunk from any `stateInv`-valid state in
    `≤ dbspSlope * abi.deltaLen inp + dbspOverhead` actual RV64IM steps across ALL Zkr
    hardware entropy tapes `(hwEnt, hwOpst)`. -/
theorem totalCorrectStream_implies_dbsp_bound {S I O : Type}
    {frame : V3Frame} {spec : StreamSpec S I O} {abi : StreamAbiAdapter S I O}
    {words : List InstWord} {bound : CostBound} {dbspSlope dbspOverhead : Nat}
    (htc : TotalCorrectStream frame spec abi words bound dbspSlope dbspOverhead) :
    DBSPCostBound (fun d : Delta => bound.totalSteps d.length) dbspSlope dbspOverhead ∧
    ∀ (st : S) (inp : I) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      spec.stateInv st →
      ∃ (steps : Nat) (s' : MachineState) (st' : S) (out : O) (specTicks : Nat),
        stepN steps (initStreamChunkState frame words (abi.encodeState st) (abi.encodeChunk inp) hwEnt hwOpst) =
          some s' ∧
        s'.pc = frame.base.haltAddr ∧
        steps ≤ dbspSlope * abi.deltaLen inp + dbspOverhead ∧
        specTicks ≤ spec.chunkBound inp ∧
        runChunkFuel spec st inp (spec.chunkBound inp) = some (st', out, specTicks) ∧
        spec.stateInv st' ∧
        abi.decodeState s' = st' ∧
        abi.decodeOut s' = out := by
  obtain ⟨_, _, _, hdbsp, hchunk⟩ := htc
  refine ⟨fun d => hdbsp d.length, fun st inp hwEnt hwOpst hinv => ?_⟩
  obtain ⟨steps, s', st', out, ticks, hrun, hhalt, hcost, hticks, hspec, hinv', hdst, hdout⟩ :=
    hchunk st inp hwEnt hwOpst hinv
  have hstepsLe : steps ≤ bound.totalSteps (abi.deltaLen inp) :=
    totalCorrect_implies_steps_le rfl hrun hcost
  exact ⟨steps, s', st', out, ticks, hrun, hhalt,
    Nat.le_trans hstepsLe (hdbsp (abi.deltaLen inp)), hticks, hspec, hinv', hdst, hdout⟩

/-- Infinite-horizon progress theorem for `TotalCorrectStream`:
    running a verified RV64IM stream binary chunk-by-chunk over ANY infinite input stream
    `inputs : Nat → I` and ANY Zkr hardware entropy tapes `(hwEnt, hwOpst)` halts cleanly
    on EVERY chunk `k : Nat`, preserves `spec.stateInv`, matches `runStreamAt spec inputs k`
    bit-for-bit, and stays strictly within `dbspSlope * deltaLen (inputs k) + dbspOverhead` steps! -/
theorem totalCorrectStream_progress {S I O : Type}
    {frame : V3Frame} {spec : StreamSpec S I O} {abi : StreamAbiAdapter S I O}
    {words : List InstWord} {bound : CostBound} {dbspSlope dbspOverhead : Nat}
    (htc : TotalCorrectStream frame spec abi words bound dbspSlope dbspOverhead)
    (inputs : Nat → I)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∀ k : Nat,
      ∃ (stPrev stNext : S) (out : O) (specTicks rvSteps : Nat) (s' : MachineState),
        runStreamAt spec inputs k = some (stNext, out, specTicks) ∧
        specTicks ≤ spec.chunkBound (inputs k) ∧
        spec.stateInv stNext ∧
        stepN rvSteps
          (initStreamChunkState frame words (abi.encodeState stPrev) (abi.encodeChunk (inputs k)) hwEnt hwOpst) =
          some s' ∧
        s'.pc = frame.base.haltAddr ∧
        rvSteps ≤ dbspSlope * abi.deltaLen (inputs k) + dbspOverhead ∧
        abi.decodeState s' = stNext ∧
        abi.decodeOut s' = out := by
  have hinitInv : spec.stateInv spec.initState := htc.2.2.1.1
  have ⟨_, hchunk⟩ := totalCorrectStream_implies_dbsp_bound htc
  intro k
  induction k with
  | zero =>
    obtain ⟨steps, s', st', out, ticks, hrun, hhalt, hle, hticks, hspec, hinv', hdst, hdout⟩ :=
      hchunk spec.initState (inputs 0) hwEnt hwOpst hinitInv
    exact ⟨spec.initState, st', out, ticks, steps, s', hspec, hticks, hinv', hrun, hhalt, hle, hdst, hdout⟩
  | succ k ih =>
    obtain ⟨_, stPrev, _, _, _, _, hprev, _, hinvPrev, _, _, _, _, _⟩ := ih
    obtain ⟨steps, s', stNext, out, ticks, hrun, hhalt, hle, hticks, hspec, hinvNext, hdst, hdout⟩ :=
      hchunk stPrev (inputs (k + 1)) hwEnt hwOpst hinvPrev
    refine ⟨stPrev, stNext, out, ticks, steps, s', ?_, hticks, hinvNext, hrun, hhalt, hle, hdst, hdout⟩
    unfold runStreamAt
    rw [hprev]
    exact hspec

/-- Soundness rejection theorem: NO RV64IM binary can ever satisfy `TotalCorrectStream`
    for a divergent/stuttering stream (`stutteringStream`). -/
theorem totalCorrectStream_rejects_stuttering
    (frame : V3Frame) (chunkBound : Nat) (abi : StreamAbiAdapter Nat Nat Nat)
    (words : List InstWord) (bound : CostBound) (slope overhead : Nat) :
    ¬ TotalCorrectStream frame (stutteringStream chunkBound) abi words bound slope overhead := by
  intro htc
  exact non_productive_stream_rejected chunkBound htc.2.2.1

/-! ============================================================================
    Section 3: `TotalCorrectBiRel` (Core #2: Bidirectional RV64IM Binaries)
    ============================================================================ -/

/-- Architectural ABI adapter pairing bidirectional types `(A, B)` with RV64IM `PureInput`
    encodings and halted-state decoders. -/
structure BiRelAbi (A B : Type) where
  encodeA : A → PureInput
  encodeB : B → PureInput
  decodeA : MachineState → Option A
  decodeB : MachineState → Option B

/-- Symmetric flip of a `BiRelAbi`. -/
def BiRelAbi.symm {A B : Type} (abi : BiRelAbi A B) : BiRelAbi B A :=
  { encodeA := abi.encodeB
    encodeB := abi.encodeA
    decodeA := abi.decodeB
    decodeB := abi.decodeA }

/-- Unified constitutional obligation linking a paired forward/inverse RV64IM binary pair
    `(fwdWords, invWords)` with bounds `(fwdBound, invBound)` to a `BiRel A B` satisfying
    `RoundTripSound br`, executing with `frame.ramEnd` and universally quantified over all
    Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def TotalCorrectBiRel {A B : Type}
    (frame : V3Frame)
    (br : BiRel A B)
    (abi : BiRelAbi A B)
    (fwdWords invWords : List InstWord)
    (fwdBound invBound : CostBound) : Prop :=
  fwdBound.valid ∧
  invBound.valid ∧
  fwdWords.length ≤ frame.maxCodeWords ∧
  invWords.length ≤ frame.maxCodeWords ∧
  RoundTripSound br ∧
  (∀ (a : A) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    ∃ (steps : Nat) (s' : MachineState),
      stepN steps (initV3PureStateAtFrame frame fwdWords (abi.encodeA a) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (fwdBound.eval (pureInputSize (abi.encodeA a).arrays)) ∧
      abi.decodeB s' = br.fwd a) ∧
  (∀ (b : B) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    ∃ (steps : Nat) (s' : MachineState),
      stepN steps (initV3PureStateAtFrame frame invWords (abi.encodeB b) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (invBound.eval (pureInputSize (abi.encodeB b).arrays)) ∧
      abi.decodeA s' = br.inv b)

/-- Helper lifting seed-free default-tape forward/inverse proofs to universal Zkr entropy
    quantification in `TotalCorrectBiRel` via `stepN_independent_of_entropy`. -/
theorem totalCorrectBiRel_of_noSeed {A B : Type}
    {frame : V3Frame} {br : BiRel A B} {abi : BiRelAbi A B}
    {fwdWords invWords : List InstWord} {fwdBound invBound : CostBound}
    (hfv : fwdBound.valid) (hiv : invBound.valid)
    (hflen : fwdWords.length ≤ frame.maxCodeWords)
    (hilen : invWords.length ≤ frame.maxCodeWords)
    (hrt : RoundTripSound br)
    (hnoSeedF : ∀ w ∈ fwdWords, isSeedWord w = false)
    (hnoSeedI : ∀ w ∈ invWords, isSeedWord w = false)
    (hdecA : ∀ s1 s2, SameNonEntropyState s1 s2 → abi.decodeA s2 = abi.decodeA s1)
    (hdecB : ∀ s1 s2, SameNonEntropyState s1 s2 → abi.decodeB s2 = abi.decodeB s1)
    (hfwd : ∀ a : A,
      ∃ (steps : Nat) (s' : MachineState),
        stepN steps (initV3PureStateAtFrame frame fwdWords (abi.encodeA a)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (fwdBound.eval (pureInputSize (abi.encodeA a).arrays)) ∧
        abi.decodeB s' = br.fwd a)
    (hinv : ∀ b : B,
      ∃ (steps : Nat) (s' : MachineState),
        stepN steps (initV3PureStateAtFrame frame invWords (abi.encodeB b)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (invBound.eval (pureInputSize (abi.encodeB b).arrays)) ∧
        abi.decodeA s' = br.inv b) :
    TotalCorrectBiRel frame br abi fwdWords invWords fwdBound invBound := by
  refine ⟨hfv, hiv, hflen, hilen, hrt, fun a hwEnt hwOpst => ?_, fun b hwEnt hwOpst => ?_⟩
  · obtain ⟨steps, s', hrun, hpc, hcost, hdec⟩ := hfwd a
    have hcode : CodeNoSeed (initV3PureStateAtFrame frame fwdWords (abi.encodeA a)).code :=
      codeNoSeed_loadWords frame.base.codeBase fwdWords hnoSeedF
    obtain ⟨s2', hrun2, _, _, hpc2, hcost2, hsame⟩ :=
      stepN_independent_of_entropy hcode hrun hwEnt hwOpst
    exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
      (hdecB _ _ hsame).trans hdec⟩
  · obtain ⟨steps, s', hrun, hpc, hcost, hdec⟩ := hinv b
    have hcode : CodeNoSeed (initV3PureStateAtFrame frame invWords (abi.encodeB b)).code :=
      codeNoSeed_loadWords frame.base.codeBase invWords hnoSeedI
    obtain ⟨s2', hrun2, _, _, hpc2, hcost2, hsame⟩ :=
      stepN_independent_of_entropy hcode hrun hwEnt hwOpst
    exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
      (hdecA _ _ hsame).trans hdec⟩

/-- Symmetry of `TotalCorrectBiRel`: swapping `(fwdWords, invWords)` and `(fwdBound, invBound)`
    certifies the flipped bidirectional relation `br.symm`. -/
theorem totalCorrectBiRel_symm {A B : Type}
    {frame : V3Frame} {br : BiRel A B} {abi : BiRelAbi A B}
    {fwdWords invWords : List InstWord} {fwdBound invBound : CostBound}
    (htc : TotalCorrectBiRel frame br abi fwdWords invWords fwdBound invBound) :
    TotalCorrectBiRel frame br.symm abi.symm invWords fwdWords invBound fwdBound := by
  obtain ⟨hfv, hiv, hflen, hilen, hrt, hfwd, hinv⟩ := htc
  exact ⟨hiv, hfv, hilen, hflen, BiRel.roundTrip_symm hrt, hinv, hfwd⟩

/-- Machine-level round-trip soundness theorem for `TotalCorrectBiRel`:
    for ANY related pair `br.rel a b` and ANY Zkr hardware entropy tapes `(hwEnt, hwOpst)`,
    executing `fwdWords` on `a` halts with `some b` within `fwdBound` steps, AND executing
    `invWords` on `b` recovers `some a` within `invBound` steps! -/
theorem totalCorrectBiRel_roundTrip_exec {A B : Type}
    {frame : V3Frame} {br : BiRel A B} {abi : BiRelAbi A B}
    {fwdWords invWords : List InstWord} {fwdBound invBound : CostBound}
    (htc : TotalCorrectBiRel frame br abi fwdWords invWords fwdBound invBound)
    {a : A} {b : B} (hrel : br.rel a b)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    (∃ stepsF sF,
      stepN stepsF (initV3PureStateAtFrame frame fwdWords (abi.encodeA a) hwEnt hwOpst) = some sF ∧
      sF.pc = frame.base.haltAddr ∧
      stepsF ≤ fwdBound.totalSteps (pureInputSize (abi.encodeA a).arrays) ∧
      abi.decodeB sF = some b) ∧
    (∃ stepsI sI,
      stepN stepsI (initV3PureStateAtFrame frame invWords (abi.encodeB b) hwEnt hwOpst) = some sI ∧
      sI.pc = frame.base.haltAddr ∧
      stepsI ≤ invBound.totalSteps (pureInputSize (abi.encodeB b).arrays) ∧
      abi.decodeA sI = some a) := by
  obtain ⟨_, _, _, _, hrt, hfwd, hinv⟩ := htc
  have ⟨hbrFwd, hbrInv⟩ := (hrt.2 a b).mp hrel
  obtain ⟨stepsF, sF, hrunF, hhaltF, hcostF, hdecF⟩ := hfwd a hwEnt hwOpst
  obtain ⟨stepsI, sI, hrunI, hhaltI, hcostI, hdecI⟩ := hinv b hwEnt hwOpst
  refine ⟨⟨stepsF, sF, hrunF, hhaltF, totalCorrect_implies_steps_le rfl hrunF hcostF,
            hdecF.trans hbrFwd⟩,
          ⟨stepsI, sI, hrunI, hhaltI, totalCorrect_implies_steps_le rfl hrunI hcostI,
            hdecI.trans hbrInv⟩⟩

/-! ============================================================================
    Section 4: `TotalCorrectConstantTime` (Core #3 + Core #6: `stepNWithObs`)
    ============================================================================ -/

/-- Unified constitutional obligation coupling functional `TotalCorrect` with 2-run
    trace-emitting `DeclassifyingNI` over `stepNWithObs` (`Rv64RunOutcome`).
    Specializes to strict `ConstantTimeNI` when `declassifyFn := fun _ => ()`. -/
def TotalCorrectConstantTime {In PubOut Decl : Type}
    (spec : WrelaSpec)
    (words : List InstWord)
    (bound : CostBound)
    (initSt : In → MachineState)
    (publicEq : In → In → Prop)
    (declassifyFn : In → Decl)
    (extractPub : MachineState → PubOut) : Prop :=
  TotalCorrect spec words bound ∧
  (∀ inp, (initSt inp).code = loadWords CODE_BASE words) ∧
  DeclassifyingNI publicEq declassifyFn (Rv64RunOutcome initSt HALT_ADDR extractPub)

/-- Strict constant-time equivalence: with unit declassification `fun _ => ()`,
    `TotalCorrectConstantTime` is strictly equivalent to `TotalCorrect` + `ConstantTimeNI`. -/
theorem totalCorrectConstantTime_strict_iff {In PubOut : Type}
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (initSt : In → MachineState) (publicEq : In → In → Prop)
    (extractPub : MachineState → PubOut) :
    TotalCorrectConstantTime spec words bound initSt publicEq (fun _ => ()) extractPub ↔
      (TotalCorrect spec words bound ∧
       (∀ inp, (initSt inp).code = loadWords CODE_BASE words) ∧
       ConstantTimeNI publicEq (Rv64RunOutcome initSt HALT_ADDR extractPub)) := by
  unfold TotalCorrectConstantTime
  rw [← constantTimeNI_iff_declassifyingNI_unit]

/-- Termination-equivalence corollary for `TotalCorrectConstantTime`:
    two secret-varying runs agreeing on `publicEq` and `declassifyFn` halt iff each other halts. -/
theorem totalCorrectConstantTime_term_equiv {In PubOut Decl : Type}
    {spec : WrelaSpec} {words : List InstWord} {bound : CostBound}
    {initSt : In → MachineState} {publicEq : In → In → Prop}
    {declassifyFn : In → Decl} {extractPub : MachineState → PubOut}
    (htc : TotalCorrectConstantTime spec words bound initSt publicEq declassifyFn extractPub)
    {in1 in2 : In} (hpub : publicEq in1 in2) (hdecl : declassifyFn in1 = declassifyFn in2) :
    (∃ out1, Rv64RunOutcome initSt HALT_ADDR extractPub in1 out1) ↔
    (∃ out2, Rv64RunOutcome initSt HALT_ADDR extractPub in2 out2) :=
  htc.2.2.1 in1 in2 hpub hdecl

/-- Multi-step constant-time trace & cost equality theorem:
    under `TotalCorrectConstantTime`, any two halted `stepNWithObs` runs agreeing on
    `publicEq` and `declassifyFn` produce identical public outputs, identical `ObsEvent`
    side-channel traces, identical step counts (`steps1 = steps2`), identical `CostVec`s,
    AND matching underlying `Rv64.stepN` states. -/
theorem totalCorrectConstantTime_trace_and_stepN {In PubOut Decl : Type}
    {spec : WrelaSpec} {words : List InstWord} {bound : CostBound}
    {initSt : In → MachineState} {publicEq : In → In → Prop}
    {declassifyFn : In → Decl} {extractPub : MachineState → PubOut}
    (htc : TotalCorrectConstantTime spec words bound initSt publicEq declassifyFn extractPub)
    {in1 in2 : In} {steps1 steps2 : Nat} {s1' s2' : MachineState} {tr1 tr2 : List ObsEvent}
    (hpub : publicEq in1 in2)
    (hdecl : declassifyFn in1 = declassifyFn in2)
    (hrun1 : stepNWithObs steps1 (initSt in1) = some (s1', tr1))
    (hrun2 : stepNWithObs steps2 (initSt in2) = some (s2', tr2))
    (hhalt1 : s1'.pc = HALT_ADDR)
    (hhalt2 : s2'.pc = HALT_ADDR) :
    extractPub s1' = extractPub s2' ∧
    tr1 = tr2 ∧
    steps1 = steps2 ∧
    s1'.cost = s2'.cost ∧
    stepN steps1 (initSt in1) = some s1' ∧
    stepN steps2 (initSt in2) = some s2' := by
  have hni := htc.2.2.2 in1 in2
    { pubOut := extractPub s1', trace := tr1, cost := s1'.cost }
    { pubOut := extractPub s2', trace := tr2, cost := s2'.cost }
    hpub hdecl
    ⟨steps1, s1', hrun1, hhalt1, rfl, rfl⟩
    ⟨steps2, s2', hrun2, hhalt2, rfl, rfl⟩
  dsimp only at hni
  have hlen1 : tr1.length = steps1 := stepNWithObs_length hrun1
  have hlen2 : tr2.length = steps2 := stepNWithObs_length hrun2
  have hstepsEq : steps1 = steps2 := by
    rw [← hlen1, ← hlen2, hni.2.1]
  have hs1 : stepN steps1 (initSt in1) = some s1' := by
    have h := stepNWithObs_fst_eq_stepN steps1 (initSt in1)
    rw [hrun1] at h
    exact h.symm
  have hs2 : stepN steps2 (initSt in2) = some s2' := by
    have h := stepNWithObs_fst_eq_stepN steps2 (initSt in2)
    rw [hrun2] at h
    exact h.symm
  exact ⟨hni.1, hni.2.1, hstepsEq, hni.2.2, hs1, hs2⟩

/-- Concrete 2-scalar pure spec: receives `(pub, sec)` in `(x11, x12)` and ensures `out[0] == pub`. -/
def pubPassthroughSpec : PureSpecDef where
  arrayBounds := []
  scalarCount := 2
  outWords    := 1
  outIsArray  := false
  requires    := []
  ensures     := [.cmp .eq (.outWord 0) (.scalar 0)]
  tie         := .any
  budget      := { linNum := 0, linDen := 1, constVal := 4 }

/-- Exact 2-instruction `CostBound` (`1 ALU + 1 Branch`) for `ctConstTimeProg`. -/
def ctConstTimeBound : CostBound where
  alu    := { constVal := 1 }
  mem    := { constVal := 0 }
  branch := { constVal := 1 }
  mulDiv := { constVal := 0 }

/-- Proved concrete RV64IM witness of `TotalCorrectConstantTime`:
    `ctConstTimeProg` (`ADDI x10, x11, 0; JALR x0, x1, 0`) simultaneously satisfies
    functional `TotalCorrect (.pure pubPassthroughSpec)` (universally quantified over Zkr
    hardware entropy via `totalCorrectAtFrame_pure_of_noSeed`!) AND strict `ConstantTimeNI`
    via `stepNWithObs`! -/
theorem ctConstTimeProg_totalCorrectConstantTime :
    TotalCorrectConstantTime
      (.pure pubPassthroughSpec)
      ctConstTimeProg
      ctConstTimeBound
      (initPubSecState ctConstTimeProg)
      (fun (a b : U64 × U64) => a.1 = b.1)
      (fun _ => ())
      (fun s => s.getReg .x10) := by
  rw [totalCorrectConstantTime_strict_iff]
  refine ⟨?_, fun _ => rfl, ctConstTimeProg_constantTimeNI⟩
  apply totalCorrectAtFrame_pure_of_noSeed
    (by decide) (by decide)
    (fun inp hdom => by
      have hArrNil : inp.arrays = [] := List.eq_nil_of_length_eq_zero hdom.2.2.2.2.1
      simp [hArrNil])
    (by
      intro w hw
      simp only [ctConstTimeProg, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide)
  intro inp hdom
  obtain ⟨_, _, _, _, hArrLen, hScLen, _, _, _⟩ := hdom
  have hcode0 : (initPureState ctConstTimeProg inp).code CODE_BASE =
      some (encode (.ADDI .x10 .x11 0#12)) := by
    simpa [initPureState, initPureStateAtFrame, standardFrame, ctConstTimeProg] using
      loadWords_at CODE_BASE ctConstTimeProg 0 (by decide)
  have hcode1 : (initPureState ctConstTimeProg inp).code (CODE_BASE + 4#64) =
      some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [initPureState, initPureStateAtFrame, standardFrame, ctConstTimeProg] using
      loadWords_at CODE_BASE ctConstTimeProg 1 (by decide)
  have hArrNil : inp.arrays = [] := List.eq_nil_of_length_eq_zero hArrLen
  have hmeta0 : (pureMetaArgs inp).getD 0 0#64 = inp.scalars.getD 0 0#64 := by
    simp [pureMetaArgs, hArrNil]
  have hs0x11 : (initPureState ctConstTimeProg inp).getReg .x11 = inp.scalars.getD 0 0#64 := by
    simpa [initPureState, initPureStateAtFrame, standardFrame, initPureRegsAt, MachineState.getReg]
      using hmeta0
  have hstep0 : step (initPureState ctConstTimeProg inp) =
      some (((initPureState ctConstTimeProg inp).setReg .x10
              ((inp.scalars.getD 0 0#64) + 0#64)
              |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 }) := by
    have hs := step_ADDI (initPureState ctConstTimeProg inp) .x10 .x11 0#12 hcode0
    have hse0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
    have hpc0 : (initPureState ctConstTimeProg inp).pc = CODE_BASE := rfl
    rw [hs0x11, hse0, hpc0] at hs
    exact hs
  let s1 := (((initPureState ctConstTimeProg inp).setReg .x10
              ((inp.scalars.getD 0 0#64) + 0#64)
              |>.setPC (CODE_BASE + 4#64)).addCost { alu := 1 })
  have hs1code : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s1] using hcode1
  have hs1x1 : s1.getReg .x1 = HALT_ADDR := by
    simp [s1, initPureState, initPureStateAtFrame, standardFrame, initPureRegsAt,
          MachineState.getReg, MachineState.setReg]
  have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
    rw [hs1x1]; decide
  have hstep1 := step_JALR s1 .x0 .x1 0#12 hs1code halign
  let s2 := (((s1.setReg .x0 (s1.pc + 4#64)).setPC
              ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 })
  refine ⟨2, s2, ?_, ?_, ?_, ?_⟩
  · change stepN 2 (initPureState ctConstTimeProg inp) = some s2
    rw [stepN_cons _ _ _ hstep0, stepN_cons _ _ _ hstep1, stepN_zero]
  · simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]
    decide
  · show s2.cost.le (ctConstTimeBound.eval (pureInputSize inp.arrays))
    have hc : s2.cost = { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := rfl
    rw [hc]
    simp [CostVec.le, ctConstTimeBound, CostBound.eval, AxisBound.eval, ceilDiv]
  · have hx10 : s2.getReg .x10 = inp.scalars.getD 0 0#64 := by
      simp [s2, s1, MachineState.getReg, MachineState.setReg]
    simp only [pubPassthroughSpec, Bool.false_eq_true, ↓reduceIte, denotePureValid,
               denotePureEnsures, List.length_singleton, true_and, List.mem_singleton]
    intro p hp
    subst hp
    simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure, hx10]

/-- Adversarial constant-time rejection: `leakyBranchProg` CANNOT satisfy
    `TotalCorrectConstantTime` for any spec or cost bound. -/
theorem leakyBranchProg_fails_totalCorrectConstantTime
    (spec : WrelaSpec) (bound : CostBound) :
    ¬ TotalCorrectConstantTime spec leakyBranchProg bound
        (initPubSecState leakyBranchProg)
        (fun (a b : U64 × U64) => a.1 = b.1)
        (fun _ => ())
        (fun s => s.getReg .x10) := by
  intro htc
  have hstrict := (totalCorrectConstantTime_strict_iff spec leakyBranchProg bound
    (initPubSecState leakyBranchProg) (fun (a b : U64 × U64) => a.1 = b.1)
    (fun s => s.getReg .x10)).mp htc
  exact leakyBranchProg_not_constantTimeNI hstrict.2.2

/-! ============================================================================
    Section 5: `TotalCorrectRandomized` (Core #7: Entropy-Tape RV64IM Execution)
    ============================================================================ -/

/-- Initial RV64IM machine state for a randomized pure specification executing inside `frame`
    with `entropyWords` words from `tape` mapped at `frame.entropyBase` (`x17 = entropyBase`,
    `x18 = entropyWords`), `ramEnd := frame.ramEnd` (`V3_RAM_END = 0x40030000` for v3 frames!),
    and explicit Zkr hardware entropy tapes, preserving v2 pure input arguments `x10..x16` verbatim. -/
def initRandomizedState (frame : V3Frame) (words : List InstWord) (inp : PureInput)
    (tape : EntropyTape) (entropyWords : Nat)
    (hwEntropyTape : Nat → Word := fun _ => 0#64)
    (hwSeedOpstTape : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  let baseSt := initPureStateAtFrame frame.base words inp hwEntropyTape hwSeedOpstTape
  { baseSt with
    regs := fun r => match r with
      | .x17 => frame.entropyBase
      | .x18 => BitVec.ofNat 64 entropyWords
      | _    => baseSt.regs r
    mem    := writeEntropyWords frame.entropyBase tape entropyWords baseSt.mem
    ramEnd := frame.ramEnd }

@[simp]
theorem initRandomizedState_cost (frame : V3Frame) (words : List InstWord) (inp : PureInput)
    (tape : EntropyTape) (entropyWords : Nat)
    (hwEntropyTape : Nat → Word := fun _ => 0#64)
    (hwSeedOpstTape : Nat → SeedOpst := fun _ => .es16) :
    (initRandomizedState frame words inp tape entropyWords hwEntropyTape hwSeedOpstTape).cost = CostVec.zero := rfl

@[simp]
theorem initRandomizedState_x17 (frame : V3Frame) (words : List InstWord) (inp : PureInput)
    (tape : EntropyTape) (entropyWords : Nat)
    (hwEntropyTape : Nat → Word := fun _ => 0#64)
    (hwSeedOpstTape : Nat → SeedOpst := fun _ => .es16) :
    (initRandomizedState frame words inp tape entropyWords hwEntropyTape hwSeedOpstTape).getReg .x17 = frame.entropyBase := rfl

/-- Unified constitutional obligation linking entropy-tape RV64IM execution to
    exact-rational `ExpectedStepsBound` and `FinDist EntropyTape` while guaranteeing
    worst-case termination (`worstBound`), total multi-array input bounds, and functional
    postcondition soundness for every tape and every Zkr hardware entropy tape! -/
def TotalCorrectRandomized
    (frame : V3Frame)
    (d : PureSpecDef)
    (words : List InstWord)
    (worstBound : CostBound)
    (tapeDist : FinDist EntropyTape)
    (entropyWords : Nat)
    (stepsOf : PureInput → EntropyTape → Nat)
    (expectedBound : PureInput → NNRat) : Prop :=
  worstBound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  entropyWords ≤ MAX_V3_ENTROPY_WORDS ∧
  (∀ inp : PureInput, pureDomain d inp → (inp.arrays.map List.length).sum ≤ frame.maxArrayLen) ∧
  ExpectedStepsBound (pureDomain d) tapeDist stepsOf expectedBound ∧
  ∀ (inp : PureInput) (tape : EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    pureDomain d inp →
    ∃ s',
      stepN (stepsOf inp tape) (initRandomizedState frame words inp tape entropyWords hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (worstBound.eval (pureInputSize inp.arrays)) ∧
      denotePureValid d inp
        (if d.outIsArray then readOutWordsAt frame.base.outBase s'.mem d.outWords
         else [s'.getReg .x10])

/-- Expected-steps and worst-case-envelope theorem for `TotalCorrectRandomized`:
    for every admissible input `inp`, the exact rational expected steps `E_{tape}[stepsOf inp tape]`
    is bounded BOTH by `expectedBound inp` AND by the deterministic worst-case ceiling
    `NNRat.ofNat (worstBound.totalSteps (pureInputSize inp.arrays))`! -/
theorem totalCorrectRandomized_expected_le_bounds
    {frame : V3Frame} {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
    {tapeDist : FinDist EntropyTape} {entropyWords : Nat}
    {stepsOf : PureInput → EntropyTape → Nat} {expectedBound : PureInput → NNRat}
    (htc : TotalCorrectRandomized frame d words worstBound tapeDist entropyWords stepsOf expectedBound)
    (inp : PureInput) (hdom : pureDomain d inp) :
    NNRat.le (expectedSteps tapeDist (stepsOf inp)) (expectedBound inp) ∧
    NNRat.le (expectedSteps tapeDist (stepsOf inp))
      (NNRat.ofNat (worstBound.totalSteps (pureInputSize inp.arrays))) := by
  obtain ⟨_, _, _, _, hexp, hrun⟩ := htc
  refine ⟨hexp inp hdom, ?_⟩
  have hpoint : ∀ tape : EntropyTape,
      stepsOf inp tape ≤ worstBound.totalSteps (pureInputSize inp.arrays) := by
    intro tape
    obtain ⟨s', hstep, _, hcost, _⟩ := hrun inp tape (fun _ => 0#64) (fun _ => .es16) hdom
    exact totalCorrect_implies_steps_le rfl hstep hcost
  exact NNRat.le_trans
    (expectedSteps_mono tapeDist (stepsOf inp)
      (fun _ => worstBound.totalSteps (pureInputSize inp.arrays)) hpoint)
    (NNRat.le_of_equiv (expectedSteps_const tapeDist _))

/-- Exact probability-1 soundness theorem for `TotalCorrectRandomized`:
    for any admissible input `inp` and any deterministic output extractor `outOf` agreeing
    with the RV64IM binary's halted output, every decidable property `good` implied by
    `denotePureValid d inp` holds with exact rational probability `1` under `tapeDist`. -/
theorem totalCorrectRandomized_prob_one
    {frame : V3Frame} {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
    {tapeDist : FinDist EntropyTape} {entropyWords : Nat}
    {stepsOf : PureInput → EntropyTape → Nat} {expectedBound : PureInput → NNRat}
    (htc : TotalCorrectRandomized frame d words worstBound tapeDist entropyWords stepsOf expectedBound)
    (inp : PureInput) (hdom : pureDomain d inp)
    (outOf : EntropyTape → List U64)
    (hmatch : ∀ tape s',
      stepN (stepsOf inp tape) (initRandomizedState frame words inp tape entropyWords) = some s' →
      outOf tape = (if d.outIsArray then readOutWordsAt frame.base.outBase s'.mem d.outWords
                    else [s'.getReg .x10]))
    (good : List U64 → Bool)
    (hgood : ∀ out, denotePureValid d inp out → good out = true) :
    NNRat.equiv (probOf (FinDist.map outOf tapeDist) good) NNRat.one := by
  rw [probOf_map]
  have hall : (fun tape => good (outOf tape)) = (fun _ => true) := by
    funext tape
    obtain ⟨s', hstep, _, _, hval⟩ := htc.2.2.2.2.2 inp tape (fun _ => 0#64) (fun _ => .es16) hdom
    rw [hmatch tape s' hstep]
    exact hgood _ hval
  rw [hall]
  exact probOf_true tapeDist

/-- Helper lifting any seed-free default-tape randomized proof to universal Zkr entropy
    quantification in `TotalCorrectRandomized` via `stepN_independent_of_entropy`. -/
theorem totalCorrectRandomized_of_noSeed
    {frame : V3Frame} {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
    {tapeDist : FinDist EntropyTape} {entropyWords : Nat}
    {stepsOf : PureInput → EntropyTape → Nat} {expectedBound : PureInput → NNRat}
    (hval : worstBound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hentLe : entropyWords ≤ MAX_V3_ENTROPY_WORDS)
    (htotArr : ∀ inp : PureInput, pureDomain d inp → (inp.arrays.map List.length).sum ≤ frame.maxArrayLen)
    (hexp : ExpectedStepsBound (pureDomain d) tapeDist stepsOf expectedBound)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (inp : PureInput) (tape : EntropyTape),
      pureDomain d inp →
      ∃ s',
        stepN (stepsOf inp tape) (initRandomizedState frame words inp tape entropyWords) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (worstBound.eval (pureInputSize inp.arrays)) ∧
        denotePureValid d inp
          (if d.outIsArray then readOutWordsAt frame.base.outBase s'.mem d.outWords
           else [s'.getReg .x10])) :
    TotalCorrectRandomized frame d words worstBound tapeDist entropyWords stepsOf expectedBound := by
  refine ⟨hval, hlen, hentLe, htotArr, hexp, fun inp tape hwEnt hwOpst hdom => ?_⟩
  obtain ⟨s', hrun, hpc, hcost, hsem⟩ := hdef inp tape hdom
  have hcode : CodeNoSeed (initRandomizedState frame words inp tape entropyWords).code :=
    codeNoSeed_loadWords frame.base.codeBase words hnoSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun hwEnt hwOpst
  have hx10 : s2'.getReg .x10 = s'.getReg .x10 := by unfold MachineState.getReg; rw [hregs]
  refine ⟨s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, ?_⟩
  rw [hmem, hx10]
  exact hsem

/-- **H-1 Live Execution Witness (`specBridge_entropy_base_load_succeeds`):**
    Executes `[encode (.LD .x10 .x17 0#12), encode (.JALR .x0 .x1 0#12)]` via `stepN 2`
    on `initRandomizedState extendedV3Frame` with `x17 = ENTROPY_BASE = 0x4001_4000#64`
    (`extendedV3Frame.ramEnd = V3_RAM_END = 0x4003_0000#64`), succeeds WITHOUT trapping,
    halts cleanly at `V3_HALT_ADDR`, and returns `s'.getReg .x10 = tape 0` for ALL
    `inp`, `tape`, and Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem specBridge_entropy_base_load_succeeds
    (inp : PureInput) (tape : EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    let prog : List InstWord :=
      [ encode (.LD .x10 .x17 0#12)
      , encode (.JALR .x0 .x1 0#12) ]
    ∃ s',
      stepN 2 (initRandomizedState extendedV3Frame prog inp tape 1 hwEnt hwOpst) = some s' ∧
      s'.pc = V3_HALT_ADDR ∧
      s'.getReg .x10 = tape 0 := by
  intro prog
  let s0 := initRandomizedState extendedV3Frame prog inp tape 1 hwEnt hwOpst
  have hpc0 : s0.pc = V3_CODE_BASE := rfl
  have hc0 : s0.code V3_CODE_BASE = some (encode (.LD .x10 .x17 0#12)) := by
    simpa [s0, initRandomizedState, initPureStateAtFrame, extendedV3Frame, extendedV3BaseFrame,
           prog] using loadWords_at V3_CODE_BASE prog 0 (by decide)
  have hc1 : s0.code (V3_CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initRandomizedState, initPureStateAtFrame, extendedV3Frame, extendedV3BaseFrame,
           prog] using loadWords_at V3_CODE_BASE prog 1 (by decide)
  have hx17 : s0.getReg .x17 = ENTROPY_BASE := rfl
  have hram0 : s0.ramEnd = V3_RAM_END := rfl
  have hse0 : ENTROPY_BASE + BitVec.signExtend 64 0#12 = ENTROPY_BASE := by decide
  have haddr : isValidAlignedAddrIn s0.ramEnd (s0.getReg .x17 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [hram0, hx17, hse0]
    decide
  have hst0 := step_LD_in s0 .x10 .x17 0#12 (by rw [hpc0]; exact hc0) haddr
  let s1 := ((s0.setReg .x10 (readDword s0.mem (s0.getReg .x17 + BitVec.signExtend 64 0#12))).setPC
    (s0.pc + 4#64)).addCost { mem := 1 }
  have hs1pc : s1.pc = V3_CODE_BASE + 4#64 := rfl
  have hs1x1 : s1.getReg .x1 = V3_HALT_ADDR := by
    simp [s1, s0, initRandomizedState, initPureStateAtFrame, extendedV3Frame, extendedV3BaseFrame,
          initPureRegsAt, MachineState.getReg, MachineState.setReg]
  have hst1 := step_JALR s1 .x0 .x1 0#12 (by rw [hs1pc]; exact hc1) (by rw [hs1x1]; decide)
  let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC
    ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hrd : readDword s0.mem ENTROPY_BASE = tape 0 := by
    have h0 := readDword_writeEntropyWords_same ENTROPY_BASE tape 1 0
      (initPureStateAtFrame extendedV3BaseFrame prog inp hwEnt hwOpst).mem
      (by decide) (by decide)
    simpa [s0, initRandomizedState, extendedV3Frame] using h0
  have hs1x10 : s1.getReg .x10 = tape 0 := by
    simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
      MachineState.getReg_setReg_same s0 .x10 _ (by decide), hx17, hse0, hrd]
  have hs2x10 : s2.getReg .x10 = tape 0 := by
    simpa [s2, MachineState.getReg, MachineState.setReg] using hs1x10
  refine ⟨s2, ?_, ?_, hs2x10⟩
  · change stepN 2 s0 = some s2
    rw [stepN_cons 1 s0 s1 hst0, stepN_cons 0 s1 s2 hst1, stepN_zero]
  · simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]; decide

/-- Bridge connecting `TotalCorrectRandomized` at a v2-window frame
    `{ standardV3Frame with entropyBase := entropyBase, ramEnd := RAM_END }` directly into BOTH
    the behavioral `Lift.entropyObligation` (in `TotalCorrectV3`) AND the deploy-only
    `Lift.entropyBudgetObligation` (in `WithinBudgetV3`) over real per-tape RV64IM steps! -/
theorem totalCorrectRandomized_implies_lift_entropy
    {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
    {tapeDist : FinDist EntropyTape} {entropyWords : Nat} {entropyBase : Word}
    {stepsOf : PureInput → EntropyTape → Nat} {eb : NNRat}
    (hdisj : entropyBaseDisjoint entropyBase entropyWords)
    (htc : TotalCorrectRandomized
      { standardV3Frame with entropyBase := entropyBase, ramEnd := RAM_END }
      d words worstBound tapeDist entropyWords stepsOf (fun _ => eb)) :
    let dom : EntropyDomainSpec :=
      { tapeDist := tapeDist, entropyWords := entropyWords, entropyBase := entropyBase }
    let deploy : DeployBudgetV3 := { expectedBound := some eb }
    entropyObligation (.pure d) (some dom) words worstBound ∧
    entropyBudgetObligation (.pure d) (some dom) deploy words worstBound := by
  obtain ⟨hval, hlen, hentLe, htotArr, hexp, hrun⟩ := htc
  have hmemEq : ∀ inp tape hwEnt hwOpst,
      initEntropyPureState entropyBase words inp tape entropyWords hwEnt hwOpst =
      initRandomizedState { standardV3Frame with entropyBase := entropyBase, ramEnd := RAM_END }
        words inp tape entropyWords hwEnt hwOpst := by
    intro inp tape hwEnt hwOpst; rfl
  refine ⟨⟨hval, hlen, hentLe, hdisj, htotArr,
           stepsOf, fun inp hdom => ⟨fun tape _ hwEnt hwOpst => ?_, fun tape _ hwEnt hwOpst s' hs' => ?_⟩⟩,
          fun inp hdom => ?_⟩
  · rw [hmemEq inp tape hwEnt hwOpst]
    obtain ⟨s', hstep, hhalt, hcost, _⟩ := hrun inp tape hwEnt hwOpst hdom
    exact ⟨s', hstep, hhalt, hcost⟩
  · rw [hmemEq inp tape hwEnt hwOpst] at hs'
    obtain ⟨s2, hstep, _, _, hvalid⟩ := hrun inp tape hwEnt hwOpst hdom
    rw [hstep, Option.some.injEq] at hs'
    subst hs'
    exact hvalid
  · refine ⟨stepsOf inp, fun tape _ hwEnt hwOpst => ?_, hexp inp hdom⟩
    rw [hmemEq inp tape hwEnt hwOpst]
    obtain ⟨s', hstep, hhalt, _, _⟩ := hrun inp tape hwEnt hwOpst hdom
    exact ⟨s', hstep, hhalt⟩

/-! ============================================================================
    Section 6: `TotalCorrectSelfStab` (Core #4: RV64IM `SelfStabilizing K`)
    ============================================================================ -/

/-- Unified constitutional obligation linking RV64IM machine execution (`stepN`) to
    `SelfStabilizing K` (`recover within K steps`) from ANY arbitrary corrupted state
    of length `machineStateLen d`, executing with `frame.ramEnd` and universally quantified
    over all Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def TotalCorrectSelfStab
    (frame : V3Frame)
    (d : MachineSpecDef)
    (K : Nat)
    (recoverCmd : Word)
    (stepFn : List Word → List Word)
    (words : List InstWord)
    (bound : CostBound) : Prop :=
  bound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  SelfStabilizing K (fun st => st.length = machineStateLen d → machineDomain d st) stepFn ∧
  (∀ st : List Word, st.length = machineStateLen d → (stepFn st).length = machineStateLen d) ∧
  ∀ (st : List Word) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    st.length = machineStateLen d →
    ∃ steps s',
      stepN steps (initV3MachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64 hwEnt hwOpst) =
        some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (bound.eval (machineStateLen d)) ∧
      readOutWordsAt frame.base.outBase s'.mem (machineStateLen d) = stepFn st

/-- Helper lifting any seed-free default-tape self-stabilization proof to universal Zkr
    entropy quantification in `TotalCorrectSelfStab` via `stepN_independent_of_entropy`. -/
theorem totalCorrectSelfStab_of_noSeed
    {frame : V3Frame} {d : MachineSpecDef} {K : Nat} {recoverCmd : Word}
    {stepFn : List Word → List Word} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlenW : words.length ≤ frame.maxCodeWords)
    (hstab : SelfStabilizing K (fun st => st.length = machineStateLen d → machineDomain d st) stepFn)
    (hlen : ∀ st : List Word, st.length = machineStateLen d → (stepFn st).length = machineStateLen d)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ st : List Word,
      st.length = machineStateLen d →
      ∃ steps s',
        stepN steps (initV3MachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64) =
          some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (machineStateLen d)) ∧
        readOutWordsAt frame.base.outBase s'.mem (machineStateLen d) = stepFn st) :
    TotalCorrectSelfStab frame d K recoverCmd stepFn words bound := by
  refine ⟨hvalid, hlenW, hstab, hlen, fun st hwEnt hwOpst hstLen => ?_⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hout⟩ := hdef st hstLen
  have hcode : CodeNoSeed (initV3MachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64).code :=
    codeNoSeed_loadWords frame.base.codeBase words hnoSeed
  obtain ⟨s2', hrun2, _, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun hwEnt hwOpst
  exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, by rw [hmem]; exact hout⟩

/-- Inductive `n`-round RV64IM recovery execution trace accumulating total instruction steps
    across sequential calls to `recoverCmd` under arbitrary Zkr hardware entropy tapes. -/
inductive Rv64RecoverTrace (frame : V3Frame) (d : MachineSpecDef)
    (recoverCmd : Word) (words : List InstWord)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    Nat → List Word → List Word → Nat → Prop where
  | zero (st : List Word) :
      Rv64RecoverTrace frame d recoverCmd words hwEnt hwOpst 0 st st 0
  | succ {n totalPrev stepCur : Nat} {st0 stPrev stNext : List Word} {s' : MachineState}
      (hprev : Rv64RecoverTrace frame d recoverCmd words hwEnt hwOpst n st0 stPrev totalPrev)
      (hrun : stepN stepCur
        (initV3MachineStateAtFrame frame words stPrev recoverCmd 0#64 0#64 0#64 hwEnt hwOpst) = some s')
      (hhalt : s'.pc = frame.base.haltAddr)
      (hnext : readOutWordsAt frame.base.outBase s'.mem (machineStateLen d) = stNext) :
      Rv64RecoverTrace frame d recoverCmd words hwEnt hwOpst (n + 1) st0 stNext (totalPrev + stepCur)

private theorem iterStep_length_preserved {stepFn : List Word → List Word} {len : Nat}
    (hlen : ∀ st : List Word, st.length = len → (stepFn st).length = len)
    (n : Nat) (st0 : List Word) (h0 : st0.length = len) :
    (stepFn^[n] st0).length = len := by
  induction n with
  | zero => exact h0
  | succ k ih => exact hlen _ ih

/-- Bridge connecting `MachineSelfStabilizing K d recoverCmd` directly to `TotalCorrectSelfStab`
    for any verified RV64IM binary implementing the deterministic recovery step! -/
theorem machineSelfStabilizing_implies_totalCorrectSelfStab
    {frame : V3Frame} {d : MachineSpecDef} {K : Nat} {recoverCmd : Word}
    {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlenW : words.length ≤ frame.maxCodeWords)
    (hstab : MachineSelfStabilizing K d recoverCmd)
    (hdet : machineIsDet d = true)
    (himpl : ∀ (st : List Word) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      st.length = machineStateLen d →
      ∃ steps s',
        stepN steps (initV3MachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64 hwEnt hwOpst) =
          some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (machineStateLen d)) ∧
        readOutWordsAt frame.base.outBase s'.mem (machineStateLen d) =
          (denoteMachineDetStep d st recoverCmd 0#64 0#64 0#64).postState) :
    TotalCorrectSelfStab frame d K recoverCmd
      (fun st => (denoteMachineDetStep d st recoverCmd 0#64 0#64 0#64).postState) words bound := by
  refine ⟨hvalid, hlenW, machineSelfStabilizing_implies_det_selfStabilizing hstab, ?_, himpl⟩
  intro st hlen
  obtain ⟨out, hval, hpostLen⟩ := hstab.2.2.2.2 st hlen
  have hEq := (denoteMachineValid_iff_det d st recoverCmd 0#64 0#64 0#64 out hdet).mp hval
  dsimp only
  rw [← hEq]
  exact hpostLen

/-- Machine-level self-stabilization convergence theorem:
    from ANY arbitrary corrupted state `st0` of length `machineStateLen d`, ANY Zkr hardware
    entropy tapes `(hwEnt, hwOpst)`, and ANY recovery horizon `n ≥ K`, executing the RV64IM
    binary `n` times succeeds in at most `n * bound.totalSteps (machineStateLen d)` total
    RV64IM steps and lands in a valid state strictly satisfying `machineDomain d`! -/
theorem totalCorrectSelfStab_recovers
    {frame : V3Frame} {d : MachineSpecDef} {K : Nat} {recoverCmd : Word}
    {stepFn : List Word → List Word} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectSelfStab frame d K recoverCmd stepFn words bound)
    (st0 : List Word) (h0 : st0.length = machineStateLen d)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∀ n : Nat,
      ∃ totalSteps : Nat,
        Rv64RecoverTrace frame d recoverCmd words hwEnt hwOpst n st0 (stepFn^[n] st0) totalSteps ∧
        totalSteps ≤ n * bound.totalSteps (machineStateLen d) ∧
        (n ≥ K → machineDomain d (stepFn^[n] st0)) := by
  obtain ⟨_, _, hstab, hlen, hstep⟩ := htc
  intro n
  induction n with
  | zero =>
    refine ⟨0, Rv64RecoverTrace.zero st0, Nat.zero_le _, fun hge => ?_⟩
    exact hstab st0 0 hge h0
  | succ k ih =>
    obtain ⟨prevSteps, htrace, hprevLe, _⟩ := ih
    have hkLen : (stepFn^[k] st0).length = machineStateLen d :=
      iterStep_length_preserved hlen k st0 h0
    obtain ⟨curSteps, s', hrun, hhalt, hcost, hout⟩ := hstep (stepFn^[k] st0) hwEnt hwOpst hkLen
    have hcurLe : curSteps ≤ bound.totalSteps (machineStateLen d) :=
      totalCorrect_implies_steps_le rfl hrun hcost
    refine ⟨prevSteps + curSteps,
            Rv64RecoverTrace.succ htrace hrun hhalt hout,
            ?_,
            fun hge => ?_⟩
    · have hmul : (k + 1) * bound.totalSteps (machineStateLen d) =
          k * bound.totalSteps (machineStateLen d) + bound.totalSteps (machineStateLen d) :=
        Nat.succ_mul k _
      omega
    · exact hstab st0 (k + 1) hge (iterStep_length_preserved hlen (k + 1) st0 h0)

/-! ============================================================================
    Section 7: `TotalCorrectPhysics` (Fixed-Point RV64IM ↔ `Vocab.Physics`)
    ============================================================================ -/

/-- Decode an architectural two's-complement 64-bit RV64IM word as a `Fixed scale` value. -/
def wordToFixed (scale : Nat) (w : Word) : Fixed scale :=
  ⟨I64.toSignedInt w⟩

/-- Decode an architectural two's-complement 64-bit RV64IM word into exact `WRat` (`raw / scale`). -/
def wordToWRat (scale : Nat) (hs : scale > 0) (w : Word) : WRat :=
  (wordToFixed scale w).toWRat hs

/-- Unified float-free physics obligation selector spanning all three `Vocab.Physics` domains:
    - `opticsPBR`: energy-conserving Lambertian + specular BRDF radiance (`Real ± eps`)
    - `acousticsWave`: CFL-stable 1D finite-difference wave equation energy (`Real ± eps`)
    - `celStyle`: luminance band quantization + exact volume-conserving squash-and-stretch (`Real ± eps`). -/
inductive PhysicsObligation (scale : Nat) (hs : scale > 0) where
  | opticsPBR
      (mat : OpticsPBR.PBRMaterial)
      (cosThetaI cosThetaH L_in eps : WRat)
      (hi0 : WRat.le WRat.zero cosThetaI) (hi1 : WRat.le cosThetaI WRat.one)
      (hh0 : WRat.le WRat.zero cosThetaH) (hh1 : WRat.le cosThetaH WRat.one)
      (hLin : WRat.le WRat.zero L_in)
  | acousticsWave
      (gridN : Nat)
      (c : WRat)
      (p1 p0 : Nat → WRat)
      (hp1 : Acoustics.ZeroBoundary gridN p1)
      (hp0 : Acoustics.ZeroBoundary gridN p0)
      (hc0 : WRat.le WRat.zero c)
      (hc1 : WRat.le c WRat.one)
      (timeStep : Nat)
      (eps : WRat)
  | celStyle
      (bands : List (WRat × WRat))
      (defaultLevel lum : WRat)
      (squashX : WRat)
      (hsxPos : WRat.lt WRat.zero squashX)
      (eps : WRat)

/-- Postcondition predicate matching decoded fixed-point RV64IM output words against a
    `PhysicsObligation` from `Wrela.Vocab`. -/
def physicsOutputSatisfies {scale : Nat} {hs : scale > 0}
    (ob : PhysicsObligation scale hs) (outWords : List Word) : Prop :=
  match ob with
  | .opticsPBR mat ci ch L_in eps _ _ _ _ _ =>
    1 ≤ outWords.length ∧
    OpticsPBR.MonteCarloRadianceBound
      (wordToWRat scale hs (outWords.getD 0 0#64))
      (OpticsPBR.outgoingRadiance mat ci ch L_in)
      eps
  | .acousticsWave gridN c p1 p0 _ _ _ _ t eps =>
    let cur := Acoustics.wavePairAt gridN c p1 p0 t
    1 ≤ outWords.length ∧
    RealBound
      (wordToWRat scale hs (outWords.getD 0 0#64))
      (Acoustics.waveEnergy gridN c cur.1 cur.2)
      eps
  | .celStyle bands defaultLevel lum sx hsxPos eps =>
    let ss := CelStyle.makeSquashStretch sx hsxPos
    3 ≤ outWords.length ∧
    RealBound
      (wordToWRat scale hs (outWords.getD 0 0#64))
      (CelStyle.celQuantize bands defaultLevel lum)
      eps ∧
    RealBound (wordToWRat scale hs (outWords.getD 1 0#64)) ss.scaleX eps ∧
    RealBound (wordToWRat scale hs (outWords.getD 2 0#64)) ss.scaleY eps

/-- Unified constitutional obligation linking fixed-point RV64IM binaries to
    `Vocab.OpticsPBR`, `Vocab.Acoustics`, and `Vocab.CelStyle` physical bounds, executing
    with `frame.ramEnd` and universally quantified over all Zkr hardware entropy tapes. -/
def TotalCorrectPhysics {In : Type}
    (frame : V3Frame)
    (scale : Nat) (hs : scale > 0)
    (domain : In → Prop)
    (encodeIn : In → PureInput)
    (obligation : In → PhysicsObligation scale hs)
    (outWordCount : Nat)
    (words : List InstWord)
    (bound : CostBound) : Prop :=
  bound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  1 ≤ outWordCount ∧
  outWordCount ≤ frame.maxArrayLen ∧
  ∀ (inp : In) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    domain inp →
    ∃ steps s',
      stepN steps (initV3PureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (bound.eval (pureInputSize (encodeIn inp).arrays)) ∧
      physicsOutputSatisfies (obligation inp)
        (if outWordCount == 1 then [s'.getReg .x10]
         else readOutWordsAt frame.base.outBase s'.mem outWordCount)

/-- Helper lifting any seed-free default-tape physics proof to universal Zkr entropy
    quantification in `TotalCorrectPhysics` via `stepN_independent_of_entropy`. -/
theorem totalCorrectPhysics_of_noSeed {In : Type}
    {frame : V3Frame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hpos : 1 ≤ outWordCount)
    (hle : outWordCount ≤ frame.maxArrayLen)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ inp : In,
      domain inp →
      ∃ steps s',
        stepN steps (initV3PureStateAtFrame frame words (encodeIn inp)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (pureInputSize (encodeIn inp).arrays)) ∧
        physicsOutputSatisfies (obligation inp)
          (if outWordCount == 1 then [s'.getReg .x10]
           else readOutWordsAt frame.base.outBase s'.mem outWordCount)) :
    TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound := by
  refine ⟨hvalid, hlen, hpos, hle, fun inp hwEnt hwOpst hdom => ?_⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hphys⟩ := hdef inp hdom
  have hcode : CodeNoSeed (initV3PureStateAtFrame frame words (encodeIn inp)).code :=
    codeNoSeed_loadWords frame.base.codeBase words hnoSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun hwEnt hwOpst
  have hx10 : s2'.getReg .x10 = s'.getReg .x10 := by unfold MachineState.getReg; rw [hregs]
  refine ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, ?_⟩
  rw [hmem, hx10]
  exact hphys

/-- OpticsPBR soundness corollary: any fixed-point RV64IM binary certified under
    `TotalCorrectPhysics` for an `opticsPBR` obligation tracks an exact energy-conserving
    radiance (`0 ≤ L_out ≤ L_in`) within `± eps`. -/
theorem totalCorrectPhysics_optics_energy_conserving {In : Type}
    {frame : V3Frame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound)
    (inp : In) (hdom : domain inp)
    {mat : OpticsPBR.PBRMaterial} {ci ch L_in eps : WRat}
    {hi0 : WRat.le WRat.zero ci} {hi1 : WRat.le ci WRat.one}
    {hh0 : WRat.le WRat.zero ch} {hh1 : WRat.le ch WRat.one}
    {hLin : WRat.le WRat.zero L_in}
    (hob : obligation inp = .opticsPBR mat ci ch L_in eps hi0 hi1 hh0 hh1 hLin)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∃ steps s',
      stepN steps (initV3PureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      steps ≤ bound.totalSteps (pureInputSize (encodeIn inp).arrays) ∧
      WRat.le WRat.zero (OpticsPBR.outgoingRadiance mat ci ch L_in) ∧
      WRat.le (OpticsPBR.outgoingRadiance mat ci ch L_in) L_in ∧
      OpticsPBR.MonteCarloRadianceBound
        (wordToWRat scale hs
          ((if outWordCount == 1 then [s'.getReg .x10]
            else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64))
        (OpticsPBR.outgoingRadiance mat ci ch L_in)
        eps := by
  obtain ⟨_, _, _, _, hrun⟩ := htc
  obtain ⟨steps, s', hstep, hhalt, hcost, hphys⟩ := hrun inp hwEnt hwOpst hdom
  rw [hob] at hphys
  have ⟨hge0, hleIn⟩ := OpticsPBR.brdf_energy_conserving mat ci ch L_in hi0 hi1 hh0 hh1 hLin
  exact ⟨steps, s', hstep, hhalt, totalCorrect_implies_steps_le rfl hstep hcost,
    hge0, hleIn, hphys.2⟩

/-- Acoustics CFL stability corollary: any fixed-point RV64IM binary certified under
    `TotalCorrectPhysics` for an `acousticsWave` obligation tracks the exact conserved,
    non-negative CFL wave energy `waveEnergy gridN c p1 p0` within `± eps` at every step `t`. -/
theorem totalCorrectPhysics_acoustics_cfl_stable {In : Type}
    {frame : V3Frame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound)
    (inp : In) (hdom : domain inp)
    {gridN : Nat} {c : WRat} {p1 p0 : Nat → WRat}
    {hp1 : Acoustics.ZeroBoundary gridN p1} {hp0 : Acoustics.ZeroBoundary gridN p0}
    {hc0 : WRat.le WRat.zero c} {hc1 : WRat.le c WRat.one}
    {t : Nat} {eps : WRat}
    (hob : obligation inp = .acousticsWave gridN c p1 p0 hp1 hp0 hc0 hc1 t eps)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∃ steps s',
      stepN steps (initV3PureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      steps ≤ bound.totalSteps (pureInputSize (encodeIn inp).arrays) ∧
      WRat.le WRat.zero (Acoustics.waveEnergy gridN c p1 p0) ∧
      RealBound
        (wordToWRat scale hs
          ((if outWordCount == 1 then [s'.getReg .x10]
            else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64))
        (Acoustics.waveEnergy gridN c p1 p0)
        eps := by
  obtain ⟨_, _, _, _, hrun⟩ := htc
  obtain ⟨steps, s', hstep, hhalt, hcost, hphys⟩ := hrun inp hwEnt hwOpst hdom
  rw [hob] at hphys
  have ⟨hcons, hnonneg, _⟩ := Acoustics.wave_cfl_stable gridN c p1 p0 hp1 hp0 hc0 hc1 t
  have hrb := hphys.2
  have hnonneg0 : WRat.le WRat.zero (Acoustics.waveEnergy gridN c p1 p0) :=
    WRat.le_of_eqv_right hnonneg hcons
  let outQ := wordToWRat scale hs
    ((if outWordCount == 1 then [s'.getReg .x10]
      else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64)
  have hrb0 : RealBound outQ (Acoustics.waveEnergy gridN c p1 p0) eps := by
    refine ⟨hrb.1, ?_⟩
    have hsub := WRat.sub_eqv_sub (WRat.eqv_refl outQ) hcons
    exact WRat.le_of_eqv_left (WRat.abs_eqv_of_eqv (WRat.eqv_symm hsub)) hrb.2
  exact ⟨steps, s', hstep, hhalt, totalCorrect_implies_steps_le rfl hstep hcost, hnonneg0, hrb0⟩

/-- CelStyle soundness corollary: any fixed-point RV64IM binary certified under
    `TotalCorrectPhysics` for a `celStyle` obligation tracks a valid quantized palette band
    within `± eps` AND an exact volume-conserving squash-and-stretch deformation (`scaleX * scaleY = 1`). -/
theorem totalCorrectPhysics_cel_palette_and_volume {In : Type}
    {frame : V3Frame} {scale : Nat} {hs : scale > 0}
    {domain : In → Prop} {encodeIn : In → PureInput}
    {obligation : In → PhysicsObligation scale hs}
    {outWordCount : Nat} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrectPhysics frame scale hs domain encodeIn obligation outWordCount words bound)
    (inp : In) (hdom : domain inp)
    {bands : List (WRat × WRat)} {defLvl lum sx : WRat}
    {hsxPos : WRat.lt WRat.zero sx} {eps : WRat}
    (hob : obligation inp = .celStyle bands defLvl lum sx hsxPos eps)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    (CelStyle.celQuantize bands defLvl lum = defLvl ∨
     CelStyle.celQuantize bands defLvl lum ∈ bands.map Prod.snd) ∧
    CelStyle.volumeConserved (CelStyle.makeSquashStretch sx hsxPos) ∧
    ∃ steps s',
      stepN steps (initV3PureStateAtFrame frame words (encodeIn inp) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      steps ≤ bound.totalSteps (pureInputSize (encodeIn inp).arrays) ∧
      RealBound
        (wordToWRat scale hs
          ((if outWordCount == 1 then [s'.getReg .x10]
            else readOutWordsAt frame.base.outBase s'.mem outWordCount).getD 0 0#64))
        (CelStyle.celQuantize bands defLvl lum)
        eps := by
  obtain ⟨_, _, _, _, hrun⟩ := htc
  obtain ⟨steps, s', hstep, hhalt, hcost, hphys⟩ := hrun inp hwEnt hwOpst hdom
  rw [hob] at hphys
  exact ⟨CelStyle.celQuantize_in_palette bands defLvl lum,
         CelStyle.squashStretch_volume_conserved sx hsxPos,
         steps, s', hstep, hhalt, totalCorrect_implies_steps_le rfl hstep hcost, hphys.2.1⟩

/-! ============================================================================
    Section 8: Unified v2 → v3+v4 Constitutional Embedding (`v2_embed_into_v3_bridge`)
    ============================================================================ -/

/-- Helper extracting `words.length ≤ MAX_CODE_WORDS` from any v2 `TotalCorrect` receipt. -/
theorem totalCorrect_code_len_le_v2 {spec : WrelaSpec} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrect spec words bound) :
    words.length ≤ MAX_CODE_WORDS := by
  cases spec with
  | pure _    => exact htc.2.1
  | machine _ => exact htc.2.1
  | compose _ => exact htc.2.1

/-- Unified v2 → v3+v4 Constitutional Bridge embedding theorem:
    ANY v2 `TotalCorrect spec words bound` proof lifts cleanly into
    `Wrela.Constitution.Lift.TotalCorrectV3 (liftSpecV2ToV3 spec) words bound`
    with ZERO re-proving of the binary, while simultaneously preserving
    `standardV3Frame` ABI compatibility and `words.length ≤ MAX_V3_CODE_WORDS`. -/
theorem v2_embed_into_v3_bridge
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (htc : TotalCorrect spec words bound) :
    TotalCorrectV3 (liftSpecV2ToV3 spec) words bound ∧
    TotalCorrectAtFrame standardV3Frame.base spec words bound ∧
    words.length ≤ MAX_V3_CODE_WORDS := by
  have hlenV2 : words.length ≤ MAX_CODE_WORDS := totalCorrect_code_len_le_v2 htc
  have hlenV3 : words.length ≤ MAX_V3_CODE_WORDS :=
    Nat.le_trans hlenV2 v2_constants_preserved.2.2.1
  exact ⟨totalCorrect_v2_to_v3 spec words bound htc, htc, hlenV3⟩

/-- Direct projection yielding `TotalCorrectV3 (liftSpecV2ToV3 spec) words bound`
    from any v2 `TotalCorrect spec words bound` proof. -/
theorem v2_embed_into_v3_totalCorrectV3
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (htc : TotalCorrect spec words bound) :
    TotalCorrectV3 (liftSpecV2ToV3 spec) words bound :=
  (v2_embed_into_v3_bridge spec words bound htc).1

/-- Conservative deploy-budget bridge: any v2 `WithinBudget spec bound` lifts cleanly into
    `WithinBudgetV3 (liftSpecV2ToV3 spec) {} words bound` (default empty deploy overrides). -/
theorem v2_embed_into_v3_withinBudget
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (hwb : WithinBudget spec bound) :
    WithinBudgetV3 (liftSpecV2ToV3 spec) {} words bound :=
  withinBudget_v2_to_v3 spec words bound hwb

/-- Stratified Core #8 bridge: any v2 `TotalCorrect` + `WithinBudget` + `NonVacuous` binary
    whose canonical wire bytes `specWire` decode to `spec` immediately lifts to BOTH
    `TotalCorrectV3` AND level-0 stratified satisfaction (`stratifiedSatisfies 0 (.base specWire) words`). -/
theorem v2_embed_into_v3_and_stratified
    (spec : WrelaSpec) (specWire : List U64) (words : List InstWord) (bound : CostBound)
    (hdec : decodeSpecWire specWire = some spec)
    (htc : TotalCorrect spec words bound)
    (hwb : WithinBudget spec bound)
    (hnv : NonVacuous spec) :
    TotalCorrectV3 (liftSpecV2ToV3 spec) words bound ∧
    stratifiedSatisfies 0 (.base specWire) words :=
  ⟨v2_embed_into_v3_totalCorrectV3 spec words bound htc,
   ⟨spec, bound, hdec, htc, hwb, hnv⟩⟩

end Wrela.Constitution.SpecBridge
