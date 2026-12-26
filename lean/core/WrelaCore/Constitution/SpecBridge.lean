/-
  WrelaCore.Constitution.SpecBridge: Unified Constitutional Bridge connecting the
  8 Core Primitives and parameterized extended memory & code frames
  to RV64IM architectural execution (`WrelaCore.Isa.Rv64`) without modifying any base
  constitutional constants (`MAX_CODE_WORDS = 1020`, `MAX_ARRAY_LEN = 1024`).
  Domain-specific physics bridges (`TotalCorrectPhysics`) live in
  `WrelaTargets.Domains.PhysicsBridge` so `WrelaCore` has zero `WrelaTargets` imports.

  Provides unified machine-level proof obligations and soundness theorems:
    1. Parameterized extended frames (`MAX_EXT_CODE_WORDS = 4096`, `MAX_EXT_ARRAY_LEN = 4096`,
       `ENTROPY_BASE`, `BYTES_OUT_BASE`) with proved alignment and region disjointness
    2. `TotalCorrectStream` (RV64IM execution ↔ `ProductiveStream` + DBSP `len(delta)` bounds)
    3. `TotalCorrectBiRel` (paired forward/inverse RV64IM binaries ↔ `BiRel` + `RoundTripSound`)
    4. `TotalCorrectConstantTime` (`stepNWithObs` ↔ `ConstantTimeNI` / `DeclassifyingNI` + `TotalCorrect`)
    5. `TotalCorrectRandomized` (entropy-tape RV64IM execution ↔ `ExpectedStepsBound` + `FinDist`)
    6. `TotalCorrectSelfStab` (RV64IM machine recovery execution ↔ `SelfStabilizing K`)
    7. `base_embed_into_lifted_bridge` (lossless base `TotalCorrect` → `TotalCorrectLifted` embedding)

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Constitution.Lift
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationsAndOwnership
import WrelaCore.Core.HyperProbReflect

namespace WrelaCore.Constitution.SpecBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.Lift
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationsAndOwnership
open WrelaCore.Core.HyperProbReflect

/-! ============================================================================
    Section 1: Parameterized v3+v4 Memory & Code Frames (Preserving v2 Bounds)
    ============================================================================ -/

/-- Extended v3+v4 maximum RV64IM instruction word count (`16 KiB` code region),
    strictly extending v2's preserved `MAX_CODE_WORDS = 1020`. -/
def MAX_EXT_CODE_WORDS : Nat := 4096

/-- Extended v3+v4 maximum array / byte-buffer element count (`4096`),
    strictly extending v2's preserved `MAX_ARRAY_LEN = 1024`. -/
def MAX_EXT_ARRAY_LEN : Nat := 4096

/-- Maximum pre-populated 64-bit entropy-tape words per v3+ randomized invocation (`2 KiB`). -/
def MAX_EXT_ENTROPY_WORDS : Nat := 256

/-- Maximum dynamic output payload length in bytes at `BYTES_OUT_BASE` (`4 KiB`). -/
def MAX_EXT_BYTES_LEN : Nat := 4096

/-- Backward-compatible alias for `MAX_EXT_BYTES_LEN`. -/
abbrev MAX_EXT_BYTES_OUT : Nat := MAX_EXT_BYTES_LEN

/-- Extended v3+v4 code base (`16 KiB` code region `[0x80000000, 0x80004000)`). -/
def EXT_CODE_BASE : Word := 0x80000000#64

/-- Extended v3+v4 halt address strictly past `EXT_CODE_BASE + 4 * MAX_EXT_CODE_WORDS` (`0x80004000`). -/
def EXT_HALT_ADDR : Word := 0x80004000#64

/-- Extended v3+v4 flat RAM base (`0x40000000`). -/
def EXT_RAM_BASE : Word := 0x40000000#64

/-- Extended v3+v4 input region base (`32 KiB` = `8 * MAX_EXT_ARRAY_LEN`: `[0x40000000, 0x40008000)`). -/
def EXT_IN_BASE : Word := 0x40000000#64

/-- Extended v3+v4 output region base (`32 KiB` = `8 * MAX_EXT_ARRAY_LEN`: `[0x40008000, 0x40010000)`). -/
def EXT_OUT_BASE : Word := 0x40008000#64

/-- Extended v3+v4 effect log base (`16 KiB`: `[0x40010000, 0x40014000)`). -/
def EXT_EFFECT_BASE : Word := 0x40010000#64

/-- Dedicated 8-byte-aligned v3+v4 RAM base for dynamic length-prefixed byte buffers
    (`16 KiB`: `[0x40018000, 0x4001c000)`: 8-byte `U64` length header at `BYTES_OUT_BASE`,
    followed by up to `MAX_EXT_BYTES_LEN = 4096` payload bytes at `BYTES_OUT_BASE + 8`). -/
def BYTES_OUT_BASE : Word := 0x40018000#64

/-- Disjoint public output region (`16 KiB`: `[0x4001c000, 0x40020000)`), proved secret-free
    modulo explicit `declassify` by `DeclassifyingNI`. -/
def PUBLIC_OUT_BASE : Word := 0x4001c000#64

/-- Disjoint opaque persisted secret state region (`16 KiB`: `[0x40020000, 0x40024000)`),
    strictly isolated from `PUBLIC_OUT_BASE` and every other RAM/CODE region. -/
def SECRET_STATE_BASE : Word := 0x40020000#64

/-- Extended v3+v4 scratch + stack region base (`48 KiB`: `[0x40024000, 0x40030000)`). -/
def EXT_SCRATCH_BASE : Word := 0x40024000#64

/-- Extended v3+v4 initial stack pointer (`0x4002fff0`, 16-byte aligned inside `EXT_SCRATCH_BASE..EXT_RAM_END`). -/
def EXT_INIT_SP : Word := 0x4002fff0#64

/-- Check that `[addr, addr + size)` lies inside the extended `192 KiB` v3+v4 RAM window
    `[EXT_RAM_BASE, EXT_RAM_END)` and is naturally aligned. -/
def isValidExtAlignedAddr (addr : Word) (size : Nat) : Bool :=
  decide (EXT_RAM_BASE.toNat ≤ addr.toNat) &&
  decide (addr.toNat + size ≤ EXT_RAM_END.toNat) &&
  (addr.toNat % size == 0)

theorem isValidExtAlignedAddr_eq_true (addr : Word) (size : Nat) :
    isValidExtAlignedAddr addr size = true ↔
      EXT_RAM_BASE.toNat ≤ addr.toNat ∧
      addr.toNat + size ≤ EXT_RAM_END.toNat ∧
      addr.toNat % size = 0 := by
  simp [isValidExtAlignedAddr, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- `isValidExtAlignedAddr` matches `Rv64.isValidAlignedAddrIn EXT_RAM_END` identically. -/
theorem isValidExtAlignedAddr_eq_in (addr : Word) (size : Nat) :
    isValidExtAlignedAddr addr size = isValidAlignedAddrIn EXT_RAM_END addr size := by
  have hram : effectiveRamEnd EXT_RAM_END = EXT_RAM_END.toNat := by decide
  simp [isValidExtAlignedAddr, isValidAlignedAddrIn, EXT_RAM_BASE, RAM_BASE, hram]

/-- Parameterized v3+v4 execution frame extending `RelocatableFrame` with entropy-tape,
    dynamic byte-output regions, explicit code/array capacity bounds, and an explicit
    exclusive RAM upper bound `ramEnd` (defaulting to `EXT_RAM_END = 0x40030000`). -/
structure ExtFrame where
  base            : RelocatableFrame
  entropyBase     : Word
  bytesOutBase    : Word
  maxCodeWords    : Nat
  maxArrayLen     : Nat
  ramEnd          : Word := EXT_RAM_END
  publicOutBase   : Word := PUBLIC_OUT_BASE
  secretStateBase : Word := SECRET_STATE_BASE
  deriving DecidableEq, BEq, Repr

/-- Standard v2-compatible v3+v4 execution frame: keeps `base := standardFrame` verbatim
    (including `HALT_ADDR = 0x80001000`, `maxCodeWords = MAX_CODE_WORDS = 1020`, and
    `maxArrayLen = MAX_ARRAY_LEN = 1024` so NO binary or array can ever collide with
    `HALT_ADDR` or `OUT_BASE`!) while placing `ENTROPY_BASE` (`0x40014000`) and
    `BYTES_OUT_BASE` (`0x40018000`) strictly disjoint from v2 RAM `[0x40000000, 0x40010000)`
    inside the extended `EXT_RAM_END = 0x40030000` RAM window. -/
def standardExtFrame : ExtFrame :=
  { base         := standardFrame
    entropyBase  := ENTROPY_BASE
    bytesOutBase := BYTES_OUT_BASE
    maxCodeWords := MAX_CODE_WORDS
    maxArrayLen  := MAX_ARRAY_LEN
    ramEnd       := EXT_RAM_END }

/-- Extended full-capacity v3+v4 base `RelocatableFrame` with genuinely non-overlapping
    192 KiB RAM regions for full `MAX_EXT_ARRAY_LEN = 4096` (`32 KiB`) arrays and full
    `MAX_EXT_CODE_WORDS = 4096` (`16 KiB`) binaries (`EXT_HALT_ADDR = 0x80004000`). -/
def extendedBaseFrame : RelocatableFrame :=
  { codeBase     := EXT_CODE_BASE
    haltAddr     := EXT_HALT_ADDR
    inBase       := EXT_IN_BASE
    outBase      := EXT_OUT_BASE
    effectBase   := EXT_EFFECT_BASE
    scratchBase  := EXT_SCRATCH_BASE
    spInit       := EXT_INIT_SP
    maxCodeWords := MAX_EXT_CODE_WORDS
    maxArrayLen  := MAX_EXT_ARRAY_LEN }

/-- Extended full-capacity v3+v4 execution frame (`4096`-word code, `4096`-word arrays,
    `ramEnd = EXT_RAM_END = 0x40030000`, all 7 regions strictly pairwise disjoint!). -/
def extendedFrame : ExtFrame :=
  { base         := extendedBaseFrame
    entropyBase  := ENTROPY_BASE
    bytesOutBase := BYTES_OUT_BASE
    maxCodeWords := MAX_EXT_CODE_WORDS
    maxArrayLen  := MAX_EXT_ARRAY_LEN
    ramEnd       := EXT_RAM_END }

/-- Initial RV64IM machine state for pure specifications at a `ExtFrame`,
    setting `ramEnd := frame.ramEnd` (`EXT_RAM_END = 0x40030000` by default)
    and threading explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initExtPureStateAtFrame (frame : ExtFrame) (words : List InstWord) (inp : PureInput)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { initPureStateAtFrame frame.base words inp hwEnt hwOpst with ramEnd := frame.ramEnd }

/-- Initial RV64IM machine state for machine specifications at a `ExtFrame`,
    setting `ramEnd := frame.ramEnd` (`EXT_RAM_END = 0x40030000` by default)
    and threading explicit Zkr hardware entropy tapes `(hwEnt, hwOpst)`. -/
def initExtMachineStateAtFrame (frame : ExtFrame) (words : List InstWord)
    (st : List Word) (cmd a0 a1 a2 : Word)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) : MachineState :=
  { initMachineStateAtFrame frame.base words st cmd a0 a1 a2 hwEnt hwOpst with
    ramEnd := frame.ramEnd }

/-- Constitutional backward-compatibility invariant: v2 bounds `MAX_CODE_WORDS = 1020` and
    `MAX_ARRAY_LEN = 1024` are untouched and strictly bounded by v3+v4 capacities. -/
theorem base_constants_preserved :
    MAX_CODE_WORDS = 1020 ∧
    MAX_ARRAY_LEN = 1024 ∧
    MAX_CODE_WORDS ≤ MAX_EXT_CODE_WORDS ∧
    MAX_ARRAY_LEN ≤ MAX_EXT_ARRAY_LEN := by
  unfold MAX_CODE_WORDS MAX_ARRAY_LEN MAX_EXT_CODE_WORDS MAX_EXT_ARRAY_LEN
  omega

/-- Every mapped entropy-tape slot `ENTROPY_BASE + 8 * k` (`k < MAX_EXT_ENTROPY_WORDS`) is a
    valid 8-byte-aligned address in the extended v3+v4 RAM window `[EXT_RAM_BASE, EXT_RAM_END)`. -/
theorem entropyBase_valid_dword (k : Nat) (hk : k < MAX_EXT_ENTROPY_WORDS) :
    isValidExtAlignedAddr (ENTROPY_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidExtAlignedAddr_eq_true]
  unfold MAX_EXT_ENTROPY_WORDS at hk
  simp only [ENTROPY_BASE, EXT_RAM_BASE, EXT_RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The dynamic byte-output length header word at `BYTES_OUT_BASE` is a valid 8-byte-aligned
    address in `[EXT_RAM_BASE, EXT_RAM_END)`. -/
theorem bytesOutBase_header_valid_dword :
    isValidExtAlignedAddr BYTES_OUT_BASE 8 = true := by
  rw [isValidExtAlignedAddr_eq_true]
  simp only [BYTES_OUT_BASE, EXT_RAM_BASE, EXT_RAM_END]
  decide

/-- Every dynamic byte-output payload address `BYTES_OUT_BASE + 8 + k` (`k < MAX_EXT_BYTES_LEN`)
    is a valid 1-byte-aligned address in `[EXT_RAM_BASE, EXT_RAM_END)`. -/
theorem bytesOutBase_valid_byte (k : Nat) (hk : k < MAX_EXT_BYTES_LEN) :
    isValidExtAlignedAddr (BYTES_OUT_BASE + 8#64 + BitVec.ofNat 64 k) 1 = true := by
  rw [isValidExtAlignedAddr_eq_true]
  unfold MAX_EXT_BYTES_LEN at hk
  simp only [BYTES_OUT_BASE, EXT_RAM_BASE, EXT_RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `EXT_HALT_ADDR` satisfies RV64I 4-byte instruction alignment (`IALIGN = 32`). -/
theorem extHaltAddr_aligned : isAlignedPC EXT_HALT_ADDR = true := by
  decide

private theorem memDisjoint_of_range_lt {b1 b2 : Word} {l1 l2 : Nat}
    (h : b1.toNat + l1 ≤ b2.toNat) :
    MemDisjoint (inAddrRange b1 l1) (inAddrRange b2 l2) := by
  intro a ha
  unfold inAddrRange at ha ⊢
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
  omega

/-- **Full-Capacity v3+v4 Memory-Region Disjointness (`§2.7`):**
    Proves ALL pairwise region disjointness obligations for the **FULL** `extendedFrame`
    capacity — `4 * MAX_EXT_CODE_WORDS` (`16 KiB`) code + `EXT_HALT_ADDR` strictly past code,
    `8 * MAX_EXT_ARRAY_LEN` (`32 KiB`) `IN`, `8 * MAX_EXT_ARRAY_LEN` (`32 KiB`) `OUT`,
    `16 KiB` `EFFECT`, `16 KiB` `ENTROPY`, `16 KiB` `BYTES_OUT`, and `80 KiB` `SCRATCH`
    (containing `EXT_INIT_SP`) — ZERO overlaps anywhere! -/
theorem ext_regions_disjoint :
    let codeReg    := inAddrRange EXT_CODE_BASE (4 * MAX_EXT_CODE_WORDS)
    let inReg      := inAddrRange EXT_IN_BASE (8 * MAX_EXT_ARRAY_LEN)
    let outReg     := inAddrRange EXT_OUT_BASE (8 * MAX_EXT_ARRAY_LEN)
    let effReg     := inAddrRange EXT_EFFECT_BASE 0x4000
    let entReg     := inAddrRange ENTROPY_BASE 0x4000
    let bytesReg   := inAddrRange BYTES_OUT_BASE 0x4000
    let scratchReg := inAddrRange EXT_SCRATCH_BASE 0xc000
    -- Halt address strictly outside full 4096-word code region, and SP strictly inside scratch
    codeReg EXT_HALT_ADDR = false ∧
    scratchReg EXT_INIT_SP = true ∧
    -- Capacity sanity: every sub-region holds its full declared maximum
    32 * MAX_EFFECTS ≤ 0x4000 ∧
    8 * MAX_EXT_ENTROPY_WORDS ≤ 0x4000 ∧
    8 + MAX_EXT_BYTES_LEN ≤ 0x4000 ∧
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

/-- Pairwise disjointness for `standardExtFrame` (v2-compatible frame):
    `CODE` (`4 * MAX_CODE_WORDS`), `HALT_ADDR`, `IN` (`8 * MAX_ARRAY_LEN`), `OUT` (`8 * MAX_ARRAY_LEN`),
    `EFFECT` (`32 * MAX_EFFECTS`), v2 `SCRATCH` (`[0x40008000, 0x40010000)`), `ENTROPY` (`16 KiB`),
    and `BYTES_OUT` (`16 KiB`) are ALL strictly pairwise disjoint with zero overlaps! -/
theorem standardExtFrame_regions_disjoint :
    let codeReg    := inAddrRange standardExtFrame.base.codeBase (4 * standardExtFrame.maxCodeWords)
    let inReg      := inAddrRange standardExtFrame.base.inBase (8 * standardExtFrame.maxArrayLen)
    let outReg     := inAddrRange standardExtFrame.base.outBase (8 * standardExtFrame.maxArrayLen)
    let effReg     := inAddrRange standardExtFrame.base.effectBase (32 * MAX_EFFECTS)
    let scratchReg := inAddrRange standardExtFrame.base.scratchBase 0x8000
    let entReg     := inAddrRange standardExtFrame.entropyBase 0x4000
    let bytesReg   := inAddrRange standardExtFrame.bytesOutBase 0x4000
    codeReg standardExtFrame.base.haltAddr = false ∧
    scratchReg standardExtFrame.base.spInit = true ∧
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

/-- Alignment and strict pairwise disjointness of `PUBLIC_OUT_BASE` (`0x4001c000`) and
    `SECRET_STATE_BASE` (`0x40020000`) within `[EXT_RAM_BASE, EXT_RAM_END)` (ordered
    `BYTES_OUT < PUBLIC_OUT < SECRET_STATE < EXT_SCRATCH < EXT_RAM_END < EXT_CODE`). -/
theorem publicOut_secretState_abi_valid :
    (∀ k < 2048, isValidExtAlignedAddr (PUBLIC_OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true ∧
                 isValidExtAlignedAddr (SECRET_STATE_BASE + BitVec.ofNat 64 (8 * k)) 8 = true) ∧
    MemDisjoint (inAddrRange BYTES_OUT_BASE 0x4000) (inAddrRange PUBLIC_OUT_BASE 0x4000) ∧
    MemDisjoint (inAddrRange PUBLIC_OUT_BASE 0x4000) (inAddrRange SECRET_STATE_BASE 0x4000) ∧
    MemDisjoint (inAddrRange SECRET_STATE_BASE 0x4000) (inAddrRange EXT_SCRATCH_BASE 0xc000) := by
  refine ⟨fun k hk => ⟨?_, ?_⟩, memDisjoint_of_range_lt (by decide),
          memDisjoint_of_range_lt (by decide), memDisjoint_of_range_lt (by decide)⟩
  · rw [isValidExtAlignedAddr_eq_true]
    simp only [PUBLIC_OUT_BASE, EXT_RAM_BASE, EXT_RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [isValidExtAlignedAddr_eq_true]
    simp only [SECRET_STATE_BASE, EXT_RAM_BASE, EXT_RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Read a dynamic length-prefixed byte buffer from `bytesOutBase`, **failing closed** (`none`)
    whenever the header `U64` length strictly exceeds `MAX_EXT_BYTES_LEN` (never silently truncating!). -/
def readBytesOutAt (bytesOutBase : Word) (m : Word → BitVec 8) : Option Bytes :=
  let rawLen := (readDword m bytesOutBase).toNat
  if rawLen > MAX_EXT_BYTES_LEN then
    none
  else
    some ((List.range rawLen).map (fun k =>
      UInt8.ofBitVec (m (bytesOutBase + 8#64 + BitVec.ofNat 64 k))))

/-- Fail-closed guarantee (§2.7): any header length `> MAX_EXT_BYTES_LEN` returns `none`. -/
theorem readBytesOutAt_none_of_gt (bytesOutBase : Word) (m : Word → BitVec 8)
    (hgt : (readDword m bytesOutBase).toNat > MAX_EXT_BYTES_LEN) :
    readBytesOutAt bytesOutBase m = none := by
  unfold readBytesOutAt
  simp [hgt]

/-- Sound length bound on every accepted `readBytesOutAt` buffer. -/
theorem readBytesOutAt_some_length_le (bytesOutBase : Word) (m : Word → BitVec 8)
    (bs : Bytes) (hs : readBytesOutAt bytesOutBase m = some bs) :
    bs.length ≤ MAX_EXT_BYTES_LEN := by
  unfold readBytesOutAt at hs
  dsimp only at hs
  split at hs
  · cases hs
  · next hle =>
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [List.length_map, List.length_range]
    omega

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
def initStreamChunkState (frame : ExtFrame) (words : List InstWord)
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
    (frame : ExtFrame)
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
    {frame : ExtFrame} {spec : StreamSpec S I O} {abi : StreamAbiAdapter S I O}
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
    {frame : ExtFrame} {spec : StreamSpec S I O} {abi : StreamAbiAdapter S I O}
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
    {frame : ExtFrame} {spec : StreamSpec S I O} {abi : StreamAbiAdapter S I O}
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
    (frame : ExtFrame) (chunkBound : Nat) (abi : StreamAbiAdapter Nat Nat Nat)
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
    (frame : ExtFrame)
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
      stepN steps (initExtPureStateAtFrame frame fwdWords (abi.encodeA a) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (fwdBound.eval (pureInputSize (abi.encodeA a).arrays)) ∧
      abi.decodeB s' = br.fwd a) ∧
  (∀ (b : B) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    ∃ (steps : Nat) (s' : MachineState),
      stepN steps (initExtPureStateAtFrame frame invWords (abi.encodeB b) hwEnt hwOpst) = some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (invBound.eval (pureInputSize (abi.encodeB b).arrays)) ∧
      abi.decodeA s' = br.inv b)

/-- Helper lifting seed-free default-tape forward/inverse proofs to universal Zkr entropy
    quantification in `TotalCorrectBiRel` via `stepN_independent_of_entropy`. -/
theorem totalCorrectBiRel_of_noSeed {A B : Type}
    {frame : ExtFrame} {br : BiRel A B} {abi : BiRelAbi A B}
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
        stepN steps (initExtPureStateAtFrame frame fwdWords (abi.encodeA a)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (fwdBound.eval (pureInputSize (abi.encodeA a).arrays)) ∧
        abi.decodeB s' = br.fwd a)
    (hinv : ∀ b : B,
      ∃ (steps : Nat) (s' : MachineState),
        stepN steps (initExtPureStateAtFrame frame invWords (abi.encodeB b)) = some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (invBound.eval (pureInputSize (abi.encodeB b).arrays)) ∧
        abi.decodeA s' = br.inv b) :
    TotalCorrectBiRel frame br abi fwdWords invWords fwdBound invBound := by
  refine ⟨hfv, hiv, hflen, hilen, hrt, fun a hwEnt hwOpst => ?_, fun b hwEnt hwOpst => ?_⟩
  · obtain ⟨steps, s', hrun, hpc, hcost, hdec⟩ := hfwd a
    have hcode : CodeNoSeed (initExtPureStateAtFrame frame fwdWords (abi.encodeA a)).code :=
      codeNoSeed_loadWords frame.base.codeBase fwdWords hnoSeedF
    obtain ⟨s2', hrun2, _, _, hpc2, hcost2, hsame⟩ :=
      stepN_independent_of_entropy hcode hrun hwEnt hwOpst
    exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
      (hdecB _ _ hsame).trans hdec⟩
  · obtain ⟨steps, s', hrun, hpc, hcost, hdec⟩ := hinv b
    have hcode : CodeNoSeed (initExtPureStateAtFrame frame invWords (abi.encodeB b)).code :=
      codeNoSeed_loadWords frame.base.codeBase invWords hnoSeedI
    obtain ⟨s2', hrun2, _, _, hpc2, hcost2, hsame⟩ :=
      stepN_independent_of_entropy hcode hrun hwEnt hwOpst
    exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
      (hdecA _ _ hsame).trans hdec⟩

/-- Symmetry of `TotalCorrectBiRel`: swapping `(fwdWords, invWords)` and `(fwdBound, invBound)`
    certifies the flipped bidirectional relation `br.symm`. -/
theorem totalCorrectBiRel_symm {A B : Type}
    {frame : ExtFrame} {br : BiRel A B} {abi : BiRelAbi A B}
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
    {frame : ExtFrame} {br : BiRel A B} {abi : BiRelAbi A B}
    {fwdWords invWords : List InstWord} {fwdBound invBound : CostBound}
    (htc : TotalCorrectBiRel frame br abi fwdWords invWords fwdBound invBound)
    {a : A} {b : B} (hrel : br.rel a b)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    (∃ stepsF sF,
      stepN stepsF (initExtPureStateAtFrame frame fwdWords (abi.encodeA a) hwEnt hwOpst) = some sF ∧
      sF.pc = frame.base.haltAddr ∧
      stepsF ≤ fwdBound.totalSteps (pureInputSize (abi.encodeA a).arrays) ∧
      abi.decodeB sF = some b) ∧
    (∃ stepsI sI,
      stepN stepsI (initExtPureStateAtFrame frame invWords (abi.encodeB b) hwEnt hwOpst) = some sI ∧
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
    trace-emitting `DeclassifyingNI` over `stepNWithObs` (`Rv64RunOutcome`), universally
    quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)` and requiring `initSt`
    to enter at `CODE_BASE`, thread both tapes, and actually halt on every input. Merely
    comparing outcomes would also hold when neither run has one.
    Specializes to strict `ConstantTimeNI` when `declassifyFn := fun _ => ()`. -/
def TotalCorrectConstantTime {In PubOut Decl : Type}
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (initSt : In → (Nat → Word) → (Nat → SeedOpst) → MachineState)
    (publicEq : In → In → Prop) (declassifyFn : In → Decl)
    (extractPub : MachineState → PubOut) : Prop :=
  TotalCorrect spec words bound ∧
  (∀ (inp : In) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    (initSt inp hwEnt hwOpst).code = loadWords CODE_BASE words ∧
    (initSt inp hwEnt hwOpst).entropyTape = hwEnt ∧
    (initSt inp hwEnt hwOpst).seedOpstTape = hwOpst ∧
    (initSt inp hwEnt hwOpst).pc = CODE_BASE) ∧
  ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
    (∀ inp, ∃ n s tr, stepNWithObs n (initSt inp hwEnt hwOpst) = some (s, tr) ∧ s.pc = HALT_ADDR) ∧
    DeclassifyingNI publicEq declassifyFn
      (Rv64RunOutcome (fun inp => initSt inp hwEnt hwOpst) HALT_ADDR extractPub)

/-- Strict constant-time equivalence: with unit declassification `fun _ => ()`,
    `TotalCorrectConstantTime` is strictly equivalent to `TotalCorrect` + universal `ConstantTimeNI`. -/
theorem totalCorrectConstantTime_strict_iff {In PubOut : Type}
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (initSt : In → (Nat → Word) → (Nat → SeedOpst) → MachineState)
    (publicEq : In → In → Prop) (extractPub : MachineState → PubOut) :
    TotalCorrectConstantTime spec words bound initSt publicEq (fun _ => ()) extractPub ↔
      (TotalCorrect spec words bound ∧
       (∀ (inp : In) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
         (initSt inp hwEnt hwOpst).code = loadWords CODE_BASE words ∧
         (initSt inp hwEnt hwOpst).entropyTape = hwEnt ∧
         (initSt inp hwEnt hwOpst).seedOpstTape = hwOpst ∧
         (initSt inp hwEnt hwOpst).pc = CODE_BASE) ∧
       ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
         (∀ inp, ∃ n s tr, stepNWithObs n (initSt inp hwEnt hwOpst) = some (s, tr) ∧ s.pc = HALT_ADDR) ∧
         ConstantTimeNI publicEq (Rv64RunOutcome (fun inp => initSt inp hwEnt hwOpst) HALT_ADDR extractPub)) := by
  unfold TotalCorrectConstantTime
  simp only [constantTimeNI_iff_declassifyingNI_unit]

/-- Termination-equivalence corollary for `TotalCorrectConstantTime`:
    for any Zkr hardware entropy tapes `(hwEnt, hwOpst)`, two secret-varying runs agreeing on
    `publicEq` and `declassifyFn` halt iff each other halts. -/
theorem totalCorrectConstantTime_term_equiv {In PubOut Decl : Type}
    {spec : WrelaSpec} {words : List InstWord} {bound : CostBound}
    {initSt : In → (Nat → Word) → (Nat → SeedOpst) → MachineState}
    {publicEq : In → In → Prop} {declassifyFn : In → Decl} {extractPub : MachineState → PubOut}
    (htc : TotalCorrectConstantTime spec words bound initSt publicEq declassifyFn extractPub)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst)
    {in1 in2 : In} (hpub : publicEq in1 in2) (hdecl : declassifyFn in1 = declassifyFn in2) :
    (∃ out1, Rv64RunOutcome (fun inp => initSt inp hwEnt hwOpst) HALT_ADDR extractPub in1 out1) ↔
    (∃ out2, Rv64RunOutcome (fun inp => initSt inp hwEnt hwOpst) HALT_ADDR extractPub in2 out2) :=
  (htc.2.2 hwEnt hwOpst).2.1 in1 in2 hpub hdecl

/-- Multi-step constant-time trace & cost equality theorem:
    under `TotalCorrectConstantTime`, for any Zkr hardware entropy tapes `(hwEnt, hwOpst)`,
    any two halted `stepNWithObs` runs agreeing on `publicEq` and `declassifyFn` produce
    identical public outputs, identical `ObsEvent` side-channel traces, identical step counts
    (`steps1 = steps2`), identical `CostVec`s, AND matching underlying `Rv64.stepN` states. -/
theorem totalCorrectConstantTime_trace_and_stepN {In PubOut Decl : Type}
    {spec : WrelaSpec} {words : List InstWord} {bound : CostBound}
    {initSt : In → (Nat → Word) → (Nat → SeedOpst) → MachineState}
    {publicEq : In → In → Prop} {declassifyFn : In → Decl} {extractPub : MachineState → PubOut}
    (htc : TotalCorrectConstantTime spec words bound initSt publicEq declassifyFn extractPub)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst)
    {in1 in2 : In} {steps1 steps2 : Nat} {s1' s2' : MachineState} {tr1 tr2 : List ObsEvent}
    (hpub : publicEq in1 in2) (hdecl : declassifyFn in1 = declassifyFn in2)
    (hrun1 : stepNWithObs steps1 (initSt in1 hwEnt hwOpst) = some (s1', tr1))
    (hrun2 : stepNWithObs steps2 (initSt in2 hwEnt hwOpst) = some (s2', tr2))
    (hhalt1 : s1'.pc = HALT_ADDR) (hhalt2 : s2'.pc = HALT_ADDR) :
    extractPub s1' = extractPub s2' ∧
    tr1 = tr2 ∧
    steps1 = steps2 ∧
    s1'.cost = s2'.cost ∧
    stepN steps1 (initSt in1 hwEnt hwOpst) = some s1' ∧
    stepN steps2 (initSt in2 hwEnt hwOpst) = some s2' := by
  have hni := (htc.2.2 hwEnt hwOpst).2.2 in1 in2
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
  have hs1 : stepN steps1 (initSt in1 hwEnt hwOpst) = some s1' := by
    have h := stepNWithObs_fst_eq_stepN steps1 (initSt in1 hwEnt hwOpst)
    rw [hrun1] at h
    exact h.symm
  have hs2 : stepN steps2 (initSt in2 hwEnt hwOpst) = some s2' := by
    have h := stepNWithObs_fst_eq_stepN steps2 (initSt in2 hwEnt hwOpst)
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
    functional `TotalCorrect (.pure pubPassthroughSpec)` AND strict `ConstantTimeNI`
    via `stepNWithObs` universally quantified over ALL Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem ctConstTimeProg_totalCorrectConstantTime :
    TotalCorrectConstantTime
      (.pure pubPassthroughSpec)
      ctConstTimeProg
      ctConstTimeBound
      (fun inp hwEnt hwOpst =>
        { initPubSecState ctConstTimeProg inp with entropyTape := hwEnt, seedOpstTape := hwOpst })
      (fun (a b : U64 × U64) => a.1 = b.1)
      (fun _ => ())
      (fun s => s.getReg .x10) := by
  rw [totalCorrectConstantTime_strict_iff]
  refine ⟨?_, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · apply totalCorrectAtFrame_pure_of_noSeed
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
  · intro hwEnt hwOpst
    have hrun2 : ∀ (pub sec : U64),
        let init0 := { initPubSecState ctConstTimeProg (pub, sec) with entropyTape := hwEnt, seedOpstTape := hwOpst }
        let s1 := ((init0.setReg .x10 (pub + 0#64)).setPC (CODE_BASE + 4#64)).addCost { alu := 1 }
        let s2 := ((s1.setReg .x0 (CODE_BASE + 8#64)).setPC HALT_ADDR).addCost { branch := 1 }
        stepNWithObs 2 init0 =
          some (s2, [{ pc := CODE_BASE, memAddr := none, cost := { alu := 1 } },
                     { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }]) ∧
        stepWithObs init0 = some (s1, { pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }) ∧
        stepWithObs s1 = some (s2, { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }) ∧
        stepWithObs s2 = none := by
      intro pub sec init0 s1 s2
      have hc0 : init0.code CODE_BASE = some (encode (.ADDI .x10 .x11 0#12)) := by
        simpa [init0, initPubSecState, ctConstTimeProg] using
          loadWords_at CODE_BASE ctConstTimeProg 0 (by decide)
      have hc1 : init0.code (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) := by
        simpa [init0, initPubSecState, ctConstTimeProg] using
          loadWords_at CODE_BASE ctConstTimeProg 1 (by decide)
      have hst0 : step init0 = some s1 := by
        have hs := step_ADDI init0 .x10 .x11 0#12 hc0
        simpa [init0, s1, initPubSecState, MachineState.getReg] using hs
      have hobs0 : stepWithObs init0 = some (s1, { pc := CODE_BASE, memAddr := none, cost := { alu := 1 } }) :=
        stepWithObs_of_encode hc0 trivial hst0
      have hs1c : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by simpa [s1] using hc1
      have hs1x1 : s1.getReg .x1 = HALT_ADDR := by
        simp [s1, init0, initPubSecState, MachineState.getReg, MachineState.setReg]
      have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hs1x1]; decide
      have hst1 : step s1 = some s2 := by
        have hs := step_JALR s1 .x0 .x1 0#12 hs1c halign
        have hpc8 : s1.pc + 4#64 = CODE_BASE + 8#64 := by
          change (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64; decide
        have htg : (s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
          rw [hs1x1]; decide
        rw [hpc8, htg] at hs
        exact hs
      have hobs1 : stepWithObs s1 = some (s2, { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }) :=
        stepWithObs_of_encode hs1c trivial hst1
      have hobs2 : stepWithObs s2 = none := by
        have hnone : loadWords CODE_BASE ctConstTimeProg HALT_ADDR = none := by
          unfold loadWords; decide
        have hs2c : s2.code s2.pc = none := by
          simpa [s2, s1, init0, initPubSecState] using hnone
        unfold stepWithObs step
        rw [hs2c]
      exact ⟨stepNWithObs_cons hobs0 (stepNWithObs_cons hobs1 rfl), hobs0, hobs1, hobs2⟩
    refine ⟨fun inp => ⟨2, _, _, (hrun2 inp.1 inp.2).1, rfl⟩, ?_⟩
    have huniq : ∀ (pub sec : U64) (steps : Nat) (s' : MachineState) (tr : List ObsEvent),
        stepNWithObs steps { initPubSecState ctConstTimeProg (pub, sec) with entropyTape := hwEnt, seedOpstTape := hwOpst } =
          some (s', tr) →
        s'.pc = HALT_ADDR →
        s'.getReg .x10 = pub ∧
        tr = [{ pc := CODE_BASE, memAddr := none, cost := { alu := 1 } },
              { pc := CODE_BASE + 4#64, memAddr := none, cost := { branch := 1 } }] ∧
        s'.cost = { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
      intro pub sec steps s' tr hr hh
      obtain ⟨h2, ho0, ho1, ho2⟩ := hrun2 pub sec
      match steps with
      | 0 =>
        simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        have hpc : CODE_BASE = HALT_ADDR := hh
        exact absurd hpc (by decide)
      | 1 =>
        unfold stepNWithObs at hr; rw [ho0] at hr
        simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, _⟩ := hr
        have hpc : CODE_BASE + 4#64 = HALT_ADDR := hh
        exact absurd hpc (by decide)
      | 2 =>
        rw [h2, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨?_, rfl, rfl⟩
        simp [initPubSecState, MachineState.getReg, MachineState.setReg]
      | k + 3 =>
        unfold stepNWithObs at hr; rw [ho0] at hr; dsimp only at hr
        unfold stepNWithObs at hr; rw [ho1] at hr; dsimp only at hr
        unfold stepNWithObs at hr; rw [ho2] at hr; cases hr
    refine ⟨fun in1 in2 _ => ?_, fun in1 in2 out1 out2 hpub ho1 ho2 => ?_⟩
    · constructor
      · intro _
        obtain ⟨h2, _, _, _⟩ := hrun2 in2.1 in2.2
        exact ⟨⟨_, _, _⟩, 2, _, h2, rfl, rfl, rfl⟩
      · intro _
        obtain ⟨h2, _, _, _⟩ := hrun2 in1.1 in1.2
        exact ⟨⟨_, _, _⟩, 2, _, h2, rfl, rfl, rfl⟩
    · obtain ⟨k1, s1, hr1, hh1, hout1, hc1⟩ := ho1
      obtain ⟨k2, s2, hr2, hh2, hout2, hc2⟩ := ho2
      obtain ⟨hx1, ht1, hco1⟩ := huniq in1.1 in1.2 k1 s1 out1.trace hr1 hh1
      obtain ⟨hx2, ht2, hco2⟩ := huniq in2.1 in2.2 k2 s2 out2.trace hr2 hh2
      exact ⟨by rw [hout1, hout2]; dsimp only; rw [hx1, hx2, hpub], ht1.trans ht2.symm,
             by rw [hc1, hc2, hco1, hco2]⟩

/-- Adversarial constant-time rejection: `leakyBranchProg` CANNOT satisfy
    `TotalCorrectConstantTime` for any spec or cost bound. -/
theorem leakyBranchProg_fails_totalCorrectConstantTime
    (spec : WrelaSpec) (bound : CostBound) :
    ¬ TotalCorrectConstantTime spec leakyBranchProg bound
        (fun inp hwEnt hwOpst =>
          { initPubSecState leakyBranchProg inp with entropyTape := hwEnt, seedOpstTape := hwOpst })
        (fun (a b : U64 × U64) => a.1 = b.1)
        (fun _ => ())
        (fun s => s.getReg .x10) := by
  intro htc
  have hstrict := (totalCorrectConstantTime_strict_iff spec leakyBranchProg bound
    (fun inp hwEnt hwOpst =>
      { initPubSecState leakyBranchProg inp with entropyTape := hwEnt, seedOpstTape := hwOpst })
    (fun (a b : U64 × U64) => a.1 = b.1)
    (fun s => s.getReg .x10)).mp htc
  exact leakyBranchProg_not_constantTimeNI (hstrict.2.2 (fun _ => 0#64) (fun _ => .es16)).2

/-! ============================================================================
    Section 5: `TotalCorrectRandomized` (Core #7: Entropy-Tape RV64IM Execution)
    ============================================================================ -/

/-- Initial RV64IM machine state for a randomized pure specification executing inside `frame`
    with `entropyWords` words from `tape` mapped at `frame.entropyBase` (`x17 = entropyBase`,
    `x18 = entropyWords`), `ramEnd := frame.ramEnd` (`EXT_RAM_END = 0x40030000` for v3 frames!),
    and explicit Zkr hardware entropy tapes, preserving v2 pure input arguments `x10..x16` verbatim. -/
def initRandomizedState (frame : ExtFrame) (words : List InstWord) (inp : PureInput)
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
theorem initRandomizedState_cost (frame : ExtFrame) (words : List InstWord) (inp : PureInput)
    (tape : EntropyTape) (entropyWords : Nat)
    (hwEntropyTape : Nat → Word := fun _ => 0#64)
    (hwSeedOpstTape : Nat → SeedOpst := fun _ => .es16) :
    (initRandomizedState frame words inp tape entropyWords hwEntropyTape hwSeedOpstTape).cost = CostVec.zero := rfl

@[simp]
theorem initRandomizedState_x17 (frame : ExtFrame) (words : List InstWord) (inp : PureInput)
    (tape : EntropyTape) (entropyWords : Nat)
    (hwEntropyTape : Nat → Word := fun _ => 0#64)
    (hwSeedOpstTape : Nat → SeedOpst := fun _ => .es16) :
    (initRandomizedState frame words inp tape entropyWords hwEntropyTape hwSeedOpstTape).getReg .x17 = frame.entropyBase := rfl

/-- Unified constitutional obligation linking entropy-tape RV64IM execution to
    exact-rational `ExpectedStepsBound` and `FinDist EntropyTape` while guaranteeing
    worst-case termination (`worstBound`), total multi-array input bounds, and functional
    postcondition soundness for every tape and every Zkr hardware entropy tape! -/
def TotalCorrectRandomized
    (frame : ExtFrame)
    (d : PureSpecDef)
    (words : List InstWord)
    (worstBound : CostBound)
    (tapeDist : FinDist EntropyTape)
    (entropyWords : Nat)
    (stepsOf : PureInput → EntropyTape → Nat)
    (expectedBound : PureInput → NNRat) : Prop :=
  worstBound.valid ∧
  words.length ≤ frame.maxCodeWords ∧
  entropyWords ≤ MAX_EXT_ENTROPY_WORDS ∧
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
    {frame : ExtFrame} {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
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
    {frame : ExtFrame} {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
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
    {frame : ExtFrame} {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
    {tapeDist : FinDist EntropyTape} {entropyWords : Nat}
    {stepsOf : PureInput → EntropyTape → Nat} {expectedBound : PureInput → NNRat}
    (hval : worstBound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hentLe : entropyWords ≤ MAX_EXT_ENTROPY_WORDS)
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
    on `initRandomizedState extendedFrame` with `x17 = ENTROPY_BASE = 0x4001_4000#64`
    (`extendedFrame.ramEnd = EXT_RAM_END = 0x4003_0000#64`), succeeds WITHOUT trapping,
    halts cleanly at `EXT_HALT_ADDR`, and returns `s'.getReg .x10 = tape 0` for ALL
    `inp`, `tape`, and Zkr hardware entropy tapes `(hwEnt, hwOpst)`! -/
theorem specBridge_entropy_base_load_succeeds
    (inp : PureInput) (tape : EntropyTape)
    (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst) :
    let prog : List InstWord :=
      [ encode (.LD .x10 .x17 0#12)
      , encode (.JALR .x0 .x1 0#12) ]
    ∃ s',
      stepN 2 (initRandomizedState extendedFrame prog inp tape 1 hwEnt hwOpst) = some s' ∧
      s'.pc = EXT_HALT_ADDR ∧
      s'.getReg .x10 = tape 0 := by
  intro prog
  let s0 := initRandomizedState extendedFrame prog inp tape 1 hwEnt hwOpst
  have hpc0 : s0.pc = EXT_CODE_BASE := rfl
  have hc0 : s0.code EXT_CODE_BASE = some (encode (.LD .x10 .x17 0#12)) := by
    simpa [s0, initRandomizedState, initPureStateAtFrame, extendedFrame, extendedBaseFrame,
           prog] using loadWords_at EXT_CODE_BASE prog 0 (by decide)
  have hc1 : s0.code (EXT_CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [s0, initRandomizedState, initPureStateAtFrame, extendedFrame, extendedBaseFrame,
           prog] using loadWords_at EXT_CODE_BASE prog 1 (by decide)
  have hx17 : s0.getReg .x17 = ENTROPY_BASE := rfl
  have hram0 : s0.ramEnd = EXT_RAM_END := rfl
  have hse0 : ENTROPY_BASE + BitVec.signExtend 64 0#12 = ENTROPY_BASE := by decide
  have haddr : isValidAlignedAddrIn s0.ramEnd (s0.getReg .x17 + BitVec.signExtend 64 0#12) 8 = true := by
    rw [hram0, hx17, hse0]
    decide
  have hst0 := step_LD_in s0 .x10 .x17 0#12 (by rw [hpc0]; exact hc0) haddr
  let s1 := ((s0.setReg .x10 (readDword s0.mem (s0.getReg .x17 + BitVec.signExtend 64 0#12))).setPC
    (s0.pc + 4#64)).addCost { mem := 1 }
  have hs1pc : s1.pc = EXT_CODE_BASE + 4#64 := rfl
  have hs1x1 : s1.getReg .x1 = EXT_HALT_ADDR := by
    simp [s1, s0, initRandomizedState, initPureStateAtFrame, extendedFrame, extendedBaseFrame,
          initPureRegsAt, MachineState.getReg, MachineState.setReg]
  have hst1 := step_JALR s1 .x0 .x1 0#12 (by rw [hs1pc]; exact hc1) (by rw [hs1x1]; decide)
  let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC
    ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }
  have hrd : readDword s0.mem ENTROPY_BASE = tape 0 := by
    have h0 := readDword_writeEntropyWords_same ENTROPY_BASE tape 1 0
      (initPureStateAtFrame extendedBaseFrame prog inp hwEnt hwOpst).mem
      (by decide) (by decide)
    simpa [s0, initRandomizedState, extendedFrame] using h0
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
    `{ standardExtFrame with entropyBase := entropyBase, ramEnd := RAM_END }` directly into BOTH
    the behavioral `Lift.entropyObligation` (in `TotalCorrectLifted`) AND the deploy-only
    `Lift.entropyBudgetObligation` (in `WithinBudgetLifted`) over real per-tape RV64IM steps! -/
theorem totalCorrectRandomized_implies_lift_entropy
    {d : PureSpecDef} {words : List InstWord} {worstBound : CostBound}
    {tapeDist : FinDist EntropyTape} {entropyWords : Nat} {entropyBase : Word}
    {stepsOf : PureInput → EntropyTape → Nat} {eb : NNRat}
    (hdisj : entropyBaseDisjoint entropyBase entropyWords)
    (htc : TotalCorrectRandomized
      { standardExtFrame with entropyBase := entropyBase, ramEnd := RAM_END }
      d words worstBound tapeDist entropyWords stepsOf (fun _ => eb)) :
    let dom : EntropyDomainSpec :=
      { tapeDist := tapeDist, entropyWords := entropyWords, entropyBase := entropyBase }
    let deploy : DeployBudget := { expectedBound := some eb }
    entropyObligation (.pure d) (some dom) words worstBound ∧
    entropyBudgetObligation (.pure d) (some dom) deploy words worstBound := by
  obtain ⟨hval, hlen, hentLe, htotArr, hexp, hrun⟩ := htc
  have hmemEq : ∀ inp tape hwEnt hwOpst,
      initEntropyPureState entropyBase words inp tape entropyWords hwEnt hwOpst =
      initRandomizedState { standardExtFrame with entropyBase := entropyBase, ramEnd := RAM_END }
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
    (frame : ExtFrame)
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
      stepN steps (initExtMachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64 hwEnt hwOpst) =
        some s' ∧
      s'.pc = frame.base.haltAddr ∧
      s'.cost.le (bound.eval (machineStateLen d)) ∧
      readOutWordsAt frame.base.outBase s'.mem (machineStateLen d) = stepFn st

/-- Helper lifting any seed-free default-tape self-stabilization proof to universal Zkr
    entropy quantification in `TotalCorrectSelfStab` via `stepN_independent_of_entropy`. -/
theorem totalCorrectSelfStab_of_noSeed
    {frame : ExtFrame} {d : MachineSpecDef} {K : Nat} {recoverCmd : Word}
    {stepFn : List Word → List Word} {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlenW : words.length ≤ frame.maxCodeWords)
    (hstab : SelfStabilizing K (fun st => st.length = machineStateLen d → machineDomain d st) stepFn)
    (hlen : ∀ st : List Word, st.length = machineStateLen d → (stepFn st).length = machineStateLen d)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ st : List Word,
      st.length = machineStateLen d →
      ∃ steps s',
        stepN steps (initExtMachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64) =
          some s' ∧
        s'.pc = frame.base.haltAddr ∧
        s'.cost.le (bound.eval (machineStateLen d)) ∧
        readOutWordsAt frame.base.outBase s'.mem (machineStateLen d) = stepFn st) :
    TotalCorrectSelfStab frame d K recoverCmd stepFn words bound := by
  refine ⟨hvalid, hlenW, hstab, hlen, fun st hwEnt hwOpst hstLen => ?_⟩
  obtain ⟨steps, s', hrun, hpc, hcost, hout⟩ := hdef st hstLen
  have hcode : CodeNoSeed (initExtMachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64).code :=
    codeNoSeed_loadWords frame.base.codeBase words hnoSeed
  obtain ⟨s2', hrun2, _, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun hwEnt hwOpst
  exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost, by rw [hmem]; exact hout⟩

/-- Inductive `n`-round RV64IM recovery execution trace accumulating total instruction steps
    across sequential calls to `recoverCmd` under arbitrary Zkr hardware entropy tapes. -/
inductive Rv64RecoverTrace (frame : ExtFrame) (d : MachineSpecDef)
    (recoverCmd : Word) (words : List InstWord)
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    Nat → List Word → List Word → Nat → Prop where
  | zero (st : List Word) :
      Rv64RecoverTrace frame d recoverCmd words hwEnt hwOpst 0 st st 0
  | succ {n totalPrev stepCur : Nat} {st0 stPrev stNext : List Word} {s' : MachineState}
      (hprev : Rv64RecoverTrace frame d recoverCmd words hwEnt hwOpst n st0 stPrev totalPrev)
      (hrun : stepN stepCur
        (initExtMachineStateAtFrame frame words stPrev recoverCmd 0#64 0#64 0#64 hwEnt hwOpst) = some s')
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
    {frame : ExtFrame} {d : MachineSpecDef} {K : Nat} {recoverCmd : Word}
    {words : List InstWord} {bound : CostBound}
    (hvalid : bound.valid)
    (hlenW : words.length ≤ frame.maxCodeWords)
    (hstab : MachineSelfStabilizing K d recoverCmd)
    (hdet : machineIsDet d = true)
    (himpl : ∀ (st : List Word) (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      st.length = machineStateLen d →
      ∃ steps s',
        stepN steps (initExtMachineStateAtFrame frame words st recoverCmd 0#64 0#64 0#64 hwEnt hwOpst) =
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
    {frame : ExtFrame} {d : MachineSpecDef} {K : Nat} {recoverCmd : Word}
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
    Section 7: Signed 64-Bit RV64M Bridge (`I64.sdiv` / `I64.srem` ↔ `Rv64`)
    ============================================================================ -/

/-- For every nonzero divisor `b ≠ 0#64`, `I64.sdiv` agrees bit-for-bit with RV64M `DIV`
    (`WrelaCore.Isa.Rv64.rvDiv64`). -/
theorem _root_.WrelaCore.Core.DataAndStreams.I64.sdiv_eq_rvDiv64_of_ne_zero
    (a b : I64) (hb : b ≠ 0#64) :
    I64.sdiv a b = WrelaCore.Isa.Rv64.rvDiv64 a b := by
  unfold I64.sdiv WrelaCore.Isa.Rv64.rvDiv64
  have hbeq : (b == 0#64) = false := beq_false_of_ne hb
  simp [hbeq]

/-- Exact bit-for-bit equality between `I64.srem` and RV64M `REM` (`WrelaCore.Isa.Rv64.rvRem64`). -/
theorem _root_.WrelaCore.Core.DataAndStreams.I64.srem_eq_rvRem64 (a b : I64) :
    I64.srem a b = WrelaCore.Isa.Rv64.rvRem64 a b := rfl

/-- Complete RV64M exactness bridge for `I64.sdiv` combining `I64.sdiv_exact` with
    `WrelaCore.Isa.Rv64.rvDiv64` agreement on all nonzero divisors. -/
theorem _root_.WrelaCore.Core.DataAndStreams.I64.sdiv_rv64_exact (a b : I64) :
    (b = 0#64 → I64.sdiv a b = 0#64 ∧ I64.toSignedInt (I64.sdiv a b) = 0) ∧
    (b ≠ 0#64 → I64.sdiv a b = WrelaCore.Isa.Rv64.rvDiv64 a b) ∧
    (a = 0x8000000000000000#64 → b = 0xffffffffffffffff#64 →
      I64.sdiv a b = 0x8000000000000000#64 ∧ I64.toSignedInt (I64.sdiv a b) = I64.MIN_INT) ∧
    (b ≠ 0#64 → ¬ (a = 0x8000000000000000#64 ∧ b = 0xffffffffffffffff#64) →
      I64.toSignedInt (I64.sdiv a b) = Int.tdiv (I64.toSignedInt a) (I64.toSignedInt b)) :=
  let h := I64.sdiv_exact a b
  ⟨h.1, I64.sdiv_eq_rvDiv64_of_ne_zero a b, h.2.1, h.2.2⟩

/-! ============================================================================
    Section 8: Unified Base → Extended Constitutional Embedding (`base_embed_into_lifted_bridge`)
    ============================================================================ -/

/-- Helper extracting `words.length ≤ MAX_CODE_WORDS` from any v2 `TotalCorrect` receipt. -/
theorem totalCorrect_code_len_le_base {spec : WrelaSpec} {words : List InstWord} {bound : CostBound}
    (htc : TotalCorrect spec words bound) :
    words.length ≤ MAX_CODE_WORDS := by
  cases spec with
  | pure _    => exact htc.2.1
  | machine _ => exact htc.2.1
  | compose _ => exact htc.2.1

/-- Unified v2 → v3+v4 Constitutional Bridge embedding theorem:
    ANY v2 `TotalCorrect spec words bound` proof lifts cleanly into
    `WrelaCore.Constitution.Lift.TotalCorrectLifted (liftBaseSpec spec) words bound`
    with ZERO re-proving of the binary, while simultaneously preserving
    `standardExtFrame` ABI compatibility and `words.length ≤ MAX_EXT_CODE_WORDS`. -/
theorem base_embed_into_lifted_bridge
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (htc : TotalCorrect spec words bound) :
    TotalCorrectLifted (liftBaseSpec spec) words bound ∧
    TotalCorrectAtFrame standardExtFrame.base spec words bound ∧
    words.length ≤ MAX_EXT_CODE_WORDS := by
  have hlenV2 : words.length ≤ MAX_CODE_WORDS := totalCorrect_code_len_le_base htc
  have hlenV3 : words.length ≤ MAX_EXT_CODE_WORDS :=
    Nat.le_trans hlenV2 base_constants_preserved.2.2.1
  exact ⟨totalCorrect_lift spec words bound htc, htc, hlenV3⟩

/-- Direct projection yielding `TotalCorrectLifted (liftBaseSpec spec) words bound`
    from any v2 `TotalCorrect spec words bound` proof. -/
theorem base_embed_into_totalCorrectLifted
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (htc : TotalCorrect spec words bound) :
    TotalCorrectLifted (liftBaseSpec spec) words bound :=
  (base_embed_into_lifted_bridge spec words bound htc).1

/-- Conservative deploy-budget bridge: any v2 `WithinBudget spec bound` lifts cleanly into
    `WithinBudgetLifted (liftBaseSpec spec) {} words bound` (default empty deploy overrides). -/
theorem base_embed_into_lifted_withinBudget
    (spec : WrelaSpec) (words : List InstWord) (bound : CostBound)
    (hwb : WithinBudget spec bound) :
    WithinBudgetLifted (liftBaseSpec spec) {} words bound :=
  withinBudget_lift spec words bound hwb

end WrelaCore.Constitution.SpecBridge

namespace WrelaCore.Core.HyperProbReflect

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution

/-- **Strengthened Semantic Reflection Link (`MetaLinksInner`):**
    Binds the meta-binary `metaBin`'s VERIFIED execution on `innerWs` across ALL Zkr
    hardware entropy tapes `(hwEnt, hwOpst)` DIRECTLY to `innerBin`
    (`encodeInstWordsToU64 innerBin`) for `.pure`, `.machine`, and `.compose` meta-specs —
    eliminating raw wire-substring containment AND unexecuted existential witnesses! -/
def MetaLinksInner (metaBin innerBin : List (BitVec 32)) (innerWs : List U64)
    (metaSpec : WrelaSpec) : Prop :=
  1 ≤ innerWs.length ∧ innerWs.length ≤ MAX_ARRAY_LEN ∧
  1 ≤ innerBin.length ∧ innerBin.length ≤ MAX_CODE_WORDS ∧
  match metaSpec with
  | .pure d =>
    pureDomain d { arrays := [innerWs], scalars := [] } ∧
    ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
      ∃ steps s',
        stepN steps (initPureState metaBin { arrays := [innerWs], scalars := [] } hwEnt hwOpst) = some s' ∧
        s'.pc = HALT_ADDR ∧
        let outWords :=
          if d.outIsArray then readOutWordsAt standardFrame.outBase s'.mem d.outWords
          else [s'.getReg .x10]
        denotePureValid d { arrays := [innerWs], scalars := [] } outWords ∧
        outWords = encodeInstWordsToU64 innerBin
  | .machine d =>
    machineDomain d innerWs ∧
    ∃ cmd a0 a1 a2,
      ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
        ∃ steps s',
          stepN steps (initMachineState metaBin innerWs cmd a0 a1 a2 hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          (s'.getReg .x12).toNat ≤ d.maxEffects ∧
          let out : MachineOutput :=
            { status    := s'.getReg .x10
              reply     := s'.getReg .x11
              postState := readOutWordsAt standardFrame.outBase s'.mem (machineStateLen d)
              effects   := readEffectsAt standardFrame.effectBase s'.mem (s'.getReg .x12).toNat }
          denoteMachineValid d innerWs cmd a0 a1 a2 out ∧
          out.postState = encodeInstWordsToU64 innerBin
  | .compose d =>
    composeDomain d innerWs ∧
    ∃ cmd a0 a1 a2,
      ∀ (hwEnt : Nat → Word) (hwOpst : Nat → SeedOpst),
        ∃ steps s',
          stepN steps (initMachineState metaBin innerWs cmd a0 a1 a2 hwEnt hwOpst) = some s' ∧
          s'.pc = HALT_ADDR ∧
          (s'.getReg .x12).toNat ≤ d.maxEffects ∧
          let out : MachineOutput :=
            { status    := s'.getReg .x10
              reply     := s'.getReg .x11
              postState := readOutWordsAt standardFrame.outBase s'.mem (composeStateLen d)
              effects   := readEffectsAt standardFrame.effectBase s'.mem (s'.getReg .x12).toNat }
          denoteComposeValid d innerWs cmd a0 a1 a2 out ∧
          out.postState = encodeInstWordsToU64 innerBin

/-- Injectivity of verified reflection output binding: any two inner binaries bound to the
    same verified meta-output words MUST be bit-for-bit identical! -/
theorem metaLinksInner_determines_innerBin {outWords : List U64} {b1 b2 : List (BitVec 32)}
    (h1 : outWords = encodeInstWordsToU64 b1) (h2 : outWords = encodeInstWordsToU64 b2) :
    b1 = b2 :=
  encodeInstWordsToU64_injective (h1.symm.trans h2)

/-- Stratified satisfaction relation with mandatory `NonVacuous spec` and strengthened
    `MetaLinksInner bin innerBin inner.wireWords spec` binding `bin`'s verified output words
    directly to `innerBin`! -/
def stratifiedSatisfies (lvl : StratLevel) : QuotedSpec lvl → List (BitVec 32) → Prop
  | .base ws, bin =>
    ∃ spec cb,
      decodeSpecWire ws = some spec ∧
      TotalCorrect spec bin cb ∧
      WithinBudget spec cb ∧
      NonVacuous spec
  | .metaSpec ws inner _, bin =>
    ∃ spec cb innerBin,
      decodeSpecWire ws = some spec ∧
      TotalCorrect spec bin cb ∧
      WithinBudget spec cb ∧
      NonVacuous spec ∧
      stratifiedSatisfies _ inner innerBin ∧
      MetaLinksInner bin innerBin inner.wireWords spec

/-- A level-0 quoted spec is satisfied iff its decoded canonical `WrelaSpec` is non-vacuous
    and satisfied within budget. -/
theorem stratifiedSatisfies_base_iff (ws : List U64) (bin : List (BitVec 32)) :
    stratifiedSatisfies 0 (.base ws) bin ↔
      ∃ spec cb, decodeSpecWire ws = some spec ∧ TotalCorrect spec bin cb ∧
        WithinBudget spec cb ∧ NonVacuous spec :=
  Iff.rfl

/-- Lifting a satisfied level-`lvl'` spec together with a linked, non-vacuous meta-spec to
    strictly higher level `lvl` (`lvl' < lvl`). -/
theorem stratifiedSatisfies_meta_intro {lvl lvl' : StratLevel} (hlt : lvl' < lvl)
    (ws : List U64) (inner : QuotedSpec lvl')
    (bin innerBin : List (BitVec 32))
    (hmeta : ∃ spec cb,
      decodeSpecWire ws = some spec ∧ TotalCorrect spec bin cb ∧
      WithinBudget spec cb ∧ NonVacuous spec ∧ MetaLinksInner bin innerBin inner.wireWords spec)
    (hinner : stratifiedSatisfies lvl' inner innerBin) :
    stratifiedSatisfies lvl (.metaSpec ws inner hlt) bin := by
  obtain ⟨spec, cb, hdec, htc, hwb, hnv, hlink⟩ := hmeta
  exact ⟨spec, cb, innerBin, hdec, htc, hwb, hnv, hinner, hlink⟩

/-- Reflection execution soundness: whenever a pure meta-spec satisfies `stratifiedSatisfies`,
    the meta-binary `bin` provably executes on `inner.wireWords` for EVERY Zkr hardware entropy
    tape `(hwEnt, hwOpst)`, halts at `HALT_ADDR`, and its verified output words equal
    `encodeInstWordsToU64 innerBin` for a valid `innerBin` satisfying `inner`! -/
theorem stratifiedSatisfies_pure_meta_runs_on_inner {lvl lvl' : StratLevel} {hlt : lvl' < lvl}
    {ws : List U64} {inner : QuotedSpec lvl'} {bin : List (BitVec 32)} {d : PureSpecDef}
    (hsat : stratifiedSatisfies lvl (.metaSpec ws inner hlt) bin)
    (hdec : decodeSpecWire ws = some (.pure d))
    (hwEnt : Nat → Word := fun _ => 0#64)
    (hwOpst : Nat → SeedOpst := fun _ => .es16) :
    ∃ (cb : CostBound) (innerBin : List (BitVec 32)) (steps : Nat) (s' : MachineState),
      stratifiedSatisfies lvl' inner innerBin ∧
      stepN steps (initPureState bin { arrays := [inner.wireWords], scalars := [] } hwEnt hwOpst) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (cb.eval inner.wireWords.length) ∧
      (let outWords :=
        if d.outIsArray then readOutWordsAt standardFrame.outBase s'.mem d.outWords
        else [s'.getReg .x10]
       denotePureValid d { arrays := [inner.wireWords], scalars := [] } outWords ∧
       outWords = encodeInstWordsToU64 innerBin) := by
  obtain ⟨spec, cb, innerBin, hdec', htc, _, _, hinner, hlink⟩ := hsat
  rw [hdec, Option.some.injEq] at hdec'
  subst hdec'
  obtain ⟨⟨_, _, hrunEnt⟩, hbinLen, _⟩ := htc
  obtain ⟨_, _, _, _, hdom, hlinkEnt⟩ := hlink
  obtain ⟨steps0, s0, hstep0, hhalt0, hval0, hout0⟩ := hlinkEnt hwEnt hwOpst
  obtain ⟨steps1, s1, hstep1, hhalt1, hcost1, _⟩ := hrunEnt { arrays := [inner.wireWords], scalars := [] } hwEnt hwOpst hdom
  change stepN steps1 (initPureState bin { arrays := [inner.wireWords], scalars := [] } hwEnt hwOpst) = some s1 at hstep1
  have hnoCode : ∀ (st : MachineState),
      st.code = loadWords CODE_BASE bin → st.pc = HALT_ADDR → step st = none := by
    intro st hcode hpc
    unfold step; rw [hcode, hpc]
    have hnone : loadWords CODE_BASE bin HALT_ADDR = none := by
      unfold loadWords
      have hoff : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
      rw [hoff]
      simp only [show (4096 % 4 == 0) = true by decide, ↓reduceIte]
      dsimp [standardFrame, MAX_CODE_WORDS] at hbinLen
      exact List.getElem?_eq_none (by omega)
    simp [hnone]
  have hsEq : s0 = s1 := by
    by_cases hle : steps0 ≤ steps1
    · obtain ⟨k, hk⟩ : ∃ k, steps1 = steps0 + k := ⟨steps1 - steps0, by omega⟩
      rw [hk, stepN_add, hstep0] at hstep1
      simp only [Option.bind_some] at hstep1
      cases k with
      | zero => simp only [stepN_zero, Option.some.injEq] at hstep1; exact hstep1
      | succ k' => unfold stepN at hstep1; rw [hnoCode s0 (stepN_code hstep0) hhalt0] at hstep1; cases hstep1
    · obtain ⟨k, hk⟩ : ∃ k, steps0 = steps1 + k := ⟨steps0 - steps1, by omega⟩
      rw [hk, stepN_add, hstep1] at hstep0
      simp only [Option.bind_some] at hstep0
      cases k with
      | zero => simp only [stepN_zero, Option.some.injEq] at hstep0; exact hstep0.symm
      | succ k' => unfold stepN at hstep0; rw [hnoCode s1 (stepN_code hstep1) hhalt1] at hstep0; cases hstep0
  subst hsEq
  exact ⟨cb, innerBin, steps0, s0, hinner, hstep0, hhalt0, hcost1, hval0, hout0⟩

/-- Connecting Stage-2 `CheckerSound` to level-0 `stratifiedSatisfies` (preserving `NonVacuous spec`):
    whenever a verified RV64IM checker accepts a valid payload `(spec, candWords, candBound)`
    whose prefix wire bytes `specWire` decode to `spec`, `candWords` satisfies `QuotedSpec.base specWire`. -/
theorem checkerSound_certifies_base_quoted
    {checkerWords : List InstWord} {checkerBound : CostBound}
    {payload specWire : List U64} {spec : WrelaSpec}
    {candWords : List InstWord} {candBound : CostBound}
    {steps : Nat} {s' : MachineState}
    (hsound : CheckerSound checkerWords checkerBound)
    (hlen1 : 1 ≤ payload.length)
    (hlen2 : payload.length ≤ MAX_ARRAY_LEN)
    (hrun : stepN steps (initPureState checkerWords { arrays := [payload], scalars := [] }) = some s')
    (hhalt : s'.pc = HALT_ADDR)
    (hacc : s'.getReg .x10 = 0#64)
    (hdecIn : decodeCheckerInputWire payload = some (spec, candWords, candBound))
    (hdecSpec : decodeSpecWire specWire = some spec) :
    stratifiedSatisfies 0 (.base specWire) candWords := by
  obtain ⟨_, hlen, hall, _, _⟩ := hsound
  obtain ⟨steps', s'', hrun', hhalt', _, hok⟩ := hall payload hlen1 hlen2
  have hnoCode : ∀ (st : MachineState),
      st.code = loadWords CODE_BASE checkerWords →
      st.pc = HALT_ADDR →
      step st = none := by
    intro st hcode hpc
    unfold step
    rw [hcode, hpc]
    have hnone : loadWords CODE_BASE checkerWords HALT_ADDR = none := by
      unfold loadWords
      have hoff : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
      rw [hoff]
      simp only [show (4096 % 4 == 0) = true by decide, ↓reduceIte]
      unfold MAX_CODE_WORDS at hlen
      exact List.getElem?_eq_none (by omega)
    simp [hnone]
  have heqState : s'' = s' := by
    by_cases hle : steps ≤ steps'
    · obtain ⟨k, hk⟩ : ∃ k, steps' = steps + k := ⟨steps' - steps, by omega⟩
      rw [hk, stepN_add, hrun] at hrun'
      simp only [Option.bind_some] at hrun'
      cases k with
      | zero =>
        simp only [stepN_zero, Option.some.injEq] at hrun'
        exact hrun'.symm
      | succ k' =>
        unfold stepN at hrun'
        rw [hnoCode s' (stepN_code hrun) hhalt] at hrun'
        cases hrun'
    · obtain ⟨k, hk⟩ : ∃ k, steps = steps' + k := ⟨steps - steps', by omega⟩
      rw [hk, stepN_add, hrun'] at hrun
      simp only [Option.bind_some] at hrun
      cases k with
      | zero =>
        simp only [stepN_zero, Option.some.injEq] at hrun
        exact hrun
      | succ k' =>
        unfold stepN at hrun
        rw [hnoCode s'' (stepN_code hrun') hhalt'] at hrun
        cases hrun
  subst heqState
  obtain ⟨spec', cw', cb', hdec', htc, hwb, hnv⟩ := hok hacc
  rw [hdecIn, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hdec'
  obtain ⟨rfl, rfl, rfl⟩ := hdec'
  exact ⟨spec, candBound, hdecSpec, htc, hwb, hnv⟩

end WrelaCore.Core.HyperProbReflect

namespace WrelaCore.Constitution.SpecBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.Lift
open WrelaCore.Core.HyperProbReflect

/-- Stratified Core #8 bridge: any v2 `TotalCorrect` + `WithinBudget` + `NonVacuous` binary
    whose canonical wire bytes `specWire` decode to `spec` immediately lifts to BOTH
    `TotalCorrectLifted` AND level-0 stratified satisfaction (`stratifiedSatisfies 0 (.base specWire) words`). -/
theorem base_embed_into_lifted_and_stratified
    (spec : WrelaSpec) (specWire : List U64) (words : List InstWord) (bound : CostBound)
    (hdec : decodeSpecWire specWire = some spec)
    (htc : TotalCorrect spec words bound)
    (hwb : WithinBudget spec bound)
    (hnv : NonVacuous spec) :
    TotalCorrectLifted (liftBaseSpec spec) words bound ∧
    stratifiedSatisfies 0 (.base specWire) words :=
  ⟨base_embed_into_totalCorrectLifted spec words bound htc,
   ⟨spec, bound, hdec, htc, hwb, hnv⟩⟩

end WrelaCore.Constitution.SpecBridge
