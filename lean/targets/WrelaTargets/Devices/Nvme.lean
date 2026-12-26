/-
  WrelaTargets.Devices.Nvme: Formal NVMe host-controller MMIO specification over
  `WrelaCore.Isa.Rv64` byte-addressable RAM with:
  - Submission Queue / Completion Queue with real `capacity` bounds and
    MMIO Doorbell gating (`sq.head < doorbell.sqTailDoorbell`),
  - Non-FIFO controller command selection,
  - Fixed `SECTOR_BYTES` (512B) DMA transfer validation returning standard
    non-zero NVMe error status codes on short reads / out-of-range DMA,
  - Pairwise spatially disjoint `ValidDmaRegions` and active-slot `NoDup`
    directly inside `LinearDmaSafe` (no ad-hoc `hunique` guard on reap),
  - Unrestricted hardware `RawNvmeStep` with byte-accurate in-flight DMA
    overlap detection (`dmaRaceOccurred`) and confinement/refinement proof
    (`linear_discipline_prevents_raw_dma_race`),
  - Universal (`∀`) post-flush power-loss durability
    (`nvme_universal_flush_durability`),
  - Concrete non-vacuous model and adversarial counterexample witnesses.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import WrelaCore.Isa.Rv64

namespace WrelaTargets.Devices.Nvme

open WrelaCore.Isa.Rv64

/-! ## Section 1: NVMe MMIO Register Map, Sector Geometry & Spatial Disjointness -/

/-- Logical Block Address (LBA) identifying a durable storage sector. -/
abbrev Lba := Nat

/-- DMA buffer slot identifier managed by the host NVMe driver. -/
abbrev DmaSlotId := Nat

/-- Fixed NVMe namespace LBA sector size (512 bytes). -/
def SECTOR_BYTES : Nat := 512

/-- NVMe architectural Submission Queue Entry (64 bytes) and Completion Queue Entry (16 bytes). -/
def SQE_BYTES : Nat := 64
def CQE_BYTES : Nat := 16

/-- Dedicated host RAM rings for NVMe Submission Queue (`[0x40010000, 0x40014000)`) and
    Completion Queue (`[0x40014000, 0x40018000)`), strictly above `[RAM_BASE, RAM_END)` so
    SQ/CQ host RAM rings are disjoint from EVERY valid DMA data buffer under `ValidDmaRegions`. -/
def NVME_SQ_BASE : Word := RAM_END
def NVME_CQ_BASE : Word := RAM_END + 0x4000#64

/-- Standard NVMe Completion Queue Status Field values (Generic Command Status). -/
def NVME_STATUS_SUCCESS       : BitVec 16 := 0x0000#16
def NVME_STATUS_INVALID_FIELD : BitVec 16 := 0x0002#16
def NVME_STATUS_DATA_XFER_ERR : BitVec 16 := 0x0004#16

/-- NVMe PCIe BAR0 MMIO base address (disjoint from `[RAM_BASE, RAM_END)`). -/
def NVME_MMIO_BASE : Word := 0x10004000#64

/-- NVMe Controller Capabilities (`CAP`), Configuration (`CC`), and Status (`CSTS`) registers. -/
def NVME_REG_CAP   : Word := NVME_MMIO_BASE + 0x0000#64
def NVME_REG_CC    : Word := NVME_MMIO_BASE + 0x0014#64
def NVME_REG_CSTS  : Word := NVME_MMIO_BASE + 0x001c#64

/-- NVMe Submission Queue `qid` Tail Doorbell (`SQyTDBL`) MMIO register address. -/
def sqTailDoorbellAddr (qid : Nat) : Word :=
  NVME_MMIO_BASE + 0x1000#64 + BitVec.ofNat 64 (8 * qid)

/-- NVMe Completion Queue `qid` Head Doorbell (`CQyHDBL`) MMIO register address. -/
def cqHeadDoorbellAddr (qid : Nat) : Word :=
  NVME_MMIO_BASE + 0x1004#64 + BitVec.ofNat 64 (8 * qid)

/-- NVMe MMIO region is strictly disjoint from RV64 host RAM `[RAM_BASE, RAM_END)`. -/
theorem nvme_mmio_disjoint_ram :
    NVME_MMIO_BASE.toNat + 0x2000 ≤ RAM_BASE.toNat := by
  decide

/-- Read a contiguous slice of `len` bytes from RV64 host RAM starting at `base`. -/
def readBytes (m : Word → BitVec 8) (base : Word) (len : Nat) : List (BitVec 8) :=
  (List.range len).map (fun k => m (base + BitVec.ofNat 64 k))

@[simp]
theorem readBytes_length (m : Word → BitVec 8) (base : Word) (len : Nat) :
    (readBytes m base len).length = len := by
  simp [readBytes]

/-- Write a contiguous list of bytes into RV64 host RAM starting at `base`. -/
def writeBytesAux (m : Word → BitVec 8) (base : Word) (offset : Nat) :
    List (BitVec 8) → (Word → BitVec 8)
  | []      => m
  | b :: bs => writeBytesAux (writeByte m (base + BitVec.ofNat 64 offset) b) base (offset + 1) bs

def writeBytes (m : Word → BitVec 8) (base : Word) (bs : List (BitVec 8)) : Word → BitVec 8 :=
  writeBytesAux m base 0 bs

private theorem writeBytesAux_outside (m : Word → BitVec 8) (base : Word) (off : Nat)
    (bs : List (BitVec 8)) (addr : Word)
    (hbound : base.toNat + off + bs.length ≤ 2 ^ 64)
    (hout : addr.toNat < base.toNat + off ∨ base.toNat + off + bs.length ≤ addr.toNat) :
    writeBytesAux m base off bs addr = m addr := by
  induction bs generalizing m off with
  | nil => rfl
  | cons b bs ih =>
    simp only [writeBytesAux]
    have hne : addr ≠ base + BitVec.ofNat 64 off := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
      have hlen : (b :: bs).length = bs.length + 1 := rfl
      omega
    have hrest : addr.toNat < base.toNat + (off + 1) ∨
        base.toNat + (off + 1) + bs.length ≤ addr.toNat := by
      have hlen : (b :: bs).length = bs.length + 1 := rfl
      omega
    rw [ih (writeByte m (base + BitVec.ofNat 64 off) b) (off + 1) (by simp at hbound; omega) hrest]
    exact writeByte_ne m (base + BitVec.ofNat 64 off) addr b hne

private theorem writeBytesAux_at (m : Word → BitVec 8) (base : Word) (off : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length)
    (hbound : base.toNat + off + bs.length ≤ 2 ^ 64) :
    writeBytesAux m base off bs (base + BitVec.ofNat 64 (off + k)) = bs[k] := by
  induction bs generalizing m off k with
  | nil => cases hk
  | cons b bs ih =>
    simp only [writeBytesAux]
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hout : (base + BitVec.ofNat 64 off).toNat < base.toNat + (off + 1) ∨
          base.toNat + (off + 1) + bs.length ≤ (base + BitVec.ofNat 64 off).toNat := by
        left
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [List.length_cons] at hbound
        omega
      rw [writeBytesAux_outside _ base (off + 1) bs _ (by simp at hbound; omega) hout]
      exact writeByte_same m (base + BitVec.ofNat 64 off) b
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have heq : off + (k' + 1) = (off + 1) + k' := by omega
      rw [heq]
      exact ih (writeByte m (base + BitVec.ofNat 64 off) b) (off + 1) k'
        (by simp at hk; omega) (by simp at hbound; omega)

/-- Reading back `bs.length` bytes written at `base` recovers `bs` bit-for-bit. -/
theorem readBytes_writeBytes_same (m : Word → BitVec 8) (base : Word) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ 2 ^ 64) :
    readBytes (writeBytes m base bs) base bs.length = bs := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro k hk1 hk2
    simp only [readBytes, List.getElem_map, List.getElem_range]
    simpa [writeBytes, Nat.zero_add] using
      writeBytesAux_at m base 0 bs k hk2 (by omega)

/-- Writing `bs` at `base` leaves any disjoint host RAM region `[base2, base2 + len2)`
    completely untouched. -/
theorem readBytes_writeBytes_disjoint (m : Word → BitVec 8)
    (base base2 : Word) (bs : List (BitVec 8)) (len2 : Nat)
    (hb1 : base.toNat + bs.length ≤ 2 ^ 64)
    (hb2 : base2.toNat + len2 ≤ 2 ^ 64)
    (hdisj : base.toNat + bs.length ≤ base2.toNat ∨ base2.toNat + len2 ≤ base.toNat) :
    readBytes (writeBytes m base bs) base2 len2 = readBytes m base2 len2 := by
  apply List.ext_getElem
  · simp [readBytes]
  · intro k hk1 _
    simp only [readBytes, List.getElem_map, List.getElem_range]
    have hk : k < len2 := by simpa [readBytes] using hk1
    apply writeBytesAux_outside m base 0 bs (base2 + BitVec.ofNat 64 k) (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- Strict byte-interval spatial disjointness between two host DMA regions
    `[r1.1, r1.1 + r1.2)` and `[r2.1, r2.1 + r2.2)`. -/
def dmaRegionsDisjoint (r1 r2 : Word × Nat) : Prop :=
  r1.1.toNat + r1.2 ≤ r2.1.toNat ∨ r2.1.toNat + r2.2 ≤ r1.1.toNat

/-- Boolean byte-range overlap check between `[b1, b1 + l1)` and `[b2, b2 + l2)`.
    Returns `true` iff there exists at least one host byte address inside BOTH
    half-open intervals. -/
def rangesOverlap (b1 : Word) (l1 : Nat) (b2 : Word) (l2 : Nat) : Bool :=
  decide (l1 > 0) && decide (l2 > 0) &&
  decide (b1.toNat < b2.toNat + l2) && decide (b2.toNat < b1.toNat + l1)

theorem rangesOverlap_eq_false_of_disjoint {r1 r2 : Word × Nat}
    (h : dmaRegionsDisjoint r1 r2) :
    rangesOverlap r1.1 r1.2 r2.1 r2.2 = false := by
  simp only [rangesOverlap, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with h1 | h2
  · right; omega
  · left; right; omega

/-- Valid fixed-sector DMA transfer check: buffer lies in `[RAM_BASE, RAM_END)`
    and has exact sector length `SECTOR_BYTES` (512 bytes). -/
def isValidDmaTransfer (addr : Word) (len : Nat) : Bool :=
  (len == SECTOR_BYTES) &&
  decide (RAM_BASE.toNat ≤ addr.toNat) &&
  decide (addr.toNat + len ≤ RAM_END.toNat)

/-- Every DMA region lies validly within RV64 host RAM `[RAM_BASE, RAM_END)`,
    **AND distinct DMA slots are strictly pairwise spatially disjoint**! -/
def ValidDmaRegions (regions : DmaSlotId → Word × Nat) : Prop :=
  (∀ slot,
    let (base, len) := regions slot
    RAM_BASE.toNat ≤ base.toNat ∧ base.toNat + len ≤ RAM_END.toNat) ∧
  (∀ s1 s2, s1 ≠ s2 → dmaRegionsDisjoint (regions s1) (regions s2))

/-- Concrete non-vacuous DMA region table allocating 64 strictly pairwise disjoint
    512-byte sector buffers inside `[RAM_BASE, RAM_END)` (slots `0..63`), with
    unallocated slots `slot ≥ 64` mapped to empty `(RAM_END, 0)`. -/
def standardDmaRegions (slot : DmaSlotId) : Word × Nat :=
  if slot < 64 then
    (RAM_BASE + BitVec.ofNat 64 (slot * SECTOR_BYTES), SECTOR_BYTES)
  else
    (RAM_END, 0)

/-- Non-vacuity proof that `standardDmaRegions` satisfies `ValidDmaRegions`
    (both RAM bounds AND strict pairwise spatial disjointness across all `Nat`!). -/
theorem standardDmaRegions_valid : ValidDmaRegions standardDmaRegions := by
  have hbase : RAM_BASE.toNat = 0x40000000 := by decide
  have hend : RAM_END.toNat = 0x40010000 := by decide
  have hsec : SECTOR_BYTES = 512 := rfl
  have hslotAddr : ∀ s : Nat, s < 64 →
      (RAM_BASE + BitVec.ofNat 64 (s * SECTOR_BYTES)).toNat = 0x40000000 + s * 512 := by
    intro s hs
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hbase, hsec]
    omega
  refine ⟨fun (slot : Nat) => ?_, fun (s1 s2 : Nat) hne => ?_⟩
  · by_cases hlt : slot < 64
    · simp only [standardDmaRegions, hlt, ↓reduceIte]
      rw [hslotAddr slot hlt]
      simp only [hbase, hend, hsec]
      omega
    · simp only [standardDmaRegions, hlt, ↓reduceIte, hbase, hend]
      omega
  · by_cases h1 : s1 < 64 <;> by_cases h2 : s2 < 64
    · simp only [dmaRegionsDisjoint, standardDmaRegions, h1, h2, ↓reduceIte]
      rw [hslotAddr s1 h1, hslotAddr s2 h2]
      simp only [hsec]
      cases Nat.lt_or_gt_of_ne hne with
      | inl hlt => left; omega
      | inr hgt => right; omega
    · left
      simp only [standardDmaRegions, h1, h2, ↓reduceIte]
      rw [hslotAddr s1 h1]
      simp only [hend, hsec]
      omega
    · right
      simp only [standardDmaRegions, h1, h2, ↓reduceIte]
      rw [hslotAddr s2 h2]
      simp only [hend, hsec]
      omega
    · left
      simp only [standardDmaRegions, h1, h2, ↓reduceIte, hend]
      omega

theorem standardDmaRegions_validTransfer {slot : DmaSlotId} (hlt : slot < 64) :
    isValidDmaTransfer (standardDmaRegions slot).1 (standardDmaRegions slot).2 = true := by
  have ⟨hram, _⟩ := standardDmaRegions_valid
  have hbounds := hram slot
  simp only [standardDmaRegions, hlt, ↓reduceIte] at hbounds ⊢
  simp only [isValidDmaTransfer, beq_self_eq_true, hbounds.1, hbounds.2, decide_true, Bool.and_self]

/-! ## Section 2: NVMe Queues, Doorbells, Commands, Active-Slot `NoDup`, and Linear DMA Tokens -/

/-- Exact NVMe NVM Command Set commands (`read`, `write`, `flush`). -/
inductive NvmeCmd where
  | read  (cid : Nat) (lba : Lba) (dmaAddr : Word) (numBytes : Nat)
  | write (cid : Nat) (lba : Lba) (dmaAddr : Word) (numBytes : Nat)
  | flush (cid : Nat)
  deriving DecidableEq, BEq, Repr

/-- True iff `cmd` is an NVM Write command (subject to NVMe Flush barrier ordering). -/
def NvmeCmd.isWrite : NvmeCmd → Bool
  | .write _ _ _ _ => true
  | _              => false

/-- Standard NVMe NVM Command Set opcode byte (`0x00` Flush, `0x01` Write, `0x02` Read). -/
def NvmeCmd.opcode : NvmeCmd → BitVec 8
  | .flush _       => 0x00#8
  | .write _ _ _ _ => 0x01#8
  | .read  _ _ _ _ => 0x02#8

/-- Command identifier (`CID`) carried by an `NvmeCmd`. -/
def NvmeCmd.cid : NvmeCmd → Nat
  | .flush c       => c
  | .write c _ _ _ => c
  | .read  c _ _ _ => c

/-- Host RAM byte range accessed by a DMA command (`none` for `flush`). -/
def NvmeCmd.dmaRange : NvmeCmd → Option (Word × Nat)
  | .flush _             => none
  | .write _ _ addr len  => some (addr, len)
  | .read  _ _ addr len  => some (addr, len)

/-- NVMe Completion Queue Entry (`CQE`). `status = 0#16` denotes success. -/
structure NvmeCompletion where
  cid    : Nat
  sqHead : Nat
  status : BitVec 16 := NVME_STATUS_SUCCESS
  phase  : Bool := true
  deriving DecidableEq, BEq, Repr

/-! ### RAM-Backed 64-Byte SQE & 16-Byte CQE Serialization -/

def encodeU16Le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n / 256)]

def encodeU32Le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n / 2 ^ 8),
   BitVec.ofNat 8 (n / 2 ^ 16), BitVec.ofNat 8 (n / 2 ^ 24)]

def encodeU64Le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 n, BitVec.ofNat 8 (n / 2 ^ 8),
   BitVec.ofNat 8 (n / 2 ^ 16), BitVec.ofNat 8 (n / 2 ^ 24),
   BitVec.ofNat 8 (n / 2 ^ 32), BitVec.ofNat 8 (n / 2 ^ 40),
   BitVec.ofNat 8 (n / 2 ^ 48), BitVec.ofNat 8 (n / 2 ^ 56)]

def decodeU16LeAt (bs : List (BitVec 8)) (off : Nat) : Nat :=
  (bs.getD off 0#8).toNat + (bs.getD (off + 1) 0#8).toNat * 256

def decodeU32LeAt (bs : List (BitVec 8)) (off : Nat) : Nat :=
  (bs.getD off 0#8).toNat +
  (bs.getD (off + 1) 0#8).toNat * 2 ^ 8 +
  (bs.getD (off + 2) 0#8).toNat * 2 ^ 16 +
  (bs.getD (off + 3) 0#8).toNat * 2 ^ 24

def decodeU64LeAt (bs : List (BitVec 8)) (off : Nat) : Nat :=
  (bs.getD off 0#8).toNat +
  (bs.getD (off + 1) 0#8).toNat * 2 ^ 8 +
  (bs.getD (off + 2) 0#8).toNat * 2 ^ 16 +
  (bs.getD (off + 3) 0#8).toNat * 2 ^ 24 +
  (bs.getD (off + 4) 0#8).toNat * 2 ^ 32 +
  (bs.getD (off + 5) 0#8).toNat * 2 ^ 40 +
  (bs.getD (off + 6) 0#8).toNat * 2 ^ 48 +
  (bs.getD (off + 7) 0#8).toNat * 2 ^ 56

/-- Serialize an `NvmeCmd` into a standard 64-byte NVMe Submission Queue Entry:
    `[0]=OPC, [2..3]=CID, [24..31]=PRP1(dmaAddr), [40..47]=SLBA(lba), [48..51]=NLB(numBytes)`. -/
def encodeSqeBytes (cmd : NvmeCmd) : List (BitVec 8) :=
  let (dmaAddr, lba, numBytes) := match cmd with
    | .flush _            => (0#64, 0, 0)
    | .write _ l a n      => (a, l, n)
    | .read  _ l a n      => (a, l, n)
  [cmd.opcode, 0#8] ++ encodeU16Le cmd.cid ++
  List.replicate 20 0#8 ++
  encodeU64Le dmaAddr.toNat ++
  List.replicate 8 0#8 ++
  encodeU64Le lba ++
  encodeU32Le numBytes ++
  List.replicate 12 0#8

/-- Decode a 64-byte NVMe Submission Queue Entry back into an `NvmeCmd`. -/
def decodeSqeBytes (bs : List (BitVec 8)) : Option NvmeCmd :=
  if bs.length != SQE_BYTES then none
  else
    let opc := bs.getD 0 0xff#8
    let cid := decodeU16LeAt bs 2
    let dmaAddr := BitVec.ofNat 64 (decodeU64LeAt bs 24)
    let lba := decodeU64LeAt bs 40
    let numBytes := decodeU32LeAt bs 48
    if opc == 0x00#8 then some (.flush cid)
    else if opc == 0x01#8 then some (.write cid lba dmaAddr numBytes)
    else if opc == 0x02#8 then some (.read cid lba dmaAddr numBytes)
    else none

/-- Serialize an `NvmeCompletion` into a standard 16-byte NVMe Completion Queue Entry:
    `[8..9]=SQHD, [12..13]=CID, [14..15]=(status << 1) | phase`. -/
def encodeCqeBytes (cqe : NvmeCompletion) : List (BitVec 8) :=
  let statusPhase := cqe.status.toNat * 2 + (if cqe.phase then 1 else 0)
  List.replicate 8 0#8 ++
  encodeU16Le cqe.sqHead ++
  List.replicate 2 0#8 ++
  encodeU16Le cqe.cid ++
  encodeU16Le statusPhase

/-- Decode a 16-byte NVMe Completion Queue Entry back into an `NvmeCompletion`. -/
def decodeCqeBytes (bs : List (BitVec 8)) : Option NvmeCompletion :=
  if bs.length != CQE_BYTES then none
  else
    let sqHead := decodeU16LeAt bs 8
    let cid := decodeU16LeAt bs 12
    let sp := decodeU16LeAt bs 14
    some { cid := cid, sqHead := sqHead, status := BitVec.ofNat 16 (sp / 2), phase := (sp % 2 == 1) }

@[simp]
theorem encodeSqeBytes_length (cmd : NvmeCmd) : (encodeSqeBytes cmd).length = SQE_BYTES := by
  cases cmd <;> rfl

@[simp]
theorem encodeCqeBytes_length (cqe : NvmeCompletion) : (encodeCqeBytes cqe).length = CQE_BYTES := by
  cases cqe; rfl

/-- Physical host RAM address of Submission Queue slot `idx` (bounded inside `[NVME_SQ_BASE, NVME_SQ_BASE + 0x4000)`). -/
def sqSlotAddr (cap idx : Nat) : Word :=
  let slots := Nat.max 1 (Nat.min cap 256)
  NVME_SQ_BASE + BitVec.ofNat 64 ((idx % slots) * SQE_BYTES)

/-- Physical host RAM address of Completion Queue slot `idx` (bounded inside `[NVME_CQ_BASE, NVME_CQ_BASE + 0x4000)`). -/
def cqSlotAddr (cap idx : Nat) : Word :=
  let slots := Nat.max 1 (Nat.min cap 256)
  NVME_CQ_BASE + BitVec.ofNat 64 ((idx % slots) * CQE_BYTES)

/-- Write a 64-byte SQE directly into host RAM `m` at Submission Queue slot `idx`. -/
def writeSqeMem (m : Word → BitVec 8) (cap idx : Nat) (cmd : NvmeCmd) : Word → BitVec 8 :=
  writeBytes m (sqSlotAddr cap idx) (encodeSqeBytes cmd)

/-- Read and decode a 64-byte SQE directly from host RAM `m` at Submission Queue slot `idx`. -/
def readSqeMem (m : Word → BitVec 8) (cap idx : Nat) : Option NvmeCmd :=
  decodeSqeBytes (readBytes m (sqSlotAddr cap idx) SQE_BYTES)

/-- Write a 16-byte CQE directly into host RAM `m` at Completion Queue slot `idx`. -/
def writeCqeMem (m : Word → BitVec 8) (cap idx : Nat) (cqe : NvmeCompletion) : Word → BitVec 8 :=
  writeBytes m (cqSlotAddr cap idx) (encodeCqeBytes cqe)

/-- Read and decode a 16-byte CQE directly from host RAM `m` at Completion Queue slot `idx`. -/
def readCqeMem (m : Word → BitVec 8) (cap idx : Nat) : Option NvmeCompletion :=
  decodeCqeBytes (readBytes m (cqSlotAddr cap idx) CQE_BYTES)

private theorem sqSlotAddr_bounds (cap idx : Nat) :
    RAM_END.toNat ≤ (sqSlotAddr cap idx).toNat ∧
    (sqSlotAddr cap idx).toNat + SQE_BYTES ≤ 2 ^ 64 := by
  have hmod : idx % Nat.max 1 (Nat.min cap 256) < 256 := by
    have hpos : 0 < Nat.max 1 (Nat.min cap 256) := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left ..)
    have hle : Nat.max 1 (Nat.min cap 256) ≤ 256 := Nat.max_le.mpr ⟨by decide, Nat.min_le_right ..⟩
    exact Nat.lt_of_lt_of_le (Nat.mod_lt idx hpos) hle
  have hend : RAM_END.toNat = 0x40010000 := by decide
  unfold sqSlotAddr NVME_SQ_BASE SQE_BYTES
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hend]
  omega

private theorem cqSlotAddr_bounds (cap idx : Nat) :
    RAM_END.toNat ≤ (cqSlotAddr cap idx).toNat ∧
    (cqSlotAddr cap idx).toNat + CQE_BYTES ≤ 2 ^ 64 := by
  have hmod : idx % Nat.max 1 (Nat.min cap 256) < 256 := by
    have hpos : 0 < Nat.max 1 (Nat.min cap 256) := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left ..)
    have hle : Nat.max 1 (Nat.min cap 256) ≤ 256 := Nat.max_le.mpr ⟨by decide, Nat.min_le_right ..⟩
    exact Nat.lt_of_lt_of_le (Nat.mod_lt idx hpos) hle
  have hcq : NVME_CQ_BASE.toNat = 0x40014000 := by decide
  have hend : RAM_END.toNat = 0x40010000 := by decide
  unfold cqSlotAddr CQE_BYTES
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hcq, hend]
  omega

/-- Writing any 64-byte SQE into host queue RAM NEVER disturbs any DMA data buffer
    inside `[RAM_BASE, RAM_END)`. -/
theorem readBytes_writeSqeMem_disjoint_dma (m : Word → BitVec 8) (cap idx : Nat)
    (cmd : NvmeCmd) (addr : Word) (len : Nat)
    (hdma : addr.toNat + len ≤ RAM_END.toNat) :
    readBytes (writeSqeMem m cap idx cmd) addr len = readBytes m addr len := by
  have ⟨hlo, hhi⟩ := sqSlotAddr_bounds cap idx
  have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
  unfold writeSqeMem
  apply readBytes_writeBytes_disjoint m (sqSlotAddr cap idx) addr (encodeSqeBytes cmd) len
  · rw [encodeSqeBytes_length]; exact hhi
  · omega
  · right; omega

/-- Writing any 16-byte CQE into host queue RAM NEVER disturbs any DMA data buffer
    inside `[RAM_BASE, RAM_END)`. -/
theorem readBytes_writeCqeMem_disjoint_dma (m : Word → BitVec 8) (cap idx : Nat)
    (cqe : NvmeCompletion) (addr : Word) (len : Nat)
    (hdma : addr.toNat + len ≤ RAM_END.toNat) :
    readBytes (writeCqeMem m cap idx cqe) addr len = readBytes m addr len := by
  have ⟨hlo, hhi⟩ := cqSlotAddr_bounds cap idx
  have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
  unfold writeCqeMem
  apply readBytes_writeBytes_disjoint m (cqSlotAddr cap idx) addr (encodeCqeBytes cqe) len
  · rw [encodeCqeBytes_length]; exact hhi
  · omega
  · right; omega

private theorem u16_le_reassemble (n : Nat) (hn : n < 2 ^ 16) :
    n % 256 + n / 256 % 256 * 256 = n := by omega

private theorem u32_le_reassemble (n : Nat) (hn : n < 2 ^ 32) :
    n % 256 + n / 2 ^ 8 % 256 * 2 ^ 8 + n / 2 ^ 16 % 256 * 2 ^ 16 + n / 2 ^ 24 % 256 * 2 ^ 24 = n := by omega

private theorem u64_le_reassemble (n : Nat) (hn : n < 2 ^ 64) :
    n % 256 + n / 2 ^ 8 % 256 * 2 ^ 8 + n / 2 ^ 16 % 256 * 2 ^ 16 + n / 2 ^ 24 % 256 * 2 ^ 24 +
    n / 2 ^ 32 % 256 * 2 ^ 32 + n / 2 ^ 40 % 256 * 2 ^ 40 + n / 2 ^ 48 % 256 * 2 ^ 48 +
    n / 2 ^ 56 % 256 * 2 ^ 56 = n := by omega

/-- Exact byte-level SQE round-trip theorem in host RAM: writing an SQE and reading it back
    recovers the exact `NvmeCmd`. -/
theorem readSqeMem_writeSqeMem_same (m : Word → BitVec 8) (cap idx : Nat) (cmd : NvmeCmd)
    (hcid : cmd.cid < 2 ^ 16)
    (hlba : match cmd with | .write _ l _ _ | .read _ l _ _ => l < 2 ^ 64 | .flush _ => True)
    (hlen : match cmd with | .write _ _ _ n | .read _ _ _ n => n < 2 ^ 32 | .flush _ => True) :
    readSqeMem (writeSqeMem m cap idx cmd) cap idx = some cmd := by
  have ⟨_, hhi⟩ := sqSlotAddr_bounds cap idx
  unfold readSqeMem writeSqeMem
  have hlenEq : (encodeSqeBytes cmd).length = SQE_BYTES := encodeSqeBytes_length cmd
  rw [← hlenEq, readBytes_writeBytes_same m (sqSlotAddr cap idx) (encodeSqeBytes cmd) (by omega)]
  cases cmd with
  | flush cid =>
    simp only [NvmeCmd.cid] at hcid
    change some (NvmeCmd.flush ((BitVec.ofNat 8 cid).toNat + (BitVec.ofNat 8 (cid / 256)).toNat * 256)) =
      some (NvmeCmd.flush cid)
    simp only [BitVec.toNat_ofNat]
    rw [u16_le_reassemble cid hcid]
  | write cid lba addr nb =>
    simp only [NvmeCmd.cid] at hcid
    dsimp only at hlba hlen
    have haddr := addr.isLt
    change some (NvmeCmd.write
      ((BitVec.ofNat 8 cid).toNat + (BitVec.ofNat 8 (cid / 256)).toNat * 256)
      ((BitVec.ofNat 8 lba).toNat + (BitVec.ofNat 8 (lba / 2 ^ 8)).toNat * 2 ^ 8 +
       (BitVec.ofNat 8 (lba / 2 ^ 16)).toNat * 2 ^ 16 + (BitVec.ofNat 8 (lba / 2 ^ 24)).toNat * 2 ^ 24 +
       (BitVec.ofNat 8 (lba / 2 ^ 32)).toNat * 2 ^ 32 + (BitVec.ofNat 8 (lba / 2 ^ 40)).toNat * 2 ^ 40 +
       (BitVec.ofNat 8 (lba / 2 ^ 48)).toNat * 2 ^ 48 + (BitVec.ofNat 8 (lba / 2 ^ 56)).toNat * 2 ^ 56)
      (BitVec.ofNat 64
        ((BitVec.ofNat 8 addr.toNat).toNat + (BitVec.ofNat 8 (addr.toNat / 2 ^ 8)).toNat * 2 ^ 8 +
         (BitVec.ofNat 8 (addr.toNat / 2 ^ 16)).toNat * 2 ^ 16 + (BitVec.ofNat 8 (addr.toNat / 2 ^ 24)).toNat * 2 ^ 24 +
         (BitVec.ofNat 8 (addr.toNat / 2 ^ 32)).toNat * 2 ^ 32 + (BitVec.ofNat 8 (addr.toNat / 2 ^ 40)).toNat * 2 ^ 40 +
         (BitVec.ofNat 8 (addr.toNat / 2 ^ 48)).toNat * 2 ^ 48 + (BitVec.ofNat 8 (addr.toNat / 2 ^ 56)).toNat * 2 ^ 56))
      ((BitVec.ofNat 8 nb).toNat + (BitVec.ofNat 8 (nb / 2 ^ 8)).toNat * 2 ^ 8 +
       (BitVec.ofNat 8 (nb / 2 ^ 16)).toNat * 2 ^ 16 + (BitVec.ofNat 8 (nb / 2 ^ 24)).toNat * 2 ^ 24)) =
      some (NvmeCmd.write cid lba addr nb)
    simp only [BitVec.toNat_ofNat]
    rw [u16_le_reassemble cid hcid, u64_le_reassemble lba hlba,
        u64_le_reassemble addr.toNat haddr, u32_le_reassemble nb hlen]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | read cid lba addr nb =>
    simp only [NvmeCmd.cid] at hcid
    dsimp only at hlba hlen
    have haddr := addr.isLt
    change some (NvmeCmd.read
      ((BitVec.ofNat 8 cid).toNat + (BitVec.ofNat 8 (cid / 256)).toNat * 256)
      ((BitVec.ofNat 8 lba).toNat + (BitVec.ofNat 8 (lba / 2 ^ 8)).toNat * 2 ^ 8 +
       (BitVec.ofNat 8 (lba / 2 ^ 16)).toNat * 2 ^ 16 + (BitVec.ofNat 8 (lba / 2 ^ 24)).toNat * 2 ^ 24 +
       (BitVec.ofNat 8 (lba / 2 ^ 32)).toNat * 2 ^ 32 + (BitVec.ofNat 8 (lba / 2 ^ 40)).toNat * 2 ^ 40 +
       (BitVec.ofNat 8 (lba / 2 ^ 48)).toNat * 2 ^ 48 + (BitVec.ofNat 8 (lba / 2 ^ 56)).toNat * 2 ^ 56)
      (BitVec.ofNat 64
        ((BitVec.ofNat 8 addr.toNat).toNat + (BitVec.ofNat 8 (addr.toNat / 2 ^ 8)).toNat * 2 ^ 8 +
         (BitVec.ofNat 8 (addr.toNat / 2 ^ 16)).toNat * 2 ^ 16 + (BitVec.ofNat 8 (addr.toNat / 2 ^ 24)).toNat * 2 ^ 24 +
         (BitVec.ofNat 8 (addr.toNat / 2 ^ 32)).toNat * 2 ^ 32 + (BitVec.ofNat 8 (addr.toNat / 2 ^ 40)).toNat * 2 ^ 40 +
         (BitVec.ofNat 8 (addr.toNat / 2 ^ 48)).toNat * 2 ^ 48 + (BitVec.ofNat 8 (addr.toNat / 2 ^ 56)).toNat * 2 ^ 56))
      ((BitVec.ofNat 8 nb).toNat + (BitVec.ofNat 8 (nb / 2 ^ 8)).toNat * 2 ^ 8 +
       (BitVec.ofNat 8 (nb / 2 ^ 16)).toNat * 2 ^ 16 + (BitVec.ofNat 8 (nb / 2 ^ 24)).toNat * 2 ^ 24)) =
      some (NvmeCmd.read cid lba addr nb)
    simp only [BitVec.toNat_ofNat]
    rw [u16_le_reassemble cid hcid, u64_le_reassemble lba hlba,
        u64_le_reassemble addr.toNat haddr, u32_le_reassemble nb hlen]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Exact byte-level CQE round-trip theorem in host RAM: writing a CQE and reading it back
    recovers the exact `NvmeCompletion`. -/
theorem readCqeMem_writeCqeMem_same (m : Word → BitVec 8) (cap idx : Nat) (cqe : NvmeCompletion)
    (hcid : cqe.cid < 2 ^ 16) (hsqh : cqe.sqHead < 2 ^ 16) (hst : cqe.status.toNat < 2 ^ 15) :
    readCqeMem (writeCqeMem m cap idx cqe) cap idx = some cqe := by
  have ⟨_, hhi⟩ := cqSlotAddr_bounds cap idx
  unfold readCqeMem writeCqeMem
  have hlenEq : (encodeCqeBytes cqe).length = CQE_BYTES := encodeCqeBytes_length cqe
  rw [← hlenEq, readBytes_writeBytes_same m (cqSlotAddr cap idx) (encodeCqeBytes cqe) (by omega)]
  cases cqe with
  | mk cid sqHead status phase =>
    dsimp only at hcid hsqh hst
    cases phase
    · change some (NvmeCompletion.mk
        ((BitVec.ofNat 8 cid).toNat + (BitVec.ofNat 8 (cid / 256)).toNat * 256)
        ((BitVec.ofNat 8 sqHead).toNat + (BitVec.ofNat 8 (sqHead / 256)).toNat * 256)
        (BitVec.ofNat 16 (((BitVec.ofNat 8 (status.toNat * 2 + 0)).toNat +
                           (BitVec.ofNat 8 ((status.toNat * 2 + 0) / 256)).toNat * 256) / 2))
        ((((BitVec.ofNat 8 (status.toNat * 2 + 0)).toNat +
           (BitVec.ofNat 8 ((status.toNat * 2 + 0) / 256)).toNat * 256) % 2) == 1)) =
        some (NvmeCompletion.mk cid sqHead status false)
      simp only [BitVec.toNat_ofNat]
      rw [u16_le_reassemble cid hcid, u16_le_reassemble sqHead hsqh,
          u16_le_reassemble (status.toNat * 2 + 0) (by omega)]
      have hdiv : (status.toNat * 2 + 0) / 2 = status.toNat := by omega
      have hmod : (status.toNat * 2 + 0) % 2 = 0 := by omega
      rw [hdiv, hmod, BitVec.ofNat_toNat]; rfl
    · change some (NvmeCompletion.mk
        ((BitVec.ofNat 8 cid).toNat + (BitVec.ofNat 8 (cid / 256)).toNat * 256)
        ((BitVec.ofNat 8 sqHead).toNat + (BitVec.ofNat 8 (sqHead / 256)).toNat * 256)
        (BitVec.ofNat 16 (((BitVec.ofNat 8 (status.toNat * 2 + 1)).toNat +
                           (BitVec.ofNat 8 ((status.toNat * 2 + 1) / 256)).toNat * 256) / 2))
        ((((BitVec.ofNat 8 (status.toNat * 2 + 1)).toNat +
           (BitVec.ofNat 8 ((status.toNat * 2 + 1) / 256)).toNat * 256) % 2) == 1)) =
        some (NvmeCompletion.mk cid sqHead status true)
      simp only [BitVec.toNat_ofNat]
      rw [u16_le_reassemble cid hcid, u16_le_reassemble sqHead hsqh,
          u16_le_reassemble (status.toNat * 2 + 1) (by omega)]
      have hdiv : (status.toNat * 2 + 1) / 2 = status.toNat := by omega
      have hmod : (status.toNat * 2 + 1) % 2 = 1 := by omega
      rw [hdiv, hmod, BitVec.ofNat_toNat]; rfl

/-- NVMe Host Submission Queue (`SQ`) ring metadata and entries. -/
structure SubmissionQueue where
  qid      : Nat
  capacity : Nat
  entries  : List NvmeCmd
  head     : Nat
  tail     : Nat
  deriving DecidableEq, BEq, Repr

/-- NVMe Host Completion Queue (`CQ`) ring metadata and entries. -/
structure CompletionQueue where
  qid      : Nat
  capacity : Nat
  entries  : List NvmeCompletion
  head     : Nat
  tail     : Nat
  phase    : Bool := true
  deriving DecidableEq, BEq, Repr

/-- NVMe MMIO Doorbell register pair (`SQyTDBL` and `CQyHDBL`). -/
structure Doorbell where
  sqTailDoorbell : Nat
  cqHeadDoorbell : Nat
  deriving DecidableEq, BEq, Repr

/-- Linear DMA buffer ownership token enforcing exclusive access between the
    host CPU and the NVMe PCIe bus-mastering DMA engine:
    - `CpuOwned`: exclusively accessible by the CPU; controller DMA forbidden.
    - `ControllerOwned`: exclusively accessible by the NVMe DMA engine until
      completion is reaped; CPU reads/writes forbidden. -/
inductive NvmeDmaToken where
  | CpuOwned
  | ControllerOwned
  deriving DecidableEq, BEq, Repr

/-- In-flight submitted queue item pairing an `NvmeCmd` with the DMA slot it
    exclusively owns (if `read` or `write`). -/
structure PendingSubmission where
  slot : Option DmaSlotId
  cmd  : NvmeCmd
  deriving DecidableEq, BEq, Repr

/-- Complete NVMe host-controller + volatile write-cache + durable NAND media
    system state. -/
structure NvmeSystemState where
  hostMem         : Word → BitVec 8
  sq              : SubmissionQueue
  cq              : CompletionQueue
  doorbell        : Doorbell
  dmaTokens       : DmaSlotId → NvmeDmaToken
  dmaRegions      : DmaSlotId → Word × Nat
  pending         : List PendingSubmission
  completedSlots  : List (Nat × Option DmaSlotId)
  volatileCache   : Lba → Option (List (BitVec 8))
  nandMedia       : Lba → List (BitVec 8)
  dmaRaceOccurred : Bool := false

/-- Construct a clean initialized NVMe system state with all DMA tokens
    `CpuOwned`, empty queues, empty volatile write cache, and `nandMedia`. -/
def NvmeSystemState.init (hostMem : Word → BitVec 8)
    (dmaRegions : DmaSlotId → Word × Nat)
    (nandMedia : Lba → List (BitVec 8)) (qid capacity : Nat) : NvmeSystemState :=
  { hostMem         := hostMem
    sq              := { qid := qid, capacity := capacity, entries := [], head := 0, tail := 0 }
    cq              := { qid := qid, capacity := capacity, entries := [], head := 0, tail := 0 }
    doorbell        := { sqTailDoorbell := 0, cqHeadDoorbell := 0 }
    dmaTokens       := fun _ => .CpuOwned
    dmaRegions      := dmaRegions
    pending         := []
    completedSlots  := []
    volatileCache   := fun _ => none
    nandMedia       := nandMedia
    dmaRaceOccurred := false }

/-- Update a single DMA slot's linear ownership token. -/
def setToken (toks : DmaSlotId → NvmeDmaToken) (slot : DmaSlotId) (t : NvmeDmaToken) :
    DmaSlotId → NvmeDmaToken :=
  fun s => if s = slot then t else toks s

@[simp]
theorem setToken_same (toks : DmaSlotId → NvmeDmaToken) (slot : DmaSlotId) (t : NvmeDmaToken) :
    setToken toks slot t slot = t := by
  simp [setToken]

@[simp]
theorem setToken_ne (toks : DmaSlotId → NvmeDmaToken) {s1 s2 : DmaSlotId} (t : NvmeDmaToken)
    (hne : s2 ≠ s1) :
    setToken toks s1 t s2 = toks s2 := by
  simp [setToken, hne]

/-- Update a single LBA entry in the controller's volatile write-back cache. -/
def setVolatileCache (vc : Lba → Option (List (BitVec 8))) (lba : Lba) (data : List (BitVec 8)) :
    Lba → Option (List (BitVec 8)) :=
  fun l => if l = lba then some data else vc l

@[simp]
theorem setVolatileCache_same (vc : Lba → Option (List (BitVec 8))) (lba : Lba)
    (data : List (BitVec 8)) :
    setVolatileCache vc lba data lba = some data := by
  simp [setVolatileCache]

@[simp]
theorem setVolatileCache_ne (vc : Lba → Option (List (BitVec 8))) {l1 l2 : Lba}
    (data : List (BitVec 8)) (hne : l2 ≠ l1) :
    setVolatileCache vc l1 data l2 = vc l2 := by
  simp [setVolatileCache, hne]

/-- Drain the controller's entire volatile write-back cache durably into NAND flash. -/
def flushCacheToNand (vc : Lba → Option (List (BitVec 8))) (nand : Lba → List (BitVec 8)) :
    Lba → List (BitVec 8) :=
  fun lba =>
    match vc lba with
    | some bytes => bytes
    | none       => nand lba

/-- Current logically visible sector contents (volatile cache overrides NAND). -/
def logicalSector (st : NvmeSystemState) (lba : Lba) : List (BitVec 8) :=
  match st.volatileCache lba with
  | some bytes => bytes
  | none       => st.nandMedia lba

/-- Pure duplicate-free list predicate. -/
def NoDup {α : Type} : List α → Prop
  | []      => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private theorem noDup_append_iff {α : Type} {xs ys : List α} :
    NoDup (xs ++ ys) ↔ NoDup xs ∧ NoDup ys ∧ (∀ a, a ∈ xs → a ∉ ys) := by
  induction xs with
  | nil => simp [NoDup]
  | cons x xs ih =>
    simp only [List.cons_append, NoDup, List.mem_append, not_or, ih, List.mem_cons]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxs, hys, hdisj⟩
      exact ⟨⟨hx1, hxs⟩, hys, fun a ha => by
        rcases ha with rfl | ha'
        · exact hx2
        · exact hdisj a ha'⟩
    · rintro ⟨⟨hx1, hxs⟩, hys, hdisj⟩
      exact ⟨⟨hx1, hdisj x (Or.inl rfl)⟩, hxs, hys, fun a ha => hdisj a (Or.inr ha)⟩

private theorem noDup_insert_fresh {α : Type} {a : α} {xs ys : List α}
    (hnd : NoDup (xs ++ ys)) (hfresh : a ∉ xs ++ ys) :
    NoDup ((xs ++ [a]) ++ ys) := by
  rw [noDup_append_iff] at hnd ⊢
  rcases hnd with ⟨hxs, hys, hdisj⟩
  simp only [List.mem_append, not_or] at hfresh
  refine ⟨?_, hys, ?_⟩
  · rw [noDup_append_iff]
    exact ⟨hxs, ⟨by simp, trivial⟩, fun b hb hba => by
      rcases List.mem_singleton.mp hba with rfl
      exact hfresh.1 hb⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb1 | hb2
    · exact hdisj b hb1
    · rcases List.mem_singleton.mp hb2 with rfl
      exact hfresh.2

private theorem noDup_move_middle_to_end {α : Type} {a : α} {pre post comp : List α}
    (hnd : NoDup ((pre ++ a :: post) ++ comp)) :
    a ∉ pre ++ post ∧ a ∉ comp ∧ NoDup ((pre ++ post) ++ (comp ++ [a])) := by
  rw [noDup_append_iff] at hnd
  rcases hnd with ⟨hprePost, hcomp, hdisjPC⟩
  rw [noDup_append_iff] at hprePost
  rcases hprePost with ⟨hpre, ⟨haNotPost, hpost⟩, hdisjPrePost⟩
  have haNotPre : a ∉ pre := fun ha => hdisjPrePost a ha (List.mem_cons_self ..)
  have haNotComp : a ∉ comp := hdisjPC a (List.mem_append_right _ (List.mem_cons_self ..))
  have haNotPP : a ∉ pre ++ post := by
    intro h
    rcases List.mem_append.mp h with h1 | h2
    · exact haNotPre h1
    · exact haNotPost h2
  refine ⟨haNotPP, haNotComp, ?_⟩
  rw [noDup_append_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [noDup_append_iff]
    exact ⟨hpre, hpost, fun x hx hxp => hdisjPrePost x hx (List.mem_cons_of_mem _ hxp)⟩
  · rw [noDup_append_iff]
    exact ⟨hcomp, ⟨by simp, trivial⟩, fun x hx hxa => by
      rcases List.mem_singleton.mp hxa with rfl
      exact haNotComp hx⟩
  · intro x hx hxc
    rcases List.mem_append.mp hxc with h1 | h2
    · rcases List.mem_append.mp hx with hx1 | hx2
      · exact hdisjPC x (List.mem_append_left _ hx1) h1
      · exact hdisjPC x (List.mem_append_right _ (List.mem_cons_of_mem _ hx2)) h1
    · rcases List.mem_singleton.mp h2 with rfl
      exact haNotPP hx

private theorem noDup_remove_middle_comp {α : Type} {a : α} {pend rest : List α}
    (hnd : NoDup (pend ++ a :: rest)) :
    a ∉ pend ∧ a ∉ rest ∧ NoDup (pend ++ rest) := by
  rw [noDup_append_iff] at hnd
  rcases hnd with ⟨hpend, ⟨haNotRest, hrest⟩, hdisj⟩
  have haNotPend : a ∉ pend := fun ha => hdisj a ha (List.mem_cons_self ..)
  refine ⟨haNotPend, haNotRest, ?_⟩
  rw [noDup_append_iff]
  exact ⟨hpend, hrest, fun x hx hxr => hdisj x hx (List.mem_cons_of_mem _ hxr)⟩

/-- All DMA slots currently held by the controller across `pending` submissions
    and un-reaped `completedSlots`. -/
def activeDmaSlots (st : NvmeSystemState) : List DmaSlotId :=
  st.pending.filterMap (·.slot) ++ st.completedSlots.filterMap (·.2)

/-- **Strong Linear DMA Safety & Queue/Doorbell Invariant (`LinearDmaSafe`)**:
    1. Zero DMA races have occurred (`dmaRaceOccurred = false`).
    2. Every pending submission `ps`:
       - if `ps.slot = some slot`, then `dmaTokens slot = .ControllerOwned` AND
         `ps.cmd.dmaRange = some (st.dmaRegions slot)`;
       - if `ps.slot = none`, then `ps.cmd.dmaRange = none` (non-DMA command).
    3. Every un-reaped completion referencing `some slot` still holds
       `dmaTokens slot = .ControllerOwned`.
    4. **`NoDup (activeDmaSlots st)`**: NO DMA slot can appear more than once
       across `pending` and `completedSlots` (makes `reapCompletion` safe WITHOUT
       any ad-hoc `hunique` hypothesis!).
    5. Queue & doorbell consistency:
       `sq.head + pending.length = sq.tail`, `doorbell.sqTailDoorbell = sq.tail`,
       `pending.length ≤ sq.capacity`, and `completedSlots.length ≤ cq.capacity`. -/
def LinearDmaSafe (st : NvmeSystemState) : Prop :=
  st.dmaRaceOccurred = false ∧
  (∀ ps, ps ∈ st.pending →
    (∀ slot, ps.slot = some slot →
      st.dmaTokens slot = .ControllerOwned ∧ ps.cmd.dmaRange = some (st.dmaRegions slot)) ∧
    (ps.slot = none → ps.cmd.dmaRange = none)) ∧
  (∀ cs, cs ∈ st.completedSlots → ∀ slot, cs.2 = some slot →
    st.dmaTokens slot = .ControllerOwned) ∧
  NoDup (activeDmaSlots st) ∧
  st.sq.head + st.pending.length = st.sq.tail ∧
  st.doorbell.sqTailDoorbell = st.sq.tail ∧
  st.pending.length ≤ st.sq.capacity ∧
  st.completedSlots.length ≤ st.cq.capacity

theorem linearDmaSafe_init (hostMem : Word → BitVec 8)
    (dmaRegions : DmaSlotId → Word × Nat)
    (nandMedia : Lba → List (BitVec 8)) (qid capacity : Nat) :
    LinearDmaSafe (NvmeSystemState.init hostMem dmaRegions nandMedia qid capacity) := by
  refine ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h), trivial,
    by simp [NvmeSystemState.init], rfl,
    by simp [NvmeSystemState.init], by simp [NvmeSystemState.init]⟩

/-! ## Section 3: State Transitions, Linear Semantics, and Unrestricted `RawNvmeStep` -/

/-- State update for submitting an `NvmeCmd.write`, writing its 64-byte SQE into host RAM,
    and transferring `slot` to `ControllerOwned`. -/
def submitWriteState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat) (lba : Lba) :
    NvmeSystemState :=
  let addr := (st.dmaRegions slot).1
  let len  := (st.dmaRegions slot).2
  let cmd  := NvmeCmd.write cid lba addr len
  { st with
    hostMem   := writeSqeMem st.hostMem st.sq.capacity st.sq.tail cmd
    sq        := { st.sq with entries := st.sq.entries ++ [cmd], tail := st.sq.tail + 1 }
    doorbell  := { st.doorbell with sqTailDoorbell := st.sq.tail + 1 }
    dmaTokens := setToken st.dmaTokens slot .ControllerOwned
    pending   := st.pending ++ [{ slot := some slot, cmd := cmd }] }

/-- State update for submitting an `NvmeCmd.read`, writing its 64-byte SQE into host RAM,
    and transferring `slot` to `ControllerOwned`. -/
def submitReadState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat) (lba : Lba) :
    NvmeSystemState :=
  let addr := (st.dmaRegions slot).1
  let len  := (st.dmaRegions slot).2
  let cmd  := NvmeCmd.read cid lba addr len
  { st with
    hostMem   := writeSqeMem st.hostMem st.sq.capacity st.sq.tail cmd
    sq        := { st.sq with entries := st.sq.entries ++ [cmd], tail := st.sq.tail + 1 }
    doorbell  := { st.doorbell with sqTailDoorbell := st.sq.tail + 1 }
    dmaTokens := setToken st.dmaTokens slot .ControllerOwned
    pending   := st.pending ++ [{ slot := some slot, cmd := cmd }] }

/-- State update for submitting an `NvmeCmd.flush` and writing its 64-byte SQE into host RAM. -/
def submitFlushState (st : NvmeSystemState) (cid : Nat) : NvmeSystemState :=
  let cmd := NvmeCmd.flush cid
  { st with
    hostMem  := writeSqeMem st.hostMem st.sq.capacity st.sq.tail cmd
    sq       := { st.sq with entries := st.sq.entries ++ [cmd], tail := st.sq.tail + 1 }
    doorbell := { st.doorbell with sqTailDoorbell := st.sq.tail + 1 }
    pending  := st.pending ++ [{ slot := none, cmd := cmd }] }

/-- State update for controller executing a DMA `write` with fixed `SECTOR_BYTES`
    and RAM-range validation, serializing the 16-byte CQE directly into host RAM:
    - Valid transfer: reads `SECTOR_BYTES` bytes into `volatileCache`, posts
      `NVME_STATUS_SUCCESS` CQE in RAM.
    - Invalid length or out-of-range DMA: leaves `volatileCache` untouched and
      posts non-zero `NVME_STATUS_INVALID_FIELD` CQE in RAM! -/
def ctrlExecWriteState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat)
    (lba : Lba) (addr : Word) (len : Nat) (rem : List PendingSubmission) : NvmeSystemState :=
  if isValidDmaTransfer addr len then
    let payload := readBytes st.hostMem addr len
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := st.cq.phase }
    { st with
      hostMem        := writeCqeMem st.hostMem st.cq.capacity st.cq.tail cqe
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)]
      volatileCache  := setVolatileCache st.volatileCache lba payload }
  else
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_INVALID_FIELD, phase := st.cq.phase }
    { st with
      hostMem        := writeCqeMem st.hostMem st.cq.capacity st.cq.tail cqe
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }

/-- State update for controller executing a DMA `read` with fixed `SECTOR_BYTES`
    validation, serializing the 16-byte CQE directly into host RAM:
    - Out-of-range or wrong-length DMA: leaves DMA buffer untouched, posts
      non-zero `NVME_STATUS_INVALID_FIELD` CQE in RAM.
    - Short/corrupt sector (`sector.length ≠ SECTOR_BYTES`): leaves DMA buffer
      untouched, posts non-zero `NVME_STATUS_DATA_XFER_ERR` CQE in RAM!
    - Valid 512-byte sector & buffer: DMAs exact sector into `hostMem` and posts
      `NVME_STATUS_SUCCESS` CQE in RAM. -/
def ctrlExecReadState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat)
    (lba : Lba) (addr : Word) (len : Nat) (rem : List PendingSubmission) : NvmeSystemState :=
  let sector := logicalSector st lba
  if !isValidDmaTransfer addr len then
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_INVALID_FIELD, phase := st.cq.phase }
    { st with
      hostMem        := writeCqeMem st.hostMem st.cq.capacity st.cq.tail cqe
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }
  else if sector.length != SECTOR_BYTES then
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_DATA_XFER_ERR, phase := st.cq.phase }
    { st with
      hostMem        := writeCqeMem st.hostMem st.cq.capacity st.cq.tail cqe
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }
  else
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := st.cq.phase }
    { st with
      hostMem        := writeCqeMem (writeBytes st.hostMem addr sector) st.cq.capacity st.cq.tail cqe
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }

/-- State update for controller executing a durable `flush` from `volatileCache` to `nandMedia`
    and serializing the 16-byte CQE into host RAM. -/
def ctrlExecFlushState (st : NvmeSystemState) (cid : Nat) (rem : List PendingSubmission) :
    NvmeSystemState :=
  let cqe : NvmeCompletion :=
    { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := st.cq.phase }
  { st with
    hostMem        := writeCqeMem st.hostMem st.cq.capacity st.cq.tail cqe
    sq             := { st.sq with head := st.sq.head + 1 }
    cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
    pending        := rem
    completedSlots := st.completedSlots ++ [(cid, none)]
    volatileCache  := fun _ => none
    nandMedia      := flushCacheToNand st.volatileCache st.nandMedia }

/-- State update for CPU reaping a completion and linearly returning any DMA token. -/
def reapCompletionState (st : NvmeSystemState) (mSlot : Option DmaSlotId)
    (rest : List (Nat × Option DmaSlotId)) : NvmeSystemState :=
  let toks' := match mSlot with
    | none      => st.dmaTokens
    | some slot => setToken st.dmaTokens slot .CpuOwned
  { st with
    cq             := { st.cq with head := st.cq.head + 1 }
    doorbell       := { st.doorbell with cqHeadDoorbell := st.cq.head + 1 }
    dmaTokens      := toks'
    completedSlots := rest }

/-- Host/controller actions obeying linear `NvmeDmaToken` ownership discipline,
    real SQ/CQ `capacity` bounds, doorbell gating (`sq.head < doorbell.sqTailDoorbell`),
    non-FIFO controller command selection, and `reapCompletion` WITHOUT any
    ad-hoc `hunique` hypothesis (uniqueness is guaranteed by `LinearDmaSafe`!). -/
inductive LinearNvmeStep : NvmeSystemState → NvmeSystemState → Prop
  /-- CPU writes bytes into a `CpuOwned` DMA buffer (linearly legal!). -/
  | cpuWriteBuf {st : NvmeSystemState} {slot : DmaSlotId} {data : List (BitVec 8)}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hlen : data.length = (st.dmaRegions slot).2) :
      LinearNvmeStep st
        { st with hostMem := writeBytes st.hostMem (st.dmaRegions slot).1 data }

  /-- CPU reads bytes from a `CpuOwned` DMA buffer (linearly legal!). -/
  | cpuReadBuf {st : NvmeSystemState} {slot : DmaSlotId}
      (hown : st.dmaTokens slot = .CpuOwned) :
      LinearNvmeStep st st

  /-- CPU submits an `NvmeCmd.write` into `SQ` (checking `sq.capacity`), rings
      `sqTailDoorbell`, and transfers `dmaTokens slot : CpuOwned → ControllerOwned`. -/
  | submitWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hcap : st.pending.length < st.sq.capacity) :
      LinearNvmeStep st (submitWriteState st slot cid lba)

  /-- CPU submits an `NvmeCmd.read` into `SQ` (checking `sq.capacity`), rings
      `sqTailDoorbell`, and transfers `dmaTokens slot : CpuOwned → ControllerOwned`. -/
  | submitRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hcap : st.pending.length < st.sq.capacity) :
      LinearNvmeStep st (submitReadState st slot cid lba)

  /-- CPU submits an `NvmeCmd.flush` into `SQ` (checking `sq.capacity`) and
      rings `sqTailDoorbell`. -/
  | submitFlush {st : NvmeSystemState} {cid : Nat}
      (hcap : st.pending.length < st.sq.capacity) :
      LinearNvmeStep st (submitFlushState st cid)

  /-- Controller non-FIFO-selects ANY pending `NvmeCmd.write` (gated by
      `sq.head < doorbell.sqTailDoorbell` and `cq.capacity`), validates
      `SECTOR_BYTES`, DMAs from the `ControllerOwned` buffer into `volatileCache`,
      and posts `CQE`. -/
  | ctrlExecWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .write cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hown : st.dmaTokens slot = .ControllerOwned) :
      LinearNvmeStep st (ctrlExecWriteState st slot cid lba addr len (pre ++ post))

  /-- Controller non-FIFO-selects ANY pending `NvmeCmd.read` (gated by
      `sq.head < doorbell.sqTailDoorbell` and `cq.capacity`), validates
      `SECTOR_BYTES`, DMAs into the `ControllerOwned` buffer, and posts `CQE`. -/
  | ctrlExecRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .read cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hown : st.dmaTokens slot = .ControllerOwned) :
      LinearNvmeStep st (ctrlExecReadState st slot cid lba addr len (pre ++ post))

  /-- Controller executes a pending `NvmeCmd.flush` (gated by `sq.head < doorbell.sqTailDoorbell`,
      `cq.capacity`, AND explicit NVMe Flush submission-order barrier `hbarrier`: NO earlier-submitted
      pending write in `pre` may remain unexecuted!), draining ALL entries from `volatileCache`
      durably into `nandMedia` and posting its 16-byte CQE into RAM. -/
  | ctrlExecFlush {st : NvmeSystemState} {cid : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := none, cmd := .flush cid } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hbarrier : ∀ ps ∈ pre, ps.cmd.isWrite = false) :
      LinearNvmeStep st (ctrlExecFlushState st cid (pre ++ post))

  /-- CPU reaps the head `CompletionQueue` entry, rings `cqHeadDoorbell`, and
      returns any DMA token `ControllerOwned → CpuOwned` (NO ad-hoc `hunique`!). -/
  | reapCompletion {st : NvmeSystemState} {cid : Nat} {mSlot : Option DmaSlotId}
      {rest : List (Nat × Option DmaSlotId)}
      (hhead : st.completedSlots = (cid, mSlot) :: rest) :
      LinearNvmeStep st (reapCompletionState st mSlot rest)

/-- Multi-step reflexive-transitive closure of `LinearNvmeStep`. -/
inductive LinearNvmeSteps : NvmeSystemState → NvmeSystemState → Prop
  | refl (st : NvmeSystemState) : LinearNvmeSteps st st
  | step {s0 s1 s2 : NvmeSystemState}
      (h1 : LinearNvmeStep s0 s1) (h2 : LinearNvmeSteps s1 s2) :
      LinearNvmeSteps s0 s2

/-- Catastrophic power-loss transition: wipes ALL host RAM, volatile controller
    write cache, submission/completion queues, and doorbells, resetting all DMA
    tokens to `CpuOwned`, while **preserving durable `nandMedia`**! -/
def nvmePowerLoss (st : NvmeSystemState) : NvmeSystemState :=
  NvmeSystemState.init (fun _ => 0#8) st.dmaRegions st.nandMedia st.sq.qid st.sq.capacity

/-- Hardware byte-overlap detector: returns `true` iff `[addr, addr + len)` shares
    at least one byte with ANY in-flight pending DMA transfer in `pending`. -/
def overlapsAnyPendingDma (pending : List PendingSubmission) (addr : Word) (len : Nat) : Bool :=
  pending.any (fun ps =>
    match ps.cmd.dmaRange with
    | some (b, l) => rangesOverlap addr len b l
    | none        => false)

/-- **Unrestricted Hardware Operational Semantics (`RawNvmeStep`)**:
    Removes ALL linear `CpuOwned` / `ControllerOwned` guards and performs genuine
    hardware byte-level overlap detection, setting `dmaRaceOccurred := true` on
    ANY overlapping CPU read/write or concurrent overlapping controller DMA while
    a DMA transfer is in flight! -/
inductive RawNvmeStep : NvmeSystemState → NvmeSystemState → Prop
  /-- Unrestricted CPU byte-range write at ANY address `addr` (sets
      `dmaRaceOccurred := true` if ANY byte overlaps any in-flight pending DMA!). -/
  | rawCpuWrite {st : NvmeSystemState} {addr : Word} {data : List (BitVec 8)} :
      RawNvmeStep st
        { st with
          hostMem := writeBytes st.hostMem addr data
          dmaRaceOccurred :=
            st.dmaRaceOccurred || overlapsAnyPendingDma st.pending addr data.length }

  /-- Unrestricted CPU byte-range read at ANY address `addr` (sets
      `dmaRaceOccurred := true` if ANY byte overlaps any in-flight pending DMA!). -/
  | rawCpuRead {st : NvmeSystemState} {addr : Word} {len : Nat} :
      RawNvmeStep st
        { st with
          dmaRaceOccurred :=
            st.dmaRaceOccurred || overlapsAnyPendingDma st.pending addr len }

  /-- Unrestricted `submitWrite` (no `CpuOwned` check; only SQ capacity bound). -/
  | rawSubmitWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hcap : st.pending.length < st.sq.capacity) :
      RawNvmeStep st (submitWriteState st slot cid lba)

  /-- Unrestricted `submitRead` (no `CpuOwned` check; only SQ capacity bound). -/
  | rawSubmitRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hcap : st.pending.length < st.sq.capacity) :
      RawNvmeStep st (submitReadState st slot cid lba)

  /-- Unrestricted `submitFlush` (SQ capacity bound). -/
  | rawSubmitFlush {st : NvmeSystemState} {cid : Nat}
      (hcap : st.pending.length < st.sq.capacity) :
      RawNvmeStep st (submitFlushState st cid)

  /-- Unrestricted non-FIFO controller DMA `write` (doorbell + CQ capacity gated;
      flags `dmaRaceOccurred := true` if its DMA range overlaps ANY other
      concurrently pending DMA command!). -/
  | rawCtrlExecWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .write cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity) :
      RawNvmeStep st
        { ctrlExecWriteState st slot cid lba addr len (pre ++ post) with
          dmaRaceOccurred :=
            st.dmaRaceOccurred || overlapsAnyPendingDma (pre ++ post) addr len }

  /-- Unrestricted non-FIFO controller DMA `read` (doorbell + CQ capacity gated;
      flags `dmaRaceOccurred := true` if its DMA range overlaps ANY other
      concurrently pending DMA command!). -/
  | rawCtrlExecRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .read cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity) :
      RawNvmeStep st
        { ctrlExecReadState st slot cid lba addr len (pre ++ post) with
          dmaRaceOccurred :=
            st.dmaRaceOccurred || overlapsAnyPendingDma (pre ++ post) addr len }

  /-- Unrestricted controller `flush` (doorbell + CQ capacity + submission-order write barrier). -/
  | rawCtrlExecFlush {st : NvmeSystemState} {cid : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := none, cmd := .flush cid } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hbarrier : ∀ ps ∈ pre, ps.cmd.isWrite = false) :
      RawNvmeStep st (ctrlExecFlushState st cid (pre ++ post))

  /-- Unrestricted completion reap. -/
  | rawReapCompletion {st : NvmeSystemState} {cid : Nat} {mSlot : Option DmaSlotId}
      {rest : List (Nat × Option DmaSlotId)}
      (hhead : st.completedSlots = (cid, mSlot) :: rest) :
      RawNvmeStep st (reapCompletionState st mSlot rest)

/-- Multi-step reflexive-transitive closure of unrestricted `RawNvmeStep`. -/
inductive RawNvmeSteps : NvmeSystemState → NvmeSystemState → Prop
  | refl (st : NvmeSystemState) : RawNvmeSteps st st
  | step {s0 s1 s2 : NvmeSystemState}
      (h1 : RawNvmeStep s0 s1) (h2 : RawNvmeSteps s1 s2) :
      RawNvmeSteps s0 s2

/-! ## Section 4: Linear Invariant Preservation & Hardware Refinement Confinement -/

private theorem slot_not_in_active_of_cpuOwned {st : NvmeSystemState} {slot : DmaSlotId}
    (hsafe : LinearDmaSafe st) (hown : st.dmaTokens slot = .CpuOwned) :
    slot ∉ activeDmaSlots st := by
  rcases hsafe with ⟨_, hpend, hcomp, _, _, _, _, _⟩
  intro hmem
  simp only [activeDmaSlots, List.mem_append, List.mem_filterMap] at hmem
  rcases hmem with ⟨ps, hps, hpsSlot⟩ | ⟨cs, hcs, hcsSlot⟩
  · have hctrl := ((hpend ps hps).1 slot hpsSlot).1
    rw [hown] at hctrl; cases hctrl
  · have hctrl := hcomp cs hcs slot hcsSlot
    rw [hown] at hctrl; cases hctrl

/-- Every `LinearNvmeStep` preserves `dmaRegions` and `sq.capacity`/`cq.capacity`. -/
theorem linearNvmeStep_preserves_regions {st st' : NvmeSystemState}
    (hstep : LinearNvmeStep st st') :
    st'.dmaRegions = st.dmaRegions := by
  cases hstep with
  | cpuWriteBuf _ _ | cpuReadBuf _ | submitWrite _ _ | submitRead _ _ | submitFlush _
  | ctrlExecFlush _ _ _ _ | reapCompletion _ =>
    rfl
  | ctrlExecWrite hpend hdb hcq hown =>
    rename_i slot cid lba addr len pre post
    unfold ctrlExecWriteState
    cases isValidDmaTransfer addr len <;> rfl
  | ctrlExecRead hpend hdb hcq hown =>
    rename_i slot cid lba addr len pre post
    unfold ctrlExecReadState
    cases isValidDmaTransfer addr len
    · rfl
    · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases ((logicalSector st lba).length != SECTOR_BYTES) <;> rfl

/-- **Linear DMA Safety Preservation (single step)**:
    Every `LinearNvmeStep` preserves the full `LinearDmaSafe` invariant,
    including `NoDup (activeDmaSlots st')`, SQ/CQ capacity bounds, and doorbell
    consistency — WITHOUT any ad-hoc `hunique` hypothesis on `reapCompletion`! -/
theorem linearNvmeStep_preserves_safe {st st' : NvmeSystemState}
    (hsafe : LinearDmaSafe st) (hstep : LinearNvmeStep st st') :
    LinearDmaSafe st' := by
  rcases hsafe with ⟨hrace, hpend, hcomp, hnd, hsqEq, hdbEq, hsqCap, hcqCap⟩
  cases hstep with
  | cpuWriteBuf _ _ =>
    exact ⟨hrace, hpend, hcomp, hnd, hsqEq, hdbEq, hsqCap, hcqCap⟩
  | cpuReadBuf _ =>
    exact ⟨hrace, hpend, hcomp, hnd, hsqEq, hdbEq, hsqCap, hcqCap⟩
  | submitWrite hown hcap =>
    rename_i slot cid lba
    have hfresh : slot ∉ activeDmaSlots st :=
      slot_not_in_active_of_cpuOwned ⟨hrace, hpend, hcomp, hnd, hsqEq, hdbEq, hsqCap, hcqCap⟩ hown
    refine ⟨hrace, ?_, ?_, ?_, ?_, ?_, ?_, hcqCap⟩
    · intro ps hps
      simp only [submitWriteState] at hps ⊢
      rcases List.mem_append.mp hps with hold | hnew
      · refine ⟨fun s hs => ?_, (hpend ps hold).2⟩
        have ⟨htok, hreg⟩ := (hpend ps hold).1 s hs
        by_cases heq : s = slot
        · subst heq; exact ⟨by simp, hreg⟩
        · exact ⟨by rw [setToken_ne _ _ heq]; exact htok, hreg⟩
      · rcases List.mem_singleton.mp hnew with rfl
        refine ⟨fun s hs => ?_, fun h => by cases h⟩
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨by simp, rfl⟩
    · intro cs hcs s hs
      simp only [submitWriteState] at hcs ⊢
      by_cases heq : s = slot
      · subst heq; simp
      · rw [setToken_ne _ _ heq]; exact hcomp cs hcs s hs
    · simp only [activeDmaSlots, submitWriteState, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil]
      exact noDup_insert_fresh hnd hfresh
    · simp only [submitWriteState, List.length_append, List.length_singleton]; omega
    · rfl
    · simp only [submitWriteState, List.length_append, List.length_singleton]; omega
  | submitRead hown hcap =>
    rename_i slot cid lba
    have hfresh : slot ∉ activeDmaSlots st :=
      slot_not_in_active_of_cpuOwned ⟨hrace, hpend, hcomp, hnd, hsqEq, hdbEq, hsqCap, hcqCap⟩ hown
    refine ⟨hrace, ?_, ?_, ?_, ?_, ?_, ?_, hcqCap⟩
    · intro ps hps
      simp only [submitReadState] at hps ⊢
      rcases List.mem_append.mp hps with hold | hnew
      · refine ⟨fun s hs => ?_, (hpend ps hold).2⟩
        have ⟨htok, hreg⟩ := (hpend ps hold).1 s hs
        by_cases heq : s = slot
        · subst heq; exact ⟨by simp, hreg⟩
        · exact ⟨by rw [setToken_ne _ _ heq]; exact htok, hreg⟩
      · rcases List.mem_singleton.mp hnew with rfl
        refine ⟨fun s hs => ?_, fun h => by cases h⟩
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨by simp, rfl⟩
    · intro cs hcs s hs
      simp only [submitReadState] at hcs ⊢
      by_cases heq : s = slot
      · subst heq; simp
      · rw [setToken_ne _ _ heq]; exact hcomp cs hcs s hs
    · simp only [activeDmaSlots, submitReadState, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil]
      exact noDup_insert_fresh hnd hfresh
    · simp only [submitReadState, List.length_append, List.length_singleton]; omega
    · rfl
    · simp only [submitReadState, List.length_append, List.length_singleton]; omega
  | submitFlush hcap =>
    rename_i cid
    refine ⟨hrace, ?_, hcomp, ?_, ?_, rfl, ?_, hcqCap⟩
    · intro ps hps
      simp only [submitFlushState] at hps ⊢
      rcases List.mem_append.mp hps with hold | hnew
      · exact hpend ps hold
      · rcases List.mem_singleton.mp hnew with rfl
        exact ⟨(fun _ h => by cases h), fun _ => rfl⟩
    · simp only [activeDmaSlots, submitFlushState, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, List.append_nil]
      exact hnd
    · simp only [submitFlushState, List.length_append, List.length_singleton]; omega
    · simp only [submitFlushState, List.length_append, List.length_singleton]; omega
  | ctrlExecWrite hpending hdb hcq hown =>
    rename_i slot cid lba addr len pre post
    have hndMove : NoDup ((pre.filterMap (·.slot) ++ post.filterMap (·.slot)) ++
        (st.completedSlots.filterMap (·.2) ++ [slot])) := by
      have hnd' : NoDup ((pre.filterMap (·.slot) ++ slot :: post.filterMap (·.slot)) ++
          st.completedSlots.filterMap (·.2)) := by
        simpa [activeDmaSlots, hpending, List.filterMap_append, List.filterMap_cons] using hnd
      exact (noDup_move_middle_to_end hnd').2.2
    have hlenEq : st.pending.length = pre.length + post.length + 1 := by
      rw [hpending]; simp; omega
    have hmemOrig : ∀ ps, ps ∈ pre ++ post → ps ∈ st.pending := by
      intro ps hps
      rw [hpending]
      rcases List.mem_append.mp hps with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    unfold ctrlExecWriteState
    split
    · refine ⟨hrace, fun ps hps => hpend ps (hmemOrig ps hps), ?_, ?_, ?_, hdbEq, ?_, ?_⟩
      · intro cs hcs s hs
        rcases List.mem_append.mp hcs with hold | hnew
        · exact hcomp cs hold s hs
        · rcases List.mem_singleton.mp hnew with rfl
          simp only [Option.some.injEq] at hs; subst hs; exact hown
      · simpa [activeDmaSlots, List.filterMap_append, List.filterMap_cons] using hndMove
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
      · simp only [List.length_append, List.length_singleton]; omega
    · refine ⟨hrace, fun ps hps => hpend ps (hmemOrig ps hps), ?_, ?_, ?_, hdbEq, ?_, ?_⟩
      · intro cs hcs s hs
        rcases List.mem_append.mp hcs with hold | hnew
        · exact hcomp cs hold s hs
        · rcases List.mem_singleton.mp hnew with rfl
          simp only [Option.some.injEq] at hs; subst hs; exact hown
      · simpa [activeDmaSlots, List.filterMap_append, List.filterMap_cons] using hndMove
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
      · simp only [List.length_append, List.length_singleton]; omega
  | ctrlExecRead hpending hdb hcq hown =>
    rename_i slot cid lba addr len pre post
    have hndMove : NoDup ((pre.filterMap (·.slot) ++ post.filterMap (·.slot)) ++
        (st.completedSlots.filterMap (·.2) ++ [slot])) := by
      have hnd' : NoDup ((pre.filterMap (·.slot) ++ slot :: post.filterMap (·.slot)) ++
          st.completedSlots.filterMap (·.2)) := by
        simpa [activeDmaSlots, hpending, List.filterMap_append, List.filterMap_cons] using hnd
      exact (noDup_move_middle_to_end hnd').2.2
    have hlenEq : st.pending.length = pre.length + post.length + 1 := by
      rw [hpending]; simp; omega
    have hmemOrig : ∀ ps, ps ∈ pre ++ post → ps ∈ st.pending := by
      intro ps hps
      rw [hpending]
      rcases List.mem_append.mp hps with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    unfold ctrlExecReadState
    cases hv : isValidDmaTransfer addr len with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨hrace, fun ps hps => hpend ps (hmemOrig ps hps), ?_, ?_, ?_, hdbEq, ?_, ?_⟩
      · intro cs hcs s hs
        rcases List.mem_append.mp hcs with hold | hnew
        · exact hcomp cs hold s hs
        · rcases List.mem_singleton.mp hnew with rfl
          simp only [Option.some.injEq] at hs; subst hs; exact hown
      · simpa [activeDmaSlots, List.filterMap_append, List.filterMap_cons] using hndMove
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
      · simp only [List.length_append, List.length_singleton]; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hs : ((logicalSector st lba).length != SECTOR_BYTES) with
      | true =>
        simp only [↓reduceIte]
        refine ⟨hrace, fun ps hps => hpend ps (hmemOrig ps hps), ?_, ?_, ?_, hdbEq, ?_, ?_⟩
        · intro cs hcs s hs
          rcases List.mem_append.mp hcs with hold | hnew
          · exact hcomp cs hold s hs
          · rcases List.mem_singleton.mp hnew with rfl
            simp only [Option.some.injEq] at hs; subst hs; exact hown
        · simpa [activeDmaSlots, List.filterMap_append, List.filterMap_cons] using hndMove
        · simp only [List.length_append]; omega
        · simp only [List.length_append]; omega
        · simp only [List.length_append, List.length_singleton]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrace, fun ps hps => hpend ps (hmemOrig ps hps), ?_, ?_, ?_, hdbEq, ?_, ?_⟩
        · intro cs hcs s hs
          rcases List.mem_append.mp hcs with hold | hnew
          · exact hcomp cs hold s hs
          · rcases List.mem_singleton.mp hnew with rfl
            simp only [Option.some.injEq] at hs; subst hs; exact hown
        · simpa [activeDmaSlots, List.filterMap_append, List.filterMap_cons] using hndMove
        · simp only [List.length_append]; omega
        · simp only [List.length_append]; omega
        · simp only [List.length_append, List.length_singleton]; omega
  | ctrlExecFlush hpending hdb hcq hbar =>
    rename_i cid pre post
    have hlenEq : st.pending.length = pre.length + post.length + 1 := by
      rw [hpending]; simp; omega
    have hmemOrig : ∀ ps, ps ∈ pre ++ post → ps ∈ st.pending := by
      intro ps hps
      rw [hpending]
      rcases List.mem_append.mp hps with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    refine ⟨hrace, fun ps hps => hpend ps (hmemOrig ps hps), ?_, ?_, ?_, hdbEq, ?_, ?_⟩
    · intro cs hcs s hs
      simp only [ctrlExecFlushState] at hcs ⊢
      rcases List.mem_append.mp hcs with hold | hnew
      · exact hcomp cs hold s hs
      · rcases List.mem_singleton.mp hnew with rfl; cases hs
    · have hactEq : activeDmaSlots (ctrlExecFlushState st cid (pre ++ post)) = activeDmaSlots st := by
        simp [activeDmaSlots, ctrlExecFlushState, hpending, List.filterMap_append]
      rw [hactEq]; exact hnd
    · simp only [ctrlExecFlushState, List.length_append]; omega
    · simp only [ctrlExecFlushState, List.length_append]; omega
    · simp only [ctrlExecFlushState, List.length_append, List.length_singleton]; omega
  | reapCompletion hhead =>
    rename_i cid mSlot rest
    have hcompLen : rest.length ≤ st.cq.capacity := by
      rw [hhead] at hcqCap; simp at hcqCap; omega
    cases mSlot with
    | none =>
      refine ⟨hrace, hpend, ?_, ?_, hsqEq, hdbEq, hsqCap, hcompLen⟩
      · intro cs hcs s hs
        exact hcomp cs (by rw [hhead]; exact List.mem_cons_of_mem _ hcs) s hs
      · simpa [activeDmaSlots, reapCompletionState, hhead] using hnd
    | some slot =>
      have hnd' : NoDup (st.pending.filterMap (·.slot) ++ slot :: rest.filterMap (·.2)) := by
        simpa [activeDmaSlots, hhead, List.filterMap_cons] using hnd
      have ⟨hnotPend, hnotRest, hndRest⟩ := noDup_remove_middle_comp hnd'
      refine ⟨hrace, ?_, ?_, hndRest, hsqEq, hdbEq, hsqCap, hcompLen⟩
      · intro ps hps
        simp only [reapCompletionState]
        refine ⟨fun s hs => ?_, (hpend ps hps).2⟩
        have hne : s ≠ slot := by
          intro heq; subst heq
          exact hnotPend (List.mem_filterMap.mpr ⟨ps, hps, hs⟩)
        have ⟨htok, hreg⟩ := (hpend ps hps).1 s hs
        exact ⟨by rw [setToken_ne _ _ hne]; exact htok, hreg⟩
      · intro cs hcs s hs
        simp only [reapCompletionState]
        have hne : s ≠ slot := by
          intro heq; subst heq
          exact hnotRest (List.mem_filterMap.mpr ⟨cs, hcs, hs⟩)
        rw [setToken_ne _ _ hne]
        exact hcomp cs (by rw [hhead]; exact List.mem_cons_of_mem _ hcs) s hs

/-- Multi-step preservation of `LinearDmaSafe`. -/
theorem linearNvmeSteps_preserves_safe {st st' : NvmeSystemState}
    (hsafe : LinearDmaSafe st) (hsteps : LinearNvmeSteps st st') :
    LinearDmaSafe st' := by
  induction hsteps with
  | refl _ => exact hsafe
  | step h1 _ ih => exact ih (linearNvmeStep_preserves_safe hsafe h1)

/-- Helper: if a slot `slot` is `CpuOwned`, its DMA region does NOT overlap ANY
    pending DMA command under `ValidDmaRegions` + `LinearDmaSafe`. -/
private theorem no_overlap_cpuOwned_pending {st : NvmeSystemState} {slot : DmaSlotId}
    (hvalid : ValidDmaRegions st.dmaRegions)
    (hsafe : LinearDmaSafe st)
    (hown : st.dmaTokens slot = .CpuOwned) :
    overlapsAnyPendingDma st.pending (st.dmaRegions slot).1 (st.dmaRegions slot).2 = false := by
  rcases hsafe with ⟨_, hpend, _, _, _, _, _, _⟩
  simp only [overlapsAnyPendingDma, List.any_eq_false]
  intro ps hps
  cases hs : ps.slot with
  | none =>
    have hnone := (hpend ps hps).2 hs
    rw [hnone]; simp
  | some s' =>
    have ⟨hctrl, hrange⟩ := (hpend ps hps).1 s' hs
    have hne : slot ≠ s' := by
      intro heq; subst heq; rw [hown] at hctrl; cases hctrl
    rw [hrange]
    have hdisj := hvalid.2 slot s' hne
    simp [rangesOverlap_eq_false_of_disjoint hdisj]

/-- Helper: if `st.pending = pre ++ ps :: post` with `ps.slot = some slot`, then
    `ps`'s DMA region does NOT overlap ANY other pending command in `pre ++ post`
    under `ValidDmaRegions` + `LinearDmaSafe`! -/
private theorem no_overlap_other_pending {st : NvmeSystemState} {slot : DmaSlotId}
    {cmd : NvmeCmd} {pre post : List PendingSubmission}
    (hvalid : ValidDmaRegions st.dmaRegions)
    (hsafe : LinearDmaSafe st)
    (hpending : st.pending = pre ++ { slot := some slot, cmd := cmd } :: post)
    {addr : Word} {len : Nat}
    (hrange : cmd.dmaRange = some (addr, len)) :
    overlapsAnyPendingDma (pre ++ post) addr len = false := by
  rcases hsafe with ⟨_, hpend, _, hnd, _, _, _, _⟩
  have hcurIn : { slot := some slot, cmd := cmd } ∈ st.pending := by
    rw [hpending]; simp
  have hcurReg : some (addr, len) = some (st.dmaRegions slot) := by
    rw [← hrange]; exact ((hpend _ hcurIn).1 slot rfl).2
  injection hcurReg with hregEq
  have hnd' : NoDup ((pre.filterMap (·.slot) ++ slot :: post.filterMap (·.slot)) ++
      st.completedSlots.filterMap (·.2)) := by
    simpa [activeDmaSlots, hpending, List.filterMap_append, List.filterMap_cons] using hnd
  have hnotOther : slot ∉ pre.filterMap (·.slot) ++ post.filterMap (·.slot) :=
    (noDup_move_middle_to_end hnd').1
  simp only [overlapsAnyPendingDma, List.any_eq_false]
  intro ps hps
  have hpsIn : ps ∈ st.pending := by
    rw [hpending]
    rcases List.mem_append.mp hps with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
  cases hs : ps.slot with
  | none =>
    have hnone := (hpend ps hpsIn).2 hs
    rw [hnone]; simp
  | some s' =>
    have hne : slot ≠ s' := by
      intro heq; subst heq
      have hmemFM : slot ∈ (pre ++ post).filterMap (·.slot) :=
        List.mem_filterMap.mpr ⟨ps, hps, hs⟩
      rw [List.filterMap_append] at hmemFM
      exact hnotOther hmemFM
    have hpsRange := ((hpend ps hpsIn).1 s' hs).2
    rw [hpsRange]
    have hdisj := hvalid.2 slot s' hne
    have hpair : (addr, len) = st.dmaRegions slot := hregEq
    have hdisj' : dmaRegionsDisjoint (addr, len) (st.dmaRegions s') := by
      rw [hpair]; exact hdisj
    simp [rangesOverlap_eq_false_of_disjoint hdisj']

/-- **Single-Step Hardware Refinement Theorem**:
    Every `LinearNvmeStep` starting from `ValidDmaRegions` and `LinearDmaSafe`
    refines an unrestricted `RawNvmeStep` to the EXACT SAME state (with zero
    overlapping byte accesses and `dmaRaceOccurred = false`)! -/
theorem linearNvmeStep_refines_raw {st st' : NvmeSystemState}
    (hvalid : ValidDmaRegions st.dmaRegions)
    (hsafe : LinearDmaSafe st)
    (hstep : LinearNvmeStep st st') :
    RawNvmeStep st st' := by
  cases hstep with
  | cpuWriteBuf hown hlen =>
    rename_i slot data
    have hnoOv := no_overlap_cpuOwned_pending hvalid hsafe hown
    have hr := RawNvmeStep.rawCpuWrite (st := st) (addr := (st.dmaRegions slot).1) (data := data)
    have hstateEq :
        { st with
          hostMem := writeBytes st.hostMem (st.dmaRegions slot).1 data
          dmaRaceOccurred := st.dmaRaceOccurred ||
            overlapsAnyPendingDma st.pending (st.dmaRegions slot).1 data.length } =
        { st with hostMem := writeBytes st.hostMem (st.dmaRegions slot).1 data } := by
      rw [hlen, hnoOv, Bool.or_false]
    rwa [hstateEq] at hr
  | cpuReadBuf hown =>
    rename_i slot
    have hnoOv := no_overlap_cpuOwned_pending hvalid hsafe hown
    have hr := RawNvmeStep.rawCpuRead (st := st)
      (addr := (st.dmaRegions slot).1) (len := (st.dmaRegions slot).2)
    have hstateEq :
        { st with
          dmaRaceOccurred := st.dmaRaceOccurred ||
            overlapsAnyPendingDma st.pending (st.dmaRegions slot).1 (st.dmaRegions slot).2 } = st := by
      rw [hnoOv, Bool.or_false]
    rwa [hstateEq] at hr
  | submitWrite _ hcap =>
    exact RawNvmeStep.rawSubmitWrite hcap
  | submitRead _ hcap =>
    exact RawNvmeStep.rawSubmitRead hcap
  | submitFlush hcap =>
    exact RawNvmeStep.rawSubmitFlush hcap
  | ctrlExecWrite hpending hdb hcq hown =>
    rename_i slot cid lba addr len pre post
    have hnoOv := no_overlap_other_pending hvalid hsafe hpending (addr := addr) (len := len) rfl
    have hr := RawNvmeStep.rawCtrlExecWrite hpending hdb hcq
    have hraceEq : (ctrlExecWriteState st slot cid lba addr len (pre ++ post)).dmaRaceOccurred =
        st.dmaRaceOccurred := by
      unfold ctrlExecWriteState; cases isValidDmaTransfer addr len <;> rfl
    have hstateEq :
        { ctrlExecWriteState st slot cid lba addr len (pre ++ post) with
          dmaRaceOccurred := st.dmaRaceOccurred || overlapsAnyPendingDma (pre ++ post) addr len } =
        ctrlExecWriteState st slot cid lba addr len (pre ++ post) := by
      rw [hnoOv, Bool.or_false, ← hraceEq]
    rwa [hstateEq] at hr
  | ctrlExecRead hpending hdb hcq hown =>
    rename_i slot cid lba addr len pre post
    have hnoOv := no_overlap_other_pending hvalid hsafe hpending (addr := addr) (len := len) rfl
    have hr := RawNvmeStep.rawCtrlExecRead hpending hdb hcq
    have hraceEq : (ctrlExecReadState st slot cid lba addr len (pre ++ post)).dmaRaceOccurred =
        st.dmaRaceOccurred := by
      unfold ctrlExecReadState
      cases isValidDmaTransfer addr len
      · rfl
      · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases ((logicalSector st lba).length != SECTOR_BYTES) <;> rfl
    have hstateEq :
        { ctrlExecReadState st slot cid lba addr len (pre ++ post) with
          dmaRaceOccurred := st.dmaRaceOccurred || overlapsAnyPendingDma (pre ++ post) addr len } =
        ctrlExecReadState st slot cid lba addr len (pre ++ post) := by
      rw [hnoOv, Bool.or_false, ← hraceEq]
    rwa [hstateEq] at hr
  | ctrlExecFlush hpending hdb hcq hbarrier =>
    exact RawNvmeStep.rawCtrlExecFlush hpending hdb hcq hbarrier
  | reapCompletion hhead =>
    exact RawNvmeStep.rawReapCompletion hhead

/-- **Flagship Confinement / Refinement Theorem (`linear_discipline_prevents_raw_dma_race`)**:
    Every multi-step linear driver execution `LinearNvmeSteps s0 sFinal` starting
    from pairwise spatially disjoint `ValidDmaRegions` and `LinearDmaSafe s0`
    refines an unrestricted hardware `RawNvmeSteps s0 sFinal` execution with
    `LinearDmaSafe sFinal` and **`dmaRaceOccurred = false`**! -/
theorem linear_discipline_prevents_raw_dma_race {s0 sFinal : NvmeSystemState}
    (hvalid : ValidDmaRegions s0.dmaRegions)
    (hsafe0 : LinearDmaSafe s0)
    (hsteps : LinearNvmeSteps s0 sFinal) :
    RawNvmeSteps s0 sFinal ∧ LinearDmaSafe sFinal ∧ sFinal.dmaRaceOccurred = false := by
  induction hsteps with
  | refl s => exact ⟨.refl s, hsafe0, hsafe0.1⟩
  | step h1 hrest ih =>
    rename_i sA sB sC
    have hraw1 := linearNvmeStep_refines_raw hvalid hsafe0 h1
    have hsafe1 := linearNvmeStep_preserves_safe hsafe0 h1
    have hvalid1 : ValidDmaRegions sB.dmaRegions := by
      rw [linearNvmeStep_preserves_regions h1]; exact hvalid
    have ⟨hrawRest, hsafeF, hraceF⟩ := ih hvalid1 hsafe1
    exact ⟨.step hraw1 hrawRest, hsafeF, hraceF⟩

/-! ## Section 5: Labelled Execution Traces & Universal (`∀`) Post-Flush Durability -/

/-- Observable event labels for every `LinearNvmeStep`. -/
inductive NvmeEvent where
  | cpuWriteBuf    (slot : DmaSlotId)
  | cpuReadBuf     (slot : DmaSlotId)
  | submitWrite    (slot : DmaSlotId) (cid : Nat) (lba : Lba)
  | submitRead     (slot : DmaSlotId) (cid : Nat) (lba : Lba)
  | submitFlush    (cid : Nat)
  | ctrlExecWriteOk  (slot : DmaSlotId) (cid : Nat) (lba : Lba) (payload : List (BitVec 8))
  | ctrlExecWriteErr (slot : DmaSlotId) (cid : Nat) (lba : Lba)
  | ctrlExecReadOk   (slot : DmaSlotId) (cid : Nat) (lba : Lba)
  | ctrlExecReadErr  (slot : DmaSlotId) (cid : Nat) (lba : Lba)
  | ctrlExecFlush  (cid : Nat)
  | reapCompletion (cid : Nat) (slot : Option DmaSlotId)
  deriving DecidableEq, BEq, Repr

/-- Exact event-labelled linear NVMe transition relation (bijective with `LinearNvmeStep`). -/
inductive LinearNvmeStepL : NvmeSystemState → NvmeEvent → NvmeSystemState → Prop
  | cpuWriteBuf {st : NvmeSystemState} {slot : DmaSlotId} {data : List (BitVec 8)}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hlen : data.length = (st.dmaRegions slot).2) :
      LinearNvmeStepL st (.cpuWriteBuf slot)
        { st with hostMem := writeBytes st.hostMem (st.dmaRegions slot).1 data }

  | cpuReadBuf {st : NvmeSystemState} {slot : DmaSlotId}
      (hown : st.dmaTokens slot = .CpuOwned) :
      LinearNvmeStepL st (.cpuReadBuf slot) st

  | submitWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hcap : st.pending.length < st.sq.capacity) :
      LinearNvmeStepL st (.submitWrite slot cid lba) (submitWriteState st slot cid lba)

  | submitRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hcap : st.pending.length < st.sq.capacity) :
      LinearNvmeStepL st (.submitRead slot cid lba) (submitReadState st slot cid lba)

  | submitFlush {st : NvmeSystemState} {cid : Nat}
      (hcap : st.pending.length < st.sq.capacity) :
      LinearNvmeStepL st (.submitFlush cid) (submitFlushState st cid)

  | ctrlExecWriteOk {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .write cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hown : st.dmaTokens slot = .ControllerOwned)
      (hvalidXfer : isValidDmaTransfer addr len = true) :
      LinearNvmeStepL st (.ctrlExecWriteOk slot cid lba (readBytes st.hostMem addr len))
        (ctrlExecWriteState st slot cid lba addr len (pre ++ post))

  | ctrlExecWriteErr {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .write cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hown : st.dmaTokens slot = .ControllerOwned)
      (hbadXfer : isValidDmaTransfer addr len = false) :
      LinearNvmeStepL st (.ctrlExecWriteErr slot cid lba)
        (ctrlExecWriteState st slot cid lba addr len (pre ++ post))

  | ctrlExecReadOk {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .read cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hown : st.dmaTokens slot = .ControllerOwned)
      (hvalidXfer : isValidDmaTransfer addr len = true)
      (hsecLen : (logicalSector st lba).length = SECTOR_BYTES) :
      LinearNvmeStepL st (.ctrlExecReadOk slot cid lba)
        (ctrlExecReadState st slot cid lba addr len (pre ++ post))

  | ctrlExecReadErr {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := some slot, cmd := .read cid lba addr len } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hown : st.dmaTokens slot = .ControllerOwned)
      (hbad : isValidDmaTransfer addr len = false ∨ (logicalSector st lba).length ≠ SECTOR_BYTES) :
      LinearNvmeStepL st (.ctrlExecReadErr slot cid lba)
        (ctrlExecReadState st slot cid lba addr len (pre ++ post))

  | ctrlExecFlush {st : NvmeSystemState} {cid : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := none, cmd := .flush cid } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity)
      (hbarrier : ∀ ps ∈ pre, ps.cmd.isWrite = false) :
      LinearNvmeStepL st (.ctrlExecFlush cid) (ctrlExecFlushState st cid (pre ++ post))

  | reapCompletion {st : NvmeSystemState} {cid : Nat} {mSlot : Option DmaSlotId}
      {rest : List (Nat × Option DmaSlotId)}
      (hhead : st.completedSlots = (cid, mSlot) :: rest) :
      LinearNvmeStepL st (.reapCompletion cid mSlot) (reapCompletionState st mSlot rest)

/-- Multi-step labelled execution trace. -/
inductive LinearNvmeTrace : NvmeSystemState → List NvmeEvent → NvmeSystemState → Prop
  | refl (st : NvmeSystemState) : LinearNvmeTrace st [] st
  | step {s0 s1 s2 : NvmeSystemState} {ev : NvmeEvent} {tr : List NvmeEvent}
      (h1 : LinearNvmeStepL s0 ev s1) (h2 : LinearNvmeTrace s1 tr s2) :
      LinearNvmeTrace s0 (ev :: tr) s2

/-- Exact equivalence between unlabelled `LinearNvmeStep` and labelled `LinearNvmeStepL`. -/
theorem linearNvmeStep_iff_labelled {s s' : NvmeSystemState} :
    LinearNvmeStep s s' ↔ ∃ ev, LinearNvmeStepL s ev s' := by
  constructor
  · intro h
    cases h with
    | cpuWriteBuf hown hlen => exact ⟨_, .cpuWriteBuf hown hlen⟩
    | cpuReadBuf hown => exact ⟨_, .cpuReadBuf hown⟩
    | submitWrite hown hcap => exact ⟨_, .submitWrite hown hcap⟩
    | submitRead hown hcap => exact ⟨_, .submitRead hown hcap⟩
    | submitFlush hcap => exact ⟨_, .submitFlush hcap⟩
    | ctrlExecWrite hpend hdb hcq hown =>
      rename_i slot cid lba addr len pre post
      cases hv : isValidDmaTransfer addr len with
      | true  => exact ⟨_, .ctrlExecWriteOk hpend hdb hcq hown hv⟩
      | false => exact ⟨_, .ctrlExecWriteErr hpend hdb hcq hown hv⟩
    | ctrlExecRead hpend hdb hcq hown =>
      rename_i slot cid lba addr len pre post
      cases hv : isValidDmaTransfer addr len with
      | false => exact ⟨_, .ctrlExecReadErr hpend hdb hcq hown (Or.inl hv)⟩
      | true =>
        by_cases hlen : (logicalSector s lba).length = SECTOR_BYTES
        · exact ⟨_, .ctrlExecReadOk hpend hdb hcq hown hv hlen⟩
        · exact ⟨_, .ctrlExecReadErr hpend hdb hcq hown (Or.inr hlen)⟩
    | ctrlExecFlush hpend hdb hcq hbar => exact ⟨_, .ctrlExecFlush hpend hdb hcq hbar⟩
    | reapCompletion hhead => exact ⟨_, .reapCompletion hhead⟩
  · rintro ⟨ev, h⟩
    cases h with
    | cpuWriteBuf hown hlen => exact .cpuWriteBuf hown hlen
    | cpuReadBuf hown => exact .cpuReadBuf hown
    | submitWrite hown hcap => exact .submitWrite hown hcap
    | submitRead hown hcap => exact .submitRead hown hcap
    | submitFlush hcap => exact .submitFlush hcap
    | ctrlExecWriteOk hpend hdb hcq hown _ => exact .ctrlExecWrite hpend hdb hcq hown
    | ctrlExecWriteErr hpend hdb hcq hown _ => exact .ctrlExecWrite hpend hdb hcq hown
    | ctrlExecReadOk hpend hdb hcq hown _ _ => exact .ctrlExecRead hpend hdb hcq hown
    | ctrlExecReadErr hpend hdb hcq hown _ => exact .ctrlExecRead hpend hdb hcq hown
    | ctrlExecFlush hpend hdb hcq hbar => exact .ctrlExecFlush hpend hdb hcq hbar
    | reapCompletion hhead => exact .reapCompletion hhead

theorem linearNvmeSteps_iff_trace {s s' : NvmeSystemState} :
    LinearNvmeSteps s s' ↔ ∃ tr, LinearNvmeTrace s tr s' := by
  constructor
  · intro h
    induction h with
    | refl s => exact ⟨[], .refl s⟩
    | step h1 _ ih =>
      obtain ⟨ev, h1L⟩ := linearNvmeStep_iff_labelled.mp h1
      obtain ⟨tr, htr⟩ := ih
      exact ⟨ev :: tr, .step h1L htr⟩
  · rintro ⟨tr, h⟩
    induction h with
    | refl s => exact .refl s
    | step h1 _ ih => exact .step (linearNvmeStep_iff_labelled.mpr ⟨_, h1⟩) ih

/-- Predicate stating that NO successful DMA write to `lba` completed during `tr`. -/
def NoWriteCompletedTo (lba : Lba) (tr : List NvmeEvent) : Prop :=
  ∀ slot cid payload, NvmeEvent.ctrlExecWriteOk slot cid lba payload ∉ tr

private theorem linearNvmeStepL_preserves_logicalSector {s s' : NvmeSystemState}
    {ev : NvmeEvent} {lba : Lba}
    (hstep : LinearNvmeStepL s ev s')
    (hnoW : ∀ slot cid payload, ev ≠ .ctrlExecWriteOk slot cid lba payload) :
    logicalSector s' lba = logicalSector s lba := by
  cases hstep with
  | cpuWriteBuf _ _ | cpuReadBuf _ | submitWrite _ _ | submitRead _ _ | submitFlush _
  | reapCompletion _ =>
    rfl
  | ctrlExecWriteOk hpend hdb hcq hown hvalidXfer =>
    rename_i slot cid lba' addr len pre post
    have hne : lba ≠ lba' := by
      intro heq; subst heq
      exact hnoW slot cid (readBytes s.hostMem addr len) rfl
    simp [logicalSector, ctrlExecWriteState, hvalidXfer, setVolatileCache_ne _ _ hne]
  | ctrlExecWriteErr hpend hdb hcq hown hbadXfer =>
    simp [logicalSector, ctrlExecWriteState, hbadXfer]
  | ctrlExecReadOk hpend hdb hcq hown hvalidXfer hsecLen =>
    rename_i slot cid lba' addr len pre post
    unfold ctrlExecReadState
    simp only [hvalidXfer, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsecLen, bne_self_eq_false]
    rfl
  | ctrlExecReadErr hpend hdb hcq hown hbad =>
    rename_i slot cid lba' addr len pre post
    unfold ctrlExecReadState
    cases isValidDmaTransfer addr len
    · rfl
    · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases ((logicalSector s lba').length != SECTOR_BYTES) <;> rfl
  | ctrlExecFlush _ _ _ _ =>
    simp only [logicalSector, ctrlExecFlushState, flushCacheToNand]

private theorem linearNvmeTrace_preserves_logicalSector {s0 s1 : NvmeSystemState}
    {tr : List NvmeEvent} {lba : Lba}
    (htr : LinearNvmeTrace s0 tr s1) (hnoW : NoWriteCompletedTo lba tr) :
    logicalSector s1 lba = logicalSector s0 lba := by
  induction htr with
  | refl _ => rfl
  | step h1 hrest ih =>
    rename_i sa sb sc ev rest
    have hnoHead : ∀ slot cid p, ev ≠ NvmeEvent.ctrlExecWriteOk slot cid lba p := by
      intro slot cid p heq
      exact hnoW slot cid p (by rw [← heq]; exact List.mem_cons_self ..)
    have hnoTail : NoWriteCompletedTo lba rest := fun slot cid p hm =>
      hnoW slot cid p (List.mem_cons_of_mem _ hm)
    rw [ih hnoTail, linearNvmeStepL_preserves_logicalSector h1 hnoHead]

private theorem linearNvmeTrace_preserves_durable_nand {s0 s1 : NvmeSystemState}
    {tr : List NvmeEvent} {lba : Lba} {payload : List (BitVec 8)}
    (htr : LinearNvmeTrace s0 tr s1)
    (hnoW : NoWriteCompletedTo lba tr)
    (hnand0 : s0.nandMedia lba = payload)
    (hlog0 : logicalSector s0 lba = payload) :
    s1.nandMedia lba = payload ∧ logicalSector s1 lba = payload := by
  induction htr with
  | refl _ => exact ⟨hnand0, hlog0⟩
  | step h1 hrest ih =>
    rename_i sa sb sc ev rest
    have hnoHead : ∀ slot cid p, ev ≠ NvmeEvent.ctrlExecWriteOk slot cid lba p := by
      intro slot cid p heq
      exact hnoW slot cid p (by rw [← heq]; exact List.mem_cons_self ..)
    have hnoTail : NoWriteCompletedTo lba rest := fun slot cid p hm =>
      hnoW slot cid p (List.mem_cons_of_mem _ hm)
    have hlog1 : logicalSector sb lba = payload := by
      rw [linearNvmeStepL_preserves_logicalSector h1 hnoHead, hlog0]
    have hnand1 : sb.nandMedia lba = payload := by
      cases h1 with
      | cpuWriteBuf _ _ | cpuReadBuf _ | submitWrite _ _ | submitRead _ _ | submitFlush _
      | reapCompletion _ => exact hnand0
      | ctrlExecWriteOk hpend hdb hcq hown hvalidXfer =>
        simp [ctrlExecWriteState, hvalidXfer, hnand0]
      | ctrlExecWriteErr hpend hdb hcq hown hbadXfer =>
        simp [ctrlExecWriteState, hbadXfer, hnand0]
      | ctrlExecReadOk hpend hdb hcq hown hvalidXfer hsecLen =>
        rename_i slot cid lba' addr len pre post
        unfold ctrlExecReadState
        simp only [hvalidXfer, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsecLen, bne_self_eq_false]
        exact hnand0
      | ctrlExecReadErr hpend hdb hcq hown hbad =>
        rename_i slot cid lba' addr len pre post
        unfold ctrlExecReadState
        cases isValidDmaTransfer addr len
        · exact hnand0
        · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases ((logicalSector sa lba').length != SECTOR_BYTES) <;> exact hnand0
      | ctrlExecFlush _ _ _ _ =>
        simpa [ctrlExecFlushState, flushCacheToNand, logicalSector] using hlog0
    exact ih hnoTail hnand1 hlog1

/-- **Flagship Universal (`∀`) Post-Flush Power-Loss Durability Theorem
    (`nvme_universal_flush_durability`)**:
    For EVERY initial state `s0`, EVERY reachable multi-step execution
    `s0 ─trPre→ sW0 ─ctrlExecWriteOk slot cidW lba payload→ sW1 ─trMid→ sF0 ─ctrlExecFlush cidF→ sF1 ─trPost→ sFinal`
    (with arbitrary non-FIFO controller reordering, concurrent reads/writes to
    other LBAs, arbitrary subsequent flushes, and arbitrary completions) where NO
    subsequent successful write to `lba` completes in `trMid ++ trPost`, EVERY
    subsequent catastrophic `nvmePowerLoss` preserves:
    `(nvmePowerLoss sFinal).nandMedia lba = payload`! -/
theorem nvme_universal_flush_durability
    {s0 sW0 sW1 sF0 sF1 sFinal : NvmeSystemState}
    {trPre trMid trPost : List NvmeEvent}
    {slot : DmaSlotId} {cidW cidF : Nat} {lba : Lba} {payload : List (BitVec 8)}
    (_hpre  : LinearNvmeTrace s0 trPre sW0)
    (hwrite : LinearNvmeStepL sW0 (.ctrlExecWriteOk slot cidW lba payload) sW1)
    (hmid   : LinearNvmeTrace sW1 trMid sF0)
    (hflush : LinearNvmeStepL sF0 (.ctrlExecFlush cidF) sF1)
    (hpost  : LinearNvmeTrace sF1 trPost sFinal)
    (hnoMid  : NoWriteCompletedTo lba trMid)
    (hnoPost : NoWriteCompletedTo lba trPost) :
    (nvmePowerLoss sFinal).nandMedia lba = payload := by
  have hlogW1 : logicalSector sW1 lba = payload := by
    cases hwrite with
    | ctrlExecWriteOk _ _ _ _ hvalidXfer =>
      simp [logicalSector, ctrlExecWriteState, hvalidXfer, setVolatileCache_same]
  have hlogF0 : logicalSector sF0 lba = payload := by
    rw [linearNvmeTrace_preserves_logicalSector hmid hnoMid, hlogW1]
  have hnandF1 : sF1.nandMedia lba = payload := by
    cases hflush with
    | ctrlExecFlush _ _ _ _ =>
      simpa [ctrlExecFlushState, flushCacheToNand, logicalSector] using hlogF0
  have hlogF1 : logicalSector sF1 lba = payload := by
    cases hflush with
    | ctrlExecFlush _ _ _ _ =>
      simpa [logicalSector, ctrlExecFlushState, flushCacheToNand] using hlogF0
  have ⟨hnandFinal, _⟩ := linearNvmeTrace_preserves_durable_nand hpost hnoPost hnandF1 hlogF1
  simpa [nvmePowerLoss, NvmeSystemState.init] using hnandFinal

/-! ## Section 5B: Genuine Submission-Order Flush Barrier & Durability Theorem -/

private theorem list_sub_before_unique {α : Type} (x : α) (a b c d : List α)
    (heq : a ++ x :: b = c ++ x :: d) (hnc : x ∉ c) :
    ∀ e, e ∈ c → e ∈ a := by
  induction c generalizing a with
  | nil => intro e he; cases he
  | cons y ys ih =>
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self ..) hnc
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · rw [← heq.1]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih zs heq.2 (fun hm => hnc (List.mem_cons_of_mem _ hm)) e he')

/-- Negative Flush-Barrier Enforcement (`nvme_flush_cannot_overtake_earlier_pending_write`):
    If a pending write `w` strictly precedes a unique pending flush `f = .flush cidF` in
    submission order (`st.pending = l1 ++ w :: l2 ++ f :: l3`), NO `LinearNvmeStepL` can
    execute `.ctrlExecFlush cidF` until that write has been processed! -/
theorem nvme_flush_cannot_overtake_earlier_pending_write
    {st s' : NvmeSystemState} {cidF : Nat} {w : PendingSubmission}
    {l1 l2 l3 : List PendingSubmission}
    (hp : st.pending = l1 ++ w :: l2 ++ { slot := none, cmd := .flush cidF } :: l3)
    (hw : w.cmd.isWrite = true)
    (huniq : { slot := none, cmd := .flush cidF } ∉ l1 ++ w :: l2) :
    ¬ LinearNvmeStepL st (.ctrlExecFlush cidF) s' := by
  intro hstep
  cases hstep with
  | ctrlExecFlush hpend hdb hcq hbarrier =>
    rename_i pre post
    have heq : pre ++ { slot := none, cmd := .flush cidF } :: post =
        (l1 ++ w :: l2) ++ { slot := none, cmd := .flush cidF } :: l3 := by
      rw [← hpend, hp, List.append_assoc]
    have hmemPre : w ∈ pre :=
      list_sub_before_unique _ pre post (l1 ++ w :: l2) l3 heq huniq w (by simp)
    have hfalse := hbarrier w hmemPre
    rw [hw] at hfalse
    cases hfalse

private theorem list_remove_preserves_order_unique {α : Type} [DecidableEq α]
    {w f z : α} {l1 l2 l3 pre post : List α}
    (heq : pre ++ z :: post = l1 ++ w :: l2 ++ f :: l3)
    (hnf12 : f ∉ l1 ++ w :: l2) (hnf3 : f ∉ l3)
    (hzw : z ≠ w) (hzf : z ≠ f) :
    ∃ l1' l2' l3', pre ++ post = l1' ++ w :: l2' ++ f :: l3' ∧
      f ∉ l1' ++ w :: l2' ∧ f ∉ l3' := by
  induction pre generalizing l1 l2 l3 with
  | nil =>
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd heq.1 hzw
    | cons a l1' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      refine ⟨l1', l2, l3, by simpa using heq.2, ?_, hnf3⟩
      intro hm; exact hnf12 (List.mem_cons_of_mem a hm)
  | cons p pre' ih =>
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hwf : f ≠ w := fun h => hnf12 (by rw [h]; simp)
      have hnf2 : f ∉ l2 := fun hm => hnf12 (by simp [hm])
      have hrem2 : ∀ (pre' l2 l3 : List α), pre' ++ z :: post = l2 ++ f :: l3 →
          f ∉ l2 → f ∉ l3 → z ≠ f →
          ∃ l2' l3', pre' ++ post = l2' ++ f :: l3' ∧ f ∉ l2' ∧ f ∉ l3' := by
        intro pre'
        induction pre' with
        | nil =>
          intro l2 l3 h hnf2' hnf3' hzf'
          cases l2 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            exact absurd h.1 hzf'
          | cons b l2' =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            refine ⟨l2', l3, by simpa using h.2, ?_, hnf3'⟩
            intro hm; exact hnf2' (List.mem_cons_of_mem b hm)
        | cons q qs ih2 =>
          intro l2 l3 h hnf2' hnf3' hzf'
          cases l2 with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            refine ⟨[], qs ++ post, by rw [← h.1]; simp, by simp, ?_⟩
            intro hm; apply hnf3'; rw [← h.2]
            rcases List.mem_append.mp hm with hm1 | hm2
            · exact List.mem_append_left _ hm1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2)
          | cons b l2' =>
            simp only [List.cons_append, List.cons.injEq] at h
            have hbf : f ≠ b := fun he => hnf2' (by rw [he]; exact List.mem_cons_self ..)
            have hnf2'' : f ∉ l2' := fun hm => hnf2' (List.mem_cons_of_mem b hm)
            obtain ⟨l2'', l3'', heq2, hn2'', hn3''⟩ := ih2 l2' l3 h.2 hnf2'' hnf3' hzf'
            refine ⟨b :: l2'', l3'', by simp [h.1, heq2], ?_, hn3''⟩
            intro hm; rcases List.mem_cons.mp hm with hfb | hml
            · exact hbf hfb
            · exact hn2'' hml
      obtain ⟨l2', l3', h23, hnf2', hnf3'⟩ := hrem2 pre' l2 l3 heq.2 hnf2 hnf3 hzf
      refine ⟨[], l2', l3', by simp [heq.1, h23], ?_, hnf3'⟩
      intro hm; simp only [List.nil_append, List.mem_cons] at hm
      rcases hm with hfw | hm2
      · exact hwf hfw
      · exact hnf2' hm2
    | cons a l1' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have haf : f ≠ a := fun h => hnf12 (by rw [h]; simp)
      have hnf12' : f ∉ l1' ++ w :: l2 := fun hm => hnf12 (List.mem_cons_of_mem a hm)
      obtain ⟨l1'', l2'', l3'', hrest, hn12'', hn3''⟩ :=
        ih (l1 := l1') (l2 := l2) (l3 := l3) heq.2 hnf12' hnf3
      refine ⟨a :: l1'', l2'', l3'', by simp [heq.1, hrest], ?_, hn3''⟩
      intro hm; simp only [List.cons_append, List.mem_cons] at hm
      rcases hm with hfa | hm'
      · exact haf hfa
      · exact hn12'' hm'

private theorem pending_remove_preserves_not_mem {α : Type} {x y : α} {pre post : List α}
    (h : x ∉ pre ++ y :: post) : x ∉ pre ++ post := by
  intro hm; apply h
  rcases List.mem_append.mp hm with h1 | h2
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

private theorem pending_remove_preserves_mem {α : Type} {x y : α} {pre post : List α}
    (hmem : x ∈ pre ++ y :: post) (hne : x ≠ y) : x ∈ pre ++ post := by
  rcases List.mem_append.mp hmem with h1 | h2
  · exact List.mem_append_left _ h1
  · rcases List.mem_cons.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact List.mem_append_right _ h2'

/-- Helper: while `wPs = { slot := some slot, cmd := .write cidW lba addr len }` is pending,
    ANY `LinearNvmeStepL` that does NOT execute `wPs` preserves `readBytes hostMem addr len`
    (under `ValidDmaRegions` and `LinearDmaSafe`)! -/
private theorem stepL_preserves_pending_write_buf
    {st st' : NvmeSystemState} {ev : NvmeEvent}
    {slot : DmaSlotId} {cidW : Nat} {lba : Lba}
    (hvalid : ValidDmaRegions st.dmaRegions)
    (hsafe : LinearDmaSafe st)
    (hmem : { slot := some slot, cmd := .write cidW lba (st.dmaRegions slot).1 (st.dmaRegions slot).2 } ∈ st.pending)
    (hstep : LinearNvmeStepL st ev st') :
    readBytes st'.hostMem (st.dmaRegions slot).1 (st.dmaRegions slot).2 =
    readBytes st.hostMem (st.dmaRegions slot).1 (st.dmaRegions slot).2 := by
  have hslotReg : RAM_BASE.toNat ≤ (st.dmaRegions slot).1.toNat ∧
      (st.dmaRegions slot).1.toNat + (st.dmaRegions slot).2 ≤ RAM_END.toNat := hvalid.1 slot
  have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
  have hslotBound : (st.dmaRegions slot).1.toNat + (st.dmaRegions slot).2 ≤ 2 ^ 64 := by omega
  have hctrl : st.dmaTokens slot = .ControllerOwned := (hsafe.2.1 _ hmem).1 slot rfl |>.1
  cases hstep with
  | cpuReadBuf _ | reapCompletion _ => rfl
  | submitWrite _ _ =>
    exact readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
  | submitRead _ _ =>
    exact readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
  | submitFlush _ =>
    exact readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
  | ctrlExecFlush _ _ _ _ =>
    exact readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
  | ctrlExecWriteOk _ _ _ _ hv =>
    simp only [ctrlExecWriteState, hv, ↓reduceIte]
    exact readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
  | ctrlExecWriteErr _ _ _ _ hb =>
    simp only [ctrlExecWriteState, hb, Bool.false_eq_true, ↓reduceIte]
    exact readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
  | cpuWriteBuf hown hlen =>
    rename_i slot' data
    have hne : slot' ≠ slot := by
      intro heq; subst heq; rw [hown] at hctrl; cases hctrl
    have hreg' : RAM_BASE.toNat ≤ (st.dmaRegions slot').1.toNat ∧
        (st.dmaRegions slot').1.toNat + (st.dmaRegions slot').2 ≤ RAM_END.toNat := hvalid.1 slot'
    have hdisj := hvalid.2 slot' slot hne
    apply readBytes_writeBytes_disjoint st.hostMem (st.dmaRegions slot').1 (st.dmaRegions slot).1 data
      (st.dmaRegions slot).2
    · rw [hlen]; omega
    · exact hslotBound
    · rw [hlen]; exact hdisj
  | ctrlExecReadOk hpend hdb hcq hown hv hsecLen =>
    rename_i slot' cid' lba' addr' len' pre' post'
    simp only [ctrlExecReadState, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsecLen, bne_self_eq_false]
    rw [readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2]
    have hne : slot' ≠ slot := by
      intro heq; rw [heq] at hpend
      have hnd := hsafe.2.2.2.1
      have hnd' : NoDup ((pre'.filterMap (·.slot) ++ slot :: post'.filterMap (·.slot)) ++
          st.completedSlots.filterMap (·.2)) := by
        simpa [activeDmaSlots, hpend, List.filterMap_append, List.filterMap_cons] using hnd
      have hnotOther := (noDup_move_middle_to_end hnd').1
      rw [hpend] at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hnotOther (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h1, rfl⟩))
      · rcases List.mem_cons.mp h2 with heqPs | h2'
        · cases heqPs
        · exact hnotOther (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, h2', rfl⟩))
    have hpsIn : { slot := some slot', cmd := .read cid' lba' addr' len' } ∈ st.pending := by
      rw [hpend]; simp
    have hrangeEq : some (addr', len') = some (st.dmaRegions slot') :=
      (hsafe.2.1 _ hpsIn).1 slot' rfl |>.2
    injection hrangeEq with hpair
    have haddrEq : addr' = (st.dmaRegions slot').1 := congrArg Prod.fst hpair
    have hlenEq : len' = (st.dmaRegions slot').2 := congrArg Prod.snd hpair
    have hreg' : RAM_BASE.toNat ≤ (st.dmaRegions slot').1.toNat ∧
        (st.dmaRegions slot').1.toNat + (st.dmaRegions slot').2 ≤ RAM_END.toNat := hvalid.1 slot'
    have hdisj := hvalid.2 slot' slot hne
    have hlenSec : (logicalSector st lba').length = (st.dmaRegions slot').2 := by
      simp only [isValidDmaTransfer, Bool.and_eq_true, beq_iff_eq] at hv
      rw [hsecLen, ← hv.1.1, hlenEq]
    apply readBytes_writeBytes_disjoint st.hostMem addr' (st.dmaRegions slot).1 (logicalSector st lba')
      (st.dmaRegions slot).2
    · rw [haddrEq, hlenSec]; omega
    · exact hslotBound
    · rw [haddrEq, hlenSec]; exact hdisj
  | ctrlExecReadErr hpend hdb hcq hown hbad =>
    rename_i slot' cid' lba' addr' len' pre' post'
    unfold ctrlExecReadState
    cases hv : isValidDmaTransfer addr' len' with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hs : ((logicalSector st lba').length != SECTOR_BYTES) with
      | true =>
        simp only [↓reduceIte]
        exact readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hslotReg.2
      | false =>
        rcases hbad with hf | hne
        · rw [hv] at hf; cases hf
        · simp only [bne_eq_false_iff_eq] at hs; exact absurd hs hne

/-- Predicate stating that NO other write (`cid ≠ cidW`) completed to `lba` during `tr`. -/
def NoOtherWriteCompletedTo (lba : Lba) (cidW : Nat) (tr : List NvmeEvent) : Prop :=
  ∀ slot cid payload, cid ≠ cidW → NvmeEvent.ctrlExecWriteOk slot cid lba payload ∉ tr

/-- Predicate stating that NO new write with command identifier `cidW` was submitted during `tr`. -/
def NoWriteSubmittedWithCid (cidW : Nat) (tr : List NvmeEvent) : Prop :=
  ∀ slot lba, NvmeEvent.submitWrite slot cidW lba ∉ tr

/-- **Genuine Submission-Order Flush Durability Theorem (`nvme_submission_order_flush_durable`)**:
    WITHOUT assuming execution order (`ctrlExecWriteOk` before `ctrlExecFlush`), suppose:
    1. Host submits a write `submitWrite slot cidW lba` from `s0` (fresh `cidW`, valid DMA
       transfer, buffer contents `payload := readBytes s0.hostMem (s0.dmaRegions slot).1 (s0.dmaRegions slot).2`),
    2. Arbitrary steps `tr1` occur (non-FIFO execution, concurrent reads/writes/reaps),
    3. Host submits a flush `submitFlush cidF` (fresh `cidF`),
    4. Arbitrary steps `tr2` occur (without re-submitting `cidF` or executing `cidF` yet),
    5. Controller executes `ctrlExecFlush cidF` (enforcing the NVMe Flush submission-order barrier!),
    6. Arbitrary post-flush steps `tr3` occur (with no later write to `lba`).
    Then `cidW` MUST have executed before `ctrlExecFlush cidF`, and EVERY catastrophic
    `nvmePowerLoss` preserves `(nvmePowerLoss sFinal).nandMedia lba = payload`! -/
theorem nvme_submission_order_flush_durable
    {s0 sSubW sSubF0 sSubF1 sFl0 sFl1 sFinal : NvmeSystemState}
    {tr1 tr2 tr3 : List NvmeEvent}
    {slot : DmaSlotId} {cidW cidF : Nat} {lba : Lba}
    (hvalid0 : ValidDmaRegions s0.dmaRegions)
    (hsafe0  : LinearDmaSafe s0)
    (hvalidXfer : isValidDmaTransfer (s0.dmaRegions slot).1 (s0.dmaRegions slot).2 = true)
    (hfreshW : ∀ ps ∈ s0.pending, ps.cmd.cid ≠ cidW)
    (hsubW  : LinearNvmeStepL s0 (.submitWrite slot cidW lba) sSubW)
    (htr1   : LinearNvmeTrace sSubW tr1 sSubF0)
    (hnoResubW1 : NoWriteSubmittedWithCid cidW tr1)
    (hfreshF : { slot := none, cmd := .flush cidF } ∉ sSubF0.pending)
    (hsubF  : LinearNvmeStepL sSubF0 (.submitFlush cidF) sSubF1)
    (htr2   : LinearNvmeTrace sSubF1 tr2 sFl0)
    (hnoResubW2 : NoWriteSubmittedWithCid cidW tr2)
    (hnoResubF : NvmeEvent.submitFlush cidF ∉ tr2)
    (hnoExecF  : NvmeEvent.ctrlExecFlush cidF ∉ tr2)
    (hexecF : LinearNvmeStepL sFl0 (.ctrlExecFlush cidF) sFl1)
    (htr3   : LinearNvmeTrace sFl1 tr3 sFinal)
    (hnoOther1 : NoOtherWriteCompletedTo lba cidW tr1)
    (hnoOther2 : NoOtherWriteCompletedTo lba cidW tr2)
    (hnoPost   : NoWriteCompletedTo lba tr3) :
    (nvmePowerLoss sFinal).nandMedia lba =
      readBytes s0.hostMem (s0.dmaRegions slot).1 (s0.dmaRegions slot).2 := by
  let addr := (s0.dmaRegions slot).1
  let len  := (s0.dmaRegions slot).2
  let payload := readBytes s0.hostMem addr len
  let wPs : PendingSubmission := { slot := some slot, cmd := .write cidW lba addr len }
  let fPs : PendingSubmission := { slot := none, cmd := .flush cidF }
  have hstepReg : ∀ {a b : NvmeSystemState} {e : NvmeEvent}, LinearNvmeStepL a e b → b.dmaRegions = a.dmaRegions :=
    fun h => linearNvmeStep_preserves_regions (linearNvmeStep_iff_labelled.mpr ⟨_, h⟩)
  have hstepSafe : ∀ {a b : NvmeSystemState} {e : NvmeEvent},
      LinearDmaSafe a → LinearNvmeStepL a e b → LinearDmaSafe b :=
    fun hs h => linearNvmeStep_preserves_safe hs (linearNvmeStep_iff_labelled.mpr ⟨_, h⟩)
  -- Helper: single-step preservation of `(∀ ps ∈ s.pending, ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW)` when `cidW` is not submitted
  have hnoWriteCidStep : ∀ {sa sb : NvmeSystemState} {ev : NvmeEvent},
      LinearNvmeStepL sa ev sb →
      (∀ sl lb, ev ≠ .submitWrite sl cidW lb) →
      (∀ ps ∈ sa.pending, ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW) →
      (∀ ps ∈ sb.pending, ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW) := by
    intro sa sb ev h1 hnosub hall ps hps hwr
    cases h1 with
    | cpuWriteBuf _ _ | cpuReadBuf _ | reapCompletion _ => exact hall ps hps hwr
    | submitWrite hown hcap =>
      rename_i sl' c' lb'
      simp only [submitWriteState, List.mem_append, List.mem_singleton] at hps
      rcases hps with hold | rfl
      · exact hall ps hold hwr
      · intro heq; simp only [NvmeCmd.cid] at heq; exact hnosub sl' lb' (by rw [heq])
    | submitRead _ _ =>
      simp only [submitReadState, List.mem_append, List.mem_singleton] at hps
      rcases hps with hold | rfl
      · exact hall ps hold hwr
      · simp [NvmeCmd.isWrite] at hwr
    | submitFlush _ =>
      simp only [submitFlushState, List.mem_append, List.mem_singleton] at hps
      rcases hps with hold | rfl
      · exact hall ps hold hwr
      · simp [NvmeCmd.isWrite] at hwr
    | ctrlExecWriteOk hpend _ _ _ hv =>
      simp only [ctrlExecWriteState, hv, ↓reduceIte] at hps
      have hmem : ps ∈ sa.pending := by
        rw [hpend]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact hall ps hmem hwr
    | ctrlExecWriteErr hpend _ _ _ hb =>
      simp only [ctrlExecWriteState, hb, Bool.false_eq_true, ↓reduceIte] at hps
      have hmem : ps ∈ sa.pending := by
        rw [hpend]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact hall ps hmem hwr
    | ctrlExecReadOk hpend _ _ _ hv hsec =>
      simp only [ctrlExecReadState, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsec, bne_self_eq_false] at hps
      have hmem : ps ∈ sa.pending := by
        rw [hpend]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact hall ps hmem hwr
    | ctrlExecReadErr hpend hdb hcq hown hbad =>
      rename_i sl' c' lb' a' l' pre' post'
      have hrem : (ctrlExecReadState sa sl' c' lb' a' l' (pre' ++ post')).pending = pre' ++ post' := by
        unfold ctrlExecReadState
        cases isValidDmaTransfer a' l'
        · rfl
        · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases ((logicalSector sa lb').length != SECTOR_BYTES) <;> rfl
      rw [hrem] at hps
      have hmem : ps ∈ sa.pending := by
        rw [hpend]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact hall ps hmem hwr
    | ctrlExecFlush hpend _ _ _ =>
      simp only [ctrlExecFlushState] at hps
      have hmem : ps ∈ sa.pending := by
        rw [hpend]
        rcases List.mem_append.mp hps with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact hall ps hmem hwr
  -- Helper: when NO pending write has cid = cidW AND no other write to lba completes, `logicalSector lba` is preserved!
  have hlogPres : ∀ {sa sb : NvmeSystemState} {ev : NvmeEvent},
      LinearNvmeStepL sa ev sb →
      (∀ ps ∈ sa.pending, ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW) →
      (∀ sl c p, c ≠ cidW → ev ≠ .ctrlExecWriteOk sl c lba p) →
      logicalSector sb lba = logicalSector sa lba := by
    intro sa sb ev h1 hnocid hnooth
    apply linearNvmeStepL_preserves_logicalSector h1
    intro sl c p heq
    by_cases hc : c = cidW
    · subst hc; subst heq
      cases h1 with
      | ctrlExecWriteOk hpend _ _ _ _ =>
        rename_i a' l' _ _ _ _ _ _
        have hm : { slot := some sl, cmd := .write c lba a' l' } ∈ sa.pending := by rw [hpend]; simp
        exact hnocid _ hm rfl rfl
    · exact hnooth sl c p hc heq
  -- Phase 1 invariant over tr1 (`sSubW → sSubF0`):
  -- Either wPs is uniquely the only pending write with cidW (and buffer still holds payload),
  -- OR wPs already executed (so logicalSector lba = payload AND no pending write has cidW).
  let Inv1 (st : NvmeSystemState) : Prop :=
    (wPs ∈ st.pending ∧
     readBytes st.hostMem addr len = payload ∧
     ∀ ps ∈ st.pending, ps ≠ wPs → ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW) ∨
    (logicalSector st lba = payload ∧
     ∀ ps ∈ st.pending, ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW)
  have hphase1 : ∀ {sa sb : NvmeSystemState} {tr : List NvmeEvent},
      LinearNvmeTrace sa tr sb →
      sa.dmaRegions = s0.dmaRegions →
      LinearDmaSafe sa →
      NoOtherWriteCompletedTo lba cidW tr →
      NoWriteSubmittedWithCid cidW tr →
      Inv1 sa →
      sb.dmaRegions = s0.dmaRegions ∧ LinearDmaSafe sb ∧ Inv1 sb := by
    intro sa sb tr htr
    induction htr with
    | refl s => intro hreg hs _ _ hinv; exact ⟨hreg, hs, hinv⟩
    | step h1 hrest ih =>
      rename_i sA sB sC ev rest
      intro hreg hs hnoO hnoS hinv
      have hregB : sB.dmaRegions = s0.dmaRegions := (hstepReg h1).trans hreg
      have hsB : LinearDmaSafe sB := hstepSafe hs h1
      have hvalidA : ValidDmaRegions sA.dmaRegions := by rw [hreg]; exact hvalid0
      have hnoOHead : ∀ sl c p, c ≠ cidW → ev ≠ .ctrlExecWriteOk sl c lba p := fun sl c p hc heq =>
        hnoO sl c p hc (by rw [← heq]; exact List.mem_cons_self ..)
      have hnoOTail : NoOtherWriteCompletedTo lba cidW rest := fun sl c p hc hm =>
        hnoO sl c p hc (List.mem_cons_of_mem _ hm)
      have hnoSHead : ∀ sl lb, ev ≠ .submitWrite sl cidW lb := fun sl lb heq =>
        hnoS sl lb (by rw [← heq]; exact List.mem_cons_self ..)
      have hnoSTail : NoWriteSubmittedWithCid cidW rest := fun sl lb hm =>
        hnoS sl lb (List.mem_cons_of_mem _ hm)
      have hinvB : Inv1 sB := by
        rcases hinv with ⟨hmem, hbuf, huniqW⟩ | ⟨hlog, hnocid⟩
        · have hbufPres : readBytes sB.hostMem addr len = payload := by
            have h1b := stepL_preserves_pending_write_buf hvalidA hs (by simpa [wPs, addr, len, hreg] using hmem) h1
            simpa [addr, len, hreg, hbuf] using h1b
          cases h1 with
          | cpuWriteBuf _ _ | cpuReadBuf _ | reapCompletion _ =>
            left; exact ⟨hmem, hbufPres, huniqW⟩
          | submitWrite hown hcap =>
            rename_i sl' c' lb'
            left
            refine ⟨by simp [submitWriteState, hmem], hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [submitWriteState, List.mem_append, List.mem_singleton] at hps
            rcases hps with hold | rfl
            · exact huniqW ps hold hne hwr
            · intro heq; simp only [NvmeCmd.cid] at heq; exact hnoSHead sl' lb' (by rw [heq])
          | submitRead _ _ =>
            left
            refine ⟨by simp [submitReadState, hmem], hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [submitReadState, List.mem_append, List.mem_singleton] at hps
            rcases hps with hold | rfl
            · exact huniqW ps hold hne hwr
            · simp [NvmeCmd.isWrite] at hwr
          | submitFlush _ =>
            left
            refine ⟨by simp [submitFlushState, hmem], hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [submitFlushState, List.mem_append, List.mem_singleton] at hps
            rcases hps with hold | rfl
            · exact huniqW ps hold hne hwr
            · simp [NvmeCmd.isWrite] at hwr
          | ctrlExecFlush hpend _ _ _ =>
            left
            refine ⟨pending_remove_preserves_mem (by rw [← hpend]; exact hmem) (by intro heq; dsimp only [wPs] at heq; cases heq),
              hbufPres, ?_⟩
            intro ps hps hne hwr
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecReadOk hpend hdb hcq hown hv hsec =>
            rename_i sl' c' lb' a' l' pre' post'
            have hrem : (ctrlExecReadState sA sl' c' lb' a' l' (pre' ++ post')).pending = pre' ++ post' := by
              simp [ctrlExecReadState, hv, hsec]
            left
            refine ⟨by rw [hrem]; exact pending_remove_preserves_mem (by rw [← hpend]; exact hmem) (by intro heq; dsimp only [wPs] at heq; cases heq),
              hbufPres, ?_⟩
            intro ps hps hne hwr
            rw [hrem] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecReadErr hpend hdb hcq hown hbad =>
            rename_i sl' c' lb' a' l' pre' post'
            have hrem : (ctrlExecReadState sA sl' c' lb' a' l' (pre' ++ post')).pending = pre' ++ post' := by
              unfold ctrlExecReadState
              cases isValidDmaTransfer a' l'
              · rfl
              · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases ((logicalSector sA lb').length != SECTOR_BYTES) <;> rfl
            left
            refine ⟨by rw [hrem]; exact pending_remove_preserves_mem (by rw [← hpend]; exact hmem) (by intro heq; dsimp only [wPs] at heq; cases heq),
              hbufPres, ?_⟩
            intro ps hps hne hwr
            rw [hrem] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecWriteErr hpend hdb hcq hown hbad =>
            rename_i sl' c' lb' a' l' pre' post'
            have hneW : wPs ≠ { slot := some sl', cmd := .write c' lb' a' l' } := by
              intro heq
              dsimp only [wPs, addr, len] at heq
              cases heq
              rw [hvalidXfer] at hbad; cases hbad
            left
            refine ⟨by simp only [ctrlExecWriteState, hbad, Bool.false_eq_true, ↓reduceIte]; exact pending_remove_preserves_mem (by rw [← hpend]; exact hmem) hneW,
              hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [ctrlExecWriteState, hbad, Bool.false_eq_true, ↓reduceIte] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecWriteOk hpend hdb hcq hown hv =>
            rename_i sl' c' lb' a' l' pre' post'
            by_cases heqW : ({ slot := some sl', cmd := .write c' lb' a' l' } : PendingSubmission) = wPs
            · dsimp only [wPs] at heqW
              cases heqW
              right
              refine ⟨by simp [logicalSector, ctrlExecWriteState, hv, setVolatileCache_same, hbuf], ?_⟩
              intro ps hps hwr
              simp only [ctrlExecWriteState, hv, ↓reduceIte] at hps
              have hnd := hs.2.2.2.1
              have hnd' : NoDup ((pre'.filterMap (·.slot) ++ slot :: post'.filterMap (·.slot)) ++
                  sA.completedSlots.filterMap (·.2)) := by
                simpa [activeDmaSlots, hpend, List.filterMap_append, List.filterMap_cons] using hnd
              have hnotSlot := (noDup_move_middle_to_end hnd').1
              have hnePs : ps ≠ wPs := by
                intro heq; subst heq
                have hm : slot ∈ (pre' ++ post').filterMap (·.slot) := List.mem_filterMap.mpr ⟨wPs, hps, rfl⟩
                rw [List.filterMap_append] at hm
                exact hnotSlot hm
              have hmemA : ps ∈ sA.pending := by
                rw [hpend]
                rcases List.mem_append.mp hps with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              exact huniqW ps hmemA hnePs hwr
            · left
              refine ⟨by simp only [ctrlExecWriteState, hv, ↓reduceIte]; exact pending_remove_preserves_mem (by rw [← hpend]; exact hmem) (Ne.symm heqW),
                hbufPres, ?_⟩
              intro ps hps hne hwr
              simp only [ctrlExecWriteState, hv, ↓reduceIte] at hps
              have hmemA : ps ∈ sA.pending := by
                rw [hpend]
                rcases List.mem_append.mp hps with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              exact huniqW ps hmemA hne hwr
        · right
          exact ⟨(hlogPres h1 hnocid hnoOHead).trans hlog, hnoWriteCidStep h1 hnoSHead hnocid⟩
      exact ih hregB hsB hnoOTail hnoSTail hinvB
  -- Establish Inv1 at sSubW (immediately after submitWrite)
  have hinvSubW : Inv1 sSubW := by
    cases hsubW with
    | submitWrite hown hcap =>
      left
      refine ⟨by simp [submitWriteState, wPs, addr, len], ?_, ?_⟩
      · exact readBytes_writeSqeMem_disjoint_dma s0.hostMem s0.sq.capacity s0.sq.tail _ addr len (hvalid0.1 slot).2
      · intro ps hps hne _
        simp only [submitWriteState, List.mem_append, List.mem_singleton] at hps
        rcases hps with hold | heq
        · exact hfreshW ps hold
        · exact absurd heq hne
  obtain ⟨hregF0, hsafeF0, hinvF0⟩ :=
    hphase1 htr1 (hstepReg hsubW) (hstepSafe hsafe0 hsubW) hnoOther1 hnoResubW1 hinvSubW
  -- Phase 2 invariant over tr2 (`sSubF1 → sFl0`):
  -- Either wPs strictly precedes the unique fPs in submission order (`fPs ∉ l1 ++ wPs :: l2` and `fPs ∉ l3`),
  -- OR wPs ALREADY executed (`logicalSector lba = payload` and no pending write has `cidW`).
  let Inv2 (st : NvmeSystemState) : Prop :=
    ((∃ l1 l2 l3, st.pending = l1 ++ wPs :: l2 ++ fPs :: l3 ∧
                  fPs ∉ l1 ++ wPs :: l2 ∧ fPs ∉ l3) ∧
     readBytes st.hostMem addr len = payload ∧
     ∀ ps ∈ st.pending, ps ≠ wPs → ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW) ∨
    (logicalSector st lba = payload ∧
     ∀ ps ∈ st.pending, ps.cmd.isWrite = true → ps.cmd.cid ≠ cidW)
  have hremoveOrder : ∀ (z : PendingSubmission) (l1 l2 l3 pre post : List PendingSubmission),
      pre ++ z :: post = l1 ++ wPs :: l2 ++ fPs :: l3 →
      fPs ∉ l1 ++ wPs :: l2 → fPs ∉ l3 → z ≠ wPs → z ≠ fPs →
      ∃ l1' l2' l3', pre ++ post = l1' ++ wPs :: l2' ++ fPs :: l3' ∧
        fPs ∉ l1' ++ wPs :: l2' ∧ fPs ∉ l3' :=
    fun _ _ _ _ _ _ heq hnf12 hnf3 hzw hzf =>
      list_remove_preserves_order_unique heq hnf12 hnf3 hzw hzf
  have hphase2 : ∀ {sa sb : NvmeSystemState} {tr : List NvmeEvent},
      LinearNvmeTrace sa tr sb →
      sa.dmaRegions = s0.dmaRegions →
      LinearDmaSafe sa →
      NoOtherWriteCompletedTo lba cidW tr →
      NoWriteSubmittedWithCid cidW tr →
      NvmeEvent.submitFlush cidF ∉ tr →
      NvmeEvent.ctrlExecFlush cidF ∉ tr →
      Inv2 sa →
      sb.dmaRegions = s0.dmaRegions ∧ LinearDmaSafe sb ∧ Inv2 sb := by
    intro sa sb tr htr
    induction htr with
    | refl s => intro hreg hs _ _ _ _ hinv; exact ⟨hreg, hs, hinv⟩
    | step h1 hrest ih =>
      rename_i sA sB sC ev rest
      intro hreg hs hnoO hnoS hnoSF hnoEF hinv
      have hregB : sB.dmaRegions = s0.dmaRegions := (hstepReg h1).trans hreg
      have hsB : LinearDmaSafe sB := hstepSafe hs h1
      have hvalidA : ValidDmaRegions sA.dmaRegions := by rw [hreg]; exact hvalid0
      have hnoOHead : ∀ sl c p, c ≠ cidW → ev ≠ .ctrlExecWriteOk sl c lba p := fun sl c p hc heq =>
        hnoO sl c p hc (by rw [← heq]; exact List.mem_cons_self ..)
      have hnoOTail : NoOtherWriteCompletedTo lba cidW rest := fun sl c p hc hm =>
        hnoO sl c p hc (List.mem_cons_of_mem _ hm)
      have hnoSHead : ∀ sl lb, ev ≠ .submitWrite sl cidW lb := fun sl lb heq =>
        hnoS sl lb (by rw [← heq]; exact List.mem_cons_self ..)
      have hnoSTail : NoWriteSubmittedWithCid cidW rest := fun sl lb hm =>
        hnoS sl lb (List.mem_cons_of_mem _ hm)
      have hnoSFHead : ev ≠ .submitFlush cidF := fun heq => hnoSF (by rw [← heq]; exact List.mem_cons_self ..)
      have hnoSFTail : NvmeEvent.submitFlush cidF ∉ rest := fun hm => hnoSF (List.mem_cons_of_mem _ hm)
      have hnoEFHead : ev ≠ .ctrlExecFlush cidF := fun heq => hnoEF (by rw [← heq]; exact List.mem_cons_self ..)
      have hnoEFTail : NvmeEvent.ctrlExecFlush cidF ∉ rest := fun hm => hnoEF (List.mem_cons_of_mem _ hm)
      have hinvB : Inv2 sB := by
        rcases hinv with ⟨⟨l1, l2, l3, hord, hnf12, hnf3⟩, hbuf, huniqW⟩ | ⟨hlog, hnocid⟩
        · have hmemW : wPs ∈ sA.pending := by rw [hord]; simp
          have hbufPres : readBytes sB.hostMem addr len = payload := by
            have h1b := stepL_preserves_pending_write_buf hvalidA hs (by simpa [wPs, addr, len, hreg] using hmemW) h1
            simpa [addr, len, hreg, hbuf] using h1b
          cases h1 with
          | cpuWriteBuf _ _ | cpuReadBuf _ | reapCompletion _ =>
            left; exact ⟨⟨l1, l2, l3, hord, hnf12, hnf3⟩, hbufPres, huniqW⟩
          | submitWrite hown hcap =>
            rename_i sl' c' lb'
            left
            refine ⟨⟨l1, l2, l3 ++ [{ slot := some sl', cmd := .write c' lb' (sA.dmaRegions sl').1 (sA.dmaRegions sl').2 }],
              by simp [submitWriteState, hord, List.append_assoc], hnf12,
              by intro hm; rcases List.mem_append.mp hm with h1 | h2
                 · exact hnf3 h1
                 · rcases List.mem_singleton.mp h2 with heq; dsimp only [fPs] at heq; cases heq⟩,
              hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [submitWriteState, List.mem_append, List.mem_singleton] at hps
            rcases hps with hold | rfl
            · exact huniqW ps hold hne hwr
            · intro heq; simp only [NvmeCmd.cid] at heq; exact hnoSHead sl' lb' (by rw [heq])
          | submitRead hown hcap =>
            rename_i sl' c' lb'
            left
            refine ⟨⟨l1, l2, l3 ++ [{ slot := some sl', cmd := .read c' lb' (sA.dmaRegions sl').1 (sA.dmaRegions sl').2 }],
              by simp [submitReadState, hord, List.append_assoc], hnf12,
              by intro hm; rcases List.mem_append.mp hm with h1 | h2
                 · exact hnf3 h1
                 · rcases List.mem_singleton.mp h2 with heq; dsimp only [fPs] at heq; cases heq⟩,
              hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [submitReadState, List.mem_append, List.mem_singleton] at hps
            rcases hps with hold | rfl
            · exact huniqW ps hold hne hwr
            · simp [NvmeCmd.isWrite] at hwr
          | submitFlush hcap =>
            rename_i cid'
            have hneF : cid' ≠ cidF := fun heq => hnoSFHead (by rw [heq])
            left
            refine ⟨⟨l1, l2, l3 ++ [{ slot := none, cmd := .flush cid' }],
              by simp [submitFlushState, hord, List.append_assoc], hnf12,
              by intro hm; rcases List.mem_append.mp hm with h1 | h2
                 · exact hnf3 h1
                 · rcases List.mem_singleton.mp h2 with heq; dsimp only [fPs] at heq; cases heq; exact hneF rfl⟩,
              hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [submitFlushState, List.mem_append, List.mem_singleton] at hps
            rcases hps with hold | rfl
            · exact huniqW ps hold hne hwr
            · simp [NvmeCmd.isWrite] at hwr
          | ctrlExecFlush hpend hdb hcq hbar =>
            rename_i cid' pre' post'
            have hneF : cid' ≠ cidF := fun heq => hnoEFHead (by rw [heq])
            obtain ⟨l1', l2', l3', hnew, hnf12', hnf3'⟩ :=
              hremoveOrder _ l1 l2 l3 pre' post' (hpend.symm.trans hord) hnf12 hnf3
                (by intro heq; dsimp only [wPs] at heq; cases heq)
                (by intro heq; dsimp only [fPs] at heq; cases heq; exact hneF rfl)
            left
            refine ⟨⟨l1', l2', l3', by simpa [ctrlExecFlushState] using hnew, hnf12', hnf3'⟩, hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [ctrlExecFlushState] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecReadOk hpend hdb hcq hown hv hsec =>
            rename_i sl' c' lb' a' l' pre' post'
            have hrem : (ctrlExecReadState sA sl' c' lb' a' l' (pre' ++ post')).pending = pre' ++ post' := by
              simp [ctrlExecReadState, hv, hsec]
            obtain ⟨l1', l2', l3', hnew, hnf12', hnf3'⟩ :=
              hremoveOrder _ l1 l2 l3 pre' post' (hpend.symm.trans hord) hnf12 hnf3
                (by intro heq; dsimp only [wPs] at heq; cases heq)
                (by intro heq; dsimp only [fPs] at heq; cases heq)
            left
            refine ⟨⟨l1', l2', l3', by rw [hrem]; exact hnew, hnf12', hnf3'⟩, hbufPres, ?_⟩
            intro ps hps hne hwr
            rw [hrem] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecReadErr hpend hdb hcq hown hbad =>
            rename_i sl' c' lb' a' l' pre' post'
            have hrem : (ctrlExecReadState sA sl' c' lb' a' l' (pre' ++ post')).pending = pre' ++ post' := by
              unfold ctrlExecReadState
              cases isValidDmaTransfer a' l'
              · rfl
              · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases ((logicalSector sA lb').length != SECTOR_BYTES) <;> rfl
            obtain ⟨l1', l2', l3', hnew, hnf12', hnf3'⟩ :=
              hremoveOrder _ l1 l2 l3 pre' post' (hpend.symm.trans hord) hnf12 hnf3
                (by intro heq; dsimp only [wPs] at heq; cases heq)
                (by intro heq; dsimp only [fPs] at heq; cases heq)
            left
            refine ⟨⟨l1', l2', l3', by rw [hrem]; exact hnew, hnf12', hnf3'⟩, hbufPres, ?_⟩
            intro ps hps hne hwr
            rw [hrem] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecWriteErr hpend hdb hcq hown hbad =>
            rename_i sl' c' lb' a' l' pre' post'
            have hneW : ({ slot := some sl', cmd := .write c' lb' a' l' } : PendingSubmission) ≠ wPs := by
              intro heq; dsimp only [wPs, addr, len] at heq; cases heq; rw [hvalidXfer] at hbad; cases hbad
            obtain ⟨l1', l2', l3', hnew, hnf12', hnf3'⟩ :=
              hremoveOrder _ l1 l2 l3 pre' post' (hpend.symm.trans hord) hnf12 hnf3
                hneW (by intro heq; dsimp only [fPs] at heq; cases heq)
            left
            refine ⟨⟨l1', l2', l3', by simp only [ctrlExecWriteState, hbad, Bool.false_eq_true, ↓reduceIte]; exact hnew,
              hnf12', hnf3'⟩, hbufPres, ?_⟩
            intro ps hps hne hwr
            simp only [ctrlExecWriteState, hbad, Bool.false_eq_true, ↓reduceIte] at hps
            have hmemA : ps ∈ sA.pending := by
              rw [hpend]
              rcases List.mem_append.mp hps with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact huniqW ps hmemA hne hwr
          | ctrlExecWriteOk hpend hdb hcq hown hv =>
            rename_i sl' c' lb' a' l' pre' post'
            by_cases heqW : ({ slot := some sl', cmd := .write c' lb' a' l' } : PendingSubmission) = wPs
            · dsimp only [wPs] at heqW
              cases heqW
              right
              refine ⟨by simp [logicalSector, ctrlExecWriteState, hv, setVolatileCache_same, hbuf], ?_⟩
              intro ps hps hwr
              simp only [ctrlExecWriteState, hv, ↓reduceIte] at hps
              have hnd := hs.2.2.2.1
              have hnd' : NoDup ((pre'.filterMap (·.slot) ++ slot :: post'.filterMap (·.slot)) ++
                  sA.completedSlots.filterMap (·.2)) := by
                simpa [activeDmaSlots, hpend, List.filterMap_append, List.filterMap_cons] using hnd
              have hnotSlot := (noDup_move_middle_to_end hnd').1
              have hnePs : ps ≠ wPs := by
                intro heq; subst heq
                have hm : slot ∈ (pre' ++ post').filterMap (·.slot) := List.mem_filterMap.mpr ⟨wPs, hps, rfl⟩
                rw [List.filterMap_append] at hm
                exact hnotSlot hm
              have hmemA : ps ∈ sA.pending := by
                rw [hpend]
                rcases List.mem_append.mp hps with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              exact huniqW ps hmemA hnePs hwr
            · obtain ⟨l1', l2', l3', hnew, hnf12', hnf3'⟩ :=
                hremoveOrder _ l1 l2 l3 pre' post' (hpend.symm.trans hord) hnf12 hnf3
                  heqW (by intro heq; dsimp only [fPs] at heq; cases heq)
              left
              refine ⟨⟨l1', l2', l3', by simp only [ctrlExecWriteState, hv, ↓reduceIte]; exact hnew,
                hnf12', hnf3'⟩, hbufPres, ?_⟩
              intro ps hps hne hwr
              simp only [ctrlExecWriteState, hv, ↓reduceIte] at hps
              have hmemA : ps ∈ sA.pending := by
                rw [hpend]
                rcases List.mem_append.mp hps with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
              exact huniqW ps hmemA hne hwr
        · right
          exact ⟨(hlogPres h1 hnocid hnoOHead).trans hlog, hnoWriteCidStep h1 hnoSHead hnocid⟩
      exact ih hregB hsB hnoOTail hnoSTail hnoSFTail hnoEFTail hinvB
  -- Establish Inv2 at sSubF1 (immediately after submitFlush cidF)
  have hinvSubF1 : Inv2 sSubF1 := by
    cases hsubF with
    | submitFlush _ =>
      rcases hinvF0 with ⟨hmem, hbuf, huniqW⟩ | ⟨hlog, hnocid⟩
      · obtain ⟨l1, l2, hl12⟩ := List.append_of_mem hmem
        left
        refine ⟨⟨l1, l2, [], by simp [submitFlushState, hl12, List.append_assoc, fPs],
          by rw [← hl12]; exact hfreshF, by simp⟩,
          by simpa [submitFlushState, hbuf] using
            readBytes_writeSqeMem_disjoint_dma sSubF0.hostMem sSubF0.sq.capacity sSubF0.sq.tail _ addr len (hvalid0.1 slot).2,
          ?_⟩
        intro ps hps hne hwr
        simp only [submitFlushState, List.mem_append, List.mem_singleton] at hps
        rcases hps with hold | rfl
        · exact huniqW ps hold hne hwr
        · simp [NvmeCmd.isWrite] at hwr
      · right
        refine ⟨hlog, ?_⟩
        intro ps hps hwr
        simp only [submitFlushState, List.mem_append, List.mem_singleton] at hps
        rcases hps with hold | rfl
        · exact hnocid ps hold hwr
        · simp [NvmeCmd.isWrite] at hwr
  obtain ⟨_, _, hinvFl0⟩ :=
    hphase2 htr2 ((hstepReg hsubF).trans hregF0) (hstepSafe hsafeF0 hsubF)
      hnoOther2 hnoResubW2 hnoResubF hnoExecF hinvSubF1
  -- KEY STEP: Because `hexecF : LinearNvmeStepL sFl0 (.ctrlExecFlush cidF) sFl1` obeys the NVMe Flush
  -- submission-order barrier, the `inl` branch (wPs still pending before fPs) is IMPOSSIBLE!
  have hlogFl0 : logicalSector sFl0 lba = payload := by
    rcases hinvFl0 with ⟨⟨l1, l2, l3, hord, hnf12, _⟩, _, _⟩ | ⟨hlog, _⟩
    · exact absurd hexecF (nvme_flush_cannot_overtake_earlier_pending_write hord rfl hnf12)
    · exact hlog
  -- Now `ctrlExecFlush cidF` drains `volatileCache` into durable `nandMedia`!
  have hnandFl1 : sFl1.nandMedia lba = payload := by
    cases hexecF with
    | ctrlExecFlush _ _ _ _ =>
      simpa [ctrlExecFlushState, flushCacheToNand, logicalSector] using hlogFl0
  have hlogFl1 : logicalSector sFl1 lba = payload := by
    cases hexecF with
    | ctrlExecFlush _ _ _ _ =>
      simpa [logicalSector, ctrlExecFlushState, flushCacheToNand] using hlogFl0
  obtain ⟨hnandFinal, _⟩ := linearNvmeTrace_preserves_durable_nand htr3 hnoPost hnandFl1 hlogFl1
  simpa [nvmePowerLoss, NvmeSystemState.init] using hnandFinal

/-! ## Section 6: End-to-End Linear DMA + Flush + Power-Loss + Readback & Witnesses -/

/-- High-level NVMe `nvmeFlush` command sequence (submit flush → controller
    drains volatile cache to NAND → reap completion). -/
def nvmeFlushSeq (cid : Nat) (st st' : NvmeSystemState) : Prop :=
  ∃ s1 s2 : NvmeSystemState,
    LinearNvmeStep st s1 ∧
    LinearNvmeStep s1 s2 ∧
    LinearNvmeStep s2 st' ∧
    s1.pending = st.pending ++ [{ slot := none, cmd := .flush cid }] ∧
    st'.nandMedia = flushCacheToNand st.volatileCache st.nandMedia ∧
    st'.volatileCache = (fun _ => none) ∧
    st'.dmaTokens = st.dmaTokens

/-- **End-to-End Linear DMA, Hardware Confinement, Durable Flush & Post-Reboot
    Readback Theorem (`nvme_linear_dma_and_flush_durable`)**:
    Starting from any clean initialized NVMe state with pairwise spatially
    disjoint `ValidDmaRegions`, queue `capacity ≥ 1`, and a valid `SECTOR_BYTES`
    (512-byte) DMA buffer slot, executing write → flush → catastrophic
    `nvmePowerLoss` → post-reboot readback:
    - Refines unrestricted `RawNvmeSteps` with `dmaRaceOccurred = false`,
    - Preserves `LinearDmaSafe` (including `NoDup (activeDmaSlots _)`) throughout,
    - Durably commits `payload` across power loss,
    - Recovers `payload` bit-for-bit on post-reboot DMA readback! -/
theorem nvme_linear_dma_and_flush_durable
    (initMem : Word → BitVec 8)
    (regions : DmaSlotId → Word × Nat)
    (initNand : Lba → List (BitVec 8))
    (hvalid : ValidDmaRegions regions)
    (qid capacity : Nat) (hcapPos : 1 ≤ capacity)
    (slot : DmaSlotId) (lba : Lba) (cidW cidF cidR : Nat)
    (payload : List (BitVec 8))
    (hslotSec : (regions slot).2 = SECTOR_BYTES)
    (hlen : payload.length = SECTOR_BYTES) :
    let s0 := NvmeSystemState.init initMem regions initNand qid capacity
    ∃ sWrite sFlush sPostRead : NvmeSystemState,
      LinearNvmeSteps s0 sWrite ∧
      LinearNvmeSteps sWrite sFlush ∧
      RawNvmeSteps s0 sFlush ∧
      nvmeFlushSeq cidF sWrite sFlush ∧
      LinearDmaSafe sWrite ∧
      LinearDmaSafe sFlush ∧
      sFlush.dmaRaceOccurred = false ∧
      sFlush.dmaTokens slot = .CpuOwned ∧
      (nvmePowerLoss sFlush).nandMedia lba = payload ∧
      LinearNvmeSteps (nvmePowerLoss sFlush) sPostRead ∧
      RawNvmeSteps (nvmePowerLoss sFlush) sPostRead ∧
      LinearDmaSafe sPostRead ∧
      sPostRead.dmaRaceOccurred = false ∧
      sPostRead.dmaTokens slot = .CpuOwned ∧
      readBytes sPostRead.hostMem (regions slot).1 SECTOR_BYTES = payload := by
  let s0 := NvmeSystemState.init initMem regions initNand qid capacity
  have hsafe0 : LinearDmaSafe s0 := linearDmaSafe_init initMem regions initNand qid capacity
  have hreg := hvalid.1 slot
  have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
  have hbufBound : (regions slot).1.toNat + payload.length ≤ 2 ^ 64 := by
    dsimp only at hreg; omega
  have hvalidXfer : isValidDmaTransfer (regions slot).1 (regions slot).2 = true := by
    dsimp only at hreg
    rw [hslotSec] at hreg
    simp only [isValidDmaTransfer, hslotSec, beq_self_eq_true, hreg.1, hreg.2, decide_true, Bool.and_self]
  -- Phase 1: Linear DMA Write
  let s1 := { s0 with hostMem := writeBytes s0.hostMem (s0.dmaRegions slot).1 payload }
  let s2 := submitWriteState s1 slot cidW lba
  let s3 := ctrlExecWriteState s2 slot cidW lba (regions slot).1 (regions slot).2 []
  let sWrite := reapCompletionState s3 (some slot) []
  have hw1 : LinearNvmeStep s0 s1 :=
    LinearNvmeStep.cpuWriteBuf (st := s0) (slot := slot) (data := payload) rfl
      (by dsimp only [s0, NvmeSystemState.init]; rw [hlen, hslotSec])
  have hw2 : LinearNvmeStep s1 s2 :=
    LinearNvmeStep.submitWrite (st := s1) (slot := slot) (cid := cidW) (lba := lba) rfl (by simp [s1, s0, NvmeSystemState.init]; omega)
  have hw3 : LinearNvmeStep s2 s3 :=
    LinearNvmeStep.ctrlExecWrite (st := s2) (slot := slot) (cid := cidW) (lba := lba)
      (addr := (regions slot).1) (len := (regions slot).2) (pre := []) (post := [])
      rfl (by simp [s2, submitWriteState, s1, s0, NvmeSystemState.init])
      (by simp [s2, submitWriteState, s1, s0, NvmeSystemState.init]; omega)
      (by simp [s2, submitWriteState])
  have hw4 : LinearNvmeStep s3 sWrite :=
    LinearNvmeStep.reapCompletion (st := s3) (cid := cidW) (mSlot := some slot) (rest := [])
      (by simp [s3, ctrlExecWriteState, hvalidXfer, s2, submitWriteState, s1, s0, NvmeSystemState.init])
  have hstepsW : LinearNvmeSteps s0 sWrite :=
    .step hw1 (.step hw2 (.step hw3 (.step hw4 (.refl sWrite))))
  have hsafeW : LinearDmaSafe sWrite := linearNvmeSteps_preserves_safe hsafe0 hstepsW
  have hpayEq : readBytes s2.hostMem (regions slot).1 (regions slot).2 = payload := by
    simp only [s2, submitWriteState]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hreg.2]
    change readBytes (writeBytes initMem (regions slot).1 payload) (regions slot).1 (regions slot).2 = payload
    rw [hslotSec, ← hlen]
    exact readBytes_writeBytes_same initMem (regions slot).1 payload hbufBound
  -- Phase 2: nvmeFlush
  let sf1 := submitFlushState sWrite cidF
  let sf2 := ctrlExecFlushState sf1 cidF []
  let sFlush := reapCompletionState sf2 none []
  have hf1 : LinearNvmeStep sWrite sf1 :=
    LinearNvmeStep.submitFlush (st := sWrite) (cid := cidF)
      (by simp [sWrite, reapCompletionState, s3, ctrlExecWriteState, hvalidXfer, s2, submitWriteState, s1, s0, NvmeSystemState.init]; omega)
  have hf2 : LinearNvmeStep sf1 sf2 :=
    LinearNvmeStep.ctrlExecFlush (st := sf1) (cid := cidF) (pre := []) (post := [])
      (by simp [sf1, submitFlushState, sWrite, reapCompletionState, s3, ctrlExecWriteState, hvalidXfer])
      (by simp [sf1, submitFlushState, sWrite, reapCompletionState, s3, ctrlExecWriteState, hvalidXfer, s2, submitWriteState, s1, s0, NvmeSystemState.init])
      (by simp [sf1, submitFlushState, sWrite, reapCompletionState, s3, ctrlExecWriteState, hvalidXfer, s2, submitWriteState, s1, s0, NvmeSystemState.init]; omega)
      (fun _ h => by cases h)
  have hf3 : LinearNvmeStep sf2 sFlush :=
    LinearNvmeStep.reapCompletion (st := sf2) (cid := cidF) (mSlot := none) (rest := [])
      (by simp [sf2, ctrlExecFlushState, sf1, submitFlushState, sWrite, reapCompletionState])
  have hstepsF : LinearNvmeSteps sWrite sFlush :=
    .step hf1 (.step hf2 (.step hf3 (.refl sFlush)))
  have hstepsAll : LinearNvmeSteps s0 sFlush :=
    .step hw1 (.step hw2 (.step hw3 (.step hw4 hstepsF)))
  have ⟨hrawAll, hsafeF, _⟩ := linear_discipline_prevents_raw_dma_race hvalid hsafe0 hstepsAll
  have hflushSeq : nvmeFlushSeq cidF sWrite sFlush :=
    ⟨sf1, sf2, hf1, hf2, hf3, rfl, rfl, rfl, rfl⟩
  have htokFlush : sFlush.dmaTokens slot = .CpuOwned := by
    simp [sFlush, sf2, sf1, sWrite, reapCompletionState, ctrlExecFlushState, submitFlushState]
  have hnandDurable : (nvmePowerLoss sFlush).nandMedia lba = payload := by
    simp only [nvmePowerLoss, NvmeSystemState.init, sFlush, sf2, sf1, sWrite, s3,
      reapCompletionState, ctrlExecFlushState, submitFlushState, ctrlExecWriteState,
      hvalidXfer, ↓reduceIte, flushCacheToNand, setVolatileCache_same]
    exact hpayEq
  -- Phase 3: Post-powerLoss Linear DMA Readback
  let sCrash := nvmePowerLoss sFlush
  have hregFlush : sFlush.dmaRegions = regions := by
    simp [sFlush, sf2, sf1, sWrite, s3, s2, s1, s0, reapCompletionState,
      ctrlExecFlushState, submitFlushState, ctrlExecWriteState, hvalidXfer,
      submitWriteState, NvmeSystemState.init]
  have hcapFlush : sFlush.sq.capacity = capacity := by
    simp [sFlush, sf2, sf1, sWrite, s3, s2, s1, s0, reapCompletionState,
      ctrlExecFlushState, submitFlushState, ctrlExecWriteState, hvalidXfer,
      submitWriteState, NvmeSystemState.init]
  have hsafeCrash : LinearDmaSafe sCrash := linearDmaSafe_init _ _ _ _ _
  have hvalidCrash : ValidDmaRegions sCrash.dmaRegions := by
    simpa [sCrash, nvmePowerLoss, NvmeSystemState.init, hregFlush] using hvalid
  let sr1 := submitReadState sCrash slot cidR lba
  let sr2 := ctrlExecReadState sr1 slot cidR lba (regions slot).1 (regions slot).2 []
  let sPostRead := reapCompletionState sr2 (some slot) []
  have hlogCrash : logicalSector sr1 lba = payload := by
    simpa [logicalSector, sr1, submitReadState, sCrash, nvmePowerLoss, NvmeSystemState.init] using hnandDurable
  have hsecLenCrash : (logicalSector sr1 lba).length = SECTOR_BYTES := by
    rw [hlogCrash, hlen]
  have hsecBneCrash : ((logicalSector sr1 lba).length != SECTOR_BYTES) = false := by
    simp [hsecLenCrash]
  have hr1 : LinearNvmeStep sCrash sr1 :=
    LinearNvmeStep.submitRead (st := sCrash) (slot := slot) (cid := cidR) (lba := lba) rfl
      (by simp [sCrash, nvmePowerLoss, NvmeSystemState.init, hcapFlush]; omega)
  have hr2 : LinearNvmeStep sr1 sr2 :=
    LinearNvmeStep.ctrlExecRead (st := sr1) (slot := slot) (cid := cidR) (lba := lba)
      (addr := (regions slot).1) (len := (regions slot).2) (pre := []) (post := [])
      (by simp [sr1, submitReadState, sCrash, nvmePowerLoss, NvmeSystemState.init, hregFlush])
      (by simp [sr1, submitReadState, sCrash, nvmePowerLoss, NvmeSystemState.init])
      (by simp [sr1, submitReadState, sCrash, nvmePowerLoss, NvmeSystemState.init, hcapFlush]; omega)
      (by simp [sr1, submitReadState])
  have hr3 : LinearNvmeStep sr2 sPostRead :=
    LinearNvmeStep.reapCompletion (st := sr2) (cid := cidR) (mSlot := some slot) (rest := [])
      (by
        simp only [sr2, ctrlExecReadState, hvalidXfer, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hsecBneCrash]
        simp only [sr1, submitReadState, sCrash, nvmePowerLoss, NvmeSystemState.init, List.nil_append])
  have hstepsR : LinearNvmeSteps sCrash sPostRead :=
    .step hr1 (.step hr2 (.step hr3 (.refl sPostRead)))
  have ⟨hrawR, hsafeR, _⟩ := linear_discipline_prevents_raw_dma_race hvalidCrash hsafeCrash hstepsR
  have hreadBack : readBytes sPostRead.hostMem (regions slot).1 SECTOR_BYTES = payload := by
    have hmemEq : sPostRead.hostMem =
        writeCqeMem (writeBytes sr1.hostMem (regions slot).1 payload) sr1.cq.capacity sr1.cq.tail
          { cid := cidR, sqHead := sr1.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := sr1.cq.phase } := by
      simp only [sPostRead, reapCompletionState, sr2, ctrlExecReadState, hvalidXfer,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsecBneCrash]
      rw [hlogCrash]
    rw [hmemEq, readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ (by rw [← hslotSec]; exact hreg.2), ← hlen]
    exact readBytes_writeBytes_same sr1.hostMem (regions slot).1 payload hbufBound
  exact ⟨sWrite, sFlush, sPostRead, hstepsW, hstepsF, hrawAll, hflushSeq, hsafeW, hsafeF,
    hsafeF.1, htokFlush, hnandDurable, hstepsR, hrawR, hsafeR, hsafeR.1,
    by simp [sPostRead, reapCompletionState], hreadBack⟩

/-! ## Section 7: Adversarial Counterexamples & Concrete Non-Vacuity Model Witness -/

/-- **Unflushed Write Lost on Power Loss Witness (using strictly disjoint
    `standardDmaRegions` & 512-byte sectors)**:
    Performing a linear NVMe write WITHOUT `nvmeFlush` leaves the sector only
    in `volatileCache`; catastrophic `nvmePowerLoss` drops the write! -/
theorem nvme_unflushed_write_lost_on_power_loss :
    let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
    let payload  : List (BitVec 8) := List.replicate SECTOR_BYTES 0xaa#8
    let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
    ∃ sWrite : NvmeSystemState,
      ValidDmaRegions s0.dmaRegions ∧
      LinearNvmeSteps s0 sWrite ∧
      sWrite.volatileCache 0 = some payload ∧
      (nvmePowerLoss sWrite).nandMedia 0 = List.replicate SECTOR_BYTES 0#8 ∧
      (nvmePowerLoss sWrite).nandMedia 0 ≠ payload := by
  let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
  let payload  : List (BitVec 8) := List.replicate SECTOR_BYTES 0xaa#8
  let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
  have hvx : isValidDmaTransfer (standardDmaRegions 0).1 (standardDmaRegions 0).2 = true :=
    standardDmaRegions_validTransfer (slot := 0) (by decide)
  let s1 := { s0 with hostMem := writeBytes s0.hostMem (standardDmaRegions 0).1 payload }
  let s2 := submitWriteState s1 0 1 0
  let s3 := ctrlExecWriteState s2 0 1 0 (standardDmaRegions 0).1 (standardDmaRegions 0).2 []
  let sWrite := reapCompletionState s3 (some 0) []
  have hw1 : LinearNvmeStep s0 s1 :=
    LinearNvmeStep.cpuWriteBuf (st := s0) (slot := 0) (data := payload) rfl
      (by simp only [s0, NvmeSystemState.init, standardDmaRegions, payload, List.length_replicate]; decide)
  have hw2 : LinearNvmeStep s1 s2 :=
    LinearNvmeStep.submitWrite (st := s1) (slot := 0) (cid := 1) (lba := 0) rfl (by decide)
  have hw3 : LinearNvmeStep s2 s3 :=
    LinearNvmeStep.ctrlExecWrite (st := s2) (slot := 0) (cid := 1) (lba := 0)
      (addr := (standardDmaRegions 0).1) (len := (standardDmaRegions 0).2) (pre := []) (post := [])
      rfl (by decide) (by decide) (by simp [s2, submitWriteState])
  have hw4 : LinearNvmeStep s3 sWrite :=
    LinearNvmeStep.reapCompletion (st := s3) (cid := 1) (mSlot := some 0) (rest := [])
      (by simp [s3, ctrlExecWriteState, hvx, s2, submitWriteState, s1, s0, NvmeSystemState.init])
  have hbound0 : (standardDmaRegions 0).1.toNat + payload.length ≤ 2 ^ 64 := by
    have hreg0 := standardDmaRegions_valid.1 0
    have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
    have hlenP : payload.length = (standardDmaRegions 0).2 := by
      simp only [payload, List.length_replicate, standardDmaRegions]; decide
    dsimp only at hreg0; omega
  have hrb : readBytes (writeBytes (fun _ => 0#8) (standardDmaRegions 0).1 payload)
      (standardDmaRegions 0).1 SECTOR_BYTES = payload := by
    have hlenP : payload.length = SECTOR_BYTES := List.length_replicate
    rw [← hlenP]
    exact readBytes_writeBytes_same (fun _ => 0#8) (standardDmaRegions 0).1 payload hbound0
  have hne : List.replicate SECTOR_BYTES (0#8) ≠ payload := by
    intro h
    have h0 := congrArg (fun l => l[0]?) h
    simp only [payload, List.getElem?_replicate] at h0
    have hpos : (0 < SECTOR_BYTES) = true := by decide
    simp only [hpos, ↓reduceIte, Option.some.injEq] at h0
    exact absurd h0 (by decide)
  have hvol : sWrite.volatileCache 0 = some payload := by
    have hsec0 : (standardDmaRegions 0).2 = SECTOR_BYTES := by decide
    have hle0 : (standardDmaRegions 0).1.toNat + (standardDmaRegions 0).2 ≤ RAM_END.toNat := by decide
    simp only [sWrite, s3, s2, s1, s0, reapCompletionState, ctrlExecWriteState, hvx, ↓reduceIte,
      submitWriteState, NvmeSystemState.init, setVolatileCache_same]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hle0, hsec0]
    exact congrArg some hrb
  have hnand0 : (nvmePowerLoss sWrite).nandMedia 0 = List.replicate SECTOR_BYTES 0#8 := by
    simp only [nvmePowerLoss, NvmeSystemState.init, sWrite, s3, s2, s1, s0,
      reapCompletionState, ctrlExecWriteState, hvx, ↓reduceIte, submitWriteState, initNand]
  exact ⟨sWrite, standardDmaRegions_valid,
    .step hw1 (.step hw2 (.step hw3 (.step hw4 (.refl sWrite)))), hvol, hnand0, hne⟩

/-- **Hardware Byte-Level DMA Race Witness (`nvme_raw_overlapping_byte_write_races`)**:
    Under unrestricted `RawNvmeStep`, writing even a SINGLE byte at offset `+17`
    inside slot 0's 512-byte DMA buffer (`RAM_BASE + 17#64`) while a DMA write
    for slot 0 is in flight genuinely sets `dmaRaceOccurred = true` and violates
    `LinearDmaSafe`! -/
theorem nvme_raw_overlapping_byte_write_races :
    let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
    let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
    ∃ sSubmitted sRaced : NvmeSystemState,
      ValidDmaRegions s0.dmaRegions ∧
      RawNvmeStep s0 sSubmitted ∧
      RawNvmeStep sSubmitted sRaced ∧
      sRaced.dmaRaceOccurred = true ∧
      ¬ LinearDmaSafe sRaced := by
  let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
  let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
  let sSubmitted := submitWriteState s0 0 1 0
  let sRaced :=
    { sSubmitted with
      hostMem := writeBytes sSubmitted.hostMem (RAM_BASE + 17#64) [0xff#8]
      dmaRaceOccurred :=
        sSubmitted.dmaRaceOccurred ||
        overlapsAnyPendingDma sSubmitted.pending (RAM_BASE + 17#64) 1 }
  have hs1 : RawNvmeStep s0 sSubmitted := RawNvmeStep.rawSubmitWrite (st := s0) (by decide)
  have hs2 : RawNvmeStep sSubmitted sRaced :=
    RawNvmeStep.rawCpuWrite (st := sSubmitted) (addr := RAM_BASE + 17#64) (data := [0xff#8])
  have hrace : sRaced.dmaRaceOccurred = true := by
    simp [sRaced, sSubmitted, submitWriteState, s0, NvmeSystemState.init,
      overlapsAnyPendingDma, NvmeCmd.dmaRange, rangesOverlap, standardDmaRegions,
      RAM_BASE, SECTOR_BYTES]
  exact ⟨sSubmitted, sRaced, standardDmaRegions_valid, hs1, hs2, hrace,
    fun hsafe => by have hr := hsafe.1; rw [hrace] at hr; exact absurd hr (by decide)⟩

/-- **Short-Sector Read Error Status Witness (`nvme_short_read_returns_error_status`)**:
    Attempting a `ctrlExecRead` on a corrupt 4-byte sector (`4 ≠ SECTOR_BYTES`)
    does NOT corrupt `hostMem` AND posts a CQE with non-zero status
    `NVME_STATUS_DATA_XFER_ERR` (`0x0004#16 ≠ 0#16`)! -/
theorem nvme_short_read_returns_error_status :
    let shortNand : Lba → List (BitVec 8) := fun _ => [1#8, 2#8, 3#8, 4#8]
    let s0 := NvmeSystemState.init (fun _ => 0x55#8) standardDmaRegions shortNand 1 16
    ∃ s1 s2 : NvmeSystemState,
      LinearNvmeStep s0 s1 ∧
      LinearNvmeStep s1 s2 ∧
      readBytes s2.hostMem (standardDmaRegions 0).1 SECTOR_BYTES =
        readBytes s0.hostMem (standardDmaRegions 0).1 SECTOR_BYTES ∧
      s2.cq.entries = [{ cid := 7, sqHead := 1, status := NVME_STATUS_DATA_XFER_ERR, phase := true }] ∧
      NVME_STATUS_DATA_XFER_ERR ≠ NVME_STATUS_SUCCESS := by
  let shortNand : Lba → List (BitVec 8) := fun _ => [1#8, 2#8, 3#8, 4#8]
  let s0 := NvmeSystemState.init (fun _ => 0x55#8) standardDmaRegions shortNand 1 16
  let s1 := submitReadState s0 0 7 0
  let s2 := ctrlExecReadState s1 0 7 0 (standardDmaRegions 0).1 (standardDmaRegions 0).2 []
  have hvx : isValidDmaTransfer (standardDmaRegions 0).1 (standardDmaRegions 0).2 = true :=
    standardDmaRegions_validTransfer (slot := 0) (by decide)
  have hstep1 : LinearNvmeStep s0 s1 :=
    LinearNvmeStep.submitRead (st := s0) (slot := 0) (cid := 7) (lba := 0) rfl (by decide)
  have hstep2 : LinearNvmeStep s1 s2 :=
    LinearNvmeStep.ctrlExecRead (st := s1) (slot := 0) (cid := 7) (lba := 0)
      (addr := (standardDmaRegions 0).1) (len := (standardDmaRegions 0).2)
      (pre := []) (post := []) rfl (by decide) (by decide) (by simp [s1, submitReadState])
  have hshort : ((logicalSector s1 0).length != SECTOR_BYTES) = true := by
    simp [logicalSector, s1, submitReadState, s0, NvmeSystemState.init, shortNand, SECTOR_BYTES]
  refine ⟨s1, s2, hstep1, hstep2, ?_, ?_, by decide⟩
  · have hsec0 : (standardDmaRegions 0).2 = SECTOR_BYTES := by decide
    simp only [s2, ctrlExecReadState, hvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshort]
    rw [readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ (by rw [← hsec0]; exact (standardDmaRegions_valid.1 0).2)]
    simp only [s1, submitReadState]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ (by rw [← hsec0]; exact (standardDmaRegions_valid.1 0).2)]
  · simp only [s2, ctrlExecReadState, hvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshort]
    simp only [s1, submitReadState, s0, NvmeSystemState.init, List.nil_append]

/-- **Invalid/Out-of-Range DMA Length Error Status Witness (`nvme_oob_dma_returns_error_status`)**:
    Submitting a DMA write on an unallocated 0-byte slot (`slot = 64`, `len = 0 ≠ 512`)
    leaves `volatileCache` completely untouched AND posts a CQE with non-zero
    error status `NVME_STATUS_INVALID_FIELD` (`0x0002#16 ≠ 0#16`)! -/
theorem nvme_oob_dma_returns_error_status :
    let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
    let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
    ∃ s1 s2 : NvmeSystemState,
      LinearNvmeStep s0 s1 ∧
      LinearNvmeStep s1 s2 ∧
      s2.volatileCache 0 = none ∧
      s2.cq.entries = [{ cid := 9, sqHead := 1, status := NVME_STATUS_INVALID_FIELD, phase := true }] ∧
      NVME_STATUS_INVALID_FIELD ≠ NVME_STATUS_SUCCESS := by
  let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
  let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
  let s1 := submitWriteState s0 64 9 0
  let s2 := ctrlExecWriteState s1 64 9 0 (standardDmaRegions 64).1 (standardDmaRegions 64).2 []
  have hbad : isValidDmaTransfer (standardDmaRegions 64).1 (standardDmaRegions 64).2 = false := by
    simp [isValidDmaTransfer, standardDmaRegions, SECTOR_BYTES]
  have hstep1 : LinearNvmeStep s0 s1 :=
    LinearNvmeStep.submitWrite (st := s0) (slot := 64) (cid := 9) (lba := 0) rfl (by decide)
  have hstep2 : LinearNvmeStep s1 s2 :=
    LinearNvmeStep.ctrlExecWrite (st := s1) (slot := 64) (cid := 9) (lba := 0)
      (addr := (standardDmaRegions 64).1) (len := (standardDmaRegions 64).2)
      (pre := []) (post := []) rfl (by decide) (by decide) (by simp [s1, submitWriteState])
  refine ⟨s1, s2, hstep1, hstep2, ?_, ?_, by decide⟩
  · simp [s2, ctrlExecWriteState, hbad, s1, submitWriteState, s0, NvmeSystemState.init]
  · simp [s2, ctrlExecWriteState, hbad, s1, submitWriteState, s0, NvmeSystemState.init]

/-- **Concrete Non-Vacuous NVMe Model Witness (`nvme_model_nonvacuous`)**:
    Instantiates a concrete NVMe cluster state with `standardDmaRegions`,
    concurrent multi-slot submissions (slots 0 and 1, exercising non-FIFO
    completion of slot 1 before slot 0!), proving ALL hypotheses of:
    1. `ValidDmaRegions` (RAM bounds + strict pairwise spatial disjointness),
    2. `LinearDmaSafe` (including `NoDup (activeDmaSlots _)` + capacity + doorbell),
    3. `linear_discipline_prevents_raw_dma_race` (`RawNvmeSteps` refinement with
       `dmaRaceOccurred = false`), and
    4. `nvme_universal_flush_durability` (post-power-loss durability of BOTH
       concurrently written LBAs!)
    hold SIMULTANEOUSLY! -/
theorem nvme_model_nonvacuous :
    let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
    let pay0 : List (BitVec 8) := List.replicate SECTOR_BYTES 0x11#8
    let pay1 : List (BitVec 8) := List.replicate SECTOR_BYTES 0x22#8
    let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 8
    ∃ sFinal : NvmeSystemState,
      ValidDmaRegions s0.dmaRegions ∧
      LinearDmaSafe s0 ∧
      LinearNvmeSteps s0 sFinal ∧
      RawNvmeSteps s0 sFinal ∧
      LinearDmaSafe sFinal ∧
      sFinal.dmaRaceOccurred = false ∧
      (nvmePowerLoss sFinal).nandMedia 0 = pay0 ∧
      (nvmePowerLoss sFinal).nandMedia 1 = pay1 := by
  let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
  let pay0 : List (BitVec 8) := List.replicate SECTOR_BYTES 0x11#8
  let pay1 : List (BitVec 8) := List.replicate SECTOR_BYTES 0x22#8
  let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 8
  have hsafe0 : LinearDmaSafe s0 := linearDmaSafe_init _ _ _ _ _
  have hvx0 : isValidDmaTransfer (standardDmaRegions 0).1 (standardDmaRegions 0).2 = true :=
    standardDmaRegions_validTransfer (slot := 0) (by decide)
  have hvx1 : isValidDmaTransfer (standardDmaRegions 1).1 (standardDmaRegions 1).2 = true :=
    standardDmaRegions_validTransfer (slot := 1) (by decide)
  -- Fill both disjoint slots 0 and 1, submit both concurrently, then non-FIFO execute slot 1 FIRST!
  let s1 := { s0 with hostMem := writeBytes s0.hostMem (standardDmaRegions 0).1 pay0 }
  let s2 := { s1 with hostMem := writeBytes s1.hostMem (standardDmaRegions 1).1 pay1 }
  let s3 := submitWriteState s2 0 10 0
  let s4 := submitWriteState s3 1 11 1
  -- Non-FIFO execution: execute pending[1] (slot 1, LBA 1) BEFORE pending[0] (slot 0, LBA 0)!
  let ps0 : PendingSubmission :=
    { slot := some 0, cmd := .write 10 0 (standardDmaRegions 0).1 (standardDmaRegions 0).2 }
  let s5 := ctrlExecWriteState s4 1 11 1 (standardDmaRegions 1).1 (standardDmaRegions 1).2 [ps0]
  let s6 := ctrlExecWriteState s5 0 10 0 (standardDmaRegions 0).1 (standardDmaRegions 0).2 []
  let s7 := submitFlushState s6 12
  let s8 := ctrlExecFlushState s7 12 []
  let sFinal := reapCompletionState (reapCompletionState (reapCompletionState s8 (some 1) [(10, some 0), (12, none)]) (some 0) [(12, none)]) none []
  have hsec0 : (standardDmaRegions 0).2 = SECTOR_BYTES := by decide
  have hsec1 : (standardDmaRegions 1).2 = SECTOR_BYTES := by decide
  have hlen0 : pay0.length = (standardDmaRegions 0).2 := by
    rw [hsec0]; exact List.length_replicate
  have hlen1 : pay1.length = (standardDmaRegions 1).2 := by
    rw [hsec1]; exact List.length_replicate
  have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
  have hbound0 : (standardDmaRegions 0).1.toNat + (standardDmaRegions 0).2 ≤ 2 ^ 64 := by
    have hreg := standardDmaRegions_valid.1 0; dsimp only at hreg; omega
  have hbound1 : (standardDmaRegions 1).1.toNat + (standardDmaRegions 1).2 ≤ 2 ^ 64 := by
    have hreg := standardDmaRegions_valid.1 1; dsimp only at hreg; omega
  have h1 : LinearNvmeStepL s0 (.cpuWriteBuf 0) s1 :=
    .cpuWriteBuf rfl hlen0
  have h2 : LinearNvmeStepL s1 (.cpuWriteBuf 1) s2 :=
    .cpuWriteBuf rfl hlen1
  have h3 : LinearNvmeStepL s2 (.submitWrite 0 10 0) s3 :=
    .submitWrite rfl (by decide)
  have h4 : LinearNvmeStepL s3 (.submitWrite 1 11 1) s4 :=
    .submitWrite (by simp [s3, submitWriteState, s2, s1, s0, NvmeSystemState.init]) (by decide)
  have hpay1Eq : readBytes s4.hostMem (standardDmaRegions 1).1 (standardDmaRegions 1).2 = pay1 := by
    have hle1 : (standardDmaRegions 1).1.toNat + (standardDmaRegions 1).2 ≤ RAM_END.toNat := by decide
    simp only [s4, s3, s2, submitWriteState]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hle1]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hle1]
    rw [← hlen1]
    exact readBytes_writeBytes_same s1.hostMem (standardDmaRegions 1).1 pay1 (by rw [hlen1]; exact hbound1)
  have hpay0Eq : readBytes s5.hostMem (standardDmaRegions 0).1 (standardDmaRegions 0).2 = pay0 := by
    have hle0 : (standardDmaRegions 0).1.toNat + (standardDmaRegions 0).2 ≤ RAM_END.toNat := by decide
    simp only [s5, ctrlExecWriteState, hvx1, ↓reduceIte, s4, s3, s2, submitWriteState]
    rw [readBytes_writeCqeMem_disjoint_dma _ _ _ _ _ _ hle0]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hle0]
    rw [readBytes_writeSqeMem_disjoint_dma _ _ _ _ _ _ hle0]
    have hdisj01 := standardDmaRegions_valid.2 1 0 (by decide)
    have hdisjW : (standardDmaRegions 1).1.toNat + pay1.length ≤ (standardDmaRegions 0).1.toNat ∨
        (standardDmaRegions 0).1.toNat + (standardDmaRegions 0).2 ≤ (standardDmaRegions 1).1.toNat := by
      rw [hlen1]; exact hdisj01
    rw [readBytes_writeBytes_disjoint s1.hostMem (standardDmaRegions 1).1 (standardDmaRegions 0).1
      pay1 (standardDmaRegions 0).2 (by rw [hlen1]; exact hbound1) hbound0 hdisjW]
    have hmem1 : s1.hostMem = writeBytes s0.hostMem (standardDmaRegions 0).1 pay0 := by
      simp only [s1]
    rw [hmem1, ← hlen0]
    exact readBytes_writeBytes_same s0.hostMem (standardDmaRegions 0).1 pay0 (by rw [hlen0]; exact hbound0)
  have h5 : LinearNvmeStepL s4 (.ctrlExecWriteOk 1 11 1 (readBytes s4.hostMem (standardDmaRegions 1).1 (standardDmaRegions 1).2)) s5 :=
    .ctrlExecWriteOk (pre := [ps0]) (post := [])
      (by simp [s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init, ps0])
      (by simp [s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
      (by simp [s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
      (by simp [s4, submitWriteState]) hvx1
  have h6 : LinearNvmeStepL s5 (.ctrlExecWriteOk 0 10 0 (readBytes s5.hostMem (standardDmaRegions 0).1 (standardDmaRegions 0).2)) s6 :=
    .ctrlExecWriteOk (pre := []) (post := [])
      (by simp [s5, ctrlExecWriteState, hvx1, ps0])
      (by simp [s5, ctrlExecWriteState, hvx1, s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
      (by simp [s5, ctrlExecWriteState, hvx1, s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
      (by simp [s5, ctrlExecWriteState, hvx1, s4, submitWriteState, s3]) hvx0
  have h7 : LinearNvmeStepL s6 (.submitFlush 12) s7 :=
    .submitFlush (by simp [s6, ctrlExecWriteState, hvx0, s5, hvx1, s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
  have h8 : LinearNvmeStepL s7 (.ctrlExecFlush 12) s8 :=
    .ctrlExecFlush (pre := []) (post := [])
      (by simp [s7, submitFlushState, s6, ctrlExecWriteState, hvx0])
      (by simp [s7, submitFlushState, s6, ctrlExecWriteState, hvx0, s5, hvx1, s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
      (by simp [s7, submitFlushState, s6, ctrlExecWriteState, hvx0, s5, hvx1, s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
      (fun _ h => by cases h)
  let s9 := reapCompletionState s8 (some 1) [(10, some 0), (12, none)]
  let s10 := reapCompletionState s9 (some 0) [(12, none)]
  have h9 : LinearNvmeStepL s8 (.reapCompletion 11 (some 1)) s9 :=
    .reapCompletion (by simp [s8, ctrlExecFlushState, s7, submitFlushState, s6, ctrlExecWriteState, hvx0, s5, hvx1, s4, submitWriteState, s3, s2, s1, s0, NvmeSystemState.init])
  have h10 : LinearNvmeStepL s9 (.reapCompletion 10 (some 0)) s10 :=
    .reapCompletion rfl
  have h11 : LinearNvmeStepL s10 (.reapCompletion 12 none) sFinal :=
    .reapCompletion rfl
  have htraceAll : LinearNvmeTrace s0
      [.cpuWriteBuf 0, .cpuWriteBuf 1, .submitWrite 0 10 0, .submitWrite 1 11 1,
       .ctrlExecWriteOk 1 11 1 (readBytes s4.hostMem (standardDmaRegions 1).1 (standardDmaRegions 1).2),
       .ctrlExecWriteOk 0 10 0 (readBytes s5.hostMem (standardDmaRegions 0).1 (standardDmaRegions 0).2),
       .submitFlush 12, .ctrlExecFlush 12,
       .reapCompletion 11 (some 1), .reapCompletion 10 (some 0), .reapCompletion 12 none] sFinal :=
    .step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.step h6 (.step h7 (.step h8 (.step h9 (.step h10 (.step h11 (.refl sFinal)))))))))))
  have hstepsAll : LinearNvmeSteps s0 sFinal :=
    linearNvmeSteps_iff_trace.mpr ⟨_, htraceAll⟩
  have ⟨hrawAll, hsafeF, hraceF⟩ :=
    linear_discipline_prevents_raw_dma_race standardDmaRegions_valid hsafe0 hstepsAll
  have hdur0 : (nvmePowerLoss sFinal).nandMedia 0 = pay0 := by
    rw [← hpay0Eq]
    exact nvme_universal_flush_durability
      (.step h1 (.step h2 (.step h3 (.step h4 (.step h5 (.refl s5))))))
      h6 (.step h7 (.refl s7)) h8
      (.step h9 (.step h10 (.step h11 (.refl sFinal))))
      (fun _ _ _ hm => by simp at hm)
      (fun _ _ _ hm => by simp at hm)
  have hdur1 : (nvmePowerLoss sFinal).nandMedia 1 = pay1 := by
    rw [← hpay1Eq]
    exact nvme_universal_flush_durability
      (.step h1 (.step h2 (.step h3 (.step h4 (.refl s4)))))
      h5 (.step h6 (.step h7 (.refl s7))) h8
      (.step h9 (.step h10 (.step h11 (.refl sFinal))))
      (fun _ _ _ hm => by simp at hm)
      (fun _ _ _ hm => by simp at hm)
  exact ⟨sFinal, standardDmaRegions_valid, hsafe0, hstepsAll, hrawAll, hsafeF, hraceF, hdur0, hdur1⟩

/-- **RAM-Backed SQE/CQE Round-Trip Witness (`nvme_ram_sq_cq_roundtrip_witness`)**:
    Verifies that submitting a write and completing it genuinely serializes the exact
    64-byte SQE and 16-byte CQE into host RAM (`NVME_SQ_BASE`, `NVME_CQ_BASE`) and
    decodes them back bit-for-bit via `readSqeMem` and `readCqeMem`. -/
theorem nvme_ram_sq_cq_roundtrip_witness :
    let initNand : Lba → List (BitVec 8) := fun _ => List.replicate SECTOR_BYTES 0#8
    let s0 := NvmeSystemState.init (fun _ => 0#8) standardDmaRegions initNand 1 16
    let s1 := submitWriteState s0 0 42 7
    let s2 := ctrlExecWriteState s1 0 42 7 (standardDmaRegions 0).1 (standardDmaRegions 0).2 []
    readSqeMem s1.hostMem 16 0 = some (.write 42 7 (standardDmaRegions 0).1 (standardDmaRegions 0).2) ∧
    readCqeMem s2.hostMem 16 0 = some { cid := 42, sqHead := 1, status := NVME_STATUS_SUCCESS, phase := true } := by
  constructor
  · exact readSqeMem_writeSqeMem_same (fun _ => 0#8) 16 0
      (.write 42 7 (standardDmaRegions 0).1 (standardDmaRegions 0).2) (by decide) (by decide) (by decide)
  · have hvx : isValidDmaTransfer (standardDmaRegions 0).1 (standardDmaRegions 0).2 = true :=
      standardDmaRegions_validTransfer (slot := 0) (by decide)
    simp only [ctrlExecWriteState, hvx, ↓reduceIte, submitWriteState, NvmeSystemState.init]
    exact readCqeMem_writeCqeMem_same _ 16 0
      { cid := 42, sqHead := 1, status := NVME_STATUS_SUCCESS, phase := true }
      (by decide) (by decide) (by decide)

end WrelaTargets.Devices.Nvme
