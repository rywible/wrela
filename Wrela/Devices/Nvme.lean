/-
  Wrela.Devices.Nvme: Formal NVMe host-controller MMIO specification over
  `Wrela.Isa.Rv64` byte-addressable RAM with:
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
import Wrela.Isa.Rv64

namespace Wrela.Devices.Nvme

open Wrela.Isa.Rv64

/-! ## Section 1: NVMe MMIO Register Map, Sector Geometry & Spatial Disjointness -/

/-- Logical Block Address (LBA) identifying a durable storage sector. -/
abbrev Lba := Nat

/-- DMA buffer slot identifier managed by the host NVMe driver. -/
abbrev DmaSlotId := Nat

/-- Fixed NVMe namespace LBA sector size (512 bytes). -/
def SECTOR_BYTES : Nat := 512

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

/-- State update for submitting an `NvmeCmd.write` and transferring `slot` to `ControllerOwned`. -/
def submitWriteState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat) (lba : Lba) :
    NvmeSystemState :=
  let addr := (st.dmaRegions slot).1
  let len  := (st.dmaRegions slot).2
  let cmd  := NvmeCmd.write cid lba addr len
  { st with
    sq        := { st.sq with entries := st.sq.entries ++ [cmd], tail := st.sq.tail + 1 }
    doorbell  := { st.doorbell with sqTailDoorbell := st.sq.tail + 1 }
    dmaTokens := setToken st.dmaTokens slot .ControllerOwned
    pending   := st.pending ++ [{ slot := some slot, cmd := cmd }] }

/-- State update for submitting an `NvmeCmd.read` and transferring `slot` to `ControllerOwned`. -/
def submitReadState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat) (lba : Lba) :
    NvmeSystemState :=
  let addr := (st.dmaRegions slot).1
  let len  := (st.dmaRegions slot).2
  let cmd  := NvmeCmd.read cid lba addr len
  { st with
    sq        := { st.sq with entries := st.sq.entries ++ [cmd], tail := st.sq.tail + 1 }
    doorbell  := { st.doorbell with sqTailDoorbell := st.sq.tail + 1 }
    dmaTokens := setToken st.dmaTokens slot .ControllerOwned
    pending   := st.pending ++ [{ slot := some slot, cmd := cmd }] }

/-- State update for submitting an `NvmeCmd.flush`. -/
def submitFlushState (st : NvmeSystemState) (cid : Nat) : NvmeSystemState :=
  let cmd := NvmeCmd.flush cid
  { st with
    sq       := { st.sq with entries := st.sq.entries ++ [cmd], tail := st.sq.tail + 1 }
    doorbell := { st.doorbell with sqTailDoorbell := st.sq.tail + 1 }
    pending  := st.pending ++ [{ slot := none, cmd := cmd }] }

/-- State update for controller executing a DMA `write` with fixed `SECTOR_BYTES`
    and RAM-range validation:
    - Valid transfer: reads `SECTOR_BYTES` bytes into `volatileCache`, posts
      `NVME_STATUS_SUCCESS`.
    - Invalid length or out-of-range DMA: leaves `volatileCache` untouched and
      posts non-zero `NVME_STATUS_INVALID_FIELD`! -/
def ctrlExecWriteState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat)
    (lba : Lba) (addr : Word) (len : Nat) (rem : List PendingSubmission) : NvmeSystemState :=
  if isValidDmaTransfer addr len then
    let payload := readBytes st.hostMem addr len
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := st.cq.phase }
    { st with
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)]
      volatileCache  := setVolatileCache st.volatileCache lba payload }
  else
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_INVALID_FIELD, phase := st.cq.phase }
    { st with
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }

/-- State update for controller executing a DMA `read` with fixed `SECTOR_BYTES`
    validation:
    - Out-of-range or wrong-length DMA: leaves `hostMem` untouched, posts
      non-zero `NVME_STATUS_INVALID_FIELD`.
    - Short/corrupt sector (`sector.length ≠ SECTOR_BYTES`): leaves `hostMem`
      untouched, posts non-zero `NVME_STATUS_DATA_XFER_ERR`!
    - Valid 512-byte sector & buffer: DMAs exact sector into `hostMem` and posts
      `NVME_STATUS_SUCCESS`. -/
def ctrlExecReadState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat)
    (lba : Lba) (addr : Word) (len : Nat) (rem : List PendingSubmission) : NvmeSystemState :=
  let sector := logicalSector st lba
  if !isValidDmaTransfer addr len then
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_INVALID_FIELD, phase := st.cq.phase }
    { st with
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }
  else if sector.length != SECTOR_BYTES then
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_DATA_XFER_ERR, phase := st.cq.phase }
    { st with
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }
  else
    let cqe : NvmeCompletion :=
      { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := st.cq.phase }
    { st with
      hostMem        := writeBytes st.hostMem addr sector
      sq             := { st.sq with head := st.sq.head + 1 }
      cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
      pending        := rem
      completedSlots := st.completedSlots ++ [(cid, some slot)] }

/-- State update for controller executing a durable `flush` from `volatileCache` to `nandMedia`. -/
def ctrlExecFlushState (st : NvmeSystemState) (cid : Nat) (rem : List PendingSubmission) :
    NvmeSystemState :=
  let cqe : NvmeCompletion :=
    { cid := cid, sqHead := st.sq.head + 1, status := NVME_STATUS_SUCCESS, phase := st.cq.phase }
  { st with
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

  /-- Controller non-FIFO-selects ANY pending `NvmeCmd.flush` (gated by
      `sq.head < doorbell.sqTailDoorbell` and `cq.capacity`), drains ALL entries
      from `volatileCache` durably into `nandMedia`, and posts `CQE`. -/
  | ctrlExecFlush {st : NvmeSystemState} {cid : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := none, cmd := .flush cid } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity) :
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

  /-- Unrestricted non-FIFO controller `flush` (doorbell + CQ capacity gated). -/
  | rawCtrlExecFlush {st : NvmeSystemState} {cid : Nat} {pre post : List PendingSubmission}
      (hpending : st.pending = pre ++ { slot := none, cmd := .flush cid } :: post)
      (hdb : st.sq.head < st.doorbell.sqTailDoorbell)
      (hcq : st.completedSlots.length < st.cq.capacity) :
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
  | ctrlExecFlush _ _ _ | reapCompletion _ =>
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
  | ctrlExecFlush hpending hdb hcq =>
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
  | ctrlExecFlush hpending hdb hcq =>
    exact RawNvmeStep.rawCtrlExecFlush hpending hdb hcq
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
      (hcq : st.completedSlots.length < st.cq.capacity) :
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
    | ctrlExecFlush hpend hdb hcq => exact ⟨_, .ctrlExecFlush hpend hdb hcq⟩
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
    | ctrlExecFlush hpend hdb hcq => exact .ctrlExecFlush hpend hdb hcq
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
  | ctrlExecFlush _ _ _ =>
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
      | ctrlExecFlush _ _ _ =>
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
    | ctrlExecFlush _ _ _ =>
      simpa [ctrlExecFlushState, flushCacheToNand, logicalSector] using hlogF0
  have hlogF1 : logicalSector sF1 lba = payload := by
    cases hflush with
    | ctrlExecFlush _ _ _ =>
      simpa [logicalSector, ctrlExecFlushState, flushCacheToNand] using hlogF0
  have ⟨hnandFinal, _⟩ := linearNvmeTrace_preserves_durable_nand hpost hnoPost hnandF1 hlogF1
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
    have hmemEq : sPostRead.hostMem = writeBytes sr1.hostMem (regions slot).1 payload := by
      simp only [sPostRead, reapCompletionState, sr2, ctrlExecReadState, hvalidXfer,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsecBneCrash]
      rw [hlogCrash]
    rw [hmemEq, ← hlen]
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
    simp only [sWrite, s3, s2, s1, s0, reapCompletionState, ctrlExecWriteState, hvx, ↓reduceIte,
      submitWriteState, NvmeSystemState.init, setVolatileCache_same]
    rw [hsec0]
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
      s2.hostMem = s0.hostMem ∧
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
  · simp only [s2, ctrlExecReadState, hvx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshort]
    rfl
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
    have hmem4 : s4.hostMem = writeBytes s1.hostMem (standardDmaRegions 1).1 pay1 := by
      simp only [s4, s3, s2, submitWriteState]
    rw [hmem4, ← hlen1]
    exact readBytes_writeBytes_same s1.hostMem (standardDmaRegions 1).1 pay1 (by rw [hlen1]; exact hbound1)
  have hpay0Eq : readBytes s5.hostMem (standardDmaRegions 0).1 (standardDmaRegions 0).2 = pay0 := by
    have hmem5 : s5.hostMem = writeBytes s1.hostMem (standardDmaRegions 1).1 pay1 := by
      simp only [s5, ctrlExecWriteState, hvx1, ↓reduceIte, s4, submitWriteState, s3, s2]
    rw [hmem5]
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

end Wrela.Devices.Nvme
