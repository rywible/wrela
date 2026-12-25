/-
  Wrela.Devices.VirtioBlk: Audited VirtIO MMIO v1/v2 block device model for QEMU `virt`
  (`0x10001000..0x10008000`, `magic = 0x74726976`, `device_id = 2`), featuring:
    - Pairwise physical disjointness (`DisjointDmaRegions`) across ALL registered DMA
      regions (vring desc/avail/used, data buffers, 16B request headers, 1B status bytes),
    - Non-tautological physical-byte `NoDmaRace` defined over an unrestricted raw RAM/bus
      step model (`RawVirtioStep`) with a concrete race-violation witness theorem,
    - Live RAM decoding of `VirtioBlkReqHdr` from `s.ram reqHdrAddr` in `virtioDeviceProcess`
      (zero cached ghost request structs),
    - Mandatory pre-DMA and post-DMA `FENCE` enforcement (`cpuReadDma` requires post-reclaim
      `fenced = true`),
    - Full queue/pending/token reset in `virtioHandshakeInit`,
    - Exact VirtIO 1.2 `used.len` (`1` for OUT, `513` for IN) and wrapping `BitVec 16`
      ring indices indexed modulo `queueSize`.
-/

import Wrela.Isa.Rv64Priv

namespace Wrela.Devices.VirtioBlk

open Wrela.Isa.Rv64
open Wrela.Isa.Rv64Priv

/-! ## VirtIO MMIO Constants (v1 Legacy & v2 Modern on QEMU `virt`) -/

def VIRTIO_MMIO_BASE   : Word := 0x10001000#64
def VIRTIO_MMIO_STRIDE : Nat  := 0x1000
def VIRTIO_MMIO_SLOTS  : Nat  := 8

def VIRTIO_MAGIC          : BitVec 32 := 0x74726976#32  -- "virt" little-endian
def VIRTIO_VERSION_V1     : BitVec 32 := 1#32
def VIRTIO_VERSION_V2     : BitVec 32 := 2#32
def VIRTIO_DEVICE_ID_BLK  : BitVec 32 := 2#32

-- VirtIO MMIO Register Offsets (VirtIO 1.0/1.2 spec Section 4.2.2)
def VIRTIO_MMIO_MAGIC_VALUE         : Nat := 0x000
def VIRTIO_MMIO_VERSION             : Nat := 0x004
def VIRTIO_MMIO_DEVICE_ID           : Nat := 0x008
def VIRTIO_MMIO_VENDOR_ID           : Nat := 0x00c
def VIRTIO_MMIO_DEVICE_FEATURES     : Nat := 0x010
def VIRTIO_MMIO_DEVICE_FEATURES_SEL : Nat := 0x014
def VIRTIO_MMIO_DRIVER_FEATURES     : Nat := 0x020
def VIRTIO_MMIO_DRIVER_FEATURES_SEL : Nat := 0x024
def VIRTIO_MMIO_GUEST_PAGE_SIZE     : Nat := 0x028  -- v1 legacy
def VIRTIO_MMIO_QUEUE_SEL           : Nat := 0x030
def VIRTIO_MMIO_QUEUE_NUM_MAX       : Nat := 0x034
def VIRTIO_MMIO_QUEUE_NUM           : Nat := 0x038
def VIRTIO_MMIO_QUEUE_ALIGN         : Nat := 0x03c  -- v1 legacy
def VIRTIO_MMIO_QUEUE_PFN           : Nat := 0x040  -- v1 legacy
def VIRTIO_MMIO_QUEUE_READY         : Nat := 0x044  -- v2 modern
def VIRTIO_MMIO_QUEUE_NOTIFY        : Nat := 0x050
def VIRTIO_MMIO_INTERRUPT_STATUS    : Nat := 0x060
def VIRTIO_MMIO_INTERRUPT_ACK       : Nat := 0x064
def VIRTIO_MMIO_STATUS              : Nat := 0x070
def VIRTIO_MMIO_QUEUE_DESC_LOW      : Nat := 0x080  -- v2 modern
def VIRTIO_MMIO_QUEUE_DESC_HIGH     : Nat := 0x084
def VIRTIO_MMIO_QUEUE_DRIVER_LOW    : Nat := 0x090  -- v2 modern
def VIRTIO_MMIO_QUEUE_DRIVER_HIGH   : Nat := 0x094
def VIRTIO_MMIO_QUEUE_DEVICE_LOW    : Nat := 0x0a0  -- v2 modern
def VIRTIO_MMIO_QUEUE_DEVICE_HIGH   : Nat := 0x0a4
def VIRTIO_MMIO_CONFIG              : Nat := 0x100

-- Device Status Handshake Flags
def STATUS_ACK         : BitVec 32 := 0x01#32
def STATUS_DRIVER      : BitVec 32 := 0x02#32
def STATUS_DRIVER_OK   : BitVec 32 := 0x04#32
def STATUS_FEATURES_OK : BitVec 32 := 0x08#32
def STATUS_FAILED      : BitVec 32 := 0x80#32

def STATUS_READY_V1 : BitVec 32 := STATUS_ACK ||| STATUS_DRIVER ||| STATUS_DRIVER_OK
def STATUS_READY_V2 : BitVec 32 :=
  STATUS_ACK ||| STATUS_DRIVER ||| STATUS_FEATURES_OK ||| STATUS_DRIVER_OK

-- Split Virtqueue Descriptor Flags
def VRING_DESC_F_NEXT  : BitVec 16 := 0x0001#16
def VRING_DESC_F_WRITE : BitVec 16 := 0x0002#16

-- VirtIO Block Request Types & Status Codes
def VIRTIO_BLK_T_IN    : BitVec 32 := 0#32  -- Read sector from disk into guest RAM
def VIRTIO_BLK_T_OUT   : BitVec 32 := 1#32  -- Write sector from guest RAM to disk
def VIRTIO_BLK_S_OK    : BitVec 8  := 0#8
def VIRTIO_BLK_S_IOERR : BitVec 8  := 1#8

def SECTOR_SIZE  : Nat := 512
def REQ_HDR_SIZE : Nat := 16
def MAX_QSIZE    : Nat := 32768

/-- Compute base MMIO address of VirtIO slot `idx` (`0..7`). -/
def virtioSlotAddr (idx : Nat) : Word :=
  VIRTIO_MMIO_BASE + BitVec.ofNat 64 (idx * VIRTIO_MMIO_STRIDE)

/-- Check whether `(magic, version, deviceId)` identifies a supported VirtIO v1/v2 block device. -/
def isVirtioBlkDevice (magic version deviceId : BitVec 32) : Bool :=
  magic == VIRTIO_MAGIC &&
  (version == VIRTIO_VERSION_V1 || version == VIRTIO_VERSION_V2) &&
  deviceId == VIRTIO_DEVICE_ID_BLK

/-! ## Split Virtqueue Rings (Wrapping `BitVec 16` Indices Mod `queueSize`) -/

/-- Ring slot index computed modulo `queueSize`. -/
def ringSlot (idx : BitVec 16) (qSize : Nat) : Nat :=
  idx.toNat % qSize

theorem ringSlot_lt (idx : BitVec 16) (qSize : Nat) (hq : 0 < qSize) :
    ringSlot idx qSize < qSize :=
  Nat.mod_lt _ hq

/-- Split virtqueue descriptor entry (16 bytes in memory). -/
structure VirtqDesc where
  addr  : Word
  len   : BitVec 32
  flags : BitVec 16
  next  : BitVec 16
  deriving DecidableEq, Repr

/-- Split virtqueue available ring header + modulo-indexed ring entries (`idx : BitVec 16`). -/
structure VirtqAvail where
  flags : BitVec 16 := 0#16
  idx   : BitVec 16 := 0#16
  ring  : Nat → BitVec 16 := fun _ => 0#16

/-- Split virtqueue used ring element (8 bytes in memory). -/
structure VirtqUsedElem where
  id  : BitVec 32
  len : BitVec 32
  deriving DecidableEq, Repr

/-- Split virtqueue used ring header + modulo-indexed ring entries (`idx : BitVec 16`). -/
structure VirtqUsed where
  flags : BitVec 16 := 0#16
  idx   : BitVec 16 := 0#16
  ring  : Nat → VirtqUsedElem := fun _ => { id := 0#32, len := 0#32 }

/-- VirtIO block request header (16 bytes in RAM: `type: u32, reserved: u32, sector: u64`). -/
structure VirtioBlkReqHdr where
  reqType  : BitVec 32
  reserved : BitVec 32 := 0#32
  sector   : Nat
  deriving DecidableEq, Repr

/-- Exact 512-byte disk sector contents. -/
abbrev SectorData := Fin SECTOR_SIZE → BitVec 8

/-- All-zero 512-byte sector (used to zero `DMA_RX_BUF` before disk read). -/
def zeroSector : SectorData := fun _ => 0#8

/-! ## Physical RAM Read/Write Operations for Sectors and 16B Request Headers -/

/-- Read a contiguous 512-byte sector from byte-addressable RAM starting at `base`. -/
def readSectorMem (mem : Word → BitVec 8) (base : Word) : SectorData :=
  fun i => mem (base + BitVec.ofNat 64 i.val)

/-- Write a contiguous 512-byte sector into byte-addressable RAM starting at `base`. -/
def writeSectorMem (mem : Word → BitVec 8) (base : Word) (data : SectorData) : Word → BitVec 8 :=
  fun a =>
    let off := (a - base).toNat
    if h : off < SECTOR_SIZE then data ⟨off, h⟩ else mem a

/-- Serialize a 16-byte `VirtioBlkReqHdr` into little-endian guest RAM at `addr`. -/
def writeReqHdrMem (mem : Word → BitVec 8) (addr : Word) (hdr : VirtioBlkReqHdr) : Word → BitVec 8 :=
  let m1 := writeWord  mem addr          hdr.reqType
  let m2 := writeWord  m1  (addr + 4#64) hdr.reserved
  let m3 := writeDword m2  (addr + 8#64) (BitVec.ofNat 64 hdr.sector)
  m3

/-- Decode a 16-byte `VirtioBlkReqHdr` directly from little-endian guest RAM at `addr`. -/
def readReqHdrMem (mem : Word → BitVec 8) (addr : Word) : VirtioBlkReqHdr :=
  { reqType  := readWord  mem addr
    reserved := readWord  mem (addr + 4#64)
    sector   := (readDword mem (addr + 8#64)).toNat }

private theorem bv64_sub_add_cancel (base offset : Word) :
    (base + offset) - base = offset := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hb := base.isLt
  have ho := offset.isLt
  omega

private theorem writeWord_byte_outside (m : Word → BitVec 8) (a c : Word) (v : BitVec 32)
    (ha : a.toNat + 4 ≤ 2 ^ 64)
    (hdisj : c.toNat < a.toNat ∨ a.toNat + 4 ≤ c.toNat) :
    writeWord m a v c = m c := by
  have hne : ∀ k : Nat, k < 4 → c ≠ a + BitVec.ofNat 64 k := by
    intro k hk heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    omega
  have h0 : c ≠ a := by intro heq; have := congrArg BitVec.toNat heq; omega
  have h1 := hne 1 (by omega)
  have h2 := hne 2 (by omega)
  have h3 := hne 3 (by omega)
  simp only [writeWord, writeByte, h0, h1, h2, h3, ↓reduceIte]

private theorem writeDword_byte_outside (m : Word → BitVec 8) (a c : Word) (v : Word)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hdisj : c.toNat < a.toNat ∨ a.toNat + 8 ≤ c.toNat) :
    writeDword m a v c = m c := by
  have hne : ∀ k : Nat, k < 8 → c ≠ a + BitVec.ofNat 64 k := by
    intro k hk heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    omega
  have h0 : c ≠ a := by intro heq; have := congrArg BitVec.toNat heq; omega
  have h1 := hne 1 (by omega)
  have h2 := hne 2 (by omega)
  have h3 := hne 3 (by omega)
  have h4 := hne 4 (by omega)
  have h5 := hne 5 (by omega)
  have h6 := hne 6 (by omega)
  have h7 := hne 7 (by omega)
  simp only [writeDword, writeByte, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

private theorem writeReqHdrMem_byte_outside (m : Word → BitVec 8) (a c : Word) (hdr : VirtioBlkReqHdr)
    (ha : a.toNat + REQ_HDR_SIZE ≤ 2 ^ 64)
    (hdisj : c.toNat < a.toNat ∨ a.toNat + REQ_HDR_SIZE ≤ c.toNat) :
    writeReqHdrMem m a hdr c = m c := by
  unfold REQ_HDR_SIZE at ha hdisj
  have ha4 : (a + 4#64).toNat = a.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeReqHdrMem
  rw [writeDword_byte_outside _ (a + 8#64) c _ (by omega) (by omega)]
  rw [writeWord_byte_outside _ (a + 4#64) c _ (by omega) (by omega)]
  rw [writeWord_byte_outside _ a c _ (by omega) (by omega)]

private theorem readWord_writeWord_same (m : Word → BitVec 8) (a : Word) (v : BitVec 32) :
    readWord (writeWord m a v) a = v := by
  have hne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have ha := a.isLt
    omega
  have h01 : a ≠ a + 1#64 := by
    intro h; have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; have := a.isLt; omega
  have h02 : a ≠ a + 2#64 := by
    intro h; have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; have := a.isLt; omega
  have h03 : a ≠ a + 3#64 := by
    intro h; have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; have := a.isLt; omega
  have h12 : a + 1#64 ≠ a + 2#64 := hne 1 2 (by omega) (by omega) (by omega)
  have h13 : a + 1#64 ≠ a + 3#64 := hne 1 3 (by omega) (by omega) (by omega)
  have h23 : a + 2#64 ≠ a + 3#64 := hne 2 3 (by omega) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [readWord, writeWord, writeByte, h01, h02, h03, h12, h13, h23, ↓reduceIte,
             BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hv := v.isLt
  omega

/-- Reading back a 16-byte `VirtioBlkReqHdr` written at `addr` recovers the exact header. -/
theorem readReqHdrMem_writeReqHdrMem_same (mem : Word → BitVec 8) (addr : Word)
    (hdr : VirtioBlkReqHdr)
    (ha : addr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64)
    (hsec : hdr.sector < 2 ^ 64) :
    readReqHdrMem (writeReqHdrMem mem addr hdr) addr = hdr := by
  unfold REQ_HDR_SIZE at ha
  have ha4 : (addr + 4#64).toNat = addr.toNat + 4 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha8 : (addr + 8#64).toNat = addr.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold readReqHdrMem writeReqHdrMem
  cases hdr with
  | mk reqType reserved sector =>
    dsimp only at hsec ⊢
    congr 1
    · -- reqType at addr..addr+3: unaffected by writeDword at addr+8 and writeWord at addr+4
      have hb : ∀ k : Nat, k < 4 →
          writeDword (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved)
            (addr + 8#64) (BitVec.ofNat 64 sector) (addr + BitVec.ofNat 64 k) =
          writeWord mem addr reqType (addr + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : (addr + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [writeDword_byte_outside _ (addr + 8#64) _ _ (by omega) (by omega)]
        rw [writeWord_byte_outside _ (addr + 4#64) _ _ (by omega) (by omega)]
      have h0 : writeDword (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved)
          (addr + 8#64) (BitVec.ofNat 64 sector) addr = writeWord mem addr reqType addr := by
        simpa using hb 0 (by omega)
      have h1 := hb 1 (by omega)
      have h2 := hb 2 (by omega)
      have h3 := hb 3 (by omega)
      have hrw : readWord (writeDword (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved)
          (addr + 8#64) (BitVec.ofNat 64 sector)) addr = readWord (writeWord mem addr reqType) addr := by
        unfold readWord; rw [h0, h1, h2, h3]
      rw [hrw]
      exact readWord_writeWord_same mem addr reqType
    · -- reserved at addr+4..addr+7: unaffected by writeDword at addr+8
      have hb : ∀ k : Nat, k < 4 →
          writeDword (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved)
            (addr + 8#64) (BitVec.ofNat 64 sector) ((addr + 4#64) + BitVec.ofNat 64 k) =
          writeWord (writeWord mem addr reqType) (addr + 4#64) reserved ((addr + 4#64) + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : ((addr + 4#64) + BitVec.ofNat 64 k).toNat = addr.toNat + 4 + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        exact writeDword_byte_outside _ (addr + 8#64) _ _ (by omega) (by omega)
      have h0 : writeDword (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved)
          (addr + 8#64) (BitVec.ofNat 64 sector) (addr + 4#64) =
          writeWord (writeWord mem addr reqType) (addr + 4#64) reserved (addr + 4#64) := by
        simpa using hb 0 (by omega)
      have h1 := hb 1 (by omega)
      have h2 := hb 2 (by omega)
      have h3 := hb 3 (by omega)
      have hrw : readWord (writeDword (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved)
          (addr + 8#64) (BitVec.ofNat 64 sector)) (addr + 4#64) =
          readWord (writeWord (writeWord mem addr reqType) (addr + 4#64) reserved) (addr + 4#64) := by
        unfold readWord; rw [h0, h1, h2, h3]
      rw [hrw]
      exact readWord_writeWord_same _ (addr + 4#64) reserved
    · -- sector at addr+8..addr+15
      rw [readDword_writeDword_same]
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hsec

/-- Reading back a 512-byte sector written at `base` recovers the exact 512 bytes. -/
theorem readSectorMem_writeSectorMem_same (mem : Word → BitVec 8) (base : Word) (data : SectorData) :
    readSectorMem (writeSectorMem mem base data) base = data := by
  funext i
  unfold readSectorMem writeSectorMem
  have hi : i.val < SECTOR_SIZE := i.isLt
  have hsub : (base + BitVec.ofNat 64 i.val - base).toNat = i.val := by
    rw [bv64_sub_add_cancel]
    simp only [BitVec.toNat_ofNat]
    have hlt : i.val < 2 ^ 64 := by unfold SECTOR_SIZE at hi; omega
    exact Nat.mod_eq_of_lt hlt
  simp only [hsub, hi, ↓reduceDIte]

/-- Writing a 512-byte sector at `base1` leaves any disjoint 512-byte sector at `base2` intact. -/
theorem readSectorMem_writeSectorMem_disjoint (mem : Word → BitVec 8)
    (base1 base2 : Word) (data : SectorData)
    (h1 : base1.toNat + SECTOR_SIZE ≤ 2 ^ 64)
    (h2 : base2.toNat + SECTOR_SIZE ≤ 2 ^ 64)
    (hdisj : base1.toNat + SECTOR_SIZE ≤ base2.toNat ∨ base2.toNat + SECTOR_SIZE ≤ base1.toNat) :
    readSectorMem (writeSectorMem mem base1 data) base2 = readSectorMem mem base2 := by
  funext i
  unfold readSectorMem writeSectorMem
  have hi : i.val < SECTOR_SIZE := i.isLt
  have hnot : ¬ ((base2 + BitVec.ofNat 64 i.val - base1).toNat < SECTOR_SIZE) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb1 := base1.isLt
    have hb2 := base2.isLt
    unfold SECTOR_SIZE at *
    omega
  simp only [hnot, ↓reduceDIte]

/-- Writing a 16-byte `VirtioBlkReqHdr` disjoint from `[base, base + 512)` preserves the sector. -/
theorem readSectorMem_writeReqHdrMem_disjoint (mem : Word → BitVec 8)
    (base hdrAddr : Word) (hdr : VirtioBlkReqHdr)
    (hbase : base.toNat + SECTOR_SIZE ≤ 2 ^ 64)
    (hhdr : hdrAddr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64)
    (hdisj : hdrAddr.toNat + REQ_HDR_SIZE ≤ base.toNat ∨ base.toNat + SECTOR_SIZE ≤ hdrAddr.toNat) :
    readSectorMem (writeReqHdrMem mem hdrAddr hdr) base = readSectorMem mem base := by
  funext i
  unfold readSectorMem
  have hi : i.val < SECTOR_SIZE := i.isLt
  have hbyte : (base + BitVec.ofNat 64 i.val).toNat = base.toNat + i.val := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold SECTOR_SIZE at *; omega
  apply writeReqHdrMem_byte_outside mem hdrAddr (base + BitVec.ofNat 64 i.val) hdr hhdr
  unfold SECTOR_SIZE REQ_HDR_SIZE at *; omega

/-- Writing a single status byte at `statusAddr` outside `[base, base + 512)` preserves the sector. -/
theorem readSectorMem_writeByte_disjoint (mem : Word → BitVec 8)
    (base statusAddr : Word) (v : BitVec 8)
    (hbase : base.toNat + SECTOR_SIZE ≤ 2 ^ 64)
    (hdisj : statusAddr.toNat < base.toNat ∨ base.toNat + SECTOR_SIZE ≤ statusAddr.toNat) :
    readSectorMem (writeByte mem statusAddr v) base = readSectorMem mem base := by
  funext i
  unfold readSectorMem writeByte
  have hi : i.val < SECTOR_SIZE := i.isLt
  have hne : base + BitVec.ofNat 64 i.val ≠ statusAddr := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    unfold SECTOR_SIZE at *
    omega
  simp only [hne, ↓reduceIte]

/-! ## Physical DMA Regions, Pairwise Disjointness & Non-Tautological Race Model -/

/-- Linear ownership state of a DMA buffer: exclusively either CPU or VirtIO Device. -/
inductive DmaOwner where
  | Cpu
  | Device
  deriving DecidableEq, Repr

/-- Physical DMA region `[base, base + len)` in 64-bit physical address space. -/
structure DmaRegion where
  base : Word
  len  : Nat
  deriving DecidableEq, Repr

/-- Region does not wrap past `2^64`. -/
def DmaRegion.inBounds (r : DmaRegion) : Prop :=
  r.base.toNat + r.len ≤ 2 ^ 64

/-- Physical byte membership `addr ∈ [r.base, r.base + r.len)`. -/
def DmaRegion.containsAddr (r : DmaRegion) (addr : Word) : Prop :=
  r.base.toNat ≤ addr.toNat ∧ addr.toNat < r.base.toNat + r.len

/-- Physical byte-range disjointness between two DMA regions. -/
def DmaRegion.disjoint (r1 r2 : DmaRegion) : Prop :=
  r1.base.toNat + r1.len ≤ r2.base.toNat ∨ r2.base.toNat + r2.len ≤ r1.base.toNat

/-- Physical byte-range overlap: there exists a physical byte address `a` in BOTH `r1` and `r2`. -/
def DmaRegion.overlaps (r1 r2 : DmaRegion) : Prop :=
  ∃ a : Word, r1.containsAddr a ∧ r2.containsAddr a

theorem DmaRegion.disjoint_symm {r1 r2 : DmaRegion}
    (h : DmaRegion.disjoint r1 r2) : DmaRegion.disjoint r2 r1 := by
  cases h with
  | inl hle => exact Or.inr hle
  | inr hle => exact Or.inl hle

theorem DmaRegion.disjoint_not_overlaps {r1 r2 : DmaRegion}
    (h : DmaRegion.disjoint r1 r2) : ¬ DmaRegion.overlaps r1 r2 := by
  rintro ⟨a, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩
  cases h with
  | inl hle => omega
  | inr hle => omega

/-- Pairwise physical disjointness + address-space bounds across a list of DMA regions. -/
def PairwiseDisjoint : List DmaRegion → Prop
  | [] => True
  | r :: rs => r.inBounds ∧ (∀ r' ∈ rs, DmaRegion.disjoint r r') ∧ PairwiseDisjoint rs

/-- Decidable checker for `PairwiseDisjoint`. -/
def DmaRegion.inBoundsBool (r : DmaRegion) : Bool :=
  decide (r.base.toNat + r.len ≤ 2 ^ 64)

def DmaRegion.disjointBool (r1 r2 : DmaRegion) : Bool :=
  decide (r1.base.toNat + r1.len ≤ r2.base.toNat) ||
  decide (r2.base.toNat + r2.len ≤ r1.base.toNat)

def pairwiseDisjointBool : List DmaRegion → Bool
  | [] => true
  | r :: rs => r.inBoundsBool && rs.all (DmaRegion.disjointBool r) && pairwiseDisjointBool rs

theorem pairwiseDisjointBool_sound : ∀ rs : List DmaRegion,
    pairwiseDisjointBool rs = true → PairwiseDisjoint rs
  | [], _ => trivial
  | r :: rs, h => by
    unfold pairwiseDisjointBool at h
    have ⟨h12, htail⟩ := Bool.and_eq_true_iff.mp h
    have ⟨hb, hall⟩ := Bool.and_eq_true_iff.mp h12
    unfold DmaRegion.inBoundsBool at hb
    refine ⟨by unfold DmaRegion.inBounds; exact of_decide_eq_true hb, ?_, pairwiseDisjointBool_sound rs htail⟩
    intro r' hr'
    have hd := List.all_eq_true.mp hall r' hr'
    unfold DmaRegion.disjointBool at hd
    cases Bool.or_eq_true_iff.mp hd with
    | inl h1 => exact Or.inl (of_decide_eq_true h1)
    | inr h2 => exact Or.inr (of_decide_eq_true h2)

theorem pairwiseDisjoint_mem_inBounds : ∀ {rs : List DmaRegion},
    PairwiseDisjoint rs → ∀ {r}, r ∈ rs → r.inBounds
  | [], _, _, hm => by cases hm
  | r0 :: rs, ⟨hb0, _, htail⟩, r, hm => by
    cases List.mem_cons.mp hm with
    | inl heq => rw [heq]; exact hb0
    | inr hmem => exact pairwiseDisjoint_mem_inBounds htail hmem

theorem pairwiseDisjoint_append_left : ∀ {as bs : List DmaRegion},
    PairwiseDisjoint (as ++ bs) → PairwiseDisjoint as
  | [], _, _ => trivial
  | _ :: _, bs, ⟨hb, hd, htail⟩ =>
    ⟨hb, fun r' hr' => hd r' (List.mem_append_left bs hr'),
     pairwiseDisjoint_append_left htail⟩

theorem pairwiseDisjoint_append_right : ∀ {as bs : List DmaRegion},
    PairwiseDisjoint (as ++ bs) → PairwiseDisjoint bs
  | [], _, hp => hp
  | _ :: _, _, ⟨_, _, htail⟩ => pairwiseDisjoint_append_right htail

theorem pairwiseDisjoint_append_cross : ∀ {as bs : List DmaRegion},
    PairwiseDisjoint (as ++ bs) →
    ∀ {r1 r2}, r1 ∈ as → r2 ∈ bs → DmaRegion.disjoint r1 r2
  | [], _, _, _, _, h1, _ => by cases h1
  | _ :: as, bs, ⟨_, hd, htail⟩, r1, r2, h1, h2 => by
    cases List.mem_cons.mp h1 with
    | inl heq => rw [heq]; exact hd r2 (List.mem_append_right as h2)
    | inr hmem => exact pairwiseDisjoint_append_cross htail hmem h2

theorem pairwiseDisjoint_getElem : ∀ {rs : List DmaRegion},
    PairwiseDisjoint rs →
    ∀ {i j : Nat} (hi : i < rs.length) (hj : j < rs.length),
      i ≠ j → DmaRegion.disjoint rs[i] rs[j]
  | [], _, _, _, hi, _, _ => by cases hi
  | _ :: _, ⟨_, _, _⟩, 0, 0, _, _, hne => absurd rfl hne
  | _ :: rs, ⟨_, hd, _⟩, 0, j + 1, _, hj, _ =>
    hd (rs[j]'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
  | _ :: rs, ⟨_, hd, _⟩, i + 1, 0, hi, _, _ =>
    DmaRegion.disjoint_symm (hd (rs[i]'(Nat.lt_of_succ_lt_succ hi)) (List.getElem_mem _))
  | _ :: _, ⟨_, _, htail⟩, i + 1, j + 1, hi, hj, hne =>
    pairwiseDisjoint_getElem htail (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/-- Linear DMA buffer ownership token encoding:
    - `owner`: exclusive ownership (`Cpu` vs `Device`)
    - `fenced`: whether a RISC-V `FENCE iorw, iorw` barrier has been executed since the last
      CPU write or device reclaim (required BEFORE `QueueNotify` AND BEFORE `cpuReadDma`)
    - `submitIdx`: wrapping 16-bit virtqueue `avail.idx` snapshot at ownership transfer. -/
structure DmaToken where
  bufId     : Nat
  region    : DmaRegion
  owner     : DmaOwner
  fenced    : Bool
  submitIdx : BitVec 16
  deriving DecidableEq, Repr

/-- Bus actor performing a physical RAM access. -/
inductive BusActor where
  | Cpu
  | Device
  deriving DecidableEq, Repr

/-- Recorded physical-byte RAM bus transaction capturing the actor, accessed physical
    byte range `[region.base, region.base + region.len)`, read/write kind, and the exact
    physical regions owned by the Device and CPU at the moment of the access. -/
structure RawBusEvent where
  actor         : BusActor
  region        : DmaRegion
  isWrite       : Bool
  deviceRegions : List DmaRegion
  cpuRegions    : List DmaRegion
  deriving DecidableEq, Repr

/-- A physical bus event causes a physical-byte DMA race iff:
    - A CPU read/write touches ANY physical byte address belonging to ANY `Device`-owned
      region (an active Device-owned DMA buffer, or an in-flight `reqHdr`/`status`), OR
    - A Device read/write touches ANY physical byte address belonging to ANY `Cpu`-owned
      DMA data buffer. -/
def RawBusEvent.hasPhysicalRace (ev : RawBusEvent) : Prop :=
  match ev.actor with
  | .Cpu    => ∃ r ∈ ev.deviceRegions, DmaRegion.overlaps ev.region r
  | .Device => ∃ r ∈ ev.cpuRegions, DmaRegion.overlaps ev.region r

/-- Complete VirtIO-Blk MMIO + split virtqueue + registered DMA regions + raw physical bus log.
    Note: `pendingReq` holds ONLY physical pointers `(bufId, reqHdrAddr, statusAddr)` — never
    a cached ghost `VirtioBlkReqHdr`! -/
structure VirtioBlkSystem where
  ram           : Word → BitVec 8
  disk          : Nat → SectorData
  version       : BitVec 32
  status        : BitVec 32
  queueSize     : Nat
  queueReady    : Bool
  vringDesc     : DmaRegion
  vringAvail    : DmaRegion
  vringUsed     : DmaRegion
  bufCount      : Nat
  tokens        : Nat → DmaToken
  reqHdrRegions : List DmaRegion
  statusRegions : List DmaRegion
  descs         : Nat → VirtqDesc
  avail         : VirtqAvail
  used          : VirtqUsed
  pendingReq    : Option (Nat × Word × Word) -- (bufId, reqHdrAddr, statusAddr)
  busLog        : List RawBusEvent

/-- List of all registered 512-byte data-buffer DMA regions (`0 .. bufCount - 1`). -/
def VirtioBlkSystem.dataRegions (s : VirtioBlkSystem) : List DmaRegion :=
  (List.range s.bufCount).map (fun i => (s.tokens i).region)

/-- List of ALL registered physical DMA regions in the system:
    vring descriptor/avail/used tables, all data buffers, all 16B request headers, and all 1B status bytes. -/
def VirtioBlkSystem.allRegisteredRegions (s : VirtioBlkSystem) : List DmaRegion :=
  [s.vringDesc, s.vringAvail, s.vringUsed] ++
  s.dataRegions ++
  s.reqHdrRegions ++
  s.statusRegions

/-- Explicit system invariant: ALL registered DMA regions (vrings, data buffers, `reqHdr`s,
    and `status` bytes) are in-bounds and pairwise physically disjoint. -/
def DisjointDmaRegions (s : VirtioBlkSystem) : Prop :=
  PairwiseDisjoint s.allRegisteredRegions

/-- Physical regions currently owned by the VirtIO Device: all `Device`-owned data buffers
    plus the in-flight 16B `reqHdr` and 1B `status` while a request is pending. -/
def VirtioBlkSystem.deviceOwnedRegions (s : VirtioBlkSystem) : List DmaRegion :=
  let devBufs := ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Device)).map
    (fun i => (s.tokens i).region)
  match s.pendingReq with
  | none => devBufs
  | some (_, hdrAddr, stAddr) =>
    devBufs ++ [{ base := hdrAddr, len := REQ_HDR_SIZE }, { base := stAddr, len := 1 }]

/-- Physical data-buffer regions currently owned by the CPU. -/
def VirtioBlkSystem.cpuOwnedDataRegions (s : VirtioBlkSystem) : List DmaRegion :=
  ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Cpu)).map
    (fun i => (s.tokens i).region)

/-- Well-formedness of an in-flight request: its buffer, 16B header, and 1B status are
    registered regions and the data buffer is currently `Device`-owned. -/
def PendingReqValid (s : VirtioBlkSystem) : Prop :=
  match s.pendingReq with
  | none => True
  | some (bufId, hdrAddr, stAddr) =>
    bufId < s.bufCount ∧
    (s.tokens bufId).owner = DmaOwner.Device ∧
    { base := hdrAddr, len := REQ_HDR_SIZE } ∈ s.reqHdrRegions ∧
    { base := stAddr, len := 1 } ∈ s.statusRegions

/-- Non-tautological physical-byte DMA race-freedom invariant:
    NO physical RAM read or write recorded in `busLog` overlapped any physical byte owned
    by the opposite bus actor. -/
def NoDmaRace (s : VirtioBlkSystem) : Prop :=
  ∀ ev ∈ s.busLog, ¬ ev.hasPhysicalRace

/-! ## Unrestricted Raw Physical RAM Step Model (`RawVirtioStep`) -/

/-- Unrestricted physical CPU/Device RAM step model: executes raw physical byte reads/writes
    at ANY address WITHOUT checking DMA ownership tokens, and logs every access into `busLog`
    so overlapping physical accesses are detected by `NoDmaRace`. -/
inductive RawVirtioStep where
  | cpuReadBytes   (region : DmaRegion)
  | cpuWriteBytes  (region : DmaRegion) (newRam : Word → BitVec 8)
  | cpuWriteSector (base : Word) (data : SectorData)
  | cpuWriteReqHdr (addr : Word) (hdr : VirtioBlkReqHdr)
  | cpuWriteByte   (addr : Word) (v : BitVec 8)
  | devReadBytes   (region : DmaRegion)
  | devWriteBytes  (region : DmaRegion) (newRam : Word → BitVec 8)
  | devWriteSector (base : Word) (data : SectorData)
  | devWriteByte   (addr : Word) (v : BitVec 8)

/-- Record a raw physical bus event into `s.busLog`. -/
def recordBusEvent (s : VirtioBlkSystem) (actor : BusActor) (region : DmaRegion)
    (isWrite : Bool) : List RawBusEvent :=
  s.busLog ++ [{
    actor         := actor
    region        := region
    isWrite       := isWrite
    deviceRegions := s.deviceOwnedRegions
    cpuRegions    := s.cpuOwnedDataRegions
  }]

/-- Execute an unrestricted `RawVirtioStep` directly on RAM and append its physical access
    event to `busLog`. -/
def execRawStep (s : VirtioBlkSystem) : RawVirtioStep → VirtioBlkSystem
  | .cpuReadBytes r =>
    { s with busLog := recordBusEvent s .Cpu r false }
  | .cpuWriteBytes r newRam =>
    { s with ram := newRam, busLog := recordBusEvent s .Cpu r true }
  | .cpuWriteSector base data =>
    { s with
      ram    := writeSectorMem s.ram base data
      busLog := recordBusEvent s .Cpu { base := base, len := SECTOR_SIZE } true }
  | .cpuWriteReqHdr addr hdr =>
    { s with
      ram    := writeReqHdrMem s.ram addr hdr
      busLog := recordBusEvent s .Cpu { base := addr, len := REQ_HDR_SIZE } true }
  | .cpuWriteByte addr v =>
    { s with
      ram    := writeByte s.ram addr v
      busLog := recordBusEvent s .Cpu { base := addr, len := 1 } true }
  | .devReadBytes r =>
    { s with busLog := recordBusEvent s .Device r false }
  | .devWriteBytes r newRam =>
    { s with ram := newRam, busLog := recordBusEvent s .Device r true }
  | .devWriteSector base data =>
    { s with
      ram    := writeSectorMem s.ram base data
      busLog := recordBusEvent s .Device { base := base, len := SECTOR_SIZE } true }
  | .devWriteByte addr v =>
    { s with
      ram    := writeByte s.ram addr v
      busLog := recordBusEvent s .Device { base := addr, len := 1 } true }

/-- Projection preservation lemmas for `execRawStep` (keeps proof terms $O(1)$ without unfolding). -/
@[simp] theorem execRawStep_disk (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).disk = s.disk := by cases st <;> rfl
@[simp] theorem execRawStep_version (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).version = s.version := by cases st <;> rfl
@[simp] theorem execRawStep_status (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).status = s.status := by cases st <;> rfl
@[simp] theorem execRawStep_queueSize (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).queueSize = s.queueSize := by cases st <;> rfl
@[simp] theorem execRawStep_queueReady (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).queueReady = s.queueReady := by cases st <;> rfl
@[simp] theorem execRawStep_vringDesc (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).vringDesc = s.vringDesc := by cases st <;> rfl
@[simp] theorem execRawStep_vringAvail (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).vringAvail = s.vringAvail := by cases st <;> rfl
@[simp] theorem execRawStep_vringUsed (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).vringUsed = s.vringUsed := by cases st <;> rfl
@[simp] theorem execRawStep_bufCount (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).bufCount = s.bufCount := by cases st <;> rfl
@[simp] theorem execRawStep_tokens (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).tokens = s.tokens := by cases st <;> rfl
@[simp] theorem execRawStep_reqHdrRegions (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).reqHdrRegions = s.reqHdrRegions := by cases st <;> rfl
@[simp] theorem execRawStep_statusRegions (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).statusRegions = s.statusRegions := by cases st <;> rfl
@[simp] theorem execRawStep_descs (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).descs = s.descs := by cases st <;> rfl
@[simp] theorem execRawStep_avail (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).avail = s.avail := by cases st <;> rfl
@[simp] theorem execRawStep_used (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).used = s.used := by cases st <;> rfl
@[simp] theorem execRawStep_pendingReq (s : VirtioBlkSystem) (st : RawVirtioStep) : (execRawStep s st).pendingReq = s.pendingReq := by cases st <;> rfl
@[simp] theorem execRawStep_deviceOwnedRegions (s : VirtioBlkSystem) (st : RawVirtioStep) :
    (execRawStep s st).deviceOwnedRegions = s.deviceOwnedRegions := by
  unfold VirtioBlkSystem.deviceOwnedRegions; simp
@[simp] theorem execRawStep_cpuOwnedDataRegions (s : VirtioBlkSystem) (st : RawVirtioStep) :
    (execRawStep s st).cpuOwnedDataRegions = s.cpuOwnedDataRegions := by
  unfold VirtioBlkSystem.cpuOwnedDataRegions; simp
@[simp] theorem execRawStep_allRegisteredRegions (s : VirtioBlkSystem) (st : RawVirtioStep) :
    (execRawStep s st).allRegisteredRegions = s.allRegisteredRegions := by
  unfold VirtioBlkSystem.allRegisteredRegions VirtioBlkSystem.dataRegions; simp
@[simp] theorem execRawStep_ram_devReadBytes (s : VirtioBlkSystem) (r : DmaRegion) :
    (execRawStep s (.devReadBytes r)).ram = s.ram := rfl
@[simp] theorem execRawStep_ram_devWriteBytes (s : VirtioBlkSystem) (r : DmaRegion) (m : Word → BitVec 8) :
    (execRawStep s (.devWriteBytes r m)).ram = m := rfl
@[simp] theorem execRawStep_ram_devWriteSector (s : VirtioBlkSystem) (b : Word) (d : SectorData) :
    (execRawStep s (.devWriteSector b d)).ram = writeSectorMem s.ram b d := rfl
@[simp] theorem execRawStep_ram_devWriteByte (s : VirtioBlkSystem) (a : Word) (v : BitVec 8) :
    (execRawStep s (.devWriteByte a v)).ram = writeByte s.ram a v := rfl
@[simp] theorem execRawStep_ram_cpuWriteBytes (s : VirtioBlkSystem) (r : DmaRegion) (m : Word → BitVec 8) :
    (execRawStep s (.cpuWriteBytes r m)).ram = m := rfl
@[simp] theorem execRawStep_ram_cpuWriteSector (s : VirtioBlkSystem) (b : Word) (d : SectorData) :
    (execRawStep s (.cpuWriteSector b d)).ram = writeSectorMem s.ram b d := rfl
@[simp] theorem execRawStep_ram_cpuWriteReqHdr (s : VirtioBlkSystem) (a : Word) (h : VirtioBlkReqHdr) :
    (execRawStep s (.cpuWriteReqHdr a h)).ram = writeReqHdrMem s.ram a h := rfl

private theorem noDmaRace_devReadBytes {s : VirtioBlkSystem} (hrace : NoDmaRace s) (reg : DmaRegion)
    (h : ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint reg r) :
    NoDmaRace (execRawStep s (.devReadBytes reg)) := by
  intro x hx
  unfold execRawStep recordBusEvent at hx
  cases List.mem_append.mp hx with
  | inl hm => exact hrace x hm
  | inr hs =>
    simp only [List.mem_singleton] at hs; subst hs
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (h r hr) hov

private theorem noDmaRace_devWriteBytes {s : VirtioBlkSystem} (hrace : NoDmaRace s)
    (reg : DmaRegion) (newRam : Word → BitVec 8)
    (h : ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint reg r) :
    NoDmaRace (execRawStep s (.devWriteBytes reg newRam)) := by
  intro x hx
  unfold execRawStep recordBusEvent at hx
  cases List.mem_append.mp hx with
  | inl hm => exact hrace x hm
  | inr hs =>
    simp only [List.mem_singleton] at hs; subst hs
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (h r hr) hov

private theorem noDmaRace_devWriteSector {s : VirtioBlkSystem} (hrace : NoDmaRace s)
    (base : Word) (data : SectorData)
    (h : ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint { base := base, len := SECTOR_SIZE } r) :
    NoDmaRace (execRawStep s (.devWriteSector base data)) := by
  intro x hx
  unfold execRawStep recordBusEvent at hx
  cases List.mem_append.mp hx with
  | inl hm => exact hrace x hm
  | inr hs =>
    simp only [List.mem_singleton] at hs; subst hs
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (h r hr) hov

private theorem noDmaRace_devWriteByte {s : VirtioBlkSystem} (hrace : NoDmaRace s)
    (addr : Word) (v : BitVec 8)
    (h : ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint { base := addr, len := 1 } r) :
    NoDmaRace (execRawStep s (.devWriteByte addr v)) := by
  intro x hx
  unfold execRawStep recordBusEvent at hx
  cases List.mem_append.mp hx with
  | inl hm => exact hrace x hm
  | inr hs =>
    simp only [List.mem_singleton] at hs; subst hs
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (h r hr) hov

private theorem noDmaRace_cpuWriteBytes {s : VirtioBlkSystem} (hrace : NoDmaRace s)
    (reg : DmaRegion) (newRam : Word → BitVec 8)
    (h : ∀ r ∈ s.deviceOwnedRegions, DmaRegion.disjoint reg r) :
    NoDmaRace (execRawStep s (.cpuWriteBytes reg newRam)) := by
  intro x hx
  unfold execRawStep recordBusEvent at hx
  cases List.mem_append.mp hx with
  | inl hm => exact hrace x hm
  | inr hs =>
    simp only [List.mem_singleton] at hs; subst hs
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (h r hr) hov

/-- Apply a single `RawVirtioStep` to `ram` without copying `VirtioBlkSystem`. -/
def stepRawRam (ram : Word → BitVec 8) : RawVirtioStep → Word → BitVec 8
  | .cpuReadBytes _         => ram
  | .cpuWriteBytes _ newRam => newRam
  | .cpuWriteSector b data  => writeSectorMem ram b data
  | .cpuWriteReqHdr a hdr   => writeReqHdrMem ram a hdr
  | .cpuWriteByte a v       => writeByte ram a v
  | .devReadBytes _         => ram
  | .devWriteBytes _ newRam => newRam
  | .devWriteSector b data  => writeSectorMem ram b data
  | .devWriteByte a v       => writeByte ram a v

/-- Region accessed by a `RawVirtioStep`. -/
def RawVirtioStep.region : RawVirtioStep → DmaRegion
  | .cpuReadBytes r       => r
  | .cpuWriteBytes r _    => r
  | .cpuWriteSector b _   => { base := b, len := SECTOR_SIZE }
  | .cpuWriteReqHdr a _   => { base := a, len := REQ_HDR_SIZE }
  | .cpuWriteByte a _     => { base := a, len := 1 }
  | .devReadBytes r       => r
  | .devWriteBytes r _    => r
  | .devWriteSector b _   => { base := b, len := SECTOR_SIZE }
  | .devWriteByte a _     => { base := a, len := 1 }

/-- True iff a `RawVirtioStep` is a device-initiated physical bus step. -/
def RawVirtioStep.isDeviceStep : RawVirtioStep → Bool
  | .devReadBytes _ | .devWriteBytes _ _ | .devWriteSector _ _ | .devWriteByte _ _ => true
  | _ => false

/-- Build the `RawBusEvent` recorded by a single `RawVirtioStep`. -/
def stepRawEvent (devRegs cpuRegs : List DmaRegion) (st : RawVirtioStep) : RawBusEvent :=
  { actor         := if st.isDeviceStep then BusActor.Device else BusActor.Cpu
    region        := st.region
    isWrite       := match st with | .cpuReadBytes _ | .devReadBytes _ => false | _ => true
    deviceRegions := devRegs
    cpuRegions    := cpuRegs }

/-- Execute a finite list of raw physical RAM bus steps in order without duplicating
    `VirtioBlkSystem` fields (proven identical to `steps.foldl execRawStep s`). -/
def execRawSteps (s : VirtioBlkSystem) (steps : List RawVirtioStep) : VirtioBlkSystem :=
  { s with
    ram    := steps.foldl stepRawRam s.ram
    busLog := s.busLog ++ steps.map (stepRawEvent s.deviceOwnedRegions s.cpuOwnedDataRegions) }

theorem execRawSteps_eq_foldl_execRawStep (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    execRawSteps s steps = steps.foldl execRawStep s := by
  induction steps generalizing s with
  | nil => simp [execRawSteps]
  | cons st rest ih =>
    simp only [List.foldl_cons]
    rw [← ih (execRawStep s st)]
    have h1 : execRawStep s st =
        { s with
          ram    := stepRawRam s.ram st
          busLog := s.busLog ++ [stepRawEvent s.deviceOwnedRegions s.cpuOwnedDataRegions st] } := by
      cases st <;> rfl
    unfold execRawSteps
    rw [execRawStep_deviceOwnedRegions, execRawStep_cpuOwnedDataRegions]
    cases st <;> simp [execRawStep, recordBusEvent, stepRawRam, stepRawEvent,
                       RawVirtioStep.isDeviceStep, RawVirtioStep.region, List.append_assoc]

@[simp] theorem execRawSteps_disk (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).disk = s.disk := rfl
@[simp] theorem execRawSteps_version (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).version = s.version := rfl
@[simp] theorem execRawSteps_status (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).status = s.status := rfl
@[simp] theorem execRawSteps_queueSize (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).queueSize = s.queueSize := rfl
@[simp] theorem execRawSteps_queueReady (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).queueReady = s.queueReady := rfl
@[simp] theorem execRawSteps_vringDesc (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).vringDesc = s.vringDesc := rfl
@[simp] theorem execRawSteps_vringAvail (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).vringAvail = s.vringAvail := rfl
@[simp] theorem execRawSteps_vringUsed (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).vringUsed = s.vringUsed := rfl
@[simp] theorem execRawSteps_bufCount (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).bufCount = s.bufCount := rfl
@[simp] theorem execRawSteps_tokens (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).tokens = s.tokens := rfl
@[simp] theorem execRawSteps_reqHdrRegions (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).reqHdrRegions = s.reqHdrRegions := rfl
@[simp] theorem execRawSteps_statusRegions (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).statusRegions = s.statusRegions := rfl
@[simp] theorem execRawSteps_descs (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).descs = s.descs := rfl
@[simp] theorem execRawSteps_avail (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).avail = s.avail := rfl
@[simp] theorem execRawSteps_used (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).used = s.used := rfl
@[simp] theorem execRawSteps_pendingReq (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).pendingReq = s.pendingReq := rfl
@[simp] theorem execRawSteps_allRegisteredRegions (s : VirtioBlkSystem) (steps : List RawVirtioStep) :
    (execRawSteps s steps).allRegisteredRegions = s.allRegisteredRegions := rfl

theorem execRawSteps_ram_last_devWriteBytes (s : VirtioBlkSystem) (pref : List RawVirtioStep)
    (reg : DmaRegion) (newRam : Word → BitVec 8) :
    (execRawSteps s (pref ++ [.devWriteBytes reg newRam])).ram = newRam := by
  simp [execRawSteps, List.foldl_append, stepRawRam]

theorem execRawSteps_ram_last_cpuWriteBytes (s : VirtioBlkSystem) (pref : List RawVirtioStep)
    (reg : DmaRegion) (newRam : Word → BitVec 8) :
    (execRawSteps s (pref ++ [.cpuWriteBytes reg newRam])).ram = newRam := by
  simp [execRawSteps, List.foldl_append, stepRawRam]

private theorem noDmaRace_of_busLog_eq {s1 s2 : VirtioBlkSystem}
    (h : s1.busLog = s2.busLog) (hr : NoDmaRace s2) : NoDmaRace s1 := by
  unfold NoDmaRace; rw [h]; exact hr

private theorem execRawSteps_dev_noDmaRace (s : VirtioBlkSystem) (steps : List RawVirtioStep)
    (hrace : NoDmaRace s)
    (hsteps : ∀ st ∈ steps, st.isDeviceStep = true ∧
      ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint st.region r) :
    NoDmaRace (execRawSteps s steps) := by
  intro ev hev
  unfold execRawSteps at hev
  cases List.mem_append.mp hev with
  | inl hm => exact hrace ev hm
  | inr hmap =>
    rcases List.mem_map.mp hmap with ⟨st, hst, rfl⟩
    have ⟨hdev, hdisjSt⟩ := hsteps st hst
    unfold stepRawEvent RawBusEvent.hasPhysicalRace
    simp only [hdev, ↓reduceIte]
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (hdisjSt r hr) hov

private theorem execRawSteps_cpu_noDmaRace (s : VirtioBlkSystem) (steps : List RawVirtioStep)
    (hrace : NoDmaRace s)
    (hsteps : ∀ st ∈ steps, st.isDeviceStep = false ∧
      ∀ r ∈ s.deviceOwnedRegions, DmaRegion.disjoint st.region r) :
    NoDmaRace (execRawSteps s steps) := by
  intro ev hev
  unfold execRawSteps at hev
  cases List.mem_append.mp hev with
  | inl hm => exact hrace ev hm
  | inr hmap =>
    rcases List.mem_map.mp hmap with ⟨st, hst, rfl⟩
    have ⟨hcpu, hdisjSt⟩ := hsteps st hst
    unfold stepRawEvent RawBusEvent.hasPhysicalRace
    simp only [hcpu, Bool.false_eq_true, ↓reduceIte]
    rintro ⟨r, hr, hov⟩
    exact DmaRegion.disjoint_not_overlaps (hdisjSt r hr) hov

/-- Non-tautological witness: an unrestricted `RawVirtioStep.cpuWriteByte` writing to ANY
    physical byte inside a `Device`-owned DMA buffer VIOLATES `NoDmaRace`! -/
theorem rawCpuWrite_causes_physical_dma_race (s : VirtioBlkSystem)
    (bufId : Nat) (hbuf : bufId < s.bufCount)
    (hdev : (s.tokens bufId).owner = DmaOwner.Device)
    (addr : Word) (hmem : (s.tokens bufId).region.containsAddr addr) (v : BitVec 8) :
    ¬ NoDmaRace (execRawStep s (.cpuWriteByte addr v)) := by
  intro hrace
  have hlog :
      { actor         := BusActor.Cpu
        region        := { base := addr, len := 1 }
        isWrite       := true
        deviceRegions := s.deviceOwnedRegions
        cpuRegions    := s.cpuOwnedDataRegions } ∈
      (execRawStep s (.cpuWriteByte addr v)).busLog := by
    simp [execRawStep, recordBusEvent]
  have hno := hrace _ hlog
  apply hno
  refine ⟨(s.tokens bufId).region, ?_, ?_⟩
  · unfold VirtioBlkSystem.deviceOwnedRegions
    have hmemDev : (s.tokens bufId).region ∈
        ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Device)).map
          (fun i => (s.tokens i).region) := by
      rw [List.mem_map]
      refine ⟨bufId, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr hbuf, beq_iff_eq.mpr hdev⟩
    cases s.pendingReq with
    | none => exact hmemDev
    | some _ => exact List.mem_append_left _ hmemDev
  · refine ⟨addr, ?_, hmem⟩
    dsimp only [DmaRegion.containsAddr]
    exact ⟨Nat.le_refl _, by omega⟩

/-! ## Helper Functions & Linear-Token-Obeying Driver/Device Operations -/

/-- Update one DMA token in the ownership table. -/
def setToken (tokens : Nat → DmaToken) (bufId : Nat) (tok : DmaToken) : Nat → DmaToken :=
  fun k => if k = bufId then tok else tokens k

/-- Update one 512-byte sector on the virtual disk. -/
def writeDiskSector (disk : Nat → SectorData) (sector : Nat) (data : SectorData) : Nat → SectorData :=
  fun sec => if sec = sector then data else disk sec

/-- True iff the VirtIO status handshake reached `DRIVER_OK` (including `FEATURES_OK` for v2). -/
def VirtioBlkSystem.isReady (s : VirtioBlkSystem) : Bool :=
  s.queueReady &&
  decide (3 ≤ s.queueSize) &&
  (if s.version == VIRTIO_VERSION_V2 then
     (s.status &&& STATUS_READY_V2) == STATUS_READY_V2
   else if s.version == VIRTIO_VERSION_V1 then
     (s.status &&& STATUS_READY_V1) == STATUS_READY_V1
   else
     false)

/-- Perform the standard VirtIO v1/v2 reset + handshake:
    `RESET(0) -> ACK -> DRIVER -> (FEATURES_OK if v2) -> queue setup -> DRIVER_OK`.
    Explicitly resets descriptors, avail/used rings, `pendingReq`, and all DMA token
    ownerships back to `Cpu` (unfenced, `submitIdx = 0#16`) while keeping registered regions. -/
def virtioHandshakeInit (s : VirtioBlkSystem) (version : BitVec 32) (qSize : Nat) :
    Option VirtioBlkSystem :=
  let vringSizesOk :=
    decide (3 ≤ qSize) && decide (qSize ≤ MAX_QSIZE) &&
    decide (16 * qSize ≤ s.vringDesc.len) &&
    decide (6 + 2 * qSize ≤ s.vringAvail.len) &&
    decide (6 + 8 * qSize ≤ s.vringUsed.len)
  let resetDescs : Nat → VirtqDesc :=
    fun _ => { addr := 0#64, len := 0#32, flags := 0#16, next := 0#16 }
  let resetTokens : Nat → DmaToken :=
    fun i => { s.tokens i with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 }
  if version == VIRTIO_VERSION_V2 && vringSizesOk then
    some { s with
      version    := VIRTIO_VERSION_V2
      status     := STATUS_READY_V2
      queueSize  := qSize
      queueReady := true
      descs      := resetDescs
      avail      := {}
      used       := {}
      tokens     := resetTokens
      pendingReq := none }
  else if version == VIRTIO_VERSION_V1 && vringSizesOk then
    some { s with
      version    := VIRTIO_VERSION_V1
      status     := STATUS_READY_V1
      queueSize  := qSize
      queueReady := true
      descs      := resetDescs
      avail      := {}
      used       := {}
      tokens     := resetTokens
      pendingReq := none }
  else
    none

/-- Linear CPU write to a 512-byte DMA buffer: permitted ONLY when `bufId < bufCount` and
    `owner == DmaOwner.Cpu`. Executes via `execRawStep (.cpuWriteSector ...)` and clears
    `fenced := false` so a pre-DMA `FENCE` is mandatory before `QueueNotify`. -/
def cpuWriteDma (s : VirtioBlkSystem) (bufId : Nat) (data : SectorData) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  if decide (bufId < s.bufCount) && tok.owner == DmaOwner.Cpu && tok.region.len == SECTOR_SIZE then
    let sRaw := execRawStep s (.cpuWriteSector tok.region.base data)
    let tok' := { tok with fenced := false }
    some { sRaw with tokens := setToken s.tokens bufId tok' }
  else
    none

/-- Linear CPU write of a 16-byte `VirtioBlkReqHdr` into guest RAM at a registered header
    region while no request is in flight. Executes via `execRawStep (.cpuWriteReqHdr ...)`. -/
def cpuWriteReqHdr (s : VirtioBlkSystem) (reqHdrAddr : Word) (hdr : VirtioBlkReqHdr) :
    Option VirtioBlkSystem :=
  if s.pendingReq.isNone &&
     s.reqHdrRegions.contains { base := reqHdrAddr, len := REQ_HDR_SIZE } &&
     (hdr.reqType == VIRTIO_BLK_T_IN || hdr.reqType == VIRTIO_BLK_T_OUT) &&
     decide (hdr.sector < 2 ^ 64) then
    some (execRawStep s (.cpuWriteReqHdr reqHdrAddr hdr))
  else
    none

/-- Linear CPU read from a 512-byte DMA buffer: permitted ONLY when `bufId < bufCount`,
    `owner == DmaOwner.Cpu`, AND `fenced == true` (enforcing a mandatory post-DMA `FENCE`
    after `reclaim` before reading DMA-written bytes!). Executes via `execRawStep (.cpuReadBytes ...)`. -/
def cpuReadDma (s : VirtioBlkSystem) (bufId : Nat) : Option (SectorData × VirtioBlkSystem) :=
  let tok := s.tokens bufId
  if decide (bufId < s.bufCount) && tok.owner == DmaOwner.Cpu &&
     tok.fenced && tok.region.len == SECTOR_SIZE then
    let sRaw := execRawStep s (.cpuReadBytes tok.region)
    some (readSectorMem s.ram tok.region.base, sRaw)
  else
    none

/-- Execute a RISC-V `FENCE iorw, iorw` (`PrivInstr.FENCE 0#4 0xf#4 0xf#4 .x0 .x0`) on DMA
    buffer `bufId`: requires `bufId < bufCount` and CPU ownership, setting `fenced := true`. -/
def cpuFenceDma (s : VirtioBlkSystem) (bufId : Nat) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  if decide (bufId < s.bufCount) && tok.owner == DmaOwner.Cpu then
    some { s with tokens := setToken s.tokens bufId { tok with fenced := true } }
  else
    none

/-- Submit a 3-descriptor split virtqueue block request and ring `QueueNotify`:
    Requires device readiness, no in-flight request, `bufId < bufCount`, registered
    `reqHdrAddr` (16B) and `statusAddr` (1B), `owner == Cpu`, `fenced == true` (pre-DMA
    `FENCE`), and a valid `VirtioBlkReqHdr` already written in `s.ram reqHdrAddr`.
    Writes descriptors + `avail.ring[avail.idx % queueSize]` and atomically transfers
    ownership `DmaOwner.Cpu -> DmaOwner.Device`. -/
def virtioSubmitQueueNotify (s : VirtioBlkSystem) (bufId : Nat)
    (reqHdrAddr : Word) (statusAddr : Word) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  let hdr := readReqHdrMem s.ram reqHdrAddr
  if s.isReady && s.pendingReq.isNone &&
     decide (bufId < s.bufCount) &&
     s.reqHdrRegions.contains { base := reqHdrAddr, len := REQ_HDR_SIZE } &&
     s.statusRegions.contains { base := statusAddr, len := 1 } &&
     tok.owner == DmaOwner.Cpu && tok.fenced && tok.region.len == SECTOR_SIZE &&
     (hdr.reqType == VIRTIO_BLK_T_IN || hdr.reqType == VIRTIO_BLK_T_OUT) then
    let dataFlags : BitVec 16 :=
      if hdr.reqType == VIRTIO_BLK_T_IN then
        VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE
      else
        VRING_DESC_F_NEXT
    let d0 : VirtqDesc := { addr := reqHdrAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 }
    let d1 : VirtqDesc := { addr := tok.region.base, len := 512#32, flags := dataFlags, next := 2#16 }
    let d2 : VirtqDesc := { addr := statusAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 }
    let descs' : Nat → VirtqDesc := fun i =>
      if i = 0 then d0 else if i = 1 then d1 else if i = 2 then d2 else s.descs i
    let slot := ringSlot s.avail.idx s.queueSize
    let avail' : VirtqAvail := {
      flags := s.avail.flags
      idx   := s.avail.idx + 1#16
      ring  := fun k => if k = slot then 0#16 else s.avail.ring k
    }
    let sRaw := execRawSteps s
      [ .cpuWriteBytes s.vringDesc s.ram
      , .cpuWriteBytes s.vringAvail s.ram ]
    let tok' : DmaToken := {
      tok with
      owner     := DmaOwner.Device
      fenced    := false
      submitIdx := s.avail.idx
    }
    some { sRaw with
      descs      := descs'
      avail      := avail'
      tokens     := setToken s.tokens bufId tok'
      pendingReq := some (bufId, reqHdrAddr, statusAddr) }
  else
    none

/-- Exact sequence of physical bus steps issued by `virtioDeviceProcess`. -/
def virtioDeviceSteps (s : VirtioBlkSystem) (d0 d1 d2 : VirtqDesc) : List RawVirtioStep :=
  let reqHdr := readReqHdrMem s.ram d0.addr
  let isOut := reqHdr.reqType == VIRTIO_BLK_T_OUT
  let dataStep : RawVirtioStep :=
    if isOut then .devReadBytes { base := d1.addr, len := SECTOR_SIZE }
    else .devWriteSector d1.addr (s.disk reqHdr.sector)
  let ramAfterData :=
    if isOut then s.ram else writeSectorMem s.ram d1.addr (s.disk reqHdr.sector)
  let ramFinal := writeByte ramAfterData d2.addr VIRTIO_BLK_S_OK
  [ .devReadBytes s.vringAvail
  , .devReadBytes s.vringDesc
  , .devReadBytes { base := d0.addr, len := REQ_HDR_SIZE }
  , dataStep
  , .devWriteByte d2.addr VIRTIO_BLK_S_OK
  , .devWriteBytes s.vringUsed ramFinal ]

/-- Guard predicate checked by `virtioDeviceProcess` before executing device DMA. -/
def virtioDeviceProcessCond (s : VirtioBlkSystem) (bufId : Nat)
    (reqHdrAddr statusAddr : Word) (d0 d1 d2 : VirtqDesc) : Bool :=
  let tok := s.tokens bufId
  let reqHdr := readReqHdrMem s.ram d0.addr
  decide (bufId < s.bufCount) &&
  decide (3 ≤ s.queueSize) &&
  tok.owner == DmaOwner.Device &&
  tok.region.len == SECTOR_SIZE &&
  s.used.idx != s.avail.idx &&
  d0.addr == reqHdrAddr && d0.len == 16#32 &&
  d1.addr == tok.region.base && d1.len == 512#32 &&
  d2.addr == statusAddr && d2.len == 1#32 &&
  (reqHdr.reqType == VIRTIO_BLK_T_IN || reqHdr.reqType == VIRTIO_BLK_T_OUT)

/-- State transition body of `virtioDeviceProcess` once `virtioDeviceProcessCond` holds. -/
def virtioDeviceProcessBody (s : VirtioBlkSystem) (usedSlot : Nat)
    (headIdx : BitVec 16) (d0 d1 d2 : VirtqDesc) : VirtioBlkSystem :=
  let reqHdr := readReqHdrMem s.ram d0.addr
  let isOut := reqHdr.reqType == VIRTIO_BLK_T_OUT
  let disk' :=
    if isOut then writeDiskSector s.disk reqHdr.sector (readSectorMem s.ram d1.addr)
    else s.disk
  let usedLen : BitVec 32 := if isOut then 1#32 else 513#32
  let sRaw := execRawSteps s (virtioDeviceSteps s d0 d1 d2)
  let usedElem : VirtqUsedElem := { id := BitVec.zeroExtend 32 headIdx, len := usedLen }
  let used' : VirtqUsed := {
    flags := s.used.flags
    idx   := s.used.idx + 1#16
    ring  := fun k => if k = usedSlot then usedElem else s.used.ring k
  }
  { sRaw with disk := disk', used := used', pendingReq := none }

/-- VirtIO block device step: reads the descriptor chain from `avail.ring[used.idx % queueSize]`,
    decodes `reqHdr` LIVE from `s.ram d0.addr` (NO cached ghost struct!), executes the 512-byte
    sector DMA transfer through `execRawSteps`, writes `VIRTIO_BLK_S_OK` to `d2.addr`, writes
    `used.ring[used.idx % queueSize]` with `used.len = 1#32` (OUT) or `513#32` (IN), and
    advances `used.idx` by `1#16`. -/
def virtioDeviceProcess (s : VirtioBlkSystem) : Option VirtioBlkSystem :=
  match s.pendingReq with
  | none => none
  | some (bufId, reqHdrAddr, statusAddr) =>
    let usedSlot := ringSlot s.used.idx s.queueSize
    let headIdx := s.avail.ring usedSlot
    let d0 := s.descs headIdx.toNat
    let d1 := s.descs d0.next.toNat
    let d2 := s.descs d1.next.toNat
    if virtioDeviceProcessCond s bufId reqHdrAddr statusAddr d0 d1 d2 then
      some (virtioDeviceProcessBody s usedSlot headIdx d0 d1 d2)
    else
      none

/-- Reclaim DMA buffer ownership back to `DmaOwner.Cpu` strictly AFTER `used.idx` has advanced
    past `tok.submitIdx` (wrapping mod `2^16`) and `pendingReq = none`. Leaves `fenced := false`,
    requiring an explicit post-DMA `FENCE` (`cpuFenceDma`) before `cpuReadDma`! -/
def virtioReclaimCompleted (s : VirtioBlkSystem) (bufId : Nat) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  let delta := (s.used.idx - tok.submitIdx).toNat
  if decide (bufId < s.bufCount) &&
     tok.owner == DmaOwner.Device &&
     s.pendingReq.isNone &&
     decide (0 < delta) && decide (delta ≤ s.queueSize) then
    let tok' : DmaToken := { tok with owner := DmaOwner.Cpu, fenced := false }
    some { s with tokens := setToken s.tokens bufId tok' }
  else
    none

/-! ## Structured Driver Operation Language & Negative Rejection Theorems -/

/-- Structured driver and device operations obeying linear `DmaToken` + pre/post-DMA `FENCE`
    discipline. -/
inductive DriverOp where
  | init          (version : BitVec 32) (qSize : Nat)
  | cpuWrite      (bufId : Nat) (data : SectorData)
  | cpuWriteReqHdr (reqHdrAddr : Word) (hdr : VirtioBlkReqHdr)
  | cpuRead       (bufId : Nat)
  | fence         (bufId : Nat)
  | submitNotify  (bufId : Nat) (reqHdrAddr : Word) (statusAddr : Word)
  | deviceProcess
  | reclaim       (bufId : Nat)

/-- Execute one `DriverOp` step. -/
def execDriverOp (s : VirtioBlkSystem) : DriverOp → Option VirtioBlkSystem
  | .init ver qSize => virtioHandshakeInit s ver qSize
  | .cpuWrite bufId data => cpuWriteDma s bufId data
  | .cpuWriteReqHdr hdrAddr hdr => cpuWriteReqHdr s hdrAddr hdr
  | .cpuRead bufId => (cpuReadDma s bufId).map Prod.snd
  | .fence bufId => cpuFenceDma s bufId
  | .submitNotify bufId hdrAddr stAddr => virtioSubmitQueueNotify s bufId hdrAddr stAddr
  | .deviceProcess => virtioDeviceProcess s
  | .reclaim bufId => virtioReclaimCompleted s bufId

/-- Execute a finite trace of `DriverOp` steps. -/
def execDriverTrace (s : VirtioBlkSystem) : List DriverOp → Option VirtioBlkSystem
  | [] => some s
  | op :: rest =>
    match execDriverOp s op with
    | none => none
    | some s' => execDriverTrace s' rest

/-- Any CPU write while `owner = Device` is rejected. -/
theorem cpuWriteDma_denied_when_device_owned (s : VirtioBlkSystem) (bufId : Nat) (data : SectorData)
    (hdev : (s.tokens bufId).owner = DmaOwner.Device) :
    cpuWriteDma s bufId data = none := by
  unfold cpuWriteDma; dsimp only; rw [hdev]; simp

/-- Any CPU read while `owner = Device` is rejected. -/
theorem cpuReadDma_denied_when_device_owned (s : VirtioBlkSystem) (bufId : Nat)
    (hdev : (s.tokens bufId).owner = DmaOwner.Device) :
    cpuReadDma s bufId = none := by
  unfold cpuReadDma; dsimp only; rw [hdev]; simp

/-- Any CPU read without a post-DMA `FENCE` (`fenced = false`, e.g. right after `reclaim`)
    is rejected. -/
theorem cpuReadDma_denied_without_fence (s : VirtioBlkSystem) (bufId : Nat)
    (hunfenced : (s.tokens bufId).fenced = false) :
    cpuReadDma s bufId = none := by
  unfold cpuReadDma; dsimp only; rw [hunfenced]; simp

/-- Any `QueueNotify` without a preceding pre-DMA `FENCE` (`fenced = false`) is rejected. -/
theorem submitNotify_denied_without_fence (s : VirtioBlkSystem) (bufId : Nat)
    (hdrAddr stAddr : Word) (hunfenced : (s.tokens bufId).fenced = false) :
    virtioSubmitQueueNotify s bufId hdrAddr stAddr = none := by
  unfold virtioSubmitQueueNotify; dsimp only; rw [hunfenced]; simp

/-! ## Disjointness Helpers & Physical-Byte Race-Freedom Preservation -/

private theorem dataRegions_length (s : VirtioBlkSystem) :
    s.dataRegions.length = s.bufCount := by
  simp [VirtioBlkSystem.dataRegions]

private theorem dataRegions_getElem (s : VirtioBlkSystem) {i : Nat} (hi : i < s.bufCount) :
    s.dataRegions[i]'(by rw [dataRegions_length]; exact hi) = (s.tokens i).region := by
  simp [VirtioBlkSystem.dataRegions]

private theorem mem_dataRegions_of_lt (s : VirtioBlkSystem) {i : Nat} (hi : i < s.bufCount) :
    (s.tokens i).region ∈ s.dataRegions := by
  unfold VirtioBlkSystem.dataRegions
  rw [List.mem_map]
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem disjoint_two_dataBufs {s : VirtioBlkSystem} (hdisj : DisjointDmaRegions s)
    {i j : Nat} (hi : i < s.bufCount) (hj : j < s.bufCount) (hne : i ≠ j) :
    DmaRegion.disjoint (s.tokens i).region (s.tokens j).region := by
  unfold DisjointDmaRegions VirtioBlkSystem.allRegisteredRegions at hdisj
  have h1 : PairwiseDisjoint (s.dataRegions ++ (s.reqHdrRegions ++ s.statusRegions)) := by
    simpa [List.append_assoc] using pairwiseDisjoint_append_right (as := [s.vringDesc, s.vringAvail, s.vringUsed]) hdisj
  have hdata : PairwiseDisjoint s.dataRegions := pairwiseDisjoint_append_left h1
  have hge := pairwiseDisjoint_getElem hdata
    (i := i) (j := j) (by rw [dataRegions_length]; exact hi) (by rw [dataRegions_length]; exact hj) hne
  simpa [dataRegions_getElem s hi, dataRegions_getElem s hj] using hge

private theorem disjoint_data_reqHdr {s : VirtioBlkSystem} (hdisj : DisjointDmaRegions s)
    {i : Nat} (hi : i < s.bufCount) {r : DmaRegion} (hr : r ∈ s.reqHdrRegions) :
    DmaRegion.disjoint (s.tokens i).region r := by
  unfold DisjointDmaRegions VirtioBlkSystem.allRegisteredRegions at hdisj
  have h1 : PairwiseDisjoint (s.dataRegions ++ (s.reqHdrRegions ++ s.statusRegions)) := by
    simpa [List.append_assoc] using pairwiseDisjoint_append_right (as := [s.vringDesc, s.vringAvail, s.vringUsed]) hdisj
  exact pairwiseDisjoint_append_cross h1 (mem_dataRegions_of_lt s hi) (List.mem_append_left _ hr)

private theorem disjoint_data_status {s : VirtioBlkSystem} (hdisj : DisjointDmaRegions s)
    {i : Nat} (hi : i < s.bufCount) {r : DmaRegion} (hr : r ∈ s.statusRegions) :
    DmaRegion.disjoint (s.tokens i).region r := by
  unfold DisjointDmaRegions VirtioBlkSystem.allRegisteredRegions at hdisj
  have h1 : PairwiseDisjoint (s.dataRegions ++ (s.reqHdrRegions ++ s.statusRegions)) := by
    simpa [List.append_assoc] using pairwiseDisjoint_append_right (as := [s.vringDesc, s.vringAvail, s.vringUsed]) hdisj
  exact pairwiseDisjoint_append_cross h1 (mem_dataRegions_of_lt s hi) (List.mem_append_right _ hr)

private theorem disjoint_vring_rest {s : VirtioBlkSystem} (hdisj : DisjointDmaRegions s)
    {rv r : DmaRegion}
    (hrv : rv ∈ [s.vringDesc, s.vringAvail, s.vringUsed])
    (hr : r ∈ s.dataRegions ++ s.reqHdrRegions ++ s.statusRegions) :
    DmaRegion.disjoint rv r := by
  unfold DisjointDmaRegions VirtioBlkSystem.allRegisteredRegions at hdisj
  have h1 : PairwiseDisjoint ([s.vringDesc, s.vringAvail, s.vringUsed] ++
      (s.dataRegions ++ s.reqHdrRegions ++ s.statusRegions)) := by
    simpa [List.append_assoc] using hdisj
  exact pairwiseDisjoint_append_cross h1 hrv hr

private theorem dataBuf_inBounds {s : VirtioBlkSystem} (hdisj : DisjointDmaRegions s)
    {i : Nat} (hi : i < s.bufCount) : (s.tokens i).region.inBounds := by
  unfold DisjointDmaRegions VirtioBlkSystem.allRegisteredRegions at hdisj
  apply pairwiseDisjoint_mem_inBounds hdisj
  simp [mem_dataRegions_of_lt s hi]

private theorem reqHdr_inBounds {s : VirtioBlkSystem} (hdisj : DisjointDmaRegions s)
    {r : DmaRegion} (hr : r ∈ s.reqHdrRegions) : r.inBounds := by
  unfold DisjointDmaRegions VirtioBlkSystem.allRegisteredRegions at hdisj
  apply pairwiseDisjoint_mem_inBounds hdisj
  simp [hr]

private theorem mem_contains_iff {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (ih.mp h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (ih.mpr h)

private theorem noDmaRace_append_event {s : VirtioBlkSystem} (hrace : NoDmaRace s)
    {ev : RawBusEvent} (hev : ¬ ev.hasPhysicalRace) :
    ∀ x ∈ s.busLog ++ [ev], ¬ x.hasPhysicalRace := by
  intro x hx
  rw [List.mem_append] at hx
  cases hx with
  | inl hmem => exact hrace x hmem
  | inr hsing =>
    simp only [List.mem_singleton] at hsing
    rw [hsing]; exact hev

private theorem cpu_region_no_race_of_disjoint (s : VirtioBlkSystem) (reg : DmaRegion)
    (hall : ∀ r ∈ s.deviceOwnedRegions, DmaRegion.disjoint reg r) :
    ¬ ({ actor := BusActor.Cpu, region := reg, isWrite := b,
         deviceRegions := s.deviceOwnedRegions, cpuRegions := s.cpuOwnedDataRegions } : RawBusEvent).hasPhysicalRace := by
  rintro ⟨r, hr, hov⟩
  exact DmaRegion.disjoint_not_overlaps (hall r hr) hov

private theorem dev_region_no_race_of_disjoint (s : VirtioBlkSystem) (reg : DmaRegion)
    (hall : ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint reg r) :
    ¬ ({ actor := BusActor.Device, region := reg, isWrite := b,
         deviceRegions := s.deviceOwnedRegions, cpuRegions := s.cpuOwnedDataRegions } : RawBusEvent).hasPhysicalRace := by
  rintro ⟨r, hr, hov⟩
  exact DmaRegion.disjoint_not_overlaps (hall r hr) hov

private theorem cpuOwned_buf_disjoint_from_deviceOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s)
    {bufId : Nat} (hbuf : bufId < s.bufCount) (hown : (s.tokens bufId).owner = DmaOwner.Cpu) :
    ∀ r ∈ s.deviceOwnedRegions, DmaRegion.disjoint (s.tokens bufId).region r := by
  intro r hr
  unfold VirtioBlkSystem.deviceOwnedRegions at hr
  have hdevBuf : ∀ r' ∈ ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Device)).map
      (fun i => (s.tokens i).region), DmaRegion.disjoint (s.tokens bufId).region r' := by
    intro r' hr'
    rw [List.mem_map] at hr'
    rcases hr' with ⟨j, hjf, rfl⟩
    rw [List.mem_filter] at hjf
    have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
    have hjdev : (s.tokens j).owner = DmaOwner.Device := beq_iff_eq.mp hjf.2
    have hne : bufId ≠ j := by
      intro heq; rw [heq, hjdev] at hown; cases hown
    exact disjoint_two_dataBufs hdisj hbuf hjlt hne
  cases hp : s.pendingReq with
  | none =>
    rw [hp] at hr
    exact hdevBuf r hr
  | some req =>
    rcases req with ⟨pb, phdr, pst⟩
    rw [hp] at hr
    unfold PendingReqValid at hpend
    rw [hp] at hpend
    obtain ⟨_, _, hhdrMem, hstMem⟩ := hpend
    cases List.mem_append.mp hr with
    | inl h1 => exact hdevBuf r h1
    | inr h2 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      cases h2 with
      | inl heq => rw [heq]; exact disjoint_data_reqHdr hdisj hbuf hhdrMem
      | inr heq => rw [heq]; exact disjoint_data_status hdisj hbuf hstMem

private theorem vring_disjoint_from_deviceOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s)
    {rv : DmaRegion} (hrv : rv ∈ [s.vringDesc, s.vringAvail, s.vringUsed]) :
    ∀ r ∈ s.deviceOwnedRegions, DmaRegion.disjoint rv r := by
  intro r hr
  unfold VirtioBlkSystem.deviceOwnedRegions at hr
  have hdevBuf : ∀ r' ∈ ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Device)).map
      (fun i => (s.tokens i).region), DmaRegion.disjoint rv r' := by
    intro r' hr'
    rw [List.mem_map] at hr'
    rcases hr' with ⟨j, hjf, rfl⟩
    rw [List.mem_filter] at hjf
    have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
    exact disjoint_vring_rest hdisj hrv (by simp [mem_dataRegions_of_lt s hjlt])
  cases hp : s.pendingReq with
  | none => rw [hp] at hr; exact hdevBuf r hr
  | some req =>
    rcases req with ⟨pb, phdr, pst⟩
    rw [hp] at hr
    unfold PendingReqValid at hpend
    rw [hp] at hpend
    obtain ⟨_, _, hhdrMem, hstMem⟩ := hpend
    cases List.mem_append.mp hr with
    | inl h1 => exact hdevBuf r h1
    | inr h2 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      cases h2 with
      | inl heq => rw [heq]; exact disjoint_vring_rest hdisj hrv (by simp [hhdrMem])
      | inr heq => rw [heq]; exact disjoint_vring_rest hdisj hrv (by simp [hstMem])

private theorem vring_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s)
    {rv : DmaRegion} (hrv : rv ∈ [s.vringDesc, s.vringAvail, s.vringUsed]) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint rv r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact disjoint_vring_rest hdisj hrv (by simp [mem_dataRegions_of_lt s hjlt])

private theorem reqHdr_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {rHdr : DmaRegion} (hmem : rHdr ∈ s.reqHdrRegions) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint rHdr r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact DmaRegion.disjoint_symm (disjoint_data_reqHdr hdisj hjlt hmem)

private theorem status_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {rSt : DmaRegion} (hmem : rSt ∈ s.statusRegions) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint rSt r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact DmaRegion.disjoint_symm (disjoint_data_status hdisj hjlt hmem)

private theorem devOwned_buf_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {bufId : Nat}
    (hbuf : bufId < s.bufCount) (hdev : (s.tokens bufId).owner = DmaOwner.Device) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint (s.tokens bufId).region r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  have hjcpu : (s.tokens j).owner = DmaOwner.Cpu := beq_iff_eq.mp hjf.2
  have hne : bufId ≠ j := by
    intro heq; rw [heq, hjcpu] at hdev; cases hdev
  exact disjoint_two_dataBufs hdisj hbuf hjlt hne

private theorem dataRegions_setToken_same_region (s : VirtioBlkSystem) (bufId : Nat) (tok : DmaToken)
    (hreg : tok.region = (s.tokens bufId).region) :
    ({ s with tokens := setToken s.tokens bufId tok } : VirtioBlkSystem).dataRegions = s.dataRegions := by
  unfold VirtioBlkSystem.dataRegions
  apply List.map_congr_left
  intro i _
  dsimp only
  unfold setToken
  split
  · next heq => subst heq; exact hreg
  · rfl

private theorem allRegisteredRegions_setToken_same_region (s : VirtioBlkSystem) (bufId : Nat)
    (tok : DmaToken) (hreg : tok.region = (s.tokens bufId).region) :
    ({ s with tokens := setToken s.tokens bufId tok } : VirtioBlkSystem).allRegisteredRegions =
      s.allRegisteredRegions := by
  unfold VirtioBlkSystem.allRegisteredRegions
  rw [dataRegions_setToken_same_region s bufId tok hreg]

private theorem virtioHandshakeInit_preserves_invariants {s s' : VirtioBlkSystem}
    {ver : BitVec 32} {qSize : Nat}
    (hdisj : DisjointDmaRegions s) (hrace : NoDmaRace s)
    (hstep : virtioHandshakeInit s ver qSize = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold virtioHandshakeInit at hstep; dsimp only at hstep
  have hregEq : ∀ (v st : BitVec 32),
      ({ s with
        version := v, status := st, queueSize := qSize, queueReady := true
        descs := fun _ => { addr := 0#64, len := 0#32, flags := 0#16, next := 0#16 }
        avail := {}, used := {}
        tokens := fun i => { s.tokens i with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 }
        pendingReq := none } : VirtioBlkSystem).allRegisteredRegions = s.allRegisteredRegions := by
    intro v st; unfold VirtioBlkSystem.allRegisteredRegions VirtioBlkSystem.dataRegions; rfl
  split at hstep
  · cases hstep
    exact ⟨by unfold DisjointDmaRegions; rw [hregEq]; exact hdisj, trivial, hrace⟩
  · split at hstep
    · cases hstep
      exact ⟨by unfold DisjointDmaRegions; rw [hregEq]; exact hdisj, trivial, hrace⟩
    · cases hstep

private theorem cpuWriteDma_preserves_invariants {s s' : VirtioBlkSystem}
    {bufId : Nat} {data : SectorData}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s) (hrace : NoDmaRace s)
    (hstep : cpuWriteDma s bufId data = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold cpuWriteDma at hstep; dsimp only at hstep
  cases hc : (decide (bufId < s.bufCount) && (s.tokens bufId).owner == DmaOwner.Cpu &&
              (s.tokens bufId).region.len == SECTOR_SIZE) with
  | false => rw [hc] at hstep; cases hstep
  | true =>
    simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    have ⟨h12, hlen⟩ := Bool.and_eq_true_iff.mp hc
    have ⟨hbufB, hownB⟩ := Bool.and_eq_true_iff.mp h12
    have hbuf : bufId < s.bufCount := of_decide_eq_true hbufB
    have hown : (s.tokens bufId).owner = DmaOwner.Cpu := beq_iff_eq.mp hownB
    have hlenEq : (s.tokens bufId).region.len = SECTOR_SIZE := beq_iff_eq.mp hlen
    have hregEq : ({ base := (s.tokens bufId).region.base, len := SECTOR_SIZE } : DmaRegion) =
        (s.tokens bufId).region := by
      cases hr : (s.tokens bufId).region with
      | mk base len => rw [hr] at hlenEq; dsimp only at hlenEq; subst hlenEq; rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold DisjointDmaRegions
      have h1 := allRegisteredRegions_setToken_same_region s bufId { s.tokens bufId with fenced := false } rfl
      have h2 : ({ execRawStep s (.cpuWriteSector (s.tokens bufId).region.base data) with
          tokens := setToken s.tokens bufId { s.tokens bufId with fenced := false } } : VirtioBlkSystem).allRegisteredRegions =
        ({ s with tokens := setToken s.tokens bufId { s.tokens bufId with fenced := false } } : VirtioBlkSystem).allRegisteredRegions := by
        unfold VirtioBlkSystem.allRegisteredRegions VirtioBlkSystem.dataRegions
        simp only [execRawStep_vringDesc, execRawStep_vringAvail, execRawStep_vringUsed,
                   execRawStep_bufCount, execRawStep_reqHdrRegions, execRawStep_statusRegions]
      rw [h2, h1]; exact hdisj
    · unfold PendingReqValid at hpend ⊢
      cases hp : s.pendingReq with
      | none => simp [hp]
      | some req =>
        rcases req with ⟨pb, phdr, pst⟩
        rw [hp] at hpend
        obtain ⟨hpb, hpbDev, hh, hs⟩ := hpend
        have hne : pb ≠ bufId := by intro heq; rw [heq, hown] at hpbDev; cases hpbDev
        simp [hp, setToken, hne, hpb, hpbDev, hh, hs]
    · unfold NoDmaRace
      dsimp only [execRawStep, recordBusEvent]
      rw [hregEq]
      exact noDmaRace_append_event hrace
        (cpu_region_no_race_of_disjoint s (s.tokens bufId).region
          (cpuOwned_buf_disjoint_from_deviceOwned hdisj hpend hbuf hown))

private theorem cpuWriteReqHdr_preserves_invariants {s s' : VirtioBlkSystem}
    {hdrAddr : Word} {hdr : VirtioBlkReqHdr}
    (hdisj : DisjointDmaRegions s) (hrace : NoDmaRace s)
    (hstep : cpuWriteReqHdr s hdrAddr hdr = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold cpuWriteReqHdr at hstep
  cases hc : (s.pendingReq.isNone &&
              s.reqHdrRegions.contains { base := hdrAddr, len := REQ_HDR_SIZE } &&
              (hdr.reqType == VIRTIO_BLK_T_IN || hdr.reqType == VIRTIO_BLK_T_OUT) &&
              decide (hdr.sector < 2 ^ 64)) with
  | false => rw [hc] at hstep; cases hstep
  | true =>
    simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    have h123 := (Bool.and_eq_true_iff.mp hc).1
    have h12 := (Bool.and_eq_true_iff.mp h123).1
    have ⟨hpendNone, hhdrCont⟩ := Bool.and_eq_true_iff.mp h12
    have hpendEq : s.pendingReq = none := Option.isNone_iff_eq_none.mp hpendNone
    have hhdrMem : { base := hdrAddr, len := REQ_HDR_SIZE } ∈ s.reqHdrRegions :=
      mem_contains_iff.mp hhdrCont
    refine ⟨by unfold DisjointDmaRegions; rw [execRawStep_allRegisteredRegions]; exact hdisj,
            by unfold PendingReqValid; simp [hpendEq], ?_⟩
    unfold NoDmaRace
    dsimp only [execRawStep, recordBusEvent]
    apply noDmaRace_append_event hrace
    apply cpu_region_no_race_of_disjoint
    intro r hr
    unfold VirtioBlkSystem.deviceOwnedRegions at hr
    rw [hpendEq] at hr
    rw [List.mem_map] at hr
    rcases hr with ⟨j, hjf, rfl⟩
    rw [List.mem_filter] at hjf
    have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
    exact DmaRegion.disjoint_symm (disjoint_data_reqHdr hdisj hjlt hhdrMem)

private theorem cpuReadDma_preserves_invariants {s s' : VirtioBlkSystem} {bufId : Nat}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s) (hrace : NoDmaRace s)
    (hstep : (cpuReadDma s bufId).map Prod.snd = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold cpuReadDma at hstep; dsimp only at hstep
  cases hc : (decide (bufId < s.bufCount) && (s.tokens bufId).owner == DmaOwner.Cpu &&
              (s.tokens bufId).fenced && (s.tokens bufId).region.len == SECTOR_SIZE) with
  | false => rw [hc] at hstep; cases hstep
  | true =>
    simp only [hc, ↓reduceIte, Option.map_some, Option.some.injEq] at hstep
    subst hstep
    have h123 := (Bool.and_eq_true_iff.mp hc).1
    have h12 := (Bool.and_eq_true_iff.mp h123).1
    have ⟨hbufB, hownB⟩ := Bool.and_eq_true_iff.mp h12
    have hbuf : bufId < s.bufCount := of_decide_eq_true hbufB
    have hown : (s.tokens bufId).owner = DmaOwner.Cpu := beq_iff_eq.mp hownB
    refine ⟨by unfold DisjointDmaRegions; rw [execRawStep_allRegisteredRegions]; exact hdisj,
            by unfold PendingReqValid at hpend ⊢; simp [hpend], ?_⟩
    unfold NoDmaRace
    dsimp only [execRawStep, recordBusEvent]
    exact noDmaRace_append_event hrace
      (cpu_region_no_race_of_disjoint s (s.tokens bufId).region
        (cpuOwned_buf_disjoint_from_deviceOwned hdisj hpend hbuf hown))

private theorem cpuFenceDma_preserves_invariants {s s' : VirtioBlkSystem} {bufId : Nat}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s) (hrace : NoDmaRace s)
    (hstep : cpuFenceDma s bufId = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold cpuFenceDma at hstep; dsimp only at hstep
  cases hc : (decide (bufId < s.bufCount) && (s.tokens bufId).owner == DmaOwner.Cpu) with
  | false => rw [hc] at hstep; cases hstep
  | true =>
    simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    have ⟨_, hownB⟩ := Bool.and_eq_true_iff.mp hc
    have hown : (s.tokens bufId).owner = DmaOwner.Cpu := beq_iff_eq.mp hownB
    refine ⟨?_, ?_, hrace⟩
    · unfold DisjointDmaRegions
      rw [allRegisteredRegions_setToken_same_region s bufId { s.tokens bufId with fenced := true } rfl]
      exact hdisj
    · unfold PendingReqValid at hpend ⊢
      cases hp : s.pendingReq with
      | none => simp
      | some req =>
        rcases req with ⟨pb, phdr, pst⟩
        rw [hp] at hpend
        obtain ⟨hpb, hpbDev, hh, hs⟩ := hpend
        have hne : pb ≠ bufId := by intro heq; rw [heq, hown] at hpbDev; cases hpbDev
        simp [setToken, hne, hpb, hpbDev, hh, hs]

private theorem virtioSubmitQueueNotify_preserves_invariants {s s' : VirtioBlkSystem}
    {bufId : Nat} {hdrAddr stAddr : Word}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s) (hrace : NoDmaRace s)
    (hstep : virtioSubmitQueueNotify s bufId hdrAddr stAddr = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold virtioSubmitQueueNotify at hstep; dsimp only at hstep
  split at hstep
  · next hc =>
    cases hstep
    have h_1 := (Bool.and_eq_true_iff.mp hc).1
    have h_2 := (Bool.and_eq_true_iff.mp h_1).1
    have h_3 := (Bool.and_eq_true_iff.mp h_2).1
    have h_4 := (Bool.and_eq_true_iff.mp h_3).1
    have h_5 := (Bool.and_eq_true_iff.mp h_4).1
    have h_6 := (Bool.and_eq_true_iff.mp h_5).1
    have hbuf : bufId < s.bufCount := of_decide_eq_true (Bool.and_eq_true_iff.mp h_6).2
    have hhdrMem : { base := hdrAddr, len := REQ_HDR_SIZE } ∈ s.reqHdrRegions :=
      mem_contains_iff.mp (Bool.and_eq_true_iff.mp h_5).2
    have hstMem : { base := stAddr, len := 1 } ∈ s.statusRegions :=
      mem_contains_iff.mp (Bool.and_eq_true_iff.mp h_4).2
    let sRaw := execRawSteps s
      [ .cpuWriteBytes s.vringDesc s.ram
      , .cpuWriteBytes s.vringAvail s.ram ]
    let tok' : DmaToken :=
      { s.tokens bufId with owner := DmaOwner.Device, fenced := false, submitIdx := s.avail.idx }
    refine ⟨?_, ?_, ?_⟩
    · unfold DisjointDmaRegions
      have hreg : ({ s with tokens := setToken s.tokens bufId tok' } :
          VirtioBlkSystem).allRegisteredRegions = s.allRegisteredRegions :=
        allRegisteredRegions_setToken_same_region s bufId tok' rfl
      have hreg2 :
          ({ sRaw with
            descs := fun i =>
              if i = 0 then { addr := hdrAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 }
              else if i = 1 then
                { addr := (s.tokens bufId).region.base, len := 512#32,
                  flags := if (readReqHdrMem s.ram hdrAddr).reqType == VIRTIO_BLK_T_IN then
                    VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE else VRING_DESC_F_NEXT, next := 2#16 }
              else if i = 2 then { addr := stAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 }
              else s.descs i
            avail := { flags := s.avail.flags, idx := s.avail.idx + 1#16,
                       ring := fun k => if k = ringSlot s.avail.idx s.queueSize then 0#16 else s.avail.ring k }
            tokens := setToken s.tokens bufId tok'
            pendingReq := some (bufId, hdrAddr, stAddr) } : VirtioBlkSystem).allRegisteredRegions =
          ({ s with tokens := setToken s.tokens bufId tok' } : VirtioBlkSystem).allRegisteredRegions := by
        unfold VirtioBlkSystem.allRegisteredRegions VirtioBlkSystem.dataRegions
        simp only [sRaw, execRawSteps_vringDesc, execRawSteps_vringAvail, execRawSteps_vringUsed,
                   execRawSteps_bufCount, execRawSteps_reqHdrRegions, execRawSteps_statusRegions]
      rw [hreg2, hreg]
      exact hdisj
    · unfold PendingReqValid
      simp only [execRawSteps_bufCount, execRawSteps_reqHdrRegions, execRawSteps_statusRegions,
                 setToken, ↓reduceIte, hbuf, hhdrMem, hstMem, and_self]
    · have hr2 : NoDmaRace sRaw := by
        refine execRawSteps_cpu_noDmaRace s _ hrace ?_
        intro st hst
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl
        · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_deviceOwned hdisj hpend (by simp)⟩
        · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_deviceOwned hdisj hpend (by simp)⟩
      exact noDmaRace_of_busLog_eq rfl hr2
  · cases hstep

private theorem virtioDeviceProcessCond_extract {s : VirtioBlkSystem}
    {bufId : Nat} {hdrAddr stAddr : Word} {d0 d1 d2 : VirtqDesc}
    (hc : virtioDeviceProcessCond s bufId hdrAddr stAddr d0 d1 d2 = true) :
    d0.addr = hdrAddr ∧ d1.addr = (s.tokens bufId).region.base ∧
    d2.addr = stAddr ∧ (s.tokens bufId).region.len = SECTOR_SIZE := by
  unfold virtioDeviceProcessCond at hc; dsimp only at hc
  have h_1 := (Bool.and_eq_true_iff.mp hc).1
  have h_2 := (Bool.and_eq_true_iff.mp h_1).1
  have h_3 := (Bool.and_eq_true_iff.mp h_2).1
  have h_4 := (Bool.and_eq_true_iff.mp h_3).1
  have h_5 := (Bool.and_eq_true_iff.mp h_4).1
  have h_6 := (Bool.and_eq_true_iff.mp h_5).1
  have h_7 := (Bool.and_eq_true_iff.mp h_6).1
  have h_8 := (Bool.and_eq_true_iff.mp h_7).1
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp h_6).2,
         beq_iff_eq.mp (Bool.and_eq_true_iff.mp h_4).2,
         beq_iff_eq.mp (Bool.and_eq_true_iff.mp h_2).2,
         beq_iff_eq.mp (Bool.and_eq_true_iff.mp h_8).2⟩

private theorem virtioDeviceSteps_noDmaRace (s : VirtioBlkSystem) (d0 d1 d2 : VirtqDesc)
    (bufId : Nat) (hdrAddr stAddr : Word)
    (hdisj : DisjointDmaRegions s) (hrace : NoDmaRace s)
    (hbuf : bufId < s.bufCount) (hdev : (s.tokens bufId).owner = DmaOwner.Device)
    (hhdrMem : { base := hdrAddr, len := REQ_HDR_SIZE } ∈ s.reqHdrRegions)
    (hstMem : { base := stAddr, len := 1 } ∈ s.statusRegions)
    (hd0Addr : d0.addr = hdrAddr)
    (hd1Addr : d1.addr = (s.tokens bufId).region.base)
    (hd2Addr : d2.addr = stAddr)
    (hlenEq : (s.tokens bufId).region.len = SECTOR_SIZE) :
    NoDmaRace (execRawSteps s (virtioDeviceSteps s d0 d1 d2)) := by
  have hregEq : ({ base := (s.tokens bufId).region.base, len := SECTOR_SIZE } : DmaRegion) =
      (s.tokens bufId).region := by
    cases hr : (s.tokens bufId).region with
    | mk base len => rw [hr] at hlenEq; dsimp only at hlenEq; subst hlenEq; rfl
  refine execRawSteps_dev_noDmaRace s (virtioDeviceSteps s d0 d1 d2) hrace ?_
  intro st hst
  unfold virtioDeviceSteps at hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_cpuOwned hdisj (by simp)⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_cpuOwned hdisj (by simp)⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd0Addr]; exact reqHdr_disjoint_from_cpuOwned hdisj hhdrMem⟩
  · cases hOut : ((readReqHdrMem s.ram d0.addr).reqType == VIRTIO_BLK_T_OUT) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd1Addr, hregEq]; exact devOwned_buf_disjoint_from_cpuOwned hdisj hbuf hdev⟩
    | true =>
      simp only [↓reduceIte]
      exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd1Addr, hregEq]; exact devOwned_buf_disjoint_from_cpuOwned hdisj hbuf hdev⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd2Addr]; exact status_disjoint_from_cpuOwned hdisj hstMem⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_cpuOwned hdisj (by simp)⟩

@[simp] theorem virtioDeviceProcessBody_version (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).version = s.version := rfl
@[simp] theorem virtioDeviceProcessBody_status (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).status = s.status := rfl
@[simp] theorem virtioDeviceProcessBody_queueSize (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).queueSize = s.queueSize := rfl
@[simp] theorem virtioDeviceProcessBody_queueReady (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).queueReady = s.queueReady := rfl
@[simp] theorem virtioDeviceProcessBody_bufCount (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).bufCount = s.bufCount := rfl
@[simp] theorem virtioDeviceProcessBody_reqHdrRegions (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).reqHdrRegions = s.reqHdrRegions := rfl
@[simp] theorem virtioDeviceProcessBody_statusRegions (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).statusRegions = s.statusRegions := rfl
@[simp] theorem virtioDeviceProcessBody_avail (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).avail = s.avail := rfl
@[simp] theorem virtioDeviceProcessBody_tokens (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).tokens = s.tokens := rfl
@[simp] theorem virtioDeviceProcessBody_pendingReq (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).pendingReq = none := rfl
private theorem virtioDeviceProcessBody_allRegisteredRegions (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).allRegisteredRegions = s.allRegisteredRegions := rfl
private theorem virtioDeviceProcessBody_busLog (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).busLog = (execRawSteps s (virtioDeviceSteps s d0 d1 d2)).busLog := rfl
private theorem virtioDeviceProcessBody_ram (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).ram =
      writeByte (if (readReqHdrMem s.ram d0.addr).reqType == VIRTIO_BLK_T_OUT then s.ram
                 else writeSectorMem s.ram d1.addr (s.disk (readReqHdrMem s.ram d0.addr).sector))
        d2.addr VIRTIO_BLK_S_OK := by
  unfold virtioDeviceProcessBody virtioDeviceSteps execRawSteps
  simp [stepRawRam]

private theorem virtioDeviceProcess_preserves_invariants {s s' : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) (hpend : PendingReqValid s) (hrace : NoDmaRace s)
    (hstep : virtioDeviceProcess s = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold virtioDeviceProcess at hstep
  cases hp : s.pendingReq with
  | none => rw [hp] at hstep; cases hstep
  | some req =>
    rcases req with ⟨bufId, hdrAddr, stAddr⟩
    rw [hp] at hstep
    unfold PendingReqValid at hpend; rw [hp] at hpend
    obtain ⟨hbuf, hdev, hhdrMem, hstMem⟩ := hpend
    let usedSlot := ringSlot s.used.idx s.queueSize
    let headIdx := s.avail.ring usedSlot
    let d0 := s.descs headIdx.toNat
    let d1 := s.descs d0.next.toNat
    let d2 := s.descs d1.next.toNat
    have hstep' :
        (if virtioDeviceProcessCond s bufId hdrAddr stAddr d0 d1 d2 = true then
          some (virtioDeviceProcessBody s usedSlot headIdx d0 d1 d2)
        else none) = some s' := hstep
    cases hc : virtioDeviceProcessCond s bufId hdrAddr stAddr d0 d1 d2 with
    | false =>
      rw [hc] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte] at hstep'; cases hstep'
    | true =>
      rw [hc] at hstep'; simp only [↓reduceIte, Option.some.injEq] at hstep'
      subst hstep'
      obtain ⟨hd0Addr, hd1Addr, hd2Addr, hlenEq⟩ := virtioDeviceProcessCond_extract hc
      refine ⟨?_, by unfold PendingReqValid; simp, ?_⟩
      · unfold DisjointDmaRegions
        rw [virtioDeviceProcessBody_allRegisteredRegions]
        exact hdisj
      · exact noDmaRace_of_busLog_eq (virtioDeviceProcessBody_busLog s usedSlot headIdx d0 d1 d2)
          (virtioDeviceSteps_noDmaRace s d0 d1 d2 bufId hdrAddr stAddr
            hdisj hrace hbuf hdev hhdrMem hstMem hd0Addr hd1Addr hd2Addr hlenEq)

private theorem virtioReclaimCompleted_preserves_invariants {s s' : VirtioBlkSystem} {bufId : Nat}
    (hdisj : DisjointDmaRegions s) (hrace : NoDmaRace s)
    (hstep : virtioReclaimCompleted s bufId = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  unfold virtioReclaimCompleted at hstep; dsimp only at hstep
  split at hstep
  · next hc =>
    cases hstep
    have h1234 := (Bool.and_eq_true_iff.mp hc).1
    have h123 := (Bool.and_eq_true_iff.mp h1234).1
    have hpendEq : s.pendingReq = none :=
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h123).2
    refine ⟨?_, by unfold PendingReqValid; simp [hpendEq], hrace⟩
    unfold DisjointDmaRegions
    rw [allRegisteredRegions_setToken_same_region s bufId
      { s.tokens bufId with owner := DmaOwner.Cpu, fenced := false } rfl]
    exact hdisj
  · cases hstep

/-- Every linear-token-obeying `DriverOp` preserves `DisjointDmaRegions`, `PendingReqValid`,
    and physical-byte `NoDmaRace` (the proof genuinely depends on `DisjointDmaRegions`!). -/
theorem execDriverOp_preserves_invariants {s s' : VirtioBlkSystem} {op : DriverOp}
    (hdisj : DisjointDmaRegions s)
    (hpend : PendingReqValid s)
    (hrace : NoDmaRace s)
    (hstep : execDriverOp s op = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  cases op with
  | init ver qSize => exact virtioHandshakeInit_preserves_invariants hdisj hrace hstep
  | cpuWrite bufId data => exact cpuWriteDma_preserves_invariants hdisj hpend hrace hstep
  | cpuWriteReqHdr hdrAddr hdr => exact cpuWriteReqHdr_preserves_invariants hdisj hrace hstep
  | cpuRead bufId => exact cpuReadDma_preserves_invariants hdisj hpend hrace hstep
  | fence bufId => exact cpuFenceDma_preserves_invariants hdisj hpend hrace hstep
  | submitNotify bufId hdrAddr stAddr => exact virtioSubmitQueueNotify_preserves_invariants hdisj hpend hrace hstep
  | deviceProcess => exact virtioDeviceProcess_preserves_invariants hdisj hpend hrace hstep
  | reclaim bufId => exact virtioReclaimCompleted_preserves_invariants hdisj hrace hstep

/-- Multi-step race-freedom theorem: any sequence of `DriverOp`s obeying linear `DmaToken` +
    `FENCE` discipline over pairwise-disjoint registered DMA regions preserves
    `DisjointDmaRegions`, `PendingReqValid`, and physical-byte `NoDmaRace`. -/
theorem execDriverTrace_no_dma_race {s s' : VirtioBlkSystem} {ops : List DriverOp}
    (hdisj : DisjointDmaRegions s)
    (hpend : PendingReqValid s)
    (hrace : NoDmaRace s)
    (hrun : execDriverTrace s ops = some s') :
    DisjointDmaRegions s' ∧ PendingReqValid s' ∧ NoDmaRace s' := by
  induction ops generalizing s with
  | nil =>
    unfold execDriverTrace at hrun
    cases hrun
    exact ⟨hdisj, hpend, hrace⟩
  | cons op rest ih =>
    unfold execDriverTrace at hrun
    cases hs : execDriverOp s op with
    | none => rw [hs] at hrun; cases hrun
    | some s1 =>
      rw [hs] at hrun
      have ⟨hd1, hp1, hr1⟩ := execDriverOp_preserves_invariants hdisj hpend hrace hs
      exact ih hd1 hp1 hr1 hrun

/-! ## Master Theorem: `virtio_no_dma_race` (Full ELF-Aligned Write/Read Round-Trip) -/

/-- Canonical verified sector write-then-read driver sequence aligned 1-to-1 with the bare-metal
    ELF kernel:
    - VirtIO v1/v2 handshake + reset,
    - Write `pattern` to `txBufId`, write 16B `OUT` header to RAM, pre-DMA `FENCE`,
      `submitNotify`, `deviceProcess` (reads header from RAM, writes disk, `used.len = 1`),
      `reclaim`, post-DMA `FENCE`,
    - Explicitly zero `rxBufId`, write 16B `IN` header to RAM, pre-DMA `FENCE`,
      `submitNotify`, `deviceProcess` (reads header from RAM, DMAs disk -> `rxBufId`, `used.len = 513`),
      `reclaim`, post-DMA `FENCE` (mandatory before `cpuReadDma`!). -/
def verifiedWriteReadOps (version : BitVec 32) (qSize : Nat)
    (txBufId rxBufId sector : Nat)
    (hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr : Word)
    (pattern : SectorData) : List DriverOp :=
  [ .init version qSize
  , .cpuWrite txBufId pattern
  , .cpuWriteReqHdr hdrWriteAddr { reqType := VIRTIO_BLK_T_OUT, sector := sector }
  , .fence txBufId
  , .submitNotify txBufId hdrWriteAddr stWriteAddr
  , .deviceProcess
  , .reclaim txBufId
  , .fence txBufId
  , .cpuWrite rxBufId zeroSector
  , .cpuWriteReqHdr hdrReadAddr { reqType := VIRTIO_BLK_T_IN, sector := sector }
  , .fence rxBufId
  , .submitNotify rxBufId hdrReadAddr stReadAddr
  , .deviceProcess
  , .reclaim rxBufId
  , .fence rxBufId
  ]

/-- Master VirtIO-Blk DMA Soundness Theorem (`virtio_no_dma_race`):
    Starting from a system with pairwise physically disjoint registered DMA regions
    (`DisjointDmaRegions s0`), executing the full ELF-aligned linear `DmaToken` + pre/post-DMA
    `FENCE` write-then-read sequence:
    1. Succeeds completely and leaves `rxBufId` CPU-owned and post-DMA fenced,
    2. Causes ZERO physical-byte DMA races (`NoDmaRace sFinal ∧ NoDmaRace sAfterRead`) and
       preserves `DisjointDmaRegions`,
    3. Commits the exact 512-byte `pattern` to virtual `disk sector`,
    4. Writes `VIRTIO_BLK_S_OK` to `stReadAddr` and sets `used.len = 1` (OUT) and `513` (IN),
    5. Reads back the exact 512-byte `pattern` via fenced `cpuReadDma` from `rxBufId`. -/
theorem virtio_no_dma_race
    (s0 : VirtioBlkSystem)
    (version : BitVec 32) (qSize txBufId rxBufId sector : Nat)
    (hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr : Word)
    (pattern : SectorData)
    (hver : version = VIRTIO_VERSION_V1 ∨ version = VIRTIO_VERSION_V2)
    (hqLo : 3 ≤ qSize) (hqHi : qSize ≤ MAX_QSIZE)
    (hvDesc : 16 * qSize ≤ s0.vringDesc.len)
    (hvAvail : 6 + 2 * qSize ≤ s0.vringAvail.len)
    (hvUsed : 6 + 8 * qSize ≤ s0.vringUsed.len)
    (hsec : sector < 2 ^ 64)
    (htxLt : txBufId < s0.bufCount) (hrxLt : rxBufId < s0.bufCount) (hneBuf : txBufId ≠ rxBufId)
    (htxLen : (s0.tokens txBufId).region.len = SECTOR_SIZE)
    (hrxLen : (s0.tokens rxBufId).region.len = SECTOR_SIZE)
    (hhdrWReg : { base := hdrWriteAddr, len := REQ_HDR_SIZE } ∈ s0.reqHdrRegions)
    (hstWReg  : { base := stWriteAddr,  len := 1 } ∈ s0.statusRegions)
    (hhdrRReg : { base := hdrReadAddr,  len := REQ_HDR_SIZE } ∈ s0.reqHdrRegions)
    (hstRReg  : { base := stReadAddr,   len := 1 } ∈ s0.statusRegions)
    (hdisj0 : DisjointDmaRegions s0)
    (hpend0 : PendingReqValid s0)
    (hrace0 : NoDmaRace s0) :
    ∃ sFinal readData sAfterRead,
      execDriverTrace s0
        (verifiedWriteReadOps version qSize txBufId rxBufId sector
          hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr pattern) = some sFinal ∧
      cpuReadDma sFinal rxBufId = some (readData, sAfterRead) ∧
      DisjointDmaRegions sFinal ∧
      NoDmaRace sFinal ∧
      NoDmaRace sAfterRead ∧
      sFinal.disk sector = pattern ∧
      sFinal.ram stReadAddr = VIRTIO_BLK_S_OK ∧
      (sFinal.used.ring (ringSlot 0#16 qSize)).len = 1#32 ∧
      (sFinal.used.ring (ringSlot 1#16 qSize)).len = 513#32 ∧
      readData = pattern := by
  have hneSym : rxBufId ≠ txBufId := Ne.symm hneBuf
  have htxBound : (s0.tokens txBufId).region.base.toNat + SECTOR_SIZE ≤ 2 ^ 64 := by
    have := dataBuf_inBounds hdisj0 htxLt; unfold DmaRegion.inBounds at this; rw [htxLen] at this; exact this
  have hrxBound : (s0.tokens rxBufId).region.base.toNat + SECTOR_SIZE ≤ 2 ^ 64 := by
    have := dataBuf_inBounds hdisj0 hrxLt; unfold DmaRegion.inBounds at this; rw [hrxLen] at this; exact this
  have hhdrWBound : hdrWriteAddr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64 :=
    reqHdr_inBounds hdisj0 hhdrWReg
  have hhdrRBound : hdrReadAddr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64 :=
    reqHdr_inBounds hdisj0 hhdrRReg
  have hdisjTxHdrW : hdrWriteAddr.toNat + REQ_HDR_SIZE ≤ (s0.tokens txBufId).region.base.toNat ∨
      (s0.tokens txBufId).region.base.toNat + SECTOR_SIZE ≤ hdrWriteAddr.toNat := by
    have h := DmaRegion.disjoint_symm (disjoint_data_reqHdr hdisj0 htxLt hhdrWReg)
    unfold DmaRegion.disjoint at h; rw [htxLen] at h; exact h
  have hdisjRxStR : stReadAddr.toNat < (s0.tokens rxBufId).region.base.toNat ∨
      (s0.tokens rxBufId).region.base.toNat + SECTOR_SIZE ≤ stReadAddr.toNat := by
    have h := disjoint_data_status hdisj0 hrxLt hstRReg
    unfold DmaRegion.disjoint at h; dsimp only at h; rw [hrxLen] at h
    cases h with
    | inl hle => exact Or.inr hle
    | inr hle => exact Or.inl (by omega)
  have hhdrWCont : s0.reqHdrRegions.contains { base := hdrWriteAddr, len := REQ_HDR_SIZE } = true :=
    mem_contains_iff.mpr hhdrWReg
  have hstWCont : s0.statusRegions.contains { base := stWriteAddr, len := 1 } = true :=
    mem_contains_iff.mpr hstWReg
  have hhdrRCont : s0.reqHdrRegions.contains { base := hdrReadAddr, len := REQ_HDR_SIZE } = true :=
    mem_contains_iff.mpr hhdrRReg
  have hstRCont : s0.statusRegions.contains { base := stReadAddr, len := 1 } = true :=
    mem_contains_iff.mpr hstRReg
  have hvringOk : (decide (3 ≤ qSize) && decide (qSize ≤ MAX_QSIZE) &&
      decide (16 * qSize ≤ s0.vringDesc.len) &&
      decide (6 + 2 * qSize ≤ s0.vringAvail.len) &&
      decide (6 + 8 * qSize ≤ s0.vringUsed.len)) = true := by
    simp [hqLo, hqHi, hvDesc, hvAvail, hvUsed]
  have hslot0 : ringSlot 0#16 qSize = 0 := by
    unfold ringSlot; simp
  have hslot1 : ringSlot 1#16 qSize = 1 := by
    unfold ringSlot
    change 1 % qSize = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hne01 : (0 : Nat) ≠ 1 := by omega
  let stReady : BitVec 32 := if version == VIRTIO_VERSION_V2 then STATUS_READY_V2 else STATUS_READY_V1
  have hsReady : ∀ s : VirtioBlkSystem, s.version = version → s.status = stReady →
      s.queueReady = true → s.queueSize = qSize → s.isReady = true := by
    intro s hv hst hqr hqs
    unfold VirtioBlkSystem.isReady
    rw [hqr, hqs, hv, hst]
    have hq3 : decide (3 ≤ qSize) = true := decide_eq_true hqLo
    rw [hq3]
    cases hver with
    | inl h1 =>
      subst h1
      simp only [stReady, VIRTIO_VERSION_V1, VIRTIO_VERSION_V2, STATUS_READY_V1, STATUS_READY_V2,
                 STATUS_ACK, STATUS_DRIVER, STATUS_DRIVER_OK, STATUS_FEATURES_OK]
      rfl
    | inr h2 =>
      subst h2
      simp only [stReady, VIRTIO_VERSION_V2, STATUS_READY_V2,
                 STATUS_ACK, STATUS_DRIVER, STATUS_DRIVER_OK, STATUS_FEATURES_OK]
      rfl
  -- Step 1: init (resets queue, pendingReq, tokens)
  have hstep1_ex : ∃ s1, execDriverOp s0 (.init version qSize) = some s1 ∧
      s1.ram = s0.ram ∧ s1.disk = s0.disk ∧ s1.version = version ∧ s1.status = stReady ∧
      s1.queueSize = qSize ∧ s1.queueReady = true ∧ s1.bufCount = s0.bufCount ∧
      s1.reqHdrRegions = s0.reqHdrRegions ∧ s1.statusRegions = s0.statusRegions ∧
      s1.avail = {} ∧ s1.used = {} ∧ s1.pendingReq = none ∧
      s1.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } ∧
      s1.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold virtioHandshakeInit; dsimp only
    rw [hvringOk]
    cases hver with
    | inl h1 =>
      subst h1
      have hv12 : (VIRTIO_VERSION_V1 == VIRTIO_VERSION_V2) = false := by decide
      simp only [hv12, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp [stReady, hv12], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | inr h2 =>
      subst h2
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp [stReady], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hstep1, hs1ram, hs1disk, hs1ver, hs1st, hs1qs, hs1qr, hs1bc, hs1hr, hs1sr, hs1av, hs1us, hs1p, hs1tx, hs1rx⟩ := hstep1_ex
  -- Step 2: cpuWrite txBufId pattern
  have hstep2_ex : ∃ s2, execDriverOp s1 (.cpuWrite txBufId pattern) = some s2 ∧
      s2.ram = writeSectorMem s0.ram (s0.tokens txBufId).region.base pattern ∧
      s2.disk = s0.disk ∧ s2.version = version ∧ s2.status = stReady ∧
      s2.queueSize = qSize ∧ s2.queueReady = true ∧ s2.bufCount = s0.bufCount ∧
      s2.reqHdrRegions = s0.reqHdrRegions ∧ s2.statusRegions = s0.statusRegions ∧
      s2.avail = {} ∧ s2.used = {} ∧ s2.pendingReq = none ∧
      s2.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } ∧
      s2.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuWriteDma; dsimp only
    have hcond : (decide (txBufId < s1.bufCount) && (s1.tokens txBufId).owner == DmaOwner.Cpu &&
                  (s1.tokens txBufId).region.len == SECTOR_SIZE) = true := by
      rw [hs1bc, hs1tx, htxLen]; simp [htxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, ?_, hs1disk, hs1ver, hs1st, hs1qs, hs1qr, hs1bc, hs1hr, hs1sr, hs1av, hs1us, hs1p, ?_, ?_⟩
    · simp only [execRawStep, hs1ram, hs1tx]
    · simp only [setToken, ↓reduceIte, hs1tx]
    · simp only [setToken, hneSym, ↓reduceIte, hs1rx]
  obtain ⟨s2, hstep2, hs2ram, hs2disk, hs2ver, hs2st, hs2qs, hs2qr, hs2bc, hs2hr, hs2sr, hs2av, hs2us, hs2p, hs2tx, hs2rx⟩ := hstep2_ex
  -- Step 3: cpuWriteReqHdr hdrWriteAddr (OUT)
  let hdrOut : VirtioBlkReqHdr := { reqType := VIRTIO_BLK_T_OUT, sector := sector }
  have hstep3_ex : ∃ s3, execDriverOp s2 (.cpuWriteReqHdr hdrWriteAddr hdrOut) = some s3 ∧
      s3.ram = writeReqHdrMem s2.ram hdrWriteAddr hdrOut ∧
      s3.disk = s0.disk ∧ s3.version = version ∧ s3.status = stReady ∧
      s3.queueSize = qSize ∧ s3.queueReady = true ∧ s3.bufCount = s0.bufCount ∧
      s3.reqHdrRegions = s0.reqHdrRegions ∧ s3.statusRegions = s0.statusRegions ∧
      s3.avail = {} ∧ s3.used = {} ∧ s3.pendingReq = none ∧
      s3.tokens = s2.tokens := by
    dsimp only [execDriverOp]
    unfold cpuWriteReqHdr
    have hcond : (s2.pendingReq.isNone &&
        s2.reqHdrRegions.contains { base := hdrWriteAddr, len := REQ_HDR_SIZE } &&
        (hdrOut.reqType == VIRTIO_BLK_T_IN || hdrOut.reqType == VIRTIO_BLK_T_OUT) &&
        decide (hdrOut.sector < 2 ^ 64)) = true := by
      rw [hs2p, hs2hr, hhdrWCont]; simp [hdrOut, hsec]
    rw [hcond]; simp only [↓reduceIte]
    exact ⟨_, rfl, rfl, hs2disk, hs2ver, hs2st, hs2qs, hs2qr, hs2bc, hs2hr, hs2sr, hs2av, hs2us, hs2p, rfl⟩
  obtain ⟨s3, hstep3, hs3ram, hs3disk, hs3ver, hs3st, hs3qs, hs3qr, hs3bc, hs3hr, hs3sr, hs3av, hs3us, hs3p, hs3tok⟩ := hstep3_ex
  -- Step 4: fence txBufId
  have hstep4_ex : ∃ s4, execDriverOp s3 (.fence txBufId) = some s4 ∧
      s4.ram = s3.ram ∧ s4.disk = s0.disk ∧ s4.version = version ∧ s4.status = stReady ∧
      s4.queueSize = qSize ∧ s4.queueReady = true ∧ s4.bufCount = s0.bufCount ∧
      s4.reqHdrRegions = s0.reqHdrRegions ∧ s4.statusRegions = s0.statusRegions ∧
      s4.avail = {} ∧ s4.used = {} ∧ s4.pendingReq = none ∧
      s4.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := true, submitIdx := 0#16 } ∧
      s4.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuFenceDma; dsimp only
    have hcond : (decide (txBufId < s3.bufCount) && (s3.tokens txBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs3bc, hs3tok, hs2tx]; simp [htxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, hs3disk, hs3ver, hs3st, hs3qs, hs3qr, hs3bc, hs3hr, hs3sr, hs3av, hs3us, hs3p, ?_, ?_⟩
    · simp only [setToken, ↓reduceIte, hs3tok, hs2tx]
    · simp only [setToken, hneSym, ↓reduceIte, hs3tok, hs2rx]
  obtain ⟨s4, hstep4, hs4ram, hs4disk, hs4ver, hs4st, hs4qs, hs4qr, hs4bc, hs4hr, hs4sr, hs4av, hs4us, hs4p, hs4tx, hs4rx⟩ := hstep4_ex
  -- Step 5: submitNotify txBufId hdrWriteAddr stWriteAddr
  have hhdrOutRead : readReqHdrMem s4.ram hdrWriteAddr = hdrOut := by
    rw [hs4ram, hs3ram]
    exact readReqHdrMem_writeReqHdrMem_same s2.ram hdrWriteAddr hdrOut hhdrWBound hsec
  have hstep5_ex : ∃ s5, execDriverOp s4 (.submitNotify txBufId hdrWriteAddr stWriteAddr) = some s5 ∧
      s5.ram = s4.ram ∧ s5.disk = s0.disk ∧ s5.version = version ∧ s5.status = stReady ∧
      s5.queueSize = qSize ∧ s5.queueReady = true ∧ s5.bufCount = s0.bufCount ∧
      s5.reqHdrRegions = s0.reqHdrRegions ∧ s5.statusRegions = s0.statusRegions ∧
      s5.descs 0 = { addr := hdrWriteAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 } ∧
      s5.descs 1 = { addr := (s0.tokens txBufId).region.base, len := 512#32, flags := VRING_DESC_F_NEXT, next := 2#16 } ∧
      s5.descs 2 = { addr := stWriteAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 } ∧
      s5.avail.idx = 1#16 ∧ s5.avail.ring 0 = 0#16 ∧ s5.used = {} ∧
      s5.pendingReq = some (txBufId, hdrWriteAddr, stWriteAddr) ∧
      s5.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Device, fenced := false, submitIdx := 0#16 } ∧
      s5.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold virtioSubmitQueueNotify; dsimp only
    have hs4Ready := hsReady s4 hs4ver hs4st hs4qr hs4qs
    have hcond :
        (s4.isReady && s4.pendingReq.isNone && decide (txBufId < s4.bufCount) &&
         s4.reqHdrRegions.contains { base := hdrWriteAddr, len := REQ_HDR_SIZE } &&
         s4.statusRegions.contains { base := stWriteAddr, len := 1 } &&
         (s4.tokens txBufId).owner == DmaOwner.Cpu && (s4.tokens txBufId).fenced &&
         (s4.tokens txBufId).region.len == SECTOR_SIZE &&
         ((readReqHdrMem s4.ram hdrWriteAddr).reqType == VIRTIO_BLK_T_IN ||
          (readReqHdrMem s4.ram hdrWriteAddr).reqType == VIRTIO_BLK_T_OUT)) = true := by
      rw [hs4Ready, hs4p, hs4bc, hs4hr, hs4sr, hhdrWCont, hstWCont, hs4tx, htxLen, hhdrOutRead]
      simp [htxLt, hdrOut]
    rw [hcond]; simp only [↓reduceIte]
    have hneqOutIn : (VIRTIO_BLK_T_OUT == VIRTIO_BLK_T_IN) = false := by decide
    refine ⟨_, rfl, ?_, by simp [hs4disk], by simp [hs4ver], by simp [hs4st], by simp [hs4qs],
      by simp [hs4qr], by simp [hs4bc], by simp [hs4hr], by simp [hs4sr],
      by simp, ?_, by simp, ?_, ?_, by simp [hs4us], rfl, ?_, ?_⟩
    · exact execRawSteps_ram_last_cpuWriteBytes s4 [.cpuWriteBytes s4.vringDesc s4.ram] s4.vringAvail s4.ram
    · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hs4tx, hhdrOutRead, hdrOut, hneqOutIn, Bool.false_eq_true]
    · simp [hs4av]
    · simp [hs4av, hs4qs, hslot0]
    · simp only [setToken, ↓reduceIte, hs4tx, hs4av]
    · simp only [setToken, hneSym, ↓reduceIte, hs4rx]
  obtain ⟨s5, hstep5, hs5ram, hs5disk, hs5ver, hs5st, hs5qs, hs5qr, hs5bc, hs5hr, hs5sr,
          hs5d0, hs5d1, hs5d2, hs5avIdx, hs5avR0, hs5us, hs5p, hs5tx, hs5rx⟩ := hstep5_ex
  -- Step 6: deviceProcess (reads hdrOut from RAM, writes pattern to disk, sets used.len = 1#32!)
  have hstep6_ex : ∃ s6, execDriverOp s5 .deviceProcess = some s6 ∧
      s6.disk = writeDiskSector s0.disk sector pattern ∧
      s6.version = version ∧ s6.status = stReady ∧
      s6.queueSize = qSize ∧ s6.queueReady = true ∧ s6.bufCount = s0.bufCount ∧
      s6.reqHdrRegions = s0.reqHdrRegions ∧ s6.statusRegions = s0.statusRegions ∧
      s6.avail.idx = 1#16 ∧ s6.used.idx = 1#16 ∧
      s6.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s6.pendingReq = none ∧
      s6.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Device, fenced := false, submitIdx := 0#16 } ∧
      s6.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold virtioDeviceProcess
    rw [hs5p]; dsimp only
    have hused0 : ringSlot s5.used.idx s5.queueSize = 0 := by rw [hs5us, hs5qs]; exact hslot0
    have hhead : s5.avail.ring (ringSlot s5.used.idx s5.queueSize) = 0#16 := by rw [hused0]; exact hs5avR0
    have husedNeAv : (s5.used.idx != s5.avail.idx) = true := by rw [hs5us, hs5avIdx]; decide
    have hd0Eq : s5.descs (s5.avail.ring (ringSlot s5.used.idx s5.queueSize)).toNat =
        { addr := hdrWriteAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 } := by
      rw [hhead]; exact hs5d0
    have hd1Eq : s5.descs (s5.descs (s5.avail.ring (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat =
        { addr := (s0.tokens txBufId).region.base, len := 512#32, flags := VRING_DESC_F_NEXT, next := 2#16 } := by
      rw [hd0Eq]; exact hs5d1
    have hd2Eq : s5.descs (s5.descs (s5.descs (s5.avail.ring (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat).next.toNat =
        { addr := stWriteAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 } := by
      rw [hd1Eq]; exact hs5d2
    have hcond : virtioDeviceProcessCond s5 txBufId hdrWriteAddr stWriteAddr
        (s5.descs (s5.avail.ring (ringSlot s5.used.idx s5.queueSize)).toNat)
        (s5.descs (s5.descs (s5.avail.ring (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat)
        (s5.descs (s5.descs (s5.descs (s5.avail.ring (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat).next.toNat) = true := by
      unfold virtioDeviceProcessCond; dsimp only
      rw [hd2Eq, hd1Eq, hd0Eq, hs5bc, hs5qs, hs5tx, htxLen, husedNeAv, hs5ram, hhdrOutRead]
      simp [htxLt, hqLo, hdrOut]
    rw [hcond]; simp only [↓reduceIte]
    have hreadPat : readSectorMem s5.ram (s0.tokens txBufId).region.base = pattern := by
      rw [hs5ram, hs4ram, hs3ram]
      rw [readSectorMem_writeReqHdrMem_disjoint s2.ram _ _ _ htxBound hhdrWBound hdisjTxHdrW]
      rw [hs2ram]
      exact readSectorMem_writeSectorMem_same s0.ram (s0.tokens txBufId).region.base pattern
    refine ⟨_, rfl, ?_, by simp [hs5ver], by simp [hs5st], by simp [hs5qs], by simp [hs5qr],
            by simp [hs5bc], by simp [hs5hr], by simp [hs5sr], by simp [hs5avIdx], ?_, ?_, rfl,
            by simp [hs5tx], by simp [hs5rx]⟩
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd1Eq, hd0Eq, hs5ram, hhdrOutRead, hs5disk]
      simp only [hdrOut, beq_self_eq_true, ↓reduceIte]
      rw [← hs5ram, hreadPat]
    · unfold virtioDeviceProcessBody; simp [hs5us]
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd0Eq, hhead, hused0]
      simp only [↓reduceIte, hs5ram, hhdrOutRead, hdrOut, beq_self_eq_true]
      rfl
  obtain ⟨s6, hstep6, hs6disk, hs6ver, hs6st, hs6qs, hs6qr, hs6bc, hs6hr, hs6sr,
          hs6avIdx, hs6usIdx, hs6usR0, hs6p, hs6tx, hs6rx⟩ := hstep6_ex
  -- Step 7: reclaim txBufId
  have hstep7_ex : ∃ s7, execDriverOp s6 (.reclaim txBufId) = some s7 ∧
      s7.disk = writeDiskSector s0.disk sector pattern ∧
      s7.version = version ∧ s7.status = stReady ∧
      s7.queueSize = qSize ∧ s7.queueReady = true ∧ s7.bufCount = s0.bufCount ∧
      s7.reqHdrRegions = s0.reqHdrRegions ∧ s7.statusRegions = s0.statusRegions ∧
      s7.avail.idx = 1#16 ∧ s7.used.idx = 1#16 ∧ s7.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s7.pendingReq = none ∧
      s7.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } ∧
      s7.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold virtioReclaimCompleted; dsimp only
    have hcond : (decide (txBufId < s6.bufCount) && (s6.tokens txBufId).owner == DmaOwner.Device &&
        s6.pendingReq.isNone &&
        decide (0 < (s6.used.idx - (s6.tokens txBufId).submitIdx).toNat) &&
        decide ((s6.used.idx - (s6.tokens txBufId).submitIdx).toNat ≤ s6.queueSize)) = true := by
      rw [hs6bc, hs6tx, hs6p, hs6usIdx, hs6qs]
      have hdelta : (1#16 - 0#16 : BitVec 16).toNat = 1 := by decide
      rw [hdelta]; simp [htxLt, show 1 ≤ qSize by omega]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs6disk, hs6ver, hs6st, hs6qs, hs6qr, hs6bc, hs6hr, hs6sr,
      hs6avIdx, hs6usIdx, hs6usR0, hs6p, ?_, ?_⟩
    · simp only [setToken, ↓reduceIte, hs6tx]
    · simp only [setToken, hneSym, ↓reduceIte, hs6rx]
  obtain ⟨s7, hstep7, hs7disk, hs7ver, hs7st, hs7qs, hs7qr, hs7bc, hs7hr, hs7sr,
          hs7avIdx, hs7usIdx, hs7usR0, hs7p, hs7tx, hs7rx⟩ := hstep7_ex
  -- Step 8: fence txBufId (post-DMA FENCE!)
  have hstep8_ex : ∃ s8, execDriverOp s7 (.fence txBufId) = some s8 ∧
      s8.disk = writeDiskSector s0.disk sector pattern ∧
      s8.version = version ∧ s8.status = stReady ∧
      s8.queueSize = qSize ∧ s8.queueReady = true ∧ s8.bufCount = s0.bufCount ∧
      s8.reqHdrRegions = s0.reqHdrRegions ∧ s8.statusRegions = s0.statusRegions ∧
      s8.avail.idx = 1#16 ∧ s8.used.idx = 1#16 ∧ s8.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s8.pendingReq = none ∧
      s8.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuFenceDma; dsimp only
    have hcond : (decide (txBufId < s7.bufCount) && (s7.tokens txBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs7bc, hs7tx]; simp [htxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs7disk, hs7ver, hs7st, hs7qs, hs7qr, hs7bc, hs7hr, hs7sr,
      hs7avIdx, hs7usIdx, hs7usR0, hs7p, ?_⟩
    simp only [setToken, hneSym, ↓reduceIte, hs7rx]
  obtain ⟨s8, hstep8, hs8disk, hs8ver, hs8st, hs8qs, hs8qr, hs8bc, hs8hr, hs8sr,
          hs8avIdx, hs8usIdx, hs8usR0, hs8p, hs8rx⟩ := hstep8_ex
  -- Step 9: cpuWrite rxBufId zeroSector (explicitly zero DMA_RX_BUF!)
  have hstep9_ex : ∃ s9, execDriverOp s8 (.cpuWrite rxBufId zeroSector) = some s9 ∧
      s9.disk = writeDiskSector s0.disk sector pattern ∧
      s9.version = version ∧ s9.status = stReady ∧
      s9.queueSize = qSize ∧ s9.queueReady = true ∧ s9.bufCount = s0.bufCount ∧
      s9.reqHdrRegions = s0.reqHdrRegions ∧ s9.statusRegions = s0.statusRegions ∧
      s9.avail.idx = 1#16 ∧ s9.used.idx = 1#16 ∧ s9.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s9.pendingReq = none ∧
      s9.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuWriteDma; dsimp only
    have hcond : (decide (rxBufId < s8.bufCount) && (s8.tokens rxBufId).owner == DmaOwner.Cpu &&
                  (s8.tokens rxBufId).region.len == SECTOR_SIZE) = true := by
      rw [hs8bc, hs8rx, hrxLen]; simp [hrxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs8disk, hs8ver, hs8st, hs8qs, hs8qr, hs8bc, hs8hr, hs8sr,
      hs8avIdx, hs8usIdx, hs8usR0, hs8p, ?_⟩
    simp only [setToken, ↓reduceIte, hs8rx]
  obtain ⟨s9, hstep9, hs9disk, hs9ver, hs9st, hs9qs, hs9qr, hs9bc, hs9hr, hs9sr,
          hs9avIdx, hs9usIdx, hs9usR0, hs9p, hs9rx⟩ := hstep9_ex
  -- Step 10: cpuWriteReqHdr hdrReadAddr (IN)
  let hdrIn : VirtioBlkReqHdr := { reqType := VIRTIO_BLK_T_IN, sector := sector }
  have hstep10_ex : ∃ s10, execDriverOp s9 (.cpuWriteReqHdr hdrReadAddr hdrIn) = some s10 ∧
      s10.ram = writeReqHdrMem s9.ram hdrReadAddr hdrIn ∧
      s10.disk = writeDiskSector s0.disk sector pattern ∧
      s10.version = version ∧ s10.status = stReady ∧
      s10.queueSize = qSize ∧ s10.queueReady = true ∧ s10.bufCount = s0.bufCount ∧
      s10.reqHdrRegions = s0.reqHdrRegions ∧ s10.statusRegions = s0.statusRegions ∧
      s10.avail.idx = 1#16 ∧ s10.used.idx = 1#16 ∧ s10.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s10.pendingReq = none ∧
      s10.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuWriteReqHdr
    have hcond : (s9.pendingReq.isNone &&
        s9.reqHdrRegions.contains { base := hdrReadAddr, len := REQ_HDR_SIZE } &&
        (hdrIn.reqType == VIRTIO_BLK_T_IN || hdrIn.reqType == VIRTIO_BLK_T_OUT) &&
        decide (hdrIn.sector < 2 ^ 64)) = true := by
      rw [hs9p, hs9hr, hhdrRCont]; simp [hdrIn, hsec]
    rw [hcond]; simp only [↓reduceIte]
    exact ⟨_, rfl, rfl, hs9disk, hs9ver, hs9st, hs9qs, hs9qr, hs9bc, hs9hr, hs9sr,
      hs9avIdx, hs9usIdx, hs9usR0, hs9p, hs9rx⟩
  obtain ⟨s10, hstep10, hs10ram, hs10disk, hs10ver, hs10st, hs10qs, hs10qr, hs10bc, hs10hr, hs10sr,
          hs10avIdx, hs10usIdx, hs10usR0, hs10p, hs10rx⟩ := hstep10_ex
  -- Step 11: fence rxBufId (pre-DMA FENCE!)
  have hstep11_ex : ∃ s11, execDriverOp s10 (.fence rxBufId) = some s11 ∧
      s11.ram = s10.ram ∧
      s11.disk = writeDiskSector s0.disk sector pattern ∧
      s11.version = version ∧ s11.status = stReady ∧
      s11.queueSize = qSize ∧ s11.queueReady = true ∧ s11.bufCount = s0.bufCount ∧
      s11.reqHdrRegions = s0.reqHdrRegions ∧ s11.statusRegions = s0.statusRegions ∧
      s11.avail.idx = 1#16 ∧ s11.used.idx = 1#16 ∧ s11.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s11.pendingReq = none ∧
      s11.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := true, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuFenceDma; dsimp only
    have hcond : (decide (rxBufId < s10.bufCount) && (s10.tokens rxBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs10bc, hs10rx]; simp [hrxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, hs10disk, hs10ver, hs10st, hs10qs, hs10qr, hs10bc, hs10hr, hs10sr,
      hs10avIdx, hs10usIdx, hs10usR0, hs10p, ?_⟩
    simp only [setToken, ↓reduceIte, hs10rx]
  obtain ⟨s11, hstep11, hs11ram, hs11disk, hs11ver, hs11st, hs11qs, hs11qr, hs11bc, hs11hr, hs11sr,
          hs11avIdx, hs11usIdx, hs11usR0, hs11p, hs11rx⟩ := hstep11_ex
  -- Step 12: submitNotify rxBufId hdrReadAddr stReadAddr
  have hhdrInRead : readReqHdrMem s11.ram hdrReadAddr = hdrIn := by
    rw [hs11ram, hs10ram]
    exact readReqHdrMem_writeReqHdrMem_same s9.ram hdrReadAddr hdrIn hhdrRBound hsec
  have hstep12_ex : ∃ s12, execDriverOp s11 (.submitNotify rxBufId hdrReadAddr stReadAddr) = some s12 ∧
      s12.ram = s11.ram ∧
      s12.disk = writeDiskSector s0.disk sector pattern ∧
      s12.queueSize = qSize ∧ s12.bufCount = s0.bufCount ∧
      s12.descs 0 = { addr := hdrReadAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 } ∧
      s12.descs 1 = { addr := (s0.tokens rxBufId).region.base, len := 512#32,
                      flags := VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE, next := 2#16 } ∧
      s12.descs 2 = { addr := stReadAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 } ∧
      s12.avail.idx = 2#16 ∧ s12.avail.ring 1 = 0#16 ∧
      s12.used.idx = 1#16 ∧ s12.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s12.pendingReq = some (rxBufId, hdrReadAddr, stReadAddr) ∧
      s12.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Device, fenced := false, submitIdx := 1#16 } := by
    dsimp only [execDriverOp]
    unfold virtioSubmitQueueNotify; dsimp only
    have hs11Ready := hsReady s11 hs11ver hs11st hs11qr hs11qs
    have hcond :
        (s11.isReady && s11.pendingReq.isNone && decide (rxBufId < s11.bufCount) &&
         s11.reqHdrRegions.contains { base := hdrReadAddr, len := REQ_HDR_SIZE } &&
         s11.statusRegions.contains { base := stReadAddr, len := 1 } &&
         (s11.tokens rxBufId).owner == DmaOwner.Cpu && (s11.tokens rxBufId).fenced &&
         (s11.tokens rxBufId).region.len == SECTOR_SIZE &&
         ((readReqHdrMem s11.ram hdrReadAddr).reqType == VIRTIO_BLK_T_IN ||
          (readReqHdrMem s11.ram hdrReadAddr).reqType == VIRTIO_BLK_T_OUT)) = true := by
      rw [hs11Ready, hs11p, hs11bc, hs11hr, hs11sr, hhdrRCont, hstRCont, hs11rx, hrxLen, hhdrInRead]
      simp [hrxLt, hdrIn]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, ?_, by simp [hs11disk], by simp [hs11qs], by simp [hs11bc], by simp, ?_, by simp, ?_, ?_,
      by simp [hs11usIdx], by simp [hs11usR0], rfl, ?_⟩
    · exact execRawSteps_ram_last_cpuWriteBytes s11 [.cpuWriteBytes s11.vringDesc s11.ram] s11.vringAvail s11.ram
    · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hs11rx, hhdrInRead, hdrIn, beq_self_eq_true]
    · rw [hs11avIdx]; rfl
    · simp [hs11avIdx, hs11qs, hslot1]
    · simp only [setToken, ↓reduceIte, hs11rx, hs11avIdx]
  obtain ⟨s12, hstep12, hs12ram, hs12disk, hs12qs, hs12bc,
          hs12d0, hs12d1, hs12d2, hs12avIdx, hs12avR1, hs12usIdx, hs12usR0, hs12p, hs12rx⟩ := hstep12_ex
  -- Step 13: deviceProcess (reads hdrIn from RAM, DMAs pattern into rxBufId, sets used.len = 513#32!)
  have hstep13_ex : ∃ s13, execDriverOp s12 .deviceProcess = some s13 ∧
      s13.ram = writeByte (writeSectorMem s12.ram (s0.tokens rxBufId).region.base pattern) stReadAddr VIRTIO_BLK_S_OK ∧
      s13.disk = writeDiskSector s0.disk sector pattern ∧
      s13.queueSize = qSize ∧ s13.bufCount = s0.bufCount ∧
      s13.used.idx = 2#16 ∧
      s13.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s13.used.ring 1 = { id := 0#32, len := 513#32 } ∧
      s13.pendingReq = none ∧
      s13.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Device, fenced := false, submitIdx := 1#16 } := by
    dsimp only [execDriverOp]
    unfold virtioDeviceProcess
    rw [hs12p]; dsimp only
    have hused1 : ringSlot s12.used.idx s12.queueSize = 1 := by rw [hs12usIdx, hs12qs]; exact hslot1
    have hhead : s12.avail.ring (ringSlot s12.used.idx s12.queueSize) = 0#16 := by rw [hused1]; exact hs12avR1
    have husedNeAv : (s12.used.idx != s12.avail.idx) = true := by rw [hs12usIdx, hs12avIdx]; decide
    have hd0Eq : s12.descs (s12.avail.ring (ringSlot s12.used.idx s12.queueSize)).toNat =
        { addr := hdrReadAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 } := by
      rw [hhead]; exact hs12d0
    have hd1Eq : s12.descs (s12.descs (s12.avail.ring (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat =
        { addr := (s0.tokens rxBufId).region.base, len := 512#32,
          flags := VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE, next := 2#16 } := by
      rw [hd0Eq]; exact hs12d1
    have hd2Eq : s12.descs (s12.descs (s12.descs (s12.avail.ring (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat).next.toNat =
        { addr := stReadAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 } := by
      rw [hd1Eq]; exact hs12d2
    have hcond : virtioDeviceProcessCond s12 rxBufId hdrReadAddr stReadAddr
        (s12.descs (s12.avail.ring (ringSlot s12.used.idx s12.queueSize)).toNat)
        (s12.descs (s12.descs (s12.avail.ring (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat)
        (s12.descs (s12.descs (s12.descs (s12.avail.ring (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat).next.toNat) = true := by
      unfold virtioDeviceProcessCond; dsimp only
      rw [hd2Eq, hd1Eq, hd0Eq, hs12bc, hs12qs, hs12rx, hrxLen, husedNeAv, hs12ram, hhdrInRead]
      simp [hrxLt, hqLo, hdrIn]
    rw [hcond]; simp only [↓reduceIte]
    have hneqInOut : (VIRTIO_BLK_T_IN == VIRTIO_BLK_T_OUT) = false := by decide
    have hsecPat : s12.disk sector = pattern := by rw [hs12disk]; simp [writeDiskSector]
    refine ⟨_, rfl, ?_, ?_, by simp [hs12qs], by simp [hs12bc], ?_, ?_, ?_, rfl, by simp [hs12rx]⟩
    · rw [virtioDeviceProcessBody_ram, hd2Eq, hd1Eq, hd0Eq, hs12ram, hhdrInRead]
      simp only [hdrIn, hneqInOut, Bool.false_eq_true, ↓reduceIte]
      rw [← hs12ram, hsecPat]
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd0Eq, hs12ram, hhdrInRead, hs12disk]
      simp only [hdrIn, hneqInOut, Bool.false_eq_true, ↓reduceIte]
    · unfold virtioDeviceProcessBody; dsimp only; rw [hs12usIdx]; rfl
    · unfold virtioDeviceProcessBody; dsimp only
      simp only [hused1, hne01, ↓reduceIte, hs12usR0]
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd0Eq, hhead, hused1]
      simp only [↓reduceIte, hs12ram, hhdrInRead, hdrIn, hneqInOut, Bool.false_eq_true]
      rfl
  obtain ⟨s13, hstep13, hs13ram, hs13disk, hs13qs, hs13bc, hs13usIdx, hs13usR0, hs13usR1, hs13p, hs13rx⟩ := hstep13_ex
  -- Step 14: reclaim rxBufId (leaves fenced := false!)
  have hstep14_ex : ∃ s14, execDriverOp s13 (.reclaim rxBufId) = some s14 ∧
      s14.ram = s13.ram ∧ s14.disk = s13.disk ∧ s14.bufCount = s0.bufCount ∧
      s14.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s14.used.ring 1 = { id := 0#32, len := 513#32 } ∧
      s14.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 1#16 } := by
    dsimp only [execDriverOp]
    unfold virtioReclaimCompleted; dsimp only
    have hcond : (decide (rxBufId < s13.bufCount) && (s13.tokens rxBufId).owner == DmaOwner.Device &&
        s13.pendingReq.isNone &&
        decide (0 < (s13.used.idx - (s13.tokens rxBufId).submitIdx).toNat) &&
        decide ((s13.used.idx - (s13.tokens rxBufId).submitIdx).toNat ≤ s13.queueSize)) = true := by
      rw [hs13bc, hs13rx, hs13p, hs13usIdx, hs13qs]
      have hdelta : (2#16 - 1#16 : BitVec 16).toNat = 1 := by decide
      rw [hdelta]; simp [hrxLt, show 1 ≤ qSize by omega]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, rfl, hs13bc, hs13usR0, hs13usR1, ?_⟩
    simp only [setToken, ↓reduceIte, hs13rx]
  obtain ⟨s14, hstep14, hs14ram, hs14disk, hs14bc, hs14usR0, hs14usR1, hs14rx⟩ := hstep14_ex
  -- Step 15: fence rxBufId (mandatory post-DMA FENCE before cpuReadDma!)
  have hstep15_ex : ∃ sFinal, execDriverOp s14 (.fence rxBufId) = some sFinal ∧
      sFinal.ram = s13.ram ∧ sFinal.disk = s13.disk ∧ sFinal.bufCount = s0.bufCount ∧
      sFinal.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      sFinal.used.ring 1 = { id := 0#32, len := 513#32 } ∧
      sFinal.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := true, submitIdx := 1#16 } := by
    dsimp only [execDriverOp]
    unfold cpuFenceDma; dsimp only
    have hcond : (decide (rxBufId < s14.bufCount) && (s14.tokens rxBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs14bc, hs14rx]; simp [hrxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs14ram, hs14disk, hs14bc, hs14usR0, hs14usR1, ?_⟩
    simp only [setToken, ↓reduceIte, hs14rx]
  obtain ⟨sFinal, hstep15, hsFram, hsFdisk, hsFbc, hsFusR0, hsFusR1, hsFrx⟩ := hstep15_ex
  -- Combine full 15-step trace
  have htrace : execDriverTrace s0
      (verifiedWriteReadOps version qSize txBufId rxBufId sector
        hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr pattern) = some sFinal := by
    unfold verifiedWriteReadOps execDriverTrace
    rw [hstep1]; dsimp only
    unfold execDriverTrace; rw [hstep2]; dsimp only
    unfold execDriverTrace; rw [hstep3]; dsimp only
    unfold execDriverTrace; rw [hstep4]; dsimp only
    unfold execDriverTrace; rw [hstep5]; dsimp only
    unfold execDriverTrace; rw [hstep6]; dsimp only
    unfold execDriverTrace; rw [hstep7]; dsimp only
    unfold execDriverTrace; rw [hstep8]; dsimp only
    unfold execDriverTrace; rw [hstep9]; dsimp only
    unfold execDriverTrace; rw [hstep10]; dsimp only
    unfold execDriverTrace; rw [hstep11]; dsimp only
    unfold execDriverTrace; rw [hstep12]; dsimp only
    unfold execDriverTrace; rw [hstep13]; dsimp only
    unfold execDriverTrace; rw [hstep14]; dsimp only
    unfold execDriverTrace; rw [hstep15]; rfl
  have ⟨hdisjF, hpendF, hraceF⟩ := execDriverTrace_no_dma_race hdisj0 hpend0 hrace0 htrace
  -- Final fenced CPU read from rxBufId
  have hreadFinal : ∃ sAfterRead,
      cpuReadDma sFinal rxBufId = some (pattern, sAfterRead) ∧ NoDmaRace sAfterRead := by
    unfold cpuReadDma; dsimp only
    have hcond : (decide (rxBufId < sFinal.bufCount) && (sFinal.tokens rxBufId).owner == DmaOwner.Cpu &&
                  (sFinal.tokens rxBufId).fenced && (sFinal.tokens rxBufId).region.len == SECTOR_SIZE) = true := by
      rw [hsFbc, hsFrx, hrxLen]; simp [hrxLt]
    rw [hcond]; simp only [↓reduceIte]
    have hdata : readSectorMem sFinal.ram (sFinal.tokens rxBufId).region.base = pattern := by
      rw [hsFram, hs13ram, hsFrx]
      rw [readSectorMem_writeByte_disjoint _ _ _ _ hrxBound hdisjRxStR]
      exact readSectorMem_writeSectorMem_same s12.ram (s0.tokens rxBufId).region.base pattern
    rw [hdata]
    refine ⟨_, rfl, ?_⟩
    have hrxOwnF : (sFinal.tokens rxBufId).owner = DmaOwner.Cpu := by rw [hsFrx]
    have hrxLtF : rxBufId < sFinal.bufCount := by rw [hsFbc]; exact hrxLt
    exact noDmaRace_append_event hraceF
      (cpu_region_no_race_of_disjoint sFinal (sFinal.tokens rxBufId).region
        (cpuOwned_buf_disjoint_from_deviceOwned hdisjF hpendF hrxLtF hrxOwnF))
  obtain ⟨sAfterRead, hcpuRead, hraceAfter⟩ := hreadFinal
  refine ⟨sFinal, pattern, sAfterRead, htrace, hcpuRead, hdisjF, hraceF, hraceAfter, ?_, ?_, ?_, ?_, rfl⟩
  · rw [hsFdisk, hs13disk]; simp [writeDiskSector]
  · rw [hsFram, hs13ram]; simp [writeByte]
  · rw [hslot0, hsFusR0]
  · rw [hslot1, hsFusR1]

end Wrela.Devices.VirtioBlk
