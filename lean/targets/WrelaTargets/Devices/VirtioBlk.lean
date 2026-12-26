/-
  WrelaTargets.Devices.VirtioBlk: Audited VirtIO MMIO v1/v2 block device model for QEMU `virt`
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

import WrelaCore.Isa.Rv64

namespace WrelaTargets.Devices.VirtioBlk

open WrelaCore.Isa.Rv64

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

/-- Little-endian 16-bit halfword read from byte-addressable RAM. -/
def readHalfMem (mem : Word → BitVec 8) (addr : Word) : BitVec 16 :=
  let b0 := (mem addr).toNat
  let b1 := (mem (addr + 1#64)).toNat
  BitVec.ofNat 16 (b0 + b1 * 256)

/-- Little-endian 16-bit halfword write into byte-addressable RAM. -/
def writeHalfMem (mem : Word → BitVec 8) (addr : Word) (v : BitVec 16) : Word → BitVec 8 :=
  let m1 := writeByte mem addr (v.extractLsb' 0 8)
  writeByte m1 (addr + 1#64) (v.extractLsb' 8 8)

/-- Serialize a 16-byte split virtqueue descriptor `VirtqDesc` into RAM at `descBase + idx * 16`. -/
def writeVirtqDescMem (mem : Word → BitVec 8) (descBase : Word) (idx : Nat) (d : VirtqDesc) :
    Word → BitVec 8 :=
  let a := descBase + BitVec.ofNat 64 (idx * 16)
  let m1 := writeDword   mem a          d.addr
  let m2 := writeWord    m1  (a + 8#64) d.len
  let m3 := writeHalfMem m2  (a + 12#64) d.flags
  writeHalfMem m3 (a + 14#64) d.next

/-- Decode a 16-byte split virtqueue descriptor `VirtqDesc` directly from RAM at `descBase + idx * 16`. -/
def readVirtqDescMem (mem : Word → BitVec 8) (descBase : Word) (idx : Nat) : VirtqDesc :=
  let a := descBase + BitVec.ofNat 64 (idx * 16)
  { addr  := readDword   mem a
    len   := readWord    mem (a + 8#64)
    flags := readHalfMem mem (a + 12#64)
    next  := readHalfMem mem (a + 14#64) }

/-- Serialize the 3-descriptor chain `(d0, d1, d2)` at indices `0, 1, 2` of `vringDesc` in RAM. -/
def writeVirtqDescChain3Mem (mem : Word → BitVec 8) (descBase : Word)
    (d0 d1 d2 : VirtqDesc) : Word → BitVec 8 :=
  let m0 := writeVirtqDescMem mem descBase 0 d0
  let m1 := writeVirtqDescMem m0  descBase 1 d1
  writeVirtqDescMem m1 descBase 2 d2

/-- Serialize split virtqueue available ring (`flags`, `idx`, `ring[slot] = head`) directly into RAM. -/
def writeVirtqAvailMem (mem : Word → BitVec 8) (availBase : Word)
    (flags idx : BitVec 16) (slot : Nat) (head : BitVec 16) : Word → BitVec 8 :=
  let m1 := writeHalfMem mem availBase flags
  let m2 := writeHalfMem m1  (availBase + 2#64) idx
  writeHalfMem m2 (availBase + BitVec.ofNat 64 (4 + 2 * slot)) head

/-- Decode split virtqueue `avail.idx` directly from RAM at `availBase + 2`. -/
def readVirtqAvailIdxMem (mem : Word → BitVec 8) (availBase : Word) : BitVec 16 :=
  readHalfMem mem (availBase + 2#64)

/-- Decode split virtqueue `avail.ring[slot]` directly from RAM at `availBase + 4 + 2 * slot`. -/
def readVirtqAvailRingMem (mem : Word → BitVec 8) (availBase : Word) (slot : Nat) : BitVec 16 :=
  readHalfMem mem (availBase + BitVec.ofNat 64 (4 + 2 * slot))

/-- Serialize split virtqueue used ring (`flags`, `idx`, `ring[slot] = elem`) directly into RAM. -/
def writeVirtqUsedMem (mem : Word → BitVec 8) (usedBase : Word)
    (flags idx : BitVec 16) (slot : Nat) (elem : VirtqUsedElem) : Word → BitVec 8 :=
  let elemAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
  let m1 := writeHalfMem mem usedBase flags
  let m2 := writeWord    m1  elemAddr          elem.id
  let m3 := writeWord    m2  (elemAddr + 4#64) elem.len
  writeHalfMem m3 (usedBase + 2#64) idx

/-- Decode split virtqueue `used.idx` directly from RAM at `usedBase + 2`. -/
def readVirtqUsedIdxMem (mem : Word → BitVec 8) (usedBase : Word) : BitVec 16 :=
  readHalfMem mem (usedBase + 2#64)

/-- Decode split virtqueue `used.ring[slot]` directly from RAM at `usedBase + 4 + 8 * slot`. -/
def readVirtqUsedElemMem (mem : Word → BitVec 8) (usedBase : Word) (slot : Nat) : VirtqUsedElem :=
  let elemAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
  { id  := readWord mem elemAddr
    len := readWord mem (elemAddr + 4#64) }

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

private theorem writeHalfMem_byte_outside (m : Word → BitVec 8) (a c : Word) (v : BitVec 16)
    (ha : a.toNat + 2 ≤ 2 ^ 64)
    (hdisj : c.toNat < a.toNat ∨ a.toNat + 2 ≤ c.toNat) :
    writeHalfMem m a v c = m c := by
  have h0 : c ≠ a := by intro heq; have := congrArg BitVec.toNat heq; omega
  have h1 : c ≠ a + 1#64 := by
    intro heq; have hn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
  simp only [writeHalfMem, writeByte, h0, h1, ↓reduceIte]

private theorem readHalfMem_writeHalfMem_same (m : Word → BitVec 8) (a : Word) (v : BitVec 16) :
    readHalfMem (writeHalfMem m a v) a = v := by
  have h01 : a ≠ a + 1#64 := by
    intro h; have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; have := a.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [readHalfMem, writeHalfMem, writeByte, h01, ↓reduceIte,
             BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hv := v.isLt
  omega

private theorem writeVirtqDescMem_byte_outside (m : Word → BitVec 8) (descBase c : Word)
    (idx : Nat) (d : VirtqDesc)
    (hb : descBase.toNat + (idx + 1) * 16 ≤ 2 ^ 64)
    (hdisj : c.toNat < descBase.toNat + idx * 16 ∨ descBase.toNat + (idx + 1) * 16 ≤ c.toNat) :
    writeVirtqDescMem m descBase idx d c = m c := by
  let a := descBase + BitVec.ofNat 64 (idx * 16)
  have ha : a.toNat = descBase.toNat + idx * 16 := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha12 : (a + 12#64).toNat = a.toNat + 12 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha14 : (a + 14#64).toNat = a.toNat + 14 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeVirtqDescMem
  change writeHalfMem (writeHalfMem (writeWord (writeDword m a d.addr) (a + 8#64) d.len)
    (a + 12#64) d.flags) (a + 14#64) d.next c = m c
  rw [writeHalfMem_byte_outside _ (a + 14#64) c _ (by omega) (by omega)]
  rw [writeHalfMem_byte_outside _ (a + 12#64) c _ (by omega) (by omega)]
  rw [writeWord_byte_outside _ (a + 8#64) c _ (by omega) (by omega)]
  rw [writeDword_byte_outside _ a c _ (by omega) (by omega)]

private theorem writeVirtqDescChain3Mem_byte_outside (m : Word → BitVec 8) (descBase c : Word)
    (d0 d1 d2 : VirtqDesc) (descLen : Nat) (h48 : 48 ≤ descLen)
    (hb : descBase.toNat + descLen ≤ 2 ^ 64)
    (hdisj : c.toNat < descBase.toNat ∨ descBase.toNat + descLen ≤ c.toNat) :
    writeVirtqDescChain3Mem m descBase d0 d1 d2 c = m c := by
  unfold writeVirtqDescChain3Mem
  rw [writeVirtqDescMem_byte_outside _ descBase c 2 d2 (by omega) (by omega)]
  rw [writeVirtqDescMem_byte_outside _ descBase c 1 d1 (by omega) (by omega)]
  rw [writeVirtqDescMem_byte_outside _ descBase c 0 d0 (by omega) (by omega)]

private theorem writeVirtqAvailMem_byte_outside (m : Word → BitVec 8) (availBase c : Word)
    (flags idx : BitVec 16) (slot : Nat) (head : BitVec 16) (availLen : Nat)
    (hlen : 6 + 2 * slot ≤ availLen)
    (hb : availBase.toNat + availLen ≤ 2 ^ 64)
    (hdisj : c.toNat < availBase.toNat ∨ availBase.toNat + availLen ≤ c.toNat) :
    writeVirtqAvailMem m availBase flags idx slot head c = m c := by
  have ha2 : (availBase + 2#64).toNat = availBase.toNat + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have haS : (availBase + BitVec.ofNat 64 (4 + 2 * slot)).toNat = availBase.toNat + 4 + 2 * slot := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeVirtqAvailMem
  rw [writeHalfMem_byte_outside _ (availBase + BitVec.ofNat 64 (4 + 2 * slot)) c _ (by omega) (by omega)]
  rw [writeHalfMem_byte_outside _ (availBase + 2#64) c _ (by omega) (by omega)]
  rw [writeHalfMem_byte_outside _ availBase c _ (by omega) (by omega)]

private theorem writeVirtqUsedMem_byte_outside (m : Word → BitVec 8) (usedBase c : Word)
    (flags idx : BitVec 16) (slot : Nat) (elem : VirtqUsedElem) (usedLen : Nat)
    (hlen : 12 + 8 * slot ≤ usedLen)
    (hb : usedBase.toNat + usedLen ≤ 2 ^ 64)
    (hdisj : c.toNat < usedBase.toNat ∨ usedBase.toNat + usedLen ≤ c.toNat) :
    writeVirtqUsedMem m usedBase flags idx slot elem c = m c := by
  have ha2 : (usedBase + 2#64).toNat = usedBase.toNat + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have haE : (usedBase + BitVec.ofNat 64 (4 + 8 * slot)).toNat = usedBase.toNat + 4 + 8 * slot := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have haE4 : ((usedBase + BitVec.ofNat 64 (4 + 8 * slot)) + 4#64).toNat = usedBase.toNat + 8 + 8 * slot := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeVirtqUsedMem
  rw [writeHalfMem_byte_outside _ (usedBase + 2#64) c _ (by omega) (by omega)]
  rw [writeWord_byte_outside _ ((usedBase + BitVec.ofNat 64 (4 + 8 * slot)) + 4#64) c _ (by omega) (by omega)]
  rw [writeWord_byte_outside _ (usedBase + BitVec.ofNat 64 (4 + 8 * slot)) c _ (by omega) (by omega)]
  rw [writeHalfMem_byte_outside _ usedBase c _ (by omega) (by omega)]

/-- Round-trip theorem: reading back a 16-byte `VirtqDesc` serialized into guest RAM recovers it bit-for-bit. -/
theorem readVirtqDescMem_writeVirtqDescMem_same (m : Word → BitVec 8) (descBase : Word)
    (idx : Nat) (d : VirtqDesc)
    (hb : descBase.toNat + (idx + 1) * 16 ≤ 2 ^ 64) :
    readVirtqDescMem (writeVirtqDescMem m descBase idx d) descBase idx = d := by
  let a := descBase + BitVec.ofNat 64 (idx * 16)
  have ha : a.toNat = descBase.toNat + idx * 16 := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha12 : (a + 12#64).toNat = a.toNat + 12 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have ha14 : (a + 14#64).toNat = a.toNat + 14 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  cases d with
  | mk daddr dlen dflags dnext =>
    unfold readVirtqDescMem writeVirtqDescMem; dsimp only
    change VirtqDesc.mk
      (readDword (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
        (a + 12#64) dflags) (a + 14#64) dnext) a)
      (readWord (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
        (a + 12#64) dflags) (a + 14#64) dnext) (a + 8#64))
      (readHalfMem (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
        (a + 12#64) dflags) (a + 14#64) dnext) (a + 12#64))
      (readHalfMem (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
        (a + 12#64) dflags) (a + 14#64) dnext) (a + 14#64)) = _
    congr 1
    · have hb8 : ∀ k : Nat, k < 8 →
          writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
            (a + 12#64) dflags) (a + 14#64) dnext (a + BitVec.ofNat 64 k) =
          writeDword m a daddr (a + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [writeHalfMem_byte_outside _ (a + 14#64) _ _ (by omega) (by omega)]
        rw [writeHalfMem_byte_outside _ (a + 12#64) _ _ (by omega) (by omega)]
        rw [writeWord_byte_outside _ (a + 8#64) _ _ (by omega) (by omega)]
      have h0 : writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
          (a + 12#64) dflags) (a + 14#64) dnext a = writeDword m a daddr a := by
        simpa using hb8 0 (by omega)
      have hrw : readDword (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
          (a + 12#64) dflags) (a + 14#64) dnext) a = readDword (writeDword m a daddr) a := by
        unfold readDword
        rw [h0, hb8 1 (by omega), hb8 2 (by omega), hb8 3 (by omega),
            hb8 4 (by omega), hb8 5 (by omega), hb8 6 (by omega), hb8 7 (by omega)]
      rw [hrw]; exact readDword_writeDword_same m a daddr
    · have hb4 : ∀ k : Nat, k < 4 →
          writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
            (a + 12#64) dflags) (a + 14#64) dnext ((a + 8#64) + BitVec.ofNat 64 k) =
          writeWord (writeDword m a daddr) (a + 8#64) dlen ((a + 8#64) + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : ((a + 8#64) + BitVec.ofNat 64 k).toNat = a.toNat + 8 + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [writeHalfMem_byte_outside _ (a + 14#64) _ _ (by omega) (by omega)]
        rw [writeHalfMem_byte_outside _ (a + 12#64) _ _ (by omega) (by omega)]
      have h0 : writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
          (a + 12#64) dflags) (a + 14#64) dnext (a + 8#64) =
          writeWord (writeDword m a daddr) (a + 8#64) dlen (a + 8#64) := by
        simpa using hb4 0 (by omega)
      have hrw : readWord (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
          (a + 12#64) dflags) (a + 14#64) dnext) (a + 8#64) =
          readWord (writeWord (writeDword m a daddr) (a + 8#64) dlen) (a + 8#64) := by
        unfold readWord
        rw [h0, hb4 1 (by omega), hb4 2 (by omega), hb4 3 (by omega)]
      rw [hrw]; exact readWord_writeWord_same _ (a + 8#64) dlen
    · have hb2 : ∀ k : Nat, k < 2 →
          writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
            (a + 12#64) dflags) (a + 14#64) dnext ((a + 12#64) + BitVec.ofNat 64 k) =
          writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
            (a + 12#64) dflags ((a + 12#64) + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : ((a + 12#64) + BitVec.ofNat 64 k).toNat = a.toNat + 12 + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [writeHalfMem_byte_outside _ (a + 14#64) _ _ (by omega) (by omega)]
      have h0 : writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
          (a + 12#64) dflags) (a + 14#64) dnext (a + 12#64) =
          writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
            (a + 12#64) dflags (a + 12#64) := by
        simpa using hb2 0 (by omega)
      have hrw : readHalfMem (writeHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
          (a + 12#64) dflags) (a + 14#64) dnext) (a + 12#64) =
          readHalfMem (writeHalfMem (writeWord (writeDword m a daddr) (a + 8#64) dlen)
            (a + 12#64) dflags) (a + 12#64) := by
        unfold readHalfMem; rw [h0, hb2 1 (by omega)]
      rw [hrw]; exact readHalfMem_writeHalfMem_same _ (a + 12#64) dflags
    · exact readHalfMem_writeHalfMem_same _ (a + 14#64) dnext

theorem readVirtqDescMem_congr_region {m1 m2 : Word → BitVec 8} {descBase : Word} {idx : Nat}
    (hb : descBase.toNat + (idx + 1) * 16 ≤ 2 ^ 64)
    (heq : ∀ c : Word, descBase.toNat + idx * 16 ≤ c.toNat → c.toNat < descBase.toNat + (idx + 1) * 16 →
      m1 c = m2 c) :
    readVirtqDescMem m1 descBase idx = readVirtqDescMem m2 descBase idx := by
  let a := descBase + BitVec.ofNat 64 (idx * 16)
  have ha : a.toNat = descBase.toNat + idx * 16 := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hbyte : ∀ k : Nat, k < 16 → m1 (a + BitVec.ofNat 64 k) = m2 (a + BitVec.ofNat 64 k) := by
    intro k hk
    apply heq
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsub : ∀ o k : Nat, o + k < 16 →
      m1 ((a + BitVec.ofNat 64 o) + BitVec.ofNat 64 k) =
      m2 ((a + BitVec.ofNat 64 o) + BitVec.ofNat 64 k) := by
    intro o k hok
    have heqa : (a + BitVec.ofNat 64 o) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (o + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [heqa]; exact hbyte (o + k) hok
  have ha0 : m1 a = m2 a := by simpa using hbyte 0 (by omega)
  have ha8 : m1 (a + 8#64) = m2 (a + 8#64) := by simpa using hbyte 8 (by omega)
  have ha12 : m1 (a + 12#64) = m2 (a + 12#64) := by simpa using hbyte 12 (by omega)
  have ha14 : m1 (a + 14#64) = m2 (a + 14#64) := by simpa using hbyte 14 (by omega)
  unfold readVirtqDescMem; dsimp only
  change VirtqDesc.mk (readDword m1 a) (readWord m1 (a + 8#64))
    (readHalfMem m1 (a + 12#64)) (readHalfMem m1 (a + 14#64)) =
    VirtqDesc.mk (readDword m2 a) (readWord m2 (a + 8#64))
    (readHalfMem m2 (a + 12#64)) (readHalfMem m2 (a + 14#64))
  congr 1
  · unfold readDword
    rw [ha0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
        hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]
  · unfold readWord
    rw [ha8, hsub 8 1 (by omega), hsub 8 2 (by omega), hsub 8 3 (by omega)]
  · unfold readHalfMem; rw [ha12, hsub 12 1 (by omega)]
  · unfold readHalfMem; rw [ha14, hsub 14 1 (by omega)]

theorem readVirtqDescMem_chain3 (m : Word → BitVec 8) (descBase : Word)
    (d0 d1 d2 : VirtqDesc) (hb : descBase.toNat + 48 ≤ 2 ^ 64) :
    readVirtqDescMem (writeVirtqDescChain3Mem m descBase d0 d1 d2) descBase 0 = d0 ∧
    readVirtqDescMem (writeVirtqDescChain3Mem m descBase d0 d1 d2) descBase 1 = d1 ∧
    readVirtqDescMem (writeVirtqDescChain3Mem m descBase d0 d1 d2) descBase 2 = d2 := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : readVirtqDescMem (writeVirtqDescChain3Mem m descBase d0 d1 d2) descBase 0 =
        readVirtqDescMem (writeVirtqDescMem m descBase 0 d0) descBase 0 := by
      apply readVirtqDescMem_congr_region (by omega)
      intro c h1 h2
      unfold writeVirtqDescChain3Mem
      rw [writeVirtqDescMem_byte_outside _ descBase c 2 d2 (by omega) (by omega)]
      rw [writeVirtqDescMem_byte_outside _ descBase c 1 d1 (by omega) (by omega)]
    rw [heq]; exact readVirtqDescMem_writeVirtqDescMem_same m descBase 0 d0 (by omega)
  · have heq : readVirtqDescMem (writeVirtqDescChain3Mem m descBase d0 d1 d2) descBase 1 =
        readVirtqDescMem (writeVirtqDescMem (writeVirtqDescMem m descBase 0 d0) descBase 1 d1) descBase 1 := by
      apply readVirtqDescMem_congr_region (by omega)
      intro c h1 h2
      unfold writeVirtqDescChain3Mem
      rw [writeVirtqDescMem_byte_outside _ descBase c 2 d2 (by omega) (by omega)]
    rw [heq]; exact readVirtqDescMem_writeVirtqDescMem_same _ descBase 1 d1 (by omega)
  · exact readVirtqDescMem_writeVirtqDescMem_same _ descBase 2 d2 (by omega)

theorem readVirtqAvailRingMem_writeVirtqAvailMem_same (m : Word → BitVec 8) (availBase : Word)
    (flags idx : BitVec 16) (slot : Nat) (head : BitVec 16) :
    readVirtqAvailRingMem (writeVirtqAvailMem m availBase flags idx slot head) availBase slot = head :=
  readHalfMem_writeHalfMem_same _ _ head

theorem readVirtqUsedIdxMem_writeVirtqUsedMem_same (m : Word → BitVec 8) (usedBase : Word)
    (flags idx : BitVec 16) (slot : Nat) (elem : VirtqUsedElem) :
    readVirtqUsedIdxMem (writeVirtqUsedMem m usedBase flags idx slot elem) usedBase = idx :=
  readHalfMem_writeHalfMem_same _ _ idx

theorem readVirtqUsedElemMem_writeVirtqUsedMem_same (m : Word → BitVec 8) (usedBase : Word)
    (flags idx : BitVec 16) (slot : Nat) (elem : VirtqUsedElem)
    (hb : usedBase.toNat + 12 + 8 * slot ≤ 2 ^ 64) :
    readVirtqUsedElemMem (writeVirtqUsedMem m usedBase flags idx slot elem) usedBase slot = elem := by
  let ea := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
  have hea : ea.toNat = usedBase.toNat + 4 + 8 * slot := by
    simp only [ea, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hea4 : (ea + 4#64).toNat = usedBase.toNat + 8 + 8 * slot := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hu2 : (usedBase + 2#64).toNat = usedBase.toNat + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  cases elem with
  | mk eid elen =>
    unfold readVirtqUsedElemMem writeVirtqUsedMem; dsimp only
    change VirtqUsedElem.mk
      (readWord (writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
        (ea + 4#64) elen) (usedBase + 2#64) idx) ea)
      (readWord (writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
        (ea + 4#64) elen) (usedBase + 2#64) idx) (ea + 4#64)) = _
    congr 1
    · have hb4 : ∀ k : Nat, k < 4 →
          writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
            (ea + 4#64) elen) (usedBase + 2#64) idx (ea + BitVec.ofNat 64 k) =
          writeWord (writeHalfMem m usedBase flags) ea eid (ea + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : (ea + BitVec.ofNat 64 k).toNat = ea.toNat + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [writeHalfMem_byte_outside _ (usedBase + 2#64) _ _ (by omega) (by omega)]
        rw [writeWord_byte_outside _ (ea + 4#64) _ _ (by omega) (by omega)]
      have h0 : writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
          (ea + 4#64) elen) (usedBase + 2#64) idx ea =
          writeWord (writeHalfMem m usedBase flags) ea eid ea := by
        simpa using hb4 0 (by omega)
      have hrw : readWord (writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
          (ea + 4#64) elen) (usedBase + 2#64) idx) ea =
          readWord (writeWord (writeHalfMem m usedBase flags) ea eid) ea := by
        unfold readWord; rw [h0, hb4 1 (by omega), hb4 2 (by omega), hb4 3 (by omega)]
      rw [hrw]; exact readWord_writeWord_same _ ea eid
    · have hb4 : ∀ k : Nat, k < 4 →
          writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
            (ea + 4#64) elen) (usedBase + 2#64) idx ((ea + 4#64) + BitVec.ofNat 64 k) =
          writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
            (ea + 4#64) elen ((ea + 4#64) + BitVec.ofNat 64 k) := by
        intro k hk
        have hkc : ((ea + 4#64) + BitVec.ofNat 64 k).toNat = ea.toNat + 4 + k := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [writeHalfMem_byte_outside _ (usedBase + 2#64) _ _ (by omega) (by omega)]
      have h0 : writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
          (ea + 4#64) elen) (usedBase + 2#64) idx (ea + 4#64) =
          writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
            (ea + 4#64) elen (ea + 4#64) := by
        simpa using hb4 0 (by omega)
      have hrw : readWord (writeHalfMem (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
          (ea + 4#64) elen) (usedBase + 2#64) idx) (ea + 4#64) =
          readWord (writeWord (writeWord (writeHalfMem m usedBase flags) ea eid)
            (ea + 4#64) elen) (ea + 4#64) := by
        unfold readWord; rw [h0, hb4 1 (by omega), hb4 2 (by omega), hb4 3 (by omega)]
      rw [hrw]; exact readWord_writeWord_same _ (ea + 4#64) elen

theorem readReqHdrMem_congr_outside {m1 m2 : Word → BitVec 8} {hdrAddr : Word}
    (hb : hdrAddr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64)
    (heq : ∀ c : Word, hdrAddr.toNat ≤ c.toNat → c.toNat < hdrAddr.toNat + REQ_HDR_SIZE → m1 c = m2 c) :
    readReqHdrMem m1 hdrAddr = readReqHdrMem m2 hdrAddr := by
  unfold REQ_HDR_SIZE at hb heq
  have hbyte : ∀ k : Nat, k < 16 → m1 (hdrAddr + BitVec.ofNat 64 k) = m2 (hdrAddr + BitVec.ofNat 64 k) := by
    intro k hk; apply heq
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hsub : ∀ o k : Nat, o + k < 16 →
      m1 ((hdrAddr + BitVec.ofNat 64 o) + BitVec.ofNat 64 k) =
      m2 ((hdrAddr + BitVec.ofNat 64 o) + BitVec.ofNat 64 k) := by
    intro o k hok
    have heqa : (hdrAddr + BitVec.ofNat 64 o) + BitVec.ofNat 64 k = hdrAddr + BitVec.ofNat 64 (o + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [heqa]; exact hbyte (o + k) hok
  have h0 : m1 hdrAddr = m2 hdrAddr := by simpa using hbyte 0 (by omega)
  have h4 : m1 (hdrAddr + 4#64) = m2 (hdrAddr + 4#64) := by simpa using hbyte 4 (by omega)
  have h8 : m1 (hdrAddr + 8#64) = m2 (hdrAddr + 8#64) := by simpa using hbyte 8 (by omega)
  unfold readReqHdrMem; congr 1
  · unfold readWord; rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega)]
  · unfold readWord; rw [h4, hsub 4 1 (by omega), hsub 4 2 (by omega), hsub 4 3 (by omega)]
  · congr 1; unfold readDword
    rw [h8, hsub 8 1 (by omega), hsub 8 2 (by omega), hsub 8 3 (by omega),
        hsub 8 4 (by omega), hsub 8 5 (by omega), hsub 8 6 (by omega), hsub 8 7 (by omega)]

theorem readSectorMem_congr_outside {m1 m2 : Word → BitVec 8} {base : Word}
    (hb : base.toNat + SECTOR_SIZE ≤ 2 ^ 64)
    (heq : ∀ c : Word, base.toNat ≤ c.toNat → c.toNat < base.toNat + SECTOR_SIZE → m1 c = m2 c) :
    readSectorMem m1 base = readSectorMem m2 base := by
  funext i; unfold readSectorMem; apply heq
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := i.isLt; unfold SECTOR_SIZE at *; omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := i.isLt; unfold SECTOR_SIZE at *; omega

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
    plus the live split virtqueue rings (`vringDesc`, `vringAvail`, `vringUsed`) and
    in-flight 16B `reqHdr` and 1B `status` while a request is pending. -/
def VirtioBlkSystem.deviceOwnedRegions (s : VirtioBlkSystem) : List DmaRegion :=
  let devBufs := ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Device)).map
    (fun i => (s.tokens i).region)
  match s.pendingReq with
  | none => devBufs
  | some (_, hdrAddr, stAddr) =>
    devBufs ++ [s.vringDesc, s.vringAvail, s.vringUsed,
                { base := hdrAddr, len := REQ_HDR_SIZE }, { base := stAddr, len := 1 }]

/-- Physical regions currently owned by the CPU: all `Cpu`-owned data buffers, plus
    `vringDesc` and `vringAvail` when no request is in flight. -/
def VirtioBlkSystem.cpuOwnedDataRegions (s : VirtioBlkSystem) : List DmaRegion :=
  let cpuBufs := ((List.range s.bufCount).filter (fun i => (s.tokens i).owner == DmaOwner.Cpu)).map
    (fun i => (s.tokens i).region)
  match s.pendingReq with
  | none => cpuBufs ++ [s.vringDesc, s.vringAvail]
  | some _ => cpuBufs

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

/-- Explicit negative counterexample (`vring_desc_corruption_violates_noDmaRace`):
    While ANY VirtIO request is in-flight (`s.pendingReq = some req`), a raw CPU byte
    write corrupting ANY byte inside `s.vringDesc` IMMEDIATELY violates `NoDmaRace`! -/
theorem vring_desc_corruption_violates_noDmaRace (s : VirtioBlkSystem)
    (req : Nat × Word × Word) (hpend : s.pendingReq = some req)
    (addr : Word) (hmem : s.vringDesc.containsAddr addr) (v : BitVec 8) :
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
  apply hrace _ hlog
  refine ⟨s.vringDesc, ?_, ?_⟩
  · rcases req with ⟨b, h, st⟩
    unfold VirtioBlkSystem.deviceOwnedRegions
    rw [hpend]
    exact List.mem_append_right _ (by simp)
  · refine ⟨addr, ?_, hmem⟩
    dsimp only [DmaRegion.containsAddr]
    exact ⟨Nat.le_refl _, by omega⟩

/-- Live corruption of `s.vringAvail` while a request is in-flight violates `NoDmaRace`. -/
theorem vring_avail_corruption_violates_noDmaRace (s : VirtioBlkSystem)
    (req : Nat × Word × Word) (hpend : s.pendingReq = some req)
    (addr : Word) (hmem : s.vringAvail.containsAddr addr) (v : BitVec 8) :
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
  apply hrace _ hlog
  refine ⟨s.vringAvail, ?_, ?_⟩
  · rcases req with ⟨b, h, st⟩
    unfold VirtioBlkSystem.deviceOwnedRegions
    rw [hpend]
    exact List.mem_append_right _ (by simp)
  · refine ⟨addr, ?_, hmem⟩
    dsimp only [DmaRegion.containsAddr]
    exact ⟨Nat.le_refl _, by omega⟩

/-- Live corruption of `s.vringUsed` while a request is in-flight violates `NoDmaRace`. -/
theorem vring_used_corruption_violates_noDmaRace (s : VirtioBlkSystem)
    (req : Nat × Word × Word) (hpend : s.pendingReq = some req)
    (addr : Word) (hmem : s.vringUsed.containsAddr addr) (v : BitVec 8) :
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
  apply hrace _ hlog
  refine ⟨s.vringUsed, ?_, ?_⟩
  · rcases req with ⟨b, h, st⟩
    unfold VirtioBlkSystem.deviceOwnedRegions
    rw [hpend]
    exact List.mem_append_right _ (by simp)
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
    let ramDesc := writeVirtqDescChain3Mem s.ram s.vringDesc.base d0 d1 d2
    let ramAvail := writeVirtqAvailMem ramDesc s.vringAvail.base s.avail.flags (s.avail.idx + 1#16) slot 0#16
    let sRaw := execRawSteps s
      [ .cpuWriteBytes s.vringDesc ramDesc
      , .cpuWriteBytes s.vringAvail ramAvail ]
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

/-- Exact sequence of physical bus steps issued by `virtioDeviceProcess`,
    serializing `VirtqUsed` directly into `s.ram` at `s.vringUsed.base`. -/
def virtioDeviceSteps (s : VirtioBlkSystem) (usedSlot : Nat)
    (headIdx : BitVec 16) (d0 d1 d2 : VirtqDesc) : List RawVirtioStep :=
  let reqHdr := readReqHdrMem s.ram d0.addr
  let isOut := reqHdr.reqType == VIRTIO_BLK_T_OUT
  let usedLen : BitVec 32 := if isOut then 1#32 else 513#32
  let usedElem : VirtqUsedElem := { id := BitVec.zeroExtend 32 headIdx, len := usedLen }
  let dataStep : RawVirtioStep :=
    if isOut then .devReadBytes { base := d1.addr, len := SECTOR_SIZE }
    else .devWriteSector d1.addr (s.disk reqHdr.sector)
  let ramAfterData :=
    if isOut then s.ram else writeSectorMem s.ram d1.addr (s.disk reqHdr.sector)
  let ramAfterStatus := writeByte ramAfterData d2.addr VIRTIO_BLK_S_OK
  let ramFinal := writeVirtqUsedMem ramAfterStatus s.vringUsed.base
    s.used.flags (s.used.idx + 1#16) usedSlot usedElem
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
  let sRaw := execRawSteps s (virtioDeviceSteps s usedSlot headIdx d0 d1 d2)
  let usedElem : VirtqUsedElem := { id := BitVec.zeroExtend 32 headIdx, len := usedLen }
  let used' : VirtqUsed := {
    flags := s.used.flags
    idx   := s.used.idx + 1#16
    ring  := fun k => if k = usedSlot then usedElem else s.used.ring k
  }
  { sRaw with disk := disk', used := used', pendingReq := none }

/-- VirtIO block device step: reads `headIdx` LIVE from `s.ram` at `s.vringAvail.base`,
    decodes the 3-descriptor chain `(d0, d1, d2)` LIVE from `s.ram` at `s.vringDesc.base`,
    decodes `reqHdr` LIVE from `s.ram d0.addr` (ZERO phantom ghost structs!), executes the
    512-byte sector DMA transfer through `execRawSteps`, writes `VIRTIO_BLK_S_OK` to `d2.addr`,
    serializes `used.ring[used.idx % queueSize]` and `used.idx + 1#16` directly into `s.ram`
    at `s.vringUsed.base` with `used.len = 1#32` (OUT) or `513#32` (IN). -/
def virtioDeviceProcess (s : VirtioBlkSystem) : Option VirtioBlkSystem :=
  match s.pendingReq with
  | none => none
  | some (bufId, reqHdrAddr, statusAddr) =>
    let usedSlot := ringSlot s.used.idx s.queueSize
    let headIdx := readVirtqAvailRingMem s.ram s.vringAvail.base usedSlot
    let d0 := readVirtqDescMem s.ram s.vringDesc.base headIdx.toNat
    let d1 := readVirtqDescMem s.ram s.vringDesc.base d0.next.toNat
    let d2 := readVirtqDescMem s.ram s.vringDesc.base d1.next.toNat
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
      rcases h2 with heq | heq | heq | heq | heq
      · rw [heq]; exact DmaRegion.disjoint_symm (disjoint_vring_rest hdisj (by simp) (by simp [mem_dataRegions_of_lt s hbuf]))
      · rw [heq]; exact DmaRegion.disjoint_symm (disjoint_vring_rest hdisj (by simp) (by simp [mem_dataRegions_of_lt s hbuf]))
      · rw [heq]; exact DmaRegion.disjoint_symm (disjoint_vring_rest hdisj (by simp) (by simp [mem_dataRegions_of_lt s hbuf]))
      · rw [heq]; exact disjoint_data_reqHdr hdisj hbuf hhdrMem
      · rw [heq]; exact disjoint_data_status hdisj hbuf hstMem

private theorem vring_disjoint_from_deviceOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) (hpNone : s.pendingReq = none)
    {rv : DmaRegion} (hrv : rv ∈ [s.vringDesc, s.vringAvail, s.vringUsed]) :
    ∀ r ∈ s.deviceOwnedRegions, DmaRegion.disjoint rv r := by
  intro r hr
  unfold VirtioBlkSystem.deviceOwnedRegions at hr
  rw [hpNone] at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact disjoint_vring_rest hdisj hrv (by simp [mem_dataRegions_of_lt s hjlt])

private theorem vring_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {req : Nat × Word × Word} (hpSome : s.pendingReq = some req)
    {rv : DmaRegion} (hrv : rv ∈ [s.vringDesc, s.vringAvail, s.vringUsed]) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint rv r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [hpSome] at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact disjoint_vring_rest hdisj hrv (by simp [mem_dataRegions_of_lt s hjlt])

private theorem reqHdr_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {req : Nat × Word × Word} (hpSome : s.pendingReq = some req)
    {rHdr : DmaRegion} (hmem : rHdr ∈ s.reqHdrRegions) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint rHdr r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [hpSome] at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact DmaRegion.disjoint_symm (disjoint_data_reqHdr hdisj hjlt hmem)

private theorem status_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {req : Nat × Word × Word} (hpSome : s.pendingReq = some req)
    {rSt : DmaRegion} (hmem : rSt ∈ s.statusRegions) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint rSt r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [hpSome] at hr
  rw [List.mem_map] at hr
  rcases hr with ⟨j, hjf, rfl⟩
  rw [List.mem_filter] at hjf
  have hjlt : j < s.bufCount := List.mem_range.mp hjf.1
  exact DmaRegion.disjoint_symm (disjoint_data_status hdisj hjlt hmem)

private theorem devOwned_buf_disjoint_from_cpuOwned {s : VirtioBlkSystem}
    (hdisj : DisjointDmaRegions s) {req : Nat × Word × Word} (hpSome : s.pendingReq = some req)
    {bufId : Nat}
    (hbuf : bufId < s.bufCount) (hdev : (s.tokens bufId).owner = DmaOwner.Device) :
    ∀ r ∈ s.cpuOwnedDataRegions, DmaRegion.disjoint (s.tokens bufId).region r := by
  intro r hr
  unfold VirtioBlkSystem.cpuOwnedDataRegions at hr
  rw [hpSome] at hr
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
    (hdisj : DisjointDmaRegions s) (_hpend : PendingReqValid s) (hrace : NoDmaRace s)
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
    have h_7 := (Bool.and_eq_true_iff.mp h_6).1
    have hpNone : s.pendingReq = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp h_7).2
    have hbuf : bufId < s.bufCount := of_decide_eq_true (Bool.and_eq_true_iff.mp h_6).2
    have hhdrMem : { base := hdrAddr, len := REQ_HDR_SIZE } ∈ s.reqHdrRegions :=
      mem_contains_iff.mp (Bool.and_eq_true_iff.mp h_5).2
    have hstMem : { base := stAddr, len := 1 } ∈ s.statusRegions :=
      mem_contains_iff.mp (Bool.and_eq_true_iff.mp h_4).2
    let dataFlags : BitVec 16 :=
      if (readReqHdrMem s.ram hdrAddr).reqType == VIRTIO_BLK_T_IN then
        VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE
      else
        VRING_DESC_F_NEXT
    let d0 : VirtqDesc := { addr := hdrAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 }
    let d1 : VirtqDesc := { addr := (s.tokens bufId).region.base, len := 512#32, flags := dataFlags, next := 2#16 }
    let d2 : VirtqDesc := { addr := stAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 }
    let ramDesc := writeVirtqDescChain3Mem s.ram s.vringDesc.base d0 d1 d2
    let ramAvail := writeVirtqAvailMem ramDesc s.vringAvail.base s.avail.flags (s.avail.idx + 1#16)
      (ringSlot s.avail.idx s.queueSize) 0#16
    let sRaw := execRawSteps s
      [ .cpuWriteBytes s.vringDesc ramDesc
      , .cpuWriteBytes s.vringAvail ramAvail ]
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
              if i = 0 then d0 else if i = 1 then d1 else if i = 2 then d2 else s.descs i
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
        · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_deviceOwned hdisj hpNone (by simp)⟩
        · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_deviceOwned hdisj hpNone (by simp)⟩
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

private theorem virtioDeviceSteps_noDmaRace (s : VirtioBlkSystem) (usedSlot : Nat)
    (headIdx : BitVec 16) (d0 d1 d2 : VirtqDesc)
    (bufId : Nat) (hdrAddr stAddr : Word)
    (hdisj : DisjointDmaRegions s) (hrace : NoDmaRace s)
    (hpSome : s.pendingReq = some (bufId, hdrAddr, stAddr))
    (hbuf : bufId < s.bufCount) (hdev : (s.tokens bufId).owner = DmaOwner.Device)
    (hhdrMem : { base := hdrAddr, len := REQ_HDR_SIZE } ∈ s.reqHdrRegions)
    (hstMem : { base := stAddr, len := 1 } ∈ s.statusRegions)
    (hd0Addr : d0.addr = hdrAddr)
    (hd1Addr : d1.addr = (s.tokens bufId).region.base)
    (hd2Addr : d2.addr = stAddr)
    (hlenEq : (s.tokens bufId).region.len = SECTOR_SIZE) :
    NoDmaRace (execRawSteps s (virtioDeviceSteps s usedSlot headIdx d0 d1 d2)) := by
  have hregEq : ({ base := (s.tokens bufId).region.base, len := SECTOR_SIZE } : DmaRegion) =
      (s.tokens bufId).region := by
    cases hr : (s.tokens bufId).region with
    | mk base len => rw [hr] at hlenEq; dsimp only at hlenEq; subst hlenEq; rfl
  refine execRawSteps_dev_noDmaRace s (virtioDeviceSteps s usedSlot headIdx d0 d1 d2) hrace ?_
  intro st hst
  unfold virtioDeviceSteps at hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_cpuOwned hdisj hpSome (by simp)⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_cpuOwned hdisj hpSome (by simp)⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd0Addr]; exact reqHdr_disjoint_from_cpuOwned hdisj hpSome hhdrMem⟩
  · cases hOut : ((readReqHdrMem s.ram d0.addr).reqType == VIRTIO_BLK_T_OUT) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd1Addr, hregEq]; exact devOwned_buf_disjoint_from_cpuOwned hdisj hpSome hbuf hdev⟩
    | true =>
      simp only [↓reduceIte]
      exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd1Addr, hregEq]; exact devOwned_buf_disjoint_from_cpuOwned hdisj hpSome hbuf hdev⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; rw [hd2Addr]; exact status_disjoint_from_cpuOwned hdisj hpSome hstMem⟩
  · exact ⟨rfl, by dsimp only [RawVirtioStep.region]; exact vring_disjoint_from_cpuOwned hdisj hpSome (by simp)⟩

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
@[simp] theorem virtioDeviceProcessBody_vringDesc (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).vringDesc = s.vringDesc := rfl
@[simp] theorem virtioDeviceProcessBody_vringAvail (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).vringAvail = s.vringAvail := rfl
@[simp] theorem virtioDeviceProcessBody_vringUsed (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).vringUsed = s.vringUsed := rfl
@[simp] theorem virtioDeviceProcessBody_avail (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).avail = s.avail := rfl
@[simp] theorem virtioDeviceProcessBody_tokens (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).tokens = s.tokens := rfl
@[simp] theorem virtioDeviceProcessBody_pendingReq (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).pendingReq = none := rfl
private theorem virtioDeviceProcessBody_allRegisteredRegions (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).allRegisteredRegions = s.allRegisteredRegions := rfl
private theorem virtioDeviceProcessBody_busLog (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).busLog = (execRawSteps s (virtioDeviceSteps s u h d0 d1 d2)).busLog := rfl
private theorem virtioDeviceProcessBody_ram (s : VirtioBlkSystem) (u : Nat) (h : BitVec 16) (d0 d1 d2 : VirtqDesc) :
    (virtioDeviceProcessBody s u h d0 d1 d2).ram =
      writeVirtqUsedMem
        (writeByte (if (readReqHdrMem s.ram d0.addr).reqType == VIRTIO_BLK_T_OUT then s.ram
                    else writeSectorMem s.ram d1.addr (s.disk (readReqHdrMem s.ram d0.addr).sector))
          d2.addr VIRTIO_BLK_S_OK)
        s.vringUsed.base s.used.flags (s.used.idx + 1#16) u
        { id := BitVec.zeroExtend 32 h
          len := if (readReqHdrMem s.ram d0.addr).reqType == VIRTIO_BLK_T_OUT then 1#32 else 513#32 } := by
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
    let headIdx := readVirtqAvailRingMem s.ram s.vringAvail.base usedSlot
    let d0 := readVirtqDescMem s.ram s.vringDesc.base headIdx.toNat
    let d1 := readVirtqDescMem s.ram s.vringDesc.base d0.next.toNat
    let d2 := readVirtqDescMem s.ram s.vringDesc.base d1.next.toNat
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
          (virtioDeviceSteps_noDmaRace s usedSlot headIdx d0 d1 d2 bufId hdrAddr stAddr
            hdisj hrace hp hbuf hdev hhdrMem hstMem hd0Addr hd1Addr hd2Addr hlenEq)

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

private theorem execDriverTrace_append (s : VirtioBlkSystem) (ops1 ops2 : List DriverOp) :
    execDriverTrace s (ops1 ++ ops2) =
      match execDriverTrace s ops1 with
      | none => none
      | some s1 => execDriverTrace s1 ops2 := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, execDriverTrace]
    cases execDriverOp s op with
    | none => rfl
    | some s1 => exact ih s1

private theorem virtio_no_dma_race_write_phase
    (s0 : VirtioBlkSystem)
    (version : BitVec 32) (qSize txBufId rxBufId sector : Nat)
    (hdrWriteAddr stWriteAddr : Word)
    (pattern : SectorData)
    (hver : version = VIRTIO_VERSION_V1 ∨ version = VIRTIO_VERSION_V2)
    (hqLo : 3 ≤ qSize) (hqHi : qSize ≤ MAX_QSIZE)
    (hvDesc : 16 * qSize ≤ s0.vringDesc.len)
    (hvAvail : 6 + 2 * qSize ≤ s0.vringAvail.len)
    (hvUsed : 6 + 8 * qSize ≤ s0.vringUsed.len)
    (hsec : sector < 2 ^ 64)
    (htxLt : txBufId < s0.bufCount) (hneBuf : txBufId ≠ rxBufId)
    (htxLen : (s0.tokens txBufId).region.len = SECTOR_SIZE)
    (hhdrWReg : { base := hdrWriteAddr, len := REQ_HDR_SIZE } ∈ s0.reqHdrRegions)
    (hstWReg  : { base := stWriteAddr,  len := 1 } ∈ s0.statusRegions)
    (hdisj0 : DisjointDmaRegions s0) :
    let stReady : BitVec 32 := if version == VIRTIO_VERSION_V2 then STATUS_READY_V2 else STATUS_READY_V1
    ∃ s8,
      execDriverTrace s0
        [ .init version qSize
        , .cpuWrite txBufId pattern
        , .cpuWriteReqHdr hdrWriteAddr { reqType := VIRTIO_BLK_T_OUT, sector := sector }
        , .fence txBufId
        , .submitNotify txBufId hdrWriteAddr stWriteAddr
        , .deviceProcess
        , .reclaim txBufId
        , .fence txBufId ] = some s8 ∧
      s8.disk = writeDiskSector s0.disk sector pattern ∧
      s8.version = version ∧ s8.status = stReady ∧
      s8.queueSize = qSize ∧ s8.queueReady = true ∧ s8.bufCount = s0.bufCount ∧
      s8.vringDesc = s0.vringDesc ∧ s8.vringAvail = s0.vringAvail ∧ s8.vringUsed = s0.vringUsed ∧
      s8.reqHdrRegions = s0.reqHdrRegions ∧ s8.statusRegions = s0.statusRegions ∧
      s8.avail.flags = 0#16 ∧ s8.avail.idx = 1#16 ∧
      s8.used.flags = 0#16 ∧ s8.used.idx = 1#16 ∧ s8.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s8.pendingReq = none ∧
      s8.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
  have hneSym : rxBufId ≠ txBufId := Ne.symm hneBuf
  have htxBound : (s0.tokens txBufId).region.base.toNat + SECTOR_SIZE ≤ 2 ^ 64 := by
    have := dataBuf_inBounds hdisj0 htxLt; unfold DmaRegion.inBounds at this; rw [htxLen] at this; exact this
  have hhdrWBound : hdrWriteAddr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64 :=
    reqHdr_inBounds hdisj0 hhdrWReg
  have hdisjTxHdrW : hdrWriteAddr.toNat + REQ_HDR_SIZE ≤ (s0.tokens txBufId).region.base.toNat ∨
      (s0.tokens txBufId).region.base.toNat + SECTOR_SIZE ≤ hdrWriteAddr.toNat := by
    have h := DmaRegion.disjoint_symm (disjoint_data_reqHdr hdisj0 htxLt hhdrWReg)
    unfold DmaRegion.disjoint at h; rw [htxLen] at h; exact h
  have hvDescBnd : s0.vringDesc.base.toNat + s0.vringDesc.len ≤ 2 ^ 64 := hdisj0.1
  have hvAvailBnd : s0.vringAvail.base.toNat + s0.vringAvail.len ≤ 2 ^ 64 := hdisj0.2.2.1
  have hdisjDescAvail : DmaRegion.disjoint s0.vringDesc s0.vringAvail :=
    hdisj0.2.1 s0.vringAvail (by simp)
  have hdisjDescHdrW : DmaRegion.disjoint s0.vringDesc { base := hdrWriteAddr, len := REQ_HDR_SIZE } :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [hhdrWReg])
  have hdisjAvailHdrW : DmaRegion.disjoint s0.vringAvail { base := hdrWriteAddr, len := REQ_HDR_SIZE } :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [hhdrWReg])
  have hdisjDescTx : DmaRegion.disjoint s0.vringDesc (s0.tokens txBufId).region :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [mem_dataRegions_of_lt s0 htxLt])
  have hdisjAvailTx : DmaRegion.disjoint s0.vringAvail (s0.tokens txBufId).region :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [mem_dataRegions_of_lt s0 htxLt])
  have hhdrWCont : s0.reqHdrRegions.contains { base := hdrWriteAddr, len := REQ_HDR_SIZE } = true :=
    mem_contains_iff.mpr hhdrWReg
  have hstWCont : s0.statusRegions.contains { base := stWriteAddr, len := 1 } = true :=
    mem_contains_iff.mpr hstWReg
  have hvringOk : (decide (3 ≤ qSize) && decide (qSize ≤ MAX_QSIZE) &&
      decide (16 * qSize ≤ s0.vringDesc.len) &&
      decide (6 + 2 * qSize ≤ s0.vringAvail.len) &&
      decide (6 + 8 * qSize ≤ s0.vringUsed.len)) = true := by
    simp [hqLo, hqHi, hvDesc, hvAvail, hvUsed]
  have hslot0 : ringSlot 0#16 qSize = 0 := by unfold ringSlot; simp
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
  -- Step 1: init
  have hstep1_ex : ∃ s1, execDriverOp s0 (.init version qSize) = some s1 ∧
      s1.ram = s0.ram ∧ s1.disk = s0.disk ∧ s1.version = version ∧ s1.status = stReady ∧
      s1.queueSize = qSize ∧ s1.queueReady = true ∧ s1.bufCount = s0.bufCount ∧
      s1.vringDesc = s0.vringDesc ∧ s1.vringAvail = s0.vringAvail ∧ s1.vringUsed = s0.vringUsed ∧
      s1.reqHdrRegions = s0.reqHdrRegions ∧ s1.statusRegions = s0.statusRegions ∧
      s1.avail = {} ∧ s1.used = {} ∧ s1.pendingReq = none ∧
      s1.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } ∧
      s1.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold virtioHandshakeInit; dsimp only; rw [hvringOk]
    cases hver with
    | inl h1 =>
      subst h1
      have hv12 : (VIRTIO_VERSION_V1 == VIRTIO_VERSION_V2) = false := by decide
      simp only [hv12, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp [stReady, hv12], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | inr h2 =>
      subst h2
      simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp [stReady], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hstep1, hs1ram, hs1disk, hs1ver, hs1st, hs1qs, hs1qr, hs1bc, hs1vd, hs1va, hs1vu,
          hs1hr, hs1sr, hs1av, hs1us, hs1p, hs1tx, hs1rx⟩ := hstep1_ex
  -- Step 2: cpuWrite txBufId pattern
  have hstep2_ex : ∃ s2, execDriverOp s1 (.cpuWrite txBufId pattern) = some s2 ∧
      s2.ram = writeSectorMem s0.ram (s0.tokens txBufId).region.base pattern ∧
      s2.disk = s0.disk ∧ s2.version = version ∧ s2.status = stReady ∧
      s2.queueSize = qSize ∧ s2.queueReady = true ∧ s2.bufCount = s0.bufCount ∧
      s2.vringDesc = s0.vringDesc ∧ s2.vringAvail = s0.vringAvail ∧ s2.vringUsed = s0.vringUsed ∧
      s2.reqHdrRegions = s0.reqHdrRegions ∧ s2.statusRegions = s0.statusRegions ∧
      s2.avail = {} ∧ s2.used = {} ∧ s2.pendingReq = none ∧
      s2.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } ∧
      s2.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold cpuWriteDma; dsimp only
    have hcond : (decide (txBufId < s1.bufCount) && (s1.tokens txBufId).owner == DmaOwner.Cpu &&
                  (s1.tokens txBufId).region.len == SECTOR_SIZE) = true := by
      rw [hs1bc, hs1tx, htxLen]; simp [htxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, ?_, hs1disk, hs1ver, hs1st, hs1qs, hs1qr, hs1bc, hs1vd, hs1va, hs1vu,
            hs1hr, hs1sr, hs1av, hs1us, hs1p, ?_, ?_⟩
    · simp only [execRawStep, hs1ram, hs1tx]
    · simp only [setToken, ↓reduceIte, hs1tx]
    · simp only [setToken, hneSym, ↓reduceIte, hs1rx]
  obtain ⟨s2, hstep2, hs2ram, hs2disk, hs2ver, hs2st, hs2qs, hs2qr, hs2bc, hs2vd, hs2va, hs2vu,
          hs2hr, hs2sr, hs2av, hs2us, hs2p, hs2tx, hs2rx⟩ := hstep2_ex
  -- Step 3: cpuWriteReqHdr hdrWriteAddr (OUT)
  let hdrOut : VirtioBlkReqHdr := { reqType := VIRTIO_BLK_T_OUT, sector := sector }
  have hstep3_ex : ∃ s3, execDriverOp s2 (.cpuWriteReqHdr hdrWriteAddr hdrOut) = some s3 ∧
      s3.ram = writeReqHdrMem s2.ram hdrWriteAddr hdrOut ∧
      s3.disk = s0.disk ∧ s3.version = version ∧ s3.status = stReady ∧
      s3.queueSize = qSize ∧ s3.queueReady = true ∧ s3.bufCount = s0.bufCount ∧
      s3.vringDesc = s0.vringDesc ∧ s3.vringAvail = s0.vringAvail ∧ s3.vringUsed = s0.vringUsed ∧
      s3.reqHdrRegions = s0.reqHdrRegions ∧ s3.statusRegions = s0.statusRegions ∧
      s3.avail = {} ∧ s3.used = {} ∧ s3.pendingReq = none ∧
      s3.tokens = s2.tokens := by
    dsimp only [execDriverOp]; unfold cpuWriteReqHdr
    have hcond : (s2.pendingReq.isNone &&
        s2.reqHdrRegions.contains { base := hdrWriteAddr, len := REQ_HDR_SIZE } &&
        (hdrOut.reqType == VIRTIO_BLK_T_IN || hdrOut.reqType == VIRTIO_BLK_T_OUT) &&
        decide (hdrOut.sector < 2 ^ 64)) = true := by
      rw [hs2p, hs2hr, hhdrWCont]; simp [hdrOut, hsec]
    rw [hcond]; simp only [↓reduceIte]
    exact ⟨_, rfl, rfl, hs2disk, hs2ver, hs2st, hs2qs, hs2qr, hs2bc, hs2vd, hs2va, hs2vu,
           hs2hr, hs2sr, hs2av, hs2us, hs2p, rfl⟩
  obtain ⟨s3, hstep3, hs3ram, hs3disk, hs3ver, hs3st, hs3qs, hs3qr, hs3bc, hs3vd, hs3va, hs3vu,
          hs3hr, hs3sr, hs3av, hs3us, hs3p, hs3tok⟩ := hstep3_ex
  -- Step 4: fence txBufId
  have hstep4_ex : ∃ s4, execDriverOp s3 (.fence txBufId) = some s4 ∧
      s4.ram = s3.ram ∧ s4.disk = s0.disk ∧ s4.version = version ∧ s4.status = stReady ∧
      s4.queueSize = qSize ∧ s4.queueReady = true ∧ s4.bufCount = s0.bufCount ∧
      s4.vringDesc = s0.vringDesc ∧ s4.vringAvail = s0.vringAvail ∧ s4.vringUsed = s0.vringUsed ∧
      s4.reqHdrRegions = s0.reqHdrRegions ∧ s4.statusRegions = s0.statusRegions ∧
      s4.avail = {} ∧ s4.used = {} ∧ s4.pendingReq = none ∧
      s4.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := true, submitIdx := 0#16 } ∧
      s4.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold cpuFenceDma; dsimp only
    have hcond : (decide (txBufId < s3.bufCount) && (s3.tokens txBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs3bc, hs3tok, hs2tx]; simp [htxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, hs3disk, hs3ver, hs3st, hs3qs, hs3qr, hs3bc, hs3vd, hs3va, hs3vu,
            hs3hr, hs3sr, hs3av, hs3us, hs3p, ?_, ?_⟩
    · simp only [setToken, ↓reduceIte, hs3tok, hs2tx]
    · simp only [setToken, hneSym, ↓reduceIte, hs3tok, hs2rx]
  obtain ⟨s4, hstep4, hs4ram, hs4disk, hs4ver, hs4st, hs4qs, hs4qr, hs4bc, hs4vd, hs4va, hs4vu,
          hs4hr, hs4sr, hs4av, hs4us, hs4p, hs4tx, hs4rx⟩ := hstep4_ex
  -- Step 5: submitNotify txBufId hdrWriteAddr stWriteAddr
  have hhdrOutRead : readReqHdrMem s4.ram hdrWriteAddr = hdrOut := by
    rw [hs4ram, hs3ram]
    exact readReqHdrMem_writeReqHdrMem_same s2.ram hdrWriteAddr hdrOut hhdrWBound hsec
  let d0W : VirtqDesc := { addr := hdrWriteAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 }
  let d1W : VirtqDesc := { addr := (s0.tokens txBufId).region.base, len := 512#32, flags := VRING_DESC_F_NEXT, next := 2#16 }
  let d2W : VirtqDesc := { addr := stWriteAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 }
  have hstep5_ex : ∃ s5, execDriverOp s4 (.submitNotify txBufId hdrWriteAddr stWriteAddr) = some s5 ∧
      s5.ram = writeVirtqAvailMem (writeVirtqDescChain3Mem s4.ram s0.vringDesc.base d0W d1W d2W)
                 s0.vringAvail.base 0#16 1#16 0 0#16 ∧
      s5.disk = s0.disk ∧ s5.version = version ∧ s5.status = stReady ∧
      s5.queueSize = qSize ∧ s5.queueReady = true ∧ s5.bufCount = s0.bufCount ∧
      s5.vringDesc = s0.vringDesc ∧ s5.vringAvail = s0.vringAvail ∧ s5.vringUsed = s0.vringUsed ∧
      s5.reqHdrRegions = s0.reqHdrRegions ∧ s5.statusRegions = s0.statusRegions ∧
      s5.avail.flags = 0#16 ∧ s5.avail.idx = 1#16 ∧ s5.used = {} ∧
      s5.pendingReq = some (txBufId, hdrWriteAddr, stWriteAddr) ∧
      s5.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Device, fenced := false, submitIdx := 0#16 } ∧
      s5.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold virtioSubmitQueueNotify; dsimp only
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
      by simp [hs4qr], by simp [hs4bc], by simp [hs4vd], by simp [hs4va], by simp [hs4vu],
      by simp [hs4hr], by simp [hs4sr], by simp [hs4av], by simp [hs4av], by simp [hs4us], rfl, ?_, ?_⟩
    · simp only [execRawSteps, List.foldl_cons, List.foldl_nil, stepRawRam,
                 hs4vd, hs4va, hs4av, hs4qs, hslot0, hs4tx, hhdrOutRead, hdrOut, hneqOutIn,
                 Bool.false_eq_true, ↓reduceIte]
      have h01 : (0#16 + 1#16 : BitVec 16) = 1#16 := by decide
      rw [h01]
    · simp only [setToken, ↓reduceIte, hs4tx, hs4av]
    · simp only [setToken, hneSym, ↓reduceIte, hs4rx]
  obtain ⟨s5, hstep5, hs5ram, hs5disk, hs5ver, hs5st, hs5qs, hs5qr, hs5bc, hs5vd, hs5va, hs5vu,
          hs5hr, hs5sr, hs5avFl, hs5avIdx, hs5us, hs5p, hs5tx, hs5rx⟩ := hstep5_ex
  -- Step 6: deviceProcess
  have hs5Head : readVirtqAvailRingMem s5.ram s5.vringAvail.base 0 = 0#16 := by
    rw [hs5ram, hs5va]; exact readVirtqAvailRingMem_writeVirtqAvailMem_same _ _ _ _ _ _
  have hs5DescCon : ∀ idx : Nat, idx < 3 →
      readVirtqDescMem s5.ram s5.vringDesc.base idx =
      readVirtqDescMem (writeVirtqDescChain3Mem s4.ram s0.vringDesc.base d0W d1W d2W) s0.vringDesc.base idx := by
    intro idx hidx
    rw [hs5ram, hs5vd]
    apply readVirtqDescMem_congr_region (by omega)
    intro c hc1 hc2
    apply writeVirtqAvailMem_byte_outside _ _ c _ _ 0 _ s0.vringAvail.len (by omega) hvAvailBnd
    unfold DmaRegion.disjoint at hdisjDescAvail; omega
  have hs5Chain := readVirtqDescMem_chain3 s4.ram s0.vringDesc.base d0W d1W d2W (by omega)
  have hs5d0 : readVirtqDescMem s5.ram s5.vringDesc.base 0 = d0W := (hs5DescCon 0 (by omega)).trans hs5Chain.1
  have hs5d1 : readVirtqDescMem s5.ram s5.vringDesc.base 1 = d1W := (hs5DescCon 1 (by omega)).trans hs5Chain.2.1
  have hs5d2 : readVirtqDescMem s5.ram s5.vringDesc.base 2 = d2W := (hs5DescCon 2 (by omega)).trans hs5Chain.2.2
  have hs5HdrOut : readReqHdrMem s5.ram hdrWriteAddr = hdrOut := by
    rw [hs5ram]
    have h1 : readReqHdrMem
        (writeVirtqAvailMem (writeVirtqDescChain3Mem s4.ram s0.vringDesc.base d0W d1W d2W)
          s0.vringAvail.base 0#16 1#16 0 0#16) hdrWriteAddr =
        readReqHdrMem s4.ram hdrWriteAddr := by
      apply readReqHdrMem_congr_outside hhdrWBound
      intro c hc1 hc2
      rw [writeVirtqAvailMem_byte_outside _ _ c _ _ 0 _ s0.vringAvail.len (by omega) hvAvailBnd
            (by unfold DmaRegion.disjoint at hdisjAvailHdrW; dsimp only at hdisjAvailHdrW; omega)]
      exact writeVirtqDescChain3Mem_byte_outside _ _ c _ _ _ s0.vringDesc.len (by omega) hvDescBnd
            (by unfold DmaRegion.disjoint at hdisjDescHdrW; dsimp only at hdisjDescHdrW; omega)
    exact h1.trans hhdrOutRead
  have hreadPat5 : readSectorMem s5.ram (s0.tokens txBufId).region.base = pattern := by
    rw [hs5ram]
    have h1 : readSectorMem
        (writeVirtqAvailMem (writeVirtqDescChain3Mem s4.ram s0.vringDesc.base d0W d1W d2W)
          s0.vringAvail.base 0#16 1#16 0 0#16) (s0.tokens txBufId).region.base =
        readSectorMem s4.ram (s0.tokens txBufId).region.base := by
      apply readSectorMem_congr_outside htxBound
      intro c hc1 hc2
      rw [writeVirtqAvailMem_byte_outside _ _ c _ _ 0 _ s0.vringAvail.len (by omega) hvAvailBnd
            (by unfold DmaRegion.disjoint at hdisjAvailTx; rw [htxLen] at hdisjAvailTx; omega)]
      exact writeVirtqDescChain3Mem_byte_outside _ _ c _ _ _ s0.vringDesc.len (by omega) hvDescBnd
            (by unfold DmaRegion.disjoint at hdisjDescTx; rw [htxLen] at hdisjDescTx; omega)
    rw [h1, hs4ram, hs3ram]
    rw [readSectorMem_writeReqHdrMem_disjoint s2.ram _ _ _ htxBound hhdrWBound hdisjTxHdrW]
    rw [hs2ram]
    exact readSectorMem_writeSectorMem_same s0.ram (s0.tokens txBufId).region.base pattern
  have hstep6_ex : ∃ s6, execDriverOp s5 .deviceProcess = some s6 ∧
      s6.disk = writeDiskSector s0.disk sector pattern ∧
      s6.version = version ∧ s6.status = stReady ∧
      s6.queueSize = qSize ∧ s6.queueReady = true ∧ s6.bufCount = s0.bufCount ∧
      s6.vringDesc = s0.vringDesc ∧ s6.vringAvail = s0.vringAvail ∧ s6.vringUsed = s0.vringUsed ∧
      s6.reqHdrRegions = s0.reqHdrRegions ∧ s6.statusRegions = s0.statusRegions ∧
      s6.avail.flags = 0#16 ∧ s6.avail.idx = 1#16 ∧
      s6.used.flags = 0#16 ∧ s6.used.idx = 1#16 ∧
      s6.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s6.pendingReq = none ∧
      s6.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Device, fenced := false, submitIdx := 0#16 } ∧
      s6.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold virtioDeviceProcess; rw [hs5p]; dsimp only
    have hused0 : ringSlot s5.used.idx s5.queueSize = 0 := by rw [hs5us, hs5qs]; exact hslot0
    have hhead : readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize) = 0#16 := by
      rw [hused0]; exact hs5Head
    have husedNeAv : (s5.used.idx != s5.avail.idx) = true := by rw [hs5us, hs5avIdx]; decide
    have hd0Eq : readVirtqDescMem s5.ram s5.vringDesc.base
        (readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize)).toNat = d0W := by
      rw [hhead]; exact hs5d0
    have hd1Eq : readVirtqDescMem s5.ram s5.vringDesc.base
        (readVirtqDescMem s5.ram s5.vringDesc.base
          (readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat = d1W := by
      rw [hd0Eq]; exact hs5d1
    have hd2Eq : readVirtqDescMem s5.ram s5.vringDesc.base
        (readVirtqDescMem s5.ram s5.vringDesc.base
          (readVirtqDescMem s5.ram s5.vringDesc.base
            (readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat).next.toNat = d2W := by
      rw [hd1Eq]; exact hs5d2
    have hcond : virtioDeviceProcessCond s5 txBufId hdrWriteAddr stWriteAddr
        (readVirtqDescMem s5.ram s5.vringDesc.base
          (readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize)).toNat)
        (readVirtqDescMem s5.ram s5.vringDesc.base
          (readVirtqDescMem s5.ram s5.vringDesc.base
            (readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat)
        (readVirtqDescMem s5.ram s5.vringDesc.base
          (readVirtqDescMem s5.ram s5.vringDesc.base
            (readVirtqDescMem s5.ram s5.vringDesc.base
              (readVirtqAvailRingMem s5.ram s5.vringAvail.base (ringSlot s5.used.idx s5.queueSize)).toNat).next.toNat).next.toNat) = true := by
      unfold virtioDeviceProcessCond; dsimp only
      rw [hd2Eq, hd1Eq, hd0Eq, hs5bc, hs5qs, hs5tx, htxLen, husedNeAv]
      simp only [d0W, d1W, d2W, hs5HdrOut, hdrOut, htxLt, hqLo, decide_true, beq_self_eq_true, Bool.and_self, Bool.or_true]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, ?_, by simp [hs5ver], by simp [hs5st], by simp [hs5qs], by simp [hs5qr],
            by simp [hs5bc], by simp [hs5vd], by simp [hs5va], by simp [hs5vu],
            by simp [hs5hr], by simp [hs5sr], by simp [hs5avFl], by simp [hs5avIdx],
            by unfold virtioDeviceProcessBody; simp [hs5us],
            by unfold virtioDeviceProcessBody; simp [hs5us],
            ?_, rfl, by simp [hs5tx], by simp [hs5rx]⟩
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd1Eq, hd0Eq]; dsimp only [d0W, d1W]
      rw [hs5HdrOut, hs5disk, hreadPat5]; simp [hdrOut]
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd0Eq, hhead, hused0]; dsimp only [d0W]
      simp only [↓reduceIte, hs5HdrOut, hdrOut, beq_self_eq_true]; rfl
  obtain ⟨s6, hstep6, hs6disk, hs6ver, hs6st, hs6qs, hs6qr, hs6bc, hs6vd, hs6va, hs6vu,
          hs6hr, hs6sr, hs6avFl, hs6avIdx, hs6usFl, hs6usIdx, hs6usR0, hs6p, hs6tx, hs6rx⟩ := hstep6_ex
  -- Step 7: reclaim txBufId
  have hstep7_ex : ∃ s7, execDriverOp s6 (.reclaim txBufId) = some s7 ∧
      s7.disk = writeDiskSector s0.disk sector pattern ∧
      s7.version = version ∧ s7.status = stReady ∧
      s7.queueSize = qSize ∧ s7.queueReady = true ∧ s7.bufCount = s0.bufCount ∧
      s7.vringDesc = s0.vringDesc ∧ s7.vringAvail = s0.vringAvail ∧ s7.vringUsed = s0.vringUsed ∧
      s7.reqHdrRegions = s0.reqHdrRegions ∧ s7.statusRegions = s0.statusRegions ∧
      s7.avail.flags = 0#16 ∧ s7.avail.idx = 1#16 ∧
      s7.used.flags = 0#16 ∧ s7.used.idx = 1#16 ∧ s7.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s7.pendingReq = none ∧
      s7.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } ∧
      s7.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold virtioReclaimCompleted; dsimp only
    have hcond : (decide (txBufId < s6.bufCount) && (s6.tokens txBufId).owner == DmaOwner.Device &&
        s6.pendingReq.isNone &&
        decide (0 < (s6.used.idx - (s6.tokens txBufId).submitIdx).toNat) &&
        decide ((s6.used.idx - (s6.tokens txBufId).submitIdx).toNat ≤ s6.queueSize)) = true := by
      rw [hs6bc, hs6tx, hs6p, hs6usIdx, hs6qs]
      have hdelta : (1#16 - 0#16 : BitVec 16).toNat = 1 := by decide
      rw [hdelta]; simp [htxLt, show 1 ≤ qSize by omega]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs6disk, hs6ver, hs6st, hs6qs, hs6qr, hs6bc, hs6vd, hs6va, hs6vu,
      hs6hr, hs6sr, hs6avFl, hs6avIdx, hs6usFl, hs6usIdx, hs6usR0, hs6p, ?_, ?_⟩
    · simp only [setToken, ↓reduceIte, hs6tx]
    · simp only [setToken, hneSym, ↓reduceIte, hs6rx]
  obtain ⟨s7, hstep7, hs7disk, hs7ver, hs7st, hs7qs, hs7qr, hs7bc, hs7vd, hs7va, hs7vu,
          hs7hr, hs7sr, hs7avFl, hs7avIdx, hs7usFl, hs7usIdx, hs7usR0, hs7p, hs7tx, hs7rx⟩ := hstep7_ex
  -- Step 8: fence txBufId
  have hstep8_ex : ∃ s8, execDriverOp s7 (.fence txBufId) = some s8 ∧
      s8.disk = writeDiskSector s0.disk sector pattern ∧
      s8.version = version ∧ s8.status = stReady ∧
      s8.queueSize = qSize ∧ s8.queueReady = true ∧ s8.bufCount = s0.bufCount ∧
      s8.vringDesc = s0.vringDesc ∧ s8.vringAvail = s0.vringAvail ∧ s8.vringUsed = s0.vringUsed ∧
      s8.reqHdrRegions = s0.reqHdrRegions ∧ s8.statusRegions = s0.statusRegions ∧
      s8.avail.flags = 0#16 ∧ s8.avail.idx = 1#16 ∧
      s8.used.flags = 0#16 ∧ s8.used.idx = 1#16 ∧ s8.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s8.pendingReq = none ∧
      s8.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]; unfold cpuFenceDma; dsimp only
    have hcond : (decide (txBufId < s7.bufCount) && (s7.tokens txBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs7bc, hs7tx]; simp [htxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs7disk, hs7ver, hs7st, hs7qs, hs7qr, hs7bc, hs7vd, hs7va, hs7vu,
      hs7hr, hs7sr, hs7avFl, hs7avIdx, hs7usFl, hs7usIdx, hs7usR0, hs7p, ?_⟩
    simp only [setToken, hneSym, ↓reduceIte, hs7rx]
  obtain ⟨s8, hstep8, hs8disk, hs8ver, hs8st, hs8qs, hs8qr, hs8bc, hs8vd, hs8va, hs8vu,
          hs8hr, hs8sr, hs8avFl, hs8avIdx, hs8usFl, hs8usIdx, hs8usR0, hs8p, hs8rx⟩ := hstep8_ex
  refine ⟨s8, ?_, hs8disk, hs8ver, hs8st, hs8qs, hs8qr, hs8bc, hs8vd, hs8va, hs8vu,
          hs8hr, hs8sr, hs8avFl, hs8avIdx, hs8usFl, hs8usIdx, hs8usR0, hs8p, hs8rx⟩
  unfold execDriverTrace; rw [hstep1]; dsimp only
  unfold execDriverTrace; rw [hstep2]; dsimp only
  unfold execDriverTrace; rw [hstep3]; dsimp only
  unfold execDriverTrace; rw [hstep4]; dsimp only
  unfold execDriverTrace; rw [hstep5]; dsimp only
  unfold execDriverTrace; rw [hstep6]; dsimp only
  unfold execDriverTrace; rw [hstep7]; dsimp only
  unfold execDriverTrace; rw [hstep8]; rfl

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
  have hrxBound : (s0.tokens rxBufId).region.base.toNat + SECTOR_SIZE ≤ 2 ^ 64 := by
    have := dataBuf_inBounds hdisj0 hrxLt; unfold DmaRegion.inBounds at this; rw [hrxLen] at this; exact this
  have hhdrRBound : hdrReadAddr.toNat + REQ_HDR_SIZE ≤ 2 ^ 64 :=
    reqHdr_inBounds hdisj0 hhdrRReg
  have hdisjRxStR : stReadAddr.toNat < (s0.tokens rxBufId).region.base.toNat ∨
      (s0.tokens rxBufId).region.base.toNat + SECTOR_SIZE ≤ stReadAddr.toNat := by
    have h := disjoint_data_status hdisj0 hrxLt hstRReg
    unfold DmaRegion.disjoint at h; dsimp only at h; rw [hrxLen] at h
    cases h with
    | inl hle => exact Or.inr hle
    | inr hle => exact Or.inl (by omega)
  have hvDescBnd : s0.vringDesc.base.toNat + s0.vringDesc.len ≤ 2 ^ 64 := hdisj0.1
  have hvAvailBnd : s0.vringAvail.base.toNat + s0.vringAvail.len ≤ 2 ^ 64 := hdisj0.2.2.1
  have hvUsedBnd : s0.vringUsed.base.toNat + s0.vringUsed.len ≤ 2 ^ 64 := hdisj0.2.2.2.2.1
  have hdisjDescAvail : DmaRegion.disjoint s0.vringDesc s0.vringAvail :=
    hdisj0.2.1 s0.vringAvail (by simp)
  have hdisjDescHdrR : DmaRegion.disjoint s0.vringDesc { base := hdrReadAddr, len := REQ_HDR_SIZE } :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [hhdrRReg])
  have hdisjAvailHdrR : DmaRegion.disjoint s0.vringAvail { base := hdrReadAddr, len := REQ_HDR_SIZE } :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [hhdrRReg])
  have hdisjUsedRx : DmaRegion.disjoint s0.vringUsed (s0.tokens rxBufId).region :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [mem_dataRegions_of_lt s0 hrxLt])
  have hdisjUsedStR : DmaRegion.disjoint s0.vringUsed { base := stReadAddr, len := 1 } :=
    disjoint_vring_rest hdisj0 (by simp) (by simp [hstRReg])
  have hhdrRCont : s0.reqHdrRegions.contains { base := hdrReadAddr, len := REQ_HDR_SIZE } = true :=
    mem_contains_iff.mpr hhdrRReg
  have hstRCont : s0.statusRegions.contains { base := stReadAddr, len := 1 } = true :=
    mem_contains_iff.mpr hstRReg
  have hslot0 : ringSlot 0#16 qSize = 0 := by unfold ringSlot; simp
  have hslot1 : ringSlot 1#16 qSize = 1 := by
    unfold ringSlot; change 1 % qSize = 1; exact Nat.mod_eq_of_lt (by omega)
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
  obtain ⟨s8, htraceW, hs8disk, hs8ver, hs8st, hs8qs, hs8qr, hs8bc, hs8vd, hs8va, hs8vu,
          hs8hr, hs8sr, hs8avFl, hs8avIdx, hs8usFl, hs8usIdx, hs8usR0, hs8p, hs8rx⟩ :=
    virtio_no_dma_race_write_phase s0 version qSize txBufId rxBufId sector
      hdrWriteAddr stWriteAddr pattern hver hqLo hqHi hvDesc hvAvail hvUsed hsec
      htxLt hneBuf htxLen hhdrWReg hstWReg hdisj0
  -- Step 9: cpuWrite rxBufId zeroSector (explicitly zero DMA_RX_BUF!)
  have hstep9_ex : ∃ s9, execDriverOp s8 (.cpuWrite rxBufId zeroSector) = some s9 ∧
      s9.disk = writeDiskSector s0.disk sector pattern ∧
      s9.version = version ∧ s9.status = stReady ∧
      s9.queueSize = qSize ∧ s9.queueReady = true ∧ s9.bufCount = s0.bufCount ∧
      s9.vringDesc = s0.vringDesc ∧ s9.vringAvail = s0.vringAvail ∧ s9.vringUsed = s0.vringUsed ∧
      s9.reqHdrRegions = s0.reqHdrRegions ∧ s9.statusRegions = s0.statusRegions ∧
      s9.avail.flags = 0#16 ∧ s9.avail.idx = 1#16 ∧
      s9.used.flags = 0#16 ∧ s9.used.idx = 1#16 ∧ s9.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s9.pendingReq = none ∧
      s9.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuWriteDma; dsimp only
    have hcond : (decide (rxBufId < s8.bufCount) && (s8.tokens rxBufId).owner == DmaOwner.Cpu &&
                  (s8.tokens rxBufId).region.len == SECTOR_SIZE) = true := by
      rw [hs8bc, hs8rx, hrxLen]; simp [hrxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, hs8disk, hs8ver, hs8st, hs8qs, hs8qr, hs8bc, hs8vd, hs8va, hs8vu,
      hs8hr, hs8sr, hs8avFl, hs8avIdx, hs8usFl, hs8usIdx, hs8usR0, hs8p, ?_⟩
    simp only [setToken, ↓reduceIte, hs8rx]
  obtain ⟨s9, hstep9, hs9disk, hs9ver, hs9st, hs9qs, hs9qr, hs9bc, hs9vd, hs9va, hs9vu,
          hs9hr, hs9sr, hs9avFl, hs9avIdx, hs9usFl, hs9usIdx, hs9usR0, hs9p, hs9rx⟩ := hstep9_ex
  -- Step 10: cpuWriteReqHdr hdrReadAddr (IN)
  let hdrIn : VirtioBlkReqHdr := { reqType := VIRTIO_BLK_T_IN, sector := sector }
  have hstep10_ex : ∃ s10, execDriverOp s9 (.cpuWriteReqHdr hdrReadAddr hdrIn) = some s10 ∧
      s10.ram = writeReqHdrMem s9.ram hdrReadAddr hdrIn ∧
      s10.disk = writeDiskSector s0.disk sector pattern ∧
      s10.version = version ∧ s10.status = stReady ∧
      s10.queueSize = qSize ∧ s10.queueReady = true ∧ s10.bufCount = s0.bufCount ∧
      s10.vringDesc = s0.vringDesc ∧ s10.vringAvail = s0.vringAvail ∧ s10.vringUsed = s0.vringUsed ∧
      s10.reqHdrRegions = s0.reqHdrRegions ∧ s10.statusRegions = s0.statusRegions ∧
      s10.avail.flags = 0#16 ∧ s10.avail.idx = 1#16 ∧
      s10.used.flags = 0#16 ∧ s10.used.idx = 1#16 ∧ s10.used.ring 0 = { id := 0#32, len := 1#32 } ∧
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
    exact ⟨_, rfl, rfl, hs9disk, hs9ver, hs9st, hs9qs, hs9qr, hs9bc, hs9vd, hs9va, hs9vu,
      hs9hr, hs9sr, hs9avFl, hs9avIdx, hs9usFl, hs9usIdx, hs9usR0, hs9p, hs9rx⟩
  obtain ⟨s10, hstep10, hs10ram, hs10disk, hs10ver, hs10st, hs10qs, hs10qr, hs10bc, hs10vd, hs10va, hs10vu,
          hs10hr, hs10sr, hs10avFl, hs10avIdx, hs10usFl, hs10usIdx, hs10usR0, hs10p, hs10rx⟩ := hstep10_ex
  -- Step 11: fence rxBufId (pre-DMA FENCE!)
  have hstep11_ex : ∃ s11, execDriverOp s10 (.fence rxBufId) = some s11 ∧
      s11.ram = s10.ram ∧
      s11.disk = writeDiskSector s0.disk sector pattern ∧
      s11.version = version ∧ s11.status = stReady ∧
      s11.queueSize = qSize ∧ s11.queueReady = true ∧ s11.bufCount = s0.bufCount ∧
      s11.vringDesc = s0.vringDesc ∧ s11.vringAvail = s0.vringAvail ∧ s11.vringUsed = s0.vringUsed ∧
      s11.reqHdrRegions = s0.reqHdrRegions ∧ s11.statusRegions = s0.statusRegions ∧
      s11.avail.flags = 0#16 ∧ s11.avail.idx = 1#16 ∧
      s11.used.flags = 0#16 ∧ s11.used.idx = 1#16 ∧ s11.used.ring 0 = { id := 0#32, len := 1#32 } ∧
      s11.pendingReq = none ∧
      s11.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := true, submitIdx := 0#16 } := by
    dsimp only [execDriverOp]
    unfold cpuFenceDma; dsimp only
    have hcond : (decide (rxBufId < s10.bufCount) && (s10.tokens rxBufId).owner == DmaOwner.Cpu) = true := by
      rw [hs10bc, hs10rx]; simp [hrxLt]
    rw [hcond]; simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, hs10disk, hs10ver, hs10st, hs10qs, hs10qr, hs10bc, hs10vd, hs10va, hs10vu,
      hs10hr, hs10sr, hs10avFl, hs10avIdx, hs10usFl, hs10usIdx, hs10usR0, hs10p, ?_⟩
    simp only [setToken, ↓reduceIte, hs10rx]
  obtain ⟨s11, hstep11, hs11ram, hs11disk, hs11ver, hs11st, hs11qs, hs11qr, hs11bc, hs11vd, hs11va, hs11vu,
          hs11hr, hs11sr, hs11avFl, hs11avIdx, hs11usFl, hs11usIdx, hs11usR0, hs11p, hs11rx⟩ := hstep11_ex
  -- Step 12: submitNotify rxBufId hdrReadAddr stReadAddr (writes vringDesc + vringAvail to RAM!)
  have hhdrInRead : readReqHdrMem s11.ram hdrReadAddr = hdrIn := by
    rw [hs11ram, hs10ram]
    exact readReqHdrMem_writeReqHdrMem_same s9.ram hdrReadAddr hdrIn hhdrRBound hsec
  let d0R : VirtqDesc := { addr := hdrReadAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 }
  let d1R : VirtqDesc := { addr := (s0.tokens rxBufId).region.base, len := 512#32,
                           flags := VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE, next := 2#16 }
  let d2R : VirtqDesc := { addr := stReadAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 }
  have hstep12_ex : ∃ s12, execDriverOp s11 (.submitNotify rxBufId hdrReadAddr stReadAddr) = some s12 ∧
      s12.ram = writeVirtqAvailMem (writeVirtqDescChain3Mem s11.ram s0.vringDesc.base d0R d1R d2R)
                  s0.vringAvail.base 0#16 2#16 1 0#16 ∧
      s12.disk = writeDiskSector s0.disk sector pattern ∧
      s12.queueSize = qSize ∧ s12.bufCount = s0.bufCount ∧
      s12.vringDesc = s0.vringDesc ∧ s12.vringAvail = s0.vringAvail ∧ s12.vringUsed = s0.vringUsed ∧
      s12.avail.idx = 2#16 ∧
      s12.used.flags = 0#16 ∧ s12.used.idx = 1#16 ∧ s12.used.ring 0 = { id := 0#32, len := 1#32 } ∧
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
    refine ⟨_, rfl, ?_, by simp [hs11disk], by simp [hs11qs], by simp [hs11bc],
      by simp [hs11vd], by simp [hs11va], by simp [hs11vu],
      by rw [hs11avIdx]; rfl, by simp [hs11usFl], by simp [hs11usIdx], by simp [hs11usR0], rfl, ?_⟩
    · simp only [execRawSteps, List.foldl_cons, List.foldl_nil, stepRawRam,
                 hs11vd, hs11va, hs11avFl, hs11avIdx, hs11qs, hslot1, hs11rx, hhdrInRead, hdrIn,
                 beq_self_eq_true, ↓reduceIte]
      have h12 : (1#16 + 1#16 : BitVec 16) = 2#16 := by decide
      rw [h12]
    · simp only [setToken, ↓reduceIte, hs11rx, hs11avIdx]
  obtain ⟨s12, hstep12, hs12ram, hs12disk, hs12qs, hs12bc, hs12vd, hs12va, hs12vu,
          hs12avIdx, hs12usFl, hs12usIdx, hs12usR0, hs12p, hs12rx⟩ := hstep12_ex
  -- Step 13: deviceProcess (reads vringAvail, vringDesc, hdrIn LIVE from RAM, DMAs pattern -> rxBufId, writes vringUsed!)
  have hs12Head : readVirtqAvailRingMem s12.ram s12.vringAvail.base 1 = 0#16 := by
    rw [hs12ram, hs12va]
    exact readVirtqAvailRingMem_writeVirtqAvailMem_same _ _ _ _ _ _
  have hs12DescCon : ∀ idx : Nat, idx < 3 →
      readVirtqDescMem s12.ram s12.vringDesc.base idx =
      readVirtqDescMem (writeVirtqDescChain3Mem s11.ram s0.vringDesc.base d0R d1R d2R) s0.vringDesc.base idx := by
    intro idx hidx
    rw [hs12ram, hs12vd]
    apply readVirtqDescMem_congr_region (by omega)
    intro c hc1 hc2
    apply writeVirtqAvailMem_byte_outside _ _ c _ _ 1 _ s0.vringAvail.len (by omega) hvAvailBnd
    unfold DmaRegion.disjoint at hdisjDescAvail; omega
  have hs12Chain := readVirtqDescMem_chain3 s11.ram s0.vringDesc.base d0R d1R d2R (by omega)
  have hs12d0 : readVirtqDescMem s12.ram s12.vringDesc.base 0 = d0R := (hs12DescCon 0 (by omega)).trans hs12Chain.1
  have hs12d1 : readVirtqDescMem s12.ram s12.vringDesc.base 1 = d1R := (hs12DescCon 1 (by omega)).trans hs12Chain.2.1
  have hs12d2 : readVirtqDescMem s12.ram s12.vringDesc.base 2 = d2R := (hs12DescCon 2 (by omega)).trans hs12Chain.2.2
  have hs12HdrIn : readReqHdrMem s12.ram hdrReadAddr = hdrIn := by
    rw [hs12ram]
    have h1 : readReqHdrMem
        (writeVirtqAvailMem (writeVirtqDescChain3Mem s11.ram s0.vringDesc.base d0R d1R d2R)
          s0.vringAvail.base 0#16 2#16 1 0#16) hdrReadAddr =
        readReqHdrMem s11.ram hdrReadAddr := by
      apply readReqHdrMem_congr_outside hhdrRBound
      intro c hc1 hc2
      rw [writeVirtqAvailMem_byte_outside _ _ c _ _ 1 _ s0.vringAvail.len (by omega) hvAvailBnd
            (by unfold DmaRegion.disjoint at hdisjAvailHdrR; dsimp only at hdisjAvailHdrR; omega)]
      exact writeVirtqDescChain3Mem_byte_outside _ _ c _ _ _ s0.vringDesc.len (by omega) hvDescBnd
            (by unfold DmaRegion.disjoint at hdisjDescHdrR; dsimp only at hdisjDescHdrR; omega)
    exact h1.trans hhdrInRead
  have hstep13_ex : ∃ s13, execDriverOp s12 .deviceProcess = some s13 ∧
      s13.ram = writeVirtqUsedMem
                  (writeByte (writeSectorMem s12.ram (s0.tokens rxBufId).region.base pattern)
                    stReadAddr VIRTIO_BLK_S_OK)
                  s0.vringUsed.base 0#16 2#16 1 { id := 0#32, len := 513#32 } ∧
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
    have hhead : readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize) = 0#16 := by
      rw [hused1]; exact hs12Head
    have husedNeAv : (s12.used.idx != s12.avail.idx) = true := by rw [hs12usIdx, hs12avIdx]; decide
    have hd0Eq : readVirtqDescMem s12.ram s12.vringDesc.base
        (readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize)).toNat = d0R := by
      rw [hhead]; exact hs12d0
    have hd1Eq : readVirtqDescMem s12.ram s12.vringDesc.base
        (readVirtqDescMem s12.ram s12.vringDesc.base
          (readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat = d1R := by
      rw [hd0Eq]; exact hs12d1
    have hd2Eq : readVirtqDescMem s12.ram s12.vringDesc.base
        (readVirtqDescMem s12.ram s12.vringDesc.base
          (readVirtqDescMem s12.ram s12.vringDesc.base
            (readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat).next.toNat = d2R := by
      rw [hd1Eq]; exact hs12d2
    have hcond : virtioDeviceProcessCond s12 rxBufId hdrReadAddr stReadAddr
        (readVirtqDescMem s12.ram s12.vringDesc.base
          (readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize)).toNat)
        (readVirtqDescMem s12.ram s12.vringDesc.base
          (readVirtqDescMem s12.ram s12.vringDesc.base
            (readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat)
        (readVirtqDescMem s12.ram s12.vringDesc.base
          (readVirtqDescMem s12.ram s12.vringDesc.base
            (readVirtqDescMem s12.ram s12.vringDesc.base
              (readVirtqAvailRingMem s12.ram s12.vringAvail.base (ringSlot s12.used.idx s12.queueSize)).toNat).next.toNat).next.toNat) = true := by
      unfold virtioDeviceProcessCond; dsimp only
      rw [hd2Eq, hd1Eq, hd0Eq, hs12bc, hs12qs, hs12rx, hrxLen, husedNeAv]
      simp only [d0R, d1R, d2R, hs12HdrIn, hdrIn, hrxLt, hqLo, decide_true, beq_self_eq_true, Bool.and_self, Bool.true_or]
    rw [hcond]; simp only [↓reduceIte]
    have hneqInOut : (VIRTIO_BLK_T_IN == VIRTIO_BLK_T_OUT) = false := by decide
    have hsecPat : s12.disk sector = pattern := by rw [hs12disk]; simp [writeDiskSector]
    refine ⟨_, rfl, ?_, ?_, by simp [hs12qs], by simp [hs12bc], ?_, ?_, ?_, rfl, by simp [hs12rx]⟩
    · rw [virtioDeviceProcessBody_ram, hd2Eq, hd1Eq, hd0Eq, hhead, hused1, hs12vu, hs12usFl, hs12usIdx]
      dsimp only [d0R, d1R, d2R]
      rw [hs12HdrIn]
      simp only [hdrIn, hneqInOut, Bool.false_eq_true, ↓reduceIte, hsecPat]
      have h12 : (1#16 + 1#16 : BitVec 16) = 2#16 := by decide
      have h0ext : BitVec.zeroExtend 32 0#16 = 0#32 := by decide
      rw [h12, h0ext]
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd0Eq]; dsimp only [d0R]
      rw [hs12HdrIn, hs12disk]
      simp only [hdrIn, hneqInOut, Bool.false_eq_true, ↓reduceIte]
    · unfold virtioDeviceProcessBody; dsimp only; rw [hs12usIdx]; rfl
    · unfold virtioDeviceProcessBody; dsimp only
      simp only [hused1, hne01, ↓reduceIte, hs12usR0]
    · unfold virtioDeviceProcessBody; dsimp only
      rw [hd0Eq, hhead, hused1]; dsimp only [d0R]
      simp only [↓reduceIte, hs12HdrIn, hdrIn, hneqInOut, Bool.false_eq_true]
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
    have hsplit : verifiedWriteReadOps version qSize txBufId rxBufId sector
        hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr pattern =
      [ .init version qSize
      , .cpuWrite txBufId pattern
      , .cpuWriteReqHdr hdrWriteAddr { reqType := VIRTIO_BLK_T_OUT, sector := sector }
      , .fence txBufId
      , .submitNotify txBufId hdrWriteAddr stWriteAddr
      , .deviceProcess
      , .reclaim txBufId
      , .fence txBufId ] ++
      [ .cpuWrite rxBufId zeroSector
      , .cpuWriteReqHdr hdrReadAddr { reqType := VIRTIO_BLK_T_IN, sector := sector }
      , .fence rxBufId
      , .submitNotify rxBufId hdrReadAddr stReadAddr
      , .deviceProcess
      , .reclaim rxBufId
      , .fence rxBufId ] := rfl
    rw [hsplit, execDriverTrace_append, htraceW]; dsimp only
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
      have hskip : readSectorMem
          (writeVirtqUsedMem
            (writeByte (writeSectorMem s12.ram (s0.tokens rxBufId).region.base pattern)
              stReadAddr VIRTIO_BLK_S_OK)
            s0.vringUsed.base 0#16 2#16 1 { id := 0#32, len := 513#32 })
          (s0.tokens rxBufId).region.base =
          readSectorMem
            (writeByte (writeSectorMem s12.ram (s0.tokens rxBufId).region.base pattern)
              stReadAddr VIRTIO_BLK_S_OK)
            (s0.tokens rxBufId).region.base := by
        apply readSectorMem_congr_outside hrxBound
        intro c hc1 hc2
        exact writeVirtqUsedMem_byte_outside _ _ c _ _ 1 _ s0.vringUsed.len (by omega) hvUsedBnd
          (by unfold DmaRegion.disjoint at hdisjUsedRx; rw [hrxLen] at hdisjUsedRx; omega)
      rw [hskip]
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
  · rw [hsFram, hs13ram]
    rw [writeVirtqUsedMem_byte_outside _ _ stReadAddr _ _ 1 _ s0.vringUsed.len (by omega) hvUsedBnd
          (by unfold DmaRegion.disjoint at hdisjUsedStR; dsimp only at hdisjUsedStR; omega)]
    simp [writeByte]
  · rw [hslot0, hsFusR0]
  · rw [hslot1, hsFusR1]

/-! ## VirtIO-MMIO v1/v2 Hardware Register File for Unified `Rv64Priv.stepPriv` Dispatch -/

/-- Polymorphic byte/word/dword RAM interface so `VirtioMmioDevice` can DMA directly against
    either functional RAM (`Word → BitVec 8`) or a fast balanced RAM trie in `Rv64Priv.stepPriv`. -/
structure VirtioRamOps (M : Type) where
  readByte   : M → Word → BitVec 8
  writeByte  : M → Word → BitVec 8 → M
  readHalf   : M → Word → BitVec 16
  writeHalf  : M → Word → BitVec 16 → M
  readWord   : M → Word → BitVec 32
  writeWord  : M → Word → BitVec 32 → M
  readDword  : M → Word → Word
  writeDword : M → Word → Word → M

/-- Align `n` upward to a positive multiple `align` (used for VirtIO-MMIO v1 legacy `used` ring). -/
def alignUpNat (n align : Nat) : Nat :=
  if align = 0 then n
  else ((n + align - 1) / align) * align

/-- Concrete VirtIO-MMIO v1/v2 block device state attached at `VIRTIO_MMIO_BASE` (`0x1000_1000`)
    for unified `Rv64Priv.stepPriv` MMIO dispatch. Tracks the full MMIO register file, split
    virtqueue descriptor/avail/used base addresses, `lastAvailIdx`, and virtual 512B-sector
    backing disk (`Nat → List Word` of 64 64-bit dwords per sector for fast kernel reduction). -/
structure VirtioMmioDevice where
  mmioBase       : Word := VIRTIO_MMIO_BASE
  version        : BitVec 32 := VIRTIO_VERSION_V2
  deviceId       : BitVec 32 := VIRTIO_DEVICE_ID_BLK
  queueNumMax    : BitVec 32 := 16#32
  status         : BitVec 32 := 0#32
  driverFeatSel  : BitVec 32 := 0#32
  driverFeatLo   : BitVec 32 := 0#32
  driverFeatHi   : BitVec 32 := 0#32
  guestPageSize  : BitVec 32 := 4096#32
  queueSel       : BitVec 32 := 0#32
  queueNum       : BitVec 32 := 0#32
  queueAlign     : BitVec 32 := 4096#32
  queuePfn       : BitVec 32 := 0#32
  queueReady     : BitVec 32 := 0#32
  queueDescLo    : BitVec 32 := 0#32
  queueDescHi    : BitVec 32 := 0#32
  queueDriverLo  : BitVec 32 := 0#32
  queueDriverHi  : BitVec 32 := 0#32
  queueDeviceLo  : BitVec 32 := 0#32
  queueDeviceHi  : BitVec 32 := 0#32
  usedIdx        : BitVec 16 := 0#16
  notifyCount    : Nat := 0
  diskSectors    : List (Nat × List Word) := []
  deriving DecidableEq, BEq, Repr

/-- Default zeroed 64-dword (512-byte) sector. -/
def zeroSectorDwords : List Word := List.replicate 64 0#64

/-- Lookup a 512-byte sector as 64 64-bit little-endian dwords. -/
def VirtioMmioDevice.readDiskDwords (dev : VirtioMmioDevice) (sector : Nat) : List Word :=
  match dev.diskSectors.find? (fun p => p.1 == sector) with
  | some (_, ws) => ws
  | none => zeroSectorDwords

/-- Store a 512-byte sector (64 64-bit little-endian dwords) onto the VirtIO backing disk. -/
def VirtioMmioDevice.writeDiskDwords (dev : VirtioMmioDevice) (sector : Nat) (ws : List Word) :
    VirtioMmioDevice :=
  { dev with diskSectors := (sector, ws) :: dev.diskSectors.filter (fun p => p.1 != sector) }

/-- Convert 64 little-endian 64-bit dwords into a 512-byte `SectorData`. -/
def dwordsToSectorData (ws : List Word) : SectorData :=
  fun i =>
    let w := ws.getD (i.val / 8) 0#64
    w.extractLsb' ((i.val % 8) * 8) 8

/-- Convert a 512-byte `SectorData` into 64 little-endian 64-bit dwords. -/
def sectorDataToDwords (s : SectorData) : List Word :=
  (List.range 64).map fun dw =>
    let b (k : Nat) (hk : dw * 8 + k < 512) : Nat := (s ⟨dw * 8 + k, hk⟩).toNat
    if h : dw * 8 + 7 < 512 then
      BitVec.ofNat 64
        (b 0 (by omega) +
         b 1 (by omega) * 2 ^ 8 +
         b 2 (by omega) * 2 ^ 16 +
         b 3 (by omega) * 2 ^ 24 +
         b 4 (by omega) * 2 ^ 32 +
         b 5 (by omega) * 2 ^ 40 +
         b 6 (by omega) * 2 ^ 48 +
         b 7 (by omega) * 2 ^ 56)
    else 0#64

/-- True iff `pa` lies in the 8-slot QEMU `virt` VirtIO-MMIO window `[0x1000_1000, 0x1000_9000)`. -/
def isVirtioMmioAddr (pa : Word) : Bool :=
  decide (0x10001000 ≤ pa.toNat) && decide (pa.toNat < 0x10009000)

/-- Resolve effective split virtqueue `(descBase, availBase, usedBase)` for v2 modern or v1 legacy. -/
def VirtioMmioDevice.vringBases (dev : VirtioMmioDevice) : Word × Word × Word :=
  if dev.version == VIRTIO_VERSION_V1 then
    let qn := dev.queueNum.toNat
    let descBaseNat := dev.queuePfn.toNat * dev.guestPageSize.toNat
    let availBaseNat := descBaseNat + 16 * qn
    let usedBaseNat := alignUpNat (availBaseNat + 6 + 2 * qn) dev.queueAlign.toNat
    (BitVec.ofNat 64 descBaseNat, BitVec.ofNat 64 availBaseNat, BitVec.ofNat 64 usedBaseNat)
  else
    let mk64 (lo hi : BitVec 32) : Word :=
      BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)
    (mk64 dev.queueDescLo dev.queueDescHi,
     mk64 dev.queueDriverLo dev.queueDriverHi,
     mk64 dev.queueDeviceLo dev.queueDeviceHi)

/-- Helper: read 64 consecutive little-endian 64-bit dwords (512 bytes) from guest RAM. -/
private def read64DwordsAux {M : Type} (ops : VirtioRamOps M) (m : M) (base : Word) :
    Nat → Nat → List Word
  | 0, _ => []
  | n + 1, idx =>
    ops.readDword m (base + BitVec.ofNat 64 (idx * 8)) :: read64DwordsAux ops m base n (idx + 1)

/-- Helper: write a list of little-endian 64-bit dwords consecutively into guest RAM. -/
private def writeDwordsAux {M : Type} (ops : VirtioRamOps M) (m : M) (base : Word) :
    Nat → List Word → M
  | _, [] => m
  | idx, w :: ws =>
    writeDwordsAux ops (ops.writeDword m (base + BitVec.ofNat 64 (idx * 8)) w) base (idx + 1) ws

/-- Process one pending split-virtqueue block request directly against guest RAM `m` on
    `QueueNotify` write (`+0x050`), reading `avail.ring`, 3-descriptor chain, and 16-byte
    `VirtioBlkReqHdr` from RAM, executing the 512-byte sector DMA, writing `VIRTIO_BLK_S_OK`,
    and updating `used.ring` and `used.idx` directly in guest RAM. -/
def VirtioMmioDevice.processQueueNotify {M : Type} (ops : VirtioRamOps M)
    (dev : VirtioMmioDevice) (m : M) : VirtioMmioDevice × M :=
  let qn := dev.queueNum.toNat
  let readyOk :=
    if dev.version == VIRTIO_VERSION_V1 then
      (dev.status &&& STATUS_READY_V1) == STATUS_READY_V1 && dev.queuePfn != 0#32
    else
      (dev.status &&& STATUS_READY_V2) == STATUS_READY_V2 && dev.queueReady == 1#32
  if !readyOk || qn < 3 then
    (dev, m)
  else
    let (descBase, availBase, usedBase) := dev.vringBases
    let availIdx := ops.readHalf m (availBase + 2#64)
    if dev.usedIdx == availIdx then
      (dev, m)
    else
      let slot := dev.usedIdx.toNat % qn
      let headIdx := ops.readHalf m (availBase + BitVec.ofNat 64 (4 + 2 * slot))
      let readDesc (idx : Nat) : VirtqDesc :=
        let a := descBase + BitVec.ofNat 64 (idx * 16)
        { addr  := ops.readDword m a
          len   := ops.readWord  m (a + 8#64)
          flags := ops.readHalf  m (a + 12#64)
          next  := ops.readHalf  m (a + 14#64) }
      let d0 := readDesc headIdx.toNat
      let d1 := readDesc d0.next.toNat
      let d2 := readDesc d1.next.toNat
      let reqType := ops.readWord  m d0.addr
      let sector  := (ops.readDword m (d0.addr + 8#64)).toNat
      if reqType == VIRTIO_BLK_T_OUT && d0.len == 16#32 && d1.len == 512#32 && d2.len == 1#32 then
        let ws := read64DwordsAux ops m d1.addr 64 0
        let dev1 := dev.writeDiskDwords sector ws
        let m1 := ops.writeByte m d2.addr VIRTIO_BLK_S_OK
        let elemAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
        let m2 := ops.writeWord m1 elemAddr (BitVec.zeroExtend 32 headIdx)
        let m3 := ops.writeWord m2 (elemAddr + 4#64) 1#32
        let nextUsed := dev.usedIdx + 1#16
        let m4 := ops.writeHalf m3 (usedBase + 2#64) nextUsed
        ({ dev1 with usedIdx := nextUsed, notifyCount := dev.notifyCount + 1 }, m4)
      else if reqType == VIRTIO_BLK_T_IN && d0.len == 16#32 && d1.len == 512#32 && d2.len == 1#32 then
        let ws := dev.readDiskDwords sector
        let m1 := writeDwordsAux ops m d1.addr 0 ws
        let m2 := ops.writeByte m1 d2.addr VIRTIO_BLK_S_OK
        let elemAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
        let m3 := ops.writeWord m2 elemAddr (BitVec.zeroExtend 32 headIdx)
        let m4 := ops.writeWord m3 (elemAddr + 4#64) 513#32
        let nextUsed := dev.usedIdx + 1#16
        let m5 := ops.writeHalf m4 (usedBase + 2#64) nextUsed
        ({ dev with usedIdx := nextUsed, notifyCount := dev.notifyCount + 1 }, m5)
      else
        let m1 := ops.writeByte m d2.addr VIRTIO_BLK_S_IOERR
        let elemAddr := usedBase + BitVec.ofNat 64 (4 + 8 * slot)
        let m2 := ops.writeWord m1 elemAddr (BitVec.zeroExtend 32 headIdx)
        let m3 := ops.writeWord m2 (elemAddr + 4#64) 1#32
        let nextUsed := dev.usedIdx + 1#16
        let m4 := ops.writeHalf m3 (usedBase + 2#64) nextUsed
        ({ dev with usedIdx := nextUsed, notifyCount := dev.notifyCount + 1 }, m4)

/-- 32-bit MMIO register read from `VirtioMmioDevice` at physical address `pa`. -/
def VirtioMmioDevice.mmioRead32 (dev : VirtioMmioDevice) (pa : Word) : BitVec 32 :=
  let slotBase := pa &&& 0xfffffffffffff000#64
  if slotBase != dev.mmioBase then
    0#32
  else
    match (pa.toNat % 0x1000) with
    | 0x000 => VIRTIO_MAGIC
    | 0x004 => dev.version
    | 0x008 => dev.deviceId
    | 0x00c => 0x554d4551#32 -- "QEMU"
    | 0x010 => if dev.version == VIRTIO_VERSION_V2 && dev.driverFeatSel == 1#32 then 1#32 else 0#32
    | 0x034 => if dev.queueSel == 0#32 then dev.queueNumMax else 0#32
    | 0x040 => dev.queuePfn
    | 0x044 => dev.queueReady
    | 0x060 => 0#32
    | 0x070 => dev.status
    | 0x0fc => 0#32
    | _     => 0#32

/-- 32-bit MMIO register write to `VirtioMmioDevice` at physical address `pa`, triggering
    live guest-RAM split-virtqueue DMA processing when writing `QueueNotify` (`+0x050`). -/
def VirtioMmioDevice.mmioWrite32 {M : Type} (ops : VirtioRamOps M)
    (dev : VirtioMmioDevice) (m : M) (pa : Word) (v : BitVec 32) : VirtioMmioDevice × M :=
  let slotBase := pa &&& 0xfffffffffffff000#64
  if slotBase != dev.mmioBase then
    (dev, m)
  else
    match (pa.toNat % 0x1000) with
    | 0x020 =>
      if dev.driverFeatSel == 1#32 then ({ dev with driverFeatHi := v }, m)
      else ({ dev with driverFeatLo := v }, m)
    | 0x024 => ({ dev with driverFeatSel := v }, m)
    | 0x028 => ({ dev with guestPageSize := v }, m)
    | 0x030 => ({ dev with queueSel := v }, m)
    | 0x038 => ({ dev with queueNum := v }, m)
    | 0x03c => ({ dev with queueAlign := v }, m)
    | 0x040 => ({ dev with queuePfn := v }, m)
    | 0x044 => ({ dev with queueReady := v }, m)
    | 0x050 => dev.processQueueNotify ops m
    | 0x070 =>
      if v == 0#32 then
        ({ dev with
            status        := 0#32
            queueReady    := 0#32
            queueNum      := 0#32
            queuePfn      := 0#32
            usedIdx       := 0#16 }, m)
      else
        ({ dev with status := v }, m)
    | 0x080 => ({ dev with queueDescLo := v }, m)
    | 0x084 => ({ dev with queueDescHi := v }, m)
    | 0x090 => ({ dev with queueDriverLo := v }, m)
    | 0x094 => ({ dev with queueDriverHi := v }, m)
    | 0x0a0 => ({ dev with queueDeviceLo := v }, m)
    | 0x0a4 => ({ dev with queueDeviceHi := v }, m)
    | _     => (dev, m)

end WrelaTargets.Devices.VirtioBlk
