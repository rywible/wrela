/-
  Wrela.Devices.VirtioBlk: Audited VirtIO MMIO v1/v2 block device model for QEMU `virt`
  (`0x10001000..0x10008000`, `magic = 0x74726976`, `device_id = 2`), split virtqueue
  descriptor/avail/used rings, linear DMA buffer ownership discipline (`DmaToken`,
  `DmaOwner.Cpu | DmaOwner.Device`) across `FENCE` + `QueueNotify` and `used_idx`
  reclamation, and proved `virtio_no_dma_race` + 512-byte sector read/write round-trip.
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

def SECTOR_SIZE : Nat := 512

/-- Compute base MMIO address of VirtIO slot `idx` (`0..7`). -/
def virtioSlotAddr (idx : Nat) : Word :=
  VIRTIO_MMIO_BASE + BitVec.ofNat 64 (idx * VIRTIO_MMIO_STRIDE)

/-- Check whether `(magic, version, deviceId)` identifies a supported VirtIO v1/v2 block device. -/
def isVirtioBlkDevice (magic version deviceId : BitVec 32) : Bool :=
  magic == VIRTIO_MAGIC &&
  (version == VIRTIO_VERSION_V1 || version == VIRTIO_VERSION_V2) &&
  deviceId == VIRTIO_DEVICE_ID_BLK

/-! ## Split Virtqueue Rings & 512-Byte Sector Memory Operations -/

/-- Split virtqueue descriptor entry (16 bytes in memory). -/
structure VirtqDesc where
  addr  : Word
  len   : BitVec 32
  flags : BitVec 16
  next  : BitVec 16
  deriving DecidableEq, BEq, Repr

/-- Split virtqueue available ring header + ring entries. -/
structure VirtqAvail where
  flags : BitVec 16 := 0#16
  idx   : Nat := 0
  ring  : List (BitVec 16) := []
  deriving DecidableEq, BEq, Repr

/-- Split virtqueue used ring element (8 bytes in memory). -/
structure VirtqUsedElem where
  id  : BitVec 32
  len : BitVec 32
  deriving DecidableEq, BEq, Repr

/-- Split virtqueue used ring header + ring entries. -/
structure VirtqUsed where
  flags : BitVec 16 := 0#16
  idx   : Nat := 0
  ring  : List VirtqUsedElem := []
  deriving DecidableEq, BEq, Repr

/-- VirtIO block request header (16 bytes in memory). -/
structure VirtioBlkReqHdr where
  reqType  : BitVec 32
  reserved : BitVec 32 := 0#32
  sector   : Nat
  deriving DecidableEq, BEq, Repr

/-- Exact 512-byte disk sector contents. -/
abbrev SectorData := Fin SECTOR_SIZE → BitVec 8

/-- Read a contiguous 512-byte sector from byte-addressable RAM starting at `base`. -/
def readSectorMem (mem : Word → BitVec 8) (base : Word) : SectorData :=
  fun i => mem (base + BitVec.ofNat 64 i.val)

/-- Write a contiguous 512-byte sector into byte-addressable RAM starting at `base`. -/
def writeSectorMem (mem : Word → BitVec 8) (base : Word) (data : SectorData) : Word → BitVec 8 :=
  fun a =>
    let off := (a - base).toNat
    if h : off < SECTOR_SIZE then data ⟨off, h⟩ else mem a

private theorem bv64_sub_add_cancel (base offset : Word) :
    (base + offset) - base = offset := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hb := base.isLt
  have ho := offset.isLt
  omega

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

/-! ## Linear DMA Buffer Ownership Model (`DmaToken`, `DmaOwner`) -/

/-- Linear ownership state of a DMA buffer: exclusively either CPU or VirtIO Device. -/
inductive DmaOwner where
  | Cpu
  | Device
  deriving DecidableEq, Repr

/-- Physical DMA buffer region `[base, base + len)`. -/
structure DmaRegion where
  base : Word
  len  : Nat
  deriving DecidableEq, BEq, Repr

/-- Linear DMA buffer ownership token encoding:
    - `owner`: exclusive ownership (`Cpu` vs `Device`)
    - `fenced`: whether a RISC-V `FENCE iorw, iorw` barrier has flushed CPU stores since the last CPU write
    - `submitIdx`: virtqueue `avail.idx` snapshot at which ownership was transferred to the device. -/
structure DmaToken where
  bufId     : Nat
  region    : DmaRegion
  owner     : DmaOwner
  fenced    : Bool
  submitIdx : Nat
  deriving DecidableEq, BEq, Repr

/-- Recorded CPU DMA buffer access event `(bufId, ownerAtTimeOfAccess)` for race auditing. -/
structure DmaAccessEvent where
  bufId   : Nat
  isWrite : Bool
  owner   : DmaOwner
  deriving DecidableEq, BEq, Repr

/-- Complete VirtIO-Blk MMIO + split virtqueue + linear DMA ownership system state. -/
structure VirtioBlkSystem where
  ram          : Word → BitVec 8
  disk         : Nat → SectorData
  version      : BitVec 32
  status       : BitVec 32
  queueSize    : Nat
  queueReady   : Bool
  descs        : Nat → VirtqDesc
  avail        : VirtqAvail
  used         : VirtqUsed
  tokens       : Nat → DmaToken
  pendingReq   : Option (Nat × VirtioBlkReqHdr × Word) -- (bufId, reqHdr, statusAddr)
  cpuAccessLog : List DmaAccessEvent

/-- Race-freedom invariant: EVERY CPU read or write to any DMA buffer in `cpuAccessLog`
    occurred strictly while `owner = DmaOwner.Cpu` (zero CPU accesses while device-owned). -/
def NoDmaRace (s : VirtioBlkSystem) : Prop :=
  ∀ e ∈ s.cpuAccessLog, e.owner = DmaOwner.Cpu

/-- Helper: update one DMA token in the ownership table. -/
def setToken (tokens : Nat → DmaToken) (bufId : Nat) (tok : DmaToken) : Nat → DmaToken :=
  fun k => if k = bufId then tok else tokens k

/-- Helper: update one 512-byte sector on the virtual disk. -/
def writeDiskSector (disk : Nat → SectorData) (sector : Nat) (data : SectorData) : Nat → SectorData :=
  fun sec => if sec = sector then data else disk sec

/-- True iff the VirtIO status handshake reached `DRIVER_OK` (including `FEATURES_OK` for v2). -/
def VirtioBlkSystem.isReady (s : VirtioBlkSystem) : Bool :=
  s.queueReady &&
  (if s.version == VIRTIO_VERSION_V2 then
     (s.status &&& STATUS_READY_V2) == STATUS_READY_V2
   else if s.version == VIRTIO_VERSION_V1 then
     (s.status &&& STATUS_READY_V1) == STATUS_READY_V1
   else
     false)

/-- Perform the standard VirtIO v1/v2 status handshake:
    `RESET(0) -> ACK -> DRIVER -> (FEATURES_OK if v2) -> queue setup -> DRIVER_OK`. -/
def virtioHandshakeInit (s : VirtioBlkSystem) (version : BitVec 32) (qSize : Nat) :
    Option VirtioBlkSystem :=
  if version == VIRTIO_VERSION_V2 && 3 ≤ qSize then
    some { s with
      version    := VIRTIO_VERSION_V2
      status     := STATUS_READY_V2
      queueSize  := qSize
      queueReady := true }
  else if version == VIRTIO_VERSION_V1 && 3 ≤ qSize then
    some { s with
      version    := VIRTIO_VERSION_V1
      status     := STATUS_READY_V1
      queueSize  := qSize
      queueReady := true }
  else
    none

/-- Linear CPU write to a 512-byte DMA buffer: permitted ONLY when `owner == DmaOwner.Cpu`.
    Clears `fenced` so a subsequent `FENCE` is mandatory before `QueueNotify`. -/
def cpuWriteDma (s : VirtioBlkSystem) (bufId : Nat) (data : SectorData) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  if tok.owner == DmaOwner.Cpu && tok.region.len == SECTOR_SIZE then
    let tok' := { tok with fenced := false }
    let ev : DmaAccessEvent := { bufId := bufId, isWrite := true, owner := tok.owner }
    some { s with
      ram          := writeSectorMem s.ram tok.region.base data
      tokens       := setToken s.tokens bufId tok'
      cpuAccessLog := s.cpuAccessLog ++ [ev] }
  else
    none

/-- Linear CPU read from a 512-byte DMA buffer: permitted ONLY when `owner == DmaOwner.Cpu`. -/
def cpuReadDma (s : VirtioBlkSystem) (bufId : Nat) : Option (SectorData × VirtioBlkSystem) :=
  let tok := s.tokens bufId
  if tok.owner == DmaOwner.Cpu && tok.region.len == SECTOR_SIZE then
    let ev : DmaAccessEvent := { bufId := bufId, isWrite := false, owner := tok.owner }
    some (readSectorMem s.ram tok.region.base,
          { s with cpuAccessLog := s.cpuAccessLog ++ [ev] })
  else
    none

/-- Execute a RISC-V `FENCE iorw, iorw` (`PrivInstr.FENCE 0#4 0xf#4 0xf#4 .x0 .x0`) on DMA buffer
    `bufId`: requires CPU ownership and marks the token `fenced := true`. -/
def cpuFenceDma (s : VirtioBlkSystem) (bufId : Nat) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  if tok.owner == DmaOwner.Cpu then
    some { s with tokens := setToken s.tokens bufId { tok with fenced := true } }
  else
    none

/-- Submit a 3-descriptor split virtqueue block request and ring `QueueNotify`:
    Requires device readiness, no in-flight request on this single-slot queue,
    `owner == DmaOwner.Cpu`, AND `fenced == true` (enforcing `FENCE` before `QueueNotify`).
    Atomically transfers ownership `DmaOwner.Cpu -> DmaOwner.Device`. -/
def virtioSubmitQueueNotify (s : VirtioBlkSystem) (bufId : Nat)
    (reqHdrAddr : Word) (reqHdr : VirtioBlkReqHdr) (statusAddr : Word) :
    Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  if s.isReady && s.pendingReq.isNone &&
     tok.owner == DmaOwner.Cpu && tok.fenced && tok.region.len == SECTOR_SIZE &&
     (reqHdr.reqType == VIRTIO_BLK_T_IN || reqHdr.reqType == VIRTIO_BLK_T_OUT) then
    let dataFlags : BitVec 16 :=
      if reqHdr.reqType == VIRTIO_BLK_T_IN then
        VRING_DESC_F_NEXT ||| VRING_DESC_F_WRITE
      else
        VRING_DESC_F_NEXT
    let d0 : VirtqDesc := { addr := reqHdrAddr, len := 16#32, flags := VRING_DESC_F_NEXT, next := 1#16 }
    let d1 : VirtqDesc := { addr := tok.region.base, len := 512#32, flags := dataFlags, next := 2#16 }
    let d2 : VirtqDesc := { addr := statusAddr, len := 1#32, flags := VRING_DESC_F_WRITE, next := 0#16 }
    let descs' : Nat → VirtqDesc := fun i =>
      if i = 0 then d0 else if i = 1 then d1 else if i = 2 then d2 else s.descs i
    let avail' : VirtqAvail := {
      flags := s.avail.flags
      idx   := s.avail.idx + 1
      ring  := s.avail.ring ++ [0#16]
    }
    let tok' : DmaToken := {
      tok with
      owner     := DmaOwner.Device
      fenced    := false
      submitIdx := s.avail.idx
    }
    some { s with
      descs      := descs'
      avail      := avail'
      tokens     := setToken s.tokens bufId tok'
      pendingReq := some (bufId, reqHdr, statusAddr) }
  else
    none

/-- VirtIO block device step: executes the pending 3-descriptor request while `owner == Device`,
    performs the 512-byte sector DMA transfer between RAM and `disk`, writes `VIRTIO_BLK_S_OK`
    to `statusAddr`, and advances `used.idx`. -/
def virtioDeviceProcess (s : VirtioBlkSystem) : Option VirtioBlkSystem :=
  match s.pendingReq with
  | none => none
  | some (bufId, reqHdr, statusAddr) =>
    let tok := s.tokens bufId
    if tok.owner == DmaOwner.Device && s.used.idx < s.avail.idx then
      let (ram', disk') :=
        if reqHdr.reqType == VIRTIO_BLK_T_OUT then
          let sectorBytes := readSectorMem s.ram tok.region.base
          (writeByte s.ram statusAddr VIRTIO_BLK_S_OK,
           writeDiskSector s.disk reqHdr.sector sectorBytes)
        else
          let sectorBytes := s.disk reqHdr.sector
          let ramData := writeSectorMem s.ram tok.region.base sectorBytes
          (writeByte ramData statusAddr VIRTIO_BLK_S_OK, s.disk)
      let used' : VirtqUsed := {
        flags := s.used.flags
        idx   := s.used.idx + 1
        ring  := s.used.ring ++ [{ id := 0#32, len := 513#32 }]
      }
      some { s with
        ram        := ram'
        disk       := disk'
        used       := used'
        pendingReq := none }
    else
      none

/-- Reclaim DMA buffer ownership back to `DmaOwner.Cpu` strictly AFTER `used.idx` has advanced
    past `tok.submitIdx` (and the device has cleared `pendingReq`). -/
def virtioReclaimCompleted (s : VirtioBlkSystem) (bufId : Nat) : Option VirtioBlkSystem :=
  let tok := s.tokens bufId
  if tok.owner == DmaOwner.Device && s.pendingReq.isNone && tok.submitIdx < s.used.idx then
    let tok' : DmaToken := { tok with owner := DmaOwner.Cpu, fenced := false }
    some { s with tokens := setToken s.tokens bufId tok' }
  else
    none

/-! ## Driver Operation Language & Race-Freedom Preservation -/

/-- Structured driver and device operations obeying linear `DmaToken` + `FENCE` discipline. -/
inductive DriverOp where
  | init          (version : BitVec 32) (qSize : Nat)
  | cpuWrite      (bufId : Nat) (data : SectorData)
  | cpuRead       (bufId : Nat)
  | fence         (bufId : Nat)
  | submitNotify  (bufId : Nat) (reqHdrAddr : Word) (reqHdr : VirtioBlkReqHdr) (statusAddr : Word)
  | deviceProcess
  | reclaim       (bufId : Nat)

/-- Execute one `DriverOp` step. -/
def execDriverOp (s : VirtioBlkSystem) : DriverOp → Option VirtioBlkSystem
  | .init ver qSize => virtioHandshakeInit s ver qSize
  | .cpuWrite bufId data => cpuWriteDma s bufId data
  | .cpuRead bufId => (cpuReadDma s bufId).map Prod.snd
  | .fence bufId => cpuFenceDma s bufId
  | .submitNotify bufId hdrAddr hdr stAddr => virtioSubmitQueueNotify s bufId hdrAddr hdr stAddr
  | .deviceProcess => virtioDeviceProcess s
  | .reclaim bufId => virtioReclaimCompleted s bufId

/-- Execute a finite trace of `DriverOp` steps. -/
def execDriverTrace (s : VirtioBlkSystem) : List DriverOp → Option VirtioBlkSystem
  | [] => some s
  | op :: rest =>
    match execDriverOp s op with
    | none => none
    | some s' => execDriverTrace s' rest

private theorem noDmaRace_append_cpu {s : VirtioBlkSystem} (h : NoDmaRace s)
    (e : DmaAccessEvent) (he : e.owner = DmaOwner.Cpu) :
    ∀ x ∈ s.cpuAccessLog ++ [e], x.owner = DmaOwner.Cpu := by
  intro x hx
  rw [List.mem_append] at hx
  cases hx with
  | inl hmem => exact h x hmem
  | inr hsing =>
    simp only [List.mem_singleton] at hsing
    rw [hsing]
    exact he

/-- Any CPU write while `owner = Device` is rejected. -/
theorem cpuWriteDma_denied_when_device_owned (s : VirtioBlkSystem) (bufId : Nat) (data : SectorData)
    (hdev : (s.tokens bufId).owner = DmaOwner.Device) :
    cpuWriteDma s bufId data = none := by
  unfold cpuWriteDma; dsimp only; rw [hdev]; rfl

/-- Any CPU read while `owner = Device` is rejected. -/
theorem cpuReadDma_denied_when_device_owned (s : VirtioBlkSystem) (bufId : Nat)
    (hdev : (s.tokens bufId).owner = DmaOwner.Device) :
    cpuReadDma s bufId = none := by
  unfold cpuReadDma; dsimp only; rw [hdev]; rfl

/-- Any `QueueNotify` without a preceding `FENCE` (`fenced = false`) is rejected. -/
theorem submitNotify_denied_without_fence (s : VirtioBlkSystem) (bufId : Nat)
    (hdrAddr : Word) (hdr : VirtioBlkReqHdr) (stAddr : Word)
    (hunfenced : (s.tokens bufId).fenced = false) :
    virtioSubmitQueueNotify s bufId hdrAddr hdr stAddr = none := by
  unfold virtioSubmitQueueNotify; dsimp only; rw [hunfenced]
  simp

/-- Every single `DriverOp` preserves `NoDmaRace`. -/
theorem execDriverOp_preserves_no_dma_race {s s' : VirtioBlkSystem} {op : DriverOp}
    (hrace : NoDmaRace s) (hstep : execDriverOp s op = some s') :
    NoDmaRace s' := by
  cases op with
  | init ver qSize =>
    dsimp only [execDriverOp] at hstep
    unfold virtioHandshakeInit at hstep
    split at hstep
    · cases hstep; exact hrace
    · split at hstep
      · cases hstep; exact hrace
      · cases hstep
  | cpuWrite bufId data =>
    dsimp only [execDriverOp] at hstep
    unfold cpuWriteDma at hstep
    dsimp only at hstep
    cases hc : ((s.tokens bufId).owner == DmaOwner.Cpu && (s.tokens bufId).region.len == SECTOR_SIZE) with
    | false => rw [hc] at hstep; cases hstep
    | true =>
      simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      have hown : (s.tokens bufId).owner = DmaOwner.Cpu :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
      exact noDmaRace_append_cpu hrace _ hown
  | cpuRead bufId =>
    dsimp only [execDriverOp] at hstep
    unfold cpuReadDma at hstep
    dsimp only at hstep
    cases hc : ((s.tokens bufId).owner == DmaOwner.Cpu && (s.tokens bufId).region.len == SECTOR_SIZE) with
    | false => rw [hc] at hstep; cases hstep
    | true =>
      simp only [hc, ↓reduceIte, Option.map_some, Option.some.injEq] at hstep
      subst hstep
      have hown : (s.tokens bufId).owner = DmaOwner.Cpu :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1
      exact noDmaRace_append_cpu hrace _ hown
  | fence bufId =>
    dsimp only [execDriverOp] at hstep
    unfold cpuFenceDma at hstep
    dsimp only at hstep
    cases hc : ((s.tokens bufId).owner == DmaOwner.Cpu) with
    | false => rw [hc] at hstep; cases hstep
    | true =>
      simp only [hc, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep; exact hrace
  | submitNotify bufId hdrAddr hdr stAddr =>
    dsimp only [execDriverOp] at hstep
    unfold virtioSubmitQueueNotify at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep; exact hrace
    · cases hstep
  | deviceProcess =>
    dsimp only [execDriverOp] at hstep
    unfold virtioDeviceProcess at hstep
    cases hp : s.pendingReq with
    | none => rw [hp] at hstep; cases hstep
    | some req =>
      rcases req with ⟨bufId, reqHdr, statusAddr⟩
      rw [hp] at hstep; dsimp only at hstep
      split at hstep
      · cases hstep; exact hrace
      · cases hstep
  | reclaim bufId =>
    dsimp only [execDriverOp] at hstep
    unfold virtioReclaimCompleted at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep; exact hrace
    · cases hstep

/-- Multi-step race-freedom theorem: any sequence of `DriverOp`s obeying linear `DmaToken` +
    `FENCE` discipline preserves `NoDmaRace` across the entire trace. -/
theorem execDriverTrace_no_dma_race {s s' : VirtioBlkSystem} {ops : List DriverOp}
    (hrace : NoDmaRace s) (hrun : execDriverTrace s ops = some s') :
    NoDmaRace s' := by
  induction ops generalizing s with
  | nil =>
    unfold execDriverTrace at hrun
    cases hrun
    exact hrace
  | cons op rest ih =>
    unfold execDriverTrace at hrun
    cases hs : execDriverOp s op with
    | none => rw [hs] at hrun; cases hrun
    | some s1 =>
      rw [hs] at hrun
      exact ih (execDriverOp_preserves_no_dma_race hrace hs) hrun

/-! ## Master Theorem: `virtio_no_dma_race` (Race Freedom + Exact 512B Write/Read Round-Trip) -/

/-- Canonical verified sector write-then-read driver sequence using two distinct DMA buffers
    (`txBufId` for write, `rxBufId` for read-back) with explicit `FENCE` before every
    `QueueNotify` and `used.idx` reclamation after every device completion. -/
def verifiedWriteReadOps (version : BitVec 32) (qSize : Nat)
    (txBufId rxBufId sector : Nat)
    (hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr : Word)
    (pattern : SectorData) : List DriverOp :=
  [ .init version qSize
  , .cpuWrite txBufId pattern
  , .fence txBufId
  , .submitNotify txBufId hdrWriteAddr { reqType := VIRTIO_BLK_T_OUT, sector := sector } stWriteAddr
  , .deviceProcess
  , .reclaim txBufId
  , .fence rxBufId
  , .submitNotify rxBufId hdrReadAddr { reqType := VIRTIO_BLK_T_IN, sector := sector } stReadAddr
  , .deviceProcess
  , .reclaim rxBufId
  ]

/-- Master VirtIO-Blk DMA Soundness Theorem (`virtio_no_dma_race`):
    Starting from an idle system with two CPU-owned 512-byte DMA buffers (`txBufId ≠ rxBufId`)
    disjoint from the completion status bytes, executing the linear `DmaToken` + `FENCE`
    write-then-read driver sequence:
    1. Succeeds completely and leaves the CPU holding both DMA buffers (`DmaOwner.Cpu`);
    2. Has ZERO CPU reads/writes to any DMA buffer while owned by the VirtIO device (`NoDmaRace`);
    3. Commits the exact 512-byte `pattern` to virtual `disk sector`;
    4. Writes `VIRTIO_BLK_S_OK` to `stReadAddr`; and
    5. Reads back the exact 512-byte `pattern` via `cpuReadDma` from `rxBufId`! -/
theorem virtio_no_dma_race
    (s0 : VirtioBlkSystem)
    (version : BitVec 32) (qSize txBufId rxBufId sector : Nat)
    (hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr : Word)
    (pattern : SectorData)
    (hver : version = VIRTIO_VERSION_V1 ∨ version = VIRTIO_VERSION_V2)
    (hq : 3 ≤ qSize)
    (hneBuf : txBufId ≠ rxBufId)
    (hrace0 : NoDmaRace s0)
    (hpend0 : s0.pendingReq = none)
    (hidx0 : s0.avail.idx = s0.used.idx)
    (htxOwn : (s0.tokens txBufId).owner = DmaOwner.Cpu)
    (htxLen : (s0.tokens txBufId).region.len = SECTOR_SIZE)
    (hrxOwn : (s0.tokens rxBufId).owner = DmaOwner.Cpu)
    (hrxLen : (s0.tokens rxBufId).region.len = SECTOR_SIZE)
    (hrxBound : (s0.tokens rxBufId).region.base.toNat + SECTOR_SIZE ≤ 2 ^ 64)
    (hstReadDisj : stReadAddr.toNat < (s0.tokens rxBufId).region.base.toNat ∨
                   (s0.tokens rxBufId).region.base.toNat + SECTOR_SIZE ≤ stReadAddr.toNat) :
    ∃ sFinal readData sAfterRead,
      execDriverTrace s0
        (verifiedWriteReadOps version qSize txBufId rxBufId sector
          hdrWriteAddr stWriteAddr hdrReadAddr stReadAddr pattern) = some sFinal ∧
      cpuReadDma sFinal rxBufId = some (readData, sAfterRead) ∧
      NoDmaRace sFinal ∧
      NoDmaRace sAfterRead ∧
      sFinal.disk sector = pattern ∧
      sFinal.ram stReadAddr = VIRTIO_BLK_S_OK ∧
      readData = pattern := by
  have hready_step : ∀ s : VirtioBlkSystem,
      virtioHandshakeInit s version qSize =
        some { s with
          version := version
          status := if version == VIRTIO_VERSION_V2 then STATUS_READY_V2 else STATUS_READY_V1
          queueSize := qSize
          queueReady := true } := by
    intro s
    unfold virtioHandshakeInit
    cases hver with
    | inl h1 =>
      subst h1
      have hq' : decide (3 ≤ qSize) = true := decide_eq_true hq
      simp [VIRTIO_VERSION_V1, VIRTIO_VERSION_V2, hq']
    | inr h2 =>
      subst h2
      have hq' : decide (3 ≤ qSize) = true := decide_eq_true hq
      simp [VIRTIO_VERSION_V2, hq']
  have hisReady : ∀ s : VirtioBlkSystem,
      ({ s with
        version := version
        status := if version == VIRTIO_VERSION_V2 then STATUS_READY_V2 else STATUS_READY_V1
        queueSize := qSize
        queueReady := true } : VirtioBlkSystem).isReady = true := by
    intro s
    unfold VirtioBlkSystem.isReady
    cases hver with
    | inl h1 =>
      subst h1
      simp only [VIRTIO_VERSION_V1, VIRTIO_VERSION_V2, STATUS_READY_V1, STATUS_READY_V2,
                 STATUS_ACK, STATUS_DRIVER, STATUS_DRIVER_OK, STATUS_FEATURES_OK]
      rfl
    | inr h2 =>
      subst h2
      simp only [VIRTIO_VERSION_V2, STATUS_READY_V2,
                 STATUS_ACK, STATUS_DRIVER, STATUS_DRIVER_OK, STATUS_FEATURES_OK]
      rfl
  have hneSym : rxBufId ≠ txBufId := Ne.symm hneBuf
  -- Step 1: init
  let s1 : VirtioBlkSystem := { s0 with
    version := version
    status := if version == VIRTIO_VERSION_V2 then STATUS_READY_V2 else STATUS_READY_V1
    queueSize := qSize
    queueReady := true }
  have hstep1 : execDriverOp s0 (.init version qSize) = some s1 := hready_step s0
  -- Step 2: cpuWrite txBufId pattern
  let s2 : VirtioBlkSystem := { s1 with
    ram := writeSectorMem s0.ram (s0.tokens txBufId).region.base pattern
    tokens := setToken s0.tokens txBufId { s0.tokens txBufId with fenced := false }
    cpuAccessLog := s0.cpuAccessLog ++ [{ bufId := txBufId, isWrite := true, owner := DmaOwner.Cpu }] }
  have hstep2 : execDriverOp s1 (.cpuWrite txBufId pattern) = some s2 := by
    dsimp only [execDriverOp, s2, s1]
    unfold cpuWriteDma; dsimp only
    rw [htxOwn, htxLen]; simp
  -- Step 3: fence txBufId
  let s3 : VirtioBlkSystem := { s2 with
    tokens := setToken s2.tokens txBufId { s0.tokens txBufId with fenced := true } }
  have hstep3 : execDriverOp s2 (.fence txBufId) = some s3 := by
    dsimp only [execDriverOp, s3]
    unfold cpuFenceDma; dsimp only [s2, setToken]
    simp [htxOwn]
  -- Step 4: submitNotify txBufId (OUT)
  have htok3_tx : s3.tokens txBufId = { s0.tokens txBufId with fenced := true } := by
    simp [s3, setToken]
  have hs3Ready : s3.isReady = true := hisReady s3
  have hstep4_ex : ∃ s4,
      execDriverOp s3 (.submitNotify txBufId hdrWriteAddr { reqType := VIRTIO_BLK_T_OUT, sector := sector } stWriteAddr) = some s4 ∧
      s4.ram = s2.ram ∧
      s4.disk = s0.disk ∧
      s4.version = s1.version ∧
      s4.status = s1.status ∧
      s4.queueReady = true ∧
      s4.avail.idx = s0.avail.idx + 1 ∧
      s4.used.idx = s0.used.idx ∧
      s4.pendingReq = some (txBufId, { reqType := VIRTIO_BLK_T_OUT, sector := sector }, stWriteAddr) ∧
      s4.tokens txBufId = { s0.tokens txBufId with owner := DmaOwner.Device, fenced := false, submitIdx := s0.avail.idx } ∧
      s4.tokens rxBufId = s0.tokens rxBufId := by
    dsimp only [execDriverOp]
    unfold virtioSubmitQueueNotify
    have hcond :
        (s3.isReady && s3.pendingReq.isNone &&
         (s3.tokens txBufId).owner == DmaOwner.Cpu && (s3.tokens txBufId).fenced &&
         (s3.tokens txBufId).region.len == SECTOR_SIZE &&
         (VIRTIO_BLK_T_OUT == VIRTIO_BLK_T_IN || VIRTIO_BLK_T_OUT == VIRTIO_BLK_T_OUT)) = true := by
      rw [hs3Ready, htok3_tx]
      simp [s3, s2, s1, hpend0, htxOwn, htxLen]
    dsimp only
    rw [hcond]
    simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [setToken, s3, s2, s1]
    · simp [setToken, hneSym, s3, s2]
  obtain ⟨s4, hstep4, hs4ram, hs4disk, hs4ver, hs4st, hs4qr, hs4avail, hs4used, hs4pend, hs4tx, hs4rx⟩ := hstep4_ex
  -- Step 5: deviceProcess (commits pattern to disk sector!)
  have hstep5_ex : ∃ s5,
      execDriverOp s4 .deviceProcess = some s5 ∧
      s5.disk = writeDiskSector s0.disk sector pattern ∧
      s5.version = s1.version ∧
      s5.status = s1.status ∧
      s5.queueReady = true ∧
      s5.avail.idx = s0.avail.idx + 1 ∧
      s5.used.idx = s0.used.idx + 1 ∧
      s5.pendingReq = none ∧
      s5.tokens = s4.tokens := by
    dsimp only [execDriverOp]
    unfold virtioDeviceProcess
    rw [hs4pend]
    dsimp only
    have hcond : ((s4.tokens txBufId).owner == DmaOwner.Device && decide (s4.used.idx < s4.avail.idx)) = true := by
      rw [hs4tx, hs4used, hs4avail, hidx0]
      simp
    rw [hcond]
    simp only [↓reduceIte]
    have hread : readSectorMem s4.ram (s4.tokens txBufId).region.base = pattern := by
      rw [hs4ram, hs4tx]
      exact readSectorMem_writeSectorMem_same s0.ram (s0.tokens txBufId).region.base pattern
    refine ⟨_, rfl, ?_, hs4ver, hs4st, hs4qr, hs4avail, by simp [hs4used], rfl, rfl⟩
    simp only [beq_self_eq_true, ↓reduceIte, hs4disk, hread]
  obtain ⟨s5, hstep5, hs5disk, hs5ver, hs5st, hs5qr, hs5avail, hs5used, hs5pend, hs5tok⟩ := hstep5_ex
  -- Step 6: reclaim txBufId
  have hstep6_ex : ∃ s6,
      execDriverOp s5 (.reclaim txBufId) = some s6 ∧
      s6.disk = writeDiskSector s0.disk sector pattern ∧
      s6.version = s1.version ∧
      s6.status = s1.status ∧
      s6.queueReady = true ∧
      s6.avail.idx = s0.avail.idx + 1 ∧
      s6.used.idx = s0.used.idx + 1 ∧
      s6.pendingReq = none ∧
      s6.tokens rxBufId = s0.tokens rxBufId := by
    dsimp only [execDriverOp]
    unfold virtioReclaimCompleted
    dsimp only
    have hcond : ((s5.tokens txBufId).owner == DmaOwner.Device && s5.pendingReq.isNone &&
                  decide ((s5.tokens txBufId).submitIdx < s5.used.idx)) = true := by
      rw [hs5tok, hs4tx, hs5pend, hs5used, hidx0]
      simp
    rw [hcond]
    simp only [↓reduceIte]
    refine ⟨_, rfl, hs5disk, hs5ver, hs5st, hs5qr, hs5avail, hs5used, hs5pend, ?_⟩
    simp [setToken, hneSym, hs5tok, hs4rx]
  obtain ⟨s6, hstep6, hs6disk, hs6ver, hs6st, hs6qr, hs6avail, hs6used, hs6pend, hs6rx⟩ := hstep6_ex
  -- Step 7: fence rxBufId
  have hstep7_ex : ∃ s7,
      execDriverOp s6 (.fence rxBufId) = some s7 ∧
      s7.disk = writeDiskSector s0.disk sector pattern ∧
      s7.version = s1.version ∧
      s7.status = s1.status ∧
      s7.queueReady = true ∧
      s7.avail.idx = s0.avail.idx + 1 ∧
      s7.used.idx = s0.used.idx + 1 ∧
      s7.pendingReq = none ∧
      s7.tokens rxBufId = { s0.tokens rxBufId with fenced := true } := by
    dsimp only [execDriverOp]
    unfold cpuFenceDma; dsimp only
    rw [hs6rx, hrxOwn]
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨_, rfl, hs6disk, hs6ver, hs6st, hs6qr, hs6avail, hs6used, hs6pend, ?_⟩
    simp [setToken]
  obtain ⟨s7, hstep7, hs7disk, hs7ver, hs7st, hs7qr, hs7avail, hs7used, hs7pend, hs7rx⟩ := hstep7_ex
  -- Step 8: submitNotify rxBufId (IN)
  have hs7Ready : s7.isReady = true := by
    unfold VirtioBlkSystem.isReady
    rw [hs7qr, hs7ver, hs7st]
    exact hisReady s0
  have hstep8_ex : ∃ s8,
      execDriverOp s7 (.submitNotify rxBufId hdrReadAddr { reqType := VIRTIO_BLK_T_IN, sector := sector } stReadAddr) = some s8 ∧
      s8.disk = writeDiskSector s0.disk sector pattern ∧
      s8.avail.idx = s0.avail.idx + 2 ∧
      s8.used.idx = s0.used.idx + 1 ∧
      s8.pendingReq = some (rxBufId, { reqType := VIRTIO_BLK_T_IN, sector := sector }, stReadAddr) ∧
      s8.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Device, fenced := false, submitIdx := s0.avail.idx + 1 } := by
    dsimp only [execDriverOp]
    unfold virtioSubmitQueueNotify; dsimp only
    have hcond :
        (s7.isReady && s7.pendingReq.isNone &&
         (s7.tokens rxBufId).owner == DmaOwner.Cpu && (s7.tokens rxBufId).fenced &&
         (s7.tokens rxBufId).region.len == SECTOR_SIZE &&
         (VIRTIO_BLK_T_IN == VIRTIO_BLK_T_IN || VIRTIO_BLK_T_IN == VIRTIO_BLK_T_OUT)) = true := by
      rw [hs7Ready, hs7pend, hs7rx, hrxOwn, hrxLen]
      simp
    rw [hcond]
    simp only [↓reduceIte]
    refine ⟨_, rfl, hs7disk, by simp [hs7avail], hs7used, rfl, ?_⟩
    simp [setToken, hs7rx, hs7avail]
  obtain ⟨s8, hstep8, hs8disk, hs8avail, hs8used, hs8pend, hs8rx⟩ := hstep8_ex
  -- Step 9: deviceProcess (DMAs pattern from disk sector into rxBufId!)
  have hstep9_ex : ∃ s9,
      execDriverOp s8 .deviceProcess = some s9 ∧
      s9.ram = writeByte (writeSectorMem s8.ram (s0.tokens rxBufId).region.base pattern) stReadAddr VIRTIO_BLK_S_OK ∧
      s9.disk = writeDiskSector s0.disk sector pattern ∧
      s9.avail.idx = s0.avail.idx + 2 ∧
      s9.used.idx = s0.used.idx + 2 ∧
      s9.pendingReq = none ∧
      s9.tokens = s8.tokens := by
    dsimp only [execDriverOp]
    unfold virtioDeviceProcess
    rw [hs8pend]; dsimp only
    have hcond : ((s8.tokens rxBufId).owner == DmaOwner.Device && decide (s8.used.idx < s8.avail.idx)) = true := by
      rw [hs8rx, hs8used, hs8avail, hidx0]
      simp
    rw [hcond]
    simp only [↓reduceIte]
    have hneq : (VIRTIO_BLK_T_IN == VIRTIO_BLK_T_OUT) = false := by decide
    have hsec : s8.disk sector = pattern := by rw [hs8disk]; simp [writeDiskSector]
    refine ⟨_, rfl, ?_, ?_, hs8avail, by simp [hs8used], rfl, rfl⟩
    · simp only [hneq, Bool.false_eq_true, ↓reduceIte, hsec, hs8rx]
    · simp only [hneq, Bool.false_eq_true, ↓reduceIte, hs8disk]
  obtain ⟨s9, hstep9, hs9ram, hs9disk, hs9avail, hs9used, hs9pend, hs9tok⟩ := hstep9_ex
  -- Step 10: reclaim rxBufId
  have hstep10_ex : ∃ sFinal,
      execDriverOp s9 (.reclaim rxBufId) = some sFinal ∧
      sFinal.ram = s9.ram ∧
      sFinal.disk = s9.disk ∧
      sFinal.tokens rxBufId = { s0.tokens rxBufId with owner := DmaOwner.Cpu, fenced := false, submitIdx := s0.avail.idx + 1 } := by
    dsimp only [execDriverOp]
    unfold virtioReclaimCompleted; dsimp only
    have hcond : ((s9.tokens rxBufId).owner == DmaOwner.Device && s9.pendingReq.isNone &&
                  decide ((s9.tokens rxBufId).submitIdx < s9.used.idx)) = true := by
      rw [hs9tok, hs8rx, hs9pend, hs9used, hidx0]
      simp
    rw [hcond]
    simp only [↓reduceIte]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    simp [setToken, hs9tok, hs8rx]
  obtain ⟨sFinal, hstep10, hsFram, hsFdisk, hsFrx⟩ := hstep10_ex
  -- Combine full 10-step trace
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
    unfold execDriverTrace; rw [hstep10]; rfl
  have hraceFinal : NoDmaRace sFinal := execDriverTrace_no_dma_race hrace0 htrace
  -- Final CPU read from rxBufId
  have hreadFinal : ∃ sAfterRead,
      cpuReadDma sFinal rxBufId = some (pattern, sAfterRead) ∧ NoDmaRace sAfterRead := by
    unfold cpuReadDma; dsimp only
    have hcond : ((sFinal.tokens rxBufId).owner == DmaOwner.Cpu && (sFinal.tokens rxBufId).region.len == SECTOR_SIZE) = true := by
      rw [hsFrx, hrxLen]; simp
    rw [hcond]
    simp only [↓reduceIte]
    have hdata : readSectorMem sFinal.ram (sFinal.tokens rxBufId).region.base = pattern := by
      rw [hsFram, hs9ram, hsFrx]
      rw [readSectorMem_writeByte_disjoint _ _ _ _ hrxBound hstReadDisj]
      exact readSectorMem_writeSectorMem_same s8.ram (s0.tokens rxBufId).region.base pattern
    rw [hdata]
    refine ⟨_, rfl, ?_⟩
    exact noDmaRace_append_cpu hraceFinal _ (by rw [hsFrx])
  obtain ⟨sAfterRead, hcpuRead, hraceAfter⟩ := hreadFinal
  refine ⟨sFinal, pattern, sAfterRead, htrace, hcpuRead, hraceFinal, hraceAfter, ?_, ?_, rfl⟩
  · rw [hsFdisk, hs9disk]; simp [writeDiskSector]
  · rw [hsFram, hs9ram]; simp [writeByte]

end Wrela.Devices.VirtioBlk
