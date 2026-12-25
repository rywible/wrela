/-
  Wrela.Devices.Nvme: Formal NVMe host-controller MMIO specification over
  `Wrela.Isa.Rv64` byte-addressable RAM with Submission Queue, Completion Queue,
  MMIO Doorbell registers, NVM commands (`read`, `write`, `flush`), linear
  `NvmeDmaToken` (`CpuOwned | ControllerOwned`) ownership discipline, and
  proved zero-DMA-race & power-loss sector durability theorems.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import Wrela.Isa.Rv64

namespace Wrela.Devices.Nvme

open Wrela.Isa.Rv64

/-! ## Section 1: NVMe MMIO Register Map & Host DMA Memory Helpers -/

/-- Logical Block Address (LBA) identifying a durable storage sector. -/
abbrev Lba := Nat

/-- DMA buffer slot identifier managed by the host NVMe driver. -/
abbrev DmaSlotId := Nat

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

/-! ## Section 2: NVMe Queues, Doorbells, Commands, and Linear DMA Tokens -/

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

/-- NVMe Completion Queue Entry (`CQE`). `status = 0#16` denotes success. -/
structure NvmeCompletion where
  cid    : Nat
  sqHead : Nat
  status : BitVec 16 := 0#16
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

/-- Drain the controller's entire volatile write-back cache durably into NAND flash. -/
def flushCacheToNand (vc : Lba → Option (List (BitVec 8))) (nand : Lba → List (BitVec 8)) :
    Lba → List (BitVec 8) :=
  fun lba =>
    match vc lba with
    | some bytes => bytes
    | none       => nand lba

/-- Every DMA region lies validly within RV64 host RAM `[RAM_BASE, RAM_END)`. -/
def ValidDmaRegions (regions : DmaSlotId → Word × Nat) : Prop :=
  ∀ slot,
    let (base, len) := regions slot
    RAM_BASE.toNat ≤ base.toNat ∧ base.toNat + len ≤ RAM_END.toNat

/-- Linear DMA safety invariant:
    1. Zero DMA races have occurred (`dmaRaceOccurred = false`).
    2. Every pending DMA submission referencing `some slot` exclusively owns
       `dmaTokens slot = .ControllerOwned`.
    3. Every un-reaped completion referencing `some slot` still holds
       `dmaTokens slot = .ControllerOwned` (not yet returned to CPU). -/
def LinearDmaSafe (st : NvmeSystemState) : Prop :=
  st.dmaRaceOccurred = false ∧
  (∀ ps, ps ∈ st.pending → ∀ slot, ps.slot = some slot →
    st.dmaTokens slot = .ControllerOwned) ∧
  (∀ cs, cs ∈ st.completedSlots → ∀ slot, cs.2 = some slot →
    st.dmaTokens slot = .ControllerOwned)

/-! ## Section 3: Linear NVMe Host-Controller Operational Semantics -/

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

/-- State update for controller executing a DMA `write` into `volatileCache`. -/
def ctrlExecWriteState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat)
    (lba : Lba) (addr : Word) (len : Nat) (rest : List PendingSubmission) : NvmeSystemState :=
  let payload := readBytes st.hostMem addr len
  let cqe : NvmeCompletion :=
    { cid := cid, sqHead := st.sq.head + 1, status := 0#16, phase := st.cq.phase }
  { st with
    sq             := { st.sq with head := st.sq.head + 1 }
    cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
    pending        := rest
    completedSlots := st.completedSlots ++ [(cid, some slot)]
    volatileCache  := setVolatileCache st.volatileCache lba payload }

/-- State update for controller executing a DMA `read` into host RAM. -/
def ctrlExecReadState (st : NvmeSystemState) (slot : DmaSlotId) (cid : Nat)
    (lba : Lba) (addr : Word) (len : Nat) (rest : List PendingSubmission) : NvmeSystemState :=
  let sector := match st.volatileCache lba with | some bs => bs | none => st.nandMedia lba
  let cqe : NvmeCompletion :=
    { cid := cid, sqHead := st.sq.head + 1, status := 0#16, phase := st.cq.phase }
  { st with
    hostMem        := writeBytes st.hostMem addr (sector.take len)
    sq             := { st.sq with head := st.sq.head + 1 }
    cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
    pending        := rest
    completedSlots := st.completedSlots ++ [(cid, some slot)] }

/-- State update for controller executing a durable `flush` from `volatileCache` to `nandMedia`. -/
def ctrlExecFlushState (st : NvmeSystemState) (cid : Nat) (rest : List PendingSubmission) :
    NvmeSystemState :=
  let cqe : NvmeCompletion :=
    { cid := cid, sqHead := st.sq.head + 1, status := 0#16, phase := st.cq.phase }
  { st with
    sq             := { st.sq with head := st.sq.head + 1 }
    cq             := { st.cq with entries := st.cq.entries ++ [cqe], tail := st.cq.tail + 1 }
    pending        := rest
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

/-- Host/controller actions obeying linear `NvmeDmaToken` transfer discipline. -/
inductive LinearNvmeStep : NvmeSystemState → NvmeSystemState → Prop
  /-- CPU writes bytes into a `CpuOwned` DMA buffer (linearly legal!). -/
  | cpuWriteBuf {st : NvmeSystemState} {slot : DmaSlotId} {data : List (BitVec 8)}
      (hown : st.dmaTokens slot = .CpuOwned)
      (hlen : data.length = (st.dmaRegions slot).2) :
      LinearNvmeStep st
        { st with hostMem := writeBytes st.hostMem (st.dmaRegions slot).1 data }

  /-- CPU submits an `NvmeCmd.write` into `SQ`, rings `sqTailDoorbell`, and
      linearly transfers `dmaTokens slot : CpuOwned → ControllerOwned`. -/
  | submitWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hown : st.dmaTokens slot = .CpuOwned) :
      LinearNvmeStep st (submitWriteState st slot cid lba)

  /-- CPU submits an `NvmeCmd.read` into `SQ`, rings `sqTailDoorbell`, and
      linearly transfers `dmaTokens slot : CpuOwned → ControllerOwned`. -/
  | submitRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      (hown : st.dmaTokens slot = .CpuOwned) :
      LinearNvmeStep st (submitReadState st slot cid lba)

  /-- CPU submits an `NvmeCmd.flush` into `SQ` and rings `sqTailDoorbell` (no DMA
      buffer required). -/
  | submitFlush {st : NvmeSystemState} {cid : Nat} :
      LinearNvmeStep st (submitFlushState st cid)

  /-- Controller processes the head `NvmeCmd.write`: reads bytes via DMA from
      the `ControllerOwned` host buffer into `volatileCache`, advances `sq.head`,
      and posts an `NvmeCompletion` to `cq`. -/
  | ctrlExecWrite {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {rest : List PendingSubmission}
      (hhead : st.pending = { slot := some slot, cmd := .write cid lba addr len } :: rest)
      (hown : st.dmaTokens slot = .ControllerOwned) :
      LinearNvmeStep st (ctrlExecWriteState st slot cid lba addr len rest)

  /-- Controller processes the head `NvmeCmd.read`: reads latest sector data
      (from `volatileCache` or durable `nandMedia`), DMAs it into the
      `ControllerOwned` host buffer, advances `sq.head`, and posts `CQE`. -/
  | ctrlExecRead {st : NvmeSystemState} {slot : DmaSlotId} {cid : Nat} {lba : Lba}
      {addr : Word} {len : Nat} {rest : List PendingSubmission}
      (hhead : st.pending = { slot := some slot, cmd := .read cid lba addr len } :: rest)
      (hown : st.dmaTokens slot = .ControllerOwned) :
      LinearNvmeStep st (ctrlExecReadState st slot cid lba addr len rest)

  /-- Controller processes the head `NvmeCmd.flush`: drains ALL entries from
      `volatileCache` durably into `nandMedia`, clears `volatileCache`, advances
      `sq.head`, and posts `CQE`. -/
  | ctrlExecFlush {st : NvmeSystemState} {cid : Nat} {rest : List PendingSubmission}
      (hhead : st.pending = { slot := none, cmd := .flush cid } :: rest) :
      LinearNvmeStep st (ctrlExecFlushState st cid rest)

  /-- CPU reaps the head `CompletionQueue` entry, rings `cqHeadDoorbell`, and
      linearly returns the DMA token `ControllerOwned → CpuOwned` (when the
      completed command held no duplicate in-flight reference). -/
  | reapCompletion {st : NvmeSystemState} {cid : Nat} {mSlot : Option DmaSlotId}
      {rest : List (Nat × Option DmaSlotId)}
      (hhead : st.completedSlots = (cid, mSlot) :: rest)
      (hunique : ∀ s, mSlot = some s →
        (∀ ps, ps ∈ st.pending → ps.slot ≠ some s) ∧
        (∀ cs, cs ∈ rest → cs.2 ≠ some s)) :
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

/-- **Linear DMA Zero-Race Preservation Theorem**:
    Every single `LinearNvmeStep` preserves `LinearDmaSafe` (and hence keeps
    `dmaRaceOccurred = false` permanently). -/
theorem linearNvmeStep_preserves_safe {st st' : NvmeSystemState}
    (hsafe : LinearDmaSafe st) (hstep : LinearNvmeStep st st') :
    LinearDmaSafe st' := by
  rcases hsafe with ⟨hrace, hpend, hcomp⟩
  cases hstep with
  | cpuWriteBuf _ _ =>
    exact ⟨hrace, hpend, hcomp⟩
  | submitWrite hown =>
    rename_i slot cid lba
    refine ⟨hrace, fun ps hps s hs => ?_, fun cs hcs s hs => ?_⟩
    · simp only [submitWriteState] at hps ⊢
      rcases List.mem_append.mp hps with hold | hnew
      · by_cases heq : s = slot
        · subst heq; simp
        · rw [setToken_ne _ _ heq]; exact hpend ps hold s hs
      · rcases List.mem_singleton.mp hnew with rfl
        simp only [Option.some.injEq] at hs
        subst hs; simp
    · simp only [submitWriteState] at hcs ⊢
      by_cases heq : s = slot
      · subst heq; simp
      · rw [setToken_ne _ _ heq]; exact hcomp cs hcs s hs
  | submitRead hown =>
    rename_i slot cid lba
    refine ⟨hrace, fun ps hps s hs => ?_, fun cs hcs s hs => ?_⟩
    · simp only [submitReadState] at hps ⊢
      rcases List.mem_append.mp hps with hold | hnew
      · by_cases heq : s = slot
        · subst heq; simp
        · rw [setToken_ne _ _ heq]; exact hpend ps hold s hs
      · rcases List.mem_singleton.mp hnew with rfl
        simp only [Option.some.injEq] at hs
        subst hs; simp
    · simp only [submitReadState] at hcs ⊢
      by_cases heq : s = slot
      · subst heq; simp
      · rw [setToken_ne _ _ heq]; exact hcomp cs hcs s hs
  | submitFlush =>
    refine ⟨hrace, fun ps hps s hs => ?_, hcomp⟩
    simp only [submitFlushState] at hps ⊢
    rcases List.mem_append.mp hps with hold | hnew
    · exact hpend ps hold s hs
    · rcases List.mem_singleton.mp hnew with rfl
      cases hs
  | ctrlExecWrite hhead hown =>
    rename_i slot cid lba addr len rest
    refine ⟨hrace, fun ps hps s hs => ?_, fun cs hcs s hs => ?_⟩
    · simp only [ctrlExecWriteState] at hps ⊢
      exact hpend ps (by rw [hhead]; exact List.mem_cons_of_mem _ hps) s hs
    · simp only [ctrlExecWriteState] at hcs ⊢
      rcases List.mem_append.mp hcs with hold | hnew
      · exact hcomp cs hold s hs
      · rcases List.mem_singleton.mp hnew with rfl
        simp only [Option.some.injEq] at hs
        subst hs; exact hown
  | ctrlExecRead hhead hown =>
    rename_i slot cid lba addr len rest
    refine ⟨hrace, fun ps hps s hs => ?_, fun cs hcs s hs => ?_⟩
    · simp only [ctrlExecReadState] at hps ⊢
      exact hpend ps (by rw [hhead]; exact List.mem_cons_of_mem _ hps) s hs
    · simp only [ctrlExecReadState] at hcs ⊢
      rcases List.mem_append.mp hcs with hold | hnew
      · exact hcomp cs hold s hs
      · rcases List.mem_singleton.mp hnew with rfl
        simp only [Option.some.injEq] at hs
        subst hs; exact hown
  | ctrlExecFlush hhead =>
    refine ⟨hrace, fun ps hps s hs => ?_, fun cs hcs s hs => ?_⟩
    · simp only [ctrlExecFlushState] at hps ⊢
      exact hpend ps (by rw [hhead]; exact List.mem_cons_of_mem _ hps) s hs
    · simp only [ctrlExecFlushState] at hcs ⊢
      rcases List.mem_append.mp hcs with hold | hnew
      · exact hcomp cs hold s hs
      · rcases List.mem_singleton.mp hnew with rfl
        cases hs
  | reapCompletion hhead hunique =>
    rename_i cid mSlot rest
    cases mSlot with
    | none =>
      refine ⟨hrace, hpend, fun cs hcs s hs => ?_⟩
      simp only [reapCompletionState] at hcs ⊢
      exact hcomp cs (by rw [hhead]; exact List.mem_cons_of_mem _ hcs) s hs
    | some slot =>
      have ⟨hnoPend, hnoRest⟩ := hunique slot rfl
      refine ⟨hrace, fun ps hps s hs => ?_, fun cs hcs s hs => ?_⟩
      · simp only [reapCompletionState] at hps ⊢
        have hne : s ≠ slot := fun heq => hnoPend ps hps (by rw [hs, heq])
        rw [setToken_ne _ _ hne]
        exact hpend ps hps s hs
      · simp only [reapCompletionState] at hcs ⊢
        have hne : s ≠ slot := fun heq => hnoRest cs hcs (by rw [hs, heq])
        rw [setToken_ne _ _ hne]
        exact hcomp cs (by rw [hhead]; exact List.mem_cons_of_mem _ hcs) s hs

/-- Multi-step preservation of `LinearDmaSafe` (zero DMA races across arbitrary
    linear driver executions). -/
theorem linearNvmeSteps_preserves_safe {st st' : NvmeSystemState}
    (hsafe : LinearDmaSafe st) (hsteps : LinearNvmeSteps st st') :
    LinearDmaSafe st' := by
  induction hsteps with
  | refl _ => exact hsafe
  | step h1 _ ih => exact ih (linearNvmeStep_preserves_safe hsafe h1)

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

/-- **Flagship NVMe Linear DMA & Durable Flush Theorem
    (`nvme_linear_dma_and_flush_durable`)**:
    Starting from any clean initialized NVMe state with valid host DMA regions:
    1. Executing a linear DMA write sequence for `payload` to `lba` using `slot`
       (`CpuOwned` fill → `submitWrite` transferring `CpuOwned → ControllerOwned`
       → `ctrlExecWrite` DMA → `reapCompletion` returning `ControllerOwned → CpuOwned`),
    2. Followed by `nvmeFlush` (`submitFlush` → `ctrlExecFlush` → `reapCompletion`),
    3. Followed by an arbitrary catastrophic `nvmePowerLoss`,
    4. Followed by post-reboot linear DMA readback (`submitRead` → `ctrlExecRead` → `reapCompletion`),
    GUARANTEES:
    - **Zero DMA races** (`dmaRaceOccurred = false` and `LinearDmaSafe` at every state),
    - **Exact linear DMA token restoration** (`dmaTokens slot = .CpuOwned`),
    - **Bit-for-bit sector durability across power loss** (`postCrash.nandMedia lba = payload`),
    - **Bit-for-bit post-crash DMA readback** (`readBytes postRead.hostMem bufBase payload.length = payload`). -/
theorem nvme_linear_dma_and_flush_durable
    (initMem : Word → BitVec 8)
    (regions : DmaSlotId → Word × Nat)
    (initNand : Lba → List (BitVec 8))
    (hvalid : ValidDmaRegions regions)
    (qid capacity : Nat)
    (slot : DmaSlotId) (lba : Lba) (cidW cidF cidR : Nat)
    (payload : List (BitVec 8))
    (hlen : payload.length = (regions slot).2) :
    let s0 := NvmeSystemState.init initMem regions initNand qid capacity
    ∃ sWrite sFlush sPostRead : NvmeSystemState,
      LinearNvmeSteps s0 sWrite ∧
      LinearNvmeSteps sWrite sFlush ∧
      nvmeFlushSeq cidF sWrite sFlush ∧
      LinearDmaSafe sWrite ∧
      LinearDmaSafe sFlush ∧
      sFlush.dmaRaceOccurred = false ∧
      sFlush.dmaTokens slot = .CpuOwned ∧
      (nvmePowerLoss sFlush).nandMedia lba = payload ∧
      LinearNvmeSteps (nvmePowerLoss sFlush) sPostRead ∧
      LinearDmaSafe sPostRead ∧
      sPostRead.dmaRaceOccurred = false ∧
      sPostRead.dmaTokens slot = .CpuOwned ∧
      readBytes sPostRead.hostMem (regions slot).1 payload.length = payload := by
  let s0 := NvmeSystemState.init initMem regions initNand qid capacity
  have hsafe0 : LinearDmaSafe s0 := ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have hreg := hvalid slot
  have hramEnd : RAM_END.toNat ≤ 2 ^ 64 := by decide
  have hbufBound : (regions slot).1.toNat + payload.length ≤ 2 ^ 64 := by
    dsimp only at hreg; omega
  -- Phase 1: Linear DMA Write
  let s1 := { s0 with hostMem := writeBytes s0.hostMem (s0.dmaRegions slot).1 payload }
  let s2 := submitWriteState s1 slot cidW lba
  let s3 := ctrlExecWriteState s2 slot cidW lba (regions slot).1 (regions slot).2 []
  let sWrite := reapCompletionState s3 (some slot) []
  have hw1 : LinearNvmeStep s0 s1 :=
    LinearNvmeStep.cpuWriteBuf (st := s0) (slot := slot) (data := payload) rfl hlen
  have hw2 : LinearNvmeStep s1 s2 :=
    LinearNvmeStep.submitWrite (st := s1) (slot := slot) (cid := cidW) (lba := lba) rfl
  have hw3 : LinearNvmeStep s2 s3 :=
    LinearNvmeStep.ctrlExecWrite (st := s2) (slot := slot) (cid := cidW) (lba := lba)
      (addr := (regions slot).1) (len := (regions slot).2) (rest := []) rfl (by simp [s2, submitWriteState])
  have hw4 : LinearNvmeStep s3 sWrite :=
    LinearNvmeStep.reapCompletion (st := s3) (cid := cidW) (mSlot := some slot) (rest := []) rfl
      (fun _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  have hstepsW : LinearNvmeSteps s0 sWrite :=
    .step hw1 (.step hw2 (.step hw3 (.step hw4 (.refl sWrite))))
  have hsafeW : LinearDmaSafe sWrite := linearNvmeSteps_preserves_safe hsafe0 hstepsW
  have hpayEq : readBytes s2.hostMem (regions slot).1 (regions slot).2 = payload := by
    change readBytes (writeBytes initMem (regions slot).1 payload) (regions slot).1 (regions slot).2 = payload
    rw [← hlen]
    exact readBytes_writeBytes_same initMem (regions slot).1 payload hbufBound
  -- Phase 2: nvmeFlush
  let sf1 := submitFlushState sWrite cidF
  let sf2 := ctrlExecFlushState sf1 cidF []
  let sFlush := reapCompletionState sf2 none []
  have hf1 : LinearNvmeStep sWrite sf1 := LinearNvmeStep.submitFlush (st := sWrite) (cid := cidF)
  have hf2 : LinearNvmeStep sf1 sf2 :=
    LinearNvmeStep.ctrlExecFlush (st := sf1) (cid := cidF) (rest := []) rfl
  have hf3 : LinearNvmeStep sf2 sFlush :=
    LinearNvmeStep.reapCompletion (st := sf2) (cid := cidF) (mSlot := none) (rest := []) rfl
      (fun _ h => by cases h)
  have hstepsF : LinearNvmeSteps sWrite sFlush :=
    .step hf1 (.step hf2 (.step hf3 (.refl sFlush)))
  have hsafeF : LinearDmaSafe sFlush := linearNvmeSteps_preserves_safe hsafeW hstepsF
  have hflushSeq : nvmeFlushSeq cidF sWrite sFlush :=
    ⟨sf1, sf2, hf1, hf2, hf3, rfl, rfl, rfl, rfl⟩
  have htokFlush : sFlush.dmaTokens slot = .CpuOwned := by
    simp [sFlush, sf2, sf1, sWrite, reapCompletionState, ctrlExecFlushState, submitFlushState]
  have hnandDurable : (nvmePowerLoss sFlush).nandMedia lba = payload := by
    simp only [nvmePowerLoss, NvmeSystemState.init, sFlush, sf2, sf1, sWrite, s3,
      reapCompletionState, ctrlExecFlushState, submitFlushState, ctrlExecWriteState,
      flushCacheToNand, setVolatileCache_same]
    exact hpayEq
  -- Phase 3: Post-powerLoss Linear DMA Readback
  let sCrash := nvmePowerLoss sFlush
  have hsafeCrash : LinearDmaSafe sCrash := ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  let sr1 := submitReadState sCrash slot cidR lba
  let sr2 := ctrlExecReadState sr1 slot cidR lba (regions slot).1 (regions slot).2 []
  let sPostRead := reapCompletionState sr2 (some slot) []
  have hr1 : LinearNvmeStep sCrash sr1 :=
    LinearNvmeStep.submitRead (st := sCrash) (slot := slot) (cid := cidR) (lba := lba) rfl
  have hr2 : LinearNvmeStep sr1 sr2 :=
    LinearNvmeStep.ctrlExecRead (st := sr1) (slot := slot) (cid := cidR) (lba := lba)
      (addr := (regions slot).1) (len := (regions slot).2) (rest := []) rfl (by simp [sr1, submitReadState])
  have hr3 : LinearNvmeStep sr2 sPostRead :=
    LinearNvmeStep.reapCompletion (st := sr2) (cid := cidR) (mSlot := some slot) (rest := []) rfl
      (fun _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  have hstepsR : LinearNvmeSteps sCrash sPostRead :=
    .step hr1 (.step hr2 (.step hr3 (.refl sPostRead)))
  have hsafeR : LinearDmaSafe sPostRead := linearNvmeSteps_preserves_safe hsafeCrash hstepsR
  have hreadBack : readBytes sPostRead.hostMem (regions slot).1 payload.length = payload := by
    have hsec : (match sr1.volatileCache lba with | some bs => bs | none => sr1.nandMedia lba) = payload := by
      simpa [sr1, submitReadState, sCrash, nvmePowerLoss, NvmeSystemState.init] using hnandDurable
    have htake : (match sr1.volatileCache lba with | some bs => bs | none => sr1.nandMedia lba).take (regions slot).2 = payload := by
      rw [hsec, ← hlen, List.take_length]
    change readBytes (writeBytes sr1.hostMem (regions slot).1
      ((match sr1.volatileCache lba with | some bs => bs | none => sr1.nandMedia lba).take (regions slot).2))
      (regions slot).1 payload.length = payload
    rw [htake]
    exact readBytes_writeBytes_same sr1.hostMem (regions slot).1 payload hbufBound
  exact ⟨sWrite, sFlush, sPostRead, hstepsW, hstepsF, hflushSeq, hsafeW, hsafeF,
    hsafeF.1, htokFlush, hnandDurable, hstepsR, hsafeR, hsafeR.1,
    by simp [sPostRead, reapCompletionState], hreadBack⟩

/-! ## Section 4: Adversarial Counterexample Witnesses -/

/-- **Unflushed Write Lost on Power Loss Witness**:
    Performing a linear NVMe write WITHOUT `nvmeFlush` leaves the sector only
    in `volatileCache`; catastrophic `nvmePowerLoss` drops the write! -/
theorem nvme_unflushed_write_lost_on_power_loss :
    let regions : DmaSlotId → Word × Nat := fun _ => (IN_BASE, 4)
    let initNand : Lba → List (BitVec 8) := fun _ => [0#8, 0#8, 0#8, 0#8]
    let payload : List (BitVec 8) := [0xde#8, 0xad#8, 0xbe#8, 0xef#8]
    let s0 := NvmeSystemState.init (fun _ => 0#8) regions initNand 1 16
    ∃ sWrite : NvmeSystemState,
      LinearNvmeSteps s0 sWrite ∧
      sWrite.volatileCache 0 = some payload ∧
      (nvmePowerLoss sWrite).nandMedia 0 = [0#8, 0#8, 0#8, 0#8] ∧
      (nvmePowerLoss sWrite).nandMedia 0 ≠ payload := by
  let regions : DmaSlotId → Word × Nat := fun _ => (IN_BASE, 4)
  let initNand : Lba → List (BitVec 8) := fun _ => [0#8, 0#8, 0#8, 0#8]
  let payload : List (BitVec 8) := [0xde#8, 0xad#8, 0xbe#8, 0xef#8]
  let s0 := NvmeSystemState.init (fun _ => 0#8) regions initNand 1 16
  let s1 := { s0 with hostMem := writeBytes s0.hostMem IN_BASE payload }
  let s2 := submitWriteState s1 0 1 0
  let s3 := ctrlExecWriteState s2 0 1 0 IN_BASE 4 []
  let sWrite := reapCompletionState s3 (some 0) []
  have hw1 : LinearNvmeStep s0 s1 :=
    LinearNvmeStep.cpuWriteBuf (st := s0) (slot := 0) (data := payload) rfl rfl
  have hw2 : LinearNvmeStep s1 s2 :=
    LinearNvmeStep.submitWrite (st := s1) (slot := 0) (cid := 1) (lba := 0) rfl
  have hw3 : LinearNvmeStep s2 s3 :=
    LinearNvmeStep.ctrlExecWrite (st := s2) (slot := 0) (cid := 1) (lba := 0)
      (addr := IN_BASE) (len := 4) (rest := []) rfl (by simp [s2, submitWriteState])
  have hw4 : LinearNvmeStep s3 sWrite :=
    LinearNvmeStep.reapCompletion (st := s3) (cid := 1) (mSlot := some 0) (rest := []) rfl
      (fun _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  refine ⟨sWrite, .step hw1 (.step hw2 (.step hw3 (.step hw4 (.refl sWrite)))), ?_, rfl, by decide⟩
  have hrb : readBytes (writeBytes (fun _ => 0#8) IN_BASE payload) IN_BASE 4 = payload :=
    readBytes_writeBytes_same (fun _ => 0#8) IN_BASE payload (by decide)
  simpa [sWrite, s3, s2, s1, s0, reapCompletionState, ctrlExecWriteState, submitWriteState,
    NvmeSystemState.init, setVolatileCache_same] using congrArg some hrb

/-- Unchecked (non-linear) CPU buffer write that bypasses `CpuOwned` ownership,
    flagging a DMA race whenever `dmaTokens slot = .ControllerOwned`. -/
def uncheckedCpuWrite (st : NvmeSystemState) (slot : DmaSlotId) (data : List (BitVec 8)) :
    NvmeSystemState :=
  { st with
    hostMem := writeBytes st.hostMem (st.dmaRegions slot).1 data
    dmaRaceOccurred := st.dmaRaceOccurred || (st.dmaTokens slot == .ControllerOwned) }

/-- **Linear DMA Violation Witness**:
    Writing to a DMA buffer while its linear token is `ControllerOwned`
    (between `submitWrite` and `ctrlExecWrite`) triggers `dmaRaceOccurred = true`
    and violates `LinearDmaSafe`! -/
theorem nvme_cpu_write_while_controller_owned_races :
    let regions : DmaSlotId → Word × Nat := fun _ => (IN_BASE, 4)
    let initNand : Lba → List (BitVec 8) := fun _ => [0#8, 0#8, 0#8, 0#8]
    let s0 := NvmeSystemState.init (fun _ => 0#8) regions initNand 1 16
    ∃ sSubmitted : NvmeSystemState,
      LinearNvmeStep s0 sSubmitted ∧
      let sRaced := uncheckedCpuWrite sSubmitted 0 [1#8, 2#8, 3#8, 4#8]
      sRaced.dmaRaceOccurred = true ∧ ¬ LinearDmaSafe sRaced := by
  let regions : DmaSlotId → Word × Nat := fun _ => (IN_BASE, 4)
  let initNand : Lba → List (BitVec 8) := fun _ => [0#8, 0#8, 0#8, 0#8]
  let s0 := NvmeSystemState.init (fun _ => 0#8) regions initNand 1 16
  let sSubmitted := submitWriteState s0 0 1 0
  have hs : LinearNvmeStep s0 sSubmitted :=
    LinearNvmeStep.submitWrite (st := s0) (slot := 0) (cid := 1) (lba := 0) rfl
  refine ⟨sSubmitted, hs, ?_, ?_⟩
  · simp [uncheckedCpuWrite, sSubmitted, submitWriteState, s0, NvmeSystemState.init]; rfl
  · intro hsafe
    have hr := hsafe.1
    simp [uncheckedCpuWrite, sSubmitted, submitWriteState, s0, NvmeSystemState.init] at hr
    exact absurd hr (by decide)

end Wrela.Devices.Nvme
