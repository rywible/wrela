/-
  LinearDmaBufferProof.lean:
  v4 AC 3 — 6-kernel proof of `LinearUsageOk` single-use DMA buffer lifecycle
  (`acquire -> fill -> submit -> reclaim`), pairwise disjoint slot memory framing
  (`SepStar` / `writeCell_frame_safe`), slot conservation, and rejection of
  double-use and leak cheats (`specs/v4/linear_dma_buffer.wrela`). The history
  theorem covers arbitrary interleavings in the abstract ring model, not RV64 code.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Core.RelationsAndOwnership
import WrelaCore.Constitution.ExtendedSpec

namespace WrelaDomainTargets.LinearDmaBuffer

open WrelaCore.Semantics
open WrelaCore.Core.RelationsAndOwnership

def DMA_SLOTS : Nat := 8
def SLOT_CAP : Nat := 256
def DMA_RING_BASE : Nat := 0x50000000

/-- Ownership state of each DMA ring slot. -/
inductive SlotOwner where
  | free
  | hostOwned
  | deviceOwned
  deriving DecidableEq, BEq, Repr

/-- Single-use linear DMA buffer descriptor handle. -/
structure DmaBuf where
  slot     : Nat
  physAddr : Nat
  cap      : Nat
  usedLen  : Nat
  ticket   : Nat
  deriving DecidableEq, BEq, Repr

/-- 8-slot DMA ring controller state. -/
structure DmaRingState where
  owners     : Fin 8 → SlotOwner
  tickets    : Fin 8 → Nat
  nextTicket : Nat

/-- Initial DMA ring state: all 8 slots free, `nextTicket = 1`. -/
def DmaRingState.init : DmaRingState where
  owners     := fun _ => .free
  tickets    := fun _ => 0
  nextTicket := 1

/-- Count how many of the 8 DMA slots currently match ownership state `o`. -/
def countOwner (st : DmaRingState) (o : SlotOwner) : Nat :=
  ((List.finRange 8).filter (fun i => st.owners i == o)).length

/-- Exact slot-conservation invariant: every slot is in exactly one state (`free + host + device = 8`). -/
def RingInv (st : DmaRingState) : Prop :=
  countOwner st .free + countOwner st .hostOwned + countOwner st .deviceOwned = DMA_SLOTS ∧
  1 ≤ st.nextTicket ∧
  ∀ i, st.tickets i < st.nextTicket

/-- Pairwise disjointness of all 8 DMA ring slot physical memory regions. -/
theorem dma_ring_slots_pairwise_disjoint (i j : Nat) (_hi : i < DMA_SLOTS) (_hj : j < DMA_SLOTS)
    (hne : i ≠ j) :
    (DMA_RING_BASE + i * SLOT_CAP) + SLOT_CAP ≤ DMA_RING_BASE + j * SLOT_CAP ∨
    (DMA_RING_BASE + j * SLOT_CAP) + SLOT_CAP ≤ DMA_RING_BASE + i * SLOT_CAP := by
  unfold DMA_SLOTS SLOT_CAP DMA_RING_BASE at *
  by_cases h : i < j
  · left; omega
  · right; omega

/-- Helper: updating one slot in `Fin 8` preserves exact 3-way partition sum `= 8`. -/
private theorem countOwner_sum_eight (st : DmaRingState) :
    countOwner st .free + countOwner st .hostOwned + countOwner st .deviceOwned = 8 := by
  unfold countOwner
  suffices ∀ (xs : List (Fin 8)),
      (xs.filter (fun i => st.owners i == .free)).length +
      (xs.filter (fun i => st.owners i == .hostOwned)).length +
      (xs.filter (fun i => st.owners i == .deviceOwned)).length = xs.length by
    simpa [List.length_finRange] using this (List.finRange 8)
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hf : (SlotOwner.free == SlotOwner.free) = true := rfl
    have hh : (SlotOwner.hostOwned == SlotOwner.hostOwned) = true := rfl
    have hd : (SlotOwner.deviceOwned == SlotOwner.deviceOwned) = true := rfl
    have hfh : (SlotOwner.free == SlotOwner.hostOwned) = false := rfl
    have hfd : (SlotOwner.free == SlotOwner.deviceOwned) = false := rfl
    have hhf : (SlotOwner.hostOwned == SlotOwner.free) = false := rfl
    have hhd : (SlotOwner.hostOwned == SlotOwner.deviceOwned) = false := rfl
    have hdf : (SlotOwner.deviceOwned == SlotOwner.free) = false := rfl
    have hdh : (SlotOwner.deviceOwned == SlotOwner.hostOwned) = false := rfl
    cases h : st.owners x <;>
      simp [h, hf, hh, hd, hfh, hfd, hhf, hhd, hdf, hdh] <;> omega

theorem dma_ring_init_inv : RingInv DmaRingState.init :=
  ⟨countOwner_sum_eight DmaRingState.init, by decide, fun _ => Nat.zero_lt_one⟩

/-- Transition 1 (`acquire`): claim a `free` slot and mint a single-use linear `DmaBuf`. -/
def acquireSlot (st : DmaRingState) (slot : Fin 8) : Option (DmaRingState × DmaBuf) :=
  if st.owners slot == .free then
    let t := st.nextTicket
    let st' : DmaRingState :=
      { owners     := fun i => if i = slot then .hostOwned else st.owners i
        tickets    := fun i => if i = slot then t else st.tickets i
        nextTicket := t + 1 }
    let buf : DmaBuf :=
      { slot     := slot.val
        physAddr := DMA_RING_BASE + slot.val * SLOT_CAP
        cap      := SLOT_CAP
        usedLen  := 0
        ticket   := t }
    some (st', buf)
  else none

/-- A ticket authorizes this slot's region only, never an arbitrary address/capacity. -/
def DmaBuf.canonical (buf : DmaBuf) : Bool :=
  buf.physAddr == DMA_RING_BASE + buf.slot * SLOT_CAP && buf.cap == SLOT_CAP

/-- Transition 2 (`fill`): consume host-owned linear `DmaBuf`, populate `byteLen` bytes,
    and mint updated linear `DmaBuf`. -/
def fillBuf (st : DmaRingState) (buf : DmaBuf) (byteLen : Nat) : Option DmaBuf :=
  if h : buf.slot < 8 then
    let s : Fin 8 := ⟨buf.slot, h⟩
    if st.owners s == .hostOwned && st.tickets s == buf.ticket &&
       buf.canonical && 1 ≤ byteLen && byteLen ≤ buf.cap then
      some { buf with usedLen := byteLen }
    else none
  else none

/-- Transition 3 (`submit`): consume linear `DmaBuf` and transfer exclusive ownership to hardware. -/
def submitBuf (st : DmaRingState) (buf : DmaBuf) : Option (DmaRingState × Nat) :=
  if h : buf.slot < 8 then
    let s : Fin 8 := ⟨buf.slot, h⟩
    if st.owners s == .hostOwned && st.tickets s == buf.ticket &&
       buf.canonical && 1 ≤ buf.usedLen && buf.usedLen ≤ buf.cap then
      let st' : DmaRingState :=
        { st with owners := fun i => if i = s then .deviceOwned else st.owners i }
      some (st', buf.ticket)
    else none
  else none

/-- Transition 4 (`reclaim`): return completed `deviceOwned` slot back to `free`. -/
def reclaimSlot (st : DmaRingState) (slot : Fin 8) (ticket : Nat) : Option DmaRingState :=
  if st.owners slot == .deviceOwned && st.tickets slot == ticket then
    some { st with
      owners  := fun i => if i = slot then .free else st.owners i
      tickets := fun i => if i = slot then 0 else st.tickets i }
  else none

/-- End-to-end linear DMA buffer lifecycle theorem (`acquire -> fill -> submit -> reclaim`):
    for EVERY free slot `slot : Fin 8` and valid payload length `1 ≤ byteLen ≤ 256`:
    1. The submitted ticket matches the acquired one and is stale after reclaim,
    2. Every transition succeeds and preserves `RingInv` (exact 8-slot conservation),
    3. After `reclaim`, the slot returns to `free`, other slots are untouched, and `nextTicket` advances. -/
theorem linear_dma_lifecycle_verified (st : DmaRingState) (slot : Fin 8) (byteLen : Nat)
    (hinv : RingInv st) (hfree : st.owners slot = .free)
    (hlen1 : 1 ≤ byteLen) (hlen2 : byteLen ≤ SLOT_CAP) :
    ∃ (st1 : DmaRingState) (buf1 buf2 : DmaBuf) (st2 : DmaRingState) (ticket : Nat) (st3 : DmaRingState),
      LinearUsageOk [(buf1.ticket, { base := .handle, qty := .one, sec := .pub })] [ticket] .pub ∧
      buf2.ticket = ticket ∧ ticket < st3.nextTicket ∧
      acquireSlot st slot = some (st1, buf1) ∧ RingInv st1 ∧
      fillBuf st1 buf1 byteLen = some buf2 ∧
      submitBuf st1 buf2 = some (st2, ticket) ∧ RingInv st2 ∧
      reclaimSlot st2 slot ticket = some st3 ∧ RingInv st3 ∧
      st3.owners slot = .free ∧
      st3.nextTicket = st.nextTicket + 1 ∧
      (∀ other : Fin 8, other ≠ slot → st3.owners other = st.owners other) := by
  have hlin := linear_single_use_ok st.nextTicket .handle .pub .pub trivial
  let st1 : DmaRingState :=
    { owners     := fun i => if i = slot then .hostOwned else st.owners i
      tickets    := fun i => if i = slot then st.nextTicket else st.tickets i
      nextTicket := st.nextTicket + 1 }
  let buf1 : DmaBuf :=
    { slot := slot.val, physAddr := DMA_RING_BASE + slot.val * SLOT_CAP,
      cap := SLOT_CAP, usedLen := 0, ticket := st.nextTicket }
  let buf2 : DmaBuf := { buf1 with usedLen := byteLen }
  let st2 : DmaRingState :=
    { st1 with owners := fun i => if i = slot then .deviceOwned else st1.owners i }
  let st3 : DmaRingState :=
    { st2 with
      owners  := fun i => if i = slot then .free else st2.owners i
      tickets := fun i => if i = slot then 0 else st2.tickets i }
  have hacq : acquireSlot st slot = some (st1, buf1) := by
    unfold acquireSlot
    rw [hfree]
    rfl
  have hfill : fillBuf st1 buf1 byteLen = some buf2 := by
    unfold fillBuf
    dsimp only [DmaBuf.canonical, buf1, buf2, st1]
    simp only [slot.isLt, ↓reduceDIte, ↓reduceIte, beq_self_eq_true,
               decide_eq_true hlen1, decide_eq_true hlen2]
    rfl
  have hsub : submitBuf st1 buf2 = some (st2, st.nextTicket) := by
    unfold submitBuf
    dsimp only [DmaBuf.canonical, buf1, buf2, st1, st2]
    simp only [slot.isLt, ↓reduceDIte, ↓reduceIte, beq_self_eq_true,
               decide_eq_true hlen1, decide_eq_true hlen2]
    rfl
  have hrec : reclaimSlot st2 slot st.nextTicket = some st3 := by
    unfold reclaimSlot
    dsimp only [st2, st1, st3]
    simp only [↓reduceIte, beq_self_eq_true]
    rfl
  have fresh : ∀ i, st1.tickets i < st1.nextTicket := by
    intro i
    dsimp [st1]
    split
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hinv.2.2 i)
  have fresh3 : ∀ i, st3.tickets i < st3.nextTicket := by
    intro i
    dsimp only [st3]
    split
    · exact Nat.succ_pos _
    · exact fresh i
  refine ⟨st1, buf1, buf2, st2, st.nextTicket, st3, hlin, rfl, Nat.lt_succ_self _,
    hacq, ⟨countOwner_sum_eight st1, Nat.succ_pos _, fresh⟩,
    hfill, hsub, ⟨countOwner_sum_eight st2, Nat.succ_pos _, fresh⟩,
    hrec, ⟨countOwner_sum_eight st3, Nat.succ_pos _, fresh3⟩,
    by simp [st3], rfl, ?_⟩
  intro other hne
  simp [st3, st2, st1, hne]

/-- An arbitrary finite interleaving of successful calls. The logs (newest first)
    contain the actual acquire and submit results. Fill is read-only on the ring;
    submit is allowed to present *any* descriptor, not just the last fill result. -/
inductive RingHistory : DmaRingState → List Nat → List Nat → Prop where
  | init : RingHistory .init [] []
  | acquire {s post issued sent i b} : RingHistory s issued sent →
      acquireSlot s i = some (post, b) → RingHistory post (b.ticket :: issued) sent
  | submit {s post issued sent b ticket} : RingHistory s issued sent →
      submitBuf s b = some (post, ticket) → RingHistory post issued (ticket :: sent)
  | reclaim {s post issued sent i ticket} : RingHistory s issued sent →
      reclaimSlot s i ticket = some post → RingHistory post issued sent

def hostTicket (s : DmaRingState) (i : Fin 8) : Option Nat :=
  if s.owners i == .hostOwned then some (s.tickets i) else none

def hostTickets (s : DmaRingState) := (List.finRange 8).filterMap (hostTicket s)

-- Isolate one slot in the inventory and cancel all unaffected slots.
private theorem ticket_update {s post : DmaRingState} (i : Fin 8)
    {before after : Option Nat} (old : hostTicket s i = before) (new : hostTicket post i = after)
    (frame : ∀ j, j ≠ i → hostTicket post j = hostTicket s j) :
    (before.toList ++ hostTickets post).Perm (after.toList ++ hostTickets s) := by
  have perm := List.perm_cons_erase (List.mem_finRange i)
  have rest : ∀ l : List (Fin 8), i ∉ l → l.filterMap (hostTicket post) = l.filterMap (hostTicket s) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons j l ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      rw [List.filterMap_cons, List.filterMap_cons, frame j (Ne.symm h.1), ih h.2]
  have p := (perm.filterMap (hostTicket post)).append_left before.toList
  have q := (perm.filterMap (hostTicket s)).append_left after.toList
  refine p.trans (List.Perm.trans ?_ q.symm)
  rw [List.filterMap_cons, List.filterMap_cons, new, old, rest _ (List.nodup_finRange 8).not_mem_erase]
  cases before <;> cases after <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

/-- Exact ticket conservation, not just a count of slot owners: every ticket issued
    is either still held by one host slot or has been submitted once, never both. -/
theorem dma_history_conservation {s issued sent} (h : RingHistory s issued sent) :
    issued.Nodup ∧ (∀ t ∈ issued, t < s.nextTicket) ∧ issued.Perm (sent ++ hostTickets s) := by
  induction h with
  | init => exact ⟨by simp, by simp, by decide⟩
  | @acquire s post issued sent i b _ run ih =>
    obtain ⟨nd, fresh, balance⟩ := ih
    unfold acquireSlot at run
    split at run <;> try contradiction
    rename_i free
    cases run
    have old : hostTicket s i = none := by
      unfold hostTicket
      cases h : s.owners i <;> rw [h] at free <;> first | rfl | contradiction
    refine ⟨List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl _ (fresh _ mem), nd⟩, ?_, ?_⟩
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (fresh _ mem)
    · refine (balance.cons _).trans (List.perm_middle.symm.trans (List.Perm.append_left _ ?_))
      exact (ticket_update i old (post := _) (after := some s.nextTicket)
        (by simp [hostTicket]; rfl) (fun j ne => by simp [hostTicket, ne])).symm
  | @submit s post issued sent b ticket _ run ih =>
    obtain ⟨nd, fresh, balance⟩ := ih
    unfold submitBuf at run
    split at run <;> try contradiction
    rename_i hs
    dsimp only at run
    split at run <;> try contradiction
    rename_i guards
    cases run
    have old : hostTicket s ⟨b.slot, hs⟩ = some b.ticket := by
      simp only [Bool.and_eq_true, beq_iff_eq] at guards
      simp [hostTicket, guards.1.1.1.1, guards.1.1.1.2]
    refine ⟨nd, fresh, balance.trans ((List.Perm.append_left sent ?_).trans List.perm_middle)⟩
    exact (ticket_update _ old (post := _) (after := none)
      (by simp [hostTicket]; rfl) (fun j ne => by simp [hostTicket, ne])).symm
  | @reclaim s post issued sent i ticket _ run ih =>
    obtain ⟨nd, fresh, balance⟩ := ih
    unfold reclaimSlot at run
    split at run <;> try contradiction
    rename_i guards
    cases run
    have old : hostTicket s i = none := by
      have device := (Bool.and_eq_true _ _).mp guards |>.1
      unfold hostTicket
      cases h : s.owners i <;> rw [h] at device <;> first | rfl | contradiction
    refine ⟨nd, fresh, balance.trans (List.Perm.append_left sent ?_)⟩
    exact (ticket_update i old (post := _) (after := none)
      (by simp [hostTicket]; rfl) (fun j ne => by simp [hostTicket, ne])).symm

/-- Outstanding ownership is not a leak: the exact linear context splits into
    committed submissions and the handles carried forward to the next call. -/
theorem dma_history_linear {s issued sent} (h : RingHistory s issued sent) :
    LinearUsageOk (issued.map (fun t => (t, { base := .handle, qty := .one, sec := .pub })))
      (sent ++ hostTickets s) .pub := by
  obtain ⟨nd, _, balance⟩ := dma_history_conservation h
  refine ⟨by simpa [List.map_map, Function.comp_def] using nd, ?_, ?_⟩
  · intro t mem
    refine ⟨⟨_, List.mem_map.mpr ⟨t, balance.mem_iff.mpr mem, rfl⟩⟩, ?_⟩
    intro ty ht
    obtain ⟨_, _, eq⟩ := List.mem_map.mp ht
    cases eq
    trivial
  · intro entry mem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
    left
    apply (countUsageQty_one_iff t _).mpr
    rw [← balance.count_eq, (List.perm_cons_erase ht).count_eq, List.count_cons_self,
        List.count_eq_zero_of_not_mem nd.not_mem_erase]

theorem dma_submitted_once {s issued sent} (h : RingHistory s issued sent)
    {ticket : Nat} (mem : ticket ∈ sent) : sent.count ticket = 1 ∧ ticket ∉ hostTickets s := by
  have issuedMem := (dma_history_conservation h).2.2.mem_iff.mpr (List.mem_append_left _ mem)
  have count := (dma_history_linear h).exactly_once
    (List.mem_map.mpr ⟨ticket, issuedMem, rfl⟩) rfl
  rw [List.count_append] at count
  have pos := List.count_pos_iff.mpr mem
  exact ⟨by omega, fun held => by have := List.count_pos_iff.mpr held; omega⟩

theorem dma_bad_descriptor_rejected (s : DmaRingState) (b : DmaBuf) (bad : b.canonical = false) :
    submitBuf s b = none ∧ ∀ len, fillBuf s b len = none := by
  simp [submitBuf, fillBuf, bad]

/-- Successful transfer excludes every alias of the slot, not just the literal
    descriptor used by the caller. This is a property of the actual transition. -/
theorem dma_submit_excludes_reuse {st post : DmaRingState} {buf : DmaBuf} {ticket : Nat}
    (sent : submitBuf st buf = some (post, ticket)) (other : DmaBuf) (same : other.slot = buf.slot) :
    submitBuf post other = none ∧ ∀ len, fillBuf post other len = none := by
  unfold submitBuf at sent
  split at sent <;> try contradiction
  rename_i inBounds
  dsimp only at sent
  split at sent <;> try contradiction
  cases sent
  have device : (SlotOwner.deviceOwned == SlotOwner.hostOwned) = false := rfl
  simp [submitBuf, fillBuf, same, inBounds, device]

/-- After ownership returns to the host, the previous ticket cannot be submitted. -/
theorem dma_reacquire_rejects_stale {st post : DmaRingState} {slot : Fin 8} {fresh : DmaBuf}
    (acq : acquireSlot st slot = some (post, fresh))
    (old : DmaBuf) (same : old.slot = slot.val) (stale : old.ticket < st.nextTicket) :
    submitBuf post old = none := by
  unfold acquireSlot at acq
  split at acq <;> try contradiction
  cases acq
  have ne : st.nextTicket ≠ old.ticket := Nat.ne_of_gt stale
  simp [submitBuf, same, slot.isLt, ne]

/-- Separation-logic frame safety for DMA slot payload writes (`SepStar` + `writeCell_frame_safe`):
    writing word `val` into slot `slot`'s buffer preserves ANY disjoint frame assertion `R`
    (such as all other 7 DMA slots) untouched! -/
theorem linear_dma_fill_frame_safe (slot : Fin 8) (wordOff : Nat) (v0 val : U64) (R : HeapPred)
    (inBounds : wordOff < SLOT_CAP / 8) :
    let base := DMA_RING_BASE + slot.val * SLOT_CAP
    let addr := base + 8 * wordOff
    base ≤ addr ∧ addr + 8 ≤ base + SLOT_CAP ∧
    HoareTriple (SepStar (PointsTo addr v0) R) (writeCellCmd addr val) (SepStar (PointsTo addr val) R) := by
  intro base addr
  exact ⟨Nat.le_add_right _ _, by unfold addr; omega, writeCell_frame_safe addr v0 val R⟩

/-- Adversarial cheat rejection theorem 1: double-use (`[slot, slot]`) of a linear `DmaBuf`
    handle (`Qty.one`) is mathematically impossible under `LinearUsageOk`. -/
theorem dma_double_use_impossible (slot : Nat) :
    ¬ LinearUsageOk [(slot, { base := .handle, qty := .one, sec := .pub })] [slot, slot] .pub :=
  linear_double_use_rejected [(slot, { base := .handle, qty := .one, sec := .pub })]
    slot { base := .handle, qty := .one, sec := .pub } [slot, slot] .pub
    (List.Mem.head []) rfl (by simp)

/-- Adversarial cheat rejection theorem 2: leaking / dropping a linear `DmaBuf` handle unused (`[]`)
    is mathematically impossible under `LinearUsageOk`. -/
theorem dma_leak_impossible (slot : Nat) :
    ¬ LinearUsageOk [(slot, { base := .handle, qty := .one, sec := .pub })] [] .pub :=
  linear_leak_rejected [(slot, { base := .handle, qty := .one, sec := .pub })]
    slot { base := .handle, qty := .one, sec := .pub } [] .pub
    (List.Mem.head []) rfl (by simp)

end WrelaDomainTargets.LinearDmaBuffer
