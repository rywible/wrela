/-
  SessionEscrowProof.lean:
  v4 AC 3 — Complete 6-kernel verified multiparty session protocol proof & live RV64IM
  machine binary (`session_escrow.bin`) matching `specs/v4/session_escrow.wrela`.

  Proves:
    1. Exact value conservation (`buyer_bal + seller_bal + escrow_bal == 1000`),
       phase-escrow consistency, and progress preconditions (`EscrowInv`) at `init`
       and preserved across ALL 6 role-guarded protocol steps (`fund`, `ship`,
       `confirm_delivery`, `timeout_refund`, `open_dispute`, `arbitrate`).
    2. Deadlock-freedom & settlement liveness (`escrow_progress_to_terminal`): from ANY
       non-terminal state satisfying `EscrowInv`, there exists a finite accepting sequence
       of `<= 3` protocol steps reaching `Released` or `Refunded` with `escrow_bal == 0`.
    3. Exact symbolic RV64IM execution of `sessionEscrowWords` (116 words) across ALL
       6 protocol commands (`cmd = 0..5`) plus unknown-command rejects, proving exact
       `postState`, exact `EFFECT_BASE` `EffectRecord`s (`escrow_locked`, `shipment_posted`,
       `escrow_settled`), atomic zero-effect rollback on reject, AND deployment budgets
       (`steps ≤ 256`, `effects ≤ 2`).

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaDomainTargets.SessionEscrow

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.RelationsAndOwnership

/-- Exact 116-word RV64IM binary matching `cas_seed/domain_target_proofs/bins/session_escrow.bin`. -/
def sessionEscrowWords : List InstWord :=
  [ 0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x02053e83#32
  , 0x02853f03#32, 0x04061463#32, 0x18029663#32, 0x18068463#32, 0x18d36263#32
  , 0x18070063#32, 0xfff00f93#32, 0x17f70c63#32, 0x40d30333#32, 0x00068e13#32
  , 0x00070f13#32, 0x00100293#32, 0x0008b023#32, 0x00d8b423#32, 0x00e8b823#32
  , 0x0008bc23#32, 0x00000413#32, 0x00100493#32, 0x1240006f#32, 0x00100f93#32
  , 0x03f61863#32, 0x15f29063#32, 0x12068e63#32, 0x00068e93#32, 0x00200293#32
  , 0x01f8b023#32, 0x00d8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000413#32
  , 0x00100493#32, 0x0f00006f#32, 0x00200f93#32, 0x03f61863#32, 0x11f29663#32
  , 0x000e0413#32, 0x008383b3#32, 0x00000e13#32, 0x00400293#32, 0x00100493#32
  , 0x01f8b023#32, 0x0098b423#32, 0x0088b823#32, 0x0008bc23#32, 0x0bc0006f#32
  , 0x00300f93#32, 0x03f61e63#32, 0x00100f93#32, 0x0df29a63#32, 0x0de6e863#32
  , 0x000e0413#32, 0x00830333#32, 0x00000e13#32, 0x00500293#32, 0x00200f93#32
  , 0x01f8b023#32, 0x0008b423#32, 0x0088b823#32, 0x0008bc23#32, 0x00100493#32
  , 0x07c0006f#32, 0x00400f93#32, 0x01f61e63#32, 0x00200f93#32, 0x09f29a63#32
  , 0x00300293#32, 0x00000413#32, 0x00000493#32, 0x05c0006f#32, 0x00500f93#32
  , 0x07f61e63#32, 0x00300f93#32, 0x07f29a63#32, 0x000e0413#32, 0x00000e13#32
  , 0x00200f93#32, 0x00100493#32, 0x02068063#32, 0x008383b3#32, 0x00400293#32
  , 0x01f8b023#32, 0x0098b423#32, 0x0088b823#32, 0x0008bc23#32, 0x01c0006f#32
  , 0x00830333#32, 0x00500293#32, 0x01f8b023#32, 0x0008b423#32, 0x0088b823#32
  , 0x0008bc23#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32
  , 0x03d83023#32, 0x03e83423#32, 0x00000513#32, 0x00040593#32, 0x00048613#32
  , 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32
  , 0x03d83023#32, 0x03e83423#32, 0x00100513#32, 0x00000593#32, 0x00000613#32
  , 0x00008067#32 ]

def INITIAL_TOTAL : Nat := 1000
def ESCROW_STEP_BUDGET : Nat := 256
def ESCROW_EFFECT_BUDGET : Nat := 2

def PHASE_INIT     : Word := 0#64
def PHASE_FUNDED   : Word := 1#64
def PHASE_SHIPPED  : Word := 2#64
def PHASE_DISPUTED : Word := 3#64
def PHASE_RELEASED : Word := 4#64
def PHASE_REFUNDED : Word := 5#64

/-- 6-word durable protocol state matching `specs/v4/session_escrow.wrela`. -/
structure EscrowState where
  phase      : Word
  buyerBal   : Word
  sellerBal  : Word
  escrowBal  : Word
  itemDigest : Word
  deadline   : Word
  deriving DecidableEq, BEq, Repr

def EscrowState.toList (st : EscrowState) : List Word :=
  [st.phase, st.buyerBal, st.sellerBal, st.escrowBal, st.itemDigest, st.deadline]

def escrowInitState : EscrowState :=
  { phase := PHASE_INIT, buyerBal := 1000#64, sellerBal := 0#64,
    escrowBal := 0#64, itemDigest := 0#64, deadline := 0#64 }

def isTerminalPhase (ph : Word) : Prop :=
  ph = PHASE_RELEASED ∨ ph = PHASE_REFUNDED

/-- Complete constitutional invariant matching all 7 state invariants of `specs/v4/session_escrow.wrela`. -/
def EscrowInv (st : EscrowState) : Prop :=
  st.phase.toNat ≤ 5 ∧
  st.buyerBal.toNat + st.sellerBal.toNat + st.escrowBal.toNat = INITIAL_TOTAL ∧
  ((st.phase = PHASE_INIT ∨ st.phase = PHASE_RELEASED ∨ st.phase = PHASE_REFUNDED) →
    st.escrowBal = 0#64) ∧
  ((st.phase = PHASE_FUNDED ∨ st.phase = PHASE_SHIPPED ∨ st.phase = PHASE_DISPUTED) →
    0 < st.escrowBal.toNat) ∧
  (st.phase = PHASE_INIT → 0 < st.buyerBal.toNat) ∧
  (st.phase = PHASE_FUNDED → 0 < st.deadline.toNat ∧ st.deadline.toNat < 2 ^ 64 - 1) ∧
  (st.phase = PHASE_SHIPPED → st.itemDigest ≠ 0#64)

/-- Effect constructors matching `specs/v4/session_escrow.wrela`. -/
def effEscrowLocked (amount ttl : Word) : EffectRecord :=
  { tag := 0#64, arg0 := amount, arg1 := ttl, arg2 := 0#64 }

def effShipmentPosted (digest : Word) : EffectRecord :=
  { tag := 1#64, arg0 := digest, arg1 := 0#64, arg2 := 0#64 }

def effEscrowSettled (recipientRole amount : Word) : EffectRecord :=
  { tag := 2#64, arg0 := recipientRole, arg1 := amount, arg2 := 0#64 }

/-- Pure protocol step relation matching all 6 role-guarded steps of `specs/v4/session_escrow.wrela`. -/
def escrowStep (st : EscrowState) (cmd a0 a1 : Word) : Option (EscrowState × Word × List EffectRecord) :=
  if cmd = 0#64 then
    -- fund(amount=a0, ttl=a1)
    if st.phase = PHASE_INIT ∧ a0 ≠ 0#64 ∧ a0.toNat ≤ st.buyerBal.toNat ∧
       a1 ≠ 0#64 ∧ a1 ≠ 0xffffffffffffffff#64 then
      some ({ st with phase := PHASE_FUNDED, buyerBal := st.buyerBal - a0,
                      escrowBal := a0, deadline := a1 },
            0#64, [effEscrowLocked a0 a1])
    else none
  else if cmd = 1#64 then
    -- ship(digest=a0)
    if st.phase = PHASE_FUNDED ∧ a0 ≠ 0#64 then
      some ({ st with phase := PHASE_SHIPPED, itemDigest := a0 },
            0#64, [effShipmentPosted a0])
    else none
  else if cmd = 2#64 then
    -- confirm_delivery()
    if st.phase = PHASE_SHIPPED then
      some ({ st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal,
                      escrowBal := 0#64 },
            st.escrowBal, [effEscrowSettled 1#64 st.escrowBal])
    else none
  else if cmd = 3#64 then
    -- timeout_refund(now=a0)
    if st.phase = PHASE_FUNDED ∧ st.deadline.toNat ≤ a0.toNat then
      some ({ st with phase := PHASE_REFUNDED, buyerBal := st.buyerBal + st.escrowBal,
                      escrowBal := 0#64 },
            st.escrowBal, [effEscrowSettled 0#64 st.escrowBal])
    else none
  else if cmd = 4#64 then
    -- open_dispute()
    if st.phase = PHASE_SHIPPED then
      some ({ st with phase := PHASE_DISPUTED }, 0#64, [])
    else none
  else if cmd = 5#64 then
    -- arbitrate(award_seller=a0)
    if st.phase = PHASE_DISPUTED then
      if a0 ≠ 0#64 then
        some ({ st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal,
                        escrowBal := 0#64 },
              st.escrowBal, [effEscrowSettled 1#64 st.escrowBal])
      else
        some ({ st with phase := PHASE_REFUNDED, buyerBal := st.buyerBal + st.escrowBal,
                        escrowBal := 0#64 },
              st.escrowBal, [effEscrowSettled 0#64 st.escrowBal])
    else none
  else none

/-- 1. Initial state satisfies `EscrowInv`. -/
theorem escrow_init_inv : EscrowInv escrowInitState := by
  refine ⟨by decide, by decide, fun _ => rfl, ?_, by decide, ?_, ?_⟩
  · intro h; rcases h with h | h | h <;> cases h
  · intro h; cases h
  · intro h; cases h

/-- 2. Every accepting transition of `escrowStep` strictly preserves `EscrowInv`
       (value conservation, phase-escrow lock, and all progress preconditions). -/
theorem escrow_step_preserves_inv (st st' : EscrowState) (cmd a0 a1 rep : Word)
    (effs : List EffectRecord)
    (hinv : EscrowInv st) (hstep : escrowStep st cmd a0 a1 = some (st', rep, effs)) :
    EscrowInv st' ∧ effs.length ≤ ESCROW_EFFECT_BUDGET := by
  rcases hinv with ⟨hph, hsum, hzero, hpos, hinit, hfund, hship⟩
  unfold escrowStep at hstep
  by_cases hc0 : cmd = 0#64
  · simp only [hc0, ↓reduceIte] at hstep
    split at hstep
    · rename_i hg
      rcases hg with ⟨hpi, ha0nz, ha0le, ha1nz, ha1max⟩
      cases hstep
      have ha0pos : 0 < a0.toNat := by
        have hnz : a0.toNat ≠ 0 := fun h0 => ha0nz (BitVec.eq_of_toNat_eq h0)
        omega
      have ha1pos : 0 < a1.toNat := by
        have hnz : a1.toNat ≠ 0 := fun h0 => ha1nz (BitVec.eq_of_toNat_eq h0)
        omega
      have ha1lt : a1.toNat < 2 ^ 64 - 1 := by
        have hlt := a1.isLt
        have hne : a1.toNat ≠ 2 ^ 64 - 1 := fun hm => ha1max (BitVec.eq_of_toNat_eq hm)
        omega
      have hsub : (st.buyerBal - a0).toNat = st.buyerBal.toNat - a0.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr ha0le)]
      have hesc0 : st.escrowBal = 0#64 := hzero (Or.inl hpi)
      have hescNat : st.escrowBal.toNat = 0 := by rw [hesc0]; rfl
      refine ⟨⟨by change PHASE_FUNDED.toNat ≤ 5; decide,
               by change (st.buyerBal - a0).toNat + st.sellerBal.toNat + a0.toNat = INITIAL_TOTAL
                  rw [hsub]; unfold INITIAL_TOTAL at hsum ⊢; omega, ?_, ?_, ?_, ?_, ?_⟩,
              by simp [ESCROW_EFFECT_BUDGET]⟩
      · intro h; rcases h with h | h | h <;> cases h
      · intro _; exact ha0pos
      · intro h; cases h
      · intro _; exact ⟨ha1pos, ha1lt⟩
      · intro h; cases h
    · cases hstep
  · simp only [hc0, ↓reduceIte] at hstep
    by_cases hc1 : cmd = 1#64
    · simp only [hc1, ↓reduceIte] at hstep
      split at hstep
      · rename_i hg; rcases hg with ⟨hpf, ha0nz⟩; cases hstep
        refine ⟨⟨by change PHASE_SHIPPED.toNat ≤ 5; decide, hsum, ?_, ?_, ?_, ?_, ?_⟩,
                by simp [ESCROW_EFFECT_BUDGET]⟩
        · intro h; rcases h with h | h | h <;> cases h
        · intro _; exact hpos (Or.inl hpf)
        · intro h; cases h
        · intro h; cases h
        · intro _; exact ha0nz
      · cases hstep
    · simp only [hc1, ↓reduceIte] at hstep
      by_cases hc2 : cmd = 2#64
      · simp only [hc2, ↓reduceIte] at hstep
        split at hstep
        · rename_i hps; cases hstep
          have hadd : (st.sellerBal + st.escrowBal).toNat = st.sellerBal.toNat + st.escrowBal.toNat := by
            rw [BitVec.toNat_add]; unfold INITIAL_TOTAL at hsum; omega
          refine ⟨⟨by change PHASE_RELEASED.toNat ≤ 5; decide,
                   by change st.buyerBal.toNat + (st.sellerBal + st.escrowBal).toNat + (0#64 : Word).toNat = INITIAL_TOTAL
                      rw [hadd]; unfold INITIAL_TOTAL at hsum ⊢; simp; omega, ?_, ?_, ?_, ?_, ?_⟩,
                  by simp [ESCROW_EFFECT_BUDGET]⟩
          · intro _; rfl
          · intro h; rcases h with h | h | h <;> cases h
          · intro h; cases h
          · intro h; cases h
          · intro h; cases h
        · cases hstep
      · simp only [hc2, ↓reduceIte] at hstep
        by_cases hc3 : cmd = 3#64
        · simp only [hc3, ↓reduceIte] at hstep
          split at hstep
          · rename_i hg; cases hstep
            have hadd : (st.buyerBal + st.escrowBal).toNat = st.buyerBal.toNat + st.escrowBal.toNat := by
              rw [BitVec.toNat_add]; unfold INITIAL_TOTAL at hsum; omega
            refine ⟨⟨by change PHASE_REFUNDED.toNat ≤ 5; decide,
                     by change (st.buyerBal + st.escrowBal).toNat + st.sellerBal.toNat + (0#64 : Word).toNat = INITIAL_TOTAL
                        rw [hadd]; unfold INITIAL_TOTAL at hsum ⊢; simp; omega, ?_, ?_, ?_, ?_, ?_⟩,
                    by simp [ESCROW_EFFECT_BUDGET]⟩
            · intro _; rfl
            · intro h; rcases h with h | h | h <;> cases h
            · intro h; cases h
            · intro h; cases h
            · intro h; cases h
          · cases hstep
        · simp only [hc3, ↓reduceIte] at hstep
          by_cases hc4 : cmd = 4#64
          · simp only [hc4, ↓reduceIte] at hstep
            split at hstep
            · rename_i hps; cases hstep
              refine ⟨⟨by change PHASE_DISPUTED.toNat ≤ 5; decide, hsum, ?_, ?_, ?_, ?_, ?_⟩,
                      by simp [ESCROW_EFFECT_BUDGET]⟩
              · intro h; rcases h with h | h | h <;> cases h
              · intro _; exact hpos (Or.inr (Or.inl hps))
              · intro h; cases h
              · intro h; cases h
              · intro h; cases h
            · cases hstep
          · simp only [hc4, ↓reduceIte] at hstep
            by_cases hc5 : cmd = 5#64
            · simp only [hc5, ↓reduceIte] at hstep
              split at hstep
              · rename_i hpd
                split at hstep
                · cases hstep
                  have hadd : (st.sellerBal + st.escrowBal).toNat = st.sellerBal.toNat + st.escrowBal.toNat := by
                    rw [BitVec.toNat_add]; unfold INITIAL_TOTAL at hsum; omega
                  refine ⟨⟨by change PHASE_RELEASED.toNat ≤ 5; decide,
                           by change st.buyerBal.toNat + (st.sellerBal + st.escrowBal).toNat + (0#64 : Word).toNat = INITIAL_TOTAL
                              rw [hadd]; unfold INITIAL_TOTAL at hsum ⊢; simp; omega, ?_, ?_, ?_, ?_, ?_⟩,
                          by simp [ESCROW_EFFECT_BUDGET]⟩
                  · intro _; rfl
                  · intro h; rcases h with h | h | h <;> cases h
                  · intro h; cases h
                  · intro h; cases h
                  · intro h; cases h
                · cases hstep
                  have hadd : (st.buyerBal + st.escrowBal).toNat = st.buyerBal.toNat + st.escrowBal.toNat := by
                    rw [BitVec.toNat_add]; unfold INITIAL_TOTAL at hsum; omega
                  refine ⟨⟨by change PHASE_REFUNDED.toNat ≤ 5; decide,
                           by change (st.buyerBal + st.escrowBal).toNat + st.sellerBal.toNat + (0#64 : Word).toNat = INITIAL_TOTAL
                              rw [hadd]; unfold INITIAL_TOTAL at hsum ⊢; simp; omega, ?_, ?_, ?_, ?_, ?_⟩,
                          by simp [ESCROW_EFFECT_BUDGET]⟩
                  · intro _; rfl
                  · intro h; rcases h with h | h | h <;> cases h
                  · intro h; cases h
                  · intro h; cases h
                  · intro h; cases h
              · cases hstep
            · simp only [hc5, ↓reduceIte] at hstep; cases hstep

/-- 3. Protocol deadlock-freedom & settlement liveness (`eventually(Released || Refunded)`):
       from ANY valid state `st`, there exists a sequence of `≤ 2` accepting steps reaching a
       terminal settled state satisfying `EscrowInv` with `escrowBal = 0`. -/
theorem escrow_progress_to_terminal (st : EscrowState) (hinv : EscrowInv st) :
    (isTerminalPhase st.phase ∧ st.escrowBal = 0#64) ∨
    (∃ cmd a0 a1 st1 rep effs,
      escrowStep st cmd a0 a1 = some (st1, rep, effs) ∧
      EscrowInv st1 ∧ isTerminalPhase st1.phase ∧ st1.escrowBal = 0#64) ∨
    (∃ cmd1 a01 a11 st1 rep1 effs1 cmd2 a02 a12 st2 rep2 effs2,
      escrowStep st cmd1 a01 a11 = some (st1, rep1, effs1) ∧
      escrowStep st1 cmd2 a02 a12 = some (st2, rep2, effs2) ∧
      EscrowInv st2 ∧ isTerminalPhase st2.phase ∧ st2.escrowBal = 0#64) := by
  have hph := hinv.1
  have hcases : st.phase = PHASE_INIT ∨ st.phase = PHASE_FUNDED ∨ st.phase = PHASE_SHIPPED ∨
                st.phase = PHASE_DISPUTED ∨ st.phase = PHASE_RELEASED ∨ st.phase = PHASE_REFUNDED := by
    have hlt := hph
    have : st.phase.toNat = 0 ∨ st.phase.toNat = 1 ∨ st.phase.toNat = 2 ∨
           st.phase.toNat = 3 ∨ st.phase.toNat = 4 ∨ st.phase.toNat = 5 := by omega
    rcases this with h | h | h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hcases with hp | hp | hp | hp | hp | hp
  · -- Init -> fund(1, 10) -> timeout_refund(10) -> Refunded (2 steps)
    right; right
    have hbuy : 0 < st.buyerBal.toNat := hinv.2.2.2.2.1 hp
    have h1 : escrowStep st 0#64 1#64 10#64 = some
        ({ st with phase := PHASE_FUNDED, buyerBal := st.buyerBal - 1#64, escrowBal := 1#64, deadline := 10#64 },
         0#64, [effEscrowLocked 1#64 10#64]) := by
      unfold escrowStep
      have h1le : (1#64 : Word).toNat ≤ st.buyerBal.toNat := by change 1 ≤ _; omega
      simp [hp, h1le]; omega
    let st1 := { st with phase := PHASE_FUNDED, buyerBal := st.buyerBal - 1#64, escrowBal := 1#64, deadline := 10#64 }
    have hinv1 := (escrow_step_preserves_inv st st1 0#64 1#64 10#64 0#64 _ hinv h1).1
    have h2 : escrowStep st1 3#64 10#64 0#64 = some
        ({ st1 with phase := PHASE_REFUNDED, buyerBal := st1.buyerBal + st1.escrowBal, escrowBal := 0#64 },
         st1.escrowBal, [effEscrowSettled 0#64 st1.escrowBal]) := by
      unfold escrowStep; simp [st1, PHASE_FUNDED]
    let st2 := { st1 with phase := PHASE_REFUNDED, buyerBal := st1.buyerBal + st1.escrowBal, escrowBal := 0#64 }
    have hinv2 := (escrow_step_preserves_inv st1 st2 3#64 10#64 0#64 st1.escrowBal _ hinv1 h2).1
    exact ⟨0#64, 1#64, 10#64, st1, 0#64, _, 3#64, 10#64, 0#64, st2, st1.escrowBal, _, h1, h2, hinv2, Or.inr rfl, rfl⟩
  · -- Funded -> timeout_refund(st.deadline) -> Refunded (1 step)
    right; left
    have h1 : escrowStep st 3#64 st.deadline 0#64 = some
        ({ st with phase := PHASE_REFUNDED, buyerBal := st.buyerBal + st.escrowBal, escrowBal := 0#64 },
         st.escrowBal, [effEscrowSettled 0#64 st.escrowBal]) := by
      unfold escrowStep; simp [hp]
    let st1 := { st with phase := PHASE_REFUNDED, buyerBal := st.buyerBal + st.escrowBal, escrowBal := 0#64 }
    have hinv1 := (escrow_step_preserves_inv st st1 3#64 st.deadline 0#64 st.escrowBal _ hinv h1).1
    exact ⟨3#64, st.deadline, 0#64, st1, st.escrowBal, _, h1, hinv1, Or.inr rfl, rfl⟩
  · -- Shipped -> confirm_delivery() -> Released (1 step)
    right; left
    have h1 : escrowStep st 2#64 0#64 0#64 = some
        ({ st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal, escrowBal := 0#64 },
         st.escrowBal, [effEscrowSettled 1#64 st.escrowBal]) := by
      unfold escrowStep; simp [hp]
    let st1 := { st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal, escrowBal := 0#64 }
    have hinv1 := (escrow_step_preserves_inv st st1 2#64 0#64 0#64 st.escrowBal _ hinv h1).1
    exact ⟨2#64, 0#64, 0#64, st1, st.escrowBal, _, h1, hinv1, Or.inl rfl, rfl⟩
  · -- Disputed -> arbitrate(1) -> Released (1 step)
    right; left
    have h1 : escrowStep st 5#64 1#64 0#64 = some
        ({ st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal, escrowBal := 0#64 },
         st.escrowBal, [effEscrowSettled 1#64 st.escrowBal]) := by
      unfold escrowStep; simp [hp]
    let st1 := { st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal, escrowBal := 0#64 }
    have hinv1 := (escrow_step_preserves_inv st st1 5#64 1#64 0#64 st.escrowBal _ hinv h1).1
    exact ⟨5#64, 1#64, 0#64, st1, st.escrowBal, _, h1, hinv1, Or.inl rfl, rfl⟩
  · left; exact ⟨Or.inl hp, hinv.2.2.1 (Or.inr (Or.inl hp))⟩
  · left; exact ⟨Or.inr hp, hinv.2.2.1 (Or.inr (Or.inr hp))⟩

/-! ## Symbolic RV64IM Execution Proofs for `session_escrow.bin` -/

private theorem fetch_at_code (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE sessionEscrowWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : sessionEscrowWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE sessionEscrowWords k hb, hk]

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem add_imm_zero (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem out6_disj (i j : Nat) (hi : i < 6) (hj : j < 6) (hne : i ≠ j) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · left; omega
  · right; omega

private theorem eff4_disj (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    (EFFECT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((EFFECT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (EFFECT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have heff : EFFECT_BASE.toNat = 0x40006000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · left; omega
  · right; omega

private theorem eff_out6_disj (i j : Nat) (hi : i < 4) (hj : j < 6) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have heff : EFFECT_BASE.toNat = 0x40006000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact ⟨by omega, by omega, Or.inl (by omega)⟩

private theorem readOutWords_write6 (m : Word → BitVec 8) (w0 w1 w2 w3 w4 w5 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    let m5 := writeDword m4 (OUT_BASE + BitVec.signExtend 64 32#12) w4
    let m6 := writeDword m5 (OUT_BASE + BitVec.signExtend 64 40#12) w5
    readOutWords m6 6 = [w0, w1, w2, w3, w4, w5] := by
  intro m1 m2 m3 m4 m5 m6
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have a4 : OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + BitVec.ofNat 64 (8 * 4) := rfl
  have a5 : OUT_BASE + BitVec.signExtend 64 40#12 = OUT_BASE + BitVec.ofNat 64 (8 * 5) := rfl
  have r0 : readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w0 := by
    simp only [m6, m5, m4, m3, m2, m1, a0, a1, a2, a3, a4, a5]
    have ⟨d1, d2, d3⟩ := out6_disj 0 5 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out6_disj 0 4 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := out6_disj 0 3 (by decide) (by decide) (by decide)
    have ⟨g1, g2, g3⟩ := out6_disj 0 2 (by decide) (by decide) (by decide)
    have ⟨h1, h2, h3⟩ := out6_disj 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3, readDword_writeDword_disjoint _ _ _ _ g1 g2 g3,
        readDword_writeDword_disjoint _ _ _ _ h1 h2 h3, readDword_writeDword_same]
  have r1 : readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w1 := by
    simp only [m6, m5, m4, m3, m2, a1, a2, a3, a4, a5]
    have ⟨d1, d2, d3⟩ := out6_disj 1 5 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out6_disj 1 4 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := out6_disj 1 3 (by decide) (by decide) (by decide)
    have ⟨g1, g2, g3⟩ := out6_disj 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3, readDword_writeDword_disjoint _ _ _ _ g1 g2 g3,
        readDword_writeDword_same]
  have r2 : readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = w2 := by
    simp only [m6, m5, m4, m3, a2, a3, a4, a5]
    have ⟨d1, d2, d3⟩ := out6_disj 2 5 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out6_disj 2 4 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := out6_disj 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3, readDword_writeDword_same]
  have r3 : readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = w3 := by
    simp only [m6, m5, m4, a3, a4, a5]
    have ⟨d1, d2, d3⟩ := out6_disj 3 5 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out6_disj 3 4 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r4 : readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = w4 := by
    simp only [m6, m5, a4, a5]
    have ⟨d1, d2, d3⟩ := out6_disj 4 5 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_same]
  have r5 : readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 5)) = w5 := by
    simp only [m6, a5]; exact readDword_writeDword_same _ _ _
  change [readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
          readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 3)),
          readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 4)),
          readDword m6 (OUT_BASE + BitVec.ofNat 64 (8 * 5))] = [w0, w1, w2, w3, w4, w5]
  rw [r0, r1, r2, r3, r4, r5]

private theorem readEffects_write4 (m : Word → BitVec 8) (e0 e1 e2 e3 : Word) :
    let m1 := writeDword m  (EFFECT_BASE + BitVec.signExtend 64 0#12) e0
    let m2 := writeDword m1 (EFFECT_BASE + BitVec.signExtend 64 8#12) e1
    let m3 := writeDword m2 (EFFECT_BASE + BitVec.signExtend 64 16#12) e2
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.signExtend 64 24#12) e3
    readEffects m4 1 = [{ tag := e0, arg0 := e1, arg1 := e2, arg2 := e3 }] := by
  intro m1 m2 m3 m4
  have a0 : EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : EFFECT_BASE + BitVec.signExtend 64 24#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have b0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have b1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have b2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have b3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have r0 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) = e0 := by
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := eff4_disj 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := eff4_disj 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := eff4_disj 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3, readDword_writeDword_same]
  have r1 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) = e1 := by
    simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := eff4_disj 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := eff4_disj 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r2 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) = e2 := by
    simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := eff4_disj 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3, readDword_writeDword_same]
  have r3 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) = e3 := by
    simp only [m4, a3]; exact readDword_writeDword_same _ _ _
  change ([EffectRecord.mk (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)))] : List EffectRecord) = _
  rw [r0, r1, r2, r3]

private theorem readEffects_preserve_writeOut6 (m : Word → BitVec 8) (w0 w1 w2 w3 w4 w5 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    let m5 := writeDword m4 (OUT_BASE + BitVec.signExtend 64 32#12) w4
    let m6 := writeDword m5 (OUT_BASE + BitVec.signExtend 64 40#12) w5
    readEffects m6 1 = readEffects m 1 := by
  intro m1 m2 m3 m4 m5 m6
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have a4 : OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + BitVec.ofNat 64 (8 * 4) := rfl
  have a5 : OUT_BASE + BitVec.signExtend 64 40#12 = OUT_BASE + BitVec.ofNat 64 (8 * 5) := rfl
  have pres : ∀ i (hi : i < 4), readDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) := by
    intro i hi
    simp only [m6, m5, m4, m3, m2, m1, a0, a1, a2, a3, a4, a5]
    have ⟨c1, c2, c3⟩ := eff_out6_disj i 5 hi (by decide)
    have ⟨d1, d2, d3⟩ := eff_out6_disj i 4 hi (by decide)
    have ⟨e1, e2, e3⟩ := eff_out6_disj i 3 hi (by decide)
    have ⟨f1, f2, f3⟩ := eff_out6_disj i 2 hi (by decide)
    have ⟨g1, g2, g3⟩ := eff_out6_disj i 1 hi (by decide)
    have ⟨h1, h2, h3⟩ := eff_out6_disj i 0 hi (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ c1 c2 c3, readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3, readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_disjoint _ _ _ _ g1 g2 g3, readDword_writeDword_disjoint _ _ _ _ h1 h2 h3]
  have b0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have b1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have b2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have b3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  change ([EffectRecord.mk (readDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)))
                           (readDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)))
                           (readDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)))
                           (readDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)))] : List EffectRecord) =
         [EffectRecord.mk (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)))
                          (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)))
                          (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)))
                          (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)))]
  rw [pres 0 (by decide), pres 1 (by decide), pres 2 (by decide), pres 3 (by decide)]

/-- Reusable 4-word `EFFECT_BASE` record store helper (4 steps). -/
private theorem step_write_eff1 (s : MachineState) (k : Nat) (e0 e1 e2 e3 : Reg)
    (hcode : s.code = loadWords CODE_BASE sessionEscrowWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hk0 : sessionEscrowWords[k]? = some (encode (.SD .x17 e0 0#12)))
    (hk1 : sessionEscrowWords[k + 1]? = some (encode (.SD .x17 e1 8#12)))
    (hk2 : sessionEscrowWords[k + 2]? = some (encode (.SD .x17 e2 16#12)))
    (hk3 : sessionEscrowWords[k + 3]? = some (encode (.SD .x17 e3 24#12)))
    (hbd : 4 * (k + 4) < 2 ^ 64) :
    ∃ s', stepN 4 s = some s' ∧
      s'.code = s.code ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      readEffects s'.mem 1 = [{ tag := s.getReg e0, arg0 := s.getReg e1, arg1 := s.getReg e2, arg2 := s.getReg e3 }] := by
  have pcStep : ∀ m, 4 * (m + 1) < 2 ^ 64 →
      (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
    intro m hm; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_mem (step_SD s .x17 e0 0#12 (fetch_at_code s k _ hcode hpc hk0 (by omega))
      (by rw [hx17]; exact effectBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pcStep k (by omega)]
  have hc1' : s1.code = loadWords CODE_BASE sessionEscrowWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_mem (step_SD s1 .x17 e1 8#12 (fetch_at_code s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx17]; exact effectBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pcStep (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE sessionEscrowWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_mem (step_SD s2 .x17 e2 16#12 (fetch_at_code s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx17]; exact effectBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pcStep (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE sessionEscrowWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_mem (step_SD s3 .x17 e3 24#12 (fetch_at_code s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx17]; exact effectBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pcStep (k + 3) (by omega)]
  have hm4Eq : s4.mem =
      writeDword (writeDword (writeDword (writeDword s.mem (EFFECT_BASE + BitVec.signExtend 64 0#12) (s.getReg e0))
        (EFFECT_BASE + BitVec.signExtend 64 8#12) (s.getReg e1))
        (EFFECT_BASE + BitVec.signExtend 64 16#12) (s.getReg e2))
        (EFFECT_BASE + BitVec.signExtend 64 24#12) (s.getReg e3) := by
    have m1 : s1.mem = writeDword s.mem (EFFECT_BASE + BitVec.signExtend 64 0#12) (s.getReg e0) := by rw [hm1, hx17]
    have m2 : s2.mem = writeDword s1.mem (EFFECT_BASE + BitVec.signExtend 64 8#12) (s.getReg e1) := by rw [hm2, hr1, hx17, hr1]
    have m3 : s3.mem = writeDword s2.mem (EFFECT_BASE + BitVec.signExtend 64 16#12) (s.getReg e2) := by rw [hm3, hr2, hr1, hx17, hr2, hr1]
    have m4 : s4.mem = writeDword s3.mem (EFFECT_BASE + BitVec.signExtend 64 24#12) (s.getReg e3) := by rw [hm4, hr3, hr2, hr1, hx17, hr3, hr2, hr1]
    rw [m4, m3, m2, m1]
  refine ⟨s4,
    by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
    hc4.trans (hc3.trans (hc2.trans hc1)), hp4, fun r => by rw [hr4, hr3, hr2, hr1],
    by rw [hm4Eq]; exact readEffects_write4 s.mem _ _ _ _⟩

/-- Shared 6-word output epilogue at `ok_ret` (idx 96..105, 10 steps) or `reject` (idx 106..115, 10 steps). -/
private theorem step_emit6_ret (s : MachineState) (k : Nat) (statusImm : BitVec 12) (rRep rEff : Reg)
    (hcode : s.code = loadWords CODE_BASE sessionEscrowWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrRep : rRep ≠ .x10)
    (hrEff0 : rEff ≠ .x10) (hrEff1 : rEff ≠ .x11)
    (hk0 : sessionEscrowWords[k]? = some (encode (.SD .x16 .x5 0#12)))
    (hk1 : sessionEscrowWords[k + 1]? = some (encode (.SD .x16 .x6 8#12)))
    (hk2 : sessionEscrowWords[k + 2]? = some (encode (.SD .x16 .x7 16#12)))
    (hk3 : sessionEscrowWords[k + 3]? = some (encode (.SD .x16 .x28 24#12)))
    (hk4 : sessionEscrowWords[k + 4]? = some (encode (.SD .x16 .x29 32#12)))
    (hk5 : sessionEscrowWords[k + 5]? = some (encode (.SD .x16 .x30 40#12)))
    (hk6 : sessionEscrowWords[k + 6]? = some (encode (.ADDI .x10 .x0 statusImm)))
    (hk7 : sessionEscrowWords[k + 7]? = some (encode (.ADDI .x11 rRep 0#12)))
    (hk8 : sessionEscrowWords[k + 8]? = some (encode (.ADDI .x12 rEff 0#12)))
    (hk9 : sessionEscrowWords[k + 9]? = some (encode (.JALR .x0 .x1 0#12)))
    (hbd : 4 * (k + 10) < 2 ^ 64) :
    ∃ s', stepN 10 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      s'.getReg .x11 = s.getReg rRep ∧
      s'.getReg .x12 = s.getReg rEff ∧
      readOutWords s'.mem 6 =
        [s.getReg .x5, s.getReg .x6, s.getReg .x7, s.getReg .x28, s.getReg .x29, s.getReg .x30] ∧
      readEffects s'.mem 1 = readEffects s.mem 1 := by
  have pcStep : ∀ m, 4 * (m + 1) < 2 ^ 64 →
      (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
    intro m hm; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_mem (step_SD s .x16 .x5 0#12 (fetch_at_code s k _ hcode hpc hk0 (by omega)) (by rw [hx16]; exact outBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pcStep k (by omega)]
  have hc1' := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 .x6 8#12 (fetch_at_code s1 (k + 1) _ hc1' hp1 hk1 (by omega)) (by rw [hr1, hx16]; exact outBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pcStep (k + 1) (by omega)]
  have hc2' := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_mem (step_SD s2 .x16 .x7 16#12 (fetch_at_code s2 (k + 2) _ hc2' hp2 hk2 (by omega)) (by rw [hr2, hr1, hx16]; exact outBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pcStep (k + 2) (by omega)]
  have hc3' := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_mem (step_SD s3 .x16 .x28 24#12 (fetch_at_code s3 (k + 3) _ hc3' hp3 hk3 (by omega)) (by rw [hr3, hr2, hr1, hx16]; exact outBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pcStep (k + 3) (by omega)]
  have hc4' := hc4.trans hc3'
  obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
    mk_step_mem (step_SD s4 .x16 .x29 32#12 (fetch_at_code s4 (k + 4) _ hc4' hp4 hk4 (by omega)) (by rw [hr4, hr3, hr2, hr1, hx16]; exact outBase_valid_dword 4 (by decide)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4, pcStep (k + 4) (by omega)]
  have hc5' := hc5.trans hc4'
  obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
    mk_step_mem (step_SD s5 .x16 .x30 40#12 (fetch_at_code s5 (k + 5) _ hc5' hp5 hk5 (by omega)) (by rw [hr5, hr4, hr3, hr2, hr1, hx16]; exact outBase_valid_dword 5 (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5, pcStep (k + 5) (by omega)]
  have hc6' := hc6.trans hc5'
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x10 .x0 statusImm (fetch_at_code s6 (k + 6) _ hc6' hp6 hk6 (by omega)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6, pcStep (k + 6) (by omega)]
  have hc7' := hc7.trans hc6'
  obtain ⟨s8, hs8, hp8', hc8, hm8, _, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x11 rRep 0#12 (fetch_at_code s7 (k + 7) _ hc7' hp7 hk7 (by omega)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 8)) := by rw [hp8', hp7, pcStep (k + 7) (by omega)]
  have hc8' := hc8.trans hc7'
  obtain ⟨s9, hs9, hp9', hc9, hm9, _, hr9⟩ :=
    mk_step_reg (by decide) (step_ADDI s8 .x12 rEff 0#12 (fetch_at_code s8 (k + 8) _ hc8' hp8 hk8 (by omega)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 9)) := by rw [hp9', hp8, pcStep (k + 8) (by omega)]
  have hx1_9 : s9.getReg .x1 = HALT_ADDR := by
    rw [hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_neg (by decide), hr6, hr5, hr4, hr3, hr2, hr1, hx1]
  have hjalr := step_JALR s9 .x0 .x1 0#12 (fetch_at_code s9 (k + 9) _ (hc9.trans hc8') hp9 hk9 (by omega)) (by rw [hx1_9]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s10, hs10, hp10', _, hm10, _, hr10⟩ := mk_step_pc hjalr
  have hm6Eq : s6.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg .x5))
        (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg .x6))
        (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg .x7))
        (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg .x28))
        (OUT_BASE + BitVec.signExtend 64 32#12) (s.getReg .x29))
        (OUT_BASE + BitVec.signExtend 64 40#12) (s.getReg .x30) := by
    have m1 : s1.mem = writeDword s.mem (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg .x5) := by rw [hm1, hx16]
    have m2 : s2.mem = writeDword s1.mem (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg .x6) := by rw [hm2, hr1, hx16, hr1]
    have m3 : s3.mem = writeDword s2.mem (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg .x7) := by rw [hm3, hr2, hr1, hx16, hr2, hr1]
    have m4 : s4.mem = writeDword s3.mem (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg .x28) := by rw [hm4, hr3, hr2, hr1, hx16, hr3, hr2, hr1]
    have m5 : s5.mem = writeDword s4.mem (OUT_BASE + BitVec.signExtend 64 32#12) (s.getReg .x29) := by rw [hm5, hr4, hr3, hr2, hr1, hx16, hr4, hr3, hr2, hr1]
    have m6 : s6.mem = writeDword s5.mem (OUT_BASE + BitVec.signExtend 64 40#12) (s.getReg .x30) := by rw [hm6, hr5, hr4, hr3, hr2, hr1, hx16, hr5, hr4, hr3, hr2, hr1]
    rw [m6, m5, m4, m3, m2, m1]
  refine ⟨s10,
    by rw [stepN_cons 9 s s1 hs1, stepN_cons 8 s1 s2 hs2, stepN_cons 7 s2 s3 hs3,
           stepN_cons 6 s3 s4 hs4, stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6,
           stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9,
           stepN_cons 0 s9 s10 hs10, stepN_zero],
    by rw [hp10', hx1_9]; rfl,
    by rw [hr10, hr9, if_neg (by decide), hr8, if_neg (by decide), hr7, if_pos rfl, MachineState.getReg_x0, BitVec.zero_add],
    by rw [hr10, hr9, if_neg (by decide), hr8, if_pos rfl, hr7, if_neg hrRep, hr6, hr5, hr4, hr3, hr2, hr1, add_imm_zero],
    by rw [hr10, hr9, if_pos rfl, hr8, if_neg hrEff1, hr7, if_neg hrEff0, hr6, hr5, hr4, hr3, hr2, hr1, add_imm_zero],
    by rw [hm10, hm9, hm8, hm7, hm6Eq]; exact readOutWords_write6 s.mem _ _ _ _ _ _,
    by rw [hm10, hm9, hm8, hm7, hm6Eq]; exact readEffects_preserve_writeOut6 s.mem _ _ _ _ _ _⟩

/-- Prologue helper: loads 6-word state `[phase, buyer, seller, escrow, digest, deadline]` (6 steps). -/
private theorem step_load6_state (st : EscrowState) (cmd a0 a1 a2 : Word) :
    let s0 := initMachineState sessionEscrowWords st.toList cmd a0 a1 a2
    ∃ s6, stepN 6 s0 = some s6 ∧
      s6.code = loadWords CODE_BASE sessionEscrowWords ∧
      s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) ∧
      s6.getReg .x1 = HALT_ADDR ∧
      s6.getReg .x5 = st.phase ∧
      s6.getReg .x6 = st.buyerBal ∧
      s6.getReg .x7 = st.sellerBal ∧
      s6.getReg .x12 = cmd ∧
      s6.getReg .x13 = a0 ∧
      s6.getReg .x14 = a1 ∧
      s6.getReg .x16 = OUT_BASE ∧
      s6.getReg .x17 = EFFECT_BASE ∧
      s6.getReg .x28 = st.escrowBal ∧
      s6.getReg .x29 = st.itemDigest ∧
      s6.getReg .x30 = st.deadline := by
  intro s0
  have hcode0 : s0.code = loadWords CODE_BASE sessionEscrowWords := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE st.toList := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hld : ∀ k (hk : k < 6), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) =
      st.toList[k]'(by simp [EscrowState.toList]; omega) := fun k hk => by
    rw [hmem0]; exact readDword_initPureMem st.toList k (by simp [EscrowState.toList]; omega) (by simp [EscrowState.toList, MAX_ARRAY_LEN])
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12 (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)) (by rw [hr1]; simp [s0]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12 (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)) (by rw [hr2, hr1]; simp [s0]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12 (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)) (by rw [hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
    mk_step_reg (by decide) (step_LD s4 .x29 .x10 32#12 (fetch_at_code s4 4 _ (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0)))) hp4 rfl (by decide)) (by rw [hr4, hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 4 (by decide)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_LD s5 .x30 .x10 40#12 (fetch_at_code s5 5 _ (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))) hp5 rfl (by decide)) (by rw [hr5, hr4, hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 5 (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  refine ⟨s6,
    by rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
           stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero],
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))))), hp6,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_pos rfl, hx10_0]; exact hld 0 (by decide),
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_pos rfl, hr1, if_neg (by decide), hm1, hx10_0]; exact hld 1 (by decide),
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_pos rfl, hr2, if_neg (by decide), hr1, if_neg (by decide), hm2, hm1, hx10_0]; exact hld 2 (by decide),
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, if_pos rfl, hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm3, hm2, hm1, hx10_0]; exact hld 3 (by decide),
    by rw [hr6, if_neg (by decide), hr5, if_pos rfl, hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm4, hm3, hm2, hm1, hx10_0]; exact hld 4 (by decide),
    by rw [hr6, if_pos rfl, hr5, if_neg (by decide), hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm5, hm4, hm3, hm2, hm1, hx10_0]; exact hld 5 (by decide)⟩

/-- Helper to jump through the command dispatcher to `cmd = k` (`1 ≤ k ≤ 5`) or `reject` (`cmd ≥ 6`). -/
private theorem step_dispatch_to_cmd1 (s6 : MachineState) (cmd : Word)
    (hcmd : cmd ≠ 0#64)
    (hcode : s6.code = loadWords CODE_BASE sessionEscrowWords)
    (hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6))
    (hx12 : s6.getReg .x12 = cmd) :
    ∃ s7, stepN 1 s6 = some s7 ∧ s7.code = s6.code ∧ s7.mem = s6.mem ∧
      s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 24) ∧ (∀ r, s7.getReg r = s6.getReg r) := by
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x0 72#13 (fetch_at_code s6 6 _ hcode hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hb : (s6.getReg .x12 != s6.getReg .x0) = true := by rw [hx12, MachineState.getReg_x0]; simp [bne, beq_false_of_ne hcmd]
  exact ⟨s7, by rw [stepN_one]; exact hs7, hc7, hm7, by rw [hp7', hb, if_pos rfl, hp6]; rfl, hr7⟩

/-- 2-step helper: `ADDI x31, x0, k; BNE x12, x31, imm` when `x12 ≠ signExtend k` (branch taken). -/
private theorem step_skip_cmd (s : MachineState) (idx nextIdx : Nat) (k : BitVec 12) (imm : BitVec 13)
    (hcode : s.code = loadWords CODE_BASE sessionEscrowWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hne : s.getReg .x12 ≠ BitVec.signExtend 64 k)
    (hk0 : sessionEscrowWords[idx]? = some (encode (.ADDI .x31 .x0 k)))
    (hk1 : sessionEscrowWords[idx + 1]? = some (encode (.BNE .x12 .x31 imm)))
    (heven : imm.toNat % 2 = 0)
    (hnext : (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + BitVec.signExtend 64 imm =
             CODE_BASE + BitVec.ofNat 64 (4 * nextIdx))
    (halign : isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * nextIdx)) = true)
    (hbd : 4 * (idx + 2) < 2 ^ 64) :
    ∃ s', stepN 2 s = some s' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * nextIdx) ∧
      (∀ r, r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have hp1_eq : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h4 : (4#64 : Word).toNat = 4 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s .x31 .x0 k (fetch_at_code s idx _ hcode hpc hk0 (by omega)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc, hp1_eq]
  have hx12_1 : s1.getReg .x12 = s.getReg .x12 := by rw [hr1, if_neg (by decide)]
  have hx31_1 : s1.getReg .x31 = BitVec.signExtend 64 k := by rw [hr1, if_pos rfl, MachineState.getReg_x0, BitVec.zero_add]
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_pc (step_BNE s1 .x12 .x31 imm (fetch_at_code s1 (idx + 1) _ (hc1.trans hcode) hp1 hk1 (by omega))
      heven (fun _ => by rw [hp1, hnext]; exact halign))
  have hb : (s1.getReg .x12 != s1.getReg .x31) = true := by rw [hx12_1, hx31_1]; simp [bne, beq_false_of_ne hne]
  refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    hc2.trans hc1, hm2.trans hm1, by rw [hp2', hb, if_pos rfl, hp1, hnext], fun r hr => by rw [hr2, hr1, if_neg hr]⟩

/-- 2-step helper: `ADDI x31, x0, k; BNE x12, x31, imm` when `x12 = signExtend k` (fall-through). -/
private theorem step_match_cmd (s : MachineState) (idx : Nat) (k : BitVec 12) (imm : BitVec 13)
    (hcode : s.code = loadWords CODE_BASE sessionEscrowWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (heq : s.getReg .x12 = BitVec.signExtend 64 k)
    (hk0 : sessionEscrowWords[idx]? = some (encode (.ADDI .x31 .x0 k)))
    (hk1 : sessionEscrowWords[idx + 1]? = some (encode (.BNE .x12 .x31 imm)))
    (heven : imm.toNat % 2 = 0)
    (halignT : isAlignedPC ((CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + BitVec.signExtend 64 imm) = true)
    (hbd : 4 * (idx + 2) < 2 ^ 64) :
    ∃ s', stepN 2 s = some s' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
      s'.getReg .x31 = BitVec.signExtend 64 k ∧
      (∀ r, r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have hp1_eq : (CODE_BASE + BitVec.ofNat 64 (4 * idx)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h4 : (4#64 : Word).toNat = 4 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega
  have hp2_eq : (CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have h4 : (4#64 : Word).toNat = 4 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]; omega
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s .x31 .x0 k (fetch_at_code s idx _ hcode hpc hk0 (by omega)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc, hp1_eq]
  have hx12_1 : s1.getReg .x12 = BitVec.signExtend 64 k := by rw [hr1, if_neg (by decide), heq]
  have hx31_1 : s1.getReg .x31 = BitVec.signExtend 64 k := by rw [hr1, if_pos rfl, MachineState.getReg_x0, BitVec.zero_add]
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_pc (step_BNE s1 .x12 .x31 imm (fetch_at_code s1 (idx + 1) _ (hc1.trans hcode) hp1 hk1 (by omega))
      heven (fun _ => by rw [hp1]; exact halignT))
  have hb : (s1.getReg .x12 != s1.getReg .x31) = false := by rw [hx12_1, hx31_1]; simp
  refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    hc2.trans hc1, hm2.trans hm1, by rw [hp2', hb, if_neg Bool.false_ne_true, hp1, hp2_eq],
    by rw [hr2, hx31_1], fun r hr => by rw [hr2, hr1, if_neg hr]⟩

/-- 4a. Symbolic RV64IM execution of `fund()` (`cmd = 0`) accepting path: `34 ≤ 256` steps, `1` effect. -/
theorem escrow_rv64_fund (st : EscrowState) (amount ttl a2 : Word)
    (hph : st.phase = PHASE_INIT) (ha0 : amount ≠ 0#64) (hle : amount.toNat ≤ st.buyerBal.toNat)
    (ht0 : ttl ≠ 0#64) (htmax : ttl ≠ 0xffffffffffffffff#64) :
    let st' : EscrowState :=
      { st with phase := PHASE_FUNDED, buyerBal := st.buyerBal - amount,
                escrowBal := amount, deadline := ttl }
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList 0#64 amount ttl a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 1#64 ∧
      readOutWords s'.mem 6 = st'.toList ∧
      readEffects s'.mem 1 = [effEscrowLocked amount ttl] := by
  intro st'
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, hx13, hx14, hx16, hx17, hx28, hx29, hx30⟩ :=
    step_load6_state st 0#64 amount ttl a2
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ := mk_step_pc (step_BNE s6 .x12 .x0 72#13 (fetch_at_code s6 6 _ hcode6 hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp7', hx12, MachineState.getReg_x0]; simp [hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, _, hr8⟩ := mk_step_pc (step_BNE s7 .x5 .x0 396#13 (fetch_at_code s7 7 _ (hc7.trans hcode6) hp7 rfl (by decide)) rfl (by intro _; rw [hp7]; rfl))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp8', hr7, hx5, hph, MachineState.getReg_x0]; simp [hp7]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ := mk_step_pc (step_BEQ s8 .x13 .x0 392#13 (fetch_at_code s8 8 _ (hc8.trans (hc7.trans hcode6)) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hbe0 : (s8.getReg .x13 == s8.getReg .x0) = false := by rw [hr8, hr7, hx13, MachineState.getReg_x0]; exact beq_false_of_ne ha0
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp9', hbe0]; simp [hp8]; rfl
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ := mk_step_pc (step_BLTU s9 .x6 .x13 388#13 (fetch_at_code s9 9 _ (hc9.trans (hc8.trans (hc7.trans hcode6))) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hult : BitVec.ult (s9.getReg .x6) (s9.getReg .x13) = false := by rw [hr9, hr8, hr7, hx6, hr9, hr8, hr7, hx13]; unfold BitVec.ult; simp; omega
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp10', hult]; simp [hp9]; rfl
  obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ := mk_step_pc (step_BEQ s10 .x14 .x0 384#13 (fetch_at_code s10 10 _ (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6)))) hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
  have hbe1 : (s10.getReg .x14 == s10.getReg .x0) = false := by rw [hr10, hr9, hr8, hr7, hx14, MachineState.getReg_x0]; exact beq_false_of_ne ht0
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp11', hbe1]; simp [hp10]; rfl
  obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ := mk_step_reg (by decide) (step_ADDI s11 .x31 .x0 0xfff#12 (fetch_at_code s11 11 _ (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6))))) hp11 rfl (by decide)))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp12', hp11]; rfl
  have hx14_12 : s12.getReg .x14 = ttl := by rw [hr12, if_neg (by decide), hr11, hr10, hr9, hr8, hr7, hx14]
  have hx31_12 : s12.getReg .x31 = 0xffffffffffffffff#64 := by rw [hr12, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ := mk_step_pc (step_BEQ s12 .x14 .x31 376#13 (fetch_at_code s12 12 _ (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6)))))) hp12 rfl (by decide)) rfl (by intro _; rw [hp12]; rfl))
  have hbe2 : (s12.getReg .x14 == s12.getReg .x31) = false := by rw [hx14_12, hx31_12]; exact beq_false_of_ne htmax
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp13', hbe2]; simp [hp12]; rfl
  have hcode13 : s13.code = loadWords CODE_BASE sessionEscrowWords :=
    hc13.trans (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans hcode6))))))
  have hreg13 : ∀ r, r ≠ .x31 → s13.getReg r = s6.getReg r := fun r hr => by
    rw [hr13, hr12, if_neg hr, hr11, hr10, hr9, hr8, hr7]
  -- idx 13..16: SUB x6, x6, x13; ADDI x28, x13, 0; ADDI x30, x14, 0; ADDI x5, x0, 1
  obtain ⟨s14, hs14, hp14', hc14, _, _, hr14⟩ := mk_step_reg (by decide) (step_SUB s13 .x6 .x6 .x13 (fetch_at_code s13 13 _ hcode13 hp13 rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 14) := by rw [hp14', hp13]; rfl
  obtain ⟨s15, hs15, hp15', hc15, _, _, hr15⟩ := mk_step_reg (by decide) (step_ADDI s14 .x28 .x13 0#12 (fetch_at_code s14 14 _ (hc14.trans hcode13) hp14 rfl (by decide)))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hp15', hp14]; rfl
  obtain ⟨s16, hs16, hp16', hc16, _, _, hr16⟩ := mk_step_reg (by decide) (step_ADDI s15 .x30 .x14 0#12 (fetch_at_code s15 15 _ (hc15.trans (hc14.trans hcode13)) hp15 rfl (by decide)))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 16) := by rw [hp16', hp15]; rfl
  obtain ⟨s17, hs17, hp17', hc17, _, _, hr17⟩ := mk_step_reg (by decide) (step_ADDI s16 .x5 .x0 1#12 (fetch_at_code s16 16 _ (hc16.trans (hc15.trans (hc14.trans hcode13))) hp16 rfl (by decide)))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 17) := by rw [hp17', hp16]; rfl
  have hcode17 : s17.code = loadWords CODE_BASE sessionEscrowWords := hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13)))
  have hx1_17 : s17.getReg .x1 = HALT_ADDR := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx1]
  have hx5_17 : s17.getReg .x5 = PHASE_FUNDED := by rw [hr17, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx6_17 : s17.getReg .x6 = st.buyerBal - amount := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_pos rfl, hreg13 _ (by decide), hreg13 _ (by decide), hx6, hx13]
  have hx7_17 : s17.getReg .x7 = st.sellerBal := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx7]
  have hx13_17 : s17.getReg .x13 = amount := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx13]
  have hx14_17 : s17.getReg .x14 = ttl := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx14]
  have hx16_17 : s17.getReg .x16 = OUT_BASE := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx16]
  have hx17_17 : s17.getReg .x17 = EFFECT_BASE := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx17]
  have hx28_17 : s17.getReg .x28 = amount := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_pos rfl, hr14, if_neg (by decide), hreg13 _ (by decide), hx13, add_imm_zero]
  have hx29_17 : s17.getReg .x29 = st.itemDigest := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx29]
  have hx30_17 : s17.getReg .x30 = ttl := by rw [hr17, if_neg (by decide), hr16, if_pos rfl, hr15, if_neg (by decide), hr14, if_neg (by decide), hreg13 _ (by decide), hx14, add_imm_zero]
  obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
    step_write_eff1 s17 17 .x0 .x13 .x14 .x0 hcode17 hp17 hx17_17 rfl rfl rfl rfl (by decide)
  obtain ⟨s22, hs22, hp22', hc22, hm22, _, hr22⟩ := mk_step_reg (by decide) (step_ADDI sE .x8 .x0 0#12 (fetch_at_code sE 21 _ (hcE.trans hcode17) hpE rfl (by decide)))
  have hp22 : s22.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp22', hpE]; rfl
  obtain ⟨s23, hs23, hp23', hc23, hm23, _, hr23⟩ := mk_step_reg (by decide) (step_ADDI s22 .x9 .x0 1#12 (fetch_at_code s22 22 _ (hc22.trans (hcE.trans hcode17)) hp22 rfl (by decide)))
  have hp23 : s23.pc = CODE_BASE + BitVec.ofNat 64 (4 * 23) := by rw [hp23', hp22]; rfl
  have hjal := step_JAL s23 .x0 292#21 (fetch_at_code s23 23 _ (hc23.trans (hc22.trans (hcE.trans hcode17))) hp23 rfl (by decide)) rfl (by rw [hp23]; rfl)
  simp only [MachineState.setReg_x0] at hjal
  obtain ⟨s24, hs24, hp24', hc24, hm24, _, hr24⟩ := mk_step_pc hjal
  have hp24 : s24.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) := by rw [hp24', hp23]; rfl
  have hreg24 : ∀ r, r ≠ .x8 → r ≠ .x9 → s24.getReg r = s17.getReg r := fun r h8 h9 => by
    rw [hr24, hr23, if_neg h9, hr22, if_neg h8, hregE]
  obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
    step_emit6_ret s24 96 0#12 .x8 .x9 (hc24.trans (hc23.trans (hc22.trans (hcE.trans hcode17)))) hp24
      (by rw [hreg24 _ (by decide) (by decide), hx1_17]) (by rw [hreg24 _ (by decide) (by decide), hx16_17])
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid1 : stepN 7 s6 = some s13 := by
    rw [stepN_cons 6 s6 s7 hs7, stepN_cons 5 s7 s8 hs8, stepN_cons 4 s8 s9 hs9, stepN_cons 3 s9 s10 hs10,
        stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
  have hmid2 : stepN 4 s13 = some s17 := by
    rw [stepN_cons 3 s13 s14 hs14, stepN_cons 2 s14 s15 hs15, stepN_cons 1 s15 s16 hs16, stepN_cons 0 s16 s17 hs17, stepN_zero]
  have hmid3 : stepN 3 sE = some s24 := by
    rw [stepN_cons 2 sE s22 hs22, stepN_cons 1 s22 s23 hs23, stepN_cons 0 s23 s24 hs24, stepN_zero]
  refine ⟨6 + 7 + 4 + 4 + 3 + 10, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hmid1) hmid2) hrE) hmid3) hrO,
    by decide, hpcf, hx10f,
    by rw [hx11f, hr24, hr23, if_neg (by decide), hr22, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [hx12f, hr24, hr23, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [houtf, hreg24 _ (by decide) (by decide), hreg24 _ (by decide) (by decide), hreg24 _ (by decide) (by decide),
           hreg24 _ (by decide) (by decide), hreg24 _ (by decide) (by decide), hreg24 _ (by decide) (by decide),
           hx5_17, hx6_17, hx7_17, hx28_17, hx29_17, hx30_17]; rfl,
    by rw [heffPres, hm24, hm23, hm22, heffE, hx13_17, hx14_17, MachineState.getReg_x0]; rfl⟩

/-- 4b. Symbolic RV64IM execution of `ship()` (`cmd = 1`): `30 ≤ 256` steps, `1` effect (`shipment_posted`). -/
theorem escrow_rv64_ship (st : EscrowState) (digest a1 a2 : Word)
    (hph : st.phase = PHASE_FUNDED) (hd : digest ≠ 0#64) :
    let st' : EscrowState := { st with phase := PHASE_SHIPPED, itemDigest := digest }
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList 1#64 digest a1 a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 1#64 ∧
      readOutWords s'.mem 6 = st'.toList ∧
      readEffects s'.mem 1 = [effShipmentPosted digest] := by
  intro st'
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, hx13, _, hx16, hx17, hx28, _, hx30⟩ :=
    step_load6_state st 1#64 digest a1 a2
  obtain ⟨s7, hs7, hc7, _, hp7, hr7⟩ := step_dispatch_to_cmd1 s6 1#64 (by decide) hcode6 hp6 hx12
  obtain ⟨s9, hs9, hc9, _, hp9, hx31_9, hr9⟩ :=
    step_match_cmd s7 24 1#12 48#13 (hc7.trans hcode6) hp7 (by rw [hr7, hx12]; rfl) rfl rfl rfl (by decide) (by decide)
  have hcode9 := hc9.trans (hc7.trans hcode6)
  have hx5_9 : s9.getReg .x5 = PHASE_FUNDED := by rw [hr9 _ (by decide), hr7, hx5, hph]
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ := mk_step_pc (step_BNE s9 .x5 .x31 320#13 (fetch_at_code s9 26 _ hcode9 hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 27) := by rw [hp10', hx5_9, hx31_9]; simp [hp9]; rfl
  obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ := mk_step_pc (step_BEQ s10 .x13 .x0 316#13 (fetch_at_code s10 27 _ (hc10.trans hcode9) hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
  have hbe : (s10.getReg .x13 == s10.getReg .x0) = false := by rw [hr10, hr9 _ (by decide), hr7, hx13, MachineState.getReg_x0]; exact beq_false_of_ne hd
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 28) := by rw [hp11', hbe]; simp [hp10]; rfl
  obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ := mk_step_reg (by decide) (step_ADDI s11 .x29 .x13 0#12 (fetch_at_code s11 28 _ (hc11.trans (hc10.trans hcode9)) hp11 rfl (by decide)))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 29) := by rw [hp12', hp11]; rfl
  obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ := mk_step_reg (by decide) (step_ADDI s12 .x5 .x0 2#12 (fetch_at_code s12 29 _ (hc12.trans (hc11.trans (hc10.trans hcode9))) hp12 rfl (by decide)))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 30) := by rw [hp13', hp12]; rfl
  have hcode13 := hc13.trans (hc12.trans (hc11.trans (hc10.trans hcode9)))
  have hreg13 : ∀ r, r ≠ .x5 → r ≠ .x29 → r ≠ .x31 → s13.getReg r = s6.getReg r := fun r h5 h29 h31 => by
    rw [hr13, if_neg h5, hr12, if_neg h29, hr11, hr10, hr9 r h31, hr7]
  have hx5_13 : s13.getReg .x5 = PHASE_SHIPPED := by rw [hr13, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx29_13 : s13.getReg .x29 = digest := by rw [hr13, if_neg (by decide), hr12, if_pos rfl, hr11, hr10, hr9 _ (by decide), hr7, hx13, add_imm_zero]
  have hx31_13 : s13.getReg .x31 = 1#64 := by rw [hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hr10, hx31_9]; rfl
  obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
    step_write_eff1 s13 30 .x31 .x13 .x0 .x0 hcode13 hp13 (by rw [hreg13 _ (by decide) (by decide) (by decide), hx17]) rfl rfl rfl rfl (by decide)
  obtain ⟨s14, hs14, hp14', hc14, hm14, _, hr14⟩ := mk_step_reg (by decide) (step_ADDI sE .x8 .x0 0#12 (fetch_at_code sE 34 _ (hcE.trans hcode13) hpE rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hp14', hpE]; rfl
  obtain ⟨s15, hs15, hp15', hc15, hm15, _, hr15⟩ := mk_step_reg (by decide) (step_ADDI s14 .x9 .x0 1#12 (fetch_at_code s14 35 _ (hc14.trans (hcE.trans hcode13)) hp14 rfl (by decide)))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36) := by rw [hp15', hp14]; rfl
  have hjal := step_JAL s15 .x0 240#21 (fetch_at_code s15 36 _ (hc15.trans (hc14.trans (hcE.trans hcode13))) hp15 rfl (by decide)) rfl (by rw [hp15]; rfl)
  simp only [MachineState.setReg_x0] at hjal
  obtain ⟨s16, hs16, hp16', hc16, hm16, _, hr16⟩ := mk_step_pc hjal
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) := by rw [hp16', hp15]; rfl
  have hreg16 : ∀ r, r ≠ .x8 → r ≠ .x9 → s16.getReg r = s13.getReg r := fun r h8 h9 => by
    rw [hr16, hr15, if_neg h9, hr14, if_neg h8, hregE]
  obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
    step_emit6_ret s16 96 0#12 .x8 .x9 (hc16.trans (hc15.trans (hc14.trans (hcE.trans hcode13)))) hp16
      (by rw [hreg16 _ (by decide) (by decide), hreg13 _ (by decide) (by decide) (by decide), hx1])
      (by rw [hreg16 _ (by decide) (by decide), hreg13 _ (by decide) (by decide) (by decide), hx16])
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid1 : stepN 4 s9 = some s13 := by
    rw [stepN_cons 3 s9 s10 hs10, stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
  have hmid2 : stepN 3 sE = some s16 := by
    rw [stepN_cons 2 sE s14 hs14, stepN_cons 1 s14 s15 hs15, stepN_cons 0 s15 s16 hs16, stepN_zero]
  refine ⟨6 + 1 + 2 + 4 + 4 + 3 + 10, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hs7) hs9) hmid1) hrE) hmid2) hrO,
    by decide, hpcf, hx10f,
    by rw [hx11f, hr16, hr15, if_neg (by decide), hr14, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [hx12f, hr16, hr15, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [houtf, hreg16 _ (by decide) (by decide), hreg16 _ (by decide) (by decide), hreg16 _ (by decide) (by decide),
           hreg16 _ (by decide) (by decide), hreg16 _ (by decide) (by decide), hreg16 _ (by decide) (by decide),
           hx5_13, hx29_13, hreg13 _ (by decide) (by decide) (by decide), hreg13 _ (by decide) (by decide) (by decide),
           hreg13 _ (by decide) (by decide) (by decide), hreg13 _ (by decide) (by decide) (by decide),
           hx6, hx7, hx28, hx30]; rfl,
    by rw [heffPres, hm16, hm15, hm14, heffE, hx31_13, hreg13 _ (by decide) (by decide) (by decide), hx13, MachineState.getReg_x0]; rfl⟩

/-- 4c. Symbolic RV64IM execution of `confirm_delivery()` (`cmd = 2`): `32 ≤ 256` steps, `1` effect (`escrow_settled(1, payout)`). -/
theorem escrow_rv64_confirm_delivery (st : EscrowState) (a0 a1 a2 : Word)
    (hph : st.phase = PHASE_SHIPPED) :
    let st' : EscrowState :=
      { st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal, escrowBal := 0#64 }
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList 2#64 a0 a1 a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = st.escrowBal ∧ s'.getReg .x12 = 1#64 ∧
      readOutWords s'.mem 6 = st'.toList ∧
      readEffects s'.mem 1 = [effEscrowSettled 1#64 st.escrowBal] := by
  intro st'
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, _, _, hx16, hx17, hx28, hx29, hx30⟩ :=
    step_load6_state st 2#64 a0 a1 a2
  obtain ⟨s7, hs7, hc7, _, hp7, hr7⟩ := step_dispatch_to_cmd1 s6 2#64 (by decide) hcode6 hp6 hx12
  obtain ⟨s9, hs9, hc9, _, hp9, hr9⟩ :=
    step_skip_cmd s7 24 37 1#12 48#13 (hc7.trans hcode6) hp7 (by rw [hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s11, hs11, hc11, _, hp11, hx31_11, hr11⟩ :=
    step_match_cmd s9 37 2#12 48#13 (hc9.trans (hc7.trans hcode6)) hp9 (by rw [hr9 _ (by decide), hr7, hx12]; rfl) rfl rfl rfl (by decide) (by decide)
  have hcode11 := hc11.trans (hc9.trans (hc7.trans hcode6))
  have hreg11 : ∀ r, r ≠ .x31 → s11.getReg r = s6.getReg r := fun r h31 => by rw [hr11 r h31, hr9 r h31, hr7]
  obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ := mk_step_pc (step_BNE s11 .x5 .x31 268#13 (fetch_at_code s11 39 _ hcode11 hp11 rfl (by decide)) rfl (by intro _; rw [hp11]; rfl))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 40) := by rw [hp12', hreg11 _ (by decide), hx5, hph, hx31_11]; simp [hp11]; rfl
  have hcode12 := hc12.trans hcode11
  obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ := mk_step_reg (by decide) (step_ADDI s12 .x8 .x28 0#12 (fetch_at_code s12 40 _ hcode12 hp12 rfl (by decide)))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) := by rw [hp13', hp12]; rfl
  obtain ⟨s14, hs14, hp14', hc14, _, _, hr14⟩ := mk_step_reg (by decide) (step_ADD s13 .x7 .x7 .x8 (fetch_at_code s13 41 _ (hc13.trans hcode12) hp13 rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 42) := by rw [hp14', hp13]; rfl
  obtain ⟨s15, hs15, hp15', hc15, _, _, hr15⟩ := mk_step_reg (by decide) (step_ADDI s14 .x28 .x0 0#12 (fetch_at_code s14 42 _ (hc14.trans (hc13.trans hcode12)) hp14 rfl (by decide)))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 43) := by rw [hp15', hp14]; rfl
  obtain ⟨s16, hs16, hp16', hc16, _, _, hr16⟩ := mk_step_reg (by decide) (step_ADDI s15 .x5 .x0 4#12 (fetch_at_code s15 43 _ (hc15.trans (hc14.trans (hc13.trans hcode12))) hp15 rfl (by decide)))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 44) := by rw [hp16', hp15]; rfl
  obtain ⟨s17, hs17, hp17', hc17, _, _, hr17⟩ := mk_step_reg (by decide) (step_ADDI s16 .x9 .x0 1#12 (fetch_at_code s16 44 _ (hc16.trans (hc15.trans (hc14.trans (hc13.trans hcode12)))) hp16 rfl (by decide)))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 45) := by rw [hp17', hp16]; rfl
  have hcode17 := hc17.trans (hc16.trans (hc15.trans (hc14.trans (hc13.trans hcode12))))
  have hreg17 : ∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 → r ≠ .x28 → r ≠ .x31 → s17.getReg r = s6.getReg r :=
    fun r h5 h7 h8 h9 h28 h31 => by rw [hr17, if_neg h9, hr16, if_neg h5, hr15, if_neg h28, hr14, if_neg h7, hr13, if_neg h8, hr12, hreg11 r h31]
  have hx5_17 : s17.getReg .x5 = PHASE_RELEASED := by rw [hr17, if_neg (by decide), hr16, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx8_13 : s13.getReg .x8 = st.escrowBal := by rw [hr13, if_pos rfl, hr12, hreg11 _ (by decide), hx28, add_imm_zero]
  have hx7_17 : s17.getReg .x7 = st.sellerBal + st.escrowBal := by
    rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_pos rfl, hr13, if_neg (by decide), hr12, hreg11 _ (by decide), hx7, hx8_13]
  have hx8_17 : s17.getReg .x8 = st.escrowBal := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hx8_13]
  have hx9_17 : s17.getReg .x9 = 1#64 := by rw [hr17, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx28_17 : s17.getReg .x28 = 0#64 := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx31_17 : s17.getReg .x31 = 2#64 := by rw [hr17, if_neg (by decide), hr16, if_neg (by decide), hr15, if_neg (by decide), hr14, if_neg (by decide), hr13, if_neg (by decide), hr12, hx31_11]; rfl
  obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
    step_write_eff1 s17 45 .x31 .x9 .x8 .x0 hcode17 hp17 (by rw [hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx17]) rfl rfl rfl rfl (by decide)
  have hjal := step_JAL sE .x0 188#21 (fetch_at_code sE 49 _ (hcE.trans hcode17) hpE rfl (by decide)) rfl (by rw [hpE]; rfl)
  simp only [MachineState.setReg_x0] at hjal
  obtain ⟨s18, hs18, hp18', hc18, hm18, _, hr18⟩ := mk_step_pc hjal
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) := by rw [hp18', hpE]; rfl
  obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
    step_emit6_ret s18 96 0#12 .x8 .x9 (hc18.trans (hcE.trans hcode17)) hp18
      (by rw [hr18, hregE, hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx1])
      (by rw [hr18, hregE, hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx16])
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 6 s11 = some s17 := by
    rw [stepN_cons 5 s11 s12 hs12, stepN_cons 4 s12 s13 hs13, stepN_cons 3 s13 s14 hs14,
        stepN_cons 2 s14 s15 hs15, stepN_cons 1 s15 s16 hs16, stepN_cons 0 s16 s17 hs17, stepN_zero]
  refine ⟨6 + 1 + 2 + 2 + 6 + 4 + 1 + 10, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hs7) hs9) hs11) hmid) hrE) (by rw [stepN_one]; exact hs18)) hrO,
    by decide, hpcf, hx10f, by rw [hx11f, hr18, hregE, hx8_17], by rw [hx12f, hr18, hregE, hx9_17],
    by rw [houtf, hr18, hr18, hr18, hr18, hr18, hr18, hregE, hregE, hregE, hregE, hregE, hregE,
           hx5_17, hx7_17, hx28_17, hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           hreg17 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           hx6, hx29, hx30]; rfl,
    by rw [heffPres, hm18, heffE, hx31_17, hx9_17, hx8_17, MachineState.getReg_x0]; rfl⟩

/-- 4d. Symbolic RV64IM execution of `timeout_refund()` (`cmd = 3`): `37 ≤ 256` steps, `1` effect (`escrow_settled(0, refund)`). -/
theorem escrow_rv64_timeout_refund (st : EscrowState) (now a1 a2 : Word)
    (hph : st.phase = PHASE_FUNDED) (hge : st.deadline.toNat ≤ now.toNat) :
    let st' : EscrowState :=
      { st with phase := PHASE_REFUNDED, buyerBal := st.buyerBal + st.escrowBal, escrowBal := 0#64 }
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList 3#64 now a1 a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = st.escrowBal ∧ s'.getReg .x12 = 1#64 ∧
      readOutWords s'.mem 6 = st'.toList ∧
      readEffects s'.mem 1 = [effEscrowSettled 0#64 st.escrowBal] := by
  intro st'
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, hx13, _, hx16, hx17, hx28, hx29, hx30⟩ :=
    step_load6_state st 3#64 now a1 a2
  obtain ⟨s7, hs7, hc7, _, hp7, hr7⟩ := step_dispatch_to_cmd1 s6 3#64 (by decide) hcode6 hp6 hx12
  obtain ⟨s9, hs9, hc9, _, hp9, hr9⟩ :=
    step_skip_cmd s7 24 37 1#12 48#13 (hc7.trans hcode6) hp7 (by rw [hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s11, hs11, hc11, _, hp11, hr11⟩ :=
    step_skip_cmd s9 37 50 2#12 48#13 (hc9.trans (hc7.trans hcode6)) hp9 (by rw [hr9 _ (by decide), hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s13, hs13, hc13, _, hp13, _, hr13⟩ :=
    step_match_cmd s11 50 3#12 60#13 (hc11.trans (hc9.trans (hc7.trans hcode6))) hp11 (by rw [hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; rfl) rfl rfl rfl (by decide) (by decide)
  have hcode13 := hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6)))
  have hreg13 : ∀ r, r ≠ .x31 → s13.getReg r = s6.getReg r := fun r h31 => by rw [hr13 r h31, hr11 r h31, hr9 r h31, hr7]
  obtain ⟨s14, hs14, hp14', hc14, _, _, hr14⟩ := mk_step_reg (by decide) (step_ADDI s13 .x31 .x0 1#12 (fetch_at_code s13 52 _ hcode13 hp13 rfl (by decide)))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by rw [hp14', hp13]; rfl
  have hx5_14 : s14.getReg .x5 = PHASE_FUNDED := by rw [hr14, if_neg (by decide), hreg13 _ (by decide), hx5, hph]
  have hx31_14 : s14.getReg .x31 = 1#64 := by rw [hr14, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s15, hs15, hp15', hc15, _, _, hr15⟩ := mk_step_pc (step_BNE s14 .x5 .x31 212#13 (fetch_at_code s14 53 _ (hc14.trans hcode13) hp14 rfl (by decide)) rfl (by intro _; rw [hp14]; rfl))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp15', hx5_14, hx31_14]; simp [hp14]; rfl
  have hx13_15 : s15.getReg .x13 = now := by rw [hr15, hr14, if_neg (by decide), hreg13 _ (by decide), hx13]
  have hx30_15 : s15.getReg .x30 = st.deadline := by rw [hr15, hr14, if_neg (by decide), hreg13 _ (by decide), hx30]
  obtain ⟨s16, hs16, hp16', hc16, _, _, hr16⟩ := mk_step_pc (step_BLTU s15 .x13 .x30 208#13 (fetch_at_code s15 54 _ (hc15.trans (hc14.trans hcode13)) hp15 rfl (by decide)) rfl (by intro _; rw [hp15]; rfl))
  have hult : BitVec.ult (s15.getReg .x13) (s15.getReg .x30) = false := by rw [hx13_15, hx30_15]; unfold BitVec.ult; simp; omega
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) := by rw [hp16', hult]; simp [hp15]; rfl
  have hcode16 := hc16.trans (hc15.trans (hc14.trans hcode13))
  have hreg16 : ∀ r, r ≠ .x31 → s16.getReg r = s6.getReg r := fun r h31 => by rw [hr16, hr15, hr14, if_neg h31, hreg13 r h31]
  obtain ⟨s17, hs17, hp17', hc17, _, _, hr17⟩ := mk_step_reg (by decide) (step_ADDI s16 .x8 .x28 0#12 (fetch_at_code s16 55 _ hcode16 hp16 rfl (by decide)))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 56) := by rw [hp17', hp16]; rfl
  obtain ⟨s18, hs18, hp18', hc18, _, _, hr18⟩ := mk_step_reg (by decide) (step_ADD s17 .x6 .x6 .x8 (fetch_at_code s17 56 _ (hc17.trans hcode16) hp17 rfl (by decide)))
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hp18', hp17]; rfl
  obtain ⟨s19, hs19, hp19', hc19, _, _, hr19⟩ := mk_step_reg (by decide) (step_ADDI s18 .x28 .x0 0#12 (fetch_at_code s18 57 _ (hc18.trans (hc17.trans hcode16)) hp18 rfl (by decide)))
  have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hp19', hp18]; rfl
  obtain ⟨s20, hs20, hp20', hc20, _, _, hr20⟩ := mk_step_reg (by decide) (step_ADDI s19 .x5 .x0 5#12 (fetch_at_code s19 58 _ (hc19.trans (hc18.trans (hc17.trans hcode16))) hp19 rfl (by decide)))
  have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 59) := by rw [hp20', hp19]; rfl
  obtain ⟨s21, hs21, hp21', hc21, _, _, hr21⟩ := mk_step_reg (by decide) (step_ADDI s20 .x31 .x0 2#12 (fetch_at_code s20 59 _ (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16)))) hp20 rfl (by decide)))
  have hp21 : s21.pc = CODE_BASE + BitVec.ofNat 64 (4 * 60) := by rw [hp21', hp20]; rfl
  have hcode21 := hc21.trans (hc20.trans (hc19.trans (hc18.trans (hc17.trans hcode16))))
  have hreg21 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x28 → r ≠ .x31 → s21.getReg r = s6.getReg r :=
    fun r h5 h6 h8 h28 h31 => by rw [hr21, if_neg h31, hr20, if_neg h5, hr19, if_neg h28, hr18, if_neg h6, hr17, if_neg h8, hreg16 r h31]
  have hx8_17 : s17.getReg .x8 = st.escrowBal := by rw [hr17, if_pos rfl, hreg16 _ (by decide), hx28, add_imm_zero]
  have hx5_21 : s21.getReg .x5 = PHASE_REFUNDED := by rw [hr21, if_neg (by decide), hr20, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx6_21 : s21.getReg .x6 = st.buyerBal + st.escrowBal := by
    rw [hr21, if_neg (by decide), hr20, if_neg (by decide), hr19, if_neg (by decide), hr18, if_pos rfl, hr17, if_neg (by decide), hreg16 _ (by decide), hx6, hx8_17]
  have hx8_21 : s21.getReg .x8 = st.escrowBal := by rw [hr21, if_neg (by decide), hr20, if_neg (by decide), hr19, if_neg (by decide), hr18, if_neg (by decide), hx8_17]
  have hx28_21 : s21.getReg .x28 = 0#64 := by rw [hr21, if_neg (by decide), hr20, if_neg (by decide), hr19, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx31_21 : s21.getReg .x31 = 2#64 := by rw [hr21, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
    step_write_eff1 s21 60 .x31 .x0 .x8 .x0 hcode21 hp21 (by rw [hreg21 _ (by decide) (by decide) (by decide) (by decide) (by decide), hx17]) rfl rfl rfl rfl (by decide)
  obtain ⟨s22, hs22, hp22', hc22, hm22, _, hr22⟩ := mk_step_reg (by decide) (step_ADDI sE .x9 .x0 1#12 (fetch_at_code sE 64 _ (hcE.trans hcode21) hpE rfl (by decide)))
  have hp22 : s22.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hp22', hpE]; rfl
  have hjal := step_JAL s22 .x0 124#21 (fetch_at_code s22 65 _ (hc22.trans (hcE.trans hcode21)) hp22 rfl (by decide)) rfl (by rw [hp22]; rfl)
  simp only [MachineState.setReg_x0] at hjal
  obtain ⟨s23, hs23, hp23', hc23, hm23, _, hr23⟩ := mk_step_pc hjal
  have hp23 : s23.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) := by rw [hp23', hp22]; rfl
  have hreg23 : ∀ r, r ≠ .x9 → s23.getReg r = s21.getReg r := fun r h9 => by rw [hr23, hr22, if_neg h9, hregE]
  obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
    step_emit6_ret s23 96 0#12 .x8 .x9 (hc23.trans (hc22.trans (hcE.trans hcode21))) hp23
      (by rw [hreg23 _ (by decide), hreg21 _ (by decide) (by decide) (by decide) (by decide) (by decide), hx1])
      (by rw [hreg23 _ (by decide), hreg21 _ (by decide) (by decide) (by decide) (by decide) (by decide), hx16])
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid1 : stepN 3 s13 = some s16 := by rw [stepN_cons 2 s13 s14 hs14, stepN_cons 1 s14 s15 hs15, stepN_cons 0 s15 s16 hs16, stepN_zero]
  have hmid2 : stepN 5 s16 = some s21 := by
    rw [stepN_cons 4 s16 s17 hs17, stepN_cons 3 s17 s18 hs18, stepN_cons 2 s18 s19 hs19,
        stepN_cons 1 s19 s20 hs20, stepN_cons 0 s20 s21 hs21, stepN_zero]
  have hmid3 : stepN 2 sE = some s23 := by rw [stepN_cons 1 sE s22 hs22, stepN_cons 0 s22 s23 hs23, stepN_zero]
  refine ⟨6 + 1 + 2 + 2 + 2 + 3 + 5 + 4 + 2 + 10, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hs7) hs9) hs11) hs13) hmid1) hmid2) hrE) hmid3) hrO,
    by decide, hpcf, hx10f,
    by rw [hx11f, hreg23 _ (by decide), hx8_21],
    by rw [hx12f, hr23, hr22, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [houtf, hreg23 _ (by decide), hreg23 _ (by decide), hreg23 _ (by decide),
           hreg23 _ (by decide), hreg23 _ (by decide), hreg23 _ (by decide),
           hx5_21, hx6_21, hx28_21,
           hreg21 _ (by decide) (by decide) (by decide) (by decide) (by decide),
           hreg21 _ (by decide) (by decide) (by decide) (by decide) (by decide),
           hreg21 _ (by decide) (by decide) (by decide) (by decide) (by decide),
           hx7, hx29, hx30]; rfl,
    by rw [heffPres, hm23, hm22, heffE, hx31_21, hx8_21, MachineState.getReg_x0]; rfl⟩

/-- 4e. Symbolic RV64IM execution of `open_dispute()` (`cmd = 4`): `31 ≤ 256` steps, `0` effects. -/
theorem escrow_rv64_open_dispute (st : EscrowState) (a0 a1 a2 : Word)
    (hph : st.phase = PHASE_SHIPPED) :
    let st' : EscrowState := { st with phase := PHASE_DISPUTED }
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList 4#64 a0 a1 a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 6 = st'.toList := by
  intro st'
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, _, _, hx16, _, hx28, hx29, hx30⟩ :=
    step_load6_state st 4#64 a0 a1 a2
  obtain ⟨s7, hs7, hc7, _, hp7, hr7⟩ := step_dispatch_to_cmd1 s6 4#64 (by decide) hcode6 hp6 hx12
  obtain ⟨s9, hs9, hc9, _, hp9, hr9⟩ :=
    step_skip_cmd s7 24 37 1#12 48#13 (hc7.trans hcode6) hp7 (by rw [hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s11, hs11, hc11, _, hp11, hr11⟩ :=
    step_skip_cmd s9 37 50 2#12 48#13 (hc9.trans (hc7.trans hcode6)) hp9 (by rw [hr9 _ (by decide), hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s13, hs13, hc13, _, hp13, hr13⟩ :=
    step_skip_cmd s11 50 66 3#12 60#13 (hc11.trans (hc9.trans (hc7.trans hcode6))) hp11 (by rw [hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s15, hs15, hc15, _, hp15, _, hr15⟩ :=
    step_match_cmd s13 66 4#12 28#13 (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6)))) hp13
      (by rw [hr13 _ (by decide), hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; rfl) rfl rfl rfl (by decide) (by decide)
  have hcode15 := hc15.trans (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6))))
  have hreg15 : ∀ r, r ≠ .x31 → s15.getReg r = s6.getReg r := fun r h31 => by rw [hr15 r h31, hr13 r h31, hr11 r h31, hr9 r h31, hr7]
  obtain ⟨s16, hs16, hp16', hc16, _, _, hr16⟩ := mk_step_reg (by decide) (step_ADDI s15 .x31 .x0 2#12 (fetch_at_code s15 68 _ hcode15 hp15 rfl (by decide)))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 69) := by rw [hp16', hp15]; rfl
  have hx5_16 : s16.getReg .x5 = PHASE_SHIPPED := by rw [hr16, if_neg (by decide), hreg15 _ (by decide), hx5, hph]
  have hx31_16 : s16.getReg .x31 = 2#64 := by rw [hr16, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s17, hs17, hp17', hc17, _, _, hr17⟩ := mk_step_pc (step_BNE s16 .x5 .x31 148#13 (fetch_at_code s16 69 _ (hc16.trans hcode15) hp16 rfl (by decide)) rfl (by intro _; rw [hp16]; rfl))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 70) := by rw [hp17', hx5_16, hx31_16]; simp [hp16]; rfl
  have hcode17 := hc17.trans (hc16.trans hcode15)
  obtain ⟨s18, hs18, hp18', hc18, _, _, hr18⟩ := mk_step_reg (by decide) (step_ADDI s17 .x5 .x0 3#12 (fetch_at_code s17 70 _ hcode17 hp17 rfl (by decide)))
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hp18', hp17]; rfl
  obtain ⟨s19, hs19, hp19', hc19, _, _, hr19⟩ := mk_step_reg (by decide) (step_ADDI s18 .x8 .x0 0#12 (fetch_at_code s18 71 _ (hc18.trans hcode17) hp18 rfl (by decide)))
  have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 72) := by rw [hp19', hp18]; rfl
  obtain ⟨s20, hs20, hp20', hc20, _, _, hr20⟩ := mk_step_reg (by decide) (step_ADDI s19 .x9 .x0 0#12 (fetch_at_code s19 72 _ (hc19.trans (hc18.trans hcode17)) hp19 rfl (by decide)))
  have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 73) := by rw [hp20', hp19]; rfl
  have hjal := step_JAL s20 .x0 92#21 (fetch_at_code s20 73 _ (hc20.trans (hc19.trans (hc18.trans hcode17))) hp20 rfl (by decide)) rfl (by rw [hp20]; rfl)
  simp only [MachineState.setReg_x0] at hjal
  obtain ⟨s21, hs21, hp21', hc21, _, _, hr21⟩ := mk_step_pc hjal
  have hp21 : s21.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) := by rw [hp21', hp20]; rfl
  have hreg21 : ∀ r, r ≠ .x5 → r ≠ .x8 → r ≠ .x9 → r ≠ .x31 → s21.getReg r = s6.getReg r :=
    fun r h5 h8 h9 h31 => by rw [hr21, hr20, if_neg h9, hr19, if_neg h8, hr18, if_neg h5, hr17, hr16, if_neg h31, hreg15 r h31]
  have hx5_21 : s21.getReg .x5 = PHASE_DISPUTED := by rw [hr21, hr20, if_neg (by decide), hr19, if_neg (by decide), hr18, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit6_ret s21 96 0#12 .x8 .x9 (hc21.trans (hc20.trans (hc19.trans (hc18.trans hcode17)))) hp21
      (by rw [hreg21 _ (by decide) (by decide) (by decide) (by decide), hx1])
      (by rw [hreg21 _ (by decide) (by decide) (by decide) (by decide), hx16])
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 6 s15 = some s21 := by
    rw [stepN_cons 5 s15 s16 hs16, stepN_cons 4 s16 s17 hs17, stepN_cons 3 s17 s18 hs18,
        stepN_cons 2 s18 s19 hs19, stepN_cons 1 s19 s20 hs20, stepN_cons 0 s20 s21 hs21, stepN_zero]
  refine ⟨6 + 1 + 2 + 2 + 2 + 2 + 6 + 10, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hs7) hs9) hs11) hs13) hs15) hmid) hrO,
    by decide, hpcf, hx10f,
    by rw [hx11f, hr21, hr20, if_neg (by decide), hr19, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [hx12f, hr21, hr20, if_pos rfl, MachineState.getReg_x0]; rfl,
    by rw [houtf, hx5_21, hreg21 _ (by decide) (by decide) (by decide) (by decide),
           hreg21 _ (by decide) (by decide) (by decide) (by decide), hreg21 _ (by decide) (by decide) (by decide) (by decide),
           hreg21 _ (by decide) (by decide) (by decide) (by decide), hreg21 _ (by decide) (by decide) (by decide) (by decide),
           hx6, hx7, hx28, hx29, hx30]; rfl⟩

/-- 4f. Symbolic RV64IM execution of `arbitrate(award_seller)` (`cmd = 5`): BOTH seller and buyer
        branches verified in `≤ 41 ≤ 256` steps with exact `escrow_settled` effect! -/
theorem escrow_rv64_arbitrate (st : EscrowState) (awardSeller a1 a2 : Word)
    (hph : st.phase = PHASE_DISPUTED) :
    let st' : EscrowState :=
      if awardSeller ≠ 0#64 then
        { st with phase := PHASE_RELEASED, sellerBal := st.sellerBal + st.escrowBal, escrowBal := 0#64 }
      else
        { st with phase := PHASE_REFUNDED, buyerBal := st.buyerBal + st.escrowBal, escrowBal := 0#64 }
    let eff : EffectRecord :=
      if awardSeller ≠ 0#64 then effEscrowSettled 1#64 st.escrowBal else effEscrowSettled 0#64 st.escrowBal
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList 5#64 awardSeller a1 a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 0#64 ∧ s'.getReg .x11 = st.escrowBal ∧ s'.getReg .x12 = 1#64 ∧
      readOutWords s'.mem 6 = st'.toList ∧
      readEffects s'.mem 1 = [eff] := by
  intro st' eff
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, hx13, _, hx16, hx17, hx28, hx29, hx30⟩ :=
    step_load6_state st 5#64 awardSeller a1 a2
  obtain ⟨s7, hs7, hc7, _, hp7, hr7⟩ := step_dispatch_to_cmd1 s6 5#64 (by decide) hcode6 hp6 hx12
  obtain ⟨s9, hs9, hc9, _, hp9, hr9⟩ :=
    step_skip_cmd s7 24 37 1#12 48#13 (hc7.trans hcode6) hp7 (by rw [hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s11, hs11, hc11, _, hp11, hr11⟩ :=
    step_skip_cmd s9 37 50 2#12 48#13 (hc9.trans (hc7.trans hcode6)) hp9 (by rw [hr9 _ (by decide), hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s13, hs13, hc13, _, hp13, hr13⟩ :=
    step_skip_cmd s11 50 66 3#12 60#13 (hc11.trans (hc9.trans (hc7.trans hcode6))) hp11 (by rw [hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s15, hs15, hc15, _, hp15, hr15⟩ :=
    step_skip_cmd s13 66 74 4#12 28#13 (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6)))) hp13
      (by rw [hr13 _ (by decide), hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; decide) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s17, hs17, hc17, _, hp17, _, hr17⟩ :=
    step_match_cmd s15 74 5#12 124#13 (hc15.trans (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6))))) hp15
      (by rw [hr15 _ (by decide), hr13 _ (by decide), hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; rfl) rfl rfl rfl (by decide) (by decide)
  have hcode17 := hc17.trans (hc15.trans (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6)))))
  have hreg17 : ∀ r, r ≠ .x31 → s17.getReg r = s6.getReg r := fun r h31 => by
    rw [hr17 r h31, hr15 r h31, hr13 r h31, hr11 r h31, hr9 r h31, hr7]
  obtain ⟨s18, hs18, hp18', hc18, _, _, hr18⟩ := mk_step_reg (by decide) (step_ADDI s17 .x31 .x0 3#12 (fetch_at_code s17 76 _ hcode17 hp17 rfl (by decide)))
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 77) := by rw [hp18', hp17]; rfl
  have hx5_18 : s18.getReg .x5 = PHASE_DISPUTED := by rw [hr18, if_neg (by decide), hreg17 _ (by decide), hx5, hph]
  have hx31_18 : s18.getReg .x31 = 3#64 := by rw [hr18, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s19, hs19, hp19', hc19, _, _, hr19⟩ := mk_step_pc (step_BNE s18 .x5 .x31 116#13 (fetch_at_code s18 77 _ (hc18.trans hcode17) hp18 rfl (by decide)) rfl (by intro _; rw [hp18]; rfl))
  have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 78) := by rw [hp19', hx5_18, hx31_18]; simp [hp18]; rfl
  have hcode19 := hc19.trans (hc18.trans hcode17)
  have hreg19 : ∀ r, r ≠ .x31 → s19.getReg r = s6.getReg r := fun r h31 => by rw [hr19, hr18, if_neg h31, hreg17 r h31]
  obtain ⟨s20, hs20, hp20', hc20, _, _, hr20⟩ := mk_step_reg (by decide) (step_ADDI s19 .x8 .x28 0#12 (fetch_at_code s19 78 _ hcode19 hp19 rfl (by decide)))
  have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 79) := by rw [hp20', hp19]; rfl
  obtain ⟨s21, hs21, hp21', hc21, _, _, hr21⟩ := mk_step_reg (by decide) (step_ADDI s20 .x28 .x0 0#12 (fetch_at_code s20 79 _ (hc20.trans hcode19) hp20 rfl (by decide)))
  have hp21 : s21.pc = CODE_BASE + BitVec.ofNat 64 (4 * 80) := by rw [hp21', hp20]; rfl
  obtain ⟨s22, hs22, hp22', hc22, _, _, hr22⟩ := mk_step_reg (by decide) (step_ADDI s21 .x31 .x0 2#12 (fetch_at_code s21 80 _ (hc21.trans (hc20.trans hcode19)) hp21 rfl (by decide)))
  have hp22 : s22.pc = CODE_BASE + BitVec.ofNat 64 (4 * 81) := by rw [hp22', hp21]; rfl
  obtain ⟨s23, hs23, hp23', hc23, _, _, hr23⟩ := mk_step_reg (by decide) (step_ADDI s22 .x9 .x0 1#12 (fetch_at_code s22 81 _ (hc22.trans (hc21.trans (hc20.trans hcode19))) hp22 rfl (by decide)))
  have hp23 : s23.pc = CODE_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hp23', hp22]; rfl
  obtain ⟨s24, hs24, hp24', hc24, _, _, hr24⟩ := mk_step_pc (step_BEQ s23 .x13 .x0 32#13 (fetch_at_code s23 82 _ (hc23.trans (hc22.trans (hc21.trans (hc20.trans hcode19)))) hp23 rfl (by decide)) rfl (by intro _; rw [hp23]; rfl))
  have hcode24 := hc24.trans (hc23.trans (hc22.trans (hc21.trans (hc20.trans hcode19))))
  have hpre24 : stepN 24 (initMachineState sessionEscrowWords st.toList 5#64 awardSeller a1 a2) = some s24 := by
    have h7 : stepN 7 s17 = some s24 := by
      rw [stepN_cons 6 s17 s18 hs18, stepN_cons 5 s18 s19 hs19, stepN_cons 4 s19 s20 hs20,
          stepN_cons 3 s20 s21 hs21, stepN_cons 2 s21 s22 hs22, stepN_cons 1 s22 s23 hs23, stepN_cons 0 s23 s24 hs24, stepN_zero]
    exact stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hs7) hs9) hs11) hs13) hs15) hs17) h7
  have hreg24 : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x28 → r ≠ .x31 → s24.getReg r = s6.getReg r :=
    fun r h8 h9 h28 h31 => by rw [hr24, hr23, if_neg h9, hr22, if_neg h31, hr21, if_neg h28, hr20, if_neg h8, hreg19 r h31]
  have hx8_24 : s24.getReg .x8 = st.escrowBal := by rw [hr24, hr23, if_neg (by decide), hr22, if_neg (by decide), hr21, if_neg (by decide), hr20, if_pos rfl, hreg19 _ (by decide), hx28, add_imm_zero]
  have hx9_24 : s24.getReg .x9 = 1#64 := by rw [hr24, hr23, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx13_23 : s23.getReg .x13 = awardSeller := by rw [hr23, if_neg (by decide), hr22, if_neg (by decide), hr21, if_neg (by decide), hr20, if_neg (by decide), hreg19 _ (by decide), hx13]
  have hx28_24 : s24.getReg .x28 = 0#64 := by rw [hr24, hr23, if_neg (by decide), hr22, if_neg (by decide), hr21, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx31_24 : s24.getReg .x31 = 2#64 := by rw [hr24, hr23, if_neg (by decide), hr22, if_pos rfl, MachineState.getReg_x0]; rfl
  by_cases ha : awardSeller ≠ 0#64
  · have hbe : (s23.getReg .x13 == s23.getReg .x0) = false := by rw [hx13_23, MachineState.getReg_x0]; exact beq_false_of_ne ha
    have hp24 : s24.pc = CODE_BASE + BitVec.ofNat 64 (4 * 83) := by rw [hp24', hbe]; simp [hp23]; rfl
    obtain ⟨s25, hs25, hp25', hc25, _, _, hr25⟩ := mk_step_reg (by decide) (step_ADD s24 .x7 .x7 .x8 (fetch_at_code s24 83 _ hcode24 hp24 rfl (by decide)))
    have hp25 : s25.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by rw [hp25', hp24]; rfl
    obtain ⟨s26, hs26, hp26', hc26, _, _, hr26⟩ := mk_step_reg (by decide) (step_ADDI s25 .x5 .x0 4#12 (fetch_at_code s25 84 _ (hc25.trans hcode24) hp25 rfl (by decide)))
    have hp26 : s26.pc = CODE_BASE + BitVec.ofNat 64 (4 * 85) := by rw [hp26', hp25]; rfl
    have hcode26 := hc26.trans (hc25.trans hcode24)
    have hreg26 : ∀ r, r ≠ .x5 → r ≠ .x7 → s26.getReg r = s24.getReg r := fun r h5 h7 => by rw [hr26, if_neg h5, hr25, if_neg h7]
    obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
      step_write_eff1 s26 85 .x31 .x9 .x8 .x0 hcode26 hp26 (by rw [hreg26 _ (by decide) (by decide), hreg24 _ (by decide) (by decide) (by decide) (by decide), hx17]) rfl rfl rfl rfl (by decide)
    have hjal := step_JAL sE .x0 28#21 (fetch_at_code sE 89 _ (hcE.trans hcode26) hpE rfl (by decide)) rfl (by rw [hpE]; rfl)
    simp only [MachineState.setReg_x0] at hjal
    obtain ⟨s27, hs27, hp27', hc27, hm27, _, hr27⟩ := mk_step_pc hjal
    have hp27 : s27.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) := by rw [hp27', hpE]; rfl
    obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
      step_emit6_ret s27 96 0#12 .x8 .x9 (hc27.trans (hcE.trans hcode26)) hp27
        (by rw [hr27, hregE, hreg26 _ (by decide) (by decide), hreg24 _ (by decide) (by decide) (by decide) (by decide), hx1])
        (by rw [hr27, hregE, hreg26 _ (by decide) (by decide), hreg24 _ (by decide) (by decide) (by decide) (by decide), hx16])
        (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have h2 : stepN 2 s24 = some s26 := by rw [stepN_cons 1 s24 s25 hs25, stepN_cons 0 s25 s26 hs26, stepN_zero]
    refine ⟨24 + 2 + 4 + 1 + 10, sf, stepN_trans (stepN_trans (stepN_trans (stepN_trans hpre24 h2) hrE) (by rw [stepN_one]; exact hs27)) hrO,
      by decide, hpcf, hx10f,
      by rw [hx11f, hr27, hregE, hreg26 _ (by decide) (by decide), hx8_24],
      by rw [hx12f, hr27, hregE, hreg26 _ (by decide) (by decide), hx9_24], ?_, ?_⟩
    · dsimp only [st']; rw [if_pos ha]
      have hx5_26 : s26.getReg .x5 = PHASE_RELEASED := by rw [hr26, if_pos rfl, MachineState.getReg_x0]; rfl
      have hx7_26 : s26.getReg .x7 = st.sellerBal + st.escrowBal := by
        rw [hr26, if_neg (by decide), hr25, if_pos rfl, hreg24 .x7 (by decide) (by decide) (by decide) (by decide), hx7, hx8_24]
      rw [houtf, hr27, hr27, hr27, hr27, hr27, hr27, hregE, hregE, hregE, hregE, hregE, hregE,
          hx5_26, hx7_26,
          hreg26 .x6 (by decide) (by decide), hreg26 .x28 (by decide) (by decide),
          hreg26 .x29 (by decide) (by decide), hreg26 .x30 (by decide) (by decide),
          hx28_24,
          hreg24 .x6 (by decide) (by decide) (by decide) (by decide),
          hreg24 .x29 (by decide) (by decide) (by decide) (by decide),
          hreg24 .x30 (by decide) (by decide) (by decide) (by decide),
          hx6, hx29, hx30]; rfl
    · dsimp only [eff]; rw [if_pos ha]
      rw [heffPres, hm27, heffE, hreg26 .x31 (by decide) (by decide), hreg26 .x9 (by decide) (by decide),
          hreg26 .x8 (by decide) (by decide), hx31_24, hx9_24, hx8_24, MachineState.getReg_x0]; rfl
  · have ha0 : awardSeller = 0#64 := Classical.not_not.mp ha
    have hp24 : s24.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hp24', hx13_23, ha0, MachineState.getReg_x0]; simp [hp23]; rfl
    obtain ⟨s25, hs25, hp25', hc25, _, _, hr25⟩ := mk_step_reg (by decide) (step_ADD s24 .x6 .x6 .x8 (fetch_at_code s24 90 _ hcode24 hp24 rfl (by decide)))
    have hp25 : s25.pc = CODE_BASE + BitVec.ofNat 64 (4 * 91) := by rw [hp25', hp24]; rfl
    obtain ⟨s26, hs26, hp26', hc26, _, _, hr26⟩ := mk_step_reg (by decide) (step_ADDI s25 .x5 .x0 5#12 (fetch_at_code s25 91 _ (hc25.trans hcode24) hp25 rfl (by decide)))
    have hp26 : s26.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp26', hp25]; rfl
    have hcode26 := hc26.trans (hc25.trans hcode24)
    have hreg26 : ∀ r, r ≠ .x5 → r ≠ .x6 → s26.getReg r = s24.getReg r := fun r h5 h6 => by rw [hr26, if_neg h5, hr25, if_neg h6]
    obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
      step_write_eff1 s26 92 .x31 .x0 .x8 .x0 hcode26 hp26 (by rw [hreg26 _ (by decide) (by decide), hreg24 _ (by decide) (by decide) (by decide) (by decide), hx17]) rfl rfl rfl rfl (by decide)
    obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
      step_emit6_ret sE 96 0#12 .x8 .x9 (hcE.trans hcode26) hpE
        (by rw [hregE, hreg26 _ (by decide) (by decide), hreg24 _ (by decide) (by decide) (by decide) (by decide), hx1])
        (by rw [hregE, hreg26 _ (by decide) (by decide), hreg24 _ (by decide) (by decide) (by decide) (by decide), hx16])
        (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have h2 : stepN 2 s24 = some s26 := by rw [stepN_cons 1 s24 s25 hs25, stepN_cons 0 s25 s26 hs26, stepN_zero]
    refine ⟨24 + 2 + 4 + 10, sf, stepN_trans (stepN_trans (stepN_trans hpre24 h2) hrE) hrO,
      by decide, hpcf, hx10f,
      by rw [hx11f, hregE, hreg26 _ (by decide) (by decide), hx8_24],
      by rw [hx12f, hregE, hreg26 _ (by decide) (by decide), hx9_24], ?_, ?_⟩
    · dsimp only [st']; rw [if_neg ha]
      have hx5_26 : s26.getReg .x5 = PHASE_REFUNDED := by rw [hr26, if_pos rfl, MachineState.getReg_x0]; rfl
      have hx6_26 : s26.getReg .x6 = st.buyerBal + st.escrowBal := by
        rw [hr26, if_neg (by decide), hr25, if_pos rfl, hreg24 .x6 (by decide) (by decide) (by decide) (by decide), hx6, hx8_24]
      rw [houtf, hregE, hregE, hregE, hregE, hregE, hregE, hx5_26, hx6_26,
          hreg26 .x7 (by decide) (by decide), hreg26 .x28 (by decide) (by decide),
          hreg26 .x29 (by decide) (by decide), hreg26 .x30 (by decide) (by decide),
          hx28_24,
          hreg24 .x7 (by decide) (by decide) (by decide) (by decide),
          hreg24 .x29 (by decide) (by decide) (by decide) (by decide),
          hreg24 .x30 (by decide) (by decide) (by decide) (by decide),
          hx7, hx29, hx30]; rfl
    · dsimp only [eff]; rw [if_neg ha]
      rw [heffPres, heffE, hreg26 .x31 (by decide) (by decide), hreg26 .x0 (by decide) (by decide),
          hreg26 .x8 (by decide) (by decide), hx31_24, hx8_24, MachineState.getReg_x0]; rfl

/-- 4g. Symbolic RV64IM execution of any out-of-range command (`cmd ≥ 6`): atomic zero-effect reject in `27 ≤ 256` steps! -/
theorem escrow_rv64_unknown_cmd_reject (st : EscrowState) (cmd a0 a1 a2 : Word)
    (hge : 6 ≤ cmd.toNat) :
    ∃ steps s',
      stepN steps (initMachineState sessionEscrowWords st.toList cmd a0 a1 a2) = some s' ∧
      steps ≤ ESCROW_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧ s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 6 = st.toList := by
  have hne : ∀ k : BitVec 12, k.toNat < 6 → cmd ≠ BitVec.signExtend 64 k := fun k hk heq => by
    have hn := congrArg BitVec.toNat heq
    have hse : (BitVec.signExtend 64 k).toNat = k.toNat := by
      have : k.toNat < 2048 := by omega
      simp [BitVec.signExtend, BitVec.toInt]; omega
    omega
  have hne0 : cmd ≠ 0#64 := fun heq => by have := congrArg BitVec.toNat heq; simp at this; omega
  obtain ⟨s6, hs6, hcode6, hp6, hx1, hx5, hx6, hx7, hx12, _, _, hx16, _, hx28, hx29, hx30⟩ :=
    step_load6_state st cmd a0 a1 a2
  obtain ⟨s7, hs7, hc7, _, hp7, hr7⟩ := step_dispatch_to_cmd1 s6 cmd hne0 hcode6 hp6 hx12
  obtain ⟨s9, hs9, hc9, _, hp9, hr9⟩ :=
    step_skip_cmd s7 24 37 1#12 48#13 (hc7.trans hcode6) hp7 (by rw [hr7, hx12]; exact hne 1#12 (by decide)) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s11, hs11, hc11, _, hp11, hr11⟩ :=
    step_skip_cmd s9 37 50 2#12 48#13 (hc9.trans (hc7.trans hcode6)) hp9 (by rw [hr9 _ (by decide), hr7, hx12]; exact hne 2#12 (by decide)) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s13, hs13, hc13, _, hp13, hr13⟩ :=
    step_skip_cmd s11 50 66 3#12 60#13 (hc11.trans (hc9.trans (hc7.trans hcode6))) hp11 (by rw [hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; exact hne 3#12 (by decide)) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s15, hs15, hc15, _, hp15, hr15⟩ :=
    step_skip_cmd s13 66 74 4#12 28#13 (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6)))) hp13
      (by rw [hr13 _ (by decide), hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; exact hne 4#12 (by decide)) rfl rfl rfl (by decide) (by decide) (by decide)
  obtain ⟨s17, hs17, hc17, _, hp17, hr17⟩ :=
    step_skip_cmd s15 74 106 5#12 124#13 (hc15.trans (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6))))) hp15
      (by rw [hr15 _ (by decide), hr13 _ (by decide), hr11 _ (by decide), hr9 _ (by decide), hr7, hx12]; exact hne 5#12 (by decide)) rfl rfl rfl (by decide) (by decide) (by decide)
  have hreg17 : ∀ r, r ≠ .x31 → s17.getReg r = s6.getReg r := fun r h31 => by
    rw [hr17 r h31, hr15 r h31, hr13 r h31, hr11 r h31, hr9 r h31, hr7]
  obtain ⟨sf, hrR, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit6_ret s17 106 1#12 .x0 .x0
      (hc17.trans (hc15.trans (hc13.trans (hc11.trans (hc9.trans (hc7.trans hcode6)))))) hp17
      (by rw [hreg17 _ (by decide), hx1]) (by rw [hreg17 _ (by decide), hx16])
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨6 + 1 + 2 + 2 + 2 + 2 + 2 + 10, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs6 hs7) hs9) hs11) hs13) hs15) hs17) hrR,
    by decide, hpcf, hx10f,
    by rw [hx11f, MachineState.getReg_x0], by rw [hx12f, MachineState.getReg_x0],
    by rw [houtf, hreg17 _ (by decide), hreg17 _ (by decide), hreg17 _ (by decide),
           hreg17 _ (by decide), hreg17 _ (by decide), hreg17 _ (by decide),
           hx5, hx6, hx7, hx28, hx29, hx30]; rfl⟩

end WrelaDomainTargets.SessionEscrow
