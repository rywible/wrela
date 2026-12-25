/-
  SelfStabCounterProof.lean:
  v4 AC 3 — Self-stabilizing 4-word machine RV64IM binary (`self_stab_counter.bin`)
  and 6-kernel `SelfStabilizing 2` (`recover within 2 steps`) convergence proof matching
  `specs/v4/self_stab_counter.wrela` and `Wrela.Core.RelationsAndOwnership.SelfStabilizing`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import Wrela.Constitution.Bridge
import Wrela.Core.RelationsAndOwnership

namespace WrelaV4V5.SelfStabCounter

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Core.RelationsAndOwnership

/-- Exact 84-word RV64IM machine binary matching `cas_seed/v4_v5_proofs/bins/self_stab_counter.bin`. -/
def selfStabCounterWords : List InstWord :=
  [ 0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x06061463#32
  , 0x00028e93#32, 0x100001ef#32, 0x3e800f13#32, 0x025f6863#32, 0x02629a63#32
  , 0x03d39863#32, 0x00100e13#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32
  , 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32
  , 0x3e800293#32, 0x00000e93#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32
  , 0x00083c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32
  , 0x00100f93#32, 0x05f61863#32, 0x07fe1c63#32, 0x3e800f13#32, 0x07e2f863#32
  , 0x06629663#32, 0x00028e93#32, 0x084001ef#32, 0x07d39063#32, 0x00128293#32
  , 0x00028e93#32, 0x074001ef#32, 0x00100e13#32, 0x00583023#32, 0x00583423#32
  , 0x01d83823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32
  , 0x00008067#32, 0x00200f93#32, 0x03f61463#32, 0x00100e13#32, 0x00083023#32
  , 0x00083423#32, 0x00083823#32, 0x01c83c23#32, 0x00000513#32, 0x00000593#32
  , 0x00000613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32
  , 0x01c83c23#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32
  , 0x020edf93#32, 0x01feceb3#32, 0x010edf93#32, 0x01feceb3#32, 0x008edf93#32
  , 0x01feceb3#32, 0x004edf93#32, 0x01feceb3#32, 0x002edf93#32, 0x01feceb3#32
  , 0x001edf93#32, 0x01feceb3#32, 0x001efe93#32, 0x00018067#32 ]

/-- Exact 64-bit XOR-fold bit-parity computed by the `calc_parity` subroutine (words 70..83). -/
def bitParity64 (w : Word) : Word :=
  let w1 := w ^^^ BitVec.ushiftRight w 32
  let w2 := w1 ^^^ BitVec.ushiftRight w1 16
  let w3 := w2 ^^^ BitVec.ushiftRight w2 8
  let w4 := w3 ^^^ BitVec.ushiftRight w3 4
  let w5 := w4 ^^^ BitVec.ushiftRight w4 2
  let w6 := w5 ^^^ BitVec.ushiftRight w5 1
  w6 &&& BitVec.signExtend 64 1#12

theorem bitParity64_1000 : bitParity64 1000#64 = 0#64 := rfl
theorem bitParity64_0 : bitParity64 0#64 = 0#64 := rfl

/-- 4-word durable state of `self_stab_counter`: `[count, mirror, parity, clean]`. -/
structure CounterState where
  count  : Word
  mirror : Word
  parity : Word
  clean  : Word
  deriving DecidableEq, BEq, Repr

def CounterState.toList (st : CounterState) : List Word :=
  [st.count, st.mirror, st.parity, st.clean]

/-- Constitutional safety invariant (`specs/v4/self_stab_counter.wrela`):
    `count ≤ 1000`, `mirror = count`, `parity = bitParity64 count`, `clean = 1`. -/
def CounterInv (st : CounterState) : Prop :=
  st.count.toNat ≤ 1000 ∧
  st.mirror = st.count ∧
  st.parity = bitParity64 st.count ∧
  st.clean = 1#64

/-- Pure mathematical `scrub()` transition matching `cmd = 0` of `self_stab_counter.bin`. -/
def scrubStep (st : CounterState) : CounterState :=
  if BitVec.ult 1000#64 st.count then
    { count := 1000#64, mirror := 1000#64, parity := 0#64, clean := 0#64 }
  else if st.count != st.mirror || st.parity != bitParity64 st.count then
    { count := st.count, mirror := st.count, parity := bitParity64 st.count, clean := 0#64 }
  else
    { count := st.count, mirror := st.count, parity := bitParity64 st.count, clean := 1#64 }

/-- Proved `recover within 2 steps` self-stabilization theorem (`SelfStabilizing 2`):
    from ANY arbitrary bit-flipped 4-word state `st`, 2 or more `scrubStep`s enter and
    permanently preserve `CounterInv`! -/
theorem self_stab_counter_recover_within_2_steps :
    SelfStabilizing 2 CounterInv scrubStep := by
  apply selfStabilizing_of_entry_and_closed
  · intro st
    change CounterInv (scrubStep (scrubStep st))
    unfold scrubStep
    by_cases hgt : BitVec.ult 1000#64 st.count = true
    · simp only [hgt, ↓reduceIte]
      have h1000 : BitVec.ult 1000#64 1000#64 = false := rfl
      have hp1000 : bitParity64 1000#64 = 0#64 := rfl
      simp [h1000, hp1000, CounterInv]
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
      have hle : st.count.toNat ≤ 1000 := by
        simp only [BitVec.ult, decide_eq_true_eq] at hgt
        have h1000 : (1000#64 : Word).toNat = 1000 := rfl
        omega
      by_cases hbad : (st.count != st.mirror || st.parity != bitParity64 st.count) = true
      · simp only [hbad, ↓reduceIte, hgt, Bool.false_eq_true, bne_self_eq_false, Bool.or_self]
        exact ⟨hle, rfl, rfl, rfl⟩
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, hgt, bne_self_eq_false, Bool.or_self]
        exact ⟨hle, rfl, rfl, rfl⟩
  · intro st ⟨hle, hmir, hpar, _⟩
    unfold scrubStep
    have hnotGt : BitVec.ult 1000#64 st.count = false := by
      unfold BitVec.ult
      have h1000 : (1000#64 : Word).toNat = 1000 := rfl
      simp [h1000]; omega
    simp only [hnotGt, Bool.false_eq_true, ↓reduceIte, hmir, hpar, bne_self_eq_false, Bool.or_self]
    exact ⟨hle, rfl, rfl, rfl⟩

/-- Tightness proof: `scrubStep` strictly needs 2 steps (fails `SelfStabilizing 1`),
    because a corrupted state repairs its mirror/parity on step 1 with `clean = 0` and
    promotes to `clean = 1` on step 2. -/
theorem self_stab_counter_not_1_step :
    ¬ SelfStabilizing 1 CounterInv scrubStep := by
  intro h1
  let bad : CounterState :=
    { count := 999999#64, mirror := 42#64, parity := 7#64, clean := 1#64 }
  have hinv : CounterInv (scrubStep bad) := h1 bad 1 (Nat.le_refl 1)
  have hcl : (scrubStep bad).clean = 0#64 := rfl
  have hcl1 := hinv.2.2.2
  rw [hcl] at hcl1
  cases hcl1

/-! ## Symbolic RV64IM Execution Proofs for `self_stab_counter.bin` -/

private theorem fetch_at_code (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE selfStabCounterWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : selfStabCounterWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE selfStabCounterWords k hb, hk]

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

private theorem out_disj (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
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

private theorem readOutWords_write4 (m : Word → BitVec 8) (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    readOutWords m4 4 = [w0, w1, w2, w3] := by
  intro m1 m2 m3 m4
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have r0 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w0 := by
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := out_disj 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_same]
  have r1 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w1 := by
    simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r2 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = w2 := by
    simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_same]
  have r3 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = w3 := by
    simp only [m4, a3]
    exact readDword_writeDword_same _ _ _
  change [readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3))] = [w0, w1, w2, w3]
  rw [r0, r1, r2, r3]

/-- Leaf subroutine lemma for `calc_parity` (words 70..83):
    computes `x29 := bitParity64 x29`, clobbers only `x29` & `x31`, and returns to `x3`. -/
private theorem step_calc_parity (s : MachineState) (retPC : Word)
    (hcode : s.code = loadWords CODE_BASE selfStabCounterWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 70))
    (hx3 : s.getReg .x3 = retPC)
    (halign : isAlignedPC (retPC &&& 0xfffffffffffffffe#64) = true) :
    ∃ s', stepN 14 s = some s' ∧
      s'.pc = (retPC &&& 0xfffffffffffffffe#64) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.getReg .x29 = bitParity64 (s.getReg .x29) ∧
      (∀ r, r ≠ .x29 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  let w0 := s.getReg .x29
  -- Fold helper: 2 instructions (SRLI x31, x29, sh; XOR x29, x29, x31)
  have fold2 : ∀ (st : MachineState) (idx : Nat) (sh : BitVec 6),
      st.code = loadWords CODE_BASE selfStabCounterWords →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx) →
      selfStabCounterWords[idx]? = some (encode (.SRLI .x31 .x29 sh)) →
      selfStabCounterWords[idx + 1]? = some (encode (.XOR .x29 .x29 .x31)) →
      4 * (idx + 2) < 2 ^ 64 →
      ∃ st', stepN 2 st = some st' ∧
        st'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
        st'.code = st.code ∧ st'.mem = st.mem ∧
        st'.getReg .x29 = (st.getReg .x29 ^^^ BitVec.ushiftRight (st.getReg .x29) sh.toNat) ∧
        (∀ r, r ≠ .x29 → r ≠ .x31 → st'.getReg r = st.getReg r) := by
    intro st idx sh hcs hps hk0 hk1 hbd
    obtain ⟨t1, ht1, hp1', hc1, hm1, _, hr1⟩ :=
      mk_step_reg (by decide) (step_SRLI st .x31 .x29 sh (fetch_at_code st idx _ hcs hps hk0 (by omega)))
    have hp1 : t1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [hp1', hps, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨t2, ht2, hp2', hc2, hm2, _, hr2⟩ :=
      mk_step_reg (by decide) (step_XOR t1 .x29 .x29 .x31 (fetch_at_code t1 (idx + 1) _ (hc1.trans hcs) hp1 hk1 (by omega)))
    have hp2 : t2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
      rw [hp2', hp1, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨t2, by rw [stepN_cons 1 st t1 ht1, stepN_cons 0 t1 t2 ht2, stepN_zero],
      hp2, hc2.trans hc1, hm2.trans hm1, ?_, ?_⟩
    · rw [hr2, if_pos rfl, hr1, if_neg (by decide), hr1, if_pos rfl]
    · intro r h29 h31; rw [hr2, if_neg h29, hr1, if_neg h31]
  obtain ⟨s1, hs1, hp1, hc1, hm1, hx29_1, hpr1⟩ := fold2 s 70 32#6 hcode hpc rfl rfl (by decide)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hx29_2, hpr2⟩ := fold2 s1 72 16#6 (hc1.trans hcode) hp1 rfl rfl (by decide)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hx29_3, hpr3⟩ := fold2 s2 74 8#6 (hc2.trans (hc1.trans hcode)) hp2 rfl rfl (by decide)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hx29_4, hpr4⟩ := fold2 s3 76 4#6 (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl rfl (by decide)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hx29_5, hpr5⟩ := fold2 s4 78 2#6 (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl rfl (by decide)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hx29_6, hpr6⟩ := fold2 s5 80 1#6 (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl rfl (by decide)
  have hcode6 : s6.code = loadWords CODE_BASE selfStabCounterWords :=
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))
  -- Step 82: ANDI x29, x29, 1
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_ANDI s6 .x29 .x29 1#12 (fetch_at_code s6 82 _ hcode6 hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 83) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = retPC := by
    rw [hr7, if_neg (by decide),
        hpr6 .x3 (by decide) (by decide), hpr5 .x3 (by decide) (by decide),
        hpr4 .x3 (by decide) (by decide), hpr3 .x3 (by decide) (by decide),
        hpr2 .x3 (by decide) (by decide), hpr1 .x3 (by decide) (by decide), hx3]
  -- Step 83: JALR x0, x3, 0
  have hjalr := step_JALR s7 .x0 .x3 0#12
    (fetch_at_code s7 83 _ (hc7.trans hcode6) hp7 rfl (by decide))
    (by rw [hx3_7, add_imm_zero]; exact halign)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s8, hs8, hp8', hc8, hm8, _, hr8⟩ := mk_step_pc hjalr
  have h12 : stepN 12 s = some s6 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs1 hs2) hs3) hs4) hs5) hs6
  have h2 : stepN 2 s6 = some s8 := by
    rw [stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]
  refine ⟨s8, stepN_trans h12 h2, by rw [hp8', hx3_7, add_imm_zero],
    hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))))),
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))), ?_, ?_⟩
  · rw [hr8, hr7, if_pos rfl, hx29_6, hx29_5, hx29_4, hx29_3, hx29_2, hx29_1]
    rfl
  · intro r h29 h31
    rw [hr8, hr7, if_neg h29,
        hpr6 r h29 h31, hpr5 r h29 h31, hpr4 r h29 h31,
        hpr3 r h29 h31, hpr2 r h29 h31, hpr1 r h29 h31]

/-- Reusable 4-word output epilogue helper (4 `SD`s + status/reply/effects + `JALR`). -/
private theorem step_emit4_ret (s : MachineState) (k : Nat) (r0 r1 r2 r3 rRep : Reg)
    (statusImm : BitVec 12)
    (hcode : s.code = loadWords CODE_BASE selfStabCounterWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrRep : rRep ≠ .x10)
    (hk0 : selfStabCounterWords[k]? = some (encode (.SD .x16 r0 0#12)))
    (hk1 : selfStabCounterWords[k + 1]? = some (encode (.SD .x16 r1 8#12)))
    (hk2 : selfStabCounterWords[k + 2]? = some (encode (.SD .x16 r2 16#12)))
    (hk3 : selfStabCounterWords[k + 3]? = some (encode (.SD .x16 r3 24#12)))
    (hk4 : selfStabCounterWords[k + 4]? = some (encode (.ADDI .x10 .x0 statusImm)))
    (hk5 : selfStabCounterWords[k + 5]? = some (encode (.ADDI .x11 rRep 0#12)))
    (hk6 : selfStabCounterWords[k + 6]? = some (encode (.ADDI .x12 .x0 0#12)))
    (hk7 : selfStabCounterWords[k + 7]? = some (encode (.JALR .x0 .x1 0#12)))
    (hbd : 4 * (k + 8) < 2 ^ 64) :
    ∃ s', stepN 8 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      s'.getReg .x11 = s.getReg rRep ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = [s.getReg r0, s.getReg r1, s.getReg r2, s.getReg r3] := by
  have pcStep : ∀ m, 4 * (m + 1) < 2 ^ 64 →
      (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
    intro m hm
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_mem (step_SD s .x16 r0 0#12 (fetch_at_code s k _ hcode hpc hk0 (by omega))
      (by rw [hx16]; exact outBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pcStep k (by omega)]
  have hc1' : s1.code = loadWords CODE_BASE selfStabCounterWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 r1 8#12 (fetch_at_code s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx16]; exact outBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pcStep (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE selfStabCounterWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_mem (step_SD s2 .x16 r2 16#12 (fetch_at_code s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx16]; exact outBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pcStep (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE selfStabCounterWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_mem (step_SD s3 .x16 r3 24#12 (fetch_at_code s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx16]; exact outBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pcStep (k + 3) (by omega)]
  have hc4' : s4.code = loadWords CODE_BASE selfStabCounterWords := hc4.trans hc3'
  obtain ⟨s5, hs5, hp5', hc5, hm5, _, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x10 .x0 statusImm
      (fetch_at_code s4 (k + 4) _ hc4' hp4 hk4 (by omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4, pcStep (k + 4) (by omega)]
  have hc5' : s5.code = loadWords CODE_BASE selfStabCounterWords := hc5.trans hc4'
  obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x11 rRep 0#12
      (fetch_at_code s5 (k + 5) _ hc5' hp5 hk5 (by omega)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5, pcStep (k + 5) (by omega)]
  have hc6' : s6.code = loadWords CODE_BASE selfStabCounterWords := hc6.trans hc5'
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x12 .x0 0#12
      (fetch_at_code s6 (k + 6) _ hc6' hp6 hk6 (by omega)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6, pcStep (k + 6) (by omega)]
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by
    rw [hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, hr3, hr2, hr1, hx1]
  have hjalr := step_JALR s7 .x0 .x1 0#12
    (fetch_at_code s7 (k + 7) _ (hc7.trans hc6') hp7 hk7 (by omega))
    (by rw [hx1_7]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s8, hs8, hp8', _, hm8, _, hr8⟩ := mk_step_pc hjalr
  have hm4Eq : s4.mem =
      writeDword
        (writeDword
          (writeDword
            (writeDword s.mem (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg r0))
            (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg r1))
          (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg r2))
        (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg r3) := by
    have m1 : s1.mem = writeDword s.mem (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg r0) := by
      rw [hm1, hx16]
    have m2 : s2.mem = writeDword s1.mem (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg r1) := by
      rw [hm2, hr1, hx16, hr1]
    have m3 : s3.mem = writeDword s2.mem (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg r2) := by
      rw [hm3, hr2, hr1, hx16, hr2, hr1]
    have m4 : s4.mem = writeDword s3.mem (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg r3) := by
      rw [hm4, hr3, hr2, hr1, hx16, hr3, hr2, hr1]
    rw [m4, m3, m2, m1]
  refine ⟨s8,
    by rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3,
           stepN_cons 4 s3 s4 hs4, stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6,
           stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero],
    by rw [hp8', hx1_7]; rfl,
    by rw [hr8, hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, if_pos rfl, MachineState.getReg_x0, BitVec.zero_add],
    by rw [hr8, hr7, if_neg (by decide), hr6, if_pos rfl, hr5, if_neg hrRep, hr4, hr3, hr2, hr1, add_imm_zero],
    by rw [hr8, hr7, if_pos rfl, MachineState.getReg_x0]; rfl, ?_⟩
  rw [hm8, hm7, hm6, hm5, hm4Eq]
  exact readOutWords_write4 s.mem (s.getReg r0) (s.getReg r1) (s.getReg r2) (s.getReg r3)

/-- Symbolic RV64IM prologue helper: loads 4 state words `[count, mirror, parity, clean]`
    into `(x5, x6, x7, x28)` at PC = idx 4. -/
private theorem step_load4_state (st : CounterState) (cmd a0 a1 a2 : Word) :
    let s0 := initMachineState selfStabCounterWords st.toList cmd a0 a1 a2
    ∃ s4, stepN 4 s0 = some s4 ∧
      s4.code = loadWords CODE_BASE selfStabCounterWords ∧
      s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) ∧
      s4.getReg .x1 = HALT_ADDR ∧
      s4.getReg .x5 = st.count ∧
      s4.getReg .x6 = st.mirror ∧
      s4.getReg .x7 = st.parity ∧
      s4.getReg .x12 = cmd ∧
      s4.getReg .x16 = OUT_BASE ∧
      s4.getReg .x28 = st.clean := by
  intro s0
  have hcode0 : s0.code = loadWords CODE_BASE selfStabCounterWords := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE st.toList := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hld0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = st.count := by
    rw [hmem0]; exact readDword_initPureMem st.toList 0 (by simp [CounterState.toList]) (by simp [CounterState.toList, MAX_ARRAY_LEN])
  have hld1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = st.mirror := by
    rw [hmem0]; exact readDword_initPureMem st.toList 1 (by simp [CounterState.toList]) (by simp [CounterState.toList, MAX_ARRAY_LEN])
  have hld2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = st.parity := by
    rw [hmem0]; exact readDword_initPureMem st.toList 2 (by simp [CounterState.toList]) (by simp [CounterState.toList, MAX_ARRAY_LEN])
  have hld3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = st.clean := by
    rw [hmem0]; exact readDword_initPureMem st.toList 3 (by simp [CounterState.toList]) (by simp [CounterState.toList, MAX_ARRAY_LEN])
  obtain ⟨s1, hs1, hp1', hc1, hm1, _, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12
      (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12
      (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)) (by rw [hr1]; simp [s0]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12
      (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)) (by rw [hr2, hr1]; simp [s0]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12
      (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)) (by rw [hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  refine ⟨s4,
    by rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
    hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))), hp4,
    by rw [hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_pos rfl, hx10_0, hld0],
    by rw [hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_pos rfl, hr1, if_neg (by decide), hm1, hx10_0, hld1],
    by rw [hr4, if_neg (by decide), hr3, if_pos rfl, hr2, if_neg (by decide), hr1, if_neg (by decide), hm2, hm1, hx10_0, hld2],
    by rw [hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr4, if_pos rfl, hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm3, hm2, hm1, hx10_0, hld3]⟩

/-- Exact symbolic RV64IM execution of `scrub()` (`cmd = 0`) on ANY arbitrary (possibly corrupted)
    4-word state `st`: halts at `HALT_ADDR` with `status = 0`, `effects = 0`, and
    `postState = (scrubStep st).toList`! -/
theorem self_stab_counter_rv64_scrub (st : CounterState) (a0 a1 a2 : Word) :
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList 0#64 a0 a1 a2) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = (scrubStep st).count ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = (scrubStep st).toList := by
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, hx5_4, hx6_4, hx7_4, hx12_4, hx16_4, _⟩ :=
    step_load4_state st 0#64 a0 a1 a2
  -- Step 4: BNE x12, x0, 104 (not taken since cmd == 0)
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 104#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- Step 5: ADDI x29, x5, 0
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x29 .x5 0#12 (fetch_at_code s5 5 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  -- Step 6: JAL x3, 256 -> idx 70 (`calc_parity`), x3 = CODE_BASE + 4*7
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_reg (by decide) (step_JAL s6 .x3 256#21
      (fetch_at_code s6 6 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 70) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by
    rw [hr7, if_pos rfl, hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE selfStabCounterWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  -- Call `calc_parity` (14 steps) -> returns to idx 7 with x29 = bitParity64 st.count
  obtain ⟨s8, hs8, hp8', hc8, _, hx29_8', hpr8⟩ :=
    step_calc_parity s7 (CODE_BASE + BitVec.ofNat 64 (4 * 7)) hcode7 hp7 hx3_7 rfl
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp8']; rfl
  have hx29_8 : s8.getReg .x29 = bitParity64 st.count := by
    rw [hx29_8', hr7, if_neg (by decide), hr6, if_pos rfl, hr5, hx5_4, add_imm_zero]
  have hx5_8 : s8.getReg .x5 = st.count := by
    rw [hpr8 .x5 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx5_4]
  have hx6_8 : s8.getReg .x6 = st.mirror := by
    rw [hpr8 .x6 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx6_4]
  have hx7_8 : s8.getReg .x7 = st.parity := by
    rw [hpr8 .x7 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx7_4]
  have hx1_8 : s8.getReg .x1 = HALT_ADDR := by
    rw [hpr8 .x1 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx1_4]
  have hx16_8 : s8.getReg .x16 = OUT_BASE := by
    rw [hpr8 .x16 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx16_4]
  -- Step 7: ADDI x30, x0, 1000
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
    mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at_code s8 7 _ (hc8.trans hcode7) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp9', hp8]; rfl
  have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx5_9 : s9.getReg .x5 = st.count := by rw [hr9, if_neg (by decide), hx5_8]
  -- Step 8: BLTU x30, x5, 48 -> idx 20 (`repair_clamp`) if 1000 < st.count
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ :=
    mk_step_pc (step_BLTU s9 .x30 .x5 48#13
      (fetch_at_code s9 8 _ (hc9.trans (hc8.trans hcode7)) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hcode10 : s10.code = loadWords CODE_BASE selfStabCounterWords := hc10.trans (hc9.trans (hc8.trans hcode7))
  have hpre : stepN 23 (initMachineState selfStabCounterWords st.toList 0#64 a0 a1 a2) = some s10 :=
    stepN_trans (stepN_trans hs4
      (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]))
      (stepN_trans hs8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]))
  by_cases hgt : BitVec.ult 1000#64 st.count = true
  · -- Branch 1: count > 1000 -> repair_clamp (idx 20..29)
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) := by
      rw [hp10', hx30_9, hx5_9, hgt, if_pos rfl, hp9]; rfl
    obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ :=
      mk_step_reg (by decide) (step_ADDI s10 .x5 .x0 1000#12 (fetch_at_code s10 20 _ hcode10 hp10 rfl (by decide)))
    have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hp11', hp10]; rfl
    obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
      mk_step_reg (by decide) (step_ADDI s11 .x29 .x0 0#12 (fetch_at_code s11 21 _ (hc11.trans hcode10) hp11 rfl (by decide)))
    have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp12', hp11]; rfl
    obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf⟩ :=
      step_emit4_ret s12 22 .x5 .x5 .x29 .x0 .x5 0#12 (hc12.trans (hc11.trans hcode10)) hp12
        (by rw [hr12, if_neg (by decide), hr11, if_neg (by decide), hr10, hr9, if_neg (by decide), hx1_8])
        (by rw [hr12, if_neg (by decide), hr11, if_neg (by decide), hr10, hr9, if_neg (by decide), hx16_8])
        (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have hx5_12 : s12.getReg .x5 = 1000#64 := by
      rw [hr12, if_neg (by decide), hr11, if_pos rfl, MachineState.getReg_x0]; rfl
    have hx29_12 : s12.getReg .x29 = 0#64 := by
      rw [hr12, if_pos rfl, MachineState.getReg_x0]; rfl
    refine ⟨23 + 2 + 8, sf,
      stepN_trans (stepN_trans hpre (by rw [stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])) hrEpi,
      hpcf, hx10f, ?_, hx12f, ?_⟩
    · simp only [scrubStep, hgt, ↓reduceIte]; rw [hx11f, hx5_12]
    · simp only [scrubStep, hgt, ↓reduceIte, CounterState.toList]
      rw [houtf, hx5_12, hx29_12, MachineState.getReg_x0]
  · -- count <= 1000 -> check mirror (idx 9) and parity (idx 10)
    have hgtF : BitVec.ult 1000#64 st.count = false := Bool.eq_false_iff.mpr hgt
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by
      rw [hp10', hx30_9, hx5_9, hgtF]; simp [hp9]; rfl
    have hx5_10 : s10.getReg .x5 = st.count := by rw [hr10, hx5_9]
    have hx6_10 : s10.getReg .x6 = st.mirror := by rw [hr10, hr9, if_neg (by decide), hx6_8]
    -- Step 9: BNE x5, x6, 52 -> idx 22 (`repair_keep`)
    obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ :=
      mk_step_pc (step_BNE s10 .x5 .x6 52#13 (fetch_at_code s10 9 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
    have hx29_11 : s11.getReg .x29 = bitParity64 st.count := by
      rw [hr11, hr10, hr9, if_neg (by decide), hx29_8]
    by_cases hmir : (st.count != st.mirror) = true
    · -- Branch 2a: mirror mismatch -> repair_keep (idx 22..29)
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hp11', hx5_10, hx6_10, hmir, if_pos rfl, hp10]; rfl
      obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf⟩ :=
        step_emit4_ret s11 22 .x5 .x5 .x29 .x0 .x5 0#12 (hc11.trans hcode10) hp11
          (by rw [hr11, hr10, hr9, if_neg (by decide), hx1_8])
          (by rw [hr11, hr10, hr9, if_neg (by decide), hx16_8])
          (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      refine ⟨23 + 1 + 8, sf,
        stepN_trans (stepN_trans hpre (by rw [stepN_one]; exact hs11)) hrEpi,
        hpcf, hx10f, ?_, hx12f, ?_⟩
      · dsimp only [scrubStep]; rw [hgtF, hmir]; simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hr11, hx5_10]
      · dsimp only [scrubStep]; rw [hgtF, hmir]; simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, CounterState.toList]
        rw [houtf, hx29_11, hr11, hx5_10, MachineState.getReg_x0]
    · have hmirF : (st.count != st.mirror) = false := Bool.eq_false_iff.mpr hmir
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by
        rw [hp11', hx5_10, hx6_10, hmirF]; simp [hp10]; rfl
      have hx7_11 : s11.getReg .x7 = st.parity := by rw [hr11, hr10, hr9, if_neg (by decide), hx7_8]
      -- Step 10: BNE x7, x29, 48 -> idx 22 (`repair_keep`)
      obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
        mk_step_pc (step_BNE s11 .x7 .x29 48#13 (fetch_at_code s11 10 _ (hc11.trans hcode10) hp11 rfl (by decide)) rfl (by intro _; rw [hp11]; rfl))
      have hx29_12 : s12.getReg .x29 = bitParity64 st.count := by rw [hr12, hx29_11]
      by_cases hpar : (st.parity != bitParity64 st.count) = true
      · -- Branch 2b: parity mismatch -> repair_keep (idx 22..29)
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by
          rw [hp12', hx7_11, hx29_11, hpar, if_pos rfl, hp11]; rfl
        obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf⟩ :=
          step_emit4_ret s12 22 .x5 .x5 .x29 .x0 .x5 0#12 (hc12.trans (hc11.trans hcode10)) hp12
            (by rw [hr12, hr11, hr10, hr9, if_neg (by decide), hx1_8])
            (by rw [hr12, hr11, hr10, hr9, if_neg (by decide), hx16_8])
            (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
        refine ⟨23 + 2 + 8, sf,
          stepN_trans (stepN_trans hpre (by rw [stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])) hrEpi,
          hpcf, hx10f, ?_, hx12f, ?_⟩
        · dsimp only [scrubStep]; rw [hgtF, hmirF, hpar]; simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hr12, hr11, hx5_10]
        · dsimp only [scrubStep]; rw [hgtF, hmirF, hpar]; simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte, CounterState.toList]
          rw [houtf, hx29_12, hr12, hr11, hx5_10, MachineState.getReg_x0]
      · -- Branch 3: already consistent -> promote clean := 1 (idx 11..19)
        have hparF : (st.parity != bitParity64 st.count) = false := Bool.eq_false_iff.mpr hpar
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
          rw [hp12', hx7_11, hx29_11, hparF]; simp [hp11]; rfl
        obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ :=
          mk_step_reg (by decide) (step_ADDI s12 .x28 .x0 1#12
            (fetch_at_code s12 11 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)))
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp13', hp12]; rfl
        obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf⟩ :=
          step_emit4_ret s13 12 .x5 .x5 .x29 .x28 .x5 0#12 (hc13.trans (hc12.trans (hc11.trans hcode10))) hp13
            (by rw [hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx1_8])
            (by rw [hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx16_8])
            (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
        have hx5_13 : s13.getReg .x5 = st.count := by rw [hr13, if_neg (by decide), hr12, hr11, hx5_10]
        have hx29_13 : s13.getReg .x29 = bitParity64 st.count := by rw [hr13, if_neg (by decide), hr12, hx29_11]
        have hx28_13 : s13.getReg .x28 = 1#64 := by rw [hr13, if_pos rfl, MachineState.getReg_x0]; rfl
        refine ⟨23 + 3 + 8, sf,
          stepN_trans (stepN_trans hpre (by rw [stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12,
                                               stepN_cons 0 s12 s13 hs13, stepN_zero])) hrEpi,
          hpcf, hx10f, ?_, hx12f, ?_⟩
        · dsimp only [scrubStep]; rw [hgtF, hmirF, hparF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hx5_13]
        · dsimp only [scrubStep]; rw [hgtF, hmirF, hparF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, CounterState.toList]
          rw [houtf, hx5_13, hx29_13, hx28_13]

/-- End-to-end live RV64IM 2-step self-stabilization theorem:
    starting from ANY arbitrary bit-flipped 4-word state `st`, executing `self_stab_counter.bin`
    twice with `cmd = 0` (`scrub`) produces a `postState2` satisfying `CounterInv`! -/
theorem self_stab_counter_rv64_two_step_recovery (st : CounterState) :
    let st1 := scrubStep st
    let st2 := scrubStep st1
    CounterInv st2 ∧
    ∃ n1 s1 n2 s2,
      stepN n1 (initMachineState selfStabCounterWords st.toList 0#64 0#64 0#64 0#64) = some s1 ∧
      s1.pc = HALT_ADDR ∧ s1.getReg .x10 = 0#64 ∧ readOutWords s1.mem 4 = st1.toList ∧
      stepN n2 (initMachineState selfStabCounterWords st1.toList 0#64 0#64 0#64 0#64) = some s2 ∧
      s2.pc = HALT_ADDR ∧ s2.getReg .x10 = 0#64 ∧ readOutWords s2.mem 4 = st2.toList := by
  intro st1 st2
  have hinv2 : CounterInv st2 := self_stab_counter_recover_within_2_steps st 2 (Nat.le_refl 2)
  obtain ⟨n1, s1, hr1, hp1, hx10_1, _, _, hout1⟩ := self_stab_counter_rv64_scrub st 0#64 0#64 0#64
  obtain ⟨n2, s2, hr2, hp2, hx10_2, _, _, hout2⟩ := self_stab_counter_rv64_scrub st1 0#64 0#64 0#64
  exact ⟨hinv2, n1, s1, n2, s2, hr1, hp1, hx10_1, hout1, hr2, hp2, hx10_2, hout2⟩

/-- Symbolic RV64IM execution of `reset()` (`cmd = 2`): transitions ANY state to `[0, 0, 0, 1]`,
    satisfying `CounterInv`. -/
theorem self_stab_counter_rv64_reset (st : CounterState) :
    let initSt : CounterState := { count := 0#64, mirror := 0#64, parity := 0#64, clean := 1#64 }
    CounterInv initSt ∧
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList 2#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = initSt.toList := by
  intro initSt
  have hinv : CounterInv initSt := ⟨by decide, rfl, bitParity64_0.symm, rfl⟩
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, _, _, _, hx12_4, hx16_4, _⟩ :=
    step_load4_state st 2#64 0#64 0#64 0#64
  -- Step 4: BNE x12, x0, 104 (taken -> idx 30)
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 104#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 30) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- Step 30: ADDI x31, x0, 1
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at_code s5 30 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 31) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 2#64 := by rw [hr6, if_neg (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_pos rfl, MachineState.getReg_x0]; rfl
  -- Step 31: BNE x12, x31, 80 (taken -> idx 51)
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 80#13 (fetch_at_code s6 31 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) := by
    rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  -- Step 51: ADDI x31, x0, 2
  obtain ⟨s8, hs8, hp8', hc8, _, _, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at_code s7 51 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = 2#64 := by rw [hr8, if_neg (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_pos rfl, MachineState.getReg_x0]; rfl
  -- Step 52: BNE x12, x31, 40 (not taken -> idx 53)
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 40#13 (fetch_at_code s8 52 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp9', hx12_8, hx31_8]; simp [hp8]; rfl
  -- Step 53: ADDI x28, x0, 1
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ :=
    mk_step_reg (by decide) (step_ADDI s9 .x28 .x0 1#12
      (fetch_at_code s9 53 _ (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9 rfl (by decide)))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp10', hp9]; rfl
  obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf⟩ :=
    step_emit4_ret s10 54 .x0 .x0 .x0 .x28 .x0 0#12
      (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))))) hp10
      (by rw [hr10, if_neg (by decide), hr9, hr8, if_neg (by decide), hr7, hr6, if_neg (by decide), hr5, hx1_4])
      (by rw [hr10, if_neg (by decide), hr9, hr8, if_neg (by decide), hr7, hr6, if_neg (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10, if_pos rfl, MachineState.getReg_x0]; rfl
  have hmid : stepN 6 s4 = some s10 := by
    rw [stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7,
        stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]
  refine ⟨hinv, 4 + 6 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hrEpi, hpcf, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f, ?_⟩
  rw [houtf, hx28_10, MachineState.getReg_x0]; rfl

end WrelaV4V5.SelfStabCounter
