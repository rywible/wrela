/-
  SelfStabCounterProof.lean:
  v4 AC 3 — Self-stabilizing 4-word machine RV64IM binary (`self_stab_counter.bin`)
  with exact `EFFECT_BASE` emission of BOTH `fault_detected` (tag 0) and `fault_repaired` (tag 1),
  exact symbolic proofs for `scrub()` (`cmd = 0`), `increment()` (`cmd = 1`), `reset()` (`cmd = 2`),
  all reject paths (`increment` guard failures + unknown `cmd >= 3`), and exact step/effect budget
  (`steps ≤ 96`, `effects ≤ 1`) matching `specs/v4/self_stab_counter.wrela` and
  `WrelaCore.Core.RelationsAndOwnership.SelfStabilizing`.

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaDomainTargets.SelfStabCounter

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.RelationsAndOwnership

/-- Exact 104-word RV64IM machine binary matching `cas_seed/domain_target_proofs/bins/self_stab_counter.bin`. -/
def selfStabCounterWords : List InstWord :=
  [ 0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x0a061c63#32
  , 0x00028e93#32, 0x150001ef#32, 0x3e800f13#32, 0x065f6263#32, 0x06629863#32
  , 0x07d39663#32, 0x00100f93#32, 0x03fe1263#32, 0x00583023#32, 0x00583423#32
  , 0x01d83823#32, 0x01f83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32
  , 0x00008067#32, 0x01f8b023#32, 0x0058b423#32, 0x0008b823#32, 0x0008bc23#32
  , 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x01f83c23#32, 0x00000513#32
  , 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x00028f93#32, 0x3e800293#32
  , 0x00000e93#32, 0x0080006f#32, 0x00028f93#32, 0x0008b023#32, 0x01f8b423#32
  , 0x0068b823#32, 0x0008bc23#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32
  , 0x00083c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32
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

/-- Deployment step and effect budgets from `specs/v4/self_stab_counter.wrela`. -/
def SELF_STAB_STEP_BUDGET : Nat := 96
def SELF_STAB_EFFECT_BUDGET : Nat := 1

/-- Exact 64-bit XOR-fold bit-parity computed by the `calc_parity` subroutine (words 90..103). -/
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

/-- Effect constructors matching `specs/v4/self_stab_counter.wrela`. -/
def effFaultDetected (rawCount rawMirror : Word) : EffectRecord :=
  { tag := 0#64, arg0 := rawCount, arg1 := rawMirror, arg2 := 0#64 }

def effFaultRepaired (repairedCount : Word) : EffectRecord :=
  { tag := 1#64, arg0 := repairedCount, arg1 := 0#64, arg2 := 0#64 }

/-- Pure mathematical `scrub()` transition matching `cmd = 0` of `self_stab_counter.bin`. -/
def scrubStep (st : CounterState) : CounterState :=
  if BitVec.ult 1000#64 st.count then
    { count := 1000#64, mirror := 1000#64, parity := 0#64, clean := 0#64 }
  else if st.count != st.mirror || st.parity != bitParity64 st.count then
    { count := st.count, mirror := st.count, parity := bitParity64 st.count, clean := 0#64 }
  else
    { count := st.count, mirror := st.count, parity := bitParity64 st.count, clean := 1#64 }

/-- Exact expected effect list emitted by `scrub()` on state `st` (matching `specs/v4/self_stab_counter.wrela`). -/
def scrubEffects (st : CounterState) : List EffectRecord :=
  if BitVec.ult 1000#64 st.count then
    [effFaultDetected st.count st.mirror]
  else if st.count != st.mirror || st.parity != bitParity64 st.count then
    [effFaultDetected st.count st.mirror]
  else if st.clean != 1#64 then
    [effFaultRepaired st.count]
  else
    []

theorem scrubEffects_len_le (st : CounterState) :
    (scrubEffects st).length ≤ SELF_STAB_EFFECT_BUDGET := by
  unfold scrubEffects SELF_STAB_EFFECT_BUDGET
  by_cases h1 : BitVec.ult 1000#64 st.count = true
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (st.count != st.mirror || st.parity != bitParity64 st.count) = true
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (st.clean != 1#64) = true
      · simp [h3]
      · simp [h3]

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

/-- Tightness proof: `scrubStep` strictly needs 2 steps (fails `SelfStabilizing 1`). -/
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

/-! ## Symbolic RV64IM Execution Helpers -/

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

private theorem eff_disj (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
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

private theorem eff_out_disj (i j : Nat) (hi : i < 4) (hj : j < 4) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have heff : EFFECT_BASE.toNat = 0x40006000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact ⟨by omega, by omega, Or.inl (by omega)⟩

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
    simp only [m4, a3]; exact readDword_writeDword_same _ _ _
  change [readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3))] = [w0, w1, w2, w3]
  rw [r0, r1, r2, r3]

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
    have ⟨d1, d2, d3⟩ := eff_disj 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := eff_disj 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := eff_disj 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_same]
  have r1 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) = e1 := by
    simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := eff_disj 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := eff_disj 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r2 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) = e2 := by
    simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := eff_disj 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_same]
  have r3 : readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) = e3 := by
    simp only [m4, a3]; exact readDword_writeDword_same _ _ _
  change ([EffectRecord.mk (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)))] : List EffectRecord) = _
  rw [r0, r1, r2, r3]

private theorem readEffects_preserve_writeOut4 (m : Word → BitVec 8) (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    readEffects m4 1 = readEffects m 1 := by
  intro m1 m2 m3 m4
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have pres : ∀ i (hi : i < 4), readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) := by
    intro i hi
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := eff_out_disj i 3 hi (by decide)
    have ⟨e1, e2, e3⟩ := eff_out_disj i 2 hi (by decide)
    have ⟨f1, f2, f3⟩ := eff_out_disj i 1 hi (by decide)
    have ⟨g1, g2, g3⟩ := eff_out_disj i 0 hi (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_disjoint _ _ _ _ g1 g2 g3]
  have b0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have b1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have b2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have b3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  change ([EffectRecord.mk (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)))
                           (readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)))] : List EffectRecord) =
         [EffectRecord.mk (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)))
                          (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)))
                          (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)))
                          (readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)))]
  rw [pres 0 (by decide), pres 1 (by decide), pres 2 (by decide), pres 3 (by decide)]

/-- Leaf subroutine lemma for `calc_parity` (words 90..103): 14 steps. -/
private theorem step_calc_parity (s : MachineState) (retPC : Word)
    (hcode : s.code = loadWords CODE_BASE selfStabCounterWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90))
    (hx3 : s.getReg .x3 = retPC)
    (halign : isAlignedPC (retPC &&& 0xfffffffffffffffe#64) = true) :
    ∃ s', stepN 14 s = some s' ∧
      s'.pc = (retPC &&& 0xfffffffffffffffe#64) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.getReg .x29 = bitParity64 (s.getReg .x29) ∧
      (∀ r, r ≠ .x29 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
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
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨t2, ht2, hp2', hc2, hm2, _, hr2⟩ :=
      mk_step_reg (by decide) (step_XOR t1 .x29 .x29 .x31 (fetch_at_code t1 (idx + 1) _ (hc1.trans hcs) hp1 hk1 (by omega)))
    have hp2 : t2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
      rw [hp2', hp1, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨t2, by rw [stepN_cons 1 st t1 ht1, stepN_cons 0 t1 t2 ht2, stepN_zero],
      hp2, hc2.trans hc1, hm2.trans hm1, ?_, ?_⟩
    · rw [hr2, if_pos rfl, hr1, if_neg (by decide), hr1, if_pos rfl]
    · intro r h29 h31; rw [hr2, if_neg h29, hr1, if_neg h31]
  obtain ⟨s1, hs1, hp1, hc1, hm1, hx29_1, hpr1⟩ := fold2 s 90 32#6 hcode hpc rfl rfl (by decide)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hx29_2, hpr2⟩ := fold2 s1 92 16#6 (hc1.trans hcode) hp1 rfl rfl (by decide)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hx29_3, hpr3⟩ := fold2 s2 94 8#6 (hc2.trans (hc1.trans hcode)) hp2 rfl rfl (by decide)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hx29_4, hpr4⟩ := fold2 s3 96 4#6 (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl rfl (by decide)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hx29_5, hpr5⟩ := fold2 s4 98 2#6 (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl rfl (by decide)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hx29_6, hpr6⟩ := fold2 s5 100 1#6 (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl rfl (by decide)
  have hcode6 : s6.code = loadWords CODE_BASE selfStabCounterWords :=
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_ANDI s6 .x29 .x29 1#12 (fetch_at_code s6 102 _ hcode6 hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 103) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = retPC := by
    rw [hr7, if_neg (by decide),
        hpr6 .x3 (by decide) (by decide), hpr5 .x3 (by decide) (by decide),
        hpr4 .x3 (by decide) (by decide), hpr3 .x3 (by decide) (by decide),
        hpr2 .x3 (by decide) (by decide), hpr1 .x3 (by decide) (by decide), hx3]
  have hjalr := step_JALR s7 .x0 .x3 0#12
    (fetch_at_code s7 103 _ (hc7.trans hcode6) hp7 rfl (by decide))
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
  · rw [hr8, hr7, if_pos rfl, hx29_6, hx29_5, hx29_4, hx29_3, hx29_2, hx29_1]; rfl
  · intro r h29 h31
    rw [hr8, hr7, if_neg h29,
        hpr6 r h29 h31, hpr5 r h29 h31, hpr4 r h29 h31,
        hpr3 r h29 h31, hpr2 r h29 h31, hpr1 r h29 h31]

/-- Reusable 4-word output epilogue helper (4 `SD`s + status/reply/effCount + `JALR`, 8 steps). -/
private theorem step_emit4_ret (s : MachineState) (k : Nat) (r0 r1 r2 r3 rRep : Reg)
    (statusImm effImm : BitVec 12)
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
    (hk6 : selfStabCounterWords[k + 6]? = some (encode (.ADDI .x12 .x0 effImm)))
    (hk7 : selfStabCounterWords[k + 7]? = some (encode (.JALR .x0 .x1 0#12)))
    (hbd : 4 * (k + 8) < 2 ^ 64) :
    ∃ s', stepN 8 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      s'.getReg .x11 = s.getReg rRep ∧
      s'.getReg .x12 = BitVec.signExtend 64 effImm ∧
      readOutWords s'.mem 4 = [s.getReg r0, s.getReg r1, s.getReg r2, s.getReg r3] ∧
      readEffects s'.mem 1 = readEffects s.mem 1 := by
  have pcStep : ∀ m, 4 * (m + 1) < 2 ^ 64 →
      (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
    intro m hm; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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
    mk_step_reg (by decide) (step_ADDI s4 .x10 .x0 statusImm (fetch_at_code s4 (k + 4) _ hc4' hp4 hk4 (by omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4, pcStep (k + 4) (by omega)]
  have hc5' : s5.code = loadWords CODE_BASE selfStabCounterWords := hc5.trans hc4'
  obtain ⟨s6, hs6, hp6', hc6, hm6, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x11 rRep 0#12 (fetch_at_code s5 (k + 5) _ hc5' hp5 hk5 (by omega)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5, pcStep (k + 5) (by omega)]
  have hc6' : s6.code = loadWords CODE_BASE selfStabCounterWords := hc6.trans hc5'
  obtain ⟨s7, hs7, hp7', hc7, hm7, _, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x12 .x0 effImm (fetch_at_code s6 (k + 6) _ hc6' hp6 hk6 (by omega)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6, pcStep (k + 6) (by omega)]
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by
    rw [hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, if_neg (by decide), hr4, hr3, hr2, hr1, hx1]
  have hjalr := step_JALR s7 .x0 .x1 0#12 (fetch_at_code s7 (k + 7) _ (hc7.trans hc6') hp7 hk7 (by omega)) (by rw [hx1_7]; rfl)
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
    have m1 : s1.mem = writeDword s.mem (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg r0) := by rw [hm1, hx16]
    have m2 : s2.mem = writeDword s1.mem (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg r1) := by rw [hm2, hr1, hx16, hr1]
    have m3 : s3.mem = writeDword s2.mem (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg r2) := by rw [hm3, hr2, hr1, hx16, hr2, hr1]
    have m4 : s4.mem = writeDword s3.mem (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg r3) := by rw [hm4, hr3, hr2, hr1, hx16, hr3, hr2, hr1]
    rw [m4, m3, m2, m1]
  refine ⟨s8,
    by rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3,
           stepN_cons 4 s3 s4 hs4, stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6,
           stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero],
    by rw [hp8', hx1_7]; rfl,
    by rw [hr8, hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, if_pos rfl, MachineState.getReg_x0, BitVec.zero_add],
    by rw [hr8, hr7, if_neg (by decide), hr6, if_pos rfl, hr5, if_neg hrRep, hr4, hr3, hr2, hr1, add_imm_zero],
    by rw [hr8, hr7, if_pos rfl, MachineState.getReg_x0, BitVec.zero_add],
    by rw [hm8, hm7, hm6, hm5, hm4Eq]; exact readOutWords_write4 s.mem _ _ _ _,
    by rw [hm8, hm7, hm6, hm5, hm4Eq]; exact readEffects_preserve_writeOut4 s.mem _ _ _ _⟩

/-- Reusable 4-word `EFFECT_BASE` record write helper (4 `SD`s to `x17`, 4 steps). -/
private theorem step_write_eff1 (s : MachineState) (k : Nat) (e0 e1 e2 e3 : Reg)
    (hcode : s.code = loadWords CODE_BASE selfStabCounterWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hk0 : selfStabCounterWords[k]? = some (encode (.SD .x17 e0 0#12)))
    (hk1 : selfStabCounterWords[k + 1]? = some (encode (.SD .x17 e1 8#12)))
    (hk2 : selfStabCounterWords[k + 2]? = some (encode (.SD .x17 e2 16#12)))
    (hk3 : selfStabCounterWords[k + 3]? = some (encode (.SD .x17 e3 24#12)))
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
  have hc1' : s1.code = loadWords CODE_BASE selfStabCounterWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_mem (step_SD s1 .x17 e1 8#12 (fetch_at_code s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx17]; exact effectBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pcStep (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE selfStabCounterWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_mem (step_SD s2 .x17 e2 16#12 (fetch_at_code s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx17]; exact effectBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pcStep (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE selfStabCounterWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, _, hr4⟩ :=
    mk_step_mem (step_SD s3 .x17 e3 24#12 (fetch_at_code s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx17]; exact effectBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pcStep (k + 3) (by omega)]
  have hm4Eq : s4.mem =
      writeDword
        (writeDword
          (writeDword
            (writeDword s.mem (EFFECT_BASE + BitVec.signExtend 64 0#12) (s.getReg e0))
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
    hc4.trans (hc3.trans (hc2.trans hc1)), hp4,
    fun r => by rw [hr4, hr3, hr2, hr1],
    by rw [hm4Eq]; exact readEffects_write4 s.mem _ _ _ _⟩

/-- Symbolic RV64IM prologue helper: loads 4 state words `[count, mirror, parity, clean]` (4 steps). -/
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
      s4.getReg .x17 = EFFECT_BASE ∧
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
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (fetch_at_code s0 0 _ hcode0 (by simp [s0]) rfl (by decide)) (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, _, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12 (fetch_at_code s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide)) (by rw [hr1]; simp [s0]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, _, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12 (fetch_at_code s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide)) (by rw [hr2, hr1]; simp [s0]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, _, _, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12 (fetch_at_code s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide)) (by rw [hr3, hr2, hr1]; simp [s0]; exact inBase_valid_dword 3 (by decide)))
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
    by rw [hr4, if_neg (by decide), hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide)]; rfl,
    by rw [hr4, if_pos rfl, hr3, if_neg (by decide), hr2, if_neg (by decide), hr1, if_neg (by decide), hm3, hm2, hm1, hx10_0, hld3]⟩

/-- Helper for `emit_detected` (idx 38..49, 12 steps): emits `fault_detected(x31, x6)` and `[x5, x5, x29, 0]`. -/
private theorem step_emit_detected (s : MachineState) (oldCount oldMirror newCount newParity : Word)
    (hcode : s.code = loadWords CODE_BASE selfStabCounterWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 38))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = newCount)
    (hx6 : s.getReg .x6 = oldMirror)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hx29 : s.getReg .x29 = newParity)
    (hx31 : s.getReg .x31 = oldCount) :
    ∃ sf, stepN 12 s = some sf ∧ sf.pc = HALT_ADDR ∧
      sf.getReg .x10 = 0#64 ∧
      sf.getReg .x11 = newCount ∧
      sf.getReg .x12 = 1#64 ∧
      readOutWords sf.mem 4 = [newCount, newCount, newParity, 0#64] ∧
      readEffects sf.mem 1 = [effFaultDetected oldCount oldMirror] := by
  obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
    step_write_eff1 s 38 .x0 .x31 .x6 .x0 hcode hpc hx17 rfl rfl rfl rfl (by decide)
  obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
    step_emit4_ret sE 42 .x5 .x5 .x29 .x0 .x5 0#12 1#12 (hcE.trans hcode) hpE
      (by rw [hregE, hx1]) (by rw [hregE, hx16]) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  refine ⟨sf, stepN_trans hrE hrO, hpcf, hx10f, by rw [hx11f, hregE, hx5], hx12f, ?_, ?_⟩
  · rw [houtf, hregE, hregE, hregE, hx5, hx29, MachineState.getReg_x0]
  · rw [heffPres, heffE, MachineState.getReg_x0, hx31, hx6]; rfl

/-- Exact symbolic RV64IM execution of `scrub()` (`cmd = 0`) on ANY arbitrary (possibly corrupted)
    4-word state `st`:
      - halts within `steps ≤ 96` (`SELF_STAB_STEP_BUDGET`)
      - emits exact `scrubEffects st` (`fault_detected`, `fault_repaired`, or `[]`, length `≤ 1`)
      - writes exact `(scrubStep st).toList` to `OUT_BASE`. -/
theorem self_stab_counter_rv64_scrub (st : CounterState) (a0 a1 a2 : Word) :
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList 0#64 a0 a1 a2) = some s' ∧
      steps ≤ SELF_STAB_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = (scrubStep st).count ∧
      (s'.getReg .x12).toNat = (scrubEffects st).length ∧
      (s'.getReg .x12).toNat ≤ SELF_STAB_EFFECT_BUDGET ∧
      readOutWords s'.mem 4 = (scrubStep st).toList ∧
      readEffects s'.mem (s'.getReg .x12).toNat = scrubEffects st := by
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, hx5_4, hx6_4, hx7_4, hx12_4, hx16_4, hx17_4, hx28_4⟩ :=
    step_load4_state st 0#64 a0 a1 a2
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 184#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x29 .x5 0#12 (fetch_at_code s5 5 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_reg (by decide) (step_JAL s6 .x3 336#21 (fetch_at_code s6 6 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hr7, if_pos rfl, hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE selfStabCounterWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  obtain ⟨s8, hs8, hp8', hc8, _, hx29_8', hpr8⟩ :=
    step_calc_parity s7 (CODE_BASE + BitVec.ofNat 64 (4 * 7)) hcode7 hp7 hx3_7 rfl
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp8']; rfl
  have hx29_8 : s8.getReg .x29 = bitParity64 st.count := by
    rw [hx29_8', hr7, if_neg (by decide), hr6, if_pos rfl, hr5, hx5_4, add_imm_zero]
  have hx5_8 : s8.getReg .x5 = st.count := by rw [hpr8 .x5 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx5_4]
  have hx6_8 : s8.getReg .x6 = st.mirror := by rw [hpr8 .x6 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx6_4]
  have hx7_8 : s8.getReg .x7 = st.parity := by rw [hpr8 .x7 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx7_4]
  have hx1_8 : s8.getReg .x1 = HALT_ADDR := by rw [hpr8 .x1 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx1_4]
  have hx16_8 : s8.getReg .x16 = OUT_BASE := by rw [hpr8 .x16 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx16_4]
  have hx17_8 : s8.getReg .x17 = EFFECT_BASE := by rw [hpr8 .x17 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx17_4]
  have hx28_8 : s8.getReg .x28 = st.clean := by rw [hpr8 .x28 (by decide) (by decide), hr7, if_neg (by decide), hr6, if_neg (by decide), hr5, hx28_4]
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
    mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at_code s8 7 _ (hc8.trans hcode7) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp9', hp8]; rfl
  have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_pos rfl, MachineState.getReg_x0]; rfl
  have hx5_9 : s9.getReg .x5 = st.count := by rw [hr9, if_neg (by decide), hx5_8]
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ :=
    mk_step_pc (step_BLTU s9 .x30 .x5 100#13 (fetch_at_code s9 8 _ (hc9.trans (hc8.trans hcode7)) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hcode10 : s10.code = loadWords CODE_BASE selfStabCounterWords := hc10.trans (hc9.trans (hc8.trans hcode7))
  have hpre : stepN 23 (initMachineState selfStabCounterWords st.toList 0#64 a0 a1 a2) = some s10 :=
    stepN_trans (stepN_trans hs4
      (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]))
      (stepN_trans hs8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]))
  by_cases hgt : BitVec.ult 1000#64 st.count = true
  · -- Branch 1: count > 1000 -> repair_clamp (idx 33..36) -> emit_detected (idx 38..49)
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 33) := by rw [hp10', hx30_9, hx5_9, hgt, if_pos rfl, hp9]; rfl
    obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ :=
      mk_step_reg (by decide) (step_ADDI s10 .x31 .x5 0#12 (fetch_at_code s10 33 _ hcode10 hp10 rfl (by decide)))
    have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by rw [hp11', hp10]; rfl
    obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
      mk_step_reg (by decide) (step_ADDI s11 .x5 .x0 1000#12 (fetch_at_code s11 34 _ (hc11.trans hcode10) hp11 rfl (by decide)))
    have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hp12', hp11]; rfl
    obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ :=
      mk_step_reg (by decide) (step_ADDI s12 .x29 .x0 0#12 (fetch_at_code s12 35 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)))
    have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36) := by rw [hp13', hp12]; rfl
    have hjal := step_JAL s13 .x0 8#21 (fetch_at_code s13 36 _ (hc13.trans (hc12.trans (hc11.trans hcode10))) hp13 rfl (by decide)) rfl (by rw [hp13]; rfl)
    simp only [MachineState.setReg_x0] at hjal
    obtain ⟨s14, hs14, hp14', hc14, _, _, hr14⟩ := mk_step_pc hjal
    have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 38) := by rw [hp14', hp13]; rfl
    obtain ⟨sf, hrDet, hpcf, hx10f, hx11f, hx12f, houtf, heffF⟩ :=
      step_emit_detected s14 st.count st.mirror 1000#64 0#64
        (hc14.trans (hc13.trans (hc12.trans (hc11.trans hcode10)))) hp14
        (by rw [hr14, hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, if_neg (by decide), hr10, hr9, if_neg (by decide), hx1_8])
        (by rw [hr14, hr13, if_neg (by decide), hr12, if_pos rfl, MachineState.getReg_x0]; rfl)
        (by rw [hr14, hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, if_neg (by decide), hr10, hr9, if_neg (by decide), hx6_8])
        (by rw [hr14, hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, if_neg (by decide), hr10, hr9, if_neg (by decide), hx16_8])
        (by rw [hr14, hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, if_neg (by decide), hr10, hr9, if_neg (by decide), hx17_8])
        (by rw [hr14, hr13, if_pos rfl, MachineState.getReg_x0]; rfl)
        (by rw [hr14, hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, if_pos rfl, hr10, hx5_9, add_imm_zero])
    have h4mid : stepN 4 s10 = some s14 := by
      rw [stepN_cons 3 s10 s11 hs11, stepN_cons 2 s11 s12 hs12, stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero]
    refine ⟨23 + 4 + 12, sf, stepN_trans (stepN_trans hpre h4mid) hrDet, by decide, hpcf, hx10f, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scrubStep, hgt, ↓reduceIte]; exact hx11f
    · simp only [scrubEffects, hgt, ↓reduceIte, List.length_singleton]; rw [hx12f]; rfl
    · rw [hx12f]; decide
    · simp only [scrubStep, hgt, ↓reduceIte, CounterState.toList]; exact houtf
    · simp only [scrubEffects, hgt, ↓reduceIte]; rw [hx12f]; exact heffF
  · have hgtF : BitVec.ult 1000#64 st.count = false := Bool.eq_false_iff.mpr hgt
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp10', hx30_9, hx5_9, hgtF]; simp [hp9]; rfl
    have hx5_10 : s10.getReg .x5 = st.count := by rw [hr10, hx5_9]
    have hx6_10 : s10.getReg .x6 = st.mirror := by rw [hr10, hr9, if_neg (by decide), hx6_8]
    obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ :=
      mk_step_pc (step_BNE s10 .x5 .x6 112#13 (fetch_at_code s10 9 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
    have hx29_11 : s11.getReg .x29 = bitParity64 st.count := by rw [hr11, hr10, hr9, if_neg (by decide), hx29_8]
    by_cases hmir : (st.count != st.mirror) = true
    · -- Branch 2a: mirror mismatch -> repair_keep (idx 37) -> emit_detected (idx 38..49)
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 37) := by rw [hp11', hx5_10, hx6_10, hmir, if_pos rfl, hp10]; rfl
      obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
        mk_step_reg (by decide) (step_ADDI s11 .x31 .x5 0#12 (fetch_at_code s11 37 _ (hc11.trans hcode10) hp11 rfl (by decide)))
      have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 38) := by rw [hp12', hp11]; rfl
      obtain ⟨sf, hrDet, hpcf, hx10f, hx11f, hx12f, houtf, heffF⟩ :=
        step_emit_detected s12 st.count st.mirror st.count (bitParity64 st.count)
          (hc12.trans (hc11.trans hcode10)) hp12
          (by rw [hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hx1_8])
          (by rw [hr12, if_neg (by decide), hr11, hx5_10])
          (by rw [hr12, if_neg (by decide), hr11, hx6_10])
          (by rw [hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hx16_8])
          (by rw [hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hx17_8])
          (by rw [hr12, if_neg (by decide), hx29_11])
          (by rw [hr12, if_pos rfl, hr11, hx5_10, add_imm_zero])
      refine ⟨23 + 2 + 12, sf,
        stepN_trans (stepN_trans hpre (by rw [stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])) hrDet,
        by decide, hpcf, hx10f, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [scrubStep]; rw [hgtF, hmir]; simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte]; exact hx11f
      · dsimp only [scrubEffects]; rw [hgtF, hmir]; simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, List.length_singleton]; rw [hx12f]; rfl
      · rw [hx12f]; decide
      · dsimp only [scrubStep]; rw [hgtF, hmir]; simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, CounterState.toList]; exact houtf
      · dsimp only [scrubEffects]; rw [hgtF, hmir]; simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte]; rw [hx12f]; exact heffF
    · have hmirF : (st.count != st.mirror) = false := Bool.eq_false_iff.mpr hmir
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp11', hx5_10, hx6_10, hmirF]; simp [hp10]; rfl
      have hx7_11 : s11.getReg .x7 = st.parity := by rw [hr11, hr10, hr9, if_neg (by decide), hx7_8]
      obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
        mk_step_pc (step_BNE s11 .x7 .x29 108#13 (fetch_at_code s11 10 _ (hc11.trans hcode10) hp11 rfl (by decide)) rfl (by intro _; rw [hp11]; rfl))
      have hx29_12 : s12.getReg .x29 = bitParity64 st.count := by rw [hr12, hx29_11]
      by_cases hpar : (st.parity != bitParity64 st.count) = true
      · -- Branch 2b: parity mismatch -> repair_keep (idx 37) -> emit_detected (idx 38..49)
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 37) := by rw [hp12', hx7_11, hx29_11, hpar, if_pos rfl, hp11]; rfl
        obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ :=
          mk_step_reg (by decide) (step_ADDI s12 .x31 .x5 0#12 (fetch_at_code s12 37 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)))
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 38) := by rw [hp13', hp12]; rfl
        obtain ⟨sf, hrDet, hpcf, hx10f, hx11f, hx12f, houtf, heffF⟩ :=
          step_emit_detected s13 st.count st.mirror st.count (bitParity64 st.count)
            (hc13.trans (hc12.trans (hc11.trans hcode10))) hp13
            (by rw [hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx1_8])
            (by rw [hr13, if_neg (by decide), hr12, hr11, hx5_10])
            (by rw [hr13, if_neg (by decide), hr12, hr11, hx6_10])
            (by rw [hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx16_8])
            (by rw [hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx17_8])
            (by rw [hr13, if_neg (by decide), hx29_12])
            (by rw [hr13, if_pos rfl, hr12, hr11, hx5_10, add_imm_zero])
        refine ⟨23 + 3 + 12, sf,
          stepN_trans (stepN_trans hpre (by rw [stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero])) hrDet,
          by decide, hpcf, hx10f, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [scrubStep]; rw [hgtF, hmirF, hpar]; simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte]; exact hx11f
        · dsimp only [scrubEffects]; rw [hgtF, hmirF, hpar]; simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte, List.length_singleton]; rw [hx12f]; rfl
        · rw [hx12f]; decide
        · dsimp only [scrubStep]; rw [hgtF, hmirF, hpar]; simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte, CounterState.toList]; exact houtf
        · dsimp only [scrubEffects]; rw [hgtF, hmirF, hpar]; simp only [Bool.or_true, Bool.false_eq_true, ↓reduceIte]; rw [hx12f]; exact heffF
      · -- valid_now == true: check clean == 1 (idx 11..12)
        have hparF : (st.parity != bitParity64 st.count) = false := Bool.eq_false_iff.mpr hpar
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp12', hx7_11, hx29_11, hparF]; simp [hp11]; rfl
        obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ :=
          mk_step_reg (by decide) (step_ADDI s12 .x31 .x0 1#12 (fetch_at_code s12 11 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)))
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp13', hp12]; rfl
        have hx28_13 : s13.getReg .x28 = st.clean := by rw [hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx28_8]
        have hx31_13 : s13.getReg .x31 = 1#64 := by rw [hr13, if_pos rfl, MachineState.getReg_x0]; rfl
        obtain ⟨s14, hs14, hp14', hc14, _, _, hr14⟩ :=
          mk_step_pc (step_BNE s13 .x28 .x31 36#13 (fetch_at_code s13 12 _ (hc13.trans (hc12.trans (hc11.trans hcode10))) hp13 rfl (by decide)) rfl (by intro _; rw [hp13]; rfl))
        have h4mid : stepN 4 s10 = some s14 := by
          rw [stepN_cons 3 s10 s11 hs11, stepN_cons 2 s11 s12 hs12, stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero]
        have hcode14 : s14.code = loadWords CODE_BASE selfStabCounterWords := hc14.trans (hc13.trans (hc12.trans (hc11.trans hcode10)))
        have hx5_14 : s14.getReg .x5 = st.count := by rw [hr14, hr13, if_neg (by decide), hr12, hr11, hx5_10]
        have hx29_14 : s14.getReg .x29 = bitParity64 st.count := by rw [hr14, hr13, if_neg (by decide), hx29_12]
        have hx31_14 : s14.getReg .x31 = 1#64 := by rw [hr14, hx31_13]
        have hx1_14 : s14.getReg .x1 = HALT_ADDR := by rw [hr14, hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx1_8]
        have hx16_14 : s14.getReg .x16 = OUT_BASE := by rw [hr14, hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx16_8]
        have hx17_14 : s14.getReg .x17 = EFFECT_BASE := by rw [hr14, hr13, if_neg (by decide), hr12, hr11, hr10, hr9, if_neg (by decide), hx17_8]
        by_cases hcl : (st.clean != 1#64) = true
        · -- Branch 3a: valid_now && clean != 1 -> emit fault_repaired(count) (idx 21..32)
          have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by rw [hp14', hx28_13, hx31_13, hcl, if_pos rfl, hp13]; rfl
          obtain ⟨sE, hrE, hcE, hpE, hregE, heffE⟩ :=
            step_write_eff1 s14 21 .x31 .x5 .x0 .x0 hcode14 hp14 hx17_14 rfl rfl rfl rfl (by decide)
          obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, heffPres⟩ :=
            step_emit4_ret sE 25 .x5 .x5 .x29 .x31 .x5 0#12 1#12 (hcE.trans hcode14) hpE
              (by rw [hregE, hx1_14]) (by rw [hregE, hx16_14]) (by decide)
              rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
          refine ⟨23 + 4 + 4 + 8, sf, stepN_trans (stepN_trans (stepN_trans hpre h4mid) hrE) hrO,
            by decide, hpcf, hx10f, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [scrubStep]; rw [hgtF, hmirF, hparF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hregE, hx5_14]
          · dsimp only [scrubEffects]; rw [hgtF, hmirF, hparF, hcl]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.length_singleton]; rw [hx12f]; rfl
          · rw [hx12f]; decide
          · dsimp only [scrubStep]; rw [hgtF, hmirF, hparF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, CounterState.toList]
            rw [houtf, hregE, hregE, hregE, hx5_14, hx29_14, hx31_14]
          · dsimp only [scrubEffects]; rw [hgtF, hmirF, hparF, hcl]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [hx12f]; change readEffects sf.mem 1 = _; rw [heffPres, heffE, hx31_14, hx5_14, MachineState.getReg_x0]; rfl
        · -- Branch 3b: valid_now && clean == 1 -> no-op ok(count), 0 effects (idx 13..20)
          have hclF : (st.clean != 1#64) = false := Bool.eq_false_iff.mpr hcl
          have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by rw [hp14', hx28_13, hx31_13, hclF]; simp [hp13]; rfl
          obtain ⟨sf, hrO, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
            step_emit4_ret s14 13 .x5 .x5 .x29 .x31 .x5 0#12 0#12 hcode14 hp14 hx1_14 hx16_14 (by decide)
              rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
          refine ⟨23 + 4 + 8, sf, stepN_trans (stepN_trans hpre h4mid) hrO,
            by decide, hpcf, hx10f, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [scrubStep]; rw [hgtF, hmirF, hparF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hx5_14]
          · dsimp only [scrubEffects]; rw [hgtF, hmirF, hparF, hclF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.length_nil]; rw [hx12f]; rfl
          · rw [hx12f]; decide
          · dsimp only [scrubStep]; rw [hgtF, hmirF, hparF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, CounterState.toList]
            rw [houtf, hx5_14, hx29_14, hx31_14]
          · dsimp only [scrubEffects]; rw [hgtF, hmirF, hparF, hclF]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rw [hx12f]; rfl

/-- End-to-end live RV64IM 2-step self-stabilization theorem with BOTH `fault_detected` and `fault_repaired`
    effects and step budgets `≤ 96`! -/
theorem self_stab_counter_rv64_two_step_recovery (st : CounterState) :
    let st1 := scrubStep st
    let st2 := scrubStep st1
    CounterInv st2 ∧
    ∃ n1 s1 n2 s2,
      stepN n1 (initMachineState selfStabCounterWords st.toList 0#64 0#64 0#64 0#64) = some s1 ∧
      n1 ≤ SELF_STAB_STEP_BUDGET ∧
      s1.pc = HALT_ADDR ∧ s1.getReg .x10 = 0#64 ∧
      readOutWords s1.mem 4 = st1.toList ∧
      readEffects s1.mem (s1.getReg .x12).toNat = scrubEffects st ∧
      stepN n2 (initMachineState selfStabCounterWords st1.toList 0#64 0#64 0#64 0#64) = some s2 ∧
      n2 ≤ SELF_STAB_STEP_BUDGET ∧
      s2.pc = HALT_ADDR ∧ s2.getReg .x10 = 0#64 ∧
      readOutWords s2.mem 4 = st2.toList ∧
      readEffects s2.mem (s2.getReg .x12).toNat = scrubEffects st1 := by
  intro st1 st2
  have hinv2 : CounterInv st2 := self_stab_counter_recover_within_2_steps st 2 (Nat.le_refl 2)
  obtain ⟨n1, s1, hr1, hb1, hp1, hx10_1, _, _, _, hout1, heff1⟩ := self_stab_counter_rv64_scrub st 0#64 0#64 0#64
  obtain ⟨n2, s2, hr2, hb2, hp2, hx10_2, _, _, _, hout2, heff2⟩ := self_stab_counter_rv64_scrub st1 0#64 0#64 0#64
  exact ⟨hinv2, n1, s1, n2, s2, hr1, hb1, hp1, hx10_1, hout1, heff1, hr2, hb2, hp2, hx10_2, hout2, heff2⟩

/-- Concrete witness proving BOTH `fault_detected` (step 1) AND `fault_repaired` (step 2) are emitted! -/
theorem self_stab_counter_emits_both_effects :
    let bad : CounterState := { count := 999999#64, mirror := 42#64, parity := 7#64, clean := 1#64 }
    scrubEffects bad = [effFaultDetected 999999#64 42#64] ∧
    scrubEffects (scrubStep bad) = [effFaultRepaired 1000#64] ∧
    scrubEffects (scrubStep (scrubStep bad)) = [] := by
  decide

/-- Symbolic RV64IM execution of `increment()` (`cmd = 1`) accepting path:
    for ANY valid clean state with `count < 1000`, increments `count`, updates `mirror`/`parity`,
    preserves `CounterInv`, emits `0` effects, and finishes in `56 ≤ 96` steps! -/
theorem self_stab_counter_rv64_increment_ok (st : CounterState) (hinv : CounterInv st)
    (hlt : st.count.toNat < 1000) (a0 a1 a2 : Word) :
    let nextCount := st.count + 1#64
    let postSt : CounterState :=
      { count := nextCount, mirror := nextCount, parity := bitParity64 nextCount, clean := 1#64 }
    CounterInv postSt ∧
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList 1#64 a0 a1 a2) = some s' ∧
      steps ≤ SELF_STAB_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = nextCount ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = postSt.toList ∧
      readEffects s'.mem 0 = [] := by
  intro nextCount postSt
  have hnextNat : nextCount.toNat = st.count.toNat + 1 := by
    dsimp only [nextCount]
    rw [BitVec.toNat_add]
    have h1 : (1#64 : Word).toNat = 1 := rfl
    rw [h1]; omega
  have hpostInv : CounterInv postSt :=
    ⟨show postSt.count.toNat ≤ 1000 by change nextCount.toNat ≤ 1000; omega, rfl, rfl, rfl⟩
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, hx5_4, hx6_4, hx7_4, hx12_4, hx16_4, _, hx28_4⟩ :=
    step_load4_state st 1#64 a0 a1 a2
  -- idx 4: BNE x12, x0, 184 (taken -> idx 50)
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 184#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 50) := by rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- idx 50: ADDI x31, x0, 1
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at_code s5 50 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 1#64 := by rw [hr6, if_neg (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_pos rfl, MachineState.getReg_x0]; rfl
  -- idx 51: BNE x12, x31, 80 (not taken -> idx 52)
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 80#13 (fetch_at_code s6 51 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  have hx28_7 : s7.getReg .x28 = 1#64 := by rw [hr7, hr6, if_neg (by decide), hr5, hx28_4, hinv.2.2.2]
  have hx31_7 : s7.getReg .x31 = 1#64 := by rw [hr7, hx31_6]
  -- idx 52: BNE x28, x31, 120 (not taken since clean == 1 -> idx 53)
  obtain ⟨s8, hs8, hp8', hc8, _, _, hr8⟩ :=
    mk_step_pc (step_BNE s7 .x28 .x31 120#13 (fetch_at_code s7 52 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)) rfl (by intro _; rw [hp7]; rfl))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by rw [hp8', hx28_7, hx31_7]; simp [hp7]; rfl
  -- idx 53: ADDI x30, x0, 1000
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
    mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at_code s8 53 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp9', hp8]; rfl
  have hx5_9 : s9.getReg .x5 = st.count := by rw [hr9, if_neg (by decide), hr8, hr7, hr6, if_neg (by decide), hr5, hx5_4]
  have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_pos rfl, MachineState.getReg_x0]; rfl
  -- idx 54: BGEU x5, x30, 112 (not taken since count < 1000 -> idx 55)
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ :=
    mk_step_pc (step_BGEU s9 .x5 .x30 112#13 (fetch_at_code s9 54 _ (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hult1000 : BitVec.ult (s9.getReg .x5) (s9.getReg .x30) = true := by
    rw [hx5_9, hx30_9]; unfold BitVec.ult; have h1 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1, hlt]
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) := by rw [hp10', hult1000]; simp [hp9]; rfl
  have hx5_10 : s10.getReg .x5 = st.count := by rw [hr10, hx5_9]
  have hx6_10 : s10.getReg .x6 = st.count := by rw [hr10, hr9, if_neg (by decide), hr8, hr7, hr6, if_neg (by decide), hr5, hx6_4, hinv.2.1]
  -- idx 55: BNE x5, x6, 108 (not taken since count == mirror -> idx 56)
  obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ :=
    mk_step_pc (step_BNE s10 .x5 .x6 108#13 (fetch_at_code s10 55 _ (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))))) hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 56) := by rw [hp11', hx5_10, hx6_10]; simp [hp10]; rfl
  -- idx 56: ADDI x29, x5, 0
  obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
    mk_step_reg (by decide) (step_ADDI s11 .x29 .x5 0#12 (fetch_at_code s11 56 _ (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))))) hp11 rfl (by decide)))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hp12', hp11]; rfl
  -- idx 57: JAL x3, 132 -> idx 90
  obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ :=
    mk_step_reg (by decide) (step_JAL s12 .x3 132#21 (fetch_at_code s12 57 _ (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))))))) hp12 rfl (by decide)) rfl (by rw [hp12]; rfl))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hp13', hp12]; rfl
  have hx3_13 : s13.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hr13, if_pos rfl, hp12]; rfl
  have hcode13 : s13.code = loadWords CODE_BASE selfStabCounterWords :=
    hc13.trans (hc12.trans (hc11.trans (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))))))
  -- Call calc_parity #1 (14 steps) -> idx 58
  obtain ⟨s14, hs14, hp14', hc14, _, hx29_14', hpr14⟩ :=
    step_calc_parity s13 (CODE_BASE + BitVec.ofNat 64 (4 * 58)) hcode13 hp13 hx3_13 rfl
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hp14']; rfl
  have hx29_14 : s14.getReg .x29 = bitParity64 st.count := by rw [hx29_14', hr13, if_neg (by decide), hr12, if_pos rfl, hr11, hx5_10, add_imm_zero]
  have hx7_14 : s14.getReg .x7 = bitParity64 st.count := by
    rw [hpr14 .x7 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hr8, hr7, hr6, if_neg (by decide), hr5, hx7_4, hinv.2.2.1]
  -- idx 58: BNE x7, x29, 96 (not taken since parity == bitParity64 count -> idx 59)
  obtain ⟨s15, hs15, hp15', hc15, _, _, hr15⟩ :=
    mk_step_pc (step_BNE s14 .x7 .x29 96#13 (fetch_at_code s14 58 _ (hc14.trans hcode13) hp14 rfl (by decide)) rfl (by intro _; rw [hp14]; rfl))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 59) := by rw [hp15', hx7_14, hx29_14]; simp [hp14]; rfl
  -- idx 59: ADDI x5, x5, 1
  obtain ⟨s16, hs16, hp16', hc16, _, _, hr16⟩ :=
    mk_step_reg (by decide) (step_ADDI s15 .x5 .x5 1#12 (fetch_at_code s15 59 _ (hc15.trans (hc14.trans hcode13)) hp15 rfl (by decide)))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 60) := by rw [hp16', hp15]; rfl
  have hx5_16 : s16.getReg .x5 = nextCount := by
    rw [hr16, if_pos rfl, hr15, hpr14 .x5 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hx5_10]
    rfl
  -- idx 60: ADDI x29, x5, 0
  obtain ⟨s17, hs17, hp17', hc17, _, _, hr17⟩ :=
    mk_step_reg (by decide) (step_ADDI s16 .x29 .x5 0#12 (fetch_at_code s16 60 _ (hc16.trans (hc15.trans (hc14.trans hcode13))) hp16 rfl (by decide)))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hp17', hp16]; rfl
  -- idx 61: JAL x3, 116 -> idx 90
  obtain ⟨s18, hs18, hp18', hc18, _, _, hr18⟩ :=
    mk_step_reg (by decide) (step_JAL s17 .x3 116#21 (fetch_at_code s17 61 _ (hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13)))) hp17 rfl (by decide)) rfl (by rw [hp17]; rfl))
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hp18', hp17]; rfl
  have hx3_18 : s18.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 62) := by rw [hr18, if_pos rfl, hp17]; rfl
  have hcode18 : s18.code = loadWords CODE_BASE selfStabCounterWords :=
    hc18.trans (hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13))))
  -- Call calc_parity #2 (14 steps) -> idx 62
  obtain ⟨s19, hs19, hp19', hc19, _, hx29_19', hpr19⟩ :=
    step_calc_parity s18 (CODE_BASE + BitVec.ofNat 64 (4 * 62)) hcode18 hp18 hx3_18 rfl
  have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 62) := by rw [hp19']; rfl
  -- idx 62: ADDI x28, x0, 1
  obtain ⟨s20, hs20, hp20', hc20, _, _, hr20⟩ :=
    mk_step_reg (by decide) (step_ADDI s19 .x28 .x0 1#12 (fetch_at_code s19 62 _ (hc19.trans hcode18) hp19 rfl (by decide)))
  have hp20 : s20.pc = CODE_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hp20', hp19]; rfl
  have hx1_20 : s20.getReg .x1 = HALT_ADDR := by
    rw [hr20, if_neg (by decide), hpr19 .x1 (by decide) (by decide), hr18, if_neg (by decide), hr17, if_neg (by decide),
        hr16, if_neg (by decide), hr15, hpr14 .x1 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide),
        hr11, hr10, hr9, if_neg (by decide), hr8, hr7, hr6, if_neg (by decide), hr5, hx1_4]
  have hx16_20 : s20.getReg .x16 = OUT_BASE := by
    rw [hr20, if_neg (by decide), hpr19 .x16 (by decide) (by decide), hr18, if_neg (by decide), hr17, if_neg (by decide),
        hr16, if_neg (by decide), hr15, hpr14 .x16 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide),
        hr11, hr10, hr9, if_neg (by decide), hr8, hr7, hr6, if_neg (by decide), hr5, hx16_4]
  obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s20 63 .x5 .x5 .x29 .x28 .x5 0#12 0#12 (hc20.trans (hc19.trans hcode18)) hp20 hx1_20 hx16_20 (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hx5_20 : s20.getReg .x5 = nextCount := by
    rw [hr20, if_neg (by decide), hpr19 .x5 (by decide) (by decide), hr18, if_neg (by decide), hr17, if_neg (by decide), hx5_16]
  have hx29_20 : s20.getReg .x29 = bitParity64 nextCount := by
    rw [hr20, if_neg (by decide), hx29_19', hr18, if_neg (by decide), hr17, if_pos rfl, hx5_16, add_imm_zero]
  have hx28_20 : s20.getReg .x28 = 1#64 := by rw [hr20, if_pos rfl, MachineState.getReg_x0]; rfl
  have hpartA : stepN 9 s4 = some s13 := by
    rw [stepN_cons 8 s4 s5 hs5, stepN_cons 7 s5 s6 hs6, stepN_cons 6 s6 s7 hs7,
        stepN_cons 5 s7 s8 hs8, stepN_cons 4 s8 s9 hs9, stepN_cons 3 s9 s10 hs10,
        stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
  have hpartB : stepN 4 s14 = some s18 := by
    rw [stepN_cons 3 s14 s15 hs15, stepN_cons 2 s15 s16 hs16, stepN_cons 1 s16 s17 hs17,
        stepN_cons 0 s17 s18 hs18, stepN_zero]
  have hfull := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs4 hpartA) hs14) hpartB) hs19)
    (stepN_trans (by rw [stepN_one]; exact hs20) hrEpi)
  refine ⟨hpostInv, 4 + 9 + 14 + 4 + 14 + (1 + 8), sf, hfull, by decide, hpcf, hx10f,
    by rw [hx11f, hx5_20], hx12f, by rw [houtf, hx5_20, hx29_20, hx28_20]; rfl, rfl⟩

/-- Symbolic RV64IM execution of `increment()` (`cmd = 1`) reject paths:
    if ANY precondition fails (`clean ≠ 1 ∨ count ≥ 1000 ∨ count ≠ mirror ∨ parity ≠ bitParity64 count`),
    returns `status = 1`, `reply = 0`, `effects = 0`, leaves state unchanged (atomic rollback),
    and finishes in `steps ≤ 96`! -/
theorem self_stab_counter_rv64_increment_reject (st : CounterState)
    (hfail : st.clean ≠ 1#64 ∨ 1000 ≤ st.count.toNat ∨ st.count ≠ st.mirror ∨ st.parity ≠ bitParity64 st.count)
    (a0 a1 a2 : Word) :
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList 1#64 a0 a1 a2) = some s' ∧
      steps ≤ SELF_STAB_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = st.toList := by
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, hx5_4, hx6_4, hx7_4, hx12_4, hx16_4, _, hx28_4⟩ :=
    step_load4_state st 1#64 a0 a1 a2
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 184#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 50) := by rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at_code s5 50 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 1#64 := by rw [hr6, if_neg (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 80#13 (fetch_at_code s6 51 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE selfStabCounterWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  have hpre7 : stepN 7 (initMachineState selfStabCounterWords st.toList 1#64 a0 a1 a2) = some s7 :=
    stepN_trans hs4 (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero])
  have hx28_7 : s7.getReg .x28 = st.clean := by rw [hr7, hr6, if_neg (by decide), hr5, hx28_4]
  have hx31_7 : s7.getReg .x31 = 1#64 := by rw [hr7, hx31_6]
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by rw [hr7, hr6, if_neg (by decide), hr5, hx1_4]
  have hx5_7 : s7.getReg .x5 = st.count := by rw [hr7, hr6, if_neg (by decide), hr5, hx5_4]
  have hx6_7 : s7.getReg .x6 = st.mirror := by rw [hr7, hr6, if_neg (by decide), hr5, hx6_4]
  have hx7_7 : s7.getReg .x7 = st.parity := by rw [hr7, hr6, if_neg (by decide), hr5, hx7_4]
  have hx16_7 : s7.getReg .x16 = OUT_BASE := by rw [hr7, hr6, if_neg (by decide), hr5, hx16_4]
  obtain ⟨s8, hs8, hp8', hc8, _, _, hr8⟩ :=
    mk_step_pc (step_BNE s7 .x28 .x31 120#13 (fetch_at_code s7 52 _ hcode7 hp7 rfl (by decide)) rfl (by intro _; rw [hp7]; rfl))
  by_cases hcl : st.clean ≠ 1#64
  · have hbne : (s7.getReg .x28 != s7.getReg .x31) = true := by rw [hx28_7, hx31_7]; simp [bne, beq_false_of_ne hcl]
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hp8', hbne, if_pos rfl, hp7]; rfl
    obtain ⟨sf, hrR, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
      step_emit4_ret s8 82 .x5 .x6 .x7 .x28 .x0 1#12 0#12 (hc8.trans hcode7) hp8 (by rw [hr8, hx1_7]) (by rw [hr8, hx16_7]) (by decide)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    exact ⟨7 + 1 + 8, sf, stepN_trans (stepN_trans hpre7 (by rw [stepN_one]; exact hs8)) hrR, by decide, hpcf, hx10f,
      by rw [hx11f, MachineState.getReg_x0], hx12f, by rw [houtf, hr8, hr8, hr8, hr8, hx5_7, hx6_7, hx7_7, hx28_7]; rfl⟩
  · have hclEq : st.clean = 1#64 := Classical.not_not.mp hcl
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by rw [hp8', hx28_7, hx31_7, hclEq]; simp [hp7]; rfl
    obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
      mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at_code s8 53 _ (hc8.trans hcode7) hp8 rfl (by decide)))
    have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp9', hp8]; rfl
    have hx5_9 : s9.getReg .x5 = st.count := by rw [hr9, if_neg (by decide), hr8, hx5_7]
    have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_pos rfl, MachineState.getReg_x0]; rfl
    obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ :=
      mk_step_pc (step_BGEU s9 .x5 .x30 112#13 (fetch_at_code s9 54 _ (hc9.trans (hc8.trans hcode7)) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
    have hpre10 : stepN 10 (initMachineState selfStabCounterWords st.toList 1#64 a0 a1 a2) = some s10 :=
      stepN_trans hpre7 (by rw [stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])
    have hcode10 : s10.code = loadWords CODE_BASE selfStabCounterWords := hc10.trans (hc9.trans (hc8.trans hcode7))
    by_cases hge : 1000 ≤ st.count.toNat
    · have hultF : BitVec.ult (s9.getReg .x5) (s9.getReg .x30) = false := by
        rw [hx5_9, hx30_9]; unfold BitVec.ult; have h1 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1]; omega
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hp10', hultF]; simp [hp9]; rfl
      obtain ⟨sf, hrR, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
        step_emit4_ret s10 82 .x5 .x6 .x7 .x28 .x0 1#12 0#12 hcode10 hp10
          (by rw [hr10, hr9, if_neg (by decide), hr8, hx1_7]) (by rw [hr10, hr9, if_neg (by decide), hr8, hx16_7]) (by decide)
          rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      exact ⟨10 + 8, sf, stepN_trans hpre10 hrR, by decide, hpcf, hx10f, by rw [hx11f, MachineState.getReg_x0], hx12f,
        by rw [houtf, hr10, hr10, hr10, hr10, hx5_9, hr9, if_neg (by decide), hr9, if_neg (by decide), hr9, if_neg (by decide), hr8, hr8, hr8, hx6_7, hx7_7, hx28_7]; rfl⟩
    · have hultT : BitVec.ult (s9.getReg .x5) (s9.getReg .x30) = true := by
        rw [hx5_9, hx30_9]; unfold BitVec.ult; have h1 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1]; omega
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) := by rw [hp10', hultT]; simp [hp9]; rfl
      have hx5_10 : s10.getReg .x5 = st.count := by rw [hr10, hx5_9]
      have hx6_10 : s10.getReg .x6 = st.mirror := by rw [hr10, hr9, if_neg (by decide), hr8, hx6_7]
      obtain ⟨s11, hs11, hp11', hc11, _, _, hr11⟩ :=
        mk_step_pc (step_BNE s10 .x5 .x6 108#13 (fetch_at_code s10 55 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
      by_cases hmir : st.count ≠ st.mirror
      · have hbne : (s10.getReg .x5 != s10.getReg .x6) = true := by rw [hx5_10, hx6_10]; simp [bne, beq_false_of_ne hmir]
        have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hp11', hbne, if_pos rfl, hp10]; rfl
        obtain ⟨sf, hrR, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
          step_emit4_ret s11 82 .x5 .x6 .x7 .x28 .x0 1#12 0#12 (hc11.trans hcode10) hp11
            (by rw [hr11, hr10, hr9, if_neg (by decide), hr8, hx1_7]) (by rw [hr11, hr10, hr9, if_neg (by decide), hr8, hx16_7]) (by decide)
            rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
        exact ⟨10 + 1 + 8, sf, stepN_trans (stepN_trans hpre10 (by rw [stepN_one]; exact hs11)) hrR, by decide, hpcf, hx10f,
          by rw [hx11f, MachineState.getReg_x0], hx12f,
          by rw [houtf, hr11, hr11, hr11, hr11, hx5_10, hx6_10, hr10, hr10, hr9, if_neg (by decide), hr9, if_neg (by decide), hr8, hr8, hx7_7, hx28_7]; rfl⟩
      · have hmirEq : st.count = st.mirror := Classical.not_not.mp hmir
        have hparNe : st.parity ≠ bitParity64 st.count := by
          rcases hfail with h1 | h2 | h3 | h4
          · exact absurd hclEq h1
          · exact absurd h2 hge
          · exact absurd hmirEq h3
          · exact h4
        have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 56) := by rw [hp11', hx5_10, hx6_10, hmirEq]; simp [hp10]; rfl
        obtain ⟨s12, hs12, hp12', hc12, _, _, hr12⟩ :=
          mk_step_reg (by decide) (step_ADDI s11 .x29 .x5 0#12 (fetch_at_code s11 56 _ (hc11.trans hcode10) hp11 rfl (by decide)))
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hp12', hp11]; rfl
        obtain ⟨s13, hs13, hp13', hc13, _, _, hr13⟩ :=
          mk_step_reg (by decide) (step_JAL s12 .x3 132#21 (fetch_at_code s12 57 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)) rfl (by rw [hp12]; rfl))
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hp13', hp12]; rfl
        have hx3_13 : s13.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hr13, if_pos rfl, hp12]; rfl
        have hcode13 : s13.code = loadWords CODE_BASE selfStabCounterWords := hc13.trans (hc12.trans (hc11.trans hcode10))
        obtain ⟨s14, hs14, hp14', hc14, _, hx29_14', hpr14⟩ :=
          step_calc_parity s13 (CODE_BASE + BitVec.ofNat 64 (4 * 58)) hcode13 hp13 hx3_13 rfl
        have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by rw [hp14']; rfl
        have hx29_14 : s14.getReg .x29 = bitParity64 st.count := by rw [hx29_14', hr13, if_neg (by decide), hr12, if_pos rfl, hr11, hx5_10, add_imm_zero]
        have hx7_14 : s14.getReg .x7 = st.parity := by
          rw [hpr14 .x7 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hr8, hx7_7]
        obtain ⟨s15, hs15, hp15', hc15, _, _, hr15⟩ :=
          mk_step_pc (step_BNE s14 .x7 .x29 96#13 (fetch_at_code s14 58 _ (hc14.trans hcode13) hp14 rfl (by decide)) rfl (by intro _; rw [hp14]; rfl))
        have hbne : (s14.getReg .x7 != s14.getReg .x29) = true := by rw [hx7_14, hx29_14]; simp [bne, beq_false_of_ne hparNe]
        have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hp15', hbne, if_pos rfl, hp14]; rfl
        obtain ⟨sf, hrR, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
          step_emit4_ret s15 82 .x5 .x6 .x7 .x28 .x0 1#12 0#12 (hc15.trans (hc14.trans hcode13)) hp15
            (by rw [hr15, hpr14 .x1 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hr8, hx1_7])
            (by rw [hr15, hpr14 .x16 (by decide) (by decide), hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hr8, hx16_7])
            (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
        have h3mid : stepN 3 s10 = some s13 := by
          rw [stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
        exact ⟨10 + 3 + 14 + 1 + 8, sf,
          stepN_trans (stepN_trans (stepN_trans (stepN_trans hpre10 h3mid) hs14) (by rw [stepN_one]; exact hs15)) hrR,
          by decide, hpcf, hx10f, by rw [hx11f, MachineState.getReg_x0], hx12f,
          by rw [houtf, hr15, hr15, hr15, hr15,
                 hpr14 .x5 (by decide) (by decide), hpr14 .x6 (by decide) (by decide), hx7_14, hpr14 .x28 (by decide) (by decide),
                 hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hx5_10,
                 hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hx6_10,
                 hr13, if_neg (by decide), hr12, if_neg (by decide), hr11, hr10, hr9, if_neg (by decide), hr8, hx28_7]; rfl⟩

/-- Symbolic RV64IM execution of `reset()` (`cmd = 2`): transitions ANY state to `[0, 0, 0, 1]`
    in `18 ≤ 96` steps with `0` effects, satisfying `CounterInv`. -/
theorem self_stab_counter_rv64_reset (st : CounterState) :
    let initSt : CounterState := { count := 0#64, mirror := 0#64, parity := 0#64, clean := 1#64 }
    CounterInv initSt ∧
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList 2#64 0#64 0#64 0#64) = some s' ∧
      steps ≤ SELF_STAB_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = initSt.toList := by
  intro initSt
  have hinv : CounterInv initSt := ⟨by decide, rfl, bitParity64_0.symm, rfl⟩
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, _, _, _, hx12_4, hx16_4, _, _⟩ :=
    step_load4_state st 2#64 0#64 0#64 0#64
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 184#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 50) := by rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at_code s5 50 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 2#64 := by rw [hr6, if_neg (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 80#13 (fetch_at_code s6 51 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, _, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at_code s7 71 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 72) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = 2#64 := by rw [hr8, if_neg (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 40#13 (fetch_at_code s8 72 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 73) := by rw [hp9', hx12_8, hx31_8]; simp [hp8]; rfl
  obtain ⟨s10, hs10, hp10', hc10, _, _, hr10⟩ :=
    mk_step_reg (by decide) (step_ADDI s9 .x28 .x0 1#12 (fetch_at_code s9 73 _ (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9 rfl (by decide)))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 74) := by rw [hp10', hp9]; rfl
  obtain ⟨sf, hrEpi, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s10 74 .x0 .x0 .x0 .x28 .x0 0#12 0#12
      (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))))) hp10
      (by rw [hr10, if_neg (by decide), hr9, hr8, if_neg (by decide), hr7, hr6, if_neg (by decide), hr5, hx1_4])
      (by rw [hr10, if_neg (by decide), hr9, hr8, if_neg (by decide), hr7, hr6, if_neg (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10, if_pos rfl, MachineState.getReg_x0]; rfl
  have hmid : stepN 6 s4 = some s10 := by
    rw [stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7,
        stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]
  refine ⟨hinv, 4 + 6 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hrEpi, by decide, hpcf, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f, by rw [houtf, hx28_10, MachineState.getReg_x0]; rfl⟩

/-- Symbolic RV64IM execution of any unknown command (`cmd ≠ 0 ∧ cmd ≠ 1 ∧ cmd ≠ 2`):
    atomically rejects (`status = 1`, `effects = 0`, state unchanged) in `17 ≤ 96` steps! -/
theorem self_stab_counter_rv64_unknown_cmd_reject (st : CounterState) (cmd a0 a1 a2 : Word)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) (h2 : cmd ≠ 2#64) :
    ∃ steps s',
      stepN steps (initMachineState selfStabCounterWords st.toList cmd a0 a1 a2) = some s' ∧
      steps ≤ SELF_STAB_STEP_BUDGET ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = st.toList := by
  obtain ⟨s4, hs4, hcode4, hp4, hx1_4, hx5_4, hx6_4, hx7_4, hx12_4, hx16_4, _, hx28_4⟩ :=
    step_load4_state st cmd a0 a1 a2
  obtain ⟨s5, hs5, hp5', hc5, _, _, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 184#13 (fetch_at_code s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hb0 : (s4.getReg .x12 != s4.getReg .x0) = true := by rw [hx12_4, MachineState.getReg_x0]; simp [bne, beq_false_of_ne h0]
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 50) := by rw [hp5', hb0, if_pos rfl, hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, _, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at_code s5 50 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = cmd := by rw [hr6, if_neg (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, _, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 80#13 (fetch_at_code s6 51 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hb1 : (s6.getReg .x12 != s6.getReg .x31) = true := by rw [hx12_6, hx31_6]; simp [bne, beq_false_of_ne h1]
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hp7', hb1, if_pos rfl, hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, _, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at_code s7 71 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 72) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = cmd := by rw [hr8, if_neg (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_pos rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, _, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 40#13 (fetch_at_code s8 72 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hb2 : (s8.getReg .x12 != s8.getReg .x31) = true := by rw [hx12_8, hx31_8]; simp [bne, beq_false_of_ne h2]
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 82) := by rw [hp9', hb2, if_pos rfl, hp8]; rfl
  obtain ⟨sf, hrR, hpcf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s9 82 .x5 .x6 .x7 .x28 .x0 1#12 0#12
      (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9
      (by rw [hr9, hr8, if_neg (by decide), hr7, hr6, if_neg (by decide), hr5, hx1_4])
      (by rw [hr9, hr8, if_neg (by decide), hr7, hr6, if_neg (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 5 s4 = some s9 := by
    rw [stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7,
        stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]
  exact ⟨4 + 5 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hrR, by decide, hpcf, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f,
    by rw [houtf, hr9, hr9, hr9, hr9, hr8, if_neg (by decide), hr8, if_neg (by decide), hr8, if_neg (by decide), hr8, if_neg (by decide),
           hr7, hr7, hr7, hr7, hr6, if_neg (by decide), hr6, if_neg (by decide), hr6, if_neg (by decide), hr6, if_neg (by decide),
           hr5, hr5, hr5, hr5, hx5_4, hx6_4, hx7_4, hx28_4]; rfl⟩

end WrelaDomainTargets.SelfStabCounter
