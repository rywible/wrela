import CoreFVM

/-!
# CoreF — Verified Functional IR & Bytecode Compiler Targeting `CoreFVM`

Defines:
1. `FVal`, `FExpr`, `FFn`, `FProg` — minimal strict functional IR with unboxed 64-bit words
   and nullary ctors, heap-allocated `1..11`-field constructors, `0..4`-capture closures,
   `O(1)` tail calls, and `arenaWord` / `arenaDigest` arena reclamation.
2. `compileExpr` / `compileTail` / `compileFProg` — linear-time stateless bytecode compiler
   emitting short `16-bit` ops (`CONST`/`JMP_FWD`/`JZ_FWD`) and extended `32-bit` ops
   (`CONST_EXT`/`JMP_EXT`/`JZ_EXT`) when offsets exceed `2047`.
3. Resource-bounded big-step semantics (`EvalE`, `EvalT`, `EvalArgs`) and upper-bound
   compositional wrappers (`EvalELe`, `EvalTLe`) for clean inductive proofs.
4. Mutual compiler soundness (`compileExpr_sound`, `compileTail_sound`, `compileArgs_sound`)
   and end-to-end `coreFVM_sound` discharging `WrelaCore.Grammar.RoundtripBinarySound`.
-/

-- Proof library only: do not emit native recursion or constructor-index helpers.
set_option genCtorIdx false
set_option backward.linearNoConfusionType false
noncomputable section

namespace CoreF

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Grammar
open MiniImpCompiler
open CoreFVM

/-! ## Section 1: Constants, Values, `ValRel`, `StackRel`, and `MemPreserved` -/

/-- Leave 8 words of headroom below `HEAP_MAX_WORDS` so every valid closure pointer
    `hpAddr base` satisfies `clo.toNat + 16 + 32 < RT_DATA_BYTES` unconditionally. -/
def HEAP_BUDGET : Nat := HEAP_MAX_WORDS - 8

/-- Runtime value domain of `CoreF`. -/
inductive FVal where
  | word (w : Word)
  | ctor (tag : Nat) (fields : List FVal)
  | clo  (fnIdx : Nat) (caps : List FVal)

-- Kernel-reducible discriminator used by no-confusion proofs.
def FVal.ctorIdx : FVal → Nat
  | .word .. => 0 | .ctor .. => 1 | .clo .. => 2

/-- Canonical 4-word `Digest` layout `(w0, (w1, (w2, w3)))` matching `RESTORE_HP 1`. -/
def fDigest (w0 w1 w2 w3 : Word) : FVal :=
  .ctor 0 [.word w0, .ctor 0 [.word w1, .ctor 0 [.word w2, .word w3]]]

/-- Frame-relative memory preservation across VM execution. -/
structure MemPreserved (m1 m2 : MemTree) (spCut cspCut hpCut : Nat) : Prop where
  sp_ok  : ∀ i, i < spCut → memRead64 m1 (spAddr i) = memRead64 m2 (spAddr i)
  csp_ok : ∀ i, i < cspCut →
    memRead64 m1 (cspAddr i) = memRead64 m2 (cspAddr i) ∧
    memRead64 m1 (cspAddr i + 8#64) = memRead64 m2 (cspAddr i + 8#64)
  hp_ok  : ∀ i, i < hpCut → memRead64 m1 (hpAddr i) = memRead64 m2 (hpAddr i)

theorem MemPreserved.refl (m : MemTree) (spCut cspCut hpCut : Nat) :
    MemPreserved m m spCut cspCut hpCut :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem MemPreserved.mono {m1 m2 sp1 sp2 csp1 csp2 hp1 hp2}
    (h : MemPreserved m1 m2 sp2 csp2 hp2)
    (hsp : sp1 ≤ sp2) (hcsp : csp1 ≤ csp2) (hhp : hp1 ≤ hp2) :
    MemPreserved m1 m2 sp1 csp1 hp1 :=
  ⟨fun i hi => h.sp_ok i (Nat.lt_of_lt_of_le hi hsp),
   fun i hi => h.csp_ok i (Nat.lt_of_lt_of_le hi hcsp),
   fun i hi => h.hp_ok i (Nat.lt_of_lt_of_le hi hhp)⟩

theorem MemPreserved.trans {m1 m2 m3 sp1 sp2 csp1 csp2 hp1 hp2}
    (h12 : MemPreserved m1 m2 sp1 csp1 hp1)
    (h23 : MemPreserved m2 m3 sp2 csp2 hp2)
    (hsp : sp1 ≤ sp2) (hcsp : csp1 ≤ csp2) (hhp : hp1 ≤ hp2) :
    MemPreserved m1 m3 sp1 csp1 hp1 :=
  ⟨fun i hi => (h12.sp_ok i hi).trans (h23.sp_ok i (Nat.lt_of_lt_of_le hi hsp)),
   fun i hi =>
     ⟨(h12.csp_ok i hi).1.trans (h23.csp_ok i (Nat.lt_of_lt_of_le hi hcsp)).1,
      (h12.csp_ok i hi).2.trans (h23.csp_ok i (Nat.lt_of_lt_of_le hi hcsp)).2⟩,
   fun i hi => (h12.hp_ok i hi).trans (h23.hp_ok i (Nat.lt_of_lt_of_le hi hhp))⟩

private theorem wordIdx_spAddr (i : Nat) (hi : i < SP_MAX_WORDS) :
    wordIdx (spAddr i) = SP_BASE_WORD + i := by
  unfold spAddr SP_BASE SP_BASE_WORD SP_MAX_WORDS at *
  exact wordIdx_add_8 0x00080000 i rfl (by unfold RT_DATA_BYTES; omega)

private theorem wordIdx_cspAddr0 (i : Nat) (hi : i < CSP_MAX_FRAMES) :
    wordIdx (cspAddr i) = CSP_BASE_WORD + 2 * i := by
  have h : cspAddr i = BitVec.ofNat 64 (0x00C80000 + 8 * (2 * i)) := by
    unfold cspAddr CSP_BASE; congr 1; omega
  rw [h]; exact wordIdx_add_8 0x00C80000 (2 * i) rfl (by unfold CSP_MAX_FRAMES RT_DATA_BYTES at *; omega)

private theorem wordIdx_cspAddr1 (i : Nat) (hi : i < CSP_MAX_FRAMES) :
    wordIdx (cspAddr i + 8#64) = CSP_BASE_WORD + 2 * i + 1 := by
  have h : cspAddr i + 8#64 = BitVec.ofNat 64 (0x00C80000 + 8 * (2 * i + 1)) := by
    unfold cspAddr CSP_BASE
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  rw [h]
  have hw := wordIdx_add_8 0x00C80000 (2 * i + 1) rfl (by unfold CSP_MAX_FRAMES RT_DATA_BYTES at *; omega)
  unfold CSP_BASE_WORD; omega

private theorem wordIdx_hpAddr (i : Nat) (hi : i < HEAP_MAX_WORDS) :
    wordIdx (hpAddr i) = HEAP_BASE_WORD + i := by
  unfold hpAddr HEAP_BASE HEAP_BASE_WORD HEAP_MAX_WORDS at *
  exact wordIdx_add_8 0x01080000 i rfl (by unfold RT_DATA_BYTES; omega)

private theorem hpAddr_add_8 (h k : Nat) :
    hpAddr h + BitVec.ofNat 64 (8 * k) = hpAddr (h + k) := by
  unfold hpAddr; rw [← BitVec.ofNat_add]; congr 1; omega

private theorem hpAddr_toNat_eq (i : Nat) (hi : i ≤ HEAP_MAX_WORDS) :
    (hpAddr i).toNat = HEAP_BASE + 8 * i := by
  unfold hpAddr HEAP_BASE HEAP_MAX_WORDS at *; simp only [BitVec.toNat_ofNat]; omega

private theorem spAddr_toNat_eq (i : Nat) (hi : i ≤ SP_MAX_WORDS) :
    (spAddr i).toNat = SP_BASE + 8 * i := by
  unfold spAddr SP_BASE SP_MAX_WORDS at *; simp only [BitVec.toNat_ofNat]; omega

theorem MemPreserved.write_sp (m : MemTree) (j : Nat) (v : Word) (hj : j < SP_MAX_WORDS) :
    MemPreserved m (memWrite64 m (spAddr j) v) j CSP_MAX_FRAMES HEAP_MAX_WORDS := by
  have hwa := wordIdx_spAddr j hj
  refine ⟨fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_spAddr i (by omega), hwa]; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr0 i hi, hwa]; unfold SP_BASE_WORD CSP_BASE_WORD SP_MAX_WORDS at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr1 i hi, hwa]; unfold SP_BASE_WORD CSP_BASE_WORD SP_MAX_WORDS at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_hpAddr i hi, hwa]; unfold SP_BASE_WORD HEAP_BASE_WORD SP_MAX_WORDS at *; omega)]

private theorem mp_write_sp (m : MemTree) (j spC cspC hpC : Nat) (v : Word)
    (hj : j < SP_MAX_WORDS) (hsp : spC ≤ j) (hcsp : cspC ≤ CSP_MAX_FRAMES) (hhp : hpC ≤ HEAP_MAX_WORDS) :
    MemPreserved m (memWrite64 m (spAddr j) v) spC cspC hpC :=
  (MemPreserved.write_sp m j v hj).mono hsp hcsp hhp

theorem MemPreserved.write_csp0 (m : MemTree) (c : Nat) (v : Word) (hc : c < CSP_MAX_FRAMES) :
    MemPreserved m (memWrite64 m (cspAddr c) v) SP_MAX_WORDS c HEAP_MAX_WORDS := by
  have hwa := wordIdx_cspAddr0 c hc
  refine ⟨fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_spAddr i hi, hwa]; unfold SP_BASE_WORD CSP_BASE_WORD SP_MAX_WORDS at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr0 i (by omega), hwa]; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr1 i (by omega), hwa]; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_hpAddr i hi, hwa]; unfold CSP_BASE_WORD HEAP_BASE_WORD CSP_MAX_FRAMES at *; omega)]

theorem MemPreserved.write_csp1 (m : MemTree) (c : Nat) (v : Word) (hc : c < CSP_MAX_FRAMES) :
    MemPreserved m (memWrite64 m (cspAddr c + 8#64) v) SP_MAX_WORDS c HEAP_MAX_WORDS := by
  have hwa := wordIdx_cspAddr1 c hc
  refine ⟨fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_spAddr i hi, hwa]; unfold SP_BASE_WORD CSP_BASE_WORD SP_MAX_WORDS at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr0 i (by omega), hwa]; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr1 i (by omega), hwa]; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_hpAddr i hi, hwa]; unfold CSP_BASE_WORD HEAP_BASE_WORD CSP_MAX_FRAMES at *; omega)]

theorem MemPreserved.write_hp (m : MemTree) (h : Nat) (v : Word) (hh : h < HEAP_MAX_WORDS) :
    MemPreserved m (memWrite64 m (hpAddr h) v) SP_MAX_WORDS CSP_MAX_FRAMES h := by
  have hwa := wordIdx_hpAddr h hh
  refine ⟨fun i hi => ?_, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_spAddr i hi, hwa]; unfold SP_BASE_WORD HEAP_BASE_WORD SP_MAX_WORDS at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr0 i hi, hwa]; unfold CSP_BASE_WORD HEAP_BASE_WORD CSP_MAX_FRAMES at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_cspAddr1 i hi, hwa]; unfold CSP_BASE_WORD HEAP_BASE_WORD CSP_MAX_FRAMES at *; omega)]
  · rw [memRead64_memWrite64, if_neg (by rw [wordIdx_hpAddr i (by omega), hwa]; omega)]

theorem MemPreserved.copy_sp (m : MemTree) (dst src k : Nat) (hk : dst + k ≤ SP_MAX_WORDS) :
    MemPreserved m (copyWordsSpec m (SP_BASE + 8 * dst) src k) dst CSP_MAX_FRAMES HEAP_MAX_WORDS := by
  induction k with
  | zero => exact MemPreserved.refl _ _ _ _
  | succ n ih =>
    rw [copyWordsSpec_succ]
    have hAddr : BitVec.ofNat 64 (SP_BASE + 8 * dst + 8 * n) = spAddr (dst + n) := by
      unfold spAddr; congr 1; omega
    rw [hAddr]
    exact (ih (by omega)).trans
      ((MemPreserved.write_sp _ (dst + n) _ (by omega)).mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem MemPreserved.copy_hp (m : MemTree) (dst src k : Nat) (hk : dst + k ≤ HEAP_MAX_WORDS) :
    MemPreserved m (copyWordsSpec m (HEAP_BASE + 8 * dst) src k) SP_MAX_WORDS CSP_MAX_FRAMES dst := by
  induction k with
  | zero => exact MemPreserved.refl _ _ _ _
  | succ n ih =>
    rw [copyWordsSpec_succ]
    have hAddr : BitVec.ofNat 64 (HEAP_BASE + 8 * dst + 8 * n) = hpAddr (dst + n) := by
      unfold hpAddr; congr 1; omega
    rw [hAddr]
    exact (ih (by omega)).trans
      ((MemPreserved.write_hp _ (dst + n) _ (by omega)).mono (Nat.le_refl _) (Nat.le_refl _) (by omega))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem memRead64_copyWordsSpec_outside (m : MemTree) (dst src k : Nat) (a : Word)
    (hAlignD : dst % 8 = 0) (hBoundD : dst + 8 * k ≤ RT_DATA_BYTES)
    (hOut : ∀ i, i < k → wordIdx a ≠ dst / 8 + i) :
    memRead64 (copyWordsSpec m dst src k) a = memRead64 m a := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [copyWordsSpec_succ, memRead64_memWrite64]
    have hw : wordIdx (BitVec.ofNat 64 (dst + 8 * n)) = dst / 8 + n :=
      wordIdx_add_8 dst n hAlignD (by omega)
    rw [hw, if_neg (hOut n (Nat.lt_succ_self n))]
    exact ih (by omega) (fun i hi => hOut i (Nat.lt_succ_of_lt hi))

theorem memRead64_copyWordsSpec_at (m : MemTree) (dst src k : Nat)
    (hAlignD : dst % 8 = 0) (hAlignS : src % 8 = 0)
    (hBoundD : dst + 8 * k ≤ RT_DATA_BYTES) (hBoundS : src + 8 * k ≤ RT_DATA_BYTES)
    (hNoClobber : ∀ i j, i < j → j < k → dst / 8 + i ≠ src / 8 + j)
    (j : Nat) (hj : j < k) :
    memRead64 (copyWordsSpec m dst src k) (BitVec.ofNat 64 (dst + 8 * j)) =
      memRead64 m (BitVec.ofNat 64 (src + 8 * j)) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [copyWordsSpec_succ, memRead64_memWrite64]
    have hwD : wordIdx (BitVec.ofNat 64 (dst + 8 * n)) = dst / 8 + n :=
      wordIdx_add_8 dst n hAlignD (by omega)
    have hwJ : wordIdx (BitVec.ofNat 64 (dst + 8 * j)) = dst / 8 + j :=
      wordIdx_add_8 dst j hAlignD (by omega)
    rw [hwD, hwJ]
    by_cases hjn : j = n
    · subst hjn
      rw [if_pos rfl]
      apply memRead64_copyWordsSpec_outside m dst src j _ hAlignD (by omega)
      intro i hi
      rw [wordIdx_add_8 src j hAlignS (by omega)]
      exact (hNoClobber i j hi (Nat.lt_succ_self j)).symm
    · rw [if_neg (by omega)]
      exact ih (by omega) (by omega) (fun a b hab hb => hNoClobber a b hab (Nat.lt_succ_of_lt hb)) (by omega)

-- Value representation relation between abstract `FVal` and VM 64-bit `Word` in heap `[0, hp)`.
mutual
  inductive ValRel (m : MemTree) (hp : Nat) : FVal → Word → Prop where
    | word (w : Word) : ValRel m hp (.word w) w
    | ctor0 (tag : Nat) (htag : tag < 128) :
        ValRel m hp (.ctor tag []) (BitVec.ofNat 64 tag)
    | ctorN (tag : Nat) (fields : List FVal) (base : Nat)
        (htag : tag < 128)
        (hge1 : 1 ≤ fields.length) (hle11 : fields.length ≤ 11)
        (hEnd : base + fields.length + 1 ≤ hp)
        (hHdr : memRead64 m (hpAddr base) = BitVec.ofNat 64 tag)
        (hFields : ValListRel m hp (base + 1) fields) :
        ValRel m hp (.ctor tag fields) (hpAddr base)
    | clo (fnIdx : Nat) (caps : List FVal) (base : Nat)
        (hfn : fnIdx < FN_MAX) (hcap : caps.length ≤ 4)
        (hEnd : base + caps.length + 2 ≤ hp)
        (hFn : memRead64 m (hpAddr base) = BitVec.ofNat 64 fnIdx)
        (hCnt : memRead64 m (hpAddr (base + 1)) = BitVec.ofNat 64 caps.length)
        (hCaps : ValListRel m hp (base + 2) caps) :
        ValRel m hp (.clo fnIdx caps) (hpAddr base)

  inductive ValListRel (m : MemTree) (hp : Nat) : Nat → List FVal → Prop where
    | nil (idx : Nat) : ValListRel m hp idx []
    | cons (idx : Nat) (v : FVal) (vs : List FVal)
        (hv : ValRel m hp v (memRead64 m (hpAddr idx)))
        (hvs : ValListRel m hp (idx + 1) vs) :
        ValListRel m hp idx (v :: vs)
end

theorem ValListRel.getElem {m hp base vs} (h : ValListRel m hp base vs) (i : Nat) (hi : i < vs.length) :
    ValRel m hp (vs[i]'hi) (memRead64 m (hpAddr (base + i))) := by
  cases h with
  | nil _ => simp at hi
  | cons idx v tl hv hvs =>
    cases i with
    | zero => simpa using hv
    | succ j =>
      have hj : j < tl.length := by simpa using hi
      have := ValListRel.getElem hvs j hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem ValListRel.of_getElem {m hp} (base : Nat) (vs : List FVal)
    (h : ∀ i (hi : i < vs.length), ValRel m hp (vs[i]'hi) (memRead64 m (hpAddr (base + i)))) :
    ValListRel m hp base vs := by
  induction vs generalizing base with
  | nil => exact .nil base
  | cons v tl ih =>
    refine .cons base v tl (by simpa using h 0 (Nat.zero_lt_succ _)) (ih (base + 1) ?_)
    intro i hi
    have := h (i + 1) (Nat.succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

mutual
  theorem ValRel.mono {m1 m2 : MemTree} {hp1 hp2 : Nat} {v : FVal} {w : Word}
      (hv : ValRel m1 hp1 v w) (hhp : hp1 ≤ hp2)
      (hAgree : ∀ j, j < hp1 → memRead64 m1 (hpAddr j) = memRead64 m2 (hpAddr j)) :
      ValRel m2 hp2 v w :=
    match hv with
    | .word w => .word w
    | .ctor0 tag htag => .ctor0 tag htag
    | .ctorN tag fields base htag hge1 hle11 hEnd hHdr hFields =>
      .ctorN tag fields base htag hge1 hle11 (by omega)
        ((hAgree base (by omega)).symm.trans hHdr)
        (ValListRel.mono hFields hhp hAgree (by omega))
    | .clo fnIdx caps base hfn hcap hEnd hFn hCnt hCaps =>
      .clo fnIdx caps base hfn hcap (by omega)
        ((hAgree base (by omega)).symm.trans hFn)
        ((hAgree (base + 1) (by omega)).symm.trans hCnt)
        (ValListRel.mono hCaps hhp hAgree (by omega))

  theorem ValListRel.mono {m1 m2 : MemTree} {hp1 hp2 idx : Nat} {vs : List FVal}
      (hl : ValListRel m1 hp1 idx vs) (hhp : hp1 ≤ hp2)
      (hAgree : ∀ j, j < hp1 → memRead64 m1 (hpAddr j) = memRead64 m2 (hpAddr j))
      (hEnd : idx + vs.length ≤ hp1) :
      ValListRel m2 hp2 idx vs :=
    match hl with
    | .nil i => .nil i
    | .cons i u us hu hus =>
      .cons i u us
        (by
          have hEq := hAgree i (by simp at hEnd; omega)
          rw [← hEq]
          exact ValRel.mono hu hhp hAgree)
        (ValListRel.mono hus hhp hAgree (by simp at hEnd; omega))
end

theorem ValRel.of_memPreserved {m1 m2 hp1 hp2 spC cspC v w}
    (hv : ValRel m1 hp1 v w) (hhp : hp1 ≤ hp2) (hmp : MemPreserved m1 m2 spC cspC hp1) :
    ValRel m2 hp2 v w :=
  hv.mono hhp hmp.hp_ok

theorem ValRel.word_eq {m hp w raw} (hv : ValRel m hp (.word w) raw) : raw = w := by
  cases hv; rfl

theorem ValRel.unop_tag {wire m hp tag fs w}
    (hv : ValRel m hp (.ctor tag fs) w) (hhp : hp ≤ HEAP_MAX_WORDS) :
    evalUnopWord wire m 7 w = BitVec.ofNat 64 tag := by
  cases hv with
  | ctor0 _ htag =>
    change (if (BitVec.ofNat 64 tag).toNat < HEAP_BASE then BitVec.ofNat 64 tag else memRead64 m (BitVec.ofNat 64 tag)) = _
    rw [if_pos (by simp only [BitVec.toNat_ofNat]; unfold HEAP_BASE; omega)]
  | ctorN _ _ base htag hge1 _ hEnd hHdr _ =>
    change (if (hpAddr base).toNat < HEAP_BASE then hpAddr base else memRead64 m (hpAddr base)) = _
    rw [if_neg (by rw [hpAddr_toNat_eq base (by omega)]; omega)]
    exact hHdr

theorem ValRel.field_at {m hp tag fs w}
    (hv : ValRel m hp (.ctor tag fs) w) (i : Nat) (hi : i < fs.length) :
    ValRel m hp (fs[i]'hi) (memRead64 m (w + BitVec.ofNat 64 (8 * (i + 1)))) := by
  cases hv with
  | ctor0 _ _ => simp at hi
  | ctorN _ _ base _ _ _ _ _ hFields =>
    rw [hpAddr_add_8 base (i + 1)]
    have := hFields.getElem i hi
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem evalUnopWord_mem_indep (wire : List UInt8) (m : MemTree) (op : FUnop)
    (h : op ≠ .tag) (w : Word) :
    evalUnopWord wire m op.code w = evalUnopWord wire .zero op.code w := by
  cases op <;> simp_all [FUnop.code, evalUnopWord]

/-- Stack-frame correspondence: every `some v` slot at `fp + i` represents `v` in `(m, hp)`. -/
def StackRel (m : MemTree) (hp fp : Nat) (frame : List (Option FVal)) : Prop :=
  ∀ i (hi : i < frame.length),
    match frame[i]'hi with
    | some v => ValRel m hp v (memRead64 m (spAddr (fp + i)))
    | none   => True

theorem StackRel.of_memPreserved {m1 m2 hp1 hp2 fp cspC frame}
    (hs : StackRel m1 hp1 fp frame) (hhp : hp1 ≤ hp2)
    (hmp : MemPreserved m1 m2 (fp + frame.length) cspC hp1) :
    StackRel m2 hp2 fp frame := by
  intro i hi
  have h1 := hs i hi
  cases h : frame[i]'hi with
  | none => trivial
  | some v =>
    rw [h] at h1
    rw [← hmp.sp_ok (fp + i) (by omega)]
    exact h1.of_memPreserved hhp hmp

theorem StackRel.push_none {m hp fp frame} (hs : StackRel m hp fp frame) :
    StackRel m hp fp (frame ++ [none]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < frame.length
  · rw [List.getElem_append_left hlt]; exact hs i hlt
  · have heq : i = frame.length := by omega
    subst heq; simp

theorem StackRel.push_some {m hp fp frame v} (hs : StackRel m hp fp frame)
    (hv : ValRel m hp v (memRead64 m (spAddr (fp + frame.length)))) :
    StackRel m hp fp (frame ++ [some v]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < frame.length
  · rw [List.getElem_append_left hlt]; exact hs i hlt
  · have heq : i = frame.length := by omega
    subst heq; simpa using hv

theorem StackRel.of_vals {m hp fp} (vs : List FVal)
    (h : ∀ i (hi : i < vs.length), ValRel m hp (vs[i]'hi) (memRead64 m (spAddr (fp + i)))) :
    StackRel m hp fp (vs.map some) := by
  intro i hi
  simp only [List.length_map] at hi
  rw [List.getElem_map]
  exact h i hi

/-- Helper for `RESTORE_HP 1` (`arenaDigest`): relocating a `fDigest` to `savedHp..savedHp+8`. -/
theorem fDigest_restore_ok (m : MemTree) (hp savedHp sp : Nat) (val w0 w1 w2 w3 : Word)
    (hv : ValRel m hp (fDigest w0 w1 w2 w3) val)
    (hSavedLe : savedHp + 9 ≤ HEAP_MAX_WORDS)
    (hSp2 : 2 ≤ sp) (hSpLe : sp ≤ SP_MAX_WORDS) :
    let rw0 := memRead64 m (val + 8#64)
    let rp1 := memRead64 m (val + 16#64)
    let rw1 := memRead64 m (rp1 + 8#64)
    let rp2 := memRead64 m (rp1 + 16#64)
    let rw2 := memRead64 m (rp2 + 8#64)
    let rw3 := memRead64 m (rp2 + 16#64)
    let m1 := memWrite64 m (hpAddr savedHp) 0#64
    let m2 := memWrite64 m1 (hpAddr (savedHp + 1)) rw2
    let m3 := memWrite64 m2 (hpAddr (savedHp + 2)) rw3
    let m4 := memWrite64 m3 (hpAddr (savedHp + 3)) 0#64
    let m5 := memWrite64 m4 (hpAddr (savedHp + 4)) rw1
    let m6 := memWrite64 m5 (hpAddr (savedHp + 5)) (hpAddr savedHp)
    let m7 := memWrite64 m6 (hpAddr (savedHp + 6)) 0#64
    let m8 := memWrite64 m7 (hpAddr (savedHp + 7)) rw0
    let m9 := memWrite64 m8 (hpAddr (savedHp + 8)) (hpAddr (savedHp + 3))
    let m10 := memWrite64 m9 (spAddr (sp - 2)) (hpAddr (savedHp + 6))
    MemPreserved m m10 (sp - 2) CSP_MAX_FRAMES savedHp ∧
    ValRel m10 (savedHp + 9) (fDigest w0 w1 w2 w3) (hpAddr (savedHp + 6)) ∧
    memRead64 m10 (spAddr (sp - 2)) = hpAddr (savedHp + 6) := by
  -- Extract the 4 words from `hv : ValRel m hp (fDigest w0 w1 w2 w3) val`
  have hrw0 : memRead64 m (val + 8#64) = w0 := by
    have h0 := hv.field_at 0 (by simp)
    cases h0; rfl
  have hp1v : ValRel m hp (.ctor 0 [.word w1, .ctor 0 [.word w2, .word w3]]) (memRead64 m (val + 16#64)) :=
    hv.field_at 1 (by simp)
  have hrw1 : memRead64 m (memRead64 m (val + 16#64) + 8#64) = w1 := by
    have h1 := hp1v.field_at 0 (by simp)
    cases h1; rfl
  have hp2v : ValRel m hp (.ctor 0 [.word w2, .word w3]) (memRead64 m (memRead64 m (val + 16#64) + 16#64)) :=
    hp1v.field_at 1 (by simp)
  have hrw2 : memRead64 m (memRead64 m (memRead64 m (val + 16#64) + 16#64) + 8#64) = w2 := by
    have h2 := hp2v.field_at 0 (by simp)
    cases h2; rfl
  have hrw3 : memRead64 m (memRead64 m (memRead64 m (val + 16#64) + 16#64) + 16#64) = w3 := by
    have h3 := hp2v.field_at 1 (by simp)
    cases h3; rfl
  dsimp only
  rw [hrw0, hrw1, hrw2, hrw3]
  let m10 := memWrite64 (memWrite64 (memWrite64 (memWrite64 (memWrite64 (memWrite64 (memWrite64 (memWrite64 (memWrite64 (memWrite64 m
        (hpAddr savedHp) 0#64) (hpAddr (savedHp + 1)) w2) (hpAddr (savedHp + 2)) w3) (hpAddr (savedHp + 3)) 0#64)
        (hpAddr (savedHp + 4)) w1) (hpAddr (savedHp + 5)) (hpAddr savedHp)) (hpAddr (savedHp + 6)) 0#64)
        (hpAddr (savedHp + 7)) w0) (hpAddr (savedHp + 8)) (hpAddr (savedHp + 3))) (spAddr (sp - 2)) (hpAddr (savedHp + 6))
  have hMp : MemPreserved m m10 (sp - 2) CSP_MAX_FRAMES savedHp := by
    have step : ∀ (m0 : MemTree) (j : Nat), j < 9 → ∀ (v : Word),
        MemPreserved m0 (memWrite64 m0 (hpAddr (savedHp + j)) v) (sp - 2) CSP_MAX_FRAMES savedHp :=
      fun m0 j hj v => (MemPreserved.write_hp m0 (savedHp + j) v (by omega)).mono (by omega) (Nat.le_refl _) (by omega)
    have h0 : MemPreserved m (memWrite64 m (hpAddr savedHp) 0#64) (sp - 2) CSP_MAX_FRAMES savedHp :=
      (MemPreserved.write_hp m savedHp 0#64 (by omega)).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
    have h1 := h0.trans (step _ 1 (by omega) w2) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h2 := h1.trans (step _ 2 (by omega) w3) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h3 := h2.trans (step _ 3 (by omega) 0#64) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h4 := h3.trans (step _ 4 (by omega) w1) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h5 := h4.trans (step _ 5 (by omega) (hpAddr savedHp)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h6 := h5.trans (step _ 6 (by omega) 0#64) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h7 := h6.trans (step _ 7 (by omega) w0) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    have h8 := h7.trans (step _ 8 (by omega) (hpAddr (savedHp + 3))) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    exact h8.trans ((MemPreserved.write_sp _ (sp - 2) _ (by omega)).mono (Nat.le_refl _) (Nat.le_refl _) (by omega))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  have hNeSpHp : ∀ j, j < 9 → wordIdx (hpAddr (savedHp + j)) ≠ wordIdx (spAddr (sp - 2)) := by
    intro j hj
    rw [wordIdx_hpAddr (savedHp + j) (by omega), wordIdx_spAddr (sp - 2) (by omega)]
    unfold SP_BASE_WORD HEAP_BASE_WORD SP_MAX_WORDS at *; omega
  have hNeHp : ∀ a b, a < 9 → b < 9 → a ≠ b →
      wordIdx (hpAddr (savedHp + a)) ≠ wordIdx (hpAddr (savedHp + b)) := by
    intro a b ha hb hne
    rw [wordIdx_hpAddr (savedHp + a) (by omega), wordIdx_hpAddr (savedHp + b) (by omega)]; omega
  have hNeHp0 : ∀ b, 0 < b → b < 9 → wordIdx (hpAddr savedHp) ≠ wordIdx (hpAddr (savedHp + b)) := by
    intro b h0 hb; simpa using hNeHp 0 b (by omega) hb (by omega)
  have hSpNeHp0 : wordIdx (hpAddr savedHp) ≠ wordIdx (spAddr (sp - 2)) := by
    simpa using hNeSpHp 0 (by omega)
  refine ⟨hMp, ?_, by rw [memRead64_memWrite64, if_pos rfl]⟩
  have hr0 : memRead64 m10 (hpAddr savedHp) = 0#64 := by
    simp only [m10, memRead64_memWrite64, hSpNeHp0, hNeHp0 8 (by omega) (by omega), hNeHp0 7 (by omega) (by omega),
      hNeHp0 6 (by omega) (by omega), hNeHp0 5 (by omega) (by omega), hNeHp0 4 (by omega) (by omega),
      hNeHp0 3 (by omega) (by omega), hNeHp0 2 (by omega) (by omega), hNeHp0 1 (by omega) (by omega),
      ↓reduceIte]
  have hr1 : memRead64 m10 (hpAddr (savedHp + 1)) = w2 := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 1 (by omega), hNeHp 1 8 (by omega) (by omega) (by omega),
      hNeHp 1 7 (by omega) (by omega) (by omega), hNeHp 1 6 (by omega) (by omega) (by omega),
      hNeHp 1 5 (by omega) (by omega) (by omega), hNeHp 1 4 (by omega) (by omega) (by omega),
      hNeHp 1 3 (by omega) (by omega) (by omega), hNeHp 1 2 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr2 : memRead64 m10 (hpAddr (savedHp + 2)) = w3 := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 2 (by omega), hNeHp 2 8 (by omega) (by omega) (by omega),
      hNeHp 2 7 (by omega) (by omega) (by omega), hNeHp 2 6 (by omega) (by omega) (by omega),
      hNeHp 2 5 (by omega) (by omega) (by omega), hNeHp 2 4 (by omega) (by omega) (by omega),
      hNeHp 2 3 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr3 : memRead64 m10 (hpAddr (savedHp + 3)) = 0#64 := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 3 (by omega), hNeHp 3 8 (by omega) (by omega) (by omega),
      hNeHp 3 7 (by omega) (by omega) (by omega), hNeHp 3 6 (by omega) (by omega) (by omega),
      hNeHp 3 5 (by omega) (by omega) (by omega), hNeHp 3 4 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr4 : memRead64 m10 (hpAddr (savedHp + 4)) = w1 := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 4 (by omega), hNeHp 4 8 (by omega) (by omega) (by omega),
      hNeHp 4 7 (by omega) (by omega) (by omega), hNeHp 4 6 (by omega) (by omega) (by omega),
      hNeHp 4 5 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr5 : memRead64 m10 (hpAddr (savedHp + 5)) = hpAddr savedHp := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 5 (by omega), hNeHp 5 8 (by omega) (by omega) (by omega),
      hNeHp 5 7 (by omega) (by omega) (by omega), hNeHp 5 6 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr6 : memRead64 m10 (hpAddr (savedHp + 6)) = 0#64 := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 6 (by omega), hNeHp 6 8 (by omega) (by omega) (by omega),
      hNeHp 6 7 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr7 : memRead64 m10 (hpAddr (savedHp + 7)) = w0 := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 7 (by omega), hNeHp 7 8 (by omega) (by omega) (by omega), ↓reduceIte]
  have hr8 : memRead64 m10 (hpAddr (savedHp + 8)) = hpAddr (savedHp + 3) := by
    simp only [m10, memRead64_memWrite64, hNeSpHp 8 (by omega), ↓reduceIte]
  have hInner2 : ValRel m10 (savedHp + 9) (.ctor 0 [.word w2, .word w3]) (hpAddr savedHp) :=
    .ctorN 0 [.word w2, .word w3] savedHp (by decide) (by simp) (by simp) (by simp) hr0
      (.cons (savedHp + 1) (.word w2) [.word w3] (by rw [hr1]; exact .word w2)
        (.cons (savedHp + 2) (.word w3) [] (by rw [hr2]; exact .word w3) (.nil _)))
  have hInner1 : ValRel m10 (savedHp + 9) (.ctor 0 [.word w1, .ctor 0 [.word w2, .word w3]]) (hpAddr (savedHp + 3)) :=
    .ctorN 0 [.word w1, .ctor 0 [.word w2, .word w3]] (savedHp + 3) (by decide) (by simp) (by simp) (by simp) hr3
      (.cons (savedHp + 4) (.word w1) _ (by rw [hr4]; exact .word w1)
        (.cons (savedHp + 5) _ [] (by rw [hr5]; exact hInner2) (.nil _)))
  exact .ctorN 0 _ (savedHp + 6) (by decide) (by simp) (by simp) (by simp) hr6
    (.cons (savedHp + 7) (.word w0) _ (by rw [hr7]; exact .word w0)
      (.cons (savedHp + 8) _ [] (by rw [hr8]; exact hInner1) (.nil _)))

/-! ## Section 2: `CoreF` AST, Linear-Time Compiler, and `CodeAt` -/

inductive FExpr where
  | lit         (v : Nat)
  | const_      (idx : Nat)
  | var         (idx : Nat)
  | unop        (op : FUnop) (e : FExpr)
  | binop       (op : FBinop) (e1 e2 : FExpr)
  | ctor        (tag : Nat) (args : List FExpr)
  | field       (idx : Nat) (e : FExpr)
  | let_        (rhs body : FExpr)
  | ite         (cond thn els : FExpr)
  | call        (fnIdx : Nat) (args : List FExpr)
  | tailCall    (fnIdx : Nat) (args : List FExpr)
  | mkClo       (fnIdx : Nat) (caps : List FExpr)
  | apply       (fn : FExpr) (args : List FExpr)
  | arenaWord   (body : FExpr)
  | arenaDigest (body : FExpr)

-- Kernel-reducible discriminator used by no-confusion proofs.
def FExpr.ctorIdx : FExpr → Nat
  | .lit .. => 0 | .const_ .. => 1 | .var .. => 2 | .unop .. => 3
  | .binop .. => 4 | .ctor .. => 5 | .field .. => 6 | .let_ .. => 7
  | .ite .. => 8 | .call .. => 9 | .tailCall .. => 10 | .mkClo .. => 11
  | .apply .. => 12 | .arenaWord .. => 13 | .arenaDigest .. => 14

def isTailCtrl : FExpr → Bool
  | .let_ _ _ | .ite _ _ _ | .tailCall _ _ => true
  | _ => false

structure FFn where
  arity : Nat
  body  : FExpr

structure FProg where
  fns     : List FFn
  consts  : List Word
  mainIdx : Nat

-- Conservative upper bound on compiled bytecode length of an expression (`compileExpr` or `compileTail`),
-- enabling linear-time deterministic selection of short vs extended jumps without backtracking.
mutual
  noncomputable def exprMaxLen : FExpr → Nat
    | .lit _ => 1
    | .const_ _ => 2
    | .var _ => 1
    | .unop _ e => exprMaxLen e + 1
    | .binop _ e1 e2 => exprMaxLen e1 + exprMaxLen e2 + 1
    | .ctor _ [] => 1
    | .ctor _ args => exprListMaxLen args + 1
    | .field _ e => exprMaxLen e + 1
    | .let_ r b => exprMaxLen r + exprMaxLen b + 1
    | .ite c t e => exprMaxLen c + exprMaxLen t + exprMaxLen e + 4
    | .call _ args => exprListMaxLen args + 1
    | .tailCall _ args => exprListMaxLen args + 1
    | .mkClo _ caps => 1 + exprListMaxLen caps + 1
    | .apply fn args => exprMaxLen fn + exprListMaxLen args + 1
    | .arenaWord b => 1 + exprMaxLen b + 1
    | .arenaDigest b => 1 + exprMaxLen b + 1

  noncomputable def exprListMaxLen : List FExpr → Nat
    | [] => 0
    | e :: es => exprMaxLen e + exprListMaxLen es
end

def tailMaxLen (e : FExpr) : Nat := exprMaxLen e + 1

def emitConst (idx : Nat) : List VmInstr :=
  if idx < 2048 then [.const idx] else [.constExt, .raw idx]

-- Linear-time stateless compiler from `FExpr` to 16-bit `VmInstr` bytecode.
mutual
  noncomputable def compileExpr (basePc : Nat) : FExpr → List VmInstr
    | .lit v => [.lit v]
    | .const_ idx => emitConst idx
    | .var idx => [.local_ idx]
    | .unop op e => compileExpr basePc e ++ [.unop op.code]
    | .binop op e1 e2 =>
      let c1 := compileExpr basePc e1
      let c2 := compileExpr (basePc + c1.length) e2
      c1 ++ c2 ++ [.binop op.code]
    | .ctor tag [] => [.lit tag]
    | .ctor tag (a :: as) =>
      compileExprList basePc (a :: as) ++ [.ctor tag (a :: as).length]
    | .field idx e => compileExpr basePc e ++ [.field idx]
    | .let_ r b =>
      let cr := compileExpr basePc r
      let cb := compileExpr (basePc + cr.length) b
      cr ++ cb ++ [.slide 1]
    | .ite c t e =>
      let cc := compileExpr basePc c
      let pc1 := basePc + cc.length
      let useExtJmp := !(exprMaxLen e < 2048)
      let jmpLen := if useExtJmp then 2 else 1
      let useExtJz := !(exprMaxLen t + jmpLen < 2048)
      let jzLen := if useExtJz then 2 else 1
      let ct := compileExpr (pc1 + jzLen) t
      let pc2 := pc1 + jzLen + ct.length
      let ce := compileExpr (pc2 + jmpLen) e
      let jzOps :=
        if useExtJz then [.jzExt, .raw (pc2 + jmpLen)]
        else [.jzFwd (ct.length + jmpLen)]
      let jmpOps :=
        if useExtJmp then [.jmpExt, .raw (pc2 + jmpLen + ce.length)]
        else [.jmpFwd ce.length]
      cc ++ jzOps ++ ct ++ jmpOps ++ ce
    | .call fnIdx args => compileExprList basePc args ++ [.call fnIdx]
    | .tailCall fnIdx args => compileExprList basePc args ++ [.tailCall fnIdx]
    | .mkClo fnIdx caps =>
      [.lit fnIdx] ++ compileExprList (basePc + 1) caps ++ [.mkClo caps.length]
    | .apply fn args =>
      let cf := compileExpr basePc fn
      let ca := compileExprList (basePc + cf.length) args
      cf ++ ca ++ [.apply args.length]
    | .arenaWord b => [.markHp] ++ compileExpr (basePc + 1) b ++ [.restoreHp 0]
    | .arenaDigest b => [.markHp] ++ compileExpr (basePc + 1) b ++ [.restoreHp 1]

  noncomputable def compileExprList (basePc : Nat) : List FExpr → List VmInstr
    | [] => []
    | e :: es =>
      let ce := compileExpr basePc e
      ce ++ compileExprList (basePc + ce.length) es
end

noncomputable def compileTail (basePc : Nat) : FExpr → List VmInstr
  | .let_ r b =>
    let cr := compileExpr basePc r
    cr ++ compileTail (basePc + cr.length) b
  | .ite c t e =>
    let cc := compileExpr basePc c
    let pc1 := basePc + cc.length
    let useExtJz := !(tailMaxLen t < 2048)
    let jzLen := if useExtJz then 2 else 1
    let ct := compileTail (pc1 + jzLen) t
    let ce := compileTail (pc1 + jzLen + ct.length) e
    let jzOps :=
      if useExtJz then [.jzExt, .raw (pc1 + jzLen + ct.length)]
      else [.jzFwd ct.length]
    cc ++ jzOps ++ ct ++ ce
  | .tailCall fnIdx args => compileExprList basePc args ++ [.tailCall fnIdx]
  | e => compileExpr basePc e ++ [.ret]

mutual
  theorem compileExpr_len_le (basePc : Nat) (e : FExpr) :
      (compileExpr basePc e).length ≤ exprMaxLen e := by
    cases e with
    | lit _ => simp [compileExpr, exprMaxLen]
    | const_ idx => simp [compileExpr, emitConst, exprMaxLen]; split <;> simp
    | var _ => simp [compileExpr, exprMaxLen]
    | unop _ e => simp [compileExpr, exprMaxLen]; exact compileExpr_len_le basePc e
    | binop _ e1 e2 =>
      simp [compileExpr, exprMaxLen]
      have h1 := compileExpr_len_le basePc e1
      have h2 := compileExpr_len_le (basePc + (compileExpr basePc e1).length) e2
      omega
    | ctor tag args =>
      cases args with
      | nil => simp [compileExpr, exprMaxLen]
      | cons a as =>
        simp [compileExpr, exprMaxLen]
        have h := compileExprList_len_le basePc (a :: as)
        simpa [exprListMaxLen] using h
    | field _ e => simp [compileExpr, exprMaxLen]; exact compileExpr_len_le basePc e
    | let_ r b =>
      simp [compileExpr, exprMaxLen]
      have h1 := compileExpr_len_le basePc r
      have h2 := compileExpr_len_le (basePc + (compileExpr basePc r).length) b
      omega
    | ite c t e =>
      simp only [compileExpr, exprMaxLen, List.length_append]
      have hc := compileExpr_len_le basePc c
      by_cases h1 : exprMaxLen e < 2048
      · simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
        by_cases h2 : exprMaxLen t + 1 < 2048
        · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
          have ht0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1) t
          have he0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1 + (compileExpr (basePc + (compileExpr basePc c).length + 1) t).length + 1) e
          omega
        · simp only [h2, decide_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]
          have ht0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 2) t
          have he0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 2 + (compileExpr (basePc + (compileExpr basePc c).length + 2) t).length + 1) e
          omega
      · simp only [h1, decide_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]
        by_cases h2 : exprMaxLen t + 2 < 2048
        · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
          have ht0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1) t
          have he0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1 + (compileExpr (basePc + (compileExpr basePc c).length + 1) t).length + 2) e
          omega
        · simp only [h2, decide_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]
          have ht0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 2) t
          have he0 := compileExpr_len_le (basePc + (compileExpr basePc c).length + 2 + (compileExpr (basePc + (compileExpr basePc c).length + 2) t).length + 2) e
          omega
    | call _ args => simp [compileExpr, exprMaxLen]; exact compileExprList_len_le basePc args
    | tailCall _ args => simp [compileExpr, exprMaxLen]; exact compileExprList_len_le basePc args
    | mkClo _ caps =>
      simp [compileExpr, exprMaxLen]
      have h := compileExprList_len_le (basePc + 1) caps
      omega
    | apply fn args =>
      simp [compileExpr, exprMaxLen]
      have h1 := compileExpr_len_le basePc fn
      have h2 := compileExprList_len_le (basePc + (compileExpr basePc fn).length) args
      omega
    | arenaWord b => simp [compileExpr, exprMaxLen]; have := compileExpr_len_le (basePc + 1) b; omega
    | arenaDigest b => simp [compileExpr, exprMaxLen]; have := compileExpr_len_le (basePc + 1) b; omega

  theorem compileExprList_len_le (basePc : Nat) (es : List FExpr) :
      (compileExprList basePc es).length ≤ exprListMaxLen es := by
    cases es with
    | nil => simp [compileExprList, exprListMaxLen]
    | cons e tl =>
      simp [compileExprList, exprListMaxLen]
      have h1 := compileExpr_len_le basePc e
      have h2 := compileExprList_len_le (basePc + (compileExpr basePc e).length) tl
      omega
end

theorem compileTail_len_le (basePc : Nat) (e : FExpr) :
    (compileTail basePc e).length ≤ tailMaxLen e := by
  cases e with
  | let_ r b =>
    simp only [compileTail, tailMaxLen, exprMaxLen, List.length_append]
    have h1 := compileExpr_len_le basePc r
    have h2 := compileTail_len_le (basePc + (compileExpr basePc r).length) b
    unfold tailMaxLen at h2; omega
  | ite c t e =>
    simp only [compileTail, List.length_append]
    have hc := compileExpr_len_le basePc c
    by_cases h2 : tailMaxLen t < 2048
    · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      have ht0 := compileTail_len_le (basePc + (compileExpr basePc c).length + 1) t
      have he0 := compileTail_len_le (basePc + (compileExpr basePc c).length + 1 + (compileTail (basePc + (compileExpr basePc c).length + 1) t).length) e
      simp only [tailMaxLen] at ht0 he0 ⊢
      simp only [exprMaxLen]
      omega
    · simp only [h2, decide_false, Bool.not_false, ↓reduceIte, List.length_cons, List.length_nil]
      have ht0 := compileTail_len_le (basePc + (compileExpr basePc c).length + 2) t
      have he0 := compileTail_len_le (basePc + (compileExpr basePc c).length + 2 + (compileTail (basePc + (compileExpr basePc c).length + 2) t).length) e
      simp only [tailMaxLen] at ht0 he0 ⊢
      simp only [exprMaxLen]
      omega
  | tailCall fnIdx args =>
    simp only [compileTail, tailMaxLen, exprMaxLen, List.length_append, List.length_singleton]
    have h := compileExprList_len_le basePc args; omega
  | lit v => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.lit v); omega
  | const_ i => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.const_ i); omega
  | var i => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.var i); omega
  | unop op a => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.unop op a); omega
  | binop op a b => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.binop op a b); omega
  | ctor tag args => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.ctor tag args); omega
  | field i a => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.field i a); omega
  | call f args => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.call f args); omega
  | mkClo f caps => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.mkClo f caps); omega
  | apply f args => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.apply f args); omega
  | arenaWord b => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.arenaWord b); omega
  | arenaDigest b => simp only [compileTail, tailMaxLen, List.length_append, List.length_singleton]; have := compileExpr_len_le basePc (.arenaDigest b); omega

-- Decidable well-formedness predicate for `CoreF` expressions.
mutual
  noncomputable def exprWf (numFns numConsts : Nat) (inTail : Bool) : FExpr → Bool
    | .lit v => v < 2048
    | .const_ idx => idx < numConsts
    | .var idx => idx < 2048
    | .unop _ e => exprWf numFns numConsts false e
    | .binop _ e1 e2 => exprWf numFns numConsts false e1 && exprWf numFns numConsts false e2
    | .ctor tag args => tag < 128 && args.length ≤ 11 && exprListWf numFns numConsts args
    | .field idx e => idx < 16 && exprWf numFns numConsts false e
    | .let_ r b => exprWf numFns numConsts false r && exprWf numFns numConsts inTail b
    | .ite c t e =>
      exprWf numFns numConsts false c && exprWf numFns numConsts inTail t && exprWf numFns numConsts inTail e
    | .call f args => f < numFns && exprListWf numFns numConsts args
    | .tailCall f args => inTail && f < numFns && exprListWf numFns numConsts args
    | .mkClo f caps => f < numFns && caps.length ≤ 4 && exprListWf numFns numConsts caps
    | .apply fn args =>
      1 ≤ args.length && args.length ≤ 2 && exprWf numFns numConsts false fn && exprListWf numFns numConsts args
    | .arenaWord b => exprWf numFns numConsts false b
    | .arenaDigest b => exprWf numFns numConsts false b

  noncomputable def exprListWf (numFns numConsts : Nat) : List FExpr → Bool
    | [] => true
    | e :: es => exprWf numFns numConsts false e && exprListWf numFns numConsts es
end

/-- Compile an `FProg` to `(bytecode, fnTable)`. PC `0..1` is `[.call mainIdx, .halt]`. -/
noncomputable def compileFnsAux (curPc : Nat) : List FFn → List VmInstr × List Word
  | [] => ([], [])
  | fn :: rest =>
    let bodyCode := compileTail curPc fn.body
    let (restCode, restTbl) := compileFnsAux (curPc + bodyCode.length) rest
    (bodyCode ++ restCode, packFnEntry curPc fn.arity :: restTbl)

def compileFProg (prog : FProg) : List VmInstr × List Word :=
  ([.call prog.mainIdx, .halt] ++ (compileFnsAux 2 prog.fns).1, (compileFnsAux 2 prog.fns).2)

def progWfF (prog : FProg) : Bool :=
  prog.fns.length ≤ FN_MAX &&
  prog.consts.length ≤ CONST_MAX &&
  prog.mainIdx < prog.fns.length &&
  (match prog.fns[prog.mainIdx]? with | some mf => mf.arity == 0 | none => false) &&
  prog.fns.all (fun fn => fn.arity ≤ 11 && exprWf prog.fns.length prog.consts.length true fn.body) &&
  (compileFProg prog).1.length < BC_MAX_OPS

private theorem funop_code_lt (op : FUnop) : op.code < 8 := by cases op <;> decide
private theorem fbinop_code_lt (op : FBinop) : op.code < 22 := by cases op <;> decide

mutual
  theorem compileExpr_wf (numFns numConsts basePc : Nat) (e : FExpr)
      (hfn : numFns ≤ FN_MAX) (hconst : numConsts ≤ CONST_MAX)
      (hwf : exprWf numFns numConsts false e = true)
      (hEnd : basePc + (compileExpr basePc e).length < BC_MAX_OPS) :
      (compileExpr basePc e).all VmInstr.wf = true := by
    cases e with
    | lit v =>
      simp only [exprWf, decide_eq_true_eq] at hwf
      simp [compileExpr, VmInstr.wf, hwf]
    | const_ idx =>
      simp only [exprWf, decide_eq_true_eq] at hwf
      simp only [compileExpr, emitConst]
      split
      · simp [VmInstr.wf, *]
      · simp only [List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf, decide_eq_true_eq, Bool.true_and]
        unfold CONST_MAX at hconst; omega
    | var idx =>
      simp only [exprWf, decide_eq_true_eq] at hwf
      simp [compileExpr, VmInstr.wf, hwf]
    | unop op e =>
      simp only [exprWf] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf,
        funop_code_lt op, decide_true]
      exact compileExpr_wf numFns numConsts basePc e hfn hconst hwf (by simp [compileExpr] at hEnd; omega)
    | binop op e1 e2 =>
      simp only [exprWf, Bool.and_eq_true] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf,
        fbinop_code_lt op, decide_true, Bool.and_eq_true]
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      exact ⟨compileExpr_wf numFns numConsts basePc e1 hfn hconst hwf.1 (by omega),
             compileExpr_wf numFns numConsts _ e2 hfn hconst hwf.2 (by omega)⟩
    | ctor tag args =>
      simp only [exprWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      cases args with
      | nil =>
        simp [compileExpr, VmInstr.wf]; omega
      | cons a as =>
        simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
          VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq]
        simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
        exact ⟨compileExprList_wf numFns numConsts basePc (a :: as) hfn hconst hwf.2 (by omega),
               ⟨hwf.1.1, by simp⟩, hwf.1.2⟩
    | field idx e =>
      simp only [exprWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf,
        Bool.and_eq_true, decide_eq_true_eq]
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      exact ⟨compileExpr_wf numFns numConsts basePc e hfn hconst hwf.2 (by omega), hwf.1⟩
    | let_ r b =>
      simp only [exprWf, Bool.and_eq_true] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf,
        Bool.and_eq_true, decide_eq_true_eq]
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      exact ⟨⟨compileExpr_wf numFns numConsts basePc r hfn hconst hwf.1 (by omega),
              compileExpr_wf numFns numConsts _ b hfn hconst hwf.2 (by omega)⟩, by decide⟩
    | ite c t e =>
      simp only [exprWf, Bool.and_eq_true] at hwf
      simp only [compileExpr] at hEnd ⊢
      by_cases hJmp : exprMaxLen e < 2048
      · simp only [hJmp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEnd ⊢
        by_cases hJz : exprMaxLen t + 1 < 2048
        · simp only [hJz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_append, List.length_cons, List.length_nil, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true, VmInstr.wf, decide_eq_true_eq] at hEnd ⊢
          have htL := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1) t
          have heL := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1 + (compileExpr (basePc + (compileExpr basePc c).length + 1) t).length + 1) e
          exact ⟨⟨⟨⟨compileExpr_wf numFns numConsts basePc c hfn hconst hwf.1.1 (by omega), by omega⟩,
            compileExpr_wf numFns numConsts _ t hfn hconst hwf.1.2 (by omega)⟩, by omega⟩,
            compileExpr_wf numFns numConsts _ e hfn hconst hwf.2 (by omega)⟩
        · simp only [hJz, decide_false, Bool.not_false, ↓reduceIte,
            List.length_append, List.length_cons, List.length_nil, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true, Bool.true_and, Bool.and_eq_true, VmInstr.wf, decide_eq_true_eq] at hEnd ⊢
          have heL := compileExpr_len_le (basePc + (compileExpr basePc c).length + 2 + (compileExpr (basePc + (compileExpr basePc c).length + 2) t).length + 1) e
          exact ⟨⟨⟨⟨compileExpr_wf numFns numConsts basePc c hfn hconst hwf.1.1 (by omega),
            by unfold BC_MAX_OPS at hEnd; omega⟩,
            compileExpr_wf numFns numConsts _ t hfn hconst hwf.1.2 (by omega)⟩, by omega⟩,
            compileExpr_wf numFns numConsts _ e hfn hconst hwf.2 (by omega)⟩
      · simp only [hJmp, decide_false, Bool.not_false, ↓reduceIte] at hEnd ⊢
        by_cases hJz : exprMaxLen t + 2 < 2048
        · simp only [hJz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.length_append, List.length_cons, List.length_nil, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true, Bool.true_and, Bool.and_eq_true, VmInstr.wf, decide_eq_true_eq] at hEnd ⊢
          have htL := compileExpr_len_le (basePc + (compileExpr basePc c).length + 1) t
          exact ⟨⟨⟨⟨compileExpr_wf numFns numConsts basePc c hfn hconst hwf.1.1 (by omega), by omega⟩,
            compileExpr_wf numFns numConsts _ t hfn hconst hwf.1.2 (by omega)⟩,
            by unfold BC_MAX_OPS at hEnd; omega⟩,
            compileExpr_wf numFns numConsts _ e hfn hconst hwf.2 (by omega)⟩
        · simp only [hJz, decide_false, Bool.not_false, ↓reduceIte,
            List.length_append, List.length_cons, List.length_nil, List.all_append, List.all_cons, List.all_nil,
            Bool.and_true, Bool.true_and, Bool.and_eq_true, VmInstr.wf, decide_eq_true_eq] at hEnd ⊢
          exact ⟨⟨⟨⟨compileExpr_wf numFns numConsts basePc c hfn hconst hwf.1.1 (by omega),
            by unfold BC_MAX_OPS at hEnd; omega⟩,
            compileExpr_wf numFns numConsts _ t hfn hconst hwf.1.2 (by omega)⟩,
            by unfold BC_MAX_OPS at hEnd; omega⟩,
            compileExpr_wf numFns numConsts _ e hfn hconst hwf.2 (by omega)⟩
    | call fnIdx args =>
      simp only [exprWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq]
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      exact ⟨compileExprList_wf numFns numConsts basePc args hfn hconst hwf.2 (by omega),
             by unfold FN_MAX at hfn; omega⟩
    | tailCall _ _ => simp [exprWf] at hwf
    | mkClo fnIdx caps =>
      simp only [exprWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq]
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      exact ⟨⟨by unfold FN_MAX at hfn; omega,
              compileExprList_wf numFns numConsts (basePc + 1) caps hfn hconst hwf.2 (by omega)⟩,
             hwf.1.2⟩
    | apply fn args =>
      simp only [exprWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [compileExpr, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq]
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      exact ⟨⟨compileExpr_wf numFns numConsts basePc fn hfn hconst hwf.1.2 (by omega),
              compileExprList_wf numFns numConsts _ args hfn hconst hwf.2 (by omega)⟩,
             hwf.1.1⟩
    | arenaWord b =>
      simp only [exprWf] at hwf
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      have hb := compileExpr_wf numFns numConsts (basePc + 1) b hfn hconst hwf (by omega)
      simp [compileExpr, VmInstr.wf, hb]
    | arenaDigest b =>
      simp only [exprWf] at hwf
      simp only [compileExpr, List.length_append, List.length_singleton] at hEnd
      have hb := compileExpr_wf numFns numConsts (basePc + 1) b hfn hconst hwf (by omega)
      simp [compileExpr, VmInstr.wf, hb]

  theorem compileExprList_wf (numFns numConsts basePc : Nat) (es : List FExpr)
      (hfn : numFns ≤ FN_MAX) (hconst : numConsts ≤ CONST_MAX)
      (hwf : exprListWf numFns numConsts es = true)
      (hEnd : basePc + (compileExprList basePc es).length < BC_MAX_OPS) :
      (compileExprList basePc es).all VmInstr.wf = true := by
    cases es with
    | nil => rfl
    | cons e tl =>
      simp only [exprListWf, Bool.and_eq_true] at hwf
      simp only [compileExprList, List.all_append, Bool.and_eq_true]
      simp only [compileExprList, List.length_append] at hEnd
      exact ⟨compileExpr_wf numFns numConsts basePc e hfn hconst hwf.1 (by omega),
             compileExprList_wf numFns numConsts _ tl hfn hconst hwf.2 (by omega)⟩
end

theorem compileTail_wf (numFns numConsts basePc : Nat) (e : FExpr)
    (hfn : numFns ≤ FN_MAX) (hconst : numConsts ≤ CONST_MAX)
    (hwf : exprWf numFns numConsts true e = true)
    (hEnd : basePc + (compileTail basePc e).length < BC_MAX_OPS) :
    (compileTail basePc e).all VmInstr.wf = true := by
  cases e with
  | let_ r b =>
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileTail, List.all_append, Bool.and_eq_true]
    simp only [compileTail, List.length_append] at hEnd
    exact ⟨compileExpr_wf numFns numConsts basePc r hfn hconst hwf.1 (by omega),
           compileTail_wf numFns numConsts _ b hfn hconst hwf.2 (by omega)⟩
  | ite c t e =>
    simp only [exprWf, Bool.and_eq_true] at hwf
    simp only [compileTail] at hEnd ⊢
    by_cases hJz : tailMaxLen t < 2048
    · simp only [hJz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_cons, List.length_nil, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, VmInstr.wf, decide_eq_true_eq] at hEnd ⊢
      have htL := compileTail_len_le (basePc + (compileExpr basePc c).length + 1) t
      exact ⟨⟨⟨compileExpr_wf numFns numConsts basePc c hfn hconst hwf.1.1 (by omega), by omega⟩,
        compileTail_wf numFns numConsts _ t hfn hconst hwf.1.2 (by omega)⟩,
        compileTail_wf numFns numConsts _ e hfn hconst hwf.2 (by omega)⟩
    · simp only [hJz, decide_false, Bool.not_false, ↓reduceIte,
        List.length_append, List.length_cons, List.length_nil, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true, Bool.true_and, Bool.and_eq_true, VmInstr.wf, decide_eq_true_eq] at hEnd ⊢
      exact ⟨⟨⟨compileExpr_wf numFns numConsts basePc c hfn hconst hwf.1.1 (by omega),
        by unfold BC_MAX_OPS at hEnd; omega⟩,
        compileTail_wf numFns numConsts _ t hfn hconst hwf.1.2 (by omega)⟩,
        compileTail_wf numFns numConsts _ e hfn hconst hwf.2 (by omega)⟩
  | tailCall fnIdx args =>
    simp only [exprWf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact ⟨compileExprList_wf numFns numConsts basePc args hfn hconst hwf.2 (by omega),
           by unfold FN_MAX at hfn; omega⟩
  | lit v =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.lit v) hfn hconst hwf (by omega)
  | const_ i =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.const_ i) hfn hconst hwf (by omega)
  | var i =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.var i) hfn hconst hwf (by omega)
  | unop op a =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.unop op a) hfn hconst hwf (by omega)
  | binop op a b =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.binop op a b) hfn hconst hwf (by omega)
  | ctor tag args =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.ctor tag args) hfn hconst hwf (by omega)
  | field i a =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.field i a) hfn hconst hwf (by omega)
  | call f args =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.call f args) hfn hconst hwf (by omega)
  | mkClo f caps =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.mkClo f caps) hfn hconst hwf (by omega)
  | apply f args =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.apply f args) hfn hconst hwf (by omega)
  | arenaWord b =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.arenaWord b) hfn hconst hwf (by omega)
  | arenaDigest b =>
    simp only [compileTail, List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf]
    simp only [compileTail, List.length_append, List.length_singleton] at hEnd
    exact compileExpr_wf numFns numConsts basePc (.arenaDigest b) hfn hconst hwf (by omega)

/-- Subarray predicate asserting bytecode `seg` sits at `code[pc .. pc + seg.length)`. -/
def CodeAt (code : List VmInstr) (pc : Nat) (seg : List VmInstr) : Prop :=
  ∃ h : pc + seg.length ≤ code.length,
    ∀ i (hi : i < seg.length), code[pc + i]'(by omega) = seg[i]'hi

theorem CodeAt.append_left {code pc a b} (h : CodeAt code pc (a ++ b)) : CodeAt code pc a :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have := h.2 i (by simp; omega)
    simpa [List.getElem_append_left hi] using this⟩

theorem CodeAt.append_right {code pc a b} (h : CodeAt code pc (a ++ b)) :
    CodeAt code (pc + a.length) b :=
  ⟨by have := h.1; simp at this; omega, fun i hi => by
    have := h.2 (a.length + i) (by simp; omega)
    simpa [Nat.add_assoc, List.getElem_append_right (Nat.le_add_right a.length i), Nat.add_sub_cancel_left] using this⟩

theorem CodeAt.get0 {code pc x} (h : CodeAt code pc [x]) :
    ∃ hlt : pc < code.length, code[pc]'hlt = x :=
  ⟨by have := h.1; simp at this; omega, by simpa using h.2 0 (by simp)⟩

theorem CodeAt.get2 {code pc x y} (h : CodeAt code pc [x, y]) :
    ∃ (h0 : pc < code.length) (h1 : pc + 1 < code.length),
      code[pc]'h0 = x ∧ code[pc + 1]'h1 = y :=
  ⟨by have := h.1; simp at this; omega, by have := h.1; simp at this; omega,
   by simpa using h.2 0 (by simp), by simpa using h.2 1 (by simp)⟩

theorem CodeAt.self (code : List VmInstr) : CodeAt code 0 code :=
  ⟨by omega, fun i hi => by simp⟩

/-- Program layout specification for `compileFProg`. -/
structure CompiledProgSpec (prog : FProg) (code : List VmInstr) (fnTable : List Word) : Prop where
  code_len_lt : code.length < BC_MAX_OPS
  code_wf     : code.all VmInstr.wf = true
  fn_len      : fnTable.length = prog.fns.length
  fn_len_le   : fnTable.length ≤ FN_MAX
  const_le    : prog.consts.length ≤ CONST_MAX
  boot_at     : CodeAt code 0 [.call prog.mainIdx, .halt]
  fn_at       : ∀ i (hi : i < prog.fns.length),
    ∃ entryPc,
      entryPc < 65536 ∧
      (prog.fns[i]'hi).arity ≤ 11 ∧
      fnTable[i]'(by rw [fn_len]; exact hi) = packFnEntry entryPc (prog.fns[i]'hi).arity ∧
      CodeAt code entryPc (compileTail entryPc (prog.fns[i]'hi).body)

private theorem compileFnsAux_spec (numFns numConsts curPc : Nat) (fns : List FFn)
    (hfn : numFns ≤ FN_MAX) (hconst : numConsts ≤ CONST_MAX)
    (hall : fns.all (fun fn => fn.arity ≤ 11 && exprWf numFns numConsts true fn.body) = true)
    (hEnd : curPc + (compileFnsAux curPc fns).1.length < BC_MAX_OPS)
    (code : List VmInstr) (hAt : CodeAt code curPc (compileFnsAux curPc fns).1) :
    (compileFnsAux curPc fns).1.all VmInstr.wf = true ∧
    ∃ hlen : (compileFnsAux curPc fns).2.length = fns.length,
    ∀ i (hi : i < fns.length),
      ∃ entryPc,
        entryPc < 65536 ∧
        (fns[i]'hi).arity ≤ 11 ∧
        (compileFnsAux curPc fns).2[i]'(by rw [hlen]; exact hi) = packFnEntry entryPc (fns[i]'hi).arity ∧
        CodeAt code entryPc (compileTail entryPc (fns[i]'hi).body) := by
  induction fns generalizing curPc with
  | nil =>
    exact ⟨rfl, rfl, fun _ hi => by simp at hi⟩
  | cons fn rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [compileFnsAux] at hEnd hAt ⊢
    simp only [List.length_append] at hEnd
    have hBodyAt := hAt.append_left
    have hRestAt := hAt.append_right
    have hBodyWf := compileTail_wf numFns numConsts curPc fn.body hfn hconst hall.1.2 (by omega)
    obtain ⟨hRestWf, hRestLen, hRestAtAll⟩ := ih (curPc + (compileTail curPc fn.body).length) hall.2 (by omega) hRestAt
    refine ⟨by simp [hBodyWf, hRestWf], by simp [hRestLen], ?_⟩
    intro i hi
    cases i with
    | zero =>
      exact ⟨curPc, by unfold BC_MAX_OPS at hEnd; omega, hall.1.1, rfl, hBodyAt⟩
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      exact hRestAtAll j hj

theorem compileFProg_spec (prog : FProg) (hwf : progWfF prog = true) :
    CompiledProgSpec prog (compileFProg prog).1 (compileFProg prog).2 := by
  simp only [progWfF, Bool.and_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨hFnLe, hConstLe⟩, hMainLt⟩, _⟩, hAll⟩, hCodeLt⟩
  unfold compileFProg at hCodeLt ⊢
  simp only [List.length_append, List.length_cons, List.length_nil] at hCodeLt
  have hSelf := CodeAt.self ([.call prog.mainIdx, .halt] ++ (compileFnsAux 2 prog.fns).1)
  have hBoot := hSelf.append_left
  have hFnsAt : CodeAt ([.call prog.mainIdx, .halt] ++ (compileFnsAux 2 prog.fns).1) 2 (compileFnsAux 2 prog.fns).1 := by
    simpa using hSelf.append_right
  obtain ⟨hFnsWf, hTblLen, hFnAll⟩ :=
    compileFnsAux_spec prog.fns.length prog.consts.length 2 prog.fns hFnLe hConstLe hAll (by omega) _ hFnsAt
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; exact hCodeLt, ?_, hTblLen, by dsimp only; omega, hConstLe, hBoot, hFnAll⟩
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, VmInstr.wf, decide_eq_true_eq,
    Bool.true_and, hFnsWf]
  unfold FN_MAX at hFnLe; omega

/-! ## Section 3: Resource-Bounded Big-Step Semantics (`EvalE`, `EvalT`, `EvalArgs`) -/

structure RCost where
  steps    : Nat
  netAlloc : Nat
  peakHp   : Nat
  peakSp   : Nat
  peakCsp  : Nat

mutual
  /-- Exact resource-bounded non-tail evaluation (`peakSp` measured above current `sp`). -/
  inductive EvalE (wire : List UInt8) (prog : FProg) :
      List (Option FVal) → FExpr → FVal → RCost → Prop where
    | lit (frame : List (Option FVal)) (v : Nat) (hv : v < 2048) :
        EvalE wire prog frame (.lit v) (.word (BitVec.ofNat 64 v)) ⟨1, 0, 0, 1, 0⟩
    | const_ (frame : List (Option FVal)) (idx : Nat) (hi : idx < prog.consts.length) :
        EvalE wire prog frame (.const_ idx) (.word (prog.consts[idx]'hi)) ⟨1, 0, 0, 1, 0⟩
    | var (frame : List (Option FVal)) (idx : Nat) (v : FVal)
        (hidx : idx < 2048) (hget : frame[idx]? = some (some v)) :
        EvalE wire prog frame (.var idx) v ⟨1, 0, 0, 1, 0⟩
    | unop_word (frame : List (Option FVal)) (op : FUnop) (e : FExpr) (w : Word) (c : RCost)
        (hne : op ≠ .tag) (he : EvalE wire prog frame e (.word w) c) :
        EvalE wire prog frame (.unop op e) (.word (evalUnopWord wire .zero op.code w))
          ⟨c.steps + 1, c.netAlloc, c.peakHp, max c.peakSp 1, c.peakCsp⟩
    | unop_tag (frame : List (Option FVal)) (e : FExpr) (tag : Nat) (fs : List FVal) (c : RCost)
        (he : EvalE wire prog frame e (.ctor tag fs) c) :
        EvalE wire prog frame (.unop .tag e) (.word (BitVec.ofNat 64 tag))
          ⟨c.steps + 1, c.netAlloc, c.peakHp, max c.peakSp 1, c.peakCsp⟩
    | binop (frame : List (Option FVal)) (op : FBinop) (e1 e2 : FExpr) (a b : Word) (c1 c2 : RCost)
        (h1 : EvalE wire prog frame e1 (.word a) c1)
        (h2 : EvalE wire prog (frame ++ [none]) e2 (.word b) c2) :
        EvalE wire prog frame (.binop op e1 e2) (.word (evalBinopWord op.code a b))
          ⟨c1.steps + c2.steps + 1, c1.netAlloc + c2.netAlloc,
           max c1.peakHp (c1.netAlloc + c2.peakHp),
           max c1.peakSp (max (1 + c2.peakSp) 2),
           max c1.peakCsp c2.peakCsp⟩
    | ctor0 (frame : List (Option FVal)) (tag : Nat) (htag : tag < 128) :
        EvalE wire prog frame (.ctor tag []) (.ctor tag []) ⟨1, 0, 0, 1, 0⟩
    | ctorN (frame : List (Option FVal)) (tag : Nat) (args : List FExpr) (vs : List FVal) (c : RCost)
        (htag : tag < 128) (hge1 : 1 ≤ args.length) (hle11 : args.length ≤ 11)
        (ha : EvalArgs wire prog frame args vs c) :
        EvalE wire prog frame (.ctor tag args) (.ctor tag vs)
          ⟨c.steps + 1, c.netAlloc + args.length + 1,
           max c.peakHp (c.netAlloc + args.length + 1),
           max c.peakSp args.length, c.peakCsp⟩
    | field (frame : List (Option FVal)) (idx : Nat) (e : FExpr) (tag : Nat) (fs : List FVal) (c : RCost)
        (hidx : idx < 16) (hi : idx < fs.length)
        (he : EvalE wire prog frame e (.ctor tag fs) c) :
        EvalE wire prog frame (.field idx e) (fs[idx]'hi)
          ⟨c.steps + 1, c.netAlloc, c.peakHp, max c.peakSp 1, c.peakCsp⟩
    | let_ (frame : List (Option FVal)) (rhs body : FExpr) (v res : FVal) (c1 c2 : RCost)
        (h1 : EvalE wire prog frame rhs v c1)
        (h2 : EvalE wire prog (frame ++ [some v]) body res c2) :
        EvalE wire prog frame (.let_ rhs body) res
          ⟨c1.steps + c2.steps + 1, c1.netAlloc + c2.netAlloc,
           max c1.peakHp (c1.netAlloc + c2.peakHp),
           max c1.peakSp (max (1 + c2.peakSp) 2),
           max c1.peakCsp c2.peakCsp⟩
    | ite_true (frame : List (Option FVal)) (cond thn els : FExpr) (w : Word) (res : FVal) (cc ct : RCost)
        (hc : EvalE wire prog frame cond (.word w) cc) (hw : w ≠ 0#64)
        (ht : EvalE wire prog frame thn res ct) :
        EvalE wire prog frame (.ite cond thn els) res
          ⟨cc.steps + 1 + ct.steps + 1, cc.netAlloc + ct.netAlloc,
           max cc.peakHp (cc.netAlloc + ct.peakHp),
           max (max cc.peakSp 1) ct.peakSp,
           max cc.peakCsp ct.peakCsp⟩
    | ite_false (frame : List (Option FVal)) (cond thn els : FExpr) (res : FVal) (cc ce : RCost)
        (hc : EvalE wire prog frame cond (.word 0#64) cc)
        (he : EvalE wire prog frame els res ce) :
        EvalE wire prog frame (.ite cond thn els) res
          ⟨cc.steps + 1 + ce.steps, cc.netAlloc + ce.netAlloc,
           max cc.peakHp (cc.netAlloc + ce.peakHp),
           max (max cc.peakSp 1) ce.peakSp,
           max cc.peakCsp ce.peakCsp⟩
    | call (frame : List (Option FVal)) (fnIdx : Nat) (args : List FExpr)
        (vs : List FVal) (res : FVal) (ca cb : RCost)
        (hf : fnIdx < prog.fns.length) (har : args.length = (prog.fns[fnIdx]'hf).arity)
        (ha : EvalArgs wire prog frame args vs ca)
        (hb : EvalT wire prog (vs.map some) (prog.fns[fnIdx]'hf).body res cb) :
        EvalE wire prog frame (.call fnIdx args) res
          ⟨ca.steps + 1 + cb.steps, ca.netAlloc + cb.netAlloc,
           max ca.peakHp (ca.netAlloc + cb.peakHp),
           max (max ca.peakSp args.length) cb.peakSp,
           max ca.peakCsp (1 + cb.peakCsp)⟩
    | mkClo (frame : List (Option FVal)) (fnIdx : Nat) (caps : List FExpr)
        (capVals : List FVal) (cc : RCost)
        (hf : fnIdx < prog.fns.length) (hcap : caps.length ≤ 4)
        (hc : EvalArgs wire prog (frame ++ [none]) caps capVals cc) :
        EvalE wire prog frame (.mkClo fnIdx caps) (.clo fnIdx capVals)
          ⟨1 + cc.steps + 1, cc.netAlloc + caps.length + 2,
           max cc.peakHp (cc.netAlloc + caps.length + 2),
           max 1 (max (1 + cc.peakSp) (1 + caps.length)), cc.peakCsp⟩
    | apply (frame : List (Option FVal)) (fn : FExpr) (args : List FExpr)
        (fnIdx : Nat) (caps argVals : List FVal) (res : FVal) (cf ca cb : RCost)
        (hge1 : 1 ≤ args.length) (hle2 : args.length ≤ 2)
        (hfnE : EvalE wire prog frame fn (.clo fnIdx caps) cf)
        (hargs : EvalArgs wire prog (frame ++ [none]) args argVals ca)
        (hf : fnIdx < prog.fns.length) (hcap : caps.length ≤ 4)
        (har : caps.length + args.length = (prog.fns[fnIdx]'hf).arity)
        (hb : EvalT wire prog ((caps ++ argVals).map some) (prog.fns[fnIdx]'hf).body res cb) :
        EvalE wire prog frame (.apply fn args) res
          ⟨cf.steps + ca.steps + 1 + cb.steps, cf.netAlloc + ca.netAlloc + cb.netAlloc,
           max cf.peakHp (max (cf.netAlloc + ca.peakHp) (cf.netAlloc + ca.netAlloc + cb.peakHp)),
           max cf.peakSp (max (1 + ca.peakSp) (max (1 + args.length) (max (caps.length + args.length) cb.peakSp))),
           max cf.peakCsp (max ca.peakCsp (1 + cb.peakCsp))⟩
    | arenaWord (frame : List (Option FVal)) (body : FExpr) (w : Word) (cb : RCost)
        (hb : EvalE wire prog (frame ++ [none]) body (.word w) cb) :
        EvalE wire prog frame (.arenaWord body) (.word w)
          ⟨1 + cb.steps + 1, 0, cb.peakHp, max 2 (1 + cb.peakSp), cb.peakCsp⟩
    | arenaDigest (frame : List (Option FVal)) (body : FExpr) (w0 w1 w2 w3 : Word) (cb : RCost)
        (hb : EvalE wire prog (frame ++ [none]) body (fDigest w0 w1 w2 w3) cb) :
        EvalE wire prog frame (.arenaDigest body) (fDigest w0 w1 w2 w3)
          ⟨1 + cb.steps + 1, 9, max cb.peakHp 9, max 2 (1 + cb.peakSp), cb.peakCsp⟩

  /-- Exact resource-bounded tail evaluation (`peakSp` measured above frame base `fp`, O(1) across tail calls). -/
  inductive EvalT (wire : List UInt8) (prog : FProg) :
      List (Option FVal) → FExpr → FVal → RCost → Prop where
    | ret (frame : List (Option FVal)) (e : FExpr) (v : FVal) (ce : RCost)
        (hnot : isTailCtrl e = false)
        (he : EvalE wire prog frame e v ce) :
        EvalT wire prog frame e v
          ⟨ce.steps + 1, ce.netAlloc, ce.peakHp, max 1 (frame.length + ce.peakSp), ce.peakCsp⟩
    | let_ (frame : List (Option FVal)) (rhs body : FExpr) (v res : FVal) (c1 c2 : RCost)
        (h1 : EvalE wire prog frame rhs v c1)
        (h2 : EvalT wire prog (frame ++ [some v]) body res c2) :
        EvalT wire prog frame (.let_ rhs body) res
          ⟨c1.steps + c2.steps, c1.netAlloc + c2.netAlloc,
           max c1.peakHp (c1.netAlloc + c2.peakHp),
           max (frame.length + c1.peakSp) c2.peakSp,
           max c1.peakCsp c2.peakCsp⟩
    | ite_true (frame : List (Option FVal)) (cond thn els : FExpr) (w : Word) (res : FVal) (cc ct : RCost)
        (hc : EvalE wire prog frame cond (.word w) cc) (hw : w ≠ 0#64)
        (ht : EvalT wire prog frame thn res ct) :
        EvalT wire prog frame (.ite cond thn els) res
          ⟨cc.steps + 1 + ct.steps, cc.netAlloc + ct.netAlloc,
           max cc.peakHp (cc.netAlloc + ct.peakHp),
           max (frame.length + max cc.peakSp 1) ct.peakSp,
           max cc.peakCsp ct.peakCsp⟩
    | ite_false (frame : List (Option FVal)) (cond thn els : FExpr) (res : FVal) (cc ce : RCost)
        (hc : EvalE wire prog frame cond (.word 0#64) cc)
        (he : EvalT wire prog frame els res ce) :
        EvalT wire prog frame (.ite cond thn els) res
          ⟨cc.steps + 1 + ce.steps, cc.netAlloc + ce.netAlloc,
           max cc.peakHp (cc.netAlloc + ce.peakHp),
           max (frame.length + max cc.peakSp 1) ce.peakSp,
           max cc.peakCsp ce.peakCsp⟩
    | tailCall (frame : List (Option FVal)) (fnIdx : Nat) (args : List FExpr)
        (vs : List FVal) (res : FVal) (ca cb : RCost)
        (hf : fnIdx < prog.fns.length) (har : args.length = (prog.fns[fnIdx]'hf).arity)
        (ha : EvalArgs wire prog frame args vs ca)
        (hb : EvalT wire prog (vs.map some) (prog.fns[fnIdx]'hf).body res cb) :
        EvalT wire prog frame (.tailCall fnIdx args) res
          ⟨ca.steps + 1 + cb.steps, ca.netAlloc + cb.netAlloc,
           max ca.peakHp (ca.netAlloc + cb.peakHp),
           max (frame.length + max ca.peakSp args.length) cb.peakSp,
           max ca.peakCsp cb.peakCsp⟩

  /-- Left-to-right argument list evaluation (`peakSp` measured above current `sp`). -/
  inductive EvalArgs (wire : List UInt8) (prog : FProg) :
      List (Option FVal) → List FExpr → List FVal → RCost → Prop where
    | nil (frame : List (Option FVal)) :
        EvalArgs wire prog frame [] [] ⟨0, 0, 0, 0, 0⟩
    | cons (frame : List (Option FVal)) (e : FExpr) (es : List FExpr)
        (v : FVal) (vs : List FVal) (c1 c2 : RCost)
        (h1 : EvalE wire prog frame e v c1)
        (h2 : EvalArgs wire prog (frame ++ [none]) es vs c2) :
        EvalArgs wire prog frame (e :: es) (v :: vs)
          ⟨c1.steps + c2.steps, c1.netAlloc + c2.netAlloc,
           max c1.peakHp (c1.netAlloc + c2.peakHp),
           max c1.peakSp (1 + c2.peakSp),
           max c1.peakCsp c2.peakCsp⟩
end

mutual
  theorem EvalE.netAlloc_le_peakHp {wire prog frame e v c} (h : EvalE wire prog frame e v c) :
      c.netAlloc ≤ c.peakHp :=
    match h with
    | .lit _ _ _ | .const_ _ _ _ | .var _ _ _ _ _ | .ctor0 _ _ _ => Nat.le_refl _
    | .unop_word _ _ _ _ _ _ he | .unop_tag _ _ _ _ _ he | .field _ _ _ _ _ _ _ _ he =>
      by dsimp only; exact EvalE.netAlloc_le_peakHp he
    | .binop _ _ _ _ _ _ _ _ _ h2 | .let_ _ _ _ _ _ _ _ _ h2 =>
      by have := EvalE.netAlloc_le_peakHp h2; dsimp only; omega
    | .ctorN _ _ _ _ _ _ _ _ _ => by dsimp only; omega
    | .ite_true _ _ _ _ _ _ _ _ _ _ ht =>
      by have := EvalE.netAlloc_le_peakHp ht; dsimp only; omega
    | .ite_false _ _ _ _ _ _ _ _ he =>
      by have := EvalE.netAlloc_le_peakHp he; dsimp only; omega
    | .call _ _ _ _ _ _ _ _ _ _ hb =>
      by have := EvalT.netAlloc_le_peakHp hb; dsimp only; omega
    | .mkClo _ _ _ _ _ _ _ _ => by dsimp only; omega
    | .apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      by have := EvalT.netAlloc_le_peakHp hb; dsimp only; omega
    | .arenaWord _ _ _ _ _ => Nat.zero_le _
    | .arenaDigest _ _ _ _ _ _ _ _ => Nat.le_max_right _ _

  theorem EvalT.netAlloc_le_peakHp {wire prog frame e v c} (h : EvalT wire prog frame e v c) :
      c.netAlloc ≤ c.peakHp :=
    match h with
    | .ret _ _ _ _ _ he => by dsimp only; exact EvalE.netAlloc_le_peakHp he
    | .let_ _ _ _ _ _ _ _ _ h2 =>
      by have := EvalT.netAlloc_le_peakHp h2; dsimp only; omega
    | .ite_true _ _ _ _ _ _ _ _ _ _ ht =>
      by have := EvalT.netAlloc_le_peakHp ht; dsimp only; omega
    | .ite_false _ _ _ _ _ _ _ _ he =>
      by have := EvalT.netAlloc_le_peakHp he; dsimp only; omega
    | .tailCall _ _ _ _ _ _ _ _ _ _ hb =>
      by have := EvalT.netAlloc_le_peakHp hb; dsimp only; omega

  theorem EvalArgs.netAlloc_le_peakHp {wire prog frame es vs c} (h : EvalArgs wire prog frame es vs c) :
      c.netAlloc ≤ c.peakHp :=
    match h with
    | .nil _ => Nat.le_refl _
    | .cons _ _ _ _ _ _ _ _ h2 =>
      by have := EvalArgs.netAlloc_le_peakHp h2; dsimp only; omega
end

mutual
  theorem EvalE.peakSp_pos {wire prog frame e v c} (h : EvalE wire prog frame e v c) : 1 ≤ c.peakSp :=
    match h with
    | .lit _ _ _ | .const_ _ _ _ | .var _ _ _ _ _ | .ctor0 _ _ _ => Nat.le_refl 1
    | .unop_word _ _ _ _ _ _ _ | .unop_tag _ _ _ _ _ _ | .field _ _ _ _ _ _ _ _ _ => Nat.le_max_right _ _
    | .binop _ _ _ _ _ _ _ _ _ _ | .let_ _ _ _ _ _ _ _ _ _ => by dsimp only; omega
    | .ctorN _ _ _ _ _ _ hge1 _ _ => by dsimp only; omega
    | .ite_true _ _ _ _ _ _ _ _ _ _ _ | .ite_false _ _ _ _ _ _ _ _ _ => by dsimp only; omega
    | .call _ _ _ _ _ _ _ _ _ _ hb => by have := EvalT.peakSp_pos hb; dsimp only; omega
    | .mkClo _ _ _ _ _ _ _ _ => Nat.le_max_left _ _
    | .apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb => by have := EvalT.peakSp_pos hb; dsimp only; omega
    | .arenaWord _ _ _ _ _ | .arenaDigest _ _ _ _ _ _ _ _ => by dsimp only; omega

  theorem EvalT.peakSp_pos {wire prog frame e v c} (h : EvalT wire prog frame e v c) : 1 ≤ c.peakSp :=
    match h with
    | .ret _ _ _ _ _ _ => Nat.le_max_left _ _
    | .let_ _ _ _ _ _ _ _ _ h2 => Nat.le_trans (EvalT.peakSp_pos h2) (Nat.le_max_right _ _)
    | .ite_true _ _ _ _ _ _ _ _ _ _ ht => Nat.le_trans (EvalT.peakSp_pos ht) (Nat.le_max_right _ _)
    | .ite_false _ _ _ _ _ _ _ _ he => Nat.le_trans (EvalT.peakSp_pos he) (Nat.le_max_right _ _)
    | .tailCall _ _ _ _ _ _ _ _ _ _ hb => Nat.le_trans (EvalT.peakSp_pos hb) (Nat.le_max_right _ _)

  theorem EvalArgs.length_eq {wire prog frame es vs c} (h : EvalArgs wire prog frame es vs c) : vs.length = es.length :=
    match h with
    | .nil _ => rfl
    | .cons _ _ _ _ _ _ _ _ h2 => by simp [EvalArgs.length_eq h2]
end

/-! ## Section 4: Mutual Compiler Soundness (`compileExpr_sound`, `compileTail_sound`, `compileArgs_sound`) -/

/-- Helper to combine two consecutive `VmStepSafe` run segments. -/
private theorem safe_append {wire code fnTable consts st a b}
    (ha : ∀ k < a, VmStepSafe code fnTable consts (vmRun wire code fnTable consts k st))
    (hb : ∀ k < b, VmStepSafe code fnTable consts (vmRun wire code fnTable consts k (vmRun wire code fnTable consts a st))) :
    ∀ k < a + b, VmStepSafe code fnTable consts (vmRun wire code fnTable consts k st) := by
  intro k hk
  by_cases hlt : k < a
  · exact ha k hlt
  · have hge : a ≤ k := Nat.le_of_not_lt hlt
    have hEq : k = a + (k - a) := (Nat.add_sub_of_le hge).symm
    rw [hEq, vmRun_add]
    exact hb (k - a) (by omega)

/-- Helper for a single safe VM step at `k = 0`. -/
private theorem safe_one {wire code fnTable consts st}
    (h : VmStepSafe code fnTable consts st) :
    ∀ k < 1, VmStepSafe code fnTable consts (vmRun wire code fnTable consts k st) := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0; exact h

/-- Single-step reduction of `vmStepSpec` when `st.running = true` and `code[st.pc] = inst`. -/
private theorem vmStepSpec_of_inst (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st : VmState) (inst : VmInstr) (hrun : st.running = true)
    (hpc : st.pc < code.length) (hAt : code[st.pc]'hpc = inst) :
    vmStepSpec wire code fnTable consts st =
      let hw := inst.encode
      let op := hw / 2048
      let arg := hw % 2048
      match op with
      | 0 => { st with sp := st.sp - 1, running := false, retVal := memRead64 st.mem (spAddr (st.sp - 1)) }
      | 1 => { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (BitVec.ofNat 64 arg) }
      | 2 => { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (consts[arg]?.getD 0#64) }
      | 3 =>
        let idx := (code[st.pc + 1]?.getD (.raw 0)).encode
        { st with pc := st.pc + 2, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (consts[idx]?.getD 0#64) }
      | 4 => { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (memRead64 st.mem (spAddr (st.fp + arg))) }
      | 5 => { st with pc := st.pc + 1, sp := st.sp - arg, mem := memWrite64 st.mem (spAddr (st.sp - arg - 1)) (memRead64 st.mem (spAddr (st.sp - 1))) }
      | 6 => { st with pc := st.pc + 1, sp := st.sp - arg }
      | 7 => { st with pc := st.pc + 1, mem := memWrite64 st.mem (spAddr (st.sp - 1)) (evalUnopWord wire st.mem arg (memRead64 st.mem (spAddr (st.sp - 1)))) }
      | 8 => { st with pc := st.pc + 1, sp := st.sp - 1, mem := memWrite64 st.mem (spAddr (st.sp - 2)) (evalBinopWord arg (memRead64 st.mem (spAddr (st.sp - 2))) (memRead64 st.mem (spAddr (st.sp - 1)))) }
      | 9 => { st with pc := st.pc + 1 + arg }
      | 10 =>
        let v := memRead64 st.mem (spAddr (st.sp - 1))
        { st with pc := if v == 0#64 then st.pc + 1 + arg else st.pc + 1, sp := st.sp - 1 }
      | 11 => { st with pc := (code[st.pc + 1]?.getD (.raw 0)).encode }
      | 12 =>
        let v := memRead64 st.mem (spAddr (st.sp - 1))
        { st with pc := if v == 0#64 then (code[st.pc + 1]?.getD (.raw 0)).encode else st.pc + 2, sp := st.sp - 1 }
      | 13 =>
        let tag := arg / 16
        let k := arg % 16
        let base := st.sp - k
        let m1 := memWrite64 st.mem (hpAddr st.hp) (BitVec.ofNat 64 tag)
        let m2 := copyWordsSpec m1 (HEAP_BASE + 8 * (st.hp + 1)) (SP_BASE + 8 * base) k
        let m3 := memWrite64 m2 (spAddr base) (hpAddr st.hp)
        { st with pc := st.pc + 1, sp := base + 1, hp := st.hp + k + 1, mem := m3 }
      | 14 =>
        let p := memRead64 st.mem (spAddr (st.sp - 1))
        { st with pc := st.pc + 1, mem := memWrite64 st.mem (spAddr (st.sp - 1)) (memRead64 st.mem (p + BitVec.ofNat 64 (8 * (arg + 1)))) }
      | 15 =>
        let ent := fnTable[arg]?.getD 0#64
        let m1 := memWrite64 st.mem (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
        let m2 := memWrite64 m1 (cspAddr st.csp + 8#64) (spAddr st.fp)
        { st with pc := fnEntryPc ent, fp := st.sp - fnEntryArity ent, csp := st.csp + 1, mem := m2 }
      | 16 =>
        let m1 := memWrite64 st.mem (spAddr st.fp) (memRead64 st.mem (spAddr (st.sp - 1)))
        let savedPc := (memRead64 m1 (cspAddr (st.csp - 1))).toNat
        let savedFpByte := (memRead64 m1 (cspAddr (st.csp - 1) + 8#64)).toNat
        { st with pc := savedPc, sp := st.fp + 1, fp := (savedFpByte - SP_BASE) / 8, csp := st.csp - 1, mem := m1 }
      | 17 =>
        let ent := fnTable[arg]?.getD 0#64
        let arity := fnEntryArity ent
        let m1 := copyWordsSpec st.mem (SP_BASE + 8 * st.fp) (SP_BASE + 8 * (st.sp - arity)) arity
        { st with pc := fnEntryPc ent, sp := st.fp + arity, mem := m1 }
      | 18 =>
        let k := arg
        let base := st.sp - (k + 1)
        let m1 := memWrite64 st.mem (hpAddr st.hp) (memRead64 st.mem (spAddr base))
        let m2 := memWrite64 m1 (hpAddr (st.hp + 1)) (BitVec.ofNat 64 k)
        let m3 := copyWordsSpec m2 (HEAP_BASE + 8 * (st.hp + 2)) (SP_BASE + 8 * (base + 1)) k
        let m4 := memWrite64 m3 (spAddr base) (hpAddr st.hp)
        { st with pc := st.pc + 1, sp := base + 1, hp := st.hp + k + 2, mem := m4 }
      | 19 =>
        let argc := arg
        let newFp := st.sp - (argc + 1)
        let clo := memRead64 st.mem (spAddr newFp)
        let a0 := memRead64 st.mem (spAddr (newFp + 1))
        let a1 := memRead64 st.mem (spAddr (newFp + 2))
        let fnIdx := (memRead64 st.mem clo).toNat
        let capCnt := (memRead64 st.mem (clo + 8#64)).toNat
        let ent := fnTable[fnIdx]?.getD 0#64
        let m1 := memWrite64 st.mem (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
        let m2 := memWrite64 m1 (cspAddr st.csp + 8#64) (spAddr st.fp)
        let m3 := copyWordsSpec m2 (SP_BASE + 8 * newFp) (clo.toNat + 16) capCnt
        let m4 := memWrite64 m3 (spAddr (newFp + capCnt)) a0
        let m5 := if argc == 2 then memWrite64 m4 (spAddr (newFp + capCnt + 1)) a1 else m4
        { st with pc := fnEntryPc ent, sp := newFp + capCnt + argc, fp := newFp, csp := st.csp + 1, mem := m5 }
      | 20 => { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (hpAddr st.hp) }
      | _ =>
        let val := memRead64 st.mem (spAddr (st.sp - 1))
        let savedHp := ((memRead64 st.mem (spAddr (st.sp - 2))).toNat - HEAP_BASE) / 8
        if arg == 0 then
          { st with pc := st.pc + 1, sp := st.sp - 1, hp := savedHp, mem := memWrite64 st.mem (spAddr (st.sp - 2)) val }
        else
          let w0 := memRead64 st.mem (val + 8#64)
          let p1 := memRead64 st.mem (val + 16#64)
          let w1 := memRead64 st.mem (p1 + 8#64)
          let p2 := memRead64 st.mem (p1 + 16#64)
          let w2 := memRead64 st.mem (p2 + 8#64)
          let w3 := memRead64 st.mem (p2 + 16#64)
          let m1 := memWrite64 st.mem (hpAddr savedHp) 0#64
          let m2 := memWrite64 m1 (hpAddr (savedHp + 1)) w2
          let m3 := memWrite64 m2 (hpAddr (savedHp + 2)) w3
          let m4 := memWrite64 m3 (hpAddr (savedHp + 3)) 0#64
          let m5 := memWrite64 m4 (hpAddr (savedHp + 4)) w1
          let m6 := memWrite64 m5 (hpAddr (savedHp + 5)) (hpAddr savedHp)
          let m7 := memWrite64 m6 (hpAddr (savedHp + 6)) 0#64
          let m8 := memWrite64 m7 (hpAddr (savedHp + 7)) w0
          let m9 := memWrite64 m8 (hpAddr (savedHp + 8)) (hpAddr (savedHp + 3))
          let m10 := memWrite64 m9 (spAddr (st.sp - 2)) (hpAddr (savedHp + 6))
          { st with pc := st.pc + 1, sp := st.sp - 1, hp := savedHp + 9, mem := m10 } := by
  unfold vmStepSpec
  rw [hrun]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hpc, Option.getD_some, hAt]
  rfl

private abbrev OpSafe (code : List VmInstr) (fnTable consts : List Word) (st : VmState) : VmInstr → Prop
  | .halt => 1 ≤ st.sp
  | .lit _ => st.sp < SP_MAX_WORDS
  | .const i => i < consts.length ∧ st.sp < SP_MAX_WORDS
  | .constExt =>
    st.pc + 1 < code.length ∧
    (code[st.pc + 1]?.getD (.raw 0)).encode < consts.length ∧ st.sp < SP_MAX_WORDS
  | .local_ i => st.fp + i < SP_MAX_WORDS ∧ st.sp < SP_MAX_WORDS
  | .slide n => n < st.sp
  | .pop n => n ≤ st.sp
  | .unop _ => 1 ≤ st.sp
  | .binop _ => 2 ≤ st.sp
  | .jmpFwd _ => True
  | .jzFwd _ => 1 ≤ st.sp
  | .jmpExt => st.pc + 1 < code.length
  | .jzExt => st.pc + 1 < code.length ∧ 1 ≤ st.sp
  | .ctor _ k => k ≤ st.sp ∧ st.hp + k + 1 ≤ HEAP_MAX_WORDS ∧ 1 ≤ k ∧ k ≤ 11
  | .field _ => 1 ≤ st.sp
  | .call f => ∃ hf : f < fnTable.length, fnEntryArity (fnTable[f]'hf) ≤ st.sp ∧ st.csp < CSP_MAX_FRAMES
  | .ret =>
    1 ≤ st.sp ∧ 1 ≤ st.csp ∧ st.fp < SP_MAX_WORDS ∧
    (∃ sfp, sfp ≤ SP_MAX_WORDS ∧ memRead64 st.mem (cspAddr (st.csp - 1) + 8#64) = spAddr sfp)
  | .tailCall f =>
    ∃ hf : f < fnTable.length,
      let ar := fnEntryArity (fnTable[f]'hf)
      ar ≤ st.sp ∧ ar ≤ 11 ∧ st.fp + ar ≤ SP_MAX_WORDS
  | .mkClo k => k + 1 ≤ st.sp ∧ st.hp + k + 2 ≤ HEAP_MAX_WORDS ∧ k ≤ 4
  | .apply argc =>
    argc + 1 ≤ st.sp ∧ 1 ≤ argc ∧ argc ≤ 2 ∧ st.csp < CSP_MAX_FRAMES ∧
    let newFp := st.sp - (argc + 1)
    let clo := memRead64 st.mem (spAddr newFp)
    let fnIdx := (memRead64 st.mem clo).toNat
    let capCnt := (memRead64 st.mem (clo + 8#64)).toNat
    fnIdx < fnTable.length ∧ capCnt ≤ 4 ∧ newFp + capCnt + argc ≤ SP_MAX_WORDS ∧
    HEAP_BASE ≤ clo.toNat ∧ clo.toNat + 16 + 8 * 4 < RT_DATA_BYTES
  | .markHp => st.sp < SP_MAX_WORDS
  | .restoreHp k =>
    2 ≤ st.sp ∧
    ∃ shp, shp ≤ HEAP_MAX_WORDS ∧ memRead64 st.mem (spAddr (st.sp - 2)) = hpAddr shp ∧
      (k ≠ 0 → shp + 9 ≤ HEAP_MAX_WORDS)
  | .raw _ => False

private theorem vmStepSafe_of_inst (code : List VmInstr) (fnTable consts : List Word)
    (st : VmState) (inst : VmInstr)
    (hrun : st.running = true) (hpc : st.pc < code.length) (hAt : code[st.pc]'hpc = inst)
    (hsp : st.sp ≤ SP_MAX_WORDS) (hfp : st.fp ≤ SP_MAX_WORDS)
    (hcsp : st.csp ≤ CSP_MAX_FRAMES) (hhp : st.hp ≤ HEAP_MAX_WORDS)
    (hOp : OpSafe code fnTable consts st inst) :
    VmStepSafe code fnTable consts st := by
  refine ⟨hrun, hpc, hsp, hfp, hcsp, hhp, ?_⟩
  rw [List.getElem?_eq_getElem hpc, Option.getD_some, hAt]
  cases inst <;> exact hOp

/-- Standalone single-step soundness for `APPLY` (factored outside the mutual induction
    so the mutual block stays well within default heartbeats). -/
private theorem step_apply_ok
    (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st2 : VmState) (hRun : st2.running = true)
    (baseSp callerFp callerCsp : Nat)
    (hFp : st2.fp = callerFp) (hCsp : st2.csp = callerCsp)
    (argc : Nat) (hge1 : 1 ≤ argc) (hle2 : argc ≤ 2)
    (hSp2 : st2.sp = baseSp + 1 + argc)
    (hpc2 : st2.pc < code.length) (hAt2 : code[st2.pc]'hpc2 = .apply argc)
    (fnIdx entryPc arity : Nat) (caps argVals : List FVal)
    (hArgLen : argVals.length = argc)
    (hfTbl : fnIdx < fnTable.length) (hFnLt : fnIdx < FN_MAX)
    (hEntLt : entryPc < 65536) (hAr11 : arity ≤ 11)
    (hFnEntry : fnTable[fnIdx]'hfTbl = packFnEntry entryPc arity)
    (hCloVal : ValRel st2.mem st2.hp (.clo fnIdx caps) (memRead64 st2.mem (spAddr baseSp)))
    (hValsA : ∀ i (hi : i < argVals.length), ValRel st2.mem st2.hp (argVals[i]'hi) (memRead64 st2.mem (spAddr (baseSp + 1 + i))))
    (hSpB1 : baseSp + 1 + argc ≤ SP_MAX_WORDS)
    (hSpB2 : baseSp + caps.length + argc ≤ SP_MAX_WORDS)
    (hFpB : callerFp ≤ SP_MAX_WORDS)
    (hCspB : callerCsp + 1 ≤ CSP_MAX_FRAMES)
    (hHpB : st2.hp ≤ HEAP_BUDGET) :
    VmStepSafe code fnTable consts st2 ∧
    let st3 := vmStepSpec wire code fnTable consts st2
    st3.running = true ∧
    st3.pc = entryPc ∧
    st3.sp = baseSp + caps.length + argc ∧
    st3.fp = baseSp ∧
    st3.csp = callerCsp + 1 ∧
    st3.hp = st2.hp ∧
    MemPreserved st2.mem st3.mem baseSp callerCsp st2.hp ∧
    StackRel st3.mem st3.hp st3.fp ((caps ++ argVals).map some) ∧
    memRead64 st3.mem (cspAddr callerCsp) = BitVec.ofNat 64 (st2.pc + 1) ∧
    memRead64 st3.mem (cspAddr callerCsp + 8#64) = spAddr callerFp := by
  generalize hCloEq : memRead64 st2.mem (spAddr baseSp) = cloW at hCloVal
  cases hCloVal with
  | clo _ _ cbase _ hCap4 hCloEnd hFnRead hCntRead hCapsRel =>
    obtain ⟨hEntPc, _⟩ := fnEntry_pack entryPc arity hEntLt (by omega)
    have hNewFp : st2.sp - (argc + 1) = baseSp := by omega
    have hCloToNat : (hpAddr cbase).toNat = HEAP_BASE + 8 * cbase :=
      hpAddr_toNat_eq cbase (by unfold HEAP_BUDGET at hHpB; omega)
    have hClo8 : hpAddr cbase + 8#64 = hpAddr (cbase + 1) := by
      simpa using hpAddr_add_8 cbase 1
    have hFnIdxNat : (memRead64 st2.mem (hpAddr cbase)).toNat = fnIdx := by
      rw [hFnRead]; simp [BitVec.toNat_ofNat]; unfold FN_MAX at hFnLt; omega
    have hCapCntNat : (memRead64 st2.mem (hpAddr cbase + 8#64)).toNat = caps.length := by
      rw [hClo8, hCntRead]; simp [BitVec.toNat_ofNat]; omega
    have hSafeApp := vmStepSafe_of_inst code fnTable consts st2 (.apply argc) hRun hpc2 hAt2
      (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      ⟨by omega, hge1, hle2, by omega, by
        dsimp only
        rw [hNewFp, hCloEq, hFnIdxNat, hCapCntNat, hCloToNat]
        refine ⟨hfTbl, hCap4, by omega, by omega, ?_⟩
        unfold HEAP_BASE HEAP_BUDGET HEAP_MAX_WORDS RT_DATA_BYTES at *; omega⟩
    have hStepApp := vmStepSpec_of_inst wire code fnTable consts st2 (.apply argc) hRun hpc2 hAt2
    have hdiv : (19 * 2048 + argc) / 2048 = 19 := by omega
    have hmod : (19 * 2048 + argc) % 2048 = argc := by omega
    simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, hNewFp, hCloEq, hFnIdxNat, hCapCntNat,
      List.getElem?_eq_getElem hfTbl, Option.getD_some, hFnEntry, hEntPc, hCloToNat] at hStepApp
    let a0 := memRead64 st2.mem (spAddr (baseSp + 1))
    let a1 := memRead64 st2.mem (spAddr (baseSp + 2))
    let m1 := memWrite64 st2.mem (cspAddr callerCsp) (BitVec.ofNat 64 (st2.pc + 1))
    let m2 := memWrite64 m1 (cspAddr callerCsp + 8#64) (spAddr callerFp)
    let m3 := copyWordsSpec m2 (SP_BASE + 8 * baseSp) (HEAP_BASE + 8 * cbase + 16) caps.length
    let m4 := memWrite64 m3 (spAddr (baseSp + caps.length)) a0
    let m5 := if argc == 2 then memWrite64 m4 (spAddr (baseSp + caps.length + 1)) a1 else m4
    have hM3Eq : vmStepSpec wire code fnTable consts st2 =
        { st2 with pc := entryPc, sp := baseSp + caps.length + argc, fp := baseSp,
                   csp := callerCsp + 1, mem := m5 } := by
      rw [hStepApp, hFp, hCsp]
    have hMp_m1 := MemPreserved.write_csp0 st2.mem callerCsp (BitVec.ofNat 64 (st2.pc + 1)) (by omega)
    have hMp_m2 := MemPreserved.write_csp1 m1 callerCsp (spAddr callerFp) (by omega)
    have hMp_m3 := MemPreserved.copy_sp m2 baseSp (HEAP_BASE + 8 * cbase + 16) caps.length (by omega)
    have hMp_m4 := MemPreserved.write_sp m3 (baseSp + caps.length) a0 (by omega)
    have hMpApp : MemPreserved st2.mem m5 baseSp callerCsp HEAP_MAX_WORDS := by
      have h12 : MemPreserved st2.mem m2 baseSp callerCsp HEAP_MAX_WORDS :=
        (hMp_m1.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)).trans
          (hMp_m2.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have h13 : MemPreserved st2.mem m3 baseSp callerCsp HEAP_MAX_WORDS :=
        h12.trans (hMp_m3.mono (Nat.le_refl _) (by omega) (Nat.le_refl _))
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have h14 : MemPreserved st2.mem m4 baseSp callerCsp HEAP_MAX_WORDS :=
        h13.trans (hMp_m4.mono (by omega) (by omega) (Nat.le_refl _))
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      by_cases ha2 : (argc == 2) = true
      · have hArgc2 : argc = 2 := beq_iff_eq.mp ha2
        simp only [m5, ha2, ↓reduceIte]
        exact h14.trans ((MemPreserved.write_sp m4 (baseSp + caps.length + 1) a1 (by omega)).mono
          (by omega) (by omega) (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · simp only [m5, ha2, ↓reduceIte]; exact h14
    have hMpAppHp : MemPreserved st2.mem m5 baseSp callerCsp st2.hp :=
      hMpApp.mono (Nat.le_refl _) (Nat.le_refl _) (by unfold HEAP_BUDGET at hHpB; omega)
    have hStack3 : StackRel m5 st2.hp baseSp ((caps ++ argVals).map some) := by
      apply StackRel.of_vals (caps ++ argVals)
      intro i hi
      by_cases hlt : i < caps.length
      · rw [List.getElem_append_left hlt]
        have hNotA0 : wordIdx (spAddr (baseSp + i)) ≠ wordIdx (spAddr (baseSp + caps.length)) := by
          rw [wordIdx_spAddr (baseSp + i) (by omega), wordIdx_spAddr (baseSp + caps.length) (by omega)]; omega
        have hRead : memRead64 m5 (spAddr (baseSp + i)) = memRead64 st2.mem (hpAddr (cbase + 2 + i)) := by
          have hm54 : memRead64 m5 (spAddr (baseSp + i)) = memRead64 m4 (spAddr (baseSp + i)) := by
            by_cases ha2 : (argc == 2) = true
            · have hArgc2 : argc = 2 := beq_iff_eq.mp ha2
              have hNotA1 : wordIdx (spAddr (baseSp + i)) ≠ wordIdx (spAddr (baseSp + caps.length + 1)) := by
                rw [wordIdx_spAddr (baseSp + i) (by omega), wordIdx_spAddr (baseSp + caps.length + 1) (by omega)]; omega
              simp only [m5, ha2, ↓reduceIte, memRead64_memWrite64, if_neg hNotA1]
            · simp only [m5, ha2, Bool.false_eq_true, ↓reduceIte]
          rw [hm54, memRead64_memWrite64, if_neg hNotA0]
          have hAddrS : spAddr (baseSp + i) = BitVec.ofNat 64 (SP_BASE + 8 * baseSp + 8 * i) := by unfold spAddr; congr 1; omega
          have hAddrH : BitVec.ofNat 64 (HEAP_BASE + 8 * cbase + 16 + 8 * i) = hpAddr (cbase + 2 + i) := by unfold hpAddr; congr 1; omega
          rw [hAddrS, memRead64_copyWordsSpec_at m2 (SP_BASE + 8 * baseSp) (HEAP_BASE + 8 * cbase + 16) caps.length
            (by unfold SP_BASE; omega) (by unfold HEAP_BASE; omega)
            (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
            (by unfold HEAP_BASE HEAP_BUDGET HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
            (fun _ _ _ _ => by unfold SP_BASE HEAP_BASE SP_MAX_WORDS at *; omega) i hlt,
            hAddrH, ← hMp_m2.hp_ok (cbase + 2 + i) (by unfold HEAP_BUDGET at hHpB; omega),
            ← hMp_m1.hp_ok (cbase + 2 + i) (by unfold HEAP_BUDGET at hHpB; omega)]
        rw [hRead]
        exact (hCapsRel.getElem i hlt).of_memPreserved (Nat.le_refl _) hMpAppHp
      · have hIdx : i - caps.length < argVals.length := by simp at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hArgCase : i - caps.length = 0 ∨ (i - caps.length = 1 ∧ argc = 2) := by omega
        rcases hArgCase with h0 | ⟨h1, h2⟩
        · have hiEq : baseSp + i = baseSp + caps.length := by omega
          rw [hiEq]
          have hRead : memRead64 m5 (spAddr (baseSp + caps.length)) = a0 := by
            by_cases ha2 : (argc == 2) = true
            · have hArgc2 : argc = 2 := beq_iff_eq.mp ha2
              have hNe : wordIdx (spAddr (baseSp + caps.length)) ≠ wordIdx (spAddr (baseSp + caps.length + 1)) := by
                rw [wordIdx_spAddr (baseSp + caps.length) (by omega), wordIdx_spAddr (baseSp + caps.length + 1) (by omega)]; omega
              simp only [m5, m4, ha2, ↓reduceIte, memRead64_memWrite64, if_neg hNe, if_pos rfl]
            · simp only [m5, m4, ha2, Bool.false_eq_true, ↓reduceIte, memRead64_memWrite64, if_pos rfl]
          rw [hRead]
          have hv0 : ValRel st2.mem st2.hp (argVals[i - caps.length]'hIdx) a0 := by
            rw [show a0 = memRead64 st2.mem (spAddr (baseSp + 1 + (i - caps.length))) by simp [a0, h0]]
            exact hValsA (i - caps.length) hIdx
          exact hv0.of_memPreserved (Nat.le_refl _) hMpAppHp
        · have hiEq : baseSp + i = baseSp + caps.length + 1 := by omega
          rw [hiEq]
          have ha2 : (argc == 2) = true := beq_iff_eq.mpr h2
          have hRead : memRead64 m5 (spAddr (baseSp + caps.length + 1)) = a1 := by
            simp only [m5, ha2, ↓reduceIte, memRead64_memWrite64, if_pos rfl]
          rw [hRead]
          have hv1 : ValRel st2.mem st2.hp (argVals[i - caps.length]'hIdx) a1 := by
            rw [show a1 = memRead64 st2.mem (spAddr (baseSp + 1 + (i - caps.length))) by simp [a1, h1]]
            exact hValsA (i - caps.length) hIdx
          exact hv1.of_memPreserved (Nat.le_refl _) hMpAppHp
    have hRetSlot : memRead64 m5 (cspAddr callerCsp) = BitVec.ofNat 64 (st2.pc + 1) ∧
        memRead64 m5 (cspAddr callerCsp + 8#64) = spAddr callerFp := by
      have hCspAfter : ∀ m' : MemTree, MemPreserved m2 m' baseSp (callerCsp + 1) HEAP_MAX_WORDS →
          memRead64 m' (cspAddr callerCsp) = BitVec.ofNat 64 (st2.pc + 1) ∧
          memRead64 m' (cspAddr callerCsp + 8#64) = spAddr callerFp := by
        intro m' hm'
        have hNe : wordIdx (cspAddr callerCsp) ≠ wordIdx (cspAddr callerCsp + 8#64) := by
          rw [wordIdx_cspAddr0 callerCsp (by omega), wordIdx_cspAddr1 callerCsp (by omega)]; omega
        rw [← (hm'.csp_ok callerCsp (Nat.lt_succ_self _)).1, ← (hm'.csp_ok callerCsp (Nat.lt_succ_self _)).2]
        exact ⟨by rw [memRead64_memWrite64, if_neg hNe, memRead64_memWrite64, if_pos rfl],
               by rw [memRead64_memWrite64, if_pos rfl]⟩
      apply hCspAfter m5
      have h23 : MemPreserved m2 m3 baseSp (callerCsp + 1) HEAP_MAX_WORDS :=
        hMp_m3.mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
      have h24 : MemPreserved m2 m4 baseSp (callerCsp + 1) HEAP_MAX_WORDS :=
        h23.trans (hMp_m4.mono (by omega) (by omega) (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      by_cases ha2 : (argc == 2) = true
      · have hArgc2 : argc = 2 := beq_iff_eq.mp ha2
        simp only [m5, ha2, ↓reduceIte]
        exact h24.trans ((MemPreserved.write_sp m4 (baseSp + caps.length + 1) a1 (by omega)).mono
          (by omega) (by omega) (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · simp only [m5, ha2, ↓reduceIte]; exact h24
    refine ⟨hSafeApp, ?_⟩
    rw [hM3Eq]; dsimp only
    exact ⟨hRun, rfl, rfl, rfl, rfl, rfl, hMpAppHp, hStack3, hRetSlot.1, hRetSlot.2⟩

/-- Standalone single-step soundness for `RESTORE_HP 0` (`arenaWord`). -/
private theorem step_restoreWord_ok
    (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st2 : VmState) (hRun : st2.running = true)
    (baseSp savedHp : Nat) (w : Word)
    (hSp2 : st2.sp = baseSp + 2)
    (hpc2 : st2.pc < code.length) (hAt2 : code[st2.pc]'hpc2 = .restoreHp 0)
    (hSavedRead : memRead64 st2.mem (spAddr baseSp) = hpAddr savedHp)
    (hValRead : memRead64 st2.mem (spAddr (baseSp + 1)) = w)
    (hSpB : baseSp + 2 ≤ SP_MAX_WORDS) (hFpB : st2.fp ≤ SP_MAX_WORDS)
    (hCspB : st2.csp ≤ CSP_MAX_FRAMES) (hHpB : st2.hp ≤ HEAP_BUDGET)
    (hSavedB : savedHp ≤ HEAP_BUDGET) :
    VmStepSafe code fnTable consts st2 ∧
    let st3 := vmStepSpec wire code fnTable consts st2
    st3.running = true ∧ st3.pc = st2.pc + 1 ∧ st3.sp = baseSp + 1 ∧
    st3.fp = st2.fp ∧ st3.csp = st2.csp ∧ st3.hp = savedHp ∧
    MemPreserved st2.mem st3.mem baseSp st2.csp savedHp ∧
    ValRel st3.mem st3.hp (.word w) (memRead64 st3.mem (spAddr baseSp)) := by
  have hSafeRs := vmStepSafe_of_inst code fnTable consts st2 (.restoreHp 0) hRun hpc2 hAt2
    (by omega) hFpB hCspB (by unfold HEAP_BUDGET at hHpB; omega)
    ⟨by omega, savedHp, by unfold HEAP_BUDGET at hSavedB; omega,
      by rw [show st2.sp - 2 = baseSp by omega]; exact hSavedRead, fun h => absurd rfl h⟩
  have hStepRs := vmStepSpec_of_inst wire code fnTable consts st2 (.restoreHp 0) hRun hpc2 hAt2
  have hEnc2 : (VmInstr.restoreHp 0).encode = 21 * 2048 := rfl
  have hdiv2 : (21 * 2048) / 2048 = 21 := rfl
  have hmod2 : (21 * 2048) % 2048 = 0 := rfl
  simp only [hEnc2, hdiv2, hmod2, beq_self_eq_true, ↓reduceIte,
    show st2.sp - 1 = baseSp + 1 by omega, show st2.sp - 2 = baseSp by omega, hSavedRead, hValRead] at hStepRs
  have hRecHp : ((hpAddr savedHp).toNat - HEAP_BASE) / 8 = savedHp := by
    rw [hpAddr_toNat_eq savedHp (by unfold HEAP_BUDGET at hSavedB; omega)]; omega
  rw [hRecHp] at hStepRs
  refine ⟨hSafeRs, ?_⟩
  rw [hStepRs]; dsimp only
  have hMpRs := mp_write_sp st2.mem baseSp baseSp st2.csp savedHp w (by omega) (Nat.le_refl _) hCspB (by unfold HEAP_BUDGET at hSavedB; omega)
  exact ⟨hRun, rfl, by omega, rfl, rfl, rfl, hMpRs, by rw [memRead64_memWrite64, if_pos rfl]; exact .word w⟩

/-- Standalone single-step soundness for `RESTORE_HP 1` (`arenaDigest`). -/
private theorem step_restoreDigest_ok
    (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st2 : VmState) (hRun : st2.running = true)
    (baseSp savedHp : Nat) (w0 w1 w2 w3 : Word)
    (hSp2 : st2.sp = baseSp + 2)
    (hpc2 : st2.pc < code.length) (hAt2 : code[st2.pc]'hpc2 = .restoreHp 1)
    (hSavedRead : memRead64 st2.mem (spAddr baseSp) = hpAddr savedHp)
    (hValB : ValRel st2.mem st2.hp (fDigest w0 w1 w2 w3) (memRead64 st2.mem (spAddr (baseSp + 1))))
    (hSpB : baseSp + 2 ≤ SP_MAX_WORDS) (hFpB : st2.fp ≤ SP_MAX_WORDS)
    (hCspB : st2.csp ≤ CSP_MAX_FRAMES) (hHpB : st2.hp ≤ HEAP_BUDGET)
    (hSavedB : savedHp + 9 ≤ HEAP_BUDGET) :
    VmStepSafe code fnTable consts st2 ∧
    let st3 := vmStepSpec wire code fnTable consts st2
    st3.running = true ∧ st3.pc = st2.pc + 1 ∧ st3.sp = baseSp + 1 ∧
    st3.fp = st2.fp ∧ st3.csp = st2.csp ∧ st3.hp = savedHp + 9 ∧
    MemPreserved st2.mem st3.mem baseSp st2.csp savedHp ∧
    ValRel st3.mem st3.hp (fDigest w0 w1 w2 w3) (memRead64 st3.mem (spAddr baseSp)) := by
  have hSafeRs := vmStepSafe_of_inst code fnTable consts st2 (.restoreHp 1) hRun hpc2 hAt2
    (by omega) hFpB hCspB (by unfold HEAP_BUDGET at hHpB; omega)
    ⟨by omega, savedHp, by unfold HEAP_BUDGET at hSavedB; omega,
      by rw [show st2.sp - 2 = baseSp by omega]; exact hSavedRead,
      fun _ => by unfold HEAP_BUDGET at hSavedB; omega⟩
  have hStepRs := vmStepSpec_of_inst wire code fnTable consts st2 (.restoreHp 1) hRun hpc2 hAt2
  have hEnc2 : (VmInstr.restoreHp 1).encode = 21 * 2048 + 1 := rfl
  have hdiv2 : (21 * 2048 + 1) / 2048 = 21 := rfl
  have hmod2 : (21 * 2048 + 1) % 2048 = 1 := rfl
  simp only [hEnc2, hdiv2, hmod2, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hStepRs
  have hRecHp : ((memRead64 st2.mem (spAddr (st2.sp - 2))).toNat - HEAP_BASE) / 8 = savedHp := by
    rw [show st2.sp - 2 = baseSp by omega, hSavedRead, hpAddr_toNat_eq savedHp (by unfold HEAP_BUDGET at hSavedB; omega)]; omega
  rw [hRecHp] at hStepRs
  have hValB' : ValRel st2.mem st2.hp (fDigest w0 w1 w2 w3) (memRead64 st2.mem (spAddr (st2.sp - 1))) := by
    rw [show st2.sp - 1 = baseSp + 1 by omega]; exact hValB
  obtain ⟨hMpRs, hDigRel, hDigAt⟩ :=
    fDigest_restore_ok st2.mem st2.hp savedHp st2.sp (memRead64 st2.mem (spAddr (st2.sp - 1))) w0 w1 w2 w3
      hValB' (by unfold HEAP_BUDGET at hSavedB; omega) (by omega) (by omega)
  refine ⟨hSafeRs, ?_⟩
  rw [hStepRs]; dsimp only
  have hSub2 : st2.sp - 2 = baseSp := by omega
  rw [hSub2] at hMpRs hDigAt hDigRel ⊢
  exact ⟨hRun, rfl, by omega, rfl, rfl, rfl, hMpRs.mono (Nat.le_refl _) hCspB (Nat.le_refl _),
    by rw [hDigAt]; exact hDigRel⟩

/-- Standalone single-step soundness for `TAIL_CALL`. -/
private theorem step_tailCall_ok
    (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st1 : VmState) (hRun : st1.running = true)
    (baseSp curFp curCsp : Nat) (hFp : st1.fp = curFp) (hCsp : st1.csp = curCsp)
    (fnIdx entryPc arity : Nat) (vs : List FVal)
    (hVsLen : vs.length = arity) (hSp1 : st1.sp = baseSp + arity)
    (hFpLeSp : curFp ≤ baseSp)
    (hpc1 : st1.pc < code.length) (hAt1 : code[st1.pc]'hpc1 = .tailCall fnIdx)
    (hfTbl : fnIdx < fnTable.length) (hFnLt : fnIdx < FN_MAX)
    (hEntLt : entryPc < 65536) (hAr11 : arity ≤ 11)
    (hFnEntry : fnTable[fnIdx]'hfTbl = packFnEntry entryPc arity)
    (hValsA : ∀ i (hi : i < vs.length), ValRel st1.mem st1.hp (vs[i]'hi) (memRead64 st1.mem (spAddr (baseSp + i))))
    (hSpB : baseSp + arity ≤ SP_MAX_WORDS)
    (hCspB : curCsp ≤ CSP_MAX_FRAMES)
    (hHpB : st1.hp ≤ HEAP_BUDGET) :
    VmStepSafe code fnTable consts st1 ∧
    let st2 := vmStepSpec wire code fnTable consts st1
    st2.running = true ∧ st2.pc = entryPc ∧ st2.sp = curFp + arity ∧
    st2.fp = curFp ∧ st2.csp = curCsp ∧ st2.hp = st1.hp ∧
    MemPreserved st1.mem st2.mem curFp curCsp st1.hp ∧
    StackRel st2.mem st2.hp st2.fp (vs.map some) := by
  obtain ⟨hEntPc, hEntAr⟩ := fnEntry_pack entryPc arity hEntLt (by omega)
  have hFnLt1024 : fnIdx < 1024 := by unfold FN_MAX at hFnLt; omega
  have hSafeTc := vmStepSafe_of_inst code fnTable consts st1 (.tailCall fnIdx) hRun hpc1 hAt1
    (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
    ⟨hfTbl, by rw [hFnEntry, hEntAr]; exact ⟨by omega, hAr11, by omega⟩⟩
  have hStepTc := vmStepSpec_of_inst wire code fnTable consts st1 (.tailCall fnIdx) hRun hpc1 hAt1
  have hdiv : (17 * 2048 + fnIdx) / 2048 = 17 := by omega
  have hmod : (17 * 2048 + fnIdx) % 2048 = fnIdx := by omega
  simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, List.getElem?_eq_getElem hfTbl, Option.getD_some,
    hFnEntry, hEntPc, hEntAr] at hStepTc
  have hSt2Eq : vmStepSpec wire code fnTable consts st1 =
      { st1 with pc := entryPc, sp := curFp + arity,
                 mem := copyWordsSpec st1.mem (SP_BASE + 8 * curFp) (SP_BASE + 8 * baseSp) arity } := by
    rw [hStepTc, hFp]; congr 2; omega
  have hMpTcFull := MemPreserved.copy_sp st1.mem curFp (SP_BASE + 8 * baseSp) arity (by omega)
  have hMpTc : MemPreserved st1.mem (copyWordsSpec st1.mem (SP_BASE + 8 * curFp) (SP_BASE + 8 * baseSp) arity) curFp curCsp st1.hp :=
    hMpTcFull.mono (Nat.le_refl _) hCspB (by unfold HEAP_BUDGET at hHpB; omega)
  have hStack2 : StackRel (copyWordsSpec st1.mem (SP_BASE + 8 * curFp) (SP_BASE + 8 * baseSp) arity) st1.hp curFp (vs.map some) := by
    apply StackRel.of_vals vs
    intro i hi
    have hAddrD : spAddr (curFp + i) = BitVec.ofNat 64 (SP_BASE + 8 * curFp + 8 * i) := by unfold spAddr; congr 1; omega
    have hAddrS : BitVec.ofNat 64 (SP_BASE + 8 * baseSp + 8 * i) = spAddr (baseSp + i) := by unfold spAddr; congr 1; omega
    rw [hAddrD, memRead64_copyWordsSpec_at st1.mem (SP_BASE + 8 * curFp) (SP_BASE + 8 * baseSp) arity
      (by unfold SP_BASE; omega) (by unfold SP_BASE; omega)
      (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
      (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
      (fun a b hab _ => by unfold SP_BASE at *; omega) i (by omega), hAddrS]
    exact (hValsA i hi).of_memPreserved (Nat.le_refl _) hMpTc
  refine ⟨hSafeTc, ?_⟩
  rw [hSt2Eq]; dsimp only
  exact ⟨hRun, rfl, rfl, hFp, hCsp, rfl, hMpTc, by rw [hFp]; exact hStack2⟩

set_option maxHeartbeats 1600000 in
mutual
  /-- Soundness of non-tail `compileExpr`: executes in `c.steps`, pushes `ValRel` of `res` at `st.sp`,
      preserves all memory below `(st.sp, st.csp, st.hp)`, and keeps every intermediate step `VmStepSafe`. -/
  theorem compileExpr_sound {wire prog code fnTable frame e res c}
      (hspec : CompiledProgSpec prog code fnTable)
      (heval : EvalE wire prog frame e res c) :
      ∀ (st : VmState)
        (hrun : st.running = true)
        (hCode : CodeAt code st.pc (compileExpr st.pc e))
        (hSpEq : st.sp = st.fp + frame.length)
        (hStack : StackRel st.mem st.hp st.fp frame)
        (hSpB : st.sp + c.peakSp ≤ SP_MAX_WORDS)
        (hCspB : st.csp + c.peakCsp ≤ CSP_MAX_FRAMES)
        (hHpB : st.hp + c.peakHp ≤ HEAP_BUDGET),
        (∀ k < c.steps, VmStepSafe code fnTable prog.consts (vmRun wire code fnTable prog.consts k st)) ∧
        let st' := vmRun wire code fnTable prog.consts c.steps st
        st'.running = true ∧
        st'.pc = st.pc + (compileExpr st.pc e).length ∧
        st'.sp = st.sp + 1 ∧
        st'.fp = st.fp ∧
        st'.csp = st.csp ∧
        st'.hp = st.hp + c.netAlloc ∧
        MemPreserved st.mem st'.mem st.sp st.csp st.hp ∧
        ValRel st'.mem st'.hp res (memRead64 st'.mem (spAddr st.sp)) :=
    match heval with
    | .lit _ v hv => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      obtain ⟨hpc, hAt⟩ := hCode.get0
      have hSafe : VmStepSafe code fnTable prog.consts st :=
        vmStepSafe_of_inst code fnTable prog.consts st (.lit v) hrun hpc hAt
          (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st (.lit v) hrun hpc hAt
      have hdiv : (1 * 2048 + v) / 2048 = 1 := by omega
      have hmod : (1 * 2048 + v) % 2048 = v := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep
      refine ⟨safe_one hSafe, ?_⟩
      dsimp only [vmRun]; rw [hStep]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl,
        (MemPreserved.write_sp st.mem st.sp _ (by omega)).mono (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact .word _⟩
    | .const_ _ idx hi => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr, emitConst] at hCode ⊢
      by_cases hlt : idx < 2048
      · simp only [hlt, ↓reduceIte] at hCode ⊢
        obtain ⟨hpc, hAt⟩ := hCode.get0
        have hSafe := vmStepSafe_of_inst code fnTable prog.consts st (.const idx) hrun hpc hAt
          (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) ⟨hi, by omega⟩
        have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st (.const idx) hrun hpc hAt
        have hdiv : (2 * 2048 + idx) / 2048 = 2 := by omega
        have hmod : (2 * 2048 + idx) % 2048 = idx := by omega
        simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, List.getElem?_eq_getElem hi, Option.getD_some] at hStep
        refine ⟨safe_one hSafe, ?_⟩
        dsimp only [vmRun]; rw [hStep]
        exact ⟨hrun, rfl, rfl, rfl, rfl, rfl,
          (MemPreserved.write_sp st.mem st.sp _ (by omega)).mono (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega),
          by rw [memRead64_memWrite64, if_pos rfl]; exact .word _⟩
      · simp only [hlt, ↓reduceIte] at hCode ⊢
        obtain ⟨hpc, hpc1, hAt0, hAt1⟩ := hCode.get2
        have hIdxLt : idx < 65536 := by have := hspec.const_le; unfold CONST_MAX at this; omega
        have hNext : (code[st.pc + 1]?.getD (.raw 0)).encode = idx := by
          rw [List.getElem?_eq_getElem hpc1, Option.getD_some, hAt1]; simp [VmInstr.encode, Nat.mod_eq_of_lt hIdxLt]
        have hSafe := vmStepSafe_of_inst code fnTable prog.consts st .constExt hrun hpc hAt0
          (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
          ⟨hpc1, by rw [hNext]; exact hi, by omega⟩
        have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st .constExt hrun hpc hAt0
        have hEnc : VmInstr.constExt.encode = 3 * 2048 := rfl
        have hdiv : (3 * 2048) / 2048 = 3 := rfl
        simp only [hEnc, hdiv, hNext, List.getElem?_eq_getElem hi, Option.getD_some] at hStep
        refine ⟨safe_one hSafe, ?_⟩
        dsimp only [vmRun]; rw [hStep]
        exact ⟨hrun, rfl, rfl, rfl, rfl, rfl,
          (MemPreserved.write_sp st.mem st.sp _ (by omega)).mono (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega),
          by rw [memRead64_memWrite64, if_pos rfl]; exact .word _⟩
    | .var _ idx _ hidx hget => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      obtain ⟨hpc, hAt⟩ := hCode.get0
      have hiLt : idx < frame.length := by
        cases Nat.lt_or_ge idx frame.length with
        | inl h => exact h
        | inr h => simp [List.getElem?_eq_none h] at hget
      have hSafe := vmStepSafe_of_inst code fnTable prog.consts st (.local_ idx) hrun hpc hAt
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) ⟨by omega, by omega⟩
      have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st (.local_ idx) hrun hpc hAt
      have hdiv : (4 * 2048 + idx) / 2048 = 4 := by omega
      have hmod : (4 * 2048 + idx) % 2048 = idx := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep
      have hvRel : ValRel st.mem st.hp res (memRead64 st.mem (spAddr (st.fp + idx))) := by
        have hs := hStack idx hiLt
        rw [List.getElem?_eq_getElem hiLt] at hget
        have hEq := Option.some.inj hget
        simpa [hEq] using hs
      refine ⟨safe_one hSafe, ?_⟩
      dsimp only [vmRun]; rw [hStep]
      have hMp := mp_write_sp st.mem st.sp st.sp st.csp st.hp (memRead64 st.mem (spAddr (st.fp + idx))) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl, hMp,
        by rw [memRead64_memWrite64, if_pos rfl]; exact hvRel.of_memPreserved (Nat.le_refl _) hMp⟩
    | .unop_word _ op e w c hne he => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNet1 := he.netAlloc_le_peakHp
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec he st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hOpAt : CodeAt code st1.pc [.unop op.code] := by rw [hPc1]; exact hCode.append_right
      obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
      have hSafe2 := vmStepSafe_of_inst code fnTable prog.consts st1 (.unop op.code) hRun1 hpc1 hAt1
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep2 := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.unop op.code) hRun1 hpc1 hAt1
      have hOpLt := funop_code_lt op
      have hdiv : (7 * 2048 + op.code) / 2048 = 7 := by omega
      have hmod : (7 * 2048 + op.code) % 2048 = op.code := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep2
      have hwEq : memRead64 st1.mem (spAddr st.sp) = w := by cases hVal1; rfl
      refine ⟨safe_append hSafe1 (safe_one hSafe2), ?_⟩
      rw [vmRun_add]; dsimp only [vmRun]
      rw [hStep2]
      have hSpSub : st1.sp - 1 = st.sp := by omega
      rw [hSpSub, hwEq, evalUnopWord_mem_indep wire st1.mem op hne w]
      have hMp2 := mp_write_sp st1.mem st.sp st.sp st.csp st1.hp (evalUnopWord wire .zero op.code w) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      exact ⟨hRun1, by simp [hPc1, Nat.add_assoc], hSp1, hFp1, hCsp1, hHp1,
        hMp1.trans hMp2 (Nat.le_refl _) (by omega) (by omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact .word _⟩
    | .unop_tag _ e tag fs c he => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNet1 := he.netAlloc_le_peakHp
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec he st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hOpAt : CodeAt code st1.pc [.unop FUnop.tag.code] := by rw [hPc1]; exact hCode.append_right
      obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
      have hSafe2 := vmStepSafe_of_inst code fnTable prog.consts st1 (.unop FUnop.tag.code) hRun1 hpc1 hAt1
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep2 := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.unop FUnop.tag.code) hRun1 hpc1 hAt1
      have hEnc : (VmInstr.unop FUnop.tag.code).encode = 7 * 2048 + 7 := rfl
      have hdiv : (7 * 2048 + 7) / 2048 = 7 := rfl
      have hmod : (7 * 2048 + 7) % 2048 = 7 := rfl
      simp only [hEnc, hdiv, hmod] at hStep2
      refine ⟨safe_append hSafe1 (safe_one hSafe2), ?_⟩
      rw [vmRun_add]; dsimp only [vmRun]
      rw [hStep2]
      have hSpSub : st1.sp - 1 = st.sp := by omega
      rw [hSpSub, hVal1.unop_tag (by unfold HEAP_BUDGET at hHpB; omega)]
      have hMp2 := mp_write_sp st1.mem st.sp st.sp st.csp st1.hp (BitVec.ofNat 64 tag) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      exact ⟨hRun1, by simp [hPc1, Nat.add_assoc], hSp1, hFp1, hCsp1, hHp1,
        hMp1.trans hMp2 (Nat.le_refl _) (by omega) (by omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact .word _⟩
    | .binop _ op e1 e2 a b c1 c2 h1 h2 => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNet1 := h1.netAlloc_le_peakHp
      have hNet2 := h2.netAlloc_le_peakHp
      have hCode12 := hCode.append_left
      have hCode1 := hCode12.append_left
      have hCode2 := hCode12.append_right
      have hCodeOp := hCode.append_right
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec h1 st hrun hCode1 hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c1.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c1.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [none]) := by
        rw [hFp1]
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMp1)
        exact hS.push_none
      obtain ⟨hSafe2, hRun2, hPc2, hSp2, hFp2, hCsp2, hHp2, hMp2, hVal2⟩ :=
        compileExpr_sound hspec h2 st1 hRun1 (by rw [hPc1]; exact hCode2)
          (by simp [hSp1, hFp1, hSpEq, Nat.add_assoc]) hStack1 (by omega) (by omega) (by omega)
      let st2 := vmRun wire code fnTable prog.consts c2.steps st1
      have h_st2_eq : vmRun wire code fnTable prog.consts c2.steps st1 = st2 := rfl
      rw [h_st2_eq] at hRun2 hPc2 hSp2 hFp2 hCsp2 hHp2 hMp2 hVal2
      have hOpAt : CodeAt code st2.pc [.binop op.code] := by
        rw [hPc2, hPc1]; simpa [List.length_append, Nat.add_assoc] using hCodeOp
      obtain ⟨hpc2, hAt2⟩ := hOpAt.get0
      have hSafe3 := vmStepSafe_of_inst code fnTable prog.consts st2 (.binop op.code) hRun2 hpc2 hAt2
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep3 := vmStepSpec_of_inst wire code fnTable prog.consts st2 (.binop op.code) hRun2 hpc2 hAt2
      have hOpLt := fbinop_code_lt op
      have hdiv : (8 * 2048 + op.code) / 2048 = 8 := by omega
      have hmod : (8 * 2048 + op.code) % 2048 = op.code := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep3
      have haEq : memRead64 st2.mem (spAddr st.sp) = a := by
        rw [← hMp2.sp_ok st.sp (by omega)]; cases hVal1; rfl
      have hbEq : memRead64 st2.mem (spAddr (st.sp + 1)) = b := by
        rw [← hSp1]; cases hVal2; rfl
      refine ⟨safe_append (safe_append hSafe1 hSafe2) (safe_one (by rw [vmRun_add]; exact hSafe3)), ?_⟩
      rw [vmRun_add, vmRun_add]; dsimp only [vmRun]
      rw [hStep3]; dsimp only
      have hSub1 : st2.sp - 1 = st.sp + 1 := by omega
      have hSub2 : st2.sp - 2 = st.sp := by omega
      rw [hSub1, hSub2, haEq, hbEq]
      have hMp3 := mp_write_sp st2.mem st.sp st.sp st.csp st2.hp (evalBinopWord op.code a b) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      have hMp12 := hMp1.trans hMp2 (by omega) (by omega) (by omega)
      exact ⟨hRun2, by simp [hPc2, hPc1, List.length_append, Nat.add_assoc], rfl, hFp2.trans hFp1,
        hCsp2.trans hCsp1, by omega, hMp12.trans hMp3 (Nat.le_refl _) (by omega) (by omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact .word _⟩
    | .ctor0 _ tag htag => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      obtain ⟨hpc, hAt⟩ := hCode.get0
      have hSafe := vmStepSafe_of_inst code fnTable prog.consts st (.lit tag) hrun hpc hAt
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st (.lit tag) hrun hpc hAt
      have hdiv : (1 * 2048 + tag) / 2048 = 1 := by omega
      have hmod : (1 * 2048 + tag) % 2048 = tag := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep
      refine ⟨safe_one hSafe, ?_⟩
      dsimp only [vmRun]; rw [hStep]
      exact ⟨hrun, rfl, rfl, rfl, rfl, rfl,
        (MemPreserved.write_sp st.mem st.sp _ (by omega)).mono (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact .ctor0 tag htag⟩
    | .ctorN _ tag args vs c htag hge1 hle11 ha => by
      have ihArgs := compileArgs_sound hspec ha
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      cases args with
      | nil => simp at hge1
      | cons a as =>
        simp only [compileExpr] at hCode ⊢
        obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVals1⟩ :=
          ihArgs st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
        let st1 := vmRun wire code fnTable prog.consts c.steps st
        have h_st1_eq : vmRun wire code fnTable prog.consts c.steps st = st1 := rfl
        rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVals1
        let k := (a :: as).length
        have hVsLen : vs.length = k := ha.length_eq
        have hOpAt : CodeAt code st1.pc [.ctor tag k] := by rw [hPc1]; exact hCode.append_right
        obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
        have hSafe2 := vmStepSafe_of_inst code fnTable prog.consts st1 (.ctor tag k) hRun1 hpc1 hAt1
          (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
          ⟨by omega, by unfold HEAP_BUDGET at hHpB; omega, hge1, hle11⟩
        have hStep2 := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.ctor tag k) hRun1 hpc1 hAt1
        have hdiv : (13 * 2048 + (tag * 16 + k)) / 2048 = 13 := by omega
        have hmod : (13 * 2048 + (tag * 16 + k)) % 2048 = tag * 16 + k := by omega
        have htDiv : (tag * 16 + k) / 16 = tag := by omega
        have hkMod : (tag * 16 + k) % 16 = k := by omega
        simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, htDiv, hkMod] at hStep2
        refine ⟨safe_append hSafe1 (safe_one hSafe2), ?_⟩
        rw [vmRun_add]; dsimp only [vmRun]
        rw [hStep2]; dsimp only
        have hBase : st1.sp - k = st.sp := by omega
        rw [hBase]
        let m1 := memWrite64 st1.mem (hpAddr st1.hp) (BitVec.ofNat 64 tag)
        let m2 := copyWordsSpec m1 (HEAP_BASE + 8 * (st1.hp + 1)) (SP_BASE + 8 * st.sp) k
        let m3 := memWrite64 m2 (spAddr st.sp) (hpAddr st1.hp)
        have hMp_m1 : MemPreserved st1.mem m1 SP_MAX_WORDS CSP_MAX_FRAMES st1.hp :=
          MemPreserved.write_hp st1.mem st1.hp _ (by unfold HEAP_BUDGET at hHpB; omega)
        have hMp_m2 : MemPreserved m1 m2 SP_MAX_WORDS CSP_MAX_FRAMES (st1.hp + 1) :=
          MemPreserved.copy_hp m1 (st1.hp + 1) _ k (by unfold HEAP_BUDGET at hHpB; omega)
        have hMp_m3 : MemPreserved m2 m3 st.sp CSP_MAX_FRAMES HEAP_MAX_WORDS :=
          MemPreserved.write_sp m2 st.sp _ (by omega)
        have hMp2 : MemPreserved st1.mem m3 st.sp st.csp st1.hp :=
          ((hMp_m1.mono (by omega) (by omega) (Nat.le_refl _)).trans
            (hMp_m2.mono (by omega) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)).trans
            (hMp_m3.mono (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega))
            (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        have hHdr : memRead64 m3 (hpAddr st1.hp) = BitVec.ofNat 64 tag := by
          rw [← hMp_m3.hp_ok st1.hp (by unfold HEAP_BUDGET at hHpB; omega),
              ← hMp_m2.hp_ok st1.hp (by omega), memRead64_memWrite64, if_pos rfl]
        have hFields : ValListRel m3 (st1.hp + k + 1) (st1.hp + 1) vs := by
          apply ValListRel.of_getElem
          intro i hi
          have hRead : memRead64 m3 (hpAddr (st1.hp + 1 + i)) = memRead64 st1.mem (spAddr (st.sp + i)) := by
            rw [← hMp_m3.hp_ok (st1.hp + 1 + i) (by unfold HEAP_BUDGET at hHpB; omega)]
            have hAddrH : hpAddr (st1.hp + 1 + i) = BitVec.ofNat 64 (HEAP_BASE + 8 * (st1.hp + 1) + 8 * i) := by
              unfold hpAddr; congr 1; omega
            have hAddrS : BitVec.ofNat 64 (SP_BASE + 8 * st.sp + 8 * i) = spAddr (st.sp + i) := by
              unfold spAddr; congr 1; omega
            rw [hAddrH, memRead64_copyWordsSpec_at m1 (HEAP_BASE + 8 * (st1.hp + 1)) (SP_BASE + 8 * st.sp) k
              (by unfold HEAP_BASE; omega) (by unfold SP_BASE; omega)
              (by unfold HEAP_BASE HEAP_BUDGET HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
              (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
              (fun a b _ _ => by unfold HEAP_BASE SP_BASE SP_MAX_WORDS at *; omega) i (by omega),
              hAddrS, ← hMp_m1.sp_ok (st.sp + i) (by omega)]
          rw [hRead]
          exact (hVals1 i hi).of_memPreserved (by omega) hMp2
        exact ⟨hRun1, by simp [hPc1, Nat.add_assoc], rfl, hFp1, hCsp1, by omega,
          hMp1.trans hMp2 (Nat.le_refl _) (by omega) (by omega),
          by rw [memRead64_memWrite64, if_pos rfl]
             exact .ctorN tag vs st1.hp htag (by omega) (by omega) (by omega) hHdr hFields⟩
    | .field _ idx e tag fs c hidx hi he => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNet1 := he.netAlloc_le_peakHp
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec he st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hOpAt : CodeAt code st1.pc [.field idx] := by rw [hPc1]; exact hCode.append_right
      obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
      have hSafe2 := vmStepSafe_of_inst code fnTable prog.consts st1 (.field idx) hRun1 hpc1 hAt1
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep2 := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.field idx) hRun1 hpc1 hAt1
      have hdiv : (14 * 2048 + idx) / 2048 = 14 := by omega
      have hmod : (14 * 2048 + idx) % 2048 = idx := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep2
      refine ⟨safe_append hSafe1 (safe_one hSafe2), ?_⟩
      rw [vmRun_add]; dsimp only [vmRun]
      rw [hStep2]
      have hSub1 : st1.sp - 1 = st.sp := by omega
      rw [hSub1]
      have hFld := hVal1.field_at idx hi
      have hMp2 := mp_write_sp st1.mem st.sp st.sp st.csp st1.hp (memRead64 st1.mem (memRead64 st1.mem (spAddr st.sp) + BitVec.ofNat 64 (8 * (idx + 1)))) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      exact ⟨hRun1, by simp [hPc1, Nat.add_assoc], hSp1, hFp1, hCsp1, hHp1,
        hMp1.trans hMp2 (Nat.le_refl _) (by omega) (by omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact hFld.of_memPreserved (Nat.le_refl _) hMp2⟩
    | .let_ _ rhs body v res c1 c2 h1 h2 => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNet1 := h1.netAlloc_le_peakHp
      have hNet2 := h2.netAlloc_le_peakHp
      have hCode12 := hCode.append_left
      have hCode1 := hCode12.append_left
      have hCode2 := hCode12.append_right
      have hCodeSl := hCode.append_right
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec h1 st hrun hCode1 hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c1.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c1.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [some v]) := by
        rw [hFp1]
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMp1)
        exact hS.push_some (by rw [← hSpEq]; exact hVal1)
      obtain ⟨hSafe2, hRun2, hPc2, hSp2, hFp2, hCsp2, hHp2, hMp2, hVal2⟩ :=
        compileExpr_sound hspec h2 st1 hRun1 (by rw [hPc1]; exact hCode2)
          (by simp [hSp1, hFp1, hSpEq, Nat.add_assoc]) hStack1 (by omega) (by omega) (by omega)
      let st2 := vmRun wire code fnTable prog.consts c2.steps st1
      have h_st2_eq : vmRun wire code fnTable prog.consts c2.steps st1 = st2 := rfl
      rw [h_st2_eq] at hRun2 hPc2 hSp2 hFp2 hCsp2 hHp2 hMp2 hVal2
      have hOpAt : CodeAt code st2.pc [.slide 1] := by
        rw [hPc2, hPc1]; simpa [List.length_append, Nat.add_assoc] using hCodeSl
      obtain ⟨hpc2, hAt2⟩ := hOpAt.get0
      have hSafe3 := vmStepSafe_of_inst code fnTable prog.consts st2 (.slide 1) hRun2 hpc2 hAt2
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep3 := vmStepSpec_of_inst wire code fnTable prog.consts st2 (.slide 1) hRun2 hpc2 hAt2
      have hEnc : (VmInstr.slide 1).encode = 5 * 2048 + 1 := rfl
      have hdiv : (5 * 2048 + 1) / 2048 = 5 := rfl
      have hmod : (5 * 2048 + 1) % 2048 = 1 := rfl
      simp only [hEnc, hdiv, hmod] at hStep3
      refine ⟨safe_append (safe_append hSafe1 hSafe2) (safe_one (by rw [vmRun_add]; exact hSafe3)), ?_⟩
      rw [vmRun_add, vmRun_add]; dsimp only [vmRun]
      rw [hStep3]; dsimp only
      have hSub1 : st2.sp - 1 = st.sp + 1 := by omega
      have hSub2 : st2.sp - 1 - 1 = st.sp := by omega
      rw [hSub2, hSub1]
      have hMp3 := mp_write_sp st2.mem st.sp st.sp st.csp st2.hp (memRead64 st2.mem (spAddr (st.sp + 1))) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      have hMp12 := hMp1.trans hMp2 (by omega) (by omega) (by omega)
      rw [hSp1] at hVal2
      exact ⟨hRun2, by simp [hPc2, hPc1, List.length_append, Nat.add_assoc], rfl, hFp2.trans hFp1,
        hCsp2.trans hCsp1, by omega, hMp12.trans hMp3 (Nat.le_refl _) (by omega) (by omega),
        by rw [memRead64_memWrite64, if_pos rfl]; exact hVal2.of_memPreserved (Nat.le_refl _) hMp3⟩
    | .ite_true _ cond thn els w res cc ct hc hw ht => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNetC := hc.netAlloc_le_peakHp
      have hNetT := ht.netAlloc_le_peakHp
      let ccCode := compileExpr st.pc cond
      let pc1 := st.pc + ccCode.length
      let useExtJmp := !(exprMaxLen els < 2048)
      let jmpLen := if useExtJmp then 2 else 1
      let useExtJz := !(exprMaxLen thn + jmpLen < 2048)
      let jzLen := if useExtJz then 2 else 1
      let ctCode := compileExpr (pc1 + jzLen) thn
      let pc2 := pc1 + jzLen + ctCode.length
      let ceCode := compileExpr (pc2 + jmpLen) els
      have hJzLenEq : (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)]).length = jzLen := by
        by_cases hExt : useExtJz = true <;> simp [jzLen, hExt]
      have hJmpLenEq : (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length]).length = jmpLen := by
        by_cases hExt : useExtJmp = true <;> simp [jmpLen, hExt]
      have hCodeC : CodeAt code st.pc ccCode := hCode.append_left.append_left.append_left.append_left
      have hCodeJz : CodeAt code pc1
          (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)]) :=
        hCode.append_left.append_left.append_left.append_right
      have hCodeT : CodeAt code (pc1 + jzLen) ctCode := by
        have h := hCode.append_left.append_left.append_right
        change CodeAt code (st.pc + (ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])).length) ctCode at h
        rw [List.length_append, hJzLenEq, ← Nat.add_assoc] at h
        exact h
      have hCodeJmp : CodeAt code pc2
          (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length]) := by
        have h := hCode.append_left.append_right
        change CodeAt code (st.pc + ((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode).length) _ at h
        rw [List.length_append, List.length_append, hJzLenEq, ← Nat.add_assoc, ← Nat.add_assoc] at h
        exact h
      obtain ⟨hSafeC, hRunC, hPcC, hSpC, hFpC, hCspC, hHpC, hMpC, hValC⟩ :=
        compileExpr_sound hspec hc st hrun hCodeC hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts cc.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts cc.steps st = st1 := rfl
      rw [h_st1_eq] at hRunC hPcC hSpC hFpC hCspC hHpC hMpC hValC
      have hPc1Eq : st1.pc = pc1 := hPcC
      have hwEq : memRead64 st1.mem (spAddr st.sp) = w := hValC.word_eq
      have hNe0 : (w == 0#64) = false := beq_false_of_ne hw
      -- Step past JZ (not taken since w ≠ 0)
      have hJzStep : VmStepSafe code fnTable prog.consts st1 ∧
          vmStepSpec wire code fnTable prog.consts st1 = { st1 with pc := pc1 + jzLen, sp := st.sp } := by
        by_cases hExt : useExtJz = true
        · have hJzAt : CodeAt code st1.pc [.jzExt, .raw (pc2 + jmpLen)] := by
            rw [hPc1Eq]; rwa [if_pos hExt] at hCodeJz
          obtain ⟨hpc1, hpc1', hAt0, _⟩ := hJzAt.get2
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) ⟨hpc1', by omega⟩
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
          have hEnc : VmInstr.jzExt.encode = 12 * 2048 := rfl
          have hdiv : (12 * 2048) / 2048 = 12 := rfl
          simp only [hEnc, hdiv, show st1.sp - 1 = st.sp by omega, hwEq, hNe0, Bool.false_eq_true, ↓reduceIte] at hStep
          exact ⟨hSafe, by rw [hStep, hPc1Eq]; congr 1; simp [jzLen, hExt]⟩
        · have hJzAt : CodeAt code st1.pc [.jzFwd (ctCode.length + jmpLen)] := by
            rw [hPc1Eq]; rwa [if_neg hExt] at hCodeJz
          obtain ⟨hpc1, hAt0⟩ := hJzAt.get0
          have hOffLt : ctCode.length + jmpLen < 2048 := by
            have hT : ctCode.length ≤ exprMaxLen thn := compileExpr_len_le (pc1 + jzLen) thn
            have : exprMaxLen thn + jmpLen < 2048 := by
              unfold useExtJz at hExt; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExt; omega
            omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 (.jzFwd (ctCode.length + jmpLen)) hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.jzFwd (ctCode.length + jmpLen)) hRunC hpc1 hAt0
          have hdiv : (10 * 2048 + (ctCode.length + jmpLen)) / 2048 = 10 := by omega
          have hmod : (10 * 2048 + (ctCode.length + jmpLen)) % 2048 = ctCode.length + jmpLen := by omega
          simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, show st1.sp - 1 = st.sp by omega, hwEq, hNe0,
            Bool.false_eq_true, ↓reduceIte] at hStep
          exact ⟨hSafe, by rw [hStep, hPc1Eq]; congr 1; simp [jzLen, hExt]⟩
      let st2 := vmRun wire code fnTable prog.consts 1 st1
      have hSt2Eq : st2 = { st1 with pc := pc1 + jzLen, sp := st.sp } := hJzStep.2
      have hSt2Run : st2.running = true := by rw [hSt2Eq]; exact hRunC
      have hSt2Pc  : st2.pc = pc1 + jzLen := by rw [hSt2Eq]
      have hSt2Sp  : st2.sp = st.sp := by rw [hSt2Eq]
      have hSt2Fp  : st2.fp = st.fp := by rw [hSt2Eq]; exact hFpC
      have hSt2Csp : st2.csp = st.csp := by rw [hSt2Eq]; exact hCspC
      have hSt2Hp  : st2.hp = st1.hp := by rw [hSt2Eq]
      have hSt2Mem : st2.mem = st1.mem := by rw [hSt2Eq]
      have hStack2 : StackRel st2.mem st2.hp st2.fp frame := by
        rw [hSt2Mem, hSt2Hp, hSt2Fp]
        exact hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMpC)
      have hCodeT' : CodeAt code st2.pc (compileExpr st2.pc thn) := by
        rw [hSt2Pc]; exact hCodeT
      obtain ⟨hSafeT, hRunT, hPcT, hSpT, hFpT, hCspT, hHpT, hMpT, hValT⟩ :=
        compileExpr_sound hspec ht st2 hSt2Run hCodeT'
          (by rw [hSt2Sp, hSt2Fp]; exact hSpEq) hStack2
          (by omega) (by omega) (by omega)
      let st3 := vmRun wire code fnTable prog.consts ct.steps st2
      have h_st3_eq : vmRun wire code fnTable prog.consts ct.steps st2 = st3 := rfl
      rw [h_st3_eq] at hRunT hPcT hSpT hFpT hCspT hHpT hMpT hValT
      have hPc3Eq : st3.pc = pc2 := by rw [hPcT, hSt2Pc]
      -- Step past JMP (over els)
      have hJmpStep : VmStepSafe code fnTable prog.consts st3 ∧
          vmStepSpec wire code fnTable prog.consts st3 = { st3 with pc := pc2 + jmpLen + ceCode.length } := by
        by_cases hExt : useExtJmp = true
        · have hJmpAt : CodeAt code st3.pc [.jmpExt, .raw (pc2 + jmpLen + ceCode.length)] := by
            rw [hPc3Eq]; rwa [if_pos hExt] at hCodeJmp
          obtain ⟨hpc3, hpc3', hAt0, hAt1⟩ := hJmpAt.get2
          have hTgtLt : pc2 + jmpLen + ceCode.length < 65536 := by
            have hC1 := hCode.1; have hC2 := hspec.code_len_lt
            change st.pc + ((((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])) ++ ceCode).length ≤ code.length at hC1
            rw [List.length_append, List.length_append, List.length_append, List.length_append, hJzLenEq, hJmpLenEq] at hC1
            unfold BC_MAX_OPS at hC2; omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st3 .jmpExt hRunT hpc3 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) hpc3'
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st3 .jmpExt hRunT hpc3 hAt0
          have hEnc : VmInstr.jmpExt.encode = 11 * 2048 := rfl
          have hdiv : (11 * 2048) / 2048 = 11 := rfl
          simp only [hEnc, hdiv, List.getElem?_eq_getElem hpc3', Option.getD_some, hAt1, VmInstr.encode,
            Nat.mod_eq_of_lt hTgtLt] at hStep
          exact ⟨hSafe, hStep⟩
        · have hJmpAt : CodeAt code st3.pc [.jmpFwd ceCode.length] := by
            rw [hPc3Eq]; rwa [if_neg hExt] at hCodeJmp
          obtain ⟨hpc3, hAt0⟩ := hJmpAt.get0
          have hOffLt : ceCode.length < 2048 := by
            have hE : ceCode.length ≤ exprMaxLen els := compileExpr_len_le (pc2 + jmpLen) els
            have : exprMaxLen els < 2048 := by
              unfold useExtJmp at hExt; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExt; omega
            omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st3 (.jmpFwd ceCode.length) hRunT hpc3 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) trivial
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st3 (.jmpFwd ceCode.length) hRunT hpc3 hAt0
          have hdiv : (9 * 2048 + ceCode.length) / 2048 = 9 := by omega
          have hmod : (9 * 2048 + ceCode.length) % 2048 = ceCode.length := by omega
          simp only [VmInstr.encode, encodeHalfword, hdiv, hmod] at hStep
          exact ⟨hSafe, by rw [hStep, hPc3Eq]; congr 1; simp [jmpLen, hExt]⟩
      have hRunSt2 : vmRun wire code fnTable prog.consts (cc.steps + 1) st = st2 := by rw [vmRun_add]
      have hRunSt3 : vmRun wire code fnTable prog.consts (cc.steps + 1 + ct.steps) st = st3 := by rw [vmRun_add, hRunSt2]
      have hRunFin : vmRun wire code fnTable prog.consts (cc.steps + 1 + ct.steps + 1) st = vmStepSpec wire code fnTable prog.consts st3 := by
        rw [vmRun_add, hRunSt3]; rfl
      refine ⟨safe_append (safe_append (safe_append hSafeC (safe_one hJzStep.1)) (by rw [hRunSt2]; exact hSafeT)) (safe_one (by rw [hRunSt3]; exact hJmpStep.1)), ?_⟩
      rw [hRunFin, hJmpStep.2]; dsimp only
      rw [hSt2Mem, hSt2Sp, hSt2Csp, hSt2Hp] at hMpT
      rw [hSt2Sp] at hValT
      have hTotLen : ((((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])) ++ ceCode).length =
          ccCode.length + jzLen + ctCode.length + jmpLen + ceCode.length := by
        rw [List.length_append, List.length_append, List.length_append, List.length_append, hJzLenEq, hJmpLenEq]
      refine ⟨hRunT, ?_, by omega, by omega, by omega, by omega,
        hMpC.trans hMpT (Nat.le_refl _) (Nat.le_refl _) (by omega), hValT⟩
      change pc2 + jmpLen + ceCode.length = st.pc + ((((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])) ++ ceCode).length
      rw [hTotLen]; omega
    | .ite_false _ cond thn els res cc ce hc he => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNetC := hc.netAlloc_le_peakHp
      have hNetE := he.netAlloc_le_peakHp
      let ccCode := compileExpr st.pc cond
      let pc1 := st.pc + ccCode.length
      let useExtJmp := !(exprMaxLen els < 2048)
      let jmpLen := if useExtJmp then 2 else 1
      let useExtJz := !(exprMaxLen thn + jmpLen < 2048)
      let jzLen := if useExtJz then 2 else 1
      let ctCode := compileExpr (pc1 + jzLen) thn
      let pc2 := pc1 + jzLen + ctCode.length
      let ceCode := compileExpr (pc2 + jmpLen) els
      have hJzLenEq : (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)]).length = jzLen := by
        by_cases hExt : useExtJz = true <;> simp [jzLen, hExt]
      have hJmpLenEq : (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length]).length = jmpLen := by
        by_cases hExt : useExtJmp = true <;> simp [jmpLen, hExt]
      have hCodeC : CodeAt code st.pc ccCode := hCode.append_left.append_left.append_left.append_left
      have hCodeJz : CodeAt code pc1
          (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)]) :=
        hCode.append_left.append_left.append_left.append_right
      have hCodeE : CodeAt code (pc2 + jmpLen) ceCode := by
        have h := hCode.append_right
        change CodeAt code (st.pc + (((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])).length) ceCode at h
        rw [List.length_append, List.length_append, List.length_append, hJzLenEq, hJmpLenEq, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at h
        exact h
      obtain ⟨hSafeC, hRunC, hPcC, hSpC, hFpC, hCspC, hHpC, hMpC, hValC⟩ :=
        compileExpr_sound hspec hc st hrun hCodeC hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts cc.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts cc.steps st = st1 := rfl
      rw [h_st1_eq] at hRunC hPcC hSpC hFpC hCspC hHpC hMpC hValC
      have hPc1Eq : st1.pc = pc1 := hPcC
      have hwEq : memRead64 st1.mem (spAddr st.sp) = 0#64 := hValC.word_eq
      -- Step past JZ (taken -> pc2 + jmpLen)
      have hJzStep : VmStepSafe code fnTable prog.consts st1 ∧
          vmStepSpec wire code fnTable prog.consts st1 = { st1 with pc := pc2 + jmpLen, sp := st.sp } := by
        by_cases hExt : useExtJz = true
        · have hJzAt : CodeAt code st1.pc [.jzExt, .raw (pc2 + jmpLen)] := by
            rw [hPc1Eq]; rwa [if_pos hExt] at hCodeJz
          obtain ⟨hpc1, hpc1', hAt0, hAt1⟩ := hJzAt.get2
          have hTgtLt : pc2 + jmpLen < 65536 := by
            have hC1 := hCode.1; have hC2 := hspec.code_len_lt
            change st.pc + ((((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])) ++ ceCode).length ≤ code.length at hC1
            rw [List.length_append, List.length_append, List.length_append, List.length_append, hJzLenEq, hJmpLenEq] at hC1
            unfold BC_MAX_OPS at hC2; omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) ⟨hpc1', by omega⟩
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
          have hEnc : VmInstr.jzExt.encode = 12 * 2048 := rfl
          have hdiv : (12 * 2048) / 2048 = 12 := rfl
          simp only [hEnc, hdiv, show st1.sp - 1 = st.sp by omega, hwEq, beq_self_eq_true, ↓reduceIte,
            List.getElem?_eq_getElem hpc1', Option.getD_some, hAt1, VmInstr.encode, Nat.mod_eq_of_lt hTgtLt] at hStep
          exact ⟨hSafe, hStep⟩
        · have hJzAt : CodeAt code st1.pc [.jzFwd (ctCode.length + jmpLen)] := by
            rw [hPc1Eq]; rwa [if_neg hExt] at hCodeJz
          obtain ⟨hpc1, hAt0⟩ := hJzAt.get0
          have hOffLt : ctCode.length + jmpLen < 2048 := by
            have hT : ctCode.length ≤ exprMaxLen thn := compileExpr_len_le (pc1 + jzLen) thn
            have : exprMaxLen thn + jmpLen < 2048 := by
              unfold useExtJz at hExt; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExt; omega
            omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 (.jzFwd (ctCode.length + jmpLen)) hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.jzFwd (ctCode.length + jmpLen)) hRunC hpc1 hAt0
          have hdiv : (10 * 2048 + (ctCode.length + jmpLen)) / 2048 = 10 := by omega
          have hmod : (10 * 2048 + (ctCode.length + jmpLen)) % 2048 = ctCode.length + jmpLen := by omega
          simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, show st1.sp - 1 = st.sp by omega, hwEq,
            beq_self_eq_true, ↓reduceIte] at hStep
          exact ⟨hSafe, by rw [hStep, hPc1Eq]; congr 1; simp [pc2, jzLen, hExt, Nat.add_assoc]⟩
      let st2 := vmRun wire code fnTable prog.consts 1 st1
      have hSt2Eq : st2 = { st1 with pc := pc2 + jmpLen, sp := st.sp } := hJzStep.2
      have hSt2Run : st2.running = true := by rw [hSt2Eq]; exact hRunC
      have hSt2Pc  : st2.pc = pc2 + jmpLen := by rw [hSt2Eq]
      have hSt2Sp  : st2.sp = st.sp := by rw [hSt2Eq]
      have hSt2Fp  : st2.fp = st.fp := by rw [hSt2Eq]; exact hFpC
      have hSt2Csp : st2.csp = st.csp := by rw [hSt2Eq]; exact hCspC
      have hSt2Hp  : st2.hp = st1.hp := by rw [hSt2Eq]
      have hSt2Mem : st2.mem = st1.mem := by rw [hSt2Eq]
      have hStack2 : StackRel st2.mem st2.hp st2.fp frame := by
        rw [hSt2Mem, hSt2Hp, hSt2Fp]
        exact hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMpC)
      have hCodeE' : CodeAt code st2.pc (compileExpr st2.pc els) := by
        rw [hSt2Pc]; exact hCodeE
      obtain ⟨hSafeE, hRunE, hPcE, hSpE, hFpE, hCspE, hHpE, hMpE, hValE⟩ :=
        compileExpr_sound hspec he st2 hSt2Run hCodeE'
          (by rw [hSt2Sp, hSt2Fp]; exact hSpEq) hStack2
          (by omega) (by omega) (by omega)
      have hRunSt2 : vmRun wire code fnTable prog.consts (cc.steps + 1) st = st2 := by rw [vmRun_add]
      have hRunFin : vmRun wire code fnTable prog.consts (cc.steps + 1 + ce.steps) st =
          vmRun wire code fnTable prog.consts ce.steps st2 := by rw [vmRun_add, hRunSt2]
      refine ⟨safe_append (safe_append hSafeC (safe_one hJzStep.1)) (by rw [hRunSt2]; exact hSafeE), ?_⟩
      rw [hRunFin]
      rw [hSt2Mem, hSt2Sp, hSt2Csp, hSt2Hp] at hMpE
      rw [hSt2Sp] at hValE
      have hTotLen : ((((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])) ++ ceCode).length =
          ccCode.length + jzLen + ctCode.length + jmpLen + ceCode.length := by
        rw [List.length_append, List.length_append, List.length_append, List.length_append, hJzLenEq, hJmpLenEq]
      refine ⟨hRunE, ?_, by omega, by omega, by omega, by omega,
        hMpC.trans hMpE (Nat.le_refl _) (Nat.le_refl _) (by omega), hValE⟩
      rw [hPcE, hSt2Pc]
      change pc2 + jmpLen + ceCode.length = st.pc + ((((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc2 + jmpLen)] : List VmInstr) else [VmInstr.jzFwd (ctCode.length + jmpLen)])) ++ ctCode) ++ (if useExtJmp = true then ([VmInstr.jmpExt, VmInstr.raw (pc2 + jmpLen + ceCode.length)] : List VmInstr) else [VmInstr.jmpFwd ceCode.length])) ++ ceCode).length
      rw [hTotLen]; omega
    | .call _ fnIdx args vs res ca cb hf har ha hb => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      obtain ⟨hSafeA, hRunA, hPcA, hSpA, hFpA, hCspA, hHpA, hMpA, hValsA⟩ :=
        compileArgs_sound hspec ha st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts ca.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts ca.steps st = st1 := rfl
      rw [h_st1_eq] at hRunA hPcA hSpA hFpA hCspA hHpA hMpA hValsA
      have hOpAt : CodeAt code st1.pc [.call fnIdx] := by rw [hPcA]; exact hCode.append_right
      obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
      obtain ⟨entryPc, hEntLt, hAr11, hFnEntry, hBodyAt⟩ := hspec.fn_at fnIdx hf
      have hfTbl : fnIdx < fnTable.length := by rw [hspec.fn_len]; exact hf
      obtain ⟨hEntPc, hEntAr⟩ := fnEntry_pack entryPc (prog.fns[fnIdx]'hf).arity hEntLt (by omega)
      have hFnLt1024 : fnIdx < 1024 := by have := hspec.fn_len_le; unfold FN_MAX at this; omega
      have hSafeCall := vmStepSafe_of_inst code fnTable prog.consts st1 (.call fnIdx) hRunA hpc1 hAt1
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
        ⟨hfTbl, by rw [hFnEntry, hEntAr]; omega, by omega⟩
      have hStepCall := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.call fnIdx) hRunA hpc1 hAt1
      have hdiv : (15 * 2048 + fnIdx) / 2048 = 15 := by omega
      have hmod : (15 * 2048 + fnIdx) % 2048 = fnIdx := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, List.getElem?_eq_getElem hfTbl, Option.getD_some,
        hFnEntry, hEntPc, hEntAr] at hStepCall
      let st2 := vmRun wire code fnTable prog.consts 1 st1
      have hSt2Eq : st2 = { st1 with
          pc := entryPc, fp := st.sp, csp := st.csp + 1,
          mem := memWrite64 (memWrite64 st1.mem (cspAddr st.csp) (BitVec.ofNat 64 (st1.pc + 1)))
                   (cspAddr st.csp + 8#64) (spAddr st.fp) } := by
        show vmStepSpec wire code fnTable prog.consts st1 = _
        rw [hStepCall, hFpA, hCspA]; congr 1; omega
      have hMpCall : MemPreserved st1.mem st2.mem SP_MAX_WORDS st.csp HEAP_MAX_WORDS := by
        rw [hSt2Eq]; dsimp only
        exact (MemPreserved.write_csp0 st1.mem st.csp _ (by omega)).trans
          (MemPreserved.write_csp1 _ st.csp _ (by omega)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hNetA := ha.netAlloc_le_peakHp
      have hStack2 : StackRel st2.mem st2.hp st2.fp (vs.map some) := by
        rw [show st2.hp = st1.hp by rw [hSt2Eq], show st2.fp = st.sp by rw [hSt2Eq]]
        apply StackRel.of_vals vs
        intro i hi
        have hVi := hValsA i hi
        rw [← hMpCall.sp_ok (st.sp + i) (by have := ha.length_eq; omega)]
        exact hVi.of_memPreserved (Nat.le_refl _) (hMpCall.mono (Nat.le_refl _) (Nat.le_refl _) (by unfold HEAP_BUDGET at hHpB; omega))
      have hRetSlot : memRead64 st2.mem (cspAddr st.csp) = BitVec.ofNat 64 (st1.pc + 1) ∧
          memRead64 st2.mem (cspAddr st.csp + 8#64) = spAddr st.fp := by
        rw [hSt2Eq]; dsimp only
        have hNe : wordIdx (cspAddr st.csp) ≠ wordIdx (cspAddr st.csp + 8#64) := by
          rw [wordIdx_cspAddr0 st.csp (by omega), wordIdx_cspAddr1 st.csp (by omega)]; omega
        exact ⟨by rw [memRead64_memWrite64, if_neg hNe, memRead64_memWrite64, if_pos rfl],
               by rw [memRead64_memWrite64, if_pos rfl]⟩
      have hRetPcLt : st1.pc + 1 < 65536 := by
        have hC1 := hCode.1; have hC2 := hspec.code_len_lt; simp at hC1; unfold BC_MAX_OPS at hC2; omega
      have hSt2Sp : st2.sp = st2.fp + (vs.map some).length := by
        rw [hSt2Eq]; dsimp only; have := ha.length_eq; rw [List.length_map, this, hSpA]
      have hSt2Csp : st2.csp = st.csp + 1 := by rw [hSt2Eq]
      have hSt2Fp : st2.fp = st.sp := by rw [hSt2Eq]
      have hSt2Hp : st2.hp = st1.hp := by rw [hSt2Eq]
      obtain ⟨hSafeB, hRunB, hPcB, hSpB', hFpB, hCspB', hHpB', hMpB, hValB⟩ :=
        compileTail_sound hspec hb st2 (by rw [hSt2Eq]; exact hRunA) (by rw [hSt2Eq]; exact hBodyAt)
          hSt2Sp hStack2 (st1.pc + 1) st.fp hRetPcLt (by omega)
          (by omega) (by rw [hSt2Csp]; simpa using hRetSlot.1) (by rw [hSt2Csp]; simpa using hRetSlot.2)
          (by omega) (by omega) (by omega)
      refine ⟨safe_append (safe_append hSafeA (safe_one hSafeCall)) (by rw [vmRun_add]; exact hSafeB), ?_⟩
      rw [vmRun_add, vmRun_add]
      have hMpCall' : MemPreserved st1.mem st2.mem st.sp st.csp st1.hp :=
        hMpCall.mono (by omega) (Nat.le_refl _) (by unfold HEAP_BUDGET at hHpB; omega)
      have hMpB' : MemPreserved st2.mem (vmRun wire code fnTable prog.consts cb.steps st2).mem st.sp st.csp st.hp := by
        rw [hSt2Fp, hSt2Csp, hSt2Hp] at hMpB
        exact hMpB.mono (Nat.le_refl _) (by omega) (by omega)
      have hMpAll : MemPreserved st.mem (vmRun wire code fnTable prog.consts cb.steps st2).mem st.sp st.csp st.hp :=
        (hMpA.trans hMpCall' (Nat.le_refl _) (Nat.le_refl _) (by omega)).trans hMpB' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨hRunB, by rw [hPcB, hPcA]; simp [Nat.add_assoc], by rw [hSpB', hSt2Fp], hFpB,
        by rw [hCspB', hSt2Csp]; simp, by rw [hHpB', hSt2Hp]; omega, hMpAll,
        by rw [hSt2Fp] at hValB; exact hValB⟩
    | .mkClo _ fnIdx caps capVals cc hf hcap hc => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNetC := hc.netAlloc_le_peakHp
      have hCodeLit := hCode.append_left.append_left
      have hCodeCaps := hCode.append_left.append_right
      have hCodeMk := hCode.append_right
      obtain ⟨hpc0, hAt0⟩ := hCodeLit.get0
      have hFnLt : fnIdx < FN_MAX := by have := hspec.fn_len_le; have := hspec.fn_len; omega
      have hSafe0 := vmStepSafe_of_inst code fnTable prog.consts st (.lit fnIdx) hrun hpc0 hAt0
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep0 := vmStepSpec_of_inst wire code fnTable prog.consts st (.lit fnIdx) hrun hpc0 hAt0
      have hdiv0 : (1 * 2048 + fnIdx) / 2048 = 1 := by unfold FN_MAX at hFnLt; omega
      have hmod0 : (1 * 2048 + fnIdx) % 2048 = fnIdx := by unfold FN_MAX at hFnLt; omega
      simp only [VmInstr.encode, encodeHalfword, hdiv0, hmod0] at hStep0
      let st1 := vmRun wire code fnTable prog.consts 1 st
      have hSt1Eq : st1 = { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (BitVec.ofNat 64 fnIdx) } := hStep0
      have hMp0 : MemPreserved st.mem st1.mem st.sp st.csp st.hp := by
        rw [hSt1Eq]; exact mp_write_sp st.mem st.sp st.sp st.csp st.hp _ (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [none]) := by
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by rw [hSt1Eq]; exact Nat.le_refl _) (by rw [← hSpEq]; exact hMp0)
        rw [show st1.fp = st.fp by rw [hSt1Eq]]
        exact hS.push_none
      obtain ⟨hSafeC, hRunC, hPcC, hSpC, hFpC, hCspC, hHpC, hMpC, hValsC⟩ :=
        compileArgs_sound hspec hc st1 (by rw [hSt1Eq]; exact hrun)
          (by rw [hSt1Eq]; simpa using hCodeCaps) (by rw [hSt1Eq]; simp [hSpEq, Nat.add_assoc]) hStack1
          (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega)
      let st2 := vmRun wire code fnTable prog.consts cc.steps st1
      have h_st2_eq : vmRun wire code fnTable prog.consts cc.steps st1 = st2 := rfl
      rw [h_st2_eq] at hRunC hPcC hSpC hFpC hCspC hHpC hMpC hValsC
      let k := caps.length
      have hOpAt : CodeAt code st2.pc [.mkClo k] := by
        rw [hPcC, hSt1Eq]; simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hCodeMk
      obtain ⟨hpc2, hAt2⟩ := hOpAt.get0
      have hSp2Eq : st2.sp = st.sp + 1 + k := by rw [hSpC, hSt1Eq]
      have hSafeMk := vmStepSafe_of_inst code fnTable prog.consts st2 (.mkClo k) hRunC hpc2 hAt2
        (by omega) (by rw [hFpC, hSt1Eq]; dsimp only; omega)
        (by rw [hCspC, hSt1Eq]; dsimp only; omega) (by rw [hHpC, hSt1Eq]; dsimp only; unfold HEAP_BUDGET at hHpB; omega)
        ⟨by omega, by rw [hHpC, hSt1Eq]; dsimp only; unfold HEAP_BUDGET at hHpB; omega, hcap⟩
      have hStepMk := vmStepSpec_of_inst wire code fnTable prog.consts st2 (.mkClo k) hRunC hpc2 hAt2
      have hdiv2 : (18 * 2048 + k) / 2048 = 18 := by omega
      have hmod2 : (18 * 2048 + k) % 2048 = k := by omega
      simp only [VmInstr.encode, encodeHalfword, hdiv2, hmod2] at hStepMk
      refine ⟨safe_append (safe_append (safe_one hSafe0) hSafeC) (safe_one (by rw [vmRun_add]; exact hSafeMk)), ?_⟩
      rw [vmRun_add, vmRun_add]; dsimp only [vmRun]
      rw [show vmRun wire code fnTable prog.consts cc.steps (vmStepSpec wire code fnTable prog.consts st) = st2 from rfl, hStepMk]
      dsimp only
      have hBase : st2.sp - (k + 1) = st.sp := by omega
      rw [hBase]
      have hFnW : memRead64 st2.mem (spAddr st.sp) = BitVec.ofNat 64 fnIdx := by
        rw [← hMpC.sp_ok st.sp (by rw [hSt1Eq]; dsimp only; omega), hSt1Eq]
        dsimp only; rw [memRead64_memWrite64, if_pos rfl]
      rw [hFnW]
      let m1 := memWrite64 st2.mem (hpAddr st2.hp) (BitVec.ofNat 64 fnIdx)
      let m2 := memWrite64 m1 (hpAddr (st2.hp + 1)) (BitVec.ofNat 64 k)
      let m3 := copyWordsSpec m2 (HEAP_BASE + 8 * (st2.hp + 2)) (SP_BASE + 8 * (st.sp + 1)) k
      let m4 := memWrite64 m3 (spAddr st.sp) (hpAddr st2.hp)
      have hHp2B : st2.hp + k + 2 ≤ HEAP_MAX_WORDS := by rw [hHpC, hSt1Eq]; dsimp only; unfold HEAP_BUDGET at hHpB; omega
      have hMp_m1 := MemPreserved.write_hp st2.mem st2.hp (BitVec.ofNat 64 fnIdx) (by omega)
      have hMp_m2 := MemPreserved.write_hp m1 (st2.hp + 1) (BitVec.ofNat 64 k) (by omega)
      have hMp_m3 := MemPreserved.copy_hp m2 (st2.hp + 2) (SP_BASE + 8 * (st.sp + 1)) k (by omega)
      have hMp_m4 := MemPreserved.write_sp m3 st.sp (hpAddr st2.hp) (by omega)
      have hMpMk : MemPreserved st2.mem m4 st.sp st.csp st2.hp :=
        (((hMp_m1.mono (by omega) (by omega) (Nat.le_refl _)).trans
          (hMp_m2.mono (by omega) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)).trans
          (hMp_m3.mono (by omega) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)).trans
          (hMp_m4.mono (Nat.le_refl _) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hFnRead : memRead64 m4 (hpAddr st2.hp) = BitVec.ofNat 64 fnIdx := by
        rw [← hMp_m4.hp_ok st2.hp (by omega), ← hMp_m3.hp_ok st2.hp (by omega),
            ← hMp_m2.hp_ok st2.hp (by omega), memRead64_memWrite64, if_pos rfl]
      have hCntRead : memRead64 m4 (hpAddr (st2.hp + 1)) = BitVec.ofNat 64 capVals.length := by
        rw [hc.length_eq, ← hMp_m4.hp_ok (st2.hp + 1) (by omega),
            ← hMp_m3.hp_ok (st2.hp + 1) (by omega), memRead64_memWrite64, if_pos rfl]
      have hCapsRel : ValListRel m4 (st2.hp + k + 2) (st2.hp + 2) capVals := by
        apply ValListRel.of_getElem
        intro i hi
        have hRead : memRead64 m4 (hpAddr (st2.hp + 2 + i)) = memRead64 st2.mem (spAddr (st.sp + 1 + i)) := by
          rw [← hMp_m4.hp_ok (st2.hp + 2 + i) (by have := hc.length_eq; omega)]
          have hAddrH : hpAddr (st2.hp + 2 + i) = BitVec.ofNat 64 (HEAP_BASE + 8 * (st2.hp + 2) + 8 * i) := by
            unfold hpAddr; congr 1; omega
          have hAddrS : BitVec.ofNat 64 (SP_BASE + 8 * (st.sp + 1) + 8 * i) = spAddr (st.sp + 1 + i) := by
            unfold spAddr; congr 1; omega
          rw [hAddrH, memRead64_copyWordsSpec_at m2 (HEAP_BASE + 8 * (st2.hp + 2)) (SP_BASE + 8 * (st.sp + 1)) k
            (by unfold HEAP_BASE; omega) (by unfold SP_BASE; omega)
            (by unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
            (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
            (fun a b _ _ => by unfold HEAP_BASE SP_BASE SP_MAX_WORDS at *; omega) i (by have := hc.length_eq; omega),
            hAddrS, ← hMp_m2.sp_ok (st.sp + 1 + i) (by have := hc.length_eq; omega),
            ← hMp_m1.sp_ok (st.sp + 1 + i) (by have := hc.length_eq; omega)]
        rw [hRead]
        have hVi := hValsC i hi
        rw [hSt1Eq] at hVi
        exact hVi.of_memPreserved (by omega) hMpMk
      have hMp0C := hMp0.trans (hMpC.mono (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega))
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨hRunC, by rw [hPcC, hSt1Eq]; simp [List.length_append]; omega, rfl,
        by rw [hFpC, hSt1Eq], by rw [hCspC, hSt1Eq], by rw [hHpC, hSt1Eq]; dsimp only; omega,
        hMp0C.trans hMpMk (Nat.le_refl _) (Nat.le_refl _) (by rw [hHpC, hSt1Eq]; dsimp only; omega),
        by rw [memRead64_memWrite64, if_pos rfl]
           exact .clo fnIdx capVals st2.hp hFnLt (by rw [hc.length_eq]; exact hcap) (by rw [hc.length_eq]; omega)
             hFnRead hCntRead hCapsRel⟩
    | .apply _ fn args fnIdx caps argVals res cf ca cb hge1 hle2 hfnE hargs hf hcap har hb => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNetF := hfnE.netAlloc_le_peakHp
      have hNetA := hargs.netAlloc_le_peakHp
      have hCodeFA := hCode.append_left
      obtain ⟨hSafeF, hRunF, hPcF, hSpF, hFpF, hCspF, hHpF, hMpF, hValF⟩ :=
        compileExpr_sound hspec hfnE st hrun hCodeFA.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts cf.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts cf.steps st = st1 := rfl
      rw [h_st1_eq] at hRunF hPcF hSpF hFpF hCspF hHpF hMpF hValF
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [none]) := by
        rw [hFpF]
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMpF)
        exact hS.push_none
      obtain ⟨hSafeA, hRunA, hPcA, hSpA, hFpA, hCspA, hHpA, hMpA, hValsA⟩ :=
        compileArgs_sound hspec hargs st1 hRunF (by rw [hPcF]; exact hCodeFA.append_right)
          (by simp [hSpF, hFpF, hSpEq, Nat.add_assoc]) hStack1 (by omega) (by omega) (by omega)
      let st2 := vmRun wire code fnTable prog.consts ca.steps st1
      have h_st2_eq : vmRun wire code fnTable prog.consts ca.steps st1 = st2 := rfl
      rw [h_st2_eq] at hRunA hPcA hSpA hFpA hCspA hHpA hMpA hValsA
      let argc := args.length
      have hOpAt : CodeAt code st2.pc [.apply argc] := by
        rw [hPcA, hPcF]; simpa [List.length_append, Nat.add_assoc] using hCode.append_right
      obtain ⟨hpc2, hAt2⟩ := hOpAt.get0
      have hCloVal : ValRel st2.mem st2.hp (.clo fnIdx caps) (memRead64 st2.mem (spAddr st.sp)) := by
        rw [← hMpA.sp_ok st.sp (by omega)]
        exact hValF.of_memPreserved (by omega) hMpA
      obtain ⟨entryPc, hEntLt, hAr11, hFnEntry, hBodyAt⟩ := hspec.fn_at fnIdx hf
      have hfTbl : fnIdx < fnTable.length := by rw [hspec.fn_len]; exact hf
      have hFnLt : fnIdx < FN_MAX := by have := hspec.fn_len_le; omega
      obtain ⟨hSafeApp, hRun3, hPc3, hSp3, hFp3, hCsp3, hHp3, hMpApp, hStack3, hRetPc3, hRetFp3⟩ :=
        step_apply_ok wire code fnTable prog.consts st2 hRunA st.sp st.fp st.csp
          (hFpA.trans hFpF) (hCspA.trans hCspF) argc hge1 hle2 (by omega) hpc2 hAt2
          fnIdx entryPc (prog.fns[fnIdx]'hf).arity caps argVals hargs.length_eq
          hfTbl hFnLt hEntLt hAr11 hFnEntry hCloVal
          (fun i hi => by have := hValsA i hi; rw [hSpF] at this; exact this)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      let st3 := vmRun wire code fnTable prog.consts 1 st2
      have h_st3_eq : vmStepSpec wire code fnTable prog.consts st2 = st3 := rfl
      rw [h_st3_eq] at hRun3 hPc3 hSp3 hFp3 hCsp3 hHp3 hMpApp hStack3 hRetPc3 hRetFp3
      have hRetPcLt : st2.pc + 1 < 65536 := by
        have hC1 := hCode.1; have hC2 := hspec.code_len_lt; simp [List.length_append] at hC1; unfold BC_MAX_OPS at hC2; omega
      obtain ⟨hSafeB, hRunB, hPcB, hSpB', hFpB, hCspB', hHpB', hMpB, hValB⟩ :=
        compileTail_sound hspec hb st3 hRun3 (by rw [hPc3]; exact hBodyAt)
          (by rw [hSp3, hFp3]; have := hargs.length_eq; simp [this, argc, Nat.add_assoc]) hStack3
          (st2.pc + 1) st.fp hRetPcLt (by omega)
          (by omega) (by rw [hCsp3]; simpa using hRetPc3) (by rw [hCsp3]; simpa using hRetFp3)
          (by omega) (by omega) (by omega)
      have hSt2Run : vmRun wire code fnTable prog.consts (cf.steps + ca.steps) st = st2 := by rw [vmRun_add]
      have hSt3Run : vmRun wire code fnTable prog.consts (cf.steps + ca.steps + 1) st = st3 := by rw [vmRun_add, hSt2Run]
      have hFinRun : vmRun wire code fnTable prog.consts (cf.steps + ca.steps + 1 + cb.steps) st =
          vmRun wire code fnTable prog.consts cb.steps st3 := by rw [vmRun_add, hSt3Run]
      refine ⟨safe_append (safe_append (safe_append hSafeF hSafeA) (safe_one (by rw [hSt2Run]; exact hSafeApp))) (by rw [hSt3Run]; exact hSafeB), ?_⟩
      rw [hFinRun]
      have hMpFA := hMpF.trans (hMpA.mono (by omega) (by omega) (by omega)) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hMpFAApp : MemPreserved st.mem st3.mem st.sp st.csp st.hp :=
        hMpFA.trans hMpApp (Nat.le_refl _) (Nat.le_refl _) (by omega)
      have hMpB' : MemPreserved st3.mem (vmRun wire code fnTable prog.consts cb.steps st3).mem st.sp st.csp st.hp := by
        rw [hFp3, hCsp3, hHp3] at hMpB
        exact hMpB.mono (Nat.le_refl _) (by omega) (by omega)
      have hMpAll := hMpFAApp.trans hMpB' (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨hRunB, by rw [hPcB, hPcA, hPcF]; simp [List.length_append, Nat.add_assoc],
        by rw [hSpB', hFp3], hFpB, by rw [hCspB', hCsp3]; simp,
        by rw [hHpB', hHp3]; omega, hMpAll, by rw [hFp3] at hValB; exact hValB⟩
    | .arenaWord _ body w cb hb => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNetB := hb.netAlloc_le_peakHp
      have hCodeMk := hCode.append_left.append_left
      have hCodeB := hCode.append_left.append_right
      have hCodeRs := hCode.append_right
      obtain ⟨hpc0, hAt0⟩ := hCodeMk.get0
      have hSafe0 := vmStepSafe_of_inst code fnTable prog.consts st .markHp hrun hpc0 hAt0
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep0 := vmStepSpec_of_inst wire code fnTable prog.consts st .markHp hrun hpc0 hAt0
      have hEnc0 : VmInstr.markHp.encode = 20 * 2048 := rfl
      have hdiv0 : (20 * 2048) / 2048 = 20 := rfl
      simp only [hEnc0, hdiv0] at hStep0
      let st1 := vmRun wire code fnTable prog.consts 1 st
      have hSt1Eq : st1 = { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (hpAddr st.hp) } := hStep0
      have hMp0 : MemPreserved st.mem st1.mem st.sp st.csp st.hp := by
        rw [hSt1Eq]; exact mp_write_sp st.mem st.sp st.sp st.csp st.hp (hpAddr st.hp) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [none]) := by
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by rw [hSt1Eq]; exact Nat.le_refl _) (by rw [← hSpEq]; exact hMp0)
        rw [show st1.fp = st.fp by rw [hSt1Eq]]
        exact hS.push_none
      obtain ⟨hSafeB, hRunB, hPcB, hSpB', hFpB, hCspB', hHpB', hMpB, hValB⟩ :=
        compileExpr_sound hspec hb st1 (by rw [hSt1Eq]; exact hrun)
          (by rw [hSt1Eq]; simpa using hCodeB) (by rw [hSt1Eq]; simp [hSpEq, Nat.add_assoc]) hStack1
          (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega)
      let st2 := vmRun wire code fnTable prog.consts cb.steps st1
      have h_st2_eq : vmRun wire code fnTable prog.consts cb.steps st1 = st2 := rfl
      rw [h_st2_eq] at hRunB hPcB hSpB' hFpB hCspB' hHpB' hMpB hValB
      have hOpAt : CodeAt code st2.pc [.restoreHp 0] := by
        rw [hPcB, hSt1Eq]; simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hCodeRs
      obtain ⟨hpc2, hAt2⟩ := hOpAt.get0
      have hSavedRead : memRead64 st2.mem (spAddr st.sp) = hpAddr st.hp := by
        rw [← hMpB.sp_ok st.sp (by rw [hSt1Eq]; dsimp only; omega), hSt1Eq]
        dsimp only; rw [memRead64_memWrite64, if_pos rfl]
      have hValRead : memRead64 st2.mem (spAddr (st.sp + 1)) = w := by
        rw [← show st1.sp = st.sp + 1 by rw [hSt1Eq]]; exact hValB.word_eq
      obtain ⟨hSafeRs, hRun3, hPc3, hSp3, hFp3, hCsp3, hHp3, hMpRs, hVal3⟩ :=
        step_restoreWord_ok wire code fnTable prog.consts st2 hRunB st.sp st.hp w
          (by rw [hSpB', hSt1Eq]) hpc2 hAt2 hSavedRead hValRead
          (by omega) (by rw [hFpB, hSt1Eq]; dsimp only; omega)
          (by rw [hCspB', hSt1Eq]; dsimp only; omega) (by rw [hHpB', hSt1Eq]; dsimp only; omega) (by omega)
      have hRunSt2 : vmRun wire code fnTable prog.consts (1 + cb.steps) st = st2 := by rw [vmRun_add]
      have hRunFin : vmRun wire code fnTable prog.consts (1 + cb.steps + 1) st = vmStepSpec wire code fnTable prog.consts st2 := by
        rw [vmRun_add, hRunSt2]; rfl
      refine ⟨safe_append (safe_append (safe_one hSafe0) hSafeB) (safe_one (by rw [hRunSt2]; exact hSafeRs)), ?_⟩
      rw [hRunFin]
      have hMp0B : MemPreserved st.mem st2.mem st.sp st.csp st.hp :=
        hMp0.trans (hMpB.mono (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega))
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hMpAll := hMp0B.trans (by rw [hCspB', hSt1Eq] at hMpRs; exact hMpRs) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨hRun3, by rw [hPc3, hPcB, hSt1Eq]; simp [List.length_append]; omega, hSp3,
        by rw [hFp3, hFpB, hSt1Eq], by rw [hCsp3, hCspB', hSt1Eq], by rw [hHp3]; omega, hMpAll, hVal3⟩
    | .arenaDigest _ body w0 w1 w2 w3 cb hb => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExpr] at hCode ⊢
      have hNetB := hb.netAlloc_le_peakHp
      have hCodeMk := hCode.append_left.append_left
      have hCodeB := hCode.append_left.append_right
      have hCodeRs := hCode.append_right
      obtain ⟨hpc0, hAt0⟩ := hCodeMk.get0
      have hSafe0 := vmStepSafe_of_inst code fnTable prog.consts st .markHp hrun hpc0 hAt0
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
      have hStep0 := vmStepSpec_of_inst wire code fnTable prog.consts st .markHp hrun hpc0 hAt0
      have hEnc0 : VmInstr.markHp.encode = 20 * 2048 := rfl
      have hdiv0 : (20 * 2048) / 2048 = 20 := rfl
      simp only [hEnc0, hdiv0] at hStep0
      let st1 := vmRun wire code fnTable prog.consts 1 st
      have hSt1Eq : st1 = { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 st.mem (spAddr st.sp) (hpAddr st.hp) } := hStep0
      have hMp0 : MemPreserved st.mem st1.mem st.sp st.csp st.hp := by
        rw [hSt1Eq]; exact mp_write_sp st.mem st.sp st.sp st.csp st.hp (hpAddr st.hp) (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [none]) := by
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by rw [hSt1Eq]; exact Nat.le_refl _) (by rw [← hSpEq]; exact hMp0)
        rw [show st1.fp = st.fp by rw [hSt1Eq]]
        exact hS.push_none
      obtain ⟨hSafeB, hRunB, hPcB, hSpB', hFpB, hCspB', hHpB', hMpB, hValB⟩ :=
        compileExpr_sound hspec hb st1 (by rw [hSt1Eq]; exact hrun)
          (by rw [hSt1Eq]; simpa using hCodeB) (by rw [hSt1Eq]; simp [hSpEq, Nat.add_assoc]) hStack1
          (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega)
      let st2 := vmRun wire code fnTable prog.consts cb.steps st1
      have h_st2_eq : vmRun wire code fnTable prog.consts cb.steps st1 = st2 := rfl
      rw [h_st2_eq] at hRunB hPcB hSpB' hFpB hCspB' hHpB' hMpB hValB
      have hOpAt : CodeAt code st2.pc [.restoreHp 1] := by
        rw [hPcB, hSt1Eq]; simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using hCodeRs
      obtain ⟨hpc2, hAt2⟩ := hOpAt.get0
      have hSavedRead : memRead64 st2.mem (spAddr st.sp) = hpAddr st.hp := by
        rw [← hMpB.sp_ok st.sp (by rw [hSt1Eq]; dsimp only; omega), hSt1Eq]
        dsimp only; rw [memRead64_memWrite64, if_pos rfl]
      obtain ⟨hSafeRs, hRun3, hPc3, hSp3, hFp3, hCsp3, hHp3, hMpRs, hVal3⟩ :=
        step_restoreDigest_ok wire code fnTable prog.consts st2 hRunB st.sp st.hp w0 w1 w2 w3
          (by rw [hSpB', hSt1Eq]) hpc2 hAt2 hSavedRead
          (by rw [← show st1.sp = st.sp + 1 by rw [hSt1Eq]]; exact hValB)
          (by omega) (by rw [hFpB, hSt1Eq]; dsimp only; omega)
          (by rw [hCspB', hSt1Eq]; dsimp only; omega) (by rw [hHpB', hSt1Eq]; dsimp only; omega) (by omega)
      have hRunSt2 : vmRun wire code fnTable prog.consts (1 + cb.steps) st = st2 := by rw [vmRun_add]
      have hRunFin : vmRun wire code fnTable prog.consts (1 + cb.steps + 1) st = vmStepSpec wire code fnTable prog.consts st2 := by
        rw [vmRun_add, hRunSt2]; rfl
      refine ⟨safe_append (safe_append (safe_one hSafe0) hSafeB) (safe_one (by rw [hRunSt2]; exact hSafeRs)), ?_⟩
      rw [hRunFin]
      have hMp0B : MemPreserved st.mem st2.mem st.sp st.csp st.hp :=
        hMp0.trans (hMpB.mono (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega) (by rw [hSt1Eq]; dsimp only; omega))
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      have hMpAll := hMp0B.trans (by rw [hCspB', hSt1Eq] at hMpRs; exact hMpRs) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      exact ⟨hRun3, by rw [hPc3, hPcB, hSt1Eq]; simp [List.length_append]; omega, hSp3,
        by rw [hFp3, hFpB, hSt1Eq], by rw [hCsp3, hCspB', hSt1Eq], hHp3, hMpAll, hVal3⟩

  /-- Soundness of tail `compileTail`: returns to `(retPc, callerFp)` with `sp = st.fp + 1`,
      `csp = st.csp - 1`, `ValRel` of `res` at `spAddr st.fp`, and preserves memory below `(st.fp, st.csp, st.hp)`. -/
  theorem compileTail_sound {wire prog code fnTable frame e res c}
      (hspec : CompiledProgSpec prog code fnTable)
      (heval : EvalT wire prog frame e res c) :
      ∀ (st : VmState)
        (hrun : st.running = true)
        (hCode : CodeAt code st.pc (compileTail st.pc e))
        (hSpEq : st.sp = st.fp + frame.length)
        (hStack : StackRel st.mem st.hp st.fp frame)
        (retPc callerFp : Nat) (hRetLt : retPc < 65536) (hCallerFp : callerFp ≤ SP_MAX_WORDS)
        (hCsp1 : 1 ≤ st.csp)
        (hCspPc : memRead64 st.mem (cspAddr (st.csp - 1)) = BitVec.ofNat 64 retPc)
        (hCspFp : memRead64 st.mem (cspAddr (st.csp - 1) + 8#64) = spAddr callerFp)
        (hSpB : st.fp + c.peakSp ≤ SP_MAX_WORDS)
        (hCspB : st.csp + c.peakCsp ≤ CSP_MAX_FRAMES)
        (hHpB : st.hp + c.peakHp ≤ HEAP_BUDGET),
        (∀ k < c.steps, VmStepSafe code fnTable prog.consts (vmRun wire code fnTable prog.consts k st)) ∧
        let st' := vmRun wire code fnTable prog.consts c.steps st
        st'.running = true ∧
        st'.pc = retPc ∧
        st'.sp = st.fp + 1 ∧
        st'.fp = callerFp ∧
        st'.csp = st.csp - 1 ∧
        st'.hp = st.hp + c.netAlloc ∧
        MemPreserved st.mem st'.mem st.fp st.csp st.hp ∧
        ValRel st'.mem st'.hp res (memRead64 st'.mem (spAddr st.fp)) :=
    match heval with
    | .ret _ e v ce hnot he => by
      intro st hrun hCode hSpEq hStack retPc callerFp hRetLt hCallerFp hCsp1 hCspPc hCspFp hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      have hNetE := he.netAlloc_le_peakHp
      have hPsE := he.peakSp_pos
      have hTailEq : compileTail st.pc e = compileExpr st.pc e ++ [.ret] := by
        cases e <;> simp [isTailCtrl] at hnot <;> simp only [compileTail]
      rw [hTailEq] at hCode
      obtain ⟨hSafeE, hRunE, hPcE, hSpE, hFpE, hCspE, hHpE, hMpE, hValE⟩ :=
        compileExpr_sound hspec he st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts ce.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts ce.steps st = st1 := rfl
      rw [h_st1_eq] at hRunE hPcE hSpE hFpE hCspE hHpE hMpE hValE
      have hOpAt : CodeAt code st1.pc [.ret] := by rw [hPcE]; exact hCode.append_right
      obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
      have hCspPc1 : memRead64 st1.mem (cspAddr (st.csp - 1)) = BitVec.ofNat 64 retPc :=
        (hMpE.csp_ok (st.csp - 1) (by omega)).1.symm.trans hCspPc
      have hCspFp1 : memRead64 st1.mem (cspAddr (st.csp - 1) + 8#64) = spAddr callerFp :=
        (hMpE.csp_ok (st.csp - 1) (by omega)).2.symm.trans hCspFp
      have hSafeRet := vmStepSafe_of_inst code fnTable prog.consts st1 .ret hRunE hpc1 hAt1
        (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
        ⟨by omega, by omega, by omega, callerFp, hCallerFp, by rw [hCspE]; exact hCspFp1⟩
      have hStepRet := vmStepSpec_of_inst wire code fnTable prog.consts st1 .ret hRunE hpc1 hAt1
      have hEnc : VmInstr.ret.encode = 16 * 2048 := rfl
      have hdiv : (16 * 2048) / 2048 = 16 := rfl
      have hSub1 : st1.sp - 1 = st.sp := by omega
      simp only [hEnc, hdiv, hSub1] at hStepRet
      refine ⟨safe_append hSafeE (safe_one hSafeRet), ?_⟩
      rw [vmRun_add]; dsimp only [vmRun]
      rw [hStepRet, hFpE, hCspE]
      have hMpRet := mp_write_sp st1.mem st.fp st.fp st.csp st1.hp (memRead64 st1.mem (spAddr st.sp))
        (by omega) (Nat.le_refl _) (by omega) (by unfold HEAP_BUDGET at hHpB; omega)
      have hCspPc2 : (memRead64 (memWrite64 st1.mem (spAddr st.fp) (memRead64 st1.mem (spAddr st.sp))) (cspAddr (st.csp - 1))).toNat = retPc := by
        rw [← (hMpRet.csp_ok (st.csp - 1) (by omega)).1, hCspPc1]; simp [BitVec.toNat_ofNat]; omega
      have hCspFp2 : ((memRead64 (memWrite64 st1.mem (spAddr st.fp) (memRead64 st1.mem (spAddr st.sp))) (cspAddr (st.csp - 1) + 8#64)).toNat - SP_BASE) / 8 = callerFp := by
        rw [← (hMpRet.csp_ok (st.csp - 1) (by omega)).2, hCspFp1, spAddr_toNat_eq callerFp hCallerFp]; omega
      rw [hCspPc2, hCspFp2]
      have hMpAll := (hMpE.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)).trans hMpRet
        (Nat.le_refl _) (Nat.le_refl _) (by omega)
      exact ⟨hRunE, rfl, rfl, rfl, rfl, hHpE, hMpAll,
        by rw [memRead64_memWrite64, if_pos rfl]
           exact hValE.of_memPreserved (Nat.le_refl _) hMpRet⟩
    | .let_ _ rhs body v res c1 c2 h1 h2 => by
      intro st hrun hCode hSpEq hStack retPc callerFp hRetLt hCallerFp hCsp1 hCspPc hCspFp hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileTail] at hCode
      have hNet1 := h1.netAlloc_le_peakHp
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec h1 st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c1.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c1.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [some v]) := by
        rw [hFp1]
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMp1)
        exact hS.push_some (by rw [← hSpEq]; exact hVal1)
      have hCspPc1 : memRead64 st1.mem (cspAddr (st1.csp - 1)) = BitVec.ofNat 64 retPc := by
        rw [hCsp1]; exact (hMp1.csp_ok (st.csp - 1) (by omega)).1.symm.trans hCspPc
      have hCspFp1 : memRead64 st1.mem (cspAddr (st1.csp - 1) + 8#64) = spAddr callerFp := by
        rw [hCsp1]; exact (hMp1.csp_ok (st.csp - 1) (by omega)).2.symm.trans hCspFp
      obtain ⟨hSafe2, hRun2, hPc2, hSp2, hFp2, hCsp2, hHp2, hMp2, hVal2⟩ :=
        compileTail_sound hspec h2 st1 hRun1 (by rw [hPc1]; exact hCode.append_right)
          (by simp [hSp1, hFp1, hSpEq, Nat.add_assoc]) hStack1 retPc callerFp hRetLt hCallerFp
          (by omega) hCspPc1 hCspFp1 (by omega) (by omega) (by omega)
      have hFinRun : vmRun wire code fnTable prog.consts (c1.steps + c2.steps) st =
          vmRun wire code fnTable prog.consts c2.steps st1 := by rw [vmRun_add]
      refine ⟨safe_append hSafe1 hSafe2, ?_⟩
      rw [hFinRun]
      exact ⟨hRun2, hPc2, by rw [hSp2, hFp1], hFp2, by rw [hCsp2, hCsp1], by omega,
        (hMp1.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)).trans
          (by rw [hFp1, hCsp1] at hMp2; exact hMp2) (Nat.le_refl _) (Nat.le_refl _) (by omega),
        by rw [hFp1] at hVal2; exact hVal2⟩
    | .ite_true _ cond thn els w res cc ct hc hw ht => by
      intro st hrun hCode hSpEq hStack retPc callerFp hRetLt hCallerFp hCsp1 hCspPc hCspFp hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileTail] at hCode
      have hNetC := hc.netAlloc_le_peakHp
      let ccCode := compileExpr st.pc cond
      let pc1 := st.pc + ccCode.length
      let useExtJz := !(tailMaxLen thn < 2048)
      let jzLen := if useExtJz then 2 else 1
      let ctCode := compileTail (pc1 + jzLen) thn
      have hJzLenEq : (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length]).length = jzLen := by
        by_cases hExt : useExtJz = true <;> simp [jzLen, hExt]
      have hCodeC : CodeAt code st.pc ccCode := hCode.append_left.append_left.append_left
      have hCodeJz : CodeAt code pc1
          (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length]) :=
        hCode.append_left.append_left.append_right
      have hCodeT : CodeAt code (pc1 + jzLen) ctCode := by
        have h := hCode.append_left.append_right
        change CodeAt code (st.pc + (ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length])).length) ctCode at h
        rw [List.length_append, hJzLenEq, ← Nat.add_assoc] at h
        exact h
      obtain ⟨hSafeC, hRunC, hPcC, hSpC, hFpC, hCspC, hHpC, hMpC, hValC⟩ :=
        compileExpr_sound hspec hc st hrun hCodeC hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts cc.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts cc.steps st = st1 := rfl
      rw [h_st1_eq] at hRunC hPcC hSpC hFpC hCspC hHpC hMpC hValC
      have hPc1Eq : st1.pc = pc1 := hPcC
      have hwEq : memRead64 st1.mem (spAddr st.sp) = w := hValC.word_eq
      have hNe0 : (w == 0#64) = false := beq_false_of_ne hw
      have hJzStep : VmStepSafe code fnTable prog.consts st1 ∧
          vmStepSpec wire code fnTable prog.consts st1 = { st1 with pc := pc1 + jzLen, sp := st.sp } := by
        by_cases hExt : useExtJz = true
        · have hJzAt : CodeAt code st1.pc [.jzExt, .raw (pc1 + jzLen + ctCode.length)] := by
            rw [hPc1Eq]; rwa [if_pos hExt] at hCodeJz
          obtain ⟨hpc1, hpc1', hAt0, _⟩ := hJzAt.get2
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) ⟨hpc1', by omega⟩
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
          have hEnc : VmInstr.jzExt.encode = 12 * 2048 := rfl
          have hdiv : (12 * 2048) / 2048 = 12 := rfl
          simp only [hEnc, hdiv, show st1.sp - 1 = st.sp by omega, hwEq, hNe0, Bool.false_eq_true, ↓reduceIte] at hStep
          exact ⟨hSafe, by rw [hStep, hPc1Eq]; congr 1; simp [jzLen, hExt]⟩
        · have hJzAt : CodeAt code st1.pc [.jzFwd ctCode.length] := by
            rw [hPc1Eq]; rwa [if_neg hExt] at hCodeJz
          obtain ⟨hpc1, hAt0⟩ := hJzAt.get0
          have hOffLt : ctCode.length < 2048 := by
            have hT : ctCode.length ≤ tailMaxLen thn := compileTail_len_le (pc1 + jzLen) thn
            have : tailMaxLen thn < 2048 := by
              unfold useExtJz at hExt; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExt; omega
            omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 (.jzFwd ctCode.length) hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.jzFwd ctCode.length) hRunC hpc1 hAt0
          have hdiv : (10 * 2048 + ctCode.length) / 2048 = 10 := by omega
          have hmod : (10 * 2048 + ctCode.length) % 2048 = ctCode.length := by omega
          simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, show st1.sp - 1 = st.sp by omega, hwEq, hNe0,
            Bool.false_eq_true, ↓reduceIte] at hStep
          exact ⟨hSafe, by rw [hStep, hPc1Eq]; congr 1; simp [jzLen, hExt]⟩
      let st2 := vmRun wire code fnTable prog.consts 1 st1
      have hSt2Eq : st2 = { st1 with pc := pc1 + jzLen, sp := st.sp } := hJzStep.2
      have hSt2Run : st2.running = true := by rw [hSt2Eq]; exact hRunC
      have hSt2Pc  : st2.pc = pc1 + jzLen := by rw [hSt2Eq]
      have hSt2Sp  : st2.sp = st.sp := by rw [hSt2Eq]
      have hSt2Fp  : st2.fp = st.fp := by rw [hSt2Eq]; exact hFpC
      have hSt2Csp : st2.csp = st.csp := by rw [hSt2Eq]; exact hCspC
      have hSt2Hp  : st2.hp = st1.hp := by rw [hSt2Eq]
      have hSt2Mem : st2.mem = st1.mem := by rw [hSt2Eq]
      have hStack2 : StackRel st2.mem st2.hp st2.fp frame := by
        rw [hSt2Mem, hSt2Hp, hSt2Fp]
        exact hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMpC)
      have hCodeT' : CodeAt code st2.pc (compileTail st2.pc thn) := by
        rw [hSt2Pc]; exact hCodeT
      obtain ⟨hSafeT, hRunT, hPcT, hSpT, hFpT, hCspT, hHpT, hMpT, hValT⟩ :=
        compileTail_sound hspec ht st2 hSt2Run hCodeT'
          (by rw [hSt2Sp, hSt2Fp]; exact hSpEq) hStack2 retPc callerFp hRetLt hCallerFp
          (by omega)
          (by rw [hSt2Mem, hSt2Csp]; exact (hMpC.csp_ok (st.csp - 1) (by omega)).1.symm.trans hCspPc)
          (by rw [hSt2Mem, hSt2Csp]; exact (hMpC.csp_ok (st.csp - 1) (by omega)).2.symm.trans hCspFp)
          (by omega) (by omega) (by omega)
      have hRunSt2 : vmRun wire code fnTable prog.consts (cc.steps + 1) st = st2 := by rw [vmRun_add]
      have hRunFin : vmRun wire code fnTable prog.consts (cc.steps + 1 + ct.steps) st =
          vmRun wire code fnTable prog.consts ct.steps st2 := by rw [vmRun_add, hRunSt2]
      refine ⟨safe_append (safe_append hSafeC (safe_one hJzStep.1)) (by rw [hRunSt2]; exact hSafeT), ?_⟩
      rw [hRunFin]
      rw [hSt2Mem, hSt2Fp, hSt2Csp, hSt2Hp] at hMpT
      rw [hSt2Fp] at hValT
      exact ⟨hRunT, hPcT, by omega, hFpT, by omega, by omega,
        (hMpC.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)).trans hMpT (Nat.le_refl _) (Nat.le_refl _) (by omega),
        hValT⟩
    | .ite_false _ cond thn els res cc ce hc he => by
      intro st hrun hCode hSpEq hStack retPc callerFp hRetLt hCallerFp hCsp1 hCspPc hCspFp hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileTail] at hCode
      have hNetC := hc.netAlloc_le_peakHp
      let ccCode := compileExpr st.pc cond
      let pc1 := st.pc + ccCode.length
      let useExtJz := !(tailMaxLen thn < 2048)
      let jzLen := if useExtJz then 2 else 1
      let ctCode := compileTail (pc1 + jzLen) thn
      let ceCode := compileTail (pc1 + jzLen + ctCode.length) els
      have hJzLenEq : (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length]).length = jzLen := by
        by_cases hExt : useExtJz = true <;> simp [jzLen, hExt]
      have hCodeC : CodeAt code st.pc ccCode := hCode.append_left.append_left.append_left
      have hCodeJz : CodeAt code pc1
          (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length]) :=
        hCode.append_left.append_left.append_right
      have hCodeE : CodeAt code (pc1 + jzLen + ctCode.length) ceCode := by
        have h := hCode.append_right
        change CodeAt code (st.pc + ((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length])) ++ ctCode).length) ceCode at h
        rw [List.length_append, List.length_append, hJzLenEq, ← Nat.add_assoc, ← Nat.add_assoc] at h
        exact h
      obtain ⟨hSafeC, hRunC, hPcC, hSpC, hFpC, hCspC, hHpC, hMpC, hValC⟩ :=
        compileExpr_sound hspec hc st hrun hCodeC hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts cc.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts cc.steps st = st1 := rfl
      rw [h_st1_eq] at hRunC hPcC hSpC hFpC hCspC hHpC hMpC hValC
      have hPc1Eq : st1.pc = pc1 := hPcC
      have hwEq : memRead64 st1.mem (spAddr st.sp) = 0#64 := hValC.word_eq
      have hJzStep : VmStepSafe code fnTable prog.consts st1 ∧
          vmStepSpec wire code fnTable prog.consts st1 = { st1 with pc := pc1 + jzLen + ctCode.length, sp := st.sp } := by
        by_cases hExt : useExtJz = true
        · have hJzAt : CodeAt code st1.pc [.jzExt, .raw (pc1 + jzLen + ctCode.length)] := by
            rw [hPc1Eq]; rwa [if_pos hExt] at hCodeJz
          obtain ⟨hpc1, hpc1', hAt0, hAt1⟩ := hJzAt.get2
          have hTgtLt : pc1 + jzLen + ctCode.length < 65536 := by
            have hC1 := hCode.1; have hC2 := hspec.code_len_lt
            change st.pc + (((ccCode ++ (if useExtJz = true then ([VmInstr.jzExt, VmInstr.raw (pc1 + jzLen + ctCode.length)] : List VmInstr) else [VmInstr.jzFwd ctCode.length])) ++ ctCode) ++ ceCode).length ≤ code.length at hC1
            rw [List.length_append, List.length_append, List.length_append, hJzLenEq] at hC1
            unfold BC_MAX_OPS at hC2; omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) ⟨hpc1', by omega⟩
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 .jzExt hRunC hpc1 hAt0
          have hEnc : VmInstr.jzExt.encode = 12 * 2048 := rfl
          have hdiv : (12 * 2048) / 2048 = 12 := rfl
          simp only [hEnc, hdiv, show st1.sp - 1 = st.sp by omega, hwEq, beq_self_eq_true, ↓reduceIte,
            List.getElem?_eq_getElem hpc1', Option.getD_some, hAt1, VmInstr.encode, Nat.mod_eq_of_lt hTgtLt] at hStep
          exact ⟨hSafe, hStep⟩
        · have hJzAt : CodeAt code st1.pc [.jzFwd ctCode.length] := by
            rw [hPc1Eq]; rwa [if_neg hExt] at hCodeJz
          obtain ⟨hpc1, hAt0⟩ := hJzAt.get0
          have hOffLt : ctCode.length < 2048 := by
            have hT : ctCode.length ≤ tailMaxLen thn := compileTail_len_le (pc1 + jzLen) thn
            have : tailMaxLen thn < 2048 := by
              unfold useExtJz at hExt; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hExt; omega
            omega
          have hSafe := vmStepSafe_of_inst code fnTable prog.consts st1 (.jzFwd ctCode.length) hRunC hpc1 hAt0
            (by omega) (by omega) (by omega) (by unfold HEAP_BUDGET at hHpB; omega) (by omega)
          have hStep := vmStepSpec_of_inst wire code fnTable prog.consts st1 (.jzFwd ctCode.length) hRunC hpc1 hAt0
          have hdiv : (10 * 2048 + ctCode.length) / 2048 = 10 := by omega
          have hmod : (10 * 2048 + ctCode.length) % 2048 = ctCode.length := by omega
          simp only [VmInstr.encode, encodeHalfword, hdiv, hmod, show st1.sp - 1 = st.sp by omega, hwEq,
            beq_self_eq_true, ↓reduceIte] at hStep
          exact ⟨hSafe, by rw [hStep, hPc1Eq]; congr 1; simp [jzLen, hExt, Nat.add_assoc]⟩
      let st2 := vmRun wire code fnTable prog.consts 1 st1
      have hSt2Eq : st2 = { st1 with pc := pc1 + jzLen + ctCode.length, sp := st.sp } := hJzStep.2
      have hSt2Run : st2.running = true := by rw [hSt2Eq]; exact hRunC
      have hSt2Pc  : st2.pc = pc1 + jzLen + ctCode.length := by rw [hSt2Eq]
      have hSt2Sp  : st2.sp = st.sp := by rw [hSt2Eq]
      have hSt2Fp  : st2.fp = st.fp := by rw [hSt2Eq]; exact hFpC
      have hSt2Csp : st2.csp = st.csp := by rw [hSt2Eq]; exact hCspC
      have hSt2Hp  : st2.hp = st1.hp := by rw [hSt2Eq]
      have hSt2Mem : st2.mem = st1.mem := by rw [hSt2Eq]
      have hStack2 : StackRel st2.mem st2.hp st2.fp frame := by
        rw [hSt2Mem, hSt2Hp, hSt2Fp]
        exact hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMpC)
      have hCodeE' : CodeAt code st2.pc (compileTail st2.pc els) := by
        rw [hSt2Pc]; exact hCodeE
      obtain ⟨hSafeE, hRunE, hPcE, hSpE, hFpE, hCspE, hHpE, hMpE, hValE⟩ :=
        compileTail_sound hspec he st2 hSt2Run hCodeE'
          (by rw [hSt2Sp, hSt2Fp]; exact hSpEq) hStack2 retPc callerFp hRetLt hCallerFp
          (by omega)
          (by rw [hSt2Mem, hSt2Csp]; exact (hMpC.csp_ok (st.csp - 1) (by omega)).1.symm.trans hCspPc)
          (by rw [hSt2Mem, hSt2Csp]; exact (hMpC.csp_ok (st.csp - 1) (by omega)).2.symm.trans hCspFp)
          (by omega) (by omega) (by omega)
      have hRunSt2 : vmRun wire code fnTable prog.consts (cc.steps + 1) st = st2 := by rw [vmRun_add]
      have hRunFin : vmRun wire code fnTable prog.consts (cc.steps + 1 + ce.steps) st =
          vmRun wire code fnTable prog.consts ce.steps st2 := by rw [vmRun_add, hRunSt2]
      refine ⟨safe_append (safe_append hSafeC (safe_one hJzStep.1)) (by rw [hRunSt2]; exact hSafeE), ?_⟩
      rw [hRunFin]
      rw [hSt2Mem, hSt2Fp, hSt2Csp, hSt2Hp] at hMpE
      rw [hSt2Fp] at hValE
      exact ⟨hRunE, hPcE, by omega, hFpE, by omega, by omega,
        (hMpC.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)).trans hMpE (Nat.le_refl _) (Nat.le_refl _) (by omega),
        hValE⟩
    | .tailCall _ fnIdx args vs res ca cb hf har ha hb => by
      intro st hrun hCode hSpEq hStack retPc callerFp hRetLt hCallerFp hCsp1 hCspPc hCspFp hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileTail] at hCode
      have hNetA := ha.netAlloc_le_peakHp
      obtain ⟨hSafeA, hRunA, hPcA, hSpA, hFpA, hCspA, hHpA, hMpA, hValsA⟩ :=
        compileArgs_sound hspec ha st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts ca.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts ca.steps st = st1 := rfl
      rw [h_st1_eq] at hRunA hPcA hSpA hFpA hCspA hHpA hMpA hValsA
      have hOpAt : CodeAt code st1.pc [.tailCall fnIdx] := by rw [hPcA]; exact hCode.append_right
      obtain ⟨hpc1, hAt1⟩ := hOpAt.get0
      obtain ⟨entryPc, hEntLt, hAr11, hFnEntry, hBodyAt⟩ := hspec.fn_at fnIdx hf
      have hfTbl : fnIdx < fnTable.length := by rw [hspec.fn_len]; exact hf
      have hFnLt : fnIdx < FN_MAX := by have := hspec.fn_len_le; omega
      obtain ⟨hSafeTc, hRun2, hPc2, hSp2, hFp2, hCsp2, hHp2, hMpTc, hStack2⟩ :=
        step_tailCall_ok wire code fnTable prog.consts st1 hRunA st.sp st.fp st.csp hFpA hCspA
          fnIdx entryPc (prog.fns[fnIdx]'hf).arity vs (ha.length_eq.trans har) (by omega) (by omega)
          hpc1 hAt1 hfTbl hFnLt hEntLt hAr11 hFnEntry hValsA (by omega) (by omega) (by omega)
      let st2 := vmRun wire code fnTable prog.consts 1 st1
      have h_st2_eq : vmStepSpec wire code fnTable prog.consts st1 = st2 := rfl
      rw [h_st2_eq] at hRun2 hPc2 hSp2 hFp2 hCsp2 hHp2 hMpTc hStack2
      have hCspPc2 : memRead64 st2.mem (cspAddr (st2.csp - 1)) = BitVec.ofNat 64 retPc := by
        rw [hCsp2, ← (hMpTc.csp_ok (st.csp - 1) (by omega)).1, ← (hMpA.csp_ok (st.csp - 1) (by omega)).1]
        exact hCspPc
      have hCspFp2 : memRead64 st2.mem (cspAddr (st2.csp - 1) + 8#64) = spAddr callerFp := by
        rw [hCsp2, ← (hMpTc.csp_ok (st.csp - 1) (by omega)).2, ← (hMpA.csp_ok (st.csp - 1) (by omega)).2]
        exact hCspFp
      obtain ⟨hSafeB, hRunB, hPcB, hSpB', hFpB, hCspB', hHpB', hMpB, hValB⟩ :=
        compileTail_sound hspec hb st2 hRun2 (by rw [hPc2]; exact hBodyAt)
          (by rw [hSp2, hFp2, List.length_map, ha.length_eq, har]) hStack2 retPc callerFp hRetLt hCallerFp
          (by omega) hCspPc2 hCspFp2 (by omega) (by omega) (by omega)
      have hRunSt2 : vmRun wire code fnTable prog.consts (ca.steps + 1) st = st2 := by rw [vmRun_add]
      have hRunFin : vmRun wire code fnTable prog.consts (ca.steps + 1 + cb.steps) st =
          vmRun wire code fnTable prog.consts cb.steps st2 := by rw [vmRun_add, hRunSt2]
      refine ⟨safe_append (safe_append hSafeA (safe_one hSafeTc)) (by rw [hRunSt2]; exact hSafeB), ?_⟩
      rw [hRunFin]
      have hMpATc := (hMpA.mono (by omega) (Nat.le_refl _) (Nat.le_refl _)).trans hMpTc
        (Nat.le_refl _) (Nat.le_refl _) (by omega)
      exact ⟨hRunB, hPcB, by rw [hSpB', hFp2], hFpB, by rw [hCspB', hCsp2], by rw [hHpB', hHp2]; omega,
        hMpATc.trans (by rw [hFp2, hCsp2, hHp2] at hMpB; exact hMpB) (Nat.le_refl _) (Nat.le_refl _) (by omega),
        by rw [hFp2] at hValB; exact hValB⟩

  /-- Soundness of left-to-right `compileExprList`: pushes `vs` consecutively at `st.sp .. st.sp + vs.length - 1`. -/
  theorem compileArgs_sound {wire prog code fnTable frame es vs c}
      (hspec : CompiledProgSpec prog code fnTable)
      (heval : EvalArgs wire prog frame es vs c) :
      ∀ (st : VmState)
        (hrun : st.running = true)
        (hCode : CodeAt code st.pc (compileExprList st.pc es))
        (hSpEq : st.sp = st.fp + frame.length)
        (hStack : StackRel st.mem st.hp st.fp frame)
        (hSpB : st.sp + c.peakSp ≤ SP_MAX_WORDS)
        (hCspB : st.csp + c.peakCsp ≤ CSP_MAX_FRAMES)
        (hHpB : st.hp + c.peakHp ≤ HEAP_BUDGET),
        (∀ k < c.steps, VmStepSafe code fnTable prog.consts (vmRun wire code fnTable prog.consts k st)) ∧
        let st' := vmRun wire code fnTable prog.consts c.steps st
        st'.running = true ∧
        st'.pc = st.pc + (compileExprList st.pc es).length ∧
        st'.sp = st.sp + es.length ∧
        st'.fp = st.fp ∧
        st'.csp = st.csp ∧
        st'.hp = st.hp + c.netAlloc ∧
        MemPreserved st.mem st'.mem st.sp st.csp st.hp ∧
        ∀ i (hi : i < vs.length), ValRel st'.mem st'.hp (vs[i]'hi) (memRead64 st'.mem (spAddr (st.sp + i))) :=
    match heval with
    | .nil _ => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only [vmRun] at hSpB hCspB hHpB ⊢
      exact ⟨fun _ hk => by omega, hrun, by simp [compileExprList], by simp, rfl, rfl, by simp,
        MemPreserved.refl _ _ _ _, fun _ hi => by simp at hi⟩
    | .cons _ e tl v vs' c1 c2 h1 h2 => by
      intro st hrun hCode hSpEq hStack hSpB hCspB hHpB
      dsimp only at hSpB hCspB hHpB ⊢
      simp only [compileExprList] at hCode ⊢
      have hNet1 := h1.netAlloc_le_peakHp
      obtain ⟨hSafe1, hRun1, hPc1, hSp1, hFp1, hCsp1, hHp1, hMp1, hVal1⟩ :=
        compileExpr_sound hspec h1 st hrun hCode.append_left hSpEq hStack (by omega) (by omega) (by omega)
      let st1 := vmRun wire code fnTable prog.consts c1.steps st
      have h_st1_eq : vmRun wire code fnTable prog.consts c1.steps st = st1 := rfl
      rw [h_st1_eq] at hRun1 hPc1 hSp1 hFp1 hCsp1 hHp1 hMp1 hVal1
      have hStack1 : StackRel st1.mem st1.hp st1.fp (frame ++ [none]) := by
        rw [hFp1]
        have hS : StackRel st1.mem st1.hp st.fp frame :=
          hStack.of_memPreserved (by omega) (by rw [← hSpEq]; exact hMp1)
        exact hS.push_none
      obtain ⟨hSafe2, hRun2, hPc2, hSp2, hFp2, hCsp2, hHp2, hMp2, hVals2⟩ :=
        compileArgs_sound hspec h2 st1 hRun1 (by rw [hPc1]; exact hCode.append_right)
          (by simp [hSp1, hFp1, hSpEq, Nat.add_assoc]) hStack1 (by omega) (by omega) (by omega)
      have hFinRun : vmRun wire code fnTable prog.consts (c1.steps + c2.steps) st =
          vmRun wire code fnTable prog.consts c2.steps st1 := by rw [vmRun_add]
      refine ⟨safe_append hSafe1 hSafe2, ?_⟩
      rw [hFinRun]
      refine ⟨hRun2, by rw [hPc2, hPc1]; simp [List.length_append, Nat.add_assoc],
        by rw [hSp2, hSp1]; simp [Nat.add_assoc, Nat.add_comm 1], hFp2.trans hFp1,
        hCsp2.trans hCsp1, by omega,
        hMp1.trans (hMp2.mono (by omega) (by omega) (Nat.le_refl _)) (Nat.le_refl _) (Nat.le_refl _) (by omega), ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [← hMp2.sp_ok st.sp (by omega)]
        exact hVal1.of_memPreserved (by omega) hMp2
      | succ j =>
        have hj : j < vs'.length := by simpa using hi
        simp only [List.getElem_cons_succ]
        have := hVals2 j hj
        rw [hSp1] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
end

/-! ## Section 5: Upper-Bound Combinators (`EvalELe`, `EvalTLe`) & `coreFVM_sound` -/

/-- Upper-bounded `EvalE` wrapper for compositional soundness proofs. -/
def EvalELe (wire : List UInt8) (prog : FProg) (frame : List (Option FVal)) (e : FExpr)
    (v : FVal) (steps netHp peakHp peakSp peakCsp : Nat) : Prop :=
  ∃ c : RCost, EvalE wire prog frame e v c ∧
    c.steps ≤ steps ∧ c.netAlloc ≤ netHp ∧ c.peakHp ≤ peakHp ∧
    c.peakSp ≤ peakSp ∧ c.peakCsp ≤ peakCsp

/-- Upper-bounded `EvalT` wrapper for compositional soundness proofs. -/
def EvalTLe (wire : List UInt8) (prog : FProg) (frame : List (Option FVal)) (e : FExpr)
    (v : FVal) (steps netHp peakHp peakSp peakCsp : Nat) : Prop :=
  ∃ c : RCost, EvalT wire prog frame e v c ∧
    c.steps ≤ steps ∧ c.netAlloc ≤ netHp ∧ c.peakHp ≤ peakHp ∧
    c.peakSp ≤ peakSp ∧ c.peakCsp ≤ peakCsp

/-- Upper-bounded `EvalArgs` wrapper for compositional soundness proofs. -/
def EvalArgsLe (wire : List UInt8) (prog : FProg) (frame : List (Option FVal)) (es : List FExpr)
    (vs : List FVal) (steps netHp peakHp peakSp peakCsp : Nat) : Prop :=
  ∃ c : RCost, EvalArgs wire prog frame es vs c ∧
    c.steps ≤ steps ∧ c.netAlloc ≤ netHp ∧ c.peakHp ≤ peakHp ∧
    c.peakSp ≤ peakSp ∧ c.peakCsp ≤ peakCsp

theorem EvalELe.mono {wire prog frame e v s1 n1 ph1 ps1 pc1 s2 n2 ph2 ps2 pc2}
    (h : EvalELe wire prog frame e v s1 n1 ph1 ps1 pc1)
    (hs : s1 ≤ s2) (hn : n1 ≤ n2) (hph : ph1 ≤ ph2) (hps : ps1 ≤ ps2) (hpc : pc1 ≤ pc2) :
    EvalELe wire prog frame e v s2 n2 ph2 ps2 pc2 := by
  rcases h with ⟨c, he, h1, h2, h3, h4, h5⟩
  exact ⟨c, he, by omega, by omega, by omega, by omega, by omega⟩

theorem EvalTLe.mono {wire prog frame e v s1 n1 ph1 ps1 pc1 s2 n2 ph2 ps2 pc2}
    (h : EvalTLe wire prog frame e v s1 n1 ph1 ps1 pc1)
    (hs : s1 ≤ s2) (hn : n1 ≤ n2) (hph : ph1 ≤ ph2) (hps : ps1 ≤ ps2) (hpc : pc1 ≤ pc2) :
    EvalTLe wire prog frame e v s2 n2 ph2 ps2 pc2 := by
  rcases h with ⟨c, he, h1, h2, h3, h4, h5⟩
  exact ⟨c, he, by omega, by omega, by omega, by omega, by omega⟩

/-- Compiled RV64IM `MiniImp` program wrapping a `CoreF` program. -/
def compiledCoreFStmt (prog : FProg) : Stmt :=
  let (code, fnTable) := compileFProg prog
  vmMainStmt code fnTable prog.consts

def compiledCoreFWords (prog : FProg) : List InstWord :=
  (MiniImpCompiler.compileProg [compiledCoreFStmt prog] 0).map encode

def compiledCoreFCostBound (prog : FProg) : CostBound :=
  MiniImpCompiler.progCostBound [compiledCoreFStmt prog] 0

/-- End-to-end constitutional theorem: if `prog : FProg` is well-formed (`progWfF`),
    compiles cleanly under `MiniImpCompiler.progWf`, and for every valid `inp : RoundtripInput`
    its `main` function evaluates in `EvalTLe` to `if WrelaRoundtripBundle inp then 1#64 else 0#64`
    within fuel, heap, stack, and call-stack budgets, then `compiledCoreFWords prog` satisfies
    `WrelaCore.Grammar.RoundtripBinarySound`. -/
theorem coreFVM_sound (prog : FProg)
    (hwfF : progWfF prog = true)
    (hwfMini : MiniImpCompiler.progWf [compiledCoreFStmt prog] 0 = true)
    (hMain : ∀ inp : RoundtripInput, inp.valid →
      let wire := encodeRoundtripInput inp
      ∃ (hm : prog.mainIdx < prog.fns.length) (steps netHp peakHp peakSp peakCsp : Nat),
        EvalTLe wire prog [] (prog.fns[prog.mainIdx]'hm).body
          (.word (if WrelaRoundtripBundle inp then 1#64 else 0#64))
          steps netHp peakHp peakSp peakCsp ∧
        steps + 2 < rtInitFuel wire.length ∧
        peakHp ≤ HEAP_BUDGET ∧
        peakSp ≤ SP_MAX_WORDS ∧
        peakCsp + 1 ≤ CSP_MAX_FRAMES) :
    RoundtripBinarySound (compiledCoreFWords prog) (compiledCoreFCostBound prog) := by
  have hSpec := compileFProg_spec prog hwfF
  have hWfUnp := hwfF
  simp only [progWfF, Bool.and_eq_true, decide_eq_true_eq] at hWfUnp
  rcases hWfUnp with ⟨⟨⟨⟨⟨hFnLe, hConstLe⟩, hMainLt⟩, hMainAr0⟩, _⟩, hCodeLt⟩
  rw [List.getElem?_eq_getElem hMainLt] at hMainAr0
  have hAr0 : (prog.fns[prog.mainIdx]'hMainLt).arity = 0 := by simpa using hMainAr0
  apply MiniImpCompiler.compileRoundtrip_sound [compiledCoreFStmt prog] 0 hwfMini
  intro inp hValid
  let wire := encodeRoundtripInput inp
  let code := (compileFProg prog).1
  let fnTable := (compileFProg prog).2
  obtain ⟨hm, steps, netHp, peakHp, peakSp, peakCsp, ⟨c, hEvalT, hStLe, _, hPhLe, hPsLe, hPcLe⟩,
    hFuel, hHpB, hSpB, hCspB⟩ := hMain inp hValid
  let st0 := initVmState wire code fnTable prog.consts
  obtain ⟨hpc0, hpc1, hAt0, hAt1⟩ := hSpec.boot_at.get2
  obtain ⟨entryPc, hEntLt, _, hFnEntry, hBodyAt⟩ := hSpec.fn_at prog.mainIdx hMainLt
  have hfTbl : prog.mainIdx < fnTable.length := by rw [hSpec.fn_len]; exact hMainLt
  obtain ⟨hEntPc, hEntAr⟩ := fnEntry_pack entryPc 0 hEntLt (by decide)
  rw [hAr0] at hFnEntry
  have hFnEntry' : fnTable[prog.mainIdx]'hfTbl = packFnEntry entryPc 0 := hFnEntry
  have hMainLt1024 : prog.mainIdx < 1024 := by unfold FN_MAX at hFnLe; omega
  -- Step 0: `.call prog.mainIdx` at pc = 0
  have hSafe0 := vmStepSafe_of_inst code fnTable prog.consts st0 (.call prog.mainIdx) rfl hpc0 hAt0
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    ⟨hfTbl, by rw [hFnEntry', hEntAr]; exact Nat.zero_le _, by change 0 < CSP_MAX_FRAMES; decide⟩
  have hStep0 := vmStepSpec_of_inst wire code fnTable prog.consts st0 (.call prog.mainIdx) rfl hpc0 hAt0
  have hdiv0 : (15 * 2048 + prog.mainIdx) / 2048 = 15 := by omega
  have hmod0 : (15 * 2048 + prog.mainIdx) % 2048 = prog.mainIdx := by omega
  simp only [VmInstr.encode, encodeHalfword, hdiv0, hmod0, List.getElem?_eq_getElem hfTbl, Option.getD_some,
    hFnEntry', hEntPc, hEntAr] at hStep0
  let st1 := vmRun wire code fnTable prog.consts 1 st0
  have hSt1Eq : st1 = { st0 with
      pc := entryPc, sp := 0, fp := 0, csp := 1,
      mem := memWrite64 (memWrite64 st0.mem (cspAddr 0) (BitVec.ofNat 64 1)) (cspAddr 0 + 8#64) (spAddr 0) } := by
    show vmStepSpec wire code fnTable prog.consts st0 = _
    rw [hStep0]; rfl
  have hNeCsp : wordIdx (cspAddr 0) ≠ wordIdx (cspAddr 0 + 8#64) := by
    rw [wordIdx_cspAddr0 0 (by decide), wordIdx_cspAddr1 0 (by decide)]; omega
  have hCspPc1 : memRead64 st1.mem (cspAddr 0) = BitVec.ofNat 64 1 := by
    rw [hSt1Eq]; dsimp only; rw [memRead64_memWrite64, if_neg hNeCsp, memRead64_memWrite64, if_pos rfl]
  have hCspFp1 : memRead64 st1.mem (cspAddr 0 + 8#64) = spAddr 0 := by
    rw [hSt1Eq]; dsimp only; rw [memRead64_memWrite64, if_pos rfl]
  have hSt1Run : st1.running = true := by rw [hSt1Eq]; rfl
  have hSt1Pc  : st1.pc = entryPc := by rw [hSt1Eq]
  have hSt1Sp  : st1.sp = 0 := by rw [hSt1Eq]
  have hSt1Fp  : st1.fp = 0 := by rw [hSt1Eq]
  have hSt1Csp : st1.csp = 1 := by rw [hSt1Eq]
  have hSt1Hp  : st1.hp = 0 := by rw [hSt1Eq]; rfl
  have hNetT := hEvalT.netAlloc_le_peakHp
  -- Steps 1 .. c.steps: `main` body
  obtain ⟨hSafeB, hRunB, hPcB, hSpB', hFpB, hCspB', hHpB', _, hValB⟩ :=
    compileTail_sound hSpec hEvalT st1 hSt1Run (by rw [hSt1Pc]; exact hBodyAt)
      (by rw [hSt1Sp, hSt1Fp]; rfl) (fun _ hi => by simp at hi) 1 0 (by decide) (by decide)
      (by rw [hSt1Csp]; exact Nat.le_refl 1) (by rw [hSt1Csp]; exact hCspPc1) (by rw [hSt1Csp]; exact hCspFp1)
      (by rw [hSt1Fp]; omega) (by rw [hSt1Csp]; omega) (by rw [hSt1Hp]; omega)
  let st2 := vmRun wire code fnTable prog.consts c.steps st1
  have h_st2_eq : vmRun wire code fnTable prog.consts c.steps st1 = st2 := rfl
  rw [h_st2_eq] at hRunB hPcB hSpB' hFpB hCspB' hHpB' hValB
  -- Final step: `.halt` at pc = 1
  have hPc2 : st2.pc = 1 := hPcB
  have hSp2 : st2.sp = 1 := by rw [hSpB', hSt1Fp]
  have hFp2 : st2.fp = 0 := hFpB
  have hCsp2 : st2.csp = 0 := by rw [hCspB', hSt1Csp]
  have hHp2 : st2.hp ≤ HEAP_MAX_WORDS := by rw [hHpB', hSt1Hp]; unfold HEAP_BUDGET at hHpB; omega
  have hRetWord : memRead64 st2.mem (spAddr 0) = if WrelaRoundtripBundle inp then 1#64 else 0#64 := by
    rw [hSt1Fp] at hValB; exact hValB.word_eq
  have hSafeHalt := vmStepSafe_of_inst code fnTable prog.consts st2 .halt hRunB (by rw [hPc2]; exact hpc1)
    (by simp only [hPc2]; exact hAt1) (by rw [hSp2]; change 1 ≤ SP_MAX_WORDS; decide)
    (by rw [hFp2]; exact Nat.zero_le _) (by rw [hCsp2]; exact Nat.zero_le _) hHp2 (by omega)
  have hStepHalt := vmStepSpec_of_inst wire code fnTable prog.consts st2 .halt hRunB (by rw [hPc2]; exact hpc1)
    (by simp only [hPc2]; exact hAt1)
  have hEncHalt : VmInstr.halt.encode = 0 := rfl
  simp only [hEncHalt, Nat.zero_div] at hStepHalt
  have hAllSafe : ∀ k < 1 + c.steps + 1,
      VmStepSafe code fnTable prog.consts (vmRun wire code fnTable prog.consts k st0) :=
    safe_append (safe_append (safe_one hSafe0) hSafeB) (safe_one (by rw [vmRun_add]; exact hSafeHalt))
  have hFinEq : vmRun wire code fnTable prog.consts (1 + c.steps + 1) st0 =
      { st2 with sp := 0, running := false, retVal := if WrelaRoundtripBundle inp then 1#64 else 0#64 } := by
    rw [vmRun_add, vmRun_add]; dsimp only [vmRun]
    rw [show vmRun wire code fnTable prog.consts c.steps (vmStepSpec wire code fnTable prog.consts st0) = st2 from rfl,
        hStepHalt, hSp2]
    exact congrArg (fun w => { st2 with sp := 0, running := false, retVal := w }) hRetWord
  have hCodeLenLe : code.length ≤ BC_MAX_OPS := by change (compileFProg prog).1.length ≤ BC_MAX_OPS; omega
  have hStepsFuel : 1 + c.steps + 1 < rtInitFuel wire.length := by
    change steps + 2 < rtInitFuel wire.length at hFuel; omega
  have hEvalProg := evalProgBool_vmMainStmt wire code fnTable prog.consts hValid
    hCodeLenLe hSpec.code_wf hSpec.fn_len_le hSpec.const_le
    (1 + c.steps + 1) hStepsFuel hAllSafe (by rw [hFinEq])
  show evalProgBool [vmMainStmt code fnTable prog.consts] 0 wire = WrelaRoundtripBundle inp
  rw [hEvalProg, hFinEq]
  cases WrelaRoundtripBundle inp <;> rfl

end CoreF
