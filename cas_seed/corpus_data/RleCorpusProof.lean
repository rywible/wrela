/-
  RLE Proof Corpus: impossibility proof for the 1024/512 bounded-run spec and
  full RV64IM machine-level encode/decode round-trip proofs for both the
  511/511 exact codec and the 1024/1024 packed codec.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge

namespace RleCorpusProof

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution

-- ============================================================================
-- Section 1: Pure RLE Codec Model & Formal 1024/512 Impossibility Theorem
-- ============================================================================

def rleExpand : List (Nat × UInt8) → List UInt8
  | [] => []
  | (cnt, b) :: rest => List.replicate cnt b ++ rleExpand rest

def adjDiffs : List UInt8 → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a != b then 1 else 0) + adjDiffs (b :: rest)

def altBytes (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => if i % 2 = 0 then (0 : UInt8) else (1 : UInt8))

theorem altBytes_length (n : Nat) : (altBytes n).length = n := by
  simp [altBytes]

private def altBytesFrom (start : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => (if start % 2 = 0 then (0 : UInt8) else (1 : UInt8)) :: altBytesFrom (start + 1) k

private theorem altBytesFrom_eq (start : Nat) :
    ∀ n, altBytesFrom start n = (List.range n).map (fun i => if (start + i) % 2 = 0 then (0 : UInt8) else (1 : UInt8)) := by
  intro n
  induction n generalizing start with
  | zero => rfl
  | succ n' ih =>
    simp only [altBytesFrom, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    rw [ih (start + 1)]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    have heq : start + 1 + i = start + (i + 1) := by omega
    rw [heq]

private theorem altBytesFrom_adjDiffs : ∀ n start, 1 ≤ n → adjDiffs (altBytesFrom start n) = n - 1 := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n' ih =>
    intro start _
    cases n' with
    | zero => simp [altBytesFrom, adjDiffs]
    | succ n'' =>
      simp only [altBytesFrom, adjDiffs]
      have hne : (if start % 2 = 0 then (0 : UInt8) else (1 : UInt8)) ≠
                 (if (start + 1) % 2 = 0 then (0 : UInt8) else (1 : UInt8)) := by
        by_cases h : start % 2 = 0
        · have h2 : (start + 1) % 2 ≠ 0 := by omega
          simp [h, h2]
        · have h2 : (start + 1) % 2 = 0 := by omega
          simp [h, h2]
      have hbne : ((if start % 2 = 0 then (0 : UInt8) else (1 : UInt8)) !=
                   (if (start + 1) % 2 = 0 then (0 : UInt8) else (1 : UInt8))) = true := by
        simp [bne_iff_ne, hne]
      rw [hbne]
      simp only [↓reduceIte]
      have hrec := ih (start + 1) (by omega)
      simp only [altBytesFrom] at hrec
      omega

theorem altBytes_adjDiffs (n : Nat) (hn : 1 ≤ n) : adjDiffs (altBytes n) = n - 1 := by
  have heq : altBytes n = altBytesFrom 0 n := by
    rw [altBytesFrom_eq 0 n]
    unfold altBytes
    apply List.map_congr_left
    intro i _; simp
  rw [heq]
  exact altBytesFrom_adjDiffs n 0 hn

private theorem adjDiffs_replicate_append (b : UInt8) (ys : List UInt8) :
    ∀ cnt, 1 ≤ cnt → adjDiffs (List.replicate cnt b ++ ys) ≤ adjDiffs ys + (if ys.isEmpty then 0 else 1) := by
  intro cnt
  induction cnt with
  | zero => intro h; omega
  | succ cnt' ih =>
    intro _
    cases cnt' with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
      cases ys with
      | nil => simp [adjDiffs]
      | cons y tl =>
        simp only [adjDiffs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        by_cases h : b != y <;> simp [h] <;> omega
    | succ cnt'' =>
      simp only [List.replicate_succ, List.cons_append]
      have hsub := ih (by omega)
      simp only [List.replicate_succ, List.cons_append] at hsub
      simp only [adjDiffs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact hsub

/-- Fundamental run-length lower bound: every non-empty byte stream produced by `rleExpand`
    uses at least `adjDiffs bs + 1` runs, regardless of run lengths or merge choices. -/
theorem rleExpand_adjDiffs_le : ∀ runs : List (Nat × UInt8),
    rleExpand runs ≠ [] → adjDiffs (rleExpand runs) + 1 ≤ runs.length := by
  intro runs
  induction runs with
  | nil => intro h; exact absurd rfl h
  | cons hd tl ih =>
    rcases hd with ⟨cnt, b⟩
    intro hne
    simp only [rleExpand, List.length_cons] at hne ⊢
    cases cnt with
    | zero =>
      simp only [List.replicate_zero, List.nil_append] at hne ⊢
      have := ih hne; omega
    | succ cnt' =>
      by_cases htl : rleExpand tl = []
      · rw [htl]
        have hrep := adjDiffs_replicate_append b [] (cnt' + 1) (by omega)
        simp only [List.append_nil, List.isEmpty_nil, ↓reduceIte, adjDiffs] at hrep ⊢
        omega
      · have hih := ih htl
        have hrep := adjDiffs_replicate_append b (rleExpand tl) (cnt' + 1) (by omega)
        have hneEmp : (rleExpand tl).isEmpty = false := by
          cases h : rleExpand tl with
          | nil => exact absurd h htl
          | cons _ _ => rfl
        rw [hneEmp] at hrep
        simp only [Bool.false_eq_true, ↓reduceIte] at hrep
        omega

/-- Formal impossibility of the 1024/512 bounded-run RLE specification:
    the 513-byte alternating witness `[0, 1, 0, 1, ..., 0]` requires strictly `513 > 512` runs,
    so NO total round-trip encoder exists. -/
theorem rle_1024_512_no_total_encoder :
    ¬ ∃ (enc : List UInt8 → List (Nat × UInt8)),
      ∀ bs : List UInt8, bs.length ≤ 1024 → (enc bs).length ≤ 512 ∧ rleExpand (enc bs) = bs := by
  rintro ⟨enc, hspec⟩
  have hlen : (altBytes 513).length ≤ 1024 := by rw [altBytes_length]; decide
  obtain ⟨hruns, hrt⟩ := hspec (altBytes 513) hlen
  have hne : rleExpand (enc (altBytes 513)) ≠ [] := by
    rw [hrt]
    intro heq
    have := congrArg List.length heq
    rw [altBytes_length] at this
    simp at this
  have hlb := rleExpand_adjDiffs_le (enc (altBytes 513)) hne
  rw [hrt, altBytes_adjDiffs 513 (by decide)] at hlb
  omega

/-- Frame capacity arithmetic: `[run_count, len_0, val_0, ...]` overflows 1024 words at 512 runs. -/
theorem rle_512_runs_overflow_frame : 1 + 2 * 512 > 1024 := by decide

-- ============================================================================
-- Section 2: Canonical Bounded-255 RLE Encoder & Exact Round-Trip Proofs
-- ============================================================================

def rleEncode255Aux (cur : UInt8) (cnt : Nat) : List UInt8 → List (Nat × UInt8)
  | [] => [(cnt, cur)]
  | b :: rest =>
    if b == cur ∧ cnt < 255 then
      rleEncode255Aux cur (cnt + 1) rest
    else
      (cnt, cur) :: rleEncode255Aux b 1 rest

def rleEncode255 : List UInt8 → List (Nat × UInt8)
  | [] => []
  | b :: rest => rleEncode255Aux b 1 rest

private theorem rleEncode255Aux_expand : ∀ (rest : List UInt8) (cur : UInt8) (cnt : Nat),
    rleExpand (rleEncode255Aux cur cnt rest) = List.replicate cnt cur ++ rest := by
  intro rest
  induction rest with
  | nil => intro cur cnt; simp [rleEncode255Aux, rleExpand]
  | cons b tl ih =>
    intro cur cnt
    unfold rleEncode255Aux
    by_cases h : b == cur ∧ cnt < 255
    · simp only [h, and_self, ↓reduceIte]
      rw [ih cur (cnt + 1)]
      have hbeq : b = cur := eq_of_beq h.1
      subst hbeq
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · simp only [h, ↓reduceIte, rleExpand]
      rw [ih b 1]
      simp

theorem rleEncode255_roundtrip (bs : List UInt8) : rleExpand (rleEncode255 bs) = bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    simp only [rleEncode255]
    rw [rleEncode255Aux_expand rest b 1]
    simp

private theorem rleEncode255Aux_valid : ∀ (rest : List UInt8) (cur : UInt8) (cnt : Nat),
    1 ≤ cnt → cnt ≤ 255 → ∀ r ∈ rleEncode255Aux cur cnt rest, 1 ≤ r.1 ∧ r.1 ≤ 255 := by
  intro rest
  induction rest with
  | nil =>
    intro cur cnt h1 h2 r hr
    simp [rleEncode255Aux] at hr
    subst hr; exact ⟨h1, h2⟩
  | cons b tl ih =>
    intro cur cnt h1 h2 r hr
    unfold rleEncode255Aux at hr
    by_cases h : b == cur ∧ cnt < 255
    · simp only [h, and_self, ↓reduceIte] at hr
      exact ih cur (cnt + 1) (by omega) (by omega) r hr
    · simp only [h, ↓reduceIte, List.mem_cons] at hr
      rcases hr with rfl | htl
      · exact ⟨h1, h2⟩
      · exact ih b 1 (by omega) (by omega) r htl

theorem rleEncode255_runs_valid (bs : List UInt8) :
    ∀ r ∈ rleEncode255 bs, 1 ≤ r.1 ∧ r.1 ≤ 255 := by
  cases bs with
  | nil => intro r hr; cases hr
  | cons b rest => exact rleEncode255Aux_valid rest b 1 (by omega) (by omega)

private theorem rleEncode255Aux_len_le : ∀ (rest : List UInt8) (cur : UInt8) (cnt : Nat),
    (rleEncode255Aux cur cnt rest).length ≤ rest.length + 1 := by
  intro rest
  induction rest with
  | nil => intro cur cnt; simp [rleEncode255Aux]
  | cons b tl ih =>
    intro cur cnt
    unfold rleEncode255Aux
    by_cases h : b == cur ∧ cnt < 255
    · simp only [h, and_self, ↓reduceIte, List.length_cons]
      have := ih cur (cnt + 1); omega
    · simp only [h, ↓reduceIte, List.length_cons]
      have := ih b 1; omega

theorem rleEncode255_len_le (bs : List UInt8) : (rleEncode255 bs).length ≤ bs.length := by
  cases bs with
  | nil => simp [rleEncode255]
  | cons b rest => simpa [rleEncode255] using rleEncode255Aux_len_le rest b 1

theorem rle_exact_511_fits_frame (bs : List UInt8) (h : bs.length ≤ 511) :
    1 + 2 * (rleEncode255 bs).length ≤ 1023 := by
  have := rleEncode255_len_le bs; omega

theorem rle_corrected_1024_fits_packed_frame (bs : List UInt8) (h : bs.length ≤ 1024) :
    (rleEncode255 bs).length ≤ 1024 := by
  have := rleEncode255_len_le bs; omega

-- Concrete boundary theorems (proved symbolically, zero recursion blowup)
theorem rle_alt_runs_exact (n : Nat) (hn : 1 ≤ n) :
    (rleEncode255 (altBytes n)).length = n ∧ rleExpand (rleEncode255 (altBytes n)) = altBytes n := by
  have hrt := rleEncode255_roundtrip (altBytes n)
  have hle := rleEncode255_len_le (altBytes n)
  rw [altBytes_length] at hle
  have hne : rleExpand (rleEncode255 (altBytes n)) ≠ [] := by
    rw [hrt]; intro heq
    have := congrArg List.length heq
    rw [altBytes_length] at this; simp at this; omega
  have hlb := rleExpand_adjDiffs_le (rleEncode255 (altBytes n)) hne
  rw [hrt, altBytes_adjDiffs n hn] at hlb
  exact ⟨by omega, hrt⟩

theorem rle_exact_511_alt511_boundary :
    (rleEncode255 (altBytes 511)).length = 511 ∧ rleExpand (rleEncode255 (altBytes 511)) = altBytes 511 :=
  rle_alt_runs_exact 511 (by decide)

theorem rle_corrected_1024_alt513_boundary :
    (rleEncode255 (altBytes 513)).length = 513 ∧ rleExpand (rleEncode255 (altBytes 513)) = altBytes 513 :=
  rle_alt_runs_exact 513 (by decide)

theorem rle_corrected_1024_alt1024_boundary :
    (rleEncode255 (altBytes 1024)).length = 1024 ∧ rleExpand (rleEncode255 (altBytes 1024)) = altBytes 1024 :=
  rle_alt_runs_exact 1024 (by decide)

private theorem rleEncode255Aux_replicate_same (b : UInt8) :
    ∀ k cnt, cnt + k ≤ 255 → rleEncode255Aux b cnt (List.replicate k b) = [(cnt + k, b)] := by
  intro k
  induction k with
  | zero => intro cnt _; simp [rleEncode255Aux]
  | succ k' ih =>
    intro cnt hle
    simp only [List.replicate_succ, rleEncode255Aux]
    have hcond : (b == b) = true ∧ cnt < 255 := ⟨beq_self_eq_true b, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    rw [ih (cnt + 1) (by omega)]
    congr 2; omega

private theorem replicate_add_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp [List.replicate]
  | succ m' ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

theorem rle_run_cap_255_split :
    rleEncode255 (List.replicate 300 (0x41 : UInt8)) = [(255, 0x41), (45, 0x41)] ∧
    rleExpand (rleEncode255 (List.replicate 300 (0x41 : UInt8))) = List.replicate 300 (0x41 : UInt8) := by
  refine ⟨?_, rleEncode255_roundtrip _⟩
  have hsplit : List.replicate 300 (0x41 : UInt8) =
      (0x41 : UInt8) :: (List.replicate 254 (0x41 : UInt8) ++ ((0x41 : UInt8) :: List.replicate 44 (0x41 : UInt8))) := by
    have h1 : (300 : Nat) = 1 + (254 + (1 + 44)) := rfl
    rw [h1, replicate_add_eq 1, replicate_add_eq 254, replicate_add_eq 1]; rfl
  have hstep : ∀ k (rest : List UInt8) (b : UInt8) (cnt : Nat), cnt + k = 255 →
      rleEncode255Aux b cnt (List.replicate k b ++ rest) = rleEncode255Aux b 255 rest := by
    intro k
    induction k with
    | zero =>
      intro rest b cnt heq
      have h255 : cnt = 255 := by omega
      simp only [h255, List.replicate_zero, List.nil_append]
    | succ k' ih =>
      intro rest b cnt heq
      simp only [List.replicate_succ, List.cons_append, rleEncode255Aux]
      have hcond : (b == b) = true ∧ cnt < 255 := ⟨beq_self_eq_true b, by omega⟩
      simp only [hcond, and_self, ↓reduceIte]
      exact ih rest b (cnt + 1) (by omega)
  rw [hsplit, rleEncode255, hstep 254 _ (0x41 : UInt8) 1 rfl]
  simp only [rleEncode255Aux]
  have hnot : ¬ ((0x41 : UInt8) == 0x41 ∧ (255 : Nat) < 255) := by omega
  simp only [hnot, ↓reduceIte]
  rw [rleEncode255Aux_replicate_same (0x41 : UInt8) 44 1 (by decide)]

-- ============================================================================
-- Section 3: RV64IM Machine-Level OUT_BASE Proofs (Encoders & Decoders)
-- ============================================================================

def rleExact511EncWords : List (BitVec 32) :=
  [0x00059a63#32, 0x00083023#32, 0x00000513#32, 0x00000593#32, 0x00008067#32, 0x00359293#32, 0x005502b3#32, 0x00053303#32, 0x00100393#32, 0x00850e13#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x025e7c63#32, 0x000e3403#32, 0x00641863#32, 0x01f38663#32, 0x00138393#32, 0x01c0006f#32, 0x007eb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00040313#32, 0x00100393#32, 0x008e0e13#32, 0xfc5e68e3#32, 0x007eb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x000f0513#32, 0x00000593#32, 0x00008067#32]

def rleExact511DecWords : List (BitVec 32) :=
  [0x00053283#32, 0x00850e13#32, 0x00429313#32, 0x006e0333#32, 0x00080e93#32, 0x00000f13#32, 0x026e7663#32, 0x000e3383#32, 0x008e3403#32, 0x010e0e13#32, 0x00038c63#32, 0x008eb023#32, 0x008e8e93#32, 0x001f0f13#32, 0xfff38393#32, 0xfe0398e3#32, 0xfc6e6ee3#32, 0x000f0513#32, 0x00000593#32, 0x00008067#32]

def rleCorrected1024EncWords : List (BitVec 32) :=
  [0x00059863#32, 0x00000513#32, 0x00000593#32, 0x00008067#32, 0x00359293#32, 0x005502b3#32, 0x00053303#32, 0x00100393#32, 0x00850e13#32, 0x00080e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x025e7e63#32, 0x000e3403#32, 0x00641863#32, 0x01f38663#32, 0x00138393#32, 0x0200006f#32, 0x00839493#32, 0x0064e4b3#32, 0x009eb023#32, 0x008e8e93#32, 0x001f0f13#32, 0x00040313#32, 0x00100393#32, 0x008e0e13#32, 0xfc5e66e3#32, 0x00839493#32, 0x0064e4b3#32, 0x009eb023#32, 0x001f0f13#32, 0x000f0513#32, 0x00000593#32, 0x00008067#32]

def rleCorrected1024DecWords : List (BitVec 32) :=
  [0x00359293#32, 0x005502b3#32, 0x00050e13#32, 0x00080e93#32, 0x00000f13#32, 0x025e7863#32, 0x000e3303#32, 0x00835393#32, 0x0ff37413#32, 0x008e0e13#32, 0x00038c63#32, 0x008eb023#32, 0x008e8e93#32, 0x001f0f13#32, 0xfff38393#32, 0xfe0398e3#32, 0xfc5e6ce3#32, 0x000f0513#32, 0x00000593#32, 0x00008067#32]

def bytesToWords (bs : List UInt8) : List Word :=
  bs.map (fun b => BitVec.ofNat 64 b.toNat)

def packRunWord (r : Nat × UInt8) : Word :=
  BitVec.ofNat 64 ((r.1 <<< 8) ||| r.2.toNat)

def unpackRuns511Words (runs : List (Nat × UInt8)) : List Word :=
  BitVec.ofNat 64 runs.length :: runs.flatMap (fun r => [BitVec.ofNat 64 r.1, BitVec.ofNat 64 r.2.toNat])

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
       (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + c)
       (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) (hrd : rd ≠ .x0) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) : StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) : StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_ret {s : MachineState} {pc' : Word}
    (hstep : step s = some (((s.setReg .x0 (s.pc + 4#64)).setPC pc').addCost { branch := 1 })) :
    StepPC s pc' { branch := 1 } :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by simp⟩

private theorem fetch_at (ws : List (BitVec 32)) (k : Nat) (i : Instr)
    (hk : ws[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE ws (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE ws k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem inBase_add_toNat (off : Nat) (h : off < 0x4000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem outBase_add_toNat (off : Nat) (h : off < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 off).toNat = OUT_BASE.toNat + off := by
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem my_inBase_valid_dword (i : Nat) (hi : i < 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * i)) 8 = true := by
  unfold isValidAlignedAddr
  rw [inBase_add_toNat (8 * i) (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : IN_BASE.toNat = 0x40000000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

private theorem outBase_valid_dword (off : Nat) (hoff : off < 0xB000) (halign : off % 8 = 0) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 8 = true := by
  unfold isValidAlignedAddr
  rw [outBase_add_toNat off (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

private theorem writeDword_byte_ne (m : Word → BitVec 8) (base addr v : Word)
    (h : ∀ r : Nat, r < 8 → addr ≠ base + BitVec.ofNat 64 r) :
    writeDword m base v addr = m addr := by
  have h0 : addr ≠ base := by simpa using h 0 (by decide)
  have h1 : addr ≠ base + 1#64 := h 1 (by decide)
  have h2 : addr ≠ base + 2#64 := h 2 (by decide)
  have h3 : addr ≠ base + 3#64 := h 3 (by decide)
  have h4 : addr ≠ base + 4#64 := h 4 (by decide)
  have h5 : addr ≠ base + 5#64 := h 5 (by decide)
  have h6 : addr ≠ base + 6#64 := h 6 (by decide)
  have h7 : addr ≠ base + 7#64 := h 7 (by decide)
  unfold writeDword writeByte
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readDword_disjoint (m : Word → BitVec 8) (a1 a2 v : Word)
    (h : ∀ k r : Nat, k < 8 → r < 8 → a1 + BitVec.ofNat 64 k ≠ a2 + BitVec.ofNat 64 r) :
    readDword (writeDword m a2 v) a1 = readDword m a1 := by
  have hb : ∀ k : Nat, k < 8 → writeDword m a2 v (a1 + BitVec.ofNat 64 k) = m (a1 + BitVec.ofNat 64 k) :=
    fun k hk => writeDword_byte_ne m a2 (a1 + BitVec.ofNat 64 k) v (fun r hr => h k r hk hr)
  unfold readDword
  have b0 := hb 0 (by decide); simp at b0
  have b1 := hb 1 (by decide); have b2 := hb 2 (by decide); have b3 := hb 3 (by decide)
  have b4 := hb 4 (by decide); have b5 := hb 5 (by decide); have b6 := hb 6 (by decide); have b7 := hb 7 (by decide)
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem readDword_inBase_after_write_outBase (m : Word → BitVec 8) (i outOff : Nat) (v : Word)
    (hi : i < 1024) (hout : outOff < 0xB000) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 outOff) v) (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint
  intro k r hk hr heq
  have htn := congrArg BitVec.toNat heq
  have h1 : ((IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k).toNat = IN_BASE.toNat + (8 * i + k) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 * i + k) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
    exact inBase_add_toNat (8 * i + k) (by omega)
  have h2 : ((OUT_BASE + BitVec.ofNat 64 outOff) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + (outOff + r) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 outOff + BitVec.ofNat 64 r = BitVec.ofNat 64 (outOff + r) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
    exact outBase_add_toNat (outOff + r) (by omega)
  have hI : IN_BASE.toNat = 0x40000000 := rfl
  have hO : OUT_BASE.toNat = 0x40004000 := rfl
  omega

private theorem readDword_outBase_ne (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 1024) (hj : j < 1024) (hne : i ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v) (OUT_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint
  intro k r hk hr heq
  have htn := congrArg BitVec.toNat heq
  have h1 : ((OUT_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k).toNat = OUT_BASE.toNat + (8 * i + k) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 * i + k) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
    exact outBase_add_toNat (8 * i + k) (by omega)
  have h2 : ((OUT_BASE + BitVec.ofNat 64 (8 * j)) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + (8 * j + r) := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r = BitVec.ofNat 64 (8 * j + r) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]]
    exact outBase_add_toNat (8 * j + r) (by omega)
  omega

private theorem addr_add_imm (base : Word) (off d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (h : off + d < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + BitVec.signExtend 64 imm = base + BitVec.ofNat 64 (off + d) := by
  rw [himm, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_add_1 (k : Nat) (h : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  have h1 : BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_sub_1 (k : Nat) (h1 : 1 ≤ k) (h2 : k < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 0xfff#12 = BitVec.ofNat 64 (k - 1) := by
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hkMod]
  have hrew : k + (2 ^ 64 - 1) = (k - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right]

private theorem packRun_rv64 (cnt : Nat) (b : UInt8) (hc : cnt ≤ 255) :
    (BitVec.ofNat 64 cnt <<< (8#6).toNat) ||| BitVec.ofNat 64 b.toNat = packRunWord (cnt, b) := by
  unfold packRunWord
  apply BitVec.eq_of_toNat_eq
  have h8 : (8#6).toNat = 8 := rfl
  have hb : b.toNat < 256 := b.toNat_lt
  rw [h8, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsh : cnt <<< 8 = cnt * 256 := Nat.shiftLeft_eq cnt 8
  rw [hsh, Nat.mod_eq_of_lt (by omega)]
  have hor : (cnt * 256) ||| b.toNat < 2 ^ 64 := by
    have := Nat.or_lt_two_pow (x := cnt * 256) (y := b.toNat) (n := 16) (by omega) (by omega)
    omega
  rw [Nat.mod_eq_of_lt hor]

private theorem unpack_cnt_rv64 (r : Nat × UInt8) (hc : r.1 ≤ 255) :
    BitVec.ushiftRight (packRunWord r) (8#6).toNat = BitVec.ofNat 64 r.1 := by
  unfold packRunWord
  have h8 : (8#6).toNat = 8 := rfl
  rw [h8]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.ofNat 64 (r.1 <<< 8 ||| r.2.toNat) >>> 8).getLsbD i = (BitVec.ofNat 64 r.1).getLsbD i
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_or]
  by_cases hi8 : 8 + i < 64
  · have hb : r.2.toNat < 256 := r.2.toNat_lt
    have hbt : r.2.toNat.testBit (8 + i) = false := Nat.testBit_lt_two_pow (by
      have hpow : 256 ≤ 2 ^ (8 + i) := by
        have : 2 ^ 8 ≤ 2 ^ (8 + i) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega)
    have hge : 8 + i ≥ 8 := by omega
    have hsub : 8 + i - 8 = i := by omega
    simp only [hi8, hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft, hge, hsub, hbt, Bool.or_false]
  · have hct : r.1.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 256 ≤ 2 ^ i := by
        have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega)
    simp only [hi8, hi, decide_false, decide_true, Bool.false_and, Bool.true_and, hct]

private theorem unpack_val_rv64 (r : Nat × UInt8) (_hc : r.1 ≤ 255) :
    packRunWord r &&& BitVec.signExtend 64 255#12 = BitVec.ofNat 64 r.2.toNat := by
  unfold packRunWord
  have h255 : BitVec.signExtend 64 255#12 = BitVec.ofNat 64 255 := rfl
  rw [h255]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi8 : i < 8
  · have h255t : (255 : Nat).testBit i = true := by
      match i, hi8 with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
      | 4, _ => decide | 5, _ => decide | 6, _ => decide | 7, _ => decide
    have hnge : ¬ (i ≥ 8) := by omega
    simp [hi, h255t, hnge]
  · have h255f : (255 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 256 ≤ 2 ^ i := by
        have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega)
    have hb : r.2.toNat < 256 := r.2.toNat_lt
    have hbt : r.2.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 256 ≤ 2 ^ i := by
        have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega)
    simp [hi, h255f, hbt]

private theorem rleEncode255Aux_drop_step (bs : List UInt8) (k : Nat) (hk : k < bs.length)
    (cur : UInt8) (cnt : Nat) :
    rleEncode255Aux cur cnt (bs.drop k) =
      if bs[k]'hk == cur ∧ cnt < 255 then
        rleEncode255Aux cur (cnt + 1) (bs.drop (k + 1))
      else
        (cnt, cur) :: rleEncode255Aux (bs[k]'hk) 1 (bs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

/-- Full RV64IM `OUT_BASE` correctness for `rle_exact_511` encoder (`prog.bin`, 34 words):
    writes `[runs.length, len_0, val_0, ...]` verbatim into `OUT_BASE[0 .. 2*runs.length]`
    where `runs = rleEncode255 bs`. -/
theorem rv64_rle_exact_511_enc_correct (bs : List UInt8) (hLen : bs.length ≤ 511)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let s0 := initPureStateAtFrame standardFrame rleExact511EncWords
      { arrays := [bytesToWords bs], scalars := [] } entropyTape seedOpstTape
    let runs := rleEncode255 bs
    ∃ steps sF, stepN steps s0 = some sF ∧
      sF.pc = HALT_ADDR ∧
      sF.getReg .x10 = BitVec.ofNat 64 runs.length ∧
      sF.getReg .x11 = 0#64 ∧
      readDword sF.mem OUT_BASE = BitVec.ofNat 64 runs.length ∧
      (∀ r (hr : r < runs.length),
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 (runs[r]'hr).1 ∧
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 (runs[r]'hr).2.toNat) := by
  intro s0 runs
  have hcode0 : s0.code = loadWords CODE_BASE rleExact511EncWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE (bytesToWords bs) := by
    simp [s0, initPureStateAtFrame, standardFrame]
  have hmem0 : ∀ i (hi : i < bs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (bs[i]'hi).toNat := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE (bytesToWords bs) i (by simp [bytesToWords]; exact hi) (by simp [bytesToWords]; omega)]
    simp [bytesToWords]
  cases hbs : bs with
  | nil =>
    obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_pc (by
      have hf : s0.code s0.pc = some (encode (.BNE .x11 .x0 20#13)) := by
        rw [hcode0, hpc0]; simpa using fetch_at rleExact511EncWords 0 (.BNE .x11 .x0 20#13) rfl (by decide)
      have hx11 : s0.getReg .x11 = 0#64 := by simp [s0, initPureStateAtFrame, standardFrame, bytesToWords, hbs]; rfl
      have hst := step_BNE s0 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc0]; decide)
      rw [hx11, hpc0] at hst; simpa using hst)
    rw [hcode0] at hc1
    obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_mem (by
      have hf : s1.code s1.pc = some (encode (.SD .x16 .x0 0#12)) := by
        rw [hc1, hp1]; exact fetch_at rleExact511EncWords 1 (.SD .x16 .x0 0#12) rfl (by decide)
      have hx16 : s1.getReg .x16 = OUT_BASE := by rw [hr1]; rfl
      have hv : isValidAlignedAddr (s1.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
      have hst := step_SD s1 .x16 .x0 0#12 hf hv
      rw [hp1, hx16, add_zero_imm] at hst
      simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst)
    rw [hc1] at hc2
    obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
      have hf : s2.code s2.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
        rw [hc2, hp2]; exact fetch_at rleExact511EncWords 2 (.ADDI .x10 .x0 0#12) rfl (by decide)
      have hst := step_ADDI s2 .x10 .x0 0#12 hf
      rw [hp2] at hst; simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide, show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc2] at hc3; rw [hm2] at hm3
    obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
      have hf : s3.code s3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
        rw [hc3, hp3]; exact fetch_at rleExact511EncWords 3 (.ADDI .x11 .x0 0#12) rfl (by decide)
      have hst := step_ADDI s3 .x11 .x0 0#12 hf
      rw [hp3] at hst; simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide, show s3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc3] at hc4; rw [hm3] at hm4
    obtain ⟨s5, hs5, hp5, _, hm5, _, hr5⟩ := mk_step_ret (by
      have hf : s4.code s4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hc4, hp4]; exact fetch_at rleExact511EncWords 4 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1 : s4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1]; rfl
      have hst := step_JALR s4 .x0 .x1 0#12 hf (by rw [hx1]; decide)
      rw [hx1] at hst; simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    rw [hm4] at hm5
    refine ⟨5, s5, by rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl,
      hp5, by simp [hr5, hr4, hr3, runs, hbs, rleEncode255], by simp [hr5, hr4], ?_, ?_⟩
    · rw [hm5]; simp [runs, hbs, rleEncode255, readDword_writeDword_same]
    · intro r hr; simp [runs, hbs, rleEncode255] at hr
  | cons b0 tl =>
    subst hbs
    have hpos : 1 ≤ (b0 :: tl).length := by simp
    -- Emit-last epilogue (idx 27..33)
    have hepi : ∀ (s : MachineState) (done : List (Nat × UInt8)) (cur : UInt8) (cnt : Nat),
        done.length < 511 → 1 ≤ cnt → cnt ≤ 255 →
        s.code = loadWords CODE_BASE rleExact511EncWords → s.pc = CODE_BASE + 108#64 →
        s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
        s.getReg .x6 = BitVec.ofNat 64 cur.toNat → s.getReg .x7 = BitVec.ofNat 64 cnt →
        s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * done.length) →
        s.getReg .x30 = BitVec.ofNat 64 done.length →
        (∀ r (hr : r < done.length),
          readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 (done[r]'hr).1 ∧
          readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 (done[r]'hr).2.toNat) →
        ∃ sF, stepN 7 s = some sF ∧ sF.pc = HALT_ADDR ∧
          sF.getReg .x10 = BitVec.ofNat 64 (done.length + 1) ∧ sF.getReg .x11 = 0#64 ∧
          readDword sF.mem OUT_BASE = BitVec.ofNat 64 (done.length + 1) ∧
          (∀ r (hr : r < (done ++ [(cnt, cur)]).length),
            readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 ((done ++ [(cnt, cur)])[r]'hr).1 ∧
            readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 ((done ++ [(cnt, cur)])[r]'hr).2.toNat) := by
      intro s done cur cnt hrc _ _ hsc hpc hx1 hx16 hx6 hx7 hx29 hx30 hprev
      obtain ⟨e1, he1, hpe1, hce1, hme1, _, hre1⟩ := mk_step_mem (by
        have hf : s.code s.pc = some (encode (.SD .x29 .x7 0#12)) := by
          rw [hsc, hpc]; exact fetch_at rleExact511EncWords 27 (.SD .x29 .x7 0#12) rfl (by decide)
        have hv : isValidAlignedAddr (s.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hx29, add_zero_imm]; exact outBase_valid_dword (8 + 16 * done.length) (by omega) (by omega)
        have hst := step_SD s .x29 .x7 0#12 hf hv
        rw [hpc, hx29, hx7, add_zero_imm] at hst
        simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst)
      rw [hsc] at hce1
      obtain ⟨e2, he2, hpe2, hce2, hme2, _, hre2⟩ := mk_step_mem (by
        have hf : e1.code e1.pc = some (encode (.SD .x29 .x6 8#12)) := by
          rw [hce1, hpe1]; exact fetch_at rleExact511EncWords 28 (.SD .x29 .x6 8#12) rfl (by decide)
        have had : e1.getReg .x29 + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * done.length)) := by
          rw [hre1, hx29, addr_add_imm OUT_BASE (8 + 16 * done.length) 8 8#12 rfl (by omega)]
          congr 2; omega
        have hv : isValidAlignedAddr (e1.getReg .x29 + BitVec.signExtend 64 8#12) 8 = true := by
          rw [had]; exact outBase_valid_dword (8 * (2 + 2 * done.length)) (by omega) (by omega)
        have hst := step_SD e1 .x29 .x6 8#12 hf hv
        rw [hpe1, had, hre1, hx6] at hst
        simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide] using hst)
      rw [hce1] at hce2
      obtain ⟨e3, he3, hpe3, hce3, hme3, _, hre3⟩ := mk_step_reg (by
        have hf : e2.code e2.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
          rw [hce2, hpe2]; exact fetch_at rleExact511EncWords 29 (.ADDI .x30 .x30 1#12) rfl (by decide)
        have hx30_2 : e2.getReg .x30 = BitVec.ofNat 64 done.length := by rw [hre2, hre1]; exact hx30
        have hst := step_ADDI e2 .x30 .x30 1#12 hf
        rw [hpe2, hx30_2, ofNat_add_1 done.length (by omega)] at hst
        simpa [show (CODE_BASE + 116#64) + 4#64 = CODE_BASE + 120#64 by decide] using hst) (by decide)
      rw [hce2] at hce3; rw [hme2] at hme3
      obtain ⟨e4, he4, hpe4, hce4, hme4, _, hre4⟩ := mk_step_mem (by
        have hf : e3.code e3.pc = some (encode (.SD .x16 .x30 0#12)) := by
          rw [hce3, hpe3]; exact fetch_at rleExact511EncWords 30 (.SD .x16 .x30 0#12) rfl (by decide)
        have hx16_3 : e3.getReg .x16 = OUT_BASE := by simp [hre3, hre2, hre1, hx16]
        have hx30_3 : e3.getReg .x30 = BitVec.ofNat 64 (done.length + 1) := by rw [hre3 .x30]; rfl
        have hv : isValidAlignedAddr (e3.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hx16_3, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
        have hst := step_SD e3 .x16 .x30 0#12 hf hv
        rw [hpe3, hx16_3, hx30_3, add_zero_imm] at hst
        simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst)
      rw [hce3] at hce4
      obtain ⟨e5, he5, hpe5, hce5, hme5, _, hre5⟩ := mk_step_reg (by
        have hf : e4.code e4.pc = some (encode (.ADDI .x10 .x30 0#12)) := by
          rw [hce4, hpe4]; exact fetch_at rleExact511EncWords 31 (.ADDI .x10 .x30 0#12) rfl (by decide)
        have hx30_4 : e4.getReg .x30 = BitVec.ofNat 64 (done.length + 1) := by rw [hre4, hre3]; rfl
        have hst := step_ADDI e4 .x10 .x30 0#12 hf
        rw [hpe4, hx30_4, add_zero_imm] at hst
        simpa [show (CODE_BASE + 124#64) + 4#64 = CODE_BASE + 128#64 by decide] using hst) (by decide)
      rw [hce4] at hce5; rw [hme4] at hme5
      obtain ⟨e6, he6, hpe6, hce6, hme6, _, hre6⟩ := mk_step_reg (by
        have hf : e5.code e5.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
          rw [hce5, hpe5]; exact fetch_at rleExact511EncWords 32 (.ADDI .x11 .x0 0#12) rfl (by decide)
        have hst := step_ADDI e5 .x11 .x0 0#12 hf
        rw [hpe5] at hst; simpa [show (CODE_BASE + 128#64) + 4#64 = CODE_BASE + 132#64 by decide, show e5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
      rw [hce5] at hce6; rw [hme5] at hme6
      obtain ⟨e7, he7, hpe7, _, hme7, _, hre7⟩ := mk_step_ret (by
        have hf : e6.code e6.pc = some (encode (.JALR .x0 .x1 0#12)) := by
          rw [hce6, hpe6]; exact fetch_at rleExact511EncWords 33 (.JALR .x0 .x1 0#12) rfl (by decide)
        have hx1_6 : e6.getReg .x1 = HALT_ADDR := by simp [hre6, hre5, hre4, hre3, hre2, hre1, hx1]
        have hst := step_JALR e6 .x0 .x1 0#12 hf (by rw [hx1_6]; decide)
        rw [hx1_6] at hst; simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
      rw [hme6] at hme7
      refine ⟨e7, by rw [stepN_cons 6 s e1 he1, stepN_cons 5 e1 e2 he2, stepN_cons 4 e2 e3 he3, stepN_cons 3 e3 e4 he4,
                         stepN_cons 2 e4 e5 he5, stepN_cons 1 e5 e6 he6, stepN_cons 0 e6 e7 he7]; rfl,
        hpe7, by rw [hre7, hre6]; simp [hre5], by rw [hre7, hre6]; rfl,
        by rw [hme7, readDword_writeDword_same], ?_⟩
      intro r hr
      simp only [List.length_append, List.length_singleton] at hr
      have hmem0 : e7.mem = writeDword e3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (BitVec.ofNat 64 (done.length + 1)) := by
        simpa using hme7
      have h1eq : 8 + 16 * done.length = 8 * (1 + 2 * done.length) := by omega
      rw [hmem0, readDword_outBase_ne _ (1 + 2 * r) 0 _ (by omega) (by decide) (by omega),
          readDword_outBase_ne _ (2 + 2 * r) 0 _ (by omega) (by decide) (by omega), hme3]
      by_cases hlt : r < done.length
      · rw [List.getElem_append_left hlt]
        rw [readDword_outBase_ne _ (1 + 2 * r) (2 + 2 * done.length) _ (by omega) (by omega) (by omega),
            readDword_outBase_ne _ (2 + 2 * r) (2 + 2 * done.length) _ (by omega) (by omega) (by omega),
            hme1, h1eq,
            readDword_outBase_ne _ (1 + 2 * r) (1 + 2 * done.length) _ (by omega) (by omega) (by omega),
            readDword_outBase_ne _ (2 + 2 * r) (1 + 2 * done.length) _ (by omega) (by omega) (by omega)]
        exact hprev r hlt
      · have hreq : r = done.length := by omega
        subst hreq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        constructor
        · rw [readDword_outBase_ne _ (1 + 2 * done.length) (2 + 2 * done.length) _ (by omega) (by omega) (by omega),
              hme1, h1eq, readDword_writeDword_same]
        · rw [readDword_writeDword_same]
    -- Prologue (idx 0, 5..12)
    have hne0 : (BitVec.ofNat 64 (b0 :: tl).length != 0#64) = true := by
      simp only [bne_iff_ne]; intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
      have h0 : (0#64 : Word).toNat = 0 := rfl; omega
    obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_pc (by
      have hf : s0.code s0.pc = some (encode (.BNE .x11 .x0 20#13)) := by
        rw [hcode0, hpc0]; simpa using fetch_at rleExact511EncWords 0 (.BNE .x11 .x0 20#13) rfl (by decide)
      have hx11 : s0.getReg .x11 = BitVec.ofNat 64 (b0 :: tl).length := by
        change BitVec.ofNat 64 (bytesToWords (b0 :: tl)).length = BitVec.ofNat 64 (b0 :: tl).length
        simp [bytesToWords]
      have hx0 : s0.getReg .x0 = 0#64 := rfl
      have hst := step_BNE s0 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc0]; decide)
      rw [hx11, hx0, hne0, hpc0] at hst
      simpa [show CODE_BASE + BitVec.signExtend 64 20#13 = CODE_BASE + 20#64 by decide] using hst)
    rw [hcode0] at hc1
    obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
      have hf : s1.code s1.pc = some (encode (.SLLI .x5 .x11 3#6)) := by
        rw [hc1, hp1]; exact fetch_at rleExact511EncWords 5 (.SLLI .x5 .x11 3#6) rfl (by decide)
      have hx11 : s1.getReg .x11 = BitVec.ofNat 64 (b0 :: tl).length := by
        rw [hr1]; change BitVec.ofNat 64 (bytesToWords (b0 :: tl)).length = BitVec.ofNat 64 (b0 :: tl).length
        simp [bytesToWords]
      have hst := step_SLLI s1 .x5 .x11 3#6 hf
      have hsh : BitVec.ofNat 64 (b0 :: tl).length <<< (3#6).toNat = BitVec.ofNat 64 (8 * (b0 :: tl).length) := by
        apply BitVec.eq_of_toNat_eq; have h3 : (3#6).toNat = 3 := rfl
        rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hp1, hx11, hsh] at hst; simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
    rw [hc1] at hc2; rw [hm1] at hm2
    obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
      have hf : s2.code s2.pc = some (encode (.ADD .x5 .x10 .x5)) := by
        rw [hc2, hp2]; exact fetch_at rleExact511EncWords 6 (.ADD .x5 .x10 .x5) rfl (by decide)
      have hx10 : s2.getReg .x10 = IN_BASE := by simp [hr2, hr1]; rfl
      have hx5 : s2.getReg .x5 = BitVec.ofNat 64 (8 * (b0 :: tl).length) := by rw [hr2]; rfl
      have hst := step_ADD s2 .x5 .x10 .x5 hf
      rw [hp2, hx10, hx5] at hst; simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
    rw [hc2] at hc3; rw [hm2] at hm3
    obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
      have hf : s3.code s3.pc = some (encode (.LD .x6 .x10 0#12)) := by
        rw [hc3, hp3]; exact fetch_at rleExact511EncWords 7 (.LD .x6 .x10 0#12) rfl (by decide)
      have hx10 : s3.getReg .x10 = IN_BASE := by simp [hr3, hr2, hr1]; rfl
      have hv : isValidAlignedAddr (s3.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx10, add_zero_imm]; simpa using my_inBase_valid_dword 0 (by decide)
      have hst := step_LD s3 .x6 .x10 0#12 hf hv
      have hld : readDword s3.mem IN_BASE = BitVec.ofNat 64 b0.toNat := by
        rw [hm3]; simpa using hmem0 0 hpos
      rw [hp3, hx10, add_zero_imm, hld] at hst; simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
    rw [hc3] at hc4; rw [hm3] at hm4
    obtain ⟨s5, hs5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
      have hf : s4.code s4.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
        rw [hc4, hp4]; exact fetch_at rleExact511EncWords 8 (.ADDI .x7 .x0 1#12) rfl (by decide)
      have hst := step_ADDI s4 .x7 .x0 1#12 hf
      rw [hp4] at hst; simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide, show s4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
    rw [hc4] at hc5; rw [hm4] at hm5
    obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_reg (by
      have hf : s5.code s5.pc = some (encode (.ADDI .x28 .x10 8#12)) := by
        rw [hc5, hp5]; exact fetch_at rleExact511EncWords 9 (.ADDI .x28 .x10 8#12) rfl (by decide)
      have hx10 : s5.getReg .x10 = IN_BASE := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
      have hst := step_ADDI s5 .x28 .x10 8#12 hf
      rw [hp5, hx10] at hst; simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide, show IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 8 by decide] using hst) (by decide)
    rw [hc5] at hc6; rw [hm5] at hm6
    obtain ⟨s7, hs7, hp7, hc7, hm7, _, hr7⟩ := mk_step_reg (by
      have hf : s6.code s6.pc = some (encode (.ADDI .x29 .x16 8#12)) := by
        rw [hc6, hp6]; exact fetch_at rleExact511EncWords 10 (.ADDI .x29 .x16 8#12) rfl (by decide)
      have hx16 : s6.getReg .x16 = OUT_BASE := by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
      have hst := step_ADDI s6 .x29 .x16 8#12 hf
      rw [hp6, hx16] at hst; simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide, show OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 8 by decide] using hst) (by decide)
    rw [hc6] at hc7; rw [hm6] at hm7
    obtain ⟨s8, hs8, hp8, hc8, hm8, _, hr8⟩ := mk_step_reg (by
      have hf : s7.code s7.pc = some (encode (.ADDI .x30 .x0 0#12)) := by
        rw [hc7, hp7]; exact fetch_at rleExact511EncWords 11 (.ADDI .x30 .x0 0#12) rfl (by decide)
      have hst := step_ADDI s7 .x30 .x0 0#12 hf
      rw [hp7] at hst; simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide, show s7.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc7] at hc8; rw [hm7] at hm8
    obtain ⟨s9, hs9, hp9, hc9, hm9, _, hr9⟩ := mk_step_reg (by
      have hf : s8.code s8.pc = some (encode (.ADDI .x31 .x0 255#12)) := by
        rw [hc8, hp8]; exact fetch_at rleExact511EncWords 12 (.ADDI .x31 .x0 255#12) rfl (by decide)
      have hst := step_ADDI s8 .x31 .x0 255#12 hf
      rw [hp8] at hst; simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide, show s8.getReg .x0 + BitVec.signExtend 64 255#12 = 255#64 by simp] using hst) (by decide)
    rw [hc8] at hc9; rw [hm8] at hm9
    have hpro9 : stepN 9 s0 = some s9 := by
      rw [stepN_cons 8 s0 s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3, stepN_cons 5 s3 s4 hs4,
          stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9]; rfl
    cases htl : tl with
    | nil =>
      subst htl
      have hultF : BitVec.ult (s9.getReg .x28) (s9.getReg .x5) = false := by
        simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, BitVec.ult]
      obtain ⟨s10, hs10, hp10, hc10, hm10, _, hr10⟩ := mk_step_pc (by
        have hf : s9.code s9.pc = some (encode (.BGEU .x28 .x5 56#13)) := by
          rw [hc9, hp9]; exact fetch_at rleExact511EncWords 13 (.BGEU .x28 .x5 56#13) rfl (by decide)
        have hst := step_BGEU s9 .x28 .x5 56#13 hf rfl (fun _ => by rw [hp9]; decide)
        rw [hultF, hp9] at hst; simpa [show (CODE_BASE + 52#64) + BitVec.signExtend 64 56#13 = CODE_BASE + 108#64 by decide] using hst)
      rw [hc9] at hc10
      obtain ⟨sF, hsF, hpF, hx10F, hx11F, h0F, hrunsF⟩ :=
        hepi s10 [] b0 1 (by decide) (by decide) (by decide) hc10 hp10
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5])
          (by simp [hr10, hr9, hr8, hr7])
          (by simp [hr10, hr9, hr8]) (fun _ hr => by cases hr)
      refine ⟨9 + 1 + 7, sF, stepN_trans (stepN_trans hpro9 (by rw [stepN_cons 0 s9 s10 hs10]; rfl)) hsF,
        hpF, ?_, hx11F, ?_, ?_⟩
      · simpa [runs, rleEncode255, rleEncode255Aux] using hx10F
      · simpa [runs, rleEncode255, rleEncode255Aux] using h0F
      · simpa [runs, rleEncode255, rleEncode255Aux] using hrunsF
    | cons b1 tl' =>
      subst htl
      have hultT : BitVec.ult (s9.getReg .x28) (s9.getReg .x5) = true := by
        have hx28_9 : s9.getReg .x28 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr9, hr8, hr7, hr6]
        have hx5_9 : s9.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (b0 :: b1 :: tl').length) := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3]
        rw [hx28_9, hx5_9]; unfold BitVec.ult
        rw [inBase_add_toNat 8 (by decide), inBase_add_toNat (8 * (b0 :: b1 :: tl').length) (by omega)]
        exact decide_eq_true (by simp only [List.length_cons]; omega)
      obtain ⟨s10, hs10, hp10, hc10, hm10, _, hr10⟩ := mk_step_pc (by
        have hf : s9.code s9.pc = some (encode (.BGEU .x28 .x5 56#13)) := by
          rw [hc9, hp9]; exact fetch_at rleExact511EncWords 13 (.BGEU .x28 .x5 56#13) rfl (by decide)
        have hst := step_BGEU s9 .x28 .x5 56#13 hf rfl (fun _ => by rw [hp9]; decide)
        rw [hultT, hp9] at hst; simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
      rw [hc9] at hc10; rw [hm9] at hm10
      let xs := b0 :: b1 :: tl'
      have hxsLen : xs.length ≤ 511 := hLen
      have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (done : List (Nat × UInt8)) (cur : UInt8) (cnt : Nat),
          k + rem = xs.length → 1 ≤ k → 1 ≤ rem →
          done.length < k → 1 ≤ cnt → cnt ≤ 255 →
          done ++ rleEncode255Aux cur cnt (xs.drop k) = rleEncode255 xs →
          s.code = loadWords CODE_BASE rleExact511EncWords → s.pc = CODE_BASE + 56#64 →
          s.getReg .x1 = HALT_ADDR →
          s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
          s.getReg .x6 = BitVec.ofNat 64 cur.toNat →
          s.getReg .x7 = BitVec.ofNat 64 cnt →
          s.getReg .x16 = OUT_BASE →
          s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
          s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * done.length) →
          s.getReg .x30 = BitVec.ofNat 64 done.length →
          s.getReg .x31 = 255#64 →
          (∀ i (hi : i < xs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (xs[i]'hi).toNat) →
          (∀ r (hr : r < done.length),
            readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 (done[r]'hr).1 ∧
            readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 (done[r]'hr).2.toNat) →
          ∃ st sF, stepN st s = some sF ∧ sF.pc = HALT_ADDR ∧
            sF.getReg .x10 = BitVec.ofNat 64 (rleEncode255 xs).length ∧ sF.getReg .x11 = 0#64 ∧
            readDword sF.mem OUT_BASE = BitVec.ofNat 64 (rleEncode255 xs).length ∧
            (∀ r (hr : r < (rleEncode255 xs).length),
              readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 ((rleEncode255 xs)[r]'hr).1 ∧
              readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 ((rleEncode255 xs)[r]'hr).2.toNat) := by
        intro rem
        induction rem with
        | zero => intro _ _ _ _ _ _ _ h; omega
        | succ rem' ih =>
          intro s k done cur cnt hsum hk1 _ hrcK hcnt1 hcnt255 hinv hcode hpc hx1 hx5 hx6 hx7 hx16 hx28 hx29 hx30 hx31 hmemI hmemO
          have hkLt : k < xs.length := by omega
          let b := xs[k]'hkLt
          obtain ⟨sA, hsA, hpA, hcA, hmA, _, hrA⟩ := mk_step_reg (by
            have hf : s.code s.pc = some (encode (.LD .x8 .x28 0#12)) := by
              rw [hcode, hpc]; exact fetch_at rleExact511EncWords 14 (.LD .x8 .x28 0#12) rfl (by decide)
            have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hx28, add_zero_imm]; exact my_inBase_valid_dword k (by omega)
            have hst := step_LD s .x8 .x28 0#12 hf hv
            rw [hpc, hx28, add_zero_imm, hmemI k hkLt] at hst
            simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
          rw [hcode] at hcA
          -- Flush helper (idx 19..24 -> idx 25)
          have hflush : ∀ (sFl : MachineState),
              sFl.code = loadWords CODE_BASE rleExact511EncWords → sFl.pc = CODE_BASE + 76#64 →
              sFl.getReg .x1 = HALT_ADDR → sFl.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
              sFl.getReg .x6 = BitVec.ofNat 64 cur.toNat → sFl.getReg .x7 = BitVec.ofNat 64 cnt →
              sFl.getReg .x8 = BitVec.ofNat 64 b.toNat → sFl.getReg .x16 = OUT_BASE →
              sFl.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              sFl.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * done.length) →
              sFl.getReg .x30 = BitVec.ofNat 64 done.length → sFl.getReg .x31 = 255#64 →
              sFl.mem = s.mem →
              ∃ sM, stepN 6 sFl = some sM ∧ sM.pc = CODE_BASE + 100#64 ∧
                sM.code = loadWords CODE_BASE rleExact511EncWords ∧
                sM.getReg .x1 = HALT_ADDR ∧ sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                sM.getReg .x6 = BitVec.ofNat 64 b.toNat ∧ sM.getReg .x7 = 1#64 ∧
                sM.getReg .x16 = OUT_BASE ∧ sM.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                sM.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * (done.length + 1)) ∧
                sM.getReg .x30 = BitVec.ofNat 64 (done.length + 1) ∧ sM.getReg .x31 = 255#64 ∧
                (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (xs[i]'hi).toNat) ∧
                (∀ r (hr : r < (done ++ [(cnt, cur)]).length),
                  readDword sM.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 ((done ++ [(cnt, cur)])[r]'hr).1 ∧
                  readDword sM.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 ((done ++ [(cnt, cur)])[r]'hr).2.toNat) := by
            intro sFl hcF hpF hx1F hx5F hx6F hx7F hx8F hx16F hx28F hx29F hx30F hx31F hmF
            obtain ⟨f1, hf1, hpf1, hcf1, hmf1, _, hrf1⟩ := mk_step_mem (by
              have hf : sFl.code sFl.pc = some (encode (.SD .x29 .x7 0#12)) := by
                rw [hcF, hpF]; exact fetch_at rleExact511EncWords 19 (.SD .x29 .x7 0#12) rfl (by decide)
              have hv : isValidAlignedAddr (sFl.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hx29F, add_zero_imm]; exact outBase_valid_dword (8 + 16 * done.length) (by omega) (by omega)
              have hst := step_SD sFl .x29 .x7 0#12 hf hv
              rw [hpF, hx29F, hx7F, add_zero_imm] at hst
              simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst)
            rw [hcF] at hcf1
            obtain ⟨f2, hf2, hpf2, hcf2, hmf2, _, hrf2⟩ := mk_step_mem (by
              have hf : f1.code f1.pc = some (encode (.SD .x29 .x6 8#12)) := by
                rw [hcf1, hpf1]; exact fetch_at rleExact511EncWords 20 (.SD .x29 .x6 8#12) rfl (by decide)
              have had : f1.getReg .x29 + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * done.length)) := by
                rw [hrf1, hx29F, addr_add_imm OUT_BASE (8 + 16 * done.length) 8 8#12 rfl (by omega)]; congr 2; omega
              have hv : isValidAlignedAddr (f1.getReg .x29 + BitVec.signExtend 64 8#12) 8 = true := by
                rw [had]; exact outBase_valid_dword (8 * (2 + 2 * done.length)) (by omega) (by omega)
              have hst := step_SD f1 .x29 .x6 8#12 hf hv
              rw [hpf1, had, hrf1, hx6F] at hst
              simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide] using hst)
            rw [hcf1] at hcf2
            obtain ⟨f3, hf3, hpf3, hcf3, hmf3, _, hrf3⟩ := mk_step_reg (by
              have hf : f2.code f2.pc = some (encode (.ADDI .x29 .x29 16#12)) := by
                rw [hcf2, hpf2]; exact fetch_at rleExact511EncWords 21 (.ADDI .x29 .x29 16#12) rfl (by decide)
              have hx29_2 : f2.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * done.length) := by rw [hrf2, hrf1]; exact hx29F
              have hst := step_ADDI f2 .x29 .x29 16#12 hf
              rw [hpf2, hx29_2, addr_add_imm OUT_BASE (8 + 16 * done.length) 16 16#12 rfl (by omega),
                  show 8 + 16 * done.length + 16 = 8 + 16 * (done.length + 1) by omega] at hst
              simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide] using hst) (by decide)
            rw [hcf2] at hcf3; rw [hmf2] at hmf3
            obtain ⟨f4, hf4, hpf4, hcf4, hmf4, _, hrf4⟩ := mk_step_reg (by
              have hf : f3.code f3.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
                rw [hcf3, hpf3]; exact fetch_at rleExact511EncWords 22 (.ADDI .x30 .x30 1#12) rfl (by decide)
              have hx30_3 : f3.getReg .x30 = BitVec.ofNat 64 done.length := by simp [hrf3, hrf2, hrf1, hx30F]
              have hst := step_ADDI f3 .x30 .x30 1#12 hf
              rw [hpf3, hx30_3, ofNat_add_1 done.length (by omega)] at hst
              simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide] using hst) (by decide)
            rw [hcf3] at hcf4; rw [hmf3] at hmf4
            obtain ⟨f5, hf5, hpf5, hcf5, hmf5, _, hrf5⟩ := mk_step_reg (by
              have hf : f4.code f4.pc = some (encode (.ADDI .x6 .x8 0#12)) := by
                rw [hcf4, hpf4]; exact fetch_at rleExact511EncWords 23 (.ADDI .x6 .x8 0#12) rfl (by decide)
              have hx8_4 : f4.getReg .x8 = BitVec.ofNat 64 b.toNat := by simp [hrf4, hrf3, hrf2, hrf1, hx8F]
              have hst := step_ADDI f4 .x6 .x8 0#12 hf
              rw [hpf4, hx8_4, add_zero_imm] at hst
              simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
            rw [hcf4] at hcf5; rw [hmf4] at hmf5
            obtain ⟨f6, hf6, hpf6, hcf6, hmf6, _, hrf6⟩ := mk_step_reg (by
              have hf : f5.code f5.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
                rw [hcf5, hpf5]; exact fetch_at rleExact511EncWords 24 (.ADDI .x7 .x0 1#12) rfl (by decide)
              have hst := step_ADDI f5 .x7 .x0 1#12 hf
              rw [hpf5] at hst; simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide, show f5.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hcf5] at hcf6; rw [hmf5] at hmf6
            refine ⟨f6, by rw [stepN_cons 5 sFl f1 hf1, stepN_cons 4 f1 f2 hf2, stepN_cons 3 f2 f3 hf3,
                               stepN_cons 2 f3 f4 hf4, stepN_cons 1 f4 f5 hf5, stepN_cons 0 f5 f6 hf6]; rfl,
              hpf6, hcf6, by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx1F],
              by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx5F],
              by simp [hrf6, hrf5], by rw [hrf6 .x7]; rfl,
              by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx16F],
              by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx28F],
              by simp [hrf6, hrf5, hrf4, hrf3], by simp [hrf6, hrf5, hrf4],
              by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx31F], ?_, ?_⟩
            · intro i hi
              rw [hmf6, readDword_inBase_after_write_outBase _ i (8 * (2 + 2 * done.length)) _ (by omega) (by omega),
                  hmf1, readDword_inBase_after_write_outBase _ i (8 + 16 * done.length) _ (by omega) (by omega), hmF]
              exact hmemI i hi
            · intro r hr
              simp only [List.length_append, List.length_singleton] at hr
              have h1eq : 8 + 16 * done.length = 8 * (1 + 2 * done.length) := by omega
              rw [hmf6]
              by_cases hlt : r < done.length
              · rw [List.getElem_append_left hlt,
                    readDword_outBase_ne _ (1 + 2 * r) (2 + 2 * done.length) _ (by omega) (by omega) (by omega),
                    readDword_outBase_ne _ (2 + 2 * r) (2 + 2 * done.length) _ (by omega) (by omega) (by omega),
                    hmf1, h1eq,
                    readDword_outBase_ne _ (1 + 2 * r) (1 + 2 * done.length) _ (by omega) (by omega) (by omega),
                    readDword_outBase_ne _ (2 + 2 * r) (1 + 2 * done.length) _ (by omega) (by omega) (by omega), hmF]
                exact hmemO r hlt
              · have hreq : r = done.length := by omega
                subst hreq
                rw [List.getElem_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact ⟨by rw [readDword_outBase_ne _ (1 + 2 * done.length) (2 + 2 * done.length) _ (by omega) (by omega) (by omega),
                              hmf1, h1eq, readDword_writeDword_same],
                       by rw [readDword_writeDword_same]⟩
          -- Branch on merge vs flush -> join at idx 25 (PC = CODE_BASE + 100)
          have hjoin : ∃ stM sM done' cur' cnt', stepN stM s = some sM ∧
              done'.length ≤ k ∧ 1 ≤ cnt' ∧ cnt' ≤ 255 ∧
              done' ++ rleEncode255Aux cur' cnt' (xs.drop (k + 1)) = rleEncode255 xs ∧
              sM.pc = CODE_BASE + 100#64 ∧ sM.code = loadWords CODE_BASE rleExact511EncWords ∧
              sM.getReg .x1 = HALT_ADDR ∧ sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
              sM.getReg .x6 = BitVec.ofNat 64 cur'.toNat ∧ sM.getReg .x7 = BitVec.ofNat 64 cnt' ∧
              sM.getReg .x16 = OUT_BASE ∧ sM.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
              sM.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * done'.length) ∧
              sM.getReg .x30 = BitVec.ofNat 64 done'.length ∧ sM.getReg .x31 = 255#64 ∧
              (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (xs[i]'hi).toNat) ∧
              (∀ r (hr : r < done'.length),
                readDword sM.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 (done'[r]'hr).1 ∧
                readDword sM.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 (done'[r]'hr).2.toNat) := by
            rw [rleEncode255Aux_drop_step xs k hkLt cur cnt] at hinv
            by_cases hEqB : b = cur
            · have hneF : (sA.getReg .x8 != sA.getReg .x6) = false := by rw [hrA .x8, hrA .x6]; simp [hx6, b, hEqB]
              obtain ⟨sB, hsB, hpB, hcB, hmB, _, hrB⟩ := mk_step_pc (by
                have hf : sA.code sA.pc = some (encode (.BNE .x8 .x6 16#13)) := by
                  rw [hcA, hpA]; exact fetch_at rleExact511EncWords 15 (.BNE .x8 .x6 16#13) rfl (by decide)
                have hst := step_BNE sA .x8 .x6 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                rw [hneF, hpA] at hst; simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
              rw [hcA] at hcB; rw [hmA] at hmB
              by_cases hFull : cnt = 255
              · have heqT : (sB.getReg .x7 == sB.getReg .x31) = true := by rw [hrB .x7, hrB .x31, hrA .x7, hrA .x31]; simp [hx7, hx31, hFull]
                obtain ⟨sC, hsC, hpC, hcC, hmC, _, hrC⟩ := mk_step_pc (by
                  have hf : sB.code sB.pc = some (encode (.BEQ .x7 .x31 12#13)) := by
                    rw [hcB, hpB]; exact fetch_at rleExact511EncWords 16 (.BEQ .x7 .x31 12#13) rfl (by decide)
                  have hst := step_BEQ sB .x7 .x31 12#13 hf rfl (fun _ => by rw [hpB]; decide)
                  rw [heqT, hpB] at hst; simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 76#64 by decide] using hst)
                rw [hcB] at hcC; rw [hmB] at hmC
                obtain ⟨sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M, hmemIM, hmemOM⟩ :=
                  hflush sC hcC hpC (by simp [hrC, hrB, hrA, hx1]) (by simp [hrC, hrB, hrA, hx5])
                    (by simp [hrC, hrB, hrA, hx6]) (by simp [hrC, hrB, hrA, hx7]) (by simp [hrC, hrB, hrA, b])
                    (by simp [hrC, hrB, hrA, hx16]) (by simp [hrC, hrB, hrA, hx28]) (by simp [hrC, hrB, hrA, hx29])
                    (by simp [hrC, hrB, hrA, hx30]) (by simp [hrC, hrB, hrA, hx31]) hmC
                have hinv' : (done ++ [(cnt, cur)]) ++ rleEncode255Aux b 1 (xs.drop (k + 1)) = rleEncode255 xs := by
                  have hnot : ¬ ((xs[k]'hkLt == cur) = true ∧ cnt < 255) := by omega
                  simp only [hnot, ↓reduceIte] at hinv
                  simpa [List.append_assoc] using hinv
                refine ⟨3 + 6, sM, done ++ [(cnt, cur)], b, 1,
                  stepN_trans (by rw [stepN_cons 2 s sA hsA, stepN_cons 1 sA sB hsB, stepN_cons 0 sB sC hsC]; rfl) hsM,
                  by simp; omega, by decide, by decide, hinv', hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M,
                  by simpa using hx29M, by simpa using hx30M, hx31M, hmemIM, hmemOM⟩
              · have heqF : (sB.getReg .x7 == sB.getReg .x31) = false := by
                  rw [hrB .x7, hrB .x31, hrA .x7, hrA .x31]; simp only [reduceCtorEq, ↓reduceIte, hx7, hx31, beq_eq_false_iff_ne]
                  intro heq; have hn := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn; have h255 : (255#64 : Word).toNat = 255 := rfl; omega
                obtain ⟨sC, hsC, hpC, hcC, hmC, _, hrC⟩ := mk_step_pc (by
                  have hf : sB.code sB.pc = some (encode (.BEQ .x7 .x31 12#13)) := by
                    rw [hcB, hpB]; exact fetch_at rleExact511EncWords 16 (.BEQ .x7 .x31 12#13) rfl (by decide)
                  have hst := step_BEQ sB .x7 .x31 12#13 hf rfl (fun _ => by rw [hpB]; decide)
                  rw [heqF, hpB] at hst; simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst)
                rw [hcB] at hcC; rw [hmB] at hmC
                obtain ⟨sD, hsD, hpD, hcD, hmD, _, hrD⟩ := mk_step_reg (by
                  have hf : sC.code sC.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
                    rw [hcC, hpC]; exact fetch_at rleExact511EncWords 17 (.ADDI .x7 .x7 1#12) rfl (by decide)
                  have hx7C : sC.getReg .x7 = BitVec.ofNat 64 cnt := by simp [hrC, hrB, hrA, hx7]
                  have hst := step_ADDI sC .x7 .x7 1#12 hf
                  rw [hpC, hx7C, ofNat_add_1 cnt (by omega)] at hst
                  simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst) (by decide)
                rw [hcC] at hcD; rw [hmC] at hmD
                obtain ⟨sE, hsE, hpE, hcE, hmE, _, hrE⟩ := mk_step_pc (by
                  have hf : sD.code sD.pc = some (encode (.JAL .x0 28#21)) := by
                    rw [hcD, hpD]; exact fetch_at rleExact511EncWords 18 (.JAL .x0 28#21) rfl (by decide)
                  have hst := step_JAL sD .x0 28#21 hf rfl (by rw [hpD]; decide)
                  simp only [MachineState.setReg_x0] at hst
                  rw [hpD] at hst; simpa [show (CODE_BASE + 72#64) + BitVec.signExtend 64 28#21 = CODE_BASE + 100#64 by decide] using hst)
                rw [hcD] at hcE; rw [hmD] at hmE
                have hinv' : done ++ rleEncode255Aux cur (cnt + 1) (xs.drop (k + 1)) = rleEncode255 xs := by
                  have hcond : (xs[k]'hkLt == cur) = true ∧ cnt < 255 := ⟨by simp [b, hEqB], by omega⟩
                  simpa [hcond] using hinv
                refine ⟨5, sE, done, cur, cnt + 1,
                  by rw [stepN_cons 4 s sA hsA, stepN_cons 3 sA sB hsB, stepN_cons 2 sB sC hsC, stepN_cons 1 sC sD hsD, stepN_cons 0 sD sE hsE]; rfl,
                  by omega, by omega, by omega, hinv', hpE, hcE,
                  by simp [hrE, hrD, hrC, hrB, hrA, hx1], by simp [hrE, hrD, hrC, hrB, hrA, hx5],
                  by simp [hrE, hrD, hrC, hrB, hrA, hx6], by rw [hrE, hrD]; rfl,
                  by simp [hrE, hrD, hrC, hrB, hrA, hx16], by simp [hrE, hrD, hrC, hrB, hrA, hx28],
                  by simp [hrE, hrD, hrC, hrB, hrA, hx29], by simp [hrE, hrD, hrC, hrB, hrA, hx30],
                  by simp [hrE, hrD, hrC, hrB, hrA, hx31], by rw [hmE]; exact hmemI, by rw [hmE]; exact hmemO⟩
            · have hneT : (sA.getReg .x8 != sA.getReg .x6) = true := by
                rw [hrA .x8, hrA .x6]; simp only [↓reduceIte, reduceCtorEq, hx6, bne_iff_ne]
                intro heq; apply hEqB
                have hn := congrArg BitVec.toNat heq
                have hbl : (xs[k]'hkLt).toNat < 256 := b.toNat_lt; have hcl : cur.toNat < 256 := cur.toNat_lt
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
                exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
              obtain ⟨sB, hsB, hpB, hcB, hmB, _, hrB⟩ := mk_step_pc (by
                have hf : sA.code sA.pc = some (encode (.BNE .x8 .x6 16#13)) := by
                  rw [hcA, hpA]; exact fetch_at rleExact511EncWords 15 (.BNE .x8 .x6 16#13) rfl (by decide)
                have hst := step_BNE sA .x8 .x6 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                rw [hneT, hpA] at hst; simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 76#64 by decide] using hst)
              rw [hcA] at hcB; rw [hmA] at hmB
              obtain ⟨sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M, hmemIM, hmemOM⟩ :=
                hflush sB hcB hpB (by simp [hrB, hrA, hx1]) (by simp [hrB, hrA, hx5])
                  (by simp [hrB, hrA, hx6]) (by simp [hrB, hrA, hx7]) (by simp [hrB, hrA, b])
                  (by simp [hrB, hrA, hx16]) (by simp [hrB, hrA, hx28]) (by simp [hrB, hrA, hx29])
                  (by simp [hrB, hrA, hx30]) (by simp [hrB, hrA, hx31]) hmB
              have hinv' : (done ++ [(cnt, cur)]) ++ rleEncode255Aux b 1 (xs.drop (k + 1)) = rleEncode255 xs := by
                have hbf : (xs[k]'hkLt == cur) = false := beq_false_of_ne hEqB
                simp only [hbf, Bool.false_eq_true, false_and, ↓reduceIte] at hinv
                simpa [List.append_assoc] using hinv
              refine ⟨2 + 6, sM, done ++ [(cnt, cur)], b, 1,
                stepN_trans (by rw [stepN_cons 1 s sA hsA, stepN_cons 0 sA sB hsB]; rfl) hsM,
                by simp; omega, by decide, by decide, hinv', hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M,
                by simpa using hx29M, by simpa using hx30M, hx31M, hmemIM, hmemOM⟩
          obtain ⟨stM, sM, done', cur', cnt', hsM, hrc', hcnt1', hcnt255', hinv', hpM, hcM,
            hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M, hmemIM, hmemOM⟩ := hjoin
          obtain ⟨sN, hsN, hpN, hcN, hmN, _, hrN⟩ := mk_step_reg (by
            have hf : sM.code sM.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
              rw [hcM, hpM]; exact fetch_at rleExact511EncWords 25 (.ADDI .x28 .x28 8#12) rfl (by decide)
            have hst := step_ADDI sM .x28 .x28 8#12 hf
            rw [hpM, hx28M, addr_add_imm IN_BASE (8 * k) 8 8#12 rfl (by omega), show 8 * k + 8 = 8 * (k + 1) by omega] at hst
            simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide] using hst) (by decide)
          rw [hcM] at hcN
          cases rem' with
          | zero =>
            have hEqLen : k + 1 = xs.length := by omega
            have hultN : BitVec.ult (sN.getReg .x28) (sN.getReg .x5) = false := by
              rw [hrN .x28, hrN .x5]; simp [hx5M, hEqLen, BitVec.ult]
            obtain ⟨sP, hsP, hpP, hcP, hmP, _, hrP⟩ := mk_step_pc (by
              have hf : sN.code sN.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48)))) := by
                rw [hcN, hpN]; exact fetch_at rleExact511EncWords 26 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
              have hst := step_BLTU sN .x28 .x5 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpN]; decide)
              rw [hultN, hpN] at hst; simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
            rw [hcN] at hcP; rw [hmN] at hmP
            have hfinalEq : done' ++ [(cnt', cur')] = rleEncode255 xs := by
              rw [hEqLen, List.drop_length] at hinv'; simpa [rleEncode255Aux] using hinv'
            obtain ⟨sF, hsF, hpF, hx10F, hx11F, h0F, hrunsF⟩ :=
              hepi sP done' cur' cnt' (by omega) hcnt1' hcnt255' hcP hpP
                (by simp [hrP, hrN, hx1M]) (by simp [hrP, hrN, hx16M])
                (by simp [hrP, hrN, hx6M]) (by simp [hrP, hrN, hx7M])
                (by simp [hrP, hrN, hx29M]) (by simp [hrP, hrN, hx30M])
                (by rw [hmP]; exact hmemOM)
            have hlenEq : done'.length + 1 = (rleEncode255 xs).length := by
              rw [← hfinalEq]; simp
            refine ⟨stM + 2 + 7, sF,
              stepN_trans (stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)) hsF,
              hpF, by rw [← hlenEq]; exact hx10F, hx11F, by rw [← hlenEq]; exact h0F,
              by simpa [hfinalEq] using hrunsF⟩
          | succ rem'' =>
            have hultN : BitVec.ult (sN.getReg .x28) (sN.getReg .x5) = true := by
              rw [hrN .x28, hrN .x5]; simp only [↓reduceIte, reduceCtorEq, hx5M]
              unfold BitVec.ult
              rw [inBase_add_toNat (8 * (k + 1)) (by omega), inBase_add_toNat (8 * xs.length) (by omega)]
              exact decide_eq_true (by omega)
            obtain ⟨sP, hsP, hpP, hcP, hmP, _, hrP⟩ := mk_step_pc (by
              have hf : sN.code sN.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48)))) := by
                rw [hcN, hpN]; exact fetch_at rleExact511EncWords 26 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
              have hst := step_BLTU sN .x28 .x5 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpN]; decide)
              rw [hultN, hpN] at hst
              simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 48)) = CODE_BASE + 56#64 by decide] using hst)
            rw [hcN] at hcP; rw [hmN] at hmP
            obtain ⟨stR, sF, hsR, hpF, hx10F, hx11F, h0F, hrunsF⟩ :=
              ih sP (k + 1) done' cur' cnt' (by omega) (by omega) (by omega) (by omega) hcnt1' hcnt255' hinv'
                hcP hpP (by simp [hrP, hrN, hx1M]) (by simp [hrP, hrN, hx5M])
                (by simp [hrP, hrN, hx6M]) (by simp [hrP, hrN, hx7M]) (by simp [hrP, hrN, hx16M])
                (by simp [hrP, hrN]) (by simp [hrP, hrN, hx29M]) (by simp [hrP, hrN, hx30M])
                (by simp [hrP, hrN, hx31M]) (by rw [hmP]; exact hmemIM) (by rw [hmP]; exact hmemOM)
            exact ⟨stM + 2 + stR, sF,
              stepN_trans (stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)) hsR,
              hpF, hx10F, hx11F, h0F, hrunsF⟩
      obtain ⟨stL, sF, hsL, hpF, hx10F, hx11F, h0F, hrunsF⟩ :=
        hloop (xs.length - 1) s10 1 [] b0 1 (by simp only [xs, List.length_cons]; omega) (by decide) (by simp only [xs, List.length_cons]; omega)
          (by decide) (by decide) (by decide) (by simp [xs, rleEncode255]) hc10 hp10
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, xs])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
          (by simp [hr10, hr9, hr8, hr7, hr6])
          (by simp [hr10, hr9, hr8, hr7])
          (by simp [hr10, hr9, hr8])
          (by simp [hr10, hr9])
          (by rw [hm10]; exact hmem0) (fun _ hr => by cases hr)
      exact ⟨9 + 1 + stL, sF, stepN_trans (stepN_trans hpro9 (by rw [stepN_cons 0 s9 s10 hs10]; rfl)) hsL,
        hpF, hx10F, hx11F, h0F, hrunsF⟩

/-- Full RV64IM `OUT_BASE` correctness for `rle_corrected_1024` packed encoder (`prog.bin`, 34 words):
    writes `(cnt <<< 8) ||| val` verbatim into `OUT_BASE[0 .. runs.length - 1]` for all `bs.length ≤ 1024`,
    including the 513-byte and 1024-byte alternating boundaries. -/
theorem rv64_rle_corrected_1024_enc_correct (bs : List UInt8) (hLen : bs.length ≤ 1024)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let s0 := initPureStateAtFrame standardFrame rleCorrected1024EncWords
      { arrays := [bytesToWords bs], scalars := [] } entropyTape seedOpstTape
    let runs := rleEncode255 bs
    ∃ steps sF, stepN steps s0 = some sF ∧
      sF.pc = HALT_ADDR ∧
      sF.getReg .x10 = BitVec.ofNat 64 runs.length ∧
      sF.getReg .x11 = 0#64 ∧
      (∀ r (hr : r < runs.length),
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord (runs[r]'hr)) := by
  intro s0 runs
  have hcode0 : s0.code = loadWords CODE_BASE rleCorrected1024EncWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE (bytesToWords bs) := by
    simp [s0, initPureStateAtFrame, standardFrame]
  have hmem0 : ∀ i (hi : i < bs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (bs[i]'hi).toNat := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE (bytesToWords bs) i (by simp [bytesToWords]; exact hi) (by simp [bytesToWords]; omega)]
    simp [bytesToWords]
  cases hbs : bs with
  | nil =>
    obtain ⟨s1, hs1, hp1, hc1, _, _, hr1⟩ := mk_step_pc (by
      have hf : s0.code s0.pc = some (encode (.BNE .x11 .x0 16#13)) := by
        rw [hcode0, hpc0]; simpa using fetch_at rleCorrected1024EncWords 0 (.BNE .x11 .x0 16#13) rfl (by decide)
      have hx11 : s0.getReg .x11 = 0#64 := by simp [s0, initPureStateAtFrame, standardFrame, bytesToWords, hbs]; rfl
      have hst := step_BNE s0 .x11 .x0 16#13 hf rfl (fun _ => by rw [hpc0]; decide)
      rw [hx11, hpc0] at hst; simpa using hst)
    rw [hcode0] at hc1
    obtain ⟨s2, hs2, hp2, hc2, _, _, hr2⟩ := mk_step_reg (by
      have hf : s1.code s1.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
        rw [hc1, hp1]; exact fetch_at rleCorrected1024EncWords 1 (.ADDI .x10 .x0 0#12) rfl (by decide)
      have hst := step_ADDI s1 .x10 .x0 0#12 hf
      rw [hp1] at hst; simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide, show s1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc1] at hc2
    obtain ⟨s3, hs3, hp3, hc3, _, _, hr3⟩ := mk_step_reg (by
      have hf : s2.code s2.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
        rw [hc2, hp2]; exact fetch_at rleCorrected1024EncWords 2 (.ADDI .x11 .x0 0#12) rfl (by decide)
      have hst := step_ADDI s2 .x11 .x0 0#12 hf
      rw [hp2] at hst; simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide, show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc2] at hc3
    obtain ⟨s4, hs4, hp4, _, _, _, hr4⟩ := mk_step_ret (by
      have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hc3, hp3]; exact fetch_at rleCorrected1024EncWords 3 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1 : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1]; rfl
      have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1]; decide)
      rw [hx1] at hst; simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    refine ⟨4, s4, by rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl,
      hp4, by simp [hr4, hr3, hr2, runs, hbs, rleEncode255], by simp [hr4, hr3],
      fun _ hr => by simp [runs, hbs, rleEncode255] at hr⟩
  | cons b0 tl =>
    subst hbs
    have hpos : 1 ≤ (b0 :: tl).length := by simp
    -- Emit-last epilogue (idx 27..33)
    have hepi : ∀ (s : MachineState) (done : List (Nat × UInt8)) (cur : UInt8) (cnt : Nat),
        done.length < 1024 → 1 ≤ cnt → cnt ≤ 255 →
        s.code = loadWords CODE_BASE rleCorrected1024EncWords → s.pc = CODE_BASE + 108#64 →
        s.getReg .x1 = HALT_ADDR →
        s.getReg .x6 = BitVec.ofNat 64 cur.toNat → s.getReg .x7 = BitVec.ofNat 64 cnt →
        s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) →
        s.getReg .x30 = BitVec.ofNat 64 done.length →
        (∀ r (hr : r < done.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord (done[r]'hr)) →
        ∃ sF, stepN 7 s = some sF ∧ sF.pc = HALT_ADDR ∧
          sF.getReg .x10 = BitVec.ofNat 64 (done.length + 1) ∧ sF.getReg .x11 = 0#64 ∧
          (∀ r (hr : r < (done ++ [(cnt, cur)]).length),
            readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord ((done ++ [(cnt, cur)])[r]'hr)) := by
      intro s done cur cnt hrc _ hcnt255 hsc hpc hx1 hx6 hx7 hx29 hx30 hprev
      obtain ⟨e1, he1, hpe1, hce1, hme1, _, hre1⟩ := mk_step_reg (by
        have hf : s.code s.pc = some (encode (.SLLI .x9 .x7 8#6)) := by
          rw [hsc, hpc]; exact fetch_at rleCorrected1024EncWords 27 (.SLLI .x9 .x7 8#6) rfl (by decide)
        have hst := step_SLLI s .x9 .x7 8#6 hf
        rw [hpc, hx7] at hst; simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst) (by decide)
      rw [hsc] at hce1
      obtain ⟨e2, he2, hpe2, hce2, hme2, _, hre2⟩ := mk_step_reg (by
        have hf : e1.code e1.pc = some (encode (.OR .x9 .x9 .x6)) := by
          rw [hce1, hpe1]; exact fetch_at rleCorrected1024EncWords 28 (.OR .x9 .x9 .x6) rfl (by decide)
        have hst := step_OR e1 .x9 .x9 .x6 hf
        rw [hpe1, hre1 .x9, hre1 .x6] at hst; simp only [↓reduceIte, reduceCtorEq, hx6] at hst
        simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide] using hst) (by decide)
      rw [hce1] at hce2; rw [hme1] at hme2
      obtain ⟨e3, he3, hpe3, hce3, hme3, _, hre3⟩ := mk_step_mem (by
        have hf : e2.code e2.pc = some (encode (.SD .x29 .x9 0#12)) := by
          rw [hce2, hpe2]; exact fetch_at rleCorrected1024EncWords 29 (.SD .x29 .x9 0#12) rfl (by decide)
        have hx29_2 : e2.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) := by simp [hre2, hre1, hx29]
        have hx9_2 : e2.getReg .x9 = packRunWord (cnt, cur) := by simp [hre2]; exact packRun_rv64 cnt cur hcnt255
        have hv : isValidAlignedAddr (e2.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hx29_2, add_zero_imm]; exact outBase_valid_dword (8 * done.length) (by omega) (by omega)
        have hst := step_SD e2 .x29 .x9 0#12 hf hv
        rw [hpe2, hx29_2, hx9_2, add_zero_imm] at hst
        simpa [show (CODE_BASE + 116#64) + 4#64 = CODE_BASE + 120#64 by decide] using hst)
      rw [hce2] at hce3
      obtain ⟨e4, he4, hpe4, hce4, hme4, _, hre4⟩ := mk_step_reg (by
        have hf : e3.code e3.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
          rw [hce3, hpe3]; exact fetch_at rleCorrected1024EncWords 30 (.ADDI .x30 .x30 1#12) rfl (by decide)
        have hx30_3 : e3.getReg .x30 = BitVec.ofNat 64 done.length := by simp [hre3, hre2, hre1, hx30]
        have hst := step_ADDI e3 .x30 .x30 1#12 hf
        rw [hpe3, hx30_3, ofNat_add_1 done.length (by omega)] at hst
        simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst) (by decide)
      rw [hce3] at hce4; rw [hme3] at hme4
      obtain ⟨e5, he5, hpe5, hce5, hme5, _, hre5⟩ := mk_step_reg (by
        have hf : e4.code e4.pc = some (encode (.ADDI .x10 .x30 0#12)) := by
          rw [hce4, hpe4]; exact fetch_at rleCorrected1024EncWords 31 (.ADDI .x10 .x30 0#12) rfl (by decide)
        have hx30_4 : e4.getReg .x30 = BitVec.ofNat 64 (done.length + 1) := by rw [hre4 .x30]; rfl
        have hst := step_ADDI e4 .x10 .x30 0#12 hf
        rw [hpe4, hx30_4, add_zero_imm] at hst
        simpa [show (CODE_BASE + 124#64) + 4#64 = CODE_BASE + 128#64 by decide] using hst) (by decide)
      rw [hce4] at hce5; rw [hme4] at hme5
      obtain ⟨e6, he6, hpe6, hce6, hme6, _, hre6⟩ := mk_step_reg (by
        have hf : e5.code e5.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
          rw [hce5, hpe5]; exact fetch_at rleCorrected1024EncWords 32 (.ADDI .x11 .x0 0#12) rfl (by decide)
        have hst := step_ADDI e5 .x11 .x0 0#12 hf
        rw [hpe5] at hst; simpa [show (CODE_BASE + 128#64) + 4#64 = CODE_BASE + 132#64 by decide, show e5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
      rw [hce5] at hce6; rw [hme5] at hme6
      obtain ⟨e7, he7, hpe7, _, hme7, _, hre7⟩ := mk_step_ret (by
        have hf : e6.code e6.pc = some (encode (.JALR .x0 .x1 0#12)) := by
          rw [hce6, hpe6]; exact fetch_at rleCorrected1024EncWords 33 (.JALR .x0 .x1 0#12) rfl (by decide)
        have hx1_6 : e6.getReg .x1 = HALT_ADDR := by simp [hre6, hre5, hre4, hre3, hre2, hre1, hx1]
        have hst := step_JALR e6 .x0 .x1 0#12 hf (by rw [hx1_6]; decide)
        rw [hx1_6] at hst; simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
      rw [hme6] at hme7
      refine ⟨e7, by rw [stepN_cons 6 s e1 he1, stepN_cons 5 e1 e2 he2, stepN_cons 4 e2 e3 he3, stepN_cons 3 e3 e4 he4,
                         stepN_cons 2 e4 e5 he5, stepN_cons 1 e5 e6 he6, stepN_cons 0 e6 e7 he7]; rfl,
        hpe7, by rw [hre7, hre6]; simp [hre5], by rw [hre7, hre6]; rfl, ?_⟩
      intro r hr
      simp only [List.length_append, List.length_singleton] at hr
      rw [hme7]
      by_cases hlt : r < done.length
      · rw [List.getElem_append_left hlt, readDword_outBase_ne _ r done.length _ (by omega) (by omega) (by omega), hme2]
        exact hprev r hlt
      · have hreq : r = done.length := by omega
        subst hreq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton, readDword_writeDword_same]
    -- Prologue (idx 0, 4..11)
    have hne0 : (BitVec.ofNat 64 (b0 :: tl).length != 0#64) = true := by
      simp only [bne_iff_ne]; intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
      have h0 : (0#64 : Word).toNat = 0 := rfl; omega
    obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_pc (by
      have hf : s0.code s0.pc = some (encode (.BNE .x11 .x0 16#13)) := by
        rw [hcode0, hpc0]; simpa using fetch_at rleCorrected1024EncWords 0 (.BNE .x11 .x0 16#13) rfl (by decide)
      have hx11 : s0.getReg .x11 = BitVec.ofNat 64 (b0 :: tl).length := by
        change BitVec.ofNat 64 (bytesToWords (b0 :: tl)).length = BitVec.ofNat 64 (b0 :: tl).length
        simp [bytesToWords]
      have hx0 : s0.getReg .x0 = 0#64 := rfl
      have hst := step_BNE s0 .x11 .x0 16#13 hf rfl (fun _ => by rw [hpc0]; decide)
      rw [hx11, hx0, hne0, hpc0] at hst; simpa [show CODE_BASE + BitVec.signExtend 64 16#13 = CODE_BASE + 16#64 by decide] using hst)
    rw [hcode0] at hc1
    obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
      have hf : s1.code s1.pc = some (encode (.SLLI .x5 .x11 3#6)) := by
        rw [hc1, hp1]; exact fetch_at rleCorrected1024EncWords 4 (.SLLI .x5 .x11 3#6) rfl (by decide)
      have hx11 : s1.getReg .x11 = BitVec.ofNat 64 (b0 :: tl).length := by
        rw [hr1]; change BitVec.ofNat 64 (bytesToWords (b0 :: tl)).length = BitVec.ofNat 64 (b0 :: tl).length
        simp [bytesToWords]
      have hst := step_SLLI s1 .x5 .x11 3#6 hf
      have hsh : BitVec.ofNat 64 (b0 :: tl).length <<< (3#6).toNat = BitVec.ofNat 64 (8 * (b0 :: tl).length) := by
        apply BitVec.eq_of_toNat_eq; have h3 : (3#6).toNat = 3 := rfl
        rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hp1, hx11, hsh] at hst; simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst) (by decide)
    rw [hc1] at hc2; rw [hm1] at hm2
    obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
      have hf : s2.code s2.pc = some (encode (.ADD .x5 .x10 .x5)) := by
        rw [hc2, hp2]; exact fetch_at rleCorrected1024EncWords 5 (.ADD .x5 .x10 .x5) rfl (by decide)
      have hx10 : s2.getReg .x10 = IN_BASE := by simp [hr2, hr1]; rfl
      have hx5 : s2.getReg .x5 = BitVec.ofNat 64 (8 * (b0 :: tl).length) := by rw [hr2]; rfl
      have hst := step_ADD s2 .x5 .x10 .x5 hf
      rw [hp2, hx10, hx5] at hst; simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
    rw [hc2] at hc3; rw [hm2] at hm3
    obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
      have hf : s3.code s3.pc = some (encode (.LD .x6 .x10 0#12)) := by
        rw [hc3, hp3]; exact fetch_at rleCorrected1024EncWords 6 (.LD .x6 .x10 0#12) rfl (by decide)
      have hx10 : s3.getReg .x10 = IN_BASE := by simp [hr3, hr2, hr1]; rfl
      have hv : isValidAlignedAddr (s3.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx10, add_zero_imm]; simpa using my_inBase_valid_dword 0 (by decide)
      have hst := step_LD s3 .x6 .x10 0#12 hf hv
      have hld : readDword s3.mem IN_BASE = BitVec.ofNat 64 b0.toNat := by
        rw [hm3]; simpa using hmem0 0 hpos
      rw [hp3, hx10, add_zero_imm, hld] at hst; simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
    rw [hc3] at hc4; rw [hm3] at hm4
    obtain ⟨s5, hs5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
      have hf : s4.code s4.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
        rw [hc4, hp4]; exact fetch_at rleCorrected1024EncWords 7 (.ADDI .x7 .x0 1#12) rfl (by decide)
      have hst := step_ADDI s4 .x7 .x0 1#12 hf
      rw [hp4] at hst; simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide, show s4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
    rw [hc4] at hc5; rw [hm4] at hm5
    obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_reg (by
      have hf : s5.code s5.pc = some (encode (.ADDI .x28 .x10 8#12)) := by
        rw [hc5, hp5]; exact fetch_at rleCorrected1024EncWords 8 (.ADDI .x28 .x10 8#12) rfl (by decide)
      have hx10 : s5.getReg .x10 = IN_BASE := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
      have hst := step_ADDI s5 .x28 .x10 8#12 hf
      rw [hp5, hx10] at hst; simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide, show IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 8 by decide] using hst) (by decide)
    rw [hc5] at hc6; rw [hm5] at hm6
    obtain ⟨s7, hs7, hp7, hc7, hm7, _, hr7⟩ := mk_step_reg (by
      have hf : s6.code s6.pc = some (encode (.ADDI .x29 .x16 0#12)) := by
        rw [hc6, hp6]; exact fetch_at rleCorrected1024EncWords 9 (.ADDI .x29 .x16 0#12) rfl (by decide)
      have hx16 : s6.getReg .x16 = OUT_BASE := by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
      have hst := step_ADDI s6 .x29 .x16 0#12 hf
      rw [hp6, hx16, add_zero_imm] at hst; simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
    rw [hc6] at hc7; rw [hm6] at hm7
    obtain ⟨s8, hs8, hp8, hc8, hm8, _, hr8⟩ := mk_step_reg (by
      have hf : s7.code s7.pc = some (encode (.ADDI .x30 .x0 0#12)) := by
        rw [hc7, hp7]; exact fetch_at rleCorrected1024EncWords 10 (.ADDI .x30 .x0 0#12) rfl (by decide)
      have hst := step_ADDI s7 .x30 .x0 0#12 hf
      rw [hp7] at hst; simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide, show s7.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hc7] at hc8; rw [hm7] at hm8
    obtain ⟨s9, hs9, hp9, hc9, hm9, _, hr9⟩ := mk_step_reg (by
      have hf : s8.code s8.pc = some (encode (.ADDI .x31 .x0 255#12)) := by
        rw [hc8, hp8]; exact fetch_at rleCorrected1024EncWords 11 (.ADDI .x31 .x0 255#12) rfl (by decide)
      have hst := step_ADDI s8 .x31 .x0 255#12 hf
      rw [hp8] at hst; simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide, show s8.getReg .x0 + BitVec.signExtend 64 255#12 = 255#64 by simp] using hst) (by decide)
    rw [hc8] at hc9; rw [hm8] at hm9
    have hpro9 : stepN 9 s0 = some s9 := by
      rw [stepN_cons 8 s0 s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3, stepN_cons 5 s3 s4 hs4,
          stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9]; rfl
    cases htl : tl with
    | nil =>
      subst htl
      have hultF : BitVec.ult (s9.getReg .x28) (s9.getReg .x5) = false := by
        simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, BitVec.ult]
      obtain ⟨s10, hs10, hp10, hc10, _, _, hr10⟩ := mk_step_pc (by
        have hf : s9.code s9.pc = some (encode (.BGEU .x28 .x5 60#13)) := by
          rw [hc9, hp9]; exact fetch_at rleCorrected1024EncWords 12 (.BGEU .x28 .x5 60#13) rfl (by decide)
        have hst := step_BGEU s9 .x28 .x5 60#13 hf rfl (fun _ => by rw [hp9]; decide)
        rw [hultF, hp9] at hst; simpa [show (CODE_BASE + 48#64) + BitVec.signExtend 64 60#13 = CODE_BASE + 108#64 by decide] using hst)
      rw [hc9] at hc10
      obtain ⟨sF, hsF, hpF, hx10F, hx11F, hrunsF⟩ :=
        hepi s10 [] b0 1 (by decide) (by decide) (by decide) hc10 hp10
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5])
          (by simp [hr10, hr9, hr8, hr7]) (by simp [hr10, hr9, hr8]) (fun _ hr => by cases hr)
      exact ⟨9 + 1 + 7, sF, stepN_trans (stepN_trans hpro9 (by rw [stepN_cons 0 s9 s10 hs10]; rfl)) hsF,
        hpF, by simpa [runs, rleEncode255, rleEncode255Aux] using hx10F, hx11F,
        by simpa [runs, rleEncode255, rleEncode255Aux] using hrunsF⟩
    | cons b1 tl' =>
      subst htl
      have hultT : BitVec.ult (s9.getReg .x28) (s9.getReg .x5) = true := by
        have hx28_9 : s9.getReg .x28 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr9, hr8, hr7, hr6]
        have hx5_9 : s9.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (b0 :: b1 :: tl').length) := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3]
        rw [hx28_9, hx5_9]; unfold BitVec.ult
        rw [inBase_add_toNat 8 (by decide), inBase_add_toNat (8 * (b0 :: b1 :: tl').length) (by omega)]
        exact decide_eq_true (by simp only [List.length_cons]; omega)
      obtain ⟨s10, hs10, hp10, hc10, hm10, _, hr10⟩ := mk_step_pc (by
        have hf : s9.code s9.pc = some (encode (.BGEU .x28 .x5 60#13)) := by
          rw [hc9, hp9]; exact fetch_at rleCorrected1024EncWords 12 (.BGEU .x28 .x5 60#13) rfl (by decide)
        have hst := step_BGEU s9 .x28 .x5 60#13 hf rfl (fun _ => by rw [hp9]; decide)
        rw [hultT, hp9] at hst; simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
      rw [hc9] at hc10; rw [hm9] at hm10
      let xs := b0 :: b1 :: tl'
      have hxsLen : xs.length ≤ 1024 := hLen
      have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (done : List (Nat × UInt8)) (cur : UInt8) (cnt : Nat),
          k + rem = xs.length → 1 ≤ k → 1 ≤ rem →
          done.length < k → 1 ≤ cnt → cnt ≤ 255 →
          done ++ rleEncode255Aux cur cnt (xs.drop k) = rleEncode255 xs →
          s.code = loadWords CODE_BASE rleCorrected1024EncWords → s.pc = CODE_BASE + 52#64 →
          s.getReg .x1 = HALT_ADDR →
          s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
          s.getReg .x6 = BitVec.ofNat 64 cur.toNat → s.getReg .x7 = BitVec.ofNat 64 cnt →
          s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
          s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) →
          s.getReg .x30 = BitVec.ofNat 64 done.length → s.getReg .x31 = 255#64 →
          (∀ i (hi : i < xs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (xs[i]'hi).toNat) →
          (∀ r (hr : r < done.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord (done[r]'hr)) →
          ∃ st sF, stepN st s = some sF ∧ sF.pc = HALT_ADDR ∧
            sF.getReg .x10 = BitVec.ofNat 64 (rleEncode255 xs).length ∧ sF.getReg .x11 = 0#64 ∧
            (∀ r (hr : r < (rleEncode255 xs).length),
              readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord ((rleEncode255 xs)[r]'hr)) := by
        intro rem
        induction rem with
        | zero => intro _ _ _ _ _ _ _ h; omega
        | succ rem' ih =>
          intro s k done cur cnt hsum hk1 _ hrcK hcnt1 hcnt255 hinv hcode hpc hx1 hx5 hx6 hx7 hx28 hx29 hx30 hx31 hmemI hmemO
          have hkLt : k < xs.length := by omega
          let b := xs[k]'hkLt
          obtain ⟨sA, hsA, hpA, hcA, hmA, _, hrA⟩ := mk_step_reg (by
            have hf : s.code s.pc = some (encode (.LD .x8 .x28 0#12)) := by
              rw [hcode, hpc]; exact fetch_at rleCorrected1024EncWords 13 (.LD .x8 .x28 0#12) rfl (by decide)
            have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
              rw [hx28, add_zero_imm]; exact my_inBase_valid_dword k (by omega)
            have hst := step_LD s .x8 .x28 0#12 hf hv
            rw [hpc, hx28, add_zero_imm, hmemI k hkLt] at hst
            simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
          rw [hcode] at hcA
          -- Flush helper (idx 18..24 -> idx 25)
          have hflush : ∀ (sFl : MachineState),
              sFl.code = loadWords CODE_BASE rleCorrected1024EncWords → sFl.pc = CODE_BASE + 72#64 →
              sFl.getReg .x1 = HALT_ADDR → sFl.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
              sFl.getReg .x6 = BitVec.ofNat 64 cur.toNat → sFl.getReg .x7 = BitVec.ofNat 64 cnt →
              sFl.getReg .x8 = BitVec.ofNat 64 b.toNat → sFl.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              sFl.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) →
              sFl.getReg .x30 = BitVec.ofNat 64 done.length → sFl.getReg .x31 = 255#64 →
              sFl.mem = s.mem →
              ∃ sM, stepN 7 sFl = some sM ∧ sM.pc = CODE_BASE + 100#64 ∧
                sM.code = loadWords CODE_BASE rleCorrected1024EncWords ∧
                sM.getReg .x1 = HALT_ADDR ∧ sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                sM.getReg .x6 = BitVec.ofNat 64 b.toNat ∧ sM.getReg .x7 = 1#64 ∧
                sM.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                sM.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * (done.length + 1)) ∧
                sM.getReg .x30 = BitVec.ofNat 64 (done.length + 1) ∧ sM.getReg .x31 = 255#64 ∧
                (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (xs[i]'hi).toNat) ∧
                (∀ r (hr : r < (done ++ [(cnt, cur)]).length),
                  readDword sM.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord ((done ++ [(cnt, cur)])[r]'hr)) := by
            intro sFl hcF hpF hx1F hx5F hx6F hx7F hx8F hx28F hx29F hx30F hx31F hmF
            obtain ⟨f1, hf1, hpf1, hcf1, hmf1, _, hrf1⟩ := mk_step_reg (by
              have hf : sFl.code sFl.pc = some (encode (.SLLI .x9 .x7 8#6)) := by
                rw [hcF, hpF]; exact fetch_at rleCorrected1024EncWords 18 (.SLLI .x9 .x7 8#6) rfl (by decide)
              have hst := step_SLLI sFl .x9 .x7 8#6 hf
              rw [hpF, hx7F] at hst; simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst) (by decide)
            rw [hcF] at hcf1
            obtain ⟨f2, hf2, hpf2, hcf2, hmf2, _, hrf2⟩ := mk_step_reg (by
              have hf : f1.code f1.pc = some (encode (.OR .x9 .x9 .x6)) := by
                rw [hcf1, hpf1]; exact fetch_at rleCorrected1024EncWords 19 (.OR .x9 .x9 .x6) rfl (by decide)
              have hst := step_OR f1 .x9 .x9 .x6 hf
              rw [hpf1, hrf1 .x9, hrf1 .x6] at hst; simp only [↓reduceIte, reduceCtorEq, hx6F] at hst
              simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst) (by decide)
            rw [hcf1] at hcf2; rw [hmf1] at hmf2
            obtain ⟨f3, hf3, hpf3, hcf3, hmf3, _, hrf3⟩ := mk_step_mem (by
              have hf : f2.code f2.pc = some (encode (.SD .x29 .x9 0#12)) := by
                rw [hcf2, hpf2]; exact fetch_at rleCorrected1024EncWords 20 (.SD .x29 .x9 0#12) rfl (by decide)
              have hx29_2 : f2.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) := by simp [hrf2, hrf1, hx29F]
              have hx9_2 : f2.getReg .x9 = packRunWord (cnt, cur) := by simp [hrf2]; exact packRun_rv64 cnt cur hcnt255
              have hv : isValidAlignedAddr (f2.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hx29_2, add_zero_imm]; exact outBase_valid_dword (8 * done.length) (by omega) (by omega)
              have hst := step_SD f2 .x29 .x9 0#12 hf hv
              rw [hpf2, hx29_2, hx9_2, add_zero_imm] at hst
              simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide] using hst)
            rw [hcf2] at hcf3
            obtain ⟨f4, hf4, hpf4, hcf4, hmf4, _, hrf4⟩ := mk_step_reg (by
              have hf : f3.code f3.pc = some (encode (.ADDI .x29 .x29 8#12)) := by
                rw [hcf3, hpf3]; exact fetch_at rleCorrected1024EncWords 21 (.ADDI .x29 .x29 8#12) rfl (by decide)
              have hx29_3 : f3.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) := by simp [hrf3, hrf2, hrf1, hx29F]
              have hst := step_ADDI f3 .x29 .x29 8#12 hf
              rw [hpf3, hx29_3, addr_add_imm OUT_BASE (8 * done.length) 8 8#12 rfl (by omega), show 8 * done.length + 8 = 8 * (done.length + 1) by omega] at hst
              simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide] using hst) (by decide)
            rw [hcf3] at hcf4; rw [hmf3] at hmf4
            obtain ⟨f5, hf5, hpf5, hcf5, hmf5, _, hrf5⟩ := mk_step_reg (by
              have hf : f4.code f4.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
                rw [hcf4, hpf4]; exact fetch_at rleCorrected1024EncWords 22 (.ADDI .x30 .x30 1#12) rfl (by decide)
              have hx30_4 : f4.getReg .x30 = BitVec.ofNat 64 done.length := by simp [hrf4, hrf3, hrf2, hrf1, hx30F]
              have hst := step_ADDI f4 .x30 .x30 1#12 hf
              rw [hpf4, hx30_4, ofNat_add_1 done.length (by omega)] at hst
              simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide] using hst) (by decide)
            rw [hcf4] at hcf5; rw [hmf4] at hmf5
            obtain ⟨f6, hf6, hpf6, hcf6, hmf6, _, hrf6⟩ := mk_step_reg (by
              have hf : f5.code f5.pc = some (encode (.ADDI .x6 .x8 0#12)) := by
                rw [hcf5, hpf5]; exact fetch_at rleCorrected1024EncWords 23 (.ADDI .x6 .x8 0#12) rfl (by decide)
              have hx8_5 : f5.getReg .x8 = BitVec.ofNat 64 b.toNat := by simp [hrf5, hrf4, hrf3, hrf2, hrf1, hx8F]
              have hst := step_ADDI f5 .x6 .x8 0#12 hf
              rw [hpf5, hx8_5, add_zero_imm] at hst
              simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
            rw [hcf5] at hcf6; rw [hmf5] at hmf6
            obtain ⟨f7, hf7, hpf7, hcf7, hmf7, _, hrf7⟩ := mk_step_reg (by
              have hf : f6.code f6.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
                rw [hcf6, hpf6]; exact fetch_at rleCorrected1024EncWords 24 (.ADDI .x7 .x0 1#12) rfl (by decide)
              have hst := step_ADDI f6 .x7 .x0 1#12 hf
              rw [hpf6] at hst; simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide, show f6.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hcf6] at hcf7; rw [hmf6] at hmf7
            refine ⟨f7, by rw [stepN_cons 6 sFl f1 hf1, stepN_cons 5 f1 f2 hf2, stepN_cons 4 f2 f3 hf3,
                               stepN_cons 3 f3 f4 hf4, stepN_cons 2 f4 f5 hf5, stepN_cons 1 f5 f6 hf6, stepN_cons 0 f6 f7 hf7]; rfl,
              hpf7, hcf7, by simp [hrf7, hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx1F],
              by simp [hrf7, hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx5F],
              by simp [hrf7, hrf6], by rw [hrf7 .x7]; rfl,
              by simp [hrf7, hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx28F],
              by simp [hrf7, hrf6, hrf5, hrf4], by simp [hrf7, hrf6, hrf5],
              by simp [hrf7, hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx31F], ?_, ?_⟩
            · intro i hi
              rw [hmf7, readDword_inBase_after_write_outBase _ i (8 * done.length) _ (by omega) (by omega), hmf2, hmF]
              exact hmemI i hi
            · intro r hr
              simp only [List.length_append, List.length_singleton] at hr
              rw [hmf7]
              by_cases hlt : r < done.length
              · rw [List.getElem_append_left hlt, readDword_outBase_ne _ r done.length _ (by omega) (by omega) (by omega), hmf2, hmF]
                exact hmemO r hlt
              · have hreq : r = done.length := by omega
                subst hreq
                rw [List.getElem_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem_singleton, readDword_writeDword_same]
          have hjoin : ∃ stM sM done' cur' cnt', stepN stM s = some sM ∧
              done'.length ≤ k ∧ 1 ≤ cnt' ∧ cnt' ≤ 255 ∧
              done' ++ rleEncode255Aux cur' cnt' (xs.drop (k + 1)) = rleEncode255 xs ∧
              sM.pc = CODE_BASE + 100#64 ∧ sM.code = loadWords CODE_BASE rleCorrected1024EncWords ∧
              sM.getReg .x1 = HALT_ADDR ∧ sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
              sM.getReg .x6 = BitVec.ofNat 64 cur'.toNat ∧ sM.getReg .x7 = BitVec.ofNat 64 cnt' ∧
              sM.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
              sM.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done'.length) ∧
              sM.getReg .x30 = BitVec.ofNat 64 done'.length ∧ sM.getReg .x31 = 255#64 ∧
              (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (xs[i]'hi).toNat) ∧
              (∀ r (hr : r < done'.length), readDword sM.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord (done'[r]'hr)) := by
            rw [rleEncode255Aux_drop_step xs k hkLt cur cnt] at hinv
            by_cases hEqB : b = cur
            · have hneF : (sA.getReg .x8 != sA.getReg .x6) = false := by rw [hrA .x8, hrA .x6]; simp [hx6, b, hEqB]
              obtain ⟨sB, hsB, hpB, hcB, hmB, _, hrB⟩ := mk_step_pc (by
                have hf : sA.code sA.pc = some (encode (.BNE .x8 .x6 16#13)) := by
                  rw [hcA, hpA]; exact fetch_at rleCorrected1024EncWords 14 (.BNE .x8 .x6 16#13) rfl (by decide)
                have hst := step_BNE sA .x8 .x6 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                rw [hneF, hpA] at hst; simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst)
              rw [hcA] at hcB; rw [hmA] at hmB
              by_cases hFull : cnt = 255
              · have heqT : (sB.getReg .x7 == sB.getReg .x31) = true := by rw [hrB .x7, hrB .x31, hrA .x7, hrA .x31]; simp [hx7, hx31, hFull]
                obtain ⟨sC, hsC, hpC, hcC, hmC, _, hrC⟩ := mk_step_pc (by
                  have hf : sB.code sB.pc = some (encode (.BEQ .x7 .x31 12#13)) := by
                    rw [hcB, hpB]; exact fetch_at rleCorrected1024EncWords 15 (.BEQ .x7 .x31 12#13) rfl (by decide)
                  have hst := step_BEQ sB .x7 .x31 12#13 hf rfl (fun _ => by rw [hpB]; decide)
                  rw [heqT, hpB] at hst; simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 72#64 by decide] using hst)
                rw [hcB] at hcC; rw [hmB] at hmC
                obtain ⟨sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx28M, hx29M, hx30M, hx31M, hmemIM, hmemOM⟩ :=
                  hflush sC hcC hpC (by simp [hrC, hrB, hrA, hx1]) (by simp [hrC, hrB, hrA, hx5])
                    (by simp [hrC, hrB, hrA, hx6]) (by simp [hrC, hrB, hrA, hx7]) (by simp [hrC, hrB, hrA, b])
                    (by simp [hrC, hrB, hrA, hx28]) (by simp [hrC, hrB, hrA, hx29])
                    (by simp [hrC, hrB, hrA, hx30]) (by simp [hrC, hrB, hrA, hx31]) hmC
                have hinv' : (done ++ [(cnt, cur)]) ++ rleEncode255Aux b 1 (xs.drop (k + 1)) = rleEncode255 xs := by
                  have hnot : ¬ ((xs[k]'hkLt == cur) = true ∧ cnt < 255) := by omega
                  simp only [hnot, ↓reduceIte] at hinv
                  simpa [List.append_assoc] using hinv
                refine ⟨3 + 7, sM, done ++ [(cnt, cur)], b, 1,
                  stepN_trans (by rw [stepN_cons 2 s sA hsA, stepN_cons 1 sA sB hsB, stepN_cons 0 sB sC hsC]; rfl) hsM,
                  by simp; omega, by decide, by decide, hinv', hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx28M,
                  by simpa using hx29M, by simpa using hx30M, hx31M, hmemIM, hmemOM⟩
              · have heqF : (sB.getReg .x7 == sB.getReg .x31) = false := by
                  rw [hrB .x7, hrB .x31, hrA .x7, hrA .x31]; simp only [reduceCtorEq, ↓reduceIte, hx7, hx31, beq_eq_false_iff_ne]
                  intro heq; have hn := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn; have h255 : (255#64 : Word).toNat = 255 := rfl; omega
                obtain ⟨sC, hsC, hpC, hcC, hmC, _, hrC⟩ := mk_step_pc (by
                  have hf : sB.code sB.pc = some (encode (.BEQ .x7 .x31 12#13)) := by
                    rw [hcB, hpB]; exact fetch_at rleCorrected1024EncWords 15 (.BEQ .x7 .x31 12#13) rfl (by decide)
                  have hst := step_BEQ sB .x7 .x31 12#13 hf rfl (fun _ => by rw [hpB]; decide)
                  rw [heqF, hpB] at hst; simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
                rw [hcB] at hcC; rw [hmB] at hmC
                obtain ⟨sD, hsD, hpD, hcD, hmD, _, hrD⟩ := mk_step_reg (by
                  have hf : sC.code sC.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
                    rw [hcC, hpC]; exact fetch_at rleCorrected1024EncWords 16 (.ADDI .x7 .x7 1#12) rfl (by decide)
                  have hx7C : sC.getReg .x7 = BitVec.ofNat 64 cnt := by simp [hrC, hrB, hrA, hx7]
                  have hst := step_ADDI sC .x7 .x7 1#12 hf
                  rw [hpC, hx7C, ofNat_add_1 cnt (by omega)] at hst
                  simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst) (by decide)
                rw [hcC] at hcD; rw [hmC] at hmD
                obtain ⟨sE, hsE, hpE, hcE, hmE, _, hrE⟩ := mk_step_pc (by
                  have hf : sD.code sD.pc = some (encode (.JAL .x0 32#21)) := by
                    rw [hcD, hpD]; exact fetch_at rleCorrected1024EncWords 17 (.JAL .x0 32#21) rfl (by decide)
                  have hst := step_JAL sD .x0 32#21 hf rfl (by rw [hpD]; decide)
                  simp only [MachineState.setReg_x0] at hst
                  rw [hpD] at hst; simpa [show (CODE_BASE + 68#64) + BitVec.signExtend 64 32#21 = CODE_BASE + 100#64 by decide] using hst)
                rw [hcD] at hcE; rw [hmD] at hmE
                have hinv' : done ++ rleEncode255Aux cur (cnt + 1) (xs.drop (k + 1)) = rleEncode255 xs := by
                  have hcond : (xs[k]'hkLt == cur) = true ∧ cnt < 255 := ⟨by simp [b, hEqB], by omega⟩
                  simpa [hcond] using hinv
                refine ⟨5, sE, done, cur, cnt + 1,
                  by rw [stepN_cons 4 s sA hsA, stepN_cons 3 sA sB hsB, stepN_cons 2 sB sC hsC, stepN_cons 1 sC sD hsD, stepN_cons 0 sD sE hsE]; rfl,
                  by omega, by omega, by omega, hinv', hpE, hcE,
                  by simp [hrE, hrD, hrC, hrB, hrA, hx1], by simp [hrE, hrD, hrC, hrB, hrA, hx5],
                  by simp [hrE, hrD, hrC, hrB, hrA, hx6], by rw [hrE, hrD]; rfl,
                  by simp [hrE, hrD, hrC, hrB, hrA, hx28], by simp [hrE, hrD, hrC, hrB, hrA, hx29],
                  by simp [hrE, hrD, hrC, hrB, hrA, hx30], by simp [hrE, hrD, hrC, hrB, hrA, hx31],
                  by rw [hmE]; exact hmemI, by rw [hmE]; exact hmemO⟩
            · have hneT : (sA.getReg .x8 != sA.getReg .x6) = true := by
                rw [hrA .x8, hrA .x6]; simp only [↓reduceIte, reduceCtorEq, hx6, bne_iff_ne]
                intro heq; apply hEqB
                have hn := congrArg BitVec.toNat heq
                have hbl : (xs[k]'hkLt).toNat < 256 := b.toNat_lt; have hcl : cur.toNat < 256 := cur.toNat_lt
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
                exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
              obtain ⟨sB, hsB, hpB, hcB, hmB, _, hrB⟩ := mk_step_pc (by
                have hf : sA.code sA.pc = some (encode (.BNE .x8 .x6 16#13)) := by
                  rw [hcA, hpA]; exact fetch_at rleCorrected1024EncWords 14 (.BNE .x8 .x6 16#13) rfl (by decide)
                have hst := step_BNE sA .x8 .x6 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                rw [hneT, hpA] at hst; simpa [show (CODE_BASE + 56#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 72#64 by decide] using hst)
              rw [hcA] at hcB; rw [hmA] at hmB
              obtain ⟨sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx28M, hx29M, hx30M, hx31M, hmemIM, hmemOM⟩ :=
                hflush sB hcB hpB (by simp [hrB, hrA, hx1]) (by simp [hrB, hrA, hx5])
                  (by simp [hrB, hrA, hx6]) (by simp [hrB, hrA, hx7]) (by simp [hrB, hrA, b])
                  (by simp [hrB, hrA, hx28]) (by simp [hrB, hrA, hx29])
                  (by simp [hrB, hrA, hx30]) (by simp [hrB, hrA, hx31]) hmB
              have hinv' : (done ++ [(cnt, cur)]) ++ rleEncode255Aux b 1 (xs.drop (k + 1)) = rleEncode255 xs := by
                have hbf : (xs[k]'hkLt == cur) = false := beq_false_of_ne hEqB
                simp only [hbf, Bool.false_eq_true, false_and, ↓reduceIte] at hinv
                simpa [List.append_assoc] using hinv
              refine ⟨2 + 7, sM, done ++ [(cnt, cur)], b, 1,
                stepN_trans (by rw [stepN_cons 1 s sA hsA, stepN_cons 0 sA sB hsB]; rfl) hsM,
                by simp; omega, by decide, by decide, hinv', hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx28M,
                by simpa using hx29M, by simpa using hx30M, hx31M, hmemIM, hmemOM⟩
          obtain ⟨stM, sM, done', cur', cnt', hsM, hrc', hcnt1', hcnt255', hinv', hpM, hcM,
            hx1M, hx5M, hx6M, hx7M, hx28M, hx29M, hx30M, hx31M, hmemIM, hmemOM⟩ := hjoin
          obtain ⟨sN, hsN, hpN, hcN, hmN, _, hrN⟩ := mk_step_reg (by
            have hf : sM.code sM.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
              rw [hcM, hpM]; exact fetch_at rleCorrected1024EncWords 25 (.ADDI .x28 .x28 8#12) rfl (by decide)
            have hst := step_ADDI sM .x28 .x28 8#12 hf
            rw [hpM, hx28M, addr_add_imm IN_BASE (8 * k) 8 8#12 rfl (by omega), show 8 * k + 8 = 8 * (k + 1) by omega] at hst
            simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide] using hst) (by decide)
          rw [hcM] at hcN
          cases rem' with
          | zero =>
            have hEqLen : k + 1 = xs.length := by omega
            have hultN : BitVec.ult (sN.getReg .x28) (sN.getReg .x5) = false := by
              rw [hrN .x28, hrN .x5]; simp [hx5M, hEqLen, BitVec.ult]
            obtain ⟨sP, hsP, hpP, hcP, hmP, _, hrP⟩ := mk_step_pc (by
              have hf : sN.code sN.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 52)))) := by
                rw [hcN, hpN]; exact fetch_at rleCorrected1024EncWords 26 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 52))) rfl (by decide)
              have hst := step_BLTU sN .x28 .x5 (BitVec.ofNat 13 (8192 - 52)) hf rfl (fun _ => by rw [hpN]; decide)
              rw [hultN, hpN] at hst; simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
            rw [hcN] at hcP; rw [hmN] at hmP
            have hfinalEq : done' ++ [(cnt', cur')] = rleEncode255 xs := by
              rw [hEqLen, List.drop_length] at hinv'; simpa [rleEncode255Aux] using hinv'
            obtain ⟨sF, hsF, hpF, hx10F, hx11F, hrunsF⟩ :=
              hepi sP done' cur' cnt' (by omega) hcnt1' hcnt255' hcP hpP
                (by simp [hrP, hrN, hx1M]) (by simp [hrP, hrN, hx6M]) (by simp [hrP, hrN, hx7M])
                (by simp [hrP, hrN, hx29M]) (by simp [hrP, hrN, hx30M]) (by rw [hmP]; exact hmemOM)
            have hlenEq : done'.length + 1 = (rleEncode255 xs).length := by rw [← hfinalEq]; simp
            exact ⟨stM + 2 + 7, sF,
              stepN_trans (stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)) hsF,
              hpF, by rw [← hlenEq]; exact hx10F, hx11F, by simpa [hfinalEq] using hrunsF⟩
          | succ rem'' =>
            have hultN : BitVec.ult (sN.getReg .x28) (sN.getReg .x5) = true := by
              rw [hrN .x28, hrN .x5]; simp only [↓reduceIte, reduceCtorEq, hx5M]
              unfold BitVec.ult
              rw [inBase_add_toNat (8 * (k + 1)) (by omega), inBase_add_toNat (8 * xs.length) (by omega)]
              exact decide_eq_true (by omega)
            obtain ⟨sP, hsP, hpP, hcP, hmP, _, hrP⟩ := mk_step_pc (by
              have hf : sN.code sN.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 52)))) := by
                rw [hcN, hpN]; exact fetch_at rleCorrected1024EncWords 26 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 52))) rfl (by decide)
              have hst := step_BLTU sN .x28 .x5 (BitVec.ofNat 13 (8192 - 52)) hf rfl (fun _ => by rw [hpN]; decide)
              rw [hultN, hpN] at hst
              simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 52)) = CODE_BASE + 52#64 by decide] using hst)
            rw [hcN] at hcP; rw [hmN] at hmP
            obtain ⟨stR, sF, hsR, hpF, hx10F, hx11F, hrunsF⟩ :=
              ih sP (k + 1) done' cur' cnt' (by omega) (by omega) (by omega) (by omega) hcnt1' hcnt255' hinv'
                hcP hpP (by simp [hrP, hrN, hx1M]) (by simp [hrP, hrN, hx5M])
                (by simp [hrP, hrN, hx6M]) (by simp [hrP, hrN, hx7M])
                (by simp [hrP, hrN]) (by simp [hrP, hrN, hx29M]) (by simp [hrP, hrN, hx30M])
                (by simp [hrP, hrN, hx31M]) (by rw [hmP]; exact hmemIM) (by rw [hmP]; exact hmemOM)
            exact ⟨stM + 2 + stR, sF,
              stepN_trans (stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)) hsR,
              hpF, hx10F, hx11F, hrunsF⟩
      obtain ⟨stL, sF, hsL, hpF, hx10F, hx11F, hrunsF⟩ :=
        hloop (xs.length - 1) s10 1 [] b0 1 (by simp only [xs, List.length_cons]; omega) (by decide) (by simp only [xs, List.length_cons]; omega)
          (by decide) (by decide) (by decide) (by simp [xs, rleEncode255]) hc10 hp10
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, xs])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4])
          (by simp [hr10, hr9, hr8, hr7, hr6, hr5])
          (by simp [hr10, hr9, hr8, hr7, hr6])
          (by simp [hr10, hr9, hr8, hr7])
          (by simp [hr10, hr9, hr8])
          (by simp [hr10, hr9])
          (by rw [hm10]; exact hmem0) (fun _ hr => by cases hr)
      exact ⟨9 + 1 + stL, sF, stepN_trans (stepN_trans hpro9 (by rw [stepN_cons 0 s9 s10 hs10]; rfl)) hsL,
        hpF, hx10F, hx11F, hrunsF⟩

/-- Full RV64IM packed-run decoder correctness (`rle_corrected_1024/decode.bin`, 20 words):
    for any valid run list expanding to `≤ 1024` bytes, decodes `runs.map packRunWord` into
    `OUT_BASE[0 .. (rleExpand runs).length - 1] = rleExpand runs`. -/
theorem rv64_rle_corrected_1024_dec_correct (runs : List (Nat × UInt8))
    (hRunsLen : runs.length ≤ 1024)
    (hValid : ∀ r ∈ runs, 1 ≤ r.1 ∧ r.1 ≤ 255)
    (hOutLen : (rleExpand runs).length ≤ 1024)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let packed := runs.map packRunWord
    let s0 := initPureStateAtFrame standardFrame rleCorrected1024DecWords
      { arrays := [packed], scalars := [] } entropyTape seedOpstTape
    let dec := rleExpand runs
    ∃ steps sF, stepN steps s0 = some sF ∧
      sF.pc = HALT_ADDR ∧
      sF.getReg .x10 = BitVec.ofNat 64 dec.length ∧
      sF.getReg .x11 = 0#64 ∧
      (∀ i (hi : i < dec.length),
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dec[i]'hi).toNat) := by
  intro packed s0 dec
  have hcode0 : s0.code = loadWords CODE_BASE rleCorrected1024DecWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE packed := by simp [s0, initPureStateAtFrame, standardFrame]
  have hmem0 : ∀ i (hi : i < runs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = packRunWord (runs[i]'hi) := by
    intro i hi
    rw [hmem0Eq, readDword_initMemWords IN_BASE packed i (by simp [packed]; exact hi) (by simp [packed]; omega)]
    simp [packed]
  -- Prologue (idx 0..4) -> idx 5 (PC+20)
  obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.SLLI .x5 .x11 3#6)) := by
      rw [hcode0, hpc0]; simpa using fetch_at rleCorrected1024DecWords 0 (.SLLI .x5 .x11 3#6) rfl (by decide)
    have hx11 : s0.getReg .x11 = BitVec.ofNat 64 runs.length := by
      change BitVec.ofNat 64 packed.length = BitVec.ofNat 64 runs.length
      simp [packed]
    have hst := step_SLLI s0 .x5 .x11 3#6 hf
    have hsh : BitVec.ofNat 64 runs.length <<< (3#6).toNat = BitVec.ofNat 64 (8 * runs.length) := by
      apply BitVec.eq_of_toNat_eq; have h3 : (3#6).toNat = 3 := rfl
      rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hpc0, hx11, hsh] at hst; exact hst) (by decide)
  rw [hcode0] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADD .x5 .x10 .x5)) := by
      rw [hc1, hp1]; exact fetch_at rleCorrected1024DecWords 1 (.ADD .x5 .x10 .x5) rfl (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by simp [hr1]; rfl
    have hx5 : s1.getReg .x5 = BitVec.ofNat 64 (8 * runs.length) := by rw [hr1]; rfl
    have hst := step_ADD s1 .x5 .x10 .x5 hf
    rw [hp1, hx10, hx5] at hst; simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
  rw [hc1] at hc2; rw [hm1] at hm2
  obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.ADDI .x28 .x10 0#12)) := by
      rw [hc2, hp2]; exact fetch_at rleCorrected1024DecWords 2 (.ADDI .x28 .x10 0#12) rfl (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by simp [hr2, hr1]; rfl
    have hst := step_ADDI s2 .x28 .x10 0#12 hf
    rw [hp2, hx10, add_zero_imm] at hst; simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hc2] at hc3; rw [hm2] at hm3
  obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x29 .x16 0#12)) := by
      rw [hc3, hp3]; exact fetch_at rleCorrected1024DecWords 3 (.ADDI .x29 .x16 0#12) rfl (by decide)
    have hx16 : s3.getReg .x16 = OUT_BASE := by simp [hr3, hr2, hr1]; rfl
    have hst := step_ADDI s3 .x29 .x16 0#12 hf
    rw [hp3, hx16, add_zero_imm] at hst; simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4; rw [hm3] at hm4
  obtain ⟨s5, hs5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x30 .x0 0#12)) := by
      rw [hc4, hp4]; exact fetch_at rleCorrected1024DecWords 4 (.ADDI .x30 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s4 .x30 .x0 0#12 hf
    rw [hp4] at hst; simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide, show s4.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc4] at hc5; rw [hm4] at hm5
  have hpro5 : stepN 5 s0 = some s5 := by
    rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
  -- Epilogue (idx 17..19)
  have hepi : ∀ (s : MachineState) (tot : Nat),
      s.code = loadWords CODE_BASE rleCorrected1024DecWords → s.pc = CODE_BASE + 68#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x30 = BitVec.ofNat 64 tot →
      ∃ sF, stepN 3 s = some sF ∧ sF.pc = HALT_ADDR ∧ sF.mem = s.mem ∧
        sF.getReg .x10 = BitVec.ofNat 64 tot ∧ sF.getReg .x11 = 0#64 := by
    intro s tot hsc hpc hx1 hx30
    obtain ⟨e1, he1, hpe1, hce1, hme1, _, hre1⟩ := mk_step_reg (by
      have hf : s.code s.pc = some (encode (.ADDI .x10 .x30 0#12)) := by
        rw [hsc, hpc]; exact fetch_at rleCorrected1024DecWords 17 (.ADDI .x10 .x30 0#12) rfl (by decide)
      have hst := step_ADDI s .x10 .x30 0#12 hf
      rw [hpc, hx30, add_zero_imm] at hst; simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst) (by decide)
    rw [hsc] at hce1
    obtain ⟨e2, he2, hpe2, hce2, hme2, _, hre2⟩ := mk_step_reg (by
      have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
        rw [hce1, hpe1]; exact fetch_at rleCorrected1024DecWords 18 (.ADDI .x11 .x0 0#12) rfl (by decide)
      have hst := step_ADDI e1 .x11 .x0 0#12 hf
      rw [hpe1] at hst; simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide, show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hce1] at hce2; rw [hme1] at hme2
    obtain ⟨e3, he3, hpe3, _, hme3, _, hre3⟩ := mk_step_ret (by
      have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hce2, hpe2]; exact fetch_at rleCorrected1024DecWords 19 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1_2 : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1]
      have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
      rw [hx1_2] at hst; simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    rw [hme2] at hme3
    exact ⟨e3, by rw [stepN_cons 2 s e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl,
      hpe3, hme3, by rw [hre3, hre2]; simp [hre1], by rw [hre3, hre2]; rfl⟩
  cases hruns : runs with
  | nil =>
    subst hruns
    have hultF : BitVec.ult (s5.getReg .x28) (s5.getReg .x5) = false := by
      simp [hr5, hr4, hr3, hr2, BitVec.ult]
    obtain ⟨s6, hs6, hp6, hc6, _, _, hr6⟩ := mk_step_pc (by
      have hf : s5.code s5.pc = some (encode (.BGEU .x28 .x5 48#13)) := by
        rw [hc5, hp5]; exact fetch_at rleCorrected1024DecWords 5 (.BGEU .x28 .x5 48#13) rfl (by decide)
      have hst := step_BGEU s5 .x28 .x5 48#13 hf rfl (fun _ => by rw [hp5]; decide)
      rw [hultF, hp5] at hst; simpa [show (CODE_BASE + 20#64) + BitVec.signExtend 64 48#13 = CODE_BASE + 68#64 by decide] using hst)
    rw [hc5] at hc6
    obtain ⟨sF, hsF, hpF, _, hx10F, hx11F⟩ := hepi s6 0 hc6 hp6
      (by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by simp [hr6, hr5])
    exact ⟨5 + 1 + 3, sF, stepN_trans (stepN_trans hpro5 (by rw [stepN_cons 0 s5 s6 hs6]; rfl)) hsF,
      hpF, by simpa [dec, rleExpand] using hx10F, hx11F, fun _ hi => by simp [dec, rleExpand] at hi⟩
  | cons r0 rtl =>
    subst hruns
    have hultT : BitVec.ult (s5.getReg .x28) (s5.getReg .x5) = true := by
      have hx28_5 : s5.getReg .x28 = IN_BASE + BitVec.ofNat 64 0 := by simp [hr5, hr4, hr3]
      have hx5_5 : s5.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (r0 :: rtl).length) := by simp [hr5, hr4, hr3, hr2]
      rw [hx28_5, hx5_5]; unfold BitVec.ult
      rw [inBase_add_toNat 0 (by decide), inBase_add_toNat (8 * (r0 :: rtl).length) (by omega)]
      exact decide_eq_true (by simp only [List.length_cons]; omega)
    obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_pc (by
      have hf : s5.code s5.pc = some (encode (.BGEU .x28 .x5 48#13)) := by
        rw [hc5, hp5]; exact fetch_at rleCorrected1024DecWords 5 (.BGEU .x28 .x5 48#13) rfl (by decide)
      have hst := step_BGEU s5 .x28 .x5 48#13 hf rfl (fun _ => by rw [hp5]; decide)
      rw [hultT, hp5] at hst; simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
    rw [hc5] at hc6; rw [hm5] at hm6
    -- Inner byte_loop (idx 11..15 -> idx 16)
    have hbyteLoop : ∀ (rem : Nat) (s : MachineState) (outPos : Nat) (b : UInt8) (done : List UInt8),
        1 ≤ rem → done.length = outPos → outPos + rem ≤ 1024 →
        s.code = loadWords CODE_BASE rleCorrected1024DecWords → s.pc = CODE_BASE + 44#64 →
        s.getReg .x7 = BitVec.ofNat 64 rem → s.getReg .x8 = BitVec.ofNat 64 b.toNat →
        s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * outPos) →
        s.getReg .x30 = BitVec.ofNat 64 outPos →
        (∀ i (hi : i < (r0 :: rtl).length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = packRunWord ((r0 :: rtl)[i]'hi)) →
        (∀ i (hi : i < done.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (done[i]'hi).toNat) →
        ∃ s', stepN (5 * rem) s = some s' ∧ s'.pc = CODE_BASE + 64#64 ∧
          s'.code = loadWords CODE_BASE rleCorrected1024DecWords ∧
          s'.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * (outPos + rem)) ∧
          s'.getReg .x30 = BitVec.ofNat 64 (outPos + rem) ∧
          (∀ r, r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
          (∀ i (hi : i < (r0 :: rtl).length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = packRunWord ((r0 :: rtl)[i]'hi)) ∧
          (∀ i (hi : i < (done ++ List.replicate rem b).length),
            readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((done ++ List.replicate rem b)[i]'hi).toNat) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h; omega
      | succ rem' ih =>
        intro s outPos b done _ hdl hout hsc hpc hx7 hx8 hx29 hx30 hmemI hmemO
        obtain ⟨b1, hb1, hpb1, hcb1, hmb1, _, hrb1⟩ := mk_step_mem (by
          have hf : s.code s.pc = some (encode (.SD .x29 .x8 0#12)) := by
            rw [hsc, hpc]; exact fetch_at rleCorrected1024DecWords 11 (.SD .x29 .x8 0#12) rfl (by decide)
          have hv : isValidAlignedAddr (s.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx29, add_zero_imm]; exact outBase_valid_dword (8 * outPos) (by omega) (by omega)
          have hst := step_SD s .x29 .x8 0#12 hf hv
          rw [hpc, hx29, hx8, add_zero_imm] at hst; simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
        rw [hsc] at hcb1
        obtain ⟨b2, hb2, hpb2, hcb2, hmb2, _, hrb2⟩ := mk_step_reg (by
          have hf : b1.code b1.pc = some (encode (.ADDI .x29 .x29 8#12)) := by
            rw [hcb1, hpb1]; exact fetch_at rleCorrected1024DecWords 12 (.ADDI .x29 .x29 8#12) rfl (by decide)
          have hst := step_ADDI b1 .x29 .x29 8#12 hf
          rw [hpb1, hrb1, hx29, addr_add_imm OUT_BASE (8 * outPos) 8 8#12 rfl (by omega), show 8 * outPos + 8 = 8 * (outPos + 1) by omega] at hst
          simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
        rw [hcb1] at hcb2; rw [hmb1] at hmb2
        obtain ⟨b3, hb3, hpb3, hcb3, hmb3, _, hrb3⟩ := mk_step_reg (by
          have hf : b2.code b2.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
            rw [hcb2, hpb2]; exact fetch_at rleCorrected1024DecWords 13 (.ADDI .x30 .x30 1#12) rfl (by decide)
          have hx30_2 : b2.getReg .x30 = BitVec.ofNat 64 outPos := by simp [hrb2, hrb1, hx30]
          have hst := step_ADDI b2 .x30 .x30 1#12 hf
          rw [hpb2, hx30_2, ofNat_add_1 outPos (by omega)] at hst
          simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
        rw [hcb2] at hcb3; rw [hmb2] at hmb3
        obtain ⟨b4, hb4, hpb4, hcb4, hmb4, _, hrb4⟩ := mk_step_reg (by
          have hf : b3.code b3.pc = some (encode (.ADDI .x7 .x7 0xfff#12)) := by
            rw [hcb3, hpb3]; exact fetch_at rleCorrected1024DecWords 14 (.ADDI .x7 .x7 0xfff#12) rfl (by decide)
          have hx7_3 : b3.getReg .x7 = BitVec.ofNat 64 (rem' + 1) := by simp [hrb3, hrb2, hrb1, hx7]
          have hst := step_ADDI b3 .x7 .x7 0xfff#12 hf
          rw [hpb3, hx7_3, ofNat_sub_1 (rem' + 1) (by omega) (by omega), Nat.add_sub_cancel] at hst
          simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
        rw [hcb3] at hcb4; rw [hmb3] at hmb4
        have hmemI4 : ∀ i (hi : i < (r0 :: rtl).length), readDword b4.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = packRunWord ((r0 :: rtl)[i]'hi) := by
          intro i hi; rw [hmb4, readDword_inBase_after_write_outBase _ i (8 * outPos) _ (by omega) (by omega)]; exact hmemI i hi
        have hmemO4 : ∀ i (hi : i < (done ++ [b]).length), readDword b4.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((done ++ [b])[i]'hi).toNat := by
          intro i hi; rw [hmb4]; simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < done.length
          · rw [List.getElem_append_left hlt, readDword_outBase_ne _ i outPos _ (by omega) (by omega) (by omega)]; exact hmemO i hlt
          · rw [show 8 * i = 8 * outPos by omega, readDword_writeDword_same,
                List.getElem_append_right (by omega)]
            simp [show i - done.length = 0 by omega]
        cases rem' with
        | zero =>
          have hneF : (b4.getReg .x7 != b4.getReg .x0) = false := by rw [hrb4 .x7]; rfl
          obtain ⟨b5, hb5, hpb5, hcb5, hmb5, _, hrb5⟩ := mk_step_pc (by
            have hf : b4.code b4.pc = some (encode (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16)))) := by
              rw [hcb4, hpb4]; exact fetch_at rleCorrected1024DecWords 15 (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16))) rfl (by decide)
            have hst := step_BNE b4 .x7 .x0 (BitVec.ofNat 13 (8192 - 16)) hf rfl (fun _ => by rw [hpb4]; decide)
            rw [hneF, hpb4] at hst; simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
          rw [hcb4] at hcb5
          refine ⟨b5, by rw [stepN_cons 4 s b1 hb1, stepN_cons 3 b1 b2 hb2, stepN_cons 2 b2 b3 hb3, stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5]; rfl,
            hpb5, hcb5, by simp [hrb5, hrb4, hrb3, hrb2], by simp [hrb5, hrb4, hrb3],
            fun r h7 h29 h30 => by rw [hrb5 r, hrb4 r, hrb3 r, hrb2 r, hrb1 r]; simp [h7, h29, h30],
            by rw [hmb5]; exact hmemI4, by rw [hmb5]; simpa [List.replicate] using hmemO4⟩
        | succ rem'' =>
          have hneT : (b4.getReg .x7 != b4.getReg .x0) = true := by
            rw [hrb4 .x7]; simp only [↓reduceIte, MachineState.getReg_x0, bne_iff_ne]
            intro heq; have hn := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn; have h0 : (0#64 : Word).toNat = 0 := rfl; omega
          obtain ⟨b5, hb5, hpb5, hcb5, hmb5, _, hrb5⟩ := mk_step_pc (by
            have hf : b4.code b4.pc = some (encode (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16)))) := by
              rw [hcb4, hpb4]; exact fetch_at rleCorrected1024DecWords 15 (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16))) rfl (by decide)
            have hst := step_BNE b4 .x7 .x0 (BitVec.ofNat 13 (8192 - 16)) hf rfl (fun _ => by rw [hpb4]; decide)
            rw [hneT, hpb4] at hst; simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 16)) = CODE_BASE + 44#64 by decide] using hst)
          rw [hcb4] at hcb5
          obtain ⟨sR, hsR, hpR, hcR, hx29R, hx30R, hrR, hmemIR, hmemOR⟩ :=
            ih b5 (outPos + 1) b (done ++ [b]) (by omega) (by simp [hdl]) (by omega) hcb5 hpb5
              (by rw [hrb5, hrb4 .x7]; rfl) (by simp [hrb5, hrb4, hrb3, hrb2, hrb1, hx8])
              (by simp [hrb5, hrb4, hrb3, hrb2]) (by simp [hrb5, hrb4, hrb3])
              (by rw [hmb5]; exact hmemI4) (by rw [hmb5]; exact hmemO4)
          have hstEq : 5 * (rem'' + 1 + 1) = 5 + 5 * (rem'' + 1) := by omega
          have hrepEq : done ++ List.replicate (rem'' + 1 + 1) b = (done ++ [b]) ++ List.replicate (rem'' + 1) b := by
            simp [List.replicate_succ, List.append_assoc]
          refine ⟨sR, by rw [hstEq]; exact stepN_trans (by rw [stepN_cons 4 s b1 hb1, stepN_cons 3 b1 b2 hb2, stepN_cons 2 b2 b3 hb3, stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5]; rfl) hsR,
            hpR, hcR, by rw [hx29R]; congr 2; omega, by rw [hx30R]; congr 1; omega,
            fun r h7 h29 h30 => by rw [hrR r h7 h29 h30, hrb5 r, hrb4 r, hrb3 r, hrb2 r, hrb1 r]; simp [h7, h29, h30],
            hmemIR, by simpa [hrepEq] using hmemOR⟩
    -- Outer run_loop (idx 6..16)
    let rs := r0 :: rtl
    have hrsLen : rs.length ≤ 1024 := hRunsLen
    have hrsExp : (rleExpand rs).length ≤ 1024 := hOutLen
    have hrunLoop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (done : List UInt8),
        k + rem = rs.length → 1 ≤ rem →
        done ++ rleExpand (rs.drop k) = rleExpand rs →
        s.code = loadWords CODE_BASE rleCorrected1024DecWords → s.pc = CODE_BASE + 24#64 →
        s.getReg .x1 = HALT_ADDR →
        s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * rs.length) →
        s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
        s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) →
        s.getReg .x30 = BitVec.ofNat 64 done.length →
        (∀ i (hi : i < rs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = packRunWord (rs[i]'hi)) →
        (∀ i (hi : i < done.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (done[i]'hi).toNat) →
        ∃ st sF, stepN st s = some sF ∧ sF.pc = HALT_ADDR ∧
          sF.getReg .x10 = BitVec.ofNat 64 (rleExpand rs).length ∧ sF.getReg .x11 = 0#64 ∧
          (∀ i (hi : i < (rleExpand rs).length),
            readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((rleExpand rs)[i]'hi).toNat) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h; omega
      | succ rem' ih =>
        intro s k done hsum _ hinv hsc hpc hx1 hx5 hx28 hx29 hx30 hmemI hmemO
        have hkLt : k < rs.length := by omega
        have hmemR : rs[k]'hkLt ∈ rs := List.getElem_mem hkLt
        obtain ⟨hcnt1, hcnt255⟩ := hValid (rs[k]'hkLt) hmemR
        obtain ⟨t1, ht1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
          have hf : s.code s.pc = some (encode (.LD .x6 .x28 0#12)) := by
            rw [hsc, hpc]; exact fetch_at rleCorrected1024DecWords 6 (.LD .x6 .x28 0#12) rfl (by decide)
          have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx28, add_zero_imm]; exact my_inBase_valid_dword k (by omega)
          have hst := step_LD s .x6 .x28 0#12 hf hv
          rw [hpc, hx28, add_zero_imm, hmemI k hkLt] at hst
          simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
        rw [hsc] at hc1
        obtain ⟨t2, ht2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
          have hf : t1.code t1.pc = some (encode (.SRLI .x7 .x6 8#6)) := by
            rw [hc1, hp1]; exact fetch_at rleCorrected1024DecWords 7 (.SRLI .x7 .x6 8#6) rfl (by decide)
          have hx6_1 : t1.getReg .x6 = packRunWord (rs[k]'hkLt) := by rw [hr1 .x6]; rfl
          have hst := step_SRLI t1 .x7 .x6 8#6 hf
          rw [hp1, hx6_1, unpack_cnt_rv64 (rs[k]'hkLt) hcnt255] at hst
          simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
        rw [hc1] at hc2; rw [hm1] at hm2
        obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
          have hf : t2.code t2.pc = some (encode (.ANDI .x8 .x6 255#12)) := by
            rw [hc2, hp2]; exact fetch_at rleCorrected1024DecWords 8 (.ANDI .x8 .x6 255#12) rfl (by decide)
          have hx6_2 : t2.getReg .x6 = packRunWord (rs[k]'hkLt) := by simp [hr2, hr1]
          have hst := step_ANDI t2 .x8 .x6 255#12 hf
          rw [hp2, hx6_2, unpack_val_rv64 (rs[k]'hkLt) hcnt255] at hst
          simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
        rw [hc2] at hc3; rw [hm2] at hm3
        obtain ⟨t4, ht4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
          have hf : t3.code t3.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
            rw [hc3, hp3]; exact fetch_at rleCorrected1024DecWords 9 (.ADDI .x28 .x28 8#12) rfl (by decide)
          have hx28_3 : t3.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) := by simp [hr3, hr2, hr1, hx28]
          have hst := step_ADDI t3 .x28 .x28 8#12 hf
          rw [hp3, hx28_3, addr_add_imm IN_BASE (8 * k) 8 8#12 rfl (by omega), show 8 * k + 8 = 8 * (k + 1) by omega] at hst
          simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
        rw [hc3] at hc4; rw [hm3] at hm4
        have heqF : (t4.getReg .x7 == t4.getReg .x0) = false := by
          have hx7_4 : t4.getReg .x7 = BitVec.ofNat 64 (rs[k]'hkLt).1 := by simp [hr4, hr3, hr2]
          rw [hx7_4]; simp only [MachineState.getReg_x0, beq_eq_false_iff_ne]
          intro heq; have hn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn; have h0 : (0#64 : Word).toNat = 0 := rfl; omega
        obtain ⟨t5, ht5, hp5, hc5, hm5, _, hr5⟩ := mk_step_pc (by
          have hf : t4.code t4.pc = some (encode (.BEQ .x7 .x0 24#13)) := by
            rw [hc4, hp4]; exact fetch_at rleCorrected1024DecWords 10 (.BEQ .x7 .x0 24#13) rfl (by decide)
          have hst := step_BEQ t4 .x7 .x0 24#13 hf rfl (fun _ => by rw [hp4]; decide)
          rw [heqF, hp4] at hst; simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
        rw [hc4] at hc5; rw [hm4] at hm5
        have hdrop : rs.drop k = rs[k]'hkLt :: rs.drop (k + 1) := List.drop_eq_getElem_cons hkLt
        have hinvNext : (done ++ List.replicate (rs[k]'hkLt).1 (rs[k]'hkLt).2) ++ rleExpand (rs.drop (k + 1)) = rleExpand rs := by
          rw [hdrop, rleExpand] at hinv; simpa [List.append_assoc] using hinv
        have hlenBd : done.length + (rs[k]'hkLt).1 ≤ 1024 := by
          have h1 := congrArg List.length hinvNext
          simp only [List.length_append, List.length_replicate] at h1
          omega
        obtain ⟨tB, htB, hpB, hcB, hx29B, hx30B, hrB, hmemIB, hmemOB⟩ :=
          hbyteLoop (rs[k]'hkLt).1 t5 done.length (rs[k]'hkLt).2 done hcnt1 rfl hlenBd hc5 hp5
            (by simp [hr5, hr4, hr3, hr2]) (by simp [hr5, hr4, hr3])
            (by simp [hr5, hr4, hr3, hr2, hr1, hx29]) (by simp [hr5, hr4, hr3, hr2, hr1, hx30])
            (by rw [hm5]; exact hmemI) (by rw [hm5]; exact hmemO)
        have hstB : stepN (5 + 5 * (rs[k]'hkLt).1) s = some tB :=
          stepN_trans (by rw [stepN_cons 4 s t1 ht1, stepN_cons 3 t1 t2 ht2, stepN_cons 2 t2 t3 ht3, stepN_cons 1 t3 t4 ht4, stepN_cons 0 t4 t5 ht5]; rfl) htB
        have hx28B : tB.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
          rw [hrB .x28 (by decide) (by decide) (by decide), hr5 .x28, hr4 .x28]; rfl
        have hx5B : tB.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * rs.length) := by
          rw [hrB .x5 (by decide) (by decide) (by decide)]; simp [hr5, hr4, hr3, hr2, hr1, hx5]
        have hx1B : tB.getReg .x1 = HALT_ADDR := by
          rw [hrB .x1 (by decide) (by decide) (by decide)]; simp [hr5, hr4, hr3, hr2, hr1, hx1]
        cases rem' with
        | zero =>
          have hEnd : k + 1 = rs.length := by omega
          have hultF : BitVec.ult (tB.getReg .x28) (tB.getReg .x5) = false := by
            rw [hx28B, hx5B, hEnd]; simp [BitVec.ult]
          obtain ⟨tE, htE, hpE, hcE, hmE, _, hrE⟩ := mk_step_pc (by
            have hf : tB.code tB.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 40)))) := by
              rw [hcB, hpB]; exact fetch_at rleCorrected1024DecWords 16 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 40))) rfl (by decide)
            have hst := step_BLTU tB .x28 .x5 (BitVec.ofNat 13 (8192 - 40)) hf rfl (fun _ => by rw [hpB]; decide)
            rw [hultF, hpB] at hst; simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst)
          rw [hcB] at hcE
          have hfinal : done ++ List.replicate (rs[k]'hkLt).1 (rs[k]'hkLt).2 = rleExpand rs := by
            rw [hEnd, List.drop_length] at hinvNext; simpa [rleExpand] using hinvNext
          have htotEq : done.length + (rs[k]'hkLt).1 = (rleExpand rs).length := by
            rw [← hfinal]; simp
          obtain ⟨sF, hsF, hpF, hmF, hx10F, hx11F⟩ := hepi tE (rleExpand rs).length hcE hpE
            (by rw [hrE]; exact hx1B) (by rw [hrE, hx30B, htotEq])
          exact ⟨(5 + 5 * (rs[k]'hkLt).1) + 1 + 3, sF,
            stepN_trans (stepN_trans hstB (by rw [stepN_cons 0 tB tE htE]; rfl)) hsF,
            hpF, hx10F, hx11F, by rw [hmF, hmE]; simpa [hfinal] using hmemOB⟩
        | succ rem'' =>
          have hultT : BitVec.ult (tB.getReg .x28) (tB.getReg .x5) = true := by
            rw [hx28B, hx5B]; unfold BitVec.ult
            rw [inBase_add_toNat (8 * (k + 1)) (by omega), inBase_add_toNat (8 * rs.length) (by omega)]
            exact decide_eq_true (by omega)
          obtain ⟨tE, htE, hpE, hcE, hmE, _, hrE⟩ := mk_step_pc (by
            have hf : tB.code tB.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 40)))) := by
              rw [hcB, hpB]; exact fetch_at rleCorrected1024DecWords 16 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 40))) rfl (by decide)
            have hst := step_BLTU tB .x28 .x5 (BitVec.ofNat 13 (8192 - 40)) hf rfl (fun _ => by rw [hpB]; decide)
            rw [hultT, hpB] at hst
            simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 40)) = CODE_BASE + 24#64 by decide] using hst)
          rw [hcB] at hcE
          obtain ⟨stR, sF, hsR, hpF, hx10F, hx11F, hmemOF⟩ :=
            ih tE (k + 1) (done ++ List.replicate (rs[k]'hkLt).1 (rs[k]'hkLt).2) (by omega) (by omega) hinvNext
              hcE hpE (by rw [hrE]; exact hx1B) (by rw [hrE]; exact hx5B) (by rw [hrE]; exact hx28B)
              (by rw [hrE, hx29B]; simp) (by rw [hrE, hx30B]; simp)
              (by rw [hmE]; exact hmemIB) (by rw [hmE]; exact hmemOB)
          exact ⟨(5 + 5 * (rs[k]'hkLt).1) + 1 + stR, sF,
            stepN_trans (stepN_trans hstB (by rw [stepN_cons 0 tB tE htE]; rfl)) hsR,
            hpF, hx10F, hx11F, hmemOF⟩
    obtain ⟨stL, sF, hsL, hpF, hx10F, hx11F, hmemOF⟩ :=
      hrunLoop rs.length s6 0 [] (by omega) (by simp [rs]) (by simp [rs]) hc6 hp6
        (by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
        (by simp [hr6, hr5, hr4, hr3, hr2, rs])
        (by simp [hr6, hr5, hr4, hr3])
        (by simp [hr6, hr5, hr4])
        (by simp [hr6, hr5])
        (by rw [hm6]; exact hmem0) (fun _ hi => by cases hi)
    exact ⟨5 + 1 + stL, sF, stepN_trans (stepN_trans hpro5 (by rw [stepN_cons 0 s5 s6 hs6]; rfl)) hsL,
      hpF, hx10F, hx11F, hmemOF⟩

/-- End-to-end RV64IM packed encode → decode round-trip theorem for `rle_corrected_1024`:
    for every `bs : List UInt8` with `bs.length ≤ 1024`, running `rleCorrected1024EncWords`
    produces `runs = rleEncode255 bs` in `OUT_BASE`, and feeding those exact encoded words to
    `rleCorrected1024DecWords` recovers `bs` byte-for-byte in `OUT_BASE`. -/
theorem rv64_rle_corrected_1024_roundtrip (bs : List UInt8) (hLen : bs.length ≤ 1024)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let runs := rleEncode255 bs
    let sEnc0 := initPureStateAtFrame standardFrame rleCorrected1024EncWords
      { arrays := [bytesToWords bs], scalars := [] } entropyTape seedOpstTape
    let sDec0 := initPureStateAtFrame standardFrame rleCorrected1024DecWords
      { arrays := [runs.map packRunWord], scalars := [] } entropyTape seedOpstTape
    ∃ stE sEncF stD sDecF,
      stepN stE sEnc0 = some sEncF ∧ sEncF.pc = HALT_ADDR ∧
      sEncF.getReg .x10 = BitVec.ofNat 64 runs.length ∧ sEncF.getReg .x11 = 0#64 ∧
      (∀ r (hr : r < runs.length),
        readDword sEncF.mem (OUT_BASE + BitVec.ofNat 64 (8 * r)) = packRunWord (runs[r]'hr)) ∧
      stepN stD sDec0 = some sDecF ∧ sDecF.pc = HALT_ADDR ∧
      sDecF.getReg .x10 = BitVec.ofNat 64 bs.length ∧ sDecF.getReg .x11 = 0#64 ∧
      (∀ i (hi : i < bs.length),
        readDword sDecF.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (bs[i]'hi).toNat) := by
  intro runs sEnc0 sDec0
  obtain ⟨stE, sEncF, hsE, hpE, hx10E, hx11E, hmemE⟩ :=
    rv64_rle_corrected_1024_enc_correct bs hLen entropyTape seedOpstTape
  have hrt : rleExpand runs = bs := rleEncode255_roundtrip bs
  obtain ⟨stD, sDecF, hsD, hpD, hx10D, hx11D, hmemD⟩ :=
    rv64_rle_corrected_1024_dec_correct runs
      (rle_corrected_1024_fits_packed_frame bs hLen)
      (rleEncode255_runs_valid bs)
      (by rw [hrt]; exact hLen)
      entropyTape seedOpstTape
  exact ⟨stE, sEncF, stD, sDecF, hsE, hpE, hx10E, hx11E, hmemE,
         hsD, hpD, by simpa [hrt] using hx10D, hx11D, by simpa [hrt] using hmemD⟩

private theorem flatMap_pair_length (runs : List (Nat × UInt8)) :
    (runs.flatMap (fun r => [BitVec.ofNat 64 r.1, BitVec.ofNat 64 r.2.toNat])).length = 2 * runs.length := by
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem unpackRuns511Words_length (runs : List (Nat × UInt8)) :
    (unpackRuns511Words runs).length = 1 + 2 * runs.length := by
  unfold unpackRuns511Words
  simp only [List.length_cons, flatMap_pair_length]
  omega

private theorem flatMap_pair_getElem (runs : List (Nat × UInt8)) :
    ∀ k (hk : k < runs.length),
      (runs.flatMap (fun r => [BitVec.ofNat 64 r.1, BitVec.ofNat 64 r.2.toNat]))[2 * k]'(by rw [flatMap_pair_length]; omega) =
        BitVec.ofNat 64 (runs[k]'hk).1 ∧
      (runs.flatMap (fun r => [BitVec.ofNat 64 r.1, BitVec.ofNat 64 r.2.toNat]))[2 * k + 1]'(by rw [flatMap_pair_length]; omega) =
        BitVec.ofNat 64 (runs[k]'hk).2.toNat := by
  induction runs with
  | nil => intro k hk; cases hk
  | cons hd tl ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, Nat.mul_zero, Nat.zero_add,
        List.getElem_cons_zero, List.getElem_cons_succ, and_self]
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      obtain ⟨h1, h2⟩ := ih k' hk'
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
      constructor
      · have hidx : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        simpa [hidx] using h1
      · have hidx : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        simpa [hidx] using h2

private theorem unpackRuns511Words_get_cnt (runs : List (Nat × UInt8)) (k : Nat) (hk : k < runs.length) :
    (unpackRuns511Words runs)[1 + 2 * k]'(by rw [unpackRuns511Words_length]; omega) =
      BitVec.ofNat 64 (runs[k]'hk).1 := by
  unfold unpackRuns511Words
  have hidx : 1 + 2 * k = 2 * k + 1 := by omega
  simp only [hidx, List.getElem_cons_succ]
  exact (flatMap_pair_getElem runs k hk).1

private theorem unpackRuns511Words_get_val (runs : List (Nat × UInt8)) (k : Nat) (hk : k < runs.length) :
    (unpackRuns511Words runs)[2 + 2 * k]'(by rw [unpackRuns511Words_length]; omega) =
      BitVec.ofNat 64 (runs[k]'hk).2.toNat := by
  unfold unpackRuns511Words
  have hidx : 2 + 2 * k = (2 * k + 1) + 1 := by omega
  simp only [hidx, List.getElem_cons_succ]
  exact (flatMap_pair_getElem runs k hk).2

/-- Full RV64IM exact-511 decoder correctness (`rle_exact_511/decode.bin`, 20 words):
    for any valid run list with `runs.length ≤ 511` expanding to `≤ 511` bytes, decodes
    `unpackRuns511Words runs = [runs.length, len_0, val_0, ...]` into
    `OUT_BASE[0 .. (rleExpand runs).length - 1] = rleExpand runs`. -/
theorem rv64_rle_exact_511_dec_correct (runs : List (Nat × UInt8))
    (hRunsLen : runs.length ≤ 511)
    (hValid : ∀ r ∈ runs, 1 ≤ r.1 ∧ r.1 ≤ 255)
    (hOutLen : (rleExpand runs).length ≤ 511)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let encoded := unpackRuns511Words runs
    let s0 := initPureStateAtFrame standardFrame rleExact511DecWords
      { arrays := [encoded], scalars := [] } entropyTape seedOpstTape
    let dec := rleExpand runs
    ∃ steps sF, stepN steps s0 = some sF ∧
      sF.pc = HALT_ADDR ∧
      sF.getReg .x10 = BitVec.ofNat 64 dec.length ∧
      sF.getReg .x11 = 0#64 ∧
      (∀ i (hi : i < dec.length),
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dec[i]'hi).toNat) := by
  intro encoded s0 dec
  have hcode0 : s0.code = loadWords CODE_BASE rleExact511DecWords := rfl
  have hpc0 : s0.pc = CODE_BASE := rfl
  have hmem0Eq : s0.mem = initMemWords IN_BASE encoded := by simp [s0, initPureStateAtFrame, standardFrame]
  have hencLen : encoded.length = 1 + 2 * runs.length := unpackRuns511Words_length runs
  have hmemHead : readDword s0.mem IN_BASE = BitVec.ofNat 64 runs.length := by
    have h0 := readDword_initMemWords IN_BASE encoded 0 (by omega) (by omega)
    simpa [hmem0Eq, encoded, unpackRuns511Words] using h0
  have hmemCnt : ∀ k (hk : k < runs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * k)) = BitVec.ofNat 64 (runs[k]'hk).1 := by
    intro k hk
    have h := readDword_initMemWords IN_BASE encoded (1 + 2 * k) (by omega) (by omega)
    rw [show 8 + 16 * k = 8 * (1 + 2 * k) by omega, hmem0Eq, h]
    exact unpackRuns511Words_get_cnt runs k hk
  have hmemVal : ∀ k (hk : k < runs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * k)) = BitVec.ofNat 64 (runs[k]'hk).2.toNat := by
    intro k hk
    have h := readDword_initMemWords IN_BASE encoded (2 + 2 * k) (by omega) (by omega)
    rw [show 16 + 16 * k = 8 * (2 + 2 * k) by omega, hmem0Eq, h]
    exact unpackRuns511Words_get_val runs k hk
  -- Prologue (idx 0..5) -> idx 6 (PC+24)
  obtain ⟨s1, hs1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
    have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
      rw [hcode0, hpc0]; simpa using fetch_at rleExact511DecWords 0 (.LD .x5 .x10 0#12) rfl (by decide)
    have hx10 : s0.getReg .x10 = IN_BASE := rfl
    have hv : isValidAlignedAddr (s0.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
      rw [hx10, add_zero_imm]; simpa using my_inBase_valid_dword 0 (by decide)
    have hst := step_LD s0 .x5 .x10 0#12 hf hv
    rw [hpc0, hx10, add_zero_imm, hmemHead] at hst; exact hst) (by decide)
  rw [hcode0] at hc1
  obtain ⟨s2, hs2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
    have hf : s1.code s1.pc = some (encode (.ADDI .x28 .x10 8#12)) := by
      rw [hc1, hp1]; exact fetch_at rleExact511DecWords 1 (.ADDI .x28 .x10 8#12) rfl (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by simp [hr1]; rfl
    have hst := step_ADDI s1 .x28 .x10 8#12 hf
    rw [hp1, hx10] at hst
    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide,
           show IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 8 by decide] using hst) (by decide)
  rw [hc1] at hc2; rw [hm1] at hm2
  obtain ⟨s3, hs3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
    have hf : s2.code s2.pc = some (encode (.SLLI .x6 .x5 4#6)) := by
      rw [hc2, hp2]; exact fetch_at rleExact511DecWords 2 (.SLLI .x6 .x5 4#6) rfl (by decide)
    have hx5 : s2.getReg .x5 = BitVec.ofNat 64 runs.length := by simp [hr2, hr1]
    have hst := step_SLLI s2 .x6 .x5 4#6 hf
    have hsh : BitVec.ofNat 64 runs.length <<< (4#6).toNat = BitVec.ofNat 64 (16 * runs.length) := by
      apply BitVec.eq_of_toNat_eq; have h4 : (4#6).toNat = 4 := rfl
      rw [h4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hp2, hx5, hsh] at hst; simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
  rw [hc2] at hc3; rw [hm2] at hm3
  obtain ⟨s4, hs4, hp4, hc4, hm4, _, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADD .x6 .x28 .x6)) := by
      rw [hc3, hp3]; exact fetch_at rleExact511DecWords 3 (.ADD .x6 .x28 .x6) rfl (by decide)
    have hx28 : s3.getReg .x28 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr3, hr2]
    have hx6 : s3.getReg .x6 = BitVec.ofNat 64 (16 * runs.length) := by rw [hr3 .x6]; rfl
    have hst := step_ADD s3 .x6 .x28 .x6 hf
    have hadd : (IN_BASE + BitVec.ofNat 64 8) + BitVec.ofNat 64 (16 * runs.length) =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hp3, hx28, hx6, hadd] at hst; simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
  rw [hc3] at hc4; rw [hm3] at hm4
  obtain ⟨s5, hs5, hp5, hc5, hm5, _, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x29 .x16 0#12)) := by
      rw [hc4, hp4]; exact fetch_at rleExact511DecWords 4 (.ADDI .x29 .x16 0#12) rfl (by decide)
    have hx16 : s4.getReg .x16 = OUT_BASE := by simp [hr4, hr3, hr2, hr1]; rfl
    have hst := step_ADDI s4 .x29 .x16 0#12 hf
    rw [hp4, hx16, add_zero_imm] at hst; simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst) (by decide)
  rw [hc4] at hc5; rw [hm4] at hm5
  obtain ⟨s6, hs6, hp6, hc6, hm6, _, hr6⟩ := mk_step_reg (by
    have hf : s5.code s5.pc = some (encode (.ADDI .x30 .x0 0#12)) := by
      rw [hc5, hp5]; exact fetch_at rleExact511DecWords 5 (.ADDI .x30 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s5 .x30 .x0 0#12 hf
    rw [hp5] at hst; simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide, show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc5] at hc6; rw [hm5] at hm6
  have hpro6 : stepN 6 s0 = some s6 := by
    rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
        stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6]; rfl
  -- Epilogue (idx 17..19)
  have hepi : ∀ (s : MachineState) (tot : Nat),
      s.code = loadWords CODE_BASE rleExact511DecWords → s.pc = CODE_BASE + 68#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x30 = BitVec.ofNat 64 tot →
      ∃ sF, stepN 3 s = some sF ∧ sF.pc = HALT_ADDR ∧ sF.mem = s.mem ∧
        sF.getReg .x10 = BitVec.ofNat 64 tot ∧ sF.getReg .x11 = 0#64 := by
    intro s tot hsc hpc hx1 hx30
    obtain ⟨e1, he1, hpe1, hce1, hme1, _, hre1⟩ := mk_step_reg (by
      have hf : s.code s.pc = some (encode (.ADDI .x10 .x30 0#12)) := by
        rw [hsc, hpc]; exact fetch_at rleExact511DecWords 17 (.ADDI .x10 .x30 0#12) rfl (by decide)
      have hst := step_ADDI s .x10 .x30 0#12 hf
      rw [hpc, hx30, add_zero_imm] at hst; simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst) (by decide)
    rw [hsc] at hce1
    obtain ⟨e2, he2, hpe2, hce2, hme2, _, hre2⟩ := mk_step_reg (by
      have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
        rw [hce1, hpe1]; exact fetch_at rleExact511DecWords 18 (.ADDI .x11 .x0 0#12) rfl (by decide)
      have hst := step_ADDI e1 .x11 .x0 0#12 hf
      rw [hpe1] at hst; simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide, show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
    rw [hce1] at hce2; rw [hme1] at hme2
    obtain ⟨e3, he3, hpe3, _, hme3, _, hre3⟩ := mk_step_ret (by
      have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hce2, hpe2]; exact fetch_at rleExact511DecWords 19 (.JALR .x0 .x1 0#12) rfl (by decide)
      have hx1_2 : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1]
      have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
      rw [hx1_2] at hst; simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
    rw [hme2] at hme3
    exact ⟨e3, by rw [stepN_cons 2 s e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl,
      hpe3, hme3, by rw [hre3, hre2]; simp [hre1], by rw [hre3, hre2]; rfl⟩
  cases hruns : runs with
  | nil =>
    subst hruns
    have hultF : BitVec.ult (s6.getReg .x28) (s6.getReg .x6) = false := by
      simp [hr6, hr5, hr4, hr3, hr2, BitVec.ult]
    obtain ⟨s7, hs7, hp7, hc7, _, _, hr7⟩ := mk_step_pc (by
      have hf : s6.code s6.pc = some (encode (.BGEU .x28 .x6 44#13)) := by
        rw [hc6, hp6]; exact fetch_at rleExact511DecWords 6 (.BGEU .x28 .x6 44#13) rfl (by decide)
      have hst := step_BGEU s6 .x28 .x6 44#13 hf rfl (fun _ => by rw [hp6]; decide)
      rw [hultF, hp6] at hst; simpa [show (CODE_BASE + 24#64) + BitVec.signExtend 64 44#13 = CODE_BASE + 68#64 by decide] using hst)
    rw [hc6] at hc7
    obtain ⟨sF, hsF, hpF, _, hx10F, hx11F⟩ := hepi s7 0 hc7 hp7
      (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl) (by simp [hr7, hr6])
    exact ⟨6 + 1 + 3, sF, stepN_trans (stepN_trans hpro6 (by rw [stepN_cons 0 s6 s7 hs7]; rfl)) hsF,
      hpF, by simpa [dec, rleExpand] using hx10F, hx11F, fun _ hi => by simp [dec, rleExpand] at hi⟩
  | cons r0 rtl =>
    subst hruns
    let rs := r0 :: rtl
    have hrsLen : rs.length ≤ 511 := hRunsLen
    have hrsExp : (rleExpand rs).length ≤ 511 := hOutLen
    have hultT : BitVec.ult (s6.getReg .x28) (s6.getReg .x6) = true := by
      have hx28_6 : s6.getReg .x28 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr6, hr5, hr4, hr3, hr2]
      have hx6_6 : s6.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + 16 * rs.length) := by simp [hr6, hr5, hr4, rs]
      rw [hx28_6, hx6_6]; unfold BitVec.ult
      rw [inBase_add_toNat 8 (by decide), inBase_add_toNat (8 + 16 * rs.length) (by omega)]
      exact decide_eq_true (by simp only [rs, List.length_cons]; omega)
    obtain ⟨s7, hs7, hp7, hc7, hm7, _, hr7⟩ := mk_step_pc (by
      have hf : s6.code s6.pc = some (encode (.BGEU .x28 .x6 44#13)) := by
        rw [hc6, hp6]; exact fetch_at rleExact511DecWords 6 (.BGEU .x28 .x6 44#13) rfl (by decide)
      have hst := step_BGEU s6 .x28 .x6 44#13 hf rfl (fun _ => by rw [hp6]; decide)
      rw [hultT, hp6] at hst; simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
    rw [hc6] at hc7; rw [hm6] at hm7
    -- Inner byte_loop (idx 11..15 -> idx 16)
    have hbyteLoop : ∀ (rem : Nat) (s : MachineState) (outPos : Nat) (b : UInt8) (done : List UInt8),
        1 ≤ rem → done.length = outPos → outPos + rem ≤ 511 →
        s.code = loadWords CODE_BASE rleExact511DecWords → s.pc = CODE_BASE + 44#64 →
        s.getReg .x7 = BitVec.ofNat 64 rem → s.getReg .x8 = BitVec.ofNat 64 b.toNat →
        s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * outPos) →
        s.getReg .x30 = BitVec.ofNat 64 outPos →
        (∀ k (hk : k < rs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * k)) = BitVec.ofNat 64 (rs[k]'hk).1) →
        (∀ k (hk : k < rs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * k)) = BitVec.ofNat 64 (rs[k]'hk).2.toNat) →
        (∀ i (hi : i < done.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (done[i]'hi).toNat) →
        ∃ s', stepN (5 * rem) s = some s' ∧ s'.pc = CODE_BASE + 64#64 ∧
          s'.code = loadWords CODE_BASE rleExact511DecWords ∧
          s'.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * (outPos + rem)) ∧
          s'.getReg .x30 = BitVec.ofNat 64 (outPos + rem) ∧
          (∀ r, r ≠ .x7 → r ≠ .x29 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
          (∀ k (hk : k < rs.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * k)) = BitVec.ofNat 64 (rs[k]'hk).1) ∧
          (∀ k (hk : k < rs.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * k)) = BitVec.ofNat 64 (rs[k]'hk).2.toNat) ∧
          (∀ i (hi : i < (done ++ List.replicate rem b).length),
            readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((done ++ List.replicate rem b)[i]'hi).toNat) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h; omega
      | succ rem' ih =>
        intro s outPos b done _ hdl hout hsc hpc hx7 hx8 hx29 hx30 hmemIC hmemIV hmemO
        obtain ⟨b1, hb1, hpb1, hcb1, hmb1, _, hrb1⟩ := mk_step_mem (by
          have hf : s.code s.pc = some (encode (.SD .x29 .x8 0#12)) := by
            rw [hsc, hpc]; exact fetch_at rleExact511DecWords 11 (.SD .x29 .x8 0#12) rfl (by decide)
          have hv : isValidAlignedAddr (s.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx29, add_zero_imm]; exact outBase_valid_dword (8 * outPos) (by omega) (by omega)
          have hst := step_SD s .x29 .x8 0#12 hf hv
          rw [hpc, hx29, hx8, add_zero_imm] at hst; simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
        rw [hsc] at hcb1
        obtain ⟨b2, hb2, hpb2, hcb2, hmb2, _, hrb2⟩ := mk_step_reg (by
          have hf : b1.code b1.pc = some (encode (.ADDI .x29 .x29 8#12)) := by
            rw [hcb1, hpb1]; exact fetch_at rleExact511DecWords 12 (.ADDI .x29 .x29 8#12) rfl (by decide)
          have hst := step_ADDI b1 .x29 .x29 8#12 hf
          rw [hpb1, hrb1, hx29, addr_add_imm OUT_BASE (8 * outPos) 8 8#12 rfl (by omega), show 8 * outPos + 8 = 8 * (outPos + 1) by omega] at hst
          simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
        rw [hcb1] at hcb2; rw [hmb1] at hmb2
        obtain ⟨b3, hb3, hpb3, hcb3, hmb3, _, hrb3⟩ := mk_step_reg (by
          have hf : b2.code b2.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
            rw [hcb2, hpb2]; exact fetch_at rleExact511DecWords 13 (.ADDI .x30 .x30 1#12) rfl (by decide)
          have hx30_2 : b2.getReg .x30 = BitVec.ofNat 64 outPos := by simp [hrb2, hrb1, hx30]
          have hst := step_ADDI b2 .x30 .x30 1#12 hf
          rw [hpb2, hx30_2, ofNat_add_1 outPos (by omega)] at hst
          simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
        rw [hcb2] at hcb3; rw [hmb2] at hmb3
        obtain ⟨b4, hb4, hpb4, hcb4, hmb4, _, hrb4⟩ := mk_step_reg (by
          have hf : b3.code b3.pc = some (encode (.ADDI .x7 .x7 0xfff#12)) := by
            rw [hcb3, hpb3]; exact fetch_at rleExact511DecWords 14 (.ADDI .x7 .x7 0xfff#12) rfl (by decide)
          have hx7_3 : b3.getReg .x7 = BitVec.ofNat 64 (rem' + 1) := by simp [hrb3, hrb2, hrb1, hx7]
          have hst := step_ADDI b3 .x7 .x7 0xfff#12 hf
          rw [hpb3, hx7_3, ofNat_sub_1 (rem' + 1) (by omega) (by omega), Nat.add_sub_cancel] at hst
          simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
        rw [hcb3] at hcb4; rw [hmb3] at hmb4
        have hmemIC4 : ∀ k (hk : k < rs.length), readDword b4.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * k)) = BitVec.ofNat 64 (rs[k]'hk).1 := by
          intro k hk
          rw [hmb4, show 8 + 16 * k = 8 * (1 + 2 * k) by omega,
              readDword_inBase_after_write_outBase _ (1 + 2 * k) (8 * outPos) _ (by omega) (by omega),
              ← show 8 + 16 * k = 8 * (1 + 2 * k) by omega]
          exact hmemIC k hk
        have hmemIV4 : ∀ k (hk : k < rs.length), readDword b4.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * k)) = BitVec.ofNat 64 (rs[k]'hk).2.toNat := by
          intro k hk
          rw [hmb4, show 16 + 16 * k = 8 * (2 + 2 * k) by omega,
              readDword_inBase_after_write_outBase _ (2 + 2 * k) (8 * outPos) _ (by omega) (by omega),
              ← show 16 + 16 * k = 8 * (2 + 2 * k) by omega]
          exact hmemIV k hk
        have hmemO4 : ∀ i (hi : i < (done ++ [b]).length), readDword b4.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((done ++ [b])[i]'hi).toNat := by
          intro i hi; rw [hmb4]; simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < done.length
          · rw [List.getElem_append_left hlt, readDword_outBase_ne _ i outPos _ (by omega) (by omega) (by omega)]; exact hmemO i hlt
          · rw [show 8 * i = 8 * outPos by omega, readDword_writeDword_same,
                List.getElem_append_right (by omega)]
            simp [show i - done.length = 0 by omega]
        cases rem' with
        | zero =>
          have hneF : (b4.getReg .x7 != b4.getReg .x0) = false := by rw [hrb4 .x7]; rfl
          obtain ⟨b5, hb5, hpb5, hcb5, hmb5, _, hrb5⟩ := mk_step_pc (by
            have hf : b4.code b4.pc = some (encode (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16)))) := by
              rw [hcb4, hpb4]; exact fetch_at rleExact511DecWords 15 (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16))) rfl (by decide)
            have hst := step_BNE b4 .x7 .x0 (BitVec.ofNat 13 (8192 - 16)) hf rfl (fun _ => by rw [hpb4]; decide)
            rw [hneF, hpb4] at hst; simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
          rw [hcb4] at hcb5
          refine ⟨b5, by rw [stepN_cons 4 s b1 hb1, stepN_cons 3 b1 b2 hb2, stepN_cons 2 b2 b3 hb3, stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5]; rfl,
            hpb5, hcb5, by simp [hrb5, hrb4, hrb3, hrb2], by simp [hrb5, hrb4, hrb3],
            fun r h7 h29 h30 => by rw [hrb5 r, hrb4 r, hrb3 r, hrb2 r, hrb1 r]; simp [h7, h29, h30],
            by rw [hmb5]; exact hmemIC4, by rw [hmb5]; exact hmemIV4,
            by rw [hmb5]; simpa [List.replicate] using hmemO4⟩
        | succ rem'' =>
          have hneT : (b4.getReg .x7 != b4.getReg .x0) = true := by
            rw [hrb4 .x7]; simp only [↓reduceIte, MachineState.getReg_x0, bne_iff_ne]
            intro heq; have hn := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn; have h0 : (0#64 : Word).toNat = 0 := rfl; omega
          obtain ⟨b5, hb5, hpb5, hcb5, hmb5, _, hrb5⟩ := mk_step_pc (by
            have hf : b4.code b4.pc = some (encode (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16)))) := by
              rw [hcb4, hpb4]; exact fetch_at rleExact511DecWords 15 (.BNE .x7 .x0 (BitVec.ofNat 13 (8192 - 16))) rfl (by decide)
            have hst := step_BNE b4 .x7 .x0 (BitVec.ofNat 13 (8192 - 16)) hf rfl (fun _ => by rw [hpb4]; decide)
            rw [hneT, hpb4] at hst; simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 16)) = CODE_BASE + 44#64 by decide] using hst)
          rw [hcb4] at hcb5
          obtain ⟨sR, hsR, hpR, hcR, hx29R, hx30R, hrR, hmemICR, hmemIVR, hmemOR⟩ :=
            ih b5 (outPos + 1) b (done ++ [b]) (by omega) (by simp [hdl]) (by omega) hcb5 hpb5
              (by rw [hrb5, hrb4 .x7]; rfl) (by simp [hrb5, hrb4, hrb3, hrb2, hrb1, hx8])
              (by simp [hrb5, hrb4, hrb3, hrb2]) (by simp [hrb5, hrb4, hrb3])
              (by rw [hmb5]; exact hmemIC4) (by rw [hmb5]; exact hmemIV4) (by rw [hmb5]; exact hmemO4)
          have hstEq : 5 * (rem'' + 1 + 1) = 5 + 5 * (rem'' + 1) := by omega
          have hrepEq : done ++ List.replicate (rem'' + 1 + 1) b = (done ++ [b]) ++ List.replicate (rem'' + 1) b := by
            simp [List.replicate_succ, List.append_assoc]
          refine ⟨sR, by rw [hstEq]; exact stepN_trans (by rw [stepN_cons 4 s b1 hb1, stepN_cons 3 b1 b2 hb2, stepN_cons 2 b2 b3 hb3, stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5]; rfl) hsR,
            hpR, hcR, by rw [hx29R]; congr 2; omega, by rw [hx30R]; congr 1; omega,
            fun r h7 h29 h30 => by rw [hrR r h7 h29 h30, hrb5 r, hrb4 r, hrb3 r, hrb2 r, hrb1 r]; simp [h7, h29, h30],
            hmemICR, hmemIVR, by simpa [hrepEq] using hmemOR⟩
    -- Outer run_loop (idx 7..16)
    have hrunLoop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (done : List UInt8),
        k + rem = rs.length → 1 ≤ rem →
        done ++ rleExpand (rs.drop k) = rleExpand rs →
        s.code = loadWords CODE_BASE rleExact511DecWords → s.pc = CODE_BASE + 28#64 →
        s.getReg .x1 = HALT_ADDR →
        s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + 16 * rs.length) →
        s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 + 16 * k) →
        s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * done.length) →
        s.getReg .x30 = BitVec.ofNat 64 done.length →
        (∀ j (hj : j < rs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (rs[j]'hj).1) →
        (∀ j (hj : j < rs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (rs[j]'hj).2.toNat) →
        (∀ i (hi : i < done.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (done[i]'hi).toNat) →
        ∃ st sF, stepN st s = some sF ∧ sF.pc = HALT_ADDR ∧
          sF.getReg .x10 = BitVec.ofNat 64 (rleExpand rs).length ∧ sF.getReg .x11 = 0#64 ∧
          (∀ i (hi : i < (rleExpand rs).length),
            readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((rleExpand rs)[i]'hi).toNat) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h; omega
      | succ rem' ih =>
        intro s k done hsum _ hinv hsc hpc hx1 hx6 hx28 hx29 hx30 hmemIC hmemIV hmemO
        have hkLt : k < rs.length := by omega
        have hmemR : rs[k]'hkLt ∈ rs := List.getElem_mem hkLt
        obtain ⟨hcnt1, hcnt255⟩ := hValid (rs[k]'hkLt) hmemR
        obtain ⟨t1, ht1, hp1, hc1, hm1, _, hr1⟩ := mk_step_reg (by
          have hf : s.code s.pc = some (encode (.LD .x7 .x28 0#12)) := by
            rw [hsc, hpc]; exact fetch_at rleExact511DecWords 7 (.LD .x7 .x28 0#12) rfl (by decide)
          have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
            rw [hx28, add_zero_imm, show 8 + 16 * k = 8 * (1 + 2 * k) by omega]
            exact my_inBase_valid_dword (1 + 2 * k) (by omega)
          have hst := step_LD s .x7 .x28 0#12 hf hv
          rw [hpc, hx28, add_zero_imm, hmemIC k hkLt] at hst
          simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
        rw [hsc] at hc1
        obtain ⟨t2, ht2, hp2, hc2, hm2, _, hr2⟩ := mk_step_reg (by
          have hf : t1.code t1.pc = some (encode (.LD .x8 .x28 8#12)) := by
            rw [hc1, hp1]; exact fetch_at rleExact511DecWords 8 (.LD .x8 .x28 8#12) rfl (by decide)
          have had : t1.getReg .x28 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (16 + 16 * k) := by
            rw [hr1 .x28]; simp only [reduceCtorEq, ↓reduceIte, hx28]
            rw [addr_add_imm IN_BASE (8 + 16 * k) 8 8#12 rfl (by omega)]
            congr 2; omega
          have hv : isValidAlignedAddr (t1.getReg .x28 + BitVec.signExtend 64 8#12) 8 = true := by
            rw [had, show 16 + 16 * k = 8 * (2 + 2 * k) by omega]
            exact my_inBase_valid_dword (2 + 2 * k) (by omega)
          have hst := step_LD t1 .x8 .x28 8#12 hf hv
          rw [hp1, had, hm1, hmemIV k hkLt] at hst
          simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
        rw [hc1] at hc2; rw [hm1] at hm2
        obtain ⟨t3, ht3, hp3, hc3, hm3, _, hr3⟩ := mk_step_reg (by
          have hf : t2.code t2.pc = some (encode (.ADDI .x28 .x28 16#12)) := by
            rw [hc2, hp2]; exact fetch_at rleExact511DecWords 9 (.ADDI .x28 .x28 16#12) rfl (by decide)
          have hx28_2 : t2.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 + 16 * k) := by simp [hr2, hr1, hx28]
          have hst := step_ADDI t2 .x28 .x28 16#12 hf
          rw [hp2, hx28_2, addr_add_imm IN_BASE (8 + 16 * k) 16 16#12 rfl (by omega),
              show 8 + 16 * k + 16 = 8 + 16 * (k + 1) by omega] at hst
          simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
        rw [hc2] at hc3; rw [hm2] at hm3
        have heqF : (t3.getReg .x7 == t3.getReg .x0) = false := by
          have hx7_3 : t3.getReg .x7 = BitVec.ofNat 64 (rs[k]'hkLt).1 := by simp [hr3, hr2, hr1]
          rw [hx7_3]; simp only [MachineState.getReg_x0, beq_eq_false_iff_ne]
          intro heq; have hn := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn; have h0 : (0#64 : Word).toNat = 0 := rfl; omega
        obtain ⟨t4, ht4, hp4, hc4, hm4, _, hr4⟩ := mk_step_pc (by
          have hf : t3.code t3.pc = some (encode (.BEQ .x7 .x0 24#13)) := by
            rw [hc3, hp3]; exact fetch_at rleExact511DecWords 10 (.BEQ .x7 .x0 24#13) rfl (by decide)
          have hst := step_BEQ t3 .x7 .x0 24#13 hf rfl (fun _ => by rw [hp3]; decide)
          rw [heqF, hp3] at hst; simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
        rw [hc3] at hc4; rw [hm3] at hm4
        have hdrop : rs.drop k = rs[k]'hkLt :: rs.drop (k + 1) := List.drop_eq_getElem_cons hkLt
        have hinvNext : (done ++ List.replicate (rs[k]'hkLt).1 (rs[k]'hkLt).2) ++ rleExpand (rs.drop (k + 1)) = rleExpand rs := by
          rw [hdrop, rleExpand] at hinv; simpa [List.append_assoc] using hinv
        have hlenBd : done.length + (rs[k]'hkLt).1 ≤ 511 := by
          have h1 := congrArg List.length hinvNext
          simp only [List.length_append, List.length_replicate] at h1
          omega
        obtain ⟨tB, htB, hpB, hcB, hx29B, hx30B, hrB, hmemICB, hmemIVB, hmemOB⟩ :=
          hbyteLoop (rs[k]'hkLt).1 t4 done.length (rs[k]'hkLt).2 done hcnt1 rfl hlenBd hc4 hp4
            (by simp [hr4, hr3, hr2, hr1]) (by simp [hr4, hr3, hr2])
            (by simp [hr4, hr3, hr2, hr1, hx29]) (by simp [hr4, hr3, hr2, hr1, hx30])
            (by rw [hm4]; exact hmemIC) (by rw [hm4]; exact hmemIV) (by rw [hm4]; exact hmemO)
        have hstB : stepN (4 + 5 * (rs[k]'hkLt).1) s = some tB :=
          stepN_trans (by rw [stepN_cons 3 s t1 ht1, stepN_cons 2 t1 t2 ht2, stepN_cons 1 t2 t3 ht3, stepN_cons 0 t3 t4 ht4]; rfl) htB
        have hx28B : tB.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 + 16 * (k + 1)) := by
          rw [hrB .x28 (by decide) (by decide) (by decide), hr4 .x28, hr3 .x28]; rfl
        have hx6B : tB.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 + 16 * rs.length) := by
          rw [hrB .x6 (by decide) (by decide) (by decide)]; simp [hr4, hr3, hr2, hr1, hx6]
        have hx1B : tB.getReg .x1 = HALT_ADDR := by
          rw [hrB .x1 (by decide) (by decide) (by decide)]; simp [hr4, hr3, hr2, hr1, hx1]
        cases rem' with
        | zero =>
          have hEnd : k + 1 = rs.length := by omega
          have hultF : BitVec.ult (tB.getReg .x28) (tB.getReg .x6) = false := by
            rw [hx28B, hx6B, hEnd]; simp [BitVec.ult]
          obtain ⟨tE, htE, hpE, hcE, hmE, _, hrE⟩ := mk_step_pc (by
            have hf : tB.code tB.pc = some (encode (.BLTU .x28 .x6 (BitVec.ofNat 13 (8192 - 36)))) := by
              rw [hcB, hpB]; exact fetch_at rleExact511DecWords 16 (.BLTU .x28 .x6 (BitVec.ofNat 13 (8192 - 36))) rfl (by decide)
            have hst := step_BLTU tB .x28 .x6 (BitVec.ofNat 13 (8192 - 36)) hf rfl (fun _ => by rw [hpB]; decide)
            rw [hultF, hpB] at hst; simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst)
          rw [hcB] at hcE
          have hfinal : done ++ List.replicate (rs[k]'hkLt).1 (rs[k]'hkLt).2 = rleExpand rs := by
            rw [hEnd, List.drop_length] at hinvNext; simpa [rleExpand] using hinvNext
          have htotEq : done.length + (rs[k]'hkLt).1 = (rleExpand rs).length := by
            rw [← hfinal]; simp
          obtain ⟨sF, hsF, hpF, hmF, hx10F, hx11F⟩ := hepi tE (rleExpand rs).length hcE hpE
            (by rw [hrE]; exact hx1B) (by rw [hrE, hx30B, htotEq])
          exact ⟨(4 + 5 * (rs[k]'hkLt).1) + 1 + 3, sF,
            stepN_trans (stepN_trans hstB (by rw [stepN_cons 0 tB tE htE]; rfl)) hsF,
            hpF, hx10F, hx11F, by rw [hmF, hmE]; simpa [hfinal] using hmemOB⟩
        | succ rem'' =>
          have hultT : BitVec.ult (tB.getReg .x28) (tB.getReg .x6) = true := by
            rw [hx28B, hx6B]; unfold BitVec.ult
            rw [inBase_add_toNat (8 + 16 * (k + 1)) (by omega), inBase_add_toNat (8 + 16 * rs.length) (by omega)]
            exact decide_eq_true (by omega)
          obtain ⟨tE, htE, hpE, hcE, hmE, _, hrE⟩ := mk_step_pc (by
            have hf : tB.code tB.pc = some (encode (.BLTU .x28 .x6 (BitVec.ofNat 13 (8192 - 36)))) := by
              rw [hcB, hpB]; exact fetch_at rleExact511DecWords 16 (.BLTU .x28 .x6 (BitVec.ofNat 13 (8192 - 36))) rfl (by decide)
            have hst := step_BLTU tB .x28 .x6 (BitVec.ofNat 13 (8192 - 36)) hf rfl (fun _ => by rw [hpB]; decide)
            rw [hultT, hpB] at hst
            simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 36)) = CODE_BASE + 28#64 by decide] using hst)
          rw [hcB] at hcE
          obtain ⟨stR, sF, hsR, hpF, hx10F, hx11F, hmemOF⟩ :=
            ih tE (k + 1) (done ++ List.replicate (rs[k]'hkLt).1 (rs[k]'hkLt).2) (by omega) (by omega) hinvNext
              hcE hpE (by rw [hrE]; exact hx1B) (by rw [hrE]; exact hx6B) (by rw [hrE]; exact hx28B)
              (by rw [hrE, hx29B]; simp) (by rw [hrE, hx30B]; simp)
              (by rw [hmE]; exact hmemICB) (by rw [hmE]; exact hmemIVB) (by rw [hmE]; exact hmemOB)
          exact ⟨(4 + 5 * (rs[k]'hkLt).1) + 1 + stR, sF,
            stepN_trans (stepN_trans hstB (by rw [stepN_cons 0 tB tE htE]; rfl)) hsR,
            hpF, hx10F, hx11F, hmemOF⟩
    obtain ⟨stL, sF, hsL, hpF, hx10F, hx11F, hmemOF⟩ :=
      hrunLoop rs.length s7 0 [] (by omega) (by simp [rs]) (by simp [rs]) hc7 hp7
        (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
        (by simp [hr7, hr6, hr5, hr4, rs])
        (by simp [hr7, hr6, hr5, hr4, hr3, hr2])
        (by simp [hr7, hr6, hr5])
        (by simp [hr7, hr6])
        (by rw [hm7]; exact hmemCnt) (by rw [hm7]; exact hmemVal) (fun _ hi => by cases hi)
    exact ⟨6 + 1 + stL, sF, stepN_trans (stepN_trans hpro6 (by rw [stepN_cons 0 s6 s7 hs7]; rfl)) hsL,
      hpF, hx10F, hx11F, hmemOF⟩

/-- End-to-end RV64IM exact-511 encode → decode round-trip theorem for `rle_exact_511`:
    for every `bs : List UInt8` with `bs.length ≤ 511`, running `rleExact511EncWords`
    produces `unpackRuns511Words (rleEncode255 bs)` verbatim in `OUT_BASE`, and feeding those
    exact encoded words to `rleExact511DecWords` recovers `bs` byte-for-byte in `OUT_BASE`. -/
theorem rv64_rle_exact_511_roundtrip (bs : List UInt8) (hLen : bs.length ≤ 511)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let runs := rleEncode255 bs
    let sEnc0 := initPureStateAtFrame standardFrame rleExact511EncWords
      { arrays := [bytesToWords bs], scalars := [] } entropyTape seedOpstTape
    let sDec0 := initPureStateAtFrame standardFrame rleExact511DecWords
      { arrays := [unpackRuns511Words runs], scalars := [] } entropyTape seedOpstTape
    ∃ stE sEncF stD sDecF,
      stepN stE sEnc0 = some sEncF ∧ sEncF.pc = HALT_ADDR ∧
      sEncF.getReg .x10 = BitVec.ofNat 64 runs.length ∧ sEncF.getReg .x11 = 0#64 ∧
      readDword sEncF.mem OUT_BASE = BitVec.ofNat 64 runs.length ∧
      (∀ r (hr : r < runs.length),
        readDword sEncF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * r))) = BitVec.ofNat 64 (runs[r]'hr).1 ∧
        readDword sEncF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * r))) = BitVec.ofNat 64 (runs[r]'hr).2.toNat) ∧
      stepN stD sDec0 = some sDecF ∧ sDecF.pc = HALT_ADDR ∧
      sDecF.getReg .x10 = BitVec.ofNat 64 bs.length ∧ sDecF.getReg .x11 = 0#64 ∧
      (∀ i (hi : i < bs.length),
        readDword sDecF.mem (OUT_BASE + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (bs[i]'hi).toNat) := by
  intro runs sEnc0 sDec0
  obtain ⟨stE, sEncF, hsE, hpE, hx10E, hx11E, hmemHeadE, hmemRunsE⟩ :=
    rv64_rle_exact_511_enc_correct bs hLen entropyTape seedOpstTape
  have hrt : rleExpand runs = bs := rleEncode255_roundtrip bs
  have hrunsLe : runs.length ≤ 511 := Nat.le_trans (rleEncode255_len_le bs) hLen
  obtain ⟨stD, sDecF, hsD, hpD, hx10D, hx11D, hmemD⟩ :=
    rv64_rle_exact_511_dec_correct runs
      hrunsLe
      (rleEncode255_runs_valid bs)
      (by rw [hrt]; exact hLen)
      entropyTape seedOpstTape
  exact ⟨stE, sEncF, stD, sDecF, hsE, hpE, hx10E, hx11E, hmemHeadE, hmemRunsE,
         hsD, hpD, by simpa [hrt] using hx10D, hx11D, by simpa [hrt] using hmemD⟩

end RleCorpusProof
