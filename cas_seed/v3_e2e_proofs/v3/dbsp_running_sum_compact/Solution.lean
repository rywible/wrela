/-
  dbsp_running_sum_compact/Solution.lean:
  Real 6-kernel-verified RV64IM binary and zero-`sorry` proof for
  `cas_seed/v3_e2e_proofs/v3/dbsp_running_sum_compact.wrela`, matching the EXACT
  `Challenge.lean` emitted by `crates/wrela-spec` (`emit_v3_challenge_lean`).

  Implements a 26-instruction productive DBSP incremental running-sum stream processor
  over 4 `I64` state buckets and variable-length `DeltaEntry { key : U64, diff : I64 }`
  input chunks (`1 <= len(delta) <= 256`):
  - Copies `totals[0..3]` and `n = len(delta)` from `IN_BASE` to `OUT_BASE`
  - Loops `i = 0 .. n-1`: reads `(key, diff)` from `delta[i]`, adds `diff` to
    `OUT_BASE[key]` (signed 64-bit exact addition, overflow-free by invariant + require
    bounds `|totals[k]| <= 10^12`, `|diff| <= 10^6`, `n <= 256`), writes updated
    bucket total to `OUT_BASE[key]`, and emits `(key, running_total)` at `out[i]`
  - Exact step cost: `alu = 6n + 2`, `mem = 6n + 10`, `branch = n + 1`, `mulDiv = 0`
    (`13n + 13 <= 16n + 64` and `<= 32n + 96` for all `n in [1, 256]`).

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import Wrela.Constitution.V3Semantics

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Constitution.V3Semantics
open Wrela.Core.DataAndStreams

def candidateWords : List (BitVec 32) :=
  [ 0x00053283#32, 0x00583023#32, 0x00853283#32, 0x00583423#32
  , 0x01053283#32, 0x00583823#32, 0x01853283#32, 0x00583c23#32
  , 0x02053303#32, 0x02683023#32, 0x02850393#32, 0x02880e13#32
  , 0x0003be83#32, 0x0083bf03#32, 0x003e9f93#32, 0x01f80fb3#32
  , 0x000fb283#32, 0x01e282b3#32, 0x005fb023#32, 0x01de3023#32
  , 0x005e3423#32, 0x01038393#32, 0x010e0e13#32, 0xfff30313#32
  , 0xfc0318e3#32, 0x00008067#32 ]

def candidateCostBound : Wrela.Constitution.CostBound :=
  { alu := { linNum := 6, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }
    mem := { linNum := 6, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }
    branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
candidateWords = [0x00053283#32, 0x00583023#32, 0x00853283#32, 0x00583423#32, 0x01053283#32, 0x00583823#32, 0x01853283#32, 0x00583c23#32, 0x02053303#32, 0x02683023#32, 0x02850393#32, 0x02880e13#32, 0x0003be83#32, 0x0083bf03#32, 0x003e9f93#32, 0x01f80fb3#32, 0x000fb283#32, 0x01e282b3#32, 0x005fb023#32, 0x01de3023#32, 0x005e3423#32, 0x01038393#32, 0x010e0e13#32, 0xfff30313#32, 0xfc0318e3#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
candidateCostBound = { alu := { linNum := 6, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mem := { linNum := 6, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

namespace DbspCompactProof

/-! ## 1. Exact Spec Abbreviations -/

private abbrev deltaStruct : V3StructDecl :=
  { name := "DeltaEntry", isLinear := false, fields := [⟨"key", V3Type.u64⟩, ⟨"diff", V3Type.i64⟩] }

private abbrev targetStream : V3StreamSpec :=
  { name := "dbsp_running_sum_compact"
    params :=
      [ { name := "buckets", ty := V3Type.u64, val := V3Expr.u64Lit 4#64 }
      , { name := "max_diff", ty := V3Type.i64, val := V3Expr.i64Lit (1000000 : Int) }
      , { name := "max_total", ty := V3Type.i64, val := V3Expr.i64Lit (1000000000000 : Int) } ]
    structs := [deltaStruct]
    enums := []
    defs := []
    vocabs := []
    states :=
      [ { name := "totals", durability := V3Durability.durable,
          ty := V3Type.array V3Type.i64 4 4, init := none } ]
    inputs := [⟨"delta", V3Type.array (V3Type.named "DeltaEntry") 1 256⟩]
    outputs := [⟨"out", V3Type.array (V3Type.named "DeltaEntry") 1 256⟩]
    entropies := []
    invariants :=
      [ V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.var "buckets")
          (V3Expr.binOp V3BinOp.le
            (V3Expr.call "abs" [V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")])
            (V3Expr.var "max_total")) ]
    chunkStmts := []
    requires :=
      [ V3Expr.forallRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
          (V3Expr.binOp V3BinOp.lt
            (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
            (V3Expr.var "buckets"))
      , V3Expr.forallRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
          (V3Expr.binOp V3BinOp.le
            (V3Expr.call "abs" [V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff"])
            (V3Expr.var "max_diff"))
      , V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.var "buckets")
          (V3Expr.binOp V3BinOp.le
            (V3Expr.call "abs"
              [ V3Expr.binOp V3BinOp.add
                  (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
                  (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
                    (V3Expr.ite
                      (V3Expr.binOp V3BinOp.eq
                        (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                        (V3Expr.var "k"))
                      (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
                      (V3Expr.u64Lit 0#64))) ])
            (V3Expr.var "max_total")) ]
    ensures :=
      [ V3Expr.binOp V3BinOp.eq (V3Expr.len (V3Expr.var "out")) (V3Expr.len (V3Expr.var "delta"))
      , V3Expr.forallRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
          (V3Expr.binOp V3BinOp.eq
            (V3Expr.field (V3Expr.index (V3Expr.var "out") (V3Expr.var "i")) "key")
            (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key"))
      , V3Expr.forallRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
          (V3Expr.binOp V3BinOp.eq
            (V3Expr.field (V3Expr.index (V3Expr.var "out") (V3Expr.var "i")) "diff")
            (V3Expr.binOp V3BinOp.add
              (V3Expr.old
                (V3Expr.index (V3Expr.var "totals")
                  (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")))
              (V3Expr.sumRange "j" (V3Expr.u64Lit 0#64)
                (V3Expr.binOp V3BinOp.add (V3Expr.var "i") (V3Expr.u64Lit 1#64))
                (V3Expr.ite
                  (V3Expr.binOp V3BinOp.eq
                    (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "j")) "key")
                    (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key"))
                  (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "j")) "diff")
                  (V3Expr.u64Lit 0#64)))))
      , V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.var "buckets")
          (V3Expr.binOp V3BinOp.eq
            (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k"))
            (V3Expr.binOp V3BinOp.add
              (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
              (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
                (V3Expr.ite
                  (V3Expr.binOp V3BinOp.eq
                    (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                    (V3Expr.var "k"))
                  (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
                  (V3Expr.u64Lit 0#64))))) ]
    hypers := []
    productive := true }

private abbrev targetSpec : V3Spec := V3Spec.stream targetStream

private abbrev targetDeploy : DeployBudgetV3Spec :=
  { stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }
    maxEffects := 0
    streamWithinSteps := some { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }
    encodeStepBudget := none
    decodeStepBudget := none
    expectedStepsNum := none
    expectedStepsDen := none
    expectedStepBudget := none }

/-! ## 2. Pure Mathematical Model & Signed 64-bit Arithmetic -/

private def mkDeltaVal (p : U64 × Int) : V3Val :=
  V3Val.structVal "DeltaEntry" [("key", V3Val.u64 p.1), ("diff", V3Val.i64 p.2)]

private def mkTotalsVal (t0 t1 t2 t3 : Int) : V3Val :=
  V3Val.arr [V3Val.i64 t0, V3Val.i64 t1, V3Val.i64 t2, V3Val.i64 t3]

private def getBucket (t0 t1 t2 t3 : Int) (k : Nat) : Int :=
  match k with
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | _ => t3

private def deltaSum : List (U64 × Int) → U64 → Int
  | [], _ => 0
  | (ki, di) :: rest, k => (if ki = k then di else 0) + deltaSum rest k

private def prefixDeltaSum (ds : List (U64 × Int)) (k : U64) (m : Nat) : Int :=
  deltaSum (ds.take m) k

private def totalsAt (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (m : Nat) (k : Nat) : Int :=
  getBucket t0 t1 t2 t3 k + prefixDeltaSum ds (BitVec.ofNat 64 k) m

private def outEntryAt (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (i : Nat) (hi : i < ds.length) : U64 × Int :=
  let e := ds[i]'hi
  (e.1, totalsAt t0 t1 t2 t3 ds (i + 1) e.1.toNat)

private def outListOf (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) : List (U64 × Int) :=
  (List.finRange ds.length).map (fun i => outEntryAt t0 t1 t2 t3 ds i.val i.isLt)

private theorem deltaSum_append (l1 l2 : List (U64 × Int)) (k : U64) :
    deltaSum (l1 ++ l2) k = deltaSum l1 k + deltaSum l2 k := by
  induction l1 with
  | nil => simp [deltaSum]
  | cons p rest ih =>
    cases p with
    | mk ki di =>
      simp only [List.cons_append, deltaSum, ih]
      omega

private theorem prefixDeltaSum_zero (ds : List (U64 × Int)) (k : U64) :
    prefixDeltaSum ds k 0 = 0 := rfl

private theorem prefixDeltaSum_succ (ds : List (U64 × Int)) (k : U64) (i : Nat) (hi : i < ds.length) :
    prefixDeltaSum ds k (i + 1) =
      prefixDeltaSum ds k i + (if (ds[i]'hi).1 = k then (ds[i]'hi).2 else 0) := by
  unfold prefixDeltaSum
  rw [List.take_succ_eq_append_getElem hi, deltaSum_append]
  simp [deltaSum]

private theorem prefixDeltaSum_all (ds : List (U64 × Int)) (k : U64) :
    prefixDeltaSum ds k ds.length = deltaSum ds k := by
  unfold prefixDeltaSum
  rw [List.take_length]

private theorem prefixDeltaSum_bound (ds : List (U64 × Int)) (k : U64) (m : Nat)
    (hm : m ≤ ds.length)
    (hb : ∀ (i : Nat) (hi : i < ds.length), -1000000 ≤ (ds[i]'hi).2 ∧ (ds[i]'hi).2 ≤ 1000000) :
    -1000000 * (m : Int) ≤ prefixDeltaSum ds k m ∧ prefixDeltaSum ds k m ≤ 1000000 * (m : Int) := by
  induction m with
  | zero => simp [prefixDeltaSum_zero]
  | succ m ih =>
    have hlt : m < ds.length := by omega
    have hprev := ih (by omega)
    have hcur := hb m hlt
    rw [prefixDeltaSum_succ ds k m hlt]
    split <;> omega

private theorem totalsAt_zero (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (k : Nat) :
    totalsAt t0 t1 t2 t3 ds 0 k = getBucket t0 t1 t2 t3 k := by
  simp [totalsAt, prefixDeltaSum_zero]

private theorem totalsAt_step_same (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (i : Nat) (hi : i < ds.length) :
    let e := ds[i]'hi
    totalsAt t0 t1 t2 t3 ds (i + 1) e.1.toNat = totalsAt t0 t1 t2 t3 ds i e.1.toNat + e.2 := by
  dsimp only [totalsAt]
  rw [prefixDeltaSum_succ ds _ i hi]
  have hbv : BitVec.ofNat 64 (ds[i]'hi).1.toNat = (ds[i]'hi).1 := BitVec.eq_of_toNat_eq (by simp)
  rw [hbv]; simp only [↓reduceIte]; omega

private theorem totalsAt_step_ne (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (i : Nat) (hi : i < ds.length)
    (k : Nat) (hk : k < 4) (hne : k ≠ (ds[i]'hi).1.toNat) :
    totalsAt t0 t1 t2 t3 ds (i + 1) k = totalsAt t0 t1 t2 t3 ds i k := by
  dsimp only [totalsAt]
  rw [prefixDeltaSum_succ ds _ i hi]
  have hneBv : (ds[i]'hi).1 ≠ BitVec.ofNat 64 k := by
    intro heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hto
    have hmod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    omega
  simp only [hneBv, ↓reduceIte]
  omega

private theorem bv64_toInt_ofInt (x : Int) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 ^ 63 : Int)) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  dsimp only
  have hpow : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [hpow]
  split <;> omega

private theorem i64_toSignedInt_eq_toInt (w : Word) :
    I64.toSignedInt w = w.toInt := by
  unfold I64.toSignedInt BitVec.toInt
  split <;> rfl

private theorem i64_ofSignedInt_eq_ofInt (x : Int) :
    I64.ofSignedInt x = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  unfold I64.ofSignedInt
  rw [BitVec.toNat_ofInt]

private theorem i64_roundtrip (x : Int) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < (2 ^ 63 : Int)) :
    I64.toSignedInt (I64.ofSignedInt x) = x := by
  rw [i64_toSignedInt_eq_toInt, i64_ofSignedInt_eq_ofInt, bv64_toInt_ofInt x hlo hhi]

private theorem i64_ofSignedInt_add (a b : Int) :
    I64.ofSignedInt a + I64.ofSignedInt b = I64.ofSignedInt (a + b) := by
  rw [i64_ofSignedInt_eq_ofInt, i64_ofSignedInt_eq_ofInt, i64_ofSignedInt_eq_ofInt]
  exact (BitVec.ofInt_add (n := 64) a b).symm

private theorem int_natAbs_le_iff (x : Int) (B : Int) (hB : 0 ≤ B) :
    Int.ofNat x.natAbs ≤ B ↔ (-B ≤ x ∧ x ≤ B) := by
  cases x with
  | ofNat n => simp; omega
  | negSucc n =>
    have h1 : Int.ofNat (Int.negSucc n).natAbs = (n : Int) + 1 := by simp [Int.natAbs]
    have h2 : Int.negSucc n = -((n : Int) + 1) := by omega
    rw [h1, h2]; omega

/-! ## 3. Generic Memory Non-Aliasing & Flat RV64IM Step Combinators -/

private theorem writeDword_byte_ne (m : Word → BitVec 8) (base v addr : Word)
    (hne : ∀ k : Nat, k < 8 → addr ≠ base + BitVec.ofNat 64 k) :
    writeDword m base v addr = m addr := by
  unfold writeDword writeByte
  have h0 : addr ≠ base := by simpa [BitVec.add_zero] using hne 0 (by decide)
  have h1 := hne 1 (by decide)
  have h2 := hne 2 (by decide)
  have h3 := hne 3 (by decide)
  have h4 := hne 4 (by decide)
  have h5 := hne 5 (by decide)
  have h6 := hne 6 (by decide)
  have h7 := hne 7 (by decide)
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readDword_writeDword_disjoint (m : Word → BitVec 8) (a b v : Word)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (hdisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readDword (writeDword m b v) a = readDword m a := by
  have hbyte : ∀ k1 < 8, ∀ k2 < 8, a + BitVec.ofNat 64 k1 ≠ b + BitVec.ofNat 64 k2 := by
    intro k1 hk1 k2 hk2 heq
    have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hto
    have h1 : (a.toNat + k1 % 2 ^ 64) % 2 ^ 64 = a.toNat + k1 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (b.toNat + k2 % 2 ^ 64) % 2 ^ 64 = b.toNat + k2 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hwr : ∀ k < 8, writeDword m b v (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) :=
    fun k hk => writeDword_byte_ne m b v _ (fun k2 hk2 => hbyte k hk k2 hk2)
  unfold readDword
  have h0 := hwr 0 (by decide); simp only [BitVec.add_zero] at h0
  rw [h0, hwr 1 (by decide), hwr 2 (by decide), hwr 3 (by decide),
      hwr 4 (by decide), hwr 5 (by decide), hwr 6 (by decide), hwr 7 (by decide)]

private theorem out_addr_toNat (idx : Nat) (h : idx < 600) :
    (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat = 0x40004000 + 8 * idx := by
  have hO : OUT_BASE.toNat = 0x40004000 := by decide
  simp only [BitVec.toNat_add, hO, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem in_addr_toNat (idx : Nat) (h : idx < 600) :
    (IN_BASE + BitVec.ofNat 64 (8 * idx)).toNat = 0x40000000 + 8 * idx := by
  have hI : IN_BASE.toNat = 0x40000000 := by decide
  simp only [BitVec.toNat_add, hI, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem readDword_writeDword_out_ne (m : Word → BitVec 8) (i j : Nat)
    (hi : i < 600) (hj : j < 600) (hne : i ≠ j) (v : Word) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_writeDword_disjoint
  · rw [out_addr_toNat i hi]; omega
  · rw [out_addr_toNat j hj]; omega
  · rw [out_addr_toNat i hi, out_addr_toNat j hj]; omega

private theorem readDword_writeDword_in_out (m : Word → BitVec 8) (i j : Nat)
    (hi : i < 600) (hj : j < 600) (v : Word) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_writeDword_disjoint
  · rw [in_addr_toNat i hi]; omega
  · rw [out_addr_toNat j hj]; omega
  · rw [in_addr_toNat i hi, out_addr_toNat j hj]; omega

private theorem aligned_in_idx (idx : Nat) (h : idx < 600) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hto := in_addr_toNat idx h
  have hB : RAM_BASE.toNat = 0x40000000 := by decide
  have hE : RAM_END.toNat = 0x40010000 := by decide
  rw [hto, hB, hE]; omega

private theorem aligned_out_idx (idx : Nat) (h : idx < 600) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hto := out_addr_toNat idx h
  have hB : RAM_BASE.toNat = 0x40000000 := by decide
  have hE : RAM_END.toNat = 0x40010000 := by decide
  rw [hto, hB, hE]; omega

private theorem code_at (s : MachineState) (hcode : s.code = loadWords CODE_BASE candidateWords)
    (k : Nat) (hk : 4 * k < 2 ^ 64) (w : InstWord) (hw : candidateWords[k]? = some w) :
    s.code (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some w := by
  rw [hcode]
  have h := loadWords_at CODE_BASE candidateWords k hk
  rw [hw] at h
  exact h

private theorem pc_add4 (idx : Nat) :
    CODE_BASE + BitVec.ofNat 64 (4 * idx) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
      show 4 * idx + 4 = 4 * (idx + 1) by omega]

private theorem stepN_chain {n : Nat} {s s1 s2 : MachineState}
    (h1 : step s = some s1) (h2 : stepN n s1 = some s2) :
    stepN (n + 1) s = some s2 := by
  rw [stepN_cons n s s1 h1]; exact h2

private theorem exec_alu_step (s : MachineState) (idx : Nat) (rd : Reg) (v : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hstep : step s = some (((s.setReg rd v).setPC (s.pc + 4#64)).addCost { alu := 1 })) :
    ∃ s',
      step s = some s' ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.cost = s.cost.add { alu := 1 } ∧
      (∀ r, r ≠ .x0 → r ≠ rd → s'.getReg r = s.getReg r) ∧
      (rd ≠ .x0 → s'.getReg rd = v) := by
  refine ⟨_, hstep,
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by simp only [MachineState.setPC, MachineState.addCost, hpc]; exact pc_add4 idx,
    by by_cases h0 : rd = .x0 <;> (simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]; rfl),
    ?_, ?_⟩
  · intro r hr0 hne
    by_cases h0 : rd = .x0 <;>
      simp [h0, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hr0, hne]
  · intro hrd0
    simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hrd0]

private theorem exec_ld_step (s : MachineState) (idx : Nat) (rd rs1 : Reg) (imm : BitVec 12) (addr : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (haddr : s.getReg rs1 + BitVec.signExtend 64 imm = addr)
    (hval : isValidAlignedAddr addr 8 = true) :
    ∃ s',
      step s = some s' ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.cost = s.cost.add { mem := 1 } ∧
      (∀ r, r ≠ .x0 → r ≠ rd → s'.getReg r = s.getReg r) ∧
      (rd ≠ .x0 → s'.getReg rd = readDword s.mem addr) := by
  have hstep := step_LD s rd rs1 imm hc (by rwa [haddr])
  refine ⟨_, hstep,
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by by_cases h0 : rd = .x0 <;> simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost],
    by simp only [MachineState.setPC, MachineState.addCost, hpc]; exact pc_add4 idx,
    by by_cases h0 : rd = .x0 <;> (simp [h0, MachineState.setReg, MachineState.setPC, MachineState.addCost]; rfl),
    ?_, ?_⟩
  · intro r hr0 hne
    by_cases h0 : rd = .x0 <;>
      simp [h0, MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hr0, hne]
  · intro hrd0
    have hget : (((s.setReg rd (readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm))).setPC
        (s.pc + 4#64)).addCost { mem := 1 }).getReg rd =
        readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) := by
      simp [MachineState.getReg, MachineState.setReg, MachineState.setPC, MachineState.addCost, hrd0]
    rw [hget, haddr]

private theorem exec_sd_step (s : MachineState) (idx : Nat) (rs1 rs2 : Reg) (imm : BitVec 12) (addr : Word)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hc : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (haddr : s.getReg rs1 + BitVec.signExtend 64 imm = addr)
    (hval : isValidAlignedAddr addr 8 = true) :
    ∃ s',
      step s = some s' ∧
      s'.code = s.code ∧ s'.mem = writeDword s.mem addr (s.getReg rs2) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      s'.cost = s.cost.add { mem := 1 } ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hstep := step_SD s rs1 rs2 imm hc (by rwa [haddr])
  refine ⟨_, hstep, rfl, by rw [← haddr]; rfl,
    by simp only [MachineState.setPC, MachineState.addCost, hpc]; exact pc_add4 idx, rfl, fun _ => rfl⟩

/-! ## 4. RV64IM Setup, Loop Invariant, and Full Execution Proof -/

private structure LoopInv (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (i : Nat) (s : MachineState) : Prop where
  codeOk : s.code = loadWords CODE_BASE candidateWords
  x1Ok   : s.getReg .x1 = HALT_ADDR
  x16Ok  : s.getReg .x16 = OUT_BASE
  x6Ok   : s.getReg .x6 = BitVec.ofNat 64 (ds.length - i)
  x7Ok   : s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i))
  x28Ok  : s.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i))
  costOk : s.cost = { alu := 2 + 6 * i, mem := 10 + 6 * i, branch := i, mulDiv := 0 }
  inOk   : ∀ (j : Nat) (hj : j < ds.length),
             readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (5 + 2 * j))) = (ds[j]'hj).1 ∧
             readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (6 + 2 * j))) = I64.ofSignedInt (ds[j]'hj).2
  totOk  : ∀ k < 4,
             readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) =
               I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds i k)
  lenOk  : readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = BitVec.ofNat 64 ds.length
  outOk  : ∀ (j : Nat) (_hj : j < i) (hjl : j < ds.length),
             readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * j))) = (ds[j]'hjl).1 ∧
             readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (6 + 2 * j))) =
               I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hjl).1.toNat)

private theorem key_shl3 (k : U64) (hk : k.toNat < 4) :
    k <<< (3#6).toNat = BitVec.ofNat 64 (8 * k.toNat) := by
  have hcases : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by omega
  rcases hcases with h | h | h | h
  · have heq : k = 0#64 := BitVec.eq_of_toNat_eq h; subst heq; decide
  · have heq : k = 1#64 := BitVec.eq_of_toNat_eq h; subst heq; decide
  · have heq : k = 2#64 := BitVec.eq_of_toNat_eq h; subst heq; decide
  · have heq : k = 3#64 := BitVec.eq_of_toNat_eq h; subst heq; decide

private theorem exec_loop_iter (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hlen : ds.length ≤ 256)
    (hkeys : ∀ (j : Nat) (_hj : j < ds.length), (ds[j]'_hj).1.toNat < 4)
    (i : Nat) (hi : i < ds.length) (s : MachineState)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12))
    (hinv : LoopInv t0 t1 t2 t3 ds i s) :
    ∃ s',
      stepN 13 s = some s' ∧
      LoopInv t0 t1 t2 t3 ds (i + 1) s' ∧
      s'.pc = (if i + 1 < ds.length then CODE_BASE + BitVec.ofNat 64 (4 * 12)
               else CODE_BASE + BitVec.ofNat 64 (4 * 25)) := by
  let key := (ds[i]'hi).1
  let diff := (ds[i]'hi).2
  have hkLt : key.toNat < 4 := hkeys i hi
  have hinI := hinv.inOk i hi
  -- 12: LD x29, 0(x7)  -> key
  have ha12 : s.getReg .x7 + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i)) := by
    rw [hinv.x7Ok]
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
    rw [h0, BitVec.add_zero]
  obtain ⟨s1, hs1, hcd1, hm1, hp1, hco1, hr1, hr1d⟩ :=
    exec_ld_step s 12 .x29 .x7 0#12 (IN_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i))) hpc
      (by rw [hpc]; exact code_at s hinv.codeOk 12 (by decide) _ rfl) ha12 (aligned_in_idx _ (by omega))
  have hcode1 : s1.code = loadWords CODE_BASE candidateWords := hcd1.trans hinv.codeOk
  -- 13: LD x30, 8(x7)  -> I64.ofSignedInt diff
  have ha13 : s1.getReg .x7 + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * (6 + 2 * i)) := by
    rw [hr1 .x7 (by decide) (by decide), hinv.x7Ok, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]; omega
  obtain ⟨s2, hs2, hcd2, hm2, hp2, hco2, hr2, hr2d⟩ :=
    exec_ld_step s1 13 .x30 .x7 8#12 (IN_BASE + BitVec.ofNat 64 (8 * (6 + 2 * i))) hp1
      (by rw [hp1]; exact code_at s1 hcode1 13 (by decide) _ rfl) ha13 (aligned_in_idx _ (by omega))
  have hcode2 : s2.code = loadWords CODE_BASE candidateWords := hcd2.trans hcode1
  -- 14: SLLI x31, x29, 3 -> 8 * key.toNat
  have hc14 : s2.code s2.pc = some (encode (.SLLI .x31 .x29 3#6)) := by
    rw [hp2]; exact code_at s2 hcode2 14 (by decide) _ rfl
  obtain ⟨s3, hs3, hcd3, hm3, hp3, hco3, hr3, hr3d⟩ :=
    exec_alu_step s2 14 .x31 (s2.getReg .x29 <<< (3#6).toNat) hp2 (step_SLLI s2 .x31 .x29 3#6 hc14)
  have hcode3 : s3.code = loadWords CODE_BASE candidateWords := hcd3.trans hcode2
  have hx29_2 : s2.getReg .x29 = key := by rw [hr2 .x29 (by decide) (by decide), hr1d (by decide), hinI.1]
  have hx31_3 : s3.getReg .x31 = BitVec.ofNat 64 (8 * key.toNat) := by
    rw [hr3d (by decide), hx29_2]; exact key_shl3 key hkLt
  -- 15: ADD x31, x16, x31 -> OUT_BASE + 8 * key.toNat
  have hc15 : s3.code s3.pc = some (encode (.ADD .x31 .x16 .x31)) := by
    rw [hp3]; exact code_at s3 hcode3 15 (by decide) _ rfl
  obtain ⟨s4, hs4, hcd4, hm4, hp4, hco4, hr4, hr4d⟩ :=
    exec_alu_step s3 15 .x31 (s3.getReg .x16 + s3.getReg .x31) hp3 (step_ADD s3 .x31 .x16 .x31 hc15)
  have hcode4 : s4.code = loadWords CODE_BASE candidateWords := hcd4.trans hcode3
  have hx16_3 : s3.getReg .x16 = OUT_BASE := by
    rw [hr3 .x16 (by decide) (by decide), hr2 .x16 (by decide) (by decide), hr1 .x16 (by decide) (by decide), hinv.x16Ok]
  have hx31_4 : s4.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (8 * key.toNat) := by
    rw [hr4d (by decide), hx16_3, hx31_3]
  -- 16: LD x5, 0(x31) -> I64.ofSignedInt (totalsAt ... i key.toNat)
  have ha16 : s4.getReg .x31 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * key.toNat) := by
    rw [hx31_4]
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
    rw [h0, BitVec.add_zero]
  obtain ⟨s5, hs5, hcd5, hm5, hp5, hco5, hr5, hr5d⟩ :=
    exec_ld_step s4 16 .x5 .x31 0#12 (OUT_BASE + BitVec.ofNat 64 (8 * key.toNat)) hp4
      (by rw [hp4]; exact code_at s4 hcode4 16 (by decide) _ rfl) ha16 (aligned_out_idx _ (by omega))
  have hcode5 : s5.code = loadWords CODE_BASE candidateWords := hcd5.trans hcode4
  have hm4Eq : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  have hx5_5 : s5.getReg .x5 = I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds i key.toNat) := by
    rw [hr5d (by decide), hm4Eq, hinv.totOk key.toNat hkLt]
  have hx30_5 : s5.getReg .x30 = I64.ofSignedInt diff := by
    rw [hr5 .x30 (by decide) (by decide), hr4 .x30 (by decide) (by decide), hr3 .x30 (by decide) (by decide),
        hr2d (by decide), hm1, hinI.2]
  -- 17: ADD x5, x5, x30 -> I64.ofSignedInt (totalsAt ... (i+1) key.toNat)
  have hc17 : s5.code s5.pc = some (encode (.ADD .x5 .x5 .x30)) := by
    rw [hp5]; exact code_at s5 hcode5 17 (by decide) _ rfl
  obtain ⟨s6, hs6, hcd6, hm6, hp6, hco6, hr6, hr6d⟩ :=
    exec_alu_step s5 17 .x5 (s5.getReg .x5 + s5.getReg .x30) hp5 (step_ADD s5 .x5 .x5 .x30 hc17)
  have hcode6 : s6.code = loadWords CODE_BASE candidateWords := hcd6.trans hcode5
  have hx5_6 : s6.getReg .x5 = I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (i + 1) key.toNat) := by
    rw [hr6d (by decide), hx5_5, hx30_5, i64_ofSignedInt_add, ← totalsAt_step_same t0 t1 t2 t3 ds i hi]
  -- 18: SD x31, x5, 0  -> write updated bucket total
  have ha18 : s6.getReg .x31 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * key.toNat) := by
    rw [hr6 .x31 (by decide) (by decide), hr5 .x31 (by decide) (by decide), hx31_4]
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
    rw [h0, BitVec.add_zero]
  obtain ⟨s7, hs7, hcd7, hm7, hp7, hco7, hr7⟩ :=
    exec_sd_step s6 18 .x31 .x5 0#12 (OUT_BASE + BitVec.ofNat 64 (8 * key.toNat)) hp6
      (by rw [hp6]; exact code_at s6 hcode6 18 (by decide) _ rfl) ha18 (aligned_out_idx _ (by omega))
  have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hcd7.trans hcode6
  -- 19: SD x28, x29, 0 -> write out[i].key
  have hx28_7 : s7.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i)) := by
    rw [hr7, hr6 .x28 (by decide) (by decide), hr5 .x28 (by decide) (by decide), hr4 .x28 (by decide) (by decide),
        hr3 .x28 (by decide) (by decide), hr2 .x28 (by decide) (by decide), hr1 .x28 (by decide) (by decide), hinv.x28Ok]
  have ha19 : s7.getReg .x28 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i)) := by
    rw [hx28_7]
    have h0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
    rw [h0, BitVec.add_zero]
  obtain ⟨s8, hs8, hcd8, hm8, hp8, hco8, hr8⟩ :=
    exec_sd_step s7 19 .x28 .x29 0#12 (OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i))) hp7
      (by rw [hp7]; exact code_at s7 hcode7 19 (by decide) _ rfl) ha19 (aligned_out_idx _ (by omega))
  have hcode8 : s8.code = loadWords CODE_BASE candidateWords := hcd8.trans hcode7
  -- 20: SD x28, x5, 8  -> write out[i].diff
  have ha20 : s8.getReg .x28 + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * (6 + 2 * i)) := by
    rw [hr8, hx28_7, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq
    have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := by decide
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]; omega
  obtain ⟨s9, hs9, hcd9, hm9, hp9, hco9, hr9⟩ :=
    exec_sd_step s8 20 .x28 .x5 8#12 (OUT_BASE + BitVec.ofNat 64 (8 * (6 + 2 * i))) hp8
      (by rw [hp8]; exact code_at s8 hcode8 20 (by decide) _ rfl) ha20 (aligned_out_idx _ (by omega))
  have hcode9 : s9.code = loadWords CODE_BASE candidateWords := hcd9.trans hcode8
  -- 21: ADDI x7, x7, 16
  have hc21 : s9.code s9.pc = some (encode (.ADDI .x7 .x7 16#12)) := by
    rw [hp9]; exact code_at s9 hcode9 21 (by decide) _ rfl
  obtain ⟨s10, hs10, hcd10, hm10, hp10, hco10, hr10, hr10d⟩ :=
    exec_alu_step s9 21 .x7 (s9.getReg .x7 + BitVec.signExtend 64 16#12) hp9 (step_ADDI s9 .x7 .x7 16#12 hc21)
  have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hcd10.trans hcode9
  -- 22: ADDI x28, x28, 16
  have hc22 : s10.code s10.pc = some (encode (.ADDI .x28 .x28 16#12)) := by
    rw [hp10]; exact code_at s10 hcode10 22 (by decide) _ rfl
  obtain ⟨s11, hs11, hcd11, hm11, hp11, hco11, hr11, hr11d⟩ :=
    exec_alu_step s10 22 .x28 (s10.getReg .x28 + BitVec.signExtend 64 16#12) hp10 (step_ADDI s10 .x28 .x28 16#12 hc22)
  have hcode11 : s11.code = loadWords CODE_BASE candidateWords := hcd11.trans hcode10
  -- 23: ADDI x6, x6, -1 (4095#12)
  have hc23 : s11.code s11.pc = some (encode (.ADDI .x6 .x6 4095#12)) := by
    rw [hp11]; exact code_at s11 hcode11 23 (by decide) _ rfl
  obtain ⟨s12, hs12, hcd12, hm12, hp12, hco12, hr12, hr12d⟩ :=
    exec_alu_step s11 23 .x6 (s11.getReg .x6 + BitVec.signExtend 64 4095#12) hp11 (step_ADDI s11 .x6 .x6 4095#12 hc23)
  have hcode12 : s12.code = loadWords CODE_BASE candidateWords := hcd12.trans hcode11
  -- Track new x6, x7, x28, x1, x16
  have hx6_11 : s11.getReg .x6 = BitVec.ofNat 64 (ds.length - i) := by
    rw [hr11 .x6 (by decide) (by decide), hr10 .x6 (by decide) (by decide), hr9, hr8, hr7,
        hr6 .x6 (by decide) (by decide), hr5 .x6 (by decide) (by decide), hr4 .x6 (by decide) (by decide),
        hr3 .x6 (by decide) (by decide), hr2 .x6 (by decide) (by decide), hr1 .x6 (by decide) (by decide), hinv.x6Ok]
  have hx6_12 : s12.getReg .x6 = BitVec.ofNat 64 (ds.length - (i + 1)) := by
    have hdec1 : BitVec.signExtend 64 4095#12 = -1#64 := by decide
    rw [hr12d (by decide), hx6_11, hdec1,
        show ds.length - i = (ds.length - (i + 1)) + 1 by omega,
        BitVec.ofNat_add, BitVec.add_assoc]
    simp
  -- 24: BNE x6, x0, 8144#13 (-48 -> idx 12)
  have hc24 : s12.code s12.pc = some (encode (.BNE .x6 .x0 8144#13)) := by
    rw [hp12]; exact code_at s12 hcode12 24 (by decide) _ rfl
  have ht24 : s12.pc + BitVec.signExtend 64 8144#13 = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by
    rw [hp12]; decide
  have hfall24 : s12.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * 25) := by
    rw [hp12]; decide
  have hstep13 : ∃ s13,
      step s12 = some s13 ∧
      s13.code = s12.code ∧ s13.mem = s12.mem ∧
      s13.cost = s12.cost.add { branch := 1 } ∧
      (∀ r, s13.getReg r = s12.getReg r) ∧
      s13.pc = (if i + 1 < ds.length then CODE_BASE + BitVec.ofNat 64 (4 * 12)
                else CODE_BASE + BitVec.ofNat 64 (4 * 25)) := by
    by_cases hmore : i + 1 < ds.length
    · have hne : s12.getReg .x6 ≠ s12.getReg .x0 := by
        rw [hx6_12]; intro h
        have hto := congrArg BitVec.toNat h
        have hx0v : (s12.getReg .x0).toNat = 0 := rfl
        simp only [BitVec.toNat_ofNat, hx0v] at hto
        have hlt64 : ds.length - (i + 1) < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt64] at hto; omega
      have hbne : (s12.getReg .x6 != s12.getReg .x0) = true := bne_iff_ne.mpr hne
      have hs := step_BNE s12 .x6 .x0 8144#13 hc24 (by decide) (fun _ => by rw [ht24]; decide)
      rw [hbne, ht24] at hs
      exact ⟨_, hs, rfl, rfl, rfl, fun _ => rfl, by simp [hmore]⟩
    · have heq0 : ds.length - (i + 1) = 0 := by omega
      have hbne : (s12.getReg .x6 != s12.getReg .x0) = false := by
        rw [hx6_12, heq0]; rfl
      have hs := step_BNE s12 .x6 .x0 8144#13 hc24 (by decide)
        (fun htr => by rw [hbne] at htr; exact Bool.noConfusion htr)
      rw [hbne, hfall24] at hs
      exact ⟨_, hs, rfl, rfl, rfl, fun _ => rfl, by simp [hmore]⟩
  obtain ⟨s13, hs13, hcd13, hm13, hco13, hr13, hp13⟩ := hstep13
  -- Final memory equation
  have hx29_7 : s7.getReg .x29 = key := by
    rw [hr7, hr6 .x29 (by decide) (by decide), hr5 .x29 (by decide) (by decide),
        hr4 .x29 (by decide) (by decide), hr3 .x29 (by decide) (by decide), hx29_2]
  have hx5_8 : s8.getReg .x5 = I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (i + 1) key.toNat) := by
    rw [hr8, hr7, hx5_6]
  have hmFinal : s13.mem =
      writeDword (writeDword (writeDword s.mem
        (OUT_BASE + BitVec.ofNat 64 (8 * key.toNat)) (I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (i + 1) key.toNat)))
        (OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * i))) key)
        (OUT_BASE + BitVec.ofNat 64 (8 * (6 + 2 * i))) (I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (i + 1) key.toNat)) := by
    rw [hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4Eq, hx5_6, hx29_7, hx5_8]
  refine ⟨s13, ?_, ?_, hp13⟩
  · exact stepN_chain hs1 (stepN_chain hs2 (stepN_chain hs3 (stepN_chain hs4 (stepN_chain hs5
      (stepN_chain hs6 (stepN_chain hs7 (stepN_chain hs8 (stepN_chain hs9 (stepN_chain hs10
        (stepN_chain hs11 (stepN_chain hs12 (stepN_chain hs13 rfl))))))))))))
  · refine ⟨by rw [hcd13, hcd12, hcode11], ?_, ?_, by rw [hr13, hx6_12], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr13, hr12 .x1 (by decide) (by decide), hr11 .x1 (by decide) (by decide), hr10 .x1 (by decide) (by decide),
          hr9, hr8, hr7, hr6 .x1 (by decide) (by decide), hr5 .x1 (by decide) (by decide), hr4 .x1 (by decide) (by decide),
          hr3 .x1 (by decide) (by decide), hr2 .x1 (by decide) (by decide), hr1 .x1 (by decide) (by decide), hinv.x1Ok]
    · rw [hr13, hr12 .x16 (by decide) (by decide), hr11 .x16 (by decide) (by decide), hr10 .x16 (by decide) (by decide),
          hr9, hr8, hr7, hr6 .x16 (by decide) (by decide), hr5 .x16 (by decide) (by decide), hr4 .x16 (by decide) (by decide), hx16_3]
    · rw [hr13, hr12 .x7 (by decide) (by decide), hr11 .x7 (by decide) (by decide), hr10d (by decide),
          hr9, hr8, hr7, hr6 .x7 (by decide) (by decide), hr5 .x7 (by decide) (by decide), hr4 .x7 (by decide) (by decide),
          hr3 .x7 (by decide) (by decide), hr2 .x7 (by decide) (by decide), hr1 .x7 (by decide) (by decide), hinv.x7Ok,
          BitVec.add_assoc]
      apply congrArg (IN_BASE + ·); apply BitVec.eq_of_toNat_eq
      have h16 : (BitVec.signExtend 64 16#12).toNat = 16 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h16]; omega
    · rw [hr13, hr12 .x28 (by decide) (by decide), hr11d (by decide), hr10 .x28 (by decide) (by decide),
          hr9, hr8, hx28_7, BitVec.add_assoc]
      apply congrArg (OUT_BASE + ·); apply BitVec.eq_of_toNat_eq
      have h16 : (BitVec.signExtend 64 16#12).toNat = 16 := by decide
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h16]; omega
    · rw [hco13, hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1, hinv.costOk]
      simp only [CostVec.add]; congr 1 <;> omega
    · intro j hj
      have h5j : 5 + 2 * j < 600 := by omega
      have h6j : 6 + 2 * j < 600 := by omega
      have h5i : 5 + 2 * i < 600 := by omega
      have h6i : 6 + 2 * i < 600 := by omega
      have hk600 : key.toNat < 600 := by omega
      rw [hmFinal]
      refine ⟨?_, ?_⟩
      · rw [readDword_writeDword_in_out _ (5 + 2 * j) (6 + 2 * i) h5j h6i,
            readDword_writeDword_in_out _ (5 + 2 * j) (5 + 2 * i) h5j h5i,
            readDword_writeDword_in_out _ (5 + 2 * j) key.toNat h5j hk600]
        exact (hinv.inOk j hj).1
      · rw [readDword_writeDword_in_out _ (6 + 2 * j) (6 + 2 * i) h6j h6i,
            readDword_writeDword_in_out _ (6 + 2 * j) (5 + 2 * i) h6j h5i,
            readDword_writeDword_in_out _ (6 + 2 * j) key.toNat h6j hk600]
        exact (hinv.inOk j hj).2
    · intro k hk
      have hk600 : k < 600 := by omega
      have h6i : 6 + 2 * i < 600 := by omega
      have h5i : 5 + 2 * i < 600 := by omega
      have hkey600 : key.toNat < 600 := by omega
      have hne6 : k ≠ 6 + 2 * i := by omega
      have hne5 : k ≠ 5 + 2 * i := by omega
      rw [hmFinal,
          readDword_writeDword_out_ne _ k (6 + 2 * i) hk600 h6i hne6,
          readDword_writeDword_out_ne _ k (5 + 2 * i) hk600 h5i hne5]
      by_cases hkeq : k = key.toNat
      · subst hkeq; exact readDword_writeDword_same _ _ _
      · rw [readDword_writeDword_out_ne _ k key.toNat hk600 hkey600 hkeq,
            hinv.totOk k hk, totalsAt_step_ne t0 t1 t2 t3 ds i hi k hk hkeq]
    · have h4_600 : 4 < 600 := by decide
      have h6i : 6 + 2 * i < 600 := by omega
      have h5i : 5 + 2 * i < 600 := by omega
      have hkey600 : key.toNat < 600 := by omega
      have hne6 : 4 ≠ 6 + 2 * i := by omega
      have hne5 : 4 ≠ 5 + 2 * i := by omega
      have hnek : 4 ≠ key.toNat := by omega
      rw [hmFinal,
          readDword_writeDword_out_ne _ 4 (6 + 2 * i) h4_600 h6i hne6,
          readDword_writeDword_out_ne _ 4 (5 + 2 * i) h4_600 h5i hne5,
          readDword_writeDword_out_ne _ 4 key.toNat h4_600 hkey600 hnek]
      exact hinv.lenOk
    · intro j hj hjl
      have h5j : 5 + 2 * j < 600 := by omega
      have h6j : 6 + 2 * j < 600 := by omega
      have h5i : 5 + 2 * i < 600 := by omega
      have h6i : 6 + 2 * i < 600 := by omega
      have hkey600 : key.toNat < 600 := by omega
      by_cases hjeq : j = i
      · subst hjeq
        have hne56 : 5 + 2 * j ≠ 6 + 2 * j := by omega
        refine ⟨?_, ?_⟩
        · rw [hmFinal, readDword_writeDword_out_ne _ (5 + 2 * j) (6 + 2 * j) h5j h6j hne56,
              readDword_writeDword_same]
        · rw [hmFinal, readDword_writeDword_same]
      · have hjlt : j < i := by omega
        have hne56i : 5 + 2 * j ≠ 6 + 2 * i := by omega
        have hne55i : 5 + 2 * j ≠ 5 + 2 * i := by omega
        have hne5k : 5 + 2 * j ≠ key.toNat := by omega
        have hne66i : 6 + 2 * j ≠ 6 + 2 * i := by omega
        have hne65i : 6 + 2 * j ≠ 5 + 2 * i := by omega
        have hne6k : 6 + 2 * j ≠ key.toNat := by omega
        refine ⟨?_, ?_⟩
        · rw [hmFinal,
              readDword_writeDword_out_ne _ (5 + 2 * j) (6 + 2 * i) h5j h6i hne56i,
              readDword_writeDword_out_ne _ (5 + 2 * j) (5 + 2 * i) h5j h5i hne55i,
              readDword_writeDword_out_ne _ (5 + 2 * j) key.toNat h5j hkey600 hne5k]
          exact (hinv.outOk j hjlt hjl).1
        · rw [hmFinal,
              readDword_writeDword_out_ne _ (6 + 2 * j) (6 + 2 * i) h6j h6i hne66i,
              readDword_writeDword_out_ne _ (6 + 2 * j) (5 + 2 * i) h6j h5i hne65i,
              readDword_writeDword_out_ne _ (6 + 2 * j) key.toNat h6j hkey600 hne6k]
          exact (hinv.outOk j hjlt hjl).2

private theorem exec_loop_all (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hlen : ds.length ≤ 256)
    (hkeys : ∀ (j : Nat) (hj : j < ds.length), (ds[j]'hj).1.toNat < 4)
    (rem : Nat) (hrem : 0 < rem) :
    ∀ (i : Nat) (s : MachineState),
      i + rem = ds.length →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) →
      LoopInv t0 t1 t2 t3 ds i s →
      ∃ s',
        stepN (13 * rem) s = some s' ∧
        LoopInv t0 t1 t2 t3 ds ds.length s' ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 25) := by
  induction rem with
  | zero => omega
  | succ r ih =>
    intro i s hsum hpc hinv
    have hi : i < ds.length := by omega
    obtain ⟨s1, hs1, hinv1, hp1⟩ := exec_loop_iter t0 t1 t2 t3 ds hlen hkeys i hi s hpc hinv
    cases r with
    | zero =>
      have hlenEq : i + 1 = ds.length := by omega
      have hnotLt : ¬ (i + 1 < ds.length) := by omega
      simp only [hnotLt, ↓reduceIte] at hp1
      rw [hlenEq] at hinv1
      exact ⟨s1, by simpa using hs1, hinv1, hp1⟩
    | succ r' =>
      have hlt : i + 1 < ds.length := by omega
      simp only [hlt, ↓reduceIte] at hp1
      obtain ⟨s2, hs2, hinv2, hp2⟩ := ih (by omega) (i + 1) s1 (by omega) hp1 hinv1
      refine ⟨s2, ?_, hinv2, hp2⟩
      rw [show 13 * (r' + 1 + 1) = 13 + 13 * (r' + 1) by omega, stepN_add, hs1]
      exact hs2

private def encodeDeltaWords : List (U64 × Int) → List Word
  | [] => []
  | (k, d) :: rest => k :: I64.ofSignedInt d :: encodeDeltaWords rest

private theorem encodeDeltaWords_length (ds : List (U64 × Int)) :
    (encodeDeltaWords ds).length = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons p rest ih => cases p; simp [encodeDeltaWords, ih]; omega

private theorem encodeDeltaWords_getElem (ds : List (U64 × Int)) (j : Nat) (hj : j < ds.length) :
    (encodeDeltaWords ds)[2 * j]'(by rw [encodeDeltaWords_length]; omega) = (ds[j]'hj).1 ∧
    (encodeDeltaWords ds)[2 * j + 1]'(by rw [encodeDeltaWords_length]; omega) = I64.ofSignedInt (ds[j]'hj).2 := by
  induction ds generalizing j with
  | nil => simp at hj
  | cons p rest ih =>
    cases p with
    | mk k d =>
      cases j with
      | zero => simp [encodeDeltaWords]
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        have hrec := ih j' hj'
        simpa [encodeDeltaWords, show 2 * (j' + 1) = 2 * j' + 2 by omega] using hrec

private theorem exec_full (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hmin : 1 ≤ ds.length) (hmax : ds.length ≤ 256)
    (hkeys : ∀ (j : Nat) (hj : j < ds.length), (ds[j]'hj).1.toNat < 4) :
    let inWords :=
      [I64.ofSignedInt t0, I64.ofSignedInt t1, I64.ofSignedInt t2, I64.ofSignedInt t3,
       BitVec.ofNat 64 ds.length] ++ encodeDeltaWords ds
    let s0 := { initMachineState candidateWords inWords 0#64 4#64 (BitVec.ofNat 64 (1 + 2 * ds.length)) 0#64 with ramEnd := 0x40030000#64 }
    ∃ sF,
      stepN (13 * ds.length + 13) s0 = some sF ∧
      sF.pc = HALT_ADDR ∧
      sF.cost = { alu := 6 * ds.length + 2, mem := 6 * ds.length + 10, branch := ds.length + 1, mulDiv := 0 } ∧
      (∀ k < 4, readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) =
        I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds ds.length k)) ∧
      readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = BitVec.ofNat 64 ds.length ∧
      (∀ (j : Nat) (hj : j < ds.length),
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * j))) = (ds[j]'hj).1 ∧
        readDword sF.mem (OUT_BASE + BitVec.ofNat 64 (8 * (6 + 2 * j))) =
          I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat)) := by
  intro inWords s0
  have hinLen : inWords.length = 5 + 2 * ds.length := by
    simp [inWords, encodeDeltaWords_length]; omega
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by
    change CODE_BASE = CODE_BASE + BitVec.ofNat 64 (4 * 0); decide
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE inWords := rfl
  have hrd_in : ∀ idx (hidx : idx < inWords.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * idx)) = inWords[idx]'hidx := fun idx hidx =>
    readDword_initMemWords IN_BASE inWords idx hidx (by omega)
  have hrd0 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 0)) = I64.ofSignedInt t0 := by
    simpa [inWords] using hrd_in 0 (by omega)
  have hrd1 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 1)) = I64.ofSignedInt t1 := by
    simpa [inWords] using hrd_in 1 (by omega)
  have hrd2 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 2)) = I64.ofSignedInt t2 := by
    simpa [inWords] using hrd_in 2 (by omega)
  have hrd3 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 3)) = I64.ofSignedInt t3 := by
    simpa [inWords] using hrd_in 3 (by omega)
  have hrd4 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 4)) = BitVec.ofNat 64 ds.length := by
    simpa [inWords] using hrd_in 4 (by omega)
  -- Setup 12 instructions: idx 0..11
  obtain ⟨s1, hs1, hcd1, hm1, hp1, hco1, hr1, hr1d⟩ :=
    exec_ld_step s0 0 .x5 .x10 0#12 (IN_BASE + BitVec.ofNat 64 (8 * 0)) hpc0
      (by rw [hpc0]; exact code_at s0 hcode0 0 (by decide) _ rfl) (by rw [hx10_0]; decide) (aligned_in_idx 0 (by omega))
  obtain ⟨s2, hs2, hcd2, hm2, hp2, hco2, hr2⟩ :=
    exec_sd_step s1 1 .x16 .x5 0#12 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) hp1
      (by rw [hp1]; exact code_at s1 (hcd1.trans hcode0) 1 (by decide) _ rfl)
      (by rw [hr1 .x16 (by decide) (by decide), hx16_0]; decide) (aligned_out_idx 0 (by omega))
  obtain ⟨s3, hs3, hcd3, hm3, hp3, hco3, hr3, hr3d⟩ :=
    exec_ld_step s2 2 .x5 .x10 8#12 (IN_BASE + BitVec.ofNat 64 (8 * 1)) hp2
      (by rw [hp2]; exact code_at s2 (hcd2.trans (hcd1.trans hcode0)) 2 (by decide) _ rfl)
      (by rw [hr2, hr1 .x10 (by decide) (by decide), hx10_0]; decide) (aligned_in_idx 1 (by omega))
  obtain ⟨s4, hs4, hcd4, hm4, hp4, hco4, hr4⟩ :=
    exec_sd_step s3 3 .x16 .x5 8#12 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) hp3
      (by rw [hp3]; exact code_at s3 (hcd3.trans (hcd2.trans (hcd1.trans hcode0))) 3 (by decide) _ rfl)
      (by rw [hr3 .x16 (by decide) (by decide), hr2, hr1 .x16 (by decide) (by decide), hx16_0]; decide) (aligned_out_idx 1 (by omega))
  obtain ⟨s5, hs5, hcd5, hm5, hp5, hco5, hr5, hr5d⟩ :=
    exec_ld_step s4 4 .x5 .x10 16#12 (IN_BASE + BitVec.ofNat 64 (8 * 2)) hp4
      (by rw [hp4]; exact code_at s4 (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0)))) 4 (by decide) _ rfl)
      (by rw [hr4, hr3 .x10 (by decide) (by decide), hr2, hr1 .x10 (by decide) (by decide), hx10_0]; decide) (aligned_in_idx 2 (by omega))
  obtain ⟨s6, hs6, hcd6, hm6, hp6, hco6, hr6⟩ :=
    exec_sd_step s5 5 .x16 .x5 16#12 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) hp5
      (by rw [hp5]; exact code_at s5 (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0))))) 5 (by decide) _ rfl)
      (by rw [hr5 .x16 (by decide) (by decide), hr4, hr3 .x16 (by decide) (by decide), hr2, hr1 .x16 (by decide) (by decide), hx16_0]; decide) (aligned_out_idx 2 (by omega))
  obtain ⟨s7, hs7, hcd7, hm7, hp7, hco7, hr7, hr7d⟩ :=
    exec_ld_step s6 6 .x5 .x10 24#12 (IN_BASE + BitVec.ofNat 64 (8 * 3)) hp6
      (by rw [hp6]; exact code_at s6 (hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0)))))) 6 (by decide) _ rfl)
      (by rw [hr6, hr5 .x10 (by decide) (by decide), hr4, hr3 .x10 (by decide) (by decide), hr2, hr1 .x10 (by decide) (by decide), hx10_0]; decide) (aligned_in_idx 3 (by omega))
  obtain ⟨s8, hs8, hcd8, hm8, hp8, hco8, hr8⟩ :=
    exec_sd_step s7 7 .x16 .x5 24#12 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) hp7
      (by rw [hp7]; exact code_at s7 (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0))))))) 7 (by decide) _ rfl)
      (by rw [hr7 .x16 (by decide) (by decide), hr6, hr5 .x16 (by decide) (by decide), hr4, hr3 .x16 (by decide) (by decide), hr2, hr1 .x16 (by decide) (by decide), hx16_0]; decide) (aligned_out_idx 3 (by omega))
  obtain ⟨s9, hs9, hcd9, hm9, hp9, hco9, hr9, hr9d⟩ :=
    exec_ld_step s8 8 .x6 .x10 32#12 (IN_BASE + BitVec.ofNat 64 (8 * 4)) hp8
      (by rw [hp8]; exact code_at s8 (hcd8.trans (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0)))))))) 8 (by decide) _ rfl)
      (by rw [hr8, hr7 .x10 (by decide) (by decide), hr6, hr5 .x10 (by decide) (by decide), hr4, hr3 .x10 (by decide) (by decide), hr2, hr1 .x10 (by decide) (by decide), hx10_0]; decide) (aligned_in_idx 4 (by omega))
  obtain ⟨s10, hs10, hcd10, hm10, hp10, hco10, hr10⟩ :=
    exec_sd_step s9 9 .x16 .x6 32#12 (OUT_BASE + BitVec.ofNat 64 (8 * 4)) hp9
      (by rw [hp9]; exact code_at s9 (hcd9.trans (hcd8.trans (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0))))))))) 9 (by decide) _ rfl)
      (by rw [hr9 .x16 (by decide) (by decide), hr8, hr7 .x16 (by decide) (by decide), hr6, hr5 .x16 (by decide) (by decide), hr4, hr3 .x16 (by decide) (by decide), hr2, hr1 .x16 (by decide) (by decide), hx16_0]; decide) (aligned_out_idx 4 (by omega))
  have hcode10 : s10.code = loadWords CODE_BASE candidateWords :=
    hcd10.trans (hcd9.trans (hcd8.trans (hcd7.trans (hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans (hcd1.trans hcode0)))))))))
  have hc10 : s10.code s10.pc = some (encode (.ADDI .x7 .x10 40#12)) := by
    rw [hp10]; exact code_at s10 hcode10 10 (by decide) _ rfl
  obtain ⟨s11, hs11, hcd11, hm11, hp11, hco11, hr11, hr11d⟩ :=
    exec_alu_step s10 10 .x7 (s10.getReg .x10 + BitVec.signExtend 64 40#12) hp10 (step_ADDI s10 .x7 .x10 40#12 hc10)
  have hcode11 : s11.code = loadWords CODE_BASE candidateWords := hcd11.trans hcode10
  have hc11 : s11.code s11.pc = some (encode (.ADDI .x28 .x16 40#12)) := by
    rw [hp11]; exact code_at s11 hcode11 11 (by decide) _ rfl
  obtain ⟨s12, hs12, hcd12, hm12, hp12, hco12, hr12, hr12d⟩ :=
    exec_alu_step s11 11 .x28 (s11.getReg .x16 + BitVec.signExtend 64 40#12) hp11 (step_ADDI s11 .x28 .x16 40#12 hc11)
  have hcode12 : s12.code = loadWords CODE_BASE candidateWords := hcd12.trans hcode11
  -- Track memory after setup (5 writes to OUT_BASE[0..4])
  have hv0 : s1.getReg .x5 = I64.ofSignedInt t0 := by rw [hr1d (by decide), hrd0]
  have hv1 : s3.getReg .x5 = I64.ofSignedInt t1 := by
    rw [hr3d (by decide), hm2, hm1, readDword_writeDword_in_out _ 1 0 (by omega) (by omega), hrd1]
  have hv2 : s5.getReg .x5 = I64.ofSignedInt t2 := by
    rw [hr5d (by decide), hm4, hm3, hm2, hm1,
        readDword_writeDword_in_out _ 2 1 (by omega) (by omega),
        readDword_writeDword_in_out _ 2 0 (by omega) (by omega), hrd2]
  have hv3 : s7.getReg .x5 = I64.ofSignedInt t3 := by
    rw [hr7d (by decide), hm6, hm5, hm4, hm3, hm2, hm1,
        readDword_writeDword_in_out _ 3 2 (by omega) (by omega),
        readDword_writeDword_in_out _ 3 1 (by omega) (by omega),
        readDword_writeDword_in_out _ 3 0 (by omega) (by omega), hrd3]
  have hv4 : s9.getReg .x6 = BitVec.ofNat 64 ds.length := by
    rw [hr9d (by decide), hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1,
        readDword_writeDword_in_out _ 4 3 (by omega) (by omega),
        readDword_writeDword_in_out _ 4 2 (by omega) (by omega),
        readDword_writeDword_in_out _ 4 1 (by omega) (by omega),
        readDword_writeDword_in_out _ 4 0 (by omega) (by omega), hrd4]
  have hm12Eq : s12.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword s0.mem
        (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (I64.ofSignedInt t0))
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (I64.ofSignedInt t1))
        (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (I64.ofSignedInt t2))
        (OUT_BASE + BitVec.ofNat 64 (8 * 3)) (I64.ofSignedInt t3))
        (OUT_BASE + BitVec.ofNat 64 (8 * 4)) (BitVec.ofNat 64 ds.length) := by
    rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hv0, hv1, hv2, hv3, hv4]
  have hinv0 : LoopInv t0 t1 t2 t3 ds 0 s12 := by
    refine ⟨hcode12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj _ => by omega⟩
    · rw [hr12 .x1 (by decide) (by decide), hr11 .x1 (by decide) (by decide), hr10, hr9 .x1 (by decide) (by decide),
          hr8, hr7 .x1 (by decide) (by decide), hr6, hr5 .x1 (by decide) (by decide), hr4,
          hr3 .x1 (by decide) (by decide), hr2, hr1 .x1 (by decide) (by decide), hx1_0]
    · rw [hr12 .x16 (by decide) (by decide), hr11 .x16 (by decide) (by decide), hr10, hr9 .x16 (by decide) (by decide),
          hr8, hr7 .x16 (by decide) (by decide), hr6, hr5 .x16 (by decide) (by decide), hr4,
          hr3 .x16 (by decide) (by decide), hr2, hr1 .x16 (by decide) (by decide), hx16_0]
    · rw [hr12 .x6 (by decide) (by decide), hr11 .x6 (by decide) (by decide), hr10, hv4, Nat.sub_zero]
    · rw [hr12 .x7 (by decide) (by decide), hr11d (by decide), hr10, hr9 .x10 (by decide) (by decide),
          hr8, hr7 .x10 (by decide) (by decide), hr6, hr5 .x10 (by decide) (by decide), hr4,
          hr3 .x10 (by decide) (by decide), hr2, hr1 .x10 (by decide) (by decide), hx10_0]
      have h40 : BitVec.signExtend 64 40#12 = BitVec.ofNat 64 (8 * (5 + 2 * 0)) := by decide
      rw [h40]
    · rw [hr12d (by decide), hr11 .x16 (by decide) (by decide), hr10, hr9 .x16 (by decide) (by decide),
          hr8, hr7 .x16 (by decide) (by decide), hr6, hr5 .x16 (by decide) (by decide), hr4,
          hr3 .x16 (by decide) (by decide), hr2, hr1 .x16 (by decide) (by decide), hx16_0]
      have h40 : BitVec.signExtend 64 40#12 = BitVec.ofNat 64 (8 * (5 + 2 * 0)) := by decide
      rw [h40]
    · rw [hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; rfl
    · intro j hj
      have he := encodeDeltaWords_getElem ds j hj
      have hlen5 : ([I64.ofSignedInt t0, I64.ofSignedInt t1, I64.ofSignedInt t2, I64.ofSignedInt t3,
          BitVec.ofNat 64 ds.length] : List Word).length = 5 := rfl
      have h1 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (5 + 2 * j))) = (ds[j]'hj).1 := by
        have h := hrd_in (5 + 2 * j) (by omega)
        rw [h]; dsimp only [inWords]
        rw [List.getElem_append_right (by omega)]
        simpa [hlen5] using he.1
      have h2 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (6 + 2 * j))) = I64.ofSignedInt (ds[j]'hj).2 := by
        have h := hrd_in (6 + 2 * j) (by omega)
        rw [h]; dsimp only [inWords]
        rw [List.getElem_append_right (by omega)]
        have hsub : 6 + 2 * j - 5 = 2 * j + 1 := by omega
        simpa [hlen5, hsub] using he.2
      rw [hm12Eq]
      refine ⟨?_, ?_⟩
      · rw [readDword_writeDword_in_out _ _ 4 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 3 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 2 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 1 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 0 (by omega) (by omega), h1]
      · rw [readDword_writeDword_in_out _ _ 4 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 3 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 2 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 1 (by omega) (by omega),
            readDword_writeDword_in_out _ _ 0 (by omega) (by omega), h2]
    · intro k hk
      rw [hm12Eq, totalsAt_zero]
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · rw [readDword_writeDword_out_ne _ 0 4 (by omega) (by omega) (by omega),
            readDword_writeDword_out_ne _ 0 3 (by omega) (by omega) (by omega),
            readDword_writeDword_out_ne _ 0 2 (by omega) (by omega) (by omega),
            readDword_writeDword_out_ne _ 0 1 (by omega) (by omega) (by omega),
            readDword_writeDword_same]; rfl
      · rw [readDword_writeDword_out_ne _ 1 4 (by omega) (by omega) (by omega),
            readDword_writeDword_out_ne _ 1 3 (by omega) (by omega) (by omega),
            readDword_writeDword_out_ne _ 1 2 (by omega) (by omega) (by omega),
            readDword_writeDword_same]; rfl
      · rw [readDword_writeDword_out_ne _ 2 4 (by omega) (by omega) (by omega),
            readDword_writeDword_out_ne _ 2 3 (by omega) (by omega) (by omega),
            readDword_writeDword_same]; rfl
      · rw [readDword_writeDword_out_ne _ 3 4 (by omega) (by omega) (by omega),
            readDword_writeDword_same]; rfl
    · rw [hm12Eq, readDword_writeDword_same]
  have hsetup : stepN 12 s0 = some s12 :=
    stepN_chain hs1 (stepN_chain hs2 (stepN_chain hs3 (stepN_chain hs4 (stepN_chain hs5 (stepN_chain hs6
      (stepN_chain hs7 (stepN_chain hs8 (stepN_chain hs9 (stepN_chain hs10 (stepN_chain hs11 (stepN_chain hs12 rfl)))))))))))
  -- Run n loop iterations
  obtain ⟨sLoop, hloop, hinvEnd, hpLoop⟩ :=
    exec_loop_all t0 t1 t2 t3 ds hmax hkeys ds.length (by omega) 0 s12 (by omega) hp12 hinv0
  -- 25: JALR x0, x1, 0 -> HALT_ADDR
  have hc25 : sLoop.code sLoop.pc = some (encode (.JALR .x0 .x1 0#12)) := by
    rw [hpLoop]; exact code_at sLoop hinvEnd.codeOk 25 (by decide) _ rfl
  have hret : (sLoop.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
    rw [hinvEnd.x1Ok]; decide
  have hsRet := step_JALR sLoop .x0 .x1 0#12 hc25 (by rw [hret]; decide)
  rw [hret] at hsRet
  let sF := ((sLoop.setReg .x0 (sLoop.pc + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }
  refine ⟨sF, ?_, rfl, ?_, hinvEnd.totOk, hinvEnd.lenOk, fun j hj => hinvEnd.outOk j hj hj⟩
  · rw [show 13 * ds.length + 13 = 12 + (13 * ds.length + 1) by omega, stepN_add, hsetup]
    dsimp only [Option.bind]
    rw [stepN_add, hloop]
    dsimp only [Option.bind]
    exact stepN_chain hsRet rfl
  · dsimp only [sF]
    rw [MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, hinvEnd.costOk]
    change CostVec.add { alu := 2 + 6 * ds.length, mem := 10 + 6 * ds.length, branch := ds.length, mulDiv := 0 }
      { branch := 1 } = _
    unfold CostVec.add; dsimp only; congr 1 <;> omega

/-! ## 5. Evaluator Helpers (`abs`, `forallRange`, `sumRange`) & ABI Encoding/Decoding -/

private theorem eval_call_abs_i64 (fuel : Nat) (env : V3Env) (hdefs : env.defs = [])
    (e : V3Expr) (n : Int) (hv : evalV3Expr (fuel + 1) env e = V3Val.i64 n) :
    evalV3Expr (fuel + 2) env (V3Expr.call "abs" [e]) = V3Val.i64 (Int.ofNat n.natAbs) := by
  simp [evalV3Expr, hdefs]
  have h1 : ∀ (M : (V3Expr → Option V3Val) → List V3Expr → Option (List V3Val)),
      M (fun x => match evalV3Expr (fuel + 1) env x with | .err => none | w => some w) [e] = some [V3Val.i64 n] →
      (match M (fun x => match evalV3Expr (fuel + 1) env x with | .err => none | w => some w) [e] with
       | none => V3Val.err
       | some argVals => (evalV3Builtin env "abs" argVals).getD V3Val.err) =
        V3Val.i64 (Int.ofNat n.natAbs) := by
    intro M hM; rw [hM]; rfl
  apply h1
  conv => lhs; whnf
  dsimp only
  rw [hv]
  rfl

private theorem forallRange_intro (F : (Nat → V3Val) → Nat → Nat → V3Val)
    (h0 : ∀ f cur, F f 0 cur = V3Val.bool true)
    (hs : ∀ f k cur, F f (k + 1) cur = match f cur with
      | V3Val.bool true => F f k (cur + 1) | V3Val.bool false => V3Val.bool false | _ => V3Val.err)
    (f : Nat → V3Val) (cnt cur : Nat)
    (hall : ∀ j, j < cnt → f (cur + j) = V3Val.bool true) :
    F f cnt cur = V3Val.bool true := by
  induction cnt generalizing cur with
  | zero => exact h0 f cur
  | succ k ih =>
    rw [hs]
    have hcur : f cur = V3Val.bool true := by simpa using hall 0 (by omega)
    rw [hcur]
    exact ih (cur + 1) (fun j hj => by rw [show cur + 1 + j = cur + (j + 1) by omega]; exact hall (j + 1) (by omega))

private theorem forallRange_elim (F : (Nat → V3Val) → Nat → Nat → V3Val)
    (hs : ∀ f k cur, F f (k + 1) cur = match f cur with
      | V3Val.bool true => F f k (cur + 1) | V3Val.bool false => V3Val.bool false | _ => V3Val.err)
    (f : Nat → V3Val) (cnt cur : Nat) (htrue : F f cnt cur = V3Val.bool true) :
    ∀ j, j < cnt → f (cur + j) = V3Val.bool true := by
  induction cnt generalizing cur with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [hs] at htrue
    cases hfc : f cur with
    | bool b =>
      cases b
      · rw [hfc] at htrue; cases htrue
      · rw [hfc] at htrue
        intro j hj
        cases j with
        | zero => simpa using hfc
        | succ j' =>
          rw [show cur + (j' + 1) = (cur + 1) + j' by omega]
          exact ih (cur + 1) htrue j' (by omega)
    | _ => rw [hfc] at htrue; cases htrue

private theorem forallRange_ho_isBool
    (F : (Nat → V3Val) → Nat → Nat → V3Val)
    (h0 : ∀ f cur, F f 0 cur = V3Val.bool true)
    (hs : ∀ f k cur, F f (k + 1) cur = match f cur with
      | V3Val.bool true => F f k (cur + 1)
      | V3Val.bool false => V3Val.bool false
      | _ => V3Val.err)
    (f : Nat → V3Val) (cnt cur : Nat)
    (hf : ∀ d, d < cnt → ∃ b : Bool, f (cur + d) = V3Val.bool b) :
    ∃ b : Bool, F f cnt cur = V3Val.bool b := by
  induction cnt generalizing cur with
  | zero => exact ⟨true, h0 f cur⟩
  | succ k ih =>
    rw [hs]
    obtain ⟨b0, hb0⟩ := hf 0 (by omega)
    simp only [Nat.add_zero] at hb0
    rw [hb0]
    cases b0 with
    | false => exact ⟨false, rfl⟩
    | true =>
      exact ih (cur + 1) (fun d hd => by
        rw [show cur + 1 + d = cur + (d + 1) by omega]; exact hf (d + 1) (by omega))

private def isSumVal (v : V3Val) (s : Int) : Prop :=
  v = V3Val.i64 s ∨ (s = 0 ∧ v = V3Val.u64 0#64)

private theorem isSumVal_add_term (acc v : V3Val) (s : Int) (cond : Bool) (d : Int)
    (hacc : isSumVal acc s)
    (hv : v = if cond then V3Val.i64 d else V3Val.u64 0#64) :
    isSumVal (v3EvalArithBit V3BinOp.add acc v) (s + if cond then d else 0) := by
  rcases hacc with rfl | ⟨rfl, rfl⟩
  · cases cond
    · rw [hv]; simp [v3EvalArithBit, isSumVal]
    · rw [hv]; simp [v3EvalArithBit, isSumVal]
  · cases cond
    · rw [hv]; apply Or.inr; exact ⟨rfl, rfl⟩
    · rw [hv]; apply Or.inl; simp [v3EvalArithBit]

private theorem isSumVal_add_old (oldT : Int) (v : V3Val) (s : Int) (h : isSumVal v s) :
    v3EvalArithBit V3BinOp.add (V3Val.i64 oldT) v = V3Val.i64 (oldT + s) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · simp [v3EvalArithBit]

private theorem sumRange_prefix_lemma
    (S : (Nat → V3Val) → Nat → Nat → Option V3Val → V3Val)
    (h0n : ∀ f cur, S f 0 cur none = V3Val.u64 0#64)
    (h0s : ∀ f cur a, S f 0 cur (some a) = a)
    (hs : ∀ f k cur accO, S f (k + 1) cur accO = match f cur with
      | V3Val.err => V3Val.err
      | v =>
        let vNorm := match v with | V3Val.u8 b => if b < 256 then V3Val.u64 (BitVec.ofNat 64 b) else V3Val.err | _ => v
        match accO with
        | none => S f k (cur + 1) (some vNorm)
        | some acc => match v3EvalArithBit V3BinOp.add acc vNorm with | V3Val.err => V3Val.err | nxt => S f k (cur + 1) (some nxt))
    (ds : List (U64 × Int)) (targetKey : U64) (f : Nat → V3Val)
    (hf : ∀ j (hj : j < ds.length),
      f j = if decide ((ds[j]'hj).1 = targetKey) then V3Val.i64 (ds[j]'hj).2 else V3Val.u64 0#64) :
    ∀ (cnt cur : Nat), cur + cnt ≤ ds.length →
      ∀ (accO : Option V3Val) (accS : Int),
        (match accO with | none => accS = 0 | some a => isSumVal a accS) →
        isSumVal (S f cnt cur accO)
          (accS + (prefixDeltaSum ds targetKey (cur + cnt) - prefixDeltaSum ds targetKey cur)) := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur _ accO accS hacc
    simp only [Nat.add_zero, Int.sub_self, Int.add_zero]
    cases accO with
    | none => rw [h0n]; exact Or.inr ⟨hacc, rfl⟩
    | some a => rw [h0s]; exact hacc
  | succ k ih =>
    intro cur hle accO accS hacc
    have hcurLt : cur < ds.length := by omega
    rw [hs, hf cur hcurLt]
    have hstep := prefixDeltaSum_succ ds targetKey cur hcurLt
    cases hcond : decide ((ds[cur]'hcurLt).1 = targetKey)
    · -- key != targetKey -> term = u64 0#64
      have hne : (ds[cur]'hcurLt).1 ≠ targetKey := of_decide_eq_false hcond
      have hstep' : prefixDeltaSum ds targetKey (cur + 1) = prefixDeltaSum ds targetKey cur := by
        rw [hstep]; simp [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases accO with
      | none =>
        have hrec := ih (cur + 1) (by omega) (some (V3Val.u64 0#64)) 0 (Or.inr ⟨rfl, rfl⟩)
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            0 + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']; omega
        rw [harith]; exact hrec
      | some a =>
        have hnxt := isSumVal_add_term a (V3Val.u64 0#64) accS false 0 hacc rfl
        have hnotErr : v3EvalArithBit V3BinOp.add a (V3Val.u64 0#64) ≠ V3Val.err := by
          rcases hnxt with h | ⟨_, h⟩ <;> (rw [h]; intro he; cases he)
        have hrec := ih (cur + 1) (by omega) (some (v3EvalArithBit V3BinOp.add a (V3Val.u64 0#64))) accS (by simpa using hnxt)
        have hmatch : (match v3EvalArithBit V3BinOp.add a (V3Val.u64 0#64) with
            | V3Val.err => V3Val.err
            | nxt => S f k (cur + 1) (some nxt)) =
            S f k (cur + 1) (some (v3EvalArithBit V3BinOp.add a (V3Val.u64 0#64))) := by
          cases hval : v3EvalArithBit V3BinOp.add a (V3Val.u64 0#64) with
          | err => exact absurd hval hnotErr
          | _ => rfl
        dsimp only; rw [hmatch]
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            accS + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']
        rw [harith]; exact hrec
    · -- key == targetKey -> term = i64 diff
      have heq : (ds[cur]'hcurLt).1 = targetKey := of_decide_eq_true hcond
      have hstep' : prefixDeltaSum ds targetKey (cur + 1) = prefixDeltaSum ds targetKey cur + (ds[cur]'hcurLt).2 := by
        rw [hstep]; simp [heq]
      simp only [↓reduceIte]
      cases accO with
      | none =>
        have hrec := ih (cur + 1) (by omega) (some (V3Val.i64 (ds[cur]'hcurLt).2)) (ds[cur]'hcurLt).2 (Or.inl rfl)
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            (ds[cur]'hcurLt).2 + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']; omega
        rw [harith]; exact hrec
      | some a =>
        have hnxt := isSumVal_add_term a (V3Val.i64 (ds[cur]'hcurLt).2) accS true (ds[cur]'hcurLt).2 hacc rfl
        have hnotErr : v3EvalArithBit V3BinOp.add a (V3Val.i64 (ds[cur]'hcurLt).2) ≠ V3Val.err := by
          rcases hnxt with h | ⟨_, h⟩ <;> (rw [h]; intro he; cases he)
        have hrec := ih (cur + 1) (by omega) (some (v3EvalArithBit V3BinOp.add a (V3Val.i64 (ds[cur]'hcurLt).2)))
          (accS + (ds[cur]'hcurLt).2) (by simpa using hnxt)
        have hmatch : (match v3EvalArithBit V3BinOp.add a (V3Val.i64 (ds[cur]'hcurLt).2) with
            | V3Val.err => V3Val.err
            | nxt => S f k (cur + 1) (some nxt)) =
            S f k (cur + 1) (some (v3EvalArithBit V3BinOp.add a (V3Val.i64 (ds[cur]'hcurLt).2))) := by
          cases hval : v3EvalArithBit V3BinOp.add a (V3Val.i64 (ds[cur]'hcurLt).2) with
          | err => exact absurd hval hnotErr
          | _ => rfl
        dsimp only; rw [hmatch]
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            (accS + (ds[cur]'hcurLt).2) + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']; omega
        rw [harith]; exact hrec

private theorem eval_sumRange_delta (fuel : Nat) (env : V3Env)
    (ds : List (U64 × Int)) (hdsLen : ds.length ≤ 256) (varName : String) (hiExpr keyExpr : V3Expr)
    (m : Nat) (hm : m ≤ ds.length) (targetKey : U64)
    (hneVar : varName ≠ "delta")
    (hdelta : env.lookup "delta" = some (V3Val.arr (ds.map mkDeltaVal)))
    (hhi : evalV3Expr (fuel + 5) env hiExpr = V3Val.u64 (BitVec.ofNat 64 m))
    (hkey : ∀ j : Nat, evalV3Expr (fuel + 3) (env.bind varName (V3Val.u64 (BitVec.ofNat 64 j))) keyExpr = V3Val.u64 targetKey) :
    isSumVal
      (evalV3Expr (fuel + 6) env
        (V3Expr.sumRange varName (V3Expr.u64Lit 0#64) hiExpr
          (V3Expr.ite
            (V3Expr.binOp V3BinOp.eq
              (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "key")
              keyExpr)
            (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "diff")
            (V3Expr.u64Lit 0#64))))
      (prefixDeltaSum ds targetKey m) := by
  have hm64 : m < 2 ^ 64 := by omega
  have hlo : evalV3Expr (fuel + 5) env (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
  have hhiNat : (BitVec.ofNat 64 m).toNat = m := Nat.mod_eq_of_lt hm64
  have hstep : ∀ j (hj : j < ds.length),
      evalV3Expr (fuel + 5) (env.bind varName (V3Val.u64 (BitVec.ofNat 64 j)))
        (V3Expr.ite
          (V3Expr.binOp V3BinOp.eq
            (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "key")
            keyExpr)
          (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "diff")
          (V3Expr.u64Lit 0#64)) =
      if decide ((ds[j]'hj).1 = targetKey) then V3Val.i64 (ds[j]'hj).2 else V3Val.u64 0#64 := by
    intro j hj
    let envJ : V3Env := env.bind varName (V3Val.u64 (BitVec.ofNat 64 j))
    have hluV : envJ.lookup varName = some (V3Val.u64 (BitVec.ofNat 64 j)) := by
      simp [envJ, V3Env.bind, V3Env.lookup, lookupStr]
    have hluD : envJ.lookup "delta" = some (V3Val.arr (ds.map mkDeltaVal)) := by
      have hneB : (varName == "delta") = false := beq_false_of_ne hneVar
      unfold envJ V3Env.bind V3Env.lookup
      simp only [lookupStr, List.find?_cons, hneB]
      exact hdelta
    have hj64 : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    have hget : (ds.map mkDeltaVal)[j]? = some (mkDeltaVal (ds[j]'hj)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hidx : ∀ k, evalV3Expr (k + 2) envJ (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) =
        mkDeltaVal (ds[j]'hj) := by
      intro k
      have hdE : evalV3Expr (k + 1) envJ (V3Expr.var "delta") = V3Val.arr (ds.map mkDeltaVal) := by
        simp [evalV3Expr, hluD]
      have hvE : evalV3Expr (k + 1) envJ (V3Expr.var varName) = V3Val.u64 (BitVec.ofNat 64 j) := by
        simp [evalV3Expr, hluV]
      unfold evalV3Expr
      rw [hdE, hvE]
      simp only [v3ValToNat?, hj64, hget]
    have hfldK : evalV3Expr (fuel + 3) envJ
        (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "key") =
        V3Val.u64 (ds[j]'hj).1 := by
      change (match evalV3Expr (fuel + 2) envJ _ with | V3Val.structVal _ fs => (lookupStr fs "key").getD V3Val.err | _ => V3Val.err) = _
      rw [hidx fuel]; rfl
    have hfldD : evalV3Expr (fuel + 4) envJ
        (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "diff") =
        V3Val.i64 (ds[j]'hj).2 := by
      change (match evalV3Expr (fuel + 3) envJ _ with | V3Val.structVal _ fs => (lookupStr fs "diff").getD V3Val.err | _ => V3Val.err) = _
      rw [hidx (fuel + 1)]; rfl
    have hcond : evalV3Expr (fuel + 4) envJ
        (V3Expr.binOp V3BinOp.eq
          (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var varName)) "key")
          keyExpr) =
        V3Val.bool (decide ((ds[j]'hj).1 = targetKey)) := by
      change (match v3ValEqAux 32 (evalV3Expr (fuel + 3) envJ _) (evalV3Expr (fuel + 3) envJ _) with
        | some b => V3Val.bool b | none => V3Val.err) = _
      rw [hfldK, hkey j]
      simp only [v3ValEqAux]
      by_cases h : (ds[j]'hj).1 = targetKey <;> simp [h]
    change (match evalV3Expr (fuel + 4) envJ _ with
      | V3Val.bool true => evalV3Expr (fuel + 4) envJ _
      | V3Val.bool false => evalV3Expr (fuel + 4) envJ _
      | _ => V3Val.err) = _
    rw [hcond]
    cases decide ((ds[j]'hj).1 = targetKey)
    · rfl
    · exact hfldD
  unfold evalV3Expr
  simp only [hlo, hhi, v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hhiNat, Nat.sub_zero]
  have hgoal : 0 + (prefixDeltaSum ds targetKey (0 + m) - prefixDeltaSum ds targetKey 0) =
      prefixDeltaSum ds targetKey m := by
    rw [Nat.zero_add, prefixDeltaSum_zero]; omega
  rw [← hgoal]
  exact sumRange_prefix_lemma _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    ds targetKey _ hstep m 0 (by omega) none 0 rfl

/-! ## 6. Domain Extraction, Encoding, Decoding, and Stream Transition Proofs -/

private theorem inI64RangeBool_of_bounds (n : Int) (hlo : -(2 ^ 63 : Int) ≤ n) (hhi : n < (2 ^ 63 : Int)) :
    inI64RangeBool n = true :=
  (inI64RangeBool_eq_true_iff n).mpr ⟨hlo, hhi⟩

private theorem hasTypeBool_i64_31_extract (v : V3Val)
    (h : V3Val.hasTypeBool [deltaStruct] [] 31 v V3Type.i64 = true) :
    ∃ n : Int, v = V3Val.i64 n := by
  cases v with
  | i64 n => exact ⟨n, rfl⟩
  | _ => cases h

private theorem hasTypeBool_u64_30_extract (v : V3Val)
    (h : V3Val.hasTypeBool [deltaStruct] [] 30 v V3Type.u64 = true) :
    ∃ k : U64, v = V3Val.u64 k := by
  cases v with
  | u64 k => exact ⟨k, rfl⟩
  | _ => cases h

private theorem hasTypeBool_i64_30_extract (v : V3Val)
    (h : V3Val.hasTypeBool [deltaStruct] [] 30 v V3Type.i64 = true) :
    ∃ n : Int, v = V3Val.i64 n := by
  cases v with
  | i64 n => exact ⟨n, rfl⟩
  | _ => cases h

private theorem hasType_arr4_i64_extract (v : V3Val)
    (h : V3Val.hasType [deltaStruct] [] v (V3Type.array V3Type.i64 4 4)) :
    ∃ t0 t1 t2 t3 : Int, v = mkTotalsVal t0 t1 t2 t3 := by
  cases v with
  | arr xs =>
    match xs with
    | [x0, x1, x2, x3] =>
      have h' : x0.hasTypeBool [deltaStruct] [] 31 .i64 = true ∧
                x1.hasTypeBool [deltaStruct] [] 31 .i64 = true ∧
                x2.hasTypeBool [deltaStruct] [] 31 .i64 = true ∧
                x3.hasTypeBool [deltaStruct] [] 31 .i64 = true := by
        simpa [V3Val.hasType, V3_TYPE_FUEL, V3Val.hasTypeBool] using h
      obtain ⟨h0, h1, h2, h3⟩ := h'
      obtain ⟨t0, rfl⟩ := hasTypeBool_i64_31_extract x0 h0
      obtain ⟨t1, rfl⟩ := hasTypeBool_i64_31_extract x1 h1
      obtain ⟨t2, rfl⟩ := hasTypeBool_i64_31_extract x2 h2
      obtain ⟨t3, rfl⟩ := hasTypeBool_i64_31_extract x3 h3
      exact ⟨t0, t1, t2, t3, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases h
  | _ => cases h

private theorem mkTotals_hasType (t0 t1 t2 t3 : Int)
    (hb : ∀ k < 4, -(2 ^ 63 : Int) ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k < (2 ^ 63 : Int)) :
    V3Val.hasType [deltaStruct] [] (mkTotalsVal t0 t1 t2 t3) (V3Type.array V3Type.i64 4 4) := by
  unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool
  have h0 := inI64RangeBool_of_bounds t0 (hb 0 (by decide)).1 (hb 0 (by decide)).2
  have h1 := inI64RangeBool_of_bounds t1 (hb 1 (by decide)).1 (hb 1 (by decide)).2
  have h2 := inI64RangeBool_of_bounds t2 (hb 2 (by decide)).1 (hb 2 (by decide)).2
  have h3 := inI64RangeBool_of_bounds t3 (hb 3 (by decide)).1 (hb 3 (by decide)).2
  simpa [mkTotalsVal, V3Val.hasTypeBool] using And.intro h0 (And.intro h1 (And.intro h2 h3))

private theorem domain_extract (st : List V3Val) (hdom : v3StreamDomain targetStream st) :
    ∃ t0 t1 t2 t3 : Int,
      st = [mkTotalsVal t0 t1 t2 t3] ∧
      ∀ k < 4, -1000000000000 ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k ≤ 1000000000000 := by
  obtain ⟨_, ⟨hlen, hty⟩, hinvs⟩ := hdom
  match st with
  | [v0] =>
    have hv0 := hty 0 (by decide) (by simp)
    obtain ⟨t0, t1, t2, t3, rfl⟩ := hasType_arr4_i64_extract v0 hv0
    have hinv := hinvs _ (List.Mem.head _)
    let envI := v3StreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3]
    have hlo : evalV3Expr 255 envI (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
    have hhi : evalV3Expr 255 envI (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
    change evalV3Expr (255 + 1) envI _ = V3Val.bool true at hinv
    unfold evalV3Expr at hinv
    rw [hlo, hhi] at hinv
    simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero] at hinv
    generalize hm : (4#64 : U64).toNat = m at hinv
    have hall := forallRange_elim _ (fun _ _ _ => rfl) _ m 0 hinv
    have hm4 : m = 4 := hm.symm
    subst hm4
    refine ⟨t0, t1, t2, t3, rfl, fun k hk => ?_⟩
    have hkT := hall k hk
    simp only [Nat.zero_add] at hkT
    let envK : V3Env := envI.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
    have hidx : evalV3Expr 253 envK (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")) =
        V3Val.i64 (getBucket t0 t1 t2 t3 k) := by
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> rfl
    have habs := eval_call_abs_i64 252 envK rfl _ (getBucket t0 t1 t2 t3 k) hidx
    have hmax : evalV3Expr 254 envK (V3Expr.var "max_total") = V3Val.i64 1000000000000 := rfl
    change v3ValOrd V3BinOp.le (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) = V3Val.bool true at hkT
    rw [habs, hmax] at hkT
    simp only [v3ValOrd, V3Val.bool.injEq, decide_eq_true_eq] at hkT
    exact (int_natAbs_le_iff _ _ (by omega)).mp hkT
  | [] | _ :: _ :: _ => simp at hlen

private theorem mkTotals_domain (t0 t1 t2 t3 : Int)
    (hb : ∀ k < 4, -1000000000000 ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k ≤ 1000000000000) :
    v3StreamDomain targetStream [mkTotalsVal t0 t1 t2 t3] := by
  have hb64 : ∀ k < 4, -(2 ^ 63 : Int) ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k < (2 ^ 63 : Int) := by
    intro k hk; have h := hb k hk; omega
  refine ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide,
    ⟨rfl, fun i hi _ => by have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact mkTotals_hasType t0 t1 t2 t3 hb64⟩,
    fun inv hinv => ?_⟩
  simp only [List.mem_singleton] at hinv; subst hinv
  let envI := v3StreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3]
  have hlo : evalV3Expr 255 envI (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
  have hhi : evalV3Expr 255 envI (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
  change evalV3Expr (255 + 1) envI _ = V3Val.bool true
  unfold evalV3Expr
  rw [hlo, hhi]
  simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
  generalize hm : (4#64 : U64).toNat = m
  apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hm4 : m = 4 := hm.symm
  subst hm4
  intro k hk
  simp only [Nat.zero_add]
  let envK : V3Env := envI.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
  have hidx : evalV3Expr 253 envK (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")) =
      V3Val.i64 (getBucket t0 t1 t2 t3 k) := by
    have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4k with rfl | rfl | rfl | rfl <;> rfl
  have habs := eval_call_abs_i64 252 envK rfl _ (getBucket t0 t1 t2 t3 k) hidx
  have hmax : evalV3Expr 254 envK (V3Expr.var "max_total") = V3Val.i64 1000000000000 := rfl
  change v3ValOrd V3BinOp.le (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) = V3Val.bool true
  rw [habs, hmax]
  simp only [v3ValOrd, V3Val.bool.injEq, decide_eq_true_eq]
  exact (int_natAbs_le_iff _ _ (by omega)).mpr (hb k hk)

private theorem deltaList_extract (xs : List V3Val)
    (hall : xs.all (fun v => V3Val.hasTypeBool [deltaStruct] [] 31 v (V3Type.named "DeltaEntry")) = true) :
    ∃ ds : List (U64 × Int), xs = ds.map mkDeltaVal := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hx, hrest⟩ := hall
    obtain ⟨ds, rfl⟩ := ih hrest
    cases x with
    | structVal sn fvs =>
      unfold V3Val.hasTypeBool at hx
      simp only [List.find?_cons, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨rfl, hzip⟩ := hx
      match fvs with
      | [(fn1, fv1), (fn2, fv2)] =>
        unfold allZip2 at hzip
        simp only [Bool.and_eq_true, beq_iff_eq] at hzip
        obtain ⟨⟨rfl, h1⟩, hzip2⟩ := hzip
        unfold allZip2 at hzip2
        simp only [Bool.and_eq_true, beq_iff_eq] at hzip2
        obtain ⟨⟨rfl, h2⟩, _⟩ := hzip2
        obtain ⟨k, rfl⟩ := hasTypeBool_u64_30_extract fv1 h1
        obtain ⟨d, rfl⟩ := hasTypeBool_i64_30_extract fv2 h2
        exact ⟨(k, d) :: ds, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp [allZip2] at hzip
    | _ => cases hx

private theorem hasType_arr_delta_extract (v : V3Val)
    (h : V3Val.hasType [deltaStruct] [] v (V3Type.array (V3Type.named "DeltaEntry") 1 256)) :
    ∃ ds : List (U64 × Int), v = V3Val.arr (ds.map mkDeltaVal) ∧ 1 ≤ ds.length ∧ ds.length ≤ 256 := by
  cases v with
  | arr xs =>
    have h' : (decide (1 ≤ xs.length ∧ xs.length ≤ 256) &&
               xs.all (fun x => V3Val.hasTypeBool [deltaStruct] [] 31 x (V3Type.named "DeltaEntry"))) = true := by
      simpa [V3Val.hasType, V3_TYPE_FUEL, V3Val.hasTypeBool] using h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hmin, hmax⟩, hallTy⟩ := h'
    obtain ⟨ds, rfl⟩ := deltaList_extract xs hallTy
    simp only [List.length_map] at hmin hmax
    exact ⟨ds, rfl, hmin, hmax⟩
  | _ => cases h

private theorem inputs_extract (t0 t1 t2 t3 : Int) (inp : List V3Val)
    (hadm : v3StreamInputsAdmissible targetStream [mkTotalsVal t0 t1 t2 t3] inp none) :
    ∃ ds : List (U64 × Int),
      inp = [V3Val.arr (ds.map mkDeltaVal)] ∧
      1 ≤ ds.length ∧ ds.length ≤ 256 ∧
      (∀ (i : Nat) (hi : i < ds.length), (ds[i]'hi).1.toNat < 4) ∧
      (∀ (i : Nat) (hi : i < ds.length), -1000000 ≤ (ds[i]'hi).2 ∧ (ds[i]'hi).2 ≤ 1000000) ∧
      (∀ k < 4, -1000000000000 ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
                totalsAt t0 t1 t2 t3 ds ds.length k ≤ 1000000000000) := by
  obtain ⟨⟨hlen, hty⟩, hreqs, _⟩ := hadm
  match inp with
  | [v0] =>
    have hv0 := hty 0 (by decide) (by simp)
    obtain ⟨ds, rfl, hmin, hmax⟩ := hasType_arr_delta_extract v0 hv0
    let paramBs := evalV3Params targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envReq : V3Env :=
      { locals := [("delta", V3Val.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        oldVars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    have hreq0 := hreqs (targetStream.requires[0]'(by decide)) (by simp)
    have hreq1 := hreqs (targetStream.requires[1]'(by decide)) (by simp)
    have hreq2 := hreqs (targetStream.requires[2]'(by decide)) (by simp)
    dsimp only [targetStream, List.getElem_cons_zero, List.getElem_cons_succ] at hreq0 hreq1 hreq2
    -- Extract req 0: key < 4
    have hkeys : ∀ (i : Nat) (hi : i < ds.length), (ds[i]'hi).1.toNat < 4 := by
      have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalV3Expr, envReq, V3Env.lookup, lookupStr]
      change evalV3Expr (255 + 1) envReq _ = V3Val.bool true at hreq0
      unfold evalV3Expr at hreq0
      rw [hlo, hhi] at hreq0
      have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero] at hreq0
      have hall := forallRange_elim _ (fun _ _ _ => rfl) _ ds.length 0 hreq0
      intro i hi
      have hiT := hall i hi
      simp only [Nat.zero_add] at hiT
      let envI : V3Env := envReq.bind "i" (V3Val.u64 (BitVec.ofNat 64 i))
      have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      have hfldK : evalV3Expr 254 envI (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key") =
          V3Val.u64 (ds[i]'hi).1 := by
        simp [evalV3Expr, envI, envReq, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, mkDeltaVal]
      have hbuck : evalV3Expr 254 envI (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
      change v3ValOrd V3BinOp.lt (evalV3Expr 254 envI _) (evalV3Expr 254 envI _) = V3Val.bool true at hiT
      rw [hfldK, hbuck] at hiT
      simp only [v3ValOrd, V3Val.bool.injEq, decide_eq_true_eq, show (4#64 : U64).toNat = 4 from rfl] at hiT
      exact Int.ofNat_lt.mp hiT
    -- Extract req 1: |diff| <= 10^6
    have hdiffs : ∀ (i : Nat) (hi : i < ds.length), -1000000 ≤ (ds[i]'hi).2 ∧ (ds[i]'hi).2 ≤ 1000000 := by
      have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalV3Expr, envReq, V3Env.lookup, lookupStr]
      change evalV3Expr (255 + 1) envReq _ = V3Val.bool true at hreq1
      unfold evalV3Expr at hreq1
      rw [hlo, hhi] at hreq1
      have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero] at hreq1
      have hall := forallRange_elim _ (fun _ _ _ => rfl) _ ds.length 0 hreq1
      intro i hi
      have hiT := hall i hi
      simp only [Nat.zero_add] at hiT
      let envI : V3Env := envReq.bind "i" (V3Val.u64 (BitVec.ofNat 64 i))
      have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      have hfldD : evalV3Expr 253 envI (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff") =
          V3Val.i64 (ds[i]'hi).2 := by
        simp [evalV3Expr, envI, envReq, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, mkDeltaVal]
      have habs := eval_call_abs_i64 252 envI rfl _ (ds[i]'hi).2 hfldD
      have hmaxD : evalV3Expr 254 envI (V3Expr.var "max_diff") = V3Val.i64 1000000 := rfl
      change v3ValOrd V3BinOp.le (evalV3Expr 254 envI _) (evalV3Expr 254 envI _) = V3Val.bool true at hiT
      rw [habs, hmaxD] at hiT
      simp only [v3ValOrd, V3Val.bool.injEq, decide_eq_true_eq] at hiT
      exact (int_natAbs_le_iff _ _ (by omega)).mp hiT
    -- Extract req 2: |old(totals[k]) + sum| <= 10^12
    have hfinal : ∀ k < 4, -1000000000000 ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
        totalsAt t0 t1 t2 t3 ds ds.length k ≤ 1000000000000 := by
      have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
      change evalV3Expr (255 + 1) envReq _ = V3Val.bool true at hreq2
      unfold evalV3Expr at hreq2
      rw [hlo, hhi] at hreq2
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero] at hreq2
      generalize hm : (4#64 : U64).toNat = m at hreq2
      have hall := forallRange_elim _ (fun _ _ _ => rfl) _ m 0 hreq2
      have hm4 : m = 4 := hm.symm
      subst hm4
      intro k hk
      have hkT := hall k hk
      simp only [Nat.zero_add] at hkT
      let envK : V3Env := envReq.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
      have holdK : evalV3Expr 252 envK (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k"))) =
          V3Val.i64 (getBucket t0 t1 t2 t3 k) := by
        have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases h4k with rfl | rfl | rfl | rfl <;> rfl
      have hsumK := eval_sumRange_delta 246 envK ds hmax "i" (V3Expr.len (V3Expr.var "delta")) (V3Expr.var "k")
        ds.length (Nat.le_refl _) (BitVec.ofNat 64 k) (by decide)
        (by simp [envK, envReq, V3Env.bind, V3Env.lookup, lookupStr])
        (by simp [evalV3Expr, envK, envReq, V3Env.bind, V3Env.lookup, lookupStr])
        (fun _ => rfl)
      have haddK : evalV3Expr 253 envK
          (V3Expr.binOp V3BinOp.add
            (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
            (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
              (V3Expr.ite
                (V3Expr.binOp V3BinOp.eq
                  (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                  (V3Expr.var "k"))
                (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
                (V3Expr.u64Lit 0#64)))) =
          V3Val.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
        change v3EvalArithBit V3BinOp.add (evalV3Expr 252 envK _) (evalV3Expr 252 envK _) = _
        rw [holdK]
        exact isSumVal_add_old _ _ _ hsumK
      have habs := eval_call_abs_i64 252 envK rfl _ (totalsAt t0 t1 t2 t3 ds ds.length k) haddK
      have hmaxT : evalV3Expr 254 envK (V3Expr.var "max_total") = V3Val.i64 1000000000000 := rfl
      change v3ValOrd V3BinOp.le (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) = V3Val.bool true at hkT
      rw [habs, hmaxT] at hkT
      simp only [v3ValOrd, V3Val.bool.injEq, decide_eq_true_eq] at hkT
      exact (int_natAbs_le_iff _ _ (by omega)).mp hkT
    exact ⟨ds, rfl, hmin, hmax, hkeys, hdiffs, hfinal⟩
  | [] | _ :: _ :: _ => simp at hlen

private theorem encodeDelta_eq (ds : List (U64 × Int)) :
    ((ds.map mkDeltaVal).map (encodeV3ValAux [deltaStruct] [] 31 (V3Type.named "DeltaEntry"))).flatten =
      encodeDeltaWords ds := by
  induction ds with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk k d =>
      simp only [List.map_cons, List.flatten_cons, encodeDeltaWords, ih]
      rfl

private theorem initV3StreamState_eq (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) :
    initV3StreamState targetStream candidateWords [mkTotalsVal t0 t1 t2 t3] [V3Val.arr (ds.map mkDeltaVal)] none =
      { initMachineState candidateWords
        ([I64.ofSignedInt t0, I64.ofSignedInt t1, I64.ofSignedInt t2, I64.ofSignedInt t3,
          BitVec.ofNat 64 ds.length] ++ encodeDeltaWords ds)
        0#64 4#64 (BitVec.ofNat 64 (1 + 2 * ds.length)) 0#64 with ramEnd := 0x40030000#64 } := by
  unfold initV3StreamState encodeV3State encodeV3Chunk encodeV3Val V3_TYPE_FUEL
  have hst : encodeV3ValAux [deltaStruct] [] 32 (V3Type.array V3Type.i64 4 4) (mkTotalsVal t0 t1 t2 t3) =
      [I64.ofSignedInt t0, I64.ofSignedInt t1, I64.ofSignedInt t2, I64.ofSignedInt t3] := rfl
  have hch : encodeV3ValAux [deltaStruct] [] 32 (V3Type.array (V3Type.named "DeltaEntry") 1 256)
      (V3Val.arr (ds.map mkDeltaVal)) = BitVec.ofNat 64 ds.length :: encodeDeltaWords ds := by
    unfold encodeV3ValAux
    simp only [show (1 == 256) = false by decide, Bool.false_eq_true, ↓reduceIte, List.length_map, encodeDelta_eq]
  have hlenEq : 2 * ds.length + 1 = 1 + 2 * ds.length := by omega
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons, List.flatten_nil,
             List.append_nil, hst, hch, List.length_cons, List.length_nil, encodeDeltaWords_length, hlenEq]
  rfl

private theorem decode_arr4_i64_mem (m : Word → BitVec 8) (fuel : Nat) :
    decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS (fuel + 2) (V3Type.array V3Type.i64 4 4) 0 =
      some (mkTotalsVal
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0))))
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1))))
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2))))
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)))), 4) := rfl

private theorem decode_deltaEntry_mem (m : Word → BitVec 8) (fuel off : Nat)
    (h1 : off < V3_STREAM_OUT_MAX_WORDS) (h2 : off + 1 < V3_STREAM_OUT_MAX_WORDS) :
    decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS (fuel + 2) (V3Type.named "DeltaEntry") off =
      some (mkDeltaVal (
        readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)),
        I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))))), off + 2) := by
  have hu : decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS (fuel + 1) V3Type.u64 off =
      some (V3Val.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) := by
    unfold decodeV3ValFromMemAux
    change (if (true && decide (off < V3_STREAM_OUT_MAX_WORDS)) = true then _ else none) = _
    simp [h1]
  have hi : decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS (fuel + 1) V3Type.i64 (off + 1) =
      some (V3Val.i64 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))))), off + 2) := by
    unfold decodeV3ValFromMemAux
    change (if (true && decide (off + 1 < V3_STREAM_OUT_MAX_WORDS)) = true then _ else none) = _
    simp [h2]
  have h2f : ∀ (DF : (V3Type → Nat → Option (V3Val × Nat)) → List (String × V3Type) → Nat → Option (List (String × V3Val) × Nat)),
      (∀ f cur, DF f [] cur = some ([], cur)) →
      (∀ f nm ty rest cur v cur' fs fin, f ty cur = some (v, cur') → DF f rest cur' = some (fs, fin) →
        DF f ((nm, ty) :: rest) cur = some ((nm, v) :: fs, fin)) →
      Option.map (fun p : List (String × V3Val) × Nat => (V3Val.structVal "DeltaEntry" p.1, p.2))
        (DF (decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS (fuel + 1))
          [("key", V3Type.u64), ("diff", V3Type.i64)] off) =
        some (mkDeltaVal (
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)),
          I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))))), off + 2) := by
    intro DF hz hs
    have hrest := hs _ "diff" V3Type.i64 [] (off + 1) _ (off + 2) [] (off + 2) hi (hz _ (off + 2))
    have hfull := hs _ "key" V3Type.u64 [("diff", V3Type.i64)] off _ (off + 1) _ (off + 2) hu hrest
    rw [hfull]; rfl
  unfold decodeV3ValFromMemAux
  change (if false = true then none
    else Option.map (fun p : List (String × V3Val) × Nat => (V3Val.structVal "DeltaEntry" p.1, p.2)) _) = _
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply h2f
  · intro _ _; rfl
  · intro f nm ty rest cur v cur' fs fin h1' h2'
    conv => lhs; whnf
    rw [h1']; dsimp only; rw [h2']

private theorem decode_vals_cons_mem (m : Word → BitVec 8) (ty : V3Type) (rest : List V3Type) (off : Nat) :
    decodeV3ValsFromMem [deltaStruct] [] OUT_BASE m (ty :: rest) off V3_STREAM_OUT_MAX_WORDS =
      match decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS V3_TYPE_FUEL ty off with
      | none => none
      | some (v, off') =>
        match decodeV3ValsFromMem [deltaStruct] [] OUT_BASE m rest off' V3_STREAM_OUT_MAX_WORDS with
        | none => none
        | some (vs, fin) => some (v :: vs, fin) := rfl

private theorem decode_vals_step_mem (m : Word → BitVec 8) (ty : V3Type) (rest : List V3Type)
    (off off' fin : Nat) (v : V3Val) (vs : List V3Val)
    (h1 : decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS V3_TYPE_FUEL ty off = some (v, off'))
    (h2 : decodeV3ValsFromMem [deltaStruct] [] OUT_BASE m rest off' V3_STREAM_OUT_MAX_WORDS = some (vs, fin)) :
    decodeV3ValsFromMem [deltaStruct] [] OUT_BASE m (ty :: rest) off V3_STREAM_OUT_MAX_WORDS = some (v :: vs, fin) := by
  rw [decode_vals_cons_mem, h1]; dsimp only; rw [h2]

private theorem decodeV3StreamOut_ok (m : Word → BitVec 8) (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hmin : 1 ≤ ds.length) (hmax : ds.length ≤ 256)
    (htotB : ∀ k < 4, -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
                      totalsAt t0 t1 t2 t3 ds ds.length k < (2 ^ 63 : Int))
    (houtB : ∀ (j : Nat) (hj : j < ds.length),
      -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat ∧
      totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat < (2 ^ 63 : Int))
    (hmTot : ∀ k < 4, readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) =
      I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds ds.length k))
    (hmLen : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = BitVec.ofNat 64 ds.length)
    (hmOut : ∀ (j : Nat) (hj : j < ds.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (5 + 2 * j))) = (ds[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (6 + 2 * j))) =
        I64.ofSignedInt (totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat)) :
    let postSt :=
      [mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                   (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3)]
    let outVals := [V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)]
    decodeV3StateFromMem targetStream.structs targetStream.enums targetStream.states OUT_BASE m V3_STREAM_OUT_MAX_WORDS = some (postSt, 4) ∧
    decodeV3ValsFromMem targetStream.structs targetStream.enums OUT_BASE m (targetStream.outputs.map (·.ty)) 4 V3_STREAM_OUT_MAX_WORDS =
      some (outVals, 5 + 2 * ds.length) := by
  intro postSt outVals
  -- Part 1: decode 4 totals words at offset 0..3 via 1-line rfl lemma!
  have hdTot : decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS V3_TYPE_FUEL (V3Type.array V3Type.i64 4 4) 0 =
      some (mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                        (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3), 4) := by
    rw [show V3_TYPE_FUEL = 30 + 2 from rfl, decode_arr4_i64_mem,
        hmTot 0 (by decide), hmTot 1 (by decide), hmTot 2 (by decide), hmTot 3 (by decide),
        i64_roundtrip _ (htotB 0 (by decide)).1 (htotB 0 (by decide)).2,
        i64_roundtrip _ (htotB 1 (by decide)).1 (htotB 1 (by decide)).2,
        i64_roundtrip _ (htotB 2 (by decide)).1 (htotB 2 (by decide)).2,
        i64_roundtrip _ (htotB 3 (by decide)).1 (htotB 3 (by decide)).2]
  -- Part 2: decode each DeltaEntry at offset 5 + 2*j
  have hdEntry : ∀ (j : Nat) (hj : j < ds.length),
      decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS 31 (V3Type.named "DeltaEntry") (5 + 2 * j) =
        some (mkDeltaVal (outEntryAt t0 t1 t2 t3 ds j hj), 5 + 2 * (j + 1)) := by
    intro j hj
    have hb1 : 5 + 2 * j < V3_STREAM_OUT_MAX_WORDS := by unfold V3_STREAM_OUT_MAX_WORDS; omega
    have hb2 : 5 + 2 * j + 1 < V3_STREAM_OUT_MAX_WORDS := by unfold V3_STREAM_OUT_MAX_WORDS; omega
    rw [show (31 : Nat) = 29 + 2 from rfl, decode_deltaEntry_mem m 29 (5 + 2 * j) hb1 hb2,
        (hmOut j hj).1, show 5 + 2 * j + 1 = 6 + 2 * j by omega, (hmOut j hj).2,
        i64_roundtrip _ (houtB j hj).1 (houtB j hj).2, show 5 + 2 * j + 2 = 5 + 2 * (j + 1) by omega]
    rfl
  -- Part 3: decode array of n DeltaEntry elements starting at offset 4 (symbolic fuel lemma!)
  have hdArrAux : ∀ (fuel : Nat),
      (∀ (j : Nat) (hj : j < ds.length),
        decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS fuel (V3Type.named "DeltaEntry") (5 + 2 * j) =
          some (mkDeltaVal (outEntryAt t0 t1 t2 t3 ds j hj), 5 + 2 * (j + 1))) →
      decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS (fuel + 1)
        (V3Type.array (V3Type.named "DeltaEntry") 1 256) 4 =
        some (V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal), 5 + 2 * ds.length) := by
    intro fuel hEntryF
    have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
    have hseqN : ∀ (D : (Nat → Option (V3Val × Nat)) → Nat → Nat → Option (List V3Val × Nat)),
        (∀ f cur, D f 0 cur = some ([], cur)) →
        (∀ f k cur v cur' vs fin, f cur = some (v, cur') → D f k cur' = some (vs, fin) →
          D f (k + 1) cur = some (v :: vs, fin)) →
        ∀ (cnt j : Nat), j + cnt = ds.length →
          D (decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS fuel (V3Type.named "DeltaEntry")) cnt (5 + 2 * j) =
            some (((outListOf t0 t1 t2 t3 ds).map mkDeltaVal).drop j, 5 + 2 * ds.length) := by
      intro D hz hs cnt
      induction cnt with
      | zero =>
        intro j hj
        have hjeq : j = ds.length := by omega
        subst hjeq
        rw [hz]
        have hdrop : (((outListOf t0 t1 t2 t3 ds).map mkDeltaVal).drop ds.length) = [] := by
          rw [List.drop_eq_nil_iff]; simp [outListOf]
        rw [hdrop]
      | succ k ih =>
        intro j hj
        have hjLt : j < ds.length := by omega
        have hstep := hs _ k (5 + 2 * j) _ (5 + 2 * (j + 1)) _ (5 + 2 * ds.length)
          (hEntryF j hjLt) (ih (j + 1) (by omega))
        rw [hstep]
        congr 1; congr 1
        have hlenOut : ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal).length = ds.length := by simp [outListOf]
        conv => rhs; rw [List.drop_eq_getElem_cons (by rw [hlenOut]; exact hjLt)]
        congr 1
        simp [outListOf]
    have hwrap : ∀ (D : (Nat → Option (V3Val × Nat)) → Nat → Nat → Option (List V3Val × Nat)),
        (∀ f cur, D f 0 cur = some ([], cur)) →
        (∀ f k cur v cur' vs fin, f cur = some (v, cur') → D f k cur' = some (vs, fin) →
          D f (k + 1) cur = some (v :: vs, fin)) →
        (let n := (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 4))).toNat
         if decide (1 ≤ n) && decide (n ≤ 256) then
           (D (decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS fuel (V3Type.named "DeltaEntry")) n (4 + 1)).map
             (fun p => (V3Val.arr p.1, p.2))
         else none) =
        some (V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal), 5 + 2 * ds.length) := by
      intro D hz hs
      dsimp only
      rw [hmLen, hlen64]
      simp only [hmin, hmax, decide_true, Bool.and_self, ↓reduceIte]
      have hmain := hseqN D hz hs ds.length 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero] at hmain
      rw [show (4 + 1 : Nat) = 5 by decide, hmain]; rfl
    unfold decodeV3ValFromMemAux
    change (if false = true then none
      else if false = true then _
      else if true = true then
        let n := (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 4))).toNat
        if (decide (1 ≤ n) && decide (n ≤ 256)) = true then
          Option.map (fun p : List V3Val × Nat => (V3Val.arr p.1, p.2)) _
        else none
      else none) = _
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hwrap
    · intro _ _; rfl
    · intro f k cur v cur' vs fin h1 h2
      conv => lhs; whnf
      rw [h1]; dsimp only; rw [h2]
  have hdArr : decodeV3ValFromMemAux [deltaStruct] [] OUT_BASE m V3_STREAM_OUT_MAX_WORDS V3_TYPE_FUEL
      (V3Type.array (V3Type.named "DeltaEntry") 1 256) 4 =
      some (V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal), 5 + 2 * ds.length) :=
    hdArrAux 31 hdEntry
  have hnil4 : decodeV3ValsFromMem [deltaStruct] [] OUT_BASE m [] 4 V3_STREAM_OUT_MAX_WORDS = some ([], 4) := rfl
  have hnilN : decodeV3ValsFromMem [deltaStruct] [] OUT_BASE m [] (5 + 2 * ds.length) V3_STREAM_OUT_MAX_WORDS = some ([], 5 + 2 * ds.length) := rfl
  refine ⟨?_, ?_⟩
  · exact decode_vals_step_mem m _ [] 0 4 4 _ [] hdTot hnil4
  · exact decode_vals_step_mem m _ [] 4 (5 + 2 * ds.length) (5 + 2 * ds.length) _ [] hdArr hnilN

private theorem out_hasType (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hmin : 1 ≤ ds.length) (hmax : ds.length ≤ 256)
    (houtB : ∀ (j : Nat) (hj : j < ds.length),
      -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat ∧
      totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat < (2 ^ 63 : Int)) :
    v3DeclsMatchVals targetStream.structs targetStream.enums targetStream.outputs
      [V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)] := by
  refine ⟨rfl, fun i hi _ => ?_⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  dsimp only [List.getElem_cons_zero]
  unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool
  simp only [List.length_map, show (outListOf t0 t1 t2 t3 ds).length = ds.length by simp [outListOf],
             hmin, hmax, and_self, decide_true, Bool.true_and, List.all_map]
  rw [List.all_eq_true]
  intro p hp
  simp only [outListOf, List.mem_map] at hp
  obtain ⟨⟨j, hj⟩, _, rfl⟩ := hp
  have hb := inI64RangeBool_of_bounds _ (houtB j hj).1 (houtB j hj).2
  simpa [Function.comp, outEntryAt, mkDeltaVal, V3Val.hasTypeBool, allZip2] using hb

private theorem streamStepValid_ok (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hmin : 1 ≤ ds.length) (hmax : ds.length ≤ 256)
    (hkeys : ∀ (i : Nat) (hi : i < ds.length), (ds[i]'hi).1.toNat < 4)
    (htotB : ∀ k < 4, -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
                      totalsAt t0 t1 t2 t3 ds ds.length k < (2 ^ 63 : Int))
    (houtB : ∀ (j : Nat) (hj : j < ds.length),
      -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat ∧
      totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat < (2 ^ 63 : Int))
    (emittedRecs : List EffectRecord := []) :
    let postSt :=
      [mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                   (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3)]
    let outVals := [V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)]
    v3StreamStepValid targetStream [mkTotalsVal t0 t1 t2 t3] [V3Val.arr (ds.map mkDeltaVal)] postSt outVals none emittedRecs := by
  intro postSt outVals
  have hpostTy : v3StatesMatchVals targetStream.structs targetStream.enums targetStream.states postSt := by
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    apply mkTotals_hasType
    intro k hk
    have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4k with rfl | rfl | rfl | rfl
    · exact htotB 0 (by decide)
    · exact htotB 1 (by decide)
    · exact htotB 2 (by decide)
    · exact htotB 3 (by decide)
  refine ⟨hpostTy, out_hasType t0 t1 t2 t3 ds hmin hmax houtB, ?_, Or.inl rfl⟩
  let paramBs := evalV3Params targetStream.structs targetStream.enums targetStream.defs targetStream.params
  let envEns : V3Env :=
    { locals := [("out", V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)),
                 ("delta", V3Val.arr (ds.map mkDeltaVal))]
      vars := [("totals", mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                                      (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3))] ++ paramBs
      oldVars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
      defs := [], structs := [deltaStruct], enums := [] }
  have hlenOut : (outListOf t0 t1 t2 t3 ds).length = ds.length := by simp [outListOf]
  have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
  intro ens hens
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hens
  rcases hens with rfl | rfl | rfl | rfl
  · -- Ensure 1: len(out) == len(delta)
    have h1 : evalV3Expr 255 envEns (V3Expr.len (V3Expr.var "out")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalV3Expr, envEns, V3Env.lookup, lookupStr, hlenOut]
    have h2 : evalV3Expr 255 envEns (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalV3Expr, envEns, V3Env.lookup, lookupStr]
    change (match v3ValEqAux 32 (evalV3Expr 255 envEns _) (evalV3Expr 255 envEns _) with
      | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool true
    rw [h1, h2]; simp [v3ValEqAux]
  · -- Ensure 2: forall i in 0..len(delta): out[i].key == delta[i].key
    have hlo : evalV3Expr 255 envEns (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
    have hhi : evalV3Expr 255 envEns (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalV3Expr, envEns, V3Env.lookup, lookupStr]
    change evalV3Expr (255 + 1) envEns _ = V3Val.bool true
    unfold evalV3Expr
    rw [hlo, hhi]
    simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
    apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
    intro i hi
    simp only [Nat.zero_add]
    let envI : V3Env := envEns.bind "i" (V3Val.u64 (BitVec.ofNat 64 i))
    have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have hok : evalV3Expr 254 envI (V3Expr.field (V3Expr.index (V3Expr.var "out") (V3Expr.var "i")) "key") =
        V3Val.u64 (ds[i]'hi).1 := by
      simp [evalV3Expr, envI, envEns, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, outListOf, outEntryAt, mkDeltaVal]
    have hdk : evalV3Expr 254 envI (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key") =
        V3Val.u64 (ds[i]'hi).1 := by
      simp [evalV3Expr, envI, envEns, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, mkDeltaVal]
    change (match v3ValEqAux 32 (evalV3Expr 254 envI _) (evalV3Expr 254 envI _) with
      | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool true
    rw [hok, hdk]; simp [v3ValEqAux]
  · -- Ensure 3: forall i in 0..len(delta): out[i].diff == old(totals[delta[i].key]) + sum j in 0..(i+1): ...
    have hlo : evalV3Expr 255 envEns (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
    have hhi : evalV3Expr 255 envEns (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalV3Expr, envEns, V3Env.lookup, lookupStr]
    change evalV3Expr (255 + 1) envEns _ = V3Val.bool true
    unfold evalV3Expr
    rw [hlo, hhi]
    simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
    apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
    intro i hi
    simp only [Nat.zero_add]
    let envI : V3Env := envEns.bind "i" (V3Val.u64 (BitVec.ofNat 64 i))
    have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have hkiLt : (ds[i]'hi).1.toNat < 4 := hkeys i hi
    have hod : evalV3Expr 254 envI (V3Expr.field (V3Expr.index (V3Expr.var "out") (V3Expr.var "i")) "diff") =
        V3Val.i64 (totalsAt t0 t1 t2 t3 ds (i + 1) (ds[i]'hi).1.toNat) := by
      simp [evalV3Expr, envI, envEns, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, outListOf, outEntryAt, mkDeltaVal]
    have hold : evalV3Expr 253 envI
        (V3Expr.old (V3Expr.index (V3Expr.var "totals")
          (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key"))) =
        V3Val.i64 (getBucket t0 t1 t2 t3 (ds[i]'hi).1.toNat) := by
      let envOld : V3Env := envI.toOld
      have hluT : envOld.lookup "totals" = some (mkTotalsVal t0 t1 t2 t3) := rfl
      have hluD : envOld.lookup "delta" = some (V3Val.arr (ds.map mkDeltaVal)) := rfl
      have hluI : envOld.lookup "i" = some (V3Val.u64 (BitVec.ofNat 64 i)) := rfl
      have hdk : evalV3Expr 251 envOld
          (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key") =
          V3Val.u64 (ds[i]'hi).1 := by
        have hdE : evalV3Expr 249 envOld (V3Expr.var "delta") = V3Val.arr (ds.map mkDeltaVal) := by
          simp only [evalV3Expr, hluD]
        have hiE : evalV3Expr 249 envOld (V3Expr.var "i") = V3Val.u64 (BitVec.ofNat 64 i) := by
          simp only [evalV3Expr, hluI]
        have hidx : evalV3Expr 250 envOld (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) =
            mkDeltaVal (ds[i]'hi) := by
          unfold evalV3Expr; rw [hdE, hiE]
          have hget : (ds.map mkDeltaVal)[i]? = some (mkDeltaVal (ds[i]'hi)) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
          simp only [v3ValToNat?, hi64, hget]
        change (match evalV3Expr 250 envOld _ with
          | V3Val.structVal _ fs => (lookupStr fs "key").getD V3Val.err | _ => V3Val.err) = _
        rw [hidx]; rfl
      change evalV3Expr 252 envOld (V3Expr.index (V3Expr.var "totals") _) = _
      have htot : evalV3Expr 251 envOld (V3Expr.var "totals") = mkTotalsVal t0 t1 t2 t3 := by
        simp [evalV3Expr, hluT]
      unfold evalV3Expr
      rw [htot, hdk]
      simp only [v3ValToNat?]
      have h4 : (ds[i]'hi).1.toNat = 0 ∨ (ds[i]'hi).1.toNat = 1 ∨ (ds[i]'hi).1.toNat = 2 ∨ (ds[i]'hi).1.toNat = 3 := by omega
      rcases h4 with h | h | h | h <;> simp [h, mkTotalsVal, getBucket]
    have hhiJ : evalV3Expr 252 envI (V3Expr.binOp V3BinOp.add (V3Expr.var "i") (V3Expr.u64Lit 1#64)) =
        V3Val.u64 (BitVec.ofNat 64 (i + 1)) := by
      have h1 : evalV3Expr 251 envI (V3Expr.var "i") = V3Val.u64 (BitVec.ofNat 64 i) := rfl
      have h2 : evalV3Expr 251 envI (V3Expr.u64Lit 1#64) = V3Val.u64 1#64 := rfl
      change v3EvalArithBit V3BinOp.add (evalV3Expr 251 envI _) (evalV3Expr 251 envI _) = _
      rw [h1, h2]
      change V3Val.u64 (BitVec.ofNat 64 i + 1#64) = _
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsumJ := eval_sumRange_delta 247 envI ds hmax "j"
      (V3Expr.binOp V3BinOp.add (V3Expr.var "i") (V3Expr.u64Lit 1#64))
      (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
      (i + 1) (by omega) (ds[i]'hi).1 (by decide)
      (by simp [envI, envEns, V3Env.bind, V3Env.lookup, lookupStr]) hhiJ
      (fun j => by simp [evalV3Expr, envI, envEns, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, mkDeltaVal])
    have hrhs : evalV3Expr 254 envI
        (V3Expr.binOp V3BinOp.add
          (V3Expr.old (V3Expr.index (V3Expr.var "totals")
            (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")))
          (V3Expr.sumRange "j" (V3Expr.u64Lit 0#64)
            (V3Expr.binOp V3BinOp.add (V3Expr.var "i") (V3Expr.u64Lit 1#64))
            (V3Expr.ite
              (V3Expr.binOp V3BinOp.eq
                (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "j")) "key")
                (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key"))
              (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "j")) "diff")
              (V3Expr.u64Lit 0#64)))) =
        V3Val.i64 (totalsAt t0 t1 t2 t3 ds (i + 1) (ds[i]'hi).1.toNat) := by
      change v3EvalArithBit V3BinOp.add (evalV3Expr 253 envI _) (evalV3Expr 253 envI _) = _
      rw [hold]
      have hbv : BitVec.ofNat 64 (ds[i]'hi).1.toNat = (ds[i]'hi).1 := BitVec.eq_of_toNat_eq (by simp)
      simpa [totalsAt, hbv] using isSumVal_add_old _ _ _ hsumJ
    change (match v3ValEqAux 32 (evalV3Expr 254 envI _) (evalV3Expr 254 envI _) with
      | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool true
    rw [hod, hrhs]; simp [v3ValEqAux]
  · -- Ensure 4: forall k in 0..buckets: totals[k] == old(totals[k]) + sum i in 0..len(delta): ...
    have hlo : evalV3Expr 255 envEns (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
    have hhi : evalV3Expr 255 envEns (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
    change evalV3Expr (255 + 1) envEns _ = V3Val.bool true
    unfold evalV3Expr
    rw [hlo, hhi]
    simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
    generalize hm : (4#64 : U64).toNat = m
    apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
    have hm4 : m = 4 := hm.symm
    subst hm4
    intro k hk
    simp only [Nat.zero_add]
    let envK : V3Env := envEns.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
    have hnewK : evalV3Expr 254 envK (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")) =
        V3Val.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> rfl
    have holdK : evalV3Expr 253 envK (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k"))) =
        V3Val.i64 (getBucket t0 t1 t2 t3 k) := by
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> rfl
    have hsumK := eval_sumRange_delta 247 envK ds hmax "i" (V3Expr.len (V3Expr.var "delta")) (V3Expr.var "k")
      ds.length (Nat.le_refl _) (BitVec.ofNat 64 k) (by decide)
      (by simp [envK, envEns, V3Env.bind, V3Env.lookup, lookupStr])
      (by simp [evalV3Expr, envK, envEns, V3Env.bind, V3Env.lookup, lookupStr])
      (fun _ => rfl)
    have hrhs : evalV3Expr 254 envK
        (V3Expr.binOp V3BinOp.add
          (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
          (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
            (V3Expr.ite
              (V3Expr.binOp V3BinOp.eq
                (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                (V3Expr.var "k"))
              (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
              (V3Expr.u64Lit 0#64)))) =
        V3Val.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
      change v3EvalArithBit V3BinOp.add (evalV3Expr 253 envK _) (evalV3Expr 253 envK _) = _
      rw [holdK]
      exact isSumVal_add_old _ _ _ hsumK
    change (match v3ValEqAux 32 (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) with
      | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool true
    rw [hnewK, hrhs]; simp [v3ValEqAux]

/-! ## 7. Main Theorems: `TotalCorrectV3Spec`, `WithinBudgetV3Spec`, `NonVacuousV3` -/

private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  intro w hw
  simp only [candidateWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0x00053283#32 : BitVec 32) = encode (.LD .x5 .x10 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583023#32 : BitVec 32) = encode (.SD .x16 .x5 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00853283#32 : BitVec 32) = encode (.LD .x5 .x10 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583423#32 : BitVec 32) = encode (.SD .x16 .x5 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01053283#32 : BitVec 32) = encode (.LD .x5 .x10 16#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583823#32 : BitVec 32) = encode (.SD .x16 .x5 16#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01853283#32 : BitVec 32) = encode (.LD .x5 .x10 24#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583c23#32 : BitVec 32) = encode (.SD .x16 .x5 24#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02053303#32 : BitVec 32) = encode (.LD .x6 .x10 32#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02683023#32 : BitVec 32) = encode (.SD .x16 .x6 32#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02850393#32 : BitVec 32) = encode (.ADDI .x7 .x10 40#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02880e13#32 : BitVec 32) = encode (.ADDI .x28 .x16 40#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0003be83#32 : BitVec 32) = encode (.LD .x29 .x7 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0083bf03#32 : BitVec 32) = encode (.LD .x30 .x7 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x003e9f93#32 : BitVec 32) = encode (.SLLI .x31 .x29 3#6) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01f80fb3#32 : BitVec 32) = encode (.ADD .x31 .x16 .x31) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x000fb283#32 : BitVec 32) = encode (.LD .x5 .x31 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01e282b3#32 : BitVec 32) = encode (.ADD .x5 .x5 .x30) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x005fb023#32 : BitVec 32) = encode (.SD .x31 .x5 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01de3023#32 : BitVec 32) = encode (.SD .x28 .x29 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x005e3423#32 : BitVec 32) = encode (.SD .x28 .x5 8#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01038393#32 : BitVec 32) = encode (.ADDI .x7 .x7 16#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x010e0e13#32 : BitVec 32) = encode (.ADDI .x28 .x28 16#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0xfff30313#32 : BitVec 32) = encode (.ADDI .x6 .x6 4095#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0xfc0318e3#32 : BitVec 32) = encode (.BNE .x6 .x0 (BitVec.ofNat 13 (8192 - 48))) by decide]; exact isSeedWord_encode _ (by unfold Instr.validEncoding; decide)
  · rw [show (0x00008067#32 : BitVec 32) = encode (.JALR .x0 .x1 0#12) by decide]; exact isSeedWord_encode _ trivial

private theorem streamInitState_eq :
    v3StreamInitState targetStream = some [mkTotalsVal 0 0 0 0] := by
  have hty : V3Val.hasTypeBool [deltaStruct] [] V3_TYPE_FUEL (mkTotalsVal 0 0 0 0) (V3Type.array V3Type.i64 4 4) = true :=
    mkTotals_hasType 0 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  unfold v3StreamInitState
  change (if V3Val.hasTypeBool [deltaStruct] [] V3_TYPE_FUEL (mkTotalsVal 0 0 0 0) (V3Type.array V3Type.i64 4 4) = true
          then some [mkTotalsVal 0 0 0 0] else none) = some [mkTotalsVal 0 0 0 0]
  rw [hty]; rfl

private theorem decodeV3StreamOut_of_parts (d : V3StreamSpec) (s' : MachineState)
    (postSt outVals : List V3Val) (off1 off2 : Nat)
    (h1 : decodeV3StateFromMem d.structs d.enums d.states OUT_BASE s'.mem V3_STREAM_OUT_MAX_WORDS = some (postSt, off1))
    (h2 : decodeV3ValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) off1 V3_STREAM_OUT_MAX_WORDS = some (outVals, off2)) :
    decodeV3StreamOut d s' = some (postSt, outVals) := by
  unfold decodeV3StreamOut
  rw [h1]; dsimp only; rw [h2]

private theorem dbsp_total_correct_aux :
    Wrela.Constitution.V3Semantics.TotalCorrectV3Spec targetSpec candidateWords candidateCostBound := by
  have hinitSt : v3StreamInitState targetStream = some [mkTotalsVal 0 0 0 0] := streamInitState_eq
  have hdomInit : v3StreamDomain targetStream [mkTotalsVal 0 0 0 0] :=
    mkTotals_domain 0 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  refine totalCorrectV3Spec_stream_of_noSeed (by decide) (by decide) rfl
    ⟨[mkTotalsVal 0 0 0 0], hinitSt, hdomInit⟩ candidateWords_noSeed
    (v3StreamHyperObligation_of_noSeed candidateWords_noSeed trivial (fun _ h => nomatch h)) ?_
  intro st inp hdom hadm
  obtain ⟨t0, t1, t2, t3, rfl, htB⟩ := domain_extract st hdom
  obtain ⟨ds, rfl, hmin, hmax, hkeys, hdiffs, hfinal⟩ := inputs_extract t0 t1 t2 t3 inp hadm
  obtain ⟨sF, hstep, hpF, hcoF, hmTot, hmLen, hmOut⟩ := exec_full t0 t1 t2 t3 ds hmin hmax hkeys
  have hstep' : stepN (13 * ds.length + 13)
      (initV3StreamState targetStream candidateWords [mkTotalsVal t0 t1 t2 t3] [V3Val.arr (ds.map mkDeltaVal)] none) =
      some sF := by
    rw [initV3StreamState_eq]; exact hstep
  have htotB64 : ∀ k < 4, -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
      totalsAt t0 t1 t2 t3 ds ds.length k < (2 ^ 63 : Int) := by
    intro k hk; have h := hfinal k hk; omega
  have houtB64 : ∀ (j : Nat) (hj : j < ds.length),
      -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat ∧
      totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat < (2 ^ 63 : Int) := by
    intro j hj
    have hkLt : (ds[j]'hj).1.toNat < 4 := hkeys j hj
    have h0 := htB (ds[j]'hj).1.toNat hkLt
    have hp := prefixDeltaSum_bound ds (BitVec.ofNat 64 (ds[j]'hj).1.toNat) (j + 1) (by omega) hdiffs
    unfold totalsAt
    omega
  have hdec := decodeV3StreamOut_ok sF.mem t0 t1 t2 t3 ds hmin hmax htotB64 houtB64 hmTot hmLen hmOut
  have hsz : v3StreamInputSize targetStream [V3Val.arr (ds.map mkDeltaVal)] = ds.length := by
    change (ds.map mkDeltaVal).length = ds.length
    exact List.length_map mkDeltaVal
  have hcostLe : sF.cost.le (candidateCostBound.eval (v3StreamInputSize targetStream [V3Val.arr (ds.map mkDeltaVal)])) := by
    rw [hcoF, hsz]
    have h10 : (1 == 0) = false := rfl
    unfold CostVec.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte,
                  Nat.zero_mul, Nat.add_zero]; omega)
  have hpostDom : v3StreamDomain targetStream
      [mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                   (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3)] := by
    apply mkTotals_domain
    intro k hk
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4 with rfl | rfl | rfl | rfl
    · exact hfinal 0 (by decide)
    · exact hfinal 1 (by decide)
    · exact hfinal 2 (by decide)
    · exact hfinal 3 (by decide)
  refine ⟨13 * ds.length + 13, sF,
    [mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                 (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3)],
    [V3Val.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)],
    hstep', hpF, hcostLe,
    decodeV3StreamOut_of_parts targetStream sF _ _ 4 (5 + 2 * ds.length) hdec.1 hdec.2,
    hpostDom, streamStepValid_ok t0 t1 t2 t3 ds hmin hmax hkeys htotB64 houtB64 _⟩

private theorem dbsp_budget_ok_aux :
    Wrela.Constitution.V3Semantics.WithinBudgetV3Spec targetSpec targetDeploy candidateCostBound := by
  have h10 : (1 == 0) = false := rfl
  refine ⟨by decide, by decide, by decide, ?_, ⟨by decide, ?_⟩, trivial, trivial, trivial, trivial, trivial⟩
  · intro n hlo hhi
    simp only [candidateCostBound, CostBound.totalSteps, CostBound.eval, CostVec.total,
               AxisBound.eval, BudgetExpr.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro n hlo hhi
    simp only [candidateCostBound, CostBound.totalSteps, CostBound.eval, CostVec.total,
               AxisBound.eval, BudgetExpr.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem inv_total_bool (t0 t1 t2 t3 : Int) :
    evalV3PredTotal (v3StreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3])
      (targetStream.invariants[0]'(by decide)) := by
  let envI := v3StreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3]
  have hlo : evalV3Expr 255 envI (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
  have hhi : evalV3Expr 255 envI (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
  have hev : ∃ b : Bool, evalV3Expr 256 envI (targetStream.invariants[0]'(by decide)) = V3Val.bool b := by
    change ∃ b : Bool, evalV3Expr (255 + 1) envI
      (V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.var "buckets")
        (V3Expr.binOp V3BinOp.le
          (V3Expr.call "abs" [V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")])
          (V3Expr.var "max_total"))) = V3Val.bool b
    unfold evalV3Expr
    rw [hlo, hhi]
    simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
    generalize hm : (4#64 : U64).toNat = m
    have hm4 : m = 4 := hm.symm; subst hm4
    exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ 4 0
      (fun k hk => by
        simp only [Nat.zero_add]
        let envK : V3Env := envI.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
        have hidx : evalV3Expr 253 envK (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")) =
            V3Val.i64 (getBucket t0 t1 t2 t3 k) := by
          have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases h4k with rfl | rfl | rfl | rfl <;> rfl
        have habs := eval_call_abs_i64 252 envK rfl _ (getBucket t0 t1 t2 t3 k) hidx
        have hmax : evalV3Expr 254 envK (V3Expr.var "max_total") = V3Val.i64 1000000000000 := rfl
        refine ⟨decide (Int.ofNat (getBucket t0 t1 t2 t3 k).natAbs ≤ 1000000000000), ?_⟩
        change v3ValOrd V3BinOp.le (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) = _
        rw [habs, hmax]; rfl)
  obtain ⟨b, hb⟩ := hev
  unfold evalV3PredTotal
  cases b with
  | true => exact Or.inl hb
  | false => exact Or.inr hb

private theorem req_total_bool (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (hmax : ds.length ≤ 256) :
    let paramBs := evalV3Params targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envReq : V3Env :=
      { locals := [("delta", V3Val.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        oldVars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    ∀ req ∈ targetStream.requires, evalV3PredTotal envReq req := by
  intro paramBs envReq req hreq
  have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hreq
  rcases hreq with rfl | rfl | rfl
  · -- Req 0: key < buckets
    have hev : ∃ b : Bool, evalV3Expr 256 envReq
        (V3Expr.forallRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
          (V3Expr.binOp V3BinOp.lt
            (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
            (V3Expr.var "buckets"))) = V3Val.bool b := by
      have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalV3Expr, envReq, V3Env.lookup, lookupStr]
      change ∃ b : Bool, evalV3Expr (255 + 1) envReq _ = V3Val.bool b
      unfold evalV3Expr; rw [hlo, hhi]
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
      exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ ds.length 0
        (fun i hi => by
          simp only [Nat.zero_add]
          let envI := envReq.bind "i" (V3Val.u64 (BitVec.ofNat 64 i))
          have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
          have hfldK : evalV3Expr 254 envI (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key") =
              V3Val.u64 (ds[i]'hi).1 := by
            simp [evalV3Expr, envI, envReq, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, mkDeltaVal]
          have hbuck : evalV3Expr 254 envI (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
          refine ⟨decide (Int.ofNat (ds[i]'hi).1.toNat < Int.ofNat (4#64 : U64).toNat), ?_⟩
          change v3ValOrd V3BinOp.lt (evalV3Expr 254 envI _) (evalV3Expr 254 envI _) = _
          rw [hfldK, hbuck]; rfl)
    obtain ⟨b, hb⟩ := hev
    unfold evalV3PredTotal
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb
  · -- Req 1: abs(diff) <= max_diff
    have hev : ∃ b : Bool, evalV3Expr 256 envReq
        (V3Expr.forallRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
          (V3Expr.binOp V3BinOp.le
            (V3Expr.call "abs" [V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff"])
            (V3Expr.var "max_diff"))) = V3Val.bool b := by
      have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalV3Expr, envReq, V3Env.lookup, lookupStr]
      change ∃ b : Bool, evalV3Expr (255 + 1) envReq _ = V3Val.bool b
      unfold evalV3Expr; rw [hlo, hhi]
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
      exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ ds.length 0
        (fun i hi => by
          simp only [Nat.zero_add]
          let envI := envReq.bind "i" (V3Val.u64 (BitVec.ofNat 64 i))
          have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
          have hfldD : evalV3Expr 253 envI (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff") =
              V3Val.i64 (ds[i]'hi).2 := by
            simp [evalV3Expr, envI, envReq, V3Env.bind, V3Env.lookup, lookupStr, v3ValToNat?, hi64, hi, mkDeltaVal]
          have habs := eval_call_abs_i64 252 envI rfl _ (ds[i]'hi).2 hfldD
          have hmaxD : evalV3Expr 254 envI (V3Expr.var "max_diff") = V3Val.i64 1000000 := rfl
          refine ⟨decide (Int.ofNat (ds[i]'hi).2.natAbs ≤ 1000000), ?_⟩
          change v3ValOrd V3BinOp.le (evalV3Expr 254 envI _) (evalV3Expr 254 envI _) = _
          rw [habs, hmaxD]; rfl)
    obtain ⟨b, hb⟩ := hev
    unfold evalV3PredTotal
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb
  · -- Req 2: abs(old(totals[k]) + sum) <= max_total
    have hev : ∃ b : Bool, evalV3Expr 256 envReq
        (V3Expr.forallRange "k" (V3Expr.u64Lit 0#64) (V3Expr.var "buckets")
          (V3Expr.binOp V3BinOp.le
            (V3Expr.call "abs"
              [ V3Expr.binOp V3BinOp.add
                  (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
                  (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
                    (V3Expr.ite
                      (V3Expr.binOp V3BinOp.eq
                        (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                        (V3Expr.var "k"))
                      (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
                      (V3Expr.u64Lit 0#64))) ])
            (V3Expr.var "max_total"))) = V3Val.bool b := by
      have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
      change ∃ b : Bool, evalV3Expr (255 + 1) envReq _ = V3Val.bool b
      unfold evalV3Expr; rw [hlo, hhi]
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (4#64 : U64).toNat = m
      have hm4 : m = 4 := hm.symm; subst hm4
      exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ 4 0
        (fun k hk => by
          simp only [Nat.zero_add]
          let envK := envReq.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
          have holdK : evalV3Expr 252 envK (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k"))) =
              V3Val.i64 (getBucket t0 t1 t2 t3 k) := by
            have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases h4k with rfl | rfl | rfl | rfl <;> rfl
          have hsumK := eval_sumRange_delta 246 envK ds hmax "i" (V3Expr.len (V3Expr.var "delta")) (V3Expr.var "k")
            ds.length (Nat.le_refl _) (BitVec.ofNat 64 k) (by decide)
            (by simp [envK, envReq, V3Env.bind, V3Env.lookup, lookupStr])
            (by simp [evalV3Expr, envK, envReq, V3Env.bind, V3Env.lookup, lookupStr])
            (fun _ => rfl)
          have haddK : evalV3Expr 253 envK
              (V3Expr.binOp V3BinOp.add
                (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
                (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
                  (V3Expr.ite
                    (V3Expr.binOp V3BinOp.eq
                      (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                      (V3Expr.var "k"))
                    (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
                    (V3Expr.u64Lit 0#64)))) =
              V3Val.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
            change v3EvalArithBit V3BinOp.add (evalV3Expr 252 envK _) (evalV3Expr 252 envK _) = _
            rw [holdK]
            exact isSumVal_add_old _ _ _ hsumK
          have habs := eval_call_abs_i64 252 envK rfl _ (totalsAt t0 t1 t2 t3 ds ds.length k) haddK
          have hmaxT : evalV3Expr 254 envK (V3Expr.var "max_total") = V3Val.i64 1000000000000 := rfl
          refine ⟨decide (Int.ofNat (totalsAt t0 t1 t2 t3 ds ds.length k).natAbs ≤ 1000000000000), ?_⟩
          change v3ValOrd V3BinOp.le (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) = _
          rw [habs, hmaxT]; rfl)
    obtain ⟨b, hb⟩ := hev
    unfold evalV3PredTotal
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb

private theorem dbsp_non_vacuous_aux :
    Wrela.Constitution.V3Semantics.NonVacuousV3 targetSpec := by
  have hinitSt : v3StreamInitState targetStream = some [mkTotalsVal 0 0 0 0] := streamInitState_eq
  have hdomInit : v3StreamDomain targetStream [mkTotalsVal 0 0 0 0] :=
    mkTotals_domain 0 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  have hreachInit : ReachableStreamFromInitV3 targetStream [mkTotalsVal 0 0 0 0] :=
    ReachableStreamFromInitV3.init hinitSt hdomInit
  have hdomPost : v3StreamDomain targetStream [mkTotalsVal 1 0 0 0] :=
    mkTotals_domain 1 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  let ds : List (U64 × Int) := [(0#64, 1)]
  have hadm : v3StreamInputsAdmissible targetStream [mkTotalsVal 0 0 0 0] [V3Val.arr (ds.map mkDeltaVal)] none := by
    have htyIn : v3DeclsMatchVals targetStream.structs targetStream.enums targetStream.inputs
        [V3Val.arr (ds.map mkDeltaVal)] := by
      refine ⟨rfl, fun i hi _ => ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      dsimp only [List.getElem_cons_zero]
      have hb1 : inI64RangeBool 1 = true := inI64RangeBool_of_bounds 1 (by omega) (by omega)
      unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool
      simpa [ds, mkDeltaVal, V3Val.hasTypeBool, allZip2] using hb1
    refine ⟨htyIn, fun req hreq => ?_, fun _ h => nomatch h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreq
    let paramBs := evalV3Params targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envReq : V3Env :=
      { locals := [("delta", V3Val.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal 0 0 0 0)] ++ paramBs
        oldVars := [("totals", mkTotalsVal 0 0 0 0)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    rcases hreq with rfl | rfl | rfl
    · have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 1#64 := rfl
      change evalV3Expr (255 + 1) envReq _ = V3Val.bool true
      unfold evalV3Expr; rw [hlo, hhi]
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (1#64 : U64).toNat = m
      apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hm1 : m = 1 := hm.symm; subst hm1
      intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; rfl
    · have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 1#64 := rfl
      change evalV3Expr (255 + 1) envReq _ = V3Val.bool true
      unfold evalV3Expr; rw [hlo, hhi]
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (1#64 : U64).toNat = m
      apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hm1 : m = 1 := hm.symm; subst hm1
      intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; rfl
    · have hlo : evalV3Expr 255 envReq (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
      have hhi : evalV3Expr 255 envReq (V3Expr.var "buckets") = V3Val.u64 4#64 := rfl
      change evalV3Expr (255 + 1) envReq _ = V3Val.bool true
      unfold evalV3Expr; rw [hlo, hhi]
      simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (4#64 : U64).toNat = m
      apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hm4 : m = 4 := hm.symm; subst hm4
      intro k hk
      simp only [Nat.zero_add]
      let envK : V3Env := envReq.bind "k" (V3Val.u64 (BitVec.ofNat 64 k))
      have holdK : evalV3Expr 252 envK (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k"))) =
          V3Val.i64 0 := by
        have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases h4k with rfl | rfl | rfl | rfl <;> rfl
      have hsumK := eval_sumRange_delta 246 envK ds (by decide) "i" (V3Expr.len (V3Expr.var "delta")) (V3Expr.var "k")
        1 (by decide) (BitVec.ofNat 64 k) (by decide)
        (by simp [envK, envReq, V3Env.bind, V3Env.lookup, lookupStr])
        (by simp [evalV3Expr, envK, envReq, V3Env.bind, V3Env.lookup, lookupStr, ds])
        (fun _ => rfl)
      have haddK : evalV3Expr 253 envK
          (V3Expr.binOp V3BinOp.add
            (V3Expr.old (V3Expr.index (V3Expr.var "totals") (V3Expr.var "k")))
            (V3Expr.sumRange "i" (V3Expr.u64Lit 0#64) (V3Expr.len (V3Expr.var "delta"))
              (V3Expr.ite
                (V3Expr.binOp V3BinOp.eq
                  (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "key")
                  (V3Expr.var "k"))
                (V3Expr.field (V3Expr.index (V3Expr.var "delta") (V3Expr.var "i")) "diff")
                (V3Expr.u64Lit 0#64)))) =
          V3Val.i64 (0 + prefixDeltaSum ds (BitVec.ofNat 64 k) 1) := by
        change v3EvalArithBit V3BinOp.add (evalV3Expr 252 envK _) (evalV3Expr 252 envK _) = _
        rw [holdK]
        exact isSumVal_add_old _ _ _ hsumK
      have habs := eval_call_abs_i64 252 envK rfl _ _ haddK
      have hmaxT : evalV3Expr 254 envK (V3Expr.var "max_total") = V3Val.i64 1000000000000 := rfl
      change v3ValOrd V3BinOp.le (evalV3Expr 254 envK _) (evalV3Expr 254 envK _) = V3Val.bool true
      rw [habs, hmaxT]
      simp only [v3ValOrd, V3Val.bool.injEq, decide_eq_true_eq]
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> simp [ds, prefixDeltaSum, deltaSum]
  have hgood0 := streamStepValid_ok 0 0 0 0 ds (by decide) (by decide)
    (fun i hi => by have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; simp [ds])
    (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> decide)
    (fun j hj => by have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; simp [ds, totalsAt, prefixDeltaSum, deltaSum, getBucket])
    []
  have htotEq : mkTotalsVal (totalsAt 0 0 0 0 ds ds.length 0) (totalsAt 0 0 0 0 ds ds.length 1)
      (totalsAt 0 0 0 0 ds ds.length 2) (totalsAt 0 0 0 0 ds ds.length 3) = mkTotalsVal 1 0 0 0 := rfl
  have houtEq : (outListOf 0 0 0 0 ds).map mkDeltaVal = [mkDeltaVal (0#64, 1)] := rfl
  have hgood : v3StreamStepValid targetStream [mkTotalsVal 0 0 0 0] [V3Val.arr (ds.map mkDeltaVal)]
      [mkTotalsVal 1 0 0 0] [V3Val.arr [mkDeltaVal (0#64, 1)]] none [] := by
    simpa only [htotEq, houtEq] using hgood0
  have hbadTy : v3DeclsMatchVals targetStream.structs targetStream.enums targetStream.outputs
      [V3Val.arr [mkDeltaVal (1#64, 1)]] := by
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
    dsimp only [List.getElem_cons_zero]
    have hb1 : inI64RangeBool 1 = true := inI64RangeBool_of_bounds 1 (by omega) (by omega)
    unfold V3Val.hasType V3_TYPE_FUEL V3Val.hasTypeBool
    simpa [mkDeltaVal, V3Val.hasTypeBool, allZip2] using hb1
  have hbadNot : ¬ v3StreamStepValid targetStream [mkTotalsVal 0 0 0 0] [V3Val.arr (ds.map mkDeltaVal)]
      [mkTotalsVal 1 0 0 0] [V3Val.arr [mkDeltaVal (1#64, 1)]] none [] := by
    intro hv
    have hens2 := hv.2.2.1 (targetStream.ensures[1]'(by decide)) (by simp)
    dsimp only [targetStream, List.getElem_cons_succ, List.getElem_cons_zero] at hens2
    let paramBs := evalV3Params targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envBad : V3Env :=
      { locals := [("out", V3Val.arr [mkDeltaVal (1#64, 1)]), ("delta", V3Val.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal 1 0 0 0)] ++ paramBs
        oldVars := [("totals", mkTotalsVal 0 0 0 0)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    have hlo : evalV3Expr 255 envBad (V3Expr.u64Lit 0#64) = V3Val.u64 0#64 := rfl
    have hhi : evalV3Expr 255 envBad (V3Expr.len (V3Expr.var "delta")) = V3Val.u64 1#64 := rfl
    change evalV3Expr (255 + 1) envBad _ = V3Val.bool true at hens2
    unfold evalV3Expr at hens2
    rw [hlo, hhi] at hens2
    simp only [v3ValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero] at hens2
    generalize hm : (1#64 : U64).toNat = m at hens2
    have hall := forallRange_elim _ (fun _ _ _ => rfl) _ m 0 hens2
    have hm1 : m = 1 := hm.symm; subst hm1
    have h0 := hall 0 (by decide)
    have h1 : evalV3Expr 254 (envBad.bind "i" (V3Val.u64 (BitVec.ofNat 64 (0 + 0))))
        (((V3Expr.var "out").index (V3Expr.var "i")).field "key") = V3Val.u64 1#64 := rfl
    have h2 : evalV3Expr 254 (envBad.bind "i" (V3Val.u64 (BitVec.ofNat 64 (0 + 0))))
        (((V3Expr.var "delta").index (V3Expr.var "i")).field "key") = V3Val.u64 0#64 := rfl
    change (match v3ValEqAux 32 (evalV3Expr 254 _ _) (evalV3Expr 254 _ _) with
      | some b => V3Val.bool b | none => V3Val.err) = V3Val.bool true at h0
    rw [h1, h2] at h0
    simp [v3ValEqAux] at h0
  have hinvTot : ∀ st, v3StatesMatchVals targetStream.structs targetStream.enums targetStream.states st →
      ∀ inv ∈ targetStream.invariants, evalV3PredTotal (v3StreamStateEnv targetStream st) inv := by
    intro st ⟨hlen, hty⟩ inv hinv
    simp only [List.mem_singleton] at hinv; subst hinv
    match st with
    | [v0] =>
      have hv0 := hty 0 (by decide) (by simp)
      obtain ⟨t0, t1, t2, t3, rfl⟩ := hasType_arr4_i64_extract v0 hv0
      exact inv_total_bool t0 t1 t2 t3
    | [] | _ :: _ :: _ => simp at hlen
  have hreqTot : ∀ st inp tape,
      targetStream.entropies.isEmpty = tape.isNone →
      ReachableStreamFromInitV3 targetStream st →
      v3DeclsMatchVals targetStream.structs targetStream.enums targetStream.inputs inp →
      let paramBs := evalV3Params targetStream.structs targetStream.enums targetStream.defs targetStream.params
      let entBs := v3EntropyBindings targetStream.entropies tape
      let stBs := targetStream.states.zipWith (fun sd v => (sd.name, v)) st
      let inBs := targetStream.inputs.zipWith (fun p v => (p.name, v)) inp
      let envReq : V3Env := { locals := inBs, vars := stBs ++ entBs ++ paramBs,
                              oldVars := stBs ++ entBs ++ paramBs,
                              defs := targetStream.defs, structs := targetStream.structs, enums := targetStream.enums }
      (∀ req ∈ targetStream.requires, evalV3PredTotal envReq req) ∧
      (∀ req ∈ (v3StreamSplitLeadingReqs targetStream.chunkStmts).1, evalV3PredTotal envReq req) := by
    intro st inp tape htape hreach ⟨hlenIn, htyIn⟩
    have hdomSt : v3StreamDomain targetStream st := by
      cases hreach with
      | init _ hd => exact hd
      | step _ _ _ _ hd => exact hd
    obtain ⟨t0, t1, t2, t3, rfl, _⟩ := domain_extract st hdomSt
    cases tape with
    | some _ => simp at htape
    | none =>
      match inp with
      | [v0] =>
        have hv0 := htyIn 0 (by decide) (by simp)
        obtain ⟨ds', rfl, _, hmax'⟩ := hasType_arr_delta_extract v0 hv0
        exact ⟨req_total_bool t0 t1 t2 t3 ds' hmax', fun _ h => nomatch h⟩
      | [] | _ :: _ :: _ => simp at hlenIn
  exact ⟨rfl, by decide, hinvTot, hreqTot, ⟨[mkTotalsVal 0 0 0 0], hinitSt, hdomInit⟩,
    ⟨[mkTotalsVal 0 0 0 0], [V3Val.arr (ds.map mkDeltaVal)], none, [mkTotalsVal 1 0 0 0], [V3Val.arr [mkDeltaVal (0#64, 1)]],
     rfl, hreachInit, hadm, hgood, hdomPost⟩,
    ⟨[mkTotalsVal 0 0 0 0], [V3Val.arr (ds.map mkDeltaVal)], none, [mkTotalsVal 1 0 0 0], [V3Val.arr [mkDeltaVal (1#64, 1)]],
     rfl, hreachInit, hadm, hdomPost, hbadTy, hbadNot⟩⟩

end DbspCompactProof

theorem candidate_total_correct :
Wrela.Constitution.V3Semantics.TotalCorrectV3Spec (Wrela.Constitution.V3Semantics.V3Spec.stream { name := "dbsp_running_sum_compact", params := [{ name := "buckets", ty := Wrela.Constitution.V3Semantics.V3Type.u64, val := (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 4#64) }, { name := "max_diff", ty := Wrela.Constitution.V3Semantics.V3Type.i64, val := (Wrela.Constitution.V3Semantics.V3Expr.i64Lit (1000000 : Int)) }, { name := "max_total", ty := Wrela.Constitution.V3Semantics.V3Type.i64, val := (Wrela.Constitution.V3Semantics.V3Expr.i64Lit (1000000000000 : Int)) }], structs := [{ name := "DeltaEntry", isLinear := false, fields := [⟨"key", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"diff", Wrela.Constitution.V3Semantics.V3Type.i64⟩] }], enums := [], defs := [], vocabs := [], states := [{ name := "totals", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.array Wrela.Constitution.V3Semantics.V3Type.i64 4 4), init := none }], inputs := [⟨"delta", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "DeltaEntry") 1 256)⟩], outputs := [⟨"out", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "DeltaEntry") 1 256)⟩], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_total")))], chunkStmts := [], requires := [(Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "buckets"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff")]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_diff"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))))]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_total")))], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "key") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)))))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))))))], hypers := [], productive := true }) candidateWords candidateCostBound :=
  DbspCompactProof.dbsp_total_correct_aux

theorem candidate_budget_ok :
Wrela.Constitution.V3Semantics.WithinBudgetV3Spec (Wrela.Constitution.V3Semantics.V3Spec.stream { name := "dbsp_running_sum_compact", params := [{ name := "buckets", ty := Wrela.Constitution.V3Semantics.V3Type.u64, val := (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 4#64) }, { name := "max_diff", ty := Wrela.Constitution.V3Semantics.V3Type.i64, val := (Wrela.Constitution.V3Semantics.V3Expr.i64Lit (1000000 : Int)) }, { name := "max_total", ty := Wrela.Constitution.V3Semantics.V3Type.i64, val := (Wrela.Constitution.V3Semantics.V3Expr.i64Lit (1000000000000 : Int)) }], structs := [{ name := "DeltaEntry", isLinear := false, fields := [⟨"key", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"diff", Wrela.Constitution.V3Semantics.V3Type.i64⟩] }], enums := [], defs := [], vocabs := [], states := [{ name := "totals", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.array Wrela.Constitution.V3Semantics.V3Type.i64 4 4), init := none }], inputs := [⟨"delta", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "DeltaEntry") 1 256)⟩], outputs := [⟨"out", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "DeltaEntry") 1 256)⟩], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_total")))], chunkStmts := [], requires := [(Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "buckets"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff")]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_diff"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))))]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_total")))], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "key") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)))))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))))))], hypers := [], productive := true }) ({ stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, streamWithinSteps := (some { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }), encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  DbspCompactProof.dbsp_budget_ok_aux

theorem spec_non_vacuous :
Wrela.Constitution.V3Semantics.NonVacuousV3 (Wrela.Constitution.V3Semantics.V3Spec.stream { name := "dbsp_running_sum_compact", params := [{ name := "buckets", ty := Wrela.Constitution.V3Semantics.V3Type.u64, val := (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 4#64) }, { name := "max_diff", ty := Wrela.Constitution.V3Semantics.V3Type.i64, val := (Wrela.Constitution.V3Semantics.V3Expr.i64Lit (1000000 : Int)) }, { name := "max_total", ty := Wrela.Constitution.V3Semantics.V3Type.i64, val := (Wrela.Constitution.V3Semantics.V3Expr.i64Lit (1000000000000 : Int)) }], structs := [{ name := "DeltaEntry", isLinear := false, fields := [⟨"key", Wrela.Constitution.V3Semantics.V3Type.u64⟩, ⟨"diff", Wrela.Constitution.V3Semantics.V3Type.i64⟩] }], enums := [], defs := [], vocabs := [], states := [{ name := "totals", durability := Wrela.Constitution.V3Semantics.V3Durability.durable, ty := (Wrela.Constitution.V3Semantics.V3Type.array Wrela.Constitution.V3Semantics.V3Type.i64 4 4), init := none }], inputs := [⟨"delta", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "DeltaEntry") 1 256)⟩], outputs := [⟨"out", (Wrela.Constitution.V3Semantics.V3Type.array (Wrela.Constitution.V3Semantics.V3Type.named "DeltaEntry") 1 256)⟩], entropies := [], invariants := [(Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_total")))], chunkStmts := [], requires := [(Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.lt (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "buckets"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff")]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_diff"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.le (Wrela.Constitution.V3Semantics.V3Expr.call "abs" [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))))]) (Wrela.Constitution.V3Semantics.V3Expr.var "max_total")))], ensures := [(Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "out")) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key"))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "out") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "j" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.var "i") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 1#64)) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "key") (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "j")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64)))))), (Wrela.Constitution.V3Semantics.V3Expr.forallRange "k" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.var "buckets") (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.add (Wrela.Constitution.V3Semantics.V3Expr.old (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "totals") (Wrela.Constitution.V3Semantics.V3Expr.var "k"))) (Wrela.Constitution.V3Semantics.V3Expr.sumRange "i" (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64) (Wrela.Constitution.V3Semantics.V3Expr.len (Wrela.Constitution.V3Semantics.V3Expr.var "delta")) (Wrela.Constitution.V3Semantics.V3Expr.ite (Wrela.Constitution.V3Semantics.V3Expr.binOp Wrela.Constitution.V3Semantics.V3BinOp.eq (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "key") (Wrela.Constitution.V3Semantics.V3Expr.var "k")) (Wrela.Constitution.V3Semantics.V3Expr.field (Wrela.Constitution.V3Semantics.V3Expr.index (Wrela.Constitution.V3Semantics.V3Expr.var "delta") (Wrela.Constitution.V3Semantics.V3Expr.var "i")) "diff") (Wrela.Constitution.V3Semantics.V3Expr.u64Lit 0#64))))))], hypers := [], productive := true }) :=
  DbspCompactProof.dbsp_non_vacuous_aux
