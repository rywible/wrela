/-
  dbsp_running_sum_compact/Solution.lean:
  Real 6-kernel-verified RV64IM binary and zero-`sorry` proof for
  `cas_seed/e2e_proofs/extended/v3/dbsp_running_sum_compact.wrela`, matching the EXACT
  `Challenge.lean` emitted by `crates/wrela-spec` (`emit_ext_challenge_lean`).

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
import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams

def candidateWords : List (BitVec 32) :=
  [ 0x00053283#32, 0x00583023#32, 0x00853283#32, 0x00583423#32
  , 0x01053283#32, 0x00583823#32, 0x01853283#32, 0x00583c23#32
  , 0x02053303#32, 0x02683023#32, 0x02850393#32, 0x02880e13#32
  , 0x0003be83#32, 0x0083bf03#32, 0x003e9f93#32, 0x01f80fb3#32
  , 0x000fb283#32, 0x01e282b3#32, 0x005fb023#32, 0x01de3023#32
  , 0x005e3423#32, 0x01038393#32, 0x010e0e13#32, 0xfff30313#32
  , 0xfc0318e3#32, 0x00008067#32 ]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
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

private abbrev deltaStruct : ExtStructDecl :=
  { name := "DeltaEntry", isLinear := false, fields := [⟨"key", ExtType.u64⟩, ⟨"diff", ExtType.i64⟩] }

private abbrev targetStream : ExtStreamSpec :=
  { name := "dbsp_running_sum_compact"
    params :=
      [ { name := "buckets", ty := ExtType.u64, val := ExtExpr.u64Lit 4#64 }
      , { name := "max_diff", ty := ExtType.i64, val := ExtExpr.i64Lit (1000000 : Int) }
      , { name := "max_total", ty := ExtType.i64, val := ExtExpr.i64Lit (1000000000000 : Int) } ]
    structs := [deltaStruct]
    enums := []
    defs := []
    vocabs := []
    states :=
      [ { name := "totals", durability := ExtDurability.durable,
          ty := ExtType.array ExtType.i64 4 4, init := none } ]
    inputs := [⟨"delta", ExtType.array (ExtType.named "DeltaEntry") 1 256⟩]
    outputs := [⟨"out", ExtType.array (ExtType.named "DeltaEntry") 1 256⟩]
    entropies := []
    invariants :=
      [ ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.var "buckets")
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.call "abs" [ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")])
            (ExtExpr.var "max_total")) ]
    chunkStmts := []
    requires :=
      [ ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
          (ExtExpr.binOp ExtBinOp.lt
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
            (ExtExpr.var "buckets"))
      , ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.call "abs" [ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff"])
            (ExtExpr.var "max_diff"))
      , ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.var "buckets")
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.call "abs"
              [ ExtExpr.binOp ExtBinOp.add
                  (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
                  (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
                    (ExtExpr.ite
                      (ExtExpr.binOp ExtBinOp.eq
                        (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                        (ExtExpr.var "k"))
                      (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
                      (ExtExpr.u64Lit 0#64))) ])
            (ExtExpr.var "max_total")) ]
    ensures :=
      [ ExtExpr.binOp ExtBinOp.eq (ExtExpr.len (ExtExpr.var "out")) (ExtExpr.len (ExtExpr.var "delta"))
      , ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
          (ExtExpr.binOp ExtBinOp.eq
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "out") (ExtExpr.var "i")) "key")
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key"))
      , ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
          (ExtExpr.binOp ExtBinOp.eq
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "out") (ExtExpr.var "i")) "diff")
            (ExtExpr.binOp ExtBinOp.add
              (ExtExpr.old
                (ExtExpr.index (ExtExpr.var "totals")
                  (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")))
              (ExtExpr.sumRange "j" (ExtExpr.u64Lit 0#64)
                (ExtExpr.binOp ExtBinOp.add (ExtExpr.var "i") (ExtExpr.u64Lit 1#64))
                (ExtExpr.ite
                  (ExtExpr.binOp ExtBinOp.eq
                    (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "j")) "key")
                    (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key"))
                  (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "j")) "diff")
                  (ExtExpr.u64Lit 0#64)))))
      , ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.var "buckets")
          (ExtExpr.binOp ExtBinOp.eq
            (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k"))
            (ExtExpr.binOp ExtBinOp.add
              (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
              (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
                (ExtExpr.ite
                  (ExtExpr.binOp ExtBinOp.eq
                    (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                    (ExtExpr.var "k"))
                  (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
                  (ExtExpr.u64Lit 0#64))))) ]
    hypers := []
    productive := true }

private abbrev targetSpec : ExtSpec := ExtSpec.stream targetStream

private abbrev targetDeploy : DeployBudgetExtSpec :=
  { stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }
    maxEffects := 0
    streamWithinSteps := some { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }
    encodeStepBudget := none
    decodeStepBudget := none
    expectedStepsNum := none
    expectedStepsDen := none
    expectedStepBudget := none }

/-! ## 2. Pure Mathematical Model & Signed 64-bit Arithmetic -/

private def mkDeltaVal (p : U64 × Int) : ExtVal :=
  ExtVal.structVal "DeltaEntry" [("key", ExtVal.u64 p.1), ("diff", ExtVal.i64 p.2)]

private def mkTotalsVal (t0 t1 t2 t3 : Int) : ExtVal :=
  ExtVal.arr [ExtVal.i64 t0, ExtVal.i64 t1, ExtVal.i64 t2, ExtVal.i64 t3]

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
  x12Ok  : s.getReg .x12 = 0#64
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
  · refine ⟨by rw [hcd13, hcd12, hcode11], ?_, ?_, ?_, by rw [hr13, hx6_12], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr13, hr12 .x1 (by decide) (by decide), hr11 .x1 (by decide) (by decide), hr10 .x1 (by decide) (by decide),
          hr9, hr8, hr7, hr6 .x1 (by decide) (by decide), hr5 .x1 (by decide) (by decide), hr4 .x1 (by decide) (by decide),
          hr3 .x1 (by decide) (by decide), hr2 .x1 (by decide) (by decide), hr1 .x1 (by decide) (by decide), hinv.x1Ok]
    · rw [hr13, hr12 .x12 (by decide) (by decide), hr11 .x12 (by decide) (by decide), hr10 .x12 (by decide) (by decide),
          hr9, hr8, hr7, hr6 .x12 (by decide) (by decide), hr5 .x12 (by decide) (by decide), hr4 .x12 (by decide) (by decide),
          hr3 .x12 (by decide) (by decide), hr2 .x12 (by decide) (by decide), hr1 .x12 (by decide) (by decide), hinv.x12Ok]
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
      sF.getReg .x12 = 0#64 ∧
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
  have hx12_0 : s0.getReg .x12 = 0#64 := rfl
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
    refine ⟨hcode12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj _ => by omega⟩
    · rw [hr12 .x1 (by decide) (by decide), hr11 .x1 (by decide) (by decide), hr10, hr9 .x1 (by decide) (by decide),
          hr8, hr7 .x1 (by decide) (by decide), hr6, hr5 .x1 (by decide) (by decide), hr4,
          hr3 .x1 (by decide) (by decide), hr2, hr1 .x1 (by decide) (by decide), hx1_0]
    · rw [hr12 .x12 (by decide) (by decide), hr11 .x12 (by decide) (by decide), hr10, hr9 .x12 (by decide) (by decide),
          hr8, hr7 .x12 (by decide) (by decide), hr6, hr5 .x12 (by decide) (by decide), hr4,
          hr3 .x12 (by decide) (by decide), hr2, hr1 .x12 (by decide) (by decide), hx12_0]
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
  refine ⟨sF, ?_, rfl, ?_, ?_, hinvEnd.totOk, hinvEnd.lenOk, fun j hj => hinvEnd.outOk j hj hj⟩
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
  · simpa only [sF, MachineState.getReg_addCost, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne sLoop .x0 .x12 _ (by decide)] using hinvEnd.x12Ok

/-! ## 5. Evaluator Helpers (`abs`, `forallRange`, `sumRange`) & ABI Encoding/Decoding -/

private theorem eval_call_abs_i64 (fuel : Nat) (env : ExtEnv) (hdefs : env.defs = [])
    (e : ExtExpr) (n : Int) (hv : evalExtExpr (fuel + 1) env e = ExtVal.i64 n) :
    evalExtExpr (fuel + 2) env (ExtExpr.call "abs" [e]) = ExtVal.i64 (Int.ofNat n.natAbs) := by
  simp [evalExtExpr, hdefs]
  have h1 : ∀ (M : (ExtExpr → Option ExtVal) → List ExtExpr → Option (List ExtVal)),
      M (fun x => match evalExtExpr (fuel + 1) env x with | .err => none | w => some w) [e] = some [ExtVal.i64 n] →
      (match M (fun x => match evalExtExpr (fuel + 1) env x with | .err => none | w => some w) [e] with
       | none => ExtVal.err
       | some argVals => (evalExtBuiltin env "abs" argVals).getD ExtVal.err) =
        ExtVal.i64 (Int.ofNat n.natAbs) := by
    intro M hM; rw [hM]; rfl
  apply h1
  conv => lhs; whnf
  dsimp only
  rw [hv]
  rfl

private theorem forallRange_intro (F : (Nat → ExtVal) → Nat → Nat → ExtVal)
    (h0 : ∀ f cur, F f 0 cur = ExtVal.bool true)
    (hs : ∀ f k cur, F f (k + 1) cur = match f cur with
      | ExtVal.bool true => F f k (cur + 1) | ExtVal.bool false => ExtVal.bool false | _ => ExtVal.err)
    (f : Nat → ExtVal) (cnt cur : Nat)
    (hall : ∀ j, j < cnt → f (cur + j) = ExtVal.bool true) :
    F f cnt cur = ExtVal.bool true := by
  induction cnt generalizing cur with
  | zero => exact h0 f cur
  | succ k ih =>
    rw [hs]
    have hcur : f cur = ExtVal.bool true := by simpa using hall 0 (by omega)
    rw [hcur]
    exact ih (cur + 1) (fun j hj => by rw [show cur + 1 + j = cur + (j + 1) by omega]; exact hall (j + 1) (by omega))

private theorem forallRange_elim (F : (Nat → ExtVal) → Nat → Nat → ExtVal)
    (hs : ∀ f k cur, F f (k + 1) cur = match f cur with
      | ExtVal.bool true => F f k (cur + 1) | ExtVal.bool false => ExtVal.bool false | _ => ExtVal.err)
    (f : Nat → ExtVal) (cnt cur : Nat) (htrue : F f cnt cur = ExtVal.bool true) :
    ∀ j, j < cnt → f (cur + j) = ExtVal.bool true := by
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
    (F : (Nat → ExtVal) → Nat → Nat → ExtVal)
    (h0 : ∀ f cur, F f 0 cur = ExtVal.bool true)
    (hs : ∀ f k cur, F f (k + 1) cur = match f cur with
      | ExtVal.bool true => F f k (cur + 1)
      | ExtVal.bool false => ExtVal.bool false
      | _ => ExtVal.err)
    (f : Nat → ExtVal) (cnt cur : Nat)
    (hf : ∀ d, d < cnt → ∃ b : Bool, f (cur + d) = ExtVal.bool b) :
    ∃ b : Bool, F f cnt cur = ExtVal.bool b := by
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

private def isSumVal (v : ExtVal) (s : Int) : Prop :=
  v = ExtVal.i64 s ∨ (s = 0 ∧ v = ExtVal.u64 0#64)

private theorem isSumVal_add_term (acc v : ExtVal) (s : Int) (cond : Bool) (d : Int)
    (hacc : isSumVal acc s)
    (hv : v = if cond then ExtVal.i64 d else ExtVal.u64 0#64) :
    isSumVal (extEvalArithBit ExtBinOp.add acc v) (s + if cond then d else 0) := by
  rcases hacc with rfl | ⟨rfl, rfl⟩
  · cases cond
    · rw [hv]; simp [extEvalArithBit, isSumVal]
    · rw [hv]; simp [extEvalArithBit, isSumVal]
  · cases cond
    · rw [hv]; apply Or.inr; exact ⟨rfl, rfl⟩
    · rw [hv]; apply Or.inl; simp [extEvalArithBit]

private theorem isSumVal_add_old (oldT : Int) (v : ExtVal) (s : Int) (h : isSumVal v s) :
    extEvalArithBit ExtBinOp.add (ExtVal.i64 oldT) v = ExtVal.i64 (oldT + s) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · simp [extEvalArithBit]

private theorem sumRange_prefix_lemma
    (S : (Nat → ExtVal) → Nat → Nat → Option ExtVal → ExtVal)
    (h0n : ∀ f cur, S f 0 cur none = ExtVal.u64 0#64)
    (h0s : ∀ f cur a, S f 0 cur (some a) = a)
    (hs : ∀ f k cur accO, S f (k + 1) cur accO = match f cur with
      | ExtVal.err => ExtVal.err
      | v =>
        let vNorm := match v with | ExtVal.u8 b => if b < 256 then ExtVal.u64 (BitVec.ofNat 64 b) else ExtVal.err | _ => v
        match accO with
        | none => S f k (cur + 1) (some vNorm)
        | some acc => match extEvalArithBit ExtBinOp.add acc vNorm with | ExtVal.err => ExtVal.err | nxt => S f k (cur + 1) (some nxt))
    (ds : List (U64 × Int)) (targetKey : U64) (f : Nat → ExtVal)
    (hf : ∀ j (hj : j < ds.length),
      f j = if decide ((ds[j]'hj).1 = targetKey) then ExtVal.i64 (ds[j]'hj).2 else ExtVal.u64 0#64) :
    ∀ (cnt cur : Nat), cur + cnt ≤ ds.length →
      ∀ (accO : Option ExtVal) (accS : Int),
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
        have hrec := ih (cur + 1) (by omega) (some (ExtVal.u64 0#64)) 0 (Or.inr ⟨rfl, rfl⟩)
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            0 + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']; omega
        rw [harith]; exact hrec
      | some a =>
        have hnxt := isSumVal_add_term a (ExtVal.u64 0#64) accS false 0 hacc rfl
        have hnotErr : extEvalArithBit ExtBinOp.add a (ExtVal.u64 0#64) ≠ ExtVal.err := by
          rcases hnxt with h | ⟨_, h⟩ <;> (rw [h]; intro he; cases he)
        have hrec := ih (cur + 1) (by omega) (some (extEvalArithBit ExtBinOp.add a (ExtVal.u64 0#64))) accS (by simpa using hnxt)
        have hmatch : (match extEvalArithBit ExtBinOp.add a (ExtVal.u64 0#64) with
            | ExtVal.err => ExtVal.err
            | nxt => S f k (cur + 1) (some nxt)) =
            S f k (cur + 1) (some (extEvalArithBit ExtBinOp.add a (ExtVal.u64 0#64))) := by
          cases hval : extEvalArithBit ExtBinOp.add a (ExtVal.u64 0#64) with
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
        have hrec := ih (cur + 1) (by omega) (some (ExtVal.i64 (ds[cur]'hcurLt).2)) (ds[cur]'hcurLt).2 (Or.inl rfl)
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            (ds[cur]'hcurLt).2 + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']; omega
        rw [harith]; exact hrec
      | some a =>
        have hnxt := isSumVal_add_term a (ExtVal.i64 (ds[cur]'hcurLt).2) accS true (ds[cur]'hcurLt).2 hacc rfl
        have hnotErr : extEvalArithBit ExtBinOp.add a (ExtVal.i64 (ds[cur]'hcurLt).2) ≠ ExtVal.err := by
          rcases hnxt with h | ⟨_, h⟩ <;> (rw [h]; intro he; cases he)
        have hrec := ih (cur + 1) (by omega) (some (extEvalArithBit ExtBinOp.add a (ExtVal.i64 (ds[cur]'hcurLt).2)))
          (accS + (ds[cur]'hcurLt).2) (by simpa using hnxt)
        have hmatch : (match extEvalArithBit ExtBinOp.add a (ExtVal.i64 (ds[cur]'hcurLt).2) with
            | ExtVal.err => ExtVal.err
            | nxt => S f k (cur + 1) (some nxt)) =
            S f k (cur + 1) (some (extEvalArithBit ExtBinOp.add a (ExtVal.i64 (ds[cur]'hcurLt).2))) := by
          cases hval : extEvalArithBit ExtBinOp.add a (ExtVal.i64 (ds[cur]'hcurLt).2) with
          | err => exact absurd hval hnotErr
          | _ => rfl
        dsimp only; rw [hmatch]
        have harith : accS + (prefixDeltaSum ds targetKey (cur + (k + 1)) - prefixDeltaSum ds targetKey cur) =
            (accS + (ds[cur]'hcurLt).2) + (prefixDeltaSum ds targetKey (cur + 1 + k) - prefixDeltaSum ds targetKey (cur + 1)) := by
          rw [show cur + (k + 1) = cur + 1 + k by omega, hstep']; omega
        rw [harith]; exact hrec

private theorem eval_sumRange_delta (fuel : Nat) (env : ExtEnv)
    (ds : List (U64 × Int)) (hdsLen : ds.length ≤ 256) (varName : String) (hiExpr keyExpr : ExtExpr)
    (m : Nat) (hm : m ≤ ds.length) (targetKey : U64)
    (hneVar : varName ≠ "delta")
    (hdelta : env.lookup "delta" = some (ExtVal.arr (ds.map mkDeltaVal)))
    (hhi : evalExtExpr (fuel + 5) env hiExpr = ExtVal.u64 (BitVec.ofNat 64 m))
    (hkey : ∀ j : Nat, evalExtExpr (fuel + 3) (env.bind varName (ExtVal.u64 (BitVec.ofNat 64 j))) keyExpr = ExtVal.u64 targetKey) :
    isSumVal
      (evalExtExpr (fuel + 6) env
        (ExtExpr.sumRange varName (ExtExpr.u64Lit 0#64) hiExpr
          (ExtExpr.ite
            (ExtExpr.binOp ExtBinOp.eq
              (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "key")
              keyExpr)
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "diff")
            (ExtExpr.u64Lit 0#64))))
      (prefixDeltaSum ds targetKey m) := by
  have hm64 : m < 2 ^ 64 := by omega
  have hlo : evalExtExpr (fuel + 5) env (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
  have hhiNat : (BitVec.ofNat 64 m).toNat = m := Nat.mod_eq_of_lt hm64
  have hstep : ∀ j (hj : j < ds.length),
      evalExtExpr (fuel + 5) (env.bind varName (ExtVal.u64 (BitVec.ofNat 64 j)))
        (ExtExpr.ite
          (ExtExpr.binOp ExtBinOp.eq
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "key")
            keyExpr)
          (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "diff")
          (ExtExpr.u64Lit 0#64)) =
      if decide ((ds[j]'hj).1 = targetKey) then ExtVal.i64 (ds[j]'hj).2 else ExtVal.u64 0#64 := by
    intro j hj
    let envJ : ExtEnv := env.bind varName (ExtVal.u64 (BitVec.ofNat 64 j))
    have hluV : envJ.lookup varName = some (ExtVal.u64 (BitVec.ofNat 64 j)) := by
      simp [envJ, ExtEnv.bind, ExtEnv.lookup, lookupStr]
    have hluD : envJ.lookup "delta" = some (ExtVal.arr (ds.map mkDeltaVal)) := by
      have hneB : (varName == "delta") = false := beq_false_of_ne hneVar
      unfold envJ ExtEnv.bind ExtEnv.lookup
      simp only [lookupStr, List.find?_cons, hneB]
      exact hdelta
    have hj64 : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
    have hget : (ds.map mkDeltaVal)[j]? = some (mkDeltaVal (ds[j]'hj)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
    have hidx : ∀ k, evalExtExpr (k + 2) envJ (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) =
        mkDeltaVal (ds[j]'hj) := by
      intro k
      have hdE : evalExtExpr (k + 1) envJ (ExtExpr.var "delta") = ExtVal.arr (ds.map mkDeltaVal) := by
        simp [evalExtExpr, hluD]
      have hvE : evalExtExpr (k + 1) envJ (ExtExpr.var varName) = ExtVal.u64 (BitVec.ofNat 64 j) := by
        simp [evalExtExpr, hluV]
      unfold evalExtExpr
      rw [hdE, hvE]
      simp only [extValToNat?, hj64, hget]
    have hfldK : evalExtExpr (fuel + 3) envJ
        (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "key") =
        ExtVal.u64 (ds[j]'hj).1 := by
      change (match evalExtExpr (fuel + 2) envJ _ with | ExtVal.structVal _ fs => (lookupStr fs "key").getD ExtVal.err | _ => ExtVal.err) = _
      rw [hidx fuel]; rfl
    have hfldD : evalExtExpr (fuel + 4) envJ
        (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "diff") =
        ExtVal.i64 (ds[j]'hj).2 := by
      change (match evalExtExpr (fuel + 3) envJ _ with | ExtVal.structVal _ fs => (lookupStr fs "diff").getD ExtVal.err | _ => ExtVal.err) = _
      rw [hidx (fuel + 1)]; rfl
    have hcond : evalExtExpr (fuel + 4) envJ
        (ExtExpr.binOp ExtBinOp.eq
          (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var varName)) "key")
          keyExpr) =
        ExtVal.bool (decide ((ds[j]'hj).1 = targetKey)) := by
      change (match extValEqAux 32 (evalExtExpr (fuel + 3) envJ _) (evalExtExpr (fuel + 3) envJ _) with
        | some b => ExtVal.bool b | none => ExtVal.err) = _
      rw [hfldK, hkey j]
      simp only [extValEqAux]
      by_cases h : (ds[j]'hj).1 = targetKey <;> simp [h]
    change (match evalExtExpr (fuel + 4) envJ _ with
      | ExtVal.bool true => evalExtExpr (fuel + 4) envJ _
      | ExtVal.bool false => evalExtExpr (fuel + 4) envJ _
      | _ => ExtVal.err) = _
    rw [hcond]
    cases decide ((ds[j]'hj).1 = targetKey)
    · rfl
    · exact hfldD
  unfold evalExtExpr
  simp only [hlo, hhi, extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hhiNat, Nat.sub_zero]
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

private theorem hasTypeBool_i64_31_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [deltaStruct] [] 31 v ExtType.i64 = true) :
    ∃ n : Int, v = ExtVal.i64 n := by
  cases v with
  | i64 n => exact ⟨n, rfl⟩
  | _ => cases h

private theorem hasTypeBool_u64_30_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [deltaStruct] [] 30 v ExtType.u64 = true) :
    ∃ k : U64, v = ExtVal.u64 k := by
  cases v with
  | u64 k => exact ⟨k, rfl⟩
  | _ => cases h

private theorem hasTypeBool_i64_30_extract (v : ExtVal)
    (h : ExtVal.hasTypeBool [deltaStruct] [] 30 v ExtType.i64 = true) :
    ∃ n : Int, v = ExtVal.i64 n := by
  cases v with
  | i64 n => exact ⟨n, rfl⟩
  | _ => cases h

private theorem hasType_arr4_i64_extract (v : ExtVal)
    (h : ExtVal.hasType [deltaStruct] [] v (ExtType.array ExtType.i64 4 4)) :
    ∃ t0 t1 t2 t3 : Int, v = mkTotalsVal t0 t1 t2 t3 := by
  cases v with
  | arr xs =>
    match xs with
    | [x0, x1, x2, x3] =>
      have h' : x0.hasTypeBool [deltaStruct] [] 31 .i64 = true ∧
                x1.hasTypeBool [deltaStruct] [] 31 .i64 = true ∧
                x2.hasTypeBool [deltaStruct] [] 31 .i64 = true ∧
                x3.hasTypeBool [deltaStruct] [] 31 .i64 = true := by
        simpa [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] using h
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
    ExtVal.hasType [deltaStruct] [] (mkTotalsVal t0 t1 t2 t3) (ExtType.array ExtType.i64 4 4) := by
  unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
  have h0 := inI64RangeBool_of_bounds t0 (hb 0 (by decide)).1 (hb 0 (by decide)).2
  have h1 := inI64RangeBool_of_bounds t1 (hb 1 (by decide)).1 (hb 1 (by decide)).2
  have h2 := inI64RangeBool_of_bounds t2 (hb 2 (by decide)).1 (hb 2 (by decide)).2
  have h3 := inI64RangeBool_of_bounds t3 (hb 3 (by decide)).1 (hb 3 (by decide)).2
  simpa [mkTotalsVal, ExtVal.hasTypeBool] using And.intro h0 (And.intro h1 (And.intro h2 h3))

private theorem domain_extract (st : List ExtVal) (hdom : extStreamDomain targetStream st) :
    ∃ t0 t1 t2 t3 : Int,
      st = [mkTotalsVal t0 t1 t2 t3] ∧
      ∀ k < 4, -1000000000000 ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k ≤ 1000000000000 := by
  obtain ⟨_, ⟨hlen, hty⟩, hinvs⟩ := hdom
  match st with
  | [v0] =>
    have hv0 := hty 0 (by decide) (by simp)
    obtain ⟨t0, t1, t2, t3, rfl⟩ := hasType_arr4_i64_extract v0 hv0
    have hinv := hinvs _ (List.Mem.head _)
    let envI := extStreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3]
    have hlo : evalExtExpr 255 envI (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
    have hhi : evalExtExpr 255 envI (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
    change evalExtExpr (255 + 1) envI _ = ExtVal.bool true at hinv
    unfold evalExtExpr at hinv
    rw [hlo, hhi] at hinv
    simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero] at hinv
    generalize hm : (4#64 : U64).toNat = m at hinv
    have hall := forallRange_elim _ (fun _ _ _ => rfl) _ m 0 hinv
    have hm4 : m = 4 := hm.symm
    subst hm4
    refine ⟨t0, t1, t2, t3, rfl, fun k hk => ?_⟩
    have hkT := hall k hk
    simp only [Nat.zero_add] at hkT
    let envK : ExtEnv := envI.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
    have hidx : evalExtExpr 253 envK (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")) =
        ExtVal.i64 (getBucket t0 t1 t2 t3 k) := by
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> rfl
    have habs := eval_call_abs_i64 252 envK rfl _ (getBucket t0 t1 t2 t3 k) hidx
    have hmax : evalExtExpr 254 envK (ExtExpr.var "max_total") = ExtVal.i64 1000000000000 := rfl
    change extValOrd ExtBinOp.le (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) = ExtVal.bool true at hkT
    rw [habs, hmax] at hkT
    simp only [extValOrd, ExtVal.bool.injEq, decide_eq_true_eq] at hkT
    exact (int_natAbs_le_iff _ _ (by omega)).mp hkT
  | [] | _ :: _ :: _ => simp at hlen

private theorem mkTotals_domain (t0 t1 t2 t3 : Int)
    (hb : ∀ k < 4, -1000000000000 ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k ≤ 1000000000000) :
    extStreamDomain targetStream [mkTotalsVal t0 t1 t2 t3] := by
  have hb64 : ∀ k < 4, -(2 ^ 63 : Int) ≤ getBucket t0 t1 t2 t3 k ∧ getBucket t0 t1 t2 t3 k < (2 ^ 63 : Int) := by
    intro k hk; have h := hb k hk; omega
  refine ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> decide,
    ⟨rfl, fun i hi _ => by have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact mkTotals_hasType t0 t1 t2 t3 hb64⟩,
    fun inv hinv => ?_⟩
  simp only [List.mem_singleton] at hinv; subst hinv
  let envI := extStreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3]
  have hlo : evalExtExpr 255 envI (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
  have hhi : evalExtExpr 255 envI (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
  change evalExtExpr (255 + 1) envI _ = ExtVal.bool true
  unfold evalExtExpr
  rw [hlo, hhi]
  simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
  generalize hm : (4#64 : U64).toNat = m
  apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hm4 : m = 4 := hm.symm
  subst hm4
  intro k hk
  simp only [Nat.zero_add]
  let envK : ExtEnv := envI.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
  have hidx : evalExtExpr 253 envK (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")) =
      ExtVal.i64 (getBucket t0 t1 t2 t3 k) := by
    have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h4k with rfl | rfl | rfl | rfl <;> rfl
  have habs := eval_call_abs_i64 252 envK rfl _ (getBucket t0 t1 t2 t3 k) hidx
  have hmax : evalExtExpr 254 envK (ExtExpr.var "max_total") = ExtVal.i64 1000000000000 := rfl
  change extValOrd ExtBinOp.le (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) = ExtVal.bool true
  rw [habs, hmax]
  simp only [extValOrd, ExtVal.bool.injEq, decide_eq_true_eq]
  exact (int_natAbs_le_iff _ _ (by omega)).mpr (hb k hk)

private theorem deltaList_extract (xs : List ExtVal)
    (hall : xs.all (fun v => ExtVal.hasTypeBool [deltaStruct] [] 31 v (ExtType.named "DeltaEntry")) = true) :
    ∃ ds : List (U64 × Int), xs = ds.map mkDeltaVal := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hx, hrest⟩ := hall
    obtain ⟨ds, rfl⟩ := ih hrest
    cases x with
    | structVal sn fvs =>
      unfold ExtVal.hasTypeBool at hx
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

private theorem hasType_arr_delta_extract (v : ExtVal)
    (h : ExtVal.hasType [deltaStruct] [] v (ExtType.array (ExtType.named "DeltaEntry") 1 256)) :
    ∃ ds : List (U64 × Int), v = ExtVal.arr (ds.map mkDeltaVal) ∧ 1 ≤ ds.length ∧ ds.length ≤ 256 := by
  cases v with
  | arr xs =>
    have h' : (decide (1 ≤ xs.length ∧ xs.length ≤ 256) &&
               xs.all (fun x => ExtVal.hasTypeBool [deltaStruct] [] 31 x (ExtType.named "DeltaEntry"))) = true := by
      simpa [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] using h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hmin, hmax⟩, hallTy⟩ := h'
    obtain ⟨ds, rfl⟩ := deltaList_extract xs hallTy
    simp only [List.length_map] at hmin hmax
    exact ⟨ds, rfl, hmin, hmax⟩
  | _ => cases h

private theorem inputs_extract (t0 t1 t2 t3 : Int) (inp : List ExtVal)
    (hadm : extStreamInputsAdmissible targetStream [mkTotalsVal t0 t1 t2 t3] inp none) :
    ∃ ds : List (U64 × Int),
      inp = [ExtVal.arr (ds.map mkDeltaVal)] ∧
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
    let paramBs := evalExtParams targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envReq : ExtEnv :=
      { locals := [("delta", ExtVal.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        oldVars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    have hreq0 := hreqs (targetStream.requires[0]'(by decide)) (by simp)
    have hreq1 := hreqs (targetStream.requires[1]'(by decide)) (by simp)
    have hreq2 := hreqs (targetStream.requires[2]'(by decide)) (by simp)
    dsimp only [targetStream, List.getElem_cons_zero, List.getElem_cons_succ] at hreq0 hreq1 hreq2
    -- Extract req 0: key < 4
    have hkeys : ∀ (i : Nat) (hi : i < ds.length), (ds[i]'hi).1.toNat < 4 := by
      have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalExtExpr, envReq, ExtEnv.lookup, lookupStr]
      change evalExtExpr (255 + 1) envReq _ = ExtVal.bool true at hreq0
      unfold evalExtExpr at hreq0
      rw [hlo, hhi] at hreq0
      have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero] at hreq0
      have hall := forallRange_elim _ (fun _ _ _ => rfl) _ ds.length 0 hreq0
      intro i hi
      have hiT := hall i hi
      simp only [Nat.zero_add] at hiT
      let envI : ExtEnv := envReq.bind "i" (ExtVal.u64 (BitVec.ofNat 64 i))
      have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      have hfldK : evalExtExpr 254 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key") =
          ExtVal.u64 (ds[i]'hi).1 := by
        simp [evalExtExpr, envI, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, mkDeltaVal]
      have hbuck : evalExtExpr 254 envI (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
      change extValOrd ExtBinOp.lt (evalExtExpr 254 envI _) (evalExtExpr 254 envI _) = ExtVal.bool true at hiT
      rw [hfldK, hbuck] at hiT
      simp only [extValOrd, ExtVal.bool.injEq, decide_eq_true_eq, show (4#64 : U64).toNat = 4 from rfl] at hiT
      exact Int.ofNat_lt.mp hiT
    -- Extract req 1: |diff| <= 10^6
    have hdiffs : ∀ (i : Nat) (hi : i < ds.length), -1000000 ≤ (ds[i]'hi).2 ∧ (ds[i]'hi).2 ≤ 1000000 := by
      have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalExtExpr, envReq, ExtEnv.lookup, lookupStr]
      change evalExtExpr (255 + 1) envReq _ = ExtVal.bool true at hreq1
      unfold evalExtExpr at hreq1
      rw [hlo, hhi] at hreq1
      have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero] at hreq1
      have hall := forallRange_elim _ (fun _ _ _ => rfl) _ ds.length 0 hreq1
      intro i hi
      have hiT := hall i hi
      simp only [Nat.zero_add] at hiT
      let envI : ExtEnv := envReq.bind "i" (ExtVal.u64 (BitVec.ofNat 64 i))
      have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      have hfldD : evalExtExpr 253 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff") =
          ExtVal.i64 (ds[i]'hi).2 := by
        simp [evalExtExpr, envI, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, mkDeltaVal]
      have habs := eval_call_abs_i64 252 envI rfl _ (ds[i]'hi).2 hfldD
      have hmaxD : evalExtExpr 254 envI (ExtExpr.var "max_diff") = ExtVal.i64 1000000 := rfl
      change extValOrd ExtBinOp.le (evalExtExpr 254 envI _) (evalExtExpr 254 envI _) = ExtVal.bool true at hiT
      rw [habs, hmaxD] at hiT
      simp only [extValOrd, ExtVal.bool.injEq, decide_eq_true_eq] at hiT
      exact (int_natAbs_le_iff _ _ (by omega)).mp hiT
    -- Extract req 2: |old(totals[k]) + sum| <= 10^12
    have hfinal : ∀ k < 4, -1000000000000 ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
        totalsAt t0 t1 t2 t3 ds ds.length k ≤ 1000000000000 := by
      have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
      change evalExtExpr (255 + 1) envReq _ = ExtVal.bool true at hreq2
      unfold evalExtExpr at hreq2
      rw [hlo, hhi] at hreq2
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero] at hreq2
      generalize hm : (4#64 : U64).toNat = m at hreq2
      have hall := forallRange_elim _ (fun _ _ _ => rfl) _ m 0 hreq2
      have hm4 : m = 4 := hm.symm
      subst hm4
      intro k hk
      have hkT := hall k hk
      simp only [Nat.zero_add] at hkT
      let envK : ExtEnv := envReq.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
      have holdK : evalExtExpr 252 envK (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k"))) =
          ExtVal.i64 (getBucket t0 t1 t2 t3 k) := by
        have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases h4k with rfl | rfl | rfl | rfl <;> rfl
      have hsumK := eval_sumRange_delta 246 envK ds hmax "i" (ExtExpr.len (ExtExpr.var "delta")) (ExtExpr.var "k")
        ds.length (Nat.le_refl _) (BitVec.ofNat 64 k) (by decide)
        (by simp [envK, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr])
        (by simp [evalExtExpr, envK, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr])
        (fun _ => rfl)
      have haddK : evalExtExpr 253 envK
          (ExtExpr.binOp ExtBinOp.add
            (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
            (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
              (ExtExpr.ite
                (ExtExpr.binOp ExtBinOp.eq
                  (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                  (ExtExpr.var "k"))
                (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
                (ExtExpr.u64Lit 0#64)))) =
          ExtVal.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
        change extEvalArithBit ExtBinOp.add (evalExtExpr 252 envK _) (evalExtExpr 252 envK _) = _
        rw [holdK]
        exact isSumVal_add_old _ _ _ hsumK
      have habs := eval_call_abs_i64 252 envK rfl _ (totalsAt t0 t1 t2 t3 ds ds.length k) haddK
      have hmaxT : evalExtExpr 254 envK (ExtExpr.var "max_total") = ExtVal.i64 1000000000000 := rfl
      change extValOrd ExtBinOp.le (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) = ExtVal.bool true at hkT
      rw [habs, hmaxT] at hkT
      simp only [extValOrd, ExtVal.bool.injEq, decide_eq_true_eq] at hkT
      exact (int_natAbs_le_iff _ _ (by omega)).mp hkT
    exact ⟨ds, rfl, hmin, hmax, hkeys, hdiffs, hfinal⟩
  | [] | _ :: _ :: _ => simp at hlen

private theorem encodeDelta_eq (ds : List (U64 × Int)) :
    ((ds.map mkDeltaVal).map (encodeExtValAux [deltaStruct] [] 31 (ExtType.named "DeltaEntry"))).flatten =
      encodeDeltaWords ds := by
  induction ds with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk k d =>
      simp only [List.map_cons, List.flatten_cons, encodeDeltaWords, ih]
      rfl

private theorem initV3StreamState_eq (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) :
    initExtStreamState targetStream candidateWords [mkTotalsVal t0 t1 t2 t3] [ExtVal.arr (ds.map mkDeltaVal)] none =
      { initMachineState candidateWords
        ([I64.ofSignedInt t0, I64.ofSignedInt t1, I64.ofSignedInt t2, I64.ofSignedInt t3,
          BitVec.ofNat 64 ds.length] ++ encodeDeltaWords ds)
        0#64 4#64 (BitVec.ofNat 64 (1 + 2 * ds.length)) 0#64 with ramEnd := 0x40030000#64 } := by
  unfold initExtStreamState encodeExtState encodeExtChunk encodeExtVal EXT_TYPE_FUEL
  have hst : encodeExtValAux [deltaStruct] [] 32 (ExtType.array ExtType.i64 4 4) (mkTotalsVal t0 t1 t2 t3) =
      [I64.ofSignedInt t0, I64.ofSignedInt t1, I64.ofSignedInt t2, I64.ofSignedInt t3] := rfl
  have hch : encodeExtValAux [deltaStruct] [] 32 (ExtType.array (ExtType.named "DeltaEntry") 1 256)
      (ExtVal.arr (ds.map mkDeltaVal)) = BitVec.ofNat 64 ds.length :: encodeDeltaWords ds := by
    unfold encodeExtValAux
    simp only [show (1 == 256) = false by decide, Bool.false_eq_true, ↓reduceIte, List.length_map, encodeDelta_eq]
  have hlenEq : 2 * ds.length + 1 = 1 + 2 * ds.length := by omega
  simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.flatten_cons, List.flatten_nil,
             List.append_nil, hst, hch, List.length_cons, List.length_nil, encodeDeltaWords_length, hlenEq]
  rfl

private theorem decode_arr4_i64_mem (m : Word → BitVec 8) (fuel : Nat) :
    decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 2) (ExtType.array ExtType.i64 4 4) 0 =
      some (mkTotalsVal
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0))))
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1))))
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2))))
        (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)))), 4) := rfl

private theorem decode_deltaEntry_mem (m : Word → BitVec 8) (fuel off : Nat)
    (h1 : off < EXT_STREAM_OUT_MAX_WORDS) (h2 : off + 1 < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 2) (ExtType.named "DeltaEntry") off =
      some (mkDeltaVal (
        readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)),
        I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))))), off + 2) := by
  have hu : decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) ExtType.u64 off =
      some (ExtVal.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) := by
    unfold decodeExtValFromMemAux
    change (if (true && decide (off < EXT_STREAM_OUT_MAX_WORDS)) = true then _ else none) = _
    simp [h1]
  have hi : decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) ExtType.i64 (off + 1) =
      some (ExtVal.i64 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))))), off + 2) := by
    unfold decodeExtValFromMemAux
    change (if (true && decide (off + 1 < EXT_STREAM_OUT_MAX_WORDS)) = true then _ else none) = _
    simp [h2]
  have h2f : ∀ (DF : (ExtType → Nat → Option (ExtVal × Nat)) → List (String × ExtType) → Nat → Option (List (String × ExtVal) × Nat)),
      (∀ f cur, DF f [] cur = some ([], cur)) →
      (∀ f nm ty rest cur v cur' fs fin, f ty cur = some (v, cur') → DF f rest cur' = some (fs, fin) →
        DF f ((nm, ty) :: rest) cur = some ((nm, v) :: fs, fin)) →
      Option.map (fun p : List (String × ExtVal) × Nat => (ExtVal.structVal "DeltaEntry" p.1, p.2))
        (DF (decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1))
          [("key", ExtType.u64), ("diff", ExtType.i64)] off) =
        some (mkDeltaVal (
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)),
          I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))))), off + 2) := by
    intro DF hz hs
    have hrest := hs _ "diff" ExtType.i64 [] (off + 1) _ (off + 2) [] (off + 2) hi (hz _ (off + 2))
    have hfull := hs _ "key" ExtType.u64 [("diff", ExtType.i64)] off _ (off + 1) _ (off + 2) hu hrest
    rw [hfull]; rfl
  unfold decodeExtValFromMemAux
  change (if false = true then none
    else Option.map (fun p : List (String × ExtVal) × Nat => (ExtVal.structVal "DeltaEntry" p.1, p.2)) _) = _
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply h2f
  · intro _ _; rfl
  · intro f nm ty rest cur v cur' fs fin h1' h2'
    conv => lhs; whnf
    rw [h1']; dsimp only; rw [h2']

private theorem decode_vals_cons_mem (m : Word → BitVec 8) (ty : ExtType) (rest : List ExtType) (off : Nat) :
    decodeExtValsFromMem [deltaStruct] [] OUT_BASE m (ty :: rest) off EXT_STREAM_OUT_MAX_WORDS =
      match decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL ty off with
      | none => none
      | some (v, off') =>
        match decodeExtValsFromMem [deltaStruct] [] OUT_BASE m rest off' EXT_STREAM_OUT_MAX_WORDS with
        | none => none
        | some (vs, fin) => some (v :: vs, fin) := rfl

private theorem decode_vals_step_mem (m : Word → BitVec 8) (ty : ExtType) (rest : List ExtType)
    (off off' fin : Nat) (v : ExtVal) (vs : List ExtVal)
    (h1 : decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL ty off = some (v, off'))
    (h2 : decodeExtValsFromMem [deltaStruct] [] OUT_BASE m rest off' EXT_STREAM_OUT_MAX_WORDS = some (vs, fin)) :
    decodeExtValsFromMem [deltaStruct] [] OUT_BASE m (ty :: rest) off EXT_STREAM_OUT_MAX_WORDS = some (v :: vs, fin) := by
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
    let outVals := [ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)]
    decodeExtStateFromMem targetStream.structs targetStream.enums targetStream.states OUT_BASE m EXT_STREAM_OUT_MAX_WORDS = some (postSt, 4) ∧
    decodeExtValsFromMem targetStream.structs targetStream.enums OUT_BASE m (targetStream.outputs.map (·.ty)) 4 EXT_STREAM_OUT_MAX_WORDS =
      some (outVals, 5 + 2 * ds.length) := by
  intro postSt outVals
  -- Part 1: decode 4 totals words at offset 0..3 via 1-line rfl lemma!
  have hdTot : decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (ExtType.array ExtType.i64 4 4) 0 =
      some (mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                        (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3), 4) := by
    rw [show EXT_TYPE_FUEL = 30 + 2 from rfl, decode_arr4_i64_mem,
        hmTot 0 (by decide), hmTot 1 (by decide), hmTot 2 (by decide), hmTot 3 (by decide),
        i64_roundtrip _ (htotB 0 (by decide)).1 (htotB 0 (by decide)).2,
        i64_roundtrip _ (htotB 1 (by decide)).1 (htotB 1 (by decide)).2,
        i64_roundtrip _ (htotB 2 (by decide)).1 (htotB 2 (by decide)).2,
        i64_roundtrip _ (htotB 3 (by decide)).1 (htotB 3 (by decide)).2]
  -- Part 2: decode each DeltaEntry at offset 5 + 2*j
  have hdEntry : ∀ (j : Nat) (hj : j < ds.length),
      decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS 31 (ExtType.named "DeltaEntry") (5 + 2 * j) =
        some (mkDeltaVal (outEntryAt t0 t1 t2 t3 ds j hj), 5 + 2 * (j + 1)) := by
    intro j hj
    have hb1 : 5 + 2 * j < EXT_STREAM_OUT_MAX_WORDS := by unfold EXT_STREAM_OUT_MAX_WORDS; omega
    have hb2 : 5 + 2 * j + 1 < EXT_STREAM_OUT_MAX_WORDS := by unfold EXT_STREAM_OUT_MAX_WORDS; omega
    rw [show (31 : Nat) = 29 + 2 from rfl, decode_deltaEntry_mem m 29 (5 + 2 * j) hb1 hb2,
        (hmOut j hj).1, show 5 + 2 * j + 1 = 6 + 2 * j by omega, (hmOut j hj).2,
        i64_roundtrip _ (houtB j hj).1 (houtB j hj).2, show 5 + 2 * j + 2 = 5 + 2 * (j + 1) by omega]
    rfl
  -- Part 3: decode array of n DeltaEntry elements starting at offset 4 (symbolic fuel lemma!)
  have hdArrAux : ∀ (fuel : Nat),
      (∀ (j : Nat) (hj : j < ds.length),
        decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS fuel (ExtType.named "DeltaEntry") (5 + 2 * j) =
          some (mkDeltaVal (outEntryAt t0 t1 t2 t3 ds j hj), 5 + 2 * (j + 1))) →
      decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1)
        (ExtType.array (ExtType.named "DeltaEntry") 1 256) 4 =
        some (ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal), 5 + 2 * ds.length) := by
    intro fuel hEntryF
    have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
    have hseqN : ∀ (D : (Nat → Option (ExtVal × Nat)) → Nat → Nat → Option (List ExtVal × Nat)),
        (∀ f cur, D f 0 cur = some ([], cur)) →
        (∀ f k cur v cur' vs fin, f cur = some (v, cur') → D f k cur' = some (vs, fin) →
          D f (k + 1) cur = some (v :: vs, fin)) →
        ∀ (cnt j : Nat), j + cnt = ds.length →
          D (decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS fuel (ExtType.named "DeltaEntry")) cnt (5 + 2 * j) =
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
    have hwrap : ∀ (D : (Nat → Option (ExtVal × Nat)) → Nat → Nat → Option (List ExtVal × Nat)),
        (∀ f cur, D f 0 cur = some ([], cur)) →
        (∀ f k cur v cur' vs fin, f cur = some (v, cur') → D f k cur' = some (vs, fin) →
          D f (k + 1) cur = some (v :: vs, fin)) →
        (let n := (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 4))).toNat
         if decide (1 ≤ n) && decide (n ≤ 256) then
           (D (decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS fuel (ExtType.named "DeltaEntry")) n (4 + 1)).map
             (fun p => (ExtVal.arr p.1, p.2))
         else none) =
        some (ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal), 5 + 2 * ds.length) := by
      intro D hz hs
      dsimp only
      rw [hmLen, hlen64]
      simp only [hmin, hmax, decide_true, Bool.and_self, ↓reduceIte]
      have hmain := hseqN D hz hs ds.length 0 (by omega)
      simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero] at hmain
      rw [show (4 + 1 : Nat) = 5 by decide, hmain]; rfl
    unfold decodeExtValFromMemAux
    change (if false = true then none
      else if false = true then _
      else if true = true then
        let n := (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 4))).toNat
        if (decide (1 ≤ n) && decide (n ≤ 256)) = true then
          Option.map (fun p : List ExtVal × Nat => (ExtVal.arr p.1, p.2)) _
        else none
      else none) = _
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hwrap
    · intro _ _; rfl
    · intro f k cur v cur' vs fin h1 h2
      conv => lhs; whnf
      rw [h1]; dsimp only; rw [h2]
  have hdArr : decodeExtValFromMemAux [deltaStruct] [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL
      (ExtType.array (ExtType.named "DeltaEntry") 1 256) 4 =
      some (ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal), 5 + 2 * ds.length) :=
    hdArrAux 31 hdEntry
  have hnil4 : decodeExtValsFromMem [deltaStruct] [] OUT_BASE m [] 4 EXT_STREAM_OUT_MAX_WORDS = some ([], 4) := rfl
  have hnilN : decodeExtValsFromMem [deltaStruct] [] OUT_BASE m [] (5 + 2 * ds.length) EXT_STREAM_OUT_MAX_WORDS = some ([], 5 + 2 * ds.length) := rfl
  refine ⟨?_, ?_⟩
  · exact decode_vals_step_mem m _ [] 0 4 4 _ [] hdTot hnil4
  · exact decode_vals_step_mem m _ [] 4 (5 + 2 * ds.length) (5 + 2 * ds.length) _ [] hdArr hnilN

private theorem out_hasType (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hmin : 1 ≤ ds.length) (hmax : ds.length ≤ 256)
    (houtB : ∀ (j : Nat) (hj : j < ds.length),
      -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat ∧
      totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat < (2 ^ 63 : Int)) :
    extDeclsMatchVals targetStream.structs targetStream.enums targetStream.outputs
      [ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)] := by
  refine ⟨rfl, fun i hi _ => ?_⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  dsimp only [List.getElem_cons_zero]
  unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
  simp only [List.length_map, show (outListOf t0 t1 t2 t3 ds).length = ds.length by simp [outListOf],
             hmin, hmax, and_self, decide_true, Bool.true_and, List.all_map]
  rw [List.all_eq_true]
  intro p hp
  simp only [outListOf, List.mem_map] at hp
  obtain ⟨⟨j, hj⟩, _, rfl⟩ := hp
  have hb := inI64RangeBool_of_bounds _ (houtB j hj).1 (houtB j hj).2
  simpa [Function.comp, outEntryAt, mkDeltaVal, ExtVal.hasTypeBool, allZip2] using hb

private theorem streamStepValid_ok (t0 t1 t2 t3 : Int) (ds : List (U64 × Int))
    (hmin : 1 ≤ ds.length) (hmax : ds.length ≤ 256)
    (hkeys : ∀ (i : Nat) (hi : i < ds.length), (ds[i]'hi).1.toNat < 4)
    (htotB : ∀ k < 4, -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds ds.length k ∧
                      totalsAt t0 t1 t2 t3 ds ds.length k < (2 ^ 63 : Int))
    (houtB : ∀ (j : Nat) (hj : j < ds.length),
      -(2 ^ 63 : Int) ≤ totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat ∧
      totalsAt t0 t1 t2 t3 ds (j + 1) (ds[j]'hj).1.toNat < (2 ^ 63 : Int)) :
    let postSt :=
      [mkTotalsVal (totalsAt t0 t1 t2 t3 ds ds.length 0) (totalsAt t0 t1 t2 t3 ds ds.length 1)
                   (totalsAt t0 t1 t2 t3 ds ds.length 2) (totalsAt t0 t1 t2 t3 ds ds.length 3)]
    let outVals := [ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)]
    extStreamStepValid targetStream [mkTotalsVal t0 t1 t2 t3] [ExtVal.arr (ds.map mkDeltaVal)] postSt outVals none [] := by
  intro postSt outVals
  have hpostTy : extStatesMatchVals targetStream.structs targetStream.enums targetStream.states postSt := by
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
  refine ⟨hpostTy, out_hasType t0 t1 t2 t3 ds hmin hmax houtB, ?_, Or.inl ⟨rfl, rfl⟩⟩
  let paramBs := evalExtParams targetStream.structs targetStream.enums targetStream.defs targetStream.params
  let envEns : ExtEnv :=
    { locals := [("out", ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)),
                 ("delta", ExtVal.arr (ds.map mkDeltaVal))]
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
    have h1 : evalExtExpr 255 envEns (ExtExpr.len (ExtExpr.var "out")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalExtExpr, envEns, ExtEnv.lookup, lookupStr, hlenOut]
    have h2 : evalExtExpr 255 envEns (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalExtExpr, envEns, ExtEnv.lookup, lookupStr]
    change (match extValEqAux 32 (evalExtExpr 255 envEns _) (evalExtExpr 255 envEns _) with
      | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
    rw [h1, h2]; simp [extValEqAux]
  · -- Ensure 2: forall i in 0..len(delta): out[i].key == delta[i].key
    have hlo : evalExtExpr 255 envEns (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
    have hhi : evalExtExpr 255 envEns (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalExtExpr, envEns, ExtEnv.lookup, lookupStr]
    change evalExtExpr (255 + 1) envEns _ = ExtVal.bool true
    unfold evalExtExpr
    rw [hlo, hhi]
    simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
    apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
    intro i hi
    simp only [Nat.zero_add]
    let envI : ExtEnv := envEns.bind "i" (ExtVal.u64 (BitVec.ofNat 64 i))
    have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have hok : evalExtExpr 254 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "out") (ExtExpr.var "i")) "key") =
        ExtVal.u64 (ds[i]'hi).1 := by
      simp [evalExtExpr, envI, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, outListOf, outEntryAt, mkDeltaVal]
    have hdk : evalExtExpr 254 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key") =
        ExtVal.u64 (ds[i]'hi).1 := by
      simp [evalExtExpr, envI, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, mkDeltaVal]
    change (match extValEqAux 32 (evalExtExpr 254 envI _) (evalExtExpr 254 envI _) with
      | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
    rw [hok, hdk]; simp [extValEqAux]
  · -- Ensure 3: forall i in 0..len(delta): out[i].diff == old(totals[delta[i].key]) + sum j in 0..(i+1): ...
    have hlo : evalExtExpr 255 envEns (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
    have hhi : evalExtExpr 255 envEns (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
      simp [evalExtExpr, envEns, ExtEnv.lookup, lookupStr]
    change evalExtExpr (255 + 1) envEns _ = ExtVal.bool true
    unfold evalExtExpr
    rw [hlo, hhi]
    simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
    apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
    intro i hi
    simp only [Nat.zero_add]
    let envI : ExtEnv := envEns.bind "i" (ExtVal.u64 (BitVec.ofNat 64 i))
    have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have hkiLt : (ds[i]'hi).1.toNat < 4 := hkeys i hi
    have hod : evalExtExpr 254 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "out") (ExtExpr.var "i")) "diff") =
        ExtVal.i64 (totalsAt t0 t1 t2 t3 ds (i + 1) (ds[i]'hi).1.toNat) := by
      simp [evalExtExpr, envI, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, outListOf, outEntryAt, mkDeltaVal]
    have hold : evalExtExpr 253 envI
        (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals")
          (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key"))) =
        ExtVal.i64 (getBucket t0 t1 t2 t3 (ds[i]'hi).1.toNat) := by
      let envOld : ExtEnv := envI.toOld
      have hluT : envOld.lookup "totals" = some (mkTotalsVal t0 t1 t2 t3) := rfl
      have hluD : envOld.lookup "delta" = some (ExtVal.arr (ds.map mkDeltaVal)) := rfl
      have hluI : envOld.lookup "i" = some (ExtVal.u64 (BitVec.ofNat 64 i)) := rfl
      have hdk : evalExtExpr 251 envOld
          (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key") =
          ExtVal.u64 (ds[i]'hi).1 := by
        have hdE : evalExtExpr 249 envOld (ExtExpr.var "delta") = ExtVal.arr (ds.map mkDeltaVal) := by
          simp only [evalExtExpr, hluD]
        have hiE : evalExtExpr 249 envOld (ExtExpr.var "i") = ExtVal.u64 (BitVec.ofNat 64 i) := by
          simp only [evalExtExpr, hluI]
        have hidx : evalExtExpr 250 envOld (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) =
            mkDeltaVal (ds[i]'hi) := by
          unfold evalExtExpr; rw [hdE, hiE]
          have hget : (ds.map mkDeltaVal)[i]? = some (mkDeltaVal (ds[i]'hi)) := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
          simp only [extValToNat?, hi64, hget]
        change (match evalExtExpr 250 envOld _ with
          | ExtVal.structVal _ fs => (lookupStr fs "key").getD ExtVal.err | _ => ExtVal.err) = _
        rw [hidx]; rfl
      change evalExtExpr 252 envOld (ExtExpr.index (ExtExpr.var "totals") _) = _
      have htot : evalExtExpr 251 envOld (ExtExpr.var "totals") = mkTotalsVal t0 t1 t2 t3 := by
        simp [evalExtExpr, hluT]
      unfold evalExtExpr
      rw [htot, hdk]
      simp only [extValToNat?]
      have h4 : (ds[i]'hi).1.toNat = 0 ∨ (ds[i]'hi).1.toNat = 1 ∨ (ds[i]'hi).1.toNat = 2 ∨ (ds[i]'hi).1.toNat = 3 := by omega
      rcases h4 with h | h | h | h <;> simp [h, mkTotalsVal, getBucket]
    have hhiJ : evalExtExpr 252 envI (ExtExpr.binOp ExtBinOp.add (ExtExpr.var "i") (ExtExpr.u64Lit 1#64)) =
        ExtVal.u64 (BitVec.ofNat 64 (i + 1)) := by
      have h1 : evalExtExpr 251 envI (ExtExpr.var "i") = ExtVal.u64 (BitVec.ofNat 64 i) := rfl
      have h2 : evalExtExpr 251 envI (ExtExpr.u64Lit 1#64) = ExtVal.u64 1#64 := rfl
      change extEvalArithBit ExtBinOp.add (evalExtExpr 251 envI _) (evalExtExpr 251 envI _) = _
      rw [h1, h2]
      change ExtVal.u64 (BitVec.ofNat 64 i + 1#64) = _
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsumJ := eval_sumRange_delta 247 envI ds hmax "j"
      (ExtExpr.binOp ExtBinOp.add (ExtExpr.var "i") (ExtExpr.u64Lit 1#64))
      (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
      (i + 1) (by omega) (ds[i]'hi).1 (by decide)
      (by simp [envI, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr]) hhiJ
      (fun j => by simp [evalExtExpr, envI, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, mkDeltaVal])
    have hrhs : evalExtExpr 254 envI
        (ExtExpr.binOp ExtBinOp.add
          (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals")
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")))
          (ExtExpr.sumRange "j" (ExtExpr.u64Lit 0#64)
            (ExtExpr.binOp ExtBinOp.add (ExtExpr.var "i") (ExtExpr.u64Lit 1#64))
            (ExtExpr.ite
              (ExtExpr.binOp ExtBinOp.eq
                (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "j")) "key")
                (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key"))
              (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "j")) "diff")
              (ExtExpr.u64Lit 0#64)))) =
        ExtVal.i64 (totalsAt t0 t1 t2 t3 ds (i + 1) (ds[i]'hi).1.toNat) := by
      change extEvalArithBit ExtBinOp.add (evalExtExpr 253 envI _) (evalExtExpr 253 envI _) = _
      rw [hold]
      have hbv : BitVec.ofNat 64 (ds[i]'hi).1.toNat = (ds[i]'hi).1 := BitVec.eq_of_toNat_eq (by simp)
      simpa [totalsAt, hbv] using isSumVal_add_old _ _ _ hsumJ
    change (match extValEqAux 32 (evalExtExpr 254 envI _) (evalExtExpr 254 envI _) with
      | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
    rw [hod, hrhs]; simp [extValEqAux]
  · -- Ensure 4: forall k in 0..buckets: totals[k] == old(totals[k]) + sum i in 0..len(delta): ...
    have hlo : evalExtExpr 255 envEns (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
    have hhi : evalExtExpr 255 envEns (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
    change evalExtExpr (255 + 1) envEns _ = ExtVal.bool true
    unfold evalExtExpr
    rw [hlo, hhi]
    simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
    generalize hm : (4#64 : U64).toNat = m
    apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
    have hm4 : m = 4 := hm.symm
    subst hm4
    intro k hk
    simp only [Nat.zero_add]
    let envK : ExtEnv := envEns.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
    have hnewK : evalExtExpr 254 envK (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")) =
        ExtVal.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> rfl
    have holdK : evalExtExpr 253 envK (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k"))) =
        ExtVal.i64 (getBucket t0 t1 t2 t3 k) := by
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> rfl
    have hsumK := eval_sumRange_delta 247 envK ds hmax "i" (ExtExpr.len (ExtExpr.var "delta")) (ExtExpr.var "k")
      ds.length (Nat.le_refl _) (BitVec.ofNat 64 k) (by decide)
      (by simp [envK, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr])
      (by simp [evalExtExpr, envK, envEns, ExtEnv.bind, ExtEnv.lookup, lookupStr])
      (fun _ => rfl)
    have hrhs : evalExtExpr 254 envK
        (ExtExpr.binOp ExtBinOp.add
          (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
          (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
            (ExtExpr.ite
              (ExtExpr.binOp ExtBinOp.eq
                (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                (ExtExpr.var "k"))
              (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
              (ExtExpr.u64Lit 0#64)))) =
        ExtVal.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
      change extEvalArithBit ExtBinOp.add (evalExtExpr 253 envK _) (evalExtExpr 253 envK _) = _
      rw [holdK]
      exact isSumVal_add_old _ _ _ hsumK
    change (match extValEqAux 32 (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) with
      | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
    rw [hnewK, hrhs]; simp [extValEqAux]

/-! ## 7. Main Theorems: `TotalCorrectExtSpec`, `WithinBudgetExtSpec`, `NonVacuousExt` -/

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
    extStreamInitState targetStream = some [mkTotalsVal 0 0 0 0] := by
  have hty : ExtVal.hasTypeBool [deltaStruct] [] EXT_TYPE_FUEL (mkTotalsVal 0 0 0 0) (ExtType.array ExtType.i64 4 4) = true :=
    mkTotals_hasType 0 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  unfold extStreamInitState
  change (if ExtVal.hasTypeBool [deltaStruct] [] EXT_TYPE_FUEL (mkTotalsVal 0 0 0 0) (ExtType.array ExtType.i64 4 4) = true
          then some [mkTotalsVal 0 0 0 0] else none) = some [mkTotalsVal 0 0 0 0]
  rw [hty]; rfl

private theorem decodeV3StreamOut_of_parts (d : ExtStreamSpec) (s' : MachineState)
    (postSt outVals : List ExtVal) (off1 off2 : Nat)
    (h1 : decodeExtStateFromMem d.structs d.enums d.states OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS = some (postSt, off1))
    (h2 : decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) off1 EXT_STREAM_OUT_MAX_WORDS = some (outVals, off2)) :
    decodeExtStreamOut d s' = some (postSt, outVals) := by
  unfold decodeExtStreamOut
  rw [h1]; dsimp only; rw [h2]

private theorem dbsp_total_correct_aux :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec targetSpec candidateWords candidateCostBound := by
  have hinitSt : extStreamInitState targetStream = some [mkTotalsVal 0 0 0 0] := streamInitState_eq
  have hdomInit : extStreamDomain targetStream [mkTotalsVal 0 0 0 0] :=
    mkTotals_domain 0 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  refine totalCorrectExtSpec_stream_of_noSeed (by decide) (by decide) rfl rfl
    ⟨[mkTotalsVal 0 0 0 0], hinitSt, hdomInit⟩ candidateWords_noSeed
    (extStreamHyperObligation_of_noSeed candidateWords_noSeed trivial (fun _ h => nomatch h)) ?_
  intro st inp hdom hadm
  obtain ⟨t0, t1, t2, t3, rfl, htB⟩ := domain_extract st hdom
  obtain ⟨ds, rfl, hmin, hmax, hkeys, hdiffs, hfinal⟩ := inputs_extract t0 t1 t2 t3 inp hadm
  obtain ⟨sF, hstep, hpF, hcoF, hx12F, hmTot, hmLen, hmOut⟩ := exec_full t0 t1 t2 t3 ds hmin hmax hkeys
  have hstep' : stepN (13 * ds.length + 13)
      (initExtStreamState targetStream candidateWords [mkTotalsVal t0 t1 t2 t3] [ExtVal.arr (ds.map mkDeltaVal)] none) =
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
  have hsz : extStreamInputSize targetStream [ExtVal.arr (ds.map mkDeltaVal)] = ds.length := by
    change (ds.map mkDeltaVal).length = ds.length
    exact List.length_map mkDeltaVal
  have hcostLe : sF.cost.le (candidateCostBound.eval (extStreamInputSize targetStream [ExtVal.arr (ds.map mkDeltaVal)])) := by
    rw [hcoF, hsz]
    have h10 : (1 == 0) = false := rfl
    unfold CostVec.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv, h10, Bool.false_eq_true, ↓reduceIte,
                  Nat.zero_mul, Nat.add_zero]; omega)
  have hpostDom : extStreamDomain targetStream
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
    [ExtVal.arr ((outListOf t0 t1 t2 t3 ds).map mkDeltaVal)],
    hstep', hpF, hcostLe, (by rw [hx12F]; decide), (fun _ => hx12F),
    decodeV3StreamOut_of_parts targetStream sF _ _ 4 (5 + 2 * ds.length) hdec.1 hdec.2,
    hpostDom, by rw [hx12F]; exact streamStepValid_ok t0 t1 t2 t3 ds hmin hmax hkeys htotB64 houtB64⟩

private theorem dbsp_budget_ok_aux :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec targetSpec targetDeploy candidateCostBound := by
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
    evalExtPredTotal (extStreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3])
      (targetStream.invariants[0]'(by decide)) := by
  let envI := extStreamStateEnv targetStream [mkTotalsVal t0 t1 t2 t3]
  have hlo : evalExtExpr 255 envI (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
  have hhi : evalExtExpr 255 envI (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
  have hev : ∃ b : Bool, evalExtExpr 256 envI (targetStream.invariants[0]'(by decide)) = ExtVal.bool b := by
    change ∃ b : Bool, evalExtExpr (255 + 1) envI
      (ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.var "buckets")
        (ExtExpr.binOp ExtBinOp.le
          (ExtExpr.call "abs" [ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")])
          (ExtExpr.var "max_total"))) = ExtVal.bool b
    unfold evalExtExpr
    rw [hlo, hhi]
    simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
    generalize hm : (4#64 : U64).toNat = m
    have hm4 : m = 4 := hm.symm; subst hm4
    exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ 4 0
      (fun k hk => by
        simp only [Nat.zero_add]
        let envK : ExtEnv := envI.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
        have hidx : evalExtExpr 253 envK (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")) =
            ExtVal.i64 (getBucket t0 t1 t2 t3 k) := by
          have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases h4k with rfl | rfl | rfl | rfl <;> rfl
        have habs := eval_call_abs_i64 252 envK rfl _ (getBucket t0 t1 t2 t3 k) hidx
        have hmax : evalExtExpr 254 envK (ExtExpr.var "max_total") = ExtVal.i64 1000000000000 := rfl
        refine ⟨decide (Int.ofNat (getBucket t0 t1 t2 t3 k).natAbs ≤ 1000000000000), ?_⟩
        change extValOrd ExtBinOp.le (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) = _
        rw [habs, hmax]; rfl)
  obtain ⟨b, hb⟩ := hev
  unfold evalExtPredTotal
  cases b with
  | true => exact Or.inl hb
  | false => exact Or.inr hb

private theorem req_total_bool (t0 t1 t2 t3 : Int) (ds : List (U64 × Int)) (hmax : ds.length ≤ 256) :
    let paramBs := evalExtParams targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envReq : ExtEnv :=
      { locals := [("delta", ExtVal.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        oldVars := [("totals", mkTotalsVal t0 t1 t2 t3)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    ∀ req ∈ targetStream.requires, evalExtPredTotal envReq req := by
  intro paramBs envReq req hreq
  have hlen64 : (BitVec.ofNat 64 ds.length).toNat = ds.length := Nat.mod_eq_of_lt (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hreq
  rcases hreq with rfl | rfl | rfl
  · -- Req 0: key < buckets
    have hev : ∃ b : Bool, evalExtExpr 256 envReq
        (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
          (ExtExpr.binOp ExtBinOp.lt
            (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
            (ExtExpr.var "buckets"))) = ExtVal.bool b := by
      have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalExtExpr, envReq, ExtEnv.lookup, lookupStr]
      change ∃ b : Bool, evalExtExpr (255 + 1) envReq _ = ExtVal.bool b
      unfold evalExtExpr; rw [hlo, hhi]
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
      exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ ds.length 0
        (fun i hi => by
          simp only [Nat.zero_add]
          let envI := envReq.bind "i" (ExtVal.u64 (BitVec.ofNat 64 i))
          have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
          have hfldK : evalExtExpr 254 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key") =
              ExtVal.u64 (ds[i]'hi).1 := by
            simp [evalExtExpr, envI, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, mkDeltaVal]
          have hbuck : evalExtExpr 254 envI (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
          refine ⟨decide (Int.ofNat (ds[i]'hi).1.toNat < Int.ofNat (4#64 : U64).toNat), ?_⟩
          change extValOrd ExtBinOp.lt (evalExtExpr 254 envI _) (evalExtExpr 254 envI _) = _
          rw [hfldK, hbuck]; rfl)
    obtain ⟨b, hb⟩ := hev
    unfold evalExtPredTotal
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb
  · -- Req 1: abs(diff) <= max_diff
    have hev : ∃ b : Bool, evalExtExpr 256 envReq
        (ExtExpr.forallRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.call "abs" [ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff"])
            (ExtExpr.var "max_diff"))) = ExtVal.bool b := by
      have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 (BitVec.ofNat 64 ds.length) := by
        simp [evalExtExpr, envReq, ExtEnv.lookup, lookupStr]
      change ∃ b : Bool, evalExtExpr (255 + 1) envReq _ = ExtVal.bool b
      unfold evalExtExpr; rw [hlo, hhi]
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, hlen64, Nat.sub_zero]
      exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ ds.length 0
        (fun i hi => by
          simp only [Nat.zero_add]
          let envI := envReq.bind "i" (ExtVal.u64 (BitVec.ofNat 64 i))
          have hi64 : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
          have hfldD : evalExtExpr 253 envI (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff") =
              ExtVal.i64 (ds[i]'hi).2 := by
            simp [evalExtExpr, envI, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr, extValToNat?, hi64, hi, mkDeltaVal]
          have habs := eval_call_abs_i64 252 envI rfl _ (ds[i]'hi).2 hfldD
          have hmaxD : evalExtExpr 254 envI (ExtExpr.var "max_diff") = ExtVal.i64 1000000 := rfl
          refine ⟨decide (Int.ofNat (ds[i]'hi).2.natAbs ≤ 1000000), ?_⟩
          change extValOrd ExtBinOp.le (evalExtExpr 254 envI _) (evalExtExpr 254 envI _) = _
          rw [habs, hmaxD]; rfl)
    obtain ⟨b, hb⟩ := hev
    unfold evalExtPredTotal
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb
  · -- Req 2: abs(old(totals[k]) + sum) <= max_total
    have hev : ∃ b : Bool, evalExtExpr 256 envReq
        (ExtExpr.forallRange "k" (ExtExpr.u64Lit 0#64) (ExtExpr.var "buckets")
          (ExtExpr.binOp ExtBinOp.le
            (ExtExpr.call "abs"
              [ ExtExpr.binOp ExtBinOp.add
                  (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
                  (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
                    (ExtExpr.ite
                      (ExtExpr.binOp ExtBinOp.eq
                        (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                        (ExtExpr.var "k"))
                      (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
                      (ExtExpr.u64Lit 0#64))) ])
            (ExtExpr.var "max_total"))) = ExtVal.bool b := by
      have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
      change ∃ b : Bool, evalExtExpr (255 + 1) envReq _ = ExtVal.bool b
      unfold evalExtExpr; rw [hlo, hhi]
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (4#64 : U64).toNat = m
      have hm4 : m = 4 := hm.symm; subst hm4
      exact forallRange_ho_isBool _ (fun _ _ => rfl) (fun _ _ _ => rfl) _ 4 0
        (fun k hk => by
          simp only [Nat.zero_add]
          let envK := envReq.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
          have holdK : evalExtExpr 252 envK (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k"))) =
              ExtVal.i64 (getBucket t0 t1 t2 t3 k) := by
            have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases h4k with rfl | rfl | rfl | rfl <;> rfl
          have hsumK := eval_sumRange_delta 246 envK ds hmax "i" (ExtExpr.len (ExtExpr.var "delta")) (ExtExpr.var "k")
            ds.length (Nat.le_refl _) (BitVec.ofNat 64 k) (by decide)
            (by simp [envK, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr])
            (by simp [evalExtExpr, envK, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr])
            (fun _ => rfl)
          have haddK : evalExtExpr 253 envK
              (ExtExpr.binOp ExtBinOp.add
                (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
                (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
                  (ExtExpr.ite
                    (ExtExpr.binOp ExtBinOp.eq
                      (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                      (ExtExpr.var "k"))
                    (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
                    (ExtExpr.u64Lit 0#64)))) =
              ExtVal.i64 (totalsAt t0 t1 t2 t3 ds ds.length k) := by
            change extEvalArithBit ExtBinOp.add (evalExtExpr 252 envK _) (evalExtExpr 252 envK _) = _
            rw [holdK]
            exact isSumVal_add_old _ _ _ hsumK
          have habs := eval_call_abs_i64 252 envK rfl _ (totalsAt t0 t1 t2 t3 ds ds.length k) haddK
          have hmaxT : evalExtExpr 254 envK (ExtExpr.var "max_total") = ExtVal.i64 1000000000000 := rfl
          refine ⟨decide (Int.ofNat (totalsAt t0 t1 t2 t3 ds ds.length k).natAbs ≤ 1000000000000), ?_⟩
          change extValOrd ExtBinOp.le (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) = _
          rw [habs, hmaxT]; rfl)
    obtain ⟨b, hb⟩ := hev
    unfold evalExtPredTotal
    cases b with
    | true => exact Or.inl hb
    | false => exact Or.inr hb

private theorem dbsp_non_vacuous_aux :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt targetSpec := by
  have hinitSt : extStreamInitState targetStream = some [mkTotalsVal 0 0 0 0] := streamInitState_eq
  have hdomInit : extStreamDomain targetStream [mkTotalsVal 0 0 0 0] :=
    mkTotals_domain 0 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  have hreachInit : ReachableStreamFromInitExt targetStream [mkTotalsVal 0 0 0 0] :=
    ReachableStreamFromInitExt.init hinitSt hdomInit
  have hdomPost : extStreamDomain targetStream [mkTotalsVal 1 0 0 0] :=
    mkTotals_domain 1 0 0 0 (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> simp [getBucket])
  let ds : List (U64 × Int) := [(0#64, 1)]
  have hadm : extStreamInputsAdmissible targetStream [mkTotalsVal 0 0 0 0] [ExtVal.arr (ds.map mkDeltaVal)] none := by
    have htyIn : extDeclsMatchVals targetStream.structs targetStream.enums targetStream.inputs
        [ExtVal.arr (ds.map mkDeltaVal)] := by
      refine ⟨rfl, fun i hi _ => ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
      dsimp only [List.getElem_cons_zero]
      have hb1 : inI64RangeBool 1 = true := inI64RangeBool_of_bounds 1 (by omega) (by omega)
      unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
      simpa [ds, mkDeltaVal, ExtVal.hasTypeBool, allZip2] using hb1
    refine ⟨htyIn, fun req hreq => ?_, fun _ h => nomatch h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreq
    let paramBs := evalExtParams targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envReq : ExtEnv :=
      { locals := [("delta", ExtVal.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal 0 0 0 0)] ++ paramBs
        oldVars := [("totals", mkTotalsVal 0 0 0 0)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    rcases hreq with rfl | rfl | rfl
    · have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 1#64 := rfl
      change evalExtExpr (255 + 1) envReq _ = ExtVal.bool true
      unfold evalExtExpr; rw [hlo, hhi]
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (1#64 : U64).toNat = m
      apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hm1 : m = 1 := hm.symm; subst hm1
      intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; rfl
    · have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 1#64 := rfl
      change evalExtExpr (255 + 1) envReq _ = ExtVal.bool true
      unfold evalExtExpr; rw [hlo, hhi]
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (1#64 : U64).toNat = m
      apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hm1 : m = 1 := hm.symm; subst hm1
      intro i hi; have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; rfl
    · have hlo : evalExtExpr 255 envReq (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
      have hhi : evalExtExpr 255 envReq (ExtExpr.var "buckets") = ExtVal.u64 4#64 := rfl
      change evalExtExpr (255 + 1) envReq _ = ExtVal.bool true
      unfold evalExtExpr; rw [hlo, hhi]
      simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero]
      generalize hm : (4#64 : U64).toNat = m
      apply forallRange_intro _ (fun _ _ => rfl) (fun _ _ _ => rfl)
      have hm4 : m = 4 := hm.symm; subst hm4
      intro k hk
      simp only [Nat.zero_add]
      let envK : ExtEnv := envReq.bind "k" (ExtVal.u64 (BitVec.ofNat 64 k))
      have holdK : evalExtExpr 252 envK (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k"))) =
          ExtVal.i64 0 := by
        have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases h4k with rfl | rfl | rfl | rfl <;> rfl
      have hsumK := eval_sumRange_delta 246 envK ds (by decide) "i" (ExtExpr.len (ExtExpr.var "delta")) (ExtExpr.var "k")
        1 (by decide) (BitVec.ofNat 64 k) (by decide)
        (by simp [envK, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr])
        (by simp [evalExtExpr, envK, envReq, ExtEnv.bind, ExtEnv.lookup, lookupStr, ds])
        (fun _ => rfl)
      have haddK : evalExtExpr 253 envK
          (ExtExpr.binOp ExtBinOp.add
            (ExtExpr.old (ExtExpr.index (ExtExpr.var "totals") (ExtExpr.var "k")))
            (ExtExpr.sumRange "i" (ExtExpr.u64Lit 0#64) (ExtExpr.len (ExtExpr.var "delta"))
              (ExtExpr.ite
                (ExtExpr.binOp ExtBinOp.eq
                  (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "key")
                  (ExtExpr.var "k"))
                (ExtExpr.field (ExtExpr.index (ExtExpr.var "delta") (ExtExpr.var "i")) "diff")
                (ExtExpr.u64Lit 0#64)))) =
          ExtVal.i64 (0 + prefixDeltaSum ds (BitVec.ofNat 64 k) 1) := by
        change extEvalArithBit ExtBinOp.add (evalExtExpr 252 envK _) (evalExtExpr 252 envK _) = _
        rw [holdK]
        exact isSumVal_add_old _ _ _ hsumK
      have habs := eval_call_abs_i64 252 envK rfl _ _ haddK
      have hmaxT : evalExtExpr 254 envK (ExtExpr.var "max_total") = ExtVal.i64 1000000000000 := rfl
      change extValOrd ExtBinOp.le (evalExtExpr 254 envK _) (evalExtExpr 254 envK _) = ExtVal.bool true
      rw [habs, hmaxT]
      simp only [extValOrd, ExtVal.bool.injEq, decide_eq_true_eq]
      have h4k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4k with rfl | rfl | rfl | rfl <;> simp [ds, prefixDeltaSum, deltaSum]
  have hgood0 := streamStepValid_ok 0 0 0 0 ds (by decide) (by decide)
    (fun i hi => by have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; simp [ds])
    (fun k hk => by
      have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> decide)
    (fun j hj => by have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; simp [ds, totalsAt, prefixDeltaSum, deltaSum, getBucket])
  have htotEq : mkTotalsVal (totalsAt 0 0 0 0 ds ds.length 0) (totalsAt 0 0 0 0 ds ds.length 1)
      (totalsAt 0 0 0 0 ds ds.length 2) (totalsAt 0 0 0 0 ds ds.length 3) = mkTotalsVal 1 0 0 0 := rfl
  have houtEq : (outListOf 0 0 0 0 ds).map mkDeltaVal = [mkDeltaVal (0#64, 1)] := rfl
  have hgood : extStreamStepValid targetStream [mkTotalsVal 0 0 0 0] [ExtVal.arr (ds.map mkDeltaVal)]
      [mkTotalsVal 1 0 0 0] [ExtVal.arr [mkDeltaVal (0#64, 1)]] none [] := by
    simpa only [htotEq, houtEq] using hgood0
  have hbadTy : extDeclsMatchVals targetStream.structs targetStream.enums targetStream.outputs
      [ExtVal.arr [mkDeltaVal (1#64, 1)]] := by
    refine ⟨rfl, fun i hi _ => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0
    dsimp only [List.getElem_cons_zero]
    have hb1 : inI64RangeBool 1 = true := inI64RangeBool_of_bounds 1 (by omega) (by omega)
    unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
    simpa [mkDeltaVal, ExtVal.hasTypeBool, allZip2] using hb1
  have hbadNot : ∀ em, ¬ extStreamStepValid targetStream [mkTotalsVal 0 0 0 0] [ExtVal.arr (ds.map mkDeltaVal)]
      [mkTotalsVal 1 0 0 0] [ExtVal.arr [mkDeltaVal (1#64, 1)]] none em := by
    intro em hv
    have hens2 := hv.2.2.1 (targetStream.ensures[1]'(by decide)) (by simp)
    dsimp only [targetStream, List.getElem_cons_succ, List.getElem_cons_zero] at hens2
    let paramBs := evalExtParams targetStream.structs targetStream.enums targetStream.defs targetStream.params
    let envBad : ExtEnv :=
      { locals := [("out", ExtVal.arr [mkDeltaVal (1#64, 1)]), ("delta", ExtVal.arr (ds.map mkDeltaVal))]
        vars := [("totals", mkTotalsVal 1 0 0 0)] ++ paramBs
        oldVars := [("totals", mkTotalsVal 0 0 0 0)] ++ paramBs
        defs := [], structs := [deltaStruct], enums := [] }
    have hlo : evalExtExpr 255 envBad (ExtExpr.u64Lit 0#64) = ExtVal.u64 0#64 := rfl
    have hhi : evalExtExpr 255 envBad (ExtExpr.len (ExtExpr.var "delta")) = ExtVal.u64 1#64 := rfl
    change evalExtExpr (255 + 1) envBad _ = ExtVal.bool true at hens2
    unfold evalExtExpr at hens2
    rw [hlo, hhi] at hens2
    simp only [extValToNat?, show (0#64 : U64).toNat = 0 from rfl, Nat.sub_zero] at hens2
    generalize hm : (1#64 : U64).toNat = m at hens2
    have hall := forallRange_elim _ (fun _ _ _ => rfl) _ m 0 hens2
    have hm1 : m = 1 := hm.symm; subst hm1
    have h0 := hall 0 (by decide)
    have h1 : evalExtExpr 254 (envBad.bind "i" (ExtVal.u64 (BitVec.ofNat 64 (0 + 0))))
        (((ExtExpr.var "out").index (ExtExpr.var "i")).field "key") = ExtVal.u64 1#64 := rfl
    have h2 : evalExtExpr 254 (envBad.bind "i" (ExtVal.u64 (BitVec.ofNat 64 (0 + 0))))
        (((ExtExpr.var "delta").index (ExtExpr.var "i")).field "key") = ExtVal.u64 0#64 := rfl
    change (match extValEqAux 32 (evalExtExpr 254 _ _) (evalExtExpr 254 _ _) with
      | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true at h0
    rw [h1, h2] at h0
    simp [extValEqAux] at h0
  have hinvTot : ∀ st, extStatesMatchVals targetStream.structs targetStream.enums targetStream.states st →
      ∀ inv ∈ targetStream.invariants, evalExtPredTotal (extStreamStateEnv targetStream st) inv := by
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
      ReachableStreamFromInitExt targetStream st →
      extDeclsMatchVals targetStream.structs targetStream.enums targetStream.inputs inp →
      let paramBs := evalExtParams targetStream.structs targetStream.enums targetStream.defs targetStream.params
      let entBs := extEntropyBindings targetStream.entropies tape
      let stBs := targetStream.states.zipWith (fun sd v => (sd.name, v)) st
      let inBs := targetStream.inputs.zipWith (fun p v => (p.name, v)) inp
      let envReq : ExtEnv :=
        { locals := inBs, vars := stBs ++ entBs ++ paramBs,
          oldVars := stBs ++ entBs ++ paramBs,
          defs := targetStream.defs, structs := targetStream.structs, enums := targetStream.enums }
      (∀ req ∈ targetStream.requires, evalExtPredTotal envReq req) ∧
      (∀ req ∈ (extStreamSplitLeadingReqs targetStream.chunkStmts).1, evalExtPredTotal envReq req) := by
    intro st inp tape htape hreach ⟨hlenIn, htyIn⟩
    have hdomSt : extStreamDomain targetStream st := by
      cases hreach with
      | init _ hd => exact hd
      | step _ _ _ _ _ hd => exact hd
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
    ⟨[mkTotalsVal 0 0 0 0], [ExtVal.arr (ds.map mkDeltaVal)], none, [mkTotalsVal 1 0 0 0], [ExtVal.arr [mkDeltaVal (0#64, 1)]],
     rfl, hreachInit, hadm, ⟨[], by decide, hgood⟩, hdomPost⟩,
    ⟨[mkTotalsVal 0 0 0 0], [ExtVal.arr (ds.map mkDeltaVal)], none, [mkTotalsVal 1 0 0 0], [ExtVal.arr [mkDeltaVal (1#64, 1)]],
     rfl, hreachInit, hadm, hdomPost, hbadTy, hbadNot⟩⟩

end DbspCompactProof

theorem candidate_total_correct :
WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream { name := "dbsp_running_sum_compact", params := [{ name := "buckets", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) }, { name := "max_diff", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.i64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (1000000 : Int)) }, { name := "max_total", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.i64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (1000000000000 : Int)) }], structs := [{ name := "DeltaEntry", isLinear := false, fields := [⟨"key", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"diff", WrelaCore.Constitution.ExtendedSpec.ExtType.i64⟩] }], enums := [], defs := [], vocabs := [], states := [{ name := "totals", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.i64 4 4), init := none }], inputs := [⟨"delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "DeltaEntry") 1 256)⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "DeltaEntry") 1 256)⟩], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_total")))], chunkStmts := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_diff"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_total")))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))))))], hypers := [], productive := true }) candidateWords candidateCostBound :=
  DbspCompactProof.dbsp_total_correct_aux

theorem candidate_budget_ok :
WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream { name := "dbsp_running_sum_compact", params := [{ name := "buckets", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) }, { name := "max_diff", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.i64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (1000000 : Int)) }, { name := "max_total", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.i64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (1000000000000 : Int)) }], structs := [{ name := "DeltaEntry", isLinear := false, fields := [⟨"key", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"diff", WrelaCore.Constitution.ExtendedSpec.ExtType.i64⟩] }], enums := [], defs := [], vocabs := [], states := [{ name := "totals", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.i64 4 4), init := none }], inputs := [⟨"delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "DeltaEntry") 1 256)⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "DeltaEntry") 1 256)⟩], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_total")))], chunkStmts := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_diff"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_total")))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))))))], hypers := [], productive := true }) ({ stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, streamWithinSteps := (some { linNum := 32, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }), encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  DbspCompactProof.dbsp_budget_ok_aux

theorem spec_non_vacuous :
WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream { name := "dbsp_running_sum_compact", params := [{ name := "buckets", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 4#64) }, { name := "max_diff", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.i64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (1000000 : Int)) }, { name := "max_total", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.i64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.i64Lit (1000000000000 : Int)) }], structs := [{ name := "DeltaEntry", isLinear := false, fields := [⟨"key", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"diff", WrelaCore.Constitution.ExtendedSpec.ExtType.i64⟩] }], enums := [], defs := [], vocabs := [], states := [{ name := "totals", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := (WrelaCore.Constitution.ExtendedSpec.ExtType.array WrelaCore.Constitution.ExtendedSpec.ExtType.i64 4 4), init := none }], inputs := [⟨"delta", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "DeltaEntry") 1 256)⟩], outputs := [⟨"out", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "DeltaEntry") 1 256)⟩], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_total")))], chunkStmts := [], requires := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_diff"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "abs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))))]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "max_total")))], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key"))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "out") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)))))), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "buckets") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "totals") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "key") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "delta") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "diff") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64))))))], hypers := [], productive := true }) :=
  DbspCompactProof.dbsp_non_vacuous_aux
