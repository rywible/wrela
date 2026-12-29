/-
  Zero-sorry 6-kernel RV64IM proof for `specs/machines/seats_bitset.wrela`.
  Proves TotalCorrectRv64, WithinBudgetRv64, NonVacuous, smallest-free reserve
  tie-breaking, release bit clearing, popcount invariant preservation, and
  explicit empty/full bounds with flat StepReg/StepPC/StepMem combinators.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "seats", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "taken", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "cap", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64) }], handlers := [{ name := "reserve", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "count") (WrelaCore.Core.Canonical.CanonExpr.var "cap")), changes := ["taken", "count"], emits := [{ name := "seat_reserved", args := [(WrelaCore.Core.Canonical.CanonExpr.var "result")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "cap")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "result")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.var "j")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitOr (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.var "result")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))))) }, { name := "release", params := [{ name := "seat", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "seat") (WrelaCore.Core.Canonical.CanonExpr.var "cap")), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "taken") (WrelaCore.Core.Canonical.CanonExpr.var "seat")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), changes := ["taken", "count"], emits := [{ name := "seat_released", args := [(WrelaCore.Core.Canonical.CanonExpr.var "seat")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.var "seat")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitXor (WrelaCore.Core.Canonical.CanonExpr.old "taken") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shl (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.var "seat")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.old "count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "cap") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "count") (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.bitAnd (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.shr (WrelaCore.Core.Canonical.CanonExpr.var "taken") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "count") (WrelaCore.Core.Canonical.CanonExpr.var "cap"))))], conserves := [(WrelaCore.Core.Canonical.CanonExpr.var "cap")], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 12, linDen := 1, logMul := 0, quadMul := 0, constVal := 384 }, maxEffects := 1, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x02061c63#32, 0x06737e63#32, 0x00000e13#32, 0x01c2deb3#32, 0x001efe93#32, 0x000e8663#32, 0x001e0e13#32, 0xfe7e68e3#32, 0x00100f13#32, 0x01cf1f33#32, 0x01e2e2b3#32, 0x00130313#32, 0x000e0593#32, 0x02000263#32, 0x00d2deb3#32, 0x001efe93#32, 0x040e8063#32, 0x00100f13#32, 0x00df1f33#32, 0x01e2c2b3#32, 0xfff30313#32, 0x00068593#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x0008b023#32, 0x00b8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000513#32, 0x00100613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 204 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 134 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x02061c63#32, 0x06737e63#32, 0x00000e13#32, 0x01c2deb3#32, 0x001efe93#32, 0x000e8663#32, 0x001e0e13#32, 0xfe7e68e3#32, 0x00100f13#32, 0x01cf1f33#32, 0x01e2e2b3#32, 0x00130313#32, 0x000e0593#32, 0x02000263#32, 0x00d2deb3#32, 0x001efe93#32, 0x040e8063#32, 0x00100f13#32, 0x00df1f33#32, 0x01e2c2b3#32, 0xfff30313#32, 0x00068593#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x0008b023#32, 0x00b8b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00000513#32, 0x00100613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x00100513#32, 0x00100593#32, 0x00000613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 204 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 134 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section SeatsProof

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

private theorem cost_add_alu (a b : CostVec) : (a + b).alu = a.alu + b.alu := rfl
private theorem cost_add_mem (a b : CostVec) : (a + b).mem = a.mem + b.mem := rfl
private theorem cost_add_branch (a b : CostVec) : (a + b).branch = a.branch + b.branch := rfl
private theorem cost_add_mulDiv (a b : CostVec) : (a + b).mulDiv = a.mulDiv + b.mulDiv := rfl

private theorem cost_eq_of_fields {a b : CostVec}
    (h1 : a.alu = b.alu) (h2 : a.mem = b.mem) (h3 : a.branch = b.branch) (h4 : a.mulDiv = b.mulDiv) : a = b := by
  cases a; cases b; simp at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem idx_add_1 (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  have h1 : BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem sub_one_imm (x : Word) (hx : 1 ≤ x.toNat) :
    x + BitVec.signExtend 64 (0xfff#12) = BitVec.ofNat 64 (x.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.signExtend 64 (0xfff#12)).toNat = 2 ^ 64 - 1 := rfl
  have hxLt : x.toNat < 2 ^ 64 := x.isLt
  have hEq : x.toNat + (2 ^ 64 - 1) = (x.toNat - 1) + 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hm1, hEq, Nat.add_mod_right, BitVec.toNat_ofNat]

private theorem getLsbD_one_ne_zero (j : Nat) (hj : j ≠ 0) : (1#64).getLsbD j = false := by
  cases j with
  | zero => exact absurd rfl hj
  | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem ofNat64_toNat_eq (w : Word) : BitVec.ofNat 64 w.toNat = w :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])

private theorem nat_shr_mod2_eq (w : Word) (i : Nat) :
    w.toNat >>> i % 2 = ((w >>> i) &&& 1#64).toNat := by
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_one_is_mod]

private theorem valid_out_slot (k : Nat) (hk : k < 3) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem valid_in_slot (k : Nat) (hk : k < 3) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

/-! Bitset & Popcount Lemmas (pure BitVec arithmetic, zero `bv_decide`) -/

private def bitOf (w : Word) (i : Nat) : Bool :=
  (((w >>> i) &&& 1#64) == 1#64)

private theorem bitOf_eq_getLsbD (w : Word) (i : Nat) (_hi : i < 64) :
    bitOf w i = w.getLsbD i := by
  unfold bitOf
  have hBit : ((w >>> i) &&& 1#64) = if w.getLsbD i then 1#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases hj0 : j = 0
    · cases hw : w.getLsbD i <;> simp [hj0, hw]
    · have h1 := getLsbD_one_ne_zero j hj0
      cases w.getLsbD i <;> simp [h1]
  rw [hBit]
  cases w.getLsbD i <;> rfl

private theorem bit_and_1_cases (w : Word) (i : Nat) (hi : i < 64) :
    ((w >>> i) &&& 1#64) = if bitOf w i then 1#64 else 0#64 := by
  rw [bitOf_eq_getLsbD w i hi]
  apply BitVec.eq_of_getLsbD_eq
  intro j
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hj0 : j = 0
  · cases hw : w.getLsbD i <;> simp [hj0, hw]
  · have h1 := getLsbD_one_ne_zero j hj0
    cases w.getLsbD i <;> simp [h1]

private theorem bitOf_or_shl (w : Word) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    bitOf (w ||| (1#64 <<< s)) i = if i = s then true else bitOf w i := by
  rw [bitOf_eq_getLsbD _ i hi, bitOf_eq_getLsbD _ i hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases his : i = s
  · subst his; simp [hs]
  · by_cases hlt : i < s
    · simp [his, hlt]
    · have hne : i - s ≠ 0 := by omega
      simp [his, hlt, getLsbD_one_ne_zero (i - s) hne]

private theorem bitOf_xor_shl (w : Word) (s i : Nat) (hs : s < 64) (hi : i < 64) :
    bitOf (w ^^^ (1#64 <<< s)) i = if i = s then !bitOf w i else bitOf w i := by
  rw [bitOf_eq_getLsbD _ i hi, bitOf_eq_getLsbD _ i hi]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases his : i = s
  · subst his; simp [hs]
  · by_cases hlt : i < s
    · simp [his, hlt]
    · have hne : i - s ≠ 0 := by omega
      simp [his, hlt, getLsbD_one_ne_zero (i - s) hne]

private def popcountList (w : Word) (ks : List Nat) : Nat :=
  ks.foldl (fun acc k => if bitOf w k then acc + 1 else acc) 0

private def popcount64 (w : Word) : Nat :=
  popcountList w (List.range 64)

private theorem popcountList_cons (w : Word) (a : Nat) (ks : List Nat) :
    popcountList w (a :: ks) = (if bitOf w a then 1 else 0) + popcountList w ks := by
  unfold popcountList
  suffices ∀ (xs : List Nat) (acc : Nat),
      xs.foldl (fun c k => if bitOf w k then c + 1 else c) acc =
        acc + xs.foldl (fun c k => if bitOf w k then c + 1 else c) 0 by
    simp only [List.foldl_cons]
    cases bitOf w a
    · simp
    · simp only [↓reduceIte, Nat.zero_add]; rw [this ks 1]
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    cases bitOf w x
    · exact ih acc
    · simp only [↓reduceIte, Nat.zero_add]; rw [ih (acc + 1), ih 1]; omega

private theorem popcountList_le_length (w : Word) (ks : List Nat) :
    popcountList w ks ≤ ks.length := by
  induction ks with
  | nil => simp [popcountList]
  | cons a rest ih =>
    rw [popcountList_cons, List.length_cons]
    cases bitOf w a <;> simp <;> omega

private theorem popcountList_eq_length_of_all_true (w : Word) (ks : List Nat)
    (hAll : ∀ k ∈ ks, bitOf w k = true) :
    popcountList w ks = ks.length := by
  induction ks with
  | nil => rfl
  | cons a rest ih =>
    rw [popcountList_cons, hAll a (List.Mem.head _), List.length_cons]
    simp only [↓reduceIte]
    rw [ih (fun k hk => hAll k (List.Mem.tail _ hk))]; omega

private theorem exists_zero_bit_of_popcount_lt (w : Word) (hLt : popcount64 w < 64) :
    ∃ k, k < 64 ∧ bitOf w k = false := by
  exact Classical.byContradiction fun hAll => by
    have hT : ∀ k ∈ List.range 64, bitOf w k = true := by
      intro k hk
      have hk64 : k < 64 := List.mem_range.mp hk
      cases hb : bitOf w k
      · exact absurd ⟨k, hk64, hb⟩ hAll
      · rfl
    have hEq := popcountList_eq_length_of_all_true w (List.range 64) hT
    simp only [List.length_range] at hEq
    unfold popcount64 at hLt
    omega

private theorem popcountList_set_bit (w : Word) (s : Nat) (hs : s < 64) (hZero : bitOf w s = false)
    (ks : List Nat) (hNodup : ks.Nodup) (hBound : ∀ k ∈ ks, k < 64) :
    popcountList (w ||| (1#64 <<< s)) ks =
      popcountList w ks + if s ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp [popcountList]
  | cons a rest ih =>
    rw [List.nodup_cons] at hNodup
    have ha64 : a < 64 := hBound a (List.Mem.head _)
    have hRestB : ∀ k ∈ rest, k < 64 := fun k hk => hBound k (List.Mem.tail _ hk)
    rw [popcountList_cons, popcountList_cons, ih hNodup.2 hRestB, bitOf_or_shl w s a hs ha64]
    by_cases has : a = s
    · subst has
      have hNotMem : a ∉ rest := hNodup.1
      simp [hZero, hNotMem]; omega
    · have hMemEq : (s ∈ a :: rest) ↔ (s ∈ rest) := by simp [Ne.symm has]
      simp [has, hMemEq]; omega

private theorem popcount64_set_bit (w : Word) (s : Nat) (hs : s < 64) (hZero : bitOf w s = false) :
    popcount64 (w ||| (1#64 <<< s)) = popcount64 w + 1 := by
  unfold popcount64
  rw [popcountList_set_bit w s hs hZero (List.range 64) List.nodup_range (fun k hk => List.mem_range.mp hk)]
  simp [List.mem_range, hs]

private theorem popcountList_clear_bit (w : Word) (s : Nat) (hs : s < 64) (hOne : bitOf w s = true)
    (ks : List Nat) (hNodup : ks.Nodup) (hBound : ∀ k ∈ ks, k < 64) :
    popcountList (w ^^^ (1#64 <<< s)) ks + (if s ∈ ks then 1 else 0) = popcountList w ks := by
  induction ks with
  | nil => simp [popcountList]
  | cons a rest ih =>
    rw [List.nodup_cons] at hNodup
    have ha64 : a < 64 := hBound a (List.Mem.head _)
    have hRestB : ∀ k ∈ rest, k < 64 := fun k hk => hBound k (List.Mem.tail _ hk)
    rw [popcountList_cons, popcountList_cons, bitOf_xor_shl w s a hs ha64]
    have hIh := ih hNodup.2 hRestB
    by_cases has : a = s
    · subst has
      have hNotMem : a ∉ rest := hNodup.1
      simp [hOne, hNotMem] at hIh ⊢; omega
    · have hMemEq : (s ∈ a :: rest) ↔ (s ∈ rest) := by simp [Ne.symm has]
      simp [has, hMemEq] at hIh ⊢; omega

private theorem popcount64_clear_bit (w : Word) (s : Nat) (hs : s < 64) (hOne : bitOf w s = true) :
    popcount64 (w ^^^ (1#64 <<< s)) + 1 = popcount64 w := by
  unfold popcount64
  have h := popcountList_clear_bit w s hs hOne (List.range 64) List.nodup_range (fun k hk => List.mem_range.mp hk)
  simpa [List.mem_range, hs] using h

private abbrev reserveHandler : CanonHandler :=
  { name := "reserve", params := [], okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .lt (.var "count") (.var "cap")
    changes := ["taken", "count"]
    emits := [{ name := "seat_reserved", args := [.var "result"] }]
    ensure := .binOp .and (.binOp .lt (.var "result") (.var "cap"))
      (.binOp .and (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "result")) (.u64Lit 1)) (.u64Lit 0))
        (.binOp .and
          (.quant .forallQ "j" (.u64Lit 0) (.var "result")
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)))
          (.binOp .and
            (.binOp .eq (.next "taken") (.binOp .bitOr (.old "taken") (.binOp .shl (.u64Lit 1) (.var "result"))))
            (.binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1)))))) }

private abbrev releaseHandler : CanonHandler :=
  { name := "release", params := [{ name := "seat", ty := .u64 }], okTy := .u64, errTy := .u64
    dom := .binOp .lt (.var "seat") (.var "cap")
    accept := .binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "seat")) (.u64Lit 1)) (.u64Lit 1)
    changes := ["taken", "count"]
    emits := [{ name := "seat_released", args := [.var "seat"] }]
    ensure := .binOp .and (.binOp .eq (.var "result") (.var "seat"))
      (.binOp .and
        (.binOp .eq (.next "taken") (.binOp .bitXor (.old "taken") (.binOp .shl (.u64Lit 1) (.var "seat"))))
        (.binOp .eq (.next "count") (.binOp .sub (.old "count") (.u64Lit 1)))) }

private theorem eval_popcount64_expr (w : Word) (env : CanonEnv)
    (hLookup : envLookup env "taken" = some (.u64 w.toNat)) :
    WrelaCore.Core.Canonical.evalExpr 253 env env env
      (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1))) =
    some (.u64 (popcount64 w)) := by
  have hLo : WrelaCore.Core.Canonical.evalExpr 252 env env env (.u64Lit 0) = some (.u64 0) := rfl
  have hHi : WrelaCore.Core.Canonical.evalExpr 252 env env env (.u64Lit 64) = some (.u64 64) := rfl
  have h1R : u64InRange 1 = true := by decide
  have hCap : (decide (64 < 0) || decide (64 - 0 > CANON_MAX_LIST_LEN)) = false := by decide
  unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
  rw [hLo, hHi]; dsimp only
  rw [hCap]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_add, List.map_id']
  suffices hFold : ∀ (ks : List Nat) (acc : Nat), (∀ k ∈ ks, k < 64) →
      ks.foldlM (fun c k =>
        match WrelaCore.Core.Canonical.evalExpr 252 env (envBind env "i" (.u64 k)) env
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1)) with
        | some (.bool true) => some (c + 1)
        | some (.bool false) => some c
        | _ => none) acc =
      some (ks.foldl (fun c k => if bitOf w k then c + 1 else c) acc) by
    exact congrArg (Option.map CanonVal.u64) (hFold (List.range 64) 0 (fun k hk => List.mem_range.mp hk))
  intro ks
  induction ks with
  | nil => intro acc _; rfl
  | cons k rest ih =>
    intro acc hks
    have hk : k < 64 := hks k (List.Mem.head _)
    have hBitNat : (((BitVec.ofNat 64 w.toNat >>> k) &&& 1#64).toNat == 1) = bitOf w k := by
      rw [ofNat64_toNat_eq]
      unfold bitOf
      cases hEq : ((w >>> k) &&& 1#64 == 1#64)
      · have hNe : (w >>> k) &&& 1#64 ≠ 1#64 := fun h => by simp [h] at hEq
        have hNeNat : ((w >>> k) &&& 1#64).toNat ≠ 1 := fun h => hNe (BitVec.eq_of_toNat_eq h)
        exact beq_false_of_ne hNeNat
      · have hE : (w >>> k) &&& 1#64 = 1#64 := beq_iff_eq.mp hEq
        rw [hE]; rfl
    have hLkT : envLookup (envBind env "i" (.u64 k)) "taken" = some (.u64 w.toNat) := by
      simpa [envBind, envLookup] using hLookup
    have hLkI : envLookup (envBind env "i" (.u64 k)) "i" = some (.u64 k) := rfl
    have hStep : WrelaCore.Core.Canonical.evalExpr 252 env (envBind env "i" (.u64 k)) env
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1)) =
        some (.bool (bitOf w k)) := by
      simp only [WrelaCore.Core.Canonical.evalExpr, hLkT, hLkI, h1R, evalBinOp,
        evalValEq, hk, ↓reduceIte, Option.map_some]
      rw [ofNat64_toNat_eq, show BitVec.ofNat 64 1 = 1#64 from rfl, hBitNat]
    simp only [List.foldlM_cons, List.foldl_cons, hStep, bind, Option.bind]
    cases bitOf w k
    · exact ih acc (fun x hx => hks x (List.Mem.tail _ hx))
    · exact ih (acc + 1) (fun x hx => hks x (List.Mem.tail _ hx))

private theorem inv_extract (wt wc wcap : Word)
    (hInv : evalProp
      [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
      [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
      [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
      (.binOp .and (.binOp .eq (.var "cap") (.u64Lit 64))
        (.binOp .and
          (.binOp .eq (.var "count")
            (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
              (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1))))
          (.binOp .le (.var "count") (.var "cap"))))) :
    wcap = 64#64 ∧ wc.toNat = popcount64 wt ∧ wc.toNat ≤ 64 := by
  let env : CanonEnv := [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
  have hPop := eval_popcount64_expr wt env rfl
  have hCapE : WrelaCore.Core.Canonical.evalExpr 255 env env env (.binOp .eq (.var "cap") (.u64Lit 64)) =
      some (.bool (wcap.toNat == 64)) := by
    have hlCap : envLookup env "cap" = some (.u64 wcap.toNat) := rfl
    have h64R : u64InRange 64 = true := by decide
    simp only [WrelaCore.Core.Canonical.evalExpr, hlCap, h64R, ↓reduceIte, evalBinOp, evalValEq, Option.map_some]
  have hCntE : WrelaCore.Core.Canonical.evalExpr 254 env env env
      (.binOp .eq (.var "count")
        (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1)))) =
      some (.bool (wc.toNat == popcount64 wt)) := by
    have hlCnt : envLookup env "count" = some (.u64 wc.toNat) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hPop]
    simp only [WrelaCore.Core.Canonical.evalExpr, hlCnt, evalBinOp, evalValEq, Option.map_some]
  have hLeE : WrelaCore.Core.Canonical.evalExpr 254 env env env (.binOp .le (.var "count") (.var "cap")) =
      some (.bool (decide (wc.toNat ≤ wcap.toNat))) := by
    have hlCap : envLookup env "cap" = some (.u64 wcap.toNat) := rfl
    have hlCnt : envLookup env "count" = some (.u64 wc.toNat) := rfl
    simp only [WrelaCore.Core.Canonical.evalExpr, hlCap, hlCnt, evalBinOp]
  have hRhs : WrelaCore.Core.Canonical.evalExpr 255 env env env
      (.binOp .and
        (.binOp .eq (.var "count")
          (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1))))
        (.binOp .le (.var "count") (.var "cap"))) =
      some (.bool ((wc.toNat == popcount64 wt) && decide (wc.toNat ≤ wcap.toNat))) := by
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [hCntE, hLeE]; rfl
  unfold evalProp at hInv
  rw [show CANON_EVAL_FUEL = 256 from rfl] at hInv
  change WrelaCore.Core.Canonical.evalExpr 256 env env env _ = some (.bool true) at hInv
  unfold WrelaCore.Core.Canonical.evalExpr at hInv; dsimp only at hInv
  rw [hCapE, hRhs] at hInv
  simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hInv
  rcases hInv with ⟨hCap, hCnt, hLe⟩
  exact ⟨BitVec.eq_of_toNat_eq hCap, hCnt, by omega⟩

private theorem inv_make (wt wc wcap : Word) (hCap : wcap = 64#64) (hCnt : wc.toNat = popcount64 wt) :
    evalProp
      [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
      [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
      [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
      (.binOp .and (.binOp .eq (.var "cap") (.u64Lit 64))
        (.binOp .and
          (.binOp .eq (.var "count")
            (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
              (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1))))
          (.binOp .le (.var "count") (.var "cap")))) := by
  have hLe : wc.toNat ≤ 64 := by
    rw [hCnt]; exact popcountList_le_length wt (List.range 64)
  let env : CanonEnv := [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 wcap.toNat)]
  have hPop := eval_popcount64_expr wt env rfl
  have hCapE : WrelaCore.Core.Canonical.evalExpr 255 env env env (.binOp .eq (.var "cap") (.u64Lit 64)) =
      some (.bool true) := by
    have hlCap : envLookup env "cap" = some (.u64 64) := by subst hCap; rfl
    have h64R : u64InRange 64 = true := by decide
    simp only [WrelaCore.Core.Canonical.evalExpr, hlCap, h64R, ↓reduceIte, evalBinOp, evalValEq,
      beq_self_eq_true, Option.map_some]
  have hCntE : WrelaCore.Core.Canonical.evalExpr 254 env env env
      (.binOp .eq (.var "count")
        (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1)))) =
      some (.bool true) := by
    have hlCnt : envLookup env "count" = some (.u64 wc.toNat) := rfl
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hPop]
    simp only [WrelaCore.Core.Canonical.evalExpr, hlCnt, hCnt, evalBinOp, evalValEq,
      beq_self_eq_true, Option.map_some]
  have hLeE : WrelaCore.Core.Canonical.evalExpr 254 env env env (.binOp .le (.var "count") (.var "cap")) =
      some (.bool true) := by
    have hlCap : envLookup env "cap" = some (.u64 64) := by subst hCap; rfl
    have hlCnt : envLookup env "count" = some (.u64 wc.toNat) := rfl
    simp only [WrelaCore.Core.Canonical.evalExpr, hlCap, hlCnt, evalBinOp, decide_eq_true hLe]
  have hRhs : WrelaCore.Core.Canonical.evalExpr 255 env env env
      (.binOp .and
        (.binOp .eq (.var "count")
          (.quant .countQ "i" (.u64Lit 0) (.u64Lit 64)
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.var "taken") (.var "i")) (.u64Lit 1)) (.u64Lit 1))))
        (.binOp .le (.var "count") (.var "cap"))) =
      some (.bool true) := by
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [hCntE, hLeE]; rfl
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  change WrelaCore.Core.Canonical.evalExpr 256 env env env _ = some (.bool true)
  unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [hCapE, hRhs]; rfl

/-! Memory Helpers for OUT_BASE and EFFECT_BASE -/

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

private theorem readDword_disjoint_bytes (m : Word → BitVec 8) (a b v : Word)
    (h : ∀ k < 8, ∀ r < 8, a + BitVec.ofNat 64 k ≠ b + BitVec.ofNat 64 r) :
    readDword (writeDword m b v) a = readDword m a := by
  unfold readDword
  have hb : ∀ k < 8, writeDword m b v (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) :=
    fun k hk => writeDword_byte_ne m b _ v (fun r hr => h k hk r hr)
  have h0 : writeDword m b v a = m a := by simpa using hb 0 (by decide)
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

private theorem readDword_out_after_out (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  have hL : (OUT_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = OUT_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (OUT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readDword_out_after_eff (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 3) (hj : j < 4) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hbO : OUT_BASE.toNat = 0x40004000 := rfl
  have hbE : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hL : (OUT_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = OUT_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (EFFECT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = EFFECT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem readDword_eff_after_eff (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) := by
  apply readDword_disjoint_bytes
  intro k hk r hr heq
  have hnat := congrArg BitVec.toNat heq
  have hbE : EFFECT_BASE.toNat = 0x40006000 := rfl
  have hL : (EFFECT_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = EFFECT_BASE.toNat + 8 * i + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (EFFECT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = EFFECT_BASE.toNat + 8 * j + r := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem emit_ok_run (s : MachineState) (wt wc wcap reply : Word)
    (hpc : s.pc = CODE_BASE + 100#64)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = wt)
    (hx6 : s.getReg .x6 = wc)
    (hx7 : s.getReg .x7 = wcap)
    (hx11 : s.getReg .x11 = reply)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx17 : s.getReg .x17 = EFFECT_BASE) :
    ∃ s', stepN 10 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = reply ∧
      s'.getReg .x12 = 1#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [wt, wc, wcap] ∧
      readEffectsAt EFFECT_BASE s'.mem 1 = [{ tag := 0#64, arg0 := reply, arg1 := 0#64, arg2 := 0#64 }] ∧
      s'.cost = s.cost + { alu := 2, mem := 7, branch := 1, mulDiv := 0 } := by
  let m1 := writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) wt
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_mem (by
    have hf : s.code s.pc = some (encode (.SD .x16 .x5 0#12)) := by
      rw [hcode, hpc]; exact fetch_at 25 (.SD .x16 .x5 0#12) rfl (by decide)
    have hA : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have hst := step_SD s .x16 .x5 0#12 hf (by rw [hx16, hA]; exact valid_out_slot 0 (by decide))
    rw [hpc, hx16, hx5, hA] at hst
    simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide, m1] using hst)
  rw [hcode] at hc1
  let m2 := writeDword m1 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) wc
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_mem (by
    have hf : s1.code s1.pc = some (encode (.SD .x16 .x6 8#12)) := by
      rw [hc1, hp1]; exact fetch_at 26 (.SD .x16 .x6 8#12) rfl (by decide)
    have hr16v : s1.getReg .x16 = OUT_BASE := by rw [hr1]; exact hx16
    have hr6v : s1.getReg .x6 = wc := by rw [hr1]; exact hx6
    have hA : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
    have hst := step_SD s1 .x16 .x6 8#12 hf (by rw [hr16v, hA]; exact valid_out_slot 1 (by decide))
    rw [hp1, hr16v, hr6v, hA, hm1] at hst
    simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide, m2] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  let m3 := writeDword m2 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) wcap
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_mem (by
    have hf : s2.code s2.pc = some (encode (.SD .x16 .x7 16#12)) := by
      rw [hc2, hp2]; exact fetch_at 27 (.SD .x16 .x7 16#12) rfl (by decide)
    have hr16v : s2.getReg .x16 = OUT_BASE := by rw [hr2, hr1]; exact hx16
    have hr7v : s2.getReg .x7 = wcap := by rw [hr2, hr1]; exact hx7
    have hA : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
    have hst := step_SD s2 .x16 .x7 16#12 hf (by rw [hr16v, hA]; exact valid_out_slot 2 (by decide))
    rw [hp2, hr16v, hr7v, hA, hm2] at hst
    simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide, m3] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  let m4 := writeDword m3 (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) 0#64
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_mem (by
    have hf : s3.code s3.pc = some (encode (.SD .x17 .x0 0#12)) := by
      rw [hc3, hp3]; exact fetch_at 28 (.SD .x17 .x0 0#12) rfl (by decide)
    have hr17v : s3.getReg .x17 = EFFECT_BASE := by rw [hr3, hr2, hr1]; exact hx17
    have hA : EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have hst := step_SD s3 .x17 .x0 0#12 hf (by rw [hr17v, hA]; decide)
    rw [hp3, hr17v, MachineState.getReg_x0, hA, hm3] at hst
    simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide, m4] using hst)
  rw [hc3] at hc4; rw [hco3] at hco4
  let m5 := writeDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) reply
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_mem (by
    have hf : s4.code s4.pc = some (encode (.SD .x17 .x11 8#12)) := by
      rw [hc4, hp4]; exact fetch_at 29 (.SD .x17 .x11 8#12) rfl (by decide)
    have hr17v : s4.getReg .x17 = EFFECT_BASE := by rw [hr4, hr3, hr2, hr1]; exact hx17
    have hr11v : s4.getReg .x11 = reply := by rw [hr4, hr3, hr2, hr1]; exact hx11
    have hA : EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
    have hst := step_SD s4 .x17 .x11 8#12 hf (by rw [hr17v, hA]; decide)
    rw [hp4, hr17v, hr11v, hA, hm4] at hst
    simpa [show (CODE_BASE + 116#64) + 4#64 = CODE_BASE + 120#64 by decide, m5] using hst)
  rw [hc4] at hc5; rw [hco4] at hco5
  let m6 := writeDword m5 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) 0#64
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_mem (by
    have hf : s5.code s5.pc = some (encode (.SD .x17 .x0 16#12)) := by
      rw [hc5, hp5]; exact fetch_at 30 (.SD .x17 .x0 16#12) rfl (by decide)
    have hr17v : s5.getReg .x17 = EFFECT_BASE := by rw [hr5, hr4, hr3, hr2, hr1]; exact hx17
    have hA : EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
    have hst := step_SD s5 .x17 .x0 16#12 hf (by rw [hr17v, hA]; decide)
    rw [hp5, hr17v, MachineState.getReg_x0, hA, hm5] at hst
    simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide, m6] using hst)
  rw [hc5] at hc6; rw [hco5] at hco6
  let m7 := writeDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) 0#64
  obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_mem (by
    have hf : s6.code s6.pc = some (encode (.SD .x17 .x0 24#12)) := by
      rw [hc6, hp6]; exact fetch_at 31 (.SD .x17 .x0 24#12) rfl (by decide)
    have hr17v : s6.getReg .x17 = EFFECT_BASE := by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hx17
    have hA : EFFECT_BASE + BitVec.signExtend 64 24#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
    have hst := step_SD s6 .x17 .x0 24#12 hf (by rw [hr17v, hA]; decide)
    rw [hp6, hr17v, MachineState.getReg_x0, hA, hm6] at hst
    simpa [show (CODE_BASE + 124#64) + 4#64 = CODE_BASE + 128#64 by decide, m7] using hst)
  rw [hc6] at hc7; rw [hco6] at hco7
  obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
    have hf : s7.code s7.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
      rw [hc7, hp7]; exact fetch_at 32 (.ADDI .x10 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s7 .x10 .x0 0#12 hf
    rw [hp7] at hst
    simpa [show (CODE_BASE + 128#64) + 4#64 = CODE_BASE + 132#64 by decide,
           show s7.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc7] at hc8; rw [hco7] at hco8
  obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_reg (by
    have hf : s8.code s8.pc = some (encode (.ADDI .x12 .x0 1#12)) := by
      rw [hc8, hp8]; exact fetch_at 33 (.ADDI .x12 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s8 .x12 .x0 1#12 hf
    rw [hp8] at hst
    simpa [show (CODE_BASE + 132#64) + 4#64 = CODE_BASE + 136#64 by decide,
           show s8.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc8] at hc9; rw [hco8] at hco9
  obtain ⟨s10, hs10, hp10, _, hm10, hco10, hr10⟩ := mk_step_ret (by
    have hf : s9.code s9.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hc9, hp9]; exact fetch_at 34 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1v : s9.getReg .x1 = HALT_ADDR := by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hx1
    have hst := step_JALR s9 .x0 .x1 0#12 hf (by rw [hx1v]; decide)
    rw [hx1v] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hco9] at hco10
  have hOut : readOutWordsAt OUT_BASE s10.mem 3 = [wt, wc, wcap] := by
    unfold readOutWordsAt
    simp only [List.range, List.range.loop, List.map, hm10, hm9, hm8, hm7]
    have hO0 : readDword m7 (OUT_BASE + BitVec.ofNat 64 (0 * 8)) = wt := by
      rw [show OUT_BASE + BitVec.ofNat 64 (0 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 0) from rfl]
      rw [readDword_out_after_eff _ 0 3 _ (by decide) (by decide),
          readDword_out_after_eff _ 0 2 _ (by decide) (by decide),
          readDword_out_after_eff _ 0 1 _ (by decide) (by decide),
          readDword_out_after_eff _ 0 0 _ (by decide) (by decide),
          readDword_out_after_out _ 0 2 _ (by decide) (by decide) (by decide),
          readDword_out_after_out _ 0 1 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hO1 : readDword m7 (OUT_BASE + BitVec.ofNat 64 (1 * 8)) = wc := by
      rw [show OUT_BASE + BitVec.ofNat 64 (1 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 1) from rfl]
      rw [readDword_out_after_eff _ 1 3 _ (by decide) (by decide),
          readDword_out_after_eff _ 1 2 _ (by decide) (by decide),
          readDword_out_after_eff _ 1 1 _ (by decide) (by decide),
          readDword_out_after_eff _ 1 0 _ (by decide) (by decide),
          readDword_out_after_out _ 1 2 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hO2 : readDword m7 (OUT_BASE + BitVec.ofNat 64 (2 * 8)) = wcap := by
      rw [show OUT_BASE + BitVec.ofNat 64 (2 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 2) from rfl]
      rw [readDword_out_after_eff _ 2 3 _ (by decide) (by decide),
          readDword_out_after_eff _ 2 2 _ (by decide) (by decide),
          readDword_out_after_eff _ 2 1 _ (by decide) (by decide),
          readDword_out_after_eff _ 2 0 _ (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    change [readDword m7 (OUT_BASE + BitVec.ofNat 64 (0 * 8)),
            readDword m7 (OUT_BASE + BitVec.ofNat 64 (1 * 8)),
            readDword m7 (OUT_BASE + BitVec.ofNat 64 (2 * 8))] = [wt, wc, wcap]
    rw [hO0, hO1, hO2]
  have hEff : readEffectsAt EFFECT_BASE s10.mem 1 = [{ tag := 0#64, arg0 := reply, arg1 := 0#64, arg2 := 0#64 }] := by
    unfold readEffectsAt
    simp only [List.range, List.range.loop, List.map, hm10, hm9, hm8, hm7]
    have hE0 : readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32)) = 0#64 := by
      rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) from rfl]
      rw [readDword_eff_after_eff _ 0 3 _ (by decide) (by decide) (by decide),
          readDword_eff_after_eff _ 0 2 _ (by decide) (by decide) (by decide),
          readDword_eff_after_eff _ 0 1 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hE1 : readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 8#64) = reply := by
      rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) from rfl]
      rw [readDword_eff_after_eff _ 1 3 _ (by decide) (by decide) (by decide),
          readDword_eff_after_eff _ 1 2 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hE2 : readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 16#64) = 0#64 := by
      rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) from rfl]
      rw [readDword_eff_after_eff _ 2 3 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hE3 : readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 24#64) = 0#64 := by
      rw [show EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) from rfl]
      exact WrelaCore.Isa.Rv64.readDword_writeDword_same _ _ _
    change [({ tag := readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32)),
               arg0 := readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 8#64),
               arg1 := readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 16#64),
               arg2 := readDword m7 (EFFECT_BASE + BitVec.ofNat 64 (0 * 32) + 24#64) } : EffectRecord)] = _
    rw [hE0, hE1, hE2, hE3]
  have hStep : stepN 10 s = some s10 := by
    rw [stepN_cons 9 s s1 hs1, stepN_cons 8 s1 s2 hs2, stepN_cons 7 s2 s3 hs3,
        stepN_cons 6 s3 s4 hs4, stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6,
        stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9,
        stepN_cons 0 s9 s10 hs10]; rfl
  refine ⟨s10, hStep, hp10,
    by rw [hr10, hr9, hr8]; rfl, by rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hx11,
    by rw [hr10, hr9]; rfl, hOut, hEff, ?_⟩
  apply cost_eq_of_fields <;> rw [hco10] <;> simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv] <;> omega

private theorem reject_run (s : MachineState) (wt wc wcap : Word)
    (hpc : s.pc = CODE_BASE + 140#64)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx5 : s.getReg .x5 = wt)
    (hx6 : s.getReg .x6 = wc)
    (hx7 : s.getReg .x7 = wcap)
    (hx16 : s.getReg .x16 = OUT_BASE) :
    ∃ s', stepN 7 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 1#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [wt, wc, wcap] ∧
      s'.cost = s.cost + { alu := 3, mem := 3, branch := 1, mulDiv := 0 } := by
  let m1 := writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) wt
  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_mem (by
    have hf : s.code s.pc = some (encode (.SD .x16 .x5 0#12)) := by
      rw [hcode, hpc]; exact fetch_at 35 (.SD .x16 .x5 0#12) rfl (by decide)
    have hA : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have hst := step_SD s .x16 .x5 0#12 hf (by rw [hx16, hA]; exact valid_out_slot 0 (by decide))
    rw [hpc, hx16, hx5, hA] at hst
    simpa [show (CODE_BASE + 140#64) + 4#64 = CODE_BASE + 144#64 by decide, m1] using hst)
  rw [hcode] at hc1
  let m2 := writeDword m1 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) wc
  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_mem (by
    have hf : s1.code s1.pc = some (encode (.SD .x16 .x6 8#12)) := by
      rw [hc1, hp1]; exact fetch_at 36 (.SD .x16 .x6 8#12) rfl (by decide)
    have hr16v : s1.getReg .x16 = OUT_BASE := by rw [hr1]; exact hx16
    have hr6v : s1.getReg .x6 = wc := by rw [hr1]; exact hx6
    have hA : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
    have hst := step_SD s1 .x16 .x6 8#12 hf (by rw [hr16v, hA]; exact valid_out_slot 1 (by decide))
    rw [hp1, hr16v, hr6v, hA, hm1] at hst
    simpa [show (CODE_BASE + 144#64) + 4#64 = CODE_BASE + 148#64 by decide, m2] using hst)
  rw [hc1] at hc2; rw [hco1] at hco2
  let m3 := writeDword m2 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) wcap
  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_mem (by
    have hf : s2.code s2.pc = some (encode (.SD .x16 .x7 16#12)) := by
      rw [hc2, hp2]; exact fetch_at 37 (.SD .x16 .x7 16#12) rfl (by decide)
    have hr16v : s2.getReg .x16 = OUT_BASE := by rw [hr2, hr1]; exact hx16
    have hr7v : s2.getReg .x7 = wcap := by rw [hr2, hr1]; exact hx7
    have hA : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
    have hst := step_SD s2 .x16 .x7 16#12 hf (by rw [hr16v, hA]; exact valid_out_slot 2 (by decide))
    rw [hp2, hr16v, hr7v, hA, hm2] at hst
    simpa [show (CODE_BASE + 148#64) + 4#64 = CODE_BASE + 152#64 by decide, m3] using hst)
  rw [hc2] at hc3; rw [hco2] at hco3
  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
    have hf : s3.code s3.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
      rw [hc3, hp3]; exact fetch_at 38 (.ADDI .x10 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s3 .x10 .x0 1#12 hf
    rw [hp3] at hst
    simpa [show (CODE_BASE + 152#64) + 4#64 = CODE_BASE + 156#64 by decide,
           show s3.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc3] at hc4; rw [hco3] at hco4
  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
    have hf : s4.code s4.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
      rw [hc4, hp4]; exact fetch_at 39 (.ADDI .x11 .x0 1#12) rfl (by decide)
    have hst := step_ADDI s4 .x11 .x0 1#12 hf
    rw [hp4] at hst
    simpa [show (CODE_BASE + 156#64) + 4#64 = CODE_BASE + 160#64 by decide,
           show s4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
  rw [hc4] at hc5; rw [hco4] at hco5
  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
    have hf : s5.code s5.pc = some (encode (.ADDI .x12 .x0 0#12)) := by
      rw [hc5, hp5]; exact fetch_at 40 (.ADDI .x12 .x0 0#12) rfl (by decide)
    have hst := step_ADDI s5 .x12 .x0 0#12 hf
    rw [hp5] at hst
    simpa [show (CODE_BASE + 160#64) + 4#64 = CODE_BASE + 164#64 by decide,
           show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
  rw [hc5] at hc6; rw [hco5] at hco6
  obtain ⟨s7, hs7, hp7, _, hm7, hco7, hr7⟩ := mk_step_ret (by
    have hf : s6.code s6.pc = some (encode (.JALR .x0 .x1 0#12)) := by
      rw [hc6, hp6]; exact fetch_at 41 (.JALR .x0 .x1 0#12) rfl (by decide)
    have hx1v : s6.getReg .x1 = HALT_ADDR := by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hx1
    have hst := step_JALR s6 .x0 .x1 0#12 hf (by rw [hx1v]; decide)
    rw [hx1v] at hst
    simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
  rw [hco6] at hco7
  have hOut : readOutWordsAt OUT_BASE s7.mem 3 = [wt, wc, wcap] := by
    unfold readOutWordsAt
    simp only [List.range, List.range.loop, List.map, hm7, hm6, hm5, hm4, hm3]
    have hO0 : readDword m3 (OUT_BASE + BitVec.ofNat 64 (0 * 8)) = wt := by
      rw [show OUT_BASE + BitVec.ofNat 64 (0 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 0) from rfl]
      rw [readDword_out_after_out _ 0 2 _ (by decide) (by decide) (by decide),
          readDword_out_after_out _ 0 1 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hO1 : readDword m3 (OUT_BASE + BitVec.ofNat 64 (1 * 8)) = wc := by
      rw [show OUT_BASE + BitVec.ofNat 64 (1 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 1) from rfl]
      rw [readDword_out_after_out _ 1 2 _ (by decide) (by decide) (by decide),
          WrelaCore.Isa.Rv64.readDword_writeDword_same]
    have hO2 : readDword m3 (OUT_BASE + BitVec.ofNat 64 (2 * 8)) = wcap := by
      rw [show OUT_BASE + BitVec.ofNat 64 (2 * 8) = OUT_BASE + BitVec.ofNat 64 (8 * 2) from rfl]
      exact WrelaCore.Isa.Rv64.readDword_writeDword_same _ _ _
    change [readDword m3 (OUT_BASE + BitVec.ofNat 64 (0 * 8)),
            readDword m3 (OUT_BASE + BitVec.ofNat 64 (1 * 8)),
            readDword m3 (OUT_BASE + BitVec.ofNat 64 (2 * 8))] = [wt, wc, wcap]
    rw [hO0, hO1, hO2]
  have hStep : stepN 7 s = some s7 := by
    rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
        stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
        stepN_cons 0 s6 s7 hs7]; rfl
  refine ⟨s7, hStep, hp7, by rw [hr7, hr6, hr5, hr4]; rfl, by rw [hr7, hr6, hr5]; rfl,
    by rw [hr7, hr6]; rfl, hOut, ?_⟩
  apply cost_eq_of_fields <;> rw [hco7] <;> simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv] <;> omega

private theorem find_loop_run (wt wc : Word) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = 64 →
      (∃ z, k ≤ z ∧ z < 64 ∧ bitOf wt z = false) →
      (∀ j, j < k → bitOf wt j = true) →
      s.pc = CODE_BASE + 24#64 →
      s.code = loadWords CODE_BASE candidateWords →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = wt →
      s.getReg .x6 = wc →
      s.getReg .x7 = 64#64 →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x17 = EFFECT_BASE →
      s.getReg .x28 = BitVec.ofNat 64 k →
      ∃ steps s' seat,
        stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 44#64 ∧
        s'.code = s.code ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = wt ∧
        s'.getReg .x6 = wc ∧
        s'.getReg .x7 = 64#64 ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.getReg .x17 = EFFECT_BASE ∧
        s'.getReg .x28 = BitVec.ofNat 64 seat ∧
        seat < 64 ∧
        bitOf wt seat = false ∧
        (∀ j, j < seat → bitOf wt j = true) ∧
        s'.cost.alu ≤ s.cost.alu + 3 * rem ∧
        s'.cost.mem = s.cost.mem ∧
        s'.cost.branch ≤ s.cost.branch + 2 * rem ∧
        s'.cost.mulDiv = s.cost.mulDiv := by
  intro rem
  induction rem with
  | zero =>
    intro k _ hSum hEx
    rcases hEx with ⟨z, hkz, hz64, _⟩
    omega
  | succ rem' ih =>
    intro k s hSum hEx hPrev hpc hcode hx1 hx5 hx6 hx7 hx16 hx17 hx28
    have hk64 : k < 64 := by omega
    have hModK : (BitVec.ofNat 64 k).toNat % 64 = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk64]
    obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
      have hf : s.code s.pc = some (encode (.SRL .x29 .x5 .x28)) := by
        rw [hcode, hpc]; exact fetch_at 6 (.SRL .x29 .x5 .x28) rfl (by decide)
      have hst := step_SRL s .x29 .x5 .x28 hf
      rw [hpc, hx5, hx28, hModK] at hst
      simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
    rw [hcode] at hc1
    obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_reg (by
      have hf : s1.code s1.pc = some (encode (.ANDI .x29 .x29 1#12)) := by
        rw [hc1, hp1]; exact fetch_at 7 (.ANDI .x29 .x29 1#12) rfl (by decide)
      have hst := step_ANDI s1 .x29 .x29 1#12 hf
      have hr29 : s1.getReg .x29 = wt >>> k := by rw [hr1]; rfl
      rw [hp1, hr29, show BitVec.signExtend 64 1#12 = 1#64 from rfl] at hst
      simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
    rw [hc1] at hc2; rw [hco1] at hco2
    cases hBit : bitOf wt k
    · have hVal0 : ((wt >>> k) &&& 1#64) = 0#64 := by
        rw [bit_and_1_cases wt k hk64, hBit]; rfl
      obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_pc (by
        have hf : s2.code s2.pc = some (encode (.BEQ .x29 .x0 12#13)) := by
          rw [hc2, hp2]; exact fetch_at 8 (.BEQ .x29 .x0 12#13) rfl (by decide)
        have hst := step_BEQ s2 .x29 .x0 12#13 hf rfl (by rw [hp2]; intro _; decide)
        have hr29 : s2.getReg .x29 = 0#64 := by rw [hr2]; simpa using hVal0
        rw [hp2, hr29, MachineState.getReg_x0] at hst
        simpa [show (CODE_BASE + 32#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 44#64 by decide] using hst)
      rw [hc2] at hc3; rw [hco2] at hco3
      have hStep3 : stepN 3 s = some s3 := by
        rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3]; rfl
      refine ⟨3, s3, k, hStep3, hp3, by rw [hc3, hcode],
        by rw [hr3, hr2, hr1]; exact hx1,
        by rw [hr3, hr2, hr1]; exact hx5,
        by rw [hr3, hr2, hr1]; exact hx6,
        by rw [hr3, hr2, hr1]; exact hx7,
        by rw [hr3, hr2, hr1]; exact hx16,
        by rw [hr3, hr2, hr1]; exact hx17,
        by rw [hr3, hr2, hr1]; exact hx28,
        hk64, hBit, hPrev, ?_, ?_, ?_, ?_⟩
      · rw [hco3]; simp only [cost_add_alu]; omega
      · rw [hco3]; simp only [cost_add_mem]; omega
      · rw [hco3]; simp only [cost_add_branch]; omega
      · rw [hco3]; simp only [cost_add_mulDiv]; omega
    · have hVal1 : ((wt >>> k) &&& 1#64) = 1#64 := by
        rw [bit_and_1_cases wt k hk64, hBit]; rfl
      obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_pc (by
        have hf : s2.code s2.pc = some (encode (.BEQ .x29 .x0 12#13)) := by
          rw [hc2, hp2]; exact fetch_at 8 (.BEQ .x29 .x0 12#13) rfl (by decide)
        have hst := step_BEQ s2 .x29 .x0 12#13 hf rfl (by rw [hp2]; intro _; decide)
        have hr29 : s2.getReg .x29 = 1#64 := by rw [hr2]; simpa using hVal1
        rw [hp2, hr29, MachineState.getReg_x0] at hst
        simpa [show (1#64 == 0#64) = false from rfl,
               show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
      rw [hc2] at hc3; rw [hco2] at hco3
      obtain ⟨s4, hs4, hp4, hc4, _, hco4, hr4⟩ := mk_step_reg (by
        have hf : s3.code s3.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
          rw [hc3, hp3]; exact fetch_at 9 (.ADDI .x28 .x28 1#12) rfl (by decide)
        have hst := step_ADDI s3 .x28 .x28 1#12 hf
        have hr28 : s3.getReg .x28 = BitVec.ofNat 64 k := by rw [hr3, hr2, hr1]; exact hx28
        rw [hp3, hr28, idx_add_1 k (by omega)] at hst
        simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
      rw [hc3] at hc4; rw [hco3] at hco4
      have hExNext : ∃ z, k + 1 ≤ z ∧ z < 64 ∧ bitOf wt z = false := by
        rcases hEx with ⟨z, hkz, hz64, hz0⟩
        have hNe : z ≠ k := by intro hEq; subst hEq; rw [hBit] at hz0; cases hz0
        exact ⟨z, by omega, hz64, hz0⟩
      have hK1Lt64 : k + 1 < 64 := by rcases hExNext with ⟨z, h1, h2, _⟩; omega
      have hUlt : BitVec.ult (BitVec.ofNat 64 (k + 1)) 64#64 = true := by
        rw [BitVec.ult]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
          decide_eq_true_eq]; exact hK1Lt64
      obtain ⟨s5, hs5, hp5, hc5, _, hco5, hr5⟩ := mk_step_pc (by
        have hf : s4.code s4.pc = some (encode (.BLTU .x28 .x7 (-16#13))) := by
          rw [hc4, hp4]; exact fetch_at 10 (.BLTU .x28 .x7 (-16#13)) rfl (by decide)
        have hst := step_BLTU s4 .x28 .x7 (-16#13) hf rfl (by rw [hp4]; intro _; decide)
        have hr28 : s4.getReg .x28 = BitVec.ofNat 64 (k + 1) := by rw [hr4]; rfl
        have hr7v : s4.getReg .x7 = 64#64 := by rw [hr4, hr3, hr2, hr1]; exact hx7
        rw [hp4, hr28, hr7v, hUlt] at hst
        simpa [show (CODE_BASE + 40#64) + BitVec.signExtend 64 (-16#13) = CODE_BASE + 24#64 by decide] using hst)
      rw [hc4] at hc5; rw [hco4] at hco5
      have hPrevNext : ∀ j, j < k + 1 → bitOf wt j = true := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; exact hBit
        · exact hPrev j (by omega)
      obtain ⟨stepsR, sF, seat, hsR, hpF, hcF, hx1F, hx5F, hx6F, hx7F, hx16F, hx17F, hx28F,
        hs64, hs0, hsPrev, hAluF, hMemF, hBrF, hMdF⟩ :=
        ih (k + 1) s5 (by omega) hExNext hPrevNext hp5 hc5
          (by rw [hr5, hr4, hr3, hr2, hr1]; exact hx1)
          (by rw [hr5, hr4, hr3, hr2, hr1]; exact hx5)
          (by rw [hr5, hr4, hr3, hr2, hr1]; exact hx6)
          (by rw [hr5, hr4, hr3, hr2, hr1]; exact hx7)
          (by rw [hr5, hr4, hr3, hr2, hr1]; exact hx16)
          (by rw [hr5, hr4, hr3, hr2, hr1]; exact hx17)
          (by rw [hr5, hr4]; rfl)
      have hStep5 : stepN 5 s = some s5 := by
        rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
            stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
      refine ⟨5 + stepsR, sF, seat, stepN_trans hStep5 hsR,
        hpF, by rw [hcF, hc5, hcode], hx1F, hx5F, hx6F, hx7F, hx16F, hx17F, hx28F,
        hs64, hs0, hsPrev, ?_, ?_, ?_, ?_⟩
      · rw [hco5] at hAluF; simp only [cost_add_alu] at hAluF; omega
      · rw [hMemF, hco5]; simp only [cost_add_mem]; omega
      · rw [hco5] at hBrF; simp only [cost_add_branch] at hBrF; omega
      · rw [hMdF, hco5]; simp only [cost_add_mulDiv]; omega

private theorem eval_reserve_ensure (wt wc : Word) (seat : Nat)
    (hSeat : seat < 64) (hZero : bitOf wt seat = false)
    (hPrev : ∀ j, j < seat → bitOf wt j = true) (hCntLt : wc.toNat < 64) :
    let wt' := wt ||| (1#64 <<< seat)
    let wc' := wc + 1#64
    let sOld : CanonEnv := [("taken", .u64 wt.toNat), ("count", .u64 wc.toNat), ("cap", .u64 64)]
    let sNew : CanonEnv := [("taken", .u64 wt'.toNat), ("count", .u64 wc'.toNat), ("cap", .u64 64)]
    let curEnv : CanonEnv := [("result", .u64 seat)] ++ sOld
    evalProp sOld curEnv sNew reserveHandler.ensure := by
  intro wt' wc' sOld sNew curEnv
  have h0R : u64InRange 0 = true := by decide
  have h1R : u64InRange 1 = true := by decide
  have hLkRes : envLookup curEnv "result" = some (.u64 seat) := rfl
  have hLkCap : envLookup curEnv "cap" = some (.u64 64) := rfl
  have hLkOldT : envLookup sOld "taken" = some (.u64 wt.toNat) := rfl
  have hLkOldC : envLookup sOld "count" = some (.u64 wc.toNat) := rfl
  have hLkNewT : envLookup sNew "taken" = some (.u64 wt'.toNat) := rfl
  have hLkNewC : envLookup sNew "count" = some (.u64 wc'.toNat) := rfl
  have hBit0 : ((wt >>> seat) &&& 1#64).toNat = 0 := by
    rw [bit_and_1_cases wt seat hSeat, hZero]; rfl
  have hCapS : decide (seat > CANON_MAX_LIST_LEN) = false :=
    decide_eq_false (by unfold CANON_MAX_LIST_LEN; omega)
  have hQ : WrelaCore.Core.Canonical.evalExpr 253 sOld curEnv sNew
      (.quant .forallQ "j" (.u64Lit 0) (.var "result")
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1))) =
      some (.bool true) := by
    have hLo : WrelaCore.Core.Canonical.evalExpr 252 sOld curEnv sNew (.u64Lit 0) = some (.u64 0) := rfl
    have hHi : WrelaCore.Core.Canonical.evalExpr 252 sOld curEnv sNew (.var "result") = some (.u64 seat) := hLkRes
    have hCapOr : (decide (seat < 0) || decide (seat - 0 > CANON_MAX_LIST_LEN)) = false := by
      simp [CANON_MAX_LIST_LEN]; omega
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only
    rw [hLo, hHi]; dsimp only
    rw [hCapOr]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.zero_add, List.map_id']
    suffices hF : ∀ ks : List Nat, (∀ k ∈ ks, k < seat) →
        ks.foldlM (fun acc k =>
          if !acc then some false
          else match WrelaCore.Core.Canonical.evalExpr 252 sOld (envBind curEnv "j" (.u64 k)) sNew
              (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)) with
            | some (.bool b) => some b
            | _ => none) true = some true by
      exact congrArg (Option.map CanonVal.bool) (hF (List.range seat) (fun k hk => List.mem_range.mp hk))
    intro ks hks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      have hk : k < seat := hks k (List.Mem.head _)
      have hk64 : k < 64 := by omega
      have hBit1 : ((wt >>> k) &&& 1#64).toNat = 1 := by
        rw [bit_and_1_cases wt k hk64, hPrev k hk]; rfl
      have hLkJ : envLookup (envBind curEnv "j" (.u64 k)) "j" = some (.u64 k) := rfl
      have hStep : WrelaCore.Core.Canonical.evalExpr 252 sOld (envBind curEnv "j" (.u64 k)) sNew
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)) =
          some (.bool true) := by
        simp only [WrelaCore.Core.Canonical.evalExpr, hLkOldT, hLkJ, h1R, evalBinOp,
          evalValEq, hk64, ↓reduceIte, Option.map_some]
        rw [ofNat64_toNat_eq, ofNat64_toNat_eq, show BitVec.ofNat 64 1 = 1#64 from rfl, hBit1]
        rfl
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hStep,
        bind, Option.bind]
      exact ih (fun x hx => hks x (List.Mem.tail _ hx))
  have hWcAdd : wc'.toNat = wc.toNat + 1 := by
    simp only [wc', BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hU64 : u64InRange (wc.toNat + 1) = true := by unfold u64InRange; exact decide_eq_true (by omega)
  have hOrEq : (BitVec.ofNat 64 wt.toNat ||| BitVec.ofNat 64 ((BitVec.ofNat 64 1 <<< seat).toNat)).toNat = wt'.toNat := by
    rw [ofNat64_toNat_eq, ofNat64_toNat_eq]
  have hTail : WrelaCore.Core.Canonical.evalExpr 253 sOld curEnv sNew
      (.binOp .and
        (.binOp .eq (.next "taken") (.binOp .bitOr (.old "taken") (.binOp .shl (.u64Lit 1) (.var "result"))))
        (.binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1)))) =
      some (.bool true) := by
    simp only [WrelaCore.Core.Canonical.evalExpr, hLkRes, hLkOldT, hLkOldC, hLkNewT, hLkNewC,
      h1R, evalBinOp, evalValEq, hSeat, ↓reduceIte, hU64, hOrEq, hWcAdd, beq_self_eq_true,
      Option.map_some]
    rfl
  have hA3 : WrelaCore.Core.Canonical.evalExpr 254 sOld curEnv sNew
      (.binOp .and
        (.quant .forallQ "j" (.u64Lit 0) (.var "result")
          (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)))
        (.binOp .and
          (.binOp .eq (.next "taken") (.binOp .bitOr (.old "taken") (.binOp .shl (.u64Lit 1) (.var "result"))))
          (.binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1))))) =
      some (.bool true) := by
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [hQ, hTail]; rfl
  have hB0Eval : WrelaCore.Core.Canonical.evalExpr 254 sOld curEnv sNew
      (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "result")) (.u64Lit 1)) (.u64Lit 0)) =
      some (.bool true) := by
    simp only [WrelaCore.Core.Canonical.evalExpr, hLkRes, hLkOldT, h0R, h1R, evalBinOp, evalValEq,
      hSeat, ↓reduceIte, Option.map_some]
    rw [ofNat64_toNat_eq, ofNat64_toNat_eq, show BitVec.ofNat 64 1 = 1#64 from rfl, hBit0]
    rfl
  have hA2 : WrelaCore.Core.Canonical.evalExpr 255 sOld curEnv sNew
      (.binOp .and
        (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "result")) (.u64Lit 1)) (.u64Lit 0))
        (.binOp .and
          (.quant .forallQ "j" (.u64Lit 0) (.var "result")
            (.binOp .eq (.binOp .bitAnd (.binOp .shr (.old "taken") (.var "j")) (.u64Lit 1)) (.u64Lit 1)))
          (.binOp .and
            (.binOp .eq (.next "taken") (.binOp .bitOr (.old "taken") (.binOp .shl (.u64Lit 1) (.var "result"))))
            (.binOp .eq (.next "count") (.binOp .add (.old "count") (.u64Lit 1)))))) =
      some (.bool true) := by
    unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [hB0Eval, hA3]; rfl
  have hLtCap : WrelaCore.Core.Canonical.evalExpr 255 sOld curEnv sNew
      (.binOp .lt (.var "result") (.var "cap")) = some (.bool true) := by
    simp only [WrelaCore.Core.Canonical.evalExpr, hLkRes, hLkCap, evalBinOp, decide_eq_true hSeat]
  unfold evalProp reserveHandler
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  unfold WrelaCore.Core.Canonical.evalExpr; dsimp only; rw [hLtCap, hA2]; rfl

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨by decide, fun p hp => by simp at hp, fun ec hec => by simp at hec; subst hec; decide⟩
    · exact ⟨by decide, fun p hp => by simp at hp; subst hp; rfl, fun ec hec => by simp at hec; subst hec; decide⟩
  · intro st hIdx hh a0 a1 a2 eTape soTape
    dsimp only
    intro hStLen hInv hDom
    rcases st with _ | ⟨wt, st1⟩
    · simp at hStLen
    rcases st1 with _ | ⟨wc, st2⟩
    · simp at hStLen
    rcases st2 with _ | ⟨wcap, st3⟩
    · simp at hStLen
    cases st3 with
    | cons _ _ => simp at hStLen
    | nil =>
      have hInvData := inv_extract wt wc wcap (hInv _ (by simp))
      rcases hInvData with ⟨hCap64, hCntPop, hCntLe⟩
      subst hCap64
      let s0 := initMachineStateAtFrame standardFrame candidateWords [wt, wc, 64#64] (BitVec.ofNat 64 hIdx) a0 a1 a2 eTape soTape
      have hCode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
      have hPc0 : s0.pc = CODE_BASE := rfl
      have hX1 : s0.getReg .x1 = HALT_ADDR := rfl
      have hX10 : s0.getReg .x10 = IN_BASE := rfl
      have hX12 : s0.getReg .x12 = BitVec.ofNat 64 hIdx := rfl
      have hX13 : s0.getReg .x13 = a0 := rfl
      have hX16 : s0.getReg .x16 = OUT_BASE := rfl
      have hX17 : s0.getReg .x17 = EFFECT_BASE := rfl
      have hMem0Eq : s0.mem = initMemWords IN_BASE [wt, wc, 64#64] := rfl
      have hIn0 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 0)) = wt := by
        rw [hMem0Eq]; exact readDword_initMemWords IN_BASE [wt, wc, 64#64] 0 (by simp) (by simp)
      have hIn1 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 1)) = wc := by
        rw [hMem0Eq]; exact readDword_initMemWords IN_BASE [wt, wc, 64#64] 1 (by simp) (by simp)
      have hIn2 : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * 2)) = 64#64 := by
        rw [hMem0Eq]; exact readDword_initMemWords IN_BASE [wt, wc, 64#64] 2 (by simp) (by simp)
      obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
        have hf : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
          rw [hCode0, hPc0]; exact fetch_at 0 (.LD .x5 .x10 0#12) rfl (by decide)
        have hA : IN_BASE + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * 0) := rfl
        have hst := step_LD s0 .x5 .x10 0#12 hf (by rw [hX10, hA]; exact valid_in_slot 0 (by decide))
        rw [hPc0, hX10, hA, hIn0] at hst; exact hst) (by decide)
      rw [hCode0] at hc1
      obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
        have hf : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by
          rw [hc1, hp1]; exact fetch_at 1 (.LD .x6 .x10 8#12) rfl (by decide)
        have hr10 : s1.getReg .x10 = IN_BASE := by rw [hr1]; exact hX10
        have hA : IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * 1) := rfl
        have hst := step_LD s1 .x6 .x10 8#12 hf (by rw [hr10, hA]; exact valid_in_slot 1 (by decide))
        rw [hp1, hr10, hA, hm1, hIn1] at hst
        simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
      rw [hc1] at hc2; rw [hco1] at hco2
      obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_reg (by
        have hf : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by
          rw [hc2, hp2]; exact fetch_at 2 (.LD .x7 .x10 16#12) rfl (by decide)
        have hr10 : s2.getReg .x10 = IN_BASE := by rw [hr2, hr1]; exact hX10
        have hA : IN_BASE + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * 2) := rfl
        have hst := step_LD s2 .x7 .x10 16#12 hf (by rw [hr10, hA]; exact valid_in_slot 2 (by decide))
        rw [hp2, hr10, hA, hm2, hm1, hIn2] at hst
        simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
      rw [hc2] at hc3; rw [hco2] at hco3
      rcases (show hIdx = 0 ∨ hIdx = 1 by simp at hh; omega) with rfl | rfl
      · -- hIdx = 0: reserve()
        obtain ⟨s4, hs4, hp4, hc4, _, hco4, hr4⟩ := mk_step_pc (by
          have hf : s3.code s3.pc = some (encode (.BNE .x12 .x0 56#13)) := by
            rw [hc3, hp3]; exact fetch_at 3 (.BNE .x12 .x0 56#13) rfl (by decide)
          have hst := step_BNE s3 .x12 .x0 56#13 hf rfl (by rw [hp3]; intro _; decide)
          have hr12 : s3.getReg .x12 = 0#64 := by rw [hr3, hr2, hr1]; exact hX12
          rw [hp3, hr12, MachineState.getReg_x0] at hst
          simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst)
        rw [hc3] at hc4; rw [hco3] at hco4
        by_cases hFull : wc.toNat ≥ 64
        · have hUltF : BitVec.ult wc 64#64 = false := by
            rw [BitVec.ult]; simp only [decide_eq_false_iff_not]; change ¬ (wc.toNat < 64); omega
          obtain ⟨s5, hs5, hp5, hc5, _, hco5, hr5⟩ := mk_step_pc (by
            have hf : s4.code s4.pc = some (encode (.BGEU .x6 .x7 124#13)) := by
              rw [hc4, hp4]; exact fetch_at 4 (.BGEU .x6 .x7 124#13) rfl (by decide)
            have hst := step_BGEU s4 .x6 .x7 124#13 hf rfl (by rw [hp4]; intro _; decide)
            have hr6v : s4.getReg .x6 = wc := by rw [hr4, hr3, hr2]; rfl
            have hr7v : s4.getReg .x7 = 64#64 := by rw [hr4, hr3]; rfl
            rw [hp4, hr6v, hr7v, hUltF] at hst
            simpa [show (CODE_BASE + 16#64) + BitVec.signExtend 64 124#13 = CODE_BASE + 140#64 by decide] using hst)
          rw [hc4] at hc5; rw [hco4] at hco5
          obtain ⟨sF, hsF, hpF, hx10F, hx11F, hx12F, hOutF, hcoF⟩ :=
            reject_run s5 wt wc 64#64 hp5 hc5
              (by rw [hr5, hr4, hr3, hr2, hr1]; exact hX1)
              (by rw [hr5, hr4, hr3, hr2, hr1]; rfl)
              (by rw [hr5, hr4, hr3, hr2]; rfl)
              (by rw [hr5, hr4, hr3]; rfl)
              (by rw [hr5, hr4, hr3, hr2, hr1]; exact hX16)
          have hStep5 : stepN 5 s0 = some s5 := by
            rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
                stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
          refine ⟨5 + 7, sF, [], stepN_trans hStep5 hsF, hpF, ?_,
            by rw [hx12F]; decide, by simp [hx12F, readEffectsAt, rv64EffectsToCanon?],
            ?_, ?_⟩
          · have hA0 : s0.cost.alu = 0 := rfl
            have hM0 : s0.cost.mem = 0 := rfl
            have hB0 : s0.cost.branch = 0 := rfl
            have hD0 : s0.cost.mulDiv = 0 := rfl
            rw [hcoF, hco5]
            refine ⟨by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_alu, hA0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_mem, hM0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_branch, hB0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_mulDiv, hD0]; omega⟩
          · dsimp only [standardFrame, List.length]; rw [hOutF]; exact hInv
          · dsimp only [standardFrame, List.length]; rw [hOutF]
            simp only [hx10F, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
            refine ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
            intro hAcc; unfold evalProp reserveHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
            simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
              envLookup, evalBinOp] at hAcc; omega
        · have hCntLt : wc.toNat < 64 := by omega
          have hUltT : BitVec.ult wc 64#64 = true := by
            rw [BitVec.ult]; simp only [decide_eq_true_eq]; exact hCntLt
          obtain ⟨s5, hs5, hp5, hc5, _, hco5, hr5⟩ := mk_step_pc (by
            have hf : s4.code s4.pc = some (encode (.BGEU .x6 .x7 124#13)) := by
              rw [hc4, hp4]; exact fetch_at 4 (.BGEU .x6 .x7 124#13) rfl (by decide)
            have hst := step_BGEU s4 .x6 .x7 124#13 hf rfl (by rw [hp4]; intro _; decide)
            have hr6v : s4.getReg .x6 = wc := by rw [hr4, hr3, hr2]; rfl
            have hr7v : s4.getReg .x7 = 64#64 := by rw [hr4, hr3]; rfl
            rw [hp4, hr6v, hr7v, hUltT] at hst
            simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst)
          rw [hc4] at hc5; rw [hco4] at hco5
          obtain ⟨s6, hs6, hp6, hc6, _, hco6, hr6⟩ := mk_step_reg (by
            have hf : s5.code s5.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
              rw [hc5, hp5]; exact fetch_at 5 (.ADDI .x28 .x0 0#12) rfl (by decide)
            have hst := step_ADDI s5 .x28 .x0 0#12 hf
            rw [hp5] at hst
            simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide,
                   show s5.getReg .x0 + BitVec.signExtend 64 0#12 = BitVec.ofNat 64 0 by simp] using hst) (by decide)
          rw [hc5] at hc6; rw [hco5] at hco6
          have hExZero : ∃ z, 0 ≤ z ∧ z < 64 ∧ bitOf wt z = false := by
            obtain ⟨z, hz64, hz0⟩ := exists_zero_bit_of_popcount_lt wt (by omega)
            exact ⟨z, Nat.zero_le _, hz64, hz0⟩
          obtain ⟨stepsL, sL, seat, hsL, hpL, hcL, hx1L, hx5L, hx6L, hx7L, hx16L, hx17L, hx28L,
            hSeat64, hSeat0, hSeatPrev, hAluL, hMemL, hBrL, hMdL⟩ :=
            find_loop_run wt wc 64 0 s6 rfl hExZero (fun _ hj => by omega) hp6 hc6
              (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hX1)
              (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
              (by rw [hr6, hr5, hr4, hr3, hr2]; rfl)
              (by rw [hr6, hr5, hr4, hr3]; rfl)
              (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hX16)
              (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; exact hX17)
              (by rw [hr6]; rfl)
          rw [hc6] at hcL
          have hModS : (BitVec.ofNat 64 seat).toNat % 64 = seat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : seat < 2 ^ 64), Nat.mod_eq_of_lt hSeat64]
          obtain ⟨s12, hs12, hp12, hc12, _, hco12, hr12⟩ := mk_step_reg (by
            have hf : sL.code sL.pc = some (encode (.ADDI .x30 .x0 1#12)) := by
              rw [hcL, hpL]; exact fetch_at 11 (.ADDI .x30 .x0 1#12) rfl (by decide)
            have hst := step_ADDI sL .x30 .x0 1#12 hf
            rw [hpL] at hst
            simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide,
                   show sL.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
          rw [hcL] at hc12
          obtain ⟨s13, hs13, hp13, hc13, _, hco13, hr13⟩ := mk_step_reg (by
            have hf : s12.code s12.pc = some (encode (.SLL .x30 .x30 .x28)) := by
              rw [hc12, hp12]; exact fetch_at 12 (.SLL .x30 .x30 .x28) rfl (by decide)
            have hst := step_SLL s12 .x30 .x30 .x28 hf
            have hr30 : s12.getReg .x30 = 1#64 := by rw [hr12]; rfl
            have hr28 : s12.getReg .x28 = BitVec.ofNat 64 seat := by rw [hr12]; exact hx28L
            rw [hp12, hr30, hr28, hModS] at hst
            simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
          rw [hc12] at hc13; rw [hco12] at hco13
          obtain ⟨s14, hs14, hp14, hc14, _, hco14, hr14⟩ := mk_step_reg (by
            have hf : s13.code s13.pc = some (encode (.OR .x5 .x5 .x30)) := by
              rw [hc13, hp13]; exact fetch_at 13 (.OR .x5 .x5 .x30) rfl (by decide)
            have hst := step_OR s13 .x5 .x5 .x30 hf
            have hr5v : s13.getReg .x5 = wt := by rw [hr13, hr12]; exact hx5L
            have hr30v : s13.getReg .x30 = 1#64 <<< seat := by rw [hr13]; rfl
            rw [hp13, hr5v, hr30v] at hst
            simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
          rw [hc13] at hc14; rw [hco13] at hco14
          obtain ⟨s15, hs15, hp15, hc15, _, hco15, hr15⟩ := mk_step_reg (by
            have hf : s14.code s14.pc = some (encode (.ADDI .x6 .x6 1#12)) := by
              rw [hc14, hp14]; exact fetch_at 14 (.ADDI .x6 .x6 1#12) rfl (by decide)
            have hst := step_ADDI s14 .x6 .x6 1#12 hf
            have hr6v : s14.getReg .x6 = wc := by rw [hr14, hr13, hr12]; exact hx6L
            rw [hp14, hr6v, show BitVec.signExtend 64 1#12 = 1#64 from rfl] at hst
            simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
          rw [hc14] at hc15; rw [hco14] at hco15
          obtain ⟨s16, hs16, hp16, hc16, _, hco16, hr16⟩ := mk_step_reg (by
            have hf : s15.code s15.pc = some (encode (.ADDI .x11 .x28 0#12)) := by
              rw [hc15, hp15]; exact fetch_at 15 (.ADDI .x11 .x28 0#12) rfl (by decide)
            have hst := step_ADDI s15 .x11 .x28 0#12 hf
            have hr28v : s15.getReg .x28 = BitVec.ofNat 64 seat := by rw [hr15, hr14, hr13, hr12]; exact hx28L
            rw [hp15, hr28v, add_zero_imm] at hst
            simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst) (by decide)
          rw [hc15] at hc16; rw [hco15] at hco16
          obtain ⟨s17, hs17, hp17, hc17, _, hco17, hr17⟩ := mk_step_pc (by
            have hf : s16.code s16.pc = some (encode (.BEQ .x0 .x0 36#13)) := by
              rw [hc16, hp16]; exact fetch_at 16 (.BEQ .x0 .x0 36#13) rfl (by decide)
            have hst := step_BEQ s16 .x0 .x0 36#13 hf rfl (by rw [hp16]; intro _; decide)
            rw [hp16] at hst
            simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 36#13 = CODE_BASE + 100#64 by decide] using hst)
          rw [hc16] at hc17; rw [hco16] at hco17
          obtain ⟨sF, hsF, hpF, hx10F, hx11F, hx12F, hOutF, hEffF, hcoF⟩ :=
            emit_ok_run s17 (wt ||| (1#64 <<< seat)) (wc + 1#64) 64#64 (BitVec.ofNat 64 seat) hp17 hc17
              (by rw [hr17, hr16, hr15, hr14, hr13, hr12]; exact hx1L)
              (by rw [hr17, hr16, hr15, hr14]; rfl)
              (by rw [hr17, hr16, hr15]; rfl)
              (by rw [hr17, hr16, hr15, hr14, hr13, hr12]; exact hx7L)
              (by rw [hr17, hr16]; rfl)
              (by rw [hr17, hr16, hr15, hr14, hr13, hr12]; exact hx16L)
              (by rw [hr17, hr16, hr15, hr14, hr13, hr12]; exact hx17L)
          have hNewPop : (wc + 1#64).toNat = popcount64 (wt ||| (1#64 <<< seat)) := by
            rw [popcount64_set_bit wt seat hSeat64 hSeat0, ← hCntPop, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hSeatNat : (BitVec.ofNat 64 seat).toNat = seat := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hStep6a : stepN 6 s0 = some s6 := by
            rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
                stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6]; rfl
          have hStep6b : stepN 6 sL = some s17 := by
            rw [stepN_cons 5 sL s12 hs12, stepN_cons 4 s12 s13 hs13, stepN_cons 3 s13 s14 hs14,
                stepN_cons 2 s14 s15 hs15, stepN_cons 1 s15 s16 hs16, stepN_cons 0 s16 s17 hs17]; rfl
          refine ⟨6 + stepsL + 6 + 10, sF, [("seat_reserved", [.u64 seat])],
            stepN_trans (stepN_trans (stepN_trans hStep6a hsL) hStep6b) hsF, hpF, ?_,
            by rw [hx12F]; decide, ?_, ?_, ?_⟩
          · rw [hco6] at hAluL hMemL hBrL hMdL
            have hA0 : s0.cost.alu = 0 := rfl
            have hM0 : s0.cost.mem = 0 := rfl
            have hB0 : s0.cost.branch = 0 := rfl
            have hD0 : s0.cost.mulDiv = 0 := rfl
            simp only [cost_add_alu, hA0] at hAluL
            simp only [cost_add_mem, hM0] at hMemL
            simp only [cost_add_branch, hB0] at hBrL
            simp only [cost_add_mulDiv, hD0] at hMdL
            simp only [CostVec.le, CostBound.eval, candidateCostBound, AxisBound.eval, hcoF, hco17]
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [cost_add_alu]; omega
            · simp only [cost_add_mem]; omega
            · simp only [cost_add_branch]; omega
            · simp only [cost_add_mulDiv]; omega
          · dsimp only [standardFrame]; rw [hx12F]
            change rv64EffectsToCanon? reserveHandler.emits (readEffectsAt EFFECT_BASE sF.mem 1) = _
            rw [hEffF]
            simp [rv64EffectsToCanon?, rv64EffectToCanon?, wordToCanonVal, hSeatNat]
          · dsimp only [standardFrame, List.length]; rw [hOutF]
            intro inv hMem; simp only [List.mem_singleton] at hMem; subst hMem
            exact inv_make (wt ||| (1#64 <<< seat)) (wc + 1#64) 64#64 rfl hNewPop
          · dsimp only [standardFrame, List.length]; rw [hOutF]
            simp only [hx10F, beq_self_eq_true, ↓reduceIte, hx11F, wordToCanonVal, hSeatNat]
            refine ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, ?_, ?_, ?_, ?_, ?_⟩
            · intro f hf hNotCh; simp at hf hNotCh
              rcases hf with rfl | rfl | rfl
              · simp at hNotCh
              · simp at hNotCh
              · rfl
            · unfold evalProp reserveHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
              simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                envLookup, evalBinOp, hCntLt]
            · rfl
            · exact eval_reserve_ensure wt wc seat hSeat64 hSeat0 hSeatPrev hCntLt
            · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
              exact ⟨.u64 64, rfl, rfl⟩
      · -- hIdx = 1: release(seat = a0)
        have hSeat64 : a0.toNat < 64 := by
          rcases hDom with ⟨h', hh', hNm, pEnv, hpEnv, hDomE⟩
          simp at hh' hNm
          rcases hh' with rfl | rfl
          · simp at hNm
          · have hpEq : pEnv = [("seat", .u64 a0.toNat)] := by
              simp [bindParams, wordToCanonVal] at hpEnv; exact hpEnv.symm
            subst hpEq
            unfold evalProp at hDomE; rw [show CANON_EVAL_FUEL = 256 from rfl] at hDomE
            simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
              envLookup, evalBinOp] at hDomE
            exact hDomE
        have hModS : a0.toNat % 64 = a0.toNat := Nat.mod_eq_of_lt hSeat64
        obtain ⟨s4, hs4, hp4, hc4, _, hco4, hr4⟩ := mk_step_pc (by
          have hf : s3.code s3.pc = some (encode (.BNE .x12 .x0 56#13)) := by
            rw [hc3, hp3]; exact fetch_at 3 (.BNE .x12 .x0 56#13) rfl (by decide)
          have hst := step_BNE s3 .x12 .x0 56#13 hf rfl (by rw [hp3]; intro _; decide)
          have hr12 : s3.getReg .x12 = 1#64 := by rw [hr3, hr2, hr1]; exact hX12
          rw [hp3, hr12, MachineState.getReg_x0] at hst
          simpa [show (CODE_BASE + 12#64) + BitVec.signExtend 64 56#13 = CODE_BASE + 68#64 by decide] using hst)
        rw [hc3] at hc4; rw [hco3] at hco4
        obtain ⟨s5, hs5, hp5, hc5, _, hco5, hr5⟩ := mk_step_reg (by
          have hf : s4.code s4.pc = some (encode (.SRL .x29 .x5 .x13)) := by
            rw [hc4, hp4]; exact fetch_at 17 (.SRL .x29 .x5 .x13) rfl (by decide)
          have hst := step_SRL s4 .x29 .x5 .x13 hf
          have hr5v : s4.getReg .x5 = wt := by rw [hr4, hr3, hr2, hr1]; rfl
          have hr13v : s4.getReg .x13 = a0 := by rw [hr4, hr3, hr2, hr1]; exact hX13
          rw [hp4, hr5v, hr13v, hModS] at hst
          simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst) (by decide)
        rw [hc4] at hc5; rw [hco4] at hco5
        obtain ⟨s6, hs6, hp6, hc6, _, hco6, hr6⟩ := mk_step_reg (by
          have hf : s5.code s5.pc = some (encode (.ANDI .x29 .x29 1#12)) := by
            rw [hc5, hp5]; exact fetch_at 18 (.ANDI .x29 .x29 1#12) rfl (by decide)
          have hst := step_ANDI s5 .x29 .x29 1#12 hf
          have hr29v : s5.getReg .x29 = wt >>> a0.toNat := by rw [hr5]; rfl
          rw [hp5, hr29v, show BitVec.signExtend 64 1#12 = 1#64 from rfl] at hst
          simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst) (by decide)
        rw [hc5] at hc6; rw [hco5] at hco6
        cases hBit : bitOf wt a0.toNat
        · have hVal0 : ((wt >>> a0.toNat) &&& 1#64) = 0#64 := by
            rw [bit_and_1_cases wt a0.toNat hSeat64, hBit]; rfl
          obtain ⟨s7, hs7, hp7, hc7, _, hco7, hr7⟩ := mk_step_pc (by
            have hf : s6.code s6.pc = some (encode (.BEQ .x29 .x0 64#13)) := by
              rw [hc6, hp6]; exact fetch_at 19 (.BEQ .x29 .x0 64#13) rfl (by decide)
            have hst := step_BEQ s6 .x29 .x0 64#13 hf rfl (by rw [hp6]; intro _; decide)
            have hr29v : s6.getReg .x29 = 0#64 := by rw [hr6]; simpa using hVal0
            rw [hp6, hr29v, MachineState.getReg_x0] at hst
            simpa [show (CODE_BASE + 76#64) + BitVec.signExtend 64 64#13 = CODE_BASE + 140#64 by decide] using hst)
          rw [hc6] at hc7; rw [hco6] at hco7
          obtain ⟨sF, hsF, hpF, hx10F, hx11F, hx12F, hOutF, hcoF⟩ :=
            reject_run s7 wt wc 64#64 hp7 hc7
              (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX1)
              (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
              (by rw [hr7, hr6, hr5, hr4, hr3, hr2]; rfl)
              (by rw [hr7, hr6, hr5, hr4, hr3]; rfl)
              (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX16)
          have hStep7 : stepN 7 s0 = some s7 := by
            rw [stepN_cons 6 s0 s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                stepN_cons 0 s6 s7 hs7]; rfl
          refine ⟨7 + 7, sF, [], stepN_trans hStep7 hsF, hpF, ?_,
            by rw [hx12F]; decide, by simp [hx12F, readEffectsAt, rv64EffectsToCanon?],
            ?_, ?_⟩
          · have hA0 : s0.cost.alu = 0 := rfl
            have hM0 : s0.cost.mem = 0 := rfl
            have hB0 : s0.cost.branch = 0 := rfl
            have hD0 : s0.cost.mulDiv = 0 := rfl
            rw [hcoF, hco7]
            refine ⟨by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_alu, hA0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_mem, hM0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_branch, hB0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_mulDiv, hD0]; omega⟩
          · dsimp only [standardFrame, List.length]; rw [hOutF]; exact hInv
          · dsimp only [standardFrame, List.length]; rw [hOutF]
            simp only [hx10F, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
            refine ⟨releaseHandler, by simp [releaseHandler], rfl, [("seat", .u64 a0.toNat)], rfl,
              fun _ _ _ => rfl, ?_, rfl, rfl⟩
            intro hAcc; unfold evalProp releaseHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
            have h1R : u64InRange 1 = true := by decide
            simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
              envLookup, h1R, evalBinOp, evalValEq, hSeat64] at hAcc
            rw [nat_shr_mod2_eq, hVal0] at hAcc
            cases hAcc
        · have hVal1 : ((wt >>> a0.toNat) &&& 1#64) = 1#64 := by
            rw [bit_and_1_cases wt a0.toNat hSeat64, hBit]; rfl
          obtain ⟨s7, hs7, hp7, hc7, _, hco7, hr7⟩ := mk_step_pc (by
            have hf : s6.code s6.pc = some (encode (.BEQ .x29 .x0 64#13)) := by
              rw [hc6, hp6]; exact fetch_at 19 (.BEQ .x29 .x0 64#13) rfl (by decide)
            have hst := step_BEQ s6 .x29 .x0 64#13 hf rfl (by rw [hp6]; intro _; decide)
            have hr29v : s6.getReg .x29 = 1#64 := by rw [hr6]; simpa using hVal1
            rw [hp6, hr29v, MachineState.getReg_x0] at hst
            simpa [show (1#64 == 0#64) = false from rfl,
                   show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst)
          rw [hc6] at hc7; rw [hco6] at hco7
          have hPopGe1 : 1 ≤ wc.toNat := by
            have hCl := popcount64_clear_bit wt a0.toNat hSeat64 hBit
            omega
          obtain ⟨s8, hs8, hp8, hc8, _, hco8, hr8⟩ := mk_step_reg (by
            have hf : s7.code s7.pc = some (encode (.ADDI .x30 .x0 1#12)) := by
              rw [hc7, hp7]; exact fetch_at 20 (.ADDI .x30 .x0 1#12) rfl (by decide)
            have hst := step_ADDI s7 .x30 .x0 1#12 hf
            rw [hp7] at hst
            simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide,
                   show s7.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
          rw [hc7] at hc8; rw [hco7] at hco8
          obtain ⟨s9, hs9, hp9, hc9, _, hco9, hr9⟩ := mk_step_reg (by
            have hf : s8.code s8.pc = some (encode (.SLL .x30 .x30 .x13)) := by
              rw [hc8, hp8]; exact fetch_at 21 (.SLL .x30 .x30 .x13) rfl (by decide)
            have hst := step_SLL s8 .x30 .x30 .x13 hf
            have hr30v : s8.getReg .x30 = 1#64 := by rw [hr8]; rfl
            have hr13v : s8.getReg .x13 = a0 := by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX13
            rw [hp8, hr30v, hr13v, hModS] at hst
            simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide] using hst) (by decide)
          rw [hc8] at hc9; rw [hco8] at hco9
          obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_step_reg (by
            have hf : s9.code s9.pc = some (encode (.XOR .x5 .x5 .x30)) := by
              rw [hc9, hp9]; exact fetch_at 22 (.XOR .x5 .x5 .x30) rfl (by decide)
            have hst := step_XOR s9 .x5 .x5 .x30 hf
            have hr5v : s9.getReg .x5 = wt := by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl
            have hr30v : s9.getReg .x30 = 1#64 <<< a0.toNat := by rw [hr9]; rfl
            rw [hp9, hr5v, hr30v] at hst
            simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide] using hst) (by decide)
          rw [hc9] at hc10; rw [hco9] at hco10
          obtain ⟨s11, hs11, hp11, hc11, _, hco11, hr11⟩ := mk_step_reg (by
            have hf : s10.code s10.pc = some (encode (.ADDI .x6 .x6 (0xfff#12))) := by
              rw [hc10, hp10]; exact fetch_at 23 (.ADDI .x6 .x6 (0xfff#12)) rfl (by decide)
            have hst := step_ADDI s10 .x6 .x6 (0xfff#12) hf
            have hr6v : s10.getReg .x6 = wc := by rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]; rfl
            rw [hp10, hr6v, sub_one_imm wc hPopGe1] at hst
            simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
          rw [hc10] at hc11; rw [hco10] at hco11
          obtain ⟨s12, hs12, hp12, hc12, _, hco12, hr12⟩ := mk_step_reg (by
            have hf : s11.code s11.pc = some (encode (.ADDI .x11 .x13 0#12)) := by
              rw [hc11, hp11]; exact fetch_at 24 (.ADDI .x11 .x13 0#12) rfl (by decide)
            have hst := step_ADDI s11 .x11 .x13 0#12 hf
            have hr13v : s11.getReg .x13 = a0 := by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX13
            rw [hp11, hr13v, add_zero_imm] at hst
            simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide] using hst) (by decide)
          rw [hc11] at hc12; rw [hco11] at hco12
          obtain ⟨sF, hsF, hpF, hx10F, hx11F, hx12F, hOutF, hEffF, hcoF⟩ :=
            emit_ok_run s12 (wt ^^^ (1#64 <<< a0.toNat)) (BitVec.ofNat 64 (wc.toNat - 1)) 64#64 a0 hp12 hc12
              (by rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX1)
              (by rw [hr12, hr11, hr10]; rfl)
              (by rw [hr12, hr11]; rfl)
              (by rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3]; rfl)
              (by rw [hr12]; rfl)
              (by rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX16)
              (by rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hX17)
          have hNewCntNat : (BitVec.ofNat 64 (wc.toNat - 1)).toNat = wc.toNat - 1 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hNewPop : (BitVec.ofNat 64 (wc.toNat - 1)).toNat = popcount64 (wt ^^^ (1#64 <<< a0.toNat)) := by
            have hCl := popcount64_clear_bit wt a0.toNat hSeat64 hBit
            rw [hNewCntNat]; omega
          have hStep12 : stepN 12 s0 = some s12 := by
            rw [stepN_cons 11 s0 s1 hs1, stepN_cons 10 s1 s2 hs2, stepN_cons 9 s2 s3 hs3,
                stepN_cons 8 s3 s4 hs4, stepN_cons 7 s4 s5 hs5, stepN_cons 6 s5 s6 hs6,
                stepN_cons 5 s6 s7 hs7, stepN_cons 4 s7 s8 hs8, stepN_cons 3 s8 s9 hs9,
                stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12]; rfl
          refine ⟨12 + 10, sF, [("seat_released", [.u64 a0.toNat])], stepN_trans hStep12 hsF, hpF,
            ?_, by rw [hx12F]; decide, ?_, ?_, ?_⟩
          · have hA0 : s0.cost.alu = 0 := rfl
            have hM0 : s0.cost.mem = 0 := rfl
            have hB0 : s0.cost.branch = 0 := rfl
            have hD0 : s0.cost.mulDiv = 0 := rfl
            rw [hcoF, hco12]
            refine ⟨by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_alu, hA0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_mem, hM0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_branch, hB0]; omega,
                    by simp only [CostBound.eval, candidateCostBound, AxisBound.eval, cost_add_mulDiv, hD0]; omega⟩
          · dsimp only [standardFrame]; rw [hx12F]
            change rv64EffectsToCanon? _ (readEffectsAt EFFECT_BASE sF.mem 1) = _
            rw [hEffF]; rfl
          · dsimp only [standardFrame, List.length]; rw [hOutF]
            intro inv hMem; simp only [List.mem_singleton] at hMem; subst hMem
            exact inv_make (wt ^^^ (1#64 <<< a0.toNat)) (BitVec.ofNat 64 (wc.toNat - 1)) 64#64 rfl hNewPop
          · dsimp only [standardFrame, List.length]; rw [hOutF]
            simp only [hx10F, beq_self_eq_true, ↓reduceIte, hx11F, wordToCanonVal]
            refine ⟨releaseHandler, by simp [releaseHandler], rfl, [("seat", .u64 a0.toNat)], rfl, ?_, ?_, ?_, ?_, ?_⟩
            · intro f hf hNotCh; simp at hf hNotCh
              rcases hf with rfl | rfl | rfl
              · simp at hNotCh
              · simp at hNotCh
              · rfl
            · unfold evalProp releaseHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
              have h1R : u64InRange 1 = true := by decide
              simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                envLookup, h1R, evalBinOp, evalValEq, hSeat64]
              rw [nat_shr_mod2_eq, hVal1]; rfl
            · rfl
            · unfold evalProp releaseHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
              have h1R : u64InRange 1 = true := by decide
              simp [wordsToStateEnv, wordToCanonVal, WrelaCore.Core.Canonical.evalExpr,
                envLookup, envBind, h1R, evalBinOp, evalValEq, hSeat64, hNewCntNat, hPopGe1]
            · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
              exact ⟨.u64 64, rfl, rfl⟩

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 3 3 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl <;> decide, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous_aux :
    WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  let s0 : CanonEnv := [("taken", .u64 0), ("count", .u64 0), ("cap", .u64 64)]
  let s1 : CanonEnv := [("taken", .u64 1), ("count", .u64 1), ("cap", .u64 64)]
  have hInit : (toTransitionContract canonicalBehavior).init s0 := by
    refine ⟨rfl, fun sf hsf => ?_⟩
    simp at hsf
    rcases hsf with rfl | rfl | rfl
    · exact ⟨.u64 0, rfl, rfl⟩
    · exact ⟨.u64 0, rfl, rfl⟩
    · exact ⟨.u64 64, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract canonicalBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDomOk : (toTransitionContract canonicalBehavior).dom s0 ("reserve", []) :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
  have hAccOk : (toTransitionContract canonicalBehavior).accept s0 ("reserve", []) :=
    ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, rfl⟩
  have hStepOk : (toTransitionContract canonicalBehavior).step s0 ("reserve", [])
      s1 (.ok (.u64 0)) [("seat_reserved", [.u64 0])] := by
    refine ⟨reserveHandler, by simp [reserveHandler], rfl, [], rfl, ?_, rfl, rfl, ?_, ?_⟩
    · intro sf hsf hNot; simp at hsf hNot
      rcases hsf with rfl | rfl | rfl
      · simp at hNot
      · simp at hNot
      · rfl
    · exact eval_reserve_ensure 0#64 0#64 0 (by decide) rfl (fun _ hj => by omega) (by decide)
    · intro ce hce; simp only [List.mem_singleton] at hce; subst hce
      exact ⟨.u64 64, rfl, rfl⟩
  have hDomRej : (toTransitionContract canonicalBehavior).dom s0 ("release", [.u64 0]) :=
    ⟨releaseHandler, by simp [releaseHandler], rfl, [("seat", .u64 0)], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract canonicalBehavior).accept s0 ("release", [.u64 0]) := by
    rintro ⟨h', hh', hNm, pEnv, hpEnv, hAccE⟩
    simp at hh' hNm
    rcases hh' with rfl | rfl
    · simp at hNm
    · have hpEq : pEnv = [("seat", .u64 0)] := by simp [bindParams] at hpEnv; exact hpEnv.symm
      subst hpEq; cases hAccE
  have hStepRej : (toTransitionContract canonicalBehavior).step s0 ("release", [.u64 0])
      s0 (.reject (.u64 1)) [] := by
    refine ⟨releaseHandler, by simp [releaseHandler], rfl, [("seat", .u64 0)], rfl,
      fun _ _ _ => rfl, ?_, rfl, rfl⟩
    intro hAccE; cases hAccE
  refine ⟨⟨s0, hInit⟩,
    ⟨s0, ("reserve", []), s1, .u64 0, [("seat_reserved", [.u64 0])],
      hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨s0, ("release", [.u64 0]), s0, .u64 1, [],
      hReach0, hDomRej, hNotAccRej, hStepRej⟩⟩

end SeatsProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 3 3 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  spec_non_vacuous_aux
