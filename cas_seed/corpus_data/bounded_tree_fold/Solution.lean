/-
  Zero-sorry 6-kernel RV64IM Solution.lean for bounded_tree_fold.
  Proves TotalCorrectRv64, WithinBudgetRv64, and NonVacuous for the 29-word
  preorder rose-tree validator and deterministic structural sum fold.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "bounded_tree_fold", params := [{ name := "arities", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 1 64) }, { name := "vals", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 1 64) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "arities")]) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "vals")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "arities")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "arities") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64))) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "vals")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "vals") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000))))), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "arities")]) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "arities") (WrelaCore.Core.Canonical.CanonExpr.var "i"))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "arities")])) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "k" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "arities")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "k") (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "arities") (WrelaCore.Core.Canonical.CanonExpr.var "j"))) (WrelaCore.Core.Canonical.CanonExpr.var "k")))), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "vals")]) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "vals") (WrelaCore.Core.Canonical.CanonExpr.var "i")))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00050293#32, 0x00359313#32, 0x00650333#32, 0x00030393#32, 0x00100e13#32, 0x00000e93#32, 0x04058463#32, 0x020e0e63#32, 0x0002bf03#32, 0x0003bf83#32, 0xfffe0e13#32, 0x01ee0e33#32, 0x01fe8eb3#32, 0x00828293#32, 0x00838393#32, 0xfe62e0e3#32, 0x020e1063#32, 0x00083023#32, 0x01d83423#32, 0x000e8513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x0080006f#32, 0x00200513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00050293#32, 0x00359313#32, 0x00650333#32, 0x00030393#32, 0x00100e13#32, 0x00000e93#32, 0x04058463#32, 0x020e0e63#32, 0x0002bf03#32, 0x0003bf83#32, 0xfffe0e13#32, 0x01ee0e33#32, 0x01fe8eb3#32, 0x00828293#32, 0x00838393#32, 0xfe62e0e3#32, 0x020e1063#32, 0x00083023#32, 0x01d83423#32, 0x000e8513#32, 0x00000593#32, 0x00008067#32, 0x00100513#32, 0x0080006f#32, 0x00200513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section BoundedTreeFoldProof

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

private theorem fetch_at (k : Nat) (i : Instr)
    (hk : candidateWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem inBase_add_toNat (off : Nat) (h : off < 0x10000) :
    (IN_BASE + BitVec.ofNat 64 off).toNat = IN_BASE.toNat + off := by
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem outBase_add_toNat (off : Nat) (h : off < 0xC000) :
    (OUT_BASE + BitVec.ofNat 64 off).toNat = OUT_BASE.toNat + off := by
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem inBase_valid_dword (i : Nat) (hi : i < 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * i)) 8 = true := by
  unfold isValidAlignedAddr
  rw [inBase_add_toNat (8 * i) (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : IN_BASE.toNat = 0x40000000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem outBase_valid_dword (off : Nat) (hoff : off < 0xB000) (halign : off % 8 = 0) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 8 = true := by
  unfold isValidAlignedAddr
  rw [outBase_add_toNat off (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem addr_add_8 (base : Word) (k : Nat) (hk : 8 * k + 8 < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      base + BitVec.ofNat 64 (8 * (k + 1)) := by
  have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
  rw [h8, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ofNat_sub_1 (k : Nat) (h1 : 1 ≤ k) (h2 : k < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 0xfff#12 = BitVec.ofNat 64 (k - 1) := by
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hm1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hkMod]
  have hrew : k + (2 ^ 64 - 1) = (k - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right]

private theorem ofNat_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def prefSum (xs : List Word) (k : Nat) : Nat :=
  ((xs.take k).map BitVec.toNat).sum

private theorem prefSum_zero (xs : List Word) : prefSum xs 0 = 0 := rfl

private theorem prefSum_succ (xs : List Word) (k : Nat) (hk : k < xs.length) :
    prefSum xs (k + 1) = prefSum xs k + (xs[k]'hk).toNat := by
  unfold prefSum
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp

private theorem prefSum_le (xs : List Word) (cap : Nat)
    (hcap : ∀ i (hi : i < xs.length), (xs[i]'hi).toNat ≤ cap) :
    ∀ k ≤ xs.length, prefSum xs k ≤ k * cap := by
  intro k
  induction k with
  | zero => intro _; simp [prefSum]
  | succ k' ih =>
    intro hk
    rw [prefSum_succ xs k' (by omega)]
    have h1 := ih (by omega)
    have h2 := hcap k' (by omega)
    have hmul : (k' + 1) * cap = k' * cap + cap := by rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem foldlM_forall_iff {α : Type} (xs : List α) (f : α → Option CanonVal) (p : α → Bool)
    (hf : ∀ x ∈ xs, f x = some (.bool (p x))) :
    xs.foldlM (fun (acc : Bool) x =>
      if !acc then some false
      else match f x with | some (.bool b) => some b | _ => none) true =
    some (xs.all p) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hf a (List.Mem.head _), Option.bind_eq_bind, Option.bind_some, List.all_cons]
    cases hp : p a with
    | true =>
      simp only [Bool.true_and]
      exact ih (fun x hx => hf x (List.Mem.tail _ hx))
    | false =>
      simp only [Bool.false_and]
      clear ih hf hp
      induction rest with
      | nil => rfl
      | cons _ tl ih2 =>
        simp only [List.foldlM_cons, Bool.not_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
        exact ih2

private theorem foldlM_forall_extract {α : Type} (xs : List α) (f : α → Option CanonVal)
    (h : xs.foldlM (fun (acc : Bool) x =>
      if !acc then some false
      else match f x with | some (.bool b) => some b | _ => none) true = some true) :
    ∀ x ∈ xs, f x = some (.bool true) := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
    simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some v =>
      rw [hfa] at h
      cases v with
      | bool b =>
        cases b with
        | false =>
          have hstay : ∀ ys : List α,
              ys.foldlM (fun (acc : Bool) x =>
                if !acc then some false
                else match f x with | some (.bool b) => some b | _ => none) false = some false := by
            intro ys
            induction ys with
            | nil => rfl
            | cons _ tl ihtl =>
              simp only [List.foldlM_cons, Bool.not_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
              exact ihtl
          simp only [Option.bind_eq_bind, Option.bind_some, hstay rest] at h
          cases h
        | true =>
          simp only [Option.bind_eq_bind, Option.bind_some] at h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hfa
          · exact ih h x htl
      | _ => cases h

private theorem foldlM_sum_eq {α : Type} (xs : List α) (f : α → Option CanonVal) (g : α → Nat)
    (hf : ∀ x ∈ xs, f x = some (.u64 (g x))) :
    ∀ acc : Nat, acc + (xs.map g).sum < 2 ^ 64 →
      xs.foldlM (fun acc x =>
        match f x with
        | some (.u64 v) => if u64InRange (acc + v) then some (acc + v) else none
        | _ => none) acc = some (acc + (xs.map g).sum) := by
  induction xs with
  | nil => intro acc _; simp
  | cons a rest ih =>
    intro acc hbd
    simp only [List.map_cons, List.sum_cons] at hbd ⊢
    simp only [List.foldlM_cons, hf a (List.Mem.head _)]
    have hrg : u64InRange (acc + g a) = true := by unfold u64InRange; simp; omega
    simp only [hrg, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun x hx => hf x (List.Mem.tail _ hx)) (acc + g a) (by omega)]
    congr 1; omega

private theorem eval_binOp_step (f : Nat) (o c n : CanonEnv) (op : CanonBinOp)
    (l r : CanonExpr) (vl vr : CanonVal)
    (hl : evalExpr f o c n l = some vl) (hr : evalExpr f o c n r = some vr) :
    evalExpr (f + 1) o c n (.binOp op l r) = evalBinOp op vl vr := by
  show (match evalExpr f o c n l, evalExpr f o c n r with
        | some lv, some rv => evalBinOp op lv rv
        | _, _ => none) = evalBinOp op vl vr
  rw [hl, hr]

private theorem eval_len_var (f : Nat) (o c n : CanonEnv) (nm : String) (xs : List CanonVal)
    (hl : envLookup c nm = some (.seq xs)) :
    evalExpr (f + 2) o c n (.call "len" [.var nm]) = some (.u64 xs.length) := by
  show (match [CanonExpr.var nm].mapM (evalExpr (f + 1) o c n) with
        | some vs => evalBuiltinCall "len" vs
        | none => none) = _
  have hv : evalExpr (f + 1) o c n (.var nm) = some (.seq xs) := hl
  simp only [List.mapM, List.mapM.loop, hv, Option.bind_eq_bind, Option.bind_some,
    List.reverse_cons, List.reverse_nil, List.nil_append, evalBuiltinCall]
  rfl

private theorem eval_index_step (f : Nat) (o c n : CanonEnv) (base idx : CanonExpr)
    (xs : List CanonVal) (k : Nat)
    (hb : evalExpr f o c n base = some (.seq xs))
    (hi : evalExpr f o c n idx = some (.u64 k)) :
    evalExpr (f + 1) o c n (.index base idx) = xs[k]? := by
  show (match evalExpr f o c n base, evalExpr f o c n idx with
        | some (.seq ys), some (.u64 i) => ys[i]?
        | _, _ => none) = xs[k]?
  rw [hb, hi]

private theorem eval_quant_sum_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat) (g : Nat → Nat)
    (hlo : evalExpr f o c n loE = some (.u64 loN))
    (hhi : evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbd : (((List.range (hiN - loN)).map (fun k => loN + k)).map g).sum < 2 ^ 64)
    (hbody : ∀ k < hiN - loN, evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.u64 (g (loN + k)))) :
    evalExpr (f + 1) o c n (.quant .sumQ vnm loE hiE body) =
      some (.u64 ((((List.range (hiN - loN)).map (fun k => loN + k)).map g).sum)) := by
  show (match evalExpr f o c n loE, evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun acc i =>
              match evalExpr f o (envBind c vnm (.u64 i)) n body with
              | some (.u64 v) => if u64InRange (acc + v) then some (acc + v) else none
              | _ => none) 0).map CanonVal.u64
        | _, _ => none) = _
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_sum_eq _ _ g (by
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact hbody k hk) 0 (by omega)]
  simp

private theorem eval_quant_forall_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat) (p : Nat → Bool)
    (hlo : evalExpr f o c n loE = some (.u64 loN))
    (hhi : evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool (p (loN + k)))) :
    evalExpr (f + 1) o c n (.quant .forallQ vnm loE hiE body) =
      some (.bool (((List.range (hiN - loN)).map (fun k => loN + k)).all p)) := by
  show (match evalExpr f o c n loE, evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun (acc : Bool) i =>
              if !acc then some false
              else
                match evalExpr f o (envBind c vnm (.u64 i)) n body with
                | some (.bool b) => some b
                | _ => none) true).map CanonVal.bool
        | _, _ => none) = _
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_forall_iff _ _ p (by
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact hbody k hk)]
  rfl

private theorem range_map_sum_eq_prefSum (xs : List Word) :
    ∀ k ≤ xs.length,
      (((List.range k).map (fun j => 0 + j)).map
        (fun i => match xs[i]? with | some w => w.toNat | none => 0)).sum = prefSum xs k := by
  intro k
  induction k with
  | zero => intro _; simp [prefSum]
  | succ k' ih =>
    intro hk
    have hk' : k' < xs.length := by omega
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih (by omega),
        prefSum_succ xs k' hk']
    simp [List.getElem?_eq_getElem hk']

private theorem extract_dom_tree (ars vs : List Word)
    (hLenA : ars.length ≤ 64) (hLenV : vs.length ≤ 64)
    (hDom : evalProp [] [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))] []
      (.binOp .and
        (.binOp .eq (.call "len" [.var "arities"]) (.call "len" [.var "vals"]))
        (.binOp .and
          (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "arities"])
            (.binOp .le (.index (.var "arities") (.var "i")) (.u64Lit 64)))
          (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "vals"])
            (.binOp .le (.index (.var "vals") (.var "i")) (.u64Lit 1000000)))))) :
    ars.length = vs.length ∧
    (∀ i (hi : i < ars.length), (ars[i]'hi).toNat ≤ 64) ∧
    (∀ i (hi : i < vs.length), (vs[i]'hi).toNat ≤ 1000000) := by
  unfold evalProp at hDom
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel] at hDom
  let aVals := ars.map wordToCanonVal
  let vVals := vs.map wordToCanonVal
  let env : CanonEnv := [("arities", .seq aVals), ("vals", .seq vVals)]
  have hLenA254 : evalExpr 254 [] env [] (.call "len" [.var "arities"]) = some (.u64 ars.length) := by
    rw [eval_len_var 252 [] env [] "arities" aVals rfl]; simp [aVals]
  have hLenV254 : evalExpr 254 [] env [] (.call "len" [.var "vals"]) = some (.u64 vs.length) := by
    rw [eval_len_var 252 [] env [] "vals" vVals rfl]; simp [vVals]
  have hEq : evalExpr 255 [] env []
      (.binOp .eq (.call "len" [.var "arities"]) (.call "len" [.var "vals"])) =
      some (.bool (ars.length == vs.length)) := by
    rw [eval_binOp_step 254 [] env [] .eq _ _ (.u64 ars.length) (.u64 vs.length) hLenA254 hLenV254]
    rfl
  have hLenA253 : evalExpr 253 [] env [] (.call "len" [.var "arities"]) = some (.u64 ars.length) := by
    rw [eval_len_var 251 [] env [] "arities" aVals rfl]; simp [aVals]
  have hLenV253 : evalExpr 253 [] env [] (.call "len" [.var "vals"]) = some (.u64 vs.length) := by
    rw [eval_len_var 251 [] env [] "vals" vVals rfl]; simp [vVals]
  let pA : Nat → Bool := fun i => match ars[i]? with | some w => decide (w.toNat ≤ 64) | none => false
  let pV : Nat → Bool := fun i => match vs[i]? with | some w => decide (w.toNat ≤ 1000000) | none => false
  have hFA : evalExpr 254 [] env []
      (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "arities"])
        (.binOp .le (.index (.var "arities") (.var "i")) (.u64Lit 64))) =
      some (.bool (((List.range ars.length).map (fun k => 0 + k)).all pA)) := by
    exact eval_quant_forall_eq 253 [] env [] "i" _ _ _ 0 ars.length pA
      rfl hLenA253 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk; simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        have hidx : evalExpr 252 [] envI [] (.index (.var "arities") (.var "i")) = some (.u64 (ars[k]'hk).toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "arities") (.var "i") aVals k rfl rfl,
              List.getElem?_eq_getElem (by simp [aVals]; exact hk)]; simp [aVals, wordToCanonVal]
        rw [eval_binOp_step 252 [] envI [] .le _ (.u64Lit 64) _ (.u64 64) hidx rfl]
        simp [evalBinOp, pA, List.getElem?_eq_getElem hk])
  have hFV : evalExpr 254 [] env []
      (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "vals"])
        (.binOp .le (.index (.var "vals") (.var "i")) (.u64Lit 1000000))) =
      some (.bool (((List.range vs.length).map (fun k => 0 + k)).all pV)) := by
    exact eval_quant_forall_eq 253 [] env [] "i" _ _ _ 0 vs.length pV
      rfl hLenV253 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk; simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        have hidx : evalExpr 252 [] envI [] (.index (.var "vals") (.var "i")) = some (.u64 (vs[k]'hk).toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "vals") (.var "i") vVals k rfl rfl,
              List.getElem?_eq_getElem (by simp [vVals]; exact hk)]; simp [vVals, wordToCanonVal]
        rw [eval_binOp_step 252 [] envI [] .le _ (.u64Lit 1000000) _ (.u64 1000000) hidx rfl]
        simp [evalBinOp, pV, List.getElem?_eq_getElem hk])
  have hR : evalExpr 255 [] env []
      (.binOp .and
        (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "arities"])
          (.binOp .le (.index (.var "arities") (.var "i")) (.u64Lit 64)))
        (.quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "vals"])
          (.binOp .le (.index (.var "vals") (.var "i")) (.u64Lit 1000000)))) =
      some (.bool (((List.range ars.length).map (fun k => 0 + k)).all pA &&
                   ((List.range vs.length).map (fun k => 0 + k)).all pV)) := by
    rw [eval_binOp_step 254 [] env [] .and _ _ _ _ hFA hFV]; rfl
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hEq hR] at hDom
  simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at hDom
  refine ⟨hDom.1, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ (List.range ars.length).map (fun k => 0 + k) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by omega⟩
    have hp := hDom.2.1 i hmem
    simp [pA, List.getElem?_eq_getElem hi] at hp
    exact hp
  · intro i hi
    have hmem : i ∈ (List.range vs.length).map (fun k => 0 + k) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by omega⟩
    have hp := hDom.2.2 i hmem
    simp [pV, List.getElem?_eq_getElem hi] at hp
    exact hp

private theorem eval_accept_tree_iff (ars vs : List Word)
    (hLenA : ars.length ≤ 64)
    (hCapA : ∀ i (hi : i < ars.length), (ars[i]'hi).toNat ≤ 64) :
    evalProp [] [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))] []
      (.binOp .and
        (.binOp .eq
          (.binOp .add
            (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "arities"]) (.index (.var "arities") (.var "i")))
            (.u64Lit 1))
          (.call "len" [.var "arities"]))
        (.quant .forallQ "k" (.u64Lit 0) (.call "len" [.var "arities"])
          (.binOp .ge
            (.quant .sumQ "j" (.u64Lit 0) (.var "k") (.index (.var "arities") (.var "j")))
            (.var "k")))) ↔
    (prefSum ars ars.length + 1 = ars.length ∧ ∀ k < ars.length, prefSum ars k ≥ k) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  let aVals := ars.map wordToCanonVal
  let env : CanonEnv := [("arities", .seq aVals), ("vals", .seq (vs.map wordToCanonVal))]
  let gA : Nat → Nat := fun i => match ars[i]? with | some w => w.toNat | none => 0
  have hSumBound : ∀ m ≤ ars.length, (((List.range m).map (fun j => 0 + j)).map gA).sum < 2 ^ 64 := by
    intro m hm
    rw [range_map_sum_eq_prefSum ars m hm]
    have hle := prefSum_le ars 64 hCapA m hm
    omega
  have hLen252 : evalExpr 252 [] env [] (.call "len" [.var "arities"]) = some (.u64 ars.length) := by
    rw [eval_len_var 250 [] env [] "arities" aVals rfl]; simp [aVals]
  have hLen254 : evalExpr 254 [] env [] (.call "len" [.var "arities"]) = some (.u64 ars.length) := by
    rw [eval_len_var 252 [] env [] "arities" aVals rfl]; simp [aVals]
  have hSumTot : evalExpr 253 [] env []
      (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "arities"]) (.index (.var "arities") (.var "i"))) =
      some (.u64 (prefSum ars ars.length)) := by
    rw [eval_quant_sum_eq 252 [] env [] "i" _ _ _ 0 ars.length gA
      rfl hLen252 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega) (hSumBound ars.length (Nat.le_refl _))
      (by
        intro k hk; simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        rw [eval_index_step 251 [] envI [] (.var "arities") (.var "i") aVals k rfl rfl,
            List.getElem?_eq_getElem (by simp [aVals]; exact hk)]
        simp [aVals, wordToCanonVal, gA, List.getElem?_eq_getElem hk])]
    dsimp only [gA]
    simp only [Nat.sub_zero]
    rw [range_map_sum_eq_prefSum ars ars.length (Nat.le_refl _)]
  have hAdd : evalExpr 254 [] env []
      (.binOp .add
        (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "arities"]) (.index (.var "arities") (.var "i")))
        (.u64Lit 1)) = some (.u64 (prefSum ars ars.length + 1)) := by
    rw [eval_binOp_step 253 [] env [] .add _ (.u64Lit 1) _ (.u64 1) hSumTot rfl]
    have hle := prefSum_le ars 64 hCapA ars.length (Nat.le_refl _)
    have hrg : u64InRange (prefSum ars ars.length + 1) = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, hrg]
  have hL : evalExpr 255 [] env []
      (.binOp .eq
        (.binOp .add
          (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "arities"]) (.index (.var "arities") (.var "i")))
          (.u64Lit 1))
        (.call "len" [.var "arities"])) =
      some (.bool (prefSum ars ars.length + 1 == ars.length)) := by
    rw [eval_binOp_step 254 [] env [] .eq _ _ _ _ hAdd hLen254]; rfl
  let pK : Nat → Bool := fun k => decide (prefSum ars k ≥ k)
  have hR : evalExpr 255 [] env []
      (.quant .forallQ "k" (.u64Lit 0) (.call "len" [.var "arities"])
        (.binOp .ge
          (.quant .sumQ "j" (.u64Lit 0) (.var "k") (.index (.var "arities") (.var "j")))
          (.var "k"))) =
      some (.bool (((List.range ars.length).map (fun k => 0 + k)).all pK)) := by
    exact eval_quant_forall_eq 254 [] env [] "k" _ _ _ 0 ars.length pK
      rfl hLen254 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk; simp only [Nat.zero_add]
        let envK : CanonEnv := envBind env "k" (.u64 k)
        have hSumK : evalExpr 253 [] envK []
            (.quant .sumQ "j" (.u64Lit 0) (.var "k") (.index (.var "arities") (.var "j"))) =
            some (.u64 (prefSum ars k)) := by
          rw [eval_quant_sum_eq 252 [] envK [] "j" _ _ _ 0 k gA
            rfl rfl (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega) (hSumBound k (by omega))
            (by
              intro j hj; simp only [Nat.zero_add]
              let envJ : CanonEnv := envBind envK "j" (.u64 j)
              have hjA : j < ars.length := by omega
              rw [eval_index_step 251 [] envJ [] (.var "arities") (.var "j") aVals j rfl rfl,
                  List.getElem?_eq_getElem (by simp [aVals]; exact hjA)]
              simp [aVals, wordToCanonVal, gA, List.getElem?_eq_getElem hjA])]
          dsimp only [gA]
          simp only [Nat.sub_zero]
          rw [range_map_sum_eq_prefSum ars k (by omega)]
        rw [eval_binOp_step 253 [] envK [] .ge _ (.var "k") _ (.u64 k) hSumK rfl]
        rfl)
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hL hR]
  simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨heq, hall⟩
    refine ⟨heq, fun k hk => ?_⟩
    have hmem : k ∈ (List.range ars.length).map (fun j => 0 + j) :=
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by omega⟩
    have hp := hall k hmem
    simp [pK] at hp; exact hp
  · rintro ⟨heq, hall⟩
    refine ⟨heq, fun k hk => ?_⟩
    rw [List.mem_map] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp [pK]; exact hall j hj

private theorem eval_ensure_tree (ars vs : List Word)
    (hLenV : vs.length ≤ 64)
    (hCapV : ∀ i (hi : i < vs.length), (vs[i]'hi).toNat ≤ 1000000) :
    evalProp []
      (envBind [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))]
        "result" (.u64 (prefSum vs vs.length))) []
      (.binOp .eq (.var "result")
        (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "vals"]) (.index (.var "vals") (.var "i")))) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  let vVals := vs.map wordToCanonVal
  let env : CanonEnv :=
    envBind [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq vVals)] "result" (.u64 (prefSum vs vs.length))
  let gV : Nat → Nat := fun i => match vs[i]? with | some w => w.toNat | none => 0
  have hLen254 : evalExpr 254 [] env [] (.call "len" [.var "vals"]) = some (.u64 vs.length) := by
    rw [eval_len_var 252 [] env [] "vals" vVals rfl]; simp [vVals]
  have hSumBd : (((List.range vs.length).map (fun j => 0 + j)).map gV).sum < 2 ^ 64 := by
    dsimp only [gV]
    rw [range_map_sum_eq_prefSum vs vs.length (Nat.le_refl _)]
    have hle := prefSum_le vs 1000000 hCapV vs.length (Nat.le_refl _)
    omega
  have hSum : evalExpr 255 [] env []
      (.quant .sumQ "i" (.u64Lit 0) (.call "len" [.var "vals"]) (.index (.var "vals") (.var "i"))) =
      some (.u64 (prefSum vs vs.length)) := by
    rw [eval_quant_sum_eq 254 [] env [] "i" _ _ _ 0 vs.length gV
      rfl hLen254 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega) hSumBd
      (by
        intro k hk; simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        rw [eval_index_step 253 [] envI [] (.var "vals") (.var "i") vVals k rfl rfl,
            List.getElem?_eq_getElem (by simp [vVals]; exact hk)]
        simp [vVals, wordToCanonVal, gV, List.getElem?_eq_getElem hk])]
    dsimp only [gV]
    simp only [Nat.sub_zero]
    rw [range_map_sum_eq_prefSum vs vs.length (Nat.le_refl _)]
  rw [eval_binOp_step 255 [] env [] .eq (.var "result") _ (.u64 (prefSum vs vs.length)) (.u64 (prefSum vs vs.length)) rfl hSum]
  simp [evalBinOp, evalValEq]

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp; simp at hp; rcases hp with rfl | rfl <;> rfl
  · intro inp argVals entropyTape seedOpstTape hArgs hDom _
    cases hArr : inp.arrays with
    | nil => simp [pureInputToArgs, hArr] at hArgs
    | cons ars rest1 =>
      cases rest1 with
      | nil => simp [pureInputToArgs, hArr] at hArgs
      | cons vs rest2 =>
        cases rest2 with
        | cons _ _ => simp [pureInputToArgs, hArr] at hArgs
        | nil =>
          cases hSc : inp.scalars with
          | cons _ _ => simp [pureInputToArgs, hArr, hSc] at hArgs
          | nil =>
            have hBounds : (1 ≤ ars.length ∧ ars.length ≤ 64) ∧ (1 ≤ vs.length ∧ vs.length ≤ 64) ∧
                argVals = [.seq (ars.map wordToCanonVal), .seq (vs.map wordToCanonVal)] := by
              simp only [pureInputToArgs, hArr, hSc, Option.map_some] at hArgs
              split at hArgs
              · rename_i h1
                split at hArgs
                · rename_i h2
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
                  exact ⟨h1, h2, (Option.some.inj hArgs).symm⟩
                · cases hArgs
              · cases hArgs
            rcases hBounds with ⟨⟨hA1, hA64⟩, ⟨_, hV64⟩, rfl⟩
            have hInpEq : inp = { arrays := [ars, vs], scalars := [] } := by cases inp; simp_all
            subst hInpEq
            have hDomE : ars.length = vs.length ∧
                (∀ i (hi : i < ars.length), (ars[i]'hi).toNat ≤ 64) ∧
                (∀ i (hi : i < vs.length), (vs[i]'hi).toNat ≤ 1000000) := by
              rcases hDom with ⟨_, pEnv, hpEnv, hProp⟩
              have hpEq : pEnv = [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))] := by
                simp [bindParams] at hpEnv; exact hpEnv.symm
              subst hpEq
              exact extract_dom_tree ars vs hA64 hV64 hProp
            rcases hDomE with ⟨hEqLen, hCapA, hCapV⟩
            let s0 := initPureStateAtFrame standardFrame candidateWords
              { arrays := [ars, vs], scalars := [] } entropyTape seedOpstTape
            have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
            have hpc0 : s0.pc = CODE_BASE := rfl
            have hcost0 : s0.cost = CostVec.zero := rfl
            have hmem0Eq : s0.mem = initMemWords IN_BASE (ars ++ vs) := by
              simp [s0, initPureStateAtFrame, standardFrame]
            have hmemA : ∀ i (hi : i < ars.length),
                readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ars[i]'hi := by
              intro i hi
              rw [hmem0Eq, readDword_initMemWords IN_BASE (ars ++ vs) i (by simp; omega) (by simp; omega)]
              simp [List.getElem_append_left hi]
            have hmemV : ∀ i (hi : i < ars.length),
                readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (ars.length + i))) = vs[i]'(by omega) := by
              intro i hi
              rw [hmem0Eq, readDword_initMemWords IN_BASE (ars ++ vs) (ars.length + i) (by simp; omega) (by simp; omega)]
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simp [Nat.add_sub_cancel_left]
            -- Epilogues: ok (idx 17..21), shared reject_epilogue (idx 25..28), reject_trailing (idx 22..23), reject_truncated (idx 24)
            have hepiOk : ∀ (s : MachineState) (acc : Nat),
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 68#64 →
                s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
                s.getReg .x29 = BitVec.ofNat 64 acc →
                ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
                  s'.cost = s.cost + { alu := 2, mem := 2, branch := 1, mulDiv := 0 } ∧
                  s'.getReg .x10 = BitVec.ofNat 64 acc ∧ s'.getReg .x11 = 0#64 := by
              intro s acc hsc hpc hx1 hx16 hx29
              obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_mem (by
                have hf : s.code s.pc = some (encode (.SD .x16 .x0 0#12)) := by
                  rw [hsc, hpc]; exact fetch_at 17 (.SD .x16 .x0 0#12) rfl (by decide)
                have hv : isValidAlignedAddr (s.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                  rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
                have hst := step_SD s .x16 .x0 0#12 hf hv
                rw [hpc] at hst; simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst)
              rw [hsc] at hc1
              obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_mem (by
                have hf : s1.code s1.pc = some (encode (.SD .x16 .x29 8#12)) := by
                  rw [hc1, hp1]; exact fetch_at 18 (.SD .x16 .x29 8#12) rfl (by decide)
                have hx16_1 : s1.getReg .x16 = OUT_BASE := by rw [hr1]; exact hx16
                have hv : isValidAlignedAddr (s1.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                  rw [hx16_1]; exact outBase_valid_dword 8 (by decide) (by decide)
                have hst := step_SD s1 .x16 .x29 8#12 hf hv
                rw [hp1] at hst; simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst)
              rw [hc1] at hc2; rw [hco1] at hco2
              obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_reg (by
                have hf : s2.code s2.pc = some (encode (.ADDI .x10 .x29 0#12)) := by
                  rw [hc2, hp2]; exact fetch_at 19 (.ADDI .x10 .x29 0#12) rfl (by decide)
                have hx29_2 : s2.getReg .x29 = BitVec.ofNat 64 acc := by rw [hr2, hr1]; exact hx29
                have hst := step_ADDI s2 .x10 .x29 0#12 hf
                rw [hp2, hx29_2, add_zero_imm] at hst
                simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst) (by decide)
              rw [hc2] at hc3; rw [hco2] at hco3
              obtain ⟨s4, hs4, hp4, hc4, _, hco4, hr4⟩ := mk_step_reg (by
                have hf : s3.code s3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                  rw [hc3, hp3]; exact fetch_at 20 (.ADDI .x11 .x0 0#12) rfl (by decide)
                have hst := step_ADDI s3 .x11 .x0 0#12 hf
                rw [hp3] at hst
                simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide,
                       show s3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
              rw [hc3] at hc4; rw [hco3] at hco4
              obtain ⟨s5, hs5, hp5, _, _, hco5, hr5⟩ := mk_step_ret (by
                have hf : s4.code s4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hc4, hp4]; exact fetch_at 21 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1_4 : s4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1, hx1]
                have hst := step_JALR s4 .x0 .x1 0#12 hf (by rw [hx1_4]; decide)
                rw [hx1_4] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hco4] at hco5
              refine ⟨s5,
                by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
                       stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl,
                hp5, by rw [hco5]; cases s.cost; rfl,
                by rw [hr5, hr4]; simp [hr3], by rw [hr5, hr4]; rfl⟩
            have hepiRejShared : ∀ (s : MachineState) (errW : Word),
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 100#64 →
                s.getReg .x1 = HALT_ADDR → s.getReg .x10 = errW → s.getReg .x16 = OUT_BASE →
                ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧
                  s'.cost = s.cost + { alu := 1, mem := 2, branch := 1, mulDiv := 0 } ∧
                  s'.getReg .x10 = errW ∧ s'.getReg .x11 = 1#64 := by
              intro s errW hsc hpc hx1 hx10 hx16
              obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
                have hf : s.code s.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
                  rw [hsc, hpc]; exact fetch_at 25 (.ADDI .x11 .x0 1#12) rfl (by decide)
                have hst := step_ADDI s .x11 .x0 1#12 hf
                rw [hpc] at hst
                simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
                       show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
              rw [hsc] at hc1
              obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_mem (by
                have hf : s1.code s1.pc = some (encode (.SD .x16 .x11 0#12)) := by
                  rw [hc1, hp1]; exact fetch_at 26 (.SD .x16 .x11 0#12) rfl (by decide)
                have hx16_1 : s1.getReg .x16 = OUT_BASE := by simp [hr1, hx16]
                have hv : isValidAlignedAddr (s1.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                  rw [hx16_1, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
                have hst := step_SD s1 .x16 .x11 0#12 hf hv
                rw [hp1] at hst
                simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
              rw [hc1] at hc2; rw [hco1] at hco2
              obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_mem (by
                have hf : s2.code s2.pc = some (encode (.SD .x16 .x10 8#12)) := by
                  rw [hc2, hp2]; exact fetch_at 27 (.SD .x16 .x10 8#12) rfl (by decide)
                have hx16_2 : s2.getReg .x16 = OUT_BASE := by simp [hr2, hr1, hx16]
                have hv : isValidAlignedAddr (s2.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                  rw [hx16_2]; exact outBase_valid_dword 8 (by decide) (by decide)
                have hst := step_SD s2 .x16 .x10 8#12 hf hv
                rw [hp2] at hst
                simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst)
              rw [hc2] at hc3; rw [hco2] at hco3
              obtain ⟨s4, hs4, hp4, _, _, hco4, hr4⟩ := mk_step_ret (by
                have hf : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hc3, hp3]; exact fetch_at 28 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1_3 : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
                have hst := step_JALR s3 .x0 .x1 0#12 hf (by rw [hx1_3]; decide)
                rw [hx1_3] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hco3] at hco4
              refine ⟨s4,
                by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl,
                hp4, by rw [hco4]; cases s.cost; rfl,
                by simp [hr4, hr3, hr2, hr1, hx10], by simp [hr4, hr3, hr2, hr1]⟩
            have hepiRejTrail : ∀ (s : MachineState),
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 88#64 →
                s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
                ∃ s', stepN 6 s = some s' ∧ s'.pc = HALT_ADDR ∧
                  s'.cost = s.cost + { alu := 2, mem := 2, branch := 2, mulDiv := 0 } ∧
                  s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 1#64 := by
              intro s hsc hpc hx1 hx16
              obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
                have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 1#12)) := by
                  rw [hsc, hpc]; exact fetch_at 22 (.ADDI .x10 .x0 1#12) rfl (by decide)
                have hst := step_ADDI s .x10 .x0 1#12 hf
                rw [hpc] at hst
                simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide,
                       show s.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
              rw [hsc] at hc1
              obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_pc (by
                have hf : s1.code s1.pc = some (encode (.JAL .x0 8#21)) := by
                  rw [hc1, hp1]; exact fetch_at 23 (.JAL .x0 8#21) rfl (by decide)
                have hst := step_JAL s1 .x0 8#21 hf rfl (by rw [hp1]; decide)
                simp only [MachineState.setReg_x0] at hst
                rw [hp1] at hst
                simpa [show (CODE_BASE + 92#64) + BitVec.signExtend 64 8#21 = CODE_BASE + 100#64 by decide] using hst)
              rw [hc1] at hc2; rw [hco1] at hco2
              obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ := hepiRejShared s2 1#64 hc2 hp2
                (by simp [hr2, hr1, hx1]) (by simp [hr2, hr1]) (by simp [hr2, hr1, hx16])
              refine ⟨sF, stepN_trans (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2]; rfl) hsF,
                hpF, by rw [hcoF, hco2]; cases s.cost; rfl, hx10F, hx11F⟩
            have hepiRejTrunc : ∀ (s : MachineState),
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 96#64 →
                s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
                ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
                  s'.cost = s.cost + { alu := 2, mem := 2, branch := 1, mulDiv := 0 } ∧
                  s'.getReg .x10 = 2#64 ∧ s'.getReg .x11 = 1#64 := by
              intro s hsc hpc hx1 hx16
              obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
                have hf : s.code s.pc = some (encode (.ADDI .x10 .x0 2#12)) := by
                  rw [hsc, hpc]; exact fetch_at 24 (.ADDI .x10 .x0 2#12) rfl (by decide)
                have hst := step_ADDI s .x10 .x0 2#12 hf
                rw [hpc] at hst
                simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide,
                       show s.getReg .x0 + BitVec.signExtend 64 2#12 = 2#64 by simp] using hst) (by decide)
              rw [hsc] at hc1
              obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ := hepiRejShared s1 2#64 hc1 hp1
                (by simp [hr1, hx1]) (by simp [hr1]) (by simp [hr1, hx16])
              refine ⟨sF, stepN_trans (by rw [stepN_cons 0 s s1 hs1]; rfl) hsF,
                hpF, by rw [hcoF, hco1]; cases s.cost; rfl, hx10F, hx11F⟩
            -- Prologue: idx 0..5
            obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
              have hf : s0.code s0.pc = some (encode (.ADDI .x5 .x10 0#12)) := by
                rw [hcode0, hpc0]; simpa using fetch_at 0 (.ADDI .x5 .x10 0#12) rfl (by decide)
              have hst := step_ADDI s0 .x5 .x10 0#12 hf
              have hx10 : s0.getReg .x10 = IN_BASE := rfl
              rw [hpc0, hx10, add_zero_imm] at hst; exact hst) (by decide)
            rw [hcode0] at hc1; rw [hcost0] at hco1
            obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
              have hf : s1.code s1.pc = some (encode (.SLLI .x6 .x11 3#6)) := by
                rw [hc1, hp1]; exact fetch_at 1 (.SLLI .x6 .x11 3#6) rfl (by decide)
              have hx11 : s1.getReg .x11 = BitVec.ofNat 64 ars.length := by rw [hr1]; rfl
              have hst := step_SLLI s1 .x6 .x11 3#6 hf
              have hsh : BitVec.ofNat 64 ars.length <<< (3#6).toNat = BitVec.ofNat 64 (8 * ars.length) := by
                apply BitVec.eq_of_toNat_eq
                have h3 : (3#6).toNat = 3 := rfl
                rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hp1, hx11, hsh] at hst
              simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
            rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
            obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
              have hf : s2.code s2.pc = some (encode (.ADD .x6 .x10 .x6)) := by
                rw [hc2, hp2]; exact fetch_at 2 (.ADD .x6 .x10 .x6) rfl (by decide)
              have hx10 : s2.getReg .x10 = IN_BASE := by simp [hr2, hr1]; rfl
              have hx6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * ars.length) := by rw [hr2]; rfl
              have hst := step_ADD s2 .x6 .x10 .x6 hf
              rw [hp2, hx10, hx6] at hst
              simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
            rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
            obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
              have hf : s3.code s3.pc = some (encode (.ADDI .x7 .x6 0#12)) := by
                rw [hc3, hp3]; exact fetch_at 3 (.ADDI .x7 .x6 0#12) rfl (by decide)
              have hx6 : s3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ars.length) := by rw [hr3]; rfl
              have hst := step_ADDI s3 .x7 .x6 0#12 hf
              rw [hp3, hx6, add_zero_imm] at hst
              simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
            rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
            obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
              have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 1#12)) := by
                rw [hc4, hp4]; exact fetch_at 4 (.ADDI .x28 .x0 1#12) rfl (by decide)
              have hst := step_ADDI s4 .x28 .x0 1#12 hf
              rw [hp4] at hst
              simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
                     show s4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
            obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
              have hf : s5.code s5.pc = some (encode (.ADDI .x29 .x0 0#12)) := by
                rw [hc5, hp5]; exact fetch_at 5 (.ADDI .x29 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s5 .x29 .x0 0#12 hf
              rw [hp5] at hst
              simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide,
                     show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
            -- Inst 6: BEQ x11, x0, +72 (not taken since 1 <= ars.length)
            have hx11_6 : s6.getReg .x11 = BitVec.ofNat 64 ars.length := by
              simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
            have hbeq6F : (s6.getReg .x11 == s6.getReg .x0) = false := by
              rw [hx11_6]; simp only [MachineState.getReg_x0, beq_eq_false_iff_ne]
              intro heq; have hn := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
              have h0 : (0#64 : Word).toNat = 0 := rfl; omega
            obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_pc (by
              have hf : s6.code s6.pc = some (encode (.BEQ .x11 .x0 72#13)) := by
                rw [hc6, hp6]; exact fetch_at 6 (.BEQ .x11 .x0 72#13) rfl (by decide)
              have hst := step_BEQ s6 .x11 .x0 72#13 hf rfl (fun _ => by rw [hp6]; decide)
              rw [hbeq6F, hp6] at hst
              simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
            rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
            have hpro7 : stepN 7 s0 = some s7 := by
              rw [stepN_cons 6 s0 s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                  stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                  stepN_cons 0 s6 s7 hs7]; rfl
            -- Loop induction: either exits early at idx 22 (trailing token, ∃ k, prefSum ars k < k),
            -- OR finishes all ars.length iterations reaching idx 16 with need = 1 + prefSum ars n - n
            -- and all prefix sums ≥ k!
            have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
                k + rem = ars.length → 1 ≤ rem →
                (∀ j < k, prefSum ars j ≥ j) →
                (k = 0 ∨ prefSum ars k + 1 ≥ k) →
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 28#64 →
                s.getReg .x1 = HALT_ADDR →
                s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
                s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ars.length) →
                s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (ars.length + k)) →
                s.getReg .x16 = OUT_BASE →
                s.getReg .x28 = BitVec.ofNat 64 (1 + prefSum ars k - k) →
                s.getReg .x29 = BitVec.ofNat 64 (prefSum vs k) →
                s.mem = s0.mem →
                ∃ steps s', stepN steps s = some s' ∧
                  s'.code = loadWords CODE_BASE candidateWords ∧
                  s'.getReg .x1 = HALT_ADDR ∧
                  s'.getReg .x16 = OUT_BASE ∧
                  s'.cost.le (s.cost + { alu := 5 * rem, mem := 2 * rem, branch := 2 * rem, mulDiv := 0 }) ∧
                  ((s'.pc = CODE_BASE + 88#64 ∧ ∃ j < ars.length, prefSum ars j < j) ∨
                   (s'.pc = CODE_BASE + 64#64 ∧
                    (∀ j < ars.length, prefSum ars j ≥ j) ∧
                    prefSum ars ars.length + 1 ≥ ars.length ∧
                    s'.getReg .x28 = BitVec.ofNat 64 (1 + prefSum ars ars.length - ars.length) ∧
                    s'.getReg .x29 = BitVec.ofNat 64 (prefSum vs vs.length))) := by
              intro rem
              induction rem with
              | zero => intro _ _ _ h; omega
              | succ rem' ih =>
                intro s k hsum _ hpref hge1 hsc hpc hx1 hx5 hx6 hx7 hx16 hx28 hx29 hmem
                have hkLt : k < ars.length := by omega
                have hSumAK : prefSum ars k ≤ 64 * 64 :=
                  Nat.le_trans (prefSum_le ars 64 hCapA k (by omega)) (Nat.mul_le_mul_right 64 (by omega))
                have hSumVK : prefSum vs k ≤ 64 * 1000000 :=
                  Nat.le_trans (prefSum_le vs 1000000 hCapV k (by omega)) (Nat.mul_le_mul_right 1000000 (by omega))
                by_cases hNeed0 : 1 + prefSum ars k - k = 0
                · -- Inst 7: BEQ x28, x0, +60 TAKEN -> idx 22 (PC = CODE_BASE + 88)
                  have heqT : (s.getReg .x28 == s.getReg .x0) = true := by
                    rw [hx28, hNeed0]; rfl
                  obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_pc (by
                    have hf : s.code s.pc = some (encode (.BEQ .x28 .x0 60#13)) := by
                      rw [hsc, hpc]; exact fetch_at 7 (.BEQ .x28 .x0 60#13) rfl (by decide)
                    have hst := step_BEQ s .x28 .x0 60#13 hf rfl (fun _ => by rw [hpc]; decide)
                    rw [heqT, hpc] at hst
                    simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 60#13 = CODE_BASE + 88#64 by decide] using hst)
                  rw [hsc] at hc1
                  refine ⟨1, s1, by rw [stepN_cons 0 s s1 hs1]; rfl, hc1,
                    by rw [hr1]; exact hx1, by rw [hr1]; exact hx16,
                    by rw [hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inl ⟨hp1, k, hkLt, by omega⟩⟩
                · -- Inst 7: BEQ NOT taken -> prefSum ars k ≥ k!
                  have hNeedPos : 1 ≤ 1 + prefSum ars k - k := by omega
                  have hPrefK : prefSum ars k ≥ k := by omega
                  have heqF : (s.getReg .x28 == s.getReg .x0) = false := by
                    rw [hx28]
                    simp only [MachineState.getReg_x0, beq_eq_false_iff_ne]
                    intro heq
                    have hn := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
                    have h0 : (0#64 : Word).toNat = 0 := rfl
                    omega
                  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_pc (by
                    have hf : s.code s.pc = some (encode (.BEQ .x28 .x0 60#13)) := by
                      rw [hsc, hpc]; exact fetch_at 7 (.BEQ .x28 .x0 60#13) rfl (by decide)
                    have hst := step_BEQ s .x28 .x0 60#13 hf rfl (fun _ => by rw [hpc]; decide)
                    rw [heqF, hpc] at hst
                    simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
                  rw [hsc] at hc1; rw [hmem] at hm1
                  -- Inst 8: LD x30, 0(x5)
                  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
                    have hf : s1.code s1.pc = some (encode (.LD .x30 .x5 0#12)) := by
                      rw [hc1, hp1]; exact fetch_at 8 (.LD .x30 .x5 0#12) rfl (by decide)
                    have hx5_1 : s1.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) := by rw [hr1]; exact hx5
                    have hv : isValidAlignedAddr (s1.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
                      rw [hx5_1, add_zero_imm]; exact inBase_valid_dword k (by omega)
                    have hst := step_LD s1 .x30 .x5 0#12 hf hv
                    rw [hp1, hx5_1, add_zero_imm, hm1, hmemA k hkLt] at hst
                    simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
                  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
                  -- Inst 9: LD x31, 0(x7)
                  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
                    have hf : s2.code s2.pc = some (encode (.LD .x31 .x7 0#12)) := by
                      rw [hc2, hp2]; exact fetch_at 9 (.LD .x31 .x7 0#12) rfl (by decide)
                    have hx7_2 : s2.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (ars.length + k)) := by
                      simp [hr2, hr1, hx7]
                    have hv : isValidAlignedAddr (s2.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
                      rw [hx7_2, add_zero_imm]; exact inBase_valid_dword (ars.length + k) (by omega)
                    have hst := step_LD s2 .x31 .x7 0#12 hf hv
                    rw [hp2, hx7_2, add_zero_imm, hm2, hmemV k hkLt] at hst
                    simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
                  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
                  -- Inst 10: ADDI x28, x28, -1
                  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
                    have hf : s3.code s3.pc = some (encode (.ADDI .x28 .x28 0xfff#12)) := by
                      rw [hc3, hp3]; exact fetch_at 10 (.ADDI .x28 .x28 0xfff#12) rfl (by decide)
                    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 (1 + prefSum ars k - k) := by
                      simp [hr3, hr2, hr1, hx28]
                    have hst := step_ADDI s3 .x28 .x28 0xfff#12 hf
                    rw [hp3, hx28_3, ofNat_sub_1 _ hNeedPos (by omega)] at hst
                    simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst) (by decide)
                  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
                  -- Inst 11: ADD x28, x28, x30
                  obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
                    have hf : s4.code s4.pc = some (encode (.ADD .x28 .x28 .x30)) := by
                      rw [hc4, hp4]; exact fetch_at 11 (.ADD .x28 .x28 .x30) rfl (by decide)
                    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 (1 + prefSum ars k - k - 1) := by rw [hr4]; rfl
                    have hx30_4 : s4.getReg .x30 = ars[k]'hkLt := by simp [hr4, hr3, hr2]
                    have hst := step_ADD s4 .x28 .x28 .x30 hf
                    have hArEq : ars[k]'hkLt = BitVec.ofNat 64 (ars[k]'hkLt).toNat := by simp
                    have hArB := hCapA k hkLt
                    rw [hp4, hx28_4, hx30_4, hArEq, ofNat_add_ofNat _ _ (by omega)] at hst
                    have hrew : 1 + prefSum ars k - k - 1 + (ars[k]'hkLt).toNat =
                        1 + prefSum ars (k + 1) - (k + 1) := by
                      rw [prefSum_succ ars k hkLt]; omega
                    rw [hrew] at hst
                    simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst) (by decide)
                  rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
                  -- Inst 12: ADD x29, x29, x31
                  obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
                    have hf : s5.code s5.pc = some (encode (.ADD .x29 .x29 .x31)) := by
                      rw [hc5, hp5]; exact fetch_at 12 (.ADD .x29 .x29 .x31) rfl (by decide)
                    have hx29_5 : s5.getReg .x29 = BitVec.ofNat 64 (prefSum vs k) := by
                      simp [hr5, hr4, hr3, hr2, hr1, hx29]
                    have hx31_5 : s5.getReg .x31 = vs[k]'(by omega) := by simp [hr5, hr4, hr3]
                    have hst := step_ADD s5 .x29 .x29 .x31 hf
                    have hVEq : vs[k]'(by omega) = BitVec.ofNat 64 (vs[k]'(by omega)).toNat := by simp
                    have hVB := hCapV k (by omega)
                    rw [hp5, hx29_5, hx31_5, hVEq, ofNat_add_ofNat _ _ (by omega), ← prefSum_succ vs k (by omega)] at hst
                    simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst) (by decide)
                  rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
                  -- Inst 13: ADDI x5, x5, 8
                  obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_reg (by
                    have hf : s6.code s6.pc = some (encode (.ADDI .x5 .x5 8#12)) := by
                      rw [hc6, hp6]; exact fetch_at 13 (.ADDI .x5 .x5 8#12) rfl (by decide)
                    have hx5_6 : s6.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) := by
                      simp [hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                    have hst := step_ADDI s6 .x5 .x5 8#12 hf
                    rw [hp6, hx5_6, addr_add_8 IN_BASE k (by omega)] at hst
                    simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
                  rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
                  -- Inst 14: ADDI x7, x7, 8
                  obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
                    have hf : s7.code s7.pc = some (encode (.ADDI .x7 .x7 8#12)) := by
                      rw [hc7, hp7]; exact fetch_at 14 (.ADDI .x7 .x7 8#12) rfl (by decide)
                    have hx7_7 : s7.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (ars.length + k)) := by
                      simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx7]
                    have hst := step_ADDI s7 .x7 .x7 8#12 hf
                    rw [hp7, hx7_7, addr_add_8 IN_BASE (ars.length + k) (by omega)] at hst
                    have heq : ars.length + k + 1 = ars.length + (k + 1) := by omega
                    rw [heq] at hst
                    simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
                  rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
                  have hiter8 : stepN 8 s = some s8 := by
                    rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3,
                        stepN_cons 4 s3 s4 hs4, stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6,
                        stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8]; rfl
                  have hprefNext : ∀ j < k + 1, prefSum ars j ≥ j := by
                    intro j hj
                    by_cases hjEq : j = k
                    · subst hjEq; exact hPrefK
                    · exact hpref j (by omega)
                  have hge1Next : prefSum ars (k + 1) + 1 ≥ k + 1 := by
                    rw [prefSum_succ ars k hkLt]; omega
                  -- Inst 15: BLTU x5, x6, -32 (-> idx 7)
                  cases rem' with
                  | zero =>
                    have hEnd : k + 1 = ars.length := by omega
                    have hultF : BitVec.ult (s8.getReg .x5) (s8.getReg .x6) = false := by
                      rw [hr8 .x5, hr8 .x6]; simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6, hEnd, BitVec.ult]
                    obtain ⟨s9, hs9, hp9, hc9, _, hco9, hr9⟩ := mk_step_pc (by
                      have hf : s8.code s8.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32)))) := by
                        rw [hc8, hp8]; exact fetch_at 15 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32))) rfl (by decide)
                      have hst := step_BLTU s8 .x5 .x6 (BitVec.ofNat 13 (8192 - 32)) hf rfl (fun _ => by rw [hp8]; decide)
                      rw [hultF, hp8] at hst
                      simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
                    rw [hc8] at hc9; rw [hco8] at hco9
                    refine ⟨9, s9, stepN_trans hiter8 (by rw [stepN_cons 0 s8 s9 hs9]; rfl),
                      hc9, by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                      by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                      by rw [hco9]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      Or.inr ⟨hp9, by rw [← hEnd]; exact hprefNext, by rw [← hEnd]; exact hge1Next,
                        by rw [← hEnd]; simp [hr9, hr8, hr7, hr6, hr5],
                        by rw [← hEqLen, ← hEnd]; simp [hr9, hr8, hr7, hr6]⟩⟩
                  | succ rem'' =>
                    have hultT : BitVec.ult (s8.getReg .x5) (s8.getReg .x6) = true := by
                      rw [hr8 .x5, hr8 .x6]
                      simp only [reduceCtorEq, ↓reduceIte, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                      unfold BitVec.ult
                      rw [inBase_add_toNat (8 * (k + 1)) (by omega), inBase_add_toNat (8 * ars.length) (by omega)]
                      exact decide_eq_true (by omega)
                    obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_pc (by
                      have hf : s8.code s8.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32)))) := by
                        rw [hc8, hp8]; exact fetch_at 15 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 32))) rfl (by decide)
                      have hst := step_BLTU s8 .x5 .x6 (BitVec.ofNat 13 (8192 - 32)) hf rfl (fun _ => by rw [hp8]; decide)
                      rw [hultT, hp8] at hst
                      simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 32)) = CODE_BASE + 28#64 by decide] using hst)
                    rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
                    obtain ⟨stR, sR, hsR, hcR, hx1R, hx16R, hcoR, hresR⟩ :=
                      ih s9 (k + 1) (by omega) (by omega) hprefNext (Or.inr hge1Next) hc9 hp9
                        (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                        (by simp [hr9, hr8, hr7])
                        (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                        (by simp [hr9, hr8])
                        (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                        (by simp [hr9, hr8, hr7, hr6, hr5])
                        (by simp [hr9, hr8, hr7, hr6]) hm9
                    refine ⟨9 + stR, sR,
                      stepN_trans (stepN_trans hiter8 (by rw [stepN_cons 0 s8 s9 hs9]; rfl)) hsR,
                      hcR, hx1R, hx16R, ?_, hresR⟩
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · have := hcoR.1; rw [hco9] at this; simp at *; omega
                    · have := hcoR.2.1; rw [hco9] at this; simp at *; omega
                    · have := hcoR.2.2.1; rw [hco9] at this; simp at *; omega
                    · have := hcoR.2.2.2; rw [hco9] at this; simp at *; omega
            obtain ⟨stL, sL, hsL, hcL, hx1L, hx16L, hcoL, hresL⟩ :=
              hloop ars.length s7 0 (by omega) hA1 (fun _ h => by omega) (Or.inl rfl) hc7 hp7
                (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
                (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1])
                (by simp [hr7, hr6, hr5, hr4, hr3])
                (by simp [hr7, hr6, hr5, hr4])
                (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl)
                (by simp [hr7, hr6, hr5, prefSum])
                (by simp [hr7, hr6, prefSum]) hm7
            have hc7eq : s7.cost = { alu := 6, mem := 0, branch := 1, mulDiv := 0 } := by rw [hco7]; rfl
            have hsz : pureInputSize [ars, vs] = ars.length := by
              simp [pureInputSize, hEqLen]
            rcases hresL with ⟨hpL, jBad, hjLt, hjBad⟩ | ⟨hpL, hAllPref, hGeEnd, hx28L, hx29L⟩
            · -- Early exit at idx 22 (trailing tokens -> reject)
              obtain ⟨sF, hsF, hpF, hcoF, _, hx11F⟩ := hepiRejTrail sL hcL hpL hx1L hx16L
              refine ⟨7 + stL + 6, sF, stepN_trans (stepN_trans hpro7 hsL) hsF, hpF, ?_, ?_⟩
              · rw [hsz, hcoF]
                have h1 := hcoL.1; have h2 := hcoL.2.1; have h3 := hcoL.2.2.1; have h4 := hcoL.2.2.2
                rw [hc7eq] at h1 h2 h3 h4
                refine ⟨?_, ?_, ?_, ?_⟩ <;>
                  (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
              · simp only [hx11F, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                refine ⟨rfl, rfl, rfl, [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))], rfl, ?_⟩
                intro hAcc
                have ⟨_, hall⟩ := (eval_accept_tree_iff ars vs hA64 hCapA).mp hAcc
                have := hall jBad hjLt
                omega
            · -- Reached idx 16 (PC = CODE_BASE + 64): BNE x28, x0, +32 (-> idx 24 if truncated)
              have hSumATot : prefSum ars ars.length ≤ 64 * 64 :=
                Nat.le_trans (prefSum_le ars 64 hCapA ars.length (Nat.le_refl _)) (Nat.mul_le_mul_right 64 hA64)
              by_cases hBal : 1 + prefSum ars ars.length - ars.length = 0
              · -- Balanced tree! Accept!
                have hneF : (sL.getReg .x28 != sL.getReg .x0) = false := by rw [hx28L, hBal]; rfl
                obtain ⟨sB, hsB, hpB, hcB, _, hcoB, hrB⟩ := mk_step_pc (by
                  have hf : sL.code sL.pc = some (encode (.BNE .x28 .x0 32#13)) := by
                    rw [hcL, hpL]; exact fetch_at 16 (.BNE .x28 .x0 32#13) rfl (by decide)
                  have hst := step_BNE sL .x28 .x0 32#13 hf rfl (fun _ => by rw [hpL]; decide)
                  rw [hneF, hpL] at hst
                  simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst)
                rw [hcL] at hcB
                obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ :=
                  hepiOk sB (prefSum vs vs.length) hcB hpB (by rw [hrB]; exact hx1L) (by rw [hrB]; exact hx16L)
                    (by rw [hrB]; exact hx29L)
                refine ⟨7 + stL + 1 + 5, sF,
                  stepN_trans (stepN_trans (stepN_trans hpro7 hsL) (by rw [stepN_cons 0 sL sB hsB]; rfl)) hsF,
                  hpF, ?_, ?_⟩
                · rw [hsz, hcoF, hcoB]
                  have h1 := hcoL.1; have h2 := hcoL.2.1; have h3 := hcoL.2.2.1; have h4 := hcoL.2.2.2
                  rw [hc7eq] at h1 h2 h3 h4
                  refine ⟨?_, ?_, ?_, ?_⟩ <;>
                    (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
                · have hSumVBound : prefSum vs vs.length < 2 ^ 64 := by
                    have hle := prefSum_le vs 1000000 hCapV vs.length (Nat.le_refl _); omega
                  simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hSumVBound]
                  refine ⟨rfl, rfl, rfl, [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))], rfl, ?_⟩
                  exact ⟨(eval_accept_tree_iff ars vs hA64 hCapA).mpr ⟨by omega, hAllPref⟩,
                         eval_ensure_tree ars vs hV64 hCapV⟩
              · -- Truncated tree! Reject at idx 24!
                have hneT : (sL.getReg .x28 != sL.getReg .x0) = true := by
                  rw [hx28L]
                  simp only [MachineState.getReg_x0, bne_iff_ne]
                  intro heq
                  have hn := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
                  have h0 : (0#64 : Word).toNat = 0 := rfl
                  omega
                obtain ⟨sB, hsB, hpB, hcB, _, hcoB, hrB⟩ := mk_step_pc (by
                  have hf : sL.code sL.pc = some (encode (.BNE .x28 .x0 32#13)) := by
                    rw [hcL, hpL]; exact fetch_at 16 (.BNE .x28 .x0 32#13) rfl (by decide)
                  have hst := step_BNE sL .x28 .x0 32#13 hf rfl (fun _ => by rw [hpL]; decide)
                  rw [hneT, hpL] at hst
                  simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 96#64 by decide] using hst)
                rw [hcL] at hcB
                obtain ⟨sF, hsF, hpF, hcoF, _, hx11F⟩ :=
                  hepiRejTrunc sB hcB hpB (by rw [hrB]; exact hx1L) (by rw [hrB]; exact hx16L)
                refine ⟨7 + stL + 1 + 5, sF,
                  stepN_trans (stepN_trans (stepN_trans hpro7 hsL) (by rw [stepN_cons 0 sL sB hsB]; rfl)) hsF,
                  hpF, ?_, ?_⟩
                · rw [hsz, hcoF, hcoB]
                  have h1 := hcoL.1; have h2 := hcoL.2.1; have h3 := hcoL.2.2.1; have h4 := hcoL.2.2.2
                  rw [hc7eq] at h1 h2 h3 h4
                  refine ⟨?_, ?_, ?_, ?_⟩ <;>
                    (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
                · simp only [hx11F, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨rfl, rfl, rfl, [("arities", .seq (ars.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal))], rfl, ?_⟩
                  intro hAcc
                  have ⟨heq, _⟩ := (eval_accept_tree_iff ars vs hA64 hCapA).mp hAcc
                  omega

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 1 64 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidateCostBound]
    omega
  · intro kv hkv
    cases hkv

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior := by
  refine ⟨⟨[], rfl⟩,
          ⟨[], ("bounded_tree_fold", [.seq [.u64 0], .seq [.u64 42]]), [], .u64 42, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("arities", .seq [.u64 0]), ("vals", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, [("arities", .seq [.u64 0]), ("vals", .seq [.u64 42])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("arities", .seq [.u64 0]), ("vals", .seq [.u64 42])], rfl, rfl, rfl⟩⟩,
          ?_⟩
  intro _
  refine ⟨[], ("bounded_tree_fold", [.seq [.u64 0, .u64 0], .seq [.u64 1, .u64 2]]), [], .u64 1, [],
    ⟨[], rfl, ReachableFrom.refl []⟩,
    ⟨rfl, [("arities", .seq [.u64 0, .u64 0]), ("vals", .seq [.u64 1, .u64 2])], rfl, rfl⟩,
    ?_,
    ⟨rfl, rfl, rfl, [("arities", .seq [.u64 0, .u64 0]), ("vals", .seq [.u64 1, .u64 2])], rfl, ?_⟩⟩
  · rintro ⟨_, pEnv, hp, hacc⟩
    have hpEq : pEnv = [("arities", .seq [.u64 0, .u64 0]), ("vals", .seq [.u64 1, .u64 2])] := by
      simp [bindParams] at hp; exact hp.symm
    subst hpEq
    cases hacc
  · intro hacc; cases hacc

end BoundedTreeFoldProof
