/-
  Zero-sorry 6-kernel RV64IM Solution.lean for stable order-preserving bytes_filter.
  Proves TotalCorrectRv64, WithinBudgetRv64, and NonVacuous with flat
  StepReg/StepPC/StepMem combinators.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "bytes_filter", params := [{ name := "data", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u8 0 1024) }, { name := "threshold", ty := WrelaCore.Core.Canonical.CanonType.u8 }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "threshold") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 255)) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 255)))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "data") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.var "threshold")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "data")]))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 32 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00050293#32, 0x00359313#32, 0x00650333#32, 0x00080393#32, 0x00000e13#32, 0x0262f063#32, 0x0002be83#32, 0x00cee863#32, 0x01d3b023#32, 0x00838393#32, 0x001e0e13#32, 0x00828293#32, 0xfe62e4e3#32, 0x000e0513#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00050293#32, 0x00359313#32, 0x00650333#32, 0x00080393#32, 0x00000e13#32, 0x0262f063#32, 0x0002be83#32, 0x00cee863#32, 0x01d3b023#32, 0x00838393#32, 0x001e0e13#32, 0x00828293#32, 0xfe62e4e3#32, 0x000e0513#32, 0x00000593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 8 }, mem := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section BytesFilterProof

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

private theorem outBase_valid_dword (j : Nat) (hj : j < 1024) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * j)) 8 = true := by
  unfold isValidAlignedAddr
  rw [outBase_add_toNat (8 * j) (by omega)]
  have h1 : RAM_BASE.toNat = 0x40000000 := rfl
  have h2 : RAM_END.toNat = 0x40010000 := rfl
  have h3 : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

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

private theorem readDword_inBase_after_write_outBase (m : Word → BitVec 8)
    (i j : Nat) (hi : i < 1024) (hj : j < 1024) (v : Word) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  have hbyte : ∀ k : Nat, k < 8 →
      writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v
        (IN_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) =
      m (IN_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeDword_byte_ne
    intro r hr heq
    have hnat := congrArg BitVec.toNat heq
    have hbI : IN_BASE.toNat = 0x40000000 := rfl
    have hbO : OUT_BASE.toNat = 0x40004000 := rfl
    have hL : (IN_BASE + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k).toNat = IN_BASE.toNat + 8 * i + k := by
      rw [BitVec.toNat_add, inBase_add_toNat (8 * i) (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hR : (OUT_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + 8 * j + r := by
      rw [BitVec.toNat_add, outBase_add_toNat (8 * j) (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold readDword
  have h0 : writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) v (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by simpa using hbyte 0 (by decide)
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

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

private theorem ofNat_add_1 (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  have h1 : BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def countGe (xs : List Word) (th : Word) : Nat :=
  (xs.filter (fun w => decide (w.toNat ≥ th.toNat))).length

private theorem countGe_le_len (xs : List Word) (th : Word) : countGe xs th ≤ xs.length :=
  List.length_filter_le _ xs

private theorem countGe_take_succ (xs : List Word) (th : Word) (k : Nat) (hk : k < xs.length) :
    countGe (xs.take (k + 1)) th =
      countGe (xs.take k) th + if (xs[k]'hk).toNat ≥ th.toNat then 1 else 0 := by
  unfold countGe
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.length_append]
  by_cases h : (xs[k]'hk).toNat ≥ th.toNat <;> simp [h]

private theorem foldlM_count_eq {α : Type} (xs : List α) (f : α → Option CanonVal) (p : α → Bool)
    (hf : ∀ x ∈ xs, f x = some (.bool (p x))) :
    ∀ acc : Nat,
      xs.foldlM (fun acc x =>
        match f x with
        | some (.bool true) => some (acc + 1)
        | some (.bool false) => some acc
        | _ => none) acc = some (acc + (xs.filter p).length) := by
  induction xs with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldlM_cons, hf a (List.Mem.head _), List.filter_cons]
    cases hp : p a with
    | true =>
      simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, List.length_cons]
      rw [ih (fun x hx => hf x (List.Mem.tail _ hx)) (acc + 1)]
      congr 1; omega
    | false =>
      simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun x hx => hf x (List.Mem.tail _ hx)) acc]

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

private theorem eval_quant_count_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat) (p : Nat → Bool)
    (hlo : evalExpr f o c n loE = some (.u64 loN))
    (hhi : evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool (p (loN + k)))) :
    evalExpr (f + 1) o c n (.quant .countQ vnm loE hiE body) =
      some (.u64 (((List.range (hiN - loN)).map (fun k => loN + k)).filter p).length) := by
  show (match evalExpr f o c n loE, evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun acc i =>
              match evalExpr f o (envBind c vnm (.u64 i)) n body with
              | some (.bool true) => some (acc + 1)
              | some (.bool false) => some acc
              | _ => none) 0).map CanonVal.u64
        | _, _ => none) = _
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_count_eq _ _ p (by
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact hbody k hk) 0]
  simp

private theorem range_filter_eq_list_filter (xs : List Word) (th : Word) :
    ((List.range xs.length).filter
      (fun i => match xs[i]? with | some w => decide (th.toNat ≤ w.toNat) | none => false)).length =
    countGe xs th := by
  unfold countGe
  suffices ∀ (k : Nat), k ≤ xs.length →
      ((List.range k).filter
        (fun i => match xs[i]? with | some w => decide (th.toNat ≤ w.toNat) | none => false)).length =
      ((xs.take k).filter (fun w => decide (w.toNat ≥ th.toNat))).length by
    simpa [List.take_length] using this xs.length (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k' ih =>
    intro hk
    have hk' : k' < xs.length := by omega
    rw [List.range_succ, List.filter_append, List.length_append,
        List.take_succ_eq_append_getElem hk', List.filter_append, List.length_append,
        ih (by omega)]
    simp only [List.getElem?_eq_getElem hk', List.filter_cons, List.filter_nil]
    by_cases h : th.toNat ≤ (xs[k']'hk').toNat <;> simp [h]

private theorem eval_ensure_bytes_filter (xs : List Word) (th : Word)
    (hlen : xs.length ≤ 1024) :
    evalProp []
      (envBind [("data", .seq (xs.map wordToCanonVal)), ("threshold", wordToCanonVal th)]
        "result" (.u64 (countGe xs th))) []
      (.binOp .and
        (.binOp .eq (.var "result")
          (.quant .countQ "i" (.u64Lit 0) (.call "len" [.var "data"])
            (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold"))))
        (.binOp .le (.var "result") (.call "len" [.var "data"]))) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  let vals := xs.map wordToCanonVal
  let env : CanonEnv :=
    envBind [("data", .seq vals), ("threshold", wordToCanonVal th)] "result" (.u64 (countGe xs th))
  have hLen254 : evalExpr 254 [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var 252 [] env [] "data" vals rfl]; simp [vals]
  have hLen253 : evalExpr 253 [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var 251 [] env [] "data" vals rfl]; simp [vals]
  have hCnt : evalExpr 254 [] env []
      (.quant .countQ "i" (.u64Lit 0) (.call "len" [.var "data"])
        (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold"))) =
      some (.u64 (countGe xs th)) := by
    rw [eval_quant_count_eq 253 [] env [] "i" _ _ _ 0 xs.length
      (fun i => match xs[i]? with | some w => decide (w.toNat ≥ th.toNat) | none => false)
      rfl hLen253 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk
        simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        have hltV : k < vals.length := by simp [vals]; omega
        have hidx : evalExpr 252 [] envI [] (.index (.var "data") (.var "i")) =
            some (.u64 (xs[k]'(by omega)).toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "data") (.var "i") vals k rfl rfl,
              List.getElem?_eq_getElem hltV]
          simp [vals, wordToCanonVal]
        have hth : evalExpr 252 [] envI [] (.var "threshold") = some (.u64 th.toNat) := rfl
        rw [eval_binOp_step 252 [] envI [] .ge _ _ _ _ hidx hth]
        simp [evalBinOp, List.getElem?_eq_getElem (by omega : k < xs.length)])]
    simp [range_filter_eq_list_filter]
  have hEq : evalExpr 255 [] env []
      (.binOp .eq (.var "result")
        (.quant .countQ "i" (.u64Lit 0) (.call "len" [.var "data"])
          (.binOp .ge (.index (.var "data") (.var "i")) (.var "threshold")))) =
      some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .eq (.var "result") _ (.u64 (countGe xs th)) (.u64 (countGe xs th)) rfl hCnt]
    simp [evalBinOp, evalValEq]
  have hLe : evalExpr 255 [] env []
      (.binOp .le (.var "result") (.call "len" [.var "data"])) = some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .le (.var "result") _ (.u64 (countGe xs th)) (.u64 xs.length) rfl hLen254]
    have hle : decide (countGe xs th ≤ xs.length) = true := decide_eq_true (countGe_le_len xs th)
    simp [evalBinOp, hle]
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hEq hLe]
  rfl

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp
    simp [canonicalBehavior] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro inp argVals entropyTape seedOpstTape hArgs _ _
    cases hArr : inp.arrays with
    | nil => simp [canonicalBehavior, pureInputToArgs, hArr] at hArgs
    | cons xs arrRest =>
      cases arrRest with
      | cons _ _ =>
        rw [hArr] at hArgs
        cases hSc : inp.scalars <;> simp [canonicalBehavior, pureInputToArgs, hSc] at hArgs
      | nil =>
        cases hSc : inp.scalars with
        | nil => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
        | cons th scRest =>
          cases scRest with
          | cons _ _ => simp [canonicalBehavior, pureInputToArgs, hArr, hSc] at hArgs
          | nil =>
            have hBounds : xs.length ≤ 1024 ∧ argVals = [.seq (xs.map wordToCanonVal), wordToCanonVal th] := by
              simp only [canonicalBehavior, pureInputToArgs, hArr, hSc, Nat.zero_le,
                decide_true, Bool.true_and, Option.map_some] at hArgs
              split at hArgs
              · rename_i hle
                simp only [decide_eq_true_eq] at hle
                exact ⟨hle, (Option.some.inj hArgs).symm⟩
              · cases hArgs
            rcases hBounds with ⟨hLen, rfl⟩
            have hInpEq : inp = { arrays := [xs], scalars := [th] } := by cases inp; simp_all
            subst hInpEq
            let s0 := initPureStateAtFrame standardFrame candidateWords
              { arrays := [xs], scalars := [th] } entropyTape seedOpstTape
            have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
            have hpc0 : s0.pc = CODE_BASE := rfl
            have hcost0 : s0.cost = CostVec.zero := rfl
            have hmem0Eq : s0.mem = initMemWords IN_BASE xs := by
              simp [s0, initPureStateAtFrame, standardFrame]
            have hmem0 : ∀ i (hi : i < xs.length),
                readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi := by
              intro i hi
              rw [hmem0Eq]
              exact readDword_initMemWords IN_BASE xs i hi (by omega)
            -- Epilogue from idx 13 (PC = CODE_BASE + 52)
            have hepi : ∀ (s : MachineState) (outCnt : Nat),
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 52#64 →
                s.getReg .x1 = HALT_ADDR →
                s.getReg .x28 = BitVec.ofNat 64 outCnt →
                ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧
                  s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } ∧
                  s'.getReg .x10 = BitVec.ofNat 64 outCnt ∧ s'.getReg .x11 = 0#64 := by
              intro s outCnt hsc hpc hx1 hx28
              obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_reg (by
                have hf : s.code s.pc = some (encode (.ADDI .x10 .x28 0#12)) := by
                  rw [hsc, hpc]; exact fetch_at 13 (.ADDI .x10 .x28 0#12) rfl (by decide)
                have hst := step_ADDI s .x10 .x28 0#12 hf
                rw [hpc, hx28, add_zero_imm] at hst
                simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst) (by decide)
              rw [hsc] at hc1
              obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_reg (by
                have hf : s1.code s1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                  rw [hc1, hp1]; exact fetch_at 14 (.ADDI .x11 .x0 0#12) rfl (by decide)
                have hst := step_ADDI s1 .x11 .x0 0#12 hf
                rw [hp1] at hst
                simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide,
                       show s1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
              rw [hc1] at hc2; rw [hco1] at hco2
              obtain ⟨s3, hs3, hp3, _, _, hco3, hr3⟩ := mk_step_ret (by
                have hf : s2.code s2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hc2, hp2]; exact fetch_at 15 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1_2 : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
                have hst := step_JALR s2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
                rw [hx1_2] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hco2] at hco3
              refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3]; rfl,
                hp3, by rw [hco3]; cases s.cost; rfl,
                by rw [hr3, hr2]; simp [hr1], by rw [hr3, hr2]; rfl⟩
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
              have hx11 : s1.getReg .x11 = BitVec.ofNat 64 xs.length := by rw [hr1]; rfl
              have hst := step_SLLI s1 .x6 .x11 3#6 hf
              have hsh : BitVec.ofNat 64 xs.length <<< (3#6).toNat = BitVec.ofNat 64 (8 * xs.length) := by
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
              have hx6 : s2.getReg .x6 = BitVec.ofNat 64 (8 * xs.length) := by rw [hr2]; rfl
              have hst := step_ADD s2 .x6 .x10 .x6 hf
              rw [hp2, hx10, hx6] at hst
              simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide] using hst) (by decide)
            rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
            obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
              have hf : s3.code s3.pc = some (encode (.ADDI .x7 .x16 0#12)) := by
                rw [hc3, hp3]; exact fetch_at 3 (.ADDI .x7 .x16 0#12) rfl (by decide)
              have hx16 : s3.getReg .x16 = OUT_BASE := by simp [hr3, hr2, hr1]; rfl
              have hst := step_ADDI s3 .x7 .x16 0#12 hf
              rw [hp3, hx16, add_zero_imm] at hst
              simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
            rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
            obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
              have hf : s4.code s4.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
                rw [hc4, hp4]; exact fetch_at 4 (.ADDI .x28 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s4 .x28 .x0 0#12 hf
              rw [hp4] at hst
              simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide,
                     show s4.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
            -- Inst 5: BGEU x5, x6, +32 (-> idx 13 if n == 0)
            have hx5_5 : s5.getReg .x5 = IN_BASE := by simp [hr5, hr4, hr3, hr2, hr1]
            have hx6_5 : s5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
              simp [hr5, hr4, hr3]
            have hx1_5 : s5.getReg .x1 = HALT_ADDR := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
            have hx7_5 : s5.getReg .x7 = OUT_BASE := by simp [hr5, hr4]
            have hx12_5 : s5.getReg .x12 = th := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
            have hx28_5 : s5.getReg .x28 = 0#64 := by rw [hr5]; rfl
            by_cases hEmpty : xs.length = 0
            · have hultF : BitVec.ult (s5.getReg .x5) (s5.getReg .x6) = false := by
                rw [hx5_5, hx6_5, hEmpty]; simp [BitVec.ult]
              obtain ⟨s6, hs6, hp6, hc6, _, hco6, hr6⟩ := mk_step_pc (by
                have hf : s5.code s5.pc = some (encode (.BGEU .x5 .x6 32#13)) := by
                  rw [hc5, hp5]; exact fetch_at 5 (.BGEU .x5 .x6 32#13) rfl (by decide)
                have hst := step_BGEU s5 .x5 .x6 32#13 hf rfl (fun _ => by rw [hp5]; decide)
                rw [hultF, hp5] at hst
                simpa [show (CODE_BASE + 20#64) + BitVec.signExtend 64 32#13 = CODE_BASE + 52#64 by decide] using hst)
              rw [hc5] at hc6; rw [hco5] at hco6
              obtain ⟨sF, hF, hpF, hcoF, hx10F, hx11F⟩ := hepi s6 0 hc6 hp6 (by rw [hr6]; exact hx1_5) (by rw [hr6]; exact hx28_5)
              have hxsNil : xs = [] := List.eq_nil_of_length_eq_zero hEmpty
              subst hxsNil
              refine ⟨9, sF, ?_, hpF, ?_, ?_⟩
              · rw [stepN_cons 8 s0 s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3,
                    stepN_cons 5 s3 s4 hs4, stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6, hF]
              · rw [hcoF, hco6]; exact ⟨by decide, by decide, by decide, by decide⟩
              · refine ⟨rfl, rfl, rfl, [("data", .seq []), ("threshold", wordToCanonVal th)], rfl, ?_⟩
                simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal]
                exact ⟨rfl, eval_ensure_bytes_filter [] th (by decide)⟩
            · -- Non-empty case: 1 ≤ xs.length ≤ 1024
              have hultT : BitVec.ult (s5.getReg .x5) (s5.getReg .x6) = true := by
                rw [hx5_5, hx6_5]
                unfold BitVec.ult
                rw [inBase_add_toNat (8 * xs.length) (by omega)]
                exact decide_eq_true (by omega)
              obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_pc (by
                have hf : s5.code s5.pc = some (encode (.BGEU .x5 .x6 32#13)) := by
                  rw [hc5, hp5]; exact fetch_at 5 (.BGEU .x5 .x6 32#13) rfl (by decide)
                have hst := step_BGEU s5 .x5 .x6 32#13 hf rfl (fun _ => by rw [hp5]; decide)
                rw [hultT, hp5] at hst
                simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst)
              rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
              -- Loop induction over remaining elements rem = xs.length - k
              have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat),
                  k + rem = xs.length → 1 ≤ rem →
                  s.code = loadWords CODE_BASE candidateWords →
                  s.pc = CODE_BASE + 24#64 →
                  s.getReg .x1 = HALT_ADDR →
                  s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
                  s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
                  s.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * countGe (xs.take k) th) →
                  s.getReg .x12 = th →
                  s.getReg .x28 = BitVec.ofNat 64 (countGe (xs.take k) th) →
                  (∀ i (hi : i < xs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) →
                  ∃ steps s', stepN steps s = some s' ∧
                    s'.pc = CODE_BASE + 52#64 ∧
                    s'.code = loadWords CODE_BASE candidateWords ∧
                    s'.getReg .x1 = HALT_ADDR ∧
                    s'.getReg .x28 = BitVec.ofNat 64 (countGe xs th) ∧
                    s'.cost.le (s.cost + { alu := 3 * rem, mem := 2 * rem, branch := 2 * rem, mulDiv := 0 }) := by
                intro rem
                induction rem with
                | zero => intro _ _ _ h; omega
                | succ rem' ih =>
                  intro s k hsum _ hsc hpc hx1 hx5 hx6 hx7 hx12 hx28 hmem
                  have hkLt : k < xs.length := by omega
                  have hcLeK : countGe (xs.take k) th ≤ k := by
                    have h1 := countGe_le_len (xs.take k) th
                    have h2 : (xs.take k).length = k := List.length_take_of_le (by omega)
                    omega
                  -- Inst 6: LD x29, 0(x5)
                  obtain ⟨sA, hsA, hpA, hcA, hmA, hcoA, hrA⟩ := mk_step_reg (by
                    have hf : s.code s.pc = some (encode (.LD .x29 .x5 0#12)) := by
                      rw [hsc, hpc]; exact fetch_at 6 (.LD .x29 .x5 0#12) rfl (by decide)
                    have hv : isValidAlignedAddr (s.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
                      rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)
                    have hst := step_LD s .x29 .x5 0#12 hf hv
                    rw [hpc, hx5, add_zero_imm, hmem k hkLt] at hst
                    simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
                  rw [hsc] at hcA
                  -- Inst 7: BLTU x29, x12, +16 (-> idx 11 if xs[k] < th)
                  have hnextCnt := countGe_take_succ xs th k hkLt
                  have hjoin : ∃ stM sM, stepN stM s = some sM ∧
                      sM.pc = CODE_BASE + 44#64 ∧
                      sM.code = loadWords CODE_BASE candidateWords ∧
                      sM.getReg .x1 = HALT_ADDR ∧
                      sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                      sM.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                      sM.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * countGe (xs.take (k + 1)) th) ∧
                      sM.getReg .x12 = th ∧
                      sM.getReg .x28 = BitVec.ofNat 64 (countGe (xs.take (k + 1)) th) ∧
                      sM.cost.le (s.cost + { alu := 2, mem := 2, branch := 1, mulDiv := 0 }) ∧
                      (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) := by
                    by_cases hlt : (xs[k]'hkLt).toNat < th.toNat
                    · have hnotge : ¬ ((xs[k]'hkLt).toNat ≥ th.toNat) := by omega
                      rw [hnextCnt]; simp only [hnotge, ↓reduceIte, Nat.add_zero]
                      have hultB : BitVec.ult (sA.getReg .x29) (sA.getReg .x12) = true := by
                        rw [hrA .x29, hrA .x12]; simp only [↓reduceIte, reduceCtorEq, hx12]
                        unfold BitVec.ult; exact decide_eq_true hlt
                      obtain ⟨sB, hsB, hpB, hcB, hmB, hcoB, hrB⟩ := mk_step_pc (by
                        have hf : sA.code sA.pc = some (encode (.BLTU .x29 .x12 16#13)) := by
                          rw [hcA, hpA]; exact fetch_at 7 (.BLTU .x29 .x12 16#13) rfl (by decide)
                        have hst := step_BLTU sA .x29 .x12 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                        rw [hultB, hpA] at hst
                        simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 44#64 by decide] using hst)
                      rw [hcA] at hcB; rw [hmA] at hmB; rw [hcoA] at hcoB
                      refine ⟨2, sB, by rw [stepN_cons 1 s sA hsA, stepN_cons 0 sA sB hsB]; rfl,
                        hpB, hcB, by simp [hrB, hrA, hx1], by simp [hrB, hrA, hx5],
                        by simp [hrB, hrA, hx6], by simp [hrB, hrA, hx7], by simp [hrB, hrA, hx12],
                        by simp [hrB, hrA, hx28],
                        by rw [hcoB]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                        by rw [hmB]; exact hmem⟩
                    · have hge : (xs[k]'hkLt).toNat ≥ th.toNat := by omega
                      rw [hnextCnt]; simp only [hge, ↓reduceIte]
                      have hultB : BitVec.ult (sA.getReg .x29) (sA.getReg .x12) = false := by
                        rw [hrA .x29, hrA .x12]; simp only [↓reduceIte, reduceCtorEq, hx12]
                        unfold BitVec.ult; exact decide_eq_false hlt
                      obtain ⟨sB, hsB, hpB, hcB, hmB, hcoB, hrB⟩ := mk_step_pc (by
                        have hf : sA.code sA.pc = some (encode (.BLTU .x29 .x12 16#13)) := by
                          rw [hcA, hpA]; exact fetch_at 7 (.BLTU .x29 .x12 16#13) rfl (by decide)
                        have hst := step_BLTU sA .x29 .x12 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                        rw [hultB, hpA] at hst
                        simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
                      rw [hcA] at hcB; rw [hmA] at hmB; rw [hcoA] at hcoB
                      -- Inst 8: SD x7, x29, 0
                      obtain ⟨sC, hsC, hpC, hcC, hmC, hcoC, hrC⟩ := mk_step_mem (by
                        have hf : sB.code sB.pc = some (encode (.SD .x7 .x29 0#12)) := by
                          rw [hcB, hpB]; exact fetch_at 8 (.SD .x7 .x29 0#12) rfl (by decide)
                        have hx7B : sB.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * countGe (xs.take k) th) := by
                          simp [hrB, hrA, hx7]
                        have hv : isValidAlignedAddr (sB.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
                          rw [hx7B, add_zero_imm]; exact outBase_valid_dword _ (by omega)
                        have hst := step_SD sB .x7 .x29 0#12 hf hv
                        rw [hpB, hx7B, add_zero_imm] at hst
                        simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst)
                      rw [hcB] at hcC; rw [hcoB] at hcoC
                      -- Inst 9: ADDI x7, x7, 8
                      obtain ⟨sD, hsD, hpD, hcD, hmD, hcoD, hrD⟩ := mk_step_reg (by
                        have hf : sC.code sC.pc = some (encode (.ADDI .x7 .x7 8#12)) := by
                          rw [hcC, hpC]; exact fetch_at 9 (.ADDI .x7 .x7 8#12) rfl (by decide)
                        have hx7C : sC.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * countGe (xs.take k) th) := by
                          simp [hrC, hrB, hrA, hx7]
                        have hst := step_ADDI sC .x7 .x7 8#12 hf
                        rw [hpC, hx7C, addr_add_8 OUT_BASE _ (by omega)] at hst
                        simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
                      rw [hcC] at hcD; rw [hmC] at hmD; rw [hcoC] at hcoD
                      -- Inst 10: ADDI x28, x28, 1
                      obtain ⟨sE, hsE, hpE, hcE, hmE, hcoE, hrE⟩ := mk_step_reg (by
                        have hf : sD.code sD.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
                          rw [hcD, hpD]; exact fetch_at 10 (.ADDI .x28 .x28 1#12) rfl (by decide)
                        have hx28D : sD.getReg .x28 = BitVec.ofNat 64 (countGe (xs.take k) th) := by
                          simp [hrD, hrC, hrB, hrA, hx28]
                        have hst := step_ADDI sD .x28 .x28 1#12 hf
                        rw [hpD, hx28D, ofNat_add_1 _ (by omega)] at hst
                        simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst) (by decide)
                      rw [hcD] at hcE; rw [hmD] at hmE; rw [hcoD] at hcoE
                      refine ⟨5, sE,
                        by rw [stepN_cons 4 s sA hsA, stepN_cons 3 sA sB hsB, stepN_cons 2 sB sC hsC,
                               stepN_cons 1 sC sD hsD, stepN_cons 0 sD sE hsE]; rfl,
                        hpE, hcE, by simp [hrE, hrD, hrC, hrB, hrA, hx1],
                        by simp [hrE, hrD, hrC, hrB, hrA, hx5], by simp [hrE, hrD, hrC, hrB, hrA, hx6],
                        by rw [hrE]; simp [hrD], by simp [hrE, hrD, hrC, hrB, hrA, hx12],
                        by rw [hrE]; rfl,
                        by rw [hcoE]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                        by intro i hi; rw [hmE, hmB]; rw [readDword_inBase_after_write_outBase s.mem i _ (by omega) (by omega)]; exact hmem i hi⟩
                  obtain ⟨stM, sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx12M, hx28M, hcoM, hmemM⟩ := hjoin
                  -- Inst 11: ADDI x5, x5, 8
                  obtain ⟨sN, hsN, hpN, hcN, hmN, hcoN, hrN⟩ := mk_step_reg (by
                    have hf : sM.code sM.pc = some (encode (.ADDI .x5 .x5 8#12)) := by
                      rw [hcM, hpM]; exact fetch_at 11 (.ADDI .x5 .x5 8#12) rfl (by decide)
                    have hst := step_ADDI sM .x5 .x5 8#12 hf
                    rw [hpM, hx5M, addr_add_8 IN_BASE k (by omega)] at hst
                    simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst) (by decide)
                  rw [hcM] at hcN
                  -- Inst 12: BLTU x5, x6, -24 (-> idx 6 if k + 1 < xs.length)
                  cases rem' with
                  | zero =>
                    have hEqLen : k + 1 = xs.length := by omega
                    have hultN : BitVec.ult (sN.getReg .x5) (sN.getReg .x6) = false := by
                      rw [hrN .x5, hrN .x6]; simp only [↓reduceIte, reduceCtorEq, hx6M, hEqLen]
                      simp [BitVec.ult]
                    obtain ⟨sP, hsP, hpP, hcP, _, hcoP, hrP⟩ := mk_step_pc (by
                      have hf : sN.code sN.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24)))) := by
                        rw [hcN, hpN]; exact fetch_at 12 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24))) rfl (by decide)
                      have hst := step_BLTU sN .x5 .x6 (BitVec.ofNat 13 (8192 - 24)) hf rfl (fun _ => by rw [hpN]; decide)
                      rw [hultN, hpN] at hst
                      simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide] using hst)
                    rw [hcN] at hcP; rw [hcoN] at hcoP
                    refine ⟨stM + 2, sP, ?_, hpP, hcP, by simp [hrP, hrN, hx1M],
                      by simp only [hrP, hrN, reduceCtorEq, ↓reduceIte, hx28M, hEqLen, List.take_length], ?_⟩
                    · exact stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)
                    · rw [hcoP]
                      have h1 := hcoM.1; have h2 := hcoM.2.1; have h3 := hcoM.2.2.1; have h4 := hcoM.2.2.2
                      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 ⊢ <;> omega
                  | succ rem'' =>
                    have hultN : BitVec.ult (sN.getReg .x5) (sN.getReg .x6) = true := by
                      rw [hrN .x5, hrN .x6]; simp only [↓reduceIte, reduceCtorEq, hx6M]
                      unfold BitVec.ult
                      rw [inBase_add_toNat (8 * (k + 1)) (by omega), inBase_add_toNat (8 * xs.length) (by omega)]
                      exact decide_eq_true (by omega)
                    obtain ⟨sP, hsP, hpP, hcP, hmP, hcoP, hrP⟩ := mk_step_pc (by
                      have hf : sN.code sN.pc = some (encode (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24)))) := by
                        rw [hcN, hpN]; exact fetch_at 12 (.BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 24))) rfl (by decide)
                      have hst := step_BLTU sN .x5 .x6 (BitVec.ofNat 13 (8192 - 24)) hf rfl (fun _ => by rw [hpN]; decide)
                      rw [hultN, hpN] at hst
                      simpa [show (CODE_BASE + 48#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 24)) = CODE_BASE + 24#64 by decide] using hst)
                    rw [hcN] at hcP; rw [hmN] at hmP; rw [hcoN] at hcoP
                    obtain ⟨stR, sR, hsR, hpR, hcR, hx1R, hx28R, hcoR⟩ :=
                      ih sP (k + 1) (by omega) (by omega) hcP hpP
                        (by simp [hrP, hrN, hx1M]) (by simp [hrP, hrN])
                        (by simp [hrP, hrN, hx6M]) (by simp [hrP, hrN, hx7M])
                        (by simp [hrP, hrN, hx12M]) (by simp [hrP, hrN, hx28M])
                        (by rw [hmP]; exact hmemM)
                    refine ⟨stM + 2 + stR, sR, ?_, hpR, hcR, hx1R, hx28R, ?_⟩
                    · exact stepN_trans (stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)) hsR
                    · refine ⟨?_, ?_, ?_, ?_⟩
                      · have := hcoR.1; rw [hcoP] at this; have := hcoM.1; simp at *; omega
                      · have := hcoR.2.1; rw [hcoP] at this; have := hcoM.2.1; simp at *; omega
                      · have := hcoR.2.2.1; rw [hcoP] at this; have := hcoM.2.2.1; simp at *; omega
                      · have := hcoR.2.2.2; rw [hcoP] at this; have := hcoM.2.2.2; simp at *; omega
              obtain ⟨stL, sL, hsL, hpL, hcL, hx1L, hx28L, hcoL⟩ :=
                hloop xs.length s6 0 (by omega) (by omega) hc6 hp6
                  (by rw [hr6]; exact hx1_5)
                  (by rw [hr6, hx5_5]; simp)
                  (by rw [hr6]; exact hx6_5)
                  (by rw [hr6, hx7_5]; simp [countGe])
                  (by rw [hr6]; exact hx12_5)
                  (by rw [hr6, hx28_5]; rfl)
                  (by rw [hm6]; exact hmem0)
              obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ := hepi sL (countGe xs th) hcL hpL hx1L hx28L
              refine ⟨6 + stL + 3, sF, ?_, hpF, ?_, ?_⟩
              · have hpro : stepN 6 s0 = some s6 := by
                  rw [stepN_cons 5 s0 s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
                      stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6]; rfl
                exact stepN_trans (stepN_trans hpro hsL) hsF
              · have hsz : pureInputSize [xs] = xs.length := rfl
                rw [hsz]
                have hc6eq : s6.cost = { alu := 5, mem := 0, branch := 1, mulDiv := 0 } := by
                  rw [hco6]; rfl
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hcoF]; have := hcoL.1; rw [hc6eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
                · rw [hcoF]; have := hcoL.2.1; rw [hc6eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
                · rw [hcoF]; have := hcoL.2.2.1; rw [hc6eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
                · rw [hcoF]; have := hcoL.2.2.2; rw [hc6eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
              · have hcntLt : countGe xs th < 2 ^ 64 := Nat.lt_of_le_of_lt (countGe_le_len xs th) (by omega)
                refine ⟨rfl, rfl, rfl, [("data", .seq (xs.map wordToCanonVal)), ("threshold", wordToCanonVal th)], rfl, ?_⟩
                simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hcntLt]
                exact ⟨rfl, eval_ensure_bytes_filter xs th hLen⟩

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 0 1024 := by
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
          ⟨[], ("bytes_filter", [.seq [], .u64 10]), [], .u64 0, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("data", .seq []), ("threshold", .u64 10)], rfl, rfl⟩,
            ⟨rfl, [("data", .seq []), ("threshold", .u64 10)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("data", .seq []), ("threshold", .u64 10)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end BytesFilterProof
