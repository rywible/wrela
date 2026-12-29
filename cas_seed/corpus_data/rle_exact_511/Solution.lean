/-
  Zero-sorry 6-kernel RV64IM Solution.lean for rle_exact_511.
  Proves TotalCorrectRv64, WithinBudgetRv64, and NonVacuous for the 34-word
  bounded-255 RLE encoder over 0..511 bytes into the compact 1024-word output frame.
-/
import WrelaCore.Core.Canonical

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "rle_exact_511", params := [{ name := "raw", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u8 0 511) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "raw") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 255))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 511)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.countQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ne (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "raw") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "raw") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "raw")]))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.any }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00059a63#32, 0x00083023#32, 0x00000513#32, 0x00000593#32, 0x00008067#32, 0x00359293#32, 0x005502b3#32, 0x00053303#32, 0x00100393#32, 0x00850e13#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x025e7c63#32, 0x000e3403#32, 0x00641863#32, 0x01f38663#32, 0x00138393#32, 0x01c0006f#32, 0x007eb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00040313#32, 0x00100393#32, 0x008e0e13#32, 0xfc5e68e3#32, 0x007eb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x000f0513#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, mem := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, branch := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00059a63#32, 0x00083023#32, 0x00000513#32, 0x00000593#32, 0x00008067#32, 0x00359293#32, 0x005502b3#32, 0x00053303#32, 0x00100393#32, 0x00850e13#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x025e7c63#32, 0x000e3403#32, 0x00641863#32, 0x01f38663#32, 0x00138393#32, 0x01c0006f#32, 0x007eb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00040313#32, 0x00100393#32, 0x008e0e13#32, 0xfc5e68e3#32, 0x007eb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x000f0513#32, 0x00000593#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, mem := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, branch := { linNum := 4, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section RleExact511Proof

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

private theorem my_inBase_valid_dword (i : Nat) (hi : i < 1024) :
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
    (i : Nat) (hi : i < 1024) (off : Nat) (hoff : off < 0xB000) (v : Word) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 off) v)
      (IN_BASE + BitVec.ofNat 64 (8 * i)) =
    readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  have hbyte : ∀ k : Nat, k < 8 →
      writeDword m (OUT_BASE + BitVec.ofNat 64 off) v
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
    have hR : (OUT_BASE + BitVec.ofNat 64 off + BitVec.ofNat 64 r).toNat = OUT_BASE.toNat + off + r := by
      rw [BitVec.toNat_add, outBase_add_toNat off (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  unfold readDword
  have h0 : writeDword m (OUT_BASE + BitVec.ofNat 64 off) v (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by simpa using hbyte 0 (by decide)
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem addr_add_imm (base : Word) (off d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (hb : off + d < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + BitVec.signExtend 64 imm =
      base + BitVec.ofNat 64 (off + d) := by
  rw [himm, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ofNat_add_1 (k : Nat) (hk : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  have h1 : BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private def adjDiffPrefix (xs : List Word) (m : Nat) : Nat :=
  ((List.range m).filter (fun i =>
    match xs[i]?, xs[i + 1]? with
    | some a, some b => a != b
    | _, _ => false)).length

private theorem adjDiffPrefix_succ (xs : List Word) (m : Nat) (hm : m + 1 < xs.length) :
    adjDiffPrefix xs (m + 1) =
      adjDiffPrefix xs m + if xs[m]'(by omega) != xs[m + 1]'hm then 1 else 0 := by
  unfold adjDiffPrefix
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.getElem?_eq_getElem (by omega : m < xs.length), List.getElem?_eq_getElem hm,
    List.filter_cons, List.filter_nil]
  cases h : (xs[m]'(by omega) != xs[m + 1]'hm) <;> simp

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

private theorem eval_ifE_step (f : Nat) (o c n : CanonEnv) (cond t e : CanonExpr) (b : Bool)
    (hc : evalExpr f o c n cond = some (.bool b)) :
    evalExpr (f + 1) o c n (.ifE cond t e) =
      if b then evalExpr f o c n t else evalExpr f o c n e := by
  show (match evalExpr f o c n cond with
        | some (.bool true) => evalExpr f o c n t
        | some (.bool false) => evalExpr f o c n e
        | _ => none) = _
  rw [hc]
  cases b <;> rfl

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

private theorem word_toNat_beq_iff (a b : Word) : (a.toNat == b.toNat) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.toNat ≠ b.toNat := fun hn => h (BitVec.eq_of_toNat_eq hn)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem eval_ensure_rle_nonempty (xs : List Word) (res : Nat)
    (hpos : 1 ≤ xs.length) (hlen : xs.length ≤ 511)
    (hge : 1 + adjDiffPrefix xs (xs.length - 1) ≤ res) (hle : res ≤ xs.length) :
    evalProp []
      (envBind [("raw", .seq (xs.map wordToCanonVal))] "result" (.u64 res)) []
      (.binOp .and
        (.binOp .le (.var "result") (.u64Lit 511))
        (.ifE (.binOp .eq (.call "len" [.var "raw"]) (.u64Lit 0))
          (.binOp .eq (.var "result") (.u64Lit 0))
          (.binOp .and
            (.binOp .ge (.var "result")
              (.binOp .add (.u64Lit 1)
                (.quant .countQ "i" (.u64Lit 0)
                  (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
                  (.binOp .ne (.index (.var "raw") (.var "i"))
                    (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))))))
            (.binOp .le (.var "result") (.call "len" [.var "raw"]))))) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  let vals := xs.map wordToCanonVal
  let env : CanonEnv := envBind [("raw", .seq vals)] "result" (.u64 res)
  have hL : evalExpr 255 [] env [] (.binOp .le (.var "result") (.u64Lit 511)) = some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .le (.var "result") (.u64Lit 511) (.u64 res) (.u64 511) rfl rfl]
    have h1 : decide (res ≤ 511) = true := decide_eq_true (by omega)
    simp [evalBinOp, h1]
  have hLen253 : evalExpr 253 [] env [] (.call "len" [.var "raw"]) = some (.u64 xs.length) := by
    rw [eval_len_var 251 [] env [] "raw" vals rfl]; simp [vals]
  have hLen250 : evalExpr 250 [] env [] (.call "len" [.var "raw"]) = some (.u64 xs.length) := by
    rw [eval_len_var 248 [] env [] "raw" vals rfl]; simp [vals]
  have hCond : evalExpr 254 [] env [] (.binOp .eq (.call "len" [.var "raw"]) (.u64Lit 0)) = some (.bool false) := by
    rw [eval_binOp_step 253 [] env [] .eq _ _ (.u64 xs.length) (.u64 0) hLen253 rfl]
    have hne : (xs.length == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp [evalBinOp, evalValEq, hne]
  have hSub : evalExpr 251 [] env [] (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1)) =
      some (.u64 (xs.length - 1)) := by
    rw [eval_binOp_step 250 [] env [] .sub _ _ (.u64 xs.length) (.u64 1) hLen250 rfl]
    have hg : xs.length ≥ 1 := by omega
    simp [evalBinOp, hg]
  let p : Nat → Bool := fun i =>
    match xs[i]?, xs[i + 1]? with | some a, some b => a != b | _, _ => false
  have hCnt : evalExpr 252 [] env []
      (.quant .countQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
        (.binOp .ne (.index (.var "raw") (.var "i"))
          (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))))) =
      some (.u64 (adjDiffPrefix xs (xs.length - 1))) := by
    rw [eval_quant_count_eq 251 [] env [] "i" _ _ _ 0 (xs.length - 1) p
      rfl hSub (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk
        simp only [Nat.zero_add]
        let envI : CanonEnv := envBind env "i" (.u64 k)
        have hk0 : k < xs.length := by omega
        have hk1 : k + 1 < xs.length := by omega
        have h1 : evalExpr 250 [] envI [] (.index (.var "raw") (.var "i")) = some (.u64 (xs[k]'hk0).toNat) := by
          rw [eval_index_step 249 [] envI [] (.var "raw") (.var "i") vals k rfl rfl,
              List.getElem?_eq_getElem (by simp [vals]; exact hk0)]
          simp [vals, wordToCanonVal]
        have hadd : evalExpr 249 [] envI [] (.binOp .add (.var "i") (.u64Lit 1)) = some (.u64 (k + 1)) := by
          rw [eval_binOp_step 248 [] envI [] .add (.var "i") (.u64Lit 1) (.u64 k) (.u64 1) rfl rfl]
          have hrg : u64InRange (k + 1) = true := by unfold u64InRange; simp; omega
          simp [evalBinOp, hrg]
        have h2 : evalExpr 250 [] envI [] (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))) =
            some (.u64 (xs[k + 1]'hk1).toNat) := by
          rw [eval_index_step 249 [] envI [] (.var "raw") _ vals (k + 1) rfl hadd,
              List.getElem?_eq_getElem (by simp [vals]; exact hk1)]
          simp [vals, wordToCanonVal]
        rw [eval_binOp_step 250 [] envI [] .ne _ _ _ _ h1 h2]
        simp only [evalBinOp, evalValEq, Option.map_some, p, List.getElem?_eq_getElem hk0,
          List.getElem?_eq_getElem hk1, word_toNat_beq_iff, bne])]
    simp [adjDiffPrefix, p]
  have hAdd : evalExpr 253 [] env []
      (.binOp .add (.u64Lit 1)
        (.quant .countQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
          (.binOp .ne (.index (.var "raw") (.var "i"))
            (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))))) =
      some (.u64 (1 + adjDiffPrefix xs (xs.length - 1))) := by
    rw [eval_binOp_step 252 [] env [] .add (.u64Lit 1) _ (.u64 1) (.u64 (adjDiffPrefix xs (xs.length - 1))) rfl hCnt]
    have hrg : u64InRange (1 + adjDiffPrefix xs (xs.length - 1)) = true := by
      unfold u64InRange; simp; omega
    simp [evalBinOp, hrg]
  have hGe : evalExpr 254 [] env []
      (.binOp .ge (.var "result")
        (.binOp .add (.u64Lit 1)
          (.quant .countQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
            (.binOp .ne (.index (.var "raw") (.var "i"))
              (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))))))) = some (.bool true) := by
    rw [eval_binOp_step 253 [] env [] .ge (.var "result") _ (.u64 res) (.u64 (1 + adjDiffPrefix xs (xs.length - 1))) rfl hAdd]
    have h1 : decide (res ≥ 1 + adjDiffPrefix xs (xs.length - 1)) = true := decide_eq_true hge
    simp [evalBinOp, h1]
  have hLeLen : evalExpr 254 [] env [] (.binOp .le (.var "result") (.call "len" [.var "raw"])) = some (.bool true) := by
    rw [eval_binOp_step 253 [] env [] .le (.var "result") _ (.u64 res) (.u64 xs.length) rfl hLen253]
    have h1 : decide (res ≤ xs.length) = true := decide_eq_true hle
    simp [evalBinOp, h1]
  have hR : evalExpr 255 [] env []
      (.ifE (.binOp .eq (.call "len" [.var "raw"]) (.u64Lit 0))
        (.binOp .eq (.var "result") (.u64Lit 0))
        (.binOp .and
          (.binOp .ge (.var "result")
            (.binOp .add (.u64Lit 1)
              (.quant .countQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
                (.binOp .ne (.index (.var "raw") (.var "i"))
                  (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))))))
          (.binOp .le (.var "result") (.call "len" [.var "raw"])))) = some (.bool true) := by
    rw [eval_ifE_step 254 [] env [] _ _ _ false hCond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [eval_binOp_step 253 [] env [] .and _ _ (.bool true) (.bool true) (by
      -- re-evaluate at fuel 253 (same proof, 1 step lower)
      have hLen249 : evalExpr 249 [] env [] (.call "len" [.var "raw"]) = some (.u64 xs.length) := by
        rw [eval_len_var 247 [] env [] "raw" vals rfl]; simp [vals]
      have hSub250 : evalExpr 250 [] env [] (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1)) =
          some (.u64 (xs.length - 1)) := by
        rw [eval_binOp_step 249 [] env [] .sub _ _ (.u64 xs.length) (.u64 1) hLen249 rfl]
        have hg : xs.length ≥ 1 := by omega
        simp [evalBinOp, hg]
      have hCnt251 : evalExpr 251 [] env []
          (.quant .countQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
            (.binOp .ne (.index (.var "raw") (.var "i"))
              (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))))) =
          some (.u64 (adjDiffPrefix xs (xs.length - 1))) := by
        rw [eval_quant_count_eq 250 [] env [] "i" _ _ _ 0 (xs.length - 1) p
          rfl hSub250 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
          (by
            intro k hk; simp only [Nat.zero_add]
            let envI : CanonEnv := envBind env "i" (.u64 k)
            have hk0 : k < xs.length := by omega
            have hk1 : k + 1 < xs.length := by omega
            have h1 : evalExpr 249 [] envI [] (.index (.var "raw") (.var "i")) = some (.u64 (xs[k]'hk0).toNat) := by
              rw [eval_index_step 248 [] envI [] (.var "raw") (.var "i") vals k rfl rfl,
                  List.getElem?_eq_getElem (by simp [vals]; exact hk0)]; simp [vals, wordToCanonVal]
            have hadd : evalExpr 248 [] envI [] (.binOp .add (.var "i") (.u64Lit 1)) = some (.u64 (k + 1)) := by
              rw [eval_binOp_step 247 [] envI [] .add (.var "i") (.u64Lit 1) (.u64 k) (.u64 1) rfl rfl]
              have hrg : u64InRange (k + 1) = true := by unfold u64InRange; simp; omega
              simp [evalBinOp, hrg]
            have h2 : evalExpr 249 [] envI [] (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1))) =
                some (.u64 (xs[k + 1]'hk1).toNat) := by
              rw [eval_index_step 248 [] envI [] (.var "raw") _ vals (k + 1) rfl hadd,
                  List.getElem?_eq_getElem (by simp [vals]; exact hk1)]; simp [vals, wordToCanonVal]
            rw [eval_binOp_step 249 [] envI [] .ne _ _ _ _ h1 h2]
            simp only [evalBinOp, evalValEq, Option.map_some, p, List.getElem?_eq_getElem hk0,
              List.getElem?_eq_getElem hk1, word_toNat_beq_iff, bne])]
        simp [adjDiffPrefix, p]
      have hAdd252 : evalExpr 252 [] env []
          (.binOp .add (.u64Lit 1)
            (.quant .countQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "raw"]) (.u64Lit 1))
              (.binOp .ne (.index (.var "raw") (.var "i"))
                (.index (.var "raw") (.binOp .add (.var "i") (.u64Lit 1)))))) =
          some (.u64 (1 + adjDiffPrefix xs (xs.length - 1))) := by
        rw [eval_binOp_step 251 [] env [] .add (.u64Lit 1) _ (.u64 1) (.u64 (adjDiffPrefix xs (xs.length - 1))) rfl hCnt251]
        have hrg : u64InRange (1 + adjDiffPrefix xs (xs.length - 1)) = true := by unfold u64InRange; simp; omega
        simp [evalBinOp, hrg]
      rw [eval_binOp_step 252 [] env [] .ge (.var "result") _ (.u64 res) (.u64 (1 + adjDiffPrefix xs (xs.length - 1))) rfl hAdd252]
      have h1 : decide (res ≥ 1 + adjDiffPrefix xs (xs.length - 1)) = true := decide_eq_true hge
      simp [evalBinOp, h1]) (by
      have hLen252 : evalExpr 252 [] env [] (.call "len" [.var "raw"]) = some (.u64 xs.length) := by
        rw [eval_len_var 250 [] env [] "raw" vals rfl]; simp [vals]
      rw [eval_binOp_step 252 [] env [] .le (.var "result") _ (.u64 res) (.u64 xs.length) rfl hLen252]
      have h1 : decide (res ≤ xs.length) = true := decide_eq_true hle
      simp [evalBinOp, h1])]
    rfl
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hL hR]
  rfl

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp; simp at hp; subst hp; rfl
  · intro inp argVals entropyTape seedOpstTape hArgs _ _
    cases hArr : inp.arrays with
    | nil => simp [pureInputToArgs, hArr] at hArgs
    | cons xs arrRest =>
      cases arrRest with
      | cons _ _ =>
        rw [hArr] at hArgs
        cases hSc : inp.scalars <;> simp [pureInputToArgs] at hArgs
      | nil =>
        cases hSc : inp.scalars with
        | cons _ _ => simp [pureInputToArgs, hArr, hSc] at hArgs
        | nil =>
          have hBounds : xs.length ≤ 511 ∧ argVals = [.seq (xs.map wordToCanonVal)] := by
            simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and,
              Option.map_some] at hArgs
            split at hArgs
            · rename_i hle; simp only [decide_eq_true_eq] at hle
              exact ⟨hle, (Option.some.inj hArgs).symm⟩
            · cases hArgs
          rcases hBounds with ⟨hLen, rfl⟩
          have hInpEq : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
          subst hInpEq
          let s0 := initPureStateAtFrame standardFrame candidateWords
            { arrays := [xs], scalars := [] } entropyTape seedOpstTape
          have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
          have hpc0 : s0.pc = CODE_BASE := rfl
          have hcost0 : s0.cost = CostVec.zero := rfl
          have hmem0Eq : s0.mem = initMemWords IN_BASE xs := by
            simp [s0, initPureStateAtFrame, standardFrame]
          have hmem0 : ∀ i (hi : i < xs.length),
              readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi := by
            intro i hi; rw [hmem0Eq]; exact readDword_initMemWords IN_BASE xs i hi (by omega)
          by_cases hEmpty : xs.length = 0
          · -- Empty path: inst 0 (not taken), 1, 2, 3, 4
            have hxsNil : xs = [] := List.eq_nil_of_length_eq_zero hEmpty
            subst hxsNil
            obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_pc (by
              have hf : s0.code s0.pc = some (encode (.BNE .x11 .x0 20#13)) := by
                rw [hcode0, hpc0]; simpa using fetch_at 0 (.BNE .x11 .x0 20#13) rfl (by decide)
              have hx11 : s0.getReg .x11 = 0#64 := rfl
              have hst := step_BNE s0 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc0]; decide)
              rw [hx11, hpc0] at hst; simpa using hst)
            rw [hcode0] at hc1; rw [hcost0] at hco1
            obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_mem (by
              have hf : s1.code s1.pc = some (encode (.SD .x16 .x0 0#12)) := by
                rw [hc1, hp1]; exact fetch_at 1 (.SD .x16 .x0 0#12) rfl (by decide)
              have hx16 : s1.getReg .x16 = OUT_BASE := by rw [hr1]; rfl
              have hv : isValidAlignedAddr (s1.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
              have hst := step_SD s1 .x16 .x0 0#12 hf hv
              rw [hp1] at hst
              simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst)
            rw [hc1] at hc2; rw [hco1] at hco2
            obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_reg (by
              have hf : s2.code s2.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
                rw [hc2, hp2]; exact fetch_at 2 (.ADDI .x10 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s2 .x10 .x0 0#12 hf
              rw [hp2] at hst
              simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
                     show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc2] at hc3; rw [hco2] at hco3
            obtain ⟨s4, hs4, hp4, hc4, _, hco4, hr4⟩ := mk_step_reg (by
              have hf : s3.code s3.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                rw [hc3, hp3]; exact fetch_at 3 (.ADDI .x11 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s3 .x11 .x0 0#12 hf
              rw [hp3] at hst
              simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide,
                     show s3.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc3] at hc4; rw [hco3] at hco4
            obtain ⟨s5, hs5, hp5, _, _, hco5, hr5⟩ := mk_step_ret (by
              have hf : s4.code s4.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                rw [hc4, hp4]; exact fetch_at 4 (.JALR .x0 .x1 0#12) rfl (by decide)
              have hx1 : s4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1]; rfl
              have hst := step_JALR s4 .x0 .x1 0#12 hf (by rw [hx1]; decide)
              rw [hx1] at hst
              simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
            rw [hco4] at hco5
            refine ⟨5, s5, ?_, hp5, ?_, ?_⟩
            · rw [stepN_cons 4 s0 s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
                  stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5]; rfl
            · rw [hco5]; exact ⟨by decide, by decide, by decide, by decide⟩
            · have hx10 : s5.getReg .x10 = 0#64 := by rw [hr5, hr4]; simp [hr3]
              have hx11 : s5.getReg .x11 = 0#64 := by rw [hr5, hr4]; rfl
              refine ⟨rfl, rfl, rfl, [("raw", .seq [])], rfl, ?_⟩
              simp only [hx11, beq_self_eq_true, ↓reduceIte, hx10, wordToCanonVal]
              exact ⟨rfl, rfl⟩
          · -- Non-empty path: 1 ≤ xs.length ≤ 511
            have hpos : 1 ≤ xs.length := by omega
            -- Emit-last epilogue from idx 27 (PC = CODE_BASE + 108)
            have hepi : ∀ (s : MachineState) (rc : Nat),
                rc < 511 →
                s.code = loadWords CODE_BASE candidateWords →
                s.pc = CODE_BASE + 108#64 →
                s.getReg .x1 = HALT_ADDR →
                s.getReg .x16 = OUT_BASE →
                s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc) →
                s.getReg .x30 = BitVec.ofNat 64 rc →
                ∃ s', stepN 7 s = some s' ∧ s'.pc = HALT_ADDR ∧
                  s'.cost = s.cost + { alu := 3, mem := 3, branch := 1, mulDiv := 0 } ∧
                  s'.getReg .x10 = BitVec.ofNat 64 (rc + 1) ∧ s'.getReg .x11 = 0#64 := by
              intro s rc hrc hsc hpc hx1 hx16 hx29 hx30
              obtain ⟨s1, hs1, hp1, hc1, _, hco1, hr1⟩ := mk_step_mem (by
                have hf : s.code s.pc = some (encode (.SD .x29 .x7 0#12)) := by
                  rw [hsc, hpc]; exact fetch_at 27 (.SD .x29 .x7 0#12) rfl (by decide)
                have hv : isValidAlignedAddr (s.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
                  rw [hx29, add_zero_imm]; exact outBase_valid_dword (8 + 16 * rc) (by omega) (by omega)
                have hst := step_SD s .x29 .x7 0#12 hf hv
                rw [hpc] at hst
                simpa [show (CODE_BASE + 108#64) + 4#64 = CODE_BASE + 112#64 by decide] using hst)
              rw [hsc] at hc1
              obtain ⟨s2, hs2, hp2, hc2, _, hco2, hr2⟩ := mk_step_mem (by
                have hf : s1.code s1.pc = some (encode (.SD .x29 .x6 8#12)) := by
                  rw [hc1, hp1]; exact fetch_at 28 (.SD .x29 .x6 8#12) rfl (by decide)
                have hx29_1 : s1.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc) := by rw [hr1]; exact hx29
                have hv : isValidAlignedAddr (s1.getReg .x29 + BitVec.signExtend 64 8#12) 8 = true := by
                  rw [hx29_1, addr_add_imm OUT_BASE (8 + 16 * rc) 8 8#12 rfl (by omega)]
                  exact outBase_valid_dword (8 + 16 * rc + 8) (by omega) (by omega)
                have hst := step_SD s1 .x29 .x6 8#12 hf hv
                rw [hp1] at hst
                simpa [show (CODE_BASE + 112#64) + 4#64 = CODE_BASE + 116#64 by decide] using hst)
              rw [hc1] at hc2; rw [hco1] at hco2
              obtain ⟨s3, hs3, hp3, hc3, _, hco3, hr3⟩ := mk_step_reg (by
                have hf : s2.code s2.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
                  rw [hc2, hp2]; exact fetch_at 29 (.ADDI .x30 .x30 1#12) rfl (by decide)
                have hx30_2 : s2.getReg .x30 = BitVec.ofNat 64 rc := by rw [hr2, hr1]; exact hx30
                have hst := step_ADDI s2 .x30 .x30 1#12 hf
                rw [hp2, hx30_2, ofNat_add_1 rc (by omega)] at hst
                simpa [show (CODE_BASE + 116#64) + 4#64 = CODE_BASE + 120#64 by decide] using hst) (by decide)
              rw [hc2] at hc3; rw [hco2] at hco3
              obtain ⟨s4, hs4, hp4, hc4, _, hco4, hr4⟩ := mk_step_mem (by
                have hf : s3.code s3.pc = some (encode (.SD .x16 .x30 0#12)) := by
                  rw [hc3, hp3]; exact fetch_at 30 (.SD .x16 .x30 0#12) rfl (by decide)
                have hx16_3 : s3.getReg .x16 = OUT_BASE := by simp [hr3, hr2, hr1, hx16]
                have hv : isValidAlignedAddr (s3.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                  rw [hx16_3, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
                have hst := step_SD s3 .x16 .x30 0#12 hf hv
                rw [hp3] at hst
                simpa [show (CODE_BASE + 120#64) + 4#64 = CODE_BASE + 124#64 by decide] using hst)
              rw [hc3] at hc4; rw [hco3] at hco4
              obtain ⟨s5, hs5, hp5, hc5, _, hco5, hr5⟩ := mk_step_reg (by
                have hf : s4.code s4.pc = some (encode (.ADDI .x10 .x30 0#12)) := by
                  rw [hc4, hp4]; exact fetch_at 31 (.ADDI .x10 .x30 0#12) rfl (by decide)
                have hx30_4 : s4.getReg .x30 = BitVec.ofNat 64 (rc + 1) := by rw [hr4, hr3]; rfl
                have hst := step_ADDI s4 .x10 .x30 0#12 hf
                rw [hp4, hx30_4, add_zero_imm] at hst
                simpa [show (CODE_BASE + 124#64) + 4#64 = CODE_BASE + 128#64 by decide] using hst) (by decide)
              rw [hc4] at hc5; rw [hco4] at hco5
              obtain ⟨s6, hs6, hp6, hc6, _, hco6, hr6⟩ := mk_step_reg (by
                have hf : s5.code s5.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                  rw [hc5, hp5]; exact fetch_at 32 (.ADDI .x11 .x0 0#12) rfl (by decide)
                have hst := step_ADDI s5 .x11 .x0 0#12 hf
                rw [hp5] at hst
                simpa [show (CODE_BASE + 128#64) + 4#64 = CODE_BASE + 132#64 by decide,
                       show s5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
              rw [hc5] at hc6; rw [hco5] at hco6
              obtain ⟨s7, hs7, hp7, _, _, hco7, hr7⟩ := mk_step_ret (by
                have hf : s6.code s6.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                  rw [hc6, hp6]; exact fetch_at 33 (.JALR .x0 .x1 0#12) rfl (by decide)
                have hx1_6 : s6.getReg .x1 = HALT_ADDR := by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1]
                have hst := step_JALR s6 .x0 .x1 0#12 hf (by rw [hx1_6]; decide)
                rw [hx1_6] at hst
                simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
              rw [hco6] at hco7
              refine ⟨s7,
                by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                       stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                       stepN_cons 0 s6 s7 hs7]; rfl,
                hp7, by rw [hco7]; cases s.cost; rfl,
                by rw [hr7, hr6]; simp [hr5], by rw [hr7, hr6]; rfl⟩
            -- Non-empty prologue: idx 0 (taken -> 5), 5, 6, 7, 8, 9, 10, 11, 12, 13
            have hne0 : (BitVec.ofNat 64 xs.length != 0#64) = true := by
              simp only [bne_iff_ne]
              intro heq
              have hn := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
              have h0 : (0#64 : Word).toNat = 0 := rfl
              omega
            obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_pc (by
              have hf : s0.code s0.pc = some (encode (.BNE .x11 .x0 20#13)) := by
                rw [hcode0, hpc0]; simpa using fetch_at 0 (.BNE .x11 .x0 20#13) rfl (by decide)
              have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := rfl
              have hx0 : s0.getReg .x0 = 0#64 := rfl
              have hst := step_BNE s0 .x11 .x0 20#13 hf rfl (fun _ => by rw [hpc0]; decide)
              rw [hx11, hx0, hne0, hpc0] at hst
              simpa [show CODE_BASE + BitVec.signExtend 64 20#13 = CODE_BASE + 20#64 by decide] using hst)
            rw [hcode0] at hc1; rw [hcost0] at hco1
            obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
              have hf : s1.code s1.pc = some (encode (.SLLI .x5 .x11 3#6)) := by
                rw [hc1, hp1]; exact fetch_at 5 (.SLLI .x5 .x11 3#6) rfl (by decide)
              have hx11 : s1.getReg .x11 = BitVec.ofNat 64 xs.length := by rw [hr1]; rfl
              have hst := step_SLLI s1 .x5 .x11 3#6 hf
              have hsh : BitVec.ofNat 64 xs.length <<< (3#6).toNat = BitVec.ofNat 64 (8 * xs.length) := by
                apply BitVec.eq_of_toNat_eq
                have h3 : (3#6).toNat = 3 := rfl
                rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hp1, hx11, hsh] at hst
              simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
            rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
            obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
              have hf : s2.code s2.pc = some (encode (.ADD .x5 .x10 .x5)) := by
                rw [hc2, hp2]; exact fetch_at 6 (.ADD .x5 .x10 .x5) rfl (by decide)
              have hx10 : s2.getReg .x10 = IN_BASE := by simp [hr2, hr1]; rfl
              have hx5 : s2.getReg .x5 = BitVec.ofNat 64 (8 * xs.length) := by rw [hr2]; rfl
              have hst := step_ADD s2 .x5 .x10 .x5 hf
              rw [hp2, hx10, hx5] at hst
              simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst) (by decide)
            rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
            obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
              have hf : s3.code s3.pc = some (encode (.LD .x6 .x10 0#12)) := by
                rw [hc3, hp3]; exact fetch_at 7 (.LD .x6 .x10 0#12) rfl (by decide)
              have hx10 : s3.getReg .x10 = IN_BASE := by simp [hr3, hr2, hr1]; rfl
              have hv : isValidAlignedAddr (s3.getReg .x10 + BitVec.signExtend 64 0#12) 8 = true := by
                rw [hx10, add_zero_imm]; simpa using my_inBase_valid_dword 0 (by decide)
              have hst := step_LD s3 .x6 .x10 0#12 hf hv
              have hld : readDword s3.mem IN_BASE = xs[0]'hpos := by
                rw [hm3]; simpa using hmem0 0 hpos
              rw [hp3, hx10, add_zero_imm, hld] at hst
              simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst) (by decide)
            rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
            obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
              have hf : s4.code s4.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
                rw [hc4, hp4]; exact fetch_at 8 (.ADDI .x7 .x0 1#12) rfl (by decide)
              have hst := step_ADDI s4 .x7 .x0 1#12 hf
              rw [hp4] at hst
              simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide,
                     show s4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
            rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
            obtain ⟨s6, hs6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
              have hf : s5.code s5.pc = some (encode (.ADDI .x28 .x10 8#12)) := by
                rw [hc5, hp5]; exact fetch_at 9 (.ADDI .x28 .x10 8#12) rfl (by decide)
              have hx10 : s5.getReg .x10 = IN_BASE := by simp [hr5, hr4, hr3, hr2, hr1]; rfl
              have hst := step_ADDI s5 .x28 .x10 8#12 hf
              rw [hp5, hx10] at hst
              simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide,
                     show IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 8 by decide] using hst) (by decide)
            rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
            obtain ⟨s7, hs7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_reg (by
              have hf : s6.code s6.pc = some (encode (.ADDI .x29 .x16 8#12)) := by
                rw [hc6, hp6]; exact fetch_at 10 (.ADDI .x29 .x16 8#12) rfl (by decide)
              have hx16 : s6.getReg .x16 = OUT_BASE := by simp [hr6, hr5, hr4, hr3, hr2, hr1]; rfl
              have hst := step_ADDI s6 .x29 .x16 8#12 hf
              rw [hp6, hx16] at hst
              simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide,
                     show OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 8 by decide] using hst) (by decide)
            rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
            obtain ⟨s8, hs8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
              have hf : s7.code s7.pc = some (encode (.ADDI .x30 .x0 0#12)) := by
                rw [hc7, hp7]; exact fetch_at 11 (.ADDI .x30 .x0 0#12) rfl (by decide)
              have hst := step_ADDI s7 .x30 .x0 0#12 hf
              rw [hp7] at hst
              simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide,
                     show s7.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
            rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
            obtain ⟨s9, hs9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_reg (by
              have hf : s8.code s8.pc = some (encode (.ADDI .x31 .x0 255#12)) := by
                rw [hc8, hp8]; exact fetch_at 12 (.ADDI .x31 .x0 255#12) rfl (by decide)
              have hst := step_ADDI s8 .x31 .x0 255#12 hf
              rw [hp8] at hst
              simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide,
                     show s8.getReg .x0 + BitVec.signExtend 64 255#12 = 255#64 by simp] using hst) (by decide)
            rw [hc8] at hc9; rw [hm8] at hm9; rw [hco8] at hco9
            have hpro9 : stepN 9 s0 = some s9 := by
              rw [stepN_cons 8 s0 s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3,
                  stepN_cons 5 s3 s4 hs4, stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6,
                  stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9]; rfl
            have hc9eq : s9.cost = { alu := 7, mem := 1, branch := 1, mulDiv := 0 } := by
              rw [hco9]; rfl
            have hx1_9 : s9.getReg .x1 = HALT_ADDR := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl
            have hx5_9 : s9.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
              simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3]
            have hx6_9 : s9.getReg .x6 = xs[0]'hpos := by simp [hr9, hr8, hr7, hr6, hr5, hr4]
            have hx7_9 : s9.getReg .x7 = 1#64 := by simp [hr9, hr8, hr7, hr6, hr5]
            have hx16_9 : s9.getReg .x16 = OUT_BASE := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rfl
            have hx28_9 : s9.getReg .x28 = IN_BASE + BitVec.ofNat 64 8 := by simp [hr9, hr8, hr7, hr6]
            have hx29_9 : s9.getReg .x29 = OUT_BASE + BitVec.ofNat 64 8 := by simp [hr9, hr8, hr7]
            have hx30_9 : s9.getReg .x30 = 0#64 := by simp [hr9, hr8]
            have hx31_9 : s9.getReg .x31 = 255#64 := by rw [hr9]; rfl
            -- Inst 13: BGEU x28, x5, +56 (-> idx 27 if xs.length == 1)
            by_cases hOne : xs.length = 1
            · have hultF : BitVec.ult (s9.getReg .x28) (s9.getReg .x5) = false := by
                rw [hx28_9, hx5_9, hOne]; simp [BitVec.ult]
              obtain ⟨s10, hs10, hp10, hc10, _, hco10, hr10⟩ := mk_step_pc (by
                have hf : s9.code s9.pc = some (encode (.BGEU .x28 .x5 56#13)) := by
                  rw [hc9, hp9]; exact fetch_at 13 (.BGEU .x28 .x5 56#13) rfl (by decide)
                have hst := step_BGEU s9 .x28 .x5 56#13 hf rfl (fun _ => by rw [hp9]; decide)
                rw [hultF, hp9] at hst
                simpa [show (CODE_BASE + 52#64) + BitVec.signExtend 64 56#13 = CODE_BASE + 108#64 by decide] using hst)
              rw [hc9] at hc10; rw [hco9] at hco10
              obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ :=
                hepi s10 0 (by decide) hc10 hp10 (by rw [hr10]; exact hx1_9) (by rw [hr10]; exact hx16_9)
                  (by rw [hr10]; exact hx29_9) (by rw [hr10]; exact hx30_9)
              refine ⟨9 + 1 + 7, sF, ?_, hpF, ?_, ?_⟩
              · exact stepN_trans (stepN_trans hpro9 (by rw [stepN_cons 0 s9 s10 hs10]; rfl)) hsF
              · have hsz : pureInputSize [xs] = 1 := by simp [pureInputSize, hOne]
                rw [hsz, hcoF, hco10]
                exact ⟨by decide, by decide, by decide, by decide⟩
              · refine ⟨rfl, rfl, rfl, [("raw", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
                simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal]
                exact ⟨rfl, eval_ensure_rle_nonempty xs 1 hpos hLen
                  (by simp [hOne, adjDiffPrefix]) (by omega)⟩
            · -- xs.length ≥ 2: enter loop at idx 14 (PC = CODE_BASE + 56)
              have hultT : BitVec.ult (s9.getReg .x28) (s9.getReg .x5) = true := by
                rw [hx28_9, hx5_9]
                unfold BitVec.ult
                rw [inBase_add_toNat 8 (by decide), inBase_add_toNat (8 * xs.length) (by omega)]
                exact decide_eq_true (by omega)
              obtain ⟨s10, hs10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_pc (by
                have hf : s9.code s9.pc = some (encode (.BGEU .x28 .x5 56#13)) := by
                  rw [hc9, hp9]; exact fetch_at 13 (.BGEU .x28 .x5 56#13) rfl (by decide)
                have hst := step_BGEU s9 .x28 .x5 56#13 hf rfl (fun _ => by rw [hp9]; decide)
                rw [hultT, hp9] at hst
                simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide] using hst)
              rw [hc9] at hc10; rw [hm9] at hm10; rw [hco9] at hco10
              have hpro10 : stepN 10 s0 = some s10 :=
                stepN_trans hpro9 (by rw [stepN_cons 0 s9 s10 hs10]; rfl)
              -- Loop induction over remaining elements rem = xs.length - k (starting at k = 1)
              have hloop : ∀ (rem : Nat) (s : MachineState) (k rc cnt : Nat)
                  (hsum : k + rem = xs.length) (hk1 : 1 ≤ k) (hrem1 : 1 ≤ rem),
                  rc < k → adjDiffPrefix xs (k - 1) ≤ rc →
                  1 ≤ cnt → cnt ≤ 255 →
                  s.code = loadWords CODE_BASE candidateWords →
                  s.pc = CODE_BASE + 56#64 →
                  s.getReg .x1 = HALT_ADDR →
                  s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
                  s.getReg .x6 = xs[k - 1]'(by omega) →
                  s.getReg .x7 = BitVec.ofNat 64 cnt →
                  s.getReg .x16 = OUT_BASE →
                  s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
                  s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc) →
                  s.getReg .x30 = BitVec.ofNat 64 rc →
                  s.getReg .x31 = 255#64 →
                  (∀ i (hi : i < xs.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) →
                  ∃ steps s' rcF, stepN steps s = some s' ∧
                    rcF < xs.length ∧ adjDiffPrefix xs (xs.length - 1) ≤ rcF ∧
                    s'.pc = CODE_BASE + 108#64 ∧
                    s'.code = loadWords CODE_BASE candidateWords ∧
                    s'.getReg .x1 = HALT_ADDR ∧
                    s'.getReg .x16 = OUT_BASE ∧
                    s'.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rcF) ∧
                    s'.getReg .x30 = BitVec.ofNat 64 rcF ∧
                    s'.cost.le (s.cost + { alu := 5 * rem, mem := 3 * rem, branch := 4 * rem, mulDiv := 0 }) := by
                intro rem
                induction rem with
                | zero => intro _ _ _ _ _ _ h; omega
                | succ rem' ih =>
                  intro s k rc cnt hsum hk1 _ hrcK hdiff hcnt1 hcnt255
                    hsc hpc hx1 hx5 hx6 hx7 hx16 hx28 hx29 hx30 hx31 hmem
                  have hkLt : k < xs.length := by omega
                  -- Inst 14: LD x8, 0(x28)
                  obtain ⟨sA, hsA, hpA, hcA, hmA, hcoA, hrA⟩ := mk_step_reg (by
                    have hf : s.code s.pc = some (encode (.LD .x8 .x28 0#12)) := by
                      rw [hsc, hpc]; exact fetch_at 14 (.LD .x8 .x28 0#12) rfl (by decide)
                    have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
                      rw [hx28, add_zero_imm]; exact my_inBase_valid_dword k (by omega)
                    have hst := step_LD s .x8 .x28 0#12 hf hv
                    rw [hpc, hx28, add_zero_imm, hmem k hkLt] at hst
                    simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst) (by decide)
                  rw [hsc] at hcA
                  -- Flush helper from idx 19 (PC = CODE_BASE + 76) to idx 25 (PC = CODE_BASE + 100)
                  have hflush : ∀ (sFl : MachineState),
                      sFl.code = loadWords CODE_BASE candidateWords →
                      sFl.pc = CODE_BASE + 76#64 →
                      sFl.getReg .x1 = HALT_ADDR →
                      sFl.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
                      sFl.getReg .x6 = xs[k - 1]'(by omega) →
                      sFl.getReg .x7 = BitVec.ofNat 64 cnt →
                      sFl.getReg .x8 = xs[k]'hkLt →
                      sFl.getReg .x16 = OUT_BASE →
                      sFl.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) →
                      sFl.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc) →
                      sFl.getReg .x30 = BitVec.ofNat 64 rc →
                      sFl.getReg .x31 = 255#64 →
                      (∀ i (hi : i < xs.length), readDword sFl.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) →
                      ∃ sM, stepN 6 sFl = some sM ∧
                        sM.pc = CODE_BASE + 100#64 ∧
                        sM.code = loadWords CODE_BASE candidateWords ∧
                        sM.getReg .x1 = HALT_ADDR ∧
                        sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                        sM.getReg .x6 = xs[k]'hkLt ∧
                        sM.getReg .x7 = 1#64 ∧
                        sM.getReg .x16 = OUT_BASE ∧
                        sM.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                        sM.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * (rc + 1)) ∧
                        sM.getReg .x30 = BitVec.ofNat 64 (rc + 1) ∧
                        sM.getReg .x31 = 255#64 ∧
                        sM.cost = sFl.cost + { alu := 4, mem := 2, branch := 0, mulDiv := 0 } ∧
                        (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) := by
                    intro sFl hscF hpcF hx1F hx5F _ _ hx8F hx16F hx28F hx29F hx30F hx31F hmemF
                    obtain ⟨f1, hf1, hpf1, hcf1, hmf1, hcof1, hrf1⟩ := mk_step_mem (by
                      have hf : sFl.code sFl.pc = some (encode (.SD .x29 .x7 0#12)) := by
                        rw [hscF, hpcF]; exact fetch_at 19 (.SD .x29 .x7 0#12) rfl (by decide)
                      have hv : isValidAlignedAddr (sFl.getReg .x29 + BitVec.signExtend 64 0#12) 8 = true := by
                        rw [hx29F, add_zero_imm]; exact outBase_valid_dword (8 + 16 * rc) (by omega) (by omega)
                      have hst := step_SD sFl .x29 .x7 0#12 hf hv
                      rw [hpcF, hx29F, add_zero_imm] at hst
                      simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst)
                    rw [hscF] at hcf1
                    obtain ⟨f2, hf2, hpf2, hcf2, hmf2, hcof2, hrf2⟩ := mk_step_mem (by
                      have hf : f1.code f1.pc = some (encode (.SD .x29 .x6 8#12)) := by
                        rw [hcf1, hpf1]; exact fetch_at 20 (.SD .x29 .x6 8#12) rfl (by decide)
                      have hx29_1 : f1.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc) := by rw [hrf1]; exact hx29F
                      have hv : isValidAlignedAddr (f1.getReg .x29 + BitVec.signExtend 64 8#12) 8 = true := by
                        rw [hx29_1, addr_add_imm OUT_BASE (8 + 16 * rc) 8 8#12 rfl (by omega)]
                        exact outBase_valid_dword (8 + 16 * rc + 8) (by omega) (by omega)
                      have hst := step_SD f1 .x29 .x6 8#12 hf hv
                      rw [hpf1, hx29_1, addr_add_imm OUT_BASE (8 + 16 * rc) 8 8#12 rfl (by omega)] at hst
                      simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide] using hst)
                    rw [hcf1] at hcf2; rw [hcof1] at hcof2
                    obtain ⟨f3, hf3, hpf3, hcf3, hmf3, hcof3, hrf3⟩ := mk_step_reg (by
                      have hf : f2.code f2.pc = some (encode (.ADDI .x29 .x29 16#12)) := by
                        rw [hcf2, hpf2]; exact fetch_at 21 (.ADDI .x29 .x29 16#12) rfl (by decide)
                      have hx29_2 : f2.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc) := by rw [hrf2, hrf1]; exact hx29F
                      have hst := step_ADDI f2 .x29 .x29 16#12 hf
                      rw [hpf2, hx29_2, addr_add_imm OUT_BASE (8 + 16 * rc) 16 16#12 rfl (by omega)] at hst
                      have heq : 8 + 16 * rc + 16 = 8 + 16 * (rc + 1) := by omega
                      rw [heq] at hst
                      simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide] using hst) (by decide)
                    rw [hcf2] at hcf3; rw [hmf2] at hmf3; rw [hcof2] at hcof3
                    obtain ⟨f4, hf4, hpf4, hcf4, hmf4, hcof4, hrf4⟩ := mk_step_reg (by
                      have hf : f3.code f3.pc = some (encode (.ADDI .x30 .x30 1#12)) := by
                        rw [hcf3, hpf3]; exact fetch_at 22 (.ADDI .x30 .x30 1#12) rfl (by decide)
                      have hx30_3 : f3.getReg .x30 = BitVec.ofNat 64 rc := by simp [hrf3, hrf2, hrf1, hx30F]
                      have hst := step_ADDI f3 .x30 .x30 1#12 hf
                      rw [hpf3, hx30_3, ofNat_add_1 rc (by omega)] at hst
                      simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide] using hst) (by decide)
                    rw [hcf3] at hcf4; rw [hmf3] at hmf4; rw [hcof3] at hcof4
                    obtain ⟨f5, hf5, hpf5, hcf5, hmf5, hcof5, hrf5⟩ := mk_step_reg (by
                      have hf : f4.code f4.pc = some (encode (.ADDI .x6 .x8 0#12)) := by
                        rw [hcf4, hpf4]; exact fetch_at 23 (.ADDI .x6 .x8 0#12) rfl (by decide)
                      have hx8_4 : f4.getReg .x8 = xs[k]'hkLt := by simp [hrf4, hrf3, hrf2, hrf1, hx8F]
                      have hst := step_ADDI f4 .x6 .x8 0#12 hf
                      rw [hpf4, hx8_4, add_zero_imm] at hst
                      simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
                    rw [hcf4] at hcf5; rw [hmf4] at hmf5; rw [hcof4] at hcof5
                    obtain ⟨f6, hf6, hpf6, hcf6, hmf6, hcof6, hrf6⟩ := mk_step_reg (by
                      have hf : f5.code f5.pc = some (encode (.ADDI .x7 .x0 1#12)) := by
                        rw [hcf5, hpf5]; exact fetch_at 24 (.ADDI .x7 .x0 1#12) rfl (by decide)
                      have hst := step_ADDI f5 .x7 .x0 1#12 hf
                      rw [hpf5] at hst
                      simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide,
                             show f5.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
                    rw [hcf5] at hcf6; rw [hmf5] at hmf6; rw [hcof5] at hcof6
                    refine ⟨f6,
                      by rw [stepN_cons 5 sFl f1 hf1, stepN_cons 4 f1 f2 hf2, stepN_cons 3 f2 f3 hf3,
                             stepN_cons 2 f3 f4 hf4, stepN_cons 1 f4 f5 hf5, stepN_cons 0 f5 f6 hf6]; rfl,
                      hpf6, hcf6,
                      by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx1F],
                      by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx5F],
                      by rw [hrf6]; simp [hrf5], by rw [hrf6]; rfl,
                      by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx16F],
                      by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx28F],
                      by simp [hrf6, hrf5, hrf4, hrf3],
                      by simp [hrf6, hrf5, hrf4],
                      by simp [hrf6, hrf5, hrf4, hrf3, hrf2, hrf1, hx31F],
                      by rw [hcof6]; cases sFl.cost; rfl,
                      by
                        intro i hi
                        rw [hmf6, readDword_inBase_after_write_outBase _ i (by omega) (8 + 16 * rc + 8) (by omega),
                            hmf1, readDword_inBase_after_write_outBase _ i (by omega) (8 + 16 * rc) (by omega)]
                        exact hmemF i hi⟩
                  -- Join at idx 25 (PC = CODE_BASE + 100) across the 3 branches (diff, cnt==255, merge)
                  have hnextDiff : adjDiffPrefix xs k =
                      adjDiffPrefix xs (k - 1) + if xs[k - 1]'(by omega) != xs[k]'hkLt then 1 else 0 := by
                    have heq : k - 1 + 1 = k := by omega
                    have h := adjDiffPrefix_succ xs (k - 1) (by omega)
                    simpa [heq] using h
                  have hjoin : ∃ stM sM rc' cnt',
                      stepN stM s = some sM ∧
                      rc' < k + 1 ∧ adjDiffPrefix xs k ≤ rc' ∧ 1 ≤ cnt' ∧ cnt' ≤ 255 ∧
                      sM.pc = CODE_BASE + 100#64 ∧
                      sM.code = loadWords CODE_BASE candidateWords ∧
                      sM.getReg .x1 = HALT_ADDR ∧
                      sM.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                      sM.getReg .x6 = xs[k]'hkLt ∧
                      sM.getReg .x7 = BitVec.ofNat 64 cnt' ∧
                      sM.getReg .x16 = OUT_BASE ∧
                      sM.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                      sM.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * rc') ∧
                      sM.getReg .x30 = BitVec.ofNat 64 rc' ∧
                      sM.getReg .x31 = 255#64 ∧
                      sM.cost.le (s.cost + { alu := 4, mem := 3, branch := 3, mulDiv := 0 }) ∧
                      (∀ i (hi : i < xs.length), readDword sM.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = xs[i]'hi) := by
                    by_cases hEqVal : xs[k]'hkLt = xs[k - 1]'(by omega)
                    · -- Inst 15: BNE x8, x6, +16 NOT taken
                      have hneF : (sA.getReg .x8 != sA.getReg .x6) = false := by
                        rw [hrA .x8, hrA .x6]; simp [hx6, hEqVal]
                      obtain ⟨sB, hsB, hpB, hcB, hmB, hcoB, hrB⟩ := mk_step_pc (by
                        have hf : sA.code sA.pc = some (encode (.BNE .x8 .x6 16#13)) := by
                          rw [hcA, hpA]; exact fetch_at 15 (.BNE .x8 .x6 16#13) rfl (by decide)
                        have hst := step_BNE sA .x8 .x6 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                        rw [hneF, hpA] at hst
                        simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
                      rw [hcA] at hcB; rw [hmA] at hmB; rw [hcoA] at hcoB
                      by_cases hFull : cnt = 255
                      · -- Inst 16: BEQ x7, x31, +12 TAKEN -> idx 19 (flush)
                        have heqT : (sB.getReg .x7 == sB.getReg .x31) = true := by
                          rw [hrB .x7, hrB .x31, hrA .x7, hrA .x31]; simp [hx7, hx31, hFull]
                        obtain ⟨sC, hsC, hpC, hcC, hmC, hcoC, hrC⟩ := mk_step_pc (by
                          have hf : sB.code sB.pc = some (encode (.BEQ .x7 .x31 12#13)) := by
                            rw [hcB, hpB]; exact fetch_at 16 (.BEQ .x7 .x31 12#13) rfl (by decide)
                          have hst := step_BEQ sB .x7 .x31 12#13 hf rfl (fun _ => by rw [hpB]; decide)
                          rw [heqT, hpB] at hst
                          simpa [show (CODE_BASE + 64#64) + BitVec.signExtend 64 12#13 = CODE_BASE + 76#64 by decide] using hst)
                        rw [hcB] at hcC; rw [hmB] at hmC; rw [hcoB] at hcoC
                        obtain ⟨sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M, hcoM, hmemM⟩ :=
                          hflush sC hcC hpC (by simp [hrC, hrB, hrA, hx1]) (by simp [hrC, hrB, hrA, hx5])
                            (by simp [hrC, hrB, hrA, hx6]) (by simp [hrC, hrB, hrA, hx7])
                            (by simp [hrC, hrB, hrA]) (by simp [hrC, hrB, hrA, hx16])
                            (by simp [hrC, hrB, hrA, hx28]) (by simp [hrC, hrB, hrA, hx29])
                            (by simp [hrC, hrB, hrA, hx30]) (by simp [hrC, hrB, hrA, hx31])
                            (by rw [hmC]; exact hmem)
                        refine ⟨3 + 6, sM, rc + 1, 1,
                          stepN_trans (by rw [stepN_cons 2 s sA hsA, stepN_cons 1 sA sB hsB, stepN_cons 0 sB sC hsC]; rfl) hsM,
                          by omega, by rw [hnextDiff, hEqVal]; simp; omega, by omega, by omega,
                          hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M,
                          by rw [hcoM, hcoC]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, hmemM⟩
                      · -- Inst 16: BEQ NOT taken -> merge (idx 17, 18 -> idx 25)
                        have heqF : (sB.getReg .x7 == sB.getReg .x31) = false := by
                          rw [hrB .x7, hrB .x31, hrA .x7, hrA .x31]; simp only [reduceCtorEq, ↓reduceIte, hx7, hx31]
                          simp only [beq_eq_false_iff_ne]
                          intro heq
                          have hn := congrArg BitVec.toNat heq
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
                          have h255 : (255#64 : Word).toNat = 255 := rfl
                          omega
                        obtain ⟨sC, hsC, hpC, hcC, hmC, hcoC, hrC⟩ := mk_step_pc (by
                          have hf : sB.code sB.pc = some (encode (.BEQ .x7 .x31 12#13)) := by
                            rw [hcB, hpB]; exact fetch_at 16 (.BEQ .x7 .x31 12#13) rfl (by decide)
                          have hst := step_BEQ sB .x7 .x31 12#13 hf rfl (fun _ => by rw [hpB]; decide)
                          rw [heqF, hpB] at hst
                          simpa [show (CODE_BASE + 64#64) + 4#64 = CODE_BASE + 68#64 by decide] using hst)
                        rw [hcB] at hcC; rw [hmB] at hmC; rw [hcoB] at hcoC
                        obtain ⟨sD, hsD, hpD, hcD, hmD, hcoD, hrD⟩ := mk_step_reg (by
                          have hf : sC.code sC.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
                            rw [hcC, hpC]; exact fetch_at 17 (.ADDI .x7 .x7 1#12) rfl (by decide)
                          have hx7C : sC.getReg .x7 = BitVec.ofNat 64 cnt := by simp [hrC, hrB, hrA, hx7]
                          have hst := step_ADDI sC .x7 .x7 1#12 hf
                          rw [hpC, hx7C, ofNat_add_1 cnt (by omega)] at hst
                          simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide] using hst) (by decide)
                        rw [hcC] at hcD; rw [hmC] at hmD; rw [hcoC] at hcoD
                        obtain ⟨sE, hsE, hpE, hcE, hmE, hcoE, hrE⟩ := mk_step_pc (by
                          have hf : sD.code sD.pc = some (encode (.JAL .x0 28#21)) := by
                            rw [hcD, hpD]; exact fetch_at 18 (.JAL .x0 28#21) rfl (by decide)
                          have hst := step_JAL sD .x0 28#21 hf rfl (by rw [hpD]; decide)
                          simp only [MachineState.setReg_x0] at hst
                          rw [hpD] at hst
                          simpa [show (CODE_BASE + 72#64) + BitVec.signExtend 64 28#21 = CODE_BASE + 100#64 by decide] using hst)
                        rw [hcD] at hcE; rw [hmD] at hmE; rw [hcoD] at hcoE
                        refine ⟨5, sE, rc, cnt + 1,
                          by rw [stepN_cons 4 s sA hsA, stepN_cons 3 sA sB hsB, stepN_cons 2 sB sC hsC,
                                 stepN_cons 1 sC sD hsD, stepN_cons 0 sD sE hsE]; rfl,
                          by omega, by rw [hnextDiff, hEqVal]; simp; omega, by omega, by omega,
                          hpE, hcE, by simp [hrE, hrD, hrC, hrB, hrA, hx1],
                          by simp [hrE, hrD, hrC, hrB, hrA, hx5],
                          by simp [hrE, hrD, hrC, hrB, hrA, hx6, hEqVal],
                          by rw [hrE, hrD]; rfl,
                          by simp [hrE, hrD, hrC, hrB, hrA, hx16],
                          by simp [hrE, hrD, hrC, hrB, hrA, hx28],
                          by simp [hrE, hrD, hrC, hrB, hrA, hx29],
                          by simp [hrE, hrD, hrC, hrB, hrA, hx30],
                          by simp [hrE, hrD, hrC, hrB, hrA, hx31],
                          by rw [hcoE]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                          by rw [hmE]; exact hmem⟩
                    · -- Inst 15: BNE x8, x6, +16 TAKEN -> idx 19 (flush)
                      have hneT : (sA.getReg .x8 != sA.getReg .x6) = true := by
                        rw [hrA .x8, hrA .x6]; simp [hx6, hEqVal]
                      obtain ⟨sB, hsB, hpB, hcB, hmB, hcoB, hrB⟩ := mk_step_pc (by
                        have hf : sA.code sA.pc = some (encode (.BNE .x8 .x6 16#13)) := by
                          rw [hcA, hpA]; exact fetch_at 15 (.BNE .x8 .x6 16#13) rfl (by decide)
                        have hst := step_BNE sA .x8 .x6 16#13 hf rfl (fun _ => by rw [hpA]; decide)
                        rw [hneT, hpA] at hst
                        simpa [show (CODE_BASE + 60#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 76#64 by decide] using hst)
                      rw [hcA] at hcB; rw [hmA] at hmB; rw [hcoA] at hcoB
                      obtain ⟨sM, hsM, hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M, hcoM, hmemM⟩ :=
                        hflush sB hcB hpB (by simp [hrB, hrA, hx1]) (by simp [hrB, hrA, hx5])
                          (by simp [hrB, hrA, hx6]) (by simp [hrB, hrA, hx7])
                          (by simp [hrB, hrA]) (by simp [hrB, hrA, hx16])
                          (by simp [hrB, hrA, hx28]) (by simp [hrB, hrA, hx29])
                          (by simp [hrB, hrA, hx30]) (by simp [hrB, hrA, hx31])
                          (by rw [hmB]; exact hmem)
                      refine ⟨2 + 6, sM, rc + 1, 1,
                        stepN_trans (by rw [stepN_cons 1 s sA hsA, stepN_cons 0 sA sB hsB]; rfl) hsM,
                        by omega, by rw [hnextDiff]; split <;> omega, by omega, by omega,
                        hpM, hcM, hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M,
                        by rw [hcoM, hcoB]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, hmemM⟩
                  obtain ⟨stM, sM, rc', cnt', hsM, hrc', hdiff', hcnt1', hcnt255', hpM, hcM,
                    hx1M, hx5M, hx6M, hx7M, hx16M, hx28M, hx29M, hx30M, hx31M, hcoM, hmemM⟩ := hjoin
                  -- Inst 25: ADDI x28, x28, 8
                  obtain ⟨sN, hsN, hpN, hcN, hmN, hcoN, hrN⟩ := mk_step_reg (by
                    have hf : sM.code sM.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
                      rw [hcM, hpM]; exact fetch_at 25 (.ADDI .x28 .x28 8#12) rfl (by decide)
                    have hst := step_ADDI sM .x28 .x28 8#12 hf
                    rw [hpM, hx28M, addr_add_imm IN_BASE (8 * k) 8 8#12 rfl (by omega)] at hst
                    have heq : 8 * k + 8 = 8 * (k + 1) := by omega
                    rw [heq] at hst
                    simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide] using hst) (by decide)
                  rw [hcM] at hcN
                  -- Inst 26: BLTU x28, x5, -48 (-> idx 14)
                  cases rem' with
                  | zero =>
                    have hEqLen : k + 1 = xs.length := by omega
                    have hultN : BitVec.ult (sN.getReg .x28) (sN.getReg .x5) = false := by
                      rw [hrN .x28, hrN .x5]; simp [hx5M, hEqLen, BitVec.ult]
                    obtain ⟨sP, hsP, hpP, hcP, _, hcoP, hrP⟩ := mk_step_pc (by
                      have hf : sN.code sN.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48)))) := by
                        rw [hcN, hpN]; exact fetch_at 26 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
                      have hst := step_BLTU sN .x28 .x5 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpN]; decide)
                      rw [hultN, hpN] at hst
                      simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
                    rw [hcN] at hcP; rw [hcoN] at hcoP
                    refine ⟨stM + 2, sP, rc',
                      stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl),
                      by omega, by (have heq : xs.length - 1 = k := by omega); rw [heq]; exact hdiff',
                      hpP, hcP, by simp [hrP, hrN, hx1M], by simp [hrP, hrN, hx16M],
                      by simp [hrP, hrN, hx29M], by simp [hrP, hrN, hx30M], ?_⟩
                    rw [hcoP]
                    have h1 := hcoM.1; have h2 := hcoM.2.1; have h3 := hcoM.2.2.1; have h4 := hcoM.2.2.2
                    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 ⊢ <;> omega
                  | succ rem'' =>
                    have hultN : BitVec.ult (sN.getReg .x28) (sN.getReg .x5) = true := by
                      rw [hrN .x28, hrN .x5]; simp only [↓reduceIte, reduceCtorEq, hx5M]
                      unfold BitVec.ult
                      rw [inBase_add_toNat (8 * (k + 1)) (by omega), inBase_add_toNat (8 * xs.length) (by omega)]
                      exact decide_eq_true (by omega)
                    obtain ⟨sP, hsP, hpP, hcP, hmP, hcoP, hrP⟩ := mk_step_pc (by
                      have hf : sN.code sN.pc = some (encode (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48)))) := by
                        rw [hcN, hpN]; exact fetch_at 26 (.BLTU .x28 .x5 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
                      have hst := step_BLTU sN .x28 .x5 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpN]; decide)
                      rw [hultN, hpN] at hst
                      simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 48)) = CODE_BASE + 56#64 by decide] using hst)
                    rw [hcN] at hcP; rw [hmN] at hmP; rw [hcoN] at hcoP
                    obtain ⟨stR, sR, rcF, hsR, hrcF, hdiffF, hpR, hcR, hx1R, hx16R, hx29R, hx30R, hcoR⟩ :=
                      ih sP (k + 1) rc' cnt' (by omega) (by omega) (by omega) hrc' hdiff' hcnt1' hcnt255'
                        hcP hpP (by simp [hrP, hrN, hx1M]) (by simp [hrP, hrN, hx5M])
                        (by simp [hrP, hrN, hx6M]) (by simp [hrP, hrN, hx7M])
                        (by simp [hrP, hrN, hx16M]) (by simp [hrP, hrN])
                        (by simp [hrP, hrN, hx29M]) (by simp [hrP, hrN, hx30M])
                        (by simp [hrP, hrN, hx31M]) (by rw [hmP]; exact hmemM)
                    refine ⟨stM + 2 + stR, sR, rcF,
                      stepN_trans (stepN_trans hsM (by rw [stepN_cons 1 sM sN hsN, stepN_cons 0 sN sP hsP]; rfl)) hsR,
                      hrcF, hdiffF, hpR, hcR, hx1R, hx16R, hx29R, hx30R, ?_⟩
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · have := hcoR.1; rw [hcoP] at this; have := hcoM.1; simp at *; omega
                    · have := hcoR.2.1; rw [hcoP] at this; have := hcoM.2.1; simp at *; omega
                    · have := hcoR.2.2.1; rw [hcoP] at this; have := hcoM.2.2.1; simp at *; omega
                    · have := hcoR.2.2.2; rw [hcoP] at this; have := hcoM.2.2.2; simp at *; omega
              obtain ⟨stL, sL, rcF, hsL, hrcF, hdiffF, hpL, hcL, hx1L, hx16L, hx29L, hx30L, hcoL⟩ :=
                hloop (xs.length - 1) s10 1 0 1 (by omega) (by omega) (by omega) (by omega)
                  (by simp [adjDiffPrefix]) (by omega) (by omega)
                  hc10 hp10 (by rw [hr10]; exact hx1_9) (by rw [hr10]; exact hx5_9)
                  (by rw [hr10]; exact hx6_9) (by rw [hr10]; exact hx7_9)
                  (by rw [hr10]; exact hx16_9) (by rw [hr10]; exact hx28_9)
                  (by rw [hr10]; exact hx29_9) (by rw [hr10]; exact hx30_9)
                  (by rw [hr10]; exact hx31_9) (by rw [hm10]; exact hmem0)
              obtain ⟨sF, hsF, hpF, hcoF, hx10F, hx11F⟩ :=
                hepi sL rcF (by omega) hcL hpL hx1L hx16L hx29L hx30L
              refine ⟨10 + stL + 7, sF, stepN_trans (stepN_trans hpro10 hsL) hsF, hpF, ?_, ?_⟩
              · have hsz : pureInputSize [xs] = xs.length := rfl
                rw [hsz]
                have hc10eq : s10.cost = { alu := 7, mem := 1, branch := 2, mulDiv := 0 } := by
                  rw [hco10]; rfl
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hcoF]; have := hcoL.1; rw [hc10eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
                · rw [hcoF]; have := hcoL.2.1; rw [hc10eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
                · rw [hcoF]; have := hcoL.2.2.1; rw [hc10eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
                · rw [hcoF]; have := hcoL.2.2.2; rw [hc10eq] at this
                  simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at this ⊢; omega
              · have hrcLt : rcF + 1 < 2 ^ 64 := by omega
                refine ⟨rfl, rfl, rfl, [("raw", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
                simp only [hx11F, beq_self_eq_true, ↓reduceIte, hx10F, wordToCanonVal, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hrcLt]
                exact ⟨rfl, eval_ensure_rle_nonempty xs (rcF + 1) hpos hLen (by omega) (by omega)⟩

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 0 511 := by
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
          ⟨[], ("rle_exact_511", [.seq []]), [], .u64 0, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("raw", .seq [])], rfl, rfl⟩,
            ⟨rfl, [("raw", .seq [])], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("raw", .seq [])], rfl, rfl, rfl⟩⟩,
          ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

end RleExact511Proof
