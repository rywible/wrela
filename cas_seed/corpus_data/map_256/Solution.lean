import WrelaCore.Core.Canonical

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "map_256", params := [{ name := "keys", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 0 256) }, { name := "vals", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 0 256) }, { name := "op", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "key", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "val", ty := WrelaCore.Core.Canonical.CanonType.u64 }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "vals")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "op") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.boolLit true) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "keys") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "keys") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.var "i") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))))))), accept := (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "op") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.existsQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "keys") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.var "key"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.or (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 256)) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.existsQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "keys") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.var "key"))))), ensure := (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "op") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.existsQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "keys") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.var "key")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "vals") (WrelaCore.Core.Canonical.CanonExpr.var "i"))))) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.existsQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "keys") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.var "key"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")])) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "keys")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

def candidateWords : List (BitVec 32) :=
  [0x00359293#32, 0x00550333#32, 0x00000393#32, 0x00050e13#32, 0x00b3fe63#32, 0x000e3e83#32, 0x0eee8463#32, 0x01d76863#32, 0x00138393#32, 0x008e0e13#32, 0xfeb3e6e3#32, 0x00069c63#32, 0x00000513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32, 0x10000f13#32, 0x0be5f263#32, 0x00158413#32, 0x00083023#32, 0x00883423#32, 0x01080493#32, 0x00341f13#32, 0x01e48fb3#32, 0x00000e13#32, 0x027e7863#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63023#32, 0x01e30633#32, 0x00063e83#32, 0x01ef8633#32, 0x01d63023#32, 0x001e0e13#32, 0xfc7e6ce3#32, 0x00339f13#32, 0x01e48633#32, 0x00e63023#32, 0x01ef8633#32, 0x00f63023#32, 0x00038e13#32, 0x02be7863#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63423#32, 0x01e30633#32, 0x00063e83#32, 0x01ef8633#32, 0x01d63423#32, 0x001e0e13#32, 0xfcbe6ce3#32, 0x00040513#32, 0x00000593#32, 0x00008067#32, 0x10000513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32, 0x02069263#32, 0x00339f13#32, 0x01e30633#32, 0x00063e83#32, 0x00083023#32, 0x01d83423#32, 0x000e8513#32, 0x00000593#32, 0x00008067#32, 0x00083023#32, 0x00b83423#32, 0x01080493#32, 0x00548fb3#32, 0x00000e13#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63023#32, 0x01e30633#32, 0x00063e83#32, 0x007e1463#32, 0x00078e93#32, 0x01ef8633#32, 0x01d63023#32, 0x001e0e13#32, 0xfcbe68e3#32, 0x00058513#32, 0x00000593#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound :=
  { alu := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, mem := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, branch := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
  candidateWords = [0x00359293#32, 0x00550333#32, 0x00000393#32, 0x00050e13#32, 0x00b3fe63#32, 0x000e3e83#32, 0x0eee8463#32, 0x01d76863#32, 0x00138393#32, 0x008e0e13#32, 0xfeb3e6e3#32, 0x00069c63#32, 0x00000513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32, 0x10000f13#32, 0x0be5f263#32, 0x00158413#32, 0x00083023#32, 0x00883423#32, 0x01080493#32, 0x00341f13#32, 0x01e48fb3#32, 0x00000e13#32, 0x027e7863#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63023#32, 0x01e30633#32, 0x00063e83#32, 0x01ef8633#32, 0x01d63023#32, 0x001e0e13#32, 0xfc7e6ce3#32, 0x00339f13#32, 0x01e48633#32, 0x00e63023#32, 0x01ef8633#32, 0x00f63023#32, 0x00038e13#32, 0x02be7863#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63423#32, 0x01e30633#32, 0x00063e83#32, 0x01ef8633#32, 0x01d63423#32, 0x001e0e13#32, 0xfcbe6ce3#32, 0x00040513#32, 0x00000593#32, 0x00008067#32, 0x10000513#32, 0x00100593#32, 0x00b83023#32, 0x00a83423#32, 0x00008067#32, 0x02069263#32, 0x00339f13#32, 0x01e30633#32, 0x00063e83#32, 0x00083023#32, 0x01d83423#32, 0x000e8513#32, 0x00000593#32, 0x00008067#32, 0x00083023#32, 0x00b83423#32, 0x01080493#32, 0x00548fb3#32, 0x00000e13#32, 0x003e1f13#32, 0x01e50633#32, 0x00063e83#32, 0x01e48633#32, 0x01d63023#32, 0x01e30633#32, 0x00063e83#32, 0x007e1463#32, 0x00078e93#32, 0x01ef8633#32, 0x01d63023#32, 0x001e0e13#32, 0xfcbe68e3#32, 0x00058513#32, 0x00000593#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }, mem := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }, branch := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

section Map256Proof

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical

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

private theorem readDword_inBase_after_write_outBase (m : Word → BitVec 8) (i outOff : Nat) (v : Word)
    (hi : i < 1024) (hout : outOff < 0xB000) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 outOff) v) (IN_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) := by
  have hbyte : ∀ k : Nat, k < 8 →
      writeDword m (OUT_BASE + BitVec.ofNat 64 outOff) v ((IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k) =
        m ((IN_BASE + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 k) := by
    intro k hk
    apply writeDword_byte_ne
    intro r hr heq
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
  unfold readDword
  have b0 := hbyte 0 (by decide); simp at b0
  have b1 := hbyte 1 (by decide); have b2 := hbyte 2 (by decide); have b3 := hbyte 3 (by decide)
  have b4 := hbyte 4 (by decide); have b5 := hbyte 5 (by decide); have b6 := hbyte 6 (by decide); have b7 := hbyte 7 (by decide)
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem addr_add_ofNat (base : Word) (a b : Nat) (h : a + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem addr_add_imm (base : Word) (off d : Nat) (imm : BitVec 12)
    (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 d) (h : off + d < 2 ^ 64) :
    (base + BitVec.ofNat 64 off) + BitVec.signExtend 64 imm = base + BitVec.ofNat 64 (off + d) := by
  rw [himm]; exact addr_add_ofNat base off d h

private theorem ofNat_add_1 (k : Nat) (h : k + 1 < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  have h1 : BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem shl3_ofNat (k : Nat) (h : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< (3#6).toNat = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  have h3 : (3#6).toNat = 3 := rfl
  rw [h3, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem strictlySorted_lt (ks : List Word)
    (hSort : ∀ i (hi : i + 1 < ks.length), (ks[i]'(by omega)).toNat < (ks[i + 1]'hi).toNat) :
    ∀ i j (hi : i < ks.length) (hj : j < ks.length), i < j → (ks[i]'hi).toNat < (ks[j]'hj).toNat := by
  intro i j hi hj hlt
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases heq : i = j'
    · subst heq; exact hSort i hj
    · have h1 := ih (by omega) (by omega)
      have h2 := hSort j' hj
      omega

-- 1-step evaluator helpers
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
    evalExpr (f + 1) o c n (.ifE cond t e) = if b then evalExpr f o c n t else evalExpr f o c n e := by
  show (match evalExpr f o c n cond with
        | some (.bool true) => evalExpr f o c n t
        | some (.bool false) => evalExpr f o c n e
        | _ => none) = _
  rw [hc]; cases b <;> rfl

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

private theorem foldlM_forall_iff (f : Nat) (o c n : CanonEnv) (vnm : String) (body : CanonExpr)
    (p : Nat → Bool) :
    ∀ (idxs : List Nat),
      (∀ i ∈ idxs, evalExpr f o (envBind c vnm (.u64 i)) n body = some (.bool (p i))) →
      ∀ (acc : Bool),
        idxs.foldlM (fun (a : Bool) i =>
          if !a then some false
          else
            match evalExpr f o (envBind c vnm (.u64 i)) n body with
            | some (.bool b) => some b
            | _ => none) acc = some (acc && idxs.all p) := by
  intro idxs
  induction idxs with
  | nil => intro _ acc; simp
  | cons x tl ih =>
    intro hbody acc
    simp only [List.foldlM_cons, List.all_cons]
    cases acc
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]
      have hrest := ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) false
      simpa using hrest
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [hbody x (List.mem_cons_self ..)]
      exact ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) (p x)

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
  rw [foldlM_forall_iff f o c n vnm body p _ (by
    intro i hi; rw [List.mem_map] at hi; rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; exact hbody k hk) true]
  simp

private theorem foldlM_exists_iff (f : Nat) (o c n : CanonEnv) (vnm : String) (body : CanonExpr)
    (p : Nat → Bool) :
    ∀ (idxs : List Nat),
      (∀ i ∈ idxs, evalExpr f o (envBind c vnm (.u64 i)) n body = some (.bool (p i))) →
      ∀ (acc : Bool),
        idxs.foldlM (fun (a : Bool) i =>
          if a then some true
          else
            match evalExpr f o (envBind c vnm (.u64 i)) n body with
            | some (.bool b) => some b
            | _ => none) acc = some (acc || idxs.any p) := by
  intro idxs
  induction idxs with
  | nil => intro _ acc; simp
  | cons x tl ih =>
    intro hbody acc
    simp only [List.foldlM_cons, List.any_cons]
    cases acc
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [hbody x (List.mem_cons_self ..)]
      exact ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) (p x)
    · simp only [↓reduceIte, Bool.true_or]
      have hrest := ih (fun i hi => hbody i (List.mem_cons_of_mem x hi)) true
      simpa using hrest

private theorem eval_quant_exists_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (loN hiN : Nat) (p : Nat → Bool)
    (hlo : evalExpr f o c n loE = some (.u64 loN))
    (hhi : evalExpr f o c n hiE = some (.u64 hiN))
    (hloLe : loN ≤ hiN) (hcap : hiN - loN ≤ CANON_MAX_LIST_LEN)
    (hbody : ∀ k < hiN - loN, evalExpr f o (envBind c vnm (.u64 (loN + k))) n body = some (.bool (p (loN + k)))) :
    evalExpr (f + 1) o c n (.quant .existsQ vnm loE hiE body) =
      some (.bool (((List.range (hiN - loN)).map (fun k => loN + k)).any p)) := by
  show (match evalExpr f o c n loE, evalExpr f o c n hiE with
        | some (.u64 l), some (.u64 h) =>
          if h < l || h - l > CANON_MAX_LIST_LEN then none
          else
            let idxs := (List.range (h - l)).map (fun k => l + k)
            (idxs.foldlM (fun (acc : Bool) i =>
              if acc then some true
              else
                match evalExpr f o (envBind c vnm (.u64 i)) n body with
                | some (.bool b) => some b
                | _ => none) false).map CanonVal.bool
        | _, _ => none) = _
  rw [hlo, hhi]
  dsimp only
  have hcond : (hiN < loN || hiN - loN > CANON_MAX_LIST_LEN) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [foldlM_exists_iff f o c n vnm body p _ (by
    intro i hi; rw [List.mem_map] at hi; rcases hi with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk; exact hbody k hk) false]
  simp

private def mkMapEnv (ks vs : List Word) (opW keyW valW : Word) : CanonEnv :=
  [("keys", .seq (ks.map wordToCanonVal)), ("vals", .seq (vs.map wordToCanonVal)),
   ("op", wordToCanonVal opW), ("key", wordToCanonVal keyW), ("val", wordToCanonVal valW)]

private theorem eval_exists_key (f : Nat) (ks : List Word) (env : CanonEnv) (keyW : Word)
    (hLen : ks.length ≤ 256)
    (hKs : envLookup env "keys" = some (.seq (ks.map wordToCanonVal)))
    (hKey : envLookup env "key" = some (.u64 keyW.toNat)) :
    evalExpr (f + 4) [] env []
      (.quant .existsQ "i" (.u64Lit 0) (.call "len" [.var "keys"])
        (.binOp .eq (.index (.var "keys") (.var "i")) (.var "key"))) =
      some (.bool (((List.range ks.length).map (fun k => 0 + k)).any
        (fun i => match ks[i]? with | some w => w.toNat == keyW.toNat | none => false))) := by
  let p : Nat → Bool := fun i => match ks[i]? with | some w => w.toNat == keyW.toNat | none => false
  have hLenE : evalExpr (f + 3) [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
    rw [eval_len_var (f + 1) [] env [] "keys" (ks.map wordToCanonVal) hKs]; simp
  exact eval_quant_exists_eq (f + 3) [] env [] "i" _ _ _ 0 ks.length p
    rfl hLenE (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
    (by
      intro k hk; simp only [Nat.zero_add]
      let envI : CanonEnv := envBind env "i" (.u64 k)
      have hKsI : envLookup envI "keys" = some (.seq (ks.map wordToCanonVal)) := by simp [envI, envBind, envLookup, hKs]
      have hKeyI : envLookup envI "key" = some (.u64 keyW.toNat) := by simp [envI, envBind, envLookup, hKey]
      have hidx : evalExpr (f + 2) [] envI [] (.index (.var "keys") (.var "i")) = some (.u64 (ks[k]'hk).toNat) := by
        rw [eval_index_step (f + 1) [] envI [] (.var "keys") (.var "i") (ks.map wordToCanonVal) k hKsI rfl,
            List.getElem?_eq_getElem (by simp; exact hk)]
        simp [wordToCanonVal]
      rw [eval_binOp_step (f + 2) [] envI [] .eq _ (.var "key") _ (.u64 keyW.toNat) hidx hKeyI]
      simp [evalBinOp, evalValEq, p, List.getElem?_eq_getElem hk])

private theorem any_key_iff (ks : List Word) (keyW : Word) :
    (((List.range ks.length).map (fun k => 0 + k)).any
      (fun i => match ks[i]? with | some w => w.toNat == keyW.toNat | none => false)) = true ↔
    ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW := by
  simp only [List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨idx, ⟨k, hk, rfl⟩, hmatch⟩
    simp only [Nat.zero_add, List.getElem?_eq_getElem hk, beq_iff_eq] at hmatch
    exact ⟨k, hk, BitVec.eq_of_toNat_eq hmatch⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, ⟨i, hi, by omega⟩, by simp [List.getElem?_eq_getElem hi, heq]⟩

private theorem extract_dom_map (ks vs : List Word) (opW keyW valW : Word)
    (hLenK : ks.length ≤ 256)
    (hDom : evalProp [] (mkMapEnv ks vs opW keyW valW) []
      (match canonicalBehavior with | .pure p => p.dom | _ => .boolLit false)) :
    ks.length = vs.length ∧ opW.toNat ≤ 1 ∧
    (∀ i (hi : i + 1 < ks.length), (ks[i]'(by omega)).toNat < (ks[i + 1]'hi).toNat) := by
  unfold evalProp at hDom
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel] at hDom
  dsimp only [canonicalBehavior] at hDom
  let env := mkMapEnv ks vs opW keyW valW
  have hKs : envLookup env "keys" = some (.seq (ks.map wordToCanonVal)) := rfl
  have hVs : envLookup env "vals" = some (.seq (vs.map wordToCanonVal)) := rfl
  have hOp : envLookup env "op" = some (.u64 opW.toNat) := rfl
  have hLK254 : evalExpr 254 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
    rw [eval_len_var 252 [] env [] "keys" _ hKs]; simp
  have hLV254 : evalExpr 254 [] env [] (.call "len" [.var "vals"]) = some (.u64 vs.length) := by
    rw [eval_len_var 252 [] env [] "vals" _ hVs]; simp
  have hEq : evalExpr 255 [] env [] (.binOp .eq (.call "len" [.var "keys"]) (.call "len" [.var "vals"])) =
      some (.bool (ks.length == vs.length)) := by
    rw [eval_binOp_step 254 [] env [] .eq _ _ _ _ hLK254 hLV254]; rfl
  have hOpLe : evalExpr 254 [] env [] (.binOp .le (.var "op") (.u64Lit 1)) =
      some (.bool (decide (opW.toNat ≤ 1))) := by
    rw [eval_binOp_step 253 [] env [] .le (.var "op") (.u64Lit 1) _ (.u64 1) hOp rfl]; rfl
  have hLK252 : evalExpr 252 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
    rw [eval_len_var 250 [] env [] "keys" _ hKs]; simp
  have hLe1 : evalExpr 253 [] env [] (.binOp .le (.call "len" [.var "keys"]) (.u64Lit 1)) =
      some (.bool (decide (ks.length ≤ 1))) := by
    rw [eval_binOp_step 252 [] env [] .le _ (.u64Lit 1) _ (.u64 1) hLK252 rfl]; rfl
  let pS : Nat → Bool := fun i =>
    match ks[i]?, ks[i + 1]? with | some a, some b => decide (a.toNat < b.toNat) | _, _ => false
  have hSortE : evalExpr 254 [] env []
      (.ifE (.binOp .le (.call "len" [.var "keys"]) (.u64Lit 1)) (.boolLit true)
        (.quant .forallQ "i" (.u64Lit 0) (.binOp .sub (.call "len" [.var "keys"]) (.u64Lit 1))
          (.binOp .lt (.index (.var "keys") (.var "i"))
            (.index (.var "keys") (.binOp .add (.var "i") (.u64Lit 1)))))) =
      some (.bool (if ks.length ≤ 1 then true else ((List.range (ks.length - 1)).map (fun k => 0 + k)).all pS)) := by
    rw [eval_ifE_step 253 [] env [] _ _ _ (decide (ks.length ≤ 1)) hLe1]
    by_cases h1 : ks.length ≤ 1
    · simp [h1]; rfl
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hLK251 : evalExpr 251 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
        rw [eval_len_var 249 [] env [] "keys" _ hKs]; simp
      have hSub : evalExpr 252 [] env [] (.binOp .sub (.call "len" [.var "keys"]) (.u64Lit 1)) =
          some (.u64 (ks.length - 1)) := by
        rw [eval_binOp_step 251 [] env [] .sub _ (.u64Lit 1) _ (.u64 1) hLK251 rfl]
        have hg : ks.length ≥ 1 := by omega
        simp [evalBinOp, hg]
      exact eval_quant_forall_eq 252 [] env [] "i" _ _ _ 0 (ks.length - 1) pS
        rfl hSub (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
        (by
          intro k hk; simp only [Nat.zero_add]
          let envI : CanonEnv := envBind env "i" (.u64 k)
          have hk0 : k < ks.length := by omega
          have hk1 : k + 1 < ks.length := by omega
          have h1e : evalExpr 251 [] envI [] (.index (.var "keys") (.var "i")) = some (.u64 (ks[k]'hk0).toNat) := by
            rw [eval_index_step 250 [] envI [] (.var "keys") (.var "i") _ k rfl rfl,
                List.getElem?_eq_getElem (by simp; exact hk0)]; simp [wordToCanonVal]
          have hadd : evalExpr 250 [] envI [] (.binOp .add (.var "i") (.u64Lit 1)) = some (.u64 (k + 1)) := by
            rw [eval_binOp_step 249 [] envI [] .add (.var "i") (.u64Lit 1) (.u64 k) (.u64 1) rfl rfl]
            have hrg : u64InRange (k + 1) = true := by unfold u64InRange; simp; omega
            simp [evalBinOp, hrg]
          have h2e : evalExpr 251 [] envI [] (.index (.var "keys") (.binOp .add (.var "i") (.u64Lit 1))) =
              some (.u64 (ks[k + 1]'hk1).toNat) := by
            rw [eval_index_step 250 [] envI [] (.var "keys") _ _ (k + 1) rfl hadd,
                List.getElem?_eq_getElem (by simp; exact hk1)]; simp [wordToCanonVal]
          rw [eval_binOp_step 251 [] envI [] .lt _ _ _ _ h1e h2e]
          simp [evalBinOp, pS, List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hk1])
  have hR : evalExpr 255 [] env [] (.binOp .and _ _) = _ :=
    eval_binOp_step 254 [] env [] .and _ _ _ _ hOpLe hSortE
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hEq hR] at hDom
  simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hDom
  refine ⟨hDom.1, hDom.2.1, ?_⟩
  intro i hi
  have hgt : ¬ (ks.length ≤ 1) := by omega
  have hall := hDom.2.2
  simp only [hgt, ↓reduceIte, List.all_eq_true] at hall
  have hmem : i ∈ (List.range (ks.length - 1)).map (fun k => 0 + k) :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), by omega⟩
  have hp := hall i hmem
  simp [pS, List.getElem?_eq_getElem (show i < ks.length by omega), List.getElem?_eq_getElem hi] at hp
  exact hp

private theorem eval_accept_map_iff (ks vs : List Word) (opW keyW valW : Word) (hLenK : ks.length ≤ 256) :
    evalProp [] (mkMapEnv ks vs opW keyW valW) []
      (match canonicalBehavior with | .pure p => p.accept | _ => .boolLit false) ↔
    (if opW.toNat = 0 then (∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW)
     else (ks.length < 256 ∨ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW)) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  dsimp only [canonicalBehavior]
  let env := mkMapEnv ks vs opW keyW valW
  have hCond : evalExpr 255 [] env [] (.binOp .eq (.var "op") (.u64Lit 0)) =
      some (.bool (opW.toNat == 0)) := by
    rw [eval_binOp_step 254 [] env [] .eq (.var "op") (.u64Lit 0) (.u64 opW.toNat) (.u64 0) rfl rfl]; rfl
  rw [eval_ifE_step 255 [] env [] _ _ _ (opW.toNat == 0) hCond]
  by_cases hop0 : opW.toNat = 0
  · simp only [hop0, beq_self_eq_true, ↓reduceIte]
    rw [eval_exists_key 251 ks env keyW hLenK rfl rfl]
    simp only [Option.some.injEq, CanonVal.bool.injEq]
    exact any_key_iff ks keyW
  · have hbf : (opW.toNat == 0) = false := beq_false_of_ne hop0
    simp only [hop0, hbf, Bool.false_eq_true, ↓reduceIte]
    have hLK : evalExpr 253 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
      rw [eval_len_var 251 [] env [] "keys" _ rfl]; simp
    have hLt : evalExpr 254 [] env [] (.binOp .lt (.call "len" [.var "keys"]) (.u64Lit 256)) =
        some (.bool (decide (ks.length < 256))) := by
      rw [eval_binOp_step 253 [] env [] .lt _ (.u64Lit 256) _ (.u64 256) hLK rfl]; rfl
    have hEx := eval_exists_key 250 ks env keyW hLenK rfl rfl
    rw [eval_binOp_step 254 [] env [] .or _ _ _ _ hLt hEx]
    simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.or_eq_true, decide_eq_true_eq]
    rw [any_key_iff ks keyW]

private theorem eval_ensure_map_lookup (ks vs : List Word) (keyW valW : Word) (pos : Nat)
    (hLenK : ks.length ≤ 256) (hEqLen : ks.length = vs.length)
    (hpos : pos < ks.length) (hHit : ks[pos]'hpos = keyW) :
    evalProp [] (envBind (mkMapEnv ks vs 0#64 keyW valW) "result" (wordToCanonVal (vs[pos]'(by omega)))) []
      (match canonicalBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  dsimp only [canonicalBehavior]
  let env := envBind (mkMapEnv ks vs 0#64 keyW valW) "result" (wordToCanonVal (vs[pos]'(by omega)))
  have hCond : evalExpr 255 [] env [] (.binOp .eq (.var "op") (.u64Lit 0)) = some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .eq (.var "op") (.u64Lit 0) (.u64 0) (.u64 0) rfl rfl]; rfl
  rw [eval_ifE_step 255 [] env [] _ _ _ true hCond]
  simp only [↓reduceIte]
  let p : Nat → Bool := fun i =>
    match ks[i]?, vs[i]? with
    | some k, some v => (k.toNat == keyW.toNat) && ((vs[pos]'(by omega)).toNat == v.toNat)
    | _, _ => false
  have hLenE : evalExpr 254 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
    rw [eval_len_var 252 [] env [] "keys" _ rfl]; simp
  rw [eval_quant_exists_eq 254 [] env [] "i" _ _ _ 0 ks.length p
    rfl hLenE (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
    (by
      intro k hk; simp only [Nat.zero_add]
      let envI := envBind env "i" (.u64 k)
      have hkV : k < vs.length := by omega
      have hK : evalExpr 252 [] envI [] (.index (.var "keys") (.var "i")) = some (.u64 (ks[k]'hk).toNat) := by
        rw [eval_index_step 251 [] envI [] (.var "keys") (.var "i") _ k rfl rfl,
            List.getElem?_eq_getElem (by simp; exact hk)]; simp [wordToCanonVal]
      have hV : evalExpr 252 [] envI [] (.index (.var "vals") (.var "i")) = some (.u64 (vs[k]'hkV).toNat) := by
        rw [eval_index_step 251 [] envI [] (.var "vals") (.var "i") _ k rfl rfl,
            List.getElem?_eq_getElem (by simp; exact hkV)]; simp [wordToCanonVal]
      have h1 : evalExpr 253 [] envI [] (.binOp .eq (.index (.var "keys") (.var "i")) (.var "key")) =
          some (.bool ((ks[k]'hk).toNat == keyW.toNat)) := by
        rw [eval_binOp_step 252 [] envI [] .eq _ (.var "key") _ (.u64 keyW.toNat) hK rfl]; rfl
      have h2 : evalExpr 253 [] envI [] (.binOp .eq (.var "result") (.index (.var "vals") (.var "i"))) =
          some (.bool ((vs[pos]'(by omega)).toNat == (vs[k]'hkV).toNat)) := by
        rw [eval_binOp_step 252 [] envI [] .eq (.var "result") _ (.u64 (vs[pos]'(by omega)).toNat) _ rfl hV]; rfl
      rw [eval_binOp_step 253 [] envI [] .and _ _ _ _ h1 h2]
      simp [evalBinOp, p, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkV])]
  simp only [Option.some.injEq, CanonVal.bool.injEq, List.any_eq_true, List.mem_map, List.mem_range]
  exact ⟨pos, ⟨pos, hpos, by omega⟩, by simp [p, List.getElem?_eq_getElem hpos, List.getElem?_eq_getElem (show pos < vs.length by omega), hHit]⟩

private theorem eval_ensure_map_insert (ks vs : List Word) (opW keyW valW : Word) (res : Nat)
    (hLenK : ks.length ≤ 256) (hopNe0 : opW.toNat ≠ 0)
    (hRes : (∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW) ∧ res = ks.length ∨
            (¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW) ∧ res = ks.length + 1) :
    evalProp [] (envBind (mkMapEnv ks vs opW keyW valW) "result" (.u64 res)) []
      (match canonicalBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  unfold evalProp
  have hfuel : CANON_EVAL_FUEL = 255 + 1 := rfl
  rw [hfuel]
  dsimp only [canonicalBehavior]
  let env := envBind (mkMapEnv ks vs opW keyW valW) "result" (.u64 res)
  have hCond : evalExpr 255 [] env [] (.binOp .eq (.var "op") (.u64Lit 0)) = some (.bool false) := by
    rw [eval_binOp_step 254 [] env [] .eq (.var "op") (.u64Lit 0) (.u64 opW.toNat) (.u64 0) rfl rfl]
    have hbf : (opW.toNat == 0) = false := beq_false_of_ne hopNe0
    simp [evalBinOp, evalValEq, hbf]
  rw [eval_ifE_step 255 [] env [] _ _ _ false hCond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hEx := eval_exists_key 250 ks env keyW hLenK rfl rfl
  rw [eval_ifE_step 254 [] env [] _ _ _ _ hEx]
  rcases hRes with ⟨hHas, rfl⟩ | ⟨hNo, rfl⟩
  · have hT : (((List.range ks.length).map (fun k => 0 + k)).any
        (fun i => match ks[i]? with | some w => w.toNat == keyW.toNat | none => false)) = true :=
      (any_key_iff ks keyW).mpr hHas
    simp only [hT, ↓reduceIte]
    have hLK : evalExpr 253 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
      rw [eval_len_var 251 [] env [] "keys" _ rfl]; simp
    rw [eval_binOp_step 253 [] env [] .eq (.var "result") _ (.u64 ks.length) (.u64 ks.length) rfl hLK]
    simp [evalBinOp, evalValEq]
  · have hF : (((List.range ks.length).map (fun k => 0 + k)).any
        (fun i => match ks[i]? with | some w => w.toNat == keyW.toNat | none => false)) = false := by
      cases hb : ((List.range ks.length).map (fun k => 0 + k)).any
          (fun i => match ks[i]? with | some w => w.toNat == keyW.toNat | none => false) with
      | false => rfl
      | true => exact absurd ((any_key_iff ks keyW).mp hb) hNo
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    have hLK : evalExpr 252 [] env [] (.call "len" [.var "keys"]) = some (.u64 ks.length) := by
      rw [eval_len_var 250 [] env [] "keys" _ rfl]; simp
    have hAdd : evalExpr 253 [] env [] (.binOp .add (.call "len" [.var "keys"]) (.u64Lit 1)) =
        some (.u64 (ks.length + 1)) := by
      rw [eval_binOp_step 252 [] env [] .add _ (.u64Lit 1) (.u64 ks.length) (.u64 1) hLK rfl]
      have hrg : u64InRange (ks.length + 1) = true := by unfold u64InRange; simp; omega
      simp [evalBinOp, hrg]
    rw [eval_binOp_step 253 [] env [] .eq (.var "result") _ (.u64 (ks.length + 1)) (.u64 (ks.length + 1)) rfl hAdd]
    simp [evalBinOp, evalValEq]

-- Unified copy-loop helper for pref_loop (baseIdx=27, sdImm=0, limReg=x7) and suff_loop (baseIdx=45, sdImm=8, limReg=x11)
private theorem costVec_ext (a b : CostVec)
    (h1 : a.alu = b.alu) (h2 : a.mem = b.mem) (h3 : a.branch = b.branch) (h4 : a.mulDiv = b.mulDiv) :
    a = b := by cases a; cases b; simp_all

private theorem cost_add_alu (a b : CostVec) : (a + b).alu = a.alu + b.alu := rfl
private theorem cost_add_mem (a b : CostVec) : (a + b).mem = a.mem + b.mem := rfl
private theorem cost_add_branch (a b : CostVec) : (a + b).branch = a.branch + b.branch := rfl
private theorem cost_add_mulDiv (a b : CostVec) : (a + b).mulDiv = a.mulDiv + b.mulDiv := rfl

private theorem copy_loop_run (ks vs : List Word) (hEqLen : ks.length = vs.length) (hLenK : ks.length ≤ 256)
    (baseIdx : Nat) (sdImm : BitVec 12) (sdOff : Nat) (limReg : Reg) (lim : Nat)
    (hCase : (baseIdx = 27 ∧ sdImm = 0#12 ∧ sdOff = 0 ∧ limReg = .x7) ∨
             (baseIdx = 45 ∧ sdImm = 8#12 ∧ sdOff = 8 ∧ limReg = .x11))
    (hLimLe : lim ≤ ks.length) (outValsOff : Nat) (hOutOff : outValsOff = 16 + 8 * (ks.length + 1)) :
    ∀ (rem : Nat) (s : MachineState) (j : Nat),
      j + rem = lim → 1 ≤ rem →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * baseIdx) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) →
      s.getReg .x8 = BitVec.ofNat 64 (ks.length + 1) →
      s.getReg .x9 = OUT_BASE + BitVec.ofNat 64 16 →
      s.getReg .x10 = IN_BASE →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x31 = OUT_BASE + BitVec.ofNat 64 outValsOff →
      s.getReg limReg = BitVec.ofNat 64 lim →
      (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) →
      (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) →
      ∃ s', stepN (11 * rem) s = some s' ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 11)) ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.cost = s.cost + { alu := 6 * rem, mem := 4 * rem, branch := rem, mulDiv := 0 } ∧
        (∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s'.getReg r = s.getReg r) ∧
        (∀ i (hi : i < ks.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) ∧
        (∀ i (hi : i < ks.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) := by
  have hf :
      candidateWords[baseIdx]? = some (encode (.SLLI .x30 .x28 3#6)) ∧
      candidateWords[baseIdx + 1]? = some (encode (.ADD .x12 .x10 .x30)) ∧
      candidateWords[baseIdx + 2]? = some (encode (.LD .x29 .x12 0#12)) ∧
      candidateWords[baseIdx + 3]? = some (encode (.ADD .x12 .x9 .x30)) ∧
      candidateWords[baseIdx + 4]? = some (encode (.SD .x12 .x29 sdImm)) ∧
      candidateWords[baseIdx + 5]? = some (encode (.ADD .x12 .x6 .x30)) ∧
      candidateWords[baseIdx + 6]? = some (encode (.LD .x29 .x12 0#12)) ∧
      candidateWords[baseIdx + 7]? = some (encode (.ADD .x12 .x31 .x30)) ∧
      candidateWords[baseIdx + 8]? = some (encode (.SD .x12 .x29 sdImm)) ∧
      candidateWords[baseIdx + 9]? = some (encode (.ADDI .x28 .x28 1#12)) ∧
      candidateWords[baseIdx + 10]? = some (encode (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40)))) ∧
      BitVec.signExtend 64 sdImm = BitVec.ofNat 64 sdOff ∧
      (∀ d : Nat, d < 11 → (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + d))) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + (d + 1)))) ∧
      (CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 10))) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 40)) = CODE_BASE + BitVec.ofNat 64 (4 * baseIdx) ∧
      isAlignedPC (CODE_BASE + BitVec.ofNat 64 (4 * baseIdx)) = true ∧
      limReg ≠ .x12 ∧ limReg ≠ .x28 ∧ limReg ≠ .x29 ∧ limReg ≠ .x30 ∧ 4 * (baseIdx + 11) < 2 ^ 64 := by
    rcases hCase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by omega⟩
    all_goals (intro d hd; match d, hd with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
      | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide | 9, _ => decide | 10, _ => decide)
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hsdE, hpcS, hback, hal0, hl12, hl28, hl29, hl30, hbLt⟩ := hf
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem' ih =>
    intro s j hsum _ hcode hpc hx1 hx6 hx8 hx9 hx10 hx16 hx28 hx31 hlim hmemK hmemV
    have hjLt : j < ks.length := by omega
    have hpc0' : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * (baseIdx + 0)) := hpc
    obtain ⟨t1, ht1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
      have hf' : s.code s.pc = some (encode (.SLLI .x30 .x28 3#6)) := by
        rw [hcode, hpc]; exact fetch_at baseIdx (.SLLI .x30 .x28 3#6) hf0 (by omega)
      have hst := step_SLLI s .x30 .x28 3#6 hf'
      rw [hpc0', hpcS 0 (by decide), hx28, shl3_ofNat j (by omega)] at hst; exact hst) (by decide)
    rw [hcode] at hc1
    obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
      have hf' : t1.code t1.pc = some (encode (.ADD .x12 .x10 .x30)) := by
        rw [hc1, hp1]; exact fetch_at (baseIdx + 1) (.ADD .x12 .x10 .x30) hf1 (by omega)
      have hst := step_ADD t1 .x12 .x10 .x30 hf'
      rw [hp1, hpcS 1 (by decide), hr1 .x10, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx10] at hst; exact hst) (by decide)
    rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
    obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
      have hf' : t2.code t2.pc = some (encode (.LD .x29 .x12 0#12)) := by
        rw [hc2, hp2]; exact fetch_at (baseIdx + 2) (.LD .x29 .x12 0#12) hf2 (by omega)
      have hx12_2 : t2.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * j) := by rw [hr2 .x12]; rfl
      have hv : isValidAlignedAddr (t2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx12_2, add_zero_imm]; exact my_inBase_valid_dword j (by omega)
      have hst := step_LD t2 .x29 .x12 0#12 hf' hv
      rw [hp2, hpcS 2 (by decide), hx12_2, add_zero_imm, hm2, hmemK j hjLt] at hst; exact hst) (by decide)
    rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
    obtain ⟨t4, ht4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
      have hf' : t3.code t3.pc = some (encode (.ADD .x12 .x9 .x30)) := by
        rw [hc3, hp3]; exact fetch_at (baseIdx + 3) (.ADD .x12 .x9 .x30) hf3 (by omega)
      have hst := step_ADD t3 .x12 .x9 .x30 hf'
      rw [hp3, hpcS 3 (by decide), hr3 .x9, hr3 .x30, hr2 .x9, hr2 .x30, hr1 .x9, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx9, addr_add_ofNat OUT_BASE 16 (8 * j) (by omega)] at hst; exact hst) (by decide)
    rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
    obtain ⟨t5, ht5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_mem (by
      have hf' : t4.code t4.pc = some (encode (.SD .x12 .x29 sdImm)) := by
        rw [hc4, hp4]; exact fetch_at (baseIdx + 4) (.SD .x12 .x29 sdImm) hf4 (by omega)
      have had : t4.getReg .x12 + BitVec.signExtend 64 sdImm = OUT_BASE + BitVec.ofNat 64 (16 + 8 * j + sdOff) := by
        rw [hr4 .x12]; simp only [↓reduceIte]
        exact addr_add_imm OUT_BASE (16 + 8 * j) sdOff sdImm hsdE (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hv : isValidAlignedAddr (t4.getReg .x12 + BitVec.signExtend 64 sdImm) 8 = true := by
        rw [had]; exact outBase_valid_dword (16 + 8 * j + sdOff)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hst := step_SD t4 .x12 .x29 sdImm hf' hv
      rw [hp4, hpcS 4 (by decide), had] at hst; exact hst)
    rw [hc4] at hc5; rw [hco4] at hco5
    have hmem5K : ∀ i (hi : i < ks.length), readDword t5.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
      intro i hi; rw [hm5, readDword_inBase_after_write_outBase _ i (16 + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm4]; exact hmemK i hi
    have hmem5V : ∀ i (hi : i < ks.length), readDword t5.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
      intro i hi; rw [hm5, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm4]; exact hmemV i hi
    obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_reg (by
      have hf' : t5.code t5.pc = some (encode (.ADD .x12 .x6 .x30)) := by
        rw [hc5, hp5]; exact fetch_at (baseIdx + 5) (.ADD .x12 .x6 .x30) hf5 (by omega)
      have hst := step_ADD t5 .x12 .x6 .x30 hf'
      rw [hp5, hpcS 5 (by decide), hr5 .x6, hr5 .x30, hr4 .x6, hr4 .x30, hr3 .x6, hr3 .x30, hr2 .x6, hr2 .x30, hr1 .x6, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx6, addr_add_ofNat IN_BASE (8 * ks.length) (8 * j) (by omega),
        show 8 * ks.length + 8 * j = 8 * (ks.length + j) by omega] at hst; exact hst) (by decide)
    rw [hc5] at hc6; rw [hco5] at hco6
    obtain ⟨t7, ht7, hp7, hc7, hm7, hco7, hr7⟩ := mk_step_reg (by
      have hf' : t6.code t6.pc = some (encode (.LD .x29 .x12 0#12)) := by
        rw [hc6, hp6]; exact fetch_at (baseIdx + 6) (.LD .x29 .x12 0#12) hf6 (by omega)
      have hx12_6 : t6.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * (ks.length + j)) := by rw [hr6 .x12]; rfl
      have hv : isValidAlignedAddr (t6.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [hx12_6, add_zero_imm]; exact my_inBase_valid_dword (ks.length + j) (by omega)
      have hst := step_LD t6 .x29 .x12 0#12 hf' hv
      rw [hp6, hpcS 6 (by decide), hx12_6, add_zero_imm, hm6, hmem5V j hjLt] at hst; exact hst) (by decide)
    rw [hc6] at hc7; rw [hm6] at hm7; rw [hco6] at hco7
    obtain ⟨t8, ht8, hp8, hc8, hm8, hco8, hr8⟩ := mk_step_reg (by
      have hf' : t7.code t7.pc = some (encode (.ADD .x12 .x31 .x30)) := by
        rw [hc7, hp7]; exact fetch_at (baseIdx + 7) (.ADD .x12 .x31 .x30) hf7 (by omega)
      have hst := step_ADD t7 .x12 .x31 .x30 hf'
      rw [hp7, hpcS 7 (by decide), hr7 .x31, hr7 .x30, hr6 .x31, hr6 .x30, hr5 .x31, hr5 .x30, hr4 .x31, hr4 .x30,
          hr3 .x31, hr3 .x30, hr2 .x31, hr2 .x30, hr1 .x31, hr1 .x30] at hst
      simp only [reduceCtorEq, ↓reduceIte, hx31, addr_add_ofNat OUT_BASE outValsOff (8 * j) (by omega)] at hst; exact hst) (by decide)
    rw [hc7] at hc8; rw [hm7] at hm8; rw [hco7] at hco8
    obtain ⟨t9, ht9, hp9, hc9, hm9, hco9, hr9⟩ := mk_step_mem (by
      have hf' : t8.code t8.pc = some (encode (.SD .x12 .x29 sdImm)) := by
        rw [hc8, hp8]; exact fetch_at (baseIdx + 8) (.SD .x12 .x29 sdImm) hf8 (by omega)
      have had : t8.getReg .x12 + BitVec.signExtend 64 sdImm = OUT_BASE + BitVec.ofNat 64 (outValsOff + 8 * j + sdOff) := by
        rw [hr8 .x12]; simp only [↓reduceIte]
        exact addr_add_imm OUT_BASE (outValsOff + 8 * j) sdOff sdImm hsdE (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hv : isValidAlignedAddr (t8.getReg .x12 + BitVec.signExtend 64 sdImm) 8 = true := by
        rw [had]; exact outBase_valid_dword (outValsOff + 8 * j + sdOff)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
          (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega)
      have hst := step_SD t8 .x12 .x29 sdImm hf' hv
      rw [hp8, hpcS 8 (by decide), had] at hst; exact hst)
    rw [hc8] at hc9; rw [hco8] at hco9
    have hmem9K : ∀ i (hi : i < ks.length), readDword t9.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
      intro i hi; rw [hm9, readDword_inBase_after_write_outBase _ i (outValsOff + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm8]; exact hmem5K i hi
    have hmem9V : ∀ i (hi : i < ks.length), readDword t9.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
      intro i hi; rw [hm9, readDword_inBase_after_write_outBase _ (ks.length + i) (outValsOff + 8 * j + sdOff) _ (by omega) (by rcases hCase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega), hm8]; exact hmem5V i hi
    obtain ⟨t10, ht10, hp10, hc10, hm10, hco10, hr10⟩ := mk_step_reg (by
      have hf' : t9.code t9.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
        rw [hc9, hp9]; exact fetch_at (baseIdx + 9) (.ADDI .x28 .x28 1#12) hf9 (by omega)
      have hx28_9 : t9.getReg .x28 = BitVec.ofNat 64 j := by
        simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx28]
      have hst := step_ADDI t9 .x28 .x28 1#12 hf'
      rw [hp9, hpcS 9 (by decide), hx28_9, ofNat_add_1 j (by omega)] at hst; exact hst) (by decide)
    rw [hc9] at hc10; rw [hco9] at hco10
    have hst10 : stepN 10 s = some t10 := by
      rw [stepN_cons 9 s t1 ht1, stepN_cons 8 t1 t2 ht2, stepN_cons 7 t2 t3 ht3, stepN_cons 6 t3 t4 ht4,
          stepN_cons 5 t4 t5 ht5, stepN_cons 4 t5 t6 ht6, stepN_cons 3 t6 t7 ht7, stepN_cons 2 t7 t8 ht8,
          stepN_cons 1 t8 t9 ht9, stepN_cons 0 t9 t10 ht10]; rfl
    have hreg10 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t10.getReg r = s.getReg r := by
      intro r h12 h28 h29 h30
      rw [hr10 r, hr9 r, hr8 r, hr7 r, hr6 r, hr5 r, hr4 r, hr3 r, hr2 r, hr1 r]
      simp [h12, h28, h29, h30]
    have hult10 : BitVec.ult (t10.getReg .x28) (t10.getReg limReg) = decide (j + 1 < lim) := by
      rw [hr10 .x28, hreg10 limReg hl12 hl28 hl29 hl30, hlim]; simp only [↓reduceIte]
      exact ult_ofNat (j + 1) lim (by omega) (by omega)
    cases rem' with
    | zero =>
      have hEqLim : ¬ (j + 1 < lim) := by omega
      obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
        have hf' : t10.code t10.pc = some (encode (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40)))) := by
          rw [hc10, hp10]; exact fetch_at (baseIdx + 10) (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40))) hf10 (by omega)
        have hst := step_BLTU t10 .x28 limReg (BitVec.ofNat 13 (8192 - 40)) hf' rfl (fun _ => by rw [hp10, hback]; exact hal0)
        rw [hult10, hp10, hpcS 10 (by decide)] at hst; simp [hEqLim] at hst; exact hst)
      rw [hc10] at hc11; rw [hco10] at hco11
      refine ⟨t11, by have h11 : 11 * (0 + 1) = 10 + 1 := rfl; rw [h11]; exact stepN_trans hst10 (by rw [stepN_cons 0 t10 t11 ht11]; rfl),
        hp11, hc11, by rw [hco11]; apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega),
        fun r h12 h28 h29 h30 => by rw [hr11 r]; exact hreg10 r h12 h28 h29 h30,
        by intro i hi; rw [hm11, hm10]; exact hmem9K i hi,
        by intro i hi; rw [hm11, hm10]; exact hmem9V i hi⟩
    | succ rem'' =>
      have hLtLim : j + 1 < lim := by omega
      obtain ⟨t11, ht11, hp11, hc11, hm11, hco11, hr11⟩ := mk_step_pc (by
        have hf' : t10.code t10.pc = some (encode (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40)))) := by
          rw [hc10, hp10]; exact fetch_at (baseIdx + 10) (.BLTU .x28 limReg (BitVec.ofNat 13 (8192 - 40))) hf10 (by omega)
        have hst := step_BLTU t10 .x28 limReg (BitVec.ofNat 13 (8192 - 40)) hf' rfl (fun _ => by rw [hp10, hback]; exact hal0)
        rw [hult10, hp10, hback] at hst; simp [hLtLim] at hst; exact hst)
      rw [hc10] at hc11; rw [hco10] at hco11
      have hreg11 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → t11.getReg r = s.getReg r := fun r a b c d => by
        rw [hr11 r]; exact hreg10 r a b c d
      obtain ⟨sR, hsR, hpR, hcR, hcoR, hrR, hmemRK, hmemRV⟩ :=
        ih t11 (j + 1) (by omega) (by omega) hc11 hp11
          (by rw [hreg11 .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1)
          (by rw [hreg11 .x6 (by decide) (by decide) (by decide) (by decide)]; exact hx6)
          (by rw [hreg11 .x8 (by decide) (by decide) (by decide) (by decide)]; exact hx8)
          (by rw [hreg11 .x9 (by decide) (by decide) (by decide) (by decide)]; exact hx9)
          (by rw [hreg11 .x10 (by decide) (by decide) (by decide) (by decide)]; exact hx10)
          (by rw [hreg11 .x16 (by decide) (by decide) (by decide) (by decide)]; exact hx16)
          (by rw [hr11 .x28, hr10 .x28]; rfl)
          (by rw [hreg11 .x31 (by decide) (by decide) (by decide) (by decide)]; exact hx31)
          (by rw [hreg11 limReg hl12 hl28 hl29 hl30]; exact hlim)
          (by intro i hi; rw [hm11, hm10]; exact hmem9K i hi)
          (by intro i hi; rw [hm11, hm10]; exact hmem9V i hi)
      refine ⟨sR, ?_, hpR, hcR, ?_,
        fun r a b c d => by rw [hrR r a b c d, hreg11 r a b c d], hmemRK, hmemRV⟩
      · have hstEq : 11 * (rem'' + 1 + 1) = (10 + 1) + 11 * (rem'' + 1) := by omega
        rw [hstEq]
        exact stepN_trans (stepN_trans hst10 (by rw [stepN_cons 0 t10 t11 ht11]; rfl)) hsR
      · rw [hcoR, hco11]
        apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega)

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro param hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro inp argVals entropyTape seedOpstTape hArgs hDom _
    cases hArr : inp.arrays with
    | nil => simp [pureInputToArgs, hArr] at hArgs
    | cons ks rest1 =>
      cases rest1 with
      | nil => simp [pureInputToArgs, hArr] at hArgs
      | cons vs rest2 =>
        cases rest2 with
        | cons _ _ =>
          simp only [pureInputToArgs, hArr, Nat.zero_le, decide_true, Bool.true_and] at hArgs
          repeat (first | cases hArgs | split at hArgs)
        | nil =>
          cases hSc : inp.scalars with
          | nil =>
            simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and] at hArgs
            repeat (first | cases hArgs | split at hArgs)
          | cons opW sc1 =>
            cases sc1 with
            | nil =>
              simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and] at hArgs
              repeat (first | cases hArgs | split at hArgs)
            | cons keyW sc2 =>
              cases sc2 with
              | nil =>
                simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and] at hArgs
                repeat (first | cases hArgs | split at hArgs)
              | cons valW sc3 =>
                cases sc3 with
                | cons _ _ =>
                  simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and] at hArgs
                  repeat (first | cases hArgs | split at hArgs)
                | nil =>
                  have hBounds : ks.length ≤ 256 ∧ vs.length ≤ 256 ∧
                      argVals = [.seq (ks.map wordToCanonVal), .seq (vs.map wordToCanonVal),
                                 wordToCanonVal opW, wordToCanonVal keyW, wordToCanonVal valW] := by
                    simp only [pureInputToArgs, hArr, hSc, Nat.zero_le, decide_true, Bool.true_and,
                      Option.map_some] at hArgs
                    split at hArgs
                    · rename_i h1
                      split at hArgs
                      · rename_i h2
                        simp only [decide_eq_true_eq] at h1 h2
                        exact ⟨h1, h2, (Option.some.inj hArgs).symm⟩
                      · cases hArgs
                    · cases hArgs
                  rcases hBounds with ⟨hLenK, _, rfl⟩
                  have hInpEq : inp = { arrays := [ks, vs], scalars := [opW, keyW, valW] } := by cases inp; simp_all
                  subst hInpEq
                  have hDomE : ks.length = vs.length ∧ opW.toNat ≤ 1 ∧
                      (∀ i (hi : i + 1 < ks.length), (ks[i]'(by omega)).toNat < (ks[i + 1]'hi).toNat) := by
                    rcases hDom with ⟨_, pEnv, hpEnv, hProp⟩
                    have hpEq : pEnv = mkMapEnv ks vs opW keyW valW := by
                      simp [bindParams] at hpEnv; exact hpEnv.symm
                    subst hpEq
                    exact extract_dom_map ks vs opW keyW valW hLenK hProp
                  rcases hDomE with ⟨hEqLen, hOpLe, hSort⟩
                  let s0 := initPureStateAtFrame standardFrame candidateWords
                    { arrays := [ks, vs], scalars := [opW, keyW, valW] } entropyTape seedOpstTape
                  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
                  have hpc0 : s0.pc = CODE_BASE := rfl
                  have hcost0 : s0.cost = CostVec.zero := rfl
                  have hmem0Eq : s0.mem = initMemWords IN_BASE (ks ++ vs) := by
                    simp [s0, initPureStateAtFrame, standardFrame]
                  have hmemK0 : ∀ i (hi : i < ks.length),
                      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                    intro i hi
                    rw [hmem0Eq, readDword_initMemWords IN_BASE (ks ++ vs) i (by simp; omega) (by simp; omega)]
                    simp [List.getElem_append_left hi]
                  have hmemV0 : ∀ i (hi : i < ks.length),
                      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                    intro i hi
                    rw [hmem0Eq, readDword_initMemWords IN_BASE (ks ++ vs) (ks.length + i) (by simp; omega) (by simp; omega)]
                    rw [List.getElem_append_right (Nat.le_add_right _ _)]
                    simp [Nat.add_sub_cancel_left]
                  -- Prologue: inst 0..3 -> inst 4 (PC = CODE_BASE + 16)
                  obtain ⟨s1, hs1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
                    have hf : s0.code s0.pc = some (encode (.SLLI .x5 .x11 3#6)) := by
                      rw [hcode0, hpc0]; simpa using fetch_at 0 (.SLLI .x5 .x11 3#6) rfl (by decide)
                    have hx11 : s0.getReg .x11 = BitVec.ofNat 64 ks.length := rfl
                    have hst := step_SLLI s0 .x5 .x11 3#6 hf
                    rw [hpc0, hx11, shl3_ofNat ks.length (by omega)] at hst; exact hst) (by decide)
                  rw [hcode0] at hc1; rw [hcost0] at hco1
                  obtain ⟨s2, hs2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_reg (by
                    have hf : s1.code s1.pc = some (encode (.ADD .x6 .x10 .x5)) := by
                      rw [hc1, hp1]; exact fetch_at 1 (.ADD .x6 .x10 .x5) rfl (by decide)
                    have hx10 : s1.getReg .x10 = IN_BASE := by simp [hr1]; rfl
                    have hx5 : s1.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) := by rw [hr1]; rfl
                    have hst := step_ADD s1 .x6 .x10 .x5 hf
                    rw [hp1, hx10, hx5] at hst
                    simpa [show (CODE_BASE + 4#64) + 4#64 = CODE_BASE + 8#64 by decide] using hst) (by decide)
                  rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
                  obtain ⟨s3, hs3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_reg (by
                    have hf : s2.code s2.pc = some (encode (.ADDI .x7 .x0 0#12)) := by
                      rw [hc2, hp2]; exact fetch_at 2 (.ADDI .x7 .x0 0#12) rfl (by decide)
                    have hst := step_ADDI s2 .x7 .x0 0#12 hf
                    rw [hp2] at hst
                    simpa [show (CODE_BASE + 8#64) + 4#64 = CODE_BASE + 12#64 by decide,
                           show s2.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                  rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
                  obtain ⟨s4, hs4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
                    have hf : s3.code s3.pc = some (encode (.ADDI .x28 .x10 0#12)) := by
                      rw [hc3, hp3]; exact fetch_at 3 (.ADDI .x28 .x10 0#12) rfl (by decide)
                    have hx10 : s3.getReg .x10 = IN_BASE := by simp [hr3, hr2, hr1]; rfl
                    have hst := step_ADDI s3 .x28 .x10 0#12 hf
                    rw [hp3, hx10, add_zero_imm] at hst
                    simpa [show (CODE_BASE + 12#64) + 4#64 = CODE_BASE + 16#64 by decide] using hst) (by decide)
                  rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
                  have hpro4 : stepN 4 s0 = some s4 := by
                    rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4]; rfl
                  have hc4eq : s4.cost = { alu := 4, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco4]; rfl
                  -- Stage 1: find_loop (inst 4..10) -> either `found` (idx 64, PC+256) or `not_found` (idx 11, PC+44)
                  have hfind : ∃ stF sF pos, stepN stF s4 = some sF ∧
                      sF.code = loadWords CODE_BASE candidateWords ∧ sF.mem = s0.mem ∧
                      sF.getReg .x1 = HALT_ADDR ∧
                      sF.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) ∧
                      sF.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) ∧
                      sF.getReg .x7 = BitVec.ofNat 64 pos ∧
                      sF.getReg .x10 = IN_BASE ∧ sF.getReg .x11 = BitVec.ofNat 64 ks.length ∧
                      sF.getReg .x13 = opW ∧ sF.getReg .x14 = keyW ∧ sF.getReg .x15 = valW ∧
                      sF.getReg .x16 = OUT_BASE ∧
                      sF.cost.le (s4.cost + { alu := 2 * ks.length, mem := ks.length, branch := 3 * ks.length + 1, mulDiv := 0 }) ∧
                      ((∃ hpos : pos < ks.length, ks[pos]'hpos = keyW ∧ sF.pc = CODE_BASE + 256#64) ∨
                       (pos ≤ ks.length ∧ (¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW) ∧ sF.pc = CODE_BASE + 44#64)) := by
                    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) := by simp [hr4, hr3, hr2, hr1]
                    have hx6_4 : s4.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) := by simp [hr4, hr3, hr2]
                    have hx7_4 : s4.getReg .x7 = 0#64 := by simp [hr4, hr3]
                    have hx10_4 : s4.getReg .x10 = IN_BASE := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx11_4 : s4.getReg .x11 = BitVec.ofNat 64 ks.length := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx13_4 : s4.getReg .x13 = opW := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx14_4 : s4.getReg .x14 = keyW := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx15_4 : s4.getReg .x15 = valW := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx16_4 : s4.getReg .x16 = OUT_BASE := by simp [hr4, hr3, hr2, hr1]; rfl
                    have hx28_4 : s4.getReg .x28 = IN_BASE + BitVec.ofNat 64 0 := by rw [hr4]; simp
                    by_cases hEmpty : ks.length = 0
                    · have hult4 : BitVec.ult (s4.getReg .x7) (s4.getReg .x11) = false := by
                        rw [hx7_4, hx11_4, hEmpty]; rfl
                      obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
                        have hf : s4.code s4.pc = some (encode (.BGEU .x7 .x11 28#13)) := by
                          rw [hc4, hp4]; exact fetch_at 4 (.BGEU .x7 .x11 28#13) rfl (by decide)
                        have hst := step_BGEU s4 .x7 .x11 28#13 hf rfl (fun _ => by rw [hp4]; decide)
                        rw [hult4, hp4] at hst
                        simpa [show (CODE_BASE + 16#64) + BitVec.signExtend 64 28#13 = CODE_BASE + 44#64 by decide] using hst)
                      rw [hc4] at hc5; rw [hm4] at hm5
                      refine ⟨1, s5, 0, by rw [stepN_cons 0 s4 s5 hs5]; rfl, hc5, hm5,
                        by rw [hr5]; exact hx1_4, by rw [hr5]; exact hx5_4, by rw [hr5]; exact hx6_4,
                        by rw [hr5]; exact hx7_4, by rw [hr5]; exact hx10_4, by rw [hr5]; exact hx11_4,
                        by rw [hr5]; exact hx13_4, by rw [hr5]; exact hx14_4, by rw [hr5]; exact hx15_4,
                        by rw [hr5]; exact hx16_4, by rw [hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                        Or.inr ⟨by omega, fun ⟨i, hi, _⟩ => by omega, hp5⟩⟩
                    · have hult4 : BitVec.ult (s4.getReg .x7) (s4.getReg .x11) = true := by
                        rw [hx7_4, hx11_4, ult_ofNat 0 ks.length (by decide) (by omega)]
                        exact decide_eq_true (by omega)
                      obtain ⟨s5, hs5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_pc (by
                        have hf : s4.code s4.pc = some (encode (.BGEU .x7 .x11 28#13)) := by
                          rw [hc4, hp4]; exact fetch_at 4 (.BGEU .x7 .x11 28#13) rfl (by decide)
                        have hst := step_BGEU s4 .x7 .x11 28#13 hf rfl (fun _ => by rw [hp4]; decide)
                        rw [hult4, hp4] at hst
                        simpa [show (CODE_BASE + 16#64) + 4#64 = CODE_BASE + 20#64 by decide] using hst)
                      rw [hc4] at hc5; rw [hm4] at hm5
                      have hloopF : ∀ (rem : Nat) (s : MachineState) (pos : Nat),
                          (hsum : pos + rem = ks.length) → 1 ≤ rem →
                          (∀ j (hj : j < pos), (ks[j]'(by omega)).toNat < keyW.toNat) →
                          s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 20#64 → s.mem = s0.mem →
                          s.getReg .x1 = HALT_ADDR →
                          s.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) →
                          s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) →
                          s.getReg .x7 = BitVec.ofNat 64 pos →
                          s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 ks.length →
                          s.getReg .x13 = opW → s.getReg .x14 = keyW → s.getReg .x15 = valW →
                          s.getReg .x16 = OUT_BASE →
                          s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * pos) →
                          ∃ st s' pos', stepN st s = some s' ∧
                            s'.code = loadWords CODE_BASE candidateWords ∧ s'.mem = s0.mem ∧
                            s'.getReg .x1 = HALT_ADDR ∧
                            s'.getReg .x5 = BitVec.ofNat 64 (8 * ks.length) ∧
                            s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) ∧
                            s'.getReg .x7 = BitVec.ofNat 64 pos' ∧
                            s'.getReg .x10 = IN_BASE ∧ s'.getReg .x11 = BitVec.ofNat 64 ks.length ∧
                            s'.getReg .x13 = opW ∧ s'.getReg .x14 = keyW ∧ s'.getReg .x15 = valW ∧
                            s'.getReg .x16 = OUT_BASE ∧
                            s'.cost.le (s.cost + { alu := 2 * rem, mem := rem, branch := 3 * rem, mulDiv := 0 }) ∧
                            ((∃ hpos' : pos' < ks.length, ks[pos']'hpos' = keyW ∧ s'.pc = CODE_BASE + 256#64) ∨
                             (pos' ≤ ks.length ∧ (¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW) ∧ s'.pc = CODE_BASE + 44#64)) := by
                        intro rem
                        induction rem with
                        | zero => intro _ _ _ h; omega
                        | succ rem' ih =>
                          intro s pos hsum _ hltPrev hcode hpc hmem hx1 hx5 hx6 hx7 hx10 hx11 hx13 hx14 hx15 hx16 hx28
                          have hposLt : pos < ks.length := by omega
                          -- Inst 5: LD x29, 0(x28)
                          obtain ⟨t1, ht1, hp1, hc1, hm1, hco1, hr1⟩ := mk_step_reg (by
                            have hf : s.code s.pc = some (encode (.LD .x29 .x28 0#12)) := by
                              rw [hcode, hpc]; exact fetch_at 5 (.LD .x29 .x28 0#12) rfl (by decide)
                            have hv : isValidAlignedAddr (s.getReg .x28 + BitVec.signExtend 64 0#12) 8 = true := by
                              rw [hx28, add_zero_imm]; exact my_inBase_valid_dword pos (by omega)
                            have hst := step_LD s .x29 .x28 0#12 hf hv
                            rw [hpc, hx28, add_zero_imm, hmem, hmemK0 pos hposLt] at hst
                            simpa [show (CODE_BASE + 20#64) + 4#64 = CODE_BASE + 24#64 by decide] using hst) (by decide)
                          rw [hcode] at hc1; rw [hmem] at hm1
                          -- Inst 6: BEQ x29, x14, 232 (-> found idx 64)
                          by_cases hEqK : ks[pos]'hposLt = keyW
                          · have heqT : (t1.getReg .x29 == t1.getReg .x14) = true := by
                              rw [hr1 .x29, hr1 .x14]; simp [hx14, hEqK]
                            obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
                              have hf : t1.code t1.pc = some (encode (.BEQ .x29 .x14 232#13)) := by
                                rw [hc1, hp1]; exact fetch_at 6 (.BEQ .x29 .x14 232#13) rfl (by decide)
                              have hst := step_BEQ t1 .x29 .x14 232#13 hf rfl (fun _ => by rw [hp1]; decide)
                              rw [heqT, hp1] at hst
                              simpa [show (CODE_BASE + 24#64) + BitVec.signExtend 64 232#13 = CODE_BASE + 256#64 by decide] using hst)
                            rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
                            refine ⟨2, t2, pos, by rw [stepN_cons 1 s t1 ht1, stepN_cons 0 t1 t2 ht2]; rfl,
                              hc2, hm2, by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx5], by simp [hr2, hr1, hx6],
                              by simp [hr2, hr1, hx7], by simp [hr2, hr1, hx10], by simp [hr2, hr1, hx11],
                              by simp [hr2, hr1, hx13], by simp [hr2, hr1, hx14], by simp [hr2, hr1, hx15],
                              by simp [hr2, hr1, hx16], by rw [hco2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                              Or.inl ⟨hposLt, hEqK, hp2⟩⟩
                          · have heqF : (t1.getReg .x29 == t1.getReg .x14) = false := by
                              rw [hr1 .x29, hr1 .x14]; simp [hx14, hEqK]
                            obtain ⟨t2, ht2, hp2, hc2, hm2, hco2, hr2⟩ := mk_step_pc (by
                              have hf : t1.code t1.pc = some (encode (.BEQ .x29 .x14 232#13)) := by
                                rw [hc1, hp1]; exact fetch_at 6 (.BEQ .x29 .x14 232#13) rfl (by decide)
                              have hst := step_BEQ t1 .x29 .x14 232#13 hf rfl (fun _ => by rw [hp1]; decide)
                              rw [heqF, hp1] at hst
                              simpa [show (CODE_BASE + 24#64) + 4#64 = CODE_BASE + 28#64 by decide] using hst)
                            rw [hc1] at hc2; rw [hm1] at hm2; rw [hco1] at hco2
                            -- Inst 7: BLTU x14, x29, 16 (-> not_found idx 11 if keyW < ks[pos])
                            have hult7 : BitVec.ult (t2.getReg .x14) (t2.getReg .x29) = decide (keyW.toNat < (ks[pos]'hposLt).toNat) := by
                              rw [hr2 .x14, hr2 .x29, hr1 .x14, hr1 .x29]; simp [hx14, BitVec.ult]
                            by_cases hLtK : keyW.toNat < (ks[pos]'hposLt).toNat
                            · obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
                                have hf : t2.code t2.pc = some (encode (.BLTU .x14 .x29 16#13)) := by
                                  rw [hc2, hp2]; exact fetch_at 7 (.BLTU .x14 .x29 16#13) rfl (by decide)
                                have hst := step_BLTU t2 .x14 .x29 16#13 hf rfl (fun _ => by rw [hp2]; decide)
                                rw [hult7, hp2] at hst; simp [hLtK] at hst
                                simpa [show (CODE_BASE + 28#64) + BitVec.signExtend 64 16#13 = CODE_BASE + 44#64 by decide] using hst)
                              rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
                              have hNoMem : ¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW := by
                                rintro ⟨i, hi, heqi⟩
                                by_cases hip : i < pos
                                · have := hltPrev i hip; rw [heqi] at this; omega
                                · by_cases hieq : i = pos
                                  · subst hieq; exact hEqK heqi
                                  · have := strictlySorted_lt ks hSort pos i hposLt hi (by omega)
                                    rw [heqi] at this; omega
                              refine ⟨3, t3, pos, by rw [stepN_cons 2 s t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3]; rfl,
                                hc3, hm3, by simp [hr3, hr2, hr1, hx1], by simp [hr3, hr2, hr1, hx5], by simp [hr3, hr2, hr1, hx6],
                                by simp [hr3, hr2, hr1, hx7], by simp [hr3, hr2, hr1, hx10], by simp [hr3, hr2, hr1, hx11],
                                by simp [hr3, hr2, hr1, hx13], by simp [hr3, hr2, hr1, hx14], by simp [hr3, hr2, hr1, hx15],
                                by simp [hr3, hr2, hr1, hx16], by rw [hco3]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                Or.inr ⟨by omega, hNoMem, hp3⟩⟩
                            · obtain ⟨t3, ht3, hp3, hc3, hm3, hco3, hr3⟩ := mk_step_pc (by
                                have hf : t2.code t2.pc = some (encode (.BLTU .x14 .x29 16#13)) := by
                                  rw [hc2, hp2]; exact fetch_at 7 (.BLTU .x14 .x29 16#13) rfl (by decide)
                                have hst := step_BLTU t2 .x14 .x29 16#13 hf rfl (fun _ => by rw [hp2]; decide)
                                rw [hult7, hp2] at hst; simp [hLtK] at hst
                                simpa [show (CODE_BASE + 28#64) + 4#64 = CODE_BASE + 32#64 by decide] using hst)
                              rw [hc2] at hc3; rw [hm2] at hm3; rw [hco2] at hco3
                              have hPosLtKey : (ks[pos]'hposLt).toNat < keyW.toNat := by
                                have hne : (ks[pos]'hposLt).toNat ≠ keyW.toNat := fun h => hEqK (BitVec.eq_of_toNat_eq h)
                                omega
                              have hltNext : ∀ j (hj : j < pos + 1), (ks[j]'(by omega)).toNat < keyW.toNat := by
                                intro j hj
                                by_cases hjeq : j = pos
                                · subst hjeq; exact hPosLtKey
                                · exact hltPrev j (by omega)
                              obtain ⟨t4, ht4, hp4, hc4, hm4, hco4, hr4⟩ := mk_step_reg (by
                                have hf : t3.code t3.pc = some (encode (.ADDI .x7 .x7 1#12)) := by
                                  rw [hc3, hp3]; exact fetch_at 8 (.ADDI .x7 .x7 1#12) rfl (by decide)
                                have hx7_3 : t3.getReg .x7 = BitVec.ofNat 64 pos := by simp [hr3, hr2, hr1, hx7]
                                have hst := step_ADDI t3 .x7 .x7 1#12 hf
                                rw [hp3, hx7_3, ofNat_add_1 pos (by omega)] at hst
                                simpa [show (CODE_BASE + 32#64) + 4#64 = CODE_BASE + 36#64 by decide] using hst) (by decide)
                              rw [hc3] at hc4; rw [hm3] at hm4; rw [hco3] at hco4
                              obtain ⟨t5, ht5, hp5, hc5, hm5, hco5, hr5⟩ := mk_step_reg (by
                                have hf : t4.code t4.pc = some (encode (.ADDI .x28 .x28 8#12)) := by
                                  rw [hc4, hp4]; exact fetch_at 9 (.ADDI .x28 .x28 8#12) rfl (by decide)
                                have hx28_4' : t4.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * pos) := by simp [hr4, hr3, hr2, hr1, hx28]
                                have hst := step_ADDI t4 .x28 .x28 8#12 hf
                                rw [hp4, hx28_4', addr_add_imm IN_BASE (8 * pos) 8 8#12 rfl (by omega),
                                    show 8 * pos + 8 = 8 * (pos + 1) by omega] at hst
                                simpa [show (CODE_BASE + 36#64) + 4#64 = CODE_BASE + 40#64 by decide] using hst) (by decide)
                              rw [hc4] at hc5; rw [hm4] at hm5; rw [hco4] at hco5
                              have hult10 : BitVec.ult (t5.getReg .x7) (t5.getReg .x11) = decide (pos + 1 < ks.length) := by
                                rw [hr5 .x7, hr5 .x11]; simp only [reduceCtorEq, ↓reduceIte, hr4, hr3, hr2, hr1, hx11]
                                exact ult_ofNat (pos + 1) ks.length (by omega) (by omega)
                              cases rem' with
                              | zero =>
                                have hEnd : ¬ (pos + 1 < ks.length) := by omega
                                obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_pc (by
                                  have hf : t5.code t5.pc = some (encode (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)))) := by
                                    rw [hc5, hp5]; exact fetch_at 10 (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20))) rfl (by decide)
                                  have hst := step_BLTU t5 .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) hf rfl (fun _ => by rw [hp5]; decide)
                                  rw [hult10, hp5] at hst; simp [hEnd] at hst
                                  simpa [show (CODE_BASE + 40#64) + 4#64 = CODE_BASE + 44#64 by decide] using hst)
                                rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
                                have hNoMem : ¬ ∃ (i : Nat) (hi : i < ks.length), ks[i]'hi = keyW := by
                                  rintro ⟨i, hi, heqi⟩
                                  have := hltNext i (by omega); rw [heqi] at this; omega
                                refine ⟨6, t6, pos + 1,
                                  by rw [stepN_cons 5 s t1 ht1, stepN_cons 4 t1 t2 ht2, stepN_cons 3 t2 t3 ht3,
                                         stepN_cons 2 t3 t4 ht4, stepN_cons 1 t4 t5 ht5, stepN_cons 0 t5 t6 ht6]; rfl,
                                  hc6, hm6, by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx5], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx6],
                                  by simp [hr6, hr5, hr4], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx10],
                                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx11], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx13],
                                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx14], by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx15],
                                  by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16],
                                  by rw [hco6]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                                  Or.inr ⟨by omega, hNoMem, hp6⟩⟩
                              | succ rem'' =>
                                have hCont : pos + 1 < ks.length := by omega
                                obtain ⟨t6, ht6, hp6, hc6, hm6, hco6, hr6⟩ := mk_step_pc (by
                                  have hf : t5.code t5.pc = some (encode (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)))) := by
                                    rw [hc5, hp5]; exact fetch_at 10 (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20))) rfl (by decide)
                                  have hst := step_BLTU t5 .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) hf rfl (fun _ => by rw [hp5]; decide)
                                  rw [hult10, hp5] at hst; simp [hCont] at hst
                                  simpa [show (CODE_BASE + 40#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 20)) = CODE_BASE + 20#64 by decide] using hst)
                                rw [hc5] at hc6; rw [hm5] at hm6; rw [hco5] at hco6
                                obtain ⟨stR, sR, pos', hsR, hcR, hmR, hx1R, hx5R, hx6R, hx7R, hx10R, hx11R, hx13R, hx14R, hx15R, hx16R, hcoR, hresR⟩ :=
                                  ih t6 (pos + 1) (by omega) (by omega) hltNext hc6 hp6 hm6
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx5])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx6])
                                    (by simp [hr6, hr5, hr4])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx10])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx13])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx14])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx15])
                                    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx16])
                                    (by rw [hr6 .x28, hr5 .x28]; rfl)
                                refine ⟨6 + stR, sR, pos',
                                  stepN_trans (by rw [stepN_cons 5 s t1 ht1, stepN_cons 4 t1 t2 ht2, stepN_cons 3 t2 t3 ht3,
                                                      stepN_cons 2 t3 t4 ht4, stepN_cons 1 t4 t5 ht5, stepN_cons 0 t5 t6 ht6]; rfl) hsR,
                                  hcR, hmR, hx1R, hx5R, hx6R, hx7R, hx10R, hx11R, hx13R, hx14R, hx15R, hx16R, ?_, hresR⟩
                                refine ⟨?_, ?_, ?_, ?_⟩
                                · have := hcoR.1; rw [hco6] at this; simp at this ⊢; omega
                                · have := hcoR.2.1; rw [hco6] at this; simp at this ⊢; omega
                                · have := hcoR.2.2.1; rw [hco6] at this; simp at this ⊢; omega
                                · have := hcoR.2.2.2; rw [hco6] at this; simp at this ⊢; omega
                      obtain ⟨stL, sL, pos', hsL, hcL, hmL, hx1L, hx5L, hx6L, hx7L, hx10L, hx11L, hx13L, hx14L, hx15L, hx16L, hcoL, hresL⟩ :=
                        hloopF ks.length s5 0 (by omega) (by omega) (fun _ h => by omega) hc5 hp5 hm5
                          (by rw [hr5]; exact hx1_4) (by rw [hr5]; exact hx5_4) (by rw [hr5]; exact hx6_4)
                          (by rw [hr5]; exact hx7_4) (by rw [hr5]; exact hx10_4) (by rw [hr5]; exact hx11_4)
                          (by rw [hr5]; exact hx13_4) (by rw [hr5]; exact hx14_4) (by rw [hr5]; exact hx15_4)
                          (by rw [hr5]; exact hx16_4) (by rw [hr5]; exact hx28_4)
                      refine ⟨1 + stL, sL, pos', stepN_trans (by rw [stepN_cons 0 s4 s5 hs5]; rfl) hsL,
                        hcL, hmL, hx1L, hx5L, hx6L, hx7L, hx10L, hx11L, hx13L, hx14L, hx15L, hx16L, ?_, hresL⟩
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · have := hcoL.1; rw [hco5] at this; simp at this ⊢; omega
                      · have := hcoL.2.1; rw [hco5] at this; simp at this ⊢; omega
                      · have := hcoL.2.2.1; rw [hco5] at this; simp at this ⊢; omega
                      · have := hcoL.2.2.2; rw [hco5] at this; simp at this ⊢; omega
                  obtain ⟨stF, sF, pos, hsF, hcF, hmF, hx1F, hx5F, hx6F, hx7F, hx10F, hx11F, hx13F, hx14F, hx15F, hx16F, hcoF, hresF⟩ := hfind
                  have hsz : pureInputSize [ks, vs] = ks.length := by simp [pureInputSize, hEqLen]
                  have hproF : stepN (4 + stF) s0 = some sF := stepN_trans hpro4 hsF
                  have hmemFK : ∀ i (hi : i < ks.length), readDword sF.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                    rw [hmF]; exact hmemK0
                  have hmemFV : ∀ i (hi : i < ks.length), readDword sF.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                    rw [hmF]; exact hmemV0
                  -- Split on found (PC+256) vs not_found (PC+44), then op == 0 vs op == 1
                  rcases hresF with ⟨hposLt, hHit, hpF⟩ | ⟨hposLe, hNoMem, hpF⟩
                  · -- FOUND at pos (idx 64: BNE x13, x0, +36 -> overwrite idx 73)
                    by_cases hop0 : opW = 0#64
                    · -- Lookup HIT (idx 64 -> 65..72)
                      have hne64 : (sF.getReg .x13 != sF.getReg .x0) = false := by rw [hx13F, hop0]; rfl
                      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_pc (by
                        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 36#13)) := by
                          rw [hcF, hpF]; exact fetch_at 64 (.BNE .x13 .x0 36#13) rfl (by decide)
                        have hst := step_BNE sF .x13 .x0 36#13 hf rfl (fun _ => by rw [hpF]; decide)
                        rw [hne64, hpF] at hst
                        simpa [show (CODE_BASE + 256#64) + 4#64 = CODE_BASE + 260#64 by decide] using hst)
                      rw [hcF] at hcu1
                      obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_reg (by
                        have hf : u1.code u1.pc = some (encode (.SLLI .x30 .x7 3#6)) := by
                          rw [hcu1, hpu1]; exact fetch_at 65 (.SLLI .x30 .x7 3#6) rfl (by decide)
                        have hst := step_SLLI u1 .x30 .x7 3#6 hf
                        rw [hpu1, hru1, hx7F, shl3_ofNat pos (by omega)] at hst
                        simpa [show (CODE_BASE + 260#64) + 4#64 = CODE_BASE + 264#64 by decide] using hst) (by decide)
                      rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                      obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_reg (by
                        have hf : u2.code u2.pc = some (encode (.ADD .x12 .x6 .x30)) := by
                          rw [hcu2, hpu2]; exact fetch_at 66 (.ADD .x12 .x6 .x30) rfl (by decide)
                        have hst := step_ADD u2 .x12 .x6 .x30 hf
                        rw [hpu2, hru2 .x6, hru2 .x30] at hst
                        simp only [reduceCtorEq, ↓reduceIte, hru1, hx6F, addr_add_ofNat IN_BASE (8 * ks.length) (8 * pos) (by omega),
                          show 8 * ks.length + 8 * pos = 8 * (ks.length + pos) by omega] at hst
                        simpa [show (CODE_BASE + 264#64) + 4#64 = CODE_BASE + 268#64 by decide] using hst) (by decide)
                      rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                      obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_reg (by
                        have hf : u3.code u3.pc = some (encode (.LD .x29 .x12 0#12)) := by
                          rw [hcu3, hpu3]; exact fetch_at 67 (.LD .x29 .x12 0#12) rfl (by decide)
                        have hx12_3 : u3.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * (ks.length + pos)) := by rw [hru3 .x12]; rfl
                        have hv : isValidAlignedAddr (u3.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                          rw [hx12_3, add_zero_imm]; exact my_inBase_valid_dword (ks.length + pos) (by omega)
                        have hst := step_LD u3 .x29 .x12 0#12 hf hv
                        rw [hpu3, hx12_3, add_zero_imm, hmu3, hmemFV pos hposLt] at hst
                        simpa [show (CODE_BASE + 268#64) + 4#64 = CODE_BASE + 272#64 by decide] using hst) (by decide)
                      rw [hcu3] at hcu4; rw [hcou3] at hcou4
                      obtain ⟨u5, hu5, hpu5, hcu5, _, hcou5, hru5⟩ := mk_step_mem (by
                        have hf : u4.code u4.pc = some (encode (.SD .x16 .x0 0#12)) := by
                          rw [hcu4, hpu4]; exact fetch_at 68 (.SD .x16 .x0 0#12) rfl (by decide)
                        have hv : isValidAlignedAddr (u4.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                          simp [hru4, hru3, hru2, hru1, hx16F, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
                        have hst := step_SD u4 .x16 .x0 0#12 hf hv
                        rw [hpu4] at hst; simpa [show (CODE_BASE + 272#64) + 4#64 = CODE_BASE + 276#64 by decide] using hst)
                      rw [hcu4] at hcu5; rw [hcou4] at hcou5
                      obtain ⟨u6, hu6, hpu6, hcu6, _, hcou6, hru6⟩ := mk_step_mem (by
                        have hf : u5.code u5.pc = some (encode (.SD .x16 .x29 8#12)) := by
                          rw [hcu5, hpu5]; exact fetch_at 69 (.SD .x16 .x29 8#12) rfl (by decide)
                        have hv : isValidAlignedAddr (u5.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                          simp [hru5, hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
                        have hst := step_SD u5 .x16 .x29 8#12 hf hv
                        rw [hpu5] at hst; simpa [show (CODE_BASE + 276#64) + 4#64 = CODE_BASE + 280#64 by decide] using hst)
                      rw [hcu5] at hcu6; rw [hcou5] at hcou6
                      obtain ⟨u7, hu7, hpu7, hcu7, _, hcou7, hru7⟩ := mk_step_reg (by
                        have hf : u6.code u6.pc = some (encode (.ADDI .x10 .x29 0#12)) := by
                          rw [hcu6, hpu6]; exact fetch_at 70 (.ADDI .x10 .x29 0#12) rfl (by decide)
                        have hx29_6 : u6.getReg .x29 = vs[pos]'(by omega) := by simp [hru6, hru5, hru4]
                        have hst := step_ADDI u6 .x10 .x29 0#12 hf
                        rw [hpu6, hx29_6, add_zero_imm] at hst
                        simpa [show (CODE_BASE + 280#64) + 4#64 = CODE_BASE + 284#64 by decide] using hst) (by decide)
                      rw [hcu6] at hcu7; rw [hcou6] at hcou7
                      obtain ⟨u8, hu8, hpu8, hcu8, _, hcou8, hru8⟩ := mk_step_reg (by
                        have hf : u7.code u7.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                          rw [hcu7, hpu7]; exact fetch_at 71 (.ADDI .x11 .x0 0#12) rfl (by decide)
                        have hst := step_ADDI u7 .x11 .x0 0#12 hf
                        rw [hpu7] at hst
                        simpa [show (CODE_BASE + 284#64) + 4#64 = CODE_BASE + 288#64 by decide,
                               show u7.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                      rw [hcu7] at hcu8; rw [hcou7] at hcou8
                      obtain ⟨u9, hu9, hpu9, _, _, hcou9, hru9⟩ := mk_step_ret (by
                        have hf : u8.code u8.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                          rw [hcu8, hpu8]; exact fetch_at 72 (.JALR .x0 .x1 0#12) rfl (by decide)
                        have hx1_8 : u8.getReg .x1 = HALT_ADDR := by simp [hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F]
                        have hst := step_JALR u8 .x0 .x1 0#12 hf (by rw [hx1_8]; decide)
                        rw [hx1_8] at hst
                        simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
                      rw [hcou8] at hcou9
                      refine ⟨(4 + stF) + 9, u9,
                        stepN_trans hproF (by rw [stepN_cons 8 sF u1 hu1, stepN_cons 7 u1 u2 hu2, stepN_cons 6 u2 u3 hu3,
                                                  stepN_cons 5 u3 u4 hu4, stepN_cons 4 u4 u5 hu5, stepN_cons 3 u5 u6 hu6,
                                                  stepN_cons 2 u6 u7 hu7, stepN_cons 1 u7 u8 hu8, stepN_cons 0 u8 u9 hu9]; rfl),
                        hpu9, ?_, ?_⟩
                      · rw [hsz, hcou9]
                        have h1 := hcoF.1; have h2 := hcoF.2.1; have h3 := hcoF.2.2.1; have h4 := hcoF.2.2.2
                        rw [hc4eq] at h1 h2 h3 h4
                        refine ⟨?_, ?_, ?_, ?_⟩ <;>
                          (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
                      · have hx10U : u9.getReg .x10 = vs[pos]'(by omega) := by rw [hru9, hru8]; simp [hru7]
                        have hx11U : u9.getReg .x11 = 0#64 := by rw [hru9, hru8]; rfl
                        subst hop0
                        simp only [hx11U, beq_self_eq_true, ↓reduceIte, hx10U]
                        refine ⟨rfl, rfl, rfl, mkMapEnv ks vs 0#64 keyW valW, rfl, ?_⟩
                        refine ⟨(eval_accept_map_iff ks vs 0#64 keyW valW hLenK).mpr (by simp; exact ⟨pos, hposLt, hHit⟩),
                                eval_ensure_map_lookup ks vs keyW valW pos hLenK hEqLen hposLt hHit⟩
                    · -- OVERWRITE (opW != 0, idx 64 -> 73..93)
                      have hne64 : (sF.getReg .x13 != sF.getReg .x0) = true := by rw [hx13F]; simp [hop0]
                      have hopNe0 : opW.toNat ≠ 0 := fun h => hop0 (BitVec.eq_of_toNat_eq h)
                      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_pc (by
                        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 36#13)) := by
                          rw [hcF, hpF]; exact fetch_at 64 (.BNE .x13 .x0 36#13) rfl (by decide)
                        have hst := step_BNE sF .x13 .x0 36#13 hf rfl (fun _ => by rw [hpF]; decide)
                        rw [hne64, hpF] at hst
                        simpa [show (CODE_BASE + 256#64) + BitVec.signExtend 64 36#13 = CODE_BASE + 292#64 by decide] using hst)
                      rw [hcF] at hcu1
                      obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_mem (by
                        have hf : u1.code u1.pc = some (encode (.SD .x16 .x0 0#12)) := by
                          rw [hcu1, hpu1]; exact fetch_at 73 (.SD .x16 .x0 0#12) rfl (by decide)
                        have hv : isValidAlignedAddr (u1.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                          rw [hru1, hx16F, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
                        have hst := step_SD u1 .x16 .x0 0#12 hf hv
                        rw [hpu1] at hst; simpa [show (CODE_BASE + 292#64) + 4#64 = CODE_BASE + 296#64 by decide] using hst)
                      rw [hcu1] at hcu2; rw [hcou1] at hcou2
                      obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_mem (by
                        have hf : u2.code u2.pc = some (encode (.SD .x16 .x11 8#12)) := by
                          rw [hcu2, hpu2]; exact fetch_at 74 (.SD .x16 .x11 8#12) rfl (by decide)
                        have hv : isValidAlignedAddr (u2.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                          rw [hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
                        have hst := step_SD u2 .x16 .x11 8#12 hf hv
                        rw [hpu2] at hst; simpa [show (CODE_BASE + 296#64) + 4#64 = CODE_BASE + 300#64 by decide] using hst)
                      rw [hcu2] at hcu3; rw [hcou2] at hcou3
                      obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_reg (by
                        have hf : u3.code u3.pc = some (encode (.ADDI .x9 .x16 16#12)) := by
                          rw [hcu3, hpu3]; exact fetch_at 75 (.ADDI .x9 .x16 16#12) rfl (by decide)
                        have hx16_3 : u3.getReg .x16 = OUT_BASE := by rw [hru3, hru2, hru1]; exact hx16F
                        have hst := step_ADDI u3 .x9 .x16 16#12 hf
                        rw [hpu3, hx16_3] at hst
                        simpa [show (CODE_BASE + 300#64) + 4#64 = CODE_BASE + 304#64 by decide,
                               show OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 16 by decide] using hst) (by decide)
                      rw [hcu3] at hcu4; rw [hcou3] at hcou4
                      obtain ⟨u5, hu5, hpu5, hcu5, hmu5, hcou5, hru5⟩ := mk_step_reg (by
                        have hf : u4.code u4.pc = some (encode (.ADD .x31 .x9 .x5)) := by
                          rw [hcu4, hpu4]; exact fetch_at 76 (.ADD .x31 .x9 .x5) rfl (by decide)
                        have hst := step_ADD u4 .x31 .x9 .x5 hf
                        rw [hpu4, hru4 .x9, hru4 .x5] at hst
                        simp only [↓reduceIte, reduceCtorEq, hru3, hru2, hru1, hx5F,
                          addr_add_ofNat OUT_BASE 16 (8 * ks.length) (by omega)] at hst
                        simpa [show (CODE_BASE + 304#64) + 4#64 = CODE_BASE + 308#64 by decide] using hst) (by decide)
                      rw [hcu4] at hcu5; rw [hmu4] at hmu5; rw [hcou4] at hcou5
                      obtain ⟨u6, hu6, hpu6, hcu6, hmu6, hcou6, hru6⟩ := mk_step_reg (by
                        have hf : u5.code u5.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
                          rw [hcu5, hpu5]; exact fetch_at 77 (.ADDI .x28 .x0 0#12) rfl (by decide)
                        have hst := step_ADDI u5 .x28 .x0 0#12 hf
                        rw [hpu5] at hst
                        simpa [show (CODE_BASE + 308#64) + 4#64 = CODE_BASE + 312#64 by decide,
                               show u5.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                      rw [hcu5] at hcu6; rw [hmu5] at hmu6; rw [hcou5] at hcou6
                      have hmemU6K : ∀ i (hi : i < ks.length), readDword u6.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                        intro i hi
                        rw [hmu6, hmu3, show u2.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by rw [hru2, hru1, hx16F],
                            readDword_inBase_after_write_outBase _ i 8 _ (by omega) (by decide),
                            hmu2, show u1.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by rw [hru1, hx16F]; decide,
                            readDword_inBase_after_write_outBase _ i 0 _ (by omega) (by decide), hmu1]
                        exact hmemFK i hi
                      have hmemU6V : ∀ i (hi : i < ks.length), readDword u6.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                        intro i hi
                        rw [hmu6, hmu3, show u2.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by rw [hru2, hru1, hx16F],
                            readDword_inBase_after_write_outBase _ (ks.length + i) 8 _ (by omega) (by decide),
                            hmu2, show u1.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by rw [hru1, hx16F]; decide,
                            readDword_inBase_after_write_outBase _ (ks.length + i) 0 _ (by omega) (by decide), hmu1]
                        exact hmemFV i hi
                      -- ow_loop (idx 78..90) over rem = ks.length - j
                      have howLoop : ∀ (rem : Nat) (s : MachineState) (j : Nat),
                          j + rem = ks.length → 1 ≤ rem →
                          s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 312#64 →
                          s.getReg .x1 = HALT_ADDR →
                          s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * ks.length) →
                          s.getReg .x7 = BitVec.ofNat 64 pos →
                          s.getReg .x9 = OUT_BASE + BitVec.ofNat 64 16 →
                          s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 ks.length →
                          s.getReg .x15 = valW →
                          s.getReg .x28 = BitVec.ofNat 64 j →
                          s.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * ks.length) →
                          (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) →
                          (∀ i (hi : i < ks.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) →
                          ∃ st s', stepN st s = some s' ∧ s'.pc = CODE_BASE + 364#64 ∧
                            s'.code = loadWords CODE_BASE candidateWords ∧
                            s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x11 = BitVec.ofNat 64 ks.length ∧
                            s'.cost.le (s.cost + { alu := 7 * rem, mem := 4 * rem, branch := 2 * rem, mulDiv := 0 }) := by
                        intro rem
                        induction rem with
                        | zero => intro _ _ _ h; omega
                        | succ rem' ih =>
                          intro s j hsum _ hcode hpc hx1 hx6 hx7 hx9 hx10 hx11 hx15 hx28 hx31 hmemK hmemV
                          have hjLt : j < ks.length := by omega
                          obtain ⟨w1, hw1, hpw1, hcw1, hmw1, hcow1, hrw1⟩ := mk_step_reg (by
                            have hf : s.code s.pc = some (encode (.SLLI .x30 .x28 3#6)) := by
                              rw [hcode, hpc]; exact fetch_at 78 (.SLLI .x30 .x28 3#6) rfl (by decide)
                            have hst := step_SLLI s .x30 .x28 3#6 hf
                            rw [hpc, hx28, shl3_ofNat j (by omega)] at hst
                            simpa [show (CODE_BASE + 312#64) + 4#64 = CODE_BASE + 316#64 by decide] using hst) (by decide)
                          rw [hcode] at hcw1
                          obtain ⟨w2, hw2, hpw2, hcw2, hmw2, hcow2, hrw2⟩ := mk_step_reg (by
                            have hf : w1.code w1.pc = some (encode (.ADD .x12 .x10 .x30)) := by
                              rw [hcw1, hpw1]; exact fetch_at 79 (.ADD .x12 .x10 .x30) rfl (by decide)
                            have hst := step_ADD w1 .x12 .x10 .x30 hf
                            rw [hpw1, hrw1 .x10, hrw1 .x30] at hst; simp only [reduceCtorEq, ↓reduceIte, hx10] at hst
                            simpa [show (CODE_BASE + 316#64) + 4#64 = CODE_BASE + 320#64 by decide] using hst) (by decide)
                          rw [hcw1] at hcw2; rw [hmw1] at hmw2; rw [hcow1] at hcow2
                          obtain ⟨w3, hw3, hpw3, hcw3, hmw3, hcow3, hrw3⟩ := mk_step_reg (by
                            have hf : w2.code w2.pc = some (encode (.LD .x29 .x12 0#12)) := by
                              rw [hcw2, hpw2]; exact fetch_at 80 (.LD .x29 .x12 0#12) rfl (by decide)
                            have hx12_2 : w2.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * j) := by rw [hrw2 .x12]; rfl
                            have hv : isValidAlignedAddr (w2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                              rw [hx12_2, add_zero_imm]; exact my_inBase_valid_dword j (by omega)
                            have hst := step_LD w2 .x29 .x12 0#12 hf hv
                            rw [hpw2, hx12_2, add_zero_imm, hmw2, hmemK j hjLt] at hst
                            simpa [show (CODE_BASE + 320#64) + 4#64 = CODE_BASE + 324#64 by decide] using hst) (by decide)
                          rw [hcw2] at hcw3; rw [hmw2] at hmw3; rw [hcow2] at hcow3
                          obtain ⟨w4, hw4, hpw4, hcw4, hmw4, hcow4, hrw4⟩ := mk_step_reg (by
                            have hf : w3.code w3.pc = some (encode (.ADD .x12 .x9 .x30)) := by
                              rw [hcw3, hpw3]; exact fetch_at 81 (.ADD .x12 .x9 .x30) rfl (by decide)
                            have hst := step_ADD w3 .x12 .x9 .x30 hf
                            rw [hpw3, hrw3 .x9, hrw3 .x30, hrw2 .x9, hrw2 .x30, hrw1 .x9, hrw1 .x30] at hst
                            simp only [reduceCtorEq, ↓reduceIte, hx9, addr_add_ofNat OUT_BASE 16 (8 * j) (by omega)] at hst
                            simpa [show (CODE_BASE + 324#64) + 4#64 = CODE_BASE + 328#64 by decide] using hst) (by decide)
                          rw [hcw3] at hcw4; rw [hmw3] at hmw4; rw [hcow3] at hcow4
                          obtain ⟨w5, hw5, hpw5, hcw5, hmw5, hcow5, hrw5⟩ := mk_step_mem (by
                            have hf : w4.code w4.pc = some (encode (.SD .x12 .x29 0#12)) := by
                              rw [hcw4, hpw4]; exact fetch_at 82 (.SD .x12 .x29 0#12) rfl (by decide)
                            have had : w4.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * j) := by
                              rw [hrw4 .x12]; simp only [↓reduceIte, add_zero_imm]
                            have hv : isValidAlignedAddr (w4.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                              rw [had]; exact outBase_valid_dword (16 + 8 * j) (by omega) (by omega)
                            have hst := step_SD w4 .x12 .x29 0#12 hf hv
                            rw [hpw4, had] at hst; simpa [show (CODE_BASE + 328#64) + 4#64 = CODE_BASE + 332#64 by decide] using hst)
                          rw [hcw4] at hcw5; rw [hcow4] at hcow5
                          have hmem5K : ∀ i (hi : i < ks.length), readDword w5.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                            intro i hi; rw [hmw5, readDword_inBase_after_write_outBase _ i (16 + 8 * j) _ (by omega) (by omega), hmw4]; exact hmemK i hi
                          have hmem5V : ∀ i (hi : i < ks.length), readDword w5.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                            intro i hi; rw [hmw5, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * j) _ (by omega) (by omega), hmw4]; exact hmemV i hi
                          obtain ⟨w6, hw6, hpw6, hcw6, hmw6, hcow6, hrw6⟩ := mk_step_reg (by
                            have hf : w5.code w5.pc = some (encode (.ADD .x12 .x6 .x30)) := by
                              rw [hcw5, hpw5]; exact fetch_at 83 (.ADD .x12 .x6 .x30) rfl (by decide)
                            have hst := step_ADD w5 .x12 .x6 .x30 hf
                            rw [hpw5, hrw5 .x6, hrw5 .x30, hrw4 .x6, hrw4 .x30, hrw3 .x6, hrw3 .x30, hrw2 .x6, hrw2 .x30, hrw1 .x6, hrw1 .x30] at hst
                            simp only [reduceCtorEq, ↓reduceIte, hx6, addr_add_ofNat IN_BASE (8 * ks.length) (8 * j) (by omega),
                              show 8 * ks.length + 8 * j = 8 * (ks.length + j) by omega] at hst
                            simpa [show (CODE_BASE + 332#64) + 4#64 = CODE_BASE + 336#64 by decide] using hst) (by decide)
                          rw [hcw5] at hcw6; rw [hcow5] at hcow6
                          obtain ⟨w7, hw7, hpw7, hcw7, hmw7, hcow7, hrw7⟩ := mk_step_reg (by
                            have hf : w6.code w6.pc = some (encode (.LD .x29 .x12 0#12)) := by
                              rw [hcw6, hpw6]; exact fetch_at 84 (.LD .x29 .x12 0#12) rfl (by decide)
                            have hx12_6 : w6.getReg .x12 = IN_BASE + BitVec.ofNat 64 (8 * (ks.length + j)) := by rw [hrw6 .x12]; rfl
                            have hv : isValidAlignedAddr (w6.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                              rw [hx12_6, add_zero_imm]; exact my_inBase_valid_dword (ks.length + j) (by omega)
                            have hst := step_LD w6 .x29 .x12 0#12 hf hv
                            rw [hpw6, hx12_6, add_zero_imm, hmw6, hmem5V j hjLt] at hst
                            simpa [show (CODE_BASE + 336#64) + 4#64 = CODE_BASE + 340#64 by decide] using hst) (by decide)
                          rw [hcw6] at hcw7; rw [hmw6] at hmw7; rw [hcow6] at hcow7
                          have hst7 : stepN 7 s = some w7 := by
                            rw [stepN_cons 6 s w1 hw1, stepN_cons 5 w1 w2 hw2, stepN_cons 4 w2 w3 hw3, stepN_cons 3 w3 w4 hw4,
                                stepN_cons 2 w4 w5 hw5, stepN_cons 1 w5 w6 hw6, stepN_cons 0 w6 w7 hw7]; rfl
                          -- Inst 85..86 -> idx 87 (PC+348): BNE x28, x7, 8; ADDI x29, x15, 0
                          have hjoin87 : ∃ stJ sJ, stepN stJ w7 = some sJ ∧ sJ.pc = CODE_BASE + 348#64 ∧
                              sJ.code = loadWords CODE_BASE candidateWords ∧ sJ.mem = w7.mem ∧
                              (∀ r, r ≠ .x29 → sJ.getReg r = w7.getReg r) ∧
                              sJ.cost.le (w7.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 }) := by
                            have hx28_7 : w7.getReg .x28 = BitVec.ofNat 64 j := by
                              simp [hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx28]
                            have hx7_7 : w7.getReg .x7 = BitVec.ofNat 64 pos := by
                              simp [hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx7]
                            by_cases hjeq : j = pos
                            · have hneF : (w7.getReg .x28 != w7.getReg .x7) = false := by rw [hx28_7, hx7_7, hjeq]; simp
                              obtain ⟨w8, hw8, hpw8, hcw8, hmw8, hcow8, hrw8⟩ := mk_step_pc (by
                                have hf : w7.code w7.pc = some (encode (.BNE .x28 .x7 8#13)) := by
                                  rw [hcw7, hpw7]; exact fetch_at 85 (.BNE .x28 .x7 8#13) rfl (by decide)
                                have hst := step_BNE w7 .x28 .x7 8#13 hf rfl (fun _ => by rw [hpw7]; decide)
                                rw [hneF, hpw7] at hst; simpa [show (CODE_BASE + 340#64) + 4#64 = CODE_BASE + 344#64 by decide] using hst)
                              rw [hcw7] at hcw8
                              obtain ⟨w9, hw9, hpw9, hcw9, hmw9, hcow9, hrw9⟩ := mk_step_reg (by
                                have hf : w8.code w8.pc = some (encode (.ADDI .x29 .x15 0#12)) := by
                                  rw [hcw8, hpw8]; exact fetch_at 86 (.ADDI .x29 .x15 0#12) rfl (by decide)
                                have hst := step_ADDI w8 .x29 .x15 0#12 hf
                                rw [hpw8, add_zero_imm] at hst; simpa [show (CODE_BASE + 344#64) + 4#64 = CODE_BASE + 348#64 by decide] using hst) (by decide)
                              rw [hcw8] at hcw9; rw [hmw8] at hmw9; rw [hcow8] at hcow9
                              refine ⟨2, w9, by rw [stepN_cons 1 w7 w8 hw8, stepN_cons 0 w8 w9 hw9]; rfl,
                                hpw9, hcw9, hmw9, fun r hr => by rw [hrw9 r, hrw8 r]; simp [hr],
                                by rw [hcow9]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
                            · have hneT : (w7.getReg .x28 != w7.getReg .x7) = true := by
                                rw [hx28_7, hx7_7]; simp only [bne_iff_ne]
                                intro heq; apply hjeq
                                have hn := congrArg BitVec.toNat heq
                                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
                                exact hn
                              obtain ⟨w8, hw8, hpw8, hcw8, hmw8, hcow8, hrw8⟩ := mk_step_pc (by
                                have hf : w7.code w7.pc = some (encode (.BNE .x28 .x7 8#13)) := by
                                  rw [hcw7, hpw7]; exact fetch_at 85 (.BNE .x28 .x7 8#13) rfl (by decide)
                                have hst := step_BNE w7 .x28 .x7 8#13 hf rfl (fun _ => by rw [hpw7]; decide)
                                rw [hneT, hpw7] at hst
                                simpa [show (CODE_BASE + 340#64) + BitVec.signExtend 64 8#13 = CODE_BASE + 348#64 by decide] using hst)
                              rw [hcw7] at hcw8
                              refine ⟨1, w8, by rw [stepN_cons 0 w7 w8 hw8]; rfl, hpw8, hcw8, hmw8,
                                fun r _ => hrw8 r, by rw [hcow8]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
                          obtain ⟨stJ, sJ, hsJ, hpJ, hcJ, hmJ, hrJ, hcoJ⟩ := hjoin87
                          -- Inst 87..90: ADD x12 x31 x30; SD x29 0(x12); ADDI x28 x28 1; BLTU x28 x11 -48
                          obtain ⟨v1, hv1, hpv1, hcv1, hmv1, hcov1, hrv1⟩ := mk_step_reg (by
                            have hf : sJ.code sJ.pc = some (encode (.ADD .x12 .x31 .x30)) := by
                              rw [hcJ, hpJ]; exact fetch_at 87 (.ADD .x12 .x31 .x30) rfl (by decide)
                            have hst := step_ADD sJ .x12 .x31 .x30 hf
                            rw [hpJ, hrJ .x31 (by decide), hrJ .x30 (by decide), hrw7 .x31, hrw7 .x30,
                                hrw6 .x31, hrw6 .x30, hrw5 .x31, hrw5 .x30, hrw4 .x31, hrw4 .x30,
                                hrw3 .x31, hrw3 .x30, hrw2 .x31, hrw2 .x30, hrw1 .x31, hrw1 .x30] at hst
                            simp only [reduceCtorEq, ↓reduceIte, hx31, addr_add_ofNat OUT_BASE (16 + 8 * ks.length) (8 * j) (by omega)] at hst
                            simpa [show (CODE_BASE + 348#64) + 4#64 = CODE_BASE + 352#64 by decide] using hst) (by decide)
                          rw [hcJ] at hcv1
                          obtain ⟨v2, hv2, hpv2, hcv2, hmv2, hcov2, hrv2⟩ := mk_step_mem (by
                            have hf : v1.code v1.pc = some (encode (.SD .x12 .x29 0#12)) := by
                              rw [hcv1, hpv1]; exact fetch_at 88 (.SD .x12 .x29 0#12) rfl (by decide)
                            have had : v1.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * ks.length + 8 * j) := by
                              rw [hrv1 .x12]; simp only [↓reduceIte, add_zero_imm]
                            have hv : isValidAlignedAddr (v1.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                              rw [had]; exact outBase_valid_dword (16 + 8 * ks.length + 8 * j) (by omega) (by omega)
                            have hst := step_SD v1 .x12 .x29 0#12 hf hv
                            rw [hpv1, had] at hst; simpa [show (CODE_BASE + 352#64) + 4#64 = CODE_BASE + 356#64 by decide] using hst)
                          rw [hcv1] at hcv2; rw [hcov1] at hcov2
                          have hmemV2K : ∀ i (hi : i < ks.length), readDword v2.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                            intro i hi; rw [hmv2, readDword_inBase_after_write_outBase _ i (16 + 8 * ks.length + 8 * j) _ (by omega) (by omega), hmv1, hmJ, hmw7]; exact hmem5K i hi
                          have hmemV2V : ∀ i (hi : i < ks.length), readDword v2.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                            intro i hi; rw [hmv2, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * ks.length + 8 * j) _ (by omega) (by omega), hmv1, hmJ, hmw7]; exact hmem5V i hi
                          obtain ⟨v3, hv3, hpv3, hcv3, hmv3, hcov3, hrv3⟩ := mk_step_reg (by
                            have hf : v2.code v2.pc = some (encode (.ADDI .x28 .x28 1#12)) := by
                              rw [hcv2, hpv2]; exact fetch_at 89 (.ADDI .x28 .x28 1#12) rfl (by decide)
                            have hx28_2 : v2.getReg .x28 = BitVec.ofNat 64 j := by
                              rw [hrv2 .x28, hrv1 .x28]; simp only [reduceCtorEq, ↓reduceIte, hrJ .x28 (by decide)]
                              simp [hrw7, hrw6, hrw5, hrw4, hrw3, hrw2, hrw1, hx28]
                            have hst := step_ADDI v2 .x28 .x28 1#12 hf
                            rw [hpv2, hx28_2, ofNat_add_1 j (by omega)] at hst
                            simpa [show (CODE_BASE + 356#64) + 4#64 = CODE_BASE + 360#64 by decide] using hst) (by decide)
                          rw [hcv2] at hcv3; rw [hcov2] at hcov3
                          have hregV3 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → v3.getReg r = s.getReg r := by
                            intro r a b c d
                            rw [hrv3 r, hrv2 r, hrv1 r]; simp only [a, b, ↓reduceIte]
                            rw [hrJ r c, hrw7 r, hrw6 r, hrw5 r, hrw4 r, hrw3 r, hrw2 r, hrw1 r]; simp [a, c, d]
                          have hult90 : BitVec.ult (v3.getReg .x28) (v3.getReg .x11) = decide (j + 1 < ks.length) := by
                            rw [hrv3 .x28, hregV3 .x11 (by decide) (by decide) (by decide) (by decide), hx11]
                            simp only [↓reduceIte]; exact ult_ofNat (j + 1) ks.length (by omega) (by omega)
                          cases rem' with
                          | zero =>
                            have hEnd : ¬ (j + 1 < ks.length) := by omega
                            obtain ⟨v4, hv4, hpv4, hcv4, _, hcov4, hrv4⟩ := mk_step_pc (by
                              have hf : v3.code v3.pc = some (encode (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48)))) := by
                                rw [hcv3, hpv3]; exact fetch_at 90 (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
                              have hst := step_BLTU v3 .x28 .x11 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpv3]; decide)
                              rw [hult90, hpv3] at hst; simp [hEnd] at hst
                              simpa [show (CODE_BASE + 360#64) + 4#64 = CODE_BASE + 364#64 by decide] using hst)
                            rw [hcv3] at hcv4; rw [hcov3] at hcov4
                            refine ⟨7 + stJ + 4, v4,
                              stepN_trans (stepN_trans hst7 hsJ) (by rw [stepN_cons 3 sJ v1 hv1, stepN_cons 2 v1 v2 hv2, stepN_cons 1 v2 v3 hv3, stepN_cons 0 v3 v4 hv4]; rfl),
                              hpv4, hcv4,
                              by rw [hrv4 .x1, hregV3 .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1,
                              by rw [hrv4 .x11, hregV3 .x11 (by decide) (by decide) (by decide) (by decide)]; exact hx11, ?_⟩
                            rw [hcov4]
                            have h1 := hcoJ.1; have h2 := hcoJ.2.1; have h3 := hcoJ.2.2.1; have h4 := hcoJ.2.2.2
                            rw [hcow7] at h1 h2 h3 h4
                            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 ⊢ <;> omega
                          | succ rem'' =>
                            have hCont : j + 1 < ks.length := by omega
                            obtain ⟨v4, hv4, hpv4, hcv4, hmv4, hcov4, hrv4⟩ := mk_step_pc (by
                              have hf : v3.code v3.pc = some (encode (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48)))) := by
                                rw [hcv3, hpv3]; exact fetch_at 90 (.BLTU .x28 .x11 (BitVec.ofNat 13 (8192 - 48))) rfl (by decide)
                              have hst := step_BLTU v3 .x28 .x11 (BitVec.ofNat 13 (8192 - 48)) hf rfl (fun _ => by rw [hpv3]; decide)
                              rw [hult90, hpv3] at hst; simp [hCont] at hst
                              simpa [show (CODE_BASE + 360#64) + BitVec.signExtend 64 (BitVec.ofNat 13 (8192 - 48)) = CODE_BASE + 312#64 by decide] using hst)
                            rw [hcv3] at hcv4; rw [hcov3] at hcov4
                            obtain ⟨stR, sR, hsR, hpR, hcR, hx1R, hx11R, hcoR⟩ :=
                              ih v4 (j + 1) (by omega) (by omega) hcv4 hpv4
                                (by rw [hrv4 .x1, hregV3 .x1 (by decide) (by decide) (by decide) (by decide)]; exact hx1)
                                (by rw [hrv4 .x6, hregV3 .x6 (by decide) (by decide) (by decide) (by decide)]; exact hx6)
                                (by rw [hrv4 .x7, hregV3 .x7 (by decide) (by decide) (by decide) (by decide)]; exact hx7)
                                (by rw [hrv4 .x9, hregV3 .x9 (by decide) (by decide) (by decide) (by decide)]; exact hx9)
                                (by rw [hrv4 .x10, hregV3 .x10 (by decide) (by decide) (by decide) (by decide)]; exact hx10)
                                (by rw [hrv4 .x11, hregV3 .x11 (by decide) (by decide) (by decide) (by decide)]; exact hx11)
                                (by rw [hrv4 .x15, hregV3 .x15 (by decide) (by decide) (by decide) (by decide)]; exact hx15)
                                (by rw [hrv4 .x28, hrv3 .x28]; rfl)
                                (by rw [hrv4 .x31, hregV3 .x31 (by decide) (by decide) (by decide) (by decide)]; exact hx31)
                                (by intro i hi; rw [hmv4, hmv3]; exact hmemV2K i hi)
                                (by intro i hi; rw [hmv4, hmv3]; exact hmemV2V i hi)
                            refine ⟨7 + stJ + 4 + stR, sR,
                              stepN_trans (stepN_trans (stepN_trans hst7 hsJ) (by rw [stepN_cons 3 sJ v1 hv1, stepN_cons 2 v1 v2 hv2, stepN_cons 1 v2 v3 hv3, stepN_cons 0 v3 v4 hv4]; rfl)) hsR,
                              hpR, hcR, hx1R, hx11R, ?_⟩
                            have h1 := hcoR.1; have h2 := hcoR.2.1; have h3 := hcoR.2.2.1; have h4 := hcoR.2.2.2
                            rw [hcov4] at h1 h2 h3 h4
                            have h5 := hcoJ.1; have h6 := hcoJ.2.1; have h7 := hcoJ.2.2.1; have h8 := hcoJ.2.2.2
                            rw [hcow7] at h5 h6 h7 h8
                            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;> omega
                      obtain ⟨stO, sO, hsO, hpO, hcO, hx1O, hx11O, hcoO⟩ :=
                        howLoop ks.length u6 0 (by omega) (by omega) hcu6 hpu6
                          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx1F])
                          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx6F])
                          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx7F])
                          (by simp [hru6, hru5, hru4])
                          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx10F])
                          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx11F])
                          (by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx15F])
                          (by rw [hru6 .x28]; rfl)
                          (by simp [hru6, hru5]) hmemU6K hmemU6V
                      -- Epilogue idx 91..93: ADDI x10 x11 0; ADDI x11 x0 0; ret
                      obtain ⟨e1, he1, hpe1, hce1, _, hcoe1, hre1⟩ := mk_step_reg (by
                        have hf : sO.code sO.pc = some (encode (.ADDI .x10 .x11 0#12)) := by
                          rw [hcO, hpO]; exact fetch_at 91 (.ADDI .x10 .x11 0#12) rfl (by decide)
                        have hst := step_ADDI sO .x10 .x11 0#12 hf
                        rw [hpO, hx11O, add_zero_imm] at hst
                        simpa [show (CODE_BASE + 364#64) + 4#64 = CODE_BASE + 368#64 by decide] using hst) (by decide)
                      rw [hcO] at hce1
                      obtain ⟨e2, he2, hpe2, hce2, _, hcoe2, hre2⟩ := mk_step_reg (by
                        have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                          rw [hce1, hpe1]; exact fetch_at 92 (.ADDI .x11 .x0 0#12) rfl (by decide)
                        have hst := step_ADDI e1 .x11 .x0 0#12 hf
                        rw [hpe1] at hst
                        simpa [show (CODE_BASE + 368#64) + 4#64 = CODE_BASE + 372#64 by decide,
                               show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                      rw [hce1] at hce2; rw [hcoe1] at hcoe2
                      obtain ⟨e3, he3, hpe3, _, _, hcoe3, hre3⟩ := mk_step_ret (by
                        have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                          rw [hce2, hpe2]; exact fetch_at 93 (.JALR .x0 .x1 0#12) rfl (by decide)
                        have hx1_2 : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1O]
                        have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
                        rw [hx1_2] at hst
                        simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
                      rw [hcoe2] at hcoe3
                      refine ⟨(4 + stF) + 6 + stO + 3, e3,
                        stepN_trans (stepN_trans (stepN_trans hproF (by rw [stepN_cons 5 sF u1 hu1, stepN_cons 4 u1 u2 hu2, stepN_cons 3 u2 u3 hu3, stepN_cons 2 u3 u4 hu4, stepN_cons 1 u4 u5 hu5, stepN_cons 0 u5 u6 hu6]; rfl)) hsO)
                          (by rw [stepN_cons 2 sO e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl),
                        hpe3, ?_, ?_⟩
                      · rw [hsz, hcoe3]
                        have h1 := hcoO.1; have h2 := hcoO.2.1; have h3 := hcoO.2.2.1; have h4 := hcoO.2.2.2
                        rw [hcou6] at h1 h2 h3 h4
                        have h5 := hcoF.1; have h6 := hcoF.2.1; have h7 := hcoF.2.2.1; have h8 := hcoF.2.2.2
                        rw [hc4eq] at h5 h6 h7 h8
                        refine ⟨?_, ?_, ?_, ?_⟩ <;>
                          (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢; omega)
                      · have hx10E : e3.getReg .x10 = BitVec.ofNat 64 ks.length := by rw [hre3, hre2]; simp [hre1]
                        have hx11E : e3.getReg .x11 = 0#64 := by rw [hre3, hre2]; rfl
                        have hKLt : ks.length < 2 ^ 64 := by omega
                        simp only [hx11E, beq_self_eq_true, ↓reduceIte, hx10E, wordToCanonVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKLt]
                        refine ⟨rfl, rfl, rfl, mkMapEnv ks vs opW keyW valW, rfl, ?_⟩
                        refine ⟨(eval_accept_map_iff ks vs opW keyW valW hLenK).mpr (by simp [hopNe0]; right; exact ⟨pos, hposLt, hHit⟩),
                                eval_ensure_map_insert ks vs opW keyW valW ks.length hLenK hopNe0 (Or.inl ⟨⟨pos, hposLt, hHit⟩, rfl⟩)⟩
                  · -- NOT FOUND (idx 11: BNE x13, x0, +24 -> insert_fresh idx 17)
                    by_cases hop0 : opW = 0#64
                    · -- Lookup MISS -> reject (idx 11 -> 12..16)
                      have hne11 : (sF.getReg .x13 != sF.getReg .x0) = false := by rw [hx13F, hop0]; rfl
                      obtain ⟨u1, hu1, hpu1, hcu1, _, hcou1, hru1⟩ := mk_step_pc (by
                        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 24#13)) := by
                          rw [hcF, hpF]; exact fetch_at 11 (.BNE .x13 .x0 24#13) rfl (by decide)
                        have hst := step_BNE sF .x13 .x0 24#13 hf rfl (fun _ => by rw [hpF]; decide)
                        rw [hne11, hpF] at hst; simpa [show (CODE_BASE + 44#64) + 4#64 = CODE_BASE + 48#64 by decide] using hst)
                      rw [hcF] at hcu1
                      obtain ⟨u2, hu2, hpu2, hcu2, _, hcou2, hru2⟩ := mk_step_reg (by
                        have hf : u1.code u1.pc = some (encode (.ADDI .x10 .x0 0#12)) := by
                          rw [hcu1, hpu1]; exact fetch_at 12 (.ADDI .x10 .x0 0#12) rfl (by decide)
                        have hst := step_ADDI u1 .x10 .x0 0#12 hf
                        rw [hpu1] at hst; simpa [show (CODE_BASE + 48#64) + 4#64 = CODE_BASE + 52#64 by decide, show u1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                      rw [hcu1] at hcu2; rw [hcou1] at hcou2
                      obtain ⟨u3, hu3, hpu3, hcu3, _, hcou3, hru3⟩ := mk_step_reg (by
                        have hf : u2.code u2.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
                          rw [hcu2, hpu2]; exact fetch_at 13 (.ADDI .x11 .x0 1#12) rfl (by decide)
                        have hst := step_ADDI u2 .x11 .x0 1#12 hf
                        rw [hpu2] at hst; simpa [show (CODE_BASE + 52#64) + 4#64 = CODE_BASE + 56#64 by decide, show u2.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
                      rw [hcu2] at hcu3; rw [hcou2] at hcou3
                      obtain ⟨u4, hu4, hpu4, hcu4, _, hcou4, hru4⟩ := mk_step_mem (by
                        have hf : u3.code u3.pc = some (encode (.SD .x16 .x11 0#12)) := by
                          rw [hcu3, hpu3]; exact fetch_at 14 (.SD .x16 .x11 0#12) rfl (by decide)
                        have hv : isValidAlignedAddr (u3.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                          simp [hru3, hru2, hru1, hx16F, add_zero_imm]; exact outBase_valid_dword 0 (by decide) (by decide)
                        have hst := step_SD u3 .x16 .x11 0#12 hf hv
                        rw [hpu3] at hst; simpa [show (CODE_BASE + 56#64) + 4#64 = CODE_BASE + 60#64 by decide] using hst)
                      rw [hcu3] at hcu4; rw [hcou3] at hcou4
                      obtain ⟨u5, hu5, hpu5, hcu5, _, hcou5, hru5⟩ := mk_step_mem (by
                        have hf : u4.code u4.pc = some (encode (.SD .x16 .x10 8#12)) := by
                          rw [hcu4, hpu4]; exact fetch_at 15 (.SD .x16 .x10 8#12) rfl (by decide)
                        have hv : isValidAlignedAddr (u4.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                          simp [hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
                        have hst := step_SD u4 .x16 .x10 8#12 hf hv
                        rw [hpu4] at hst; simpa [show (CODE_BASE + 60#64) + 4#64 = CODE_BASE + 64#64 by decide] using hst)
                      rw [hcu4] at hcu5; rw [hcou4] at hcou5
                      obtain ⟨u6, hu6, hpu6, _, _, hcou6, hru6⟩ := mk_step_ret (by
                        have hf : u5.code u5.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                          rw [hcu5, hpu5]; exact fetch_at 16 (.JALR .x0 .x1 0#12) rfl (by decide)
                        have hx1_5 : u5.getReg .x1 = HALT_ADDR := by simp [hru5, hru4, hru3, hru2, hru1, hx1F]
                        have hst := step_JALR u5 .x0 .x1 0#12 hf (by rw [hx1_5]; decide)
                        rw [hx1_5] at hst
                        simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
                      rw [hcou5] at hcou6
                      refine ⟨(4 + stF) + 6, u6,
                        stepN_trans hproF (by rw [stepN_cons 5 sF u1 hu1, stepN_cons 4 u1 u2 hu2, stepN_cons 3 u2 u3 hu3, stepN_cons 2 u3 u4 hu4, stepN_cons 1 u4 u5 hu5, stepN_cons 0 u5 u6 hu6]; rfl),
                        hpu6, ?_, ?_⟩
                      · rw [hsz, hcou6]
                        have h1 := hcoF.1; have h2 := hcoF.2.1; have h3 := hcoF.2.2.1; have h4 := hcoF.2.2.2
                        rw [hc4eq] at h1 h2 h3 h4
                        refine ⟨?_, ?_, ?_, ?_⟩ <;>
                          (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
                      · have hx11U : u6.getReg .x11 = 1#64 := by simp [hru6, hru5, hru4, hru3]
                        subst hop0
                        simp only [hx11U, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                        refine ⟨rfl, rfl, rfl, mkMapEnv ks vs 0#64 keyW valW, rfl, ?_⟩
                        intro hAcc
                        have hHas := (eval_accept_map_iff ks vs 0#64 keyW valW hLenK).mp hAcc
                        simp at hHas
                        exact hNoMem hHas
                    · -- INSERT FRESH (opW != 0, idx 11 -> 17)
                      have hne11 : (sF.getReg .x13 != sF.getReg .x0) = true := by rw [hx13F]; simp [hop0]
                      have hopNe0 : opW.toNat ≠ 0 := fun h => hop0 (BitVec.eq_of_toNat_eq h)
                      obtain ⟨u1, hu1, hpu1, hcu1, hmu1, hcou1, hru1⟩ := mk_step_pc (by
                        have hf : sF.code sF.pc = some (encode (.BNE .x13 .x0 24#13)) := by
                          rw [hcF, hpF]; exact fetch_at 11 (.BNE .x13 .x0 24#13) rfl (by decide)
                        have hst := step_BNE sF .x13 .x0 24#13 hf rfl (fun _ => by rw [hpF]; decide)
                        rw [hne11, hpF] at hst
                        simpa [show (CODE_BASE + 44#64) + BitVec.signExtend 64 24#13 = CODE_BASE + 68#64 by decide] using hst)
                      rw [hcF] at hcu1
                      obtain ⟨u2, hu2, hpu2, hcu2, hmu2, hcou2, hru2⟩ := mk_step_reg (by
                        have hf : u1.code u1.pc = some (encode (.ADDI .x30 .x0 256#12)) := by
                          rw [hcu1, hpu1]; exact fetch_at 17 (.ADDI .x30 .x0 256#12) rfl (by decide)
                        have hst := step_ADDI u1 .x30 .x0 256#12 hf
                        rw [hpu1] at hst
                        simpa [show (CODE_BASE + 68#64) + 4#64 = CODE_BASE + 72#64 by decide,
                               show u1.getReg .x0 + BitVec.signExtend 64 256#12 = 256#64 by simp] using hst) (by decide)
                      rw [hcu1] at hcu2; rw [hmu1] at hmu2; rw [hcou1] at hcou2
                      have hult18 : BitVec.ult (u2.getReg .x11) (u2.getReg .x30) = decide (ks.length < 256) := by
                        rw [hru2 .x11, hru2 .x30]; simp only [reduceCtorEq, ↓reduceIte, hru1, hx11F]
                        exact ult_ofNat ks.length 256 (by omega) (by decide)
                      by_cases hFull : ks.length = 256
                      · -- FULL CAPACITY REJECT AT 257 (idx 18 -> 59..63)
                        have hnl : ¬ (ks.length < 256) := by omega
                        obtain ⟨u3, hu3, hpu3, hcu3, _, hcou3, hru3⟩ := mk_step_pc (by
                          have hf : u2.code u2.pc = some (encode (.BGEU .x11 .x30 164#13)) := by
                            rw [hcu2, hpu2]; exact fetch_at 18 (.BGEU .x11 .x30 164#13) rfl (by decide)
                          have hst := step_BGEU u2 .x11 .x30 164#13 hf rfl (fun _ => by rw [hpu2]; decide)
                          rw [hult18, hpu2] at hst; simp [hnl] at hst
                          simpa [show (CODE_BASE + 72#64) + BitVec.signExtend 64 164#13 = CODE_BASE + 236#64 by decide] using hst)
                        rw [hcu2] at hcu3; rw [hcou2] at hcou3
                        obtain ⟨u4, hu4, hpu4, hcu4, _, hcou4, hru4⟩ := mk_step_reg (by
                          have hf : u3.code u3.pc = some (encode (.ADDI .x10 .x0 256#12)) := by
                            rw [hcu3, hpu3]; exact fetch_at 59 (.ADDI .x10 .x0 256#12) rfl (by decide)
                          have hst := step_ADDI u3 .x10 .x0 256#12 hf
                          rw [hpu3] at hst; simpa [show (CODE_BASE + 236#64) + 4#64 = CODE_BASE + 240#64 by decide, show u3.getReg .x0 + BitVec.signExtend 64 256#12 = 256#64 by simp] using hst) (by decide)
                        rw [hcu3] at hcu4; rw [hcou3] at hcou4
                        obtain ⟨u5, hu5, hpu5, hcu5, _, hcou5, hru5⟩ := mk_step_reg (by
                          have hf : u4.code u4.pc = some (encode (.ADDI .x11 .x0 1#12)) := by
                            rw [hcu4, hpu4]; exact fetch_at 60 (.ADDI .x11 .x0 1#12) rfl (by decide)
                          have hst := step_ADDI u4 .x11 .x0 1#12 hf
                          rw [hpu4] at hst; simpa [show (CODE_BASE + 240#64) + 4#64 = CODE_BASE + 244#64 by decide, show u4.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 by simp] using hst) (by decide)
                        rw [hcu4] at hcu5; rw [hcou4] at hcou5
                        obtain ⟨u6, hu6, hpu6, hcu6, _, hcou6, hru6⟩ := mk_step_mem (by
                          have hf : u5.code u5.pc = some (encode (.SD .x16 .x11 0#12)) := by
                            rw [hcu5, hpu5]; exact fetch_at 61 (.SD .x16 .x11 0#12) rfl (by decide)
                          have hv : isValidAlignedAddr (u5.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                            simp [hru5, hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 0 (by decide) (by decide)
                          have hst := step_SD u5 .x16 .x11 0#12 hf hv
                          rw [hpu5] at hst; simpa [show (CODE_BASE + 244#64) + 4#64 = CODE_BASE + 248#64 by decide] using hst)
                        rw [hcu5] at hcu6; rw [hcou5] at hcou6
                        obtain ⟨u7, hu7, hpu7, hcu7, _, hcou7, hru7⟩ := mk_step_mem (by
                          have hf : u6.code u6.pc = some (encode (.SD .x16 .x10 8#12)) := by
                            rw [hcu6, hpu6]; exact fetch_at 62 (.SD .x16 .x10 8#12) rfl (by decide)
                          have hv : isValidAlignedAddr (u6.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                            simp [hru6, hru5, hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
                          have hst := step_SD u6 .x16 .x10 8#12 hf hv
                          rw [hpu6] at hst; simpa [show (CODE_BASE + 248#64) + 4#64 = CODE_BASE + 252#64 by decide] using hst)
                        rw [hcu6] at hcu7; rw [hcou6] at hcou7
                        obtain ⟨u8, hu8, hpu8, _, _, hcou8, hru8⟩ := mk_step_ret (by
                          have hf : u7.code u7.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                            rw [hcu7, hpu7]; exact fetch_at 63 (.JALR .x0 .x1 0#12) rfl (by decide)
                          have hx1_7 : u7.getReg .x1 = HALT_ADDR := by simp [hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F]
                          have hst := step_JALR u7 .x0 .x1 0#12 hf (by rw [hx1_7]; decide)
                          rw [hx1_7] at hst
                          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
                        rw [hcou7] at hcou8
                        refine ⟨(4 + stF) + 8, u8,
                          stepN_trans hproF (by rw [stepN_cons 7 sF u1 hu1, stepN_cons 6 u1 u2 hu2, stepN_cons 5 u2 u3 hu3,
                                                    stepN_cons 4 u3 u4 hu4, stepN_cons 3 u4 u5 hu5, stepN_cons 2 u5 u6 hu6,
                                                    stepN_cons 1 u6 u7 hu7, stepN_cons 0 u7 u8 hu8]; rfl),
                          hpu8, ?_, ?_⟩
                        · rw [hsz, hcou8]
                          have h1 := hcoF.1; have h2 := hcoF.2.1; have h3 := hcoF.2.2.1; have h4 := hcoF.2.2.2
                          rw [hc4eq] at h1 h2 h3 h4
                          refine ⟨?_, ?_, ?_, ?_⟩ <;>
                            (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
                        · have hx11U : u8.getReg .x11 = 1#64 := by simp [hru8, hru7, hru6, hru5]
                          simp only [hx11U, show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                          refine ⟨rfl, rfl, rfl, mkMapEnv ks vs opW keyW valW, rfl, ?_⟩
                          intro hAcc
                          have hOr := (eval_accept_map_iff ks vs opW keyW valW hLenK).mp hAcc
                          simp only [hopNe0] at hOr
                          rcases hOr with hlt | hmem
                          · omega
                          · exact hNoMem hmem
                      · -- INSERT FRESH WITH SPACE (ks.length < 256, idx 18 -> 19..58)
                        have hLt256 : ks.length < 256 := by omega
                        obtain ⟨u3, hu3, hpu3, hcu3, hmu3, hcou3, hru3⟩ := mk_step_pc (by
                          have hf : u2.code u2.pc = some (encode (.BGEU .x11 .x30 164#13)) := by
                            rw [hcu2, hpu2]; exact fetch_at 18 (.BGEU .x11 .x30 164#13) rfl (by decide)
                          have hst := step_BGEU u2 .x11 .x30 164#13 hf rfl (fun _ => by rw [hpu2]; decide)
                          rw [hult18, hpu2] at hst; simp [hLt256] at hst
                          simpa [show (CODE_BASE + 72#64) + 4#64 = CODE_BASE + 76#64 by decide] using hst)
                        rw [hcu2] at hcu3; rw [hmu2] at hmu3; rw [hcou2] at hcou3
                        -- Inst 19..25: setup new_n, out_keys, out_vals, j=0
                        obtain ⟨u4, hu4, hpu4, hcu4, hmu4, hcou4, hru4⟩ := mk_step_reg (by
                          have hf : u3.code u3.pc = some (encode (.ADDI .x8 .x11 1#12)) := by
                            rw [hcu3, hpu3]; exact fetch_at 19 (.ADDI .x8 .x11 1#12) rfl (by decide)
                          have hx11_3 : u3.getReg .x11 = BitVec.ofNat 64 ks.length := by simp [hru3, hru2, hru1, hx11F]
                          have hst := step_ADDI u3 .x8 .x11 1#12 hf
                          rw [hpu3, hx11_3, ofNat_add_1 ks.length (by omega)] at hst
                          simpa [show (CODE_BASE + 76#64) + 4#64 = CODE_BASE + 80#64 by decide] using hst) (by decide)
                        rw [hcu3] at hcu4; rw [hmu3] at hmu4; rw [hcou3] at hcou4
                        obtain ⟨u5, hu5, hpu5, hcu5, hmu5, hcou5, hru5⟩ := mk_step_mem (by
                          have hf : u4.code u4.pc = some (encode (.SD .x16 .x0 0#12)) := by
                            rw [hcu4, hpu4]; exact fetch_at 20 (.SD .x16 .x0 0#12) rfl (by decide)
                          have hv : isValidAlignedAddr (u4.getReg .x16 + BitVec.signExtend 64 0#12) 8 = true := by
                            simp [hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 0 (by decide) (by decide)
                          have hst := step_SD u4 .x16 .x0 0#12 hf hv
                          rw [hpu4] at hst; simpa [show (CODE_BASE + 80#64) + 4#64 = CODE_BASE + 84#64 by decide] using hst)
                        rw [hcu4] at hcu5; rw [hcou4] at hcou5
                        obtain ⟨u6, hu6, hpu6, hcu6, hmu6, hcou6, hru6⟩ := mk_step_mem (by
                          have hf : u5.code u5.pc = some (encode (.SD .x16 .x8 8#12)) := by
                            rw [hcu5, hpu5]; exact fetch_at 21 (.SD .x16 .x8 8#12) rfl (by decide)
                          have hv : isValidAlignedAddr (u5.getReg .x16 + BitVec.signExtend 64 8#12) 8 = true := by
                            simp [hru5, hru4, hru3, hru2, hru1, hx16F]; exact outBase_valid_dword 8 (by decide) (by decide)
                          have hst := step_SD u5 .x16 .x8 8#12 hf hv
                          rw [hpu5] at hst; simpa [show (CODE_BASE + 84#64) + 4#64 = CODE_BASE + 88#64 by decide] using hst)
                        rw [hcu5] at hcu6; rw [hcou5] at hcou6
                        obtain ⟨u7, hu7, hpu7, hcu7, hmu7, hcou7, hru7⟩ := mk_step_reg (by
                          have hf : u6.code u6.pc = some (encode (.ADDI .x9 .x16 16#12)) := by
                            rw [hcu6, hpu6]; exact fetch_at 22 (.ADDI .x9 .x16 16#12) rfl (by decide)
                          have hx16_6 : u6.getReg .x16 = OUT_BASE := by simp [hru6, hru5, hru4, hru3, hru2, hru1, hx16F]
                          have hst := step_ADDI u6 .x9 .x16 16#12 hf
                          rw [hpu6, hx16_6] at hst
                          simpa [show (CODE_BASE + 88#64) + 4#64 = CODE_BASE + 92#64 by decide,
                                 show OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 16 by decide] using hst) (by decide)
                        rw [hcu6] at hcu7; rw [hcou6] at hcou7
                        obtain ⟨u8, hu8, hpu8, hcu8, hmu8, hcou8, hru8⟩ := mk_step_reg (by
                          have hf : u7.code u7.pc = some (encode (.SLLI .x30 .x8 3#6)) := by
                            rw [hcu7, hpu7]; exact fetch_at 23 (.SLLI .x30 .x8 3#6) rfl (by decide)
                          have hx8_7 : u7.getReg .x8 = BitVec.ofNat 64 (ks.length + 1) := by simp [hru7, hru6, hru5, hru4]
                          have hst := step_SLLI u7 .x30 .x8 3#6 hf
                          rw [hpu7, hx8_7, shl3_ofNat (ks.length + 1) (by omega)] at hst
                          simpa [show (CODE_BASE + 92#64) + 4#64 = CODE_BASE + 96#64 by decide] using hst) (by decide)
                        rw [hcu7] at hcu8; rw [hmu7] at hmu8; rw [hcou7] at hcou8
                        obtain ⟨u9, hu9, hpu9, hcu9, hmu9, hcou9, hru9⟩ := mk_step_reg (by
                          have hf : u8.code u8.pc = some (encode (.ADD .x31 .x9 .x30)) := by
                            rw [hcu8, hpu8]; exact fetch_at 24 (.ADD .x31 .x9 .x30) rfl (by decide)
                          have hst := step_ADD u8 .x31 .x9 .x30 hf
                          rw [hpu8, hru8 .x9, hru8 .x30] at hst
                          simp only [reduceCtorEq, ↓reduceIte, hru7, addr_add_ofNat OUT_BASE 16 (8 * (ks.length + 1)) (by omega)] at hst
                          simpa [show (CODE_BASE + 96#64) + 4#64 = CODE_BASE + 100#64 by decide] using hst) (by decide)
                        rw [hcu8] at hcu9; rw [hmu8] at hmu9; rw [hcou8] at hcou9
                        obtain ⟨u10, hu10, hpu10, hcu10, hmu10, hcou10, hru10⟩ := mk_step_reg (by
                          have hf : u9.code u9.pc = some (encode (.ADDI .x28 .x0 0#12)) := by
                            rw [hcu9, hpu9]; exact fetch_at 25 (.ADDI .x28 .x0 0#12) rfl (by decide)
                          have hst := step_ADDI u9 .x28 .x0 0#12 hf
                          rw [hpu9] at hst
                          simpa [show (CODE_BASE + 100#64) + 4#64 = CODE_BASE + 104#64 by decide,
                                 show u9.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                        rw [hcu9] at hcu10; rw [hmu9] at hmu10; rw [hcou9] at hcou10
                        have hstU10 : stepN 10 sF = some u10 := by
                          rw [stepN_cons 9 sF u1 hu1, stepN_cons 8 u1 u2 hu2, stepN_cons 7 u2 u3 hu3, stepN_cons 6 u3 u4 hu4,
                              stepN_cons 5 u4 u5 hu5, stepN_cons 4 u5 u6 hu6, stepN_cons 3 u6 u7 hu7, stepN_cons 2 u7 u8 hu8,
                              stepN_cons 1 u8 u9 hu9, stepN_cons 0 u9 u10 hu10]; rfl
                        have hmemU10K : ∀ i (hi : i < ks.length), readDword u10.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                          intro i hi
                          rw [hmu10, hmu6, show u5.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by simp [hru5, hru4, hru3, hru2, hru1, hx16F],
                              readDword_inBase_after_write_outBase _ i 8 _ (by omega) (by decide),
                              hmu5, show u4.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by simp [hru4, hru3, hru2, hru1, hx16F],
                              readDword_inBase_after_write_outBase _ i 0 _ (by omega) (by decide), hmu4]
                          exact hmemFK i hi
                        have hmemU10V : ∀ i (hi : i < ks.length), readDword u10.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                          intro i hi
                          rw [hmu10, hmu6, show u5.getReg .x16 + 8#64 = OUT_BASE + BitVec.ofNat 64 8 by simp [hru5, hru4, hru3, hru2, hru1, hx16F],
                              readDword_inBase_after_write_outBase _ (ks.length + i) 8 _ (by omega) (by decide),
                              hmu5, show u4.getReg .x16 = OUT_BASE + BitVec.ofNat 64 0 by simp [hru4, hru3, hru2, hru1, hx16F],
                              readDword_inBase_after_write_outBase _ (ks.length + i) 0 _ (by omega) (by decide), hmu4]
                          exact hmemFV i hi
                        -- Prefix copy (idx 26..37) -> write_new (idx 38, PC+152)
                        have hpref : ∃ stP sP, stepN stP u10 = some sP ∧ sP.pc = CODE_BASE + 152#64 ∧
                            sP.code = loadWords CODE_BASE candidateWords ∧
                            sP.cost = u10.cost + { alu := 6 * pos, mem := 4 * pos, branch := pos + 1, mulDiv := 0 } ∧
                            (∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → sP.getReg r = u10.getReg r) ∧
                            (∀ i (hi : i < ks.length), readDword sP.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi) ∧
                            (∀ i (hi : i < ks.length), readDword sP.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega)) := by
                          have hult26 : BitVec.ult (u10.getReg .x28) (u10.getReg .x7) = decide (0 < pos) := by
                            rw [hru10 .x28, hru10 .x7]; simp only [↓reduceIte, reduceCtorEq, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F]
                            exact ult_ofNat 0 pos (by decide) (by omega)
                          by_cases hpos0 : pos = 0
                          · obtain ⟨p1, hp1s, hpp1, hcp1, hmp1, hcop1, hrp1⟩ := mk_step_pc (by
                              have hf : u10.code u10.pc = some (encode (.BGEU .x28 .x7 48#13)) := by
                                rw [hcu10, hpu10]; exact fetch_at 26 (.BGEU .x28 .x7 48#13) rfl (by decide)
                              have hst := step_BGEU u10 .x28 .x7 48#13 hf rfl (fun _ => by rw [hpu10]; decide)
                              rw [hult26, hpu10, hpos0] at hst; simp at hst
                              simpa [show (CODE_BASE + 104#64) + BitVec.signExtend 64 48#13 = CODE_BASE + 152#64 by decide] using hst)
                            rw [hcu10] at hcp1
                            refine ⟨1, p1, by rw [stepN_cons 0 u10 p1 hp1s]; rfl, hpp1, hcp1,
                              by rw [hcop1, hpos0], fun r _ _ _ _ => hrp1 r,
                              by rw [hmp1]; exact hmemU10K, by rw [hmp1]; exact hmemU10V⟩
                          · have hposGt : 0 < pos := by omega
                            obtain ⟨p1, hp1s, hpp1, hcp1, hmp1, hcop1, hrp1⟩ := mk_step_pc (by
                              have hf : u10.code u10.pc = some (encode (.BGEU .x28 .x7 48#13)) := by
                                rw [hcu10, hpu10]; exact fetch_at 26 (.BGEU .x28 .x7 48#13) rfl (by decide)
                              have hst := step_BGEU u10 .x28 .x7 48#13 hf rfl (fun _ => by rw [hpu10]; decide)
                              rw [hult26, hpu10] at hst; simp [hposGt] at hst
                              simpa [show (CODE_BASE + 104#64) + 4#64 = CODE_BASE + 108#64 by decide] using hst)
                            rw [hcu10] at hcp1
                            obtain ⟨p2, hp2s, hpp2, hcp2, hcop2, hrp2, hmemP2K, hmemP2V⟩ :=
                              copy_loop_run ks vs hEqLen hLenK 27 0#12 0 .x7 pos (Or.inl ⟨rfl, rfl, rfl, rfl⟩) hposLe (16 + 8 * (ks.length + 1)) rfl
                                pos p1 0 (by omega) hposGt hcp1 hpp1
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F])
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx6F])
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4])
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7])
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx10F])
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx16F])
                                (by rw [hrp1, hru10 .x28]; rfl)
                                (by rw [hrp1]; simp [hru10, hru9])
                                (by rw [hrp1]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F])
                                (by rw [hmp1]; exact hmemU10K) (by rw [hmp1]; exact hmemU10V)
                            refine ⟨1 + 11 * pos, p2, stepN_trans (by rw [stepN_cons 0 u10 p1 hp1s]; rfl) hp2s,
                              hpp2, hcp2, by rw [hcop2, hcop1]; apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega),
                              fun r a b c d => by rw [hrp2 r a b c d, hrp1 r], hmemP2K, hmemP2V⟩
                        obtain ⟨stP, sP, hsP, hpP, hcP, hcoP, hrP, hmemPK, hmemPV⟩ := hpref
                        -- Write new (key, val) at idx 38..43 -> idx 44 (PC+176)
                        obtain ⟨w1, hw1, hpw1, hcw1, hmw1, hcow1, hrw1⟩ := mk_step_reg (by
                          have hf : sP.code sP.pc = some (encode (.SLLI .x30 .x7 3#6)) := by
                            rw [hcP, hpP]; exact fetch_at 38 (.SLLI .x30 .x7 3#6) rfl (by decide)
                          have hx7P : sP.getReg .x7 = BitVec.ofNat 64 pos := by
                            rw [hrP .x7 (by decide) (by decide) (by decide) (by decide)]
                            simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F]
                          have hst := step_SLLI sP .x30 .x7 3#6 hf
                          rw [hpP, hx7P, shl3_ofNat pos (by omega)] at hst
                          simpa [show (CODE_BASE + 152#64) + 4#64 = CODE_BASE + 156#64 by decide] using hst) (by decide)
                        rw [hcP] at hcw1
                        obtain ⟨w2, hw2, hpw2, hcw2, hmw2, hcow2, hrw2⟩ := mk_step_reg (by
                          have hf : w1.code w1.pc = some (encode (.ADD .x12 .x9 .x30)) := by
                            rw [hcw1, hpw1]; exact fetch_at 39 (.ADD .x12 .x9 .x30) rfl (by decide)
                          have hx9_1 : w1.getReg .x9 = OUT_BASE + BitVec.ofNat 64 16 := by
                            rw [hrw1 .x9]; simp only [reduceCtorEq, ↓reduceIte, hrP .x9 (by decide) (by decide) (by decide) (by decide)]
                            simp [hru10, hru9, hru8, hru7]
                          have hst := step_ADD w1 .x12 .x9 .x30 hf
                          rw [hpw1, hx9_1, hrw1 .x30] at hst
                          simp only [↓reduceIte, addr_add_ofNat OUT_BASE 16 (8 * pos) (by omega)] at hst
                          simpa [show (CODE_BASE + 156#64) + 4#64 = CODE_BASE + 160#64 by decide] using hst) (by decide)
                        rw [hcw1] at hcw2; rw [hmw1] at hmw2; rw [hcow1] at hcow2
                        obtain ⟨w3, hw3, hpw3, hcw3, hmw3, hcow3, hrw3⟩ := mk_step_mem (by
                          have hf : w2.code w2.pc = some (encode (.SD .x12 .x14 0#12)) := by
                            rw [hcw2, hpw2]; exact fetch_at 40 (.SD .x12 .x14 0#12) rfl (by decide)
                          have had : w2.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * pos) := by
                            rw [hrw2 .x12]; simp only [↓reduceIte, add_zero_imm]
                          have hv : isValidAlignedAddr (w2.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                            rw [had]; exact outBase_valid_dword (16 + 8 * pos) (by omega) (by omega)
                          have hst := step_SD w2 .x12 .x14 0#12 hf hv
                          rw [hpw2, had] at hst; simpa [show (CODE_BASE + 160#64) + 4#64 = CODE_BASE + 164#64 by decide] using hst)
                        rw [hcw2] at hcw3; rw [hcow2] at hcow3
                        obtain ⟨w4, hw4, hpw4, hcw4, hmw4, hcow4, hrw4⟩ := mk_step_reg (by
                          have hf : w3.code w3.pc = some (encode (.ADD .x12 .x31 .x30)) := by
                            rw [hcw3, hpw3]; exact fetch_at 41 (.ADD .x12 .x31 .x30) rfl (by decide)
                          have hx31_3 : w3.getReg .x31 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1)) := by
                            rw [hrw3 .x31, hrw2 .x31, hrw1 .x31]; simp only [reduceCtorEq, ↓reduceIte, hrP .x31 (by decide) (by decide) (by decide) (by decide)]
                            simp [hru10, hru9]
                          have hx30_3 : w3.getReg .x30 = BitVec.ofNat 64 (8 * pos) := by simp [hrw3, hrw2, hrw1]
                          have hst := step_ADD w3 .x12 .x31 .x30 hf
                          rw [hpw3, hx31_3, hx30_3, addr_add_ofNat OUT_BASE (16 + 8 * (ks.length + 1)) (8 * pos) (by omega)] at hst
                          simpa [show (CODE_BASE + 164#64) + 4#64 = CODE_BASE + 168#64 by decide] using hst) (by decide)
                        rw [hcw3] at hcw4; rw [hcow3] at hcow4
                        obtain ⟨w5, hw5, hpw5, hcw5, hmw5, hcow5, hrw5⟩ := mk_step_mem (by
                          have hf : w4.code w4.pc = some (encode (.SD .x12 .x15 0#12)) := by
                            rw [hcw4, hpw4]; exact fetch_at 42 (.SD .x12 .x15 0#12) rfl (by decide)
                          have had : w4.getReg .x12 + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (16 + 8 * (ks.length + 1) + 8 * pos) := by
                            rw [hrw4 .x12]; simp only [↓reduceIte, add_zero_imm]
                          have hv : isValidAlignedAddr (w4.getReg .x12 + BitVec.signExtend 64 0#12) 8 = true := by
                            rw [had]; exact outBase_valid_dword (16 + 8 * (ks.length + 1) + 8 * pos) (by omega) (by omega)
                          have hst := step_SD w4 .x12 .x15 0#12 hf hv
                          rw [hpw4, had] at hst; simpa [show (CODE_BASE + 168#64) + 4#64 = CODE_BASE + 172#64 by decide] using hst)
                        rw [hcw4] at hcw5; rw [hcow4] at hcow5
                        obtain ⟨w6, hw6, hpw6, hcw6, hmw6, hcow6, hrw6⟩ := mk_step_reg (by
                          have hf : w5.code w5.pc = some (encode (.ADDI .x28 .x7 0#12)) := by
                            rw [hcw5, hpw5]; exact fetch_at 43 (.ADDI .x28 .x7 0#12) rfl (by decide)
                          have hx7_5 : w5.getReg .x7 = BitVec.ofNat 64 pos := by
                            rw [hrw5 .x7, hrw4 .x7, hrw3 .x7, hrw2 .x7, hrw1 .x7]
                            simp only [reduceCtorEq, ↓reduceIte, hrP .x7 (by decide) (by decide) (by decide) (by decide)]
                            simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx7F]
                          have hst := step_ADDI w5 .x28 .x7 0#12 hf
                          rw [hpw5, hx7_5, add_zero_imm] at hst
                          simpa [show (CODE_BASE + 172#64) + 4#64 = CODE_BASE + 176#64 by decide] using hst) (by decide)
                        rw [hcw5] at hcw6; rw [hcow5] at hcow6
                        have hstW6 : stepN 6 sP = some w6 := by
                          rw [stepN_cons 5 sP w1 hw1, stepN_cons 4 w1 w2 hw2, stepN_cons 3 w2 w3 hw3,
                              stepN_cons 2 w3 w4 hw4, stepN_cons 1 w4 w5 hw5, stepN_cons 0 w5 w6 hw6]; rfl
                        have hregW6 : ∀ r, r ≠ .x12 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → w6.getReg r = u10.getReg r := by
                          intro r a b c d
                          rw [hrw6 r, hrw5 r, hrw4 r, hrw3 r, hrw2 r, hrw1 r]; simp only [a, b, d, ↓reduceIte]
                          exact hrP r a b c d
                        have hmemW6K : ∀ i (hi : i < ks.length), readDword w6.mem (IN_BASE + BitVec.ofNat 64 (8 * i)) = ks[i]'hi := by
                          intro i hi
                          rw [hmw6, hmw5, readDword_inBase_after_write_outBase _ i (16 + 8 * (ks.length + 1) + 8 * pos) _ (by omega) (by omega),
                              hmw4, hmw3, readDword_inBase_after_write_outBase _ i (16 + 8 * pos) _ (by omega) (by omega), hmw2]
                          exact hmemPK i hi
                        have hmemW6V : ∀ i (hi : i < ks.length), readDword w6.mem (IN_BASE + BitVec.ofNat 64 (8 * (ks.length + i))) = vs[i]'(by omega) := by
                          intro i hi
                          rw [hmw6, hmw5, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * (ks.length + 1) + 8 * pos) _ (by omega) (by omega),
                              hmw4, hmw3, readDword_inBase_after_write_outBase _ (ks.length + i) (16 + 8 * pos) _ (by omega) (by omega), hmw2]
                          exact hmemPV i hi
                        -- Suffix copy (idx 44..55) -> insert_done (idx 56, PC+224)
                        have hsuff : ∃ stS sS, stepN stS w6 = some sS ∧ sS.pc = CODE_BASE + 224#64 ∧
                            sS.code = loadWords CODE_BASE candidateWords ∧
                            sS.cost = w6.cost + { alu := 6 * (ks.length - pos), mem := 4 * (ks.length - pos), branch := (ks.length - pos) + 1, mulDiv := 0 } ∧
                            sS.getReg .x1 = HALT_ADDR ∧ sS.getReg .x8 = BitVec.ofNat 64 (ks.length + 1) := by
                          have hult44 : BitVec.ult (w6.getReg .x28) (w6.getReg .x11) = decide (pos < ks.length) := by
                            rw [hrw6 .x28, hregW6 .x11 (by decide) (by decide) (by decide) (by decide)]
                            simp only [↓reduceIte, hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx11F]
                            exact ult_ofNat pos ks.length (by omega) (by omega)
                          by_cases hposEnd : pos = ks.length
                          · obtain ⟨q1, hq1s, hpq1, hcq1, _, hcoq1, hrq1⟩ := mk_step_pc (by
                              have hf : w6.code w6.pc = some (encode (.BGEU .x28 .x11 48#13)) := by
                                rw [hcw6, hpw6]; exact fetch_at 44 (.BGEU .x28 .x11 48#13) rfl (by decide)
                              have hst := step_BGEU w6 .x28 .x11 48#13 hf rfl (fun _ => by rw [hpw6]; decide)
                              rw [hult44, hpw6, hposEnd] at hst; simp at hst
                              simpa [show (CODE_BASE + 176#64) + BitVec.signExtend 64 48#13 = CODE_BASE + 224#64 by decide] using hst)
                            rw [hcw6] at hcq1
                            refine ⟨1, q1, by rw [stepN_cons 0 w6 q1 hq1s]; rfl, hpq1, hcq1,
                              by rw [hcoq1, hposEnd, Nat.sub_self],
                              by rw [hrq1, hregW6 .x1 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F],
                              by rw [hrq1, hregW6 .x8 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4]⟩
                          · have hposLt : pos < ks.length := by omega
                            obtain ⟨q1, hq1s, hpq1, hcq1, hmq1, hcoq1, hrq1⟩ := mk_step_pc (by
                              have hf : w6.code w6.pc = some (encode (.BGEU .x28 .x11 48#13)) := by
                                rw [hcw6, hpw6]; exact fetch_at 44 (.BGEU .x28 .x11 48#13) rfl (by decide)
                              have hst := step_BGEU w6 .x28 .x11 48#13 hf rfl (fun _ => by rw [hpw6]; decide)
                              rw [hult44, hpw6] at hst; simp [hposLt] at hst
                              simpa [show (CODE_BASE + 176#64) + 4#64 = CODE_BASE + 180#64 by decide] using hst)
                            rw [hcw6] at hcq1
                            obtain ⟨q2, hq2s, hpq2, hcq2, hcoq2, hrq2, _, _⟩ :=
                              copy_loop_run ks vs hEqLen hLenK 45 8#12 8 .x11 ks.length (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (Nat.le_refl _) (16 + 8 * (ks.length + 1)) rfl
                                (ks.length - pos) q1 pos (by omega) (by omega) hcq1 hpq1
                                (by rw [hrq1, hregW6 .x1 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F])
                                (by rw [hrq1, hregW6 .x6 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx6F])
                                (by rw [hrq1, hregW6 .x8 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4])
                                (by rw [hrq1, hregW6 .x9 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7])
                                (by rw [hrq1, hregW6 .x10 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx10F])
                                (by rw [hrq1, hregW6 .x16 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx16F])
                                (by rw [hrq1, hrw6 .x28]; rfl)
                                (by rw [hrq1, hregW6 .x31 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9])
                                (by rw [hrq1, hregW6 .x11 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx11F])
                                (by rw [hmq1]; exact hmemW6K) (by rw [hmq1]; exact hmemW6V)
                            refine ⟨1 + 11 * (ks.length - pos), q2, stepN_trans (by rw [stepN_cons 0 w6 q1 hq1s]; rfl) hq2s,
                              hpq2, hcq2, by rw [hcoq2, hcoq1]; apply costVec_ext <;> (simp only [cost_add_alu, cost_add_mem, cost_add_branch, cost_add_mulDiv]; try omega),
                              by rw [hrq2 .x1 (by decide) (by decide) (by decide) (by decide), hrq1, hregW6 .x1 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4, hru3, hru2, hru1, hx1F],
                              by rw [hrq2 .x8 (by decide) (by decide) (by decide) (by decide), hrq1, hregW6 .x8 (by decide) (by decide) (by decide) (by decide)]; simp [hru10, hru9, hru8, hru7, hru6, hru5, hru4]⟩
                        obtain ⟨stS, sS, hsS, hpS, hcS, hcoS, hx1S, hx8S⟩ := hsuff
                        -- Epilogue idx 56..58: ADDI x10 x8 0; ADDI x11 x0 0; ret
                        obtain ⟨e1, he1, hpe1, hce1, _, hcoe1, hre1⟩ := mk_step_reg (by
                          have hf : sS.code sS.pc = some (encode (.ADDI .x10 .x8 0#12)) := by
                            rw [hcS, hpS]; exact fetch_at 56 (.ADDI .x10 .x8 0#12) rfl (by decide)
                          have hst := step_ADDI sS .x10 .x8 0#12 hf
                          rw [hpS, hx8S, add_zero_imm] at hst
                          simpa [show (CODE_BASE + 224#64) + 4#64 = CODE_BASE + 228#64 by decide] using hst) (by decide)
                        rw [hcS] at hce1
                        obtain ⟨e2, he2, hpe2, hce2, _, hcoe2, hre2⟩ := mk_step_reg (by
                          have hf : e1.code e1.pc = some (encode (.ADDI .x11 .x0 0#12)) := by
                            rw [hce1, hpe1]; exact fetch_at 57 (.ADDI .x11 .x0 0#12) rfl (by decide)
                          have hst := step_ADDI e1 .x11 .x0 0#12 hf
                          rw [hpe1] at hst
                          simpa [show (CODE_BASE + 228#64) + 4#64 = CODE_BASE + 232#64 by decide,
                                 show e1.getReg .x0 + BitVec.signExtend 64 0#12 = 0#64 by simp] using hst) (by decide)
                        rw [hce1] at hce2; rw [hcoe1] at hcoe2
                        obtain ⟨e3, he3, hpe3, _, _, hcoe3, hre3⟩ := mk_step_ret (by
                          have hf : e2.code e2.pc = some (encode (.JALR .x0 .x1 0#12)) := by
                            rw [hce2, hpe2]; exact fetch_at 58 (.JALR .x0 .x1 0#12) rfl (by decide)
                          have hx1_2 : e2.getReg .x1 = HALT_ADDR := by simp [hre2, hre1, hx1S]
                          have hst := step_JALR e2 .x0 .x1 0#12 hf (by rw [hx1_2]; decide)
                          rw [hx1_2] at hst
                          simpa [show (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR by decide] using hst)
                        rw [hcoe2] at hcoe3
                        refine ⟨(4 + stF) + 10 + stP + 6 + stS + 3, e3,
                          stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hproF hstU10) hsP) hstW6) hsS)
                            (by rw [stepN_cons 2 sS e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3]; rfl),
                          hpe3, ?_, ?_⟩
                        · rw [hsz, hcoe3, hcoS, hcow6, hcoP, hcou10]
                          have h1 := hcoF.1; have h2 := hcoF.2.1; have h3 := hcoF.2.2.1; have h4 := hcoF.2.2.2
                          rw [hc4eq] at h1 h2 h3 h4
                          refine ⟨?_, ?_, ?_, ?_⟩ <;>
                            (simp [candidateCostBound, CostBound.eval, AxisBound.eval, ceilDiv] at h1 h2 h3 h4 ⊢; omega)
                        · have hx10E : e3.getReg .x10 = BitVec.ofNat 64 (ks.length + 1) := by rw [hre3, hre2]; simp [hre1]
                          have hx11E : e3.getReg .x11 = 0#64 := by rw [hre3, hre2]; rfl
                          have hKLt : ks.length + 1 < 2 ^ 64 := by omega
                          simp only [hx11E, beq_self_eq_true, ↓reduceIte, hx10E, wordToCanonVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKLt]
                          refine ⟨rfl, rfl, rfl, mkMapEnv ks vs opW keyW valW, rfl, ?_⟩
                          refine ⟨(eval_accept_map_iff ks vs opW keyW valW hLenK).mpr (by simp [hopNe0]; left; exact hLt256),
                                  eval_ensure_map_insert ks vs opW keyW valW (ks.length + 1) hLenK hopNe0 (Or.inr ⟨hNoMem, rfl⟩)⟩

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 0 256 := by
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
          ⟨[], ("map_256", [.seq [], .seq [], .u64 1, .u64 10, .u64 100]), [], .u64 1, [],
            ⟨[], rfl, ReachableFrom.refl []⟩,
            ⟨rfl, [("keys", .seq []), ("vals", .seq []), ("op", .u64 1), ("key", .u64 10), ("val", .u64 100)], rfl, rfl⟩,
            ⟨rfl, [("keys", .seq []), ("vals", .seq []), ("op", .u64 1), ("key", .u64 10), ("val", .u64 100)], rfl, rfl⟩,
            ⟨rfl, rfl, rfl, [("keys", .seq []), ("vals", .seq []), ("op", .u64 1), ("key", .u64 10), ("val", .u64 100)], rfl, rfl, rfl⟩⟩,
          ?_⟩
  intro _
  refine ⟨[], ("map_256", [.seq [], .seq [], .u64 0, .u64 10, .u64 0]), [], .u64 0, [],
    ⟨[], rfl, ReachableFrom.refl []⟩,
    ⟨rfl, [("keys", .seq []), ("vals", .seq []), ("op", .u64 0), ("key", .u64 10), ("val", .u64 0)], rfl, rfl⟩,
    ?_,
    ⟨rfl, rfl, rfl, [("keys", .seq []), ("vals", .seq []), ("op", .u64 0), ("key", .u64 10), ("val", .u64 0)], rfl, ?_⟩⟩
  · rintro ⟨_, pEnv, hp, hacc⟩
    have hpEq : pEnv = [("keys", .seq []), ("vals", .seq []), ("op", .u64 0), ("key", .u64 10), ("val", .u64 0)] := by
      simp [bindParams] at hp; exact hp.symm
    subst hpEq
    cases hacc
  · intro hacc; cases hacc

end Map256Proof
