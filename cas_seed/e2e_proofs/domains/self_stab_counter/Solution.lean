import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.RelationsAndOwnership

def candidateWords : List (BitVec 32) := [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x0c061263#32, 0x00028e93#32, 0x158001ef#32, 0x3e800f13#32, 0x065f6463#32, 0x08629063#32, 0x07d39e63#32, 0x00100f93#32, 0x03fe1263#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32, 0x00100e13#32, 0x01c8b023#32, 0x0058b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x0008b023#32, 0x0058b423#32, 0x0068b823#32, 0x0008bc23#32, 0x3e800293#32, 0x00000e93#32, 0x0140006f#32, 0x0008b023#32, 0x0058b423#32, 0x0068b823#32, 0x0008bc23#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x00083c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x00100f93#32, 0x05f61663#32, 0x07fe1a63#32, 0x3e800f13#32, 0x07e2f663#32, 0x06629463#32, 0x00028e93#32, 0x080001ef#32, 0x05d39e63#32, 0x00128293#32, 0x00028e93#32, 0x070001ef#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32, 0x00200f93#32, 0x03f61463#32, 0x00100e13#32, 0x00083023#32, 0x00083423#32, 0x00083823#32, 0x01c83c23#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0x020edf93#32, 0x01feceb3#32, 0x010edf93#32, 0x01feceb3#32, 0x008edf93#32, 0x01feceb3#32, 0x004edf93#32, 0x01feceb3#32, 0x002edf93#32, 0x01feceb3#32, 0x001edf93#32, 0x01feceb3#32, 0x001efe93#32, 0x00018067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
    candidateWords = [0x00053283#32, 0x00853303#32, 0x01053383#32, 0x01853e03#32, 0x0c061263#32, 0x00028e93#32, 0x158001ef#32, 0x3e800f13#32, 0x065f6463#32, 0x08629063#32, 0x07d39e63#32, 0x00100f93#32, 0x03fe1263#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32, 0x00100e13#32, 0x01c8b023#32, 0x0058b423#32, 0x0008b823#32, 0x0008bc23#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x0008b023#32, 0x0058b423#32, 0x0068b823#32, 0x0008bc23#32, 0x3e800293#32, 0x00000e93#32, 0x0140006f#32, 0x0008b023#32, 0x0058b423#32, 0x0068b823#32, 0x0008bc23#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x00083c23#32, 0x00000513#32, 0x00028593#32, 0x00100613#32, 0x00008067#32, 0x00100f93#32, 0x05f61663#32, 0x07fe1a63#32, 0x3e800f13#32, 0x07e2f663#32, 0x06629463#32, 0x00028e93#32, 0x080001ef#32, 0x05d39e63#32, 0x00128293#32, 0x00028e93#32, 0x070001ef#32, 0x00583023#32, 0x00583423#32, 0x01d83823#32, 0x01c83c23#32, 0x00000513#32, 0x00028593#32, 0x00000613#32, 0x00008067#32, 0x00200f93#32, 0x03f61463#32, 0x00100e13#32, 0x00083023#32, 0x00083423#32, 0x00083823#32, 0x01c83c23#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0x00583023#32, 0x00683423#32, 0x00783823#32, 0x01c83c23#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x00008067#32, 0x020edf93#32, 0x01feceb3#32, 0x010edf93#32, 0x01feceb3#32, 0x008edf93#32, 0x01feceb3#32, 0x004edf93#32, 0x01feceb3#32, 0x002edf93#32, 0x01feceb3#32, 0x001edf93#32, 0x01feceb3#32, 0x001efe93#32, 0x00018067#32] := rfl

theorem candidate_cost_exact :
    candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 34 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 12 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private def selfStabMachine : ExtMachineSpec := { name := "self_stab_counter", params := [{ name := "MAX_COUNT", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64) }], structs := [], enums := [], defs := [{ name := "bit_parity", params := [⟨"v", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.rem (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "popcount" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) }], vocabs := [], states := [{ name := "counter", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "mirror", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "parity", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "clean", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)) }], effects := [{ name := "fault_detected", tag := 0, params := [⟨"raw_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"raw_mirror", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }, { name := "fault_repaired", tag := 1, params := [⟨"repaired_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))))], recovers := [{ steps := 2, viaHandler := (some "scrub") }], hypers := [], handlers := [{ name := "scrub", cmdId := 0, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "clamped" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "valid_now" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")])))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_detected" 0 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_repaired" 1 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))])])] }, { name := "increment", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "next_val" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val"))] }, { name := "reset", cmdId := 2, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }] }

private def selfStabDeploy : DeployBudgetExtSpec := { stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, maxEffects := 1, streamWithinSteps := none, encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }

/-! ## 1. Bit-Exact Proof: 6-Fold XOR Parity == `popcount(w) % 2` -/

private def bitParity64 (w : Word) : Word :=
  let w1 := w ^^^ BitVec.ushiftRight w 32
  let w2 := w1 ^^^ BitVec.ushiftRight w1 16
  let w3 := w2 ^^^ BitVec.ushiftRight w2 8
  let w4 := w3 ^^^ BitVec.ushiftRight w3 4
  let w5 := w4 ^^^ BitVec.ushiftRight w4 2
  let w6 := w5 ^^^ BitVec.ushiftRight w5 1
  w6 &&& BitVec.signExtend 64 1#12

private def xorRange (w : Word) (lo : Nat) : Nat → Bool
  | 0       => false
  | len + 1 => xorRange w lo len ^^ w.getLsbD (lo + len)

private theorem xorRange_add (w : Word) (lo a b : Nat) :
    xorRange w lo (a + b) = (xorRange w lo a ^^ xorRange w (lo + a) b) := by
  induction b with
  | zero => simp [xorRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have h2 : lo + (a + b) = (lo + a) + b := by omega
    rw [h1, xorRange, xorRange, ih, h2, Bool.xor_assoc]

private theorem xorRange_fold (w : Word) (k lo n : Nat) (hbound : lo + n + k ≤ 64) :
    xorRange (w ^^^ BitVec.ushiftRight w k) lo n =
      (xorRange w lo n ^^ xorRange w (lo + k) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorRange
    rw [ih (by omega)]
    have hlt : lo + n < 64 := by omega
    have hbit : (w ^^^ BitVec.ushiftRight w k).getLsbD (lo + n) =
        (w.getLsbD (lo + n) ^^ w.getLsbD (lo + k + n)) := by
      change (w ^^^ (w >>> k)).getLsbD (lo + n) = _
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
      have heq : k + (lo + n) = lo + k + n := by omega
      rw [heq]
    rw [hbit]
    cases xorRange w lo n <;> cases xorRange w (lo + k) n <;>
      cases w.getLsbD (lo + n) <;> cases w.getLsbD (lo + k + n) <;> rfl

private theorem popcountNatAux_mod2_eq_xorRange (w : Word) (k : Nat) :
    (popcountNatAux w k % 2 == 1) = xorRange w 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold popcountNatAux xorRange
    rw [Nat.zero_add]
    cases hb : w.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.xor_false]
      exact ih
    · simp only [↓reduceIte, Bool.xor_true]
      have hlt : popcountNatAux w k % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hrem : popcountNatAux w k % 2 with
      | zero =>
        rw [hrem] at ih
        have h1 : (popcountNatAux w k + 1) % 2 = 1 := by omega
        rw [h1]
        cases hx : xorRange w 0 k <;> simp [hx] at ih ⊢
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        rw [hrem] at ih
        have h0 : (popcountNatAux w k + 1) % 2 = 0 := by omega
        rw [h0]
        cases hx : xorRange w 0 k <;> simp [hx] at ih ⊢

private theorem popcountNatAux_le (w : Word) (k : Nat) : popcountNatAux w k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold popcountNatAux
    cases w.getLsbD k <;> simp <;> omega

private theorem bitParity64_eq_popcount_mod2 (w : Word) :
    bitParity64 w = BitVec.ofNat 64 (popcountNat w % 2) := by
  let w1 := w ^^^ BitVec.ushiftRight w 32
  let w2 := w1 ^^^ BitVec.ushiftRight w1 16
  let w3 := w2 ^^^ BitVec.ushiftRight w2 8
  let w4 := w3 ^^^ BitVec.ushiftRight w3 4
  let w5 := w4 ^^^ BitVec.ushiftRight w4 2
  let w6 := w5 ^^^ BitVec.ushiftRight w5 1
  have h1 : xorRange w1 0 32 = xorRange w 0 64 := by
    rw [xorRange_fold w 32 0 32 (by decide), ← xorRange_add w 0 32 32]
  have h2 : xorRange w2 0 16 = xorRange w 0 64 := by
    rw [xorRange_fold w1 16 0 16 (by decide), ← xorRange_add w1 0 16 16, h1]
  have h3 : xorRange w3 0 8 = xorRange w 0 64 := by
    rw [xorRange_fold w2 8 0 8 (by decide), ← xorRange_add w2 0 8 8, h2]
  have h4 : xorRange w4 0 4 = xorRange w 0 64 := by
    rw [xorRange_fold w3 4 0 4 (by decide), ← xorRange_add w3 0 4 4, h3]
  have h5 : xorRange w5 0 2 = xorRange w 0 64 := by
    rw [xorRange_fold w4 2 0 2 (by decide), ← xorRange_add w4 0 2 2, h4]
  have h6 : xorRange w6 0 1 = xorRange w 0 64 := by
    rw [xorRange_fold w5 1 0 1 (by decide), ← xorRange_add w5 0 1 1, h5]
  have hlsb : w6.getLsbD 0 = (popcountNat w % 2 == 1) := by
    have hx : xorRange w6 0 1 = w6.getLsbD 0 := by simp [xorRange]
    rw [← hx, h6]
    exact (popcountNatAux_mod2_eq_xorRange w 64).symm
  have hse : BitVec.signExtend 64 1#12 = 1#64 := rfl
  change w6 &&& BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (popcountNat w % 2)
  rw [hse]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    rw [hlsb]
    have h10 : (1#64 : Word).getLsbD 0 = true := rfl
    rw [h10, Bool.and_true]
    have hmodlt : popcountNat w % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hrem : popcountNat w % 2 with
    | zero => rfl
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ j =>
    have h1s : (1#64 : Word).getLsbD (j + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    rw [h1s, Bool.and_false]
    have hmodlt : popcountNat w % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hrem : popcountNat w % 2 with
    | zero => simp [BitVec.getLsbD_ofNat]
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem evalArith_mod2_popcount (w : Word) :
    evalArith .mod (BitVec.ofNat 64 (popcountNat w)) 2#64 = bitParity64 w := by
  rw [bitParity64_eq_popcount_mod2]
  unfold evalArith
  have hle : popcountNat w ≤ 64 := popcountNatAux_le w 64
  have h2 : (2#64 : Word).toNat = 2 := rfl
  have hwn : (BitVec.ofNat 64 (popcountNat w)).toNat = popcountNat w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hwn, h2]
  rfl

private theorem bitParity64_1000 : bitParity64 1000#64 = 0#64 := rfl
private theorem bitParity64_0 : bitParity64 0#64 = 0#64 := rfl

/-! ## 2. Flat Single-Constructor RV64IM Step Combinators & Memory Lemmas -/

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = s.mem)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = s.mem)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = m')
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE candidateWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : candidateWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_imm_zero (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem pc_inc (m : Nat) (_hm : 4 * (m + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem base_disj4 (base : Word) (hb : base.toNat + 32 ≤ 2 ^ 64)
    (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    (base + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (base + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((base + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (base + BitVec.ofNat 64 (8 * i)).toNat ∨
     (base + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (base + BitVec.ofNat 64 (8 * j)).toNat) := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · left; omega
  · right; omega

private theorem out_eff_disj (i j : Nat) (hi : i < 4) (hj : j < 4) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have heff : EFFECT_BASE.toNat = 0x40006000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact ⟨by omega, by omega, Or.inl (by omega)⟩

private theorem read4_write4 (base : Word) (hb : base.toNat + 32 ≤ 2 ^ 64)
    (m : Word → BitVec 8) (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (base + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (base + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (base + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (base + BitVec.signExtend 64 24#12) w3
    readDword m4 (base + BitVec.ofNat 64 (8 * 0)) = w0 ∧
    readDword m4 (base + BitVec.ofNat 64 (8 * 1)) = w1 ∧
    readDword m4 (base + BitVec.ofNat 64 (8 * 2)) = w2 ∧
    readDword m4 (base + BitVec.ofNat 64 (8 * 3)) = w3 := by
  intro m1 m2 m3 m4
  have a0 : base + BitVec.signExtend 64 0#12 = base + BitVec.ofNat 64 (8 * 0) := by rfl
  have a1 : base + BitVec.signExtend 64 8#12 = base + BitVec.ofNat 64 (8 * 1) := by rfl
  have a2 : base + BitVec.signExtend 64 16#12 = base + BitVec.ofNat 64 (8 * 2) := by rfl
  have a3 : base + BitVec.signExtend 64 24#12 = base + BitVec.ofNat 64 (8 * 3) := by rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := base_disj4 base hb 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := base_disj4 base hb 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := base_disj4 base hb 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_same]
  · simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := base_disj4 base hb 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := base_disj4 base hb 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  · simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := base_disj4 base hb 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_same]
  · simp only [m4, a3]
    exact readDword_writeDword_same _ _ _

private theorem readEffect0_write4_out_preserved (m : Word → BitVec 8)
    (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    readEffectAt EFFECT_BASE m4 0 = readEffectAt EFFECT_BASE m 0 := by
  intro m1 m2 m3 m4
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have hslot : ∀ i (hi : i < 4),
      readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m  (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) := by
    intro i hi
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_eff_disj i 3 hi (by decide)
    have ⟨e1, e2, e3⟩ := out_eff_disj i 2 hi (by decide)
    have ⟨f1, f2, f3⟩ := out_eff_disj i 1 hi (by decide)
    have ⟨g1, g2, g3⟩ := out_eff_disj i 0 hi (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_disjoint _ _ _ _ g1 g2 g3]
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have e1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  unfold readEffectAt
  dsimp only
  rw [e1, e2, e3, e0, hslot 0 (by decide), hslot 1 (by decide), hslot 2 (by decide), hslot 3 (by decide)]

private theorem if_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private def initStab (ws : List Word) (cmd : Word) : MachineState :=
  { initMachineState candidateWords ws cmd 0#64 0#64 0#64 with ramEnd := SpecBridge.EXT_RAM_END }

/-! ## 3. Reusable RV64IM Subroutine Lemmas (Exact Cost Tracking) -/

private theorem step_load4 (w0 w1 w2 w3 cmd : Word) :
    let s0 := initStab [w0, w1, w2, w3] cmd
    ∃ s4, stepN 4 s0 = some s4 ∧
      s4.code = loadWords CODE_BASE candidateWords ∧
      s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) ∧
      s4.cost = { alu := 0, mem := 4, branch := 0, mulDiv := 0 } ∧
      s4.getReg .x1 = HALT_ADDR ∧
      s4.getReg .x5 = w0 ∧ s4.getReg .x6 = w1 ∧
      s4.getReg .x7 = w2 ∧ s4.getReg .x28 = w3 ∧
      s4.getReg .x12 = cmd ∧ s4.getReg .x16 = OUT_BASE ∧ s4.getReg .x17 = EFFECT_BASE := by
  intro s0
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE [w0, w1, w2, w3] := rfl
  have hld0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = w0 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 0 (by simp) (by simp [MAX_ARRAY_LEN])
  have hld1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = w1 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 1 (by simp) (by simp [MAX_ARRAY_LEN])
  have hld2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = w2 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 2 (by simp) (by simp [MAX_ARRAY_LEN])
  have hld3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = w3 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 3 (by simp) (by simp [MAX_ARRAY_LEN])
  obtain ⟨s1, hs1, hp1', hc1, hm1, hk1, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12
      (fetch_at s0 0 _ hcode0 (by simp [s0, initStab]) rfl (by decide)) (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, hk2, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12
      (fetch_at s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide))
      (by rw [hr1]; simp [s0, initStab]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, hk3, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12
      (fetch_at s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide))
      (by rw [hr2, hr1]; simp [s0, initStab]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, _, hk4, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12
      (fetch_at s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide))
      (by rw [hr3, hr2, hr1]; simp [s0, initStab]; exact inBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  refine ⟨s4,
    by rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3,
           stepN_cons 0 s3 s4 hs4, stepN_zero],
    hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))), hp4,
    by rw [hk4, hk3, hk2, hk1]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_t rfl]; exact hld0,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_t rfl, hr1, if_f (by decide), hm1]; exact hld1,
    by rw [hr4, if_f (by decide), hr3, if_t rfl, hr2, if_f (by decide), hr1, if_f (by decide), hm2, hm1]; exact hld2,
    by rw [hr4, if_t rfl, hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide), hm3, hm2, hm1]; exact hld3,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl⟩

private theorem step_calc_parity (s : MachineState) (retPC : Word)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92))
    (hx3 : s.getReg .x3 = retPC)
    (halign : isAlignedPC (retPC &&& 0xfffffffffffffffe#64) = true) :
    ∃ s', stepN 14 s = some s' ∧
      s'.pc = (retPC &&& 0xfffffffffffffffe#64) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 13, mem := 0, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x29 = bitParity64 (s.getReg .x29) ∧
      (∀ r, r ≠ .x29 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have fold2 : ∀ (st : MachineState) (idx : Nat) (sh : BitVec 6),
      st.code = loadWords CODE_BASE candidateWords →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx) →
      candidateWords[idx]? = some (encode (.SRLI .x31 .x29 sh)) →
      candidateWords[idx + 1]? = some (encode (.XOR .x29 .x29 .x31)) →
      4 * (idx + 2) < 2 ^ 64 →
      ∃ st', stepN 2 st = some st' ∧
        st'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
        st'.code = st.code ∧ st'.mem = st.mem ∧
        st'.cost = st.cost + { alu := 2, mem := 0, branch := 0, mulDiv := 0 } ∧
        st'.getReg .x29 = (st.getReg .x29 ^^^ BitVec.ushiftRight (st.getReg .x29) sh.toNat) ∧
        (∀ r, r ≠ .x29 → r ≠ .x31 → st'.getReg r = st.getReg r) := by
    intro st idx sh hcs hps hk0 hk1 hbd
    obtain ⟨t1, ht1, hp1', hc1, hm1, hk1c, hr1⟩ :=
      mk_step_reg (by decide) (step_SRLI st .x31 .x29 sh (fetch_at st idx _ hcs hps hk0 (by omega)))
    have hp1 : t1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [hp1', hps, pc_inc idx (by omega)]
    obtain ⟨t2, ht2, hp2', hc2, hm2, hk2c, hr2⟩ :=
      mk_step_reg (by decide) (step_XOR t1 .x29 .x29 .x31
        (fetch_at t1 (idx + 1) _ (hc1.trans hcs) hp1 hk1 (by omega)))
    have hp2 : t2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
      rw [hp2', hp1, pc_inc (idx + 1) (by omega)]
    refine ⟨t2, by rw [stepN_cons 1 st t1 ht1, stepN_cons 0 t1 t2 ht2, stepN_zero],
      hp2, hc2.trans hc1, hm2.trans hm1, ?_, ?_, ?_⟩
    · rw [hk2c, hk1c, CostVec.add_assoc]; rfl
    · rw [hr2, if_t rfl, hr1, if_f (by decide), hr1, if_t rfl]
    · intro r h29 h31; rw [hr2, if_f h29, hr1, if_f h31]
  obtain ⟨s1, hs1, hp1, hc1, hm1, hk1, hx29_1, hpr1⟩ := fold2 s 92 32#6 hcode hpc rfl rfl (by decide)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hk2, hx29_2, hpr2⟩ := fold2 s1 94 16#6 (hc1.trans hcode) hp1 rfl rfl (by decide)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hk3, hx29_3, hpr3⟩ := fold2 s2 96 8#6 (hc2.trans (hc1.trans hcode)) hp2 rfl rfl (by decide)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hk4, hx29_4, hpr4⟩ := fold2 s3 98 4#6 (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl rfl (by decide)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hk5, hx29_5, hpr5⟩ := fold2 s4 100 2#6 (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl rfl (by decide)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hk6, hx29_6, hpr6⟩ := fold2 s5 102 1#6 (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl rfl (by decide)
  have hcode6 : s6.code = loadWords CODE_BASE candidateWords :=
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))
  obtain ⟨s7, hs7, hp7', hc7, hm7, hk7, hr7⟩ :=
    mk_step_reg (by decide) (step_ANDI s6 .x29 .x29 1#12 (fetch_at s6 104 _ hcode6 hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 105) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = retPC := by
    rw [hr7, if_f (by decide),
        hpr6 .x3 (by decide) (by decide), hpr5 .x3 (by decide) (by decide),
        hpr4 .x3 (by decide) (by decide), hpr3 .x3 (by decide) (by decide),
        hpr2 .x3 (by decide) (by decide), hpr1 .x3 (by decide) (by decide), hx3]
  have hjalr := step_JALR s7 .x0 .x3 0#12
    (fetch_at s7 105 _ (hc7.trans hcode6) hp7 rfl (by decide))
    (by rw [hx3_7, add_imm_zero]; exact halign)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s8, hs8, hp8', hc8, hm8, hk8, hr8⟩ := mk_step_pc hjalr
  have h12 : stepN 12 s = some s6 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs1 hs2) hs3) hs4) hs5) hs6
  have h2 : stepN 2 s6 = some s8 := by
    rw [stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]
  refine ⟨s8, stepN_trans h12 h2, by rw [hp8', hx3_7, add_imm_zero],
    hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))))),
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))),
    ?_, ?_, ?_⟩
  · rw [hk8, hk7, hk6, hk5, hk4, hk3, hk2, hk1]
    simp only [CostVec.add_assoc]; rfl
  · rw [hr8, hr7, if_t rfl, hx29_6, hx29_5, hx29_4, hx29_3, hx29_2, hx29_1]; rfl
  · intro r h29 h31
    rw [hr8, hr7, if_f h29,
        hpr6 r h29 h31, hpr5 r h29 h31, hpr4 r h29 h31,
        hpr3 r h29 h31, hpr2 r h29 h31, hpr1 r h29 h31]

private theorem step_write_eff (s : MachineState) (k : Nat) (rTag rA0 rA1 rA2 : Reg)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hk0 : candidateWords[k]? = some (encode (.SD .x17 rTag 0#12)))
    (hk1 : candidateWords[k + 1]? = some (encode (.SD .x17 rA0 8#12)))
    (hk2 : candidateWords[k + 2]? = some (encode (.SD .x17 rA1 16#12)))
    (hk3 : candidateWords[k + 3]? = some (encode (.SD .x17 rA2 24#12)))
    (hbd : 4 * (k + 4) < 2 ^ 64) :
    ∃ s', stepN 4 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) ∧
      s'.code = s.code ∧
      s'.cost = s.cost + { alu := 0, mem := 4, branch := 0, mulDiv := 0 } ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      readEffectAt EFFECT_BASE s'.mem 0 =
        { tag := s.getReg rTag, arg0 := s.getReg rA0, arg1 := s.getReg rA1, arg2 := s.getReg rA2 } := by
  obtain ⟨s1, hs1, hp1', hc1, hm1, hk1c, hr1⟩ :=
    mk_step_mem (step_SD s .x17 rTag 0#12 (fetch_at s k _ hcode hpc hk0 (by omega))
      (by rw [hx17]; exact effectBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pc_inc k (by omega)]
  have hc1' : s1.code = loadWords CODE_BASE candidateWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, hk2c, hr2⟩ :=
    mk_step_mem (step_SD s1 .x17 rA0 8#12 (fetch_at s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx17]; exact effectBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pc_inc (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE candidateWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, hk3c, hr3⟩ :=
    mk_step_mem (step_SD s2 .x17 rA1 16#12 (fetch_at s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx17]; exact effectBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pc_inc (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE candidateWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, hk4c, hr4⟩ :=
    mk_step_mem (step_SD s3 .x17 rA2 24#12 (fetch_at s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx17]; exact effectBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pc_inc (k + 3) (by omega)]
  have hm4Eq : s4.mem =
      writeDword
        (writeDword
          (writeDword
            (writeDword s.mem (EFFECT_BASE + BitVec.signExtend 64 0#12) (s.getReg rTag))
            (EFFECT_BASE + BitVec.signExtend 64 8#12) (s.getReg rA0))
          (EFFECT_BASE + BitVec.signExtend 64 16#12) (s.getReg rA1))
        (EFFECT_BASE + BitVec.signExtend 64 24#12) (s.getReg rA2) := by
    simp only [hm4, hm3, hm2, hm1, hr3, hr2, hr1, hx17]
  have ⟨r0, r1, r2, r3⟩ := read4_write4 EFFECT_BASE (by decide) s.mem
    (s.getReg rTag) (s.getReg rA0) (s.getReg rA1) (s.getReg rA2)
  refine ⟨s4,
    by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3,
           stepN_cons 0 s3 s4 hs4, stepN_zero],
    hp4, hc4.trans (hc3.trans (hc2.trans hc1)),
    by rw [hk4c, hk3c, hk2c, hk1c]; simp only [CostVec.add_assoc]; rfl,
    fun r => by rw [hr4, hr3, hr2, hr1], ?_⟩
  change ({ tag := readDword s4.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)),
             arg0 := readDword s4.mem ((EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64),
             arg1 := readDword s4.mem ((EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64),
             arg2 := readDword s4.mem ((EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64) } : EffectRecord) = _
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have e1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  rw [hm4Eq, e1, e2, e3, e0, r0, r1, r2, r3]

private theorem step_emit4_ret (s : MachineState) (k : Nat) (r0 r1 r2 r3 rRep : Reg)
    (statusImm effImm : BitVec 12)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrRep : rRep ≠ .x10)
    (hk0 : candidateWords[k]? = some (encode (.SD .x16 r0 0#12)))
    (hk1 : candidateWords[k + 1]? = some (encode (.SD .x16 r1 8#12)))
    (hk2 : candidateWords[k + 2]? = some (encode (.SD .x16 r2 16#12)))
    (hk3 : candidateWords[k + 3]? = some (encode (.SD .x16 r3 24#12)))
    (hk4 : candidateWords[k + 4]? = some (encode (.ADDI .x10 .x0 statusImm)))
    (hk5 : candidateWords[k + 5]? = some (encode (.ADDI .x11 rRep 0#12)))
    (hk6 : candidateWords[k + 6]? = some (encode (.ADDI .x12 .x0 effImm)))
    (hk7 : candidateWords[k + 7]? = some (encode (.JALR .x0 .x1 0#12)))
    (hbd : 4 * (k + 8) < 2 ^ 64) :
    ∃ s', stepN 8 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 3, mem := 4, branch := 1, mulDiv := 0 } ∧
      s'.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      s'.getReg .x11 = s.getReg rRep ∧
      s'.getReg .x12 = BitVec.signExtend 64 effImm ∧
      readOutWords s'.mem 4 = [s.getReg r0, s.getReg r1, s.getReg r2, s.getReg r3] ∧
      readEffectAt EFFECT_BASE s'.mem 0 = readEffectAt EFFECT_BASE s.mem 0 := by
  obtain ⟨s1, hs1, hp1', hc1, hm1, hk1c, hr1⟩ :=
    mk_step_mem (step_SD s .x16 r0 0#12 (fetch_at s k _ hcode hpc hk0 (by omega))
      (by rw [hx16]; exact outBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pc_inc k (by omega)]
  have hc1' : s1.code = loadWords CODE_BASE candidateWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, hk2c, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 r1 8#12 (fetch_at s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx16]; exact outBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pc_inc (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE candidateWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, hk3c, hr3⟩ :=
    mk_step_mem (step_SD s2 .x16 r2 16#12 (fetch_at s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx16]; exact outBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pc_inc (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE candidateWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, hk4c, hr4⟩ :=
    mk_step_mem (step_SD s3 .x16 r3 24#12 (fetch_at s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx16]; exact outBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pc_inc (k + 3) (by omega)]
  have hc4' : s4.code = loadWords CODE_BASE candidateWords := hc4.trans hc3'
  obtain ⟨s5, hs5, hp5', hc5, hm5, hk5c, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x10 .x0 statusImm (fetch_at s4 (k + 4) _ hc4' hp4 hk4 (by omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4, pc_inc (k + 4) (by omega)]
  have hc5' : s5.code = loadWords CODE_BASE candidateWords := hc5.trans hc4'
  obtain ⟨s6, hs6, hp6', hc6, hm6, hk6c, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x11 rRep 0#12 (fetch_at s5 (k + 5) _ hc5' hp5 hk5 (by omega)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5, pc_inc (k + 5) (by omega)]
  have hc6' : s6.code = loadWords CODE_BASE candidateWords := hc6.trans hc5'
  obtain ⟨s7, hs7, hp7', hc7, hm7, hk7c, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x12 .x0 effImm (fetch_at s6 (k + 6) _ hc6' hp6 hk6 (by omega)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6, pc_inc (k + 6) (by omega)]
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by
    rw [hr7, if_f (by decide), hr6, if_f (by decide), hr5, if_f (by decide), hr4, hr3, hr2, hr1, hx1]
  have hjalr := step_JALR s7 .x0 .x1 0#12
    (fetch_at s7 (k + 7) _ (hc7.trans hc6') hp7 hk7 (by omega)) (by rw [hx1_7]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s8, hs8, hp8', _, hm8, hk8c, hr8⟩ := mk_step_pc hjalr
  have hm4Eq : s4.mem =
      writeDword
        (writeDword
          (writeDword
            (writeDword s.mem (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg r0))
            (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg r1))
          (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg r2))
        (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg r3) := by
    simp only [hm4, hm3, hm2, hm1, hr3, hr2, hr1, hx16]
  have ⟨r0', r1', r2', r3'⟩ := read4_write4 OUT_BASE (by decide) s.mem
    (s.getReg r0) (s.getReg r1) (s.getReg r2) (s.getReg r3)
  refine ⟨s8,
    by rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3,
           stepN_cons 4 s3 s4 hs4, stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6,
           stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero],
    by rw [hp8', hx1_7]; rfl,
    by rw [hk8c, hk7c, hk6c, hk5c, hk4c, hk3c, hk2c, hk1c]; simp only [CostVec.add_assoc]; rfl,
    by rw [hr8, hr7, if_f (by decide), hr6, if_f (by decide), hr5, if_t rfl, MachineState.getReg_x0, BitVec.zero_add],
    by rw [hr8, hr7, if_f (by decide), hr6, if_t rfl, hr5, if_f hrRep, hr4, hr3, hr2, hr1, add_imm_zero],
    by rw [hr8, hr7, if_t rfl, MachineState.getReg_x0, BitVec.zero_add],
    ?_, ?_⟩
  · rw [hm8, hm7, hm6, hm5, hm4Eq]
    change [readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
            readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
            readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
            readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 3))] = _
    rw [r0', r1', r2', r3']
  · rw [hm8, hm7, hm6, hm5, hm4Eq]
    exact readEffect0_write4_out_preserved s.mem (s.getReg r0) (s.getReg r1) (s.getReg r2) (s.getReg r3)

/-! ## 4. Pure Mathematical Transition & `V3Semantics` Characterization -/

private def scrubWords : List Word → List Word
  | [c, m, p, cl] =>
    if BitVec.ult 1000#64 c then [1000#64, 1000#64, 0#64, 0#64]
    else if c != m || p != bitParity64 c then [c, c, bitParity64 c, 0#64]
    else if cl != 1#64 then [c, c, bitParity64 c, 1#64]
    else [c, m, p, cl]
  | ws => ws

private theorem evalV3Params_selfStab :
    evalExtParams selfStabMachine.structs selfStabMachine.enums selfStabMachine.defs selfStabMachine.params =
      [("MAX_COUNT", .u64 1000#64)] := rfl

private theorem v3ParamsValid_selfStab :
    extParamsValid selfStabMachine.structs selfStabMachine.enums selfStabMachine.defs selfStabMachine.params := by
  intro p hp
  simp only [selfStabMachine, List.mem_singleton] at hp
  subst hp
  exact ⟨.u64 1000#64, rfl, rfl⟩

private theorem evalV3Expr_var_some (f : Nat) (env : ExtEnv) (x : String) (v : ExtVal)
    (h : env.lookup x = some v) :
    evalExtExpr (f + 1) env (.var x) = v := by
  change (match env.lookup x with | some u => u | none => (lookupNullaryEnumVar env.enums x).getD ExtVal.err) = v
  rw [h]

private theorem evalV3Expr_and (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool (b1 && b2) := by
  change (match evalExtExpr f env e1 with
    | ExtVal.bool false => ExtVal.bool false
    | ExtVal.bool true => match evalExtExpr f env e2 with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
    | _ => ExtVal.err) = _
  rw [h1, h2]; cases b1 <;> rfl

private theorem evalV3Expr_implies (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .implies e1 e2) = .bool (!b1 || b2) := by
  change (match evalExtExpr f env e1 with
    | ExtVal.bool false => ExtVal.bool true
    | ExtVal.bool true => match evalExtExpr f env e2 with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
    | _ => ExtVal.err) = _
  rw [h1, h2]; cases b1 <;> rfl

private theorem evalV3Expr_not (f : Nat) (env : ExtEnv) (e : ExtExpr) (b : Bool)
    (h : evalExtExpr f env e = .bool b) :
    evalExtExpr (f + 1) env (.unOp .not e) = .bool (!b) := by
  unfold evalExtExpr
  rw [h]

private theorem evalV3Expr_eq_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .eq e1 e2) = .bool (a == b) := by
  change (match extValEqAux 32 (evalExtExpr f env e1) (evalExtExpr f env e2) with
    | some x => ExtVal.bool x | none => ExtVal.err) = _
  rw [h1, h2]
  simp only [extValEqAux]

private theorem evalV3Expr_le_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .le e1 e2) = .bool (decide (a.toNat ≤ b.toNat)) := by
  change extValOrd .le (evalExtExpr f env e1) (evalExtExpr f env e2) = _
  rw [h1, h2]
  change ExtVal.bool (decide (Int.ofNat a.toNat ≤ Int.ofNat b.toNat)) = _
  congr 1; exact decide_eq_decide.mpr Int.ofNat_le

private theorem evalV3Expr_lt_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .lt e1 e2) = .bool (decide (a.toNat < b.toNat)) := by
  change extValOrd .lt (evalExtExpr f env e1) (evalExtExpr f env e2) = _
  rw [h1, h2]
  change ExtVal.bool (decide (Int.ofNat a.toNat < Int.ofNat b.toNat)) = _
  congr 1; exact decide_eq_decide.mpr Int.ofNat_lt

private theorem evalV3Expr_gt_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .gt e1 e2) = .bool (decide (b.toNat < a.toNat)) := by
  change extValOrd .gt (evalExtExpr f env e1) (evalExtExpr f env e2) = _
  rw [h1, h2]
  change ExtVal.bool (decide (Int.ofNat b.toNat < Int.ofNat a.toNat)) = _
  congr 1; exact decide_eq_decide.mpr Int.ofNat_lt

private theorem evalV3Expr_ite_false (f : Nat) (env : ExtEnv) (c t e : ExtExpr)
    (hc : evalExtExpr f env c = .bool false) :
    evalExtExpr (f + 1) env (.ite c t e) = evalExtExpr f env e := by
  change (match evalExtExpr f env c with
    | ExtVal.bool true => evalExtExpr f env t
    | ExtVal.bool false => evalExtExpr f env e
    | _ => ExtVal.err) = _
  rw [hc]

private theorem eval_bit_parity_u64_rfl (w : Word) :
    ExtVal.u64 (evalArith .mod (BitVec.ofNat 64 (popcountNat w)) 2#64) = .u64 (bitParity64 w) :=
  congrArg ExtVal.u64 (evalArith_mod2_popcount w)

private theorem v3MachineDomainTrace_selfStab_iff (st : List ExtVal) (tr : List ExtEffectEvent) :
    extMachineDomainTrace selfStabMachine st tr ↔
      ∃ c m p : Word, ∃ cl : Bool,
        st = [.u64 c, .u64 m, .u64 p, .bool cl] ∧
        c.toNat ≤ 1000 ∧
        (cl = true → c = m ∧ p = bitParity64 c) := by
  constructor
  · rintro ⟨_, ⟨hlen, hty⟩, hinvs⟩
    match st with
    | [v0, v1, v2, v3] =>
      have ht0 := hty 0 (by decide) (by simp)
      have ht1 := hty 1 (by decide) (by simp)
      have ht2 := hty 2 (by decide) (by simp)
      have ht3 := hty 3 (by decide) (by simp)
      cases v0 with
      | u64 c =>
        cases v1 with
        | u64 m =>
          cases v2 with
          | u64 p =>
            cases v3 with
            | bool cl =>
              have hinv0 := hinvs _ (List.Mem.head _)
              have hinv1 := hinvs _ (List.Mem.tail _ (List.Mem.head _))
              let envS := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] tr
              have hle : c.toNat ≤ 1000 := by
                change evalExtExpr 256 envS (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true at hinv0
                have hcmp := evalV3Expr_le_u64 255 envS (.var "counter") (.var "MAX_COUNT") c 1000#64 rfl rfl
                rw [hcmp, ExtVal.bool.injEq, decide_eq_true_eq] at hinv0
                have h1000 : (1000#64 : Word).toNat = 1000 := rfl
                omega
              refine ⟨c, m, p, cl, rfl, hle, fun hclTrue => ?_⟩
              subst hclTrue
              let envT := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool true] tr
              change evalExtExpr 256 envT
                (.binOp .implies (.var "clean")
                  (.binOp .and
                    (.binOp .eq (.var "counter") (.var "mirror"))
                    (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])))) = .bool true at hinv1
              have hbp : evalExtExpr 253 envT (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
                eval_bit_parity_u64_rfl c
              have hcmE : evalExtExpr 254 envT (.binOp .eq (.var "counter") (.var "mirror")) = .bool (c == m) :=
                evalV3Expr_eq_u64 253 envT (.var "counter") (.var "mirror") c m rfl rfl
              have hpeE : evalExtExpr 254 envT (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) =
                  .bool (p == bitParity64 c) :=
                evalV3Expr_eq_u64 253 envT (.var "parity") (.call "bit_parity" [.var "counter"]) p (bitParity64 c) rfl hbp
              have handE := evalV3Expr_and 254 envT _ _ (c == m) (p == bitParity64 c) hcmE hpeE
              have himpE := evalV3Expr_implies 255 envT (.var "clean") _ true ((c == m) && (p == bitParity64 c)) rfl handE
              rw [himpE, ExtVal.bool.injEq] at hinv1
              simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hinv1
              exact hinv1
            | _ => cases ht3
          | _ => cases ht2
        | _ => cases ht1
      | _ => cases ht0
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [selfStabMachine] at hlen
  · rintro ⟨c, m, p, cl, rfl, hle, hcl⟩
    refine ⟨v3ParamsValid_selfStab, ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
    · match i with
      | 0 | 1 | 2 | 3 => rfl
      | i + 4 =>
        have hi4 : i + 4 < 4 := hi
        omega
    · simp only [selfStabMachine, List.mem_cons, List.not_mem_nil, or_false] at hinv
      let envS := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] tr
      rcases hinv with rfl | rfl
      · change evalExtExpr 256 envS (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true
        rw [evalV3Expr_le_u64 255 envS (.var "counter") (.var "MAX_COUNT") c 1000#64 rfl rfl]
        have h1000 : (1000#64 : Word).toNat = 1000 := rfl
        simp only [ExtVal.bool.injEq, decide_eq_true_eq]; omega
      · change evalExtExpr 256 envS
          (.binOp .implies (.var "clean")
            (.binOp .and
              (.binOp .eq (.var "counter") (.var "mirror"))
              (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])))) = .bool true
        cases cl with
        | false => rfl
        | true =>
          obtain ⟨hcm, hpar⟩ := hcl rfl
          have hbp : evalExtExpr 253 envS (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
            eval_bit_parity_u64_rfl c
          have hcmE : evalExtExpr 254 envS (.binOp .eq (.var "counter") (.var "mirror")) = .bool true := by
            rw [evalV3Expr_eq_u64 253 envS _ _ c m rfl rfl, hcm, beq_self_eq_true]
          have hpeE : evalExtExpr 254 envS (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) = .bool true := by
            rw [evalV3Expr_eq_u64 253 envS _ _ p (bitParity64 c) rfl hbp, hpar, beq_self_eq_true]
          have handE := evalV3Expr_and 254 envS _ _ true true hcmE hpeE
          exact evalV3Expr_implies 255 envS (.var "clean") _ true true rfl handE

private theorem v3MachineDomain_selfStab_iff (st : List ExtVal) :
    extMachineDomain selfStabMachine st ↔
      ∃ c m p : Word, ∃ cl : Bool,
        st = [.u64 c, .u64 m, .u64 p, .bool cl] ∧
        c.toNat ≤ 1000 ∧
        (cl = true → c = m ∧ p = bitParity64 c) :=
  v3MachineDomainTrace_selfStab_iff st []

private theorem decMem_u64_0 (m : Word → BitVec 8) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 0 =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0))), 1) := rfl

private theorem decMem_u64_1 (m : Word → BitVec 8) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 1 =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1))), 2) := rfl

private theorem decMem_u64_2 (m : Word → BitVec 8) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 2 =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2))), 3) := rfl

private theorem decMem_bool_3 (m : Word → BitVec 8) (b : Bool)
    (hw : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = if b then 1#64 else 0#64) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .bool 3 =
      some (.bool b, 4) := by
  unfold decodeExtValFromMemAux EXT_TYPE_FUEL
  dsimp only
  rw [hw]
  cases b <;> rfl

private theorem decodeV3ValsFromMem_cons (s : List ExtStructDecl) (e : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (t : ExtType) (ts : List ExtType) (off : Nat)
    (v : ExtVal) (off' : Nat) (vs : List ExtVal) (fin : Nat)
    (hv : decodeExtValFromMemAux s e base m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL t off = some (v, off'))
    (hrest : decodeExtValsFromMem s e base m ts off' EXT_OUT_MAX_WORDS = some (vs, fin)) :
    decodeExtValsFromMem s e base m (t :: ts) off EXT_OUT_MAX_WORDS = some (v :: vs, fin) := by
  unfold decodeExtValsFromMem
  unfold decodeExtValsFromMem.go
  rw [hv]
  dsimp only
  change (match decodeExtValsFromMem s e base m ts off' EXT_OUT_MAX_WORDS with
    | none => none
    | some (vs, fin) => some (v :: vs, fin)) = _
  rw [hrest]

private theorem decodeV3StateFromMem_selfStab (m : Word → BitVec 8) (c mir par cl : Word) (clB : Bool)
    (hr : readOutWords m 4 = [c, mir, par, cl])
    (hcl : cl = if clB then 1#64 else 0#64) :
    decodeExtStateFromMem selfStabMachine.structs selfStabMachine.enums selfStabMachine.states OUT_BASE m EXT_OUT_MAX_WORDS =
      some ([.u64 c, .u64 mir, .u64 par, .bool clB], 4) := by
  have r0 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = c := by
    have h := congrArg (fun xs => xs[0]?) hr; simpa [readOutWords, readOutWordsAt] using h
  have r1 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = mir := by
    have h := congrArg (fun xs => xs[1]?) hr; simpa [readOutWords, readOutWordsAt] using h
  have r2 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = par := by
    have h := congrArg (fun xs => xs[2]?) hr; simpa [readOutWords, readOutWordsAt] using h
  have r3 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = if clB then 1#64 else 0#64 := by
    have h := congrArg (fun xs => xs[3]?) hr; rw [← hcl]; simpa [readOutWords, readOutWordsAt] using h
  unfold decodeExtStateFromMem
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  have hst0 : selfStabMachine.states.map (·.ty) = [.u64, .u64, .u64, .bool] := rfl
  rw [hs0, he0, hst0]
  exact decodeV3ValsFromMem_cons [] [] OUT_BASE m .u64 _ 0 (.u64 c) 1 _ 4 (by rw [decMem_u64_0, r0])
    (decodeV3ValsFromMem_cons [] [] OUT_BASE m .u64 _ 1 (.u64 mir) 2 _ 4 (by rw [decMem_u64_1, r1])
      (decodeV3ValsFromMem_cons [] [] OUT_BASE m .u64 _ 2 (.u64 par) 3 _ 4 (by rw [decMem_u64_2, r2])
        (decodeV3ValsFromMem_cons [] [] OUT_BASE m .bool [] 3 (.bool clB) 4 [] 4 (decMem_bool_3 m clB r3) rfl)))

private theorem decodeV3State_selfStab (c mir par : Word) (clB : Bool) :
    decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
      [c, mir, par, if clB then 1#64 else 0#64] =
      some ([.u64 c, .u64 mir, .u64 par, .bool clB], []) := by
  cases clB <;> rfl

/-! ## 5. Symbolic RV64IM Proofs for All 4 Dispatch Branches (`scrub`, `increment`, `reset`, unknown) -/

private theorem rv64_scrub_exec (c m p cl : Word) :
    ∃ steps s',
      stepN steps (initStab [c, m, p, cl] 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = (if BitVec.ult 1000#64 c then 1000#64 else c) ∧
      readOutWords s'.mem 4 = scrubWords [c, m, p, cl] ∧
      (if BitVec.ult 1000#64 c || (c != m || p != bitParity64 c) then
         s'.getReg .x12 = 1#64 ∧
         readEffectAt EFFECT_BASE s'.mem 0 = { tag := 0#64, arg0 := c, arg1 := m, arg2 := 0#64 }
       else if cl != 1#64 then
         s'.getReg .x12 = 1#64 ∧
         readEffectAt EFFECT_BASE s'.mem 0 = { tag := 1#64, arg0 := c, arg1 := 0#64, arg2 := 0#64 }
       else
         s'.getReg .x12 = 0#64) := by
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, hx5_4, hx6_4, hx7_4, hx28_4, hx12_4, hx16_4, hx17_4⟩ :=
    step_load4 c m p cl 0#64
  -- 4: BNE x12, x0, cmd_not_0 (not taken since cmd == 0)
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- 5: ADDI x29, x5, 0
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x29 .x5 0#12 (fetch_at s5 5 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  -- 6: JAL x3, calc_parity (idx 92)
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_reg (by decide) (step_JAL s6 .x3 (BitVec.ofNat 21 ((92 - 6) * 4))
      (fetch_at s6 6 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hr7, if_t rfl, hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  -- Call calc_parity (14 steps) -> returns to idx 7 with x29 = bitParity64 c
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hx29_8', hpr8⟩ :=
    step_calc_parity s7 (CODE_BASE + BitVec.ofNat 64 (4 * 7)) hcode7 hp7 hx3_7 rfl
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp8']; rfl
  have hx29_8 : s8.getReg .x29 = bitParity64 c := by
    rw [hx29_8', hr7, if_f (by decide), hr6, if_t rfl, hr5, hx5_4, add_imm_zero]
  have hx5_8 : s8.getReg .x5 = c := by rw [hpr8 .x5 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx5_4]
  have hx6_8 : s8.getReg .x6 = m := by rw [hpr8 .x6 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx6_4]
  have hx7_8 : s8.getReg .x7 = p := by rw [hpr8 .x7 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx7_4]
  have hx28_8 : s8.getReg .x28 = cl := by rw [hpr8 .x28 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx28_4]
  have hx1_8 : s8.getReg .x1 = HALT_ADDR := by rw [hpr8 .x1 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx1_4]
  have hx16_8 : s8.getReg .x16 = OUT_BASE := by rw [hpr8 .x16 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx16_4]
  have hx17_8 : s8.getReg .x17 = EFFECT_BASE := by rw [hpr8 .x17 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx17_4]
  -- 7: ADDI x30, x0, 1000
  obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
    mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at s8 7 _ (hc8.trans hcode7) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp9', hp8]; rfl
  have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_t rfl, MachineState.getReg_x0]; rfl
  have hx5_9 : s9.getReg .x5 = c := by rw [hr9, if_f (by decide), hx5_8]
  -- 8: BLTU x30, x5, scrub_repair_clamp (idx 34)
  obtain ⟨s10, hs10, hp10', hc10, _, hk10, hr10⟩ :=
    mk_step_pc (step_BLTU s9 .x30 .x5 (BitVec.ofNat 13 ((34 - 8) * 4))
      (fetch_at s9 8 _ (hc9.trans (hc8.trans hcode7)) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hc10.trans (hc9.trans (hc8.trans hcode7))
  have hk10Eq : s10.cost = { alu := 15, mem := 4, branch := 4, mulDiv := 0 } := by
    rw [hk10, hk9, hk8, hk7, hk6, hk5, hk4]; rfl
  have hpre : stepN 23 (initStab [c, m, p, cl] 0#64) = some s10 :=
    stepN_trans (stepN_trans hs4
      (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]))
      (stepN_trans hs8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]))
  have hx5_10 : s10.getReg .x5 = c := by rw [hr10, hx5_9]
  have hx6_10 : s10.getReg .x6 = m := by rw [hr10, hr9, if_f (by decide), hx6_8]
  have hx7_10 : s10.getReg .x7 = p := by rw [hr10, hr9, if_f (by decide), hx7_8]
  have hx28_10 : s10.getReg .x28 = cl := by rw [hr10, hr9, if_f (by decide), hx28_8]
  have hx29_10 : s10.getReg .x29 = bitParity64 c := by rw [hr10, hr9, if_f (by decide), hx29_8]
  have hx1_10 : s10.getReg .x1 = HALT_ADDR := by rw [hr10, hr9, if_f (by decide), hx1_8]
  have hx16_10 : s10.getReg .x16 = OUT_BASE := by rw [hr10, hr9, if_f (by decide), hx16_8]
  have hx17_10 : s10.getReg .x17 = EFFECT_BASE := by rw [hr10, hr9, if_f (by decide), hx17_8]
  by_cases hgt : BitVec.ult 1000#64 c = true
  · -- Branch B1: counter > 1000 -> scrub_repair_clamp (34..40 -> 45..52)
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by
      rw [hp10', hx30_9, hx5_9, hgt, if_t rfl, hp9]; rfl
    obtain ⟨se, hse, hpe, hce, hke, hre, heff⟩ :=
      step_write_eff s10 34 .x0 .x5 .x6 .x0 hcode10 hp10 hx17_10 rfl rfl rfl rfl (by decide)
    obtain ⟨s11, hs11, hp11', hc11, hm11, hk11, hr11⟩ :=
      mk_step_reg (by decide) (step_ADDI se .x5 .x0 1000#12 (fetch_at se 38 _ (hce.trans hcode10) hpe rfl (by decide)))
    have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hp11', hpe]; rfl
    obtain ⟨s12, hs12, hp12', hc12, hm12, hk12, hr12⟩ :=
      mk_step_reg (by decide) (step_ADDI s11 .x29 .x0 0#12 (fetch_at s11 39 _ (hc11.trans (hce.trans hcode10)) hp11 rfl (by decide)))
    have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 40) := by rw [hp12', hp11]; rfl
    have hjal := step_JAL s12 .x0 (BitVec.ofNat 21 ((45 - 40) * 4))
      (fetch_at s12 40 _ (hc12.trans (hc11.trans (hce.trans hcode10))) hp12 rfl (by decide)) rfl (by rw [hp12]; rfl)
    simp only [MachineState.setReg_x0] at hjal
    obtain ⟨s13, hs13, hp13', hc13, hm13, hk13, hr13⟩ := mk_step_pc hjal
    have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 45) := by rw [hp13', hp12]; rfl
    obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
      step_emit4_ret s13 45 .x5 .x5 .x29 .x0 .x5 0#12 1#12
        (hc13.trans (hc12.trans (hc11.trans (hce.trans hcode10)))) hp13
        (by rw [hr13, hr12, if_f (by decide), hr11, if_f (by decide), hre, hx1_10])
        (by rw [hr13, hr12, if_f (by decide), hr11, if_f (by decide), hre, hx16_10])
        (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have hx5_13 : s13.getReg .x5 = 1000#64 := by rw [hr13, hr12, if_f (by decide), hr11, if_t rfl, MachineState.getReg_x0]; rfl
    have hx29_13 : s13.getReg .x29 = 0#64 := by rw [hr13, hr12, if_t rfl, MachineState.getReg_x0]; rfl
    have hmid : stepN 3 se = some s13 := by
      rw [stepN_cons 2 se s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
    refine ⟨23 + 4 + 3 + 8, sf,
      stepN_trans (stepN_trans (stepN_trans hpre hse) hmid) hsf,
      hpcf, ?_, hx10f, ?_, ?_, ?_⟩
    · rw [hkf, hk13, hk12, hk11, hke, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
    · simp only [hgt, ↓reduceIte]; rw [hx11f, hx5_13]
    · simp only [scrubWords, hgt, ↓reduceIte]; rw [houtf, hx5_13, hx29_13, MachineState.getReg_x0]
    · simp only [hgt, Bool.true_or, ↓reduceIte]
      refine ⟨hx12f, ?_⟩
      rw [hefff, hm13, hm12, hm11, heff, hx5_10, hx6_10, MachineState.getReg_x0]
  · have hgtF : BitVec.ult 1000#64 c = false := Bool.eq_false_iff.mpr hgt
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by
      rw [hp10', hx30_9, hx5_9, hgtF]; simp [hp9]; rfl
    -- 9: BNE x5, x6, scrub_repair_keep (idx 41)
    obtain ⟨s11, hs11, hp11', hc11, _, hk11, hr11⟩ :=
      mk_step_pc (step_BNE s10 .x5 .x6 (BitVec.ofNat 13 ((41 - 9) * 4))
        (fetch_at s10 9 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
    have hcode11 : s11.code = loadWords CODE_BASE candidateWords := hc11.trans hcode10
    have repairKeepHelper : ∀ (st : MachineState) (nPre : Nat),
        stepN nPre (initStab [c, m, p, cl] 0#64) = some st →
        st.code = loadWords CODE_BASE candidateWords →
        st.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) →
        st.cost.le { alu := 15, mem := 4, branch := 6, mulDiv := 0 } →
        st.getReg .x1 = HALT_ADDR → st.getReg .x5 = c → st.getReg .x6 = m →
        st.getReg .x29 = bitParity64 c → st.getReg .x16 = OUT_BASE → st.getReg .x17 = EFFECT_BASE →
        (c != m || p != bitParity64 c) = true →
        ∃ steps s',
          stepN steps (initStab [c, m, p, cl] 0#64) = some s' ∧
          s'.pc = HALT_ADDR ∧ s'.cost.le (candidateCostBound.eval 4) ∧
          s'.getReg .x10 = 0#64 ∧
          s'.getReg .x11 = (if BitVec.ult 1000#64 c then 1000#64 else c) ∧
          readOutWords s'.mem 4 = scrubWords [c, m, p, cl] ∧
          (if BitVec.ult 1000#64 c || (c != m || p != bitParity64 c) then
             s'.getReg .x12 = 1#64 ∧
             readEffectAt EFFECT_BASE s'.mem 0 = { tag := 0#64, arg0 := c, arg1 := m, arg2 := 0#64 }
           else if cl != 1#64 then
             s'.getReg .x12 = 1#64 ∧
             readEffectAt EFFECT_BASE s'.mem 0 = { tag := 1#64, arg0 := c, arg1 := 0#64, arg2 := 0#64 }
           else s'.getReg .x12 = 0#64) := by
      intro st nPre hst hcs hps hks hx1s hx5s hx6s hx29s hx16s hx17s hbad
      obtain ⟨se, hse, hpe, hce, hke, hre, heff⟩ :=
        step_write_eff st 41 .x0 .x5 .x6 .x0 hcs hps hx17s rfl rfl rfl rfl (by decide)
      obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
        step_emit4_ret se 45 .x5 .x5 .x29 .x0 .x5 0#12 1#12 (hce.trans hcs) hpe
          (by rw [hre, hx1s]) (by rw [hre, hx16s]) (by decide)
          rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      refine ⟨nPre + 4 + 8, sf, stepN_trans (stepN_trans hst hse) hsf, hpcf, ?_, hx10f, ?_, ?_, ?_⟩
      · rw [hkf, hke]
        have hcb : candidateCostBound.eval 4 = { alu := 34, mem := 12, branch := 11, mulDiv := 0 } := rfl
        rw [hcb]
        cases hstC : st.cost with
        | mk ca cm cb' cd =>
          rw [hstC] at hks
          obtain ⟨hca, hcm, hcb'', hcd⟩ := hks
          dsimp only at hca hcm hcb'' hcd
          exact ⟨by change ca + 0 + 3 ≤ 34; omega,
                 by change cm + 4 + 4 ≤ 12; omega,
                 by change cb' + 0 + 1 ≤ 11; omega,
                 by change cd + 0 + 0 ≤ 0; omega⟩
      · simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hre, hx5s]
      · simp only [scrubWords, hgtF, Bool.false_eq_true, ↓reduceIte, hbad]
        rw [houtf, hre, hre, hre, hx5s, hx29s, MachineState.getReg_x0]
      · simp only [hgtF, hbad, Bool.false_or, ↓reduceIte]
        refine ⟨hx12f, ?_⟩
        rw [hefff, heff, hx5s, hx6s, MachineState.getReg_x0]
    by_cases hmir : (c != m) = true
    · have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) := by
        rw [hp11', hx5_10, hx6_10, hmir, if_t rfl, hp10]; rfl
      exact repairKeepHelper s11 24
        (stepN_trans hpre (by rw [stepN_one]; exact hs11)) hcode11 hp11
        (by rw [hk11, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩)
        (by rw [hr11, hx1_10]) (by rw [hr11, hx5_10]) (by rw [hr11, hx6_10])
        (by rw [hr11, hx29_10]) (by rw [hr11, hx16_10]) (by rw [hr11, hx17_10])
        (by simp [hmir])
    · have hmirF : (c != m) = false := Bool.eq_false_iff.mpr hmir
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by
        rw [hp11', hx5_10, hx6_10, hmirF]; simp [hp10]; rfl
      -- 10: BNE x7, x29, scrub_repair_keep (idx 41)
      obtain ⟨s12, hs12, hp12', hc12, _, hk12, hr12⟩ :=
        mk_step_pc (step_BNE s11 .x7 .x29 (BitVec.ofNat 13 ((41 - 10) * 4))
          (fetch_at s11 10 _ hcode11 hp11 rfl (by decide)) rfl (by intro _; rw [hp11]; rfl))
      have hcode12 : s12.code = loadWords CODE_BASE candidateWords := hc12.trans hcode11
      have hpre12 : stepN 25 (initStab [c, m, p, cl] 0#64) = some s12 :=
        stepN_trans hpre (by rw [stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])
      by_cases hpar : (p != bitParity64 c) = true
      · have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) := by
          rw [hp12', hr11, hx7_10, hr11, hx29_10, hpar, if_t rfl, hp11]; rfl
        exact repairKeepHelper s12 25 hpre12 hcode12 hp12
          (by rw [hk12, hk11, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩)
          (by rw [hr12, hr11, hx1_10]) (by rw [hr12, hr11, hx5_10]) (by rw [hr12, hr11, hx6_10])
          (by rw [hr12, hr11, hx29_10]) (by rw [hr12, hr11, hx16_10]) (by rw [hr12, hr11, hx17_10])
          (by simp [hpar])
      · have hparF : (p != bitParity64 c) = false := Bool.eq_false_iff.mpr hpar
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
          rw [hp12', hr11, hx7_10, hr11, hx29_10, hparF]; simp [hp11]; rfl
        -- 11: ADDI x31, x0, 1
        obtain ⟨s13, hs13, hp13', hc13, _, hk13, hr13⟩ :=
          mk_step_reg (by decide) (step_ADDI s12 .x31 .x0 1#12 (fetch_at s12 11 _ hcode12 hp12 rfl (by decide)))
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp13', hp12]; rfl
        have hx31_13 : s13.getReg .x31 = 1#64 := by rw [hr13, if_t rfl, MachineState.getReg_x0]; rfl
        have hx28_13 : s13.getReg .x28 = cl := by rw [hr13, if_f (by decide), hr12, hr11, hx28_10]
        -- 12: BNE x28, x31, scrub_promote (idx 21)
        obtain ⟨s14, hs14, hp14', hc14, _, hk14, hr14⟩ :=
          mk_step_pc (step_BNE s13 .x28 .x31 (BitVec.ofNat 13 ((21 - 12) * 4))
            (fetch_at s13 12 _ (hc13.trans hcode12) hp13 rfl (by decide)) rfl (by intro _; rw [hp13]; rfl))
        have hcode14 : s14.code = loadWords CODE_BASE candidateWords := hc14.trans (hc13.trans hcode12)
        have hpre14 : stepN 27 (initStab [c, m, p, cl] 0#64) = some s14 :=
          stepN_trans hpre12 (by rw [stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero])
        have hk14Eq : s14.cost = { alu := 16, mem := 4, branch := 7, mulDiv := 0 } := by
          rw [hk14, hk13, hk12, hk11, hk10Eq]; rfl
        have hx1_14 : s14.getReg .x1 = HALT_ADDR := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx1_10]
        have hx5_14 : s14.getReg .x5 = c := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx5_10]
        have hx6_14 : s14.getReg .x6 = m := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx6_10]
        have hx7_14 : s14.getReg .x7 = p := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx7_10]
        have hx28_14 : s14.getReg .x28 = cl := by rw [hr14, hx28_13]
        have hx29_14 : s14.getReg .x29 = bitParity64 c := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx29_10]
        have hx16_14 : s14.getReg .x16 = OUT_BASE := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx16_10]
        have hx17_14 : s14.getReg .x17 = EFFECT_BASE := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx17_10]
        by_cases hcl : (cl != 1#64) = true
        · -- Branch C: valid_now && clean != 1 -> scrub_promote (21..33)
          have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by
            rw [hp14', hx28_13, hx31_13, hcl, if_t rfl, hp13]; rfl
          obtain ⟨s15, hs15, hp15', hc15, _, hk15, hr15⟩ :=
            mk_step_reg (by decide) (step_ADDI s14 .x28 .x0 1#12 (fetch_at s14 21 _ hcode14 hp14 rfl (by decide)))
          have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp15', hp14]; rfl
          have hx28_15 : s15.getReg .x28 = 1#64 := by rw [hr15, if_t rfl, MachineState.getReg_x0]; rfl
          have hx5_15 : s15.getReg .x5 = c := by rw [hr15, if_f (by decide), hx5_14]
          obtain ⟨se, hse, hpe, hce, hke, hre, heff⟩ :=
            step_write_eff s15 22 .x28 .x5 .x0 .x0 (hc15.trans hcode14) hp15
              (by rw [hr15, if_f (by decide), hx17_14]) rfl rfl rfl rfl (by decide)
          obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
            step_emit4_ret se 26 .x5 .x5 .x29 .x28 .x5 0#12 1#12 (hce.trans (hc15.trans hcode14)) hpe
              (by rw [hre, hr15, if_f (by decide), hx1_14])
              (by rw [hre, hr15, if_f (by decide), hx16_14])
              (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
          refine ⟨27 + 1 + 4 + 8, sf,
            stepN_trans (stepN_trans (stepN_trans hpre14 (by rw [stepN_one]; exact hs15)) hse) hsf,
            hpcf, ?_, hx10f, ?_, ?_, ?_⟩
          · rw [hkf, hke, hk15, hk14Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
          · simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hre, hx5_15]
          · simp only [scrubWords, hgtF, hmirF, hparF, hcl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have hx29_15 : s15.getReg .x29 = bitParity64 c := by rw [hr15, if_f (by decide), hx29_14]
            rw [houtf, hre, hre, hre, hx5_15, hx29_15, hx28_15]
          · simp only [hgtF, hmirF, hparF, hcl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hx12f, ?_⟩
            rw [hefff, heff, hx28_15, hx5_15, MachineState.getReg_x0]
        · -- Branch A: valid_now && clean == 1 (13..20)
          have hclF : (cl != 1#64) = false := Bool.eq_false_iff.mpr hcl
          have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by
            rw [hp14', hx28_13, hx31_13, hclF]; simp [hp13]; rfl
          obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
            step_emit4_ret s14 13 .x5 .x6 .x7 .x28 .x5 0#12 0#12 hcode14 hp14 hx1_14 hx16_14
              (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
          refine ⟨27 + 8, sf, stepN_trans hpre14 hsf, hpcf, ?_, hx10f, ?_, ?_, ?_⟩
          · rw [hkf, hk14Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
          · simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hx5_14]
          · simp only [scrubWords, hgtF, hmirF, hparF, hclF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [houtf, hx5_14, hx6_14, hx7_14, hx28_14]
          · simp only [hgtF, hmirF, hparF, hclF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact hx12f

private theorem rv64_increment_exec (c m p : Word) (cl : Bool)
    (_hle : c.toNat ≤ 1000) (hclInv : cl = true → c = m ∧ p = bitParity64 c) :
    let clW : Word := if cl then 1#64 else 0#64
    ∃ steps s',
      stepN steps (initStab [c, m, p, clW] 1#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x12 = 0#64 ∧
      (if cl && decide (c.toNat < 1000) then
         s'.getReg .x10 = 0#64 ∧
         s'.getReg .x11 = c + 1#64 ∧
         readOutWords s'.mem 4 = [c + 1#64, c + 1#64, bitParity64 (c + 1#64), 1#64]
       else
         s'.getReg .x10 = 1#64 ∧
         s'.getReg .x11 = 0#64 ∧
         readOutWords s'.mem 4 = [c, m, p, clW]) := by
  intro clW
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, hx5_4, hx6_4, hx7_4, hx28_4, hx12_4, hx16_4, _⟩ :=
    step_load4 c m p clW 1#64
  -- 4: BNE x12, x0, cmd_not_0 (taken -> 53)
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- 53: ADDI x31, x0, 1
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at s5 53 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 1#64 := by rw [hr6, if_f (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_t rfl, MachineState.getReg_x0]; rfl
  -- 54: BNE x12, x31, check_cmd2 (not taken -> 55)
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 (BitVec.ofNat 13 ((73 - 54) * 4))
      (fetch_at s6 54 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) := by
    rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  have hpre7 : stepN 7 (initStab [c, m, p, clW] 1#64) = some s7 :=
    stepN_trans hs4 (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero])
  have hk7Eq : s7.cost = { alu := 1, mem := 4, branch := 2, mulDiv := 0 } := by rw [hk7, hk6, hk5, hk4]; rfl
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by rw [hr7, hr6, if_f (by decide), hr5, hx1_4]
  have hx5_7 : s7.getReg .x5 = c := by rw [hr7, hr6, if_f (by decide), hr5, hx5_4]
  have hx6_7 : s7.getReg .x6 = m := by rw [hr7, hr6, if_f (by decide), hr5, hx6_4]
  have hx7_7 : s7.getReg .x7 = p := by rw [hr7, hr6, if_f (by decide), hr5, hx7_4]
  have hx28_7 : s7.getReg .x28 = clW := by rw [hr7, hr6, if_f (by decide), hr5, hx28_4]
  have hx31_7 : s7.getReg .x31 = 1#64 := by rw [hr7, hx31_6]
  have hx16_7 : s7.getReg .x16 = OUT_BASE := by rw [hr7, hr6, if_f (by decide), hr5, hx16_4]
  -- 55: BNE x28, x31, reject (84)
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hr8⟩ :=
    mk_step_pc (step_BNE s7 .x28 .x31 (BitVec.ofNat 13 ((84 - 55) * 4))
      (fetch_at s7 55 _ hcode7 hp7 rfl (by decide)) rfl (by intro _; rw [hp7]; rfl))
  have hcode8 : s8.code = loadWords CODE_BASE candidateWords := hc8.trans hcode7
  have hpre8 : stepN 8 (initStab [c, m, p, clW] 1#64) = some s8 :=
    stepN_trans hpre7 (by rw [stepN_one]; exact hs8)
  cases cl with
  | false =>
    -- clean == 0 -> taken to reject (84..91)
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by
      rw [hp8', hx28_7, hx31_7]; simp [clW, hp7]; rfl
    obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
      step_emit4_ret s8 84 .x5 .x6 .x7 .x28 .x0 1#12 0#12 hcode8 hp8
        (by rw [hr8, hx1_7]) (by rw [hr8, hx16_7]) (by decide)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    refine ⟨8 + 8, sf, stepN_trans hpre8 hsf, hpcf, ?_, hx12f, ?_⟩
    · rw [hkf, hk8, hk7Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hx10f, by rw [hx11f, MachineState.getReg_x0],
             by rw [houtf, hr8, hr8, hr8, hr8, hx5_7, hx6_7, hx7_7, hx28_7]⟩
  | true =>
    obtain ⟨hcm, hpar⟩ := hclInv rfl
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 56) := by
      rw [hp8', hx28_7, hx31_7]; simp [clW, hp7]; rfl
    -- 56: ADDI x30, x0, 1000
    obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
      mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at s8 56 _ hcode8 hp8 rfl (by decide)))
    have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hp9', hp8]; rfl
    have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_t rfl, MachineState.getReg_x0]; rfl
    have hx5_9 : s9.getReg .x5 = c := by rw [hr9, if_f (by decide), hr8, hx5_7]
    -- 57: BGEU x5, x30, reject (84)
    obtain ⟨s10, hs10, hp10', hc10, _, hk10, hr10⟩ :=
      mk_step_pc (step_BGEU s9 .x5 .x30 (BitVec.ofNat 13 ((84 - 57) * 4))
        (fetch_at s9 57 _ (hc9.trans hcode8) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
    have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hc10.trans (hc9.trans hcode8)
    have hpre10 : stepN 10 (initStab [c, m, p, clW] 1#64) = some s10 :=
      stepN_trans hpre8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])
    have hk10Eq : s10.cost = { alu := 2, mem := 4, branch := 4, mulDiv := 0 } := by
      rw [hk10, hk9, hk8, hk7Eq]; rfl
    have hx1_10 : s10.getReg .x1 = HALT_ADDR := by rw [hr10, hr9, if_f (by decide), hr8, hx1_7]
    have hx5_10 : s10.getReg .x5 = c := by rw [hr10, hx5_9]
    have hx6_10 : s10.getReg .x6 = m := by rw [hr10, hr9, if_f (by decide), hr8, hx6_7]
    have hx7_10 : s10.getReg .x7 = p := by rw [hr10, hr9, if_f (by decide), hr8, hx7_7]
    have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10, hr9, if_f (by decide), hr8, hx28_7]; rfl
    have hx16_10 : s10.getReg .x16 = OUT_BASE := by rw [hr10, hr9, if_f (by decide), hr8, hx16_7]
    by_cases hlt : c.toNat < 1000
    · have hult : BitVec.ult c 1000#64 = true := by
        unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1000, hlt]
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by
        rw [hp10', hx5_9, hx30_9, hult]; simp [hp9]; rfl
      -- 58: BNE x5, x6, reject (not taken since c == m)
      obtain ⟨s11, hs11, hp11', hc11, _, hk11, hr11⟩ :=
        mk_step_pc (step_BNE s10 .x5 .x6 (BitVec.ofNat 13 ((84 - 58) * 4))
          (fetch_at s10 58 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 59) := by
        rw [hp11', hx5_10, hx6_10, hcm]; simp [hp10]; rfl
      -- 59: ADDI x29, x5, 0
      obtain ⟨s12, hs12, hp12', hc12, _, hk12, hr12⟩ :=
        mk_step_reg (by decide) (step_ADDI s11 .x29 .x5 0#12 (fetch_at s11 59 _ (hc11.trans hcode10) hp11 rfl (by decide)))
      have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 60) := by rw [hp12', hp11]; rfl
      -- 60: JAL x3, calc_parity (92)
      obtain ⟨s13, hs13, hp13', hc13, _, hk13, hr13⟩ :=
        mk_step_reg (by decide) (step_JAL s12 .x3 (BitVec.ofNat 21 ((92 - 60) * 4))
          (fetch_at s12 60 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)) rfl (by rw [hp12]; rfl))
      have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp13', hp12]; rfl
      have hx3_13 : s13.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hr13, if_t rfl, hp12]; rfl
      have hcode13 : s13.code = loadWords CODE_BASE candidateWords := hc13.trans (hc12.trans (hc11.trans hcode10))
      -- calc_parity (14 steps) -> 61
      obtain ⟨s14, hs14, hp14', hc14, _, hk14, hx29_14', hpr14⟩ :=
        step_calc_parity s13 (CODE_BASE + BitVec.ofNat 64 (4 * 61)) hcode13 hp13 hx3_13 rfl
      have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hp14']; rfl
      have hx29_14 : s14.getReg .x29 = bitParity64 c := by
        rw [hx29_14', hr13, if_f (by decide), hr12, if_t rfl, hr11, hx5_10, add_imm_zero]
      have hx7_14 : s14.getReg .x7 = p := by
        rw [hpr14 .x7 (by decide) (by decide), hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx7_10]
      have hx5_14 : s14.getReg .x5 = c := by
        rw [hpr14 .x5 (by decide) (by decide), hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx5_10]
      -- 61: BNE x7, x29, reject (not taken since p == bitParity64 c)
      obtain ⟨s15, hs15, hp15', hc15, _, hk15, hr15⟩ :=
        mk_step_pc (step_BNE s14 .x7 .x29 (BitVec.ofNat 13 ((84 - 61) * 4))
          (fetch_at s14 61 _ (hc14.trans hcode13) hp14 rfl (by decide)) rfl (by intro _; rw [hp14]; rfl))
      have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 62) := by
        rw [hp15', hx7_14, hx29_14, hpar]; simp [hp14]; rfl
      -- 62: ADDI x5, x5, 1
      obtain ⟨s16, hs16, hp16', hc16, _, hk16, hr16⟩ :=
        mk_step_reg (by decide) (step_ADDI s15 .x5 .x5 1#12 (fetch_at s15 62 _ (hc15.trans (hc14.trans hcode13)) hp15 rfl (by decide)))
      have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hp16', hp15]; rfl
      have hx5_16 : s16.getReg .x5 = c + 1#64 := by
        rw [hr16, if_t rfl, hr15, hx5_14]; rfl
      -- 63: ADDI x29, x5, 0
      obtain ⟨s17, hs17, hp17', hc17, _, hk17, hr17⟩ :=
        mk_step_reg (by decide) (step_ADDI s16 .x29 .x5 0#12 (fetch_at s16 63 _ (hc16.trans (hc15.trans (hc14.trans hcode13))) hp16 rfl (by decide)))
      have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 64) := by rw [hp17', hp16]; rfl
      -- 64: JAL x3, calc_parity (92)
      obtain ⟨s18, hs18, hp18', hc18, _, hk18, hr18⟩ :=
        mk_step_reg (by decide) (step_JAL s17 .x3 (BitVec.ofNat 21 ((92 - 64) * 4))
          (fetch_at s17 64 _ (hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13)))) hp17 rfl (by decide)) rfl (by rw [hp17]; rfl))
      have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp18', hp17]; rfl
      have hx3_18 : s18.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hr18, if_t rfl, hp17]; rfl
      have hcode18 : s18.code = loadWords CODE_BASE candidateWords :=
        hc18.trans (hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13))))
      -- calc_parity (14 steps) -> 65
      obtain ⟨s19, hs19, hp19', hc19, _, hk19, hx29_19', hpr19⟩ :=
        step_calc_parity s18 (CODE_BASE + BitVec.ofNat 64 (4 * 65)) hcode18 hp18 hx3_18 rfl
      have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hp19']; rfl
      have hx29_19 : s19.getReg .x29 = bitParity64 (c + 1#64) := by
        rw [hx29_19', hr18, if_f (by decide), hr17, if_t rfl, hx5_16, add_imm_zero]
      have hx5_19 : s19.getReg .x5 = c + 1#64 := by
        rw [hpr19 .x5 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide), hx5_16]
      have hx28_19 : s19.getReg .x28 = 1#64 := by
        rw [hpr19 .x28 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide),
            hr16, if_f (by decide), hr15, hpr14 .x28 (by decide) (by decide),
            hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx28_10]
      have hx1_19 : s19.getReg .x1 = HALT_ADDR := by
        rw [hpr19 .x1 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide),
            hr16, if_f (by decide), hr15, hpr14 .x1 (by decide) (by decide),
            hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx1_10]
      have hx16_19 : s19.getReg .x16 = OUT_BASE := by
        rw [hpr19 .x16 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide),
            hr16, if_f (by decide), hr15, hpr14 .x16 (by decide) (by decide),
            hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx16_10]
      obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
        step_emit4_ret s19 65 .x5 .x5 .x29 .x28 .x5 0#12 0#12 (hc19.trans hcode18) hp19
          hx1_19 hx16_19 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      have hmid1 : stepN 3 s10 = some s13 := by
        rw [stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
      have hmid2 : stepN 4 s14 = some s18 := by
        rw [stepN_cons 3 s14 s15 hs15, stepN_cons 2 s15 s16 hs16, stepN_cons 1 s16 s17 hs17,
            stepN_cons 0 s17 s18 hs18, stepN_zero]
      refine ⟨10 + 3 + 14 + 4 + 14 + 8, sf,
        stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hpre10 hmid1) hs14) hmid2) hs19) hsf,
        hpcf, ?_, hx12f, ?_⟩
      · rw [hkf, hk19, hk18, hk17, hk16, hk15, hk14, hk13, hk12, hk11, hk10Eq]
        exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [Bool.true_and, hlt, decide_true, ↓reduceIte]
        exact ⟨hx10f, by rw [hx11f, hx5_19], by rw [houtf, hx5_19, hx29_19, hx28_19]⟩
    · -- counter == 1000 -> taken to reject (84..91)
      have hult : BitVec.ult c 1000#64 = false := by
        unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1000, hlt]
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by
        rw [hp10', hx5_9, hx30_9, hult]; simp [hp9]; rfl
      obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
        step_emit4_ret s10 84 .x5 .x6 .x7 .x28 .x0 1#12 0#12 hcode10 hp10
          hx1_10 hx16_10 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      refine ⟨10 + 8, sf, stepN_trans hpre10 hsf, hpcf, ?_, hx12f, ?_⟩
      · rw [hkf, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [Bool.true_and, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hx10f, by rw [hx11f, MachineState.getReg_x0],
               by rw [houtf, hx5_10, hx6_10, hx7_10, hx28_10]; rfl⟩

private theorem rv64_reset_exec (c m p cl : Word) :
    ∃ steps s',
      stepN steps (initStab [c, m, p, cl] 2#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = [0#64, 0#64, 0#64, 1#64] := by
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, _, _, _, _, hx12_4, hx16_4, _⟩ :=
    step_load4 c m p cl 2#64
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at s5 53 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 2#64 := by rw [hr6, if_f (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 (BitVec.ofNat 13 ((73 - 54) * 4))
      (fetch_at s6 54 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 73) := by
    rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at s7 73 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 74) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = 2#64 := by rw [hr8, if_f (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 (BitVec.ofNat 13 ((84 - 74) * 4))
      (fetch_at s8 74 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 75) := by
    rw [hp9', hx12_8, hx31_8]; simp [hp8]; rfl
  obtain ⟨s10, hs10, hp10', hc10, _, hk10, hr10⟩ :=
    mk_step_reg (by decide) (step_ADDI s9 .x28 .x0 1#12
      (fetch_at s9 75 _ (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9 rfl (by decide)))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 76) := by rw [hp10', hp9]; rfl
  have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s10 76 .x0 .x0 .x0 .x28 .x0 0#12 0#12
      (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))))) hp10
      (by rw [hr10, if_f (by decide), hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx1_4])
      (by rw [hr10, if_f (by decide), hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 6 s4 = some s10 := by
    rw [stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7,
        stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]
  refine ⟨4 + 6 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hsf, hpcf, ?_, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f, ?_⟩
  · rw [hkf, hk10, hk9, hk8, hk7, hk6, hk5, hk4]; exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [houtf, hx28_10, MachineState.getReg_x0]

private theorem rv64_unknown_exec (c m p cl cmd : Word)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) (h2 : cmd ≠ 2#64) :
    ∃ steps s',
      stepN steps (initStab [c, m, p, cl] cmd) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = [c, m, p, cl] := by
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, hx5_4, hx6_4, hx7_4, hx28_4, hx12_4, hx16_4, _⟩ :=
    step_load4 c m p cl cmd
  have bne0 : (cmd != 0#64) = true := by simp [bne, beq_false_of_ne h0]
  have bne1 : (cmd != 1#64) = true := by simp [bne, beq_false_of_ne h1]
  have bne2 : (cmd != 2#64) = true := by simp [bne, beq_false_of_ne h2]
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp5', hx12_4, MachineState.getReg_x0, bne0, if_t rfl, hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at s5 53 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = cmd := by rw [hr6, if_f (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 (BitVec.ofNat 13 ((73 - 54) * 4))
      (fetch_at s6 54 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 73) := by
    rw [hp7', hx12_6, hx31_6, bne1, if_t rfl, hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at s7 73 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 74) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = cmd := by rw [hr8, if_f (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 (BitVec.ofNat 13 ((84 - 74) * 4))
      (fetch_at s8 74 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by
    rw [hp9', hx12_8, hx31_8, bne2, if_t rfl, hp8]; rfl
  obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s9 84 .x5 .x6 .x7 .x28 .x0 1#12 0#12
      (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9
      (by rw [hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx1_4])
      (by rw [hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 5 s4 = some s9 := by
    rw [stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7,
        stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]
  refine ⟨4 + 5 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hsf, hpcf, ?_, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f, ?_⟩
  · rw [hkf, hk9, hk8, hk7, hk6, hk5, hk4]; exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [houtf, hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hx5_4, hx6_4, hx7_4, hx28_4]

/-! ## 6. Operational Semantics (`denoteExtMachineValid`) Lemmas for All 3 Handlers -/

private theorem extractV3StateVals_selfStab (vars : List (String × ExtVal))
    (c m p : Word) (cl : Bool)
    (hc : lookupStr vars "counter" = some (.u64 c))
    (hm : lookupStr vars "mirror" = some (.u64 m))
    (hp : lookupStr vars "parity" = some (.u64 p))
    (hcl : lookupStr vars "clean" = some (.bool cl)) :
    extractExtStateVals selfStabMachine.structs selfStabMachine.enums selfStabMachine.states vars =
      some [.u64 c, .u64 m, .u64 p, .bool cl] := by
  change (match lookupStr vars "counter" with
    | none => none
    | some v0 =>
      if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v0 .u64) .u64 then
        (match lookupStr vars "mirror" with
         | none => none
         | some v1 =>
           if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v1 .u64) .u64 then
             (match lookupStr vars "parity" with
              | none => none
              | some v2 =>
                if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v2 .u64) .u64 then
                  (match lookupStr vars "clean" with
                   | none => none
                   | some v3 =>
                     if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v3 .bool) .bool then
                       some [coerceExtValToType [] [] EXT_TYPE_FUEL v3 .bool]
                     else none).map (coerceExtValToType [] [] EXT_TYPE_FUEL v2 .u64 :: ·)
                else none).map (coerceExtValToType [] [] EXT_TYPE_FUEL v1 .u64 :: ·)
           else none).map (coerceExtValToType [] [] EXT_TYPE_FUEL v0 .u64 :: ·)
      else none) = _
  rw [hc, hm, hp, hcl]; rfl

private theorem decVal_u64 (w : Word) (rest : List Word) :
    decodeExtVal [] [] .u64 (w :: rest) = some (.u64 w, rest) := rfl

private theorem decVal_bool (w : Word) (rest : List Word) :
    decodeExtVal [] [] .bool (w :: rest) =
      (if w == 0#64 then some (.bool false, rest)
       else if w == 1#64 then some (.bool true, rest)
       else none) := rfl

private theorem decodeV3MachineOut_selfStab_ok_u64_noeff (s' : MachineState) (cmd c m p rep : Word) (cl : Bool)
    (hokTy : extCmdOkTy selfStabMachine cmd = .u64)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = rep) (hx12 : s'.getReg .x12 = 0#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64]) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' =
      some { status := 0#64, reply := some (.u64 rep),
              postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] } := by
  unfold decodeExtMachineOut
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  rw [hokTy, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl, hs0, he0]
  rfl

private theorem decodeV3MachineOut_selfStab_ok_u64_eff0 (s' : MachineState) (c m p rep ec em0 : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = rep) (hx12 : s'.getReg .x12 = 1#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64])
    (heff : readEffectAt EFFECT_BASE s'.mem 0 = { tag := 0#64, arg0 := ec, arg1 := em0, arg2 := 0#64 }) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine 0#64) s' =
      some { status := 0#64, reply := some (.u64 rep),
              postState := [.u64 c, .u64 m, .u64 p, .bool cl],
              effects := [{ name := "fault_detected", tag := 0, args := [.u64 ec, .u64 em0] }] } := by
  unfold decodeExtMachineOut
  have hok : extCmdOkTy selfStabMachine 0#64 = .u64 := rfl
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  have heffs : selfStabMachine.effects =
      [{ name := "fault_detected", tag := 0, params := [{ name := "raw_count", ty := .u64 }, { name := "raw_mirror", ty := .u64 }] },
       { name := "fault_repaired", tag := 1, params := [{ name := "repaired_count", ty := .u64 }] }] := rfl
  have hreFun : readEffects s'.mem =
      fun n => if n = 1 then [{ tag := 0#64, arg0 := ec, arg1 := em0, arg2 := 0#64 }]
               else readEffects s'.mem n := by
    funext n; split
    · next hn => subst hn; change [readEffectAt EFFECT_BASE s'.mem 0] = _; rw [heff]
    · rfl
  rw [hok, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl,
      hs0, he0, heffs, hreFun]
  rfl

private theorem decodeV3MachineOut_selfStab_ok_u64_eff1 (s' : MachineState) (c m p rep ec : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = rep) (hx12 : s'.getReg .x12 = 1#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64])
    (heff : readEffectAt EFFECT_BASE s'.mem 0 = { tag := 1#64, arg0 := ec, arg1 := 0#64, arg2 := 0#64 }) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine 0#64) s' =
      some { status := 0#64, reply := some (.u64 rep),
              postState := [.u64 c, .u64 m, .u64 p, .bool cl],
              effects := [{ name := "fault_repaired", tag := 1, args := [.u64 ec] }] } := by
  unfold decodeExtMachineOut
  have hok : extCmdOkTy selfStabMachine 0#64 = .u64 := rfl
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  have heffs : selfStabMachine.effects =
      [{ name := "fault_detected", tag := 0, params := [{ name := "raw_count", ty := .u64 }, { name := "raw_mirror", ty := .u64 }] },
       { name := "fault_repaired", tag := 1, params := [{ name := "repaired_count", ty := .u64 }] }] := rfl
  have hreFun : readEffects s'.mem =
      fun n => if n = 1 then [{ tag := 1#64, arg0 := ec, arg1 := 0#64, arg2 := 0#64 }]
               else readEffects s'.mem n := by
    funext n; split
    · next hn => subst hn; change [readEffectAt EFFECT_BASE s'.mem 0] = _; rw [heff]
    · rfl
  rw [hok, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl,
      hs0, he0, heffs, hreFun]
  rfl

private theorem decodeV3MachineOut_selfStab_ok_unit_noeff (s' : MachineState) (c m p : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = 0#64) (hx12 : s'.getReg .x12 = 0#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64]) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine 2#64) s' =
      some { status := 0#64, reply := some .unit,
              postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] } := by
  unfold decodeExtMachineOut
  have hok : extCmdOkTy selfStabMachine 2#64 = .unit := rfl
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  rw [hok, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl, hs0, he0]
  rfl

private theorem decodeV3MachineOut_selfStab_reject (s' : MachineState) (cmd c m p : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 1#64) (hx12 : s'.getReg .x12 = 0#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64]) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' =
      some { status := 1#64, reply := none,
              postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] } := by
  unfold decodeExtMachineOut
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  rw [hx10, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl, hs0, he0]
  rfl

private theorem lookup_scrub : lookupExtHandler selfStabMachine.handlers 0 = some selfStabMachine.handlers[0] := rfl
private theorem lookup_inc : lookupExtHandler selfStabMachine.handlers 1 = some selfStabMachine.handlers[1] := rfl
private theorem lookup_reset : lookupExtHandler selfStabMachine.handlers 2 = some selfStabMachine.handlers[2] := rfl

private theorem exec_scrub_prefix (env0 : ExtEnv) (c : Word) (validNow : Bool) (res : ExtStmtResult)
    (hclamped : evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter")) = .u64 c)
    (hvalidE : evalExtExpr EXT_EVAL_FUEL (env0.bind "clamped" (.u64 c))
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"]))) = .bool validNow)
    (hrest : ExecExtStmtsAux 126 ((env0.bind "clamped" (.u64 c)).bind "valid_now" (.bool validNow))
      [] [] false selfStabMachine.handlers[0].stmts.tail.tail res) :
    ExecExtStmts env0 selfStabMachine.handlers[0].stmts res := by
  change evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter")) ≠ .err ∧
    ExecExtStmtsAux 127 (env0.bind "clamped" (evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter"))))
      [] [] false selfStabMachine.handlers[0].stmts.tail res
  rw [hclamped]
  refine ⟨ExtVal.noConfusion, ?_⟩
  change evalExtExpr EXT_EVAL_FUEL (env0.bind "clamped" (.u64 c))
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"]))) ≠ .err ∧
    ExecExtStmtsAux 126 ((env0.bind "clamped" (.u64 c)).bind "valid_now" (evalExtExpr EXT_EVAL_FUEL (env0.bind "clamped" (.u64 c))
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])))))
      [] [] false selfStabMachine.handlers[0].stmts.tail.tail res
  rw [hvalidE]
  exact ⟨ExtVal.noConfusion, hrest⟩

private theorem exec_ifElse_true (f : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (cond : ExtExpr) (t e rest : List ExtStmt) (res : ExtStmtResult)
    (hc : evalExtPred env cond)
    (hnext : ExecExtStmtsAux f env em dec pers (t ++ rest) res) :
    ExecExtStmtsAux (f + 1) env em dec pers (.ifElse cond t e :: rest) res :=
  Or.inl ⟨hc, hnext⟩

private theorem exec_ifElse_false (f : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (cond : ExtExpr) (t e rest : List ExtStmt) (res : ExtStmtResult)
    (hc : evalExtPredFalse env cond)
    (hnext : ExecExtStmtsAux f env em dec pers (e ++ rest) res) :
    ExecExtStmtsAux (f + 1) env em dec pers (.ifElse cond t e :: rest) res :=
  Or.inr ⟨hc, hnext⟩

private theorem exec_nextAssign_var (f : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (nm : String) (e : ExtExpr) (v : ExtVal)
    (rest : List ExtStmt) (res : ExtStmtResult)
    (hv : evalExtExpr EXT_EVAL_FUEL env e = v) (hne : v ≠ .err)
    (hnext : ExecExtStmtsAux f { env with vars := updateStr env.vars nm v } em dec pers rest res) :
    ExecExtStmtsAux (f + 1) env em dec pers (.nextAssign (.var nm) e :: rest) res := by
  unfold ExecExtStmtsAux; dsimp only; rw [hv]
  refine ⟨hne, ?_⟩
  cases hv' : v with
  | err => exact absurd hv' hne
  | _ => subst hv'; exact hnext

private theorem denote_scrub_valid (c m p : Word) (cl : Bool) (hle : c.toNat ≤ 1000)
    (hclInv : cl = true → c = m ∧ p = bitParity64 c) :
    let validNow := (c == m) && (p == bitParity64 c)
    let out : ExtMachineOut :=
      if validNow && cl then
        { status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }
      else if !validNow then
        { status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool false],
           effects := [{ name := "fault_detected", tag := 0, args := [.u64 c, .u64 m] }] }
      else
        { status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool true],
           effects := [{ name := "fault_repaired", tag := 1, args := [.u64 c] }] }
    denoteExtMachineValid selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] 0#64 [] out none := by
  intro validNow out
  unfold denoteExtMachineValid
  have h0 : (0#64 : Word).toNat = 0 := rfl
  rw [h0, lookup_scrub]
  dsimp only
  let env0 : ExtEnv :=
    { locals := [],
       vars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                ("MAX_COUNT", .u64 1000#64)],
       oldVars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                   ("MAX_COUNT", .u64 1000#64)],
       defs := selfStabMachine.defs,
       structs := [],
       enums := [] }
  have h1000 : (1000#64 : Word).toNat = 1000 := rfl
  have hclamped : evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter")) = .u64 c := by
    have hgtF : evalExtExpr 255 env0 (.binOp .gt (.var "counter") (.var "MAX_COUNT")) = .bool false := by
      rw [evalV3Expr_gt_u64 254 env0 _ _ c 1000#64 rfl rfl]
      congr 1; exact decide_eq_false (by omega)
    exact evalV3Expr_ite_false 255 env0 _ _ _ hgtF
  let env1 := env0.bind "clamped" (.u64 c)
  have hbp1 : evalExtExpr 253 env1 (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
    eval_bit_parity_u64_rfl c
  have hvalidE : evalExtExpr EXT_EVAL_FUEL env1
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"]))) = .bool validNow := by
    have hleE : evalExtExpr 254 env1 (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true := by
      rw [evalV3Expr_le_u64 253 env1 _ _ c 1000#64 rfl rfl]
      congr 1; exact decide_eq_true (by omega)
    have hcmE : evalExtExpr 254 env1 (.binOp .eq (.var "counter") (.var "mirror")) = .bool (c == m) :=
      evalV3Expr_eq_u64 253 env1 _ _ c m rfl rfl
    have hpeE : evalExtExpr 254 env1 (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) =
        .bool (p == bitParity64 c) :=
      evalV3Expr_eq_u64 253 env1 _ _ p (bitParity64 c) rfl hbp1
    have hand1 := evalV3Expr_and 254 env1 _ _ true (c == m) hleE hcmE
    rw [Bool.true_and] at hand1
    exact evalV3Expr_and 255 env1 _ _ (c == m) (p == bitParity64 c) hand1 hpeE
  let env2 := env1.bind "valid_now" (.bool validNow)
  cases hvn : validNow with
  | true =>
    have hcmEq : c = m := by
      have h1 : (c == m && p == bitParity64 c) = true := hvn
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
    have hparEq : p = bitParity64 c := by
      have h1 : (c == m && p == bitParity64 c) = true := hvn
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2
    cases cl with
    | true =>
      refine ⟨rfl, .ok env2 (.u64 c) [] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
      · apply exec_scrub_prefix env0 c validNow _ hclamped hvalidE
        have hcond : evalExtPred env2 (.binOp .and (.var "valid_now") (.var "clean")) :=
          evalV3Expr_and 255 env2 (.var "valid_now") (.var "clean") true true
            (evalV3Expr_var_some 254 env2 "valid_now" (.bool true) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn])) rfl
        exact exec_ifElse_true 125 env2 [] [] false _ _ _ [] _ hcond ⟨ExtVal.noConfusion, rfl⟩
      · simp [out, hvn]
      · simp only [out, hvn, Bool.and_self, ↓reduceIte]; rfl
      · simp only [out, hvn, Bool.and_self, ↓reduceIte]
        exact extractV3StateVals_selfStab env2.vars c m p true rfl rfl rfl rfl
      · simp [out, hvn]
    | false =>
      let env3 := { env2 with vars := updateStr env2.vars "clean" (.bool true) }
      let ev : ExtEffectEvent := { name := "fault_repaired", tag := 1, args := [.u64 c] }
      let env4 := { env3 with traceEffects := env3.traceEffects ++ [ev] }
      refine ⟨rfl, .ok env4 (.u64 c) [ev] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
      · apply exec_scrub_prefix env0 c validNow _ hclamped hvalidE
        have hcond1 : evalExtPredFalse env2 (.binOp .and (.var "valid_now") (.var "clean")) :=
          evalV3Expr_and 255 env2 (.var "valid_now") (.var "clean") true false
            (evalV3Expr_var_some 254 env2 "valid_now" (.bool true) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn])) rfl
        have hcond2 : evalExtPredFalse env2 (.unOp .not (.var "valid_now")) :=
          evalV3Expr_not 255 env2 (.var "valid_now") true
            (evalV3Expr_var_some 254 env2 "valid_now" (.bool true) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn]))
        apply exec_ifElse_false 125 env2 [] [] false _ _ _ [] _ hcond1
        apply exec_ifElse_false 124 env2 [] [] false _ _ _ [] _ hcond2
        refine ⟨ExtVal.noConfusion, ?_⟩
        simp only [applyExtLValueUpdate]
        refine ⟨fun a ha => by simp only [List.map, List.mem_singleton] at ha; subst ha; exact ExtVal.noConfusion, ?_⟩
        exact ⟨ExtVal.noConfusion, rfl⟩
      · simp [out, hvn]
      · simp only [out, hvn, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [out, hvn, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        subst hcmEq; subst hparEq
        exact extractV3StateVals_selfStab env4.vars c c (bitParity64 c) true rfl rfl rfl rfl
      · simp [out, hvn, ev]
  | false =>
    let env3 := { env2 with vars := updateStr env2.vars "counter" (.u64 c) }
    let env4 := { env3 with vars := updateStr env3.vars "mirror" (.u64 c) }
    let env5 := { env4 with vars := updateStr env4.vars "parity" (.u64 (bitParity64 c)) }
    let env6 := { env5 with vars := updateStr env5.vars "clean" (.bool false) }
    let ev : ExtEffectEvent := { name := "fault_detected", tag := 0, args := [.u64 c, .u64 m] }
    let env7 := { env6 with traceEffects := env6.traceEffects ++ [ev] }
    have hbp4 : evalExtExpr EXT_EVAL_FUEL env4 (.call "bit_parity" [.var "clamped"]) = .u64 (bitParity64 c) :=
      eval_bit_parity_u64_rfl c
    refine ⟨rfl, .ok env7 (.u64 c) [ev] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
    · apply exec_scrub_prefix env0 c validNow _ hclamped hvalidE
      have hcond1 : evalExtPredFalse env2 (.binOp .and (.var "valid_now") (.var "clean")) :=
        evalV3Expr_and 255 env2 (.var "valid_now") (.var "clean") false cl
          (evalV3Expr_var_some 254 env2 "valid_now" (.bool false) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn])) rfl
      have hcond2 : evalExtPred env2 (.unOp .not (.var "valid_now")) :=
        evalV3Expr_not 255 env2 (.var "valid_now") false
          (evalV3Expr_var_some 254 env2 "valid_now" (.bool false) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn]))
      apply exec_ifElse_false 125 env2 [] [] false _ _ _ [] _ hcond1
      apply exec_ifElse_true 124 env2 [] [] false _ _ _ [] _ hcond2
      apply exec_nextAssign_var 123 env2 [] [] false "counter" (.var "clamped") (.u64 c) _ _ rfl ExtVal.noConfusion
      apply exec_nextAssign_var 122 env3 [] [] false "mirror" (.var "clamped") (.u64 c) _ _ rfl ExtVal.noConfusion
      apply exec_nextAssign_var 121 env4 [] [] false "parity" (.call "bit_parity" [.var "clamped"]) (.u64 (bitParity64 c)) _ _ hbp4 ExtVal.noConfusion
      apply exec_nextAssign_var 120 env5 [] [] false "clean" (.boolLit false) (.bool false) _ _ rfl ExtVal.noConfusion
      refine ⟨fun a ha => by simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> exact ExtVal.noConfusion, ?_⟩
      exact ⟨ExtVal.noConfusion, rfl⟩
    · simp [out, hvn]
    · simp only [out, hvn, Bool.false_and, Bool.not_false, ↓reduceIte]; rfl
    · simp only [out, hvn, Bool.false_and, Bool.not_false, ↓reduceIte]
      exact extractV3StateVals_selfStab env7.vars c c (bitParity64 c) false rfl rfl rfl rfl
    · simp [out, hvn, ev]

private theorem denote_increment_valid (c m p : Word) (cl : Bool)
    (hle : c.toNat ≤ 1000) (hclInv : cl = true → c = m ∧ p = bitParity64 c) :
    let out : ExtMachineOut :=
      if cl && decide (c.toNat < 1000) then
        { status := 0#64, reply := some (.u64 (c + 1#64)),
           postState := [.u64 (c + 1#64), .u64 (c + 1#64), .u64 (bitParity64 (c + 1#64)), .bool true],
           effects := [] }
      else
        { status := 1#64, reply := none,
           postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }
    denoteExtMachineValid selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] 1#64 [] out none := by
  intro out
  unfold denoteExtMachineValid
  have h1 : (1#64 : Word).toNat = 1 := rfl
  rw [h1, lookup_inc]
  dsimp only
  let env0 : ExtEnv :=
    { locals := [],
       vars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                ("MAX_COUNT", .u64 1000#64)],
       oldVars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                   ("MAX_COUNT", .u64 1000#64)],
       defs := selfStabMachine.defs,
       structs := [],
       enums := [] }
  have h1000 : (1000#64 : Word).toNat = 1000 := rfl
  cases cl with
  | false =>
    refine ⟨rfl, .reject [] true, ?_, ?_⟩
    · unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux
      right
      exact ⟨rfl, rfl⟩
    · simp [out]
  | true =>
    obtain ⟨hcm, hpar⟩ := hclInv rfl
    have hr1 : evalExtPred env0 (.var "clean") := rfl
    have hr2 : evalExtPred env0 (.binOp .le (.var "counter") (.var "MAX_COUNT")) := by
      change evalExtExpr 256 env0 (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true
      rw [evalV3Expr_le_u64 255 env0 _ _ c 1000#64 rfl rfl]
      congr 1; exact decide_eq_true (by omega)
    have hr3 : evalExtPred env0 (.binOp .eq (.var "counter") (.var "mirror")) := by
      change evalExtExpr 256 env0 (.binOp .eq (.var "counter") (.var "mirror")) = .bool true
      rw [evalV3Expr_eq_u64 255 env0 _ _ c m rfl rfl, hcm, beq_self_eq_true]
    have hr4 : evalExtPred env0 (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) := by
      change evalExtExpr 256 env0 (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) = .bool true
      have hbp : evalExtExpr 255 env0 (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
        eval_bit_parity_u64_rfl c
      rw [evalV3Expr_eq_u64 255 env0 _ _ p (bitParity64 c) rfl hbp, hpar, beq_self_eq_true]
    by_cases hlt : c.toNat < 1000
    · have hr5 : evalExtPred env0 (.binOp .lt (.var "counter") (.var "MAX_COUNT")) := by
        change evalExtExpr 256 env0 (.binOp .lt (.var "counter") (.var "MAX_COUNT")) = .bool true
        rw [evalV3Expr_lt_u64 255 env0 _ _ c 1000#64 rfl rfl]
        congr 1; exact decide_eq_true (by omega)
      let env1 := env0.bind "next_val" (.u64 (c + 1#64))
      let env2 := { env1 with vars := updateStr env1.vars "counter" (.u64 (c + 1#64)) }
      let env3 := { env2 with vars := updateStr env2.vars "mirror" (.u64 (c + 1#64)) }
      let env4 := { env3 with vars := updateStr env3.vars "parity" (.u64 (bitParity64 (c + 1#64))) }
      have hbpNext : evalExtExpr EXT_EVAL_FUEL env3 (.call "bit_parity" [.var "next_val"]) =
          .u64 (bitParity64 (c + 1#64)) :=
        eval_bit_parity_u64_rfl (c + 1#64)
      refine ⟨rfl, .ok env4 (.u64 (c + 1#64)) [] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
      · change ExecExtStmts env0 selfStabMachine.handlers[1].stmts (.ok env4 (.u64 (c + 1#64)) [] [] false)
        unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only [selfStabMachine]
        left; refine ⟨hr1, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr2, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr3, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr4, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr5, ?_⟩
        unfold ExecExtStmtsAux; dsimp only
        have hadd : evalExtExpr EXT_EVAL_FUEL env0 (.binOp .add (.var "counter") (.u64Lit 1#64)) = .u64 (c + 1#64) := rfl
        rw [hadd]
        refine ⟨ExtVal.noConfusion, ?_⟩
        apply exec_nextAssign_var 121 env1 [] [] false "counter" (.var "next_val") (.u64 (c + 1#64)) _ _ rfl ExtVal.noConfusion
        apply exec_nextAssign_var 120 env2 [] [] false "mirror" (.var "next_val") (.u64 (c + 1#64)) _ _ rfl ExtVal.noConfusion
        apply exec_nextAssign_var 119 env3 [] [] false "parity" (.call "bit_parity" [.var "next_val"]) (.u64 (bitParity64 (c + 1#64))) _ _ hbpNext ExtVal.noConfusion
        exact ⟨ExtVal.noConfusion, rfl⟩
      · simp [out, hlt]
      · simp only [out, Bool.true_and, hlt, decide_true, ↓reduceIte]; rfl
      · simp only [out, Bool.true_and, hlt, decide_true, ↓reduceIte]
        exact extractV3StateVals_selfStab env4.vars (c + 1#64) (c + 1#64) (bitParity64 (c + 1#64)) true rfl rfl rfl rfl
      · simp [out, hlt]
    · refine ⟨rfl, .reject [] true, ?_, ?_⟩
      · unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only
        left; refine ⟨hr1, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr2, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr3, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr4, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; right
        refine ⟨?_, rfl⟩
        change evalExtExpr 256 env0 (.binOp .lt (.var "counter") (.var "MAX_COUNT")) = .bool false
        rw [evalV3Expr_lt_u64 255 env0 _ _ c 1000#64 rfl rfl]
        congr 1; exact decide_eq_false (by omega)
      · simp [out, hlt]

private theorem denote_reset_valid (c m p : Word) (cl : Bool) :
    denoteExtMachineValid selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] 2#64 []
      { status := 0#64, reply := some .unit,
         postState := [.u64 0#64, .u64 0#64, .u64 0#64, .bool true], effects := [] } none := by
  unfold denoteExtMachineValid
  have h2 : (2#64 : Word).toNat = 2 := rfl
  rw [h2, lookup_reset]
  dsimp only
  let env0 : ExtEnv :=
    { locals := [],
       vars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                ("MAX_COUNT", .u64 1000#64)],
       oldVars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                   ("MAX_COUNT", .u64 1000#64)],
       defs := selfStabMachine.defs,
       structs := [],
       enums := [] }
  let env1 := { env0 with vars := updateStr env0.vars "counter" (.u64 0#64) }
  let env2 := { env1 with vars := updateStr env1.vars "mirror" (.u64 0#64) }
  let env3 := { env2 with vars := updateStr env2.vars "parity" (.u64 0#64) }
  let env4 := { env3 with vars := updateStr env3.vars "clean" (.bool true) }
  refine ⟨rfl, .ok env4 .unit [] [] false, ?_, rfl, rfl, rfl, ?_, rfl, fun h => by cases h⟩
  · unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only
    refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; exact ⟨ExtVal.noConfusion, rfl⟩
  · exact extractV3StateVals_selfStab env4.vars 0#64 0#64 0#64 true rfl rfl rfl rfl

private theorem decodeExt_ne_seed (w : InstWord) (rd : Reg)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    decodeExt w ≠ some (.seed rd) := by
  unfold decodeExt
  have h7 : (w.extractLsb' 0 7).toNat = w.toNat % 128 := by simp [BitVec.extractLsb'_toNat]
  dsimp only; rw [h7]
  intro h
  simp only [h57, h07, h27, h2f, h0f, h73, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
      · cases h
    · cases h

private theorem isSeedWord_of_base_op (w : InstWord)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    isSeedWord w = false := by
  unfold isSeedWord
  cases decode w with
  | some _ => rfl
  | none =>
    cases hx : decodeExt w with
    | none => rfl
    | some e =>
      cases e with
      | seed rd => exact absurd hx (decodeExt_ne_seed w rd h57 h07 h27 h2f h0f h73)
      | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  have hall : candidateWords.all (fun w =>
      !(w.toNat % 128 == 0x57) && !(w.toNat % 128 == 0x07) && !(w.toNat % 128 == 0x27) &&
      !(w.toNat % 128 == 0x2f) && !(w.toNat % 128 == 0x0f) && !(w.toNat % 128 == 0x73)) = true := by decide
  intro w hw
  have h1 := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact isSeedWord_of_base_op w h1.1.1.1.1.1 h1.1.1.1.1.2 h1.1.1.1.2 h1.1.1.2 h1.1.2 h1.2

/-! ## 7. Core #4 Self-Stabilization (`recover within 2 steps via scrub()`) -/

private theorem selfStab_recover_obligation :
    extMachineRecoverObligation selfStabMachine candidateWords candidateCostBound := by
  apply extMachineRecoverObligation_of_noSeed candidateWords_noSeed
  intro rc hrc
  simp only [selfStabMachine, List.mem_singleton] at hrc
  subst hrc
  refine ⟨0#64, scrubWords, ⟨_, List.Mem.head _, rfl, rfl⟩, ?_, ?_, ?_⟩
  · apply selfStabilizing_of_entry_and_closed
    · intro ws hlen
      match ws with
      | [c, m, p, cl] =>
        have hstep2 : ∃ c', c'.toNat ≤ 1000 ∧
            scrubWords (scrubWords [c, m, p, cl]) = [c', c', bitParity64 c', 1#64] := by
          unfold scrubWords
          by_cases hgt : BitVec.ult 1000#64 c = true
          · simp only [hgt, ↓reduceIte]
            have h1000 : BitVec.ult 1000#64 1000#64 = false := rfl
            have hp1000 : bitParity64 1000#64 = 0#64 := rfl
            simp only [h1000, hp1000, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have h01 : (0#64 != 1#64) = true := rfl
            simp only [h01, ↓reduceIte]
            exact ⟨1000#64, by decide, rfl⟩
          · have hgtF : BitVec.ult 1000#64 c = false := Bool.eq_false_iff.mpr hgt
            have hle : c.toNat ≤ 1000 := by
              unfold BitVec.ult at hgtF
              have h1000 : (1000#64 : Word).toNat = 1000 := rfl
              simp only [h1000, decide_eq_false_iff_not] at hgtF
              omega
            simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (c != m || p != bitParity64 c) = true
            · simp only [hbad, ↓reduceIte, hgtF, bne_self_eq_false, Bool.or_self, Bool.false_eq_true]
              have h01 : (0#64 != 1#64) = true := rfl
              simp only [h01, ↓reduceIte]
              exact ⟨c, hle, rfl⟩
            · have hbadF : (c != m || p != bitParity64 c) = false := Bool.eq_false_iff.mpr hbad
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbadF
              obtain ⟨hcm, hpar⟩ := hbadF
              by_cases hcl : (cl != 1#64) = true
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte, hcl, hgtF, bne_self_eq_false, Bool.or_self]
                exact ⟨c, hle, rfl⟩
              · have hcl1 : cl = 1#64 := by
                  have hf : (cl != 1#64) = false := Bool.eq_false_iff.mpr hcl
                  exact bne_eq_false_iff_eq.mp hf
                rw [← hcm, hpar, hcl1]
                simp only [hgtF, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact ⟨c, hle, rfl⟩
        obtain ⟨c', hle', heq'⟩ := hstep2
        change ∃ st rem, decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
          (scrubWords (scrubWords [c, m, p, cl])) = some (st, rem) ∧
          rem.all (· == 0#64) = true ∧ extMachineDomain selfStabMachine st
        rw [heq']
        refine ⟨[.u64 c', .u64 c', .u64 (bitParity64 c'), .bool true], [],
                decodeV3State_selfStab c' c' (bitParity64 c') true, rfl,
                (v3MachineDomain_selfStab_iff _).mpr ⟨c', c', bitParity64 c', true, rfl, hle', fun _ => ⟨rfl, rfl⟩⟩⟩
      | [] => change ([] : List Word).length = 4 at hlen; simp at hlen
      | [a] => change ([a] : List Word).length = 4 at hlen; simp at hlen
      | [a, b] => change ([a, b] : List Word).length = 4 at hlen; simp at hlen
      | [a, b, c] => change ([a, b, c] : List Word).length = 4 at hlen; simp at hlen
      | a :: b :: c :: d :: e :: rest =>
        change (a :: b :: c :: d :: e :: rest).length = 4 at hlen; simp at hlen
    · intro ws hP hlen
      have hlen4 : ws.length = 4 := by
        cases ws with
        | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
        | cons a tl =>
          cases tl with
          | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
          | cons b tl2 =>
            cases tl2 with
            | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
            | cons c tl3 =>
              cases tl3 with
              | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
              | cons d tl4 =>
                cases tl4 with
                | nil => rfl
                | cons e tl5 => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
      obtain ⟨st, rem, hdec, _, hdom⟩ := hP hlen4
      obtain ⟨c, m, p, cl, rfl, hle, hclInv⟩ := (v3MachineDomain_selfStab_iff st).mp hdom
      match ws with
      | [w0, w1, w2, w3] =>
        have hws : w0 = c ∧ w1 = m ∧ w2 = p ∧ w3 = (if cl then 1#64 else 0#64) := by
          by_cases hw3z : w3 == 0#64
          · have h0 : w3 = 0#64 := beq_iff_eq.mp hw3z
            subst h0
            have hd := decodeV3State_selfStab w0 w1 w2 false
            simp only [Bool.false_eq_true, ↓reduceIte] at hd
            rw [hd] at hdec
            simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true,
              ExtVal.u64.injEq, ExtVal.bool.injEq] at hdec
            obtain ⟨⟨e0, e1, e2, e3⟩, _⟩ := hdec
            exact ⟨e0, e1, e2, by rw [← e3]; rfl⟩
          · by_cases hw3o : w3 == 1#64
            · have h1 : w3 = 1#64 := beq_iff_eq.mp hw3o
              subst h1
              have hd := decodeV3State_selfStab w0 w1 w2 true
              simp only [↓reduceIte] at hd
              rw [hd] at hdec
              simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true,
                ExtVal.u64.injEq, ExtVal.bool.injEq] at hdec
              obtain ⟨⟨e0, e1, e2, e3⟩, _⟩ := hdec
              exact ⟨e0, e1, e2, by rw [← e3]; rfl⟩
            · have hnone : decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
                  [w0, w1, w2, w3] = none := by
                have hst0 : selfStabMachine.states =
                  [{ name := "counter", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) },
                   { name := "mirror", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) },
                   { name := "parity", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) },
                   { name := "clean", durability := .durable, ty := .bool, init := some (.boolLit true) }] := rfl
                have hs0 : selfStabMachine.structs = [] := rfl
                have he0 : selfStabMachine.enums = [] := rfl
                unfold decodeExtState
                rw [hst0, hs0, he0]
                unfold decodeExtState.go; rw [decVal_u64]; dsimp only
                unfold decodeExtState.go; rw [decVal_u64]; dsimp only
                unfold decodeExtState.go; rw [decVal_u64]; dsimp only
                unfold decodeExtState.go; rw [decVal_bool]; simp [hw3z, hw3o]
              rw [hnone] at hdec; cases hdec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hws
        have hnotgt : BitVec.ult 1000#64 w0 = false := by
          unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl
          simp only [h1000, decide_eq_false_iff_not]; omega
        unfold scrubWords
        simp only [hnotgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hbad : (w0 != w1 || w2 != bitParity64 w0) = true
        · simp only [hbad, ↓reduceIte]
          exact ⟨[.u64 w0, .u64 w0, .u64 (bitParity64 w0), .bool false], [],
                 decodeV3State_selfStab w0 w0 (bitParity64 w0) false, rfl,
                 (v3MachineDomain_selfStab_iff _).mpr ⟨w0, w0, bitParity64 w0, false, rfl, hle, fun h => by cases h⟩⟩
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hgood : w0 = w1 ∧ w2 = bitParity64 w0 := by
            have hf : (w0 != w1 || w2 != bitParity64 w0) = false := Bool.eq_false_iff.mpr hbad
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf; exact hf
          cases cl with
          | false =>
            have h01 : (0#64 != 1#64) = true := rfl
            simp only [Bool.false_eq_true, ↓reduceIte, h01]
            exact ⟨[.u64 w0, .u64 w0, .u64 (bitParity64 w0), .bool true], [],
                   decodeV3State_selfStab w0 w0 (bitParity64 w0) true, rfl,
                   (v3MachineDomain_selfStab_iff _).mpr ⟨w0, w0, bitParity64 w0, true, rfl, hle, fun _ => ⟨rfl, rfl⟩⟩⟩
          | true =>
            simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
            exact ⟨[.u64 w0, .u64 w1, .u64 w2, .bool true], [],
                   decodeV3State_selfStab w0 w1 w2 true, rfl,
                   (v3MachineDomain_selfStab_iff _).mpr ⟨w0, w1, w2, true, rfl, hle, fun _ => hgood⟩⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hlen4
  · intro ws hlen
    have hwlen : extMachineStateWordLen selfStabMachine = 4 := rfl
    rw [hwlen] at hlen ⊢
    match ws with
    | [c, m, p, cl] =>
      unfold scrubWords
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  · intro ws hlen
    have hwlen : extMachineStateWordLen selfStabMachine = 4 := rfl
    have hsz : extMachineStateSize selfStabMachine = 4 := rfl
    rw [hwlen] at hlen ⊢
    change ∃ steps s',
      stepN steps (initStab ws 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize selfStabMachine)) ∧
      readOutWords s'.mem 4 = scrubWords ws
    rw [hsz]
    match ws with
    | [c, m, p, cl] =>
      obtain ⟨steps, s', hrun, hpc, hcost, _, _, hout, _⟩ := rv64_scrub_exec c m p cl
      exact ⟨steps, s', hrun, hpc, hcost, hout⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen

/-! ## 8. Main Constitutional Theorems (`TotalCorrectExtSpec`, `WithinBudgetExtSpec`, `NonVacuousExt`) -/

private theorem selfStab_step_def (st : List ExtVal) (cmd : Word) (args : List ExtVal)
    (hdom : extMachineDomain selfStabMachine st) (hargs : extCmdArgsValid selfStabMachine cmd args) :
    ∃ steps s' out,
      stepN steps (initExtMachineState selfStabMachine candidateWords st cmd args none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize selfStabMachine)) ∧
      (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
      decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' = some out ∧
      extMachineDomain selfStabMachine out.postState ∧
      denoteExtMachineValid selfStabMachine st cmd args out none := by
  obtain ⟨c, m, p, cl, rfl, hle, hclInv⟩ := (v3MachineDomain_selfStab_iff st).mp hdom
  let clW : Word := if cl then 1#64 else 0#64
  have hstEnc : encodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
      [.u64 c, .u64 m, .u64 p, .bool cl] = [c, m, p, clW] := by
    cases cl <;> rfl
  have hinitEq : initExtMachineState selfStabMachine candidateWords
      [.u64 c, .u64 m, .u64 p, .bool cl] cmd args none =
      initStab [c, m, p, clW] cmd := by
    unfold initExtMachineState initStab
    rw [hstEnc]
    have hparamsEmpty : ((lookupExtHandler selfStabMachine.handlers cmd.toNat).map (·.params)).getD [] = [] := by
      unfold lookupExtHandler
      by_cases h0 : (0 == cmd.toNat) = true
      · simp [selfStabMachine, h0]
      · by_cases h1 : (1 == cmd.toNat) = true
        · simp [selfStabMachine, h0, h1]
        · by_cases h2 : (2 == cmd.toNat) = true
          · simp [selfStabMachine, h0, h1, h2]
          · simp [selfStabMachine, h0, h1, h2]
    rw [hparamsEmpty]
    simp [encodeExtHandlerArgs]
  rw [hinitEq]
  by_cases hc0 : cmd = 0#64
  · subst hc0
    have hargsNil : args = [] := by
      unfold extCmdArgsValid lookupExtHandler at hargs
      have h0 : (0#64 : Word).toNat = 0 := rfl
      rw [h0] at hargs
      simp only [selfStabMachine, List.find?_cons, beq_self_eq_true, extDeclsMatchVals, List.length_nil] at hargs
      exact List.eq_nil_of_length_eq_zero hargs.1.symm
    subst hargsNil
    obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hout, heff⟩ := rv64_scrub_exec c m p clW
    have hnotgt : BitVec.ult 1000#64 c = false := by
      unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl
      simp only [h1000, decide_eq_false_iff_not]; omega
    simp only [hnotgt, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hx11 heff
    have hden := denote_scrub_valid c m p cl hle hclInv
    dsimp only at hden
    by_cases hvn : ((c == m) && (p == bitParity64 c)) = true
    · have hbadF : (c != m || p != bitParity64 c) = false := by
        have hvn' := hvn
        simp only [Bool.and_eq_true, beq_iff_eq] at hvn'
        rw [hvn'.2, hvn'.1]; simp
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at heff
      cases cl with
      | true =>
        have hclF : (clW != 1#64) = false := rfl
        simp only [hclF, Bool.false_eq_true, ↓reduceIte] at heff
        have houtEq : readOutWords s'.mem 4 = [c, m, p, 1#64] := by
          rw [hout]; unfold scrubWords
          simp only [hnotgt, hbadF, hclF, Bool.false_eq_true, ↓reduceIte]; rfl
        refine ⟨steps, s',
          { status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 m, .u64 p, .bool true], effects := [] },
          hrun, hpc, hcost, ?_, ?_, hdom, ?_⟩
        · rw [heff]; decide
        · exact decodeV3MachineOut_selfStab_ok_u64_noeff s' 0#64 c m p c true rfl hx10 hx11 heff houtEq
        · rw [hvn] at hden; simpa using hden
      | false =>
        have hclT : (clW != 1#64) = true := rfl
        simp only [hclT, ↓reduceIte] at heff
        obtain ⟨hx12, heff0⟩ := heff
        have houtEq : readOutWords s'.mem 4 = [c, c, bitParity64 c, 1#64] := by
          rw [hout]; unfold scrubWords
          simp only [hnotgt, hbadF, hclT, Bool.false_eq_true, ↓reduceIte]
        refine ⟨steps, s',
          { status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool true],
             effects := [{ name := "fault_repaired", tag := 1, args := [.u64 c] }] },
          hrun, hpc, hcost, ?_, ?_, ?_, ?_⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_ok_u64_eff1 s' c c (bitParity64 c) c c true hx10 hx11 hx12 houtEq heff0
        · exact (v3MachineDomain_selfStab_iff _).mpr ⟨c, c, bitParity64 c, true, rfl, hle, fun _ => ⟨rfl, rfl⟩⟩
        · rw [hvn] at hden; simpa using hden
    · have hvnF : ((c == m) && (p == bitParity64 c)) = false := Bool.eq_false_iff.mpr hvn
      have hbadT : (c != m || p != bitParity64 c) = true := by
        cases hcm : (c == m) <;> cases hpr : (p == bitParity64 c) <;>
          simp [hcm, hpr, bne] at hvnF ⊢
      simp only [hbadT, ↓reduceIte] at heff
      obtain ⟨hx12, heff0⟩ := heff
      have houtEq : readOutWords s'.mem 4 = [c, c, bitParity64 c, 0#64] := by
        rw [hout]; unfold scrubWords
        simp only [hnotgt, hbadT, Bool.false_eq_true, ↓reduceIte]
      refine ⟨steps, s',
        { status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool false],
           effects := [{ name := "fault_detected", tag := 0, args := [.u64 c, .u64 m] }] },
        hrun, hpc, hcost, ?_, ?_, ?_, ?_⟩
      · rw [hx12]; decide
      · exact decodeV3MachineOut_selfStab_ok_u64_eff0 s' c c (bitParity64 c) c c m false hx10 hx11 hx12 houtEq heff0
      · exact (v3MachineDomain_selfStab_iff _).mpr ⟨c, c, bitParity64 c, false, rfl, hle, fun h => by cases h⟩
      · simpa [hvnF] using hden
  · by_cases hc1 : cmd = 1#64
    · subst hc1
      have hargsNil : args = [] := by
        unfold extCmdArgsValid lookupExtHandler at hargs
        have h1 : (1#64 : Word).toNat = 1 := rfl
        rw [h1] at hargs
        simp only [selfStabMachine, List.find?_cons, beq_self_eq_true, extDeclsMatchVals] at hargs
        exact List.eq_nil_of_length_eq_zero hargs.1.symm
      subst hargsNil
      obtain ⟨steps, s', hrun, hpc, hcost, hx12, hres⟩ := rv64_increment_exec c m p cl hle hclInv
      have hden := denote_increment_valid c m p cl hle hclInv
      dsimp only at hden
      by_cases hok : (cl && decide (c.toNat < 1000)) = true
      · simp only [hok, ↓reduceIte] at hres hden
        obtain ⟨hx10, hx11, hout⟩ := hres
        have hclT : cl = true := by simp only [Bool.and_eq_true] at hok; exact hok.1
        have hlt : c.toNat < 1000 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
        have hleNext : (c + 1#64).toNat ≤ 1000 := by
          rw [BitVec.toNat_add]; have h1 : (1#64 : Word).toNat = 1 := rfl; rw [h1]; omega
        refine ⟨steps, s',
          { status := 0#64, reply := some (.u64 (c + 1#64)),
             postState := [.u64 (c + 1#64), .u64 (c + 1#64), .u64 (bitParity64 (c + 1#64)), .bool true],
             effects := [] },
          hrun, hpc, hcost, ?_, ?_, ?_, hden⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_ok_u64_noeff s' 1#64 (c + 1#64) (c + 1#64) (bitParity64 (c + 1#64)) (c + 1#64) true rfl hx10 hx11 hx12 hout
        · exact (v3MachineDomain_selfStab_iff _).mpr ⟨c + 1#64, c + 1#64, bitParity64 (c + 1#64), true, rfl, hleNext, fun _ => ⟨rfl, rfl⟩⟩
      · have hokF : (cl && decide (c.toNat < 1000)) = false := Bool.eq_false_iff.mpr hok
        simp only [hokF, Bool.false_eq_true, ↓reduceIte] at hres hden
        obtain ⟨hx10, hx11, hout⟩ := hres
        refine ⟨steps, s',
          { status := 1#64, reply := none, postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] },
          hrun, hpc, hcost, ?_, ?_, hdom, hden⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_reject s' 1#64 c m p cl hx10 hx12 hout
    · by_cases hc2 : cmd = 2#64
      · subst hc2
        have hargsNil : args = [] := by
          unfold extCmdArgsValid lookupExtHandler at hargs
          have h2 : (2#64 : Word).toNat = 2 := rfl
          rw [h2] at hargs
          simp only [selfStabMachine, List.find?_cons, beq_self_eq_true, extDeclsMatchVals] at hargs
          exact List.eq_nil_of_length_eq_zero hargs.1.symm
        subst hargsNil
        obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hx12, hout⟩ := rv64_reset_exec c m p clW
        refine ⟨steps, s',
          { status := 0#64, reply := some .unit,
             postState := [.u64 0#64, .u64 0#64, .u64 0#64, .bool true], effects := [] },
          hrun, hpc, hcost, ?_, ?_, ?_, denote_reset_valid c m p cl⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_ok_unit_noeff s' 0#64 0#64 0#64 true hx10 hx11 hx12 hout
        · exact (v3MachineDomain_selfStab_iff _).mpr ⟨0#64, 0#64, 0#64, true, rfl, by decide, fun _ => ⟨rfl, bitParity64_0.symm⟩⟩
      · -- Unknown cmd >= 3 -> atomic reject
        obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hx12, hout⟩ := rv64_unknown_exec c m p clW cmd hc0 hc1 hc2
        have hluNone : lookupExtHandler selfStabMachine.handlers cmd.toNat = none := by
          have hn0 : cmd.toNat ≠ 0 := fun h => hc0 (BitVec.eq_of_toNat_eq h)
          have hn1 : cmd.toNat ≠ 1 := fun h => hc1 (BitVec.eq_of_toNat_eq h)
          have hn2 : cmd.toNat ≠ 2 := fun h => hc2 (BitVec.eq_of_toNat_eq h)
          unfold lookupExtHandler
          simp only [selfStabMachine, List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hn0 h.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hn1 h.symm)
          have b2 : (2 == cmd.toNat) = false := beq_false_of_ne (fun h => hn2 h.symm)
          simp [b0, b1, b2]
        refine ⟨steps, s',
          { status := 1#64, reply := none, postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] },
          hrun, hpc, hcost, ?_, ?_, hdom, ?_⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_reject s' cmd c m p cl hx10 hx12 hout
        · unfold denoteExtMachineValid; rw [hluNone]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem selfStab_total_correct :
    TotalCorrectExtSpec (.machine selfStabMachine) candidateWords candidateCostBound := by
  have hhyp : extMachineHyperObligation selfStabMachine candidateWords := by
    refine ⟨?_, fun _ h => by cases h⟩
    change (if !extMachineHasSecret selfStabMachine && selfStabMachine.hypers.isEmpty then True else _)
    have hns : (!extMachineHasSecret selfStabMachine && selfStabMachine.hypers.isEmpty) = true := by decide
    rw [hns]; trivial
  apply totalCorrectExtMachine_of_noSeed (d := selfStabMachine) (by decide) (by decide) rfl candidateWords_noSeed
    hhyp selfStab_recover_obligation (fun _ h => by cases h)
  · intro st tr cmd args steps s' out hreach hargs
    change stepN steps (initExtMachineState selfStabMachine candidateWords st cmd args none) = some s' →
      s'.pc = HALT_ADDR →
      decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' = some out →
      extMachineDomainTrace selfStabMachine out.postState (tr ++ out.effects)
    intro hr hh hdec
    have hdomTr : extMachineDomainTrace selfStabMachine st tr := by
      cases hreach with
      | init _ hd => exact hd
      | step _ _ _ _ _ _ hd => exact hd
    have hdom : extMachineDomain selfStabMachine st :=
      (v3MachineDomain_selfStab_iff st).mpr ((v3MachineDomainTrace_selfStab_iff st tr).mp hdomTr)
    obtain ⟨steps0, s0', out0, hr0, hh0, _, _, hdec0, hpostDom0, _⟩ := selfStab_step_def st cmd args hdom hargs
    have hcodeNone : (initExtMachineState selfStabMachine candidateWords st cmd args none).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hr hh hr0 hh0
    rw [hsEq, hdec0, Option.some.injEq] at hdec
    subst hdec
    exact (v3MachineDomainTrace_selfStab_iff out0.postState (tr ++ out0.effects)).mpr
      ((v3MachineDomain_selfStab_iff out0.postState).mp hpostDom0)
  · intro st cmd args hdom hargs
    change ∃ steps s' out,
      stepN steps (initExtMachineState selfStabMachine candidateWords st cmd args none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize selfStabMachine)) ∧
      (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
      decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' = some out ∧
      extMachineDomain selfStabMachine out.postState ∧
      denoteExtMachineValid selfStabMachine st cmd args out none
    exact selfStab_step_def st cmd args hdom hargs

private def maxEmitStmts : List ExtStmt → Nat
  | [] => 0
  | .req _ :: rest => maxEmitStmts rest
  | .ens _ :: rest => maxEmitStmts rest
  | .letBind _ _ :: rest => maxEmitStmts rest
  | .pick _ _ _ _ _ :: rest => maxEmitStmts rest
  | .nextAssign _ _ :: rest => maxEmitStmts rest
  | .emitEff _ _ _ :: rest => 1 + maxEmitStmts rest
  | .declassify _ _ _ :: rest => maxEmitStmts rest
  | .persistBarrier :: rest => maxEmitStmts rest
  | .ifElse _ t e :: rest => max (maxEmitStmts t) (maxEmitStmts e) + maxEmitStmts rest
  | .replyOk _ :: rest => maxEmitStmts rest
  | .replyReject :: rest => maxEmitStmts rest

private theorem maxEmitStmts_append (xs ys : List ExtStmt) :
    maxEmitStmts (xs ++ ys) = maxEmitStmts xs + maxEmitStmts ys := by
  induction xs with
  | nil => simp [maxEmitStmts]
  | cons s rest ih =>
    cases s <;> simp only [List.cons_append, maxEmitStmts, ih, Nat.add_assoc]

private theorem execV3StmtsAux_effects_le (fuel : Nat) :
    ∀ (env : ExtEnv) (em : List ExtEffectEvent) (dec : List ExtVal) (pers : Bool)
      (stmts : List ExtStmt) (res : ExtStmtResult),
      ExecExtStmtsAux fuel env em dec pers stmts res →
      (match res with
       | .ok _ _ em' _ _ => em'.length ≤ em.length + maxEmitStmts stmts
       | .cont _ em' _ _ => em'.length ≤ em.length + maxEmitStmts stmts
       | .reject _ _     => True) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro env em dec pers stmts res h
    cases stmts with
    | nil =>
      subst h; simp [maxEmitStmts]
    | cons s rest =>
      cases s with
      | req cond =>
        simp only [maxEmitStmts]
        rcases h with ⟨_, hr⟩ | ⟨_, rfl⟩
        · exact ih env em dec pers rest res hr
        · trivial
      | ens cond =>
        simp only [maxEmitStmts]
        exact ih env em dec pers rest res h.2
      | letBind nm val =>
        simp only [maxEmitStmts]
        exact ih (env.bind nm (evalExtExpr EXT_EVAL_FUEL env val)) em dec pers rest res h.2
      | pick vn lo hi pred tie =>
        simp only [maxEmitStmts]
        rcases h with ⟨k, _, hr⟩ | ⟨_, _, _, _, _, rfl⟩
        · exact ih (env.bind vn (.u64 (BitVec.ofNat 64 k))) em dec pers rest res hr
        · trivial
      | nextAssign target val =>
        simp only [maxEmitStmts]
        dsimp only [ExecExtStmtsAux] at h
        obtain ⟨_, hr⟩ := h
        cases hu : applyExtLValueUpdate env target (evalExtExpr EXT_EVAL_FUEL env val) with
        | none => rw [hu] at hr; subst hr; trivial
        | some vars' => rw [hu] at hr; exact ih { env with vars := vars' } em dec pers rest res hr
      | emitEff effName tag args =>
        dsimp only [ExecExtStmtsAux] at h
        have hstep := ih _ (em ++ [{ name := effName, tag := tag, args := args.map (evalExtExpr EXT_EVAL_FUEL env) }])
          dec pers rest res h.2
        cases res with
        | ok _ _ em' _ _ =>
          simp only [List.length_append, List.length_singleton] at hstep
          simp only [maxEmitStmts]; omega
        | cont _ em' _ _ =>
          simp only [List.length_append, List.length_singleton] at hstep
          simp only [maxEmitStmts]; omega
        | reject _ _ => trivial
      | declassify expr whenCond _ =>
        simp only [maxEmitStmts]
        dsimp only [ExecExtStmtsAux] at h
        cases whenCond with
        | none => exact ih env em (dec ++ [evalExtExpr EXT_EVAL_FUEL env expr]) pers rest res h.2
        | some wc =>
          rcases h with ⟨_, _, hr⟩ | ⟨_, hr⟩
          · exact ih env em (dec ++ [evalExtExpr EXT_EVAL_FUEL env expr]) pers rest res hr
          · exact ih env em dec pers rest res hr
      | persistBarrier =>
        simp only [maxEmitStmts]
        exact ih env em dec true rest res h
      | ifElse cond t e =>
        rcases h with ⟨_, hr⟩ | ⟨_, hr⟩
        · have hstep := ih env em dec pers (t ++ rest) res hr
          rw [maxEmitStmts_append] at hstep
          cases res with
          | ok _ _ em' _ _ => simp only [maxEmitStmts]; omega
          | cont _ em' _ _ => simp only [maxEmitStmts]; omega
          | reject _ _ => trivial
        · have hstep := ih env em dec pers (e ++ rest) res hr
          rw [maxEmitStmts_append] at hstep
          cases res with
          | ok _ _ em' _ _ => simp only [maxEmitStmts]; omega
          | cont _ em' _ _ => simp only [maxEmitStmts]; omega
          | reject _ _ => trivial
      | replyOk val =>
        dsimp only [ExecExtStmtsAux] at h
        rw [h.2]; simp [maxEmitStmts]
      | replyReject =>
        dsimp only [ExecExtStmtsAux] at h
        rw [h]; trivial

private theorem selfStab_budget_ok :
    WithinBudgetExtSpec (.machine selfStabMachine) selfStabDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
  · intro n _ _
    have hceil0 : ceilDiv 0 1 = 0 := rfl
    simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
      BudgetExpr.eval, candidateCostBound, selfStabDeploy, Nat.zero_mul, hceil0, Nat.zero_add]
    omega
  · intro st cmd args out _ _ hval
    unfold denoteExtMachineValid at hval
    cases hlu : lookupExtHandler selfStabMachine.handlers cmd.toNat with
    | none =>
      rw [hlu] at hval
      rw [hval.2.2.2]
      decide
    | some h =>
      rw [hlu] at hval
      obtain ⟨_, res, hexec, hres⟩ := hval
      have hmax : maxEmitStmts h.stmts ≤ 1 := by
        unfold lookupExtHandler at hlu
        simp only [selfStabMachine, List.find?_cons, List.find?_nil] at hlu
        by_cases h0 : (0 == cmd.toNat) = true
        · simp [h0] at hlu; subst hlu; simp only [maxEmitStmts]; decide
        · by_cases h1 : (1 == cmd.toNat) = true
          · simp [h0, h1] at hlu; subst hlu; simp only [maxEmitStmts]; decide
          · by_cases h2 : (2 == cmd.toNat) = true
            · simp [h0, h1, h2] at hlu; subst hlu; simp only [maxEmitStmts]; decide
            · simp [h0, h1, h2] at hlu
      have hle := execV3StmtsAux_effects_le EXT_STMT_FUEL _ [] [] false h.stmts res hexec
      cases res with
      | ok env' repVal em _ pers =>
        dsimp only at hres hle
        rw [hres.2.2.2.2.1]
        have h1 : selfStabDeploy.maxEffects = 1 := rfl
        rw [h1]; simp only [List.length_nil, Nat.zero_add] at hle; omega
      | cont env' em _ pers =>
        dsimp only at hres hle
        rw [hres.2.2.2.2.1]
        have h1 : selfStabDeploy.maxEffects = 1 := rfl
        rw [h1]; simp only [List.length_nil, Nat.zero_add] at hle; omega
      | reject _ _ =>
        dsimp only at hres
        rw [hres.2.2.2]; decide

private theorem reachable_counter (n : Nat) (hn : n ≤ 1000) :
    ReachableFromInitExt selfStabMachine
      [.u64 (BitVec.ofNat 64 n), .u64 (BitVec.ofNat 64 n),
       .u64 (bitParity64 (BitVec.ofNat 64 n)), .bool true] := by
  induction n with
  | zero =>
    apply ReachableFromInitExt.init
    · rfl
    · exact (v3MachineDomain_selfStab_iff _).mpr ⟨0#64, 0#64, 0#64, true, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    have hkReach := ih (by omega)
    let w : Word := BitVec.ofNat 64 k
    have hwn : w.toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hsucc : w + 1#64 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hwn]
      simp only [BitVec.toNat_ofNat]
    have hden := denote_increment_valid w w (bitParity64 w) true (by omega) (fun _ => ⟨rfl, rfl⟩)
    dsimp only at hden
    have hok : (true && decide (w.toNat < 1000)) = true := by simp [hwn]; omega
    simp only [hok, ↓reduceIte, hsucc] at hden
    have hdom' : extMachineDomain selfStabMachine
        [.u64 (BitVec.ofNat 64 (k + 1)), .u64 (BitVec.ofNat 64 (k + 1)),
         .u64 (bitParity64 (BitVec.ofNat 64 (k + 1))), .bool true] :=
      (v3MachineDomain_selfStab_iff _).mpr
        ⟨BitVec.ofNat 64 (k + 1), BitVec.ofNat 64 (k + 1), bitParity64 (BitVec.ofNat 64 (k + 1)),
         true, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun _ => ⟨rfl, rfl⟩⟩
    exact ReachableFromInitExt.step (cmd := 1#64) (args := []) (tape := none) rfl hkReach
      (by unfold extCmdArgsValid lookupExtHandler; simp [selfStabMachine, extDeclsMatchVals])
      hden rfl rfl hdom'

private theorem selfStab_states_typed (c m p : Word) (cl : Bool) :
    extStatesMatchVals selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
      [.u64 c, .u64 m, .u64 p, .bool cl] := by
  refine ⟨rfl, fun i hi _ => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i + 4 => have hi4 : i + 4 < 4 := hi; omega

private theorem selfStab_invariants_total :
    ∀ st, extStatesMatchVals selfStabMachine.structs selfStabMachine.enums selfStabMachine.states st →
      ∀ inv ∈ selfStabMachine.invariants, evalExtPredTotal (extMachineStateEnv selfStabMachine st) inv := by
  intro st ⟨hlen, hty⟩ inv hinv
  match st with
  | [v0, v1, v2, v3] =>
    have ht0 := hty 0 (by decide) (by simp)
    have ht1 := hty 1 (by decide) (by simp)
    have ht2 := hty 2 (by decide) (by simp)
    have ht3 := hty 3 (by decide) (by simp)
    cases v0 with
    | u64 c =>
      cases v1 with
      | u64 m =>
        cases v2 with
        | u64 p =>
          cases v3 with
          | bool cl =>
            simp only [selfStabMachine, List.mem_cons, List.not_mem_nil, or_false] at hinv
            let envS := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl]
            rcases hinv with rfl | rfl
            · have hev : evalExtExpr 256 envS (.binOp .le (.var "counter") (.var "MAX_COUNT")) =
                  .bool (decide (c.toNat ≤ (1000#64 : Word).toNat)) :=
                evalV3Expr_le_u64 255 envS (.var "counter") (.var "MAX_COUNT") c 1000#64 rfl rfl
              cases hb : decide (c.toNat ≤ (1000#64 : Word).toNat)
              · exact Or.inr (by change evalExtExpr 256 envS _ = .bool false; rw [hev, hb])
              · exact Or.inl (by change evalExtExpr 256 envS _ = .bool true; rw [hev, hb])
            · have hbp : evalExtExpr 253 envS (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
                eval_bit_parity_u64_rfl c
              have hcmE : evalExtExpr 254 envS (.binOp .eq (.var "counter") (.var "mirror")) = .bool (c == m) :=
                evalV3Expr_eq_u64 253 envS (.var "counter") (.var "mirror") c m rfl rfl
              have hpeE : evalExtExpr 254 envS (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) =
                  .bool (p == bitParity64 c) :=
                evalV3Expr_eq_u64 253 envS (.var "parity") (.call "bit_parity" [.var "counter"]) p (bitParity64 c) rfl hbp
              have handE := evalV3Expr_and 254 envS _ _ (c == m) (p == bitParity64 c) hcmE hpeE
              have himpE := evalV3Expr_implies 255 envS (.var "clean") _ cl ((c == m) && (p == bitParity64 c)) rfl handE
              cases hb : (!cl || (c == m && p == bitParity64 c))
              · exact Or.inr (by change evalExtExpr 256 envS _ = .bool false; rw [himpE, hb])
              · exact Or.inl (by change evalExtExpr 256 envS _ = .bool true; rw [himpE, hb])
          | _ => cases ht3
        | _ => cases ht2
      | _ => cases ht1
    | _ => cases ht0
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [selfStabMachine] at hlen

private theorem selfStab_non_vacuous :
    NonVacuousExt (.machine selfStabMachine) := by
  have hinitDom : extMachineDomain selfStabMachine [.u64 0#64, .u64 0#64, .u64 0#64, .bool true] :=
    (v3MachineDomain_selfStab_iff _).mpr ⟨0#64, 0#64, 0#64, true, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
  have hinitReach : ReachableFromInitExt selfStabMachine [.u64 0#64, .u64 0#64, .u64 0#64, .bool true] :=
    ReachableFromInitExt.init rfl hinitDom
  refine ⟨by decide, selfStab_invariants_total,
          ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], rfl, hinitDom⟩, ?_⟩
  intro h hh
  simp only [selfStabMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · -- scrub (unguarded)
    refine ⟨?_, fun hg => by simp [extHandlerHasGuards, extStmtsHaveGuards] at hg⟩
    have hden := denote_scrub_valid 0#64 0#64 0#64 true (by decide) (fun _ => ⟨rfl, rfl⟩)
    dsimp only at hden
    have hvn : ((0#64 == 0#64) && (0#64 == bitParity64 0#64)) = true := rfl
    simp only [hvn, Bool.and_self, ↓reduceIte] at hden
    exact ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], [], none, _, rfl, hinitReach,
           ⟨rfl, fun _ hi => by cases hi⟩, hden, rfl, hinitDom⟩
  · -- increment (guarded: accepts at 0, rejects via guard at reachable state 1000, all 5 guards non-dead)
    constructor
    · have hden := denote_increment_valid 0#64 0#64 0#64 true (by decide) (fun _ => ⟨rfl, rfl⟩)
      dsimp only at hden
      have hok : (true && decide ((0#64 : Word).toNat < 1000)) = true := by decide
      simp only [hok, ↓reduceIte] at hden
      have hdom1 : extMachineDomain selfStabMachine [.u64 1#64, .u64 1#64, .u64 1#64, .bool true] :=
        (v3MachineDomain_selfStab_iff _).mpr ⟨1#64, 1#64, 1#64, true, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
      exact ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], [], none, _, rfl, hinitReach,
             ⟨rfl, fun _ hi => by cases hi⟩, hden, rfl, hdom1⟩
    · intro _
      refine ⟨?_, ?_⟩
      · have hreach1000 : ReachableFromInitExt selfStabMachine [.u64 1000#64, .u64 1000#64, .u64 0#64, .bool true] :=
          reachable_counter 1000 (Nat.le_refl 1000)
        refine ⟨[.u64 1000#64, .u64 1000#64, .u64 0#64, .bool true], [], none, rfl, hreach1000,
                ⟨rfl, fun _ hi => by cases hi⟩, [], ?_⟩
        unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only
        left; refine ⟨rfl, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨rfl, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left
        refine ⟨evalV3Expr_eq_u64 255 _ _ _ 1000#64 1000#64 rfl rfl, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left
        refine ⟨evalV3Expr_eq_u64 255 _ _ _ 0#64 (bitParity64 1000#64) rfl (eval_bit_parity_u64_rfl 1000#64), ?_⟩
        unfold ExecExtStmtsAux; dsimp only; right; exact ⟨rfl, rfl⟩
      · -- extStmtsGuardsNonDead across all 5 `.req` guards of `increment`
        unfold extStmtsGuardsNonDead; dsimp only [selfStabMachine]
        refine ⟨⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool false], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 0#64 0#64 0#64 false, ⟨rfl, fun _ hi => by cases hi⟩, rfl, rfl⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 1001#64, .u64 1001#64, .u64 0#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 1001#64 1001#64 0#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, rfl⟩, rfl⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 0#64, .u64 1#64, .u64 0#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 0#64 1#64 0#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
                 evalV3Expr_eq_u64 255 _ _ _ 0#64 1#64 rfl rfl⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 0#64, .u64 0#64, .u64 1#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 0#64 0#64 1#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨evalV3Expr_eq_u64 255 _ _ _ 0#64 0#64 rfl rfl, rfl⟩⟩⟩,
                 evalV3Expr_eq_u64 255 _ _ _ 1#64 (bitParity64 0#64) rfl (eval_bit_parity_u64_rfl 0#64)⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 1000#64, .u64 1000#64, .u64 0#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 1000#64 1000#64 0#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨evalV3Expr_eq_u64 255 _ _ _ 1000#64 1000#64 rfl rfl,
                   Or.inl ⟨evalV3Expr_eq_u64 255 _ _ _ 0#64 (bitParity64 1000#64) rfl (eval_bit_parity_u64_rfl 1000#64), rfl⟩⟩⟩⟩, rfl⟩, ?_⟩
        simp only [extStmtsGuardsNonDead]
  · -- reset (unguarded)
    refine ⟨?_, fun hg => by simp [extHandlerHasGuards, extStmtsHaveGuards] at hg⟩
    exact ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], [], none, _, rfl, hinitReach,
           ⟨rfl, fun _ hi => by cases hi⟩, denote_reset_valid 0#64 0#64 0#64 true, rfl, hinitDom⟩

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "self_stab_counter", params := [{ name := "MAX_COUNT", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64) }], structs := [], enums := [], defs := [{ name := "bit_parity", params := [⟨"v", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.rem (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "popcount" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) }], vocabs := [], states := [{ name := "counter", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "mirror", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "parity", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "clean", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)) }], effects := [{ name := "fault_detected", tag := 0, params := [⟨"raw_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"raw_mirror", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }, { name := "fault_repaired", tag := 1, params := [⟨"repaired_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))))], recovers := [{ steps := 2, viaHandler := (some "scrub") }], hypers := [], handlers := [{ name := "scrub", cmdId := 0, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "clamped" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "valid_now" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")])))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_detected" 0 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_repaired" 1 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))])])] }, { name := "increment", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "next_val" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val"))] }, { name := "reset", cmdId := 2, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }] }) candidateWords candidateCostBound :=
  selfStab_total_correct

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "self_stab_counter", params := [{ name := "MAX_COUNT", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64) }], structs := [], enums := [], defs := [{ name := "bit_parity", params := [⟨"v", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.rem (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "popcount" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) }], vocabs := [], states := [{ name := "counter", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "mirror", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "parity", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "clean", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)) }], effects := [{ name := "fault_detected", tag := 0, params := [⟨"raw_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"raw_mirror", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }, { name := "fault_repaired", tag := 1, params := [⟨"repaired_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))))], recovers := [{ steps := 2, viaHandler := (some "scrub") }], hypers := [], handlers := [{ name := "scrub", cmdId := 0, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "clamped" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "valid_now" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")])))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_detected" 0 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_repaired" 1 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))])])] }, { name := "increment", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "next_val" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val"))] }, { name := "reset", cmdId := 2, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }] }) ({ stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 96 }, maxEffects := 1, streamWithinSteps := none, encodeStepBudget := none, decodeStepBudget := none, expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  selfStab_budget_ok

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine { name := "self_stab_counter", params := [{ name := "MAX_COUNT", ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, val := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1000#64) }], structs := [], enums := [], defs := [{ name := "bit_parity", params := [⟨"v", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.rem (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "popcount" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "v")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 2#64)) }], vocabs := [], states := [{ name := "counter", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "mirror", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "parity", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)) }, { name := "clean", durability := WrelaCore.Constitution.ExtendedSpec.ExtDurability.durable, ty := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, init := (some (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)) }], effects := [{ name := "fault_detected", tag := 0, params := [⟨"raw_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩, ⟨"raw_mirror", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }, { name := "fault_repaired", tag := 1, params := [⟨"repaired_count", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩] }], externPorts := [], entropies := [], invariants := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))))], recovers := [{ steps := 2, viaHandler := (some "scrub") }], hypers := [], handlers := [{ name := "scrub", cmdId := 0, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "clamped" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.ite (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.gt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "valid_now" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")])))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.ifElse (WrelaCore.Constitution.ExtendedSpec.ExtExpr.unOp WrelaCore.Constitution.ExtendedSpec.ExtUnOp.not (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "valid_now")) [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit false)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_detected" 0 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.old (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clamped"))] [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.emitEff "fault_repaired" 1 [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter"))])])] }, { name := "increment", cmdId := 1, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "clean")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "mirror"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter")]))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.req (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "MAX_COUNT"))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.letBind "next_val" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "bit_parity" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val")])), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "next_val"))] }, { name := "reset", cmdId := 2, params := [], okTy := WrelaCore.Constitution.ExtendedSpec.ExtType.unit, stmts := [(WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "counter") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "mirror") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "parity") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.nextAssign (WrelaCore.Constitution.ExtendedSpec.ExtLValue.var "clean") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.boolLit true)), (WrelaCore.Constitution.ExtendedSpec.ExtStmt.replyOk WrelaCore.Constitution.ExtendedSpec.ExtExpr.unitLit)] }] }) :=
  selfStab_non_vacuous
