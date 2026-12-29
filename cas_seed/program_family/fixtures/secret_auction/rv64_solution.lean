/-
  IR-backed 6-kernel RV64IM proof for `secret_auction`.
  Imports ONLY target-independent spec libraries (`WrelaIR`, `FamilyIRSpecLib`,
  `FamilyCanonSpecLib`) and `WrelaIRToRv64` from `.cas/heads/prooflib` (zero Wasm
  imports, `target_modules = []`).

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaIR
import FamilyIRSpecLib
import FamilyCanonSpecLib
import WrelaIRToRv64

set_option maxRecDepth 8192

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaIR
open FamilyIRSpecLib
open FamilyCanonSpecLib
open WrelaIRToRv64

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "secret_auction", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "phase", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "bid_count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "win_bidder", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "win_bid", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.secret, name := "loser_bid", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }], handlers := [{ name := "open", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)), changes := ["phase", "bid_count", "win_bidder", "win_bid", "loser_bid"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "win_bidder") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "win_bid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "loser_bid") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))))))) }, { name := "submit_bid", params := [{ name := "bidder", ty := WrelaCore.Core.Canonical.CanonType.u64 }, { name := "amount", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64))), changes := ["bid_count", "win_bidder", "win_bid", "loser_bid"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.next "bid_count")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "bid_count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "win_bidder") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.old "win_bid") (WrelaCore.Core.Canonical.CanonExpr.var "amount")) (WrelaCore.Core.Canonical.CanonExpr.var "bidder") (WrelaCore.Core.Canonical.CanonExpr.old "win_bidder"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "win_bid") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.old "win_bid") (WrelaCore.Core.Canonical.CanonExpr.var "amount")) (WrelaCore.Core.Canonical.CanonExpr.var "amount") (WrelaCore.Core.Canonical.CanonExpr.old "win_bid"))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "loser_bid") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.old "win_bid") (WrelaCore.Core.Canonical.CanonExpr.var "amount")) (WrelaCore.Core.Canonical.CanonExpr.old "win_bid") (WrelaCore.Core.Canonical.CanonExpr.var "amount"))))))) }, { name := "close", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)), changes := ["phase"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.old "bid_count")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) }, { name := "reveal_winner", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.var "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), changes := [], emits := [{ name := "winner_revealed", args := [(WrelaCore.Core.Canonical.CanonExpr.old "win_bidder"), (WrelaCore.Core.Canonical.CanonExpr.old "win_bid"), (WrelaCore.Core.Canonical.CanonExpr.old "bid_count")] }], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.old "win_bidder")) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 64)))], conserves := [], releases := [{ name := "winner_on_reveal", handler := "reveal_winner", whenE := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.old "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), revealE := (WrelaCore.Core.Canonical.CanonExpr.old "win_bidder") }, { name := "price_on_reveal", handler := "reveal_winner", whenE := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.old "phase") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.gt (WrelaCore.Core.Canonical.CanonExpr.old "bid_count") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), revealE := (WrelaCore.Core.Canonical.CanonExpr.old "win_bid") }] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4096 }, maxEffects := 1, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

noncomputable def candidateWords : List (BitVec 32) :=
  WrelaIRToRv64.compileIRToRv64Canon FamilyCanonSpecLib.secretAuctionCanonIR

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound FamilyCanonSpecLib.secretAuctionCanonIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x00200a13#32, 0x00300a93#32, 0x00400b13#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3b83#32, 0x00399e13#32, 0x01c18e33#32, 0x000e3c03#32, 0x003a1e13#32, 0x01c18e33#32, 0x000e3c83#32, 0x003a9e13#32, 0x01c18e33#32, 0x000e3d03#32, 0x003b1e13#32, 0x01c18e33#32, 0x000e3d83#32, 0x00391e13#32, 0x01c20e33#32, 0x017e3023#32, 0x00399e13#32, 0x01c20e33#32, 0x018e3023#32, 0x003a1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x003a9e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x003b1e13#32, 0x01c20e33#32, 0x01be3023#32, 0x41230e33#32, 0x001e3793#32, 0x06078a63#32, 0x412b8e33#32, 0x001e3793#32, 0x04078a63#32, 0x00391e13#32, 0x01c20e33#32, 0x013e3023#32, 0x00399e13#32, 0x01c20e33#32, 0x012e3023#32, 0x003a1e13#32, 0x01c20e33#32, 0x012e3023#32, 0x003a9e13#32, 0x01c20e33#32, 0x012e3023#32, 0x003b1e13#32, 0x01c20e33#32, 0x012e3023#32, 0x00000513#32, 0x00090593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x1b80006f#32, 0x41330e33#32, 0x001e3793#32, 0x0c078c63#32, 0x413b8e33#32, 0x001e3793#32, 0x0a078c63#32, 0x04000793#32, 0x00fc37b3#32, 0x08078c63#32, 0x008d37b3#32, 0x00f03e33#32, 0x41c00e33#32, 0x008d4eb3#32, 0x01cefeb3#32, 0x01d44db3#32, 0x00f03e33#32, 0x41c00e33#32, 0x01a44eb3#32, 0x01cefeb3#32, 0x01dd4d33#32, 0x00f03e33#32, 0x41c00e33#32, 0x0193ceb3#32, 0x01cefeb3#32, 0x01dcccb3#32, 0x013c0c33#32, 0x00391e13#32, 0x01c20e33#32, 0x013e3023#32, 0x00399e13#32, 0x01c20e33#32, 0x018e3023#32, 0x003a1e13#32, 0x01c20e33#32, 0x019e3023#32, 0x003a9e13#32, 0x01c20e33#32, 0x01ae3023#32, 0x003b1e13#32, 0x01c20e33#32, 0x01be3023#32, 0x00000513#32, 0x000c0593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x0d80006f#32, 0x41430e33#32, 0x001e3793#32, 0x04078263#32, 0x413b8e33#32, 0x001e3793#32, 0x02078263#32, 0x00391e13#32, 0x01c20e33#32, 0x014e3023#32, 0x00000513#32, 0x000c0593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x08c0006f#32, 0x41530e33#32, 0x001e3793#32, 0x06078863#32, 0x414b8e33#32, 0x001e3793#32, 0x04078863#32, 0x018937b3#32, 0x02078a63#32, 0x00589e13#32, 0x01c80e33#32, 0x012e3023#32, 0x019e3423#32, 0x01ae3823#32, 0x018e3c23#32, 0x00188893#32, 0x00000513#32, 0x000c8593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x000a0593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 87 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 15 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 14 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section Rv64MachineProof

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    by rw [candidate_words_exact]; decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp at hh
    rcases hh with rfl | rfl | rfl | rfl
    · refine ⟨by decide, fun p hp => by simp at hp, fun _ he => by cases he⟩
    · refine ⟨by decide, fun p hp => by simp at hp; rcases hp with rfl | rfl <;> rfl, fun _ he => by cases he⟩
    · refine ⟨by decide, fun p hp => by simp at hp, fun _ he => by cases he⟩
    · refine ⟨by decide, fun p hp => by simp at hp, fun ec he => by simp at he; subst he; decide⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv _
    have hh' : hIdx < 4 := hh
    have hStLen' : st.length = 5 := hStLen
    obtain ⟨res, hev, hOutLen, hEffLe, hBin, hAcc, hRej⟩ :=
      secretAuctionCanon_ir_refines_contract st hStLen' hIdx hh' a0 a1 a2 hInv
    obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, ⟨hx10, hx11, hx12⟩, hOutW, hEffW, hEffBnd, _, hCost⟩ :=
      compileIRToRv64Canon_simulates_unobs secretAuctionCanonIR secretAuctionCanonIR_wf
        (by change candidateWords.length ≤ MAX_CODE_WORDS; rw [candidate_words_exact]; decide)
        (IRInput.ofMachine st (BitVec.ofNat 64 hIdx) a0 a1 a2)
        (by unfold IRInput.ofMachine MAX_ARRAY_LEN; simp; omega)
        (by simp [IRInput.ofMachine]) hev entropyTape seedOpstTape 5
    have hInitEq :
        initMachineStateAtFrame standardFrame candidateWords st (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape =
        initRv64ForIRCanon secretAuctionCanonIR (IRInput.ofMachine st (BitVec.ofNat 64 hIdx) a0 a1 a2) entropyTape seedOpstTape := rfl
    rw [← hInitEq] at hStepN
    have hOutMem : readOutWordsAt standardFrame.outBase ms'.mem 5 = res.outWords := by
      change readOutWords ms'.mem secretAuctionCanonIR.outWords = res.outWords; exact hOutW
    have hx12Nat : (ms'.getReg .x12).toNat = res.effects.length := by
      rw [hx12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hEffRead : readEffectsAt standardFrame.effectBase ms'.mem (ms'.getReg .x12).toNat = res.effects := by
      rw [hx12Nat]; exact hEffW
    rcases hBin with hSt1 | hSt0
    · obtain ⟨canonEffs, hEffCase, hPostInv, hPostStep⟩ := hAcc hSt1
      have hx10z : ms'.getReg .x10 = 0#64 := by rw [hx10, hSt1]; rfl
      refine ⟨steps, ms', canonEffs, hStepN, hPc, hCost, by rw [hx12Nat]; unfold CANON_MAX_EFFECTS_PER_STEP; omega, ?_, ?_, ?_⟩
      · rw [hEffRead]
        rcases hEffCase with ⟨hENil, hCNil⟩ | ⟨h3, hESingle, hCSingle⟩
        · rw [hENil, hCNil]; rfl
        · subst h3; rw [hESingle, hCSingle]; rfl
      · dsimp only [List.length]; rw [hOutMem]; exact hPostInv
      · dsimp only [List.length]; rw [hOutMem, hx10z, hx11]
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases (show hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 by omega) with rfl | rfl | rfl | rfl <;> exact hPostStep
    · obtain ⟨hOutSame, hEffNil, hRejStep⟩ := hRej hSt0
      have hx10one : ms'.getReg .x10 = 1#64 := by rw [hx10, hSt0]; rfl
      refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat, hEffNil]; decide,
        by rw [hEffRead, hEffNil]; rfl, ?_, ?_⟩
      · dsimp only [List.length]; rw [hOutMem, hOutSame]; exact hInv
      · dsimp only [List.length]; rw [hOutMem, hOutSame, hx10one]
        simp only [show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rcases (show hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 by omega) with rfl | rfl | rfl | rfl <;> exact hRejStep (ms'.getReg .x11)

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 5 5 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl | rfl | rfl <;> decide, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidate_cost_exact]
  · intro kv hkv; cases hkv

end Rv64MachineProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 5 5 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  secretAuctionCanon_nonVacuous
