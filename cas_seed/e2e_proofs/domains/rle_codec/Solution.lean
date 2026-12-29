import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationsAndOwnership

def candidateWords : List (BitVec 32) := [0x08061463#32, 0x00053283#32, 0x00029863#32, 0x00083023#32, 0x00000513#32, 0x00008067#32, 0x00850393#32, 0x005385b3#32, 0x0003c303#32, 0x00100e13#32, 0x00138393#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x02b3fc63#32, 0x0003c683#32, 0x00669863#32, 0x01fe0663#32, 0x001e0e13#32, 0x01c0006f#32, 0x01ceb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00068313#32, 0x00100e13#32, 0x00138393#32, 0xfcb3e8e3#32, 0x01ceb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x00000513#32, 0x00008067#32, 0x00053283#32, 0x00429593#32, 0x00850393#32, 0x00b385b3#32, 0x00000f13#32, 0x06b3f463#32, 0x10000613#32, 0x00000693#32, 0x0ff00713#32, 0x1ff00793#32, 0x0003be03#32, 0x0083b303#32, 0x040e0c63#32, 0x01cf0f33#32, 0x05e7e863#32, 0x00c31463#32, 0x04e69463#32, 0x000e0693#32, 0x00030613#32, 0x01038393#32, 0xfcb3ece3#32, 0x00850393#32, 0x00880e93#32, 0x0003be03#32, 0x0083b303#32, 0x01038393#32, 0x006e8023#32, 0x001e8e93#32, 0xfffe0e13#32, 0xfe0e1ae3#32, 0xfeb3e2e3#32, 0x01e83023#32, 0x00000513#32, 0x00008067#32, 0x00100513#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mem := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact :
    candidateWords = [0x08061463#32, 0x00053283#32, 0x00029863#32, 0x00083023#32, 0x00000513#32, 0x00008067#32, 0x00850393#32, 0x005385b3#32, 0x0003c303#32, 0x00100e13#32, 0x00138393#32, 0x00880e93#32, 0x00000f13#32, 0x0ff00f93#32, 0x02b3fc63#32, 0x0003c683#32, 0x00669863#32, 0x01fe0663#32, 0x001e0e13#32, 0x01c0006f#32, 0x01ceb023#32, 0x006eb423#32, 0x010e8e93#32, 0x001f0f13#32, 0x00068313#32, 0x00100e13#32, 0x00138393#32, 0xfcb3e8e3#32, 0x01ceb023#32, 0x006eb423#32, 0x001f0f13#32, 0x01e83023#32, 0x00000513#32, 0x00008067#32, 0x00053283#32, 0x00429593#32, 0x00850393#32, 0x00b385b3#32, 0x00000f13#32, 0x06b3f463#32, 0x10000613#32, 0x00000693#32, 0x0ff00713#32, 0x1ff00793#32, 0x0003be03#32, 0x0083b303#32, 0x040e0c63#32, 0x01cf0f33#32, 0x05e7e863#32, 0x00c31463#32, 0x04e69463#32, 0x000e0693#32, 0x00030613#32, 0x01038393#32, 0xfcb3ece3#32, 0x00850393#32, 0x00880e93#32, 0x0003be03#32, 0x0083b303#32, 0x01038393#32, 0x006e8023#32, 0x001e8e93#32, 0xfffe0e13#32, 0xfe0e1ae3#32, 0xfeb3e2e3#32, 0x01e83023#32, 0x00000513#32, 0x00008067#32, 0x00100513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
    candidateCostBound = { alu := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, mem := { linNum := 5, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, branch := { linNum := 7, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private def rleRelateSpec : ExtRelateSpec := { name := "rle_codec_exact", params := [], structs := [{ name := "RleRun", isLinear := false, fields := [⟨"run_len", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩, ⟨"value", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩] }], enums := [], defs := [{ name := "expanded_len", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len")) }, { name := "run_offset", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, ⟨"idx", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "idx") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "run_len")) }, { name := "canonical_runs", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.or (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ne (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))) "value")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))))) }], vocabs := [], lhs := ⟨"raw", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511)⟩, rhs := ⟨"encoded", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "base" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "run_offset" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "base") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value")))))], roundtrips := [{ name := "encode_then_decode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "b" (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b"))) }, { name := "decode_then_encode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "r" (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 511#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")))) }] }

private def rleDeploy : DeployBudgetExtSpec := { stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, streamWithinSteps := none, encodeStepBudget := (some { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }), decodeStepBudget := (some { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }), expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }

private theorem if_t {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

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

/-! ## 1. Pure Capped-255 RLE Algebra & Uniqueness -/

private def rleRunVal (r : Nat × UInt8) : ExtVal :=
  .structVal "RleRun" [("run_len", .u8 r.1), ("value", .u8 r.2.toNat)]

private def runsToV3Val (runs : List (Nat × UInt8)) : ExtVal :=
  .arr (runs.map rleRunVal)

private def expandedLen : List (Nat × UInt8) → Nat
  | [] => 0
  | (n, _) :: rest => n + expandedLen rest

private def expandRuns : List (Nat × UInt8) → List UInt8
  | [] => []
  | (n, b) :: rest => List.replicate n b ++ expandRuns rest

private def canonicalRuns255 : List (Nat × UInt8) → Prop
  | [] => True
  | [(n, _)] => 1 ≤ n ∧ n ≤ 255
  | (n1, b1) :: (n2, b2) :: rest =>
    (1 ≤ n1 ∧ n1 ≤ 255) ∧ (b1 ≠ b2 ∨ n1 = 255) ∧ canonicalRuns255 ((n2, b2) :: rest)

private def canonicalRuns255Bool : List (Nat × UInt8) → Bool
  | [] => true
  | [(n, _)] => decide (1 ≤ n ∧ n ≤ 255)
  | (n1, b1) :: (n2, b2) :: rest =>
    decide (1 ≤ n1 ∧ n1 ≤ 255) && decide (b1 ≠ b2 ∨ n1 = 255) &&
      canonicalRuns255Bool ((n2, b2) :: rest)

private theorem canonicalRuns255Bool_iff (runs : List (Nat × UInt8)) :
    canonicalRuns255Bool runs = true ↔ canonicalRuns255 runs := by
  match runs with
  | [] => simp [canonicalRuns255Bool, canonicalRuns255]
  | [(_, _)] => simp [canonicalRuns255Bool, canonicalRuns255]
  | (n1, b1) :: (n2, b2) :: rest =>
    simp only [canonicalRuns255Bool, canonicalRuns255, Bool.and_eq_true, decide_eq_true_eq]
    rw [canonicalRuns255Bool_iff ((n2, b2) :: rest)]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

private def rleEncode255Loop (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) :
    List UInt8 → List (Nat × UInt8)
  | [] => acc ++ [(curCnt, curVal)]
  | b :: rest =>
    if b == curVal && curCnt < 255 then
      rleEncode255Loop curVal (curCnt + 1) acc rest
    else
      rleEncode255Loop b 1 (acc ++ [(curCnt, curVal)]) rest

private def rleEncode255 : List UInt8 → List (Nat × UInt8)
  | [] => []
  | b :: rest => rleEncode255Loop b 1 [] rest

private theorem expandRuns_length (runs : List (Nat × UInt8)) :
    (expandRuns runs).length = expandedLen runs := by
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    simp [expandRuns, expandedLen, ih]

private theorem expandedLen_append (xs ys : List (Nat × UInt8)) :
    expandedLen (xs ++ ys) = expandedLen xs + expandedLen ys := by
  induction xs with
  | nil => simp [expandedLen]
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    simp [expandedLen, ih, Nat.add_assoc]

private theorem expandedLen_le_of_lt256 (runs : List (Nat × UInt8))
    (h : ∀ r ∈ runs, r.1 < 256) :
    expandedLen runs ≤ 255 * runs.length := by
  induction runs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    have hn : n < 256 := h (n, b) (by simp)
    have htl : expandedLen tl ≤ 255 * tl.length := ih (fun r hr => h r (by simp [hr]))
    simp only [expandedLen, List.length_cons]
    omega

private theorem canonicalRuns255_length_le_expandedLen (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    runs.length ≤ expandedLen runs := by
  match runs with
  | [] => exact Nat.le_refl 0
  | [(n, b)] =>
    simp only [canonicalRuns255] at hc
    simp only [List.length_singleton, expandedLen]
    omega
  | (n1, b1) :: (n2, b2) :: rest =>
    simp only [canonicalRuns255] at hc
    have ih := canonicalRuns255_length_le_expandedLen ((n2, b2) :: rest) hc.2.2
    simp only [List.length_cons, expandedLen] at ih ⊢
    omega

private theorem canonicalRuns255_all_bounds (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    ∀ i (hi : i < runs.length), 1 ≤ (runs[i]'hi).1 ∧ (runs[i]'hi).1 ≤ 255 := by
  match runs with
  | [] => intro i hi; cases hi
  | [(n, b)] =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hc
  | (n1, b1) :: (n2, b2) :: rest =>
    intro i hi
    simp only [canonicalRuns255] at hc
    cases i with
    | zero => exact hc.1
    | succ j => exact canonicalRuns255_all_bounds ((n2, b2) :: rest) hc.2.2 j (by simp at hi ⊢; omega)

private theorem canonicalRuns255_adj (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    ∀ i (hi : i + 1 < runs.length),
      (runs[i]'(by omega)).2 ≠ (runs[i + 1]'hi).2 ∨ (runs[i]'(by omega)).1 = 255 := by
  match runs with
  | [] => intro i hi; simp at hi
  | [(_, _)] => intro i hi; simp at hi
  | (n1, b1) :: (n2, b2) :: rest =>
    intro i hi
    simp only [canonicalRuns255] at hc
    cases i with
    | zero => exact hc.2.1
    | succ j => exact canonicalRuns255_adj ((n2, b2) :: rest) hc.2.2 j (by simp at hi ⊢; omega)

private theorem canonicalRuns255_of_index (runs : List (Nat × UInt8))
    (hb : ∀ i (hi : i < runs.length), 1 ≤ (runs[i]'hi).1 ∧ (runs[i]'hi).1 ≤ 255)
    (ha : ∀ i (hi : i + 1 < runs.length),
      (runs[i]'(by omega)).2 ≠ (runs[i + 1]'hi).2 ∨ (runs[i]'(by omega)).1 = 255) :
    canonicalRuns255 runs := by
  match runs with
  | [] => trivial
  | [(n, b)] => exact hb 0 (by simp)
  | (n1, b1) :: (n2, b2) :: rest =>
    refine ⟨hb 0 (by simp), ha 0 (by simp), ?_⟩
    apply canonicalRuns255_of_index ((n2, b2) :: rest)
    · intro i hi; exact hb (i + 1) (by simp at hi ⊢; omega)
    · intro i hi; exact ha (i + 1) (by simp at hi ⊢; omega)

private theorem rleEncode255Loop_replicate (curVal : UInt8) (curCnt m : Nat)
    (acc : List (Nat × UInt8)) (xs : List UInt8)
    (hle : curCnt + m ≤ 255) :
    rleEncode255Loop curVal curCnt acc (List.replicate m curVal ++ xs) =
      rleEncode255Loop curVal (curCnt + m) acc xs := by
  induction m generalizing curCnt with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change (if (curVal == curVal && decide (curCnt < 255)) = true then
      rleEncode255Loop curVal (curCnt + 1) acc (List.replicate k curVal ++ xs)
    else
      rleEncode255Loop curVal 1 (acc ++ [(curCnt, curVal)]) (List.replicate k curVal ++ xs)) = _
    have hlt : curCnt < 255 := by omega
    simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
    rw [ih (curCnt + 1) (by omega)]
    have heq : curCnt + 1 + k = curCnt + (k + 1) := by omega
    rw [heq]

private theorem rleEncode255Loop_expandRuns (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    ∀ (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)),
      1 ≤ curCnt → curCnt ≤ 255 →
      (∀ n0 b0 rest, runs = (n0, b0) :: rest → curVal ≠ b0 ∨ curCnt = 255) →
      rleEncode255Loop curVal curCnt acc (expandRuns runs) =
        acc ++ [(curCnt, curVal)] ++ runs := by
  match runs with
  | [] =>
    intro curVal curCnt acc _ _ _
    simp [expandRuns, rleEncode255Loop]
  | (n1, b1) :: rest =>
    intro curVal curCnt acc h1 h255 hsep
    have hn1 : 1 ≤ n1 ∧ n1 ≤ 255 := canonicalRuns255_all_bounds ((n1, b1) :: rest) hc 0 (by simp)
    have hne : curVal ≠ b1 ∨ curCnt = 255 := hsep n1 b1 rest rfl
    have hcond : (b1 == curVal && decide (curCnt < 255)) = false := by
      rcases hne with hvb | h255'
      · have hbq : (b1 == curVal) = false := beq_false_of_ne (fun h => hvb h.symm)
        simp [hbq]
      · simp [h255']
    have hexp : expandRuns ((n1, b1) :: rest) =
        b1 :: (List.replicate (n1 - 1) b1 ++ expandRuns rest) := by
      change List.replicate n1 b1 ++ expandRuns rest = _
      have hrep : List.replicate n1 b1 = b1 :: List.replicate (n1 - 1) b1 := by
        cases n1 with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [hrep, List.cons_append]
    rw [hexp]
    change (if (b1 == curVal && decide (curCnt < 255)) = true then
      rleEncode255Loop curVal (curCnt + 1) acc (List.replicate (n1 - 1) b1 ++ expandRuns rest)
    else
      rleEncode255Loop b1 1 (acc ++ [(curCnt, curVal)]) (List.replicate (n1 - 1) b1 ++ expandRuns rest)) = _
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [rleEncode255Loop_replicate b1 1 (n1 - 1) (acc ++ [(curCnt, curVal)]) (expandRuns rest) (by omega)]
    have h1n : 1 + (n1 - 1) = n1 := by omega
    rw [h1n]
    have hcrest : canonicalRuns255 rest := by
      cases rest with
      | nil => trivial
      | cons hd tl => exact hc.2.2
    have hsepRest : ∀ n0 b0 rest', rest = (n0, b0) :: rest' → b1 ≠ b0 ∨ n1 = 255 := by
      intro n0 b0 rest' hrest
      subst hrest
      exact hc.2.1
    rw [rleEncode255Loop_expandRuns rest hcrest b1 n1 (acc ++ [(curCnt, curVal)]) hn1.1 hn1.2 hsepRest]
    simp [List.append_assoc]

private theorem rleEncode255_expandRuns (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    rleEncode255 (expandRuns runs) = runs := by
  match runs with
  | [] => rfl
  | (n1, b1) :: rest =>
    have hn1 : 1 ≤ n1 ∧ n1 ≤ 255 := canonicalRuns255_all_bounds ((n1, b1) :: rest) hc 0 (by simp)
    have hexp : expandRuns ((n1, b1) :: rest) =
        b1 :: (List.replicate (n1 - 1) b1 ++ expandRuns rest) := by
      change List.replicate n1 b1 ++ expandRuns rest = _
      have hrep : List.replicate n1 b1 = b1 :: List.replicate (n1 - 1) b1 := by
        cases n1 with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [hrep, List.cons_append]
    rw [hexp]
    change rleEncode255Loop b1 1 [] (List.replicate (n1 - 1) b1 ++ expandRuns rest) = _
    rw [rleEncode255Loop_replicate b1 1 (n1 - 1) [] (expandRuns rest) (by omega)]
    have h1n : 1 + (n1 - 1) = n1 := by omega
    rw [h1n]
    have hcrest : canonicalRuns255 rest := by
      cases rest with
      | nil => trivial
      | cons hd tl => exact hc.2.2
    have hsepRest : ∀ n0 b0 rest', rest = (n0, b0) :: rest' → b1 ≠ b0 ∨ n1 = 255 := by
      intro n0 b0 rest' hrest
      subst hrest
      exact hc.2.1
    rw [rleEncode255Loop_expandRuns rest hcrest b1 n1 [] hn1.1 hn1.2 hsepRest]
    simp

private theorem expandRuns_getElem? (runs : List (Nat × UInt8)) :
    ∀ i (hi : i < runs.length) k (_hk : k < (runs[i]'hi).1),
      (expandRuns runs)[expandedLen (runs.take i) + k]? = some (runs[i]'hi).2 := by
  induction runs with
  | nil => intro i hi; cases hi
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    intro i hi k hk
    cases i with
    | zero =>
      simp only [List.take_zero, expandedLen, Nat.zero_add, List.getElem_cons_zero] at hk ⊢
      unfold expandRuns
      rw [List.getElem?_append_left (by simp [hk]), List.getElem?_replicate]
      simp [hk]
    | succ j =>
      simp only [List.take_succ_cons, expandedLen, List.getElem_cons_succ] at hk ⊢
      unfold expandRuns
      have hlen : (List.replicate n b).length = n := List.length_replicate
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), hlen]
      have hsub : n + (expandedLen (tl.take j) + k) - n = expandedLen (tl.take j) + k := by omega
      rw [hsub]
      exact ih j (by simp at hi; omega) k hk

private theorem expandRuns_eq_of_spans (runs : List (Nat × UInt8)) :
    ∀ (bs : List UInt8),
      bs.length = expandedLen runs →
      (∀ i (hi : i < runs.length) k (_hk : k < (runs[i]'hi).1),
        bs[expandedLen (runs.take i) + k]? = some (runs[i]'hi).2) →
      expandRuns runs = bs := by
  induction runs with
  | nil =>
    intro bs hlen _
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    intro bs hlen hspan
    simp only [expandedLen] at hlen
    have hsplit : bs = bs.take n ++ bs.drop n := (List.take_append_drop n bs).symm
    have htake : List.replicate n b = bs.take n := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        have hkn : k < n := by simp at hk1; exact hk1
        have hsp := hspan 0 (by simp) k hkn
        simp only [List.take_zero, expandedLen, Nat.zero_add, List.getElem_cons_zero] at hsp
        have hget : (bs.take n)[k]? = some b := by
          rw [List.getElem?_take_of_lt hkn]; exact hsp
        rw [List.getElem?_eq_getElem hk2, Option.some.injEq] at hget
        simp [hget]
    have hdrop : expandRuns tl = bs.drop n := by
      apply ih (bs.drop n)
      · simp [hlen]
      · intro j hj k hk
        have hsp := hspan (j + 1) (by simp; omega) k hk
        simp only [List.take_succ_cons, expandedLen, List.getElem_cons_succ] at hsp
        rw [List.getElem?_drop, ← Nat.add_assoc]
        exact hsp
    unfold expandRuns
    rw [htake, hdrop, ← hsplit]

private theorem expandRuns_append (xs ys : List (Nat × UInt8)) :
    expandRuns (xs ++ ys) = expandRuns xs ++ expandRuns ys := by
  induction xs with
  | nil => simp [expandRuns]
  | cons hd tl ih => rcases hd with ⟨n, b⟩; simp [expandRuns, ih, List.append_assoc]

private theorem canonicalRuns255_append_inc (acc : List (Nat × UInt8)) (c : Nat) (v : UInt8)
    (hc : canonicalRuns255 (acc ++ [(c, v)])) (hlt : c < 255) :
    canonicalRuns255 (acc ++ [(c + 1, v)]) := by
  apply canonicalRuns255_of_index
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hltA : i < acc.length
    · have hb := canonicalRuns255_all_bounds (acc ++ [(c, v)]) hc i (by simp; omega)
      simpa [List.getElem_append_left hltA] using hb
    · have hieq : i = acc.length := by omega
      subst hieq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    have ha := canonicalRuns255_adj (acc ++ [(c, v)]) hc i (by simp; omega)
    by_cases hltA : i + 1 < acc.length
    · simpa [List.getElem_append_left (by omega : i < acc.length), List.getElem_append_left hltA] using ha
    · have hieq : i + 1 = acc.length := by omega
      have hiA : i < acc.length := by omega
      simp only [List.getElem_append_left hiA, List.getElem_append_right (by omega : acc.length ≤ i + 1)] at ha ⊢
      have hsub : i + 1 - acc.length = 0 := by omega
      simpa [hsub] using ha

private theorem canonicalRuns255_append_new (xs : List (Nat × UInt8)) (c : Nat) (v b : UInt8)
    (hc : canonicalRuns255 (xs ++ [(c, v)])) (hsep : b ≠ v ∨ c = 255) :
    canonicalRuns255 ((xs ++ [(c, v)]) ++ [(1, b)]) := by
  apply canonicalRuns255_of_index
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < (xs ++ [(c, v)]).length
    · have hb := canonicalRuns255_all_bounds (xs ++ [(c, v)]) hc i hlt
      rw [List.getElem_append_left hlt]; exact hb
    · have hieq : i = (xs ++ [(c, v)]).length := by simp at hlt ⊢; omega
      subst hieq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < (xs ++ [(c, v)]).length
    · have ha := canonicalRuns255_adj (xs ++ [(c, v)]) hc i hlt
      rw [List.getElem_append_left (by omega : i < (xs ++ [(c, v)]).length), List.getElem_append_left hlt]; exact ha
    · have hieq : i = xs.length := by simp at hlt ⊢; omega
      subst hieq
      have h1 : ((xs ++ [(c, v)]) ++ [(1, b)])[xs.length]'(by simp) = (c, v) := by
        rw [List.getElem_append_left (by simp)]; simp
      have h2 : ((xs ++ [(c, v)]) ++ [(1, b)])[xs.length + 1]'(by simp) = (1, b) := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [h1, h2]
      rcases hsep with hne | h255
      · exact Or.inl hne.symm
      · exact Or.inr h255

private theorem rleEncode255Loop_canonical_and_expand (rem : List UInt8) :
    ∀ (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)),
      1 ≤ curCnt → curCnt ≤ 255 →
      canonicalRuns255 (acc ++ [(curCnt, curVal)]) →
      canonicalRuns255 (rleEncode255Loop curVal curCnt acc rem) ∧
      expandRuns (rleEncode255Loop curVal curCnt acc rem) =
        expandRuns (acc ++ [(curCnt, curVal)]) ++ rem := by
  induction rem with
  | nil =>
    intro curVal curCnt acc _ _ hc
    exact ⟨hc, by simp [rleEncode255Loop]⟩
  | cons b rest ih =>
    intro curVal curCnt acc hc1 hc255 hc
    unfold rleEncode255Loop
    by_cases hcond : (b == curVal && decide (curCnt < 255)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨rfl, hlt⟩ := hcond
      have hc' := canonicalRuns255_append_inc acc curCnt b hc hlt
      obtain ⟨hcan, hexp⟩ := ih b (curCnt + 1) acc (by omega) (by omega) hc'
      refine ⟨hcan, ?_⟩
      rw [hexp, expandRuns_append, expandRuns_append]
      simp only [expandRuns, List.append_nil, List.replicate_succ', List.append_assoc, List.singleton_append]
    · have hcondF : (b == curVal && decide (curCnt < 255)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      have hsep : b ≠ curVal ∨ curCnt = 255 := by
        by_cases hbc : b = curVal
        · subst hbc
          simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not] at hcondF
          exact Or.inr (by omega)
        · exact Or.inl hbc
      have hc' := canonicalRuns255_append_new acc curCnt curVal b hc hsep
      obtain ⟨hcan, hexp⟩ := ih b 1 (acc ++ [(curCnt, curVal)]) (by decide) (by decide) hc'
      refine ⟨hcan, ?_⟩
      rw [hexp, expandRuns_append]
      simp only [expandRuns, List.replicate_one, List.append_nil, List.append_assoc, List.singleton_append]

private theorem rleEncode255_canonical_and_expand (bs : List UInt8) :
    canonicalRuns255 (rleEncode255 bs) ∧
    expandRuns (rleEncode255 bs) = bs ∧
    (rleEncode255 bs).length ≤ bs.length := by
  cases bs with
  | nil => exact ⟨trivial, rfl, Nat.le_refl 0⟩
  | cons b rest =>
    obtain ⟨hcan, hexp⟩ := rleEncode255Loop_canonical_and_expand rest b 1 [] (by decide) (by decide) (by simp [canonicalRuns255])
    have hexp' : expandRuns (rleEncode255 (b :: rest)) = b :: rest := by
      simpa [rleEncode255, expandRuns] using hexp
    have hlen : (rleEncode255 (b :: rest)).length ≤ (b :: rest).length := by
      have h1 : (rleEncode255 (b :: rest)).length ≤ (expandRuns (rleEncode255 (b :: rest))).length := by
        rw [expandRuns_length]; exact canonicalRuns255_length_le_expandedLen _ hcan
      rw [hexp'] at h1; exact h1
    exact ⟨hcan, hexp', hlen⟩

private def validTail (prevVal prevCnt totalOut : Nat) : List (Nat × UInt8) → Bool
  | [] => true
  | (cnt, val) :: rest =>
    decide (1 ≤ cnt) &&
    decide (totalOut + cnt ≤ 511) &&
    decide (val.toNat ≠ prevVal ∨ prevCnt = 255) &&
    validTail val.toNat cnt (totalOut + cnt) rest

private theorem validTail_iff (runs : List (Nat × UInt8)) (hrb : ∀ r ∈ runs, r.1 < 256) :
    ∀ (prevVal prevCnt totalOut : Nat), totalOut ≤ 511 →
      (validTail prevVal prevCnt totalOut runs = true ↔
        canonicalRuns255 runs ∧ totalOut + expandedLen runs ≤ 511 ∧
        ∀ n0 b0 rest, runs = (n0, b0) :: rest → b0.toNat ≠ prevVal ∨ prevCnt = 255) := by
  induction runs with
  | nil =>
    intro prevVal prevCnt totalOut htot
    simp [validTail, canonicalRuns255, expandedLen, htot]
  | cons hd tl ih =>
    rcases hd with ⟨cnt, val⟩
    intro prevVal prevCnt totalOut _
    have hcnt256 : cnt < 256 := hrb (cnt, val) (by simp)
    have htlRb : ∀ r ∈ tl, r.1 < 256 := fun r hr => hrb r (by simp [hr])
    unfold validTail
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hc1, hsum⟩, hsep⟩, hrec⟩
      obtain ⟨hcanTl, hsumTl, hsepTl⟩ := (ih htlRb val.toNat cnt (totalOut + cnt) hsum).mp hrec
      refine ⟨?_, ?_, ?_⟩
      · cases tl with
        | nil => exact ⟨hc1, by omega⟩
        | cons hd2 tl2 =>
          rcases hd2 with ⟨cnt2, val2⟩
          have hs := hsepTl cnt2 val2 tl2 rfl
          refine ⟨⟨hc1, by omega⟩, ?_, hcanTl⟩
          rcases hs with hne | h255
          · exact Or.inl (fun h => hne (by rw [h]))
          · exact Or.inr h255
      · unfold expandedLen; omega
      · intro n0 b0 rest heq
        obtain ⟨_, hb⟩ := Prod.mk.inj (List.cons.inj heq).1
        subst hb; exact hsep
    · rintro ⟨hcan, hsumAll, hsepAll⟩
      have hcB : 1 ≤ cnt ∧ cnt ≤ 255 := canonicalRuns255_all_bounds ((cnt, val) :: tl) hcan 0 (by simp)
      have hsum : totalOut + cnt ≤ 511 := by unfold expandedLen at hsumAll; omega
      have hsep : val.toNat ≠ prevVal ∨ prevCnt = 255 := hsepAll cnt val tl rfl
      have hcanTl : canonicalRuns255 tl := by
        cases tl with | nil => trivial | cons _ _ => exact hcan.2.2
      have hsepTl : ∀ n0 b0 rest, tl = (n0, b0) :: rest → b0.toNat ≠ val.toNat ∨ cnt = 255 := by
        intro n0 b0 rest htlEq
        subst htlEq
        rcases hcan.2.1 with hne | h255
        · exact Or.inl (fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
        · exact Or.inr h255
      have hrec := (ih htlRb val.toNat cnt (totalOut + cnt) hsum).mpr
        ⟨hcanTl, by unfold expandedLen at hsumAll; omega, hsepTl⟩
      exact ⟨⟨⟨hcB.1, hsum⟩, hsep⟩, hrec⟩

private theorem validTail_init_iff (runs : List (Nat × UInt8)) (hrb : ∀ r ∈ runs, r.1 < 256) :
    validTail 256 0 0 runs = true ↔ canonicalRuns255 runs ∧ expandedLen runs ≤ 511 := by
  rw [validTail_iff runs hrb 256 0 0 (by decide)]
  constructor
  · rintro ⟨hcan, hsum, _⟩; exact ⟨hcan, by omega⟩
  · rintro ⟨hcan, hsum⟩
    refine ⟨hcan, by omega, fun _ b0 _ _ => Or.inl (by have := b0.toNat_lt; omega)⟩

/-! ## 2. Exact Characterization of `extRelateHolds rleRelateSpec` & `RoundTripSound` -/

private def v3ValToRunsAux : List ExtVal → Option (List (Nat × UInt8))
  | [] => some []
  | .structVal "RleRun" [("run_len", .u8 n), ("value", .u8 v)] :: rest =>
    if n < 256 && v < 256 then
      (v3ValToRunsAux rest).map ((n, UInt8.ofNat v) :: ·)
    else none
  | _ => none

private def v3ValToRuns? : ExtVal → Option (List (Nat × UInt8))
  | .arr xs => v3ValToRunsAux xs
  | _ => none

private theorem v3ValToRunsAux_runs (runs : List (Nat × UInt8))
    (h : ∀ r ∈ runs, r.1 < 256) :
    v3ValToRunsAux (runs.map rleRunVal) = some runs := by
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    have hn : n < 256 := h (n, b) (by simp)
    have hb : b.toNat < 256 := b.toNat_lt
    have htl := ih (fun r hr => h r (by simp [hr]))
    simp only [List.map_cons, rleRunVal, v3ValToRunsAux, hn, hb, decide_true, Bool.and_self,
               ↓reduceIte, htl, Option.map_some]
    congr 1; congr 1; congr 1
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

private theorem v3ValToRunsAux_sound (xs : List ExtVal) (runs : List (Nat × UInt8))
    (h : v3ValToRunsAux xs = some runs) :
    xs = runs.map rleRunVal ∧ ∀ r ∈ runs, r.1 < 256 := by
  induction xs generalizing runs with
  | nil =>
    simp only [v3ValToRunsAux, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hr => by cases hr⟩
  | cons x rest ih =>
    unfold v3ValToRunsAux at h
    split at h
    · rename_i heq; cases heq
    · rename_i n v rest' heq
      have hx := (List.cons.inj heq).1
      have hr := (List.cons.inj heq).2
      subst hx; subst hr
      by_cases hlt : (decide (n < 256) && decide (v < 256)) = true
      · simp only [hlt, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        cases hrec : v3ValToRunsAux rest with
        | none => rw [hrec] at h; cases h
        | some tl =>
          rw [hrec, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hxs, htl⟩ := ih tl hrec
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, rleRunVal, hxs]
            congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
            simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt.2]
          · intro r hr
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hmem
            · exact hlt.1
            · exact htl r hmem
      · have hltF : (decide (n < 256) && decide (v < 256)) = false := Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · cases h

private theorem hasType_rleRun_iff (v : ExtVal) :
    ExtVal.hasTypeBool rleRelateSpec.structs [] 31 v (.named "RleRun") = true ↔
      ∃ n b, n < 256 ∧ v = rleRunVal (n, b) := by
  constructor
  · intro ht
    cases v with
    | structVal nm fs =>
      unfold ExtVal.hasTypeBool at ht
      have hfind : rleRelateSpec.structs.find? (fun s => s.name == "RleRun") =
          some { name := "RleRun", isLinear := false, fields := [("run_len", .u8), ("value", .u8)] } := rfl
      rw [hfind] at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨rfl, haz⟩ := ht
      match fs with
      | [(k1, v1), (k2, v2)] =>
        simp only [allZip2, Bool.and_eq_true, beq_iff_eq, and_true] at haz
        obtain ⟨⟨hk1, hv1⟩, ⟨hk2, hv2⟩⟩ := haz
        subst hk1; subst hk2
        cases v1 <;> try (simp [ExtVal.hasTypeBool] at hv1)
        cases v2 <;> try (simp [ExtVal.hasTypeBool] at hv2)
        rename_i n w
        refine ⟨n, UInt8.ofNat w, hv1, ?_⟩
        unfold rleRunVal
        have hw : (UInt8.ofNat w).toNat = w := by simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hv2]
        rw [hw]
      | [] | [_] | _ :: _ :: _ :: _ => simp [allZip2] at haz
    | _ => simp [ExtVal.hasTypeBool] at ht
  · rintro ⟨n, b, hn, rfl⟩
    have hb : b.toNat < 256 := b.toNat_lt
    unfold rleRunVal ExtVal.hasTypeBool
    have hfind : rleRelateSpec.structs.find? (fun s => s.name == "RleRun") =
        some { name := "RleRun", isLinear := false, fields := [("run_len", .u8), ("value", .u8)] } := rfl
    rw [hfind]
    simp [allZip2, ExtVal.hasTypeBool, hn, hb]

private theorem hasType_rleRuns_iff (b : ExtVal) :
    ExtVal.hasType rleRelateSpec.structs [] b (.array (.named "RleRun") 0 511) ↔
      ∃ runs : List (Nat × UInt8),
        b = runsToV3Val runs ∧ runs.length ≤ 511 ∧ ∀ r ∈ runs, r.1 < 256 := by
  constructor
  · intro ht
    unfold ExtVal.hasType EXT_TYPE_FUEL at ht
    cases b with
    | arr xs =>
      unfold ExtVal.hasTypeBool at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
      obtain ⟨⟨_, hle⟩, hall⟩ := ht
      have hconv : ∀ ys : List ExtVal,
          (∀ y ∈ ys, ExtVal.hasTypeBool rleRelateSpec.structs [] 31 y (.named "RleRun") = true) →
          ∃ runs : List (Nat × UInt8), ys = runs.map rleRunVal ∧ ∀ r ∈ runs, r.1 < 256 := by
        intro ys hys
        induction ys with
        | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons y rest ih =>
          obtain ⟨n, byte, hn, rfl⟩ := (hasType_rleRun_iff y).mp (hys y (by simp))
          obtain ⟨tl, htl, htlb⟩ := ih (fun z hz => hys z (by simp [hz]))
          refine ⟨(n, byte) :: tl, by simp [htl], ?_⟩
          intro r hr; simp only [List.mem_cons] at hr
          rcases hr with rfl | hm
          · exact hn
          · exact htlb r hm
      obtain ⟨runs, hxs, hrb⟩ := hconv xs hall
      refine ⟨runs, by simp [runsToV3Val, hxs], ?_, hrb⟩
      rw [hxs, List.length_map] at hle; exact hle
    | _ => simp [ExtVal.hasTypeBool] at ht
  · rintro ⟨runs, rfl, hle, hrb⟩
    unfold ExtVal.hasType EXT_TYPE_FUEL runsToV3Val ExtVal.hasTypeBool
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true,
               List.mem_map, Nat.zero_le, true_and]
    refine ⟨hle, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hasType_rleRun_iff _).mpr ⟨r.1, r.2, hrb r hr, rfl⟩

private theorem hasType_rleBytes_iff (a : ExtVal) :
    ExtVal.hasType rleRelateSpec.structs [] a (.bytes 0 511) ↔
      ∃ bs : List UInt8, a = .bytes bs ∧ bs.length ≤ 511 := by
  constructor
  · intro ht
    unfold ExtVal.hasType EXT_TYPE_FUEL at ht
    cases a with
    | bytes bs =>
      unfold ExtVal.hasTypeBool at ht
      simp only [decide_eq_true_eq] at ht
      exact ⟨bs, rfl, ht.2⟩
    | _ => simp [ExtVal.hasTypeBool] at ht
  · rintro ⟨bs, rfl, hle⟩
    unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
    simp [hle]

private theorem coerce_runsToV3Val (runs : List (Nat × UInt8)) :
    coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511) =
      runsToV3Val runs := by
  unfold runsToV3Val EXT_TYPE_FUEL coerceExtValToType
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  rfl

private def allRange (cur : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, P => P cur && allRange (cur + 1) m P

private theorem allRange_eq_true_iff (cur m : Nat) (P : Nat → Bool) :
    allRange cur m P = true ↔ ∀ j, cur ≤ j → j < cur + m → P j = true := by
  induction m generalizing cur with
  | zero =>
    simp only [allRange, true_iff]
    intro j h1 h2; omega
  | succ m' ih =>
    simp only [allRange, Bool.and_eq_true, ih (cur + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ j h1 h2
      by_cases hj : j = cur
      · subst hj; exact h0
      · exact hrest j (by omega) (by omega)
    · intro hall
      exact ⟨hall cur (Nat.le_refl cur) (by omega), fun j h1 h2 => hall j (by omega) (by omega)⟩

private theorem eval_forallRange_bool (fuel : Nat) (env : ExtEnv)
    (varName : String) (lo hi body : ExtExpr) (cur m : Nat) (P : Nat → Bool)
    (hlo : extValToNat? (evalExtExpr fuel env lo) = some cur)
    (hhi : extValToNat? (evalExtExpr fuel env hi) = some (cur + m))
    (hbody : ∀ j, cur ≤ j → j < cur + m →
      evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body = .bool (P j)) :
    evalExtExpr (fuel + 1) env (.forallRange varName lo hi body) =
      .bool (allRange cur m P) := by
  unfold evalExtExpr
  rw [hlo, hhi]; dsimp only
  have hsub : cur + m - cur = m := by omega
  rw [hsub]
  clear hlo hhi hsub lo hi
  induction m generalizing cur with
  | zero => rfl
  | succ k ih =>
    conv => lhs; whnf
    dsimp only
    rw [hbody cur (Nat.le_refl cur) (by omega)]
    cases hP : P cur with
    | false =>
      simp only [allRange, hP, Bool.false_and]
    | true =>
      simp only [allRange, hP, Bool.true_and]
      exact ih (cur + 1) (fun j h1 h2 => hbody j (by omega) (by omega))

private def natSum (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | cur, m + 1 => f cur + natSum f (cur + 1) m

private theorem natSum_take_runs (runs : List (Nat × UInt8)) :
    ∀ (cur m : Nat), cur + m ≤ runs.length →
      natSum (fun j => (runs.getD j (0, 0)).1) cur m = expandedLen ((runs.drop cur).take m) := by
  intro cur m
  induction m generalizing cur with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hlt : cur < runs.length := by omega
    have hdrop : runs.drop cur = (runs[cur]'hlt) :: runs.drop (cur + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    rw [hdrop, List.take_succ_cons]
    unfold natSum expandedLen
    have hgetD : (runs.getD cur (0, 0)).1 = (runs[cur]'hlt).1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgetD, ih (cur + 1) (by omega)]

private theorem eval_sumRange_u8 (fuel : Nat) (env : ExtEnv)
    (varName : String) (lo hi body : ExtExpr) (k : Nat) (f : Nat → Nat)
    (hlo : extValToNat? (evalExtExpr fuel env lo) = some 0)
    (hhi : extValToNat? (evalExtExpr fuel env hi) = some k)
    (hf256 : ∀ j, j < k → f j < 256)
    (hsumLt : natSum f 0 k < 2 ^ 64)
    (hbody : ∀ j, j < k →
      evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body = .u8 (f j)) :
    evalExtExpr (fuel + 1) env (.sumRange varName lo hi body) =
      .u64 (BitVec.ofNat 64 (natSum f 0 k)) := by
  unfold evalExtExpr
  rw [hlo, hhi]; dsimp only
  rw [Nat.sub_zero]
  clear hlo hhi lo hi
  cases k with
  | zero => rfl
  | succ m =>
    conv => lhs; whnf
    dsimp only
    rw [hbody 0 (by omega)]
    have hf0 : f 0 < 256 := hf256 0 (by omega)
    simp only [hf0, ↓reduceIte]
    unfold natSum at hsumLt ⊢
    have hbd : ∀ j, 1 ≤ j → j < 1 + m →
        evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body = .u8 (f j) :=
      fun j _ hj => hbody j (by omega)
    have hf' : ∀ j, 1 ≤ j → j < 1 + m → f j < 256 :=
      fun j _ hj => hf256 j (by omega)
    clear hbody hf256
    have h01 : (0 : Nat) + 1 = 1 := rfl
    rw [h01] at hsumLt ⊢
    clear h01
    generalize (1 : Nat) = cur at hbd hf' hsumLt ⊢
    generalize f 0 = acc at hsumLt ⊢
    revert hbd hf' hsumLt
    induction m generalizing cur acc with
    | zero =>
      intro _ _ _
      simp only [natSum, Nat.add_zero]
      rfl
    | succ m' ih =>
      intro hbd hf' hsumLt
      conv => lhs; whnf
      dsimp only
      rw [hbd cur (Nat.le_refl cur) (by omega)]
      have hfc : f cur < 256 := hf' cur (Nat.le_refl cur) (by omega)
      simp only [hfc, ↓reduceIte]
      have hadd : extEvalArithBit .add (.u64 (BitVec.ofNat 64 acc)) (.u64 (BitVec.ofNat 64 (f cur))) =
          .u64 (BitVec.ofNat 64 (acc + f cur)) := by
        simp only [extEvalArithBit, evalArith]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold natSum at hsumLt
        omega
      rw [hadd]
      unfold natSum at hsumLt ⊢
      have heq : acc + (f cur + natSum f (cur + 1) m') = (acc + f cur) + natSum f (cur + 1) m' := by omega
      rw [heq]
      exact ih (cur + 1) (acc + f cur)
        (fun j h1 h2 => hbd j (by omega) (by omega))
        (fun j h1 h2 => hf' j (by omega) (by omega))
        (by omega)

private theorem eval_rle_field_run_len (fuel : Nat) (env : ExtEnv)
    (varName : String) (hne : varName ≠ "runs") (runs : List (Nat × UInt8))
    (hbind : env.lookup "runs" = some (runsToV3Val runs))
    (j : Nat) (hj : j < runs.length) (h2 : runs.length < 2 ^ 64) :
    evalExtExpr (fuel + 3) (env.bind varName (.u64 (BitVec.ofNat 64 j)))
      (.field (.index (.var "runs") (.var varName)) "run_len") =
      .u8 (runs[j]'hj).1 := by
  have hvar : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup varName =
      some (.u64 (BitVec.ofNat 64 j)) := by simp [ExtEnv.bind, ExtEnv.lookup, lookupStr]
  have hruns : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup "runs" =
      some (runsToV3Val runs) := by
    have hb : (varName == "runs") = false := beq_false_of_ne hne
    simpa [ExtEnv.bind, ExtEnv.lookup, lookupStr, List.find?_cons, hb] using hbind
  have hjN : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hget : (runs.map rleRunVal)[j]? = some (rleRunVal (runs[j]'hj)) := by
    rw [List.getElem?_eq_getElem (by simp [hj])]; simp
  change evalExtExpr ((fuel + 2) + 1) _ _ = _
  unfold evalExtExpr
  change (match evalExtExpr ((fuel + 1) + 1) _ _ with | .structVal _ fs => (lookupStr fs "run_len").getD .err | _ => .err) = _
  unfold evalExtExpr
  have heRuns : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var "runs") =
      runsToV3Val runs := by unfold evalExtExpr; rw [hruns]
  have heVar : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var varName) =
      .u64 (BitVec.ofNat 64 j) := by unfold evalExtExpr; rw [hvar]
  rw [heRuns, heVar]
  simp only [runsToV3Val, extValToNat?, hjN, hget, rleRunVal, lookupStr, List.find?_cons,
             beq_self_eq_true, Option.map_some, Option.getD_some]

private theorem eval_rle_field_value (fuel : Nat) (env : ExtEnv)
    (varName : String) (hne : varName ≠ "runs") (runs : List (Nat × UInt8))
    (hbind : env.lookup "runs" = some (runsToV3Val runs))
    (j : Nat) (hj : j < runs.length) (h2 : runs.length < 2 ^ 64) :
    evalExtExpr (fuel + 3) (env.bind varName (.u64 (BitVec.ofNat 64 j)))
      (.field (.index (.var "runs") (.var varName)) "value") =
      .u8 (runs[j]'hj).2.toNat := by
  have hvar : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup varName =
      some (.u64 (BitVec.ofNat 64 j)) := by simp [ExtEnv.bind, ExtEnv.lookup, lookupStr]
  have hruns : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup "runs" =
      some (runsToV3Val runs) := by
    have hb : (varName == "runs") = false := beq_false_of_ne hne
    simpa [ExtEnv.bind, ExtEnv.lookup, lookupStr, List.find?_cons, hb] using hbind
  have hjN : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hget : (runs.map rleRunVal)[j]? = some (rleRunVal (runs[j]'hj)) := by
    rw [List.getElem?_eq_getElem (by simp [hj])]; simp
  change evalExtExpr ((fuel + 2) + 1) _ _ = _
  unfold evalExtExpr
  change (match evalExtExpr ((fuel + 1) + 1) _ _ with | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
  unfold evalExtExpr
  have heRuns : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var "runs") =
      runsToV3Val runs := by unfold evalExtExpr; rw [hruns]
  have heVar : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var varName) =
      .u64 (BitVec.ofNat 64 j) := by unfold evalExtExpr; rw [hvar]
  rw [heRuns, heVar]
  simp only [runsToV3Val, extValToNat?, hjN, hget, rleRunVal, lookupStr, List.find?_cons]
  rfl

private theorem eval_expanded_len_call (fuel : Nat) (env : ExtEnv)
    (runs : List (Nat × UInt8)) (argE : ExtExpr)
    (hdefs : env.defs = rleRelateSpec.defs)
    (hstructs : env.structs = rleRelateSpec.structs)
    (henums : env.enums = [])
    (harg : evalExtExpr (fuel + 5) env argE = runsToV3Val runs)
    (hrlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256) :
    evalExtExpr (fuel + 6) env (.call "expanded_len" [argE]) =
      .u64 (BitVec.ofNat 64 (expandedLen runs)) := by
  rcases env with ⟨elocs, evs, eovs, eds, ess, ees, ete, ecr, erf, eri, ehk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  let env : ExtEnv := { locals := elocs, vars := evs, oldVars := eovs, defs := rleRelateSpec.defs,
                        structs := rleRelateSpec.structs, enums := [], traceEffects := ete,
                        crnRules := ecr, relateFwd := erf, relateInv := eri, hooks := ehk }
  change evalExtExpr ((fuel + 5) + 1) env (.call "expanded_len" [argE]) = _
  have hfind : rleRelateSpec.defs.find? (fun d => d.name == "expanded_len") =
      some { name := "expanded_len",
              params := [("runs", .array (.named "RleRun") 0 511)],
              retTy := .u64,
              body := .sumRange "i" (.u64Lit 0#64) (.len (.var "runs"))
                        (.field (.index (.var "runs") (.var "i")) "run_len") } := rfl
  have hres :
      evalExtExpr (fuel + 5) { env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511))] }
        (.sumRange "i" (.u64Lit 0#64) (.len (.var "runs")) (.field (.index (.var "runs") (.var "i")) "run_len")) =
      .u64 (BitVec.ofNat 64 (expandedLen runs)) := by
    rw [coerce_runsToV3Val]
    let env' := { env with locals := [("runs", runsToV3Val runs)] }
    have hbind : env'.lookup "runs" = some (runsToV3Val runs) := by
      simp [env', ExtEnv.lookup, lookupStr]
    have hlo : extValToNat? (evalExtExpr (fuel + 4) env' (.u64Lit 0#64)) = some 0 := rfl
    have hhi : extValToNat? (evalExtExpr (fuel + 4) env' (.len (.var "runs"))) = some runs.length := by
      change extValToNat? (evalExtExpr ((fuel + 3) + 1) env' (.len (.var "runs"))) = _
      unfold evalExtExpr
      have hv : evalExtExpr (fuel + 3) env' (.var "runs") = runsToV3Val runs := by
        unfold evalExtExpr; rw [hbind]
      rw [hv]
      simp only [runsToV3Val, List.length_map, extValToNat?, BitVec.toNat_ofNat]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have hsumEq : natSum (fun j => (runs.getD j (0, 0)).1) 0 runs.length = expandedLen runs := by
      rw [natSum_take_runs runs 0 runs.length (by omega)]
      simp
    have hsumLt : natSum (fun j => (runs.getD j (0, 0)).1) 0 runs.length < 2 ^ 64 := by
      rw [hsumEq]
      have hle := expandedLen_le_of_lt256 runs hrb
      omega
    have hf256 : ∀ j, j < runs.length → (runs.getD j (0, 0)).1 < 256 := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact hrb (runs[j]'hj) (List.getElem_mem hj)
    have hbody : ∀ j, j < runs.length →
        evalExtExpr (fuel + 4) (env'.bind "i" (.u64 (BitVec.ofNat 64 j)))
          (.field (.index (.var "runs") (.var "i")) "run_len") = .u8 (runs.getD j (0, 0)).1 := by
      intro j hj
      have h1 := eval_rle_field_run_len (fuel + 1) env' "i" (by decide) runs hbind j hj (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact h1
    have hs := eval_sumRange_u8 (fuel + 4) env' "i" (.u64Lit 0#64) (.len (.var "runs"))
      (.field (.index (.var "runs") (.var "i")) "run_len") runs.length
      (fun j => (runs.getD j (0, 0)).1) hlo hhi hf256 hsumLt hbody
    rw [hsumEq] at hs
    exact hs
  conv => lhs; whnf
  conv => lhs; arg 2; whnf
  dsimp only
  rw [harg]
  dsimp only [runsToV3Val]
  conv => lhs; arg 2; whnf
  dsimp only
  dsimp only [env]
  rw [hfind]
  simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte,
             List.zipWith_cons_cons, List.zipWith_nil_left]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (fuel + 5) { env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511))] } _) .u64 = _
  rw [hres]
  rfl

private theorem eval_run_offset_call (fuel : Nat) (env : ExtEnv)
    (runs : List (Nat × UInt8)) (runsE idxE : ExtExpr) (idx : Nat)
    (hdefs : env.defs = rleRelateSpec.defs)
    (hstructs : env.structs = rleRelateSpec.structs)
    (henums : env.enums = [])
    (hrunsE : evalExtExpr (fuel + 5) env runsE = runsToV3Val runs)
    (hidxE : evalExtExpr (fuel + 5) env idxE = .u64 (BitVec.ofNat 64 idx))
    (hrlen : runs.length ≤ 511) (hidx : idx ≤ runs.length) (hrb : ∀ r ∈ runs, r.1 < 256) :
    evalExtExpr (fuel + 6) env (.call "run_offset" [runsE, idxE]) =
      .u64 (BitVec.ofNat 64 (expandedLen (runs.take idx))) := by
  rcases env with ⟨elocs, evs, eovs, eds, ess, ees, ete, ecr, erf, eri, ehk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  let env : ExtEnv := { locals := elocs, vars := evs, oldVars := eovs, defs := rleRelateSpec.defs,
                        structs := rleRelateSpec.structs, enums := [], traceEffects := ete,
                        crnRules := ecr, relateFwd := erf, relateInv := eri, hooks := ehk }
  change evalExtExpr ((fuel + 5) + 1) env (.call "run_offset" [runsE, idxE]) = _
  have hfind : rleRelateSpec.defs.find? (fun d => d.name == "run_offset") =
      some { name := "run_offset",
              params := [("runs", .array (.named "RleRun") 0 511), ("idx", .u64)],
              retTy := .u64,
              body := .sumRange "j" (.u64Lit 0#64) (.var "idx")
                        (.field (.index (.var "runs") (.var "j")) "run_len") } := rfl
  have hres :
      evalExtExpr (fuel + 5)
        { env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511)),
                               ("idx", .u64 (BitVec.ofNat 64 idx))] }
        (.sumRange "j" (.u64Lit 0#64) (.var "idx") (.field (.index (.var "runs") (.var "j")) "run_len")) =
      .u64 (BitVec.ofNat 64 (expandedLen (runs.take idx))) := by
    rw [coerce_runsToV3Val]
    let env' := { env with locals := [("runs", runsToV3Val runs), ("idx", .u64 (BitVec.ofNat 64 idx))] }
    have hbind : env'.lookup "runs" = some (runsToV3Val runs) := by
      simp [env', ExtEnv.lookup, lookupStr]
    have hidxB : env'.lookup "idx" = some (.u64 (BitVec.ofNat 64 idx)) := by
      simp [env', ExtEnv.lookup, lookupStr]
    have hlo : extValToNat? (evalExtExpr (fuel + 4) env' (.u64Lit 0#64)) = some 0 := rfl
    have hhi : extValToNat? (evalExtExpr (fuel + 4) env' (.var "idx")) = some idx := by
      change extValToNat? (evalExtExpr ((fuel + 3) + 1) env' (.var "idx")) = _
      unfold evalExtExpr; rw [hidxB]
      simp only [extValToNat?, BitVec.toNat_ofNat]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have hsumEq : natSum (fun j => (runs.getD j (0, 0)).1) 0 idx = expandedLen (runs.take idx) := by
      rw [natSum_take_runs runs 0 idx (by omega)]; simp
    have hsumLt : natSum (fun j => (runs.getD j (0, 0)).1) 0 idx < 2 ^ 64 := by
      rw [hsumEq]
      have hrbTake : ∀ r ∈ runs.take idx, r.1 < 256 := fun r hr => hrb r (List.mem_of_mem_take hr)
      have hle := expandedLen_le_of_lt256 (runs.take idx) hrbTake
      have hlenTake : (runs.take idx).length ≤ 511 := by simp; omega
      omega
    have hf256 : ∀ j, j < idx → (runs.getD j (0, 0)).1 < 256 := by
      intro j hj
      have hjr : j < runs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
      exact hrb (runs[j]'hjr) (List.getElem_mem hjr)
    have hbody : ∀ j, j < idx →
        evalExtExpr (fuel + 4) (env'.bind "j" (.u64 (BitVec.ofNat 64 j)))
          (.field (.index (.var "runs") (.var "j")) "run_len") = .u8 (runs.getD j (0, 0)).1 := by
      intro j hj
      have hjr : j < runs.length := by omega
      have h1 := eval_rle_field_run_len (fuel + 1) env' "j" (by decide) runs hbind j hjr (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
      exact h1
    have hs := eval_sumRange_u8 (fuel + 4) env' "j" (.u64Lit 0#64) (.var "idx")
      (.field (.index (.var "runs") (.var "j")) "run_len") idx
      (fun j => (runs.getD j (0, 0)).1) hlo hhi hf256 hsumLt hbody
    rw [hsumEq] at hs
    exact hs
  conv => lhs; whnf
  conv => lhs; arg 2; whnf
  dsimp only
  rw [hrunsE]
  dsimp only [runsToV3Val]
  conv => lhs; arg 2; arg 2; whnf
  dsimp only
  rw [hidxE]
  dsimp only
  conv => lhs; arg 2; whnf
  dsimp only
  dsimp only [env]
  rw [hfind]
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte,
             List.zipWith_cons_cons, List.zipWith_nil_left]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (fuel + 5) { env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511)),
                                                   ("idx", .u64 (BitVec.ofNat 64 idx))] } _) .u64 = _
  rw [hres]
  rfl

private theorem eval_canonical_runs_call (fuel : Nat) (env : ExtEnv)
    (runs : List (Nat × UInt8)) (argE : ExtExpr)
    (hdefs : env.defs = rleRelateSpec.defs)
    (hstructs : env.structs = rleRelateSpec.structs)
    (henums : env.enums = [])
    (harg : evalExtExpr (fuel + 10) env argE = runsToV3Val runs)
    (hrlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256) :
    evalExtExpr (fuel + 11) env (.call "canonical_runs" [argE]) =
      .bool (canonicalRuns255Bool runs) := by
  rcases env with ⟨elocs, evs, eovs, eds, ess, ees, ete, ecr, erf, eri, ehk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  let env : ExtEnv := { locals := elocs, vars := evs, oldVars := eovs, defs := rleRelateSpec.defs,
                        structs := rleRelateSpec.structs, enums := [], traceEffects := ete,
                        crnRules := ecr, relateFwd := erf, relateInv := eri, hooks := ehk }
  change evalExtExpr ((fuel + 10) + 1) env (.call "canonical_runs" [argE]) = _
  have hfind : rleRelateSpec.defs.find? (fun d => d.name == "canonical_runs") =
      some { name := "canonical_runs",
              params := [("runs", .array (.named "RleRun") 0 511)],
              retTy := .bool,
              body := .binOp .and
                (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
                  (.binOp .and
                    (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64))
                    (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))
                (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
                  (.binOp .implies
                    (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs")))
                    (.binOp .or
                      (.binOp .ne
                        (.field (.index (.var "runs") (.var "i")) "value")
                        (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
                      (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))) } := rfl
  let env' := { env with locals := [("runs", runsToV3Val runs)] }
  have hbind : env'.lookup "runs" = some (runsToV3Val runs) := by
    simp [env', ExtEnv.lookup, lookupStr]
  have hhi : ∀ f', extValToNat? (evalExtExpr (f' + 2) env' (.len (.var "runs"))) = some runs.length := by
    intro f'
    change extValToNat? (evalExtExpr ((f' + 1) + 1) env' (.len (.var "runs"))) = _
    unfold evalExtExpr
    have hv : evalExtExpr (f' + 1) env' (.var "runs") = runsToV3Val runs := by
      unfold evalExtExpr; rw [hbind]
    rw [hv]; simp only [runsToV3Val, List.length_map, extValToNat?, BitVec.toNat_ofNat]
    congr 1; exact Nat.mod_eq_of_lt (by omega)
  -- First forallRange: 1 <= run_len <= 255
  let P1 : Nat → Bool := fun j => decide (1 ≤ (runs.getD j (0, 0)).1 ∧ (runs.getD j (0, 0)).1 ≤ 255)
  have hloop1 :
      evalExtExpr (fuel + 9) env'
        (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
          (.binOp .and
            (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64))
            (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)))) =
      .bool (allRange 0 runs.length P1) := by
    apply eval_forallRange_bool (fuel + 8) env' "i" _ _ _ 0 runs.length P1 rfl
      (by simpa [Nat.zero_add] using hhi (fuel + 6))
    intro j _ hj
    have hjr : j < runs.length := by omega
    have hfld := eval_rle_field_run_len (fuel + 3) env' "i" (by decide) runs hbind j hjr (by omega)
    have hlt256 : (runs[j]'hjr).1 < 256 := hrb (runs[j]'hjr) (List.getElem_mem hjr)
    have hgetD : (runs.getD j (0, 0)).1 = (runs[j]'hjr).1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
    change evalExtExpr ((fuel + 7) + 1) _ (.binOp .and _ _) = _
    unfold evalExtExpr
    have hge : evalExtExpr (fuel + 7) (env'.bind "i" (.u64 (BitVec.ofNat 64 j)))
        (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64)) =
        .bool (decide (1 ≤ (runs[j]'hjr).1)) := by
      change evalExtExpr ((fuel + 6) + 1) _ _ = _
      unfold evalExtExpr; rw [hfld]
      have h1 : evalExtExpr (fuel + 6) (env'.bind "i" (.u64 (BitVec.ofNat 64 j))) (.u64Lit 1#64) = .u64 1#64 := rfl
      rw [h1]; unfold extValOrd; dsimp only; simp only [hlt256, ↓reduceIte, BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
      apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
    have hle2 : evalExtExpr (fuel + 7) (env'.bind "i" (.u64 (BitVec.ofNat 64 j)))
        (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)) =
        .bool (decide ((runs[j]'hjr).1 ≤ 255)) := by
      change evalExtExpr ((fuel + 6) + 1) _ _ = _
      unfold evalExtExpr; rw [hfld]
      have h255 : evalExtExpr (fuel + 6) (env'.bind "i" (.u64 (BitVec.ofNat 64 j))) (.u64Lit 255#64) = .u64 255#64 := rfl
      rw [h255]; unfold extValOrd; dsimp only; simp only [hlt256, ↓reduceIte, BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
      apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
    rw [hge, hle2]; simp only [P1, hgetD]
    by_cases h1 : 1 ≤ (runs[j]'hjr).1 <;> by_cases h2 : (runs[j]'hjr).1 ≤ 255 <;> simp [h1, h2]
  -- Second forallRange: adjacency
  let P2 : Nat → Bool := fun j =>
    decide (j + 1 < runs.length →
      (runs.getD j (0, 0)).2 ≠ (runs.getD (j + 1) (0, 0)).2 ∨ (runs.getD j (0, 0)).1 = 255)
  have hloop2 :
      evalExtExpr (fuel + 9) env'
        (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
          (.binOp .implies
            (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs")))
            (.binOp .or
              (.binOp .ne
                (.field (.index (.var "runs") (.var "i")) "value")
                (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
              (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))) =
      .bool (allRange 0 runs.length P2) := by
    apply eval_forallRange_bool (fuel + 8) env' "i" _ _ _ 0 runs.length P2 rfl
      (by simpa [Nat.zero_add] using hhi (fuel + 6))
    intro j _ hj
    have hjr : j < runs.length := by omega
    let envJ := env'.bind "i" (.u64 (BitVec.ofNat 64 j))
    have hvarJ : envJ.lookup "i" = some (.u64 (BitVec.ofNat 64 j)) := by simp [envJ, ExtEnv.bind, ExtEnv.lookup, lookupStr]
    have hrunsJ : envJ.lookup "runs" = some (runsToV3Val runs) := by
      simpa [envJ, ExtEnv.bind, ExtEnv.lookup, lookupStr, List.find?_cons] using hbind
    have hj1Add : ∀ f', evalExtExpr (f' + 2) envJ (.binOp .add (.var "i") (.u64Lit 1#64)) =
        .u64 (BitVec.ofNat 64 (j + 1)) := by
      intro f'
      change evalExtExpr ((f' + 1) + 1) envJ _ = _
      unfold evalExtExpr
      have hv : evalExtExpr (f' + 1) envJ (.var "i") = .u64 (BitVec.ofNat 64 j) := by unfold evalExtExpr; rw [hvarJ]
      have h1 : evalExtExpr (f' + 1) envJ (.u64Lit 1#64) = .u64 1#64 := rfl
      rw [hv, h1]; simp only [extEvalArithBit, evalArith]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlenJ : ∀ f', evalExtExpr (f' + 2) envJ (.len (.var "runs")) = .u64 (BitVec.ofNat 64 runs.length) := by
      intro f'
      change evalExtExpr ((f' + 1) + 1) envJ _ = _
      unfold evalExtExpr
      have hv : evalExtExpr (f' + 1) envJ (.var "runs") = runsToV3Val runs := by unfold evalExtExpr; rw [hrunsJ]
      rw [hv]; simp [runsToV3Val]
    have hltGuard : evalExtExpr (fuel + 7) envJ (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs"))) =
        .bool (decide (j + 1 < runs.length)) := by
      change evalExtExpr ((fuel + 6) + 1) envJ _ = _
      unfold evalExtExpr
      rw [hj1Add (fuel + 4), hlenJ (fuel + 4)]
      unfold extValOrd; dsimp only; simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
    change evalExtExpr ((fuel + 7) + 1) envJ (.binOp .implies _ _) = _
    unfold evalExtExpr
    rw [hltGuard]
    by_cases hnext : j + 1 < runs.length
    · simp only [hnext, decide_true]
      have hvalJ := eval_rle_field_value (fuel + 2) env' "i" (by decide) runs hbind j hjr (by omega)
      have hlenJ_f := eval_rle_field_run_len (fuel + 2) env' "i" (by decide) runs hbind j hjr (by omega)
      have hvalJ1 : evalExtExpr (fuel + 5) envJ
          (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value") =
          .u8 (runs[j + 1]'hnext).2.toNat := by
        change evalExtExpr ((fuel + 4) + 1) envJ _ = _
        unfold evalExtExpr
        change (match evalExtExpr ((fuel + 3) + 1) envJ _ with | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
        unfold evalExtExpr
        have hv : evalExtExpr (fuel + 3) envJ (.var "runs") = runsToV3Val runs := by unfold evalExtExpr; rw [hrunsJ]
        rw [hv, hj1Add (fuel + 1)]
        have hj1N : (BitVec.ofNat 64 (j + 1)).toNat = j + 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hget : (runs.map rleRunVal)[j + 1]? = some (rleRunVal (runs[j + 1]'hnext)) := by
          rw [List.getElem?_eq_getElem (by simp [hnext])]; simp
        simp only [runsToV3Val, extValToNat?, hj1N, hget, rleRunVal, lookupStr, List.find?_cons]; rfl
      have hneEval : evalExtExpr (fuel + 6) envJ
          (.binOp .ne (.field (.index (.var "runs") (.var "i")) "value")
                      (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value")) =
          .bool (decide ((runs[j]'hjr).2 ≠ (runs[j + 1]'hnext).2)) := by
        change evalExtExpr ((fuel + 5) + 1) envJ _ = _
        unfold evalExtExpr; rw [hvalJ, hvalJ1]
        have hb0 : (runs[j]'hjr).2.toNat < 256 := (runs[j]'hjr).2.toNat_lt
        have hb1 : (runs[j + 1]'hnext).2.toNat < 256 := (runs[j + 1]'hnext).2.toNat_lt
        unfold extValEqAux; simp only [hb0, hb1, decide_true, Bool.and_self, ↓reduceIte]
        apply congrArg ExtVal.bool
        by_cases heq : (runs[j]'hjr).2 = (runs[j + 1]'hnext).2
        · simp [heq]
        · have hneN : (runs[j]'hjr).2.toNat ≠ (runs[j + 1]'hnext).2.toNat := by
            intro h; apply heq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
          simp [heq, beq_false_of_ne hneN]
      have heq255 : evalExtExpr (fuel + 6) envJ
          (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)) =
          .bool (decide ((runs[j]'hjr).1 = 255)) := by
        change evalExtExpr ((fuel + 5) + 1) envJ _ = _
        unfold evalExtExpr; rw [hlenJ_f]
        have h255 : evalExtExpr (fuel + 5) envJ (.u64Lit 255#64) = .u64 255#64 := rfl
        have hlt256 : (runs[j]'hjr).1 < 256 := hrb (runs[j]'hjr) (List.getElem_mem hjr)
        rw [h255]; unfold extValEqAux; simp only [hlt256, ↓reduceIte, BitVec.toNat_ofNat]
        apply congrArg ExtVal.bool; by_cases h : (runs[j]'hjr).1 = 255 <;> simp [h]
      have horEval : evalExtExpr (fuel + 7) envJ
          (.binOp .or
            (.binOp .ne (.field (.index (.var "runs") (.var "i")) "value")
                        (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
            (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))) =
          .bool (P2 j) := by
        change evalExtExpr ((fuel + 6) + 1) envJ (.binOp .or _ _) = _
        unfold evalExtExpr; rw [hneEval, heq255]
        have hg0 : (runs.getD j (0, 0)) = runs[j]'hjr := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
        have hg1 : (runs.getD (j + 1) (0, 0)) = runs[j + 1]'hnext := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext]
        simp only [P2, hg0, hg1, hnext, true_implies]
        by_cases h1 : (runs[j]'hjr).2 ≠ (runs[j + 1]'hnext).2 <;>
          by_cases h2 : (runs[j]'hjr).1 = 255 <;> simp [h1, h2]
      rw [horEval]
    · simp only [hnext, decide_false]
      simp [P2, hnext]
  have hbodyEval :
      evalExtExpr (fuel + 10) env'
        (.binOp .and
          (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
            (.binOp .and
              (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64))
              (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))
          (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
            (.binOp .implies
              (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs")))
              (.binOp .or
                (.binOp .ne
                  (.field (.index (.var "runs") (.var "i")) "value")
                  (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
                (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)))))) =
      .bool (canonicalRuns255Bool runs) := by
    change evalExtExpr ((fuel + 9) + 1) env' (.binOp .and _ _) = _
    unfold evalExtExpr
    rw [hloop1, hloop2]
    have hiff : (allRange 0 runs.length P1 = true ∧
                 allRange 0 runs.length P2 = true) ↔ canonicalRuns255 runs := by
      rw [allRange_eq_true_iff, allRange_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩
        apply canonicalRuns255_of_index
        · intro i hi
          have := h1 i (Nat.zero_le i) (by omega)
          simp only [P1, decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
          exact this
        · intro i hi
          have := h2 i (Nat.zero_le i) (by omega)
          simp only [P2, decide_eq_true_eq, List.getD_eq_getElem?_getD,
                     List.getElem?_eq_getElem (by omega : i < runs.length),
                     List.getElem?_eq_getElem hi, Option.getD_some] at this
          exact this hi
      · intro hc
        refine ⟨fun j _ hj => ?_, fun j _ hj => ?_⟩
        · have hjr : j < runs.length := by omega
          simp only [P1, decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
          exact canonicalRuns255_all_bounds runs hc j hjr
        · have hjr : j < runs.length := by omega
          simp only [P2, decide_eq_true_eq]
          intro hnext
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr,
                     List.getElem?_eq_getElem hnext, Option.getD_some]
          exact canonicalRuns255_adj runs hc j hnext
    rw [← canonicalRuns255Bool_iff] at hiff
    cases h1 : allRange 0 runs.length P1 <;> cases h2 : allRange 0 runs.length P2
    · have hcb : canonicalRuns255Bool runs = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := (hiff.mpr ht).1; rw [h1] at this; cases this)
      rw [hcb]
    · have hcb : canonicalRuns255Bool runs = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := (hiff.mpr ht).1; rw [h1] at this; cases this)
      rw [hcb]
    · have hcb : canonicalRuns255Bool runs = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := (hiff.mpr ht).2; rw [h2] at this; cases this)
      rw [hcb]
    · have hcb : canonicalRuns255Bool runs = true := hiff.mp ⟨h1, h2⟩
      rw [hcb]
  conv => lhs; whnf
  conv => lhs; arg 2; whnf
  dsimp only
  rw [harg]
  dsimp only [runsToV3Val]
  conv => lhs; arg 2; whnf
  dsimp only
  dsimp only [env]
  rw [hfind]
  simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte,
             List.zipWith_cons_cons, List.zipWith_nil_left]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (fuel + 10) { env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511))] } _) .bool = _
  rw [coerce_runsToV3Val]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (fuel + 10) env' _) .bool = _
  rw [hbodyEval]
  rfl

private theorem v3RelateHolds_rle_iff (a b : ExtVal) :
    extRelateHolds rleRelateSpec a b ↔
      ∃ (bs : List UInt8) (runs : List (Nat × UInt8)),
        a = .bytes bs ∧ b = runsToV3Val runs ∧
        bs.length ≤ 511 ∧ runs.length ≤ 511 ∧
        canonicalRuns255 runs ∧ expandRuns runs = bs := by
  constructor
  · intro h
    obtain ⟨_, haT, hbT, _, hens⟩ := h
    obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff a).mp haT
    obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff b).mp hbT
    let env : ExtEnv :=
      { vars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         oldVars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         defs := rleRelateSpec.defs, structs := rleRelateSpec.structs, enums := [] }
    -- Ensure 0: canonical_runs(encoded)
    have he0 : evalExtPred env (rleRelateSpec.ensures[0]) := hens _ (by simp [rleRelateSpec])
    unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux at he0
    simp only [↓reduceIte] at he0
    have hcCall := eval_canonical_runs_call 245 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb
    change evalExtExpr 256 env (.call "canonical_runs" [.var "encoded"]) = .bool true at he0
    rw [hcCall] at he0
    have hcanon : canonicalRuns255 runs := (canonicalRuns255Bool_iff runs).mp (ExtVal.bool.inj he0)
    -- Ensure 1: len(raw) == expanded_len(encoded)
    have he1 : evalExtPred env (rleRelateSpec.ensures[1]) := hens _ (by simp [rleRelateSpec])
    unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux at he1
    simp only [↓reduceIte] at he1
    change evalExtExpr 256 env (.binOp .eq (.len (.var "raw")) (.call "expanded_len" [.var "encoded"])) = .bool true at he1
    unfold evalExtExpr at he1
    have hlenRaw : evalExtExpr 255 env (.len (.var "raw")) = .u64 (BitVec.ofNat 64 bs.length) := rfl
    have hexpCall := eval_expanded_len_call 249 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb
    rw [hlenRaw, hexpCall] at he1
    have hlenEq : bs.length = expandedLen runs := by
      unfold extValEqAux at he1
      simp only [ExtVal.bool.injEq, beq_iff_eq] at he1
      have hnat := congrArg BitVec.toNat he1
      have hexpLe := expandedLen_le_of_lt256 runs hrb
      simp only [BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      exact hnat
    -- Ensure 2: byte spans match
    have he2 : evalExtPred env (rleRelateSpec.ensures[2]) := hens _ (by simp [rleRelateSpec])
    unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux at he2
    simp only [↓reduceIte] at he2
    let Q : Nat → Bool := fun i =>
      allRange 0 (runs.getD i (0, 0)).1 (fun k =>
        decide (bs[expandedLen (runs.take i) + k]? = some (runs.getD i (0, 0)).2))
    have hlo2 : extValToNat? (evalExtExpr 255 env (.u64Lit 0#64)) = some 0 := rfl
    have hhi2 : extValToNat? (evalExtExpr 255 env (.len (.var "encoded"))) = some runs.length := by
      change extValToNat? (.u64 (BitVec.ofNat 64 (runs.map rleRunVal).length)) = _
      simp only [List.length_map, extValToNat?, BitVec.toNat_ofNat]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have houter : evalExtExpr 256 env (rleRelateSpec.ensures[2]) =
        .bool (allRange 0 runs.length Q) := by
      apply eval_forallRange_bool 255 env "i" _ _ _ 0 runs.length Q hlo2 (by simpa [Nat.zero_add] using hhi2)
      intro i _ hi
      have hir : i < runs.length := by omega
      let envI := env.bind "i" (.u64 (BitVec.ofNat 64 i))
      have hro := eval_run_offset_call 248 envI runs (.var "encoded") (.var "i") i rfl rfl rfl rfl rfl
        hrunsLen (by omega) hrb
      change evalExtExpr 255 envI (.letIn "base" (.call "run_offset" [.var "encoded", .var "i"]) _) = _
      unfold evalExtExpr
      rw [hro]
      dsimp only
      let envB := envI.bind "base" (.u64 (BitVec.ofNat 64 (expandedLen (runs.take i))))
      have hhiK : extValToNat? (evalExtExpr 253 envB (.field (.index (.var "encoded") (.var "i")) "run_len")) =
          some (runs[i]'hir).1 := by
        have henc : evalExtExpr 251 envB (.var "encoded") = runsToV3Val runs := rfl
        have hiV : evalExtExpr 251 envB (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
        have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
          rw [List.getElem?_eq_getElem (by simp [hir])]; simp
        have hlt256 : (runs[i]'hir).1 < 256 := hrb (runs[i]'hir) (List.getElem_mem hir)
        change extValToNat? (evalExtExpr 253 envB (.field (.index (.var "encoded") (.var "i")) "run_len")) = _
        unfold evalExtExpr; dsimp only
        change extValToNat? (match evalExtExpr 252 envB (.index (.var "encoded") (.var "i")) with
          | .structVal _ fs => (lookupStr fs "run_len").getD .err | _ => .err) = _
        unfold evalExtExpr; rw [henc, hiV]
        simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons,
                   beq_self_eq_true, Option.map_some, Option.getD_some, hlt256, ↓reduceIte]
      have hgetDi : runs.getD i (0, 0) = runs[i]'hir := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
      have hsumBase : expandedLen (runs.take i) + (runs[i]'hir).1 ≤ expandedLen runs := by
        have hsp : expandedLen runs = expandedLen (runs.take i ++ (runs[i]'hir) :: runs.drop (i + 1)) :=
          congrArg expandedLen (by rw [← List.drop_eq_getElem_cons hir, List.take_append_drop])
        rw [hsp, expandedLen_append]; unfold expandedLen; omega
      have hinner : evalExtExpr 254 envB
          (.forallRange "k" (.u64Lit 0#64) (.field (.index (.var "encoded") (.var "i")) "run_len")
            (.binOp .eq
              (.index (.var "raw") (.binOp .add (.var "base") (.var "k")))
              (.field (.index (.var "encoded") (.var "i")) "value"))) =
          .bool (allRange 0 (runs[i]'hir).1
            (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))) := by
        apply eval_forallRange_bool 253 envB "k" _ _ _ 0 (runs[i]'hir).1
          (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))
          rfl (by simpa [Nat.zero_add] using hhiK)
        intro k _ hk
        let envK := envB.bind "k" (.u64 (BitVec.ofNat 64 k))
        have hidxK : expandedLen (runs.take i) + k < bs.length := by omega
        have haddK : evalExtExpr 251 envK (.binOp .add (.var "base") (.var "k")) =
            .u64 (BitVec.ofNat 64 (expandedLen (runs.take i) + k)) := by
          change evalExtExpr 251 envK _ = _
          unfold evalExtExpr
          have h1 : evalExtExpr 250 envK (.var "base") = .u64 (BitVec.ofNat 64 (expandedLen (runs.take i))) := rfl
          have h2 : evalExtExpr 250 envK (.var "k") = .u64 (BitVec.ofNat 64 k) := rfl
          rw [h1, h2]; simp only [extEvalArithBit, evalArith]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hlhsK : evalExtExpr 252 envK (.index (.var "raw") (.binOp .add (.var "base") (.var "k"))) =
            .u8 (bs[expandedLen (runs.take i) + k]'hidxK).toNat := by
          unfold evalExtExpr; rw [haddK]
          have hraw : evalExtExpr 251 envK (.var "raw") = .bytes bs := rfl
          rw [hraw]
          have htoN : (BitVec.ofNat 64 (expandedLen (runs.take i) + k)).toNat = expandedLen (runs.take i) + k := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [extValToNat?, htoN, List.getElem?_eq_getElem hidxK]
        have hrhsK : evalExtExpr 252 envK (.field (.index (.var "encoded") (.var "i")) "value") =
            .u8 (runs[i]'hir).2.toNat := by
          unfold evalExtExpr; dsimp only
          change (match evalExtExpr 251 envK (.index (.var "encoded") (.var "i")) with
            | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
          unfold evalExtExpr
          have henc : evalExtExpr 250 envK (.var "encoded") = runsToV3Val runs := rfl
          have hiV : evalExtExpr 250 envK (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
          have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
            rw [List.getElem?_eq_getElem (by simp [hir])]; simp
          rw [henc, hiV]
          simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons]; rfl
        unfold evalExtExpr; rw [hlhsK, hrhsK]
        have hb0 : (bs[expandedLen (runs.take i) + k]'hidxK).toNat < 256 := (bs[expandedLen (runs.take i) + k]'hidxK).toNat_lt
        have hb1 : (runs[i]'hir).2.toNat < 256 := (runs[i]'hir).2.toNat_lt
        unfold extValEqAux; simp only [hb0, hb1, decide_true, Bool.and_self, ↓reduceIte]
        congr 1
        rw [List.getElem?_eq_getElem hidxK]
        by_cases heq : bs[expandedLen (runs.take i) + k]'hidxK = (runs[i]'hir).2
        · simp [heq]
        · have hneN : (bs[expandedLen (runs.take i) + k]'hidxK).toNat ≠ (runs[i]'hir).2.toNat := by
            intro h; apply heq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
          simp [heq, beq_false_of_ne hneN]
      rw [hinner]
      simp only [Q, hgetDi]
    change evalExtExpr 256 env (rleRelateSpec.ensures[2]) = .bool true at he2
    rw [houter] at he2
    have hspans := (allRange_eq_true_iff 0 runs.length Q).mp (ExtVal.bool.inj he2)
    have hexpEq : expandRuns runs = bs := by
      apply expandRuns_eq_of_spans runs bs hlenEq
      intro i hi k hk
      have hqi := hspans i (Nat.zero_le i) (by omega)
      simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hqi
      have hqk := (allRange_eq_true_iff 0 (runs[i]'hi).1 _).mp hqi k (Nat.zero_le k) (by omega)
      exact of_decide_eq_true hqk
    exact ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexpEq⟩
  · rintro ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexpEq⟩
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have hb := canonicalRuns255_all_bounds runs hcanon i hi
      omega
    have hlenEq : bs.length = expandedLen runs := by
      rw [← hexpEq, expandRuns_length]
    refine ⟨fun _ hp => by simp [rleRelateSpec] at hp,
            (hasType_rleBytes_iff _).mpr ⟨bs, rfl, hbsLen⟩,
            (hasType_rleRuns_iff _).mpr ⟨runs, rfl, hrunsLen, hrb⟩,
            fun _ hr => by simp [rleRelateSpec] at hr, ?_⟩
    intro ens hens
    let env : ExtEnv :=
      { vars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         oldVars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         defs := rleRelateSpec.defs, structs := rleRelateSpec.structs, enums := [] }
    change evalExtPred env ens
    simp only [rleRelateSpec, List.mem_cons, List.not_mem_nil, or_false] at hens
    rcases hens with rfl | rfl | rfl
    · unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      simp only [↓reduceIte]
      change evalExtExpr 256 env (.call "canonical_runs" [.var "encoded"]) = .bool true
      rw [eval_canonical_runs_call 245 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb]
      rw [(canonicalRuns255Bool_iff runs).mpr hcanon]
    · unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      change evalExtExpr 256 env (.binOp .eq (.len (.var "raw")) (.call "expanded_len" [.var "encoded"])) = .bool true
      unfold evalExtExpr
      have hlenRaw : evalExtExpr 255 env (.len (.var "raw")) = .u64 (BitVec.ofNat 64 bs.length) := rfl
      rw [hlenRaw, eval_expanded_len_call 249 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb, hlenEq]
      unfold extValEqAux; simp
    · unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      have hnq : extExprHasTypedQuantIn rleRelateSpec.defs EXT_QUANT_SCAN_FUEL (rleRelateSpec.ensures[2]) = false := rfl
      change (if !extExprHasTypedQuantIn rleRelateSpec.defs EXT_QUANT_SCAN_FUEL (rleRelateSpec.ensures[2]) then evalExtExpr 256 env (rleRelateSpec.ensures[2]) = .bool true else _)
      simp only [hnq, Bool.not_false, ↓reduceIte]
      let Q : Nat → Bool := fun i =>
        allRange 0 (runs.getD i (0, 0)).1 (fun k =>
          decide (bs[expandedLen (runs.take i) + k]? = some (runs.getD i (0, 0)).2))
      have hlo2 : extValToNat? (evalExtExpr 255 env (.u64Lit 0#64)) = some 0 := rfl
      have hhi2 : extValToNat? (evalExtExpr 255 env (.len (.var "encoded"))) = some runs.length := by
        change extValToNat? (.u64 (BitVec.ofNat 64 (runs.map rleRunVal).length)) = _
        simp only [List.length_map, extValToNat?, BitVec.toNat_ofNat]
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      have houter : evalExtExpr 256 env (rleRelateSpec.ensures[2]) =
          .bool (allRange 0 runs.length Q) := by
        apply eval_forallRange_bool 255 env "i" _ _ _ 0 runs.length Q hlo2 (by simpa [Nat.zero_add] using hhi2)
        intro i _ hi
        have hir : i < runs.length := by omega
        let envI := env.bind "i" (.u64 (BitVec.ofNat 64 i))
        have hro := eval_run_offset_call 248 envI runs (.var "encoded") (.var "i") i rfl rfl rfl rfl rfl
          hrunsLen (by omega) hrb
        change evalExtExpr 255 envI (.letIn "base" (.call "run_offset" [.var "encoded", .var "i"]) _) = _
        unfold evalExtExpr; rw [hro]; dsimp only
        let envB := envI.bind "base" (.u64 (BitVec.ofNat 64 (expandedLen (runs.take i))))
        have hhiK : extValToNat? (evalExtExpr 253 envB (.field (.index (.var "encoded") (.var "i")) "run_len")) =
            some (runs[i]'hir).1 := by
          have henc : evalExtExpr 251 envB (.var "encoded") = runsToV3Val runs := rfl
          have hiV : evalExtExpr 251 envB (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
          have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
            rw [List.getElem?_eq_getElem (by simp [hir])]; simp
          have hlt256 : (runs[i]'hir).1 < 256 := hrb (runs[i]'hir) (List.getElem_mem hir)
          unfold evalExtExpr; dsimp only
          change extValToNat? (match evalExtExpr 252 envB (.index (.var "encoded") (.var "i")) with
            | .structVal _ fs => (lookupStr fs "run_len").getD .err | _ => .err) = _
          unfold evalExtExpr; rw [henc, hiV]
          simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons,
                     beq_self_eq_true, Option.map_some, Option.getD_some, hlt256, ↓reduceIte]
        have hgetDi : runs.getD i (0, 0) = runs[i]'hir := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
        have hsumBase : expandedLen (runs.take i) + (runs[i]'hir).1 ≤ expandedLen runs := by
          have hsp : expandedLen runs = expandedLen (runs.take i ++ (runs[i]'hir) :: runs.drop (i + 1)) :=
            congrArg expandedLen (by rw [← List.drop_eq_getElem_cons hir, List.take_append_drop])
          rw [hsp, expandedLen_append]; unfold expandedLen; omega
        have hinner : evalExtExpr 254 envB
            (.forallRange "k" (.u64Lit 0#64) (.field (.index (.var "encoded") (.var "i")) "run_len")
              (.binOp .eq
                (.index (.var "raw") (.binOp .add (.var "base") (.var "k")))
                (.field (.index (.var "encoded") (.var "i")) "value"))) =
            .bool (allRange 0 (runs[i]'hir).1
              (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))) := by
          apply eval_forallRange_bool 253 envB "k" _ _ _ 0 (runs[i]'hir).1
            (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))
            rfl (by simpa [Nat.zero_add] using hhiK)
          intro k _ hk
          let envK := envB.bind "k" (.u64 (BitVec.ofNat 64 k))
          have hidxK : expandedLen (runs.take i) + k < bs.length := by omega
          have haddK : evalExtExpr 251 envK (.binOp .add (.var "base") (.var "k")) =
              .u64 (BitVec.ofNat 64 (expandedLen (runs.take i) + k)) := by
            unfold evalExtExpr
            have h1 : evalExtExpr 250 envK (.var "base") = .u64 (BitVec.ofNat 64 (expandedLen (runs.take i))) := rfl
            have h2 : evalExtExpr 250 envK (.var "k") = .u64 (BitVec.ofNat 64 k) := rfl
            rw [h1, h2]; simp only [extEvalArithBit, evalArith]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hlhsK : evalExtExpr 252 envK (.index (.var "raw") (.binOp .add (.var "base") (.var "k"))) =
              .u8 (bs[expandedLen (runs.take i) + k]'hidxK).toNat := by
            unfold evalExtExpr; rw [haddK]
            have hraw : evalExtExpr 251 envK (.var "raw") = .bytes bs := rfl
            rw [hraw]
            have htoN : (BitVec.ofNat 64 (expandedLen (runs.take i) + k)).toNat = expandedLen (runs.take i) + k := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            simp only [extValToNat?, htoN, List.getElem?_eq_getElem hidxK]
          have hrhsK : evalExtExpr 252 envK (.field (.index (.var "encoded") (.var "i")) "value") =
              .u8 (runs[i]'hir).2.toNat := by
            unfold evalExtExpr; dsimp only
            change (match evalExtExpr 251 envK (.index (.var "encoded") (.var "i")) with
              | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
            unfold evalExtExpr
            have henc : evalExtExpr 250 envK (.var "encoded") = runsToV3Val runs := rfl
            have hiV : evalExtExpr 250 envK (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
            have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
              rw [List.getElem?_eq_getElem (by simp [hir])]; simp
            rw [henc, hiV]
            simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons]; rfl
          unfold evalExtExpr; rw [hlhsK, hrhsK]
          have hb0 : (bs[expandedLen (runs.take i) + k]'hidxK).toNat < 256 := (bs[expandedLen (runs.take i) + k]'hidxK).toNat_lt
          have hb1 : (runs[i]'hir).2.toNat < 256 := (runs[i]'hir).2.toNat_lt
          unfold extValEqAux; simp only [hb0, hb1, decide_true, Bool.and_self, ↓reduceIte]
          congr 1; rw [List.getElem?_eq_getElem hidxK]
          by_cases heq : bs[expandedLen (runs.take i) + k]'hidxK = (runs[i]'hir).2
          · simp [heq]
          · have hneN : (bs[expandedLen (runs.take i) + k]'hidxK).toNat ≠ (runs[i]'hir).2.toNat := by
              intro h; apply heq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
            simp [heq, beq_false_of_ne hneN]
        rw [hinner]; simp only [Q, hgetDi]
      rw [houter]
      congr 1
      apply (allRange_eq_true_iff 0 runs.length Q).mpr
      intro i _ hi
      have hir : i < runs.length := by omega
      simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir, Option.getD_some]
      apply (allRange_eq_true_iff 0 (runs[i]'hir).1 _).mpr
      intro k _ hk
      simp only [decide_eq_true_eq]
      rw [← hexpEq]
      exact expandRuns_getElem? runs i hir k (by omega)

private def rleFwd : ExtVal → Option ExtVal
  | .bytes bs =>
    if bs.length ≤ 511 then
      some (runsToV3Val (rleEncode255 bs))
    else none
  | _ => none

private def rleInv (b : ExtVal) : Option ExtVal :=
  match v3ValToRuns? b with
  | none => none
  | some runs =>
    if runs.length ≤ 511 && canonicalRuns255Bool runs && expandedLen runs ≤ 511 then
      some (.bytes (expandRuns runs))
    else none

private theorem rle_roundTripSound :
    RoundTripSound ({ rel := extRelateHolds rleRelateSpec, fwd := rleFwd, inv := rleInv } : BiRel ExtVal ExtVal) := by
  refine ⟨⟨.bytes [], runsToV3Val [], (v3RelateHolds_rle_iff _ _).mpr ⟨[], [], rfl, rfl, by decide, by decide, trivial, rfl⟩⟩, ?_⟩
  intro a b
  dsimp only
  rw [v3RelateHolds_rle_iff]
  constructor
  · rintro ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexp⟩
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have := canonicalRuns255_all_bounds runs hcanon i hi; omega
    have henc : rleEncode255 bs = runs := by rw [← hexp]; exact rleEncode255_expandRuns runs hcanon
    have hlenExp : expandedLen runs ≤ 511 := by rw [← expandRuns_length, hexp]; exact hbsLen
    constructor
    · simp only [rleFwd, hbsLen, ↓reduceIte, henc]
    · simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb,
                 hrunsLen, (canonicalRuns255Bool_iff runs).mpr hcanon, hlenExp,
                 decide_true, Bool.and_self, ↓reduceIte, hexp]
  · rintro ⟨_, hinv⟩
    unfold rleInv at hinv
    cases htr : v3ValToRuns? b with
    | none => rw [htr] at hinv; cases hinv
    | some runs =>
      rw [htr] at hinv
      by_cases hcond : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hinv
        subst hinv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases b with
        | arr xs =>
          obtain ⟨hxs, _⟩ := v3ValToRunsAux_sound xs runs htr
          refine ⟨expandRuns runs, runs, rfl, by simp [runsToV3Val, hxs], ?_, hcond.1.1,
                  (canonicalRuns255Bool_iff runs).mp hcond.1.2, rfl⟩
          rw [expandRuns_length]; exact hcond.2
        | _ => simp [v3ValToRuns?] at htr
      · have hcondF : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hinv
        cases hinv

/-! ## 3. RV64IM Byte/Word Memory Bridges & Flat Step Combinators -/

private theorem step_LBU (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LBU rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setReg rd (BitVec.zeroExtend 64 (readByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.LBU rd rs1 imm) h trivial]
  simp [execInstr, instrCost, isValidAlignedAddr_implies_in haddr]

private theorem step_SB (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SB rs1 rs2 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setMem (writeByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 8 (s.getReg rs2)))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.SB rs1 rs2 imm) h trivial]
  simp [execInstr, instrCost, isValidAlignedAddr_implies_in haddr]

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

private theorem out_valid_dword (off : Nat) (hoff : off ≤ 1024) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * off)) 8 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, ho,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem in_valid_dword (off : Nat) (hoff : off ≤ 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * off)) 8 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have hi : IN_BASE.toNat = 0x40000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, hi,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem in_valid_byte (off : Nat) (hoff : off < 16384) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 off) 1 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have hi : IN_BASE.toNat = 0x40000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, hi,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem out_valid_byte (off : Nat) (hoff : off < 8192) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 1 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, ho,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem packWordLE_extract (bs : List UInt8) (r : Nat) (hr : r < 8) (hlt : r < bs.length) :
    (packWordLE bs).extractLsb' (8 * r) 8 = (bs[r]'hlt).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  unfold packWordLE
  rw [BitVec.toNat_ofNat]
  have hlt64 : pack8Nat (byteNatAt bs 0) (byteNatAt bs 1) (byteNatAt bs 2) (byteNatAt bs 3)
      (byteNatAt bs 4) (byteNatAt bs 5) (byteNatAt bs 6) (byteNatAt bs 7) < 2 ^ 64 := by
    unfold pack8Nat byteNatAt
    have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
    have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
    have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
    have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
    omega
  rw [Nat.mod_eq_of_lt hlt64]
  have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
  have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
  have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
  have hget : byteNatAt bs r = (bs[r]'hlt).toBitVec.toNat := by
    unfold byteNatAt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [← hget]; unfold pack8Nat byteNatAt
  rw [Nat.shiftRight_eq_div_pow]
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega

private theorem packChunksLE_getElem_extract (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    ∃ w, (packChunksLE bs)[k / 8]? = some w ∧ w.extractLsb' (8 * (k % 8)) 8 = (bs[k]'hk).toBitVec := by
  match bs with
  | [] => cases hk
  | [b0] =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨packWordLE [b0], rfl, packWordLE_extract [b0] 0 (by decide) (by simp)⟩
  | [b0, b1] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3, b4] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3, b4], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3, b4, b5] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3, b4, b5], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3, b4, b5, b6] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    unfold packChunksLE
    by_cases hk8 : k < 8
    · have hq : k / 8 = 0 := by omega
      have hr : k % 8 = k := by omega
      rw [hq, hr]
      refine ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6, b7], rfl, ?_⟩
      have h1 := packWordLE_extract [b0, b1, b2, b3, b4, b5, b6, b7] k hk8 (by simp; omega)
      have h2 : ([b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simp; omega)) =
          (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)[k]'hk := by
        match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      rw [h1, h2]
    · have hq : k / 8 = (k - 8) / 8 + 1 := by omega
      have hr : k % 8 = (k - 8) % 8 := by omega
      have hk' : k - 8 < rest.length := by simp at hk; omega
      obtain ⟨w, hw, hext⟩ := packChunksLE_getElem_extract rest (k - 8) hk'
      rw [hq, hr]
      refine ⟨w, hw, ?_⟩
      have h2 : rest[k - 8]'hk' = (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)[k]'hk := by
        cases k with | zero => omega | succ k1 =>
        cases k1 with | zero => omega | succ k2 =>
        cases k2 with | zero => omega | succ k3 =>
        cases k3 with | zero => omega | succ k4 =>
        cases k4 with | zero => omega | succ k5 =>
        cases k5 with | zero => omega | succ k6 =>
        cases k6 with | zero => omega | succ k7 =>
        cases k7 with | zero => omega | succ k8 =>
        have : k8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 8 = k8 := by omega
        simp [this]
      rw [hext, h2]

private theorem readByte_initMemWords_packBytesToU64 (bs : List UInt8) (hlen : bs.length ≤ 1024)
    (k : Nat) (hk : k < bs.length) :
    readByte (initMemWords IN_BASE (packBytesToU64 bs)) (IN_BASE + BitVec.ofNat 64 (8 + k)) =
      (bs[k]'hk).toBitVec := by
  unfold readByte initMemWords
  have hsub : (IN_BASE + BitVec.ofNat 64 (8 + k) - IN_BASE).toNat = 8 + k := by
    have h1 : (IN_BASE + BitVec.ofNat 64 (8 + k)) - IN_BASE = BitVec.ofNat 64 (8 + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hi : IN_BASE.toNat = 0x40000000 := rfl; rw [hi]; omega
    rw [h1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  dsimp only
  have hdiv : (8 + k) / 8 = k / 8 + 1 := by omega
  have hmod : (8 + k) % 8 = k % 8 := by omega
  rw [hdiv, hmod]
  unfold packBytesToU64
  obtain ⟨w, hw, hext⟩ := packChunksLE_getElem_extract bs k hk
  simp only [List.getElem?_cons_succ, hw, hext]

private theorem unpackChunksLE_length (ws : List Word) :
    (unpackChunksLE ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp [unpackChunksLE, ih]; omega

private theorem unpackChunksLE_getElem (ws : List Word) (k : Nat) (hk : k < 8 * ws.length) :
    (unpackChunksLE ws)[k]'(by rw [unpackChunksLE_length]; exact hk) =
      (unpackWordLE (ws[k / 8]'(by omega)))[k % 8]'(by simp; omega) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    unfold unpackChunksLE
    by_cases hk8 : k < 8
    · have hq : k / 8 = 0 := by omega
      have hr : k % 8 = k := by omega
      rw [List.getElem_append_left (by simp [hk8])]
      have h1 : (unpackWordLE ((w :: rest)[k / 8]'(by omega)))[k % 8]'(by simp; omega) =
          (unpackWordLE w)[k]'(by simp; omega) := by
        simp only [hq, hr, List.getElem_cons_zero]
      exact h1.symm
    · have hq : k / 8 = (k - 8) / 8 + 1 := by omega
      have hr : k % 8 = (k - 8) % 8 := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [unpackWordLE_length, hq, hr, List.getElem_cons_succ]
      exact ih (k - 8) (by simp at hk; omega)

private theorem unpackWordLE_readDword_getElem (m : Word → BitVec 8) (a : Word) (r : Nat) (hr : r < 8) :
    (unpackWordLE (readDword m a))[r]'(by simp; exact hr) =
      UInt8.ofNat (m (a + BitVec.ofNat 64 r)).toNat := by
  have h0 := (m a).isLt; have h1 := (m (a + 1#64)).isLt
  have h2 := (m (a + 2#64)).isLt; have h3 := (m (a + 3#64)).isLt
  have h4 := (m (a + 4#64)).isLt; have h5 := (m (a + 5#64)).isLt
  have h6 := (m (a + 6#64)).isLt; have h7 := (m (a + 7#64)).isLt
  have hrd : (readDword m a).toNat =
      (m a).toNat + (m (a + 1#64)).toNat * 2 ^ 8 + (m (a + 2#64)).toNat * 2 ^ 16 +
      (m (a + 3#64)).toNat * 2 ^ 24 + (m (a + 4#64)).toNat * 2 ^ 32 +
      (m (a + 5#64)).toNat * 2 ^ 40 + (m (a + 6#64)).toNat * 2 ^ 48 +
      (m (a + 7#64)).toNat * 2 ^ 56 := by
    unfold readDword; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold unpackWordLE
  rw [hrd]
  match r with
  | 0 =>
    have ha0 : a + BitVec.ofNat 64 0 = a := by simp
    rw [ha0]; simp only [List.getElem_cons_zero]; congr 1; omega
  | 1 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 2 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 3 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 4 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 5 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 6 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 7 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega

private theorem packChunksLE_len (xs : List UInt8) :
    (packChunksLE xs).length = (xs.length + 7) / 8 := by
  match xs with
  | [] => rfl | [_] => simp [packChunksLE] | [_, _] => simp [packChunksLE]
  | [_, _, _] => simp [packChunksLE] | [_, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _] => simp [packChunksLE] | [_, _, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _, _] => simp [packChunksLE]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    unfold packChunksLE
    have ih := packChunksLE_len rest
    simp only [List.length_cons, ih]; omega

private theorem packWordLE_toNat_eq (bs : List UInt8) :
    (packWordLE bs).toNat =
      pack8Nat (byteNatAt bs 0) (byteNatAt bs 1) (byteNatAt bs 2) (byteNatAt bs 3)
               (byteNatAt bs 4) (byteNatAt bs 5) (byteNatAt bs 6) (byteNatAt bs 7) := by
  unfold packWordLE
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold pack8Nat byteNatAt
  have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
  have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
  have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
  omega

private theorem packChunksLE_getElem_toNat (bs : List UInt8) (q : Nat) (hq : q < (bs.length + 7) / 8) :
    ((packChunksLE bs)[q]'(by rw [packChunksLE_len]; exact hq)).toNat =
      pack8Nat (byteNatAt bs (8 * q)) (byteNatAt bs (8 * q + 1))
               (byteNatAt bs (8 * q + 2)) (byteNatAt bs (8 * q + 3))
               (byteNatAt bs (8 * q + 4)) (byteNatAt bs (8 * q + 5))
               (byteNatAt bs (8 * q + 6)) (byteNatAt bs (8 * q + 7)) := by
  match bs with
  | [] => simp at hq
  | [b0] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0]
  | [b0, b1] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1]
  | [b0, b1, b2] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2]
  | [b0, b1, b2, b3] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3]
  | [b0, b1, b2, b3, b4] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3, b4]
  | [b0, b1, b2, b3, b4, b5] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3, b4, b5]
  | [b0, b1, b2, b3, b4, b5, b6] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3, b4, b5, b6]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    cases q with
    | zero =>
      simpa [packChunksLE, byteNatAt] using packWordLE_toNat_eq [b0, b1, b2, b3, b4, b5, b6, b7]
    | succ q' =>
      have hq' : q' < (rest.length + 7) / 8 := by simp at hq; omega
      have ih := packChunksLE_getElem_toNat rest q' hq'
      have hshift : ∀ r, byteNatAt (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (8 * (q' + 1) + r) =
          byteNatAt rest (8 * q' + r) := by
        intro r
        have heq : 8 * (q' + 1) + r = (8 * q' + r) + 8 := by omega
        rw [heq]; rfl
      have hsh0 : byteNatAt (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (8 * (q' + 1)) =
          byteNatAt rest (8 * q') := by simpa using hshift 0
      unfold packChunksLE
      simp only [List.getElem_cons_succ, ih, hsh0, hshift 1, hshift 2, hshift 3,
                 hshift 4, hshift 5, hshift 6, hshift 7]

private theorem decodeExtValFromMemAux_bytes (m : Word → BitVec 8)
    (bs : List UInt8) (hlen : bs.length ≤ 511)
    (h0 : readDword m OUT_BASE = BitVec.ofNat 64 bs.length)
    (hbytes : ∀ k (hk : k < bs.length), readByte m (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec)
    (hpad : ∀ k, bs.length ≤ k → k < 8 * ((bs.length + 7) / 8) → readByte m (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.bytes 0 511) 0 =
      some (.bytes bs, 1 + (bs.length + 7) / 8) := by
  unfold EXT_TYPE_FUEL decodeExtValFromMemAux
  dsimp only
  have hreg : (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) &&
      decide (0 < EXT_OUT_MAX_WORDS)) = true := by decide
  change (if (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) &&
              decide (0 < EXT_OUT_MAX_WORDS)) = true then _ else none) = _
  rw [hreg]; simp only [↓reduceIte]
  have hb0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by simp
  rw [hb0, h0]
  have htoN : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [htoN]
  have hchunksLt : 0 + 1 + (bs.length + 7) / 8 ≤ EXT_OUT_MAX_WORDS := by
    have h1024 : EXT_OUT_MAX_WORDS = 1024 := rfl; omega
  simp only [Nat.zero_le, hlen, hchunksLt, decide_true, Bool.and_self, ↓reduceIte, Nat.zero_add]
  let chunks := (bs.length + 7) / 8
  let chunkWs := (List.range chunks).map (fun q => readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q))))
  have hclen : chunkWs.length = chunks := by simp [chunkWs]
  have hunpack : unpackU64ToBytes (BitVec.ofNat 64 bs.length :: chunkWs) = bs := by
    unfold unpackU64ToBytes; dsimp only; rw [htoN]
    apply List.ext_getElem
    · rw [List.length_take, unpackChunksLE_length, hclen]; omega
    · intro k hk1 hk2
      rw [List.getElem_take]
      have hk8 : k < 8 * chunkWs.length := by rw [hclen]; omega
      rw [unpackChunksLE_getElem chunkWs k hk8]
      have hqlt : k / 8 < chunks := by omega
      have hcw : chunkWs[k / 8]'(by rw [hclen]; exact hqlt) =
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + k / 8))) := by
        simp [chunkWs]
      rw [hcw, unpackWordLE_readDword_getElem m _ (k % 8) (by omega)]
      have haddr : OUT_BASE + BitVec.ofNat 64 (8 * (1 + k / 8)) + BitVec.ofNat 64 (k % 8) =
          OUT_BASE + BitVec.ofNat 64 (8 + k) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]
      have hbk := hbytes k hk2
      unfold readByte at hbk; rw [hbk]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hpackEq : packChunksLE bs = chunkWs := by
    apply List.ext_getElem
    · rw [packChunksLE_len, hclen]
    · intro q hq1 hq2
      have hq : q < chunks := by rw [hclen] at hq2; exact hq2
      have hcw : chunkWs[q]'hq2 = readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q))) := by
        simp [chunkWs]
      rw [hcw]
      apply BitVec.eq_of_toNat_eq
      rw [packChunksLE_getElem_toNat bs q hq]
      have hbyteAt : ∀ r : Nat, r < 8 →
          (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + BitVec.ofNat 64 r)).toNat =
            byteNatAt bs (8 * q + r) := by
        intro r hr
        have haddr : OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + BitVec.ofNat 64 r =
            OUT_BASE + BitVec.ofNat 64 (8 + (8 * q + r)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr]
        by_cases hlt : 8 * q + r < bs.length
        · have hb := hbytes (8 * q + r) hlt
          unfold readByte at hb; rw [hb]
          unfold byteNatAt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        · have hb := hpad (8 * q + r) (by omega) (by omega)
          unfold readByte at hb; rw [hb]
          unfold byteNatAt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : bs.length ≤ 8 * q + r)]
      have h0a : OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) =
          OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + BitVec.ofNat 64 0 := by simp
      have h0b := hbyteAt 0 (by decide); rw [← h0a, Nat.add_zero] at h0b
      have h1b := hbyteAt 1 (by decide); have h2b := hbyteAt 2 (by decide)
      have h3b := hbyteAt 3 (by decide); have h4b := hbyteAt 4 (by decide)
      have h5b := hbyteAt 5 (by decide); have h6b := hbyteAt 6 (by decide)
      have h7b := hbyteAt 7 (by decide)
      have hrd : (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)))).toNat =
          pack8Nat (byteNatAt bs (8 * q)) (byteNatAt bs (8 * q + 1))
                   (byteNatAt bs (8 * q + 2)) (byteNatAt bs (8 * q + 3))
                   (byteNatAt bs (8 * q + 4)) (byteNatAt bs (8 * q + 5))
                   (byteNatAt bs (8 * q + 6)) (byteNatAt bs (8 * q + 7)) := by
        unfold readDword pack8Nat
        have m0 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)))).isLt
        have m1 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 1#64)).isLt
        have m2 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 2#64)).isLt
        have m3 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 3#64)).isLt
        have m4 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 4#64)).isLt
        have m5 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 5#64)).isLt
        have m6 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 6#64)).isLt
        have m7 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 7#64)).isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [h0b, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
        omega
      exact hrd.symm
  change (if (packChunksLE (unpackU64ToBytes (BitVec.ofNat 64 bs.length :: chunkWs)) == chunkWs) = true
          then some (ExtVal.bytes (unpackU64ToBytes (BitVec.ofNat 64 bs.length :: chunkWs)), 1 + chunks)
          else none) = _
  rw [hunpack, hpackEq, beq_self_eq_true, if_t rfl]

private theorem decMem_rleRun_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat) (r : Nat × UInt8)
    (hoff : off + 1 < EXT_OUT_MAX_WORDS)
    (hr : r.1 < 256)
    (h1 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)) = BitVec.ofNat 64 r.1)
    (h2 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))) = BitVec.ofNat 64 r.2.toNat) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 2) (.named "RleRun") off =
      some (rleRunVal r, off + 2) := by
  change decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS ((fuel + 1) + 1) (.named "RleRun") off = _
  unfold decodeExtValFromMemAux
  have hreg : decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) = true := by decide
  have hfind : rleRelateSpec.structs.find? (fun s => s.name == "RleRun") =
      some { name := "RleRun", isLinear := false, fields := [("run_len", .u8), ("value", .u8)] } := rfl
  change (if !decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) then none else _) = _
  rw [hreg]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfind]; dsimp only [rleRunVal]
  have h1n : (BitVec.ofNat 64 r.1).toNat = r.1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2b : r.2.toNat < 256 := r.2.toNat_lt
  have h2n : (BitVec.ofNat 64 r.2.toNat).toNat = r.2.toNat := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have d1 : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 1) .u8 off = some (.u8 r.1, off + 1) := by
    unfold decodeExtValFromMemAux; dsimp only
    change (if (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) && decide (off < EXT_OUT_MAX_WORDS)) = true then _ else none) = _
    rw [hreg, h1, h1n]; simp [show off < EXT_OUT_MAX_WORDS by omega, hr]
  have d2 : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 1) .u8 (off + 1) = some (.u8 r.2.toNat, off + 2) := by
    unfold decodeExtValFromMemAux; dsimp only
    change (if (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) && decide (off + 1 < EXT_OUT_MAX_WORDS)) = true then _ else none) = _
    rw [hreg, h2, h2n]; simp [hoff, h2b]
  apply Option.map_eq_some_iff.mpr
  refine ⟨([("run_len", .u8 r.1), ("value", .u8 r.2.toNat)], off + 2), ?_, rfl⟩
  clear hfind h1n h2b h2n h1 h2 hr hoff hreg
  generalize decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 1) = f at d1 d2 ⊢
  revert f d1 d2
  refine (fun h => h) (by
    intro f d1 d2
    conv => lhs; whnf
    rw [d1]; dsimp only
    split
    next heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      cases heq
    next fvs fin heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      cases heq
      rfl)

private theorem decodeExtValFromMemAux_runs_gen (fuel : Nat) (m : Word → BitVec 8)
    (runs : List (Nat × UInt8)) (hlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256)
    (h0 : readDword m OUT_BASE = BitVec.ofNat 64 runs.length)
    (hruns : ∀ j (hj : j < runs.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 3) (.array (.named "RleRun") 0 511) 0 =
      some (runsToV3Val runs, 1 + 2 * runs.length) := by
  change decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS ((fuel + 2) + 1) (.array (.named "RleRun") 0 511) 0 = _
  unfold decodeExtValFromMemAux
  dsimp only
  have hreg : decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) = true := by decide
  change (if !decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) then none else _) = _
  rw [hreg]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hb0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by simp
  rw [hb0, h0]
  have htoN : (BitVec.ofNat 64 runs.length).toNat = runs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [htoN]
  have h0lt : 0 < EXT_OUT_MAX_WORDS := by decide
  simp only [h0lt, Nat.zero_le, hlen, decide_true, Bool.and_self, ↓reduceIte, Nat.zero_add]
  apply Option.map_eq_some_iff.mpr
  refine ⟨(runs.map rleRunVal, 1 + 2 * runs.length), ?_, rfl⟩
  have hoff0 : 1 + 2 * runs.length ≤ EXT_OUT_MAX_WORDS := by
    have h1024 : EXT_OUT_MAX_WORDS = 1024 := rfl; omega
  clear h0 hlen htoN hb0 hreg h0lt
  have hinit : ∀ j (hj : j < runs.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * Nat.succ (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
    intro j hj
    have heq : Nat.succ (1 + 2 * j) = 2 + 2 * j := by omega
    rw [heq]; exact hruns j hj
  clear hruns
  have hstepAll : ∀ (r : Nat × UInt8) (o : Nat), o + 1 < EXT_OUT_MAX_WORDS → r.1 < 256 →
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * o)) = BitVec.ofNat 64 r.1 →
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * Nat.succ o)) = BitVec.ofNat 64 r.2.toNat →
      decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 2) (.named "RleRun") o = some (rleRunVal r, o + 2) :=
    fun r o ho hr h1 h2 => decMem_rleRun_gen fuel m o r ho hr h1 h2
  generalize decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 2) (.named "RleRun") = f at hstepAll ⊢
  revert f hstepAll
  refine (fun h => h) (by
    intro f hstepAll
    generalize (1 : Nat) = off at hinit hoff0 ⊢
    induction runs generalizing off with
    | nil => rfl
    | cons r rest ih =>
      dsimp only [List.length_cons, List.map_cons]
      conv => lhs; whnf
      have hr0 := hinit 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hr0
      have hoffLt : off + 1 < EXT_OUT_MAX_WORDS := by simp only [List.length_cons] at hoff0; omega
      rw [hstepAll r off hoffLt (hrb r (by simp)) hr0.1 hr0.2]
      dsimp only
      have hrest : ∀ j (hj : j < rest.length),
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 2 + 2 * j))) = BitVec.ofNat 64 (rest[j]'hj).1 ∧
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * Nat.succ (off + 2 + 2 * j))) = BitVec.ofNat 64 (rest[j]'hj).2.toNat := by
        intro j hj
        have hrj := hinit (j + 1) (by simp; omega)
        have e1 : off + 2 + 2 * j = off + 2 * (j + 1) := by omega
        rw [e1]
        simpa [List.getElem_cons_succ] using hrj
      rw [ih (fun x hx => hrb x (by simp [hx])) (off + 2) hrest (by simp only [List.length_cons] at hoff0; omega)]
      dsimp only
      congr 1; congr 1; omega)

private theorem decodeExtValFromMemAux_runs (m : Word → BitVec 8)
    (runs : List (Nat × UInt8)) (hlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256)
    (h0 : readDword m OUT_BASE = BitVec.ofNat 64 runs.length)
    (hruns : ∀ j (hj : j < runs.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.array (.named "RleRun") 0 511) 0 =
      some (runsToV3Val runs, 1 + 2 * runs.length) :=
  decodeExtValFromMemAux_runs_gen 29 m runs hlen hrb h0 hruns

private theorem decodeV3RelateOut_rle_enc (s' : MachineState) (runs : List (Nat × UInt8))
    (hx10 : s'.getReg .x10 = 0#64)
    (hd : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE s'.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.array (.named "RleRun") 0 511) 0 =
          some (runsToV3Val runs, 1 + 2 * runs.length)) :
    decodeExtRelateOut rleRelateSpec false s' = some (0#64, some (runsToV3Val runs)) := by
  unfold decodeExtRelateOut
  have he : rleRelateSpec.enums = [] := rfl
  have ht : rleRelateSpec.rhs.ty = .array (.named "RleRun") 0 511 := rfl
  simp only [hx10, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, he, ht]
  rw [hd]; rfl

private theorem decodeV3RelateOut_rle_dec (s' : MachineState) (bs : List UInt8)
    (hx10 : s'.getReg .x10 = 0#64)
    (hd : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE s'.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.bytes 0 511) 0 =
          some (.bytes bs, 1 + (bs.length + 7) / 8)) :
    decodeExtRelateOut rleRelateSpec true s' = some (0#64, some (.bytes bs)) := by
  unfold decodeExtRelateOut
  have he : rleRelateSpec.enums = [] := rfl
  have ht : rleRelateSpec.lhs.ty = .bytes 0 511 := rfl
  simp only [hx10, beq_self_eq_true, ↓reduceIte, he, ht]
  rw [hd]; rfl

private theorem decodeV3RelateOut_rle_rej (s' : MachineState) (isInv : Bool)
    (hx10 : s'.getReg .x10 = 1#64) :
    decodeExtRelateOut rleRelateSpec isInv s' = some (1#64, none) := by
  unfold decodeExtRelateOut
  rw [hx10]; rfl

private def flattenRunsWords : List (Nat × UInt8) → List Word
  | [] => []
  | (n, b) :: rest => BitVec.ofNat 64 n :: BitVec.ofNat 64 b.toNat :: flattenRunsWords rest

private theorem flattenRunsWords_length (runs : List (Nat × UInt8)) :
    (flattenRunsWords runs).length = 2 * runs.length := by
  induction runs with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨n, b⟩; simp [flattenRunsWords, ih]; omega

private theorem flattenRunsWords_getElem (runs : List (Nat × UInt8)) (j : Nat) (hj : j < runs.length) :
    (flattenRunsWords runs)[2 * j]'(by rw [flattenRunsWords_length]; omega) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
    (flattenRunsWords runs)[2 * j + 1]'(by rw [flattenRunsWords_length]; omega) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
  induction runs generalizing j with
  | nil => cases hj
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    cases j with
    | zero => simp [flattenRunsWords]
    | succ j' =>
      have hj' : j' < tl.length := by simp at hj; omega
      have e1 : 2 * (j' + 1) = (2 * j') + 2 := by omega
      simp only [flattenRunsWords, List.getElem_cons_succ, e1]
      exact ih j' hj'

private theorem encode_runs_eq (runs : List (Nat × UInt8)) :
    encodeExtVal rleRelateSpec.structs [] (.array (.named "RleRun") 0 511) (runsToV3Val runs) =
      BitVec.ofNat 64 runs.length :: flattenRunsWords runs := by
  unfold encodeExtVal EXT_TYPE_FUEL runsToV3Val encodeExtValAux
  have hne : ((0 : Nat) == 511) = false := rfl
  simp only [List.length_map, hne, Bool.false_eq_true, ↓reduceIte]
  congr 1
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    simp only [List.map_cons, List.flatten_cons, flattenRunsWords, ← ih]
    rfl

/-! ## 4. RV64IM Execution Proofs: Encode (`cmd = 0`) & Decode (`cmd = 1`) -/

private theorem candidateCostBound_eval (n : Nat) :
    candidateCostBound.eval n = { alu := 7 * n + 11, mem := 5 * n + 2, branch := 7 * n + 4, mulDiv := 0 } := by
  unfold CostBound.eval AxisBound.eval candidateCostBound ceilDiv
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [h10, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
             Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.sub_self]

private theorem rv64_enc_flush (_bs : List UInt8)
    (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) (s : MachineState)
    (haccLen : acc.length < 511)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 28))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 curVal.toNat)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 curCnt)
    (hx29 : s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 acc.length)
    (hout : ∀ j (hj : j < acc.length),
      readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).1 ∧
      readDword s.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).2.toNat) :
    ∃ s',
      stepN 6 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.cost = s.cost + { alu := 2, mem := 3, branch := 1, mulDiv := 0 } ∧
      let finalRuns := acc ++ [(curCnt, curVal)]
      readDword s'.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
      ∀ j (hj : j < finalRuns.length),
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
  have ha0 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 0#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length)) := by
    rw [add_imm_zero]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have ha1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length)) := by
    have hse : BitVec.signExtend 64 8#12 = 8#64 := rfl
    rw [hse, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 28: SD x29, x28, 0
  have h28 : StepMem s (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
      (CODE_BASE + BitVec.ofNat 64 (4 * 29)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s .x29 .x28 0#12 (fetch_at s 28 (.SD .x29 .x28 0#12) hcode hpc rfl (by decide))
      (by rw [hx29, ha0]; exact out_valid_dword (1 + 2 * acc.length) (by omega))
    rw [hx29, hx28, ha0, hpc, pc_inc 28 (by decide)] at hs; exact hs
  rcases h28 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 29: SD x29, x6, 8
  have h29 : StepMem s1 (writeDword s1.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat))
      (CODE_BASE + BitVec.ofNat 64 (4 * 30)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s1 .x29 .x6 8#12 (fetch_at s1 29 (.SD .x29 .x6 8#12) (hcode1.trans hcode) hpc1 rfl (by decide))
      (by rw [hreg1, hx29, ha1]; exact out_valid_dword (2 + 2 * acc.length) (by omega))
    rw [hreg1, hx29, hreg1, hx6, ha1, hpc1, pc_inc 29 (by decide)] at hs; exact hs
  rcases h29 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 30: ADDI x30, x30, 1
  have h30 : StepReg s2 .x30 (BitVec.ofNat 64 (acc.length + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 31)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s2 .x30 .x30 1#12 (fetch_at s2 30 (.ADDI .x30 .x30 1#12) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
    rw [hreg2, hreg1, hx30, hpc2, pc_inc 30 (by decide)] at hs
    have hv : BitVec.ofNat 64 acc.length + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (acc.length + 1) := by
      have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
      rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hv] at hs; exact hs
  rcases h30 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 31: SD x16, x30, 0
  have h31 : StepMem s3 (writeDword s3.mem OUT_BASE (BitVec.ofNat 64 (acc.length + 1)))
      (CODE_BASE + BitVec.ofNat 64 (4 * 32)) { mem := 1 } := by
    apply mk_step_mem
    have hx16_3 : s3.getReg .x16 = OUT_BASE := by
      rw [hreg3, if_f (by decide), hreg2, hreg1, hx16]
    have hx30_3 : s3.getReg .x30 = BitVec.ofNat 64 (acc.length + 1) := by
      rw [hreg3, if_t rfl]
    have hs := step_SD s3 .x16 .x30 0#12 (fetch_at s3 31 (.SD .x16 .x30 0#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
      (by rw [hx16_3, add_imm_zero]; simpa using out_valid_dword 0 (by omega))
    rw [hx16_3, add_imm_zero, hx30_3, hpc3, pc_inc 31 (by decide)] at hs; exact hs
  rcases h31 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  -- 32: ADDI x10, x0, 0
  have h32 : StepReg s4 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 33)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s4 .x10 .x0 0#12 (fetch_at s4 32 (.ADDI .x10 .x0 0#12) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode)))) hpc4 rfl (by decide))
    rw [MachineState.getReg_x0, add_imm_zero, hpc4, pc_inc 32 (by decide)] at hs; exact hs
  rcases h32 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  -- 33: JALR x0, x1, 0
  have h33 : StepPC s5 HALT_ADDR { branch := 1 } := by
    apply mk_step_pc
    have hx1_5 : s5.getReg .x1 = HALT_ADDR := by
      rw [hreg5, if_f (by decide), hreg4, hreg3, if_f (by decide), hreg2, hreg1, hx1]
    have hs := step_JALR s5 .x0 .x1 0#12
      (fetch_at s5 33 (.JALR .x0 .x1 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode))))) hpc5 rfl (by decide))
      (by rw [hx1_5, add_imm_zero]; decide)
    have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_5, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h33 with ⟨s6, hs6, hpc6, _, hmem6, hcost6, hreg6⟩
  have hrun : stepN 6 s = some s6 := by
    rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
        stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_one, hs6]
  have hcost : s6.cost = s.cost + { alu := 2, mem := 3, branch := 1, mulDiv := 0 } := by
    rw [hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]
  have hmemEq : s6.mem = writeDword (writeDword (writeDword s.mem
      (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
      (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat))
      OUT_BASE (BitVec.ofNat 64 (acc.length + 1)) := by
    rw [hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have houtDisj : ∀ a b : Nat, a ≤ 1024 → b ≤ 1024 → a ≠ b →
      (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ 2 ^ 64 ∧
      (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ 2 ^ 64 ∧
      ((OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat ∨
       (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat) := by
    intro a b ha hb hne
    have ho : OUT_BASE.toNat = 0x40004000 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]
    refine ⟨by omega, by omega, ?_⟩
    by_cases h : a < b
    · left; omega
    · right; omega
  refine ⟨s6, hrun, hpc6, by rw [hreg6, hreg5, if_t rfl], hcost, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hmemEq, readDword_writeDword_same]
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    have hd0 : ∀ k, 1 ≤ k → k ≤ 1024 →
        (OUT_BASE + BitVec.ofNat 64 (8 * 0)).toNat + 8 ≤ 2 ^ 64 ∧
        (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ 2 ^ 64 ∧
        ((OUT_BASE + BitVec.ofNat 64 (8 * 0)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat ∨
         (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * 0)).toNat) :=
      fun k hk1 hk2 => houtDisj 0 k (by omega) hk2 (by omega)
    have h0eq : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by simp
    have hj1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hj2 : OUT_BASE + BitVec.ofNat 64 (16 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hmemEq, hj1, hj2]
    have d0a := hd0 (1 + 2 * j) (by omega) (by omega); rw [h0eq] at d0a
    have d0b := hd0 (2 + 2 * j) (by omega) (by omega); rw [h0eq] at d0b
    rw [readDword_writeDword_disjoint _ _ _ _ d0a.1 d0a.2.1 d0a.2.2,
        readDword_writeDword_disjoint _ _ _ _ d0b.1 d0b.2.1 d0b.2.2]
    by_cases hlt : j < acc.length
    · have d1a := houtDisj (2 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
      have d1b := houtDisj (2 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
      have d2a := houtDisj (1 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
      have d2b := houtDisj (1 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
      rw [readDword_writeDword_disjoint _ _ _ _ d1a.1 d1a.2.1 d1a.2.2,
          readDword_writeDword_disjoint _ _ _ _ d2a.1 d2a.2.1 d2a.2.2,
          readDword_writeDword_disjoint _ _ _ _ d1b.1 d1b.2.1 d1b.2.2,
          readDword_writeDword_disjoint _ _ _ _ d2b.1 d2b.2.1 d2b.2.2]
      rw [← hj1, ← hj2, List.getElem_append_left hlt]
      exact hout j hlt
    · have hjeq : j = acc.length := by omega
      subst hjeq
      have d12 := houtDisj (2 + 2 * acc.length) (1 + 2 * acc.length) (by omega) (by omega) (by omega)
      rw [readDword_writeDword_disjoint _ _ _ _ d12.1 d12.2.1 d12.2.2,
          readDword_writeDword_same, readDword_writeDword_same]
      simp

private theorem rleEncode255Loop_length_ge (curVal : UInt8) (curCnt : Nat)
    (acc : List (Nat × UInt8)) (rem : List UInt8) :
    acc.length + 1 ≤ (rleEncode255Loop curVal curCnt acc rem).length := by
  induction rem generalizing curVal curCnt acc with
  | nil => simp [rleEncode255Loop]
  | cons b rest ih =>
    unfold rleEncode255Loop
    split
    · exact ih curVal (curCnt + 1) acc
    · have h := ih b 1 (acc ++ [(curCnt, curVal)])
      simp only [List.length_append, List.length_singleton] at h
      omega

private theorem rv64_enc_loop (bs : List UInt8) (hlen : bs.length ≤ 1024)
    (rem : List UInt8) :
    ∀ (idx : Nat) (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) (s : MachineState),
      bs.drop idx = rem →
      1 ≤ idx → idx < bs.length →
      1 ≤ curCnt → curCnt ≤ 255 →
      (rleEncode255Loop curVal curCnt acc rem).length ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + idx) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) →
      s.getReg .x6 = BitVec.ofNat 64 curVal.toNat →
      s.getReg .x28 = BitVec.ofNat 64 curCnt →
      s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) →
      s.getReg .x30 = BitVec.ofNat 64 acc.length →
      s.getReg .x31 = 255#64 →
      (∀ k (hk : k < bs.length), readByte s.mem (IN_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec) →
      (∀ j (hj : j < acc.length),
        readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).1 ∧
        readDword s.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).2.toNat) →
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 0#64 ∧
        s'.cost.le (s.cost + { alu := 5 * rem.length + 2, mem := 3 * rem.length + 3, branch := 4 * rem.length + 1, mulDiv := 0 }) ∧
        let finalRuns := rleEncode255Loop curVal curCnt acc rem
        readDword s'.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
        ∀ j (hj : j < finalRuns.length),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
  induction rem with
  | nil =>
    intro idx _ _ _ _ hdrop _ hlt
    have hlen0 : (bs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen0; omega
  | cons b rest ih =>
    intro idx curVal curCnt acc s hdrop hidx1 hidxLt hcnt1 hcnt255 hfinalLe
      hcode hpc hx1 hx16 hx7 hx11 hx6 hx28 hx29 hx30 hx31 hinMem houtMem
    have hbEq : bs[idx]'hidxLt = b := by
      have h1 : bs.drop idx = (bs[idx]'hidxLt) :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).1
    have hdropRest : bs.drop (idx + 1) = rest := by
      have h1 : bs.drop idx = (bs[idx]'hidxLt) :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).2
    have hrestLen : rest.length = bs.length - (idx + 1) := by
      rw [← hdropRest, List.length_drop]
    -- 15: LBU x13, x7, 0
    have h15 : StepReg s .x13 (BitVec.ofNat 64 b.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 16)) { mem := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_LBU s .x13 .x7 0#12 (fetch_at s 15 (.LBU .x13 .x7 0#12) hcode hpc rfl (by decide))
        (by rw [hx7, add_imm_zero]; exact in_valid_byte (8 + idx) (by omega))
      rw [hx7, add_imm_zero, hinMem idx hidxLt, hbEq, hpc, pc_inc 15 (by decide)] at hs
      have hze : BitVec.zeroExtend 64 b.toBitVec = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hze] at hs; exact hs
    rcases h15 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- Common helper: finish from PC 26 (`enc_next`)
    have finish_from_26 : ∀ (sN : MachineState) (curVal' : UInt8) (curCnt' : Nat) (acc' : List (Nat × UInt8)),
        1 ≤ curCnt' → curCnt' ≤ 255 →
        (rleEncode255Loop curVal' curCnt' acc' rest).length ≤ 511 →
        rleEncode255Loop curVal curCnt acc (b :: rest) = rleEncode255Loop curVal' curCnt' acc' rest →
        sN.code = loadWords CODE_BASE candidateWords →
        sN.pc = CODE_BASE + BitVec.ofNat 64 (4 * 26) →
        sN.getReg .x1 = HALT_ADDR →
        sN.getReg .x16 = OUT_BASE →
        sN.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + idx) →
        sN.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) →
        sN.getReg .x6 = BitVec.ofNat 64 curVal'.toNat →
        sN.getReg .x28 = BitVec.ofNat 64 curCnt' →
        sN.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc'.length) →
        sN.getReg .x30 = BitVec.ofNat 64 acc'.length →
        sN.getReg .x31 = 255#64 →
        (∀ k (hk : k < bs.length), readByte sN.mem (IN_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec) →
        (∀ j (hj : j < acc'.length),
          readDword sN.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (acc'[j]'hj).1 ∧
          readDword sN.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (acc'[j]'hj).2.toNat) →
        ∃ stepsN sFin,
          stepN stepsN sN = some sFin ∧
          sFin.pc = HALT_ADDR ∧
          sFin.getReg .x10 = 0#64 ∧
          sFin.cost.le (sN.cost + { alu := 5 * rest.length + 3, mem := 3 * rest.length + 3, branch := 4 * rest.length + 2, mulDiv := 0 }) ∧
          let finalRuns := rleEncode255Loop curVal curCnt acc (b :: rest)
          readDword sFin.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
          ∀ j (hj : j < finalRuns.length),
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
      intro sN curVal' curCnt' acc' hc1' hc255' hfl' hloopEq hcodeN hpcN hx1N hx16N hx7N hx11N hx6N hx28N hx29N hx30N hx31N hinN houtN
      -- 26: ADDI x7, x7, 1
      have h26 : StepReg sN .x7 (IN_BASE + BitVec.ofNat 64 (8 + (idx + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 27)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI sN .x7 .x7 1#12 (fetch_at sN 26 (.ADDI .x7 .x7 1#12) hcodeN hpcN rfl (by decide))
        rw [hx7N, hpcN, pc_inc 26 (by decide)] at hs
        have hv : IN_BASE + BitVec.ofNat 64 (8 + idx) + BitVec.signExtend 64 1#12 = IN_BASE + BitVec.ofNat 64 (8 + (idx + 1)) := by
          have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
          rw [h1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h26 with ⟨sA, hsA, hpcA, hcodeA, hmemA, hcostA, hregA⟩
      -- 27: BLTU x7, x11, enc_loop(15) -> delta = -48
      have hx7A : sA.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + (idx + 1)) := by rw [hregA, if_t rfl]
      have hx11A : sA.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) := by rw [hregA, if_f (by decide), hx11N]
      have hult : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + (idx + 1))) (IN_BASE + BitVec.ofNat 64 (8 + bs.length)) =
          decide (idx + 1 < bs.length) := by
        unfold BitVec.ult
        have hi : IN_BASE.toNat = 0x40000000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]
        apply decide_eq_decide.mpr; omega
      by_cases hmore : idx + 1 < bs.length
      · have h27 : StepPC sA (CODE_BASE + BitVec.ofNat 64 (4 * 15)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_BLTU sA .x7 .x11 (BitVec.ofInt 13 (-48))
            (fetch_at sA 27 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-48))) (hcodeA.trans hcodeN) hpcA rfl (by decide))
            (by decide) (fun _ => by rw [hpcA]; decide)
          rw [hx7A, hx11A, hult, if_t (by simp [hmore]), hpcA] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 27) + BitVec.signExtend 64 (BitVec.ofInt 13 (-48)) =
              CODE_BASE + BitVec.ofNat 64 (4 * 15) := by decide
          rw [hdst] at hs; exact hs
        rcases h27 with ⟨sB, hsB, hpcB, hcodeB, hmemB, hcostB, hregB⟩
        obtain ⟨kSub, sFin, hrunSub, hpcFin, hx10Fin, hcostSub, hlenFin, hrunsFin⟩ :=
          ih (idx + 1) curVal' curCnt' acc' sB hdropRest (by omega) hmore hc1' hc255' hfl'
            (hcodeB.trans (hcodeA.trans hcodeN)) hpcB
            (by rw [hregB, hregA, if_f (by decide), hx1N])
            (by rw [hregB, hregA, if_f (by decide), hx16N])
            (by rw [hregB, hx7A])
            (by rw [hregB, hx11A])
            (by rw [hregB, hregA, if_f (by decide), hx6N])
            (by rw [hregB, hregA, if_f (by decide), hx28N])
            (by rw [hregB, hregA, if_f (by decide), hx29N])
            (by rw [hregB, hregA, if_f (by decide), hx30N])
            (by rw [hregB, hregA, if_f (by decide), hx31N])
            (by rw [hmemB, hmemA]; exact hinN)
            (by rw [hmemB, hmemA]; exact houtN)
        refine ⟨kSub + 2, sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_⟩
        · rw [show kSub + 2 = (kSub + 1) + 1 by omega, stepN_cons _ _ _ hsA, stepN_cons _ _ _ hsB]; exact hrunSub
        · rw [hcostB, hcostA] at hcostSub
          refine ⟨by have := hcostSub.1; simp at this ⊢; omega,
                  by have := hcostSub.2.1; simp at this ⊢; omega,
                  by have := hcostSub.2.2.1; simp at this ⊢; omega,
                  by have := hcostSub.2.2.2; simp at this ⊢; omega⟩
        · rw [hloopEq]; exact hlenFin
        · rw [hloopEq]; exact hrunsFin
      · -- rest = [] -> fall through to PC 28 (enc_flush)
        have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrestNil
        have h27 : StepPC sA (CODE_BASE + BitVec.ofNat 64 (4 * 28)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_BLTU sA .x7 .x11 (BitVec.ofInt 13 (-48))
            (fetch_at sA 27 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-48))) (hcodeA.trans hcodeN) hpcA rfl (by decide))
            (by decide) (fun h => by rw [hx7A, hx11A, hult] at h; simp [hmore] at h)
          rw [hx7A, hx11A, hult, if_f (by simp [hmore]), hpcA, pc_inc 27 (by decide)] at hs
          exact hs
        rcases h27 with ⟨sB, hsB, hpcB, hcodeB, hmemB, hcostB, hregB⟩
        have haccLt : acc'.length < 511 := by
          simp only [rleEncode255Loop, List.length_append, List.length_singleton] at hfl'; omega
        obtain ⟨sFin, hrunF, hpcFin, hx10Fin, hcostF, hlenFin, hrunsFin⟩ :=
          rv64_enc_flush bs curVal' curCnt' acc' sB haccLt
            (hcodeB.trans (hcodeA.trans hcodeN)) hpcB
            (by rw [hregB, hregA, if_f (by decide), hx1N])
            (by rw [hregB, hregA, if_f (by decide), hx16N])
            (by rw [hregB, hregA, if_f (by decide), hx6N])
            (by rw [hregB, hregA, if_f (by decide), hx28N])
            (by rw [hregB, hregA, if_f (by decide), hx29N])
            (by rw [hregB, hregA, if_f (by decide), hx30N])
            (by rw [hmemB, hmemA]; exact houtN)
        refine ⟨8, sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_⟩
        · rw [show (8 : Nat) = 7 + 1 by rfl, stepN_cons _ _ _ hsA, stepN_cons _ _ _ hsB]; exact hrunF
        · rw [hcostF, hcostB, hcostA]
          refine ⟨by simp only [CostVec.add_alu, List.length_nil]; omega,
                  by simp only [CostVec.add_mem, List.length_nil]; omega,
                  by simp only [CostVec.add_branch, List.length_nil]; omega,
                  by simp only [CostVec.add_mulDiv, List.length_nil]; omega⟩
        · rw [hloopEq]; exact hlenFin
        · rw [hloopEq]; exact hrunsFin
    -- Helper for emit block (PC 20..25 -> PC 26)
    have run_emit_20 : ∀ (sE : MachineState),
        (b == curVal && decide (curCnt < 255)) = false →
        sE.code = loadWords CODE_BASE candidateWords →
        sE.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) →
        sE.mem = s.mem →
        sE.getReg .x1 = HALT_ADDR → sE.getReg .x16 = OUT_BASE →
        sE.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + idx) →
        sE.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) →
        sE.getReg .x6 = BitVec.ofNat 64 curVal.toNat →
        sE.getReg .x13 = BitVec.ofNat 64 b.toNat →
        sE.getReg .x28 = BitVec.ofNat 64 curCnt →
        sE.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) →
        sE.getReg .x30 = BitVec.ofNat 64 acc.length →
        sE.getReg .x31 = 255#64 →
        ∃ stepsE sFin,
          stepN stepsE sE = some sFin ∧ sFin.pc = HALT_ADDR ∧ sFin.getReg .x10 = 0#64 ∧
          sFin.cost.le (sE.cost + { alu := 5 * rest.length + 7, mem := 3 * rest.length + 5, branch := 4 * rest.length + 2, mulDiv := 0 }) ∧
          let finalRuns := rleEncode255Loop curVal curCnt acc (b :: rest)
          readDword sFin.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
          ∀ j (hj : j < finalRuns.length),
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
      intro sE hcondF hcodeE hpcE hmemE hx1E hx16E hx7E hx11E hx6E hx13E hx28E hx29E hx30E hx31E
      have hloopStep : rleEncode255Loop curVal curCnt acc (b :: rest) =
          rleEncode255Loop b 1 (acc ++ [(curCnt, curVal)]) rest := by
        change (if (b == curVal && decide (curCnt < 255)) = true then
          rleEncode255Loop curVal (curCnt + 1) acc rest
        else
          rleEncode255Loop b 1 (acc ++ [(curCnt, curVal)]) rest) = _
        simp [hcondF]
      have haccLt : acc.length < 511 := by
        have h1 := rleEncode255Loop_length_ge b 1 (acc ++ [(curCnt, curVal)]) rest
        rw [← hloopStep] at h1; simp only [List.length_append, List.length_singleton] at h1; omega
      have ha0 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 0#12 =
          OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length)) := by
        rw [add_imm_zero]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      have ha1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 8#12 =
          OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length)) := by
        have hse : BitVec.signExtend 64 8#12 = 8#64 := rfl
        rw [hse, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      -- 20: SD x29, x28, 0
      have h20 : StepMem sE (writeDword sE.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
          (CODE_BASE + BitVec.ofNat 64 (4 * 21)) { mem := 1 } := by
        apply mk_step_mem
        have hs := step_SD sE .x29 .x28 0#12 (fetch_at sE 20 (.SD .x29 .x28 0#12) hcodeE hpcE rfl (by decide))
          (by rw [hx29E, ha0]; exact out_valid_dword (1 + 2 * acc.length) (by omega))
        rw [hx29E, hx28E, ha0, hpcE, pc_inc 20 (by decide)] at hs; exact hs
      rcases h20 with ⟨e1, he1, hpce1, hcodee1, hmeme1, hcoste1, hrege1⟩
      -- 21: SD x29, x6, 8
      have h21 : StepMem e1 (writeDword e1.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat))
          (CODE_BASE + BitVec.ofNat 64 (4 * 22)) { mem := 1 } := by
        apply mk_step_mem
        have hs := step_SD e1 .x29 .x6 8#12 (fetch_at e1 21 (.SD .x29 .x6 8#12) (hcodee1.trans hcodeE) hpce1 rfl (by decide))
          (by rw [hrege1, hx29E, ha1]; exact out_valid_dword (2 + 2 * acc.length) (by omega))
        rw [hrege1, hx29E, hrege1, hx6E, ha1, hpce1, pc_inc 21 (by decide)] at hs; exact hs
      rcases h21 with ⟨e2, he2, hpce2, hcodee2, hmeme2, hcoste2, hrege2⟩
      -- 22: ADDI x29, x29, 16
      have h22 : StepReg e2 .x29 (OUT_BASE + BitVec.ofNat 64 (8 + 16 * (acc.length + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 23)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e2 .x29 .x29 16#12 (fetch_at e2 22 (.ADDI .x29 .x29 16#12) (hcodee2.trans (hcodee1.trans hcodeE)) hpce2 rfl (by decide))
        rw [hrege2, hrege1, hx29E, hpce2, pc_inc 22 (by decide)] at hs
        have hv : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 16#12 =
            OUT_BASE + BitVec.ofNat 64 (8 + 16 * (acc.length + 1)) := by
          have h16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
          rw [h16, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h22 with ⟨e3, he3, hpce3, hcodee3, hmeme3, hcoste3, hrege3⟩
      -- 23: ADDI x30, x30, 1
      have h23 : StepReg e3 .x30 (BitVec.ofNat 64 (acc.length + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 24)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e3 .x30 .x30 1#12 (fetch_at e3 23 (.ADDI .x30 .x30 1#12) (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE))) hpce3 rfl (by decide))
        rw [hrege3, if_f (by decide), hrege2, hrege1, hx30E, hpce3, pc_inc 23 (by decide)] at hs
        have hv : BitVec.ofNat 64 acc.length + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (acc.length + 1) := by
          have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
          rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h23 with ⟨e4, he4, hpce4, hcodee4, hmeme4, hcoste4, hrege4⟩
      -- 24: ADDI x6, x13, 0
      have h24 : StepReg e4 .x6 (BitVec.ofNat 64 b.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 25)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e4 .x6 .x13 0#12 (fetch_at e4 24 (.ADDI .x6 .x13 0#12) (hcodee4.trans (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE)))) hpce4 rfl (by decide))
        rw [hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx13E, add_imm_zero, hpce4, pc_inc 24 (by decide)] at hs
        exact hs
      rcases h24 with ⟨e5, he5, hpce5, hcodee5, hmeme5, hcoste5, hrege5⟩
      -- 25: ADDI x28, x0, 1
      have h25 : StepReg e5 .x28 (BitVec.ofNat 64 1) (CODE_BASE + BitVec.ofNat 64 (4 * 26)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e5 .x28 .x0 1#12 (fetch_at e5 25 (.ADDI .x28 .x0 1#12) (hcodee5.trans (hcodee4.trans (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE))))) hpce5 rfl (by decide))
        rw [MachineState.getReg_x0, hpce5, pc_inc 25 (by decide)] at hs
        have h1 : 0#64 + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
        rw [h1] at hs; exact hs
      rcases h25 with ⟨e6, he6, hpce6, hcodee6, hmeme6, hcoste6, hrege6⟩
      have hmemE6 : e6.mem = writeDword (writeDword s.mem
          (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
          (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat) := by
        rw [hmeme6, hmeme5, hmeme4, hmeme3, hmeme2, hmeme1, hmemE]
      have hinE6 : ∀ k (hk : k < bs.length), readByte e6.mem (IN_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec := by
        intro k hk
        rw [hmemE6]
        unfold readByte
        have hi : IN_BASE.toNat = 0x40000000 := rfl
        have ho : OUT_BASE.toNat = 0x40004000 := rfl
        have hd : ∀ off ≤ 1024, ∀ m0 v0,
            writeDword m0 (OUT_BASE + BitVec.ofNat 64 (8 * off)) v0 (IN_BASE + BitVec.ofNat 64 (8 + k)) =
              m0 (IN_BASE + BitVec.ofNat 64 (8 + k)) := by
          intro off hoff m0 v0
          have hne : ∀ t : Nat, t < 8 → IN_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 t := by
            intro t ht heq
            have hn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho] at hn; omega
          have h0 : IN_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 * off) := by
            intro heq; have hn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho] at hn; omega
          simp only [writeDword, writeByte, h0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
                     hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte]
        rw [hd (2 + 2 * acc.length) (by omega), hd (1 + 2 * acc.length) (by omega)]
        exact hinMem k hk
      have houtE6 : ∀ j (hj : j < (acc ++ [(curCnt, curVal)]).length),
          readDword e6.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 ((acc ++ [(curCnt, curVal)])[j]'hj).1 ∧
          readDword e6.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 ((acc ++ [(curCnt, curVal)])[j]'hj).2.toNat := by
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        have houtDisj : ∀ a b : Nat, a ≤ 1024 → b ≤ 1024 → a ≠ b →
            (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ 2 ^ 64 ∧
            (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ 2 ^ 64 ∧
            ((OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat ∨
             (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat) := by
          intro a b ha hb hne
          have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]
          refine ⟨by omega, by omega, ?_⟩
          by_cases h : a < b
          · left; omega
          · right; omega
        have hj1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j)) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        have hj2 : OUT_BASE + BitVec.ofNat 64 (16 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j)) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        rw [hmemE6, hj1, hj2]
        by_cases hlt : j < acc.length
        · have d1a := houtDisj (2 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
          have d1b := houtDisj (2 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
          have d2a := houtDisj (1 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
          have d2b := houtDisj (1 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
          rw [readDword_writeDword_disjoint _ _ _ _ d1a.1 d1a.2.1 d1a.2.2,
              readDword_writeDword_disjoint _ _ _ _ d2a.1 d2a.2.1 d2a.2.2,
              readDword_writeDword_disjoint _ _ _ _ d1b.1 d1b.2.1 d1b.2.2,
              readDword_writeDword_disjoint _ _ _ _ d2b.1 d2b.2.1 d2b.2.2,
              ← hj1, ← hj2, List.getElem_append_left hlt]
          exact houtMem j hlt
        · have hjeq : j = acc.length := by omega
          subst hjeq
          have d12 := houtDisj (2 + 2 * acc.length) (1 + 2 * acc.length) (by omega) (by omega) (by omega)
          rw [readDword_writeDword_disjoint _ _ _ _ d12.1 d12.2.1 d12.2.2,
              readDword_writeDword_same, readDword_writeDword_same]
          simp
      obtain ⟨kN, sFin, hrunN, hpcFin, hx10Fin, hcostN, hlenFin, hrunsFin⟩ :=
        finish_from_26 e6 b 1 (acc ++ [(curCnt, curVal)]) (by decide) (by decide)
          (by rw [← hloopStep]; exact hfinalLe) hloopStep
          (hcodee6.trans (hcodee5.trans (hcodee4.trans (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE))))))
          hpce6
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx1E])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx16E])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx7E])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx11E])
          (by rw [hrege6, if_f (by decide), hrege5, if_t rfl])
          (by rw [hrege6, if_t rfl])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_t rfl]; simp)
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_t rfl]; simp)
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx31E])
          hinE6 houtE6
      refine ⟨kN + 6, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
      · rw [show kN + 6 = (((((kN + 1) + 1) + 1) + 1) + 1) + 1 by omega,
            stepN_cons _ _ _ he1, stepN_cons _ _ _ he2, stepN_cons _ _ _ he3,
            stepN_cons _ _ _ he4, stepN_cons _ _ _ he5, stepN_cons _ _ _ he6]
        exact hrunN
      · rw [hcoste6, hcoste5, hcoste4, hcoste3, hcoste2, hcoste1] at hcostN
        refine ⟨by have := hcostN.1; simp at this ⊢; omega,
                by have := hcostN.2.1; simp at this ⊢; omega,
                by have := hcostN.2.2.1; simp at this ⊢; omega,
                by have := hcostN.2.2.2; simp at this ⊢; omega⟩
    -- 16: BNE x13, x6, enc_emit(20) (delta = +16)
    have hx13_1 : s1.getReg .x13 = BitVec.ofNat 64 b.toNat := by rw [hreg1, if_t rfl]
    have hx6_1 : s1.getReg .x6 = BitVec.ofNat 64 curVal.toNat := by rw [hreg1, if_f (by decide), hx6]
    by_cases hbeq : b = curVal
    · subst hbeq
      have h16 : StepPC s1 (CODE_BASE + BitVec.ofNat 64 (4 * 17)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BNE s1 .x13 .x6 16#13
          (fetch_at s1 16 (.BNE .x13 .x6 16#13) (hcode1.trans hcode) hpc1 rfl (by decide))
          (by decide) (fun h => by rw [hx13_1, hx6_1] at h; simp at h)
        rw [hx13_1, hx6_1, bne_self_eq_false, if_f (by decide), hpc1, pc_inc 16 (by decide)] at hs
        exact hs
      rcases h16 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
      -- 17: BEQ x28, x31, enc_emit(20) (delta = +12)
      have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 curCnt := by rw [hreg2, hreg1, if_f (by decide), hx28]
      have hx31_2 : s2.getReg .x31 = 255#64 := by rw [hreg2, hreg1, if_f (by decide), hx31]
      by_cases hfull : curCnt = 255
      · have h17 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 20)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_BEQ s2 .x28 .x31 12#13
            (fetch_at s2 17 (.BEQ .x28 .x31 12#13) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
            (by decide) (fun _ => by rw [hpc2]; decide)
          rw [hx28_2, hx31_2, hfull] at hs
          have heq255 : (BitVec.ofNat 64 255 == 255#64) = true := rfl
          rw [heq255, if_t rfl, hpc2] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 17) + BitVec.signExtend 64 12#13 =
              CODE_BASE + BitVec.ofNat 64 (4 * 20) := by decide
          rw [hdst] at hs; exact hs
        rcases h17 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
        obtain ⟨kE, sFin, hrunE, hpcFin, hx10Fin, hcostE, hlenFin, hrunsFin⟩ :=
          run_emit_20 s3 (by simp [hfull]) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3
            (hmem3.trans (hmem2.trans hmem1))
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx1])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx16])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx7])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx11])
            (by rw [hreg3, hreg2, hx6_1])
            (by rw [hreg3, hreg2, hx13_1])
            (by rw [hreg3, hx28_2])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx29])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx30])
            (by rw [hreg3, hx31_2])
        refine ⟨kE + 3, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
        · rw [show kE + 3 = ((kE + 1) + 1) + 1 by omega, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3]
          exact hrunE
        · rw [hcost3, hcost2, hcost1] at hcostE
          simp only [List.length_cons]
          refine ⟨by have := hcostE.1; simp at this ⊢; omega,
                  by have := hcostE.2.1; simp at this ⊢; omega,
                  by have := hcostE.2.2.1; simp at this ⊢; omega,
                  by have := hcostE.2.2.2; simp at this ⊢; omega⟩
      · -- Extend current run: 17 (not taken), 18 (curCnt += 1), 19 (JAL 26)
        have hlt255 : curCnt < 255 := by omega
        have hne255 : (BitVec.ofNat 64 curCnt == 255#64) = false := by
          apply beq_false_of_ne; intro h
          have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
        have h17 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 18)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_BEQ s2 .x28 .x31 12#13
            (fetch_at s2 17 (.BEQ .x28 .x31 12#13) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
            (by decide) (fun h => by rw [hx28_2, hx31_2, hne255] at h; cases h)
          rw [hx28_2, hx31_2, hne255, if_f (by decide), hpc2, pc_inc 17 (by decide)] at hs
          exact hs
        rcases h17 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
        -- 18: ADDI x28, x28, 1
        have h18 : StepReg s3 .x28 (BitVec.ofNat 64 (curCnt + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 19)) { alu := 1 } := by
          apply mk_step_reg (by decide)
          have hs := step_ADDI s3 .x28 .x28 1#12 (fetch_at s3 18 (.ADDI .x28 .x28 1#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
          rw [hreg3, hx28_2, hpc3, pc_inc 18 (by decide)] at hs
          have hv : BitVec.ofNat 64 curCnt + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (curCnt + 1) := by
            have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
            rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hv] at hs; exact hs
        rcases h18 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
        -- 19: JAL x0, enc_next(26) (delta = +28)
        have h19 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 26)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_JAL s4 .x0 28#21
            (fetch_at s4 19 (.JAL .x0 28#21) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode)))) hpc4 rfl (by decide))
            (by decide) (by rw [hpc4]; decide)
          rw [MachineState.setReg_x0, hpc4] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 19) + BitVec.signExtend 64 28#21 =
              CODE_BASE + BitVec.ofNat 64 (4 * 26) := by decide
          rw [hdst] at hs; exact hs
        rcases h19 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
        have hloopStep : rleEncode255Loop b curCnt acc (b :: rest) =
            rleEncode255Loop b (curCnt + 1) acc rest := by
          change (if (b == b && decide (curCnt < 255)) = true then
            rleEncode255Loop b (curCnt + 1) acc rest
          else
            rleEncode255Loop b 1 (acc ++ [(curCnt, b)]) rest) = _
          simp [hlt255]
        obtain ⟨kN, sFin, hrunN, hpcFin, hx10Fin, hcostN, hlenFin, hrunsFin⟩ :=
          finish_from_26 s5 b (curCnt + 1) acc (by omega) (by omega)
            (by rw [← hloopStep]; exact hfinalLe) hloopStep
            (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode))))) hpc5
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx1])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx16])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx7])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx11])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hx6_1])
            (by rw [hreg5, hreg4, if_t rfl])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx29])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx30])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hx31_2])
            (by rw [hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinMem)
            (by rw [hmem5, hmem4, hmem3, hmem2, hmem1]; exact houtMem)
        refine ⟨kN + 5, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
        · rw [show kN + 5 = ((((kN + 1) + 1) + 1) + 1) + 1 by omega,
              stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
              stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5]
          exact hrunN
        · rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostN
          simp only [List.length_cons]
          refine ⟨by have := hcostN.1; simp at this ⊢; omega,
                  by have := hcostN.2.1; simp at this ⊢; omega,
                  by have := hcostN.2.2.1; simp at this ⊢; omega,
                  by have := hcostN.2.2.2; simp at this ⊢; omega⟩
    · -- b ≠ curVal -> BNE taken directly to PC 20
      have hneW : (BitVec.ofNat 64 b.toNat != BitVec.ofNat 64 curVal.toNat) = true := by
        simp only [bne_iff_ne]
        intro heq
        apply hbeq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have hn := congrArg BitVec.toNat heq
        have hb1 := b.toNat_lt; have hb2 := curVal.toNat_lt
        simp only [BitVec.toNat_ofNat] at hn
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn; exact hn
      have h16 : StepPC s1 (CODE_BASE + BitVec.ofNat 64 (4 * 20)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BNE s1 .x13 .x6 16#13
          (fetch_at s1 16 (.BNE .x13 .x6 16#13) (hcode1.trans hcode) hpc1 rfl (by decide))
          (by decide) (fun _ => by rw [hpc1]; decide)
        rw [hx13_1, hx6_1, hneW, if_t rfl, hpc1] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 16) + BitVec.signExtend 64 16#13 =
            CODE_BASE + BitVec.ofNat 64 (4 * 20) := by decide
        rw [hdst] at hs; exact hs
      rcases h16 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
      have hbqF : (b == curVal) = false := beq_false_of_ne hbeq
      obtain ⟨kE, sFin, hrunE, hpcFin, hx10Fin, hcostE, hlenFin, hrunsFin⟩ :=
        run_emit_20 s2 (by simp [hbqF]) (hcode2.trans (hcode1.trans hcode)) hpc2
          (hmem2.trans hmem1)
          (by rw [hreg2, hreg1, if_f (by decide), hx1])
          (by rw [hreg2, hreg1, if_f (by decide), hx16])
          (by rw [hreg2, hreg1, if_f (by decide), hx7])
          (by rw [hreg2, hreg1, if_f (by decide), hx11])
          (by rw [hreg2, hreg1, if_f (by decide), hx6])
          (by rw [hreg2, hreg1, if_t rfl])
          (by rw [hreg2, hreg1, if_f (by decide), hx28])
          (by rw [hreg2, hreg1, if_f (by decide), hx29])
          (by rw [hreg2, hreg1, if_f (by decide), hx30])
          (by rw [hreg2, hreg1, if_f (by decide), hx31])
      refine ⟨kE + 2, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
      · rw [show kE + 2 = (kE + 1) + 1 by omega, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2]
        exact hrunE
      · rw [hcost2, hcost1] at hcostE
        simp only [List.length_cons]
        refine ⟨by have := hcostE.1; simp at this ⊢; omega,
                by have := hcostE.2.1; simp at this ⊢; omega,
                by have := hcostE.2.2.1; simp at this ⊢; omega,
                by have := hcostE.2.2.2; simp at this ⊢; omega⟩

private theorem rv64_encode_exec (bs : List UInt8) (runs : List (Nat × UInt8))
    (hlen : bs.length ≤ 511) (hrunsLen : runs.length ≤ 511)
    (hrb : ∀ r ∈ runs, r.1 < 256) (henc : rleEncode255 bs = runs) :
    ∃ steps s',
      stepN steps (initExtRelateState rleRelateSpec candidateWords false (.bytes bs)) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (max bs.length runs.length)) ∧
      decodeExtRelateOut rleRelateSpec false s' = some (0#64, some (runsToV3Val runs)) := by
  let s0 := initExtRelateState rleRelateSpec candidateWords false (.bytes bs)
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by change CODE_BASE = CODE_BASE + 0#64; simp
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx12_0 : s0.getReg .x12 = 0#64 := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE (packBytesToU64 bs) := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hlenRd : readDword s0.mem IN_BASE = BitVec.ofNat 64 bs.length := by
    rw [hmem0]
    have h0 := readDword_initMemWords IN_BASE (packBytesToU64 bs) 0 (by simp [packBytesToU64]) (by
      unfold packBytesToU64; simp only [List.length_cons, packChunksLE_len]; omega)
    simpa [packBytesToU64] using h0
  -- 0: BNE x12, x0, decode_entry(34) -> not taken since x12 == 0
  have h0 : StepPC s0 (CODE_BASE + BitVec.ofNat 64 (4 * 1)) { branch := 1 } := by
    apply mk_step_pc
    have hs := step_BNE s0 .x12 .x0 136#13
      (fetch_at s0 0 (.BNE .x12 .x0 136#13) hcode0 hpc0 rfl (by decide))
      (by decide) (fun h => by rw [hx12_0, MachineState.getReg_x0] at h; simp at h)
    rw [hx12_0, MachineState.getReg_x0, bne_self_eq_false, if_f (by decide), hpc0, pc_inc 0 (by decide)] at hs
    exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 1: LD x5, x10, 0
  have h1 : StepReg s1 .x5 (BitVec.ofNat 64 bs.length) (CODE_BASE + BitVec.ofNat 64 (4 * 2)) { mem := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_LD s1 .x5 .x10 0#12
      (fetch_at s1 1 (.LD .x5 .x10 0#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hreg1, hx10_0, add_imm_zero]; simpa using in_valid_dword 0 (by omega))
    rw [hreg1, hx10_0, add_imm_zero, hmem1, hlenRd, hpc1, pc_inc 1 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  cases bs with
  | nil =>
    have hrunsNil : runs = [] := by simpa [rleEncode255] using henc.symm
    subst hrunsNil
    -- 2: BNE x5, x0, enc_nonempty(6) -> not taken
    have h2 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 3)) { branch := 1 } := by
      apply mk_step_pc
      have hs := step_BNE s2 .x5 .x0 16#13
        (fetch_at s2 2 (.BNE .x5 .x0 16#13) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
        (by decide) (fun h => by rw [hreg2, if_t rfl, MachineState.getReg_x0] at h; simp at h)
      rw [hreg2, if_t rfl, MachineState.getReg_x0] at hs
      have hb0 : (BitVec.ofNat 64 ([] : List UInt8).length != 0#64) = false := rfl
      rw [hb0, if_f (by decide), hpc2, pc_inc 2 (by decide)] at hs; exact hs
    rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    -- 3: SD x16, x0, 0
    have h3 : StepMem s3 (writeDword s3.mem OUT_BASE 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 4)) { mem := 1 } := by
      apply mk_step_mem
      have hs := step_SD s3 .x16 .x0 0#12
        (fetch_at s3 3 (.SD .x16 .x0 0#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
        (by rw [hreg3, hreg2, if_f (by decide), hreg1, hx16_0, add_imm_zero]; simpa using out_valid_dword 0 (by omega))
      rw [hreg3, hreg2, if_f (by decide), hreg1, hx16_0, add_imm_zero, MachineState.getReg_x0, hpc3, pc_inc 3 (by decide)] at hs
      exact hs
    rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
    -- 4: ADDI x10, x0, 0
    have h4 : StepReg s4 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 5)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s4 .x10 .x0 0#12
        (fetch_at s4 4 (.ADDI .x10 .x0 0#12) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))) hpc4 rfl (by decide))
      rw [MachineState.getReg_x0, add_imm_zero, hpc4, pc_inc 4 (by decide)] at hs; exact hs
    rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
    -- 5: JALR x0, x1, 0
    have h5 : StepPC s5 HALT_ADDR { branch := 1 } := by
      apply mk_step_pc
      have hx1_5 : s5.getReg .x1 = HALT_ADDR := by
        rw [hreg5, if_f (by decide), hreg4, hreg3, hreg2, if_f (by decide), hreg1, hx1_0]
      have hs := step_JALR s5 .x0 .x1 0#12
        (fetch_at s5 5 (.JALR .x0 .x1 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))) hpc5 rfl (by decide))
        (by rw [hx1_5, add_imm_zero]; decide)
      have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
      rw [hx1_5, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
    rcases h5 with ⟨s6, hs6, hpc6, _, hmem6, hcost6, hreg6⟩
    refine ⟨6, s6, ?_, hpc6, ?_, ?_⟩
    · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
          stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_one, hs6]
    · rw [hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0, candidateCostBound_eval]
      simp [CostVec.le]
    · exact decodeV3RelateOut_rle_enc s6 [] (by rw [hreg6, hreg5, if_t rfl])
        (decodeExtValFromMemAux_runs s6.mem [] (by decide) (fun _ h => by cases h)
          (by rw [hmem6, hmem5, hmem4, readDword_writeDword_same]; rfl) (fun _ hj => by cases hj))
  | cons b0 rest0 =>
    have hne0 : (BitVec.ofNat 64 (b0 :: rest0).length != 0#64) = true := by
      simp only [bne_iff_ne]; intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons] at hn hlen; omega
    -- 2: BNE x5, x0, enc_nonempty(6) (delta = +16)
    have h2 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 6)) { branch := 1 } := by
      apply mk_step_pc
      have hs := step_BNE s2 .x5 .x0 16#13
        (fetch_at s2 2 (.BNE .x5 .x0 16#13) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
        (by decide) (fun _ => by rw [hpc2]; decide)
      rw [hreg2, if_t rfl, MachineState.getReg_x0, hne0, if_t rfl, hpc2] at hs
      have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 2) + BitVec.signExtend 64 16#13 =
          CODE_BASE + BitVec.ofNat 64 (4 * 6) := by decide
      rw [hdst] at hs; exact hs
    rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    -- 6: ADDI x7, x10, 8
    have h6 : StepReg s3 .x7 (IN_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 7)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s3 .x7 .x10 8#12 (fetch_at s3 6 (.ADDI .x7 .x10 8#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
      rw [hreg3, hreg2, if_f (by decide), hreg1, hx10_0, hpc3, pc_inc 6 (by decide)] at hs
      have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
      rw [h8] at hs; exact hs
    rcases h6 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
    -- 7: ADD x11, x7, x5
    have h7 : StepReg s4 .x11 (IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length)) (CODE_BASE + BitVec.ofNat 64 (4 * 8)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADD s4 .x11 .x7 .x5 (fetch_at s4 7 (.ADD .x11 .x7 .x5) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))) hpc4 rfl (by decide))
      rw [hreg4, if_t rfl, hreg4, if_f (by decide), hreg3, hreg2, if_t rfl, hpc4, pc_inc 7 (by decide)] at hs
      have hv : IN_BASE + BitVec.ofNat 64 8 + BitVec.ofNat 64 (b0 :: rest0).length =
          IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hv] at hs; exact hs
    rcases h7 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
    -- 8: LBU x6, x7, 0
    have h8 : StepReg s5 .x6 (BitVec.ofNat 64 b0.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 9)) { mem := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_LBU s5 .x6 .x7 0#12 (fetch_at s5 8 (.LBU .x6 .x7 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))) hpc5 rfl (by decide))
        (by rw [hreg5, if_f (by decide), hreg4, if_t rfl, add_imm_zero]; exact in_valid_byte 8 (by decide))
      rw [hreg5, if_f (by decide), hreg4, if_t rfl, add_imm_zero, hmem5, hmem4, hmem3, hmem2, hmem1, hmem0,
          show IN_BASE + BitVec.ofNat 64 8 = IN_BASE + BitVec.ofNat 64 (8 + 0) by rfl,
          readByte_initMemWords_packBytesToU64 (b0 :: rest0) (by omega) 0 (by simp), hpc5, pc_inc 8 (by decide)] at hs
      simp only [List.getElem_cons_zero] at hs
      have hze : BitVec.zeroExtend 64 b0.toBitVec = BitVec.ofNat 64 b0.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hze] at hs; exact hs
    rcases h8 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
    -- 9: ADDI x28, x0, 1
    have h9 : StepReg s6 .x28 (BitVec.ofNat 64 1) (CODE_BASE + BitVec.ofNat 64 (4 * 10)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s6 .x28 .x0 1#12 (fetch_at s6 9 (.ADDI .x28 .x0 1#12) (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))) hpc6 rfl (by decide))
      rw [MachineState.getReg_x0, hpc6, pc_inc 9 (by decide)] at hs
      have h1 : 0#64 + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
      rw [h1] at hs; exact hs
    rcases h9 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
    -- 10: ADDI x7, x7, 1
    have h10 : StepReg s7 .x7 (IN_BASE + BitVec.ofNat 64 (8 + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 11)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s7 .x7 .x7 1#12 (fetch_at s7 10 (.ADDI .x7 .x7 1#12) (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))))) hpc7 rfl (by decide))
      rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl, hpc7, pc_inc 10 (by decide)] at hs
      have h9v : IN_BASE + BitVec.ofNat 64 8 + BitVec.signExtend 64 1#12 = IN_BASE + BitVec.ofNat 64 (8 + 1) := by decide
      rw [h9v] at hs; exact hs
    rcases h10 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
    -- 11: ADDI x29, x16, 8
    have h11 : StepReg s8 .x29 (OUT_BASE + BitVec.ofNat 64 (8 + 16 * 0)) (CODE_BASE + BitVec.ofNat 64 (4 * 12)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s8 .x29 .x16 8#12 (fetch_at s8 11 (.ADDI .x29 .x16 8#12) (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))))) hpc8 rfl (by decide))
      rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide),
          hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx16_0, hpc8, pc_inc 11 (by decide)] at hs
      have h8v : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 + 16 * 0) := rfl
      rw [h8v] at hs; exact hs
    rcases h11 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
    -- 12: ADDI x30, x0, 0
    have h12 : StepReg s9 .x30 (BitVec.ofNat 64 0) (CODE_BASE + BitVec.ofNat 64 (4 * 13)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s9 .x30 .x0 0#12 (fetch_at s9 12 (.ADDI .x30 .x0 0#12) (hcode9.trans (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))))))) hpc9 rfl (by decide))
      rw [MachineState.getReg_x0, add_imm_zero, hpc9, pc_inc 12 (by decide)] at hs; exact hs
    rcases h12 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
    -- 13: ADDI x31, x0, 255
    have h13 : StepReg s10 .x31 255#64 (CODE_BASE + BitVec.ofNat 64 (4 * 14)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s10 .x31 .x0 255#12 (fetch_at s10 13 (.ADDI .x31 .x0 255#12) (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))))))) hpc10 rfl (by decide))
      rw [MachineState.getReg_x0, hpc10, pc_inc 13 (by decide)] at hs
      have h255 : 0#64 + BitVec.signExtend 64 255#12 = 255#64 := rfl
      rw [h255] at hs; exact hs
    rcases h13 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
    have hcode11_eq : s11.code = loadWords CODE_BASE candidateWords :=
      hcode11.trans (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))))))))
    have hmem11_eq : s11.mem = initMemWords IN_BASE (packBytesToU64 (b0 :: rest0)) :=
      hmem11.trans (hmem10.trans (hmem9.trans (hmem8.trans (hmem7.trans (hmem6.trans (hmem5.trans (hmem4.trans (hmem3.trans (hmem2.trans (hmem1.trans hmem0))))))))))
    have hcost11_eq : s11.cost = { alu := 7, mem := 2, branch := 2, mulDiv := 0 } := by
      rw [hcost11, hcost10, hcost9, hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0]; rfl
    have hult14 : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + 1)) (IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length)) =
        decide (1 < (b0 :: rest0).length) := by
      unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
    have hx7_11 : s11.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 1) := by
      rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl]
    have hx11_11 : s11.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length) := by
      rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide),
          hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl]
    -- 14: BGEU x7, x11, enc_flush(28) (delta = +56)
    cases rest0 with
    | nil =>
      have h14 : StepPC s11 (CODE_BASE + BitVec.ofNat 64 (4 * 28)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BGEU s11 .x7 .x11 56#13
          (fetch_at s11 14 (.BGEU .x7 .x11 56#13) hcode11_eq hpc11 rfl (by decide))
          (by decide) (fun _ => by rw [hpc11]; decide)
        rw [hx7_11, hx11_11, hult14] at hs
        simp only [List.length_singleton, Nat.lt_irrefl, decide_false, Bool.not_false, ↓reduceIte, hpc11] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 14) + BitVec.signExtend 64 56#13 =
            CODE_BASE + BitVec.ofNat 64 (4 * 28) := by decide
        rw [hdst] at hs; exact hs
      rcases h14 with ⟨s12, hs12, hpc12, hcode12, _, hcost12, hreg12⟩
      obtain ⟨sFin, hrunF, hpcFin, hx10Fin, hcostF, hlenFin, hrunsFin⟩ :=
        rv64_enc_flush [b0] b0 1 [] s12 (by decide) (hcode12.trans hcode11_eq) hpc12
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx1_0])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx16_0])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl]; rfl)
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_t rfl]; rfl)
          (fun _ hj => by cases hj)
      have hrunsEq : [(1, b0)] = runs := by simpa [rleEncode255, rleEncode255Loop] using henc
      refine ⟨18, sFin, ?_, hpcFin, ?_, ?_⟩
      · rw [show (18 : Nat) = (((((((((((6 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
            stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
            stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11, stepN_cons _ _ _ hs12]
        exact hrunF
      · rw [hcostF, hcost12, hcost11_eq, candidateCostBound_eval]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
        have h1sz : 1 ≤ max ([b0] : List UInt8).length runs.length := Nat.le_max_left _ _
        refine ⟨by omega, by omega, by omega, by omega⟩
      · rw [List.nil_append, hrunsEq] at hlenFin hrunsFin
        exact decodeV3RelateOut_rle_enc sFin runs hx10Fin
          (decodeExtValFromMemAux_runs sFin.mem runs hrunsLen hrb hlenFin (fun j hj => by
            have e1 : 8 * (1 + 2 * j) = 8 + 16 * j := by omega
            have e2 : 8 * (2 + 2 * j) = 16 + 16 * j := by omega
            rw [e1, e2]; exact hrunsFin j hj))
    | cons b1 rest1 =>
      have h14 : StepPC s11 (CODE_BASE + BitVec.ofNat 64 (4 * 15)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BGEU s11 .x7 .x11 56#13
          (fetch_at s11 14 (.BGEU .x7 .x11 56#13) hcode11_eq hpc11 rfl (by decide))
          (by decide) (fun h => by rw [hx7_11, hx11_11, hult14] at h; simp at h)
        rw [hx7_11, hx11_11, hult14] at hs
        have hlt1 : 1 < (b0 :: b1 :: rest1).length := by simp
        simp only [hlt1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc11, pc_inc 14 (by decide)] at hs
        exact hs
      rcases h14 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
      have hloopRuns : rleEncode255Loop b0 1 [] (b1 :: rest1) = runs := henc
      obtain ⟨kL, sFin, hrunL, hpcFin, hx10Fin, hcostL, hlenFin, hrunsFin⟩ :=
        rv64_enc_loop (b0 :: b1 :: rest1) (by omega) (b1 :: rest1) 1 b0 1 [] s12 rfl (by decide) (by simp)
          (by decide) (by decide) (by rw [hloopRuns]; exact hrunsLen)
          (hcode12.trans hcode11_eq) hpc12
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx1_0])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx16_0])
          (by rw [hreg12, hx7_11])
          (by rw [hreg12, hx11_11])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl]; rfl)
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_t rfl]; rfl)
          (by rw [hreg12, hreg11, if_t rfl])
          (by rw [hmem12, hmem11_eq]; exact readByte_initMemWords_packBytesToU64 (b0 :: b1 :: rest1) (by omega))
          (fun _ hj => by cases hj)
      refine ⟨kL + 12, sFin, ?_, hpcFin, ?_, ?_⟩
      · rw [show kL + 12 = (((((((((((kL + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
            stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
            stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11, stepN_cons _ _ _ hs12]
        exact hrunL
      · rw [hcost12, hcost11_eq] at hcostL
        rw [candidateCostBound_eval]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostL ⊢
        have hlenGe : (b1 :: rest1).length + 1 ≤ max (b0 :: b1 :: rest1).length runs.length := by
          have := Nat.le_max_left (b0 :: b1 :: rest1).length runs.length; simp at this ⊢; omega
        refine ⟨by have := hcostL.1; omega,
                by have := hcostL.2.1; omega,
                by have := hcostL.2.2.1; omega,
                by have := hcostL.2.2.2; omega⟩
      · rw [hloopRuns] at hlenFin hrunsFin
        exact decodeV3RelateOut_rle_enc sFin runs hx10Fin
          (decodeExtValFromMemAux_runs sFin.mem runs hrunsLen hrb hlenFin (fun j hj => by
            have e1 : 8 * (1 + 2 * j) = 8 + 16 * j := by omega
            have e2 : 8 * (2 + 2 * j) = 16 + 16 * j := by omega
            rw [e1, e2]; exact hrunsFin j hj))

-- Decode reject epilogue (PC 68..69 -> HALT_ADDR)
private theorem rv64_dec_reject (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 68))
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ s',
      stepN 2 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.cost = s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
  -- 68: ADDI x10, x0, 1
  have h68 : StepReg s .x10 1#64 (CODE_BASE + BitVec.ofNat 64 (4 * 69)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s .x10 .x0 1#12 (fetch_at s 68 (.ADDI .x10 .x0 1#12) hcode hpc rfl (by decide))
    rw [MachineState.getReg_x0, hpc, pc_inc 68 (by decide)] at hs
    have h1 : (0#64 : Word) + BitVec.signExtend 64 1#12 = 1#64 := rfl
    rw [h1] at hs; exact hs
  rcases h68 with ⟨s1, hs1, hpc1, hcode1, _, hcost1, hreg1⟩
  -- 69: JALR x0, x1, 0
  have h69 : StepPC s1 HALT_ADDR { branch := 1 } := by
    apply mk_step_pc
    have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [hreg1, if_f (by decide), hx1]
    have hs := step_JALR s1 .x0 .x1 0#12 (fetch_at s1 69 (.JALR .x0 .x1 0#12) (hcode1.trans hcode) hpc1 rfl (by decide))
      (by rw [hx1_1, add_imm_zero]; decide)
    have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_1, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h69 with ⟨s2, hs2, hpc2, _, _, hcost2, hreg2⟩
  refine ⟨s2, ?_, hpc2, by rw [hreg2, hreg1, if_t rfl], ?_⟩
  · rw [stepN_cons _ _ _ hs1, stepN_one, hs2]
  · rw [hcost2, hcost1]
    cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]

-- Decode done epilogue (PC 65..67 -> HALT_ADDR)
private theorem rv64_dec_done (totalOut : Nat) (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 totalOut) :
    ∃ s',
      stepN 3 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.cost = s.cost + { alu := 1, mem := 1, branch := 1, mulDiv := 0 } ∧
      s'.mem = writeDword s.mem OUT_BASE (BitVec.ofNat 64 totalOut) := by
  -- 65: SD x16, x30, 0
  have h65 : StepMem s (writeDword s.mem OUT_BASE (BitVec.ofNat 64 totalOut))
      (CODE_BASE + BitVec.ofNat 64 (4 * 66)) { mem := 1 } := by
    apply mk_step_mem
    have hs := step_SD s .x16 .x30 0#12 (fetch_at s 65 (.SD .x16 .x30 0#12) hcode hpc rfl (by decide))
      (by rw [hx16, add_imm_zero]; simpa using out_valid_dword 0 (by omega))
    rw [hx16, hx30, add_imm_zero, hpc, pc_inc 65 (by decide)] at hs; exact hs
  rcases h65 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 66: ADDI x10, x0, 0
  have h66 : StepReg s1 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 67)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s1 .x10 .x0 0#12 (fetch_at s1 66 (.ADDI .x10 .x0 0#12) (hcode1.trans hcode) hpc1 rfl (by decide))
    rw [MachineState.getReg_x0, add_imm_zero, hpc1, pc_inc 66 (by decide)] at hs; exact hs
  rcases h66 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 67: JALR x0, x1, 0
  have h67 : StepPC s2 HALT_ADDR { branch := 1 } := by
    apply mk_step_pc
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [hreg2, if_f (by decide), hreg1, hx1]
    have hs := step_JALR s2 .x0 .x1 0#12 (fetch_at s2 67 (.JALR .x0 .x1 0#12) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
      (by rw [hx1_2, add_imm_zero]; decide)
    have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_2, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h67 with ⟨s3, hs3, hpc3, _, hmem3, hcost3, hreg3⟩
  refine ⟨s3, ?_, hpc3, by rw [hreg3, hreg2, if_t rfl], ?_, by rw [hmem3, hmem2, hmem1]⟩
  · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_one, hs3]
  · rw [hcost3, hcost2, hcost1]
    cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]

-- Decode Pass 1 validation loop (PC 44..54 -> PC 55 if valid, else HALT_ADDR with x10 = 1)
private theorem rv64_dec_val_loop (runs : List (Nat × UInt8)) (hrunsLen : runs.length ≤ 511)
    (hrb : ∀ r ∈ runs, r.1 < 256) (rem : List (Nat × UInt8)) :
    ∀ (idx prevVal prevCnt totalOut : Nat) (s : MachineState),
      runs.drop idx = rem →
      idx < runs.length →
      prevVal ≤ 256 → prevCnt ≤ 255 → totalOut ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 44) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) →
      s.getReg .x12 = BitVec.ofNat 64 prevVal →
      s.getReg .x13 = BitVec.ofNat 64 prevCnt →
      s.getReg .x14 = 255#64 →
      s.getReg .x15 = 511#64 →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x30 = BitVec.ofNat 64 totalOut →
      (∀ j (hj : j < runs.length),
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) →
      if validTail prevVal prevCnt totalOut rem = true then
        ∃ steps s',
          stepN steps s = some s' ∧
          s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) ∧
          s'.code = s.code ∧
          s'.mem = s.mem ∧
          s'.cost.le (s.cost + { alu := 4 * rem.length, mem := 2 * rem.length, branch := 5 * rem.length, mulDiv := 0 }) ∧
          s'.getReg .x1 = HALT_ADDR ∧
          s'.getReg .x10 = IN_BASE ∧
          s'.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) ∧
          s'.getReg .x16 = OUT_BASE ∧
          s'.getReg .x30 = BitVec.ofNat 64 (totalOut + expandedLen rem)
      else
        ∃ steps s',
          stepN steps s = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.getReg .x10 = 1#64 ∧
          s'.cost.le (s.cost + { alu := 4 * rem.length, mem := 2 * rem.length, branch := 5 * rem.length, mulDiv := 0 }) := by
  induction rem with
  | nil =>
    intro idx _ _ _ _ hdrop hlt
    have hlen0 : (runs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen0; omega
  | cons hd tl ih =>
    rcases hd with ⟨cnt, val⟩
    intro idx prevVal prevCnt totalOut s hdrop hidxLt hpv hpcnt htot hcode hpc hx1 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx30 hinMem
    have hhdEq : runs[idx]'hidxLt = (cnt, val) := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).1
    have hdropTl : runs.drop (idx + 1) = tl := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).2
    have hcnt256 : cnt < 256 := by
      have hm : runs[idx]'hidxLt ∈ runs := List.getElem_mem hidxLt
      rw [hhdEq] at hm; exact hrb (cnt, val) hm
    have hval256 : val.toNat < 256 := val.toNat_lt
    have ha0 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 0#12 =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) := add_imm_zero _
    have ha1 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 8#12 =
        IN_BASE + BitVec.ofNat 64 (16 + 16 * idx) := by
      have h8 : BitVec.signExtend 64 8#12 = 8#64 := rfl
      rw [h8, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- 44: LD x28, x7, 0
    have h44 : StepReg s .x28 (BitVec.ofNat 64 cnt) (CODE_BASE + BitVec.ofNat 64 (4 * 45)) { mem := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_LD s .x28 .x7 0#12 (fetch_at s 44 (.LD .x28 .x7 0#12) hcode hpc rfl (by decide))
        (by rw [hx7, ha0]; simpa [show 8 * (1 + 2 * idx) = 8 + 16 * idx by omega] using in_valid_dword (1 + 2 * idx) (by omega))
      rw [hx7, ha0, (hinMem idx hidxLt).1, hhdEq, hpc, pc_inc 44 (by decide)] at hs; exact hs
    rcases h44 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- 45: LD x6, x7, 8
    have h45 : StepReg s1 .x6 (BitVec.ofNat 64 val.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 46)) { mem := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_LD s1 .x6 .x7 8#12 (fetch_at s1 45 (.LD .x6 .x7 8#12) (hcode1.trans hcode) hpc1 rfl (by decide))
        (by rw [hreg1, if_f (by decide), hx7, ha1]; simpa [show 8 * (2 + 2 * idx) = 16 + 16 * idx by omega] using in_valid_dword (2 + 2 * idx) (by omega))
      rw [hreg1, if_f (by decide), hx7, ha1, hmem1, (hinMem idx hidxLt).2, hhdEq, hpc1, pc_inc 45 (by decide)] at hs; exact hs
    rcases h45 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
    have hcode2_eq : s2.code = loadWords CODE_BASE candidateWords := hcode2.trans (hcode1.trans hcode)
    have hmem2_eq : s2.mem = s.mem := hmem2.trans hmem1
    have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 cnt := by rw [hreg2, if_f (by decide), hreg1, if_t rfl]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 val.toNat := by rw [hreg2, if_t rfl]
    -- 46: BEQ x28, x0, dec_reject(68) (delta = +88)
    by_cases hcnt0 : cnt = 0
    · subst hcnt0
      have hvtF : validTail prevVal prevCnt totalOut ((0, val) :: tl) = false := by
        simp [validTail]
      rw [hvtF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h46 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 68)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BEQ s2 .x28 .x0 88#13 (fetch_at s2 46 (.BEQ .x28 .x0 88#13) hcode2_eq hpc2 rfl (by decide))
          (by decide) (fun _ => by rw [hpc2]; decide)
        rw [hx28_2, MachineState.getReg_x0] at hs
        have h00 : (BitVec.ofNat 64 0 == 0#64) = true := rfl
        rw [h00, if_t rfl, hpc2] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 46) + BitVec.signExtend 64 88#13 =
            CODE_BASE + BitVec.ofNat 64 (4 * 68) := by decide
        rw [hdst] at hs; exact hs
      rcases h46 with ⟨s3, hs3, hpc3, hcode3, _, hcost3, hreg3⟩
      obtain ⟨sFin, hrunRej, hpcFin, hx10Fin, hcostRej⟩ :=
        rv64_dec_reject s3 (hcode3.trans hcode2_eq) hpc3
          (by rw [hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
      refine ⟨5, sFin, ?_, hpcFin, hx10Fin, ?_⟩
      · rw [show (5 : Nat) = ((2 + 1) + 1) + 1 by rfl,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3]
        exact hrunRej
      · rw [hcostRej, hcost3, hcost2, hcost1]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons]
        exact ⟨by omega, by omega, by omega, by omega⟩
    · have hcnt1 : 1 ≤ cnt := by omega
      have hne0 : (BitVec.ofNat 64 cnt == 0#64) = false := by
        apply beq_false_of_ne; intro h
        have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
      have h46 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 47)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BEQ s2 .x28 .x0 88#13 (fetch_at s2 46 (.BEQ .x28 .x0 88#13) hcode2_eq hpc2 rfl (by decide))
          (by decide) (fun h => by rw [hx28_2, MachineState.getReg_x0, hne0] at h; cases h)
        rw [hx28_2, MachineState.getReg_x0, hne0, if_f (by decide), hpc2, pc_inc 46 (by decide)] at hs; exact hs
      rcases h46 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
      -- 47: ADD x30, x30, x28
      have h47 : StepReg s3 .x30 (BitVec.ofNat 64 (totalOut + cnt)) (CODE_BASE + BitVec.ofNat 64 (4 * 48)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADD s3 .x30 .x30 .x28 (fetch_at s3 47 (.ADD .x30 .x30 .x28) (hcode3.trans hcode2_eq) hpc3 rfl (by decide))
        rw [hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx30, hreg3, hx28_2, hpc3, pc_inc 47 (by decide)] at hs
        have hv : BitVec.ofNat 64 totalOut + BitVec.ofNat 64 cnt = BitVec.ofNat 64 (totalOut + cnt) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h47 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
      have hcode4_eq : s4.code = loadWords CODE_BASE candidateWords := hcode4.trans (hcode3.trans hcode2_eq)
      have hmem4_eq : s4.mem = s.mem := hmem4.trans (hmem3.trans hmem2_eq)
      have hx15_4 : s4.getReg .x15 = 511#64 := by
        rw [hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx15]
      have hx30_4 : s4.getReg .x30 = BitVec.ofNat 64 (totalOut + cnt) := by rw [hreg4, if_t rfl]
      have hult48 : BitVec.ult (511#64 : Word) (BitVec.ofNat 64 (totalOut + cnt)) =
          decide (511 < totalOut + cnt) := by
        unfold BitVec.ult; simp only [BitVec.toNat_ofNat]
        apply decide_eq_decide.mpr; omega
      -- 48: BLTU x15, x30, dec_reject(68) (delta = +80)
      by_cases hovf : 511 < totalOut + cnt
      · have hvtF : validTail prevVal prevCnt totalOut ((cnt, val) :: tl) = false := by
          unfold validTail; simp only [show ¬ (totalOut + cnt ≤ 511) by omega, decide_false, Bool.and_false, Bool.false_and]
        rw [hvtF]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h48 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 68)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_BLTU s4 .x15 .x30 80#13 (fetch_at s4 48 (.BLTU .x15 .x30 80#13) hcode4_eq hpc4 rfl (by decide))
            (by decide) (fun _ => by rw [hpc4]; decide)
          rw [hx15_4, hx30_4, hult48, if_t (by simp [hovf]), hpc4] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 48) + BitVec.signExtend 64 80#13 =
              CODE_BASE + BitVec.ofNat 64 (4 * 68) := by decide
          rw [hdst] at hs; exact hs
        rcases h48 with ⟨s5, hs5, hpc5, hcode5, _, hcost5, hreg5⟩
        obtain ⟨sFin, hrunRej, hpcFin, hx10Fin, hcostRej⟩ :=
          rv64_dec_reject s5 (hcode5.trans hcode4_eq) hpc5
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
        refine ⟨7, sFin, ?_, hpcFin, hx10Fin, ?_⟩
        · rw [show (7 : Nat) = ((((2 + 1) + 1) + 1) + 1) + 1 by rfl,
              stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
              stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5]
          exact hrunRej
        · rw [hcostRej, hcost5, hcost4, hcost3, hcost2, hcost1]
          simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons]
          exact ⟨by omega, by omega, by omega, by omega⟩
      · have htotNext : totalOut + cnt ≤ 511 := by omega
        have h48 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 49)) { branch := 1 } := by
          apply mk_step_pc
          have hs := step_BLTU s4 .x15 .x30 80#13 (fetch_at s4 48 (.BLTU .x15 .x30 80#13) hcode4_eq hpc4 rfl (by decide))
            (by decide) (fun h => by rw [hx15_4, hx30_4, hult48] at h; simp [hovf] at h)
          rw [hx15_4, hx30_4, hult48, if_f (by simp [hovf]), hpc4, pc_inc 48 (by decide)] at hs; exact hs
        rcases h48 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
        have hcode5_eq : s5.code = loadWords CODE_BASE candidateWords := hcode5.trans hcode4_eq
        have hmem5_eq : s5.mem = s.mem := hmem5.trans hmem4_eq
        have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 val.toNat := by
          rw [hreg5, hreg4, if_f (by decide), hreg3, hx6_2]
        have hx12_5 : s5.getReg .x12 = BitVec.ofNat 64 prevVal := by
          rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx12]
        have hneVal : (BitVec.ofNat 64 val.toNat != BitVec.ofNat 64 prevVal) = decide (val.toNat ≠ prevVal) := by
          by_cases heq : val.toNat = prevVal
          · simp [heq]
          · simp only [heq, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
        -- 49: BNE x6, x12, dec_val_ok(51) (delta = +8); 50: BNE x13, x14, dec_reject(68) (delta = +72)
        by_cases hsep : val.toNat ≠ prevVal ∨ prevCnt = 255
        · have hvtStep : validTail prevVal prevCnt totalOut ((cnt, val) :: tl) =
              validTail val.toNat cnt (totalOut + cnt) tl := by
            simp [validTail, hcnt1, htotNext, hsep]
          rw [hvtStep]
          have h51reach : ∃ kPre sOk,
              stepN kPre s5 = some sOk ∧
              sOk.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) ∧
              sOk.code = s5.code ∧
              sOk.mem = s5.mem ∧
              sOk.cost.le (s5.cost + { alu := 0, mem := 0, branch := 2, mulDiv := 0 }) ∧
              (∀ r, sOk.getReg r = s5.getReg r) := by
            by_cases hdiff : val.toNat ≠ prevVal
            · have h49 : StepPC s5 (CODE_BASE + BitVec.ofNat 64 (4 * 51)) { branch := 1 } := by
                apply mk_step_pc
                have hs := step_BNE s5 .x6 .x12 8#13 (fetch_at s5 49 (.BNE .x6 .x12 8#13) hcode5_eq hpc5 rfl (by decide))
                  (by decide) (fun _ => by rw [hpc5]; decide)
                rw [hx6_5, hx12_5, hneVal, if_t (by simp [hdiff]), hpc5] at hs
                have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 49) + BitVec.signExtend 64 8#13 =
                    CODE_BASE + BitVec.ofNat 64 (4 * 51) := by decide
                rw [hdst] at hs; exact hs
              rcases h49 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
              refine ⟨1, s6, by rw [stepN_one, hs6], hpc6, hcode6, hmem6, ?_, hreg6⟩
              rw [hcost6]
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
              exact ⟨by omega, by omega, by omega, by omega⟩
            · have hp255 : prevCnt = 255 := by rcases hsep with h | h; exact absurd h hdiff; exact h
              have h49 : StepPC s5 (CODE_BASE + BitVec.ofNat 64 (4 * 50)) { branch := 1 } := by
                apply mk_step_pc
                have hs := step_BNE s5 .x6 .x12 8#13 (fetch_at s5 49 (.BNE .x6 .x12 8#13) hcode5_eq hpc5 rfl (by decide))
                  (by decide) (fun h => by rw [hx6_5, hx12_5, hneVal] at h; simp [hdiff] at h)
                rw [hx6_5, hx12_5, hneVal, if_f (by simp [hdiff]), hpc5, pc_inc 49 (by decide)] at hs; exact hs
              rcases h49 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
              have hx13_6 : s6.getReg .x13 = 255#64 := by
                rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx13, hp255]
              have hx14_6 : s6.getReg .x14 = 255#64 := by
                rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx14]
              have h50 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 51)) { branch := 1 } := by
                apply mk_step_pc
                have hs := step_BNE s6 .x13 .x14 72#13 (fetch_at s6 50 (.BNE .x13 .x14 72#13) (hcode6.trans hcode5_eq) hpc6 rfl (by decide))
                  (by decide) (fun h => by rw [hx13_6, hx14_6] at h; simp at h)
                rw [hx13_6, hx14_6] at hs
                have hff : ((255#64 : Word) != 255#64) = false := rfl
                rw [hff, if_f (by decide), hpc6, pc_inc 50 (by decide)] at hs; exact hs
              rcases h50 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
              refine ⟨2, s7, by rw [stepN_cons _ _ _ hs6, stepN_one, hs7], hpc7, hcode7.trans hcode6, hmem7.trans hmem6, ?_, fun r => by rw [hreg7, hreg6]⟩
              rw [hcost7, hcost6]
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
              exact ⟨by omega, by omega, by omega, by omega⟩
          rcases h51reach with ⟨kPre, sOk, hrunOk, hpcOk, hcodeOk, hmemOk, hcostOk, hregOk⟩
          have hcodeOk_eq : sOk.code = loadWords CODE_BASE candidateWords := hcodeOk.trans hcode5_eq
          -- 51: ADDI x13, x28, 0
          have h51 : StepReg sOk .x13 (BitVec.ofNat 64 cnt) (CODE_BASE + BitVec.ofNat 64 (4 * 52)) { alu := 1 } := by
            apply mk_step_reg (by decide)
            have hs := step_ADDI sOk .x13 .x28 0#12 (fetch_at sOk 51 (.ADDI .x13 .x28 0#12) hcodeOk_eq hpcOk rfl (by decide))
            rw [hregOk, hreg5, hreg4, if_f (by decide), hreg3, hx28_2, add_imm_zero, hpcOk, pc_inc 51 (by decide)] at hs; exact hs
          rcases h51 with ⟨sA, hsA, hpcA, hcodeA, hmemA, hcostA, hregA⟩
          -- 52: ADDI x12, x6, 0
          have h52 : StepReg sA .x12 (BitVec.ofNat 64 val.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 53)) { alu := 1 } := by
            apply mk_step_reg (by decide)
            have hs := step_ADDI sA .x12 .x6 0#12 (fetch_at sA 52 (.ADDI .x12 .x6 0#12) (hcodeA.trans hcodeOk_eq) hpcA rfl (by decide))
            rw [hregA, if_f (by decide), hregOk, hx6_5, add_imm_zero, hpcA, pc_inc 52 (by decide)] at hs; exact hs
          rcases h52 with ⟨sB, hsB, hpcB, hcodeB, hmemB, hcostB, hregB⟩
          -- 53: ADDI x7, x7, 16
          have h53 : StepReg sB .x7 (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 54)) { alu := 1 } := by
            apply mk_step_reg (by decide)
            have hs := step_ADDI sB .x7 .x7 16#12 (fetch_at sB 53 (.ADDI .x7 .x7 16#12) (hcodeB.trans (hcodeA.trans hcodeOk_eq)) hpcB rfl (by decide))
            rw [hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide),
                hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx7, hpcB, pc_inc 53 (by decide)] at hs
            have hv : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 16#12 =
                IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by
              have h16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
              rw [h16, BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hv] at hs; exact hs
          rcases h53 with ⟨sC, hsC, hpcC, hcodeC, hmemC, hcostC, hregC⟩
          have hcodeC_eq : sC.code = loadWords CODE_BASE candidateWords := hcodeC.trans (hcodeB.trans (hcodeA.trans hcodeOk_eq))
          have hmemC_eq : sC.mem = s.mem := hmemC.trans (hmemB.trans (hmemA.trans (hmemOk.trans hmem5_eq)))
          have hx7_C : sC.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by rw [hregC, if_t rfl]
          have hx11_C : sC.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
            rw [hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide),
                hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx11]
          have hult54 : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) =
              decide (idx + 1 < runs.length) := by
            unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
          have htlLen : tl.length = runs.length - (idx + 1) := by rw [← hdropTl, List.length_drop]
          have hpreStep : stepN ((5 + kPre) + 3) s = some sC := by
            have h5s : stepN 5 s = some s5 := by
              rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4, stepN_one, hs5]
            have h3s : stepN 3 sOk = some sC := by
              rw [stepN_cons _ _ _ hsA, stepN_cons _ _ _ hsB, stepN_one, hsC]
            exact stepN_trans (stepN_trans h5s hrunOk) h3s
          -- 54: BLTU x7, x11, dec_val_loop(44) (delta = -40)
          by_cases hmore : idx + 1 < runs.length
          · have h54 : StepPC sC (CODE_BASE + BitVec.ofNat 64 (4 * 44)) { branch := 1 } := by
              apply mk_step_pc
              have hs := step_BLTU sC .x7 .x11 (BitVec.ofInt 13 (-40))
                (fetch_at sC 54 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-40))) hcodeC_eq hpcC rfl (by decide))
                (by decide) (fun _ => by rw [hpcC]; decide)
              rw [hx7_C, hx11_C, hult54, if_t (by simp [hmore]), hpcC] at hs
              have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 54) + BitVec.signExtend 64 (BitVec.ofInt 13 (-40)) =
                  CODE_BASE + BitVec.ofNat 64 (4 * 44) := by decide
              rw [hdst] at hs; exact hs
            rcases h54 with ⟨sD, hsD, hpcD, hcodeD, hmemD, hcostD, hregD⟩
            have hcostD_le : sD.cost.le (s.cost + { alu := 4, mem := 2, branch := 5, mulDiv := 0 }) := by
              rw [hcostD, hcostC, hcostB, hcostA]
              rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostOk
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostOk ⊢
              exact ⟨by omega, by omega, by omega, by omega⟩
            have hsub := ih (idx + 1) val.toNat cnt (totalOut + cnt) sD hdropTl hmore (by omega) (by omega) htotNext
              (hcodeD.trans hcodeC_eq) hpcD
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
              (by rw [hregD, hx7_C])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx10])
              (by rw [hregD, hx11_C])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_t rfl])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_t rfl])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx14])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx15])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx16])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hx30_4])
              (by rw [hmemD, hmemC_eq]; exact hinMem)
            have htoD : stepN (((5 + kPre) + 3) + 1) s = some sD := stepN_trans hpreStep (by rw [stepN_one, hsD])
            by_cases hvtTl : validTail val.toNat cnt (totalOut + cnt) tl = true
            · simp only [hvtTl, ↓reduceIte] at hsub ⊢
              obtain ⟨kSub, sFin, hrunSub, hpcFin, hcodeFin, hmemFin, hcostSub, hx1F, hx10F, hx11F, hx16F, hx30F⟩ := hsub
              refine ⟨(((5 + kPre) + 3) + 1) + kSub, sFin, stepN_trans htoD hrunSub, hpcFin,
                      hcodeFin.trans (hcodeD.trans (hcodeC.trans (hcodeB.trans (hcodeA.trans (hcodeOk.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans hcode1))))))))),
                      hmemFin.trans (hmemD.trans hmemC_eq), ?_, hx1F, hx10F, hx11F, hx16F, ?_⟩
              · simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons] at hcostSub hcostD_le ⊢
                exact ⟨by omega, by omega, by omega, by omega⟩
              · rw [hx30F]; simp only [expandedLen]; congr 1; omega
            · have hvtTlF : validTail val.toNat cnt (totalOut + cnt) tl = false := Bool.eq_false_iff.mpr hvtTl
              simp only [hvtTlF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
              obtain ⟨kSub, sFin, hrunSub, hpcFin, hx10F, hcostSub⟩ := hsub
              refine ⟨(((5 + kPre) + 3) + 1) + kSub, sFin, stepN_trans htoD hrunSub, hpcFin, hx10F, ?_⟩
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons] at hcostSub hcostD_le ⊢
              exact ⟨by omega, by omega, by omega, by omega⟩
          · have htlNil : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst htlNil
            simp only [validTail, ↓reduceIte]
            have h54 : StepPC sC (CODE_BASE + BitVec.ofNat 64 (4 * 55)) { branch := 1 } := by
              apply mk_step_pc
              have hs := step_BLTU sC .x7 .x11 (BitVec.ofInt 13 (-40))
                (fetch_at sC 54 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-40))) hcodeC_eq hpcC rfl (by decide))
                (by decide) (fun h => by rw [hx7_C, hx11_C, hult54] at h; simp [hmore] at h)
              rw [hx7_C, hx11_C, hult54, if_f (by simp [hmore]), hpcC, pc_inc 54 (by decide)] at hs; exact hs
            rcases h54 with ⟨sD, hsD, hpcD, hcodeD, hmemD, hcostD, hregD⟩
            refine ⟨(((5 + kPre) + 3) + 1), sD, stepN_trans hpreStep (by rw [stepN_one, hsD]), hpcD,
                    hcodeD.trans (hcodeC.trans (hcodeB.trans (hcodeA.trans (hcodeOk.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans hcode1)))))))),
                    hmemD.trans hmemC_eq, ?_,
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1],
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx10],
                    by rw [hregD, hx11_C],
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx16],
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hx30_4]; simp only [expandedLen, Nat.add_zero]⟩
            rw [hcostD, hcostC, hcostB, hcostA]
            rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostOk
            simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_singleton] at hcostOk ⊢
            exact ⟨by omega, by omega, by omega, by omega⟩
        · -- val.toNat = prevVal ∧ prevCnt ≠ 255 -> reject at PC 50
          have hvtF : validTail prevVal prevCnt totalOut ((cnt, val) :: tl) = false := by
            unfold validTail; simp only [hsep, decide_false, Bool.and_false, Bool.false_and]
          rw [hvtF]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hvalEq : val.toNat = prevVal := by
            by_cases h : val.toNat = prevVal
            · exact h
            · exact absurd (Or.inl h) hsep
          have hpNe255 : prevCnt ≠ 255 := fun h => hsep (Or.inr h)
          have h49 : StepPC s5 (CODE_BASE + BitVec.ofNat 64 (4 * 50)) { branch := 1 } := by
            apply mk_step_pc
            have hs := step_BNE s5 .x6 .x12 8#13 (fetch_at s5 49 (.BNE .x6 .x12 8#13) hcode5_eq hpc5 rfl (by decide))
              (by decide) (fun h => by rw [hx6_5, hx12_5, hneVal] at h; simp [hvalEq] at h)
            rw [hx6_5, hx12_5, hneVal, if_f (by simp [hvalEq]), hpc5, pc_inc 49 (by decide)] at hs; exact hs
          rcases h49 with ⟨s6, hs6, hpc6, hcode6, _, hcost6, hreg6⟩
          have hx13_6 : s6.getReg .x13 = BitVec.ofNat 64 prevCnt := by
            rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx13]
          have hx14_6 : s6.getReg .x14 = 255#64 := by
            rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx14]
          have hne255 : (BitVec.ofNat 64 prevCnt != (255#64 : Word)) = true := by
            simp only [bne_iff_ne]; intro h
            have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
          have h50 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 68)) { branch := 1 } := by
            apply mk_step_pc
            have hs := step_BNE s6 .x13 .x14 72#13 (fetch_at s6 50 (.BNE .x13 .x14 72#13) (hcode6.trans hcode5_eq) hpc6 rfl (by decide))
              (by decide) (fun _ => by rw [hpc6]; decide)
            rw [hx13_6, hx14_6, hne255, if_t rfl, hpc6] at hs
            have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 50) + BitVec.signExtend 64 72#13 =
                CODE_BASE + BitVec.ofNat 64 (4 * 68) := by decide
            rw [hdst] at hs; exact hs
          rcases h50 with ⟨s7, hs7, hpc7, hcode7, _, hcost7, hreg7⟩
          obtain ⟨sFin, hrunRej, hpcFin, hx10Fin, hcostRej⟩ :=
            rv64_dec_reject s7 (hcode7.trans (hcode6.trans hcode5_eq)) hpc7
              (by rw [hreg7, hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
          refine ⟨9, sFin, ?_, hpcFin, hx10Fin, ?_⟩
          · rw [show (9 : Nat) = ((((((2 + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
                stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
                stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7]
            exact hrunRej
          · rw [hcostRej, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
            simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons]
            exact ⟨by omega, by omega, by omega, by omega⟩

-- Decode Pass 2 inner loop (PC 60..63 -> PC 64)
private theorem rv64_dec_inner (val : UInt8) (cnt : Nat) :
    ∀ (pos : Nat) (s : MachineState),
      1 ≤ cnt → pos + cnt ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 60) →
      s.getReg .x6 = BitVec.ofNat 64 val.toNat →
      s.getReg .x28 = BitVec.ofNat 64 cnt →
      s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + pos) →
      ∃ s',
        stepN (4 * cnt) s = some s' ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 64) ∧
        s'.code = s.code ∧
        s'.cost = s.cost + { alu := 2 * cnt, mem := cnt, branch := cnt, mulDiv := 0 } ∧
        s'.getReg .x28 = 0#64 ∧
        s'.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + pos + cnt) ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → s'.getReg r = s.getReg r) ∧
        (∀ a : Word, (∀ k : Nat, k < cnt → a ≠ OUT_BASE + BitVec.ofNat 64 (8 + pos + k)) → s'.mem a = s.mem a) ∧
        (∀ k : Nat, k < cnt → readByte s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos + k)) = val.toBitVec) := by
  induction cnt with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro pos s _ hpos hcode hpc hx6 hx28 hx29
    -- 60: SB x29, x6, 0
    have h60 : StepMem s (writeByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) val.toBitVec)
        (CODE_BASE + BitVec.ofNat 64 (4 * 61)) { mem := 1 } := by
      apply mk_step_mem
      have hs := step_SB s .x29 .x6 0#12 (fetch_at s 60 (.SB .x29 .x6 0#12) hcode hpc rfl (by decide))
        (by rw [hx29, add_imm_zero]; exact out_valid_byte (8 + pos) (by omega))
      rw [hx29, hx6, add_imm_zero, hpc, pc_inc 60 (by decide)] at hs
      have hsw : BitVec.setWidth 8 (BitVec.ofNat 64 val.toNat) = val.toBitVec := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hsw] at hs; exact hs
    rcases h60 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- 61: ADDI x29, x29, 1
    have h61 : StepReg s1 .x29 (OUT_BASE + BitVec.ofNat 64 (8 + (pos + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 62)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s1 .x29 .x29 1#12 (fetch_at s1 61 (.ADDI .x29 .x29 1#12) (hcode1.trans hcode) hpc1 rfl (by decide))
      rw [hreg1, hx29, hpc1, pc_inc 61 (by decide)] at hs
      have hv : OUT_BASE + BitVec.ofNat 64 (8 + pos) + BitVec.signExtend 64 1#12 = OUT_BASE + BitVec.ofNat 64 (8 + (pos + 1)) := by
        have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
        rw [h1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hv] at hs; exact hs
    rcases h61 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
    -- 62: ADDI x28, x28, -1
    have h62 : StepReg s2 .x28 (BitVec.ofNat 64 k) (CODE_BASE + BitVec.ofNat 64 (4 * 63)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s2 .x28 .x28 (BitVec.ofInt 12 (-1))
        (fetch_at s2 62 (.ADDI .x28 .x28 (BitVec.ofInt 12 (-1))) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
      rw [hreg2, if_f (by decide), hreg1, hx28, hpc2, pc_inc 62 (by decide)] at hs
      have hv : BitVec.ofNat 64 (k + 1) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 k := by
        have hm1 : BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = -(1#64) := by decide
        rw [hm1]
        have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hcancel : (1#64 : Word) + -(1#64) = 0#64 := rfl
        rw [h1, BitVec.add_assoc, hcancel, BitVec.add_zero]
      rw [hv] at hs; exact hs
    rcases h62 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    -- 63: BNE x28, x0, dec_inner(60) (delta = -12)
    cases k with
    | zero =>
      have h63 : StepPC s3 (CODE_BASE + BitVec.ofNat 64 (4 * 64)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BNE s3 .x28 .x0 (BitVec.ofInt 13 (-12))
          (fetch_at s3 63 (.BNE .x28 .x0 (BitVec.ofInt 13 (-12))) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
          (by decide) (fun h => by rw [hreg3, if_t rfl, MachineState.getReg_x0] at h; simp at h)
        rw [hreg3, if_t rfl, MachineState.getReg_x0] at hs
        have hb0 : (BitVec.ofNat 64 0 != 0#64) = false := rfl
        rw [hb0, if_f (by decide), hpc3, pc_inc 63 (by decide)] at hs; exact hs
      rcases h63 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
      refine ⟨s4, ?_, hpc4, hcode4.trans (hcode3.trans (hcode2.trans hcode1)), ?_,
              by rw [hreg4, hreg3, if_t rfl],
              by rw [hreg4, hreg3, if_f (by decide), hreg2, if_t rfl]; rfl,
              fun r h1 h2 => by rw [hreg4, hreg3, if_f h1, hreg2, if_f h2, hreg1],
              ?_, ?_⟩
      · rw [show 4 * 1 = 3 + 1 by rfl, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_one, hs4]
      · rw [hcost4, hcost3, hcost2, hcost1]
        cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]
      · intro a ha
        rw [hmem4, hmem3, hmem2, hmem1]
        exact writeByte_ne s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) a val.toBitVec (by simpa using ha 0 (by decide))
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hmem4, hmem3, hmem2, hmem1]
        simp [readByte]
    | succ k' =>
      have hne0 : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
        simp only [bne_iff_ne]; intro h
        have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
      have h63 : StepPC s3 (CODE_BASE + BitVec.ofNat 64 (4 * 60)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BNE s3 .x28 .x0 (BitVec.ofInt 13 (-12))
          (fetch_at s3 63 (.BNE .x28 .x0 (BitVec.ofInt 13 (-12))) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
          (by decide) (fun _ => by rw [hpc3]; decide)
        rw [hreg3, if_t rfl, MachineState.getReg_x0, hne0, if_t rfl, hpc3] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 63) + BitVec.signExtend 64 (BitVec.ofInt 13 (-12)) =
            CODE_BASE + BitVec.ofNat 64 (4 * 60) := by decide
        rw [hdst] at hs; exact hs
      rcases h63 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
      have hcode4_eq : s4.code = loadWords CODE_BASE candidateWords :=
        hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode)))
      obtain ⟨sFin, hrunSub, hpcFin, hcodeFin, hcostSub, hx28Fin, hx29Fin, hregFin, hpresFin, hwrFin⟩ :=
        ih (pos + 1) s4 (by omega) (by omega) hcode4_eq hpc4
          (by rw [hreg4, hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx6])
          (by rw [hreg4, hreg3, if_t rfl])
          (by rw [hreg4, hreg3, if_f (by decide), hreg2, if_t rfl])
      have hmem4_eq : s4.mem = writeByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) val.toBitVec := by
        rw [hmem4, hmem3, hmem2, hmem1]
      refine ⟨sFin, ?_, hpcFin, hcodeFin.trans (hcode4.trans (hcode3.trans (hcode2.trans hcode1))), ?_,
              hx28Fin, ?_, ?_, ?_, ?_⟩
      · rw [show 4 * (k' + 1 + 1) = ((((4 * (k' + 1)) + 1) + 1) + 1) + 1 by omega,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4]
        exact hrunSub
      · rw [hcostSub, hcost4, hcost3, hcost2, hcost1]
        have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
        cases s.cost
        simp only [hca, CostVec.mk.injEq]
        exact ⟨by omega, by omega, by omega, trivial⟩
      · rw [hx29Fin]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      · intro r h1 h2
        rw [hregFin r h1 h2, hreg4, hreg3, if_f h1, hreg2, if_f h2, hreg1]
      · intro a ha
        rw [hpresFin a (fun j hj => by
          have heq : 8 + (pos + 1) + j = 8 + pos + (j + 1) := by omega
          rw [heq]; exact ha (j + 1) (by omega)), hmem4_eq]
        exact writeByte_ne s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) a val.toBitVec (by simpa using ha 0 (by omega))
      · intro j hj
        cases j with
        | zero =>
          have hne : ∀ t, t < k' + 1 → OUT_BASE + BitVec.ofNat 64 (8 + pos + 0) ≠ OUT_BASE + BitVec.ofNat 64 (8 + (pos + 1) + t) := by
            intro t ht heq
            have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
          unfold readByte
          rw [hpresFin _ hne, hmem4_eq]
          simp
        | succ j' =>
          have heq : 8 + pos + (j' + 1) = 8 + (pos + 1) + j' := by omega
          rw [heq]; exact hwrFin j' (by omega)

-- Decode Pass 2 outer loop (PC 57..64 -> dec_done PC 65..67 -> HALT_ADDR)
private theorem rv64_dec_outer (runs : List (Nat × UInt8)) (hrunsLen : runs.length ≤ 511)
    (rem : List (Nat × UInt8)) :
    ∀ (idx : Nat) (pref : List UInt8) (s : MachineState),
      runs.drop idx = rem →
      idx < runs.length →
      canonicalRuns255 rem →
      pref.length + expandedLen rem ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) →
      s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + pref.length) →
      s.getReg .x30 = BitVec.ofNat 64 (pref.length + expandedLen rem) →
      (∀ j (hj : j < runs.length),
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) →
      (∀ k (hk : k < pref.length), readByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (pref[k]'hk).toBitVec) →
      (∀ k, pref.length ≤ k → k < 520 → readByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8) →
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 0#64 ∧
        s'.cost.le (s.cost + { alu := 2 * expandedLen rem + rem.length + 1,
                               mem := expandedLen rem + 2 * rem.length + 1,
                               branch := expandedLen rem + rem.length + 1, mulDiv := 0 }) ∧
        let fullBs := pref ++ expandRuns rem
        readDword s'.mem OUT_BASE = BitVec.ofNat 64 fullBs.length ∧
        (∀ k (hk : k < fullBs.length),
          readByte s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (fullBs[k]'hk).toBitVec) ∧
        (∀ k, fullBs.length ≤ k → k < 520 →
          readByte s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8) := by
  induction rem with
  | nil =>
    intro idx _ _ hdrop hlt
    have hlen0 : (runs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen0; omega
  | cons hd tl ih =>
    rcases hd with ⟨cnt, val⟩
    intro idx pref s hdrop hidxLt hcanon hcap hcode hpc hx1 hx16 hx7 hx11 hx29 hx30 hinMem houtMem hpadMem
    have hhdEq : runs[idx]'hidxLt = (cnt, val) := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).1
    have hdropTl : runs.drop (idx + 1) = tl := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).2
    have hcntBounds : 1 ≤ cnt ∧ cnt ≤ 255 := canonicalRuns255_all_bounds ((cnt, val) :: tl) hcanon 0 (by simp)
    have htlCanon : canonicalRuns255 tl := by
      cases tl with | nil => trivial | cons _ _ => exact hcanon.2.2
    have ha0 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 0#12 =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) := add_imm_zero _
    have ha1 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 8#12 =
        IN_BASE + BitVec.ofNat 64 (16 + 16 * idx) := by
      have h8 : BitVec.signExtend 64 8#12 = 8#64 := rfl
      rw [h8, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- 57: LD x28, x7, 0
    have h57 : StepReg s .x28 (BitVec.ofNat 64 cnt) (CODE_BASE + BitVec.ofNat 64 (4 * 58)) { mem := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_LD s .x28 .x7 0#12 (fetch_at s 57 (.LD .x28 .x7 0#12) hcode hpc rfl (by decide))
        (by rw [hx7, ha0]; simpa [show 8 * (1 + 2 * idx) = 8 + 16 * idx by omega] using in_valid_dword (1 + 2 * idx) (by omega))
      rw [hx7, ha0, (hinMem idx hidxLt).1, hhdEq, hpc, pc_inc 57 (by decide)] at hs; exact hs
    rcases h57 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- 58: LD x6, x7, 8
    have h58 : StepReg s1 .x6 (BitVec.ofNat 64 val.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 59)) { mem := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_LD s1 .x6 .x7 8#12 (fetch_at s1 58 (.LD .x6 .x7 8#12) (hcode1.trans hcode) hpc1 rfl (by decide))
        (by rw [hreg1, if_f (by decide), hx7, ha1]; simpa [show 8 * (2 + 2 * idx) = 16 + 16 * idx by omega] using in_valid_dword (2 + 2 * idx) (by omega))
      rw [hreg1, if_f (by decide), hx7, ha1, hmem1, (hinMem idx hidxLt).2, hhdEq, hpc1, pc_inc 58 (by decide)] at hs; exact hs
    rcases h58 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
    -- 59: ADDI x7, x7, 16
    have h59 : StepReg s2 .x7 (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 60)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s2 .x7 .x7 16#12 (fetch_at s2 59 (.ADDI .x7 .x7 16#12) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
      rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx7, hpc2, pc_inc 59 (by decide)] at hs
      have hv : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 16#12 =
          IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by
        have h16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
        rw [h16, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hv] at hs; exact hs
    rcases h59 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    have hcode3_eq : s3.code = loadWords CODE_BASE candidateWords := hcode3.trans (hcode2.trans (hcode1.trans hcode))
    have hmem3_eq : s3.mem = s.mem := hmem3.trans (hmem2.trans hmem1)
    -- Inner loop 60..63 -> PC 64
    obtain ⟨s4, hrunIn, hpc4, hcode4, hcost4, _, hx29_4, hreg4, hpres4, hwr4⟩ :=
      rv64_dec_inner val cnt pref.length s3 hcntBounds.1 (by simp only [expandedLen] at hcap; omega)
        hcode3_eq hpc3
        (by rw [hreg3, if_f (by decide), hreg2, if_t rfl])
        (by rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl])
        (by rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx29])
    have hin4 : ∀ j (hj : j < runs.length),
        readDword s4.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
        readDword s4.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
      have hdisjByte : ∀ (a : Word), a.toNat < OUT_BASE.toNat → s4.mem a = s.mem a := by
        intro a ha
        rw [hpres4 a (fun k hk heq => by
          have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega), hmem3_eq]
      have hdisjDw : ∀ (off : Nat), off ≤ 8200 → readDword s4.mem (IN_BASE + BitVec.ofNat 64 off) = readDword s.mem (IN_BASE + BitVec.ofNat 64 off) := by
        intro off hoff
        have hb : ∀ t : Nat, t < 8 → s4.mem (IN_BASE + BitVec.ofNat 64 off + BitVec.ofNat 64 t) = s.mem (IN_BASE + BitVec.ofNat 64 off + BitVec.ofNat 64 t) := by
          intro t ht; apply hdisjByte
          have hi : IN_BASE.toNat = 0x40000000 := rfl; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho]; omega
        have hb0 : s4.mem (IN_BASE + BitVec.ofNat 64 off) = s.mem (IN_BASE + BitVec.ofNat 64 off) := by
          apply hdisjByte; have hi : IN_BASE.toNat = 0x40000000 := rfl; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho]; omega
        unfold readDword
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
      intro j hj
      rw [hdisjDw (8 + 16 * j) (by omega), hdisjDw (16 + 16 * j) (by omega)]
      exact hinMem j hj
    let pref' := pref ++ List.replicate cnt val
    have hprefLen : pref'.length = pref.length + cnt := by simp [pref']
    have hout4 : ∀ k (hk : k < pref'.length),
        readByte s4.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (pref'[k]'hk).toBitVec := by
      intro k hk
      by_cases hkP : k < pref.length
      · have hne : ∀ t, t < cnt → OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 + pref.length + t) := by
          intro t ht heq
          have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
        unfold readByte
        rw [hpres4 _ hne, hmem3_eq]
        have hget : pref'[k]'hk = pref[k]'hkP := List.getElem_append_left hkP
        rw [hget]; exact houtMem k hkP
      · have hkT : k - pref.length < cnt := by rw [hprefLen] at hk; omega
        have heq : 8 + k = 8 + pref.length + (k - pref.length) := by omega
        rw [heq, hwr4 (k - pref.length) hkT]
        have hget : pref'[k]'hk = val := by
          simp only [pref', List.getElem_append_right (by omega : pref.length ≤ k), List.getElem_replicate]
        rw [hget]
    have hpad4 : ∀ k, pref'.length ≤ k → k < 520 →
        readByte s4.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8 := by
      intro k hk1 hk2
      have hne : ∀ t, t < cnt → OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 + pref.length + t) := by
        intro t ht heq
        have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; rw [hprefLen] at hk1; omega
      unfold readByte
      rw [hpres4 _ hne, hmem3_eq]
      exact hpadMem k (by rw [hprefLen] at hk1; omega) hk2
    have hx7_4 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by
      rw [hreg4 .x7 (by decide) (by decide), hreg3, if_t rfl]
    have hx11_4 : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
      rw [hreg4 .x11 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx11]
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by
      rw [hreg4 .x1 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx1]
    have hx16_4 : s4.getReg .x16 = OUT_BASE := by
      rw [hreg4 .x16 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx16]
    have hx30_4 : s4.getReg .x30 = BitVec.ofNat 64 (pref.length + expandedLen ((cnt, val) :: tl)) := by
      rw [hreg4 .x30 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx30]
    -- 64: BLTU x7, x11, dec_outer(57) (delta = -28)
    have hult64 : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) =
        decide (idx + 1 < runs.length) := by
      unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
    have htlLen : tl.length = runs.length - (idx + 1) := by rw [← hdropTl, List.length_drop]
    by_cases hmore : idx + 1 < runs.length
    · have h64 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 57)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BLTU s4 .x7 .x11 (BitVec.ofInt 13 (-28))
          (fetch_at s4 64 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-28))) (hcode4.trans hcode3_eq) hpc4 rfl (by decide))
          (by decide) (fun _ => by rw [hpc4]; decide)
        rw [hx7_4, hx11_4, hult64, if_t (by simp [hmore]), hpc4] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 64) + BitVec.signExtend 64 (BitVec.ofInt 13 (-28)) =
            CODE_BASE + BitVec.ofNat 64 (4 * 57) := by decide
        rw [hdst] at hs; exact hs
      rcases h64 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
      obtain ⟨kSub, sFin, hrunSub, hpcFin, hx10Fin, hcostSub, hlenFin, hbytesFin, hpadFin⟩ :=
        ih (idx + 1) pref' s5 hdropTl hmore htlCanon (by rw [hprefLen]; simp only [expandedLen] at hcap; omega)
          (hcode5.trans (hcode4.trans hcode3_eq)) hpc5
          (by rw [hreg5, hx1_4]) (by rw [hreg5, hx16_4]) (by rw [hreg5, hx7_4]) (by rw [hreg5, hx11_4])
          (by rw [hreg5, hx29_4, hprefLen]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [hreg5, hx30_4, hprefLen]; simp only [expandedLen]; congr 1; omega)
          (by rw [hmem5]; exact hin4) (by rw [hmem5]; exact hout4) (by rw [hmem5]; exact hpad4)
      have hfullEq : pref ++ expandRuns ((cnt, val) :: tl) = pref' ++ expandRuns tl := by
        simp [pref', expandRuns, List.append_assoc]
      refine ⟨(3 + 4 * cnt) + (kSub + 1), sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_, ?_⟩
      · have hpre3 : stepN 3 s = some s3 := by
          rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_one, hs3]
        have hpre : stepN (3 + 4 * cnt) s = some s4 := stepN_trans hpre3 hrunIn
        have hpost : stepN (kSub + 1) s4 = some sFin := by rw [stepN_cons _ _ _ hs5]; exact hrunSub
        exact stepN_trans hpre hpost
      · rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostSub
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                   expandedLen, List.length_cons] at hcostSub ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hfullEq]; exact hlenFin
      · intro k hk
        have hk' : k < (pref' ++ expandRuns tl).length := by rw [← hfullEq]; exact hk
        have hge : (pref ++ expandRuns ((cnt, val) :: tl))[k]'hk = (pref' ++ expandRuns tl)[k]'hk' := by
          simp only [hfullEq]
        rw [hge]; exact hbytesFin k hk'
      · intro k hk1 hk2
        rw [hfullEq] at hk1
        exact hpadFin k hk1 hk2
    · -- tl = [] -> PC 65 (dec_done)
      have htlNil : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst htlNil
      have h64 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 65)) { branch := 1 } := by
        apply mk_step_pc
        have hs := step_BLTU s4 .x7 .x11 (BitVec.ofInt 13 (-28))
          (fetch_at s4 64 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-28))) (hcode4.trans hcode3_eq) hpc4 rfl (by decide))
          (by decide) (fun h => by rw [hx7_4, hx11_4, hult64] at h; simp [hmore] at h)
        rw [hx7_4, hx11_4, hult64, if_f (by simp [hmore]), hpc4, pc_inc 64 (by decide)] at hs; exact hs
      rcases h64 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
      obtain ⟨sFin, hrunDone, hpcFin, hx10Fin, hcostDone, hmemDone⟩ :=
        rv64_dec_done pref'.length s5 (hcode5.trans (hcode4.trans hcode3_eq)) hpc5
          (by rw [hreg5, hx1_4]) (by rw [hreg5, hx16_4])
          (by rw [hreg5, hx30_4, hprefLen]; simp only [expandedLen, Nat.add_zero])
      have hfullEq : pref ++ expandRuns [(cnt, val)] = pref' := by simp [pref', expandRuns]
      have hneHdr : ∀ k < 520, ∀ t < 8, OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 t := by
        intro k hk t ht heq
        have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
      have hneHdr0 : ∀ k < 520, OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE := by
        intro k hk heq
        have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
      refine ⟨(3 + 4 * cnt) + 4, sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_, ?_⟩
      · have hpre3 : stepN 3 s = some s3 := by
          rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_one, hs3]
        have hpre : stepN (3 + 4 * cnt) s = some s4 := stepN_trans hpre3 hrunIn
        have hpost : stepN 4 s4 = some sFin := by rw [stepN_cons _ _ _ hs5]; exact hrunDone
        exact stepN_trans hpre hpost
      · rw [hcostDone, hcost5, hcost4, hcost3, hcost2, hcost1]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                   expandedLen, List.length_singleton]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hfullEq, hmemDone, readDword_writeDword_same]
      · intro k hk
        have hk' : k < pref'.length := by rw [← hfullEq]; exact hk
        have hk520 : k < 520 := by rw [hprefLen] at hk'; simp only [expandedLen] at hcap; omega
        have hge : (pref ++ expandRuns [(cnt, val)])[k]'hk = pref'[k]'hk' := by
          simp only [hfullEq]
        rw [hge, hmemDone, hmem5]
        unfold readByte
        simp only [writeDword, writeByte, hneHdr0 k hk520,
                   hneHdr k hk520 1 (by omega), hneHdr k hk520 2 (by omega), hneHdr k hk520 3 (by omega),
                   hneHdr k hk520 4 (by omega), hneHdr k hk520 5 (by omega), hneHdr k hk520 6 (by omega),
                   hneHdr k hk520 7 (by omega), ↓reduceIte]
        exact hout4 k hk'
      · intro k hk1 hk2
        rw [hfullEq] at hk1
        rw [hmemDone, hmem5]
        unfold readByte
        simp only [writeDword, writeByte, hneHdr0 k hk2,
                   hneHdr k hk2 1 (by omega), hneHdr k hk2 2 (by omega), hneHdr k hk2 3 (by omega),
                   hneHdr k hk2 4 (by omega), hneHdr k hk2 5 (by omega), hneHdr k hk2 6 (by omega),
                   hneHdr k hk2 7 (by omega), ↓reduceIte]
        exact hpad4 k hk1 hk2

-- Unified decode execution for ANY well-typed run list (valid -> accept, invalid -> reject)
private theorem rv64_decode_all (runs : List (Nat × UInt8))
    (hrunsLen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256) :
    if validTail 256 0 0 runs = true then
      ∃ steps s',
        stepN steps (initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (candidateCostBound.eval (max (expandRuns runs).length runs.length)) ∧
        decodeExtRelateOut rleRelateSpec true s' = some (0#64, some (.bytes (expandRuns runs)))
    else
      ∃ steps s',
        stepN steps (initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (candidateCostBound.eval runs.length) ∧
        decodeExtRelateOut rleRelateSpec true s' = some (1#64, none) := by
  let s0 := initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by change CODE_BASE = CODE_BASE + 0#64; simp
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx12_0 : s0.getReg .x12 = 1#64 := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) := by
    change initMemWords IN_BASE (encodeExtVal rleRelateSpec.structs [] (.array (.named "RleRun") 0 511) (runsToV3Val runs)) = _
    rw [encode_runs_eq]
  have hinLen : (BitVec.ofNat 64 runs.length :: flattenRunsWords runs).length = 1 + 2 * runs.length := by
    simp [flattenRunsWords_length]; omega
  have hmRd : readDword s0.mem IN_BASE = BitVec.ofNat 64 runs.length := by
    rw [hmem0]
    have h := readDword_initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) 0 (by simp) (by rw [hinLen]; omega)
    simpa using h
  have hinRuns : ∀ j (hj : j < runs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
    intro j hj
    rw [hmem0]
    have h1 := readDword_initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) (1 + 2 * j)
      (by rw [hinLen]; omega) (by rw [hinLen]; omega)
    have h2 := readDword_initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) (2 + 2 * j)
      (by rw [hinLen]; omega) (by rw [hinLen]; omega)
    have e1 : 8 * (1 + 2 * j) = 8 + 16 * j := by omega
    have e2 : 8 * (2 + 2 * j) = 16 + 16 * j := by omega
    rw [e1] at h1; rw [e2] at h2
    have g := flattenRunsWords_getElem runs j hj
    have e1i : 1 + 2 * j = (2 * j) + 1 := by omega
    have e2i : 2 + 2 * j = (2 * j + 1) + 1 := by omega
    simp only [e1i, e2i, List.getElem_cons_succ] at h1 h2
    exact ⟨h1.trans g.1, h2.trans g.2⟩
  have hpad0 : ∀ k, k < 520 → readByte s0.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8 := by
    intro k hk
    rw [hmem0]; unfold readByte initMemWords
    have hsub : (OUT_BASE + BitVec.ofNat 64 (8 + k) - IN_BASE).toNat = 16392 + k := by
      have hi : IN_BASE.toNat = 0x40000000 := rfl; have ho : OUT_BASE.toNat = 0x40004000 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho]; omega
    rw [hsub]; dsimp only
    have hnone : (BitVec.ofNat 64 runs.length :: flattenRunsWords runs)[(16392 + k) / 8]? = none :=
      List.getElem?_eq_none (by rw [hinLen]; omega)
    rw [hnone]
  -- 0: BNE x12, x0, decode_entry(34) -> taken (x12 == 1)
  have h0 : StepPC s0 (CODE_BASE + BitVec.ofNat 64 (4 * 34)) { branch := 1 } := by
    apply mk_step_pc
    have hs := step_BNE s0 .x12 .x0 136#13
      (fetch_at s0 0 (.BNE .x12 .x0 136#13) hcode0 hpc0 rfl (by decide))
      (by decide) (fun _ => by rw [hpc0]; decide)
    rw [hx12_0, MachineState.getReg_x0] at hs
    have h10 : (1#64 != 0#64) = true := rfl
    rw [h10, if_t rfl, hpc0] at hs
    have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 0) + BitVec.signExtend 64 136#13 =
        CODE_BASE + BitVec.ofNat 64 (4 * 34) := by decide
    rw [hdst] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 34: LD x5, x10, 0
  have h34 : StepReg s1 .x5 (BitVec.ofNat 64 runs.length) (CODE_BASE + BitVec.ofNat 64 (4 * 35)) { mem := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_LD s1 .x5 .x10 0#12 (fetch_at s1 34 (.LD .x5 .x10 0#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hreg1, hx10_0, add_imm_zero]; simpa using in_valid_dword 0 (by omega))
    rw [hreg1, hx10_0, add_imm_zero, hmem1, hmRd, hpc1, pc_inc 34 (by decide)] at hs; exact hs
  rcases h34 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 35: SLLI x11, x5, 4
  have h35 : StepReg s2 .x11 (BitVec.ofNat 64 (16 * runs.length)) (CODE_BASE + BitVec.ofNat 64 (4 * 36)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_SLLI s2 .x11 .x5 4#6 (fetch_at s2 35 (.SLLI .x11 .x5 4#6) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
    rw [hreg2, if_t rfl, hpc2, pc_inc 35 (by decide)] at hs
    have hv : BitVec.ofNat 64 runs.length <<< (4#6 : BitVec 6).toNat = BitVec.ofNat 64 (16 * runs.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have hsh : (2 ^ (4 % 2 ^ 6) : Nat) = 16 := rfl
      rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv] at hs; exact hs
  rcases h35 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 36: ADDI x7, x10, 8
  have h36 : StepReg s3 .x7 (IN_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 37)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s3 .x7 .x10 8#12 (fetch_at s3 36 (.ADDI .x7 .x10 8#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
    rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx10_0, hpc3, pc_inc 36 (by decide)] at hs
    have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
    rw [h8] at hs; exact hs
  rcases h36 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  -- 37: ADD x11, x7, x11
  have h37 : StepReg s4 .x11 (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) (CODE_BASE + BitVec.ofNat 64 (4 * 38)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADD s4 .x11 .x7 .x11 (fetch_at s4 37 (.ADD .x11 .x7 .x11) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))) hpc4 rfl (by decide))
    rw [hreg4, if_t rfl, hreg4, if_f (by decide), hreg3, if_t rfl, hpc4, pc_inc 37 (by decide)] at hs
    have hv : IN_BASE + BitVec.ofNat 64 8 + BitVec.ofNat 64 (16 * runs.length) =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hv] at hs; exact hs
  rcases h37 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  -- 38: ADDI x30, x0, 0
  have h38 : StepReg s5 .x30 (BitVec.ofNat 64 0) (CODE_BASE + BitVec.ofNat 64 (4 * 39)) { alu := 1 } := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s5 .x30 .x0 0#12 (fetch_at s5 38 (.ADDI .x30 .x0 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))) hpc5 rfl (by decide))
    rw [MachineState.getReg_x0, add_imm_zero, hpc5, pc_inc 38 (by decide)] at hs; exact hs
  rcases h38 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have hcode6_eq : s6.code = loadWords CODE_BASE candidateWords :=
    hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))
  have hmem6_eq : s6.mem = s0.mem :=
    hmem6.trans (hmem5.trans (hmem4.trans (hmem3.trans (hmem2.trans hmem1))))
  have hcost6_eq : s6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 } := by
    rw [hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0]; rfl
  have hult39 : BitVec.ult (IN_BASE + BitVec.ofNat 64 8) (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) =
      decide (0 < runs.length) := by
    unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
  have hx7_6 : s6.getReg .x7 = IN_BASE + BitVec.ofNat 64 8 := by
    rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl]
  have hx11_6 : s6.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
    rw [hreg6, if_f (by decide), hreg5, if_t rfl]
  -- 39: BGEU x7, x11, dec_done(65) (delta = +104)
  cases runs with
  | nil =>
    simp only [validTail, ↓reduceIte]
    have h39 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 65)) { branch := 1 } := by
      apply mk_step_pc
      have hs := step_BGEU s6 .x7 .x11 104#13 (fetch_at s6 39 (.BGEU .x7 .x11 104#13) hcode6_eq hpc6 rfl (by decide))
        (by decide) (fun _ => by rw [hpc6]; decide)
      rw [hx7_6, hx11_6, hult39] at hs
      simp only [List.length_nil, Nat.lt_irrefl, decide_false, Bool.not_false, ↓reduceIte, hpc6] at hs
      have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 39) + BitVec.signExtend 64 104#13 =
          CODE_BASE + BitVec.ofNat 64 (4 * 65) := by decide
      rw [hdst] at hs; exact hs
    rcases h39 with ⟨s7, hs7, hpc7, hcode7, _, hcost7, hreg7⟩
    obtain ⟨sFin, hrunD, hpcFin, hx10Fin, hcostD, hmemD⟩ :=
      rv64_dec_done 0 s7 (hcode7.trans hcode6_eq) hpc7
        (by rw [hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx1_0])
        (by rw [hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx16_0])
        (by rw [hreg7, hreg6, if_t rfl])
    refine ⟨10, sFin, ?_, hpcFin, ?_, ?_⟩
    · rw [show (10 : Nat) = ((((((3 + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
          stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
          stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7]
      exact hrunD
    · rw [hcostD, hcost7, hcost6_eq, candidateCostBound_eval]
      simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · exact decodeV3RelateOut_rle_dec sFin [] hx10Fin
        (decodeExtValFromMemAux_bytes sFin.mem [] (by decide)
          (by rw [hmemD, readDword_writeDword_same]; rfl) (fun _ hk => by cases hk) (fun _ _ hk => by simp at hk))
  | cons hd tl =>
    have h39 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 40)) { branch := 1 } := by
      apply mk_step_pc
      have hs := step_BGEU s6 .x7 .x11 104#13 (fetch_at s6 39 (.BGEU .x7 .x11 104#13) hcode6_eq hpc6 rfl (by decide))
        (by decide) (fun h => by rw [hx7_6, hx11_6, hult39] at h; simp at h)
      rw [hx7_6, hx11_6, hult39] at hs
      have hpos : 0 < (hd :: tl).length := by simp
      simp only [hpos, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc6, pc_inc 39 (by decide)] at hs
      exact hs
    rcases h39 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
    -- 40: ADDI x12, x0, 256
    have h40 : StepReg s7 .x12 (BitVec.ofNat 64 256) (CODE_BASE + BitVec.ofNat 64 (4 * 41)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s7 .x12 .x0 256#12 (fetch_at s7 40 (.ADDI .x12 .x0 256#12) (hcode7.trans hcode6_eq) hpc7 rfl (by decide))
      rw [MachineState.getReg_x0, hpc7, pc_inc 40 (by decide)] at hs
      have hv : (0#64 : Word) + BitVec.signExtend 64 256#12 = BitVec.ofNat 64 256 := rfl
      rw [hv] at hs; exact hs
    rcases h40 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
    -- 41: ADDI x13, x0, 0
    have h41 : StepReg s8 .x13 (BitVec.ofNat 64 0) (CODE_BASE + BitVec.ofNat 64 (4 * 42)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s8 .x13 .x0 0#12 (fetch_at s8 41 (.ADDI .x13 .x0 0#12) (hcode8.trans (hcode7.trans hcode6_eq)) hpc8 rfl (by decide))
      rw [MachineState.getReg_x0, add_imm_zero, hpc8, pc_inc 41 (by decide)] at hs; exact hs
    rcases h41 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
    -- 42: ADDI x14, x0, 255
    have h42 : StepReg s9 .x14 255#64 (CODE_BASE + BitVec.ofNat 64 (4 * 43)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s9 .x14 .x0 255#12 (fetch_at s9 42 (.ADDI .x14 .x0 255#12) (hcode9.trans (hcode8.trans (hcode7.trans hcode6_eq))) hpc9 rfl (by decide))
      rw [MachineState.getReg_x0, hpc9, pc_inc 42 (by decide)] at hs
      have hv : (0#64 : Word) + BitVec.signExtend 64 255#12 = 255#64 := rfl
      rw [hv] at hs; exact hs
    rcases h42 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
    -- 43: ADDI x15, x0, 511
    have h43 : StepReg s10 .x15 511#64 (CODE_BASE + BitVec.ofNat 64 (4 * 44)) { alu := 1 } := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s10 .x15 .x0 511#12 (fetch_at s10 43 (.ADDI .x15 .x0 511#12) (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans hcode6_eq)))) hpc10 rfl (by decide))
      rw [MachineState.getReg_x0, hpc10, pc_inc 43 (by decide)] at hs
      have hv : (0#64 : Word) + BitVec.signExtend 64 511#12 = 511#64 := rfl
      rw [hv] at hs; exact hs
    rcases h43 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
    have hcode11_eq : s11.code = loadWords CODE_BASE candidateWords :=
      hcode11.trans (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans hcode6_eq))))
    have hmem11_eq : s11.mem = s0.mem :=
      hmem11.trans (hmem10.trans (hmem9.trans (hmem8.trans (hmem7.trans hmem6_eq))))
    have hcost11_eq : s11.cost = { alu := 8, mem := 1, branch := 2, mulDiv := 0 } := by
      rw [hcost11, hcost10, hcost9, hcost8, hcost7, hcost6_eq]; rfl
    have hpre11 : stepN 11 s0 = some s11 := by
      rw [show (11 : Nat) = ((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
          stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
          stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
          stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_one, hs11]
    have hval := rv64_dec_val_loop (hd :: tl) hrunsLen hrb (hd :: tl) 0 256 0 0 s11 rfl (by simp)
      (by decide) (by decide) (by decide) hcode11_eq hpc11
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx1_0])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hx7_6])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx10_0])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hx11_6])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl])
      (by rw [hreg11, if_f (by decide), hreg10, if_t rfl])
      (by rw [hreg11, if_t rfl])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx16_0])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_t rfl])
      (by rw [hmem11_eq]; exact hinRuns)
    by_cases hvt : validTail 256 0 0 (hd :: tl) = true
    · simp only [hvt, ↓reduceIte] at hval ⊢
      obtain ⟨hcanon, hexpLe⟩ := (validTail_init_iff (hd :: tl) hrb).mp hvt
      obtain ⟨kVal, sVal, hrunVal, hpcVal, hcodeVal, hmemVal, hcostVal, hx1V, hx10V, hx11V, hx16V, hx30V⟩ := hval
      have hcodeVal_eq : sVal.code = loadWords CODE_BASE candidateWords := hcodeVal.trans hcode11_eq
      have hmemVal_eq : sVal.mem = s0.mem := hmemVal.trans hmem11_eq
      -- 55: ADDI x7, x10, 8
      have h55 : StepReg sVal .x7 (IN_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 56)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI sVal .x7 .x10 8#12 (fetch_at sVal 55 (.ADDI .x7 .x10 8#12) hcodeVal_eq hpcVal rfl (by decide))
        rw [hx10V, hpcVal, pc_inc 55 (by decide)] at hs
        have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
        rw [h8] at hs; exact hs
      rcases h55 with ⟨sP1, hsP1, hpcP1, hcodeP1, hmemP1, hcostP1, hregP1⟩
      -- 56: ADDI x29, x16, 8
      have h56 : StepReg sP1 .x29 (OUT_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 57)) { alu := 1 } := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI sP1 .x29 .x16 8#12 (fetch_at sP1 56 (.ADDI .x29 .x16 8#12) (hcodeP1.trans hcodeVal_eq) hpcP1 rfl (by decide))
        rw [hregP1, if_f (by decide), hx16V, hpcP1, pc_inc 56 (by decide)] at hs
        have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
        rw [h8] at hs; exact hs
      rcases h56 with ⟨sP2, hsP2, hpcP2, hcodeP2, hmemP2, hcostP2, hregP2⟩
      obtain ⟨kOut, sFin, hrunOut, hpcFin, hx10Fin, hcostOut, hlenFin, hbytesFin, hpadFin⟩ :=
        rv64_dec_outer (hd :: tl) hrunsLen (hd :: tl) 0 [] sP2 rfl (by simp) hcanon
          (by simpa using hexpLe) (hcodeP2.trans (hcodeP1.trans hcodeVal_eq)) hpcP2
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx1V])
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx16V])
          (by rw [hregP2, if_f (by decide), hregP1, if_t rfl])
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx11V])
          (by rw [hregP2, if_t rfl]; rfl)
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx30V]; simp)
          (by rw [hmemP2, hmemP1, hmemVal_eq]; exact hinRuns)
          (fun _ hk => by cases hk)
          (fun k _ hk => by rw [hmemP2, hmemP1, hmemVal_eq]; exact hpad0 k hk)
      refine ⟨((11 + kVal) + 2) + kOut, sFin, ?_, hpcFin, ?_, ?_⟩
      · have h2p : stepN 2 sVal = some sP2 := by rw [stepN_cons _ _ _ hsP1, stepN_one, hsP2]
        exact stepN_trans (stepN_trans (stepN_trans hpre11 hrunVal) h2p) hrunOut
      · rw [hcostP2, hcostP1] at hcostOut
        rw [hcost11_eq] at hcostVal
        have hmlen : (hd :: tl).length ≤ expandedLen (hd :: tl) :=
          canonicalRuns255_length_le_expandedLen (hd :: tl) hcanon
        have hsz : expandedLen (hd :: tl) ≤ max (expandRuns (hd :: tl)).length (hd :: tl).length := by
          rw [expandRuns_length]; exact Nat.le_max_left _ _
        rw [candidateCostBound_eval]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostVal hcostOut ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · simp only [List.nil_append] at hlenFin hbytesFin hpadFin
        have hlenBs : (expandRuns (hd :: tl)).length ≤ 511 := by rw [expandRuns_length]; exact hexpLe
        exact decodeV3RelateOut_rle_dec sFin (expandRuns (hd :: tl)) hx10Fin
          (decodeExtValFromMemAux_bytes sFin.mem (expandRuns (hd :: tl)) hlenBs hlenFin hbytesFin
            (fun k hk1 hk2 => hpadFin k hk1 (by omega)))
    · have hvtF : validTail 256 0 0 (hd :: tl) = false := Bool.eq_false_iff.mpr hvt
      simp only [hvtF, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      obtain ⟨kVal, sFin, hrunVal, hpcFin, hx10Fin, hcostVal⟩ := hval
      refine ⟨11 + kVal, sFin, stepN_trans hpre11 hrunVal, hpcFin, ?_, decodeV3RelateOut_rle_rej sFin true hx10Fin⟩
      rw [hcost11_eq] at hcostVal
      rw [candidateCostBound_eval]
      simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostVal ⊢
      exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## 5. Binary-Backed `extRelateRunBin` Equivalence & Exact Top-Level Challenge Theorems -/

private theorem runUntilHaltAux_of_stepN (k budget : Nat) :
    ∀ (s s' : MachineState),
      k ≤ budget →
      s.code HALT_ADDR = none →
      stepN k s = some s' →
      s'.pc = HALT_ADDR →
      runUntilHaltAux budget s = some s' := by
  induction k generalizing budget with
  | zero =>
    intro s s' _ _ hstep hpc
    simp only [stepN_zero, Option.some.injEq] at hstep
    subst hstep
    cases budget with
    | zero => simp [runUntilHaltAux, hpc]
    | succ b => simp [runUntilHaltAux, hpc]
  | succ m ih =>
    intro s s' hle hcode hstep hpc
    cases budget with
    | zero => omega
    | succ b =>
      unfold stepN at hstep
      cases hs : step s with
      | none => rw [hs] at hstep; cases hstep
      | some s1 =>
        rw [hs] at hstep; dsimp only at hstep
        have hne : s.pc ≠ HALT_ADDR := by
          intro heq
          have hnone : step s = none := by unfold step; rw [heq, hcode]
          rw [hnone] at hs; cases hs
        have hbq : (s.pc == HALT_ADDR) = false := beq_false_of_ne hne
        unfold runUntilHaltAux
        rw [hbq]; simp only [Bool.false_eq_true, ↓reduceIte, hs]
        have hcode1 : s1.code HALT_ADDR = none := by rw [step_code hs]; exact hcode
        exact ih b s1 s' (by omega) hcode1 hstep hpc

private theorem candidateCostBound_totalSteps_le (n m : Nat) (h : n ≤ m) :
    candidateCostBound.totalSteps n ≤ candidateCostBound.totalSteps m := by
  unfold CostBound.totalSteps
  rw [candidateCostBound_eval, candidateCostBound_eval]
  unfold CostVec.total; dsimp only
  omega

private theorem stepN_le_maxSteps {s s' : MachineState} {k sz maxSz : Nat}
    (hcost0 : s.cost = CostVec.zero)
    (hstep : stepN k s = some s')
    (hle : s'.cost.le (candidateCostBound.eval sz))
    (hsz : sz ≤ maxSz) :
    k ≤ candidateCostBound.totalSteps maxSz := by
  have htot := stepN_cost_total hstep
  rw [hcost0] at htot
  have hz : CostVec.zero.total = 0 := rfl
  rw [hz, Nat.zero_add] at htot
  have hleT : s'.cost.total ≤ candidateCostBound.totalSteps sz := by
    unfold CostBound.totalSteps CostVec.total
    have := hle.1; have := hle.2.1; have := hle.2.2.1; have := hle.2.2.2
    omega
  have hmono := candidateCostBound_totalSteps_le sz maxSz hsz
  omega

private theorem v3RelateRunBin_fwd_eq :
    (fun v => extRelateRunBin rleRelateSpec candidateWords candidateCostBound false v) = rleFwd := by
  funext v
  unfold extRelateRunBin
  dsimp only
  by_cases hty : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.lhs.ty = true
  · simp only [hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htyP : ExtVal.hasType rleRelateSpec.structs [] v (.bytes 0 511) := hty
    obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff v).mp htyP
    obtain ⟨hcan, hexp, hrunsLen'⟩ := rleEncode255_canonical_and_expand bs
    let runs := rleEncode255 bs
    have hrunsLen : runs.length ≤ 511 := by dsimp only [runs]; omega
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have := canonicalRuns255_all_bounds runs hcan i hi; omega
    obtain ⟨k, s', hstep, hpc, hcost, hdec⟩ := rv64_encode_exec bs runs hbsLen hrunsLen hrb rfl
    have hcodeNone : (initExtRelateState rleRelateSpec candidateWords false (.bytes bs)).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    have hszLe : max bs.length runs.length ≤ max (extRelateValSize (.bytes bs)) (max 511 511) := by
      simp only [extRelateValSize]; omega
    have hkLe : k ≤ candidateCostBound.totalSteps (max (extRelateValSize (.bytes bs)) (max 511 511)) :=
      stepN_le_maxSteps rfl hstep hcost hszLe
    have hrun := runUntilHaltAux_of_stepN k _ _ _ hkLe hcodeNone hstep hpc
    have hrngL : extTypeSizeRange rleRelateSpec.lhs.ty = (0, 511) := rfl
    have hrngR : extTypeSizeRange rleRelateSpec.rhs.ty = (0, 511) := rfl
    rw [hrngL, hrngR]; dsimp only
    rw [hrun]; dsimp only; rw [hdec]
    change some (runsToV3Val runs) = rleFwd (.bytes bs)
    unfold rleFwd; dsimp only; rw [if_t hbsLen]
  · have htyF : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.lhs.ty = false :=
      Bool.eq_false_iff.mpr hty
    simp only [Bool.false_eq_true, ↓reduceIte, htyF, Bool.not_false]
    cases v with
    | bytes bs =>
      have hgt : ¬ bs.length ≤ 511 := fun hle =>
        hty ((hasType_rleBytes_iff (.bytes bs)).mpr ⟨bs, rfl, hle⟩)
      unfold rleFwd; dsimp only; rw [if_f hgt]
    | _ => rfl

private theorem v3RelateRunBin_inv_eq :
    (fun v => extRelateRunBin rleRelateSpec candidateWords candidateCostBound true v) = rleInv := by
  funext v
  unfold extRelateRunBin
  dsimp only
  by_cases hty : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.rhs.ty = true
  · simp only [hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htyP : ExtVal.hasType rleRelateSpec.structs [] v (.array (.named "RleRun") 0 511) := hty
    obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff v).mp htyP
    have hall := rv64_decode_all runs hrunsLen hrb
    have hcodeNone : (initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    have hrngL : extTypeSizeRange rleRelateSpec.lhs.ty = (0, 511) := rfl
    have hrngR : extTypeSizeRange rleRelateSpec.rhs.ty = (0, 511) := rfl
    rw [hrngL, hrngR]; dsimp only
    by_cases hvt : validTail 256 0 0 runs = true
    · simp only [hvt, ↓reduceIte] at hall
      obtain ⟨hcan, hexpLe⟩ := (validTail_init_iff runs hrb).mp hvt
      obtain ⟨k, s', hstep, hpc, hcost, hdec⟩ := hall
      have hszLe : max (expandRuns runs).length runs.length ≤
          max (extRelateValSize (runsToV3Val runs)) (max 511 511) := by
        rw [expandRuns_length]; simp only [extRelateValSize, runsToV3Val, List.length_map]; omega
      have hkLe := stepN_le_maxSteps rfl hstep hcost hszLe
      have hrun := runUntilHaltAux_of_stepN k _ _ _ hkLe hcodeNone hstep hpc
      rw [hrun]; dsimp only; rw [hdec]
      change some (.bytes (expandRuns runs)) = rleInv (runsToV3Val runs)
      simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb,
                 hrunsLen, (canonicalRuns255Bool_iff runs).mpr hcan, hexpLe,
                 decide_true, Bool.and_self, ↓reduceIte]
    · have hvtF : validTail 256 0 0 runs = false := Bool.eq_false_iff.mpr hvt
      simp only [hvtF, Bool.false_eq_true, ↓reduceIte] at hall
      obtain ⟨k, s', hstep, hpc, hcost, hdec⟩ := hall
      have hszLe : runs.length ≤ max (extRelateValSize (runsToV3Val runs)) (max 511 511) := by
        simp only [extRelateValSize, runsToV3Val, List.length_map]; omega
      have hkLe := stepN_le_maxSteps rfl hstep hcost hszLe
      have hrun := runUntilHaltAux_of_stepN k _ _ _ hkLe hcodeNone hstep hpc
      rw [hrun]; dsimp only; rw [hdec]
      change none = rleInv (runsToV3Val runs)
      have hcondF : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hvt ((validTail_init_iff runs hrb).mpr ⟨(canonicalRuns255Bool_iff runs).mp ht.1.2, ht.2⟩)
      simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb, hcondF, Bool.false_eq_true, ↓reduceIte]
  · have htyF : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.rhs.ty = false :=
      Bool.eq_false_iff.mpr hty
    simp only [htyF, Bool.not_false, ↓reduceIte]
    unfold rleInv
    cases htr : v3ValToRuns? v with
    | none => rfl
    | some runs =>
      by_cases hcond : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases v with
        | arr xs =>
          obtain ⟨hxs, hrb⟩ := v3ValToRunsAux_sound xs runs htr
          exact absurd ((hasType_rleRuns_iff (.arr xs)).mpr ⟨runs, by simp [runsToV3Val, hxs], hcond.1.1, hrb⟩) hty
        | _ => simp [v3ValToRuns?] at htr
      · have hcondF : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]

private theorem v3ValEqAux_runs_refl (runs : List (Nat × UInt8))
    (hrb : ∀ r ∈ runs, r.1 < 256) :
    extValEqAux 32 (runsToV3Val runs) (runsToV3Val runs) = some true := by
  unfold runsToV3Val extValEqAux
  induction runs with
  | nil => simp [extValEqAux.extValListEqAux]
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    have hn : n < 256 := hrb (n, b) (by simp)
    have hb : b.toNat < 256 := b.toNat_lt
    have hhd : extValEqAux 31 (rleRunVal (n, b)) (rleRunVal (n, b)) = some true := by
      unfold rleRunVal extValEqAux
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      unfold extValEqAux.extFieldListEqAux
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : extValEqAux 30 (.u8 n) (.u8 n) = some true := by
        unfold extValEqAux; simp [hn]
      have h2 : extValEqAux 30 (.u8 b.toNat) (.u8 b.toNat) = some true := by
        unfold extValEqAux; simp [hb]
      rw [h1]
      unfold extValEqAux.extFieldListEqAux
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h2]
      simp [extValEqAux.extFieldListEqAux]
    simp only [List.map_cons]
    unfold extValEqAux.extValListEqAux
    rw [hhd]
    exact ih (fun r hr => hrb r (by simp [hr]))

private theorem rle_total_correct :
    TotalCorrectExtSpec (.relate rleRelateSpec) candidateWords candidateCostBound := by
  apply totalCorrectExtSpec_relate_of_noSeed (d := rleRelateSpec) (by decide) (by decide) rfl candidateWords_noSeed
  · -- 1. Forward & inverse execution on all related pairs
    intro a b hrel
    obtain ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexp⟩ := (v3RelateHolds_rle_iff a b).mp hrel
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have := canonicalRuns255_all_bounds runs hcanon i hi; omega
    have henc : rleEncode255 bs = runs := by rw [← hexp]; exact rleEncode255_expandRuns runs hcanon
    have hsz : max (extRelateValSize (.bytes bs)) (extRelateValSize (runsToV3Val runs)) =
        max bs.length runs.length := by
      simp [extRelateValSize, runsToV3Val]
    rw [hsz]
    have hdec := rv64_decode_all runs hrunsLen hrb
    have hvt : validTail 256 0 0 runs = true :=
      (validTail_init_iff runs hrb).mpr ⟨hcanon, by rw [← expandRuns_length, hexp]; exact hbsLen⟩
    simp only [hvt, ↓reduceIte, hexp] at hdec
    exact ⟨rv64_encode_exec bs runs hbsLen hrunsLen hrb henc, hdec⟩
  · -- 2a. Reject invalid LHS (vacuous: every Bytes[0..511] has a canonical encoding in Array<RleRun>[0..511])
    intro a haTy hno
    obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff a).mp haTy
    obtain ⟨hcan, hexp, hlenR⟩ := rleEncode255_canonical_and_expand bs
    exact absurd ⟨runsToV3Val (rleEncode255 bs),
      (v3RelateHolds_rle_iff _ _).mpr ⟨bs, rleEncode255 bs, rfl, rfl, hbsLen, by omega, hcan, hexp⟩⟩ hno
  · -- 2b. Reject invalid / non-canonical RHS with status = 1#64 within cb
    intro b hbTy hno
    obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff b).mp hbTy
    have hvtF : validTail 256 0 0 runs = false := by
      apply Bool.eq_false_iff.mpr; intro hvt
      obtain ⟨hcan, hexpLe⟩ := (validTail_init_iff runs hrb).mp hvt
      exact hno ⟨.bytes (expandRuns runs),
        (v3RelateHolds_rle_iff _ _).mpr ⟨expandRuns runs, runs, rfl, rfl, by rw [expandRuns_length]; exact hexpLe, hrunsLen, hcan, rfl⟩⟩
    have hdec := rv64_decode_all runs hrunsLen hrb
    simp only [hvtF, Bool.false_eq_true, ↓reduceIte] at hdec
    simpa [extRelateValSize, runsToV3Val] using hdec
  · -- 3. Binary-backed RoundTripSound
    rw [v3RelateRunBin_fwd_eq, v3RelateRunBin_inv_eq]
    exact rle_roundTripSound
  · -- 4. Declared roundtrip clauses (encode_then_decode & decode_then_encode)
    intro rt hrt
    dsimp only
    rw [v3RelateRunBin_fwd_eq, v3RelateRunBin_inv_eq]
    let envRt : ExtEnv :=
      { vars := [], oldVars := [], defs := rleRelateSpec.defs, structs := rleRelateSpec.structs,
         enums := [], relateFwd := some rleFwd, relateInv := some rleInv }
    change evalExtPred envRt rt.body
    simp only [rleRelateSpec, List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · -- encode_then_decode: forall b : Bytes[0..511]: decode(encode(b)) == b
      unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      simp only [↓reduceIte]
      intro v hv
      obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff v).mp hv
      unfold evalExtPredValAux
      change evalExtExpr 255 (envRt.bind "b" (.bytes bs)) (.binOp .eq (.call "decode" [.call "encode" [.var "b"]]) (.var "b")) = .bool true
      obtain ⟨hcan, hexp, hlenR⟩ := rleEncode255_canonical_and_expand bs
      have hrb : ∀ r ∈ rleEncode255 bs, r.1 < 256 := by
        intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        have := canonicalRuns255_all_bounds _ hcan i hi; omega
      have hfwd : rleFwd (.bytes bs) = some (runsToV3Val (rleEncode255 bs)) := by simp [rleFwd, hbsLen]
      have hinv : rleInv (runsToV3Val (rleEncode255 bs)) = some (.bytes bs) := by
        have hlenE : expandedLen (rleEncode255 bs) ≤ 511 := by rw [← expandRuns_length, hexp]; exact hbsLen
        simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs _ hrb,
                   show (rleEncode255 bs).length ≤ 511 by omega, (canonicalRuns255Bool_iff _).mpr hcan,
                   hlenE, decide_true, Bool.and_self, ↓reduceIte, hexp]
      let envB := envRt.bind "b" (.bytes bs)
      have hvarB : ∀ f, evalExtExpr (f + 1) envB (.var "b") = .bytes bs := fun _ => rfl
      have hencE : evalExtExpr 253 envB (.call "encode" [.var "b"]) = runsToV3Val (rleEncode255 bs) := by
        change (match evalExtExpr 252 envB (.var "b") with | ExtVal.err => ExtVal.err | v => (rleFwd v).getD ExtVal.err) = _
        rw [hvarB 251]; dsimp only; rw [hfwd]; rfl
      have hdecE : evalExtExpr 254 envB (.call "decode" [.call "encode" [.var "b"]]) = .bytes bs := by
        change (match evalExtExpr 253 envB (.call "encode" [.var "b"]) with | ExtVal.err => ExtVal.err | v => (rleInv v).getD ExtVal.err) = _
        rw [hencE]; dsimp only [runsToV3Val]; rw [show ExtVal.arr ((rleEncode255 bs).map rleRunVal) = runsToV3Val (rleEncode255 bs) from rfl, hinv]; rfl
      change evalExtExpr 255 envB (.binOp .eq (.call "decode" [.call "encode" [.var "b"]]) (.var "b")) = .bool true
      unfold evalExtExpr
      rw [hdecE, hvarB 253]
      simp [extValEqAux]
    · -- decode_then_encode: forall r : Array<RleRun>[0..511]: (canonical_runs(r) && expanded_len(r) <= 511) -> encode(decode(r)) == r
      unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      simp only [↓reduceIte]
      intro v hv
      obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff v).mp hv
      unfold evalExtPredValAux
      simp only [↓reduceIte]
      let envR := envRt.bind "r" (runsToV3Val runs)
      have hvarR : ∀ f, evalExtExpr (f + 1) envR (.var "r") = runsToV3Val runs := fun _ => rfl
      have hcanE : evalExtExpr 253 envR (.call "canonical_runs" [.var "r"]) = .bool (canonicalRuns255Bool runs) :=
        eval_canonical_runs_call 242 envR runs (.var "r") rfl rfl rfl rfl hrunsLen hrb
      have hexpE : evalExtExpr 252 envR (.call "expanded_len" [.var "r"]) = .u64 (BitVec.ofNat 64 (expandedLen runs)) :=
        eval_expanded_len_call 246 envR runs (.var "r") rfl rfl rfl rfl hrunsLen hrb
      have hleE : evalExtExpr 253 envR (.binOp .le (.call "expanded_len" [.var "r"]) (.u64Lit 511#64)) =
          .bool (decide (expandedLen runs ≤ 511)) := by
        change evalExtExpr 253 envR _ = _
        unfold evalExtExpr; rw [hexpE]
        have h511 : evalExtExpr 252 envR (.u64Lit 511#64) = .u64 511#64 := rfl
        rw [h511]; unfold extValOrd; dsimp only
        have hexpBound := expandedLen_le_of_lt256 runs hrb
        simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast, Nat.mod_eq_of_lt (by omega : expandedLen runs < 2 ^ 64)]
        apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
      have hguardE : evalExtExpr 254 envR
          (.binOp .and (.call "canonical_runs" [.var "r"]) (.binOp .le (.call "expanded_len" [.var "r"]) (.u64Lit 511#64))) =
          .bool (canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) := by
        change evalExtExpr 254 envR _ = _
        unfold evalExtExpr; rw [hcanE, hleE]
        cases canonicalRuns255Bool runs <;> rfl
      change evalExtExpr 255 envR _ = .bool true
      unfold evalExtExpr
      rw [hguardE]
      cases hgb : (canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hgb
        have hcan : canonicalRuns255 runs := (canonicalRuns255Bool_iff runs).mp hgb.1
        have hexpLe : expandedLen runs ≤ 511 := hgb.2
        have hinv : rleInv (runsToV3Val runs) = some (.bytes (expandRuns runs)) := by
          simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb,
                     hrunsLen, hgb.1, hexpLe, decide_true, Bool.and_self, ↓reduceIte]
        have hfwd : rleFwd (.bytes (expandRuns runs)) = some (runsToV3Val runs) := by
          simp only [rleFwd, expandRuns_length, hexpLe, ↓reduceIte, rleEncode255_expandRuns runs hcan]
        have hdecE : evalExtExpr 252 envR (.call "decode" [.var "r"]) = .bytes (expandRuns runs) := by
          change (match evalExtExpr 251 envR (.var "r") with | ExtVal.err => ExtVal.err | v => (rleInv v).getD ExtVal.err) = _
          rw [hvarR 250]; dsimp only [runsToV3Val]; rw [show ExtVal.arr (runs.map rleRunVal) = runsToV3Val runs from rfl, hinv]; rfl
        have hencE : evalExtExpr 253 envR (.call "encode" [.call "decode" [.var "r"]]) = runsToV3Val runs := by
          change (match evalExtExpr 252 envR (.call "decode" [.var "r"]) with | ExtVal.err => ExtVal.err | v => (rleFwd v).getD ExtVal.err) = _
          rw [hdecE]; dsimp only; rw [hfwd]; rfl
        have hrhsE : evalExtExpr 254 envR (.binOp .eq (.call "encode" [.call "decode" [.var "r"]]) (.var "r")) = .bool true := by
          change evalExtExpr 254 envR _ = _
          unfold evalExtExpr; rw [hencE, hvarR 252, v3ValEqAux_runs_refl runs hrb]
        rw [hrhsE]

private theorem rle_budget_ok :
    WithinBudgetExtSpec (.relate rleRelateSpec) rleDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, trivial, trivial, trivial⟩
  all_goals
    intro n _ _
    unfold CostBound.totalSteps
    rw [candidateCostBound_eval]
    unfold CostVec.total BudgetExpr.eval ceilDiv
    dsimp only [rleDeploy]
    have h10 : ((1 : Nat) == 0) = false := rfl
    simp only [h10, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
               Nat.zero_mul, Nat.add_zero]
    omega

private theorem rle_non_vacuous :
    NonVacuousExt (.relate rleRelateSpec) := by
  refine ⟨by decide,
          (fun _ _ _ _ _ hr => by cases hr),
          ⟨.bytes [], runsToV3Val [],
            (v3RelateHolds_rle_iff _ _).mpr ⟨[], [], rfl, rfl, by decide, by decide, trivial, rfl⟩⟩,
          ⟨.bytes [0], runsToV3Val [],
            (fun _ hp => by cases hp),
            (hasType_rleBytes_iff _).mpr ⟨[0], rfl, by decide⟩,
            (hasType_rleRuns_iff _).mpr ⟨[], rfl, by decide, fun _ h => by cases h⟩,
            (fun _ hr => by cases hr),
            fun hrel => by
              obtain ⟨bs, runs, h1, h2, _, _, _, hexp⟩ := (v3RelateHolds_rle_iff _ _).mp hrel
              cases h1
              have hrunsNil : runs = [] := by
                have := ExtVal.arr.inj h2
                exact List.eq_nil_of_length_eq_zero (by simpa [runsToV3Val] using (congrArg List.length this).symm)
              subst hrunsNil
              cases hexp⟩⟩

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.relate { name := "rle_codec_exact", params := [], structs := [{ name := "RleRun", isLinear := false, fields := [⟨"run_len", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩, ⟨"value", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩] }], enums := [], defs := [{ name := "expanded_len", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len")) }, { name := "run_offset", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, ⟨"idx", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "idx") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "run_len")) }, { name := "canonical_runs", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.or (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ne (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))) "value")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))))) }], vocabs := [], lhs := ⟨"raw", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511)⟩, rhs := ⟨"encoded", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "base" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "run_offset" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "base") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value")))))], roundtrips := [{ name := "encode_then_decode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "b" (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b"))) }, { name := "decode_then_encode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "r" (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 511#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")))) }] }) candidateWords candidateCostBound :=
  rle_total_correct

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec (WrelaCore.Constitution.ExtendedSpec.ExtSpec.relate { name := "rle_codec_exact", params := [], structs := [{ name := "RleRun", isLinear := false, fields := [⟨"run_len", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩, ⟨"value", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩] }], enums := [], defs := [{ name := "expanded_len", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len")) }, { name := "run_offset", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, ⟨"idx", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "idx") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "run_len")) }, { name := "canonical_runs", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.or (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ne (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))) "value")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))))) }], vocabs := [], lhs := ⟨"raw", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511)⟩, rhs := ⟨"encoded", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "base" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "run_offset" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "base") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value")))))], roundtrips := [{ name := "encode_then_decode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "b" (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b"))) }, { name := "decode_then_encode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "r" (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 511#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")))) }] }) ({ stepBudget := { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, maxEffects := 0, streamWithinSteps := none, encodeStepBudget := (some { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }), decodeStepBudget := (some { linNum := 24, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }), expectedStepsNum := none, expectedStepsDen := none, expectedStepBudget := none }) candidateCostBound :=
  rle_budget_ok

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt (WrelaCore.Constitution.ExtendedSpec.ExtSpec.relate { name := "rle_codec_exact", params := [], structs := [{ name := "RleRun", isLinear := false, fields := [⟨"run_len", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩, ⟨"value", WrelaCore.Constitution.ExtendedSpec.ExtType.u8⟩] }], enums := [], defs := [{ name := "expanded_len", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len")) }, { name := "run_offset", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, ⟨"idx", WrelaCore.Constitution.ExtendedSpec.ExtType.u64⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.u64, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.sumRange "j" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "idx") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "j")) "run_len")) }, { name := "canonical_runs", params := [⟨"runs", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩], retTy := WrelaCore.Constitution.ExtendedSpec.ExtType.bool, body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ge (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.lt (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64)) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.or (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.ne (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 1#64))) "value")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "runs") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 255#64)))))) }], vocabs := [], lhs := ⟨"raw", (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511)⟩, rhs := ⟨"encoded", (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511)⟩, requires := [], ensures := [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")]), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")])), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "i" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.len (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded")) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.letIn "base" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "run_offset" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded"), (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallRange "k" (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 0#64) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "run_len") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "raw") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.add (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "base") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "k"))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.field (WrelaCore.Constitution.ExtendedSpec.ExtExpr.index (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "encoded") (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "i")) "value")))))], roundtrips := [{ name := "encode_then_decode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "b" (WrelaCore.Constitution.ExtendedSpec.ExtType.bytes 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "b"))) }, { name := "decode_then_encode", body := (WrelaCore.Constitution.ExtendedSpec.ExtExpr.forallTyped "r" (WrelaCore.Constitution.ExtendedSpec.ExtType.array (WrelaCore.Constitution.ExtendedSpec.ExtType.named "RleRun") 0 511) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.implies (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.and (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "canonical_runs" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.le (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "expanded_len" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.u64Lit 511#64))) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.binOp WrelaCore.Constitution.ExtendedSpec.ExtBinOp.eq (WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "encode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.call "decode" [(WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")])]) (WrelaCore.Constitution.ExtendedSpec.ExtExpr.var "r")))) }] }) :=
  rle_non_vacuous
