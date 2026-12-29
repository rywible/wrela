/-
  FamilyDualTargetProof: Dual-target (`RV64IM` + `Wasm`) lowering, refinement,
  paired-run noninterference, and cross-ISA behavioral equivalence proofs for the
  seven-program broad family compiled from UNMODIFIED `WrelaIR` through BOTH
  unmodified compilers (`WrelaIRToRv64` and `WrelaIRToWasm`).

  Observation-scope boundary (explicitly documented):
  - All observation equivalence and noninterference theorems in this module hold
    with respect to architectural `RV64IM` ISA observations (`Rv64ObsEvent` in
    `WrelaCore.Isa.Rv64`) and abstract WebAssembly machine observations
    (`WasmObsEvent` in `WrelaTargets.Isa.Wasm`), projected onto target-independent
    `IRObsEvent` streams (`branch`, `memLoad`, `memStore`, `divRem`, `effect`).
  - They do NOT claim protection against host microarchitectural side channels
    (JIT tiering, speculative execution, CPU caches, branch predictors, or host
    wall-clock execution timing).

  Soundness invariants:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide`, zero `bv_decide`, zero `unsafe`, zero `partial`,
    zero `implemented_by`, zero IEEE-754 floats.
  - Every end-to-end theorem binds `irObs` explicitly via `evalIRProgObs prog irIn = some (..., irObs)`.
-/
import WrelaCore.Semantics
import WrelaCore.Isa.Rv64
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.BoundedValues
import WrelaCore.Core.TracesAndDist
import WrelaTargets.Isa.Wasm
import WrelaIR
import WrelaIRToRv64
import WrelaIRToWasm
import FamilyIRSpecLib

set_option genCtorIdx false

namespace FamilyDualTargetProof

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues
open WrelaCore.Core.TracesAndDist
open WrelaTargets.Isa.Wasm
open WrelaIR
open WrelaIRToRv64
open WrelaIRToWasm
open FamilyIRSpecLib

/-! ============================================================================
    0. Small Arithmetic Helper
    ============================================================================ -/

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Canonical 5-word machine state width for `secretAuctionIR`. -/
abbrev AUCTION_WORDS : Nat := 5

/-! ============================================================================
    1. Compiled Dual-Target Artifacts (`RV64IM` & `Wasm`), Headroom & Validity
    ============================================================================ -/

-- RV64IM compiled instruction streams (100% produced by unmodified `compileIRToRv64`)
noncomputable def rv64StableFilterWords    : List InstWord := compileIRToRv64 stableFilterIR
noncomputable def rv64CanonicalUtf8Words   : List InstWord := compileIRToRv64 canonicalUtf8IR
noncomputable def rv64TreeFoldWords        : List InstWord := compileIRToRv64 treeFoldIR
noncomputable def rv64KeyedRunningSumWords : List InstWord := compileIRToRv64 keyedRunningSumIR
noncomputable def rv64FiniteDistWords      : List InstWord := compileIRToRv64 finiteDistFairBitsIR
noncomputable def rv64SeqCounterWords      : List InstWord := compileIRToRv64 seqCounterIR
noncomputable def rv64SecretAuctionWords   : List InstWord := compileIRToRv64 secretAuctionIR

-- Fast structural length & payload bounds (zero LEB128/encoder blowup in `decide`)
private def rv64ConstLen (val : U64) : Nat :=
  if BitVec.signExtend 64 (val.extractLsb' 0 12) == val then 1 else 11

private def rv64BinOpLen : IRBinOp → Nat
  | .eq | .ne | .ule | .uge => 2
  | _ => 1

private def rv64StmtLen (mode : IRMode) : IRStmt → Nat
  | .nop => 0
  | .seq s1 s2 => rv64StmtLen mode s1 + rv64StmtLen mode s2
  | .assignConst _ val => rv64ConstLen val
  | .assignMov _ _ => 1
  | .assignBinOp _ op _ _ => rv64BinOpLen op
  | .select _ _ _ _ => 5
  | .loadWord _ _ _ => 3
  | .storeWord _ _ _ => 3
  | .emitEffect _ _ _ _ => 7
  | .ifThenElse _ t e => 2 + rv64StmtLen mode t + rv64StmtLen mode e
  | .whileLoop _ _ b => 2 + rv64StmtLen mode b
  | .returnOk _ => match mode with | .pure => 2 | .machine => 4
  | .returnReject _ => match mode with | .pure => 2 | .machine => 4

private theorem rv64CompileConst_len (rd : Reg) (val : U64) :
    (WrelaIRToRv64.compileConst rd val).length = rv64ConstLen val := by
  unfold WrelaIRToRv64.compileConst rv64ConstLen
  dsimp only
  split <;> rfl

private theorem rv64CompileBinOp_len (rd rs1 rs2 : Reg) (op : IRBinOp) :
    (WrelaIRToRv64.compileBinOp rd rs1 rs2 op).length = rv64BinOpLen op := by
  cases op <;> rfl

private theorem rv64CompileStmt_len (mode : IRMode) :
    ∀ (s : IRStmt), (WrelaIRToRv64.compileStmtAbi false mode s).length = rv64StmtLen mode s
  | .nop => rfl
  | .seq s1 s2 => by
      simp only [WrelaIRToRv64.compileStmtAbi, rv64StmtLen, List.length_append,
        rv64CompileStmt_len mode s1, rv64CompileStmt_len mode s2]
  | .assignConst dst val => rv64CompileConst_len (slotReg dst) val
  | .assignMov _ _ => rfl
  | .assignBinOp dst op lhs rhs => rv64CompileBinOp_len (slotReg dst) (slotReg lhs) (slotReg rhs) op
  | .select _ _ _ _ => rfl
  | .loadWord _ _ _ => rfl
  | .storeWord _ _ _ => rfl
  | .emitEffect _ _ _ _ => rfl
  | .ifThenElse _ t e => by
      simp only [WrelaIRToRv64.compileStmtAbi, rv64StmtLen, List.length_append, List.length_cons,
        List.length_nil, rv64CompileStmt_len mode t, rv64CompileStmt_len mode e]
      omega
  | .whileLoop _ _ b => by
      simp only [WrelaIRToRv64.compileStmtAbi, rv64StmtLen, List.length_append, List.length_cons,
        List.length_nil, rv64CompileStmt_len mode b]
      omega
  | .returnOk _ => by cases mode <;> rfl
  | .returnReject _ => by cases mode <;> rfl

private theorem compileIRToRv64_len_eq (prog : IRProg) :
    (compileIRToRv64 prog).length = 25 + rv64StmtLen prog.mode prog.body := by
  simp only [compileIRToRv64, WrelaIRToRv64.compileStmt, List.length_append, rv64CompileStmt_len]
  have hpro : WrelaIRToRv64.compilePrologue.length = 21 := rfl
  have hepi : WrelaIRToRv64.compileEpilogue.length = 4 := rfl
  omega

private def familyIrStmtNodes : IRStmt → Nat
  | .nop => 1
  | .seq s1 s2 => 1 + familyIrStmtNodes s1 + familyIrStmtNodes s2
  | .ifThenElse _ t e => 1 + familyIrStmtNodes t + familyIrStmtNodes e
  | .whileLoop _ _ b => 1 + familyIrStmtNodes b
  | _ => 1

private theorem familyEncodeSignedLebGo_len_le : ∀ (fuel : Nat) (val : Int),
    (encodeSignedLebGo fuel val).length ≤ fuel + 1
  | 0, _ => by simp [encodeSignedLebGo]
  | fuel + 1, val => by
      unfold encodeSignedLebGo
      dsimp only
      split
      · simp
      · simp only [List.length_cons]
        have := familyEncodeSignedLebGo_len_le fuel (val.ediv 128)
        omega

private theorem familyEncodeI32Leb_len_le (v : BitVec 32) : (encodeI32Leb v).length ≤ 5 :=
  familyEncodeSignedLebGo_len_le 4 v.toInt

private theorem familyEncodeI64Leb_len_le (v : BitVec 64) : (encodeI64Leb v).length ≤ 10 :=
  familyEncodeSignedLebGo_len_le 9 v.toInt

private theorem encodeU32Leb_len_le_5 (n : Nat) : (encodeU32Leb n).length ≤ 5 := by
  unfold encodeU32Leb encodeU32LebGo
  split
  · simp
  · simp only [List.length_cons]
    unfold encodeU32LebGo
    split
    · simp
    · simp only [List.length_cons]
      unfold encodeU32LebGo
      split
      · simp
      · simp only [List.length_cons]
        unfold encodeU32LebGo
        split <;> simp [encodeU32LebGo]

private theorem familyEncodeMemArg_len_le (ma : MemArg) : (encodeMemArg ma).length ≤ 10 := by
  simp only [encodeMemArg, List.length_append]
  have h1 := encodeU32Leb_len_le_5 ma.align
  have h2 := encodeU32Leb_len_le_5 ma.offset
  omega

private theorem familyEncodeInstrs_append_len (a b : List WrelaTargets.Isa.Wasm.Instr) :
    (encodeInstrs (a ++ b)).length = (encodeInstrs a).length + (encodeInstrs b).length := by
  induction a with
  | nil => simp [encodeInstrs]
  | cons x xs ih => simp [encodeInstrs, ih, Nat.add_assoc]

private theorem familyEncodeInstrs_compileStmt_len_le (mode : IRMode) :
    ∀ (s : IRStmt), (encodeInstrs (WrelaIRToWasm.compileStmt mode s)).length ≤ 256 * familyIrStmtNodes s
  | .nop => by simp [WrelaIRToWasm.compileStmt, encodeInstrs, familyIrStmtNodes]
  | .seq s1 s2 => by
      simp only [WrelaIRToWasm.compileStmt, familyEncodeInstrs_append_len, familyIrStmtNodes]
      have h1 := familyEncodeInstrs_compileStmt_len_le mode s1
      have h2 := familyEncodeInstrs_compileStmt_len_le mode s2
      omega
  | .assignConst dst val => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have h1 := familyEncodeI64Leb_len_le val; have h2 := encodeU32Leb_len_le_5 dst; omega
  | .assignMov dst src => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have h1 := encodeU32Leb_len_le_5 src; have h2 := encodeU32Leb_len_le_5 dst; omega
  | .assignBinOp dst op lhs rhs => by
      cases op <;> (
        simp only [WrelaIRToWasm.compileStmt, WrelaIRToWasm.compileBinOp,
          WrelaIRToWasm.compileSafeDivU, WrelaIRToWasm.compileSafeRemU,
          familyEncodeInstrs_append_len, encodeInstrs, encodeInstr,
          List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
        have h1 := encodeU32Leb_len_le_5 dst; have h2 := encodeU32Leb_len_le_5 lhs
        have h3 := encodeU32Leb_len_le_5 rhs
        have h4 := familyEncodeI64Leb_len_le 0#64; have h5 := familyEncodeI64Leb_len_le 1#64
        omega)
  | .select dst c t f => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have h1 := encodeU32Leb_len_le_5 dst; have h2 := encodeU32Leb_len_le_5 c
      have h3 := encodeU32Leb_len_le_5 t; have h4 := encodeU32Leb_len_le_5 f
      have h5 := familyEncodeI64Leb_len_le 0#64; omega
  | .loadWord dst buf idx => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have h1 := encodeU32Leb_len_le_5 dst; have h2 := encodeU32Leb_len_le_5 idx
      have h3 := familyEncodeI32Leb_len_le 3#32; have h4 := familyEncodeMemArg_len_le (i64MemArg (wasmBufBase buf)); omega
  | .storeWord buf idx val => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have h1 := encodeU32Leb_len_le_5 idx; have h2 := encodeU32Leb_len_le_5 val
      have h3 := familyEncodeI32Leb_len_le 3#32; have h4 := familyEncodeMemArg_len_le (i64MemArg (wasmWriteBufBase buf)); omega
  | .emitEffect tag a0 a1 a2 => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have h1 := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL; have h2 := encodeU32Leb_len_le_5 EFF_ADDR_LOCAL
      have h3 := encodeU32Leb_len_le_5 tag; have h4 := encodeU32Leb_len_le_5 a0
      have h5 := encodeU32Leb_len_le_5 a1; have h6 := encodeU32Leb_len_le_5 a2
      have h7 := familyEncodeI32Leb_len_le 5#32; have h8 := familyEncodeI64Leb_len_le 1#64
      have hm0 := familyEncodeMemArg_len_le (i64MemArg WASM_EFFECT_BASE)
      have hm1 := familyEncodeMemArg_len_le (i64MemArg (WASM_EFFECT_BASE + 8))
      have hm2 := familyEncodeMemArg_len_le (i64MemArg (WASM_EFFECT_BASE + 16))
      have hm3 := familyEncodeMemArg_len_le (i64MemArg (WASM_EFFECT_BASE + 24))
      omega
  | .ifThenElse cond t e => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have hc := encodeU32Leb_len_le_5 cond; have h0 := familyEncodeI64Leb_len_le 0#64
      have ht := familyEncodeInstrs_compileStmt_len_le mode t
      have he := familyEncodeInstrs_compileStmt_len_le mode e
      omega
  | .whileLoop _ cond body => by
      simp only [WrelaIRToWasm.compileStmt, encodeInstrs, encodeInstr, familyEncodeInstrs_append_len,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have hc := encodeU32Leb_len_le_5 cond; have h0 := familyEncodeI64Leb_len_le 0#64
      have hbr := encodeU32Leb_len_le_5 1
      have hb := familyEncodeInstrs_compileStmt_len_le mode body
      omega
  | .returnOk val => by
      simp only [WrelaIRToWasm.compileStmt, compileReturnLocal, encodeInstrs, encodeInstr,
        List.length_append, List.length_cons, List.length_nil, familyIrStmtNodes]
      have hv := encodeU32Leb_len_le_5 val; have he := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL
      have hr := familyEncodeI32Leb_len_le (BitVec.ofNat 32 WASM_RET_BASE)
      have h1 := familyEncodeI64Leb_len_le 1#64
      have hm0 := familyEncodeMemArg_len_le (i64MemArg 0)
      have hm1 := familyEncodeMemArg_len_le (i64MemArg 8)
      have hm2 := familyEncodeMemArg_len_le (i64MemArg 16)
      omega
  | .returnReject err => by
      cases mode <;> (
        simp only [WrelaIRToWasm.compileStmt, compileReturnLocal, compileReturnConst,
          encodeInstrs, encodeInstr, List.length_append, List.length_cons, List.length_nil,
          familyIrStmtNodes]
        have hv := encodeU32Leb_len_le_5 err; have he := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL
        have hr := familyEncodeI32Leb_len_le (BitVec.ofNat 32 WASM_RET_BASE)
        have h0 := familyEncodeI64Leb_len_le 0#64
        have hm0 := familyEncodeMemArg_len_le (i64MemArg 0)
        have hm1 := familyEncodeMemArg_len_le (i64MemArg 8)
        have hm2 := familyEncodeMemArg_len_le (i64MemArg 16)
        omega)

private theorem familyCompileFuncBody_payload_lt (prog : IRProg)
    (hnodes : familyIrStmtNodes prog.body < 1000000) :
    (encodeFuncBodyPayload (compileFuncBody prog)).length < 2 ^ 32 - 16 := by
  simp only [encodeFuncBodyPayload, compileFuncBody, compileProgBody, familyEncodeInstrs_append_len,
    List.length_append, List.length_cons, List.length_nil]
  have hloc : (encodeVec encodeLocalDecl [{ count := 12, ty := .i64 }, { count := 1, ty := .i32 }]).length ≤ 32 := by decide
  have hepi : (encodeInstrs WrelaIRToWasm.compileEpilogue).length ≤ 128 := by
    simp only [WrelaIRToWasm.compileEpilogue, encodeInstrs, encodeInstr,
      List.length_append, List.length_cons, List.length_nil]
    have hr := familyEncodeI32Leb_len_le (BitVec.ofNat 32 WASM_RET_BASE)
    have h0 := familyEncodeI64Leb_len_le 0#64
    have he := encodeU32Leb_len_le_5 EFF_COUNT_LOCAL
    have hm0 := familyEncodeMemArg_len_le (i64MemArg 0)
    have hm1 := familyEncodeMemArg_len_le (i64MemArg 8)
    have hm2 := familyEncodeMemArg_len_le (i64MemArg 16)
    omega
  have hb := familyEncodeInstrs_compileStmt_len_le prog.mode prog.body
  omega

-- RV64IM code-size headroom bounds (every program ≤ 510 words, well below MAX_CODE_WORDS = 1020)
theorem rv64StableFilter_headroom    : rv64StableFilterWords.length ≤ 510    := by
  rw [rv64StableFilterWords, compileIRToRv64_len_eq]; decide
theorem rv64CanonicalUtf8_headroom   : rv64CanonicalUtf8Words.length ≤ 510   := by
  rw [rv64CanonicalUtf8Words, compileIRToRv64_len_eq]; decide
theorem rv64TreeFold_headroom        : rv64TreeFoldWords.length ≤ 510        := by
  rw [rv64TreeFoldWords, compileIRToRv64_len_eq]; decide
theorem rv64KeyedRunningSum_headroom : rv64KeyedRunningSumWords.length ≤ 510 := by
  rw [rv64KeyedRunningSumWords, compileIRToRv64_len_eq]; decide
theorem rv64FiniteDist_headroom      : rv64FiniteDistWords.length ≤ 510      := by
  rw [rv64FiniteDistWords, compileIRToRv64_len_eq]; decide
theorem rv64SeqCounter_headroom      : rv64SeqCounterWords.length ≤ 510      := by
  rw [rv64SeqCounterWords, compileIRToRv64_len_eq]; decide
theorem rv64SecretAuction_headroom   : rv64SecretAuctionWords.length ≤ 510   := by
  rw [rv64SecretAuctionWords, compileIRToRv64_len_eq]; decide

-- Wasm compiled modules (100% produced by unmodified `compileIRToWasm`)
noncomputable def wasmStableFilterMod    : WasmModule := compileIRToWasm stableFilterIR
noncomputable def wasmCanonicalUtf8Mod   : WasmModule := compileIRToWasm canonicalUtf8IR
noncomputable def wasmTreeFoldMod        : WasmModule := compileIRToWasm treeFoldIR
noncomputable def wasmKeyedRunningSumMod : WasmModule := compileIRToWasm keyedRunningSumIR
noncomputable def wasmFiniteDistMod      : WasmModule := compileIRToWasm finiteDistFairBitsIR
noncomputable def wasmSeqCounterMod      : WasmModule := compileIRToWasm seqCounterIR
noncomputable def wasmSecretAuctionMod   : WasmModule := compileIRToWasm secretAuctionIR

-- Wasm binary encode/decode round-trip & static validator soundness for all 7 modules
theorem wasmStableFilterMod_encodable_and_valid :
    decodeModule (encodeModule wasmStableFilterMod) = .ok wasmStableFilterMod ∧
    validateModule wasmStableFilterMod = .ok ⟨wasmStableFilterMod⟩ :=
  compileIRToWasm_encodable_and_valid stableFilterIR stableFilterIR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

theorem wasmCanonicalUtf8Mod_encodable_and_valid :
    decodeModule (encodeModule wasmCanonicalUtf8Mod) = .ok wasmCanonicalUtf8Mod ∧
    validateModule wasmCanonicalUtf8Mod = .ok ⟨wasmCanonicalUtf8Mod⟩ :=
  compileIRToWasm_encodable_and_valid canonicalUtf8IR canonicalUtf8IR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

theorem wasmTreeFoldMod_encodable_and_valid :
    decodeModule (encodeModule wasmTreeFoldMod) = .ok wasmTreeFoldMod ∧
    validateModule wasmTreeFoldMod = .ok ⟨wasmTreeFoldMod⟩ :=
  compileIRToWasm_encodable_and_valid treeFoldIR treeFoldIR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

theorem wasmKeyedRunningSumMod_encodable_and_valid :
    decodeModule (encodeModule wasmKeyedRunningSumMod) = .ok wasmKeyedRunningSumMod ∧
    validateModule wasmKeyedRunningSumMod = .ok ⟨wasmKeyedRunningSumMod⟩ :=
  compileIRToWasm_encodable_and_valid keyedRunningSumIR keyedRunningSumIR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

theorem wasmFiniteDistMod_encodable_and_valid :
    decodeModule (encodeModule wasmFiniteDistMod) = .ok wasmFiniteDistMod ∧
    validateModule wasmFiniteDistMod = .ok ⟨wasmFiniteDistMod⟩ :=
  compileIRToWasm_encodable_and_valid finiteDistFairBitsIR finiteDistFairBitsIR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

theorem wasmSeqCounterMod_encodable_and_valid :
    decodeModule (encodeModule wasmSeqCounterMod) = .ok wasmSeqCounterMod ∧
    validateModule wasmSeqCounterMod = .ok ⟨wasmSeqCounterMod⟩ :=
  compileIRToWasm_encodable_and_valid seqCounterIR seqCounterIR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

theorem wasmSecretAuctionMod_encodable_and_valid :
    decodeModule (encodeModule wasmSecretAuctionMod) = .ok wasmSecretAuctionMod ∧
    validateModule wasmSecretAuctionMod = .ok ⟨wasmSecretAuctionMod⟩ :=
  compileIRToWasm_encodable_and_valid secretAuctionIR secretAuctionIR_wf
    (familyCompileFuncBody_payload_lt _ (by decide))

/-! ============================================================================
    2. RV64IM End-to-End Theorems for All 7 Broad-Family Programs
    ============================================================================ -/

/-- **RV64IM Theorem #1 (`rv64_stable_filter_correct`)**:
    Composes `compileIRToRv64_simulates_unobs` with unchanged `stableFilterIR_correct`,
    binding `irObs` explicitly. -/
theorem rv64_stable_filter_correct (xs : List U64) (threshold : U64)
    (hlen : xs.length ≤ FILTER_MAX_LEN)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let irIn := IRInput.ofPureArray xs threshold
    ∃ steps ms' rvEvts irObs res,
      evalIRProgObs stableFilterIR irIn = some (res, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR stableFilterIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR stableFilterIR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = BitVec.ofNat 64 (filterSpec threshold xs).length ∧
      (readOutWords ms'.mem FILTER_MAX_LEN).take (filterSpec threshold xs).length = filterSpec threshold xs ∧
      (∀ k, (filterSpec threshold xs).length ≤ k → k < FILTER_MAX_LEN →
        (readOutWords ms'.mem FILTER_MAX_LEN).getD k 0#64 = 0#64) ∧
      readEffects ms'.mem 0 = [] ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound stableFilterIR).eval xs.length) := by
  dsimp only
  obtain ⟨res, hev, _, hrep, htake, hzero, heff⟩ := stableFilterIR_correct xs threshold hlen
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, hout, hreff, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs stableFilterIR stableFilterIR_wf
      (Nat.le_trans rv64StableFilter_headroom (by decide))
      (IRInput.ofPureArray xs threshold)
      (by simp [IRInput.ofPureArray]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)
      rfl hev entropyTape seedOpstTape xs.length
  exact ⟨steps, ms', rvEvts, irObs, res, hobs, hro, hrn, hpc,
    by simpa [stableFilterIR, hrep] using hx10,
    by rw [show readOutWords ms'.mem FILTER_MAX_LEN = res.outWords from hout]; exact htake,
    fun k hge hlt => by rw [show readOutWords ms'.mem FILTER_MAX_LEN = res.outWords from hout]; exact hzero k hge hlt,
    by simpa [heff] using hreff, hproj, hcost⟩

/-- **RV64IM Theorem #2 (`rv64_canonical_utf8_correct`)**:
    Composes `compileIRToRv64_simulates_unobs` with unchanged `canonicalUtf8IR_correct`,
    binding `irObs` explicitly. -/
theorem rv64_canonical_utf8_correct (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let irIn := IRInput.ofPureArray bs
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs canonicalUtf8IR irIn =
        some ({ status := 1#64, reply := if validUtf8 bs then 1#64 else 0#64, outWords := [], effects := [] }, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR canonicalUtf8IR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR canonicalUtf8IR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = (if validUtf8 bs then 1#64 else 0#64) ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound canonicalUtf8IR).eval bs.length) := by
  dsimp only
  have hev := canonicalUtf8IR_correct bs hlen
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, _, _, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs canonicalUtf8IR canonicalUtf8IR_wf
      (Nat.le_trans rv64CanonicalUtf8_headroom (by decide))
      (IRInput.ofPureArray bs)
      (by simp [IRInput.ofPureArray]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)
      rfl hev entropyTape seedOpstTape bs.length
  exact ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, hproj, hcost⟩

/-- **RV64IM Theorem #3 (`rv64_tree_fold_correct`)**:
    Composes `compileIRToRv64_simulates_unobs` with unchanged `treeFoldIR_correct`,
    binding `irObs` explicitly. -/
theorem rv64_tree_fold_correct (t : BoundedTree U64 TREE_MAX_NODES TREE_MAX_DEPTH)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let irIn := IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs treeFoldIR irIn =
        some ({ status := 1#64, reply := rawTreeFold t.tree, outWords := [], effects := [] }, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR treeFoldIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR treeFoldIR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = 1#64 ∧
      ms'.getReg .x11 = rawTreeFold t.tree ∧
      ms'.getReg .x12 = 0#64 ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound treeFoldIR).eval t.tree.nodeCount) := by
  dsimp only
  have hev := treeFoldIR_correct t
  have hlen : (encodeBoundedTreeWords t).length ≤ MAX_ARRAY_LEN := by
    unfold encodeBoundedTreeWords BoundedTree.encodeTree
    rw [encodeTreeToksWords_length, RawTree.encodePreorder_length]
    have hn := t.nodesOk; unfold TREE_MAX_NODES MAX_ARRAY_LEN at *; omega
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, ⟨hx10, hx11, hx12⟩, _, _, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs treeFoldIR treeFoldIR_wf
      (Nat.le_trans rv64TreeFold_headroom (by decide))
      (IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64)
      hlen rfl hev entropyTape seedOpstTape t.tree.nodeCount
  exact ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, hx11, hx12, hproj, hcost⟩

/-- **RV64IM Theorem #4a (`rv64_keyed_running_sum_correct`)**:
    Composes `compileIRToRv64_simulates_unobs` with unchanged `keyedRunningSumIR_step_spec`,
    binding `irObs` explicitly. -/
theorem rv64_keyed_running_sum_correct (st : List U64) (hlen : st.length = DBSP_KEYS)
    (b : KeyedDelta U64) (hval : ValidKeyedBatch b)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let irIn := mkKeyedSumInput st b
    let ksNext := dbspKeyedApplyDelta u64AddGroup (keyedStateOfList st) b
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs keyedRunningSumIR irIn =
        some ({ status := 1#64, reply := sumU64List (listOfKeyedState ksNext),
                outWords := listOfKeyedState ksNext, effects := [] }, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR keyedRunningSumIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR keyedRunningSumIR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = 1#64 ∧
      ms'.getReg .x11 = sumU64List (listOfKeyedState ksNext) ∧
      ms'.getReg .x12 = 0#64 ∧
      readOutWords ms'.mem DBSP_KEYS = listOfKeyedState ksNext ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound keyedRunningSumIR).eval b.length) := by
  dsimp only
  have hev := keyedRunningSumIR_step_spec st hlen b hval
  have hlenIn : (mkKeyedSumInput st b).inWords.length ≤ MAX_ARRAY_LEN := by
    simp only [mkKeyedSumInput, IRInput.ofMachine, List.length_append, encodeDeltaBatch_length]
    have hbl := hval.1; unfold DBSP_KEYS DBSP_BATCH_MAX MAX_ARRAY_LEN at *; omega
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, ⟨hx10, hx11, hx12⟩, hout, _, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs keyedRunningSumIR keyedRunningSumIR_wf
      (Nat.le_trans rv64KeyedRunningSum_headroom (by decide))
      (mkKeyedSumInput st b) hlenIn rfl hev entropyTape seedOpstTape b.length
  exact ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, hx11, hx12, hout, hproj, hcost⟩

/-- **RV64IM Theorem #4b (`rv64_keyed_running_sum_incremental_equiv_closed_form`)**:
    Multi-batch incremental RV64IM execution equals closed-form DBSP batch recomputation! -/
theorem rv64_keyed_running_sum_incremental_equiv_closed_form
    (batches : List (KeyedDelta U64)) (hvalid : ∀ b ∈ batches, ValidKeyedBatch b)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    ∃ stFinal : List U64,
      runKeyedRunningSumIR (List.replicate DBSP_KEYS 0#64) batches = some stFinal ∧
      stFinal.length = DBSP_KEYS ∧
      (∀ k : Fin DBSP_KEYS,
        stFinal.getD k.val 0#64 =
          dbspKeyedBatchRecompute u64AddGroup batches (BitVec.ofNat 64 k.val)) ∧
      (∀ b, ValidKeyedBatch b →
        ∃ steps ms',
          stepN steps (initRv64ForIR keyedRunningSumIR (mkKeyedSumInput stFinal b) entropyTape seedOpstTape) = some ms' ∧
          ms'.pc = HALT_ADDR ∧
          ms'.getReg .x10 = 1#64 ∧
          readOutWords ms'.mem DBSP_KEYS =
            listOfKeyedState (dbspKeyedApplyDelta u64AddGroup (keyedStateOfList stFinal) b)) := by
  obtain ⟨stFinal, hrun, hlen, hmatch⟩ := keyedRunningSum_incremental_equiv_closed_form batches hvalid
  refine ⟨stFinal, hrun, hlen, hmatch, fun b hb => ?_⟩
  obtain ⟨steps, ms', _, _, _, _, hrn, hpc, hx10, _, _, hout, _, _⟩ :=
    rv64_keyed_running_sum_correct stFinal hlen b hb entropyTape seedOpstTape
  exact ⟨steps, ms', hrn, hpc, hx10, hout⟩

/-- **RV64IM Theorem #5 (`rv64_finite_dist_correct`)**:
    Composes `compileIRToRv64_simulates_unobs` with unchanged `finiteDistFairBitsIR_correct`,
    binding `irObs` explicitly and preserving exact pushforward distribution realization
    (`RealizesDist (fairBitDist 3) ... targetDyadicDist`). -/
theorem rv64_finite_dist_correct (bv : BitVec 3)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let irIn := IRInput.ofPureArray (bitsOfBV3 bv)
    ∃ steps ms' rvEvts irObs,
      evalIRProgObs finiteDistFairBitsIR irIn =
        some ({ status := 1#64, reply := BitVec.ofNat 64 (finiteDistEval bv).val, outWords := [], effects := [] }, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR finiteDistFairBitsIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR finiteDistFairBitsIR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = BitVec.ofNat 64 (finiteDistEval bv).val ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound finiteDistFairBitsIR).eval 3) ∧
      RealizesDist (fairBitDist 3) finiteDistEval targetDyadicDist := by
  dsimp only
  have hev := finiteDistFairBitsIR_correct bv
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, _, _, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs finiteDistFairBitsIR finiteDistFairBitsIR_wf
      (Nat.le_trans rv64FiniteDist_headroom (by decide))
      (IRInput.ofPureArray (bitsOfBV3 bv))
      (by simp [IRInput.ofPureArray, bitsOfBV3, MAX_ARRAY_LEN])
      rfl hev entropyTape seedOpstTape 3
  exact ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, hx10, hproj, hcost, finiteDistFairBitsIR_realizes_dist⟩

/-- **RV64IM Theorem #6a (`rv64_seq_counter_correct`)**:
    Explicitly sequential bounded counter on RV64IM (NOT a concurrency proof),
    binding `irObs` explicitly. -/
theorem rv64_seq_counter_correct (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP)
    (s : SeqCounterState) (hi : s.count.toNat ≤ s.maxBound.toNat ∧ s.maxBound.toNat ≤ SEQ_COUNTER_CAP)
    (inp : SeqCounterInput)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let irIn := IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2
    ∃ steps ms' rvEvts irObs res s',
      evalIRProgObs seqCounterIR irIn = some (res, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR seqCounterIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR seqCounterIR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = res.status ∧
      ms'.getReg .x11 = res.reply ∧
      ms'.getReg .x12 = 0#64 ∧
      readOutWords ms'.mem 2 = [s'.count, s'.maxBound] ∧
      (seqCounterAbstractContract cap0 hcap).step s inp s'
        (decodeSeqCounterOutcome (ms'.getReg .x10) (ms'.getReg .x11)) [] ∧
      s'.maxBound = s.maxBound ∧
      projectRv64Obs rvEvts = irObs.events ∧
      ms'.cost.le ((irRv64CostBound seqCounterIR).eval 2) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hspec := seqCounterIR_eval_spec cap0 hcap s hi inp
  dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
  obtain ⟨res, hev, s', houtEq, hstepA⟩ := hspec
  have hframe := seqCounterAbstractContract_frameClosed cap0 hcap s inp s' _ _ hi trivial hstepA
  obtain ⟨steps, ms', rvEvts, irObs, hobs, hro, hrn, hpc, ⟨hx10, hx11, hx12⟩, hout, _, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates_unobs seqCounterIR seqCounterIR_wf
      (Nat.le_trans rv64SeqCounter_headroom (by decide))
      (IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2)
      (by simp [IRInput.ofMachine, MAX_ARRAY_LEN])
      rfl hev entropyTape seedOpstTape 2
  have heffNil : res.effects = [] := by
    cases inp with
    | read => exact hstepA.2.2
    | inc d => rcases hstepA with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> exact he
  exact ⟨steps, ms', rvEvts, irObs, res, s', hobs, hro, hrn, hpc, hx10, hx11,
    by simpa [heffNil] using hx12,
    by rw [show readOutWords ms'.mem 2 = res.outWords from hout, houtEq],
    by rw [hx10, hx11, ← heffNil]; exact hstepA,
    hframe, hproj, hcost⟩

noncomputable def rv64SeqCounterContract (cap0 : U64) :
    TransitionContract (List U64) SeqCounterInput U64 SeqCounterErr EffectRecord :=
  rv64MachineContract rv64SeqCounterWords 2 (irRv64CostBound seqCounterIR)
    (fun st => st = [0#64, cap0]) (seqCounterIRContract cap0).inv
    (fun _ _ => True) (seqCounterIRContract cap0).accept
    SeqCounterInput.toCmdArgs decodeSeqCounterOutcome

/-- **RV64IM Theorem #6b (`rv64_seq_counter_refines_abs`)**:
    Composes `rv64MachineContract_refines_ir` with unchanged `seqCounterIR_refines_abs`
    via `Refines.trans`. -/
theorem rv64_seq_counter_refines_abs (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    Refines (relCompInv (seqCounterIRContract cap0).inv Eq R_seqCounter)
      (rv64SeqCounterContract cap0) (seqCounterAbstractContract cap0 hcap) :=
  Refines.trans (seqCounterIR_refines_abs cap0 hcap).1.1
    (rv64MachineContract_refines_ir seqCounterIR rfl seqCounterIR_wf
      (Nat.le_trans rv64SeqCounter_headroom (by decide))
      _ _ _ _ (fun _ ⟨_, hs, _⟩ => by rw [hs]; simp [MAX_ARRAY_LEN]) _ _ (seqCounterIRContract cap0)
      rfl rfl rfl rfl
      (fun st inp hinv _ => by
        rcases hinv with ⟨s, rfl, hsInv⟩
        rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
        have hspec := seqCounterIR_eval_spec cap0 hcap s hsInv inp
        dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
        obtain ⟨res, hev, _, _, _⟩ := hspec
        exact ⟨res, hev, by unfold seqCounterIRContract; dsimp only; rw [hargs]; exact ⟨res, hev, rfl, rfl, rfl⟩⟩))
    (seqCounterIR_refines_abs cap0 hcap).2

/-- **RV64IM Theorem #7a (`rv64_secret_auction_correct`)**:
    Composes `compileIRToRv64_simulates` with unchanged `secretAuctionIR_evalObs_spec`,
    binding `irObs` explicitly and proving exact architectural observation trace equality. -/
theorem rv64_secret_auction_correct (st : List U64) (hlen : st.length = AUCTION_WORDS)
    (inp : AuctionInput)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let (st', out, effs) := auctionSpecStep st inp
    let irIn := IRInput.ofMachine st cmd a0 a1 a2
    ∃ steps ms' rvEvts irObs res,
      evalIRProgObs secretAuctionIR irIn = some (res, irObs) ∧
      stepNRv64Obs steps (initRv64ForIR secretAuctionIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
      stepN steps (initRv64ForIR secretAuctionIR irIn entropyTape seedOpstTape) = some ms' ∧
      ms'.pc = HALT_ADDR ∧
      ms'.getReg .x10 = res.status ∧
      ms'.getReg .x11 = res.reply ∧
      ms'.getReg .x12 = BitVec.ofNat 64 effs.length ∧
      readOutWords ms'.mem AUCTION_WORDS = st' ∧
      decodeAuctionOutcome (ms'.getReg .x10) (ms'.getReg .x11) = out ∧
      readEffects ms'.mem effs.length = effs ∧
      irObs.events = auctionExpectedObs st inp ∧
      projectRv64Obs rvEvts = auctionExpectedObs st inp ∧
      ms'.cost.le ((irRv64CostBound secretAuctionIR).eval AUCTION_WORDS) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
  dsimp only
  have hobs := secretAuctionIR_evalObs_spec st inp
  dsimp only at hobs; rw [hargs, hsp] at hobs; dsimp only at hobs
  obtain ⟨res, irObs, hevObs, houtEq, hdecEq, heffEq, hevtsEq⟩ := hobs
  obtain ⟨steps, ms', rvEvts, hro, hrn, hpc, ⟨hx10, hx11, hx12⟩, hout, hreff, _, hproj, hcost⟩ :=
    compileIRToRv64_simulates secretAuctionIR secretAuctionIR_wf
      (Nat.le_trans rv64SecretAuction_headroom (by decide))
      (IRInput.ofMachine st cmd a0 a1 a2)
      (by simp [IRInput.ofMachine, hlen, AUCTION_WORDS, MAX_ARRAY_LEN])
      rfl hevObs entropyTape seedOpstTape AUCTION_WORDS
  exact ⟨steps, ms', rvEvts, irObs, res, hevObs, hro, hrn, hpc, hx10, hx11,
    by rw [hx12, heffEq],
    by rw [show readOutWords ms'.mem AUCTION_WORDS = res.outWords from hout, houtEq],
    by rw [hx10, hx11, hdecEq],
    by rw [← heffEq]; exact hreff,
    hevtsEq, by rw [hproj, hevtsEq], hcost⟩

noncomputable def rv64SecretAuctionContract :
    TransitionContract (List U64) AuctionInput U64 AuctionErr EffectRecord :=
  rv64MachineContract rv64SecretAuctionWords AUCTION_WORDS (irRv64CostBound secretAuctionIR)
    auctionAbstractContract.init auctionAbstractContract.inv
    auctionAbstractContract.dom auctionAbstractContract.accept
    AuctionInput.toCmdArgs decodeAuctionOutcome

/-- **RV64IM Theorem #7b (`rv64_secret_auction_refines_abs`)**:
    `rv64SecretAuctionContract` refines `auctionAbstractContract` via `Refines Eq`. -/
theorem rv64_secret_auction_refines_abs :
    Refines Eq rv64SecretAuctionContract auctionAbstractContract :=
  rv64MachineContract_refines_ir secretAuctionIR rfl secretAuctionIR_wf
    (Nat.le_trans rv64SecretAuction_headroom (by decide))
    auctionAbstractContract.init auctionAbstractContract.inv
    auctionAbstractContract.dom auctionAbstractContract.accept
    (fun _ hinv => by rw [hinv.1]; decide)
    AuctionInput.toCmdArgs decodeAuctionOutcome auctionAbstractContract rfl rfl rfl rfl
    (fun st inp _ _ => by
      rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
      rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
      have hspec := secretAuctionIR_eval_spec st inp
      dsimp only at hspec; rw [hargs, hsp] at hspec; dsimp only at hspec
      obtain ⟨res, hev, hout, hdec, heff⟩ := hspec
      exact ⟨res, hev, by unfold auctionAbstractContract; dsimp only; rw [hout, hdec, heff, hsp]⟩)

/-! ============================================================================
    3. Wasm End-to-End Theorems for All 7 Broad-Family Programs
    ============================================================================ -/

/-- **Wasm Theorem #1 (`wasm_stable_filter_correct`)**:
    Composes `compileIRToWasm_simulates_unobs` with unchanged `stableFilterIR_correct`,
    binding `irObs` explicitly. -/
theorem wasm_stable_filter_correct (xs : List U64) (threshold : U64)
    (hlen : xs.length ≤ FILTER_MAX_LEN) :
    let irIn := IRInput.ofPureArray xs threshold
    ∃ fuel0 memFinal cost wasmObs irObs res,
      evalIRProgObs stableFilterIR irIn = some (res, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmStableFilterMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (BitVec.ofNat 64 (filterSpec threshold xs).length)] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = 1#64 ∧
      readWasmRetReply memFinal = BitVec.ofNat 64 (filterSpec threshold xs).length ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      (readWasmOutWords memFinal FILTER_MAX_LEN).take (filterSpec threshold xs).length = filterSpec threshold xs ∧
      (∀ k, (filterSpec threshold xs).length ≤ k → k < FILTER_MAX_LEN →
        (readWasmOutWords memFinal FILTER_MAX_LEN).getD k 0#64 = 0#64) ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound stableFilterIR).eval xs.length) := by
  dsimp only
  obtain ⟨res, hev, hst, hrep, htake, hzero, heff⟩ := stableFilterIR_correct xs threshold hlen
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs stableFilterIR stableFilterIR_wf
      (IRInput.ofPureArray xs threshold)
      (by simp [IRInput.ofPureArray]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)
      hev xs.length
  exact ⟨fuel0, memF, cost, wObs, irObs, res, hobs,
    fun fuel hf => by rw [← hrep]; exact hrun fuel hf,
    by rw [hrs, hst], by rw [hrr, hrep], by rw [hre, heff]; rfl,
    by rw [show readWasmOutWords memF FILTER_MAX_LEN = res.outWords from hout]; exact htake,
    fun k hge hlt => by rw [show readWasmOutWords memF FILTER_MAX_LEN = res.outWords from hout]; exact hzero k hge hlt,
    hproj, hcost⟩

/-- **Wasm Theorem #2 (`wasm_canonical_utf8_correct`)**:
    Composes `compileIRToWasm_simulates_unobs` with unchanged `canonicalUtf8IR_correct`,
    binding `irObs` explicitly. -/
theorem wasm_canonical_utf8_correct (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN) :
    let irIn := IRInput.ofPureArray bs
    let expected := if validUtf8 bs then 1#64 else 0#64
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs canonicalUtf8IR irIn =
        some ({ status := 1#64, reply := expected, outWords := [], effects := [] }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmCanonicalUtf8Mod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 expected] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = 1#64 ∧
      readWasmRetReply memFinal = expected ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound canonicalUtf8IR).eval bs.length) := by
  dsimp only
  have hev := canonicalUtf8IR_correct bs hlen
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, _, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs canonicalUtf8IR canonicalUtf8IR_wf
      (IRInput.ofPureArray bs)
      (by simp [IRInput.ofPureArray]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)
      hev bs.length
  exact ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hproj, hcost⟩

/-- **Wasm Theorem #3 (`wasm_tree_fold_correct`)**:
    Composes `compileIRToWasm_simulates_unobs` with unchanged `treeFoldIR_correct`,
    binding `irObs` explicitly. -/
theorem wasm_tree_fold_correct (t : BoundedTree U64 TREE_MAX_NODES TREE_MAX_DEPTH) :
    let irIn := IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs treeFoldIR irIn =
        some ({ status := 1#64, reply := rawTreeFold t.tree, outWords := [], effects := [] }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmTreeFoldMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (rawTreeFold t.tree)] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = 1#64 ∧
      readWasmRetReply memFinal = rawTreeFold t.tree ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound treeFoldIR).eval t.tree.nodeCount) := by
  dsimp only
  have hev := treeFoldIR_correct t
  have hlen : (encodeBoundedTreeWords t).length ≤ MAX_ARRAY_LEN := by
    unfold encodeBoundedTreeWords BoundedTree.encodeTree
    rw [encodeTreeToksWords_length, RawTree.encodePreorder_length]
    have hn := t.nodesOk; unfold TREE_MAX_NODES MAX_ARRAY_LEN at *; omega
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, _, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs treeFoldIR treeFoldIR_wf
      (IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64)
      hlen hev t.tree.nodeCount
  exact ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hproj, hcost⟩

/-- **Wasm Theorem #4a (`wasm_keyed_running_sum_correct`)**:
    Composes `compileIRToWasm_simulates_unobs` with unchanged `keyedRunningSumIR_step_spec`,
    binding `irObs` explicitly. -/
theorem wasm_keyed_running_sum_correct (st : List U64) (hlen : st.length = DBSP_KEYS)
    (b : KeyedDelta U64) (hval : ValidKeyedBatch b) :
    let irIn := mkKeyedSumInput st b
    let ksNext := dbspKeyedApplyDelta u64AddGroup (keyedStateOfList st) b
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs keyedRunningSumIR irIn =
        some ({ status := 1#64, reply := sumU64List (listOfKeyedState ksNext),
                outWords := listOfKeyedState ksNext, effects := [] }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmKeyedRunningSumMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (sumU64List (listOfKeyedState ksNext))] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = 1#64 ∧
      readWasmRetReply memFinal = sumU64List (listOfKeyedState ksNext) ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      readWasmOutWords memFinal DBSP_KEYS = listOfKeyedState ksNext ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound keyedRunningSumIR).eval b.length) := by
  dsimp only
  have hev := keyedRunningSumIR_step_spec st hlen b hval
  have hlenIn : (mkKeyedSumInput st b).inWords.length ≤ MAX_ARRAY_LEN := by
    simp only [mkKeyedSumInput, IRInput.ofMachine, List.length_append, encodeDeltaBatch_length]
    have hbl := hval.1; unfold DBSP_KEYS DBSP_BATCH_MAX MAX_ARRAY_LEN at *; omega
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs keyedRunningSumIR keyedRunningSumIR_wf
      (mkKeyedSumInput st b) hlenIn hev b.length
  exact ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, hproj, hcost⟩

/-- **Wasm Theorem #4b (`wasm_keyed_running_sum_incremental_equiv_closed_form`)**:
    Multi-batch incremental Wasm execution equals closed-form DBSP batch recomputation! -/
theorem wasm_keyed_running_sum_incremental_equiv_closed_form
    (batches : List (KeyedDelta U64)) (hvalid : ∀ b ∈ batches, ValidKeyedBatch b) :
    ∃ stFinal : List U64,
      runKeyedRunningSumIR (List.replicate DBSP_KEYS 0#64) batches = some stFinal ∧
      stFinal.length = DBSP_KEYS ∧
      (∀ k : Fin DBSP_KEYS,
        stFinal.getD k.val 0#64 =
          dbspKeyedBatchRecompute u64AddGroup batches (BitVec.ofNat 64 k.val)) ∧
      (∀ b, ValidKeyedBatch b →
        ∃ fuel0 memF cost wObs,
          (∀ fuel, fuel0 ≤ fuel →
            execModuleObs wasmKeyedRunningSumMod "wrela_entry"
              (wasmArgsOfIRInput (mkKeyedSumInput stFinal b))
              (initWasmMemForIR (mkKeyedSumInput stFinal b)) fuel =
              .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
          readWasmRetStatus memF = 1#64 ∧
          readWasmOutWords memF DBSP_KEYS =
            listOfKeyedState (dbspKeyedApplyDelta u64AddGroup (keyedStateOfList stFinal) b)) := by
  obtain ⟨stFinal, hrun, hlen, hmatch⟩ := keyedRunningSum_incremental_equiv_closed_form batches hvalid
  refine ⟨stFinal, hrun, hlen, hmatch, fun b hb => ?_⟩
  obtain ⟨fuel0, memF, cost, wObs, _, _, hrunW, hrs, hrr, _, hout, _, _⟩ :=
    wasm_keyed_running_sum_correct stFinal hlen b hb
  exact ⟨fuel0, memF, cost, wObs, fun fuel hf => by rw [hrr]; exact hrunW fuel hf, hrs, hout⟩

/-- **Wasm Theorem #5 (`wasm_finite_dist_correct`)**:
    Composes `compileIRToWasm_simulates_unobs` with unchanged `finiteDistFairBitsIR_correct`,
    binding `irObs` explicitly and preserving exact pushforward distribution realization
    (`RealizesDist (fairBitDist 3) ... targetDyadicDist`). -/
theorem wasm_finite_dist_correct (bv : BitVec 3) :
    let irIn := IRInput.ofPureArray (bitsOfBV3 bv)
    ∃ fuel0 memFinal cost wasmObs irObs,
      evalIRProgObs finiteDistFairBitsIR irIn =
        some ({ status := 1#64, reply := BitVec.ofNat 64 (finiteDistEval bv).val, outWords := [], effects := [] }, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmFiniteDistMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 (BitVec.ofNat 64 (finiteDistEval bv).val)] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = 1#64 ∧
      readWasmRetReply memFinal = BitVec.ofNat 64 (finiteDistEval bv).val ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound finiteDistFairBitsIR).eval 3) ∧
      RealizesDist (fairBitDist 3) finiteDistEval targetDyadicDist := by
  dsimp only
  have hev := finiteDistFairBitsIR_correct bv
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, _, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs finiteDistFairBitsIR finiteDistFairBitsIR_wf
      (IRInput.ofPureArray (bitsOfBV3 bv))
      (by simp [IRInput.ofPureArray, bitsOfBV3, MAX_ARRAY_LEN]) hev 3
  exact ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hproj, hcost, finiteDistFairBitsIR_realizes_dist⟩

/-- **Wasm Theorem #6a (`wasm_seq_counter_correct`)**:
    Explicitly sequential bounded counter on Wasm (NOT a concurrency proof),
    binding `irObs` explicitly. -/
theorem wasm_seq_counter_correct (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP)
    (s : SeqCounterState) (hi : s.count.toNat ≤ s.maxBound.toNat ∧ s.maxBound.toNat ≤ SEQ_COUNTER_CAP)
    (inp : SeqCounterInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let irIn := IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2
    ∃ fuel0 memFinal cost wasmObs irObs res s',
      evalIRProgObs seqCounterIR irIn = some (res, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmSeqCounterMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 res.reply] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = res.status ∧
      readWasmRetReply memFinal = res.reply ∧
      readWasmRetEffCnt memFinal = 0#64 ∧
      readWasmOutWords memFinal 2 = [s'.count, s'.maxBound] ∧
      (seqCounterAbstractContract cap0 hcap).step s inp s'
        (decodeSeqCounterOutcome (readWasmRetStatus memFinal) (readWasmRetReply memFinal)) [] ∧
      s'.maxBound = s.maxBound ∧
      projectWasmObs memFinal wasmObs = irObs.events ∧
      cost.le ((irWasmCostBound seqCounterIR).eval 2) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  dsimp only
  have hspec := seqCounterIR_eval_spec cap0 hcap s hi inp
  dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
  obtain ⟨res, hev, s', houtEq, hstepA⟩ := hspec
  have hframe := seqCounterAbstractContract_frameClosed cap0 hcap s inp s' _ _ hi trivial hstepA
  obtain ⟨fuel0, memF, cost, wObs, irObs, hobs, hrun, hrs, hrr, hre, hout, _, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates_unobs seqCounterIR seqCounterIR_wf
      (IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2)
      (by simp [IRInput.ofMachine, MAX_ARRAY_LEN]) hev 2
  have heffNil : res.effects = [] := by
    cases inp with
    | read => exact hstepA.2.2
    | inc d => rcases hstepA with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ <;> exact he
  exact ⟨fuel0, memF, cost, wObs, irObs, res, s', hobs, hrun, hrs, hrr,
    by rw [hre, heffNil]; rfl,
    by rw [show readWasmOutWords memF 2 = res.outWords from hout, houtEq],
    by rw [hrs, hrr, ← heffNil]; exact hstepA,
    hframe, hproj, hcost⟩

noncomputable def wasmSeqCounterContract (cap0 : U64) :
    TransitionContract (List U64) SeqCounterInput U64 SeqCounterErr EffectRecord :=
  wasmMachineContract wasmSeqCounterMod 2 (irWasmCostBound seqCounterIR)
    (fun st => st = [0#64, cap0]) (seqCounterIRContract cap0).inv
    (fun _ _ => True) (seqCounterIRContract cap0).accept
    SeqCounterInput.toCmdArgs decodeSeqCounterOutcome

/-- **Wasm Theorem #6b (`wasm_seq_counter_refines_abs`)**:
    Composes `wasmMachineContract_refines_ir` with unchanged `seqCounterIR_refines_abs`
    via `Refines.trans`. -/
theorem wasm_seq_counter_refines_abs (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    Refines (relCompInv (seqCounterIRContract cap0).inv Eq R_seqCounter)
      (wasmSeqCounterContract cap0) (seqCounterAbstractContract cap0 hcap) :=
  Refines.trans (seqCounterIR_refines_abs cap0 hcap).1.1
    (wasmMachineContract_refines_ir seqCounterIR seqCounterIR_wf
      _ _ _ _ (fun _ ⟨_, hs, _⟩ => by rw [hs]; simp [MAX_ARRAY_LEN]) _ _ (seqCounterIRContract cap0)
      rfl rfl rfl rfl
      (fun st inp hinv _ => by
        rcases hinv with ⟨s, rfl, hsInv⟩
        rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
        have hspec := seqCounterIR_eval_spec cap0 hcap s hsInv inp
        dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
        obtain ⟨res, hev, _, _, _⟩ := hspec
        exact ⟨res, hev, by unfold seqCounterIRContract; dsimp only; rw [hargs]; exact ⟨res, hev, rfl, rfl, rfl⟩⟩))
    (seqCounterIR_refines_abs cap0 hcap).2

/-- **Wasm Theorem #7a (`wasm_secret_auction_correct`)**:
    Composes `compileIRToWasm_simulates` with unchanged `secretAuctionIR_evalObs_spec`,
    binding `irObs` explicitly and proving trap-free termination + observation preservation. -/
theorem wasm_secret_auction_correct (st : List U64) (hlen : st.length = AUCTION_WORDS)
    (inp : AuctionInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let (st', out, effs) := auctionSpecStep st inp
    let irIn := IRInput.ofMachine st cmd a0 a1 a2
    ∃ fuel0 memFinal cost wasmObs irObs res,
      evalIRProgObs secretAuctionIR irIn = some (res, irObs) ∧
      (∀ fuel, fuel0 ≤ fuel →
        execModuleObs wasmSecretAuctionMod "wrela_entry"
          (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
          .ok [.i64 res.reply] memFinal cost wasmObs) ∧
      readWasmRetStatus memFinal = res.status ∧
      readWasmRetReply memFinal = res.reply ∧
      readWasmRetEffCnt memFinal = BitVec.ofNat 64 effs.length ∧
      readWasmOutWords memFinal AUCTION_WORDS = st' ∧
      decodeAuctionOutcome (readWasmRetStatus memFinal) (readWasmRetReply memFinal) = out ∧
      readWasmEffects memFinal effs.length = effs ∧
      irObs.events = auctionExpectedObs st inp ∧
      projectWasmObs memFinal wasmObs = auctionExpectedObs st inp ∧
      cost.le ((irWasmCostBound secretAuctionIR).eval AUCTION_WORDS) := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
  dsimp only
  have hobs := secretAuctionIR_evalObs_spec st inp
  dsimp only at hobs; rw [hargs, hsp] at hobs; dsimp only at hobs
  obtain ⟨res, irObs, hevObs, houtEq, hdecEq, heffEq, hevtsEq⟩ := hobs
  obtain ⟨fuel0, memF, cost, wObs, hrun, hrs, hrr, hre, hout, hreff, _, _, hproj, hcost⟩ :=
    compileIRToWasm_simulates secretAuctionIR secretAuctionIR_wf
      (IRInput.ofMachine st cmd a0 a1 a2)
      (by simp [IRInput.ofMachine, hlen, AUCTION_WORDS, MAX_ARRAY_LEN])
      hevObs AUCTION_WORDS
  exact ⟨fuel0, memF, cost, wObs, irObs, res, hevObs, hrun, hrs, hrr,
    by rw [hre, heffEq],
    by rw [show readWasmOutWords memF AUCTION_WORDS = res.outWords from hout, houtEq],
    by rw [hrs, hrr, hdecEq],
    by rw [← heffEq]; exact hreff,
    hevtsEq, by rw [hproj, hevtsEq], hcost⟩

noncomputable def wasmSecretAuctionContract :
    TransitionContract (List U64) AuctionInput U64 AuctionErr EffectRecord :=
  wasmMachineContract wasmSecretAuctionMod AUCTION_WORDS (irWasmCostBound secretAuctionIR)
    auctionAbstractContract.init auctionAbstractContract.inv
    auctionAbstractContract.dom auctionAbstractContract.accept
    AuctionInput.toCmdArgs decodeAuctionOutcome

/-- **Wasm Theorem #7b (`wasm_secret_auction_refines_abs`)**:
    `wasmSecretAuctionContract` refines `auctionAbstractContract` via `Refines Eq`. -/
theorem wasm_secret_auction_refines_abs :
    Refines Eq wasmSecretAuctionContract auctionAbstractContract :=
  wasmMachineContract_refines_ir secretAuctionIR secretAuctionIR_wf
    auctionAbstractContract.init auctionAbstractContract.inv
    auctionAbstractContract.dom auctionAbstractContract.accept
    (fun _ hinv => by rw [hinv.1]; decide)
    AuctionInput.toCmdArgs decodeAuctionOutcome auctionAbstractContract rfl rfl rfl rfl
    (fun st inp _ _ => by
      rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
      rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
      have hspec := secretAuctionIR_eval_spec st inp
      dsimp only at hspec; rw [hargs, hsp] at hspec; dsimp only at hspec
      obtain ⟨res, hev, hout, hdec, heff⟩ := hspec
      exact ⟨res, hev, by unfold auctionAbstractContract; dsimp only; rw [hout, hdec, heff, hsp]⟩)

/-- **Wasm Theorem #7c (`wasm_secret_auction_paired_run_ni`)**:
    Direct composition of `WrelaIRToWasm.compileIRToWasm_paired_run_ni` with UNCHANGED
    target-independent `FamilyIRSpecLib.secretAuctionIR_declassifying_ni`, proving
    termination-sensitive two-run `DeclassifyingNI` over RAW `List WasmObsEvent` traces!
    (Zero secret bid leakage before `close`; releases ONLY winning bidder & clearing
    price after `close`, never losing bids.) -/
theorem wasm_secret_auction_paired_run_ni :
    DeclassifyingNI wasmSecretAuctionContract
      (wasmObservedRun secretAuctionIR AuctionInput.toCmdArgs decodeAuctionOutcome)
      auctionPublicView auctionReleasePolicy :=
  compileIRToWasm_paired_run_ni secretAuctionIR secretAuctionIR_wf
    auctionAbstractContract.init auctionAbstractContract.inv
    auctionAbstractContract.dom auctionAbstractContract.accept
    (fun _ hinv => by rw [hinv.1]; decide)
    AuctionInput.toCmdArgs decodeAuctionOutcome auctionAbstractContract rfl rfl rfl rfl
    (fun st inp _ _ => by
      rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
      rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
      have hspec := secretAuctionIR_eval_spec st inp
      dsimp only at hspec; rw [hargs, hsp] at hspec; dsimp only at hspec
      obtain ⟨res, hev, hout, hdec, heff⟩ := hspec
      exact ⟨res, hev, by unfold auctionAbstractContract; dsimp only; rw [hout, hdec, heff, hsp]⟩)
    auctionPublicView auctionReleasePolicy
    secretAuctionIR_declassifying_ni

/-! ============================================================================
    4. Unified Cross-ISA Behavioral Equivalence Theorem (`dual_target_family_equiv`)
    ============================================================================ -/

/-- **Cross-ISA Behavioral Equivalence Theorem (`dual_target_family_equiv`)**:
    Proves that for ALL 7 broad-family programs compiled from the EXACT SAME unmodified
    `WrelaIR` definitions through unmodified `compileIRToRv64` and `compileIRToWasm`,
    the RV64IM execution (under ANY Zkr entropy tape) and the Wasm execution produce
    IDENTICAL logical replies, status codes, output/state words, emitted effects, AND
    identical projected IR observation traces (`projectRv64Obs rvEvts = projectWasmObs memF wObs`)! -/
theorem dual_target_family_equiv
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    -- 1. `stableFilterIR`
    (∀ (xs : List U64) (threshold : U64), xs.length ≤ FILTER_MAX_LEN →
      let irIn := IRInput.ofPureArray xs threshold
      ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
        evalIRProgObs stableFilterIR irIn = some (res, irObs) ∧
        stepNRv64Obs steps (initRv64ForIR stableFilterIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
        (∀ fuel, fuel0 ≤ fuel →
          execModuleObs wasmStableFilterMod "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
            .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
        ms'.getReg .x10 = readWasmRetReply memF ∧
        readOutWords ms'.mem FILTER_MAX_LEN = readWasmOutWords memF FILTER_MAX_LEN ∧
        projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) ∧
    -- 2. `canonicalUtf8IR`
    (∀ (bs : List U64), bs.length ≤ UTF8_MAX_LEN →
      let irIn := IRInput.ofPureArray bs
      ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
        evalIRProgObs canonicalUtf8IR irIn = some (res, irObs) ∧
        stepNRv64Obs steps (initRv64ForIR canonicalUtf8IR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
        (∀ fuel, fuel0 ≤ fuel →
          execModuleObs wasmCanonicalUtf8Mod "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
            .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
        ms'.getReg .x10 = readWasmRetReply memF ∧
        projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) ∧
    -- 3. `treeFoldIR`
    (∀ (t : BoundedTree U64 TREE_MAX_NODES TREE_MAX_DEPTH),
      let irIn := IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64
      ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
        evalIRProgObs treeFoldIR irIn = some (res, irObs) ∧
        stepNRv64Obs steps (initRv64ForIR treeFoldIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
        (∀ fuel, fuel0 ≤ fuel →
          execModuleObs wasmTreeFoldMod "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
            .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
        ms'.getReg .x10 = readWasmRetStatus memF ∧
        ms'.getReg .x11 = readWasmRetReply memF ∧
        ms'.getReg .x12 = readWasmRetEffCnt memF ∧
        projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) ∧
    -- 4. `keyedRunningSumIR`
    (∀ (st : List U64) (b : KeyedDelta U64), st.length = DBSP_KEYS → ValidKeyedBatch b →
      let irIn := mkKeyedSumInput st b
      ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
        evalIRProgObs keyedRunningSumIR irIn = some (res, irObs) ∧
        stepNRv64Obs steps (initRv64ForIR keyedRunningSumIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
        (∀ fuel, fuel0 ≤ fuel →
          execModuleObs wasmKeyedRunningSumMod "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
            .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
        ms'.getReg .x10 = readWasmRetStatus memF ∧
        ms'.getReg .x11 = readWasmRetReply memF ∧
        ms'.getReg .x12 = readWasmRetEffCnt memF ∧
        readOutWords ms'.mem DBSP_KEYS = readWasmOutWords memF DBSP_KEYS ∧
        projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) ∧
    -- 5. `finiteDistFairBitsIR`
    (∀ (bv : BitVec 3),
      let irIn := IRInput.ofPureArray (bitsOfBV3 bv)
      ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
        evalIRProgObs finiteDistFairBitsIR irIn = some (res, irObs) ∧
        stepNRv64Obs steps (initRv64ForIR finiteDistFairBitsIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
        (∀ fuel, fuel0 ≤ fuel →
          execModuleObs wasmFiniteDistMod "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
            .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
        ms'.getReg .x10 = readWasmRetReply memF ∧
        projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) ∧
    -- 6. `seqCounterIR`
    (∀ (cap0 : U64), cap0.toNat ≤ SEQ_COUNTER_CAP → ∀ (s : SeqCounterState),
      (s.count.toNat ≤ s.maxBound.toNat ∧ s.maxBound.toNat ≤ SEQ_COUNTER_CAP) →
      ∀ (inp : SeqCounterInput),
        let (cmd, a0, a1, a2) := inp.toCmdArgs
        let irIn := IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2
        ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
          evalIRProgObs seqCounterIR irIn = some (res, irObs) ∧
          stepNRv64Obs steps (initRv64ForIR seqCounterIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
          (∀ fuel, fuel0 ≤ fuel →
            execModuleObs wasmSeqCounterMod "wrela_entry"
              (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
              .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
          ms'.getReg .x10 = readWasmRetStatus memF ∧
          ms'.getReg .x11 = readWasmRetReply memF ∧
          ms'.getReg .x12 = readWasmRetEffCnt memF ∧
          readOutWords ms'.mem 2 = readWasmOutWords memF 2 ∧
          projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) ∧
    -- 7. `secretAuctionIR`
    (∀ (st : List U64) (inp : AuctionInput), st.length = AUCTION_WORDS →
      let (cmd, a0, a1, a2) := inp.toCmdArgs
      let irIn := IRInput.ofMachine st cmd a0 a1 a2
      ∃ steps ms' rvEvts fuel0 memF cost wObs irObs res,
        evalIRProgObs secretAuctionIR irIn = some (res, irObs) ∧
        stepNRv64Obs steps (initRv64ForIR secretAuctionIR irIn entropyTape seedOpstTape) = some (ms', rvEvts) ∧
        (∀ fuel, fuel0 ≤ fuel →
          execModuleObs wasmSecretAuctionMod "wrela_entry"
            (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel =
            .ok [.i64 (readWasmRetReply memF)] memF cost wObs) ∧
        ms'.getReg .x10 = readWasmRetStatus memF ∧
        ms'.getReg .x11 = readWasmRetReply memF ∧
        ms'.getReg .x12 = readWasmRetEffCnt memF ∧
        readOutWords ms'.mem AUCTION_WORDS = readWasmOutWords memF AUCTION_WORDS ∧
        readEffects ms'.mem (ms'.getReg .x12).toNat = readWasmEffects memF (readWasmRetEffCnt memF).toNat ∧
        projectRv64Obs rvEvts = irObs.events ∧ projectWasmObs memF wObs = irObs.events) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `stableFilterIR`
    intro xs threshold hlen; dsimp only
    obtain ⟨res, hev, _, _, _, _, _⟩ := stableFilterIR_correct xs threshold hlen
    obtain ⟨steps, ms', rvEvts, irObs1, hobs1, hro, _, _, hx10, houtR, _, _, hprojR, _⟩ :=
      compileIRToRv64_simulates_unobs stableFilterIR stableFilterIR_wf
        (Nat.le_trans rv64StableFilter_headroom (by decide))
        (IRInput.ofPureArray xs threshold)
        (by simp [IRInput.ofPureArray]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)
        rfl hev entropyTape seedOpstTape xs.length
    obtain ⟨fuel0, memF, cost, wObs, irObs2, hobs2, hrunW, _, hrr, _, houtW, _, _, _, hprojW, _⟩ :=
      compileIRToWasm_simulates_unobs stableFilterIR stableFilterIR_wf
        (IRInput.ofPureArray xs threshold)
        (by simp [IRInput.ofPureArray]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)
        hev xs.length
    have hobsEq : irObs1 = irObs2 := (Prod.mk.inj (Option.some.inj (hobs1.symm.trans hobs2))).2
    subst hobsEq
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, res, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by have hx10' : ms'.getReg .x10 = res.reply := by simpa [stableFilterIR] using hx10
         rw [hx10', hrr],
      by change readOutWords ms'.mem stableFilterIR.outWords = readWasmOutWords memF stableFilterIR.outWords
         rw [houtR, houtW],
      hprojR, hprojW⟩
  · -- 2. `canonicalUtf8IR`
    intro bs hlen; dsimp only
    obtain ⟨steps, ms', rvEvts, irObs1, hobs1, hro, _, _, hx10, hprojR, _⟩ :=
      rv64_canonical_utf8_correct bs hlen entropyTape seedOpstTape
    obtain ⟨fuel0, memF, cost, wObs, irObs2, hobs2, hrunW, _, hrr, _, hprojW, _⟩ :=
      wasm_canonical_utf8_correct bs hlen
    have hobsEq : irObs1 = irObs2 := (Prod.mk.inj (Option.some.inj (hobs1.symm.trans hobs2))).2
    subst hobsEq
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, _, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by rw [hx10, hrr], hprojR, hprojW⟩
  · -- 3. `treeFoldIR`
    intro t; dsimp only
    obtain ⟨steps, ms', rvEvts, irObs1, hobs1, hro, _, _, hx10, hx11, hx12, hprojR, _⟩ :=
      rv64_tree_fold_correct t entropyTape seedOpstTape
    obtain ⟨fuel0, memF, cost, wObs, irObs2, hobs2, hrunW, hrs, hrr, hre, hprojW, _⟩ :=
      wasm_tree_fold_correct t
    have hobsEq : irObs1 = irObs2 := (Prod.mk.inj (Option.some.inj (hobs1.symm.trans hobs2))).2
    subst hobsEq
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, _, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by rw [hx10, hrs], by rw [hx11, hrr], by rw [hx12, hre], hprojR, hprojW⟩
  · -- 4. `keyedRunningSumIR`
    intro st b hlen hval; dsimp only
    obtain ⟨steps, ms', rvEvts, irObs1, hobs1, hro, _, _, hx10, hx11, hx12, houtR, hprojR, _⟩ :=
      rv64_keyed_running_sum_correct st hlen b hval entropyTape seedOpstTape
    obtain ⟨fuel0, memF, cost, wObs, irObs2, hobs2, hrunW, hrs, hrr, hre, houtW, hprojW, _⟩ :=
      wasm_keyed_running_sum_correct st hlen b hval
    have hobsEq : irObs1 = irObs2 := (Prod.mk.inj (Option.some.inj (hobs1.symm.trans hobs2))).2
    subst hobsEq
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, _, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by rw [hx10, hrs], by rw [hx11, hrr], by rw [hx12, hre], by rw [houtR, houtW], hprojR, hprojW⟩
  · -- 5. `finiteDistFairBitsIR`
    intro bv; dsimp only
    obtain ⟨steps, ms', rvEvts, irObs1, hobs1, hro, _, _, hx10, hprojR, _, _⟩ :=
      rv64_finite_dist_correct bv entropyTape seedOpstTape
    obtain ⟨fuel0, memF, cost, wObs, irObs2, hobs2, hrunW, _, hrr, _, hprojW, _, _⟩ :=
      wasm_finite_dist_correct bv
    have hobsEq : irObs1 = irObs2 := (Prod.mk.inj (Option.some.inj (hobs1.symm.trans hobs2))).2
    subst hobsEq
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, _, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by rw [hx10, hrr], hprojR, hprojW⟩
  · -- 6. `seqCounterIR`
    intro cap0 hcap s hi inp
    rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
    dsimp only
    have hspec := seqCounterIR_eval_spec cap0 hcap s hi inp
    dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
    obtain ⟨res, hev, _, _, _⟩ := hspec
    obtain ⟨steps, ms', rvEvts, irObs1, hobs1, hro, _, _, ⟨hx10, hx11, hx12⟩, houtR, _, _, hprojR, _⟩ :=
      compileIRToRv64_simulates_unobs seqCounterIR seqCounterIR_wf
        (Nat.le_trans rv64SeqCounter_headroom (by decide))
        (IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2)
        (by simp [IRInput.ofMachine, MAX_ARRAY_LEN]) rfl hev entropyTape seedOpstTape 2
    obtain ⟨fuel0, memF, cost, wObs, irObs2, hobs2, hrunW, hrs, hrr, hre, houtW, _, _, _, hprojW, _⟩ :=
      compileIRToWasm_simulates_unobs seqCounterIR seqCounterIR_wf
        (IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2)
        (by simp [IRInput.ofMachine, MAX_ARRAY_LEN]) hev 2
    have hobsEq : irObs1 = irObs2 := (Prod.mk.inj (Option.some.inj (hobs1.symm.trans hobs2))).2
    subst hobsEq
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, res, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by rw [hx10, hrs], by rw [hx11, hrr], by rw [hx12, hre],
      by change readOutWords ms'.mem seqCounterIR.outWords = readWasmOutWords memF seqCounterIR.outWords
         rw [houtR, houtW],
      hprojR, hprojW⟩
  · -- 7. `secretAuctionIR`
    intro st inp hlen
    rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
    rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
    dsimp only
    have hR := rv64_secret_auction_correct st hlen inp entropyTape seedOpstTape
    have hW := wasm_secret_auction_correct st hlen inp
    dsimp only at hR hW; rw [hargs, hsp] at hR hW; dsimp only at hR hW
    obtain ⟨steps, ms', rvEvts, irObs1, res1, hobs1, hro, _, _, hx10, hx11, hx12, houtR, _, heffR, hev1, hprojR, _⟩ := hR
    obtain ⟨fuel0, memF, cost, wObs, irObs2, res2, hobs2, hrunW, hrs, hrr, hre, houtW, _, heffW, _, hprojW, _⟩ := hW
    have hpEq : (res1, irObs1) = (res2, irObs2) := Option.some.inj (hobs1.symm.trans hobs2)
    obtain ⟨hresEq, hobsEq⟩ := Prod.mk.inj hpEq
    subst hresEq; subst hobsEq
    have heffLenLt : effs.length < 2 ^ 64 := by
      have hspec := secretAuctionIR_evalObs_spec st inp
      dsimp only at hspec; rw [hargs, hsp] at hspec; dsimp only at hspec
      obtain ⟨_, _, _, _, _, he, _⟩ := hspec
      cases inp <;> simp [auctionSpecStep] at hsp <;>
        (split at hsp <;> simp only [Prod.mk.injEq] at hsp <;> obtain ⟨_, _, rfl⟩ := hsp <;> simp)
    have hcntNat : (BitVec.ofNat 64 effs.length).toNat = effs.length := bv64_toNat_ofNat_lt heffLenLt
    exact ⟨steps, ms', rvEvts, fuel0, memF, cost, wObs, irObs1, res1, hobs1, hro,
      fun fuel hf => by rw [hrr]; exact hrunW fuel hf,
      by rw [hx10, hrs], by rw [hx11, hrr], by rw [hx12, hre],
      by rw [houtR, houtW],
      by rw [hx12, hre, hcntNat, heffR, heffW],
      by rw [hprojR, hev1], by rw [hprojW, hev1]⟩

/-! ============================================================================
    5. Concrete Wasm-Level Negative Observation Theorem
    ============================================================================ -/

/-- Wasm observed runner parameterized by an explicit execution fuel budget `fuel`.
    At `fuel = progWasmFuelBound prog`, this is definitionally identical to `wasmObservedRun`. -/
noncomputable def wasmObservedRunAtFuel {I E : Type}
    (prog : IRProg) (fuel : Nat)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E) :
    ObservedRun (List U64) I U64 E EffectRecord (List WasmObsEvent) :=
  fun st inp =>
    let (cmd, a0, a1, a2) := encodeIn inp
    let irIn := IRInput.ofMachine st cmd a0 a1 a2
    match execModuleObs (compileIRToWasm prog) "wrela_entry"
        (wasmArgsOfIRInput irIn) (initWasmMemForIR irIn) fuel with
    | .ok _ memFinal _ wasmObs =>
        some (readWasmOutWords memFinal prog.outWords,
              decodeOut (readWasmRetStatus memFinal) (readWasmRetReply memFinal),
              readWasmEffects memFinal (readWasmRetEffCnt memFinal).toNat,
              wasmObs)
    | .trap _ _ _ _ => none
    | .outOfFuel _ _ _ => none

private def irBranchTrace (evts : List IRObsEvent) : List Bool :=
  evts.filterMap fun
    | .branch b => some b
    | _         => none

private def wasmBranchTrace (evts : List WasmObsEvent) : List Bool :=
  evts.filterMap fun
    | .branch b => some b
    | _         => none

private theorem projectWasmObsEvent_branch (mem : WasmMem) (e : WasmObsEvent) :
    ((projectWasmObsEvent mem e).bind fun
      | .branch b => some b
      | _         => none) =
    (match e with
      | .branch b => some b
      | _         => none) := by
  unfold projectWasmObsEvent
  split
  · rfl
  · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · rfl
  · next hnotBranch _ _ _ =>
      cases e with
      | branch b => exact absurd rfl (hnotBranch b)
      | _ => rfl

private theorem irBranchTrace_projectWasmObs (mem : WasmMem) :
    ∀ (evts : List WasmObsEvent),
      irBranchTrace (projectWasmObs mem evts) = wasmBranchTrace evts
  | [] => rfl
  | e :: rest => by
      have ih := irBranchTrace_projectWasmObs mem rest
      have h1 := projectWasmObsEvent_branch mem e
      unfold projectWasmObs irBranchTrace wasmBranchTrace at ih ⊢
      simp only [List.filterMap_cons]
      cases hp : projectWasmObsEvent mem e with
      | none =>
          rw [hp] at h1
          simp only [Option.bind_none] at h1
          rw [← h1]
          exact ih
      | some ev =>
          rw [hp] at h1
          simp only [Option.bind_some] at h1
          rw [← h1]
          cases ev <;> simp [ih]

/-- **Wasm-Level Negative Observation Theorem (`neg_wasm_auction_secret_branch_breaks_obs_ni`)**:
    Compiling `buggyAuctionBranchBidIR` (which branches on `winBid <u amount` instead of
    using branchless `select`) to Wasm produces a valid module whose RAW `List WasmObsEvent`
    observation trace STRICTLY VIOLATES Wasm-level `DeclassifyingNI` under
    `auctionPublicView` and `auctionReleasePolicy` — EVEN WHEN public pre-state, public input,
    public post-state, public reply, and emitted effects are ALL IDENTICAL across both runs! -/
theorem neg_wasm_auction_secret_branch_breaks_obs_ni :
    let buggyContract :=
      wasmMachineContract (compileIRToWasm buggyAuctionBranchBidIR) AUCTION_WORDS
        (irWasmCostBound buggyAuctionBranchBidIR)
        auctionAbstractContract.init auctionAbstractContract.inv
        auctionAbstractContract.dom auctionAbstractContract.accept
        AuctionInput.toCmdArgs decodeAuctionOutcome
    ∃ fuel0 : Nat, ∀ fuel, fuel0 ≤ fuel →
      ¬ DeclassifyingNI buggyContract
          (wasmObservedRunAtFuel buggyAuctionBranchBidIR fuel AuctionInput.toCmdArgs decodeAuctionOutcome)
          auctionPublicView auctionReleasePolicy := by
  dsimp only
  let s1 : List U64 := [1#64, 1#64, 10#64, 100#64, 0#64]
  let s2 : List U64 := [1#64, 1#64, 10#64, 100#64, 0#64]
  let i1 : AuctionInput := .submitBid 20#64 200#64
  let i2 : AuctionInput := .submitBid 20#64 50#64
  let inp1 := IRInput.ofMachine s1 1#64 20#64 200#64 0#64
  let inp2 := IRInput.ofMachine s2 1#64 20#64 50#64 0#64
  have hmap1 : (evalIRProgObs buggyAuctionBranchBidIR inp1).map (fun p => (p.1, irBranchTrace p.2.events)) =
      some ({ status := 1#64, reply := 2#64, outWords := [1#64, 2#64, 20#64, 200#64, 100#64], effects := [] },
            [true, true]) := by
    decide
  have hmap2 : (evalIRProgObs buggyAuctionBranchBidIR inp2).map (fun p => (p.1, irBranchTrace p.2.events)) =
      some ({ status := 1#64, reply := 2#64, outWords := [1#64, 2#64, 10#64, 100#64, 50#64], effects := [] },
            [true, false]) := by
    decide
  cases hev1 : evalIRProgObs buggyAuctionBranchBidIR inp1 with
  | none => simp [hev1] at hmap1
  | some p1 =>
      cases hev2 : evalIRProgObs buggyAuctionBranchBidIR inp2 with
      | none => simp [hev2] at hmap2
      | some p2 =>
          rcases p1 with ⟨res1, obs1⟩
          rcases p2 with ⟨res2, obs2⟩
          simp only [hev1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap1
          simp only [hev2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap2
          rcases hmap1 with ⟨hres1, hbr1⟩
          rcases hmap2 with ⟨hres2, hbr2⟩
          obtain ⟨f1, m1, c1, w1, hrun1, hrs1, hrr1, hre1, hout1, _, _, _, hproj1, _⟩ :=
            compileIRToWasm_simulates buggyAuctionBranchBidIR buggyAuctionBranchBidIR_wf inp1 (by decide) hev1 AUCTION_WORDS
          obtain ⟨f2, m2, c2, w2, hrun2, hrs2, hrr2, hre2, hout2, _, _, _, hproj2, _⟩ :=
            compileIRToWasm_simulates buggyAuctionBranchBidIR buggyAuctionBranchBidIR_wf inp2 (by decide) hev2 AUCTION_WORDS
          refine ⟨max f1 f2, fun fuel hfuel hni => ?_⟩
          have hx1 := hrun1 fuel (Nat.le_trans (Nat.le_max_left _ _) hfuel)
          have hx2 := hrun2 fuel (Nat.le_trans (Nat.le_max_right _ _) hfuel)
          have hwr1 : wasmObservedRunAtFuel buggyAuctionBranchBidIR fuel AuctionInput.toCmdArgs decodeAuctionOutcome s1 i1 =
              some ([1#64, 2#64, 20#64, 200#64, 100#64], .ok 2#64, [], w1) := by
            unfold wasmObservedRunAtFuel; dsimp only [i1, AuctionInput.toCmdArgs]
            rw [show IRInput.ofMachine s1 1#64 20#64 200#64 0#64 = inp1 from rfl, hx1]
            simp [hout1, hrs1, hrr1, hre1, hres1, decodeAuctionOutcome, readWasmEffects]
          have hwr2 : wasmObservedRunAtFuel buggyAuctionBranchBidIR fuel AuctionInput.toCmdArgs decodeAuctionOutcome s2 i2 =
              some ([1#64, 2#64, 10#64, 100#64, 50#64], .ok 2#64, [], w2) := by
            unfold wasmObservedRunAtFuel; dsimp only [i2, AuctionInput.toCmdArgs]
            rw [show IRInput.ofMachine s2 1#64 20#64 50#64 0#64 = inp2 from rfl, hx2]
            simp [hout2, hrs2, hrr2, hre2, hres2, decodeAuctionOutcome, readWasmEffects]
          have hpair := hni s1 s2 i1 i2 ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ trivial trivial rfl rfl
          have heffEq : auctionReleasePolicy.EffectiveEq s1 i1 (.ok 2#64) s2 i2 (.ok 2#64) :=
            ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy
              (fun h => by dsimp only [auctionReleasePolicy, i1] at h; cases h.2.2.1)
              (fun h => by dsimp only [auctionReleasePolicy, i2] at h; cases h.2.2.1)
          have hwObsEq : w1 = w2 := ((hpair.2 _ _ _ _ _ _ _ _ hwr1 hwr2).2.2 heffEq).2.2.2
          have hb1 : wasmBranchTrace w1 = [true, true] := by
            rw [← irBranchTrace_projectWasmObs m1 w1, hproj1, hbr1]
          have hb2 : wasmBranchTrace w2 = [true, false] := by
            rw [← irBranchTrace_projectWasmObs m2 w2, hproj2, hbr2]
          rw [hwObsEq] at hb1
          have hcontra : ([true, true] : List Bool) = [true, false] := hb1.symm.trans hb2
          cases hcontra

end FamilyDualTargetProof
