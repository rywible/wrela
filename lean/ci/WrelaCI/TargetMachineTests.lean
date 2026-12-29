/-
  WrelaCI.TargetMachineTests: Checked positive and negative verification suite for
  law-carrying `WrelaCore.TargetMachine` interfaces and extensible RV64 instantiations
  (`rv64im_standard_16m` and `rv64im_bulk_64m`).

  Positive checks:
    1. `pos_rv64_layouts_valid` — `rv64Standard16mLayout` and `rv64Bulk64mLayout` proved
       `MemoryLayout.Valid` (pairwise disjoint, aligned, overflow-free, secret ⊥ output).
    2. `pos_rv64_exact_code_limits` — exact 65,536-word (256 KiB) standard ceiling and
       exact 262,144-word (1 MiB) bulk ceiling accepted & round-tripped.
    3. `pos_rv64_exact_frame_limits_and_abi` — exact 4 MiB standard frame, exact 16 MiB
       bulk frame, `ExternalABI` totality/well-formedness, state/effect/checkpoint
       round-trips, and `MachineSemantics.runFuel_one` consistency.
    4. `pos_min_u64_totalCorrect_at_target_and_transferred` — concrete 7-instruction
       branchless RV64IM `min_u64` binary proved via `TotalCorrectAtTarget rv64Standard16mTarget`,
       transferred via `rv64Standard16m_totalCorrect_iff` to `TotalCorrectRv64 rv64Standard16mFrame`,
       plus `WithinBudgetAtTarget` ↔ `WithinBudgetRv64`, `NonVacuousAtTarget`, and full
       generalized `HyperSafeAtTarget` across ALL five `ExecOutcome` variants (`.haltOk`,
       `.haltReject`, `.fault`, `.timeout`, `.diverge`)!

  Negative refutations (`¬ ...`):
    1. `neg_code_oob_one_word_and_one_byte` — 1-word and 1-byte over-ceiling binaries fail
       `ProgramEncoding` and `TotalCorrectAtTarget` on both standard (65,537 words) and bulk
       (262,145 words), while 65,537 words is accepted on bulk.
    2. `neg_frame_oob_one_byte` — 1-byte OOB raw frames and payloads fail `ExternalABI` on
       both standard (`4 MiB + 1`) and bulk (`16 MiB + 1`).
    3. `neg_inconsistent_obs_erasure` — observed execution disagreeing with `sem.exec` fails
       `ObservationModel`'s `eraseObs_eq_exec` and `eraseObs_fuel_eq` laws.
    4. `neg_incompatible_layout_projection` — overlapping `secret`/`output` layout fails
       `MemoryLayout.Valid`, bulk ABI on standard layout fails `abiFitsLayout`, and
       cross-profile / over-RAM deploy fails `WithinBudgetAtTarget`.
    5. `neg_trailing_program_bytes` — 1-byte and 4-byte trailing suffixes past a valid RV64
       binary fail `ProgramEncoding.decode` and `TotalCorrectAtTarget`.

  Soundness discipline:
    - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.TargetMachine

namespace WrelaCI.TargetMachineTests

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.Canonical
open WrelaCore.TargetMachine

/-! ============================================================================
    1. Positive Tests — Validated Extensible RV64 Layouts, Exact Limits & ABI Laws
    ============================================================================ -/

/-- Both extensible RV64 memory layouts (`rv64im_standard_16m` and `rv64im_bulk_64m`)
    satisfy `MemoryLayout.Valid`, including strict disjointness of `secret` and `output`. -/
theorem pos_rv64_layouts_valid :
    rv64Standard16mLayout.Valid ∧
    rv64Bulk64mLayout.Valid ∧
    rv64Standard16mLayout.secret.disjoint rv64Standard16mLayout.output ∧
    rv64Bulk64mLayout.secret.disjoint rv64Bulk64mLayout.output :=
  ⟨rv64Standard16mLayout_valid,
   rv64Bulk64mLayout_valid,
   rv64Standard16mLayout_valid.secret_disjoint_output,
   rv64Bulk64mLayout_valid.secret_disjoint_output⟩

/-- Exact standard code-limit witness (`65,536` words = `256 KiB`). -/
def standard16mExactLimitWords : List InstWord :=
  List.replicate 65536 (encode (.ADDI .x0 .x0 0#12))

/-- Exact bulk code-limit witness (`262,144` words = `1 MiB`). -/
def bulk64mExactLimitWords : List InstWord :=
  List.replicate 262144 (encode (.ADDI .x0 .x0 0#12))

private theorem exact_code_limit_generic (cfg : Rv64FrameConfig)
    (words : List InstWord) (hlen : words.length = cfg.maxCodeWords) :
    words.length = cfg.maxCodeWords ∧
    words.length * 4 ≤ cfg.layout.maxCodeBytes ∧
    (rv64TargetMachine cfg).progEnc.validate words ∧
    (rv64TargetMachine cfg).progEnc.decode
      ((rv64TargetMachine cfg).progEnc.encode words) = some words ∧
    (rv64TargetMachine cfg).progEnc.entryConsistent words := by
  have hval : (rv64TargetMachine cfg).progEnc.validate words := by
    show words.length ≤ cfg.maxCodeWords
    omega
  have hdec := (rv64TargetMachine cfg).progEnc.decode_encode words hval
  have hentry := (rv64TargetMachine cfg).progEnc.decode_entry_consistent _ _ hdec
  have hbytes : words.length * 4 ≤ cfg.layout.maxCodeBytes := by
    have hdiv := cfg.maxCode_div4
    unfold Rv64FrameConfig.maxCodeWords at hlen
    omega
  exact ⟨hlen, hbytes, hval, hdec, hentry⟩

/-- Exact ceiling acceptance for both standard (`65,536` words / `256 KiB`) and bulk
    (`262,144` words / `1 MiB`) RV64 code profiles. -/
theorem pos_rv64_exact_code_limits :
    (standard16mExactLimitWords.length = 65536 ∧
     rv64Standard16mTarget.progEnc.validate standard16mExactLimitWords ∧
     rv64Standard16mTarget.progEnc.decode
       (rv64Standard16mTarget.progEnc.encode standard16mExactLimitWords) =
       some standard16mExactLimitWords ∧
     rv64Standard16mTarget.progEnc.entryConsistent standard16mExactLimitWords) ∧
    (bulk64mExactLimitWords.length = 262144 ∧
     rv64Bulk64mTarget.progEnc.validate bulk64mExactLimitWords ∧
     rv64Bulk64mTarget.progEnc.decode
       (rv64Bulk64mTarget.progEnc.encode bulk64mExactLimitWords) =
       some bulk64mExactLimitWords ∧
     rv64Bulk64mTarget.progEnc.entryConsistent bulk64mExactLimitWords) := by
  have hStd := exact_code_limit_generic rv64Standard16mConfig standard16mExactLimitWords
    List.length_replicate
  have hBlk := exact_code_limit_generic rv64Bulk64mConfig bulk64mExactLimitWords
    List.length_replicate
  exact ⟨⟨hStd.1, hStd.2.2.1, hStd.2.2.2.1, hStd.2.2.2.2⟩,
         ⟨hBlk.1, hBlk.2.2.1, hBlk.2.2.2.1, hBlk.2.2.2.2⟩⟩

/-- Exact maximum-size framed payloads on standard (`4 MiB - 4` payload -> `4 MiB` raw frame)
    and bulk (`16 MiB - 4` payload -> `16 MiB` raw frame). -/
def standard16mExactMaxPayload : List UInt8 :=
  List.replicate (rv64Standard16mLayout.maxFrameBytes - 4) 0xA5

def bulk64mExactMaxPayload : List UInt8 :=
  List.replicate (rv64Bulk64mLayout.maxFrameBytes - 4) 0x5A

private theorem exact_frame_limit_generic (cfg : Rv64FrameConfig)
    (payload : List UInt8) (hlen : payload.length + 4 = cfg.layout.maxFrameBytes) :
    (rv64TargetMachine cfg).abi.validLogicalIn payload ∧
    ((rv64TargetMachine cfg).abi.encodeIn payload).isSome = true ∧
    ∃ raw,
      (rv64TargetMachine cfg).abi.encodeIn payload = some raw ∧
      (rv64TargetMachine cfg).abi.rawInBytes raw = cfg.layout.maxFrameBytes ∧
      (rv64TargetMachine cfg).abi.decodeIn raw = some payload := by
  have hval : (rv64TargetMachine cfg).abi.validLogicalIn payload := by
    show payload.length + 4 ≤ cfg.layout.maxFrameBytes
    omega
  have htot := (rv64TargetMachine cfg).abi.in_total payload hval
  have hfit : payload.length + 4 ≤ cfg.layout.maxFrameBytes := hval
  let raw := encodeU32LE payload.length ++ payload
  have henc : (rv64TargetMachine cfg).abi.encodeIn payload = some raw := by
    show rv64EncodeFrame cfg.layout.maxFrameBytes payload = some raw
    unfold rv64EncodeFrame
    simp only [hfit, ↓reduceIte, raw]
  have ⟨_, hdec⟩ := (rv64TargetMachine cfg).abi.in_roundtrip payload raw hval henc
  have hrawLen : (rv64TargetMachine cfg).abi.rawInBytes raw = cfg.layout.maxFrameBytes := by
    change (encodeU32LE payload.length ++ payload).length = cfg.layout.maxFrameBytes
    simp only [List.length_append, encodeU32LE, List.length_cons, List.length_nil]
    omega
  exact ⟨hval, htot, raw, henc, hrawLen, hdec⟩

/-- Exact frame ceilings, `ExternalABI` totality/round-trip/trailing-rejection, and
    `MachineSemantics.runFuel_one` law verification. -/
theorem pos_rv64_exact_frame_limits_and_abi :
    let st : List Word := [1#64, 42#64, 0xdeadbeef#64]
    let eff : EffectRecord := { tag := 7#64, arg0 := 11#64, arg1 := 22#64, arg2 := 33#64 }
    (∃ rawStd,
      rv64Standard16mTarget.abi.encodeIn standard16mExactMaxPayload = some rawStd ∧
      rv64Standard16mTarget.abi.rawInBytes rawStd = rv64Standard16mLayout.maxFrameBytes ∧
      rv64Standard16mTarget.abi.decodeIn rawStd = some standard16mExactMaxPayload) ∧
    (∃ rawBlk,
      rv64Bulk64mTarget.abi.encodeIn bulk64mExactMaxPayload = some rawBlk ∧
      rv64Bulk64mTarget.abi.rawInBytes rawBlk = rv64Bulk64mLayout.maxFrameBytes ∧
      rv64Bulk64mTarget.abi.decodeIn rawBlk = some bulk64mExactMaxPayload) ∧
    (∃ rawSt, rv64Standard16mTarget.abi.encodeState st = some rawSt ∧
      rv64Standard16mTarget.abi.decodeState rawSt = some st) ∧
    (∃ rawEff, rv64Standard16mTarget.abi.encodeEff eff = some rawEff ∧
      rv64Standard16mTarget.abi.decodeEff rawEff = some eff) ∧
    (∃ ckpt, rv64Standard16mTarget.abi.encodeCheckpoint st = some ckpt ∧
      rv64Standard16mTarget.abi.decodeCheckpoint ckpt = some st ∧
      rv64Standard16mTarget.abi.decodeCheckpoint (ckpt ++ [0x00]) = none) ∧
    (∀ s : MachineState,
      rv64Standard16mTarget.sem.runFuel 1 s = rv64Standard16mTarget.sem.step s) := by
  intro st eff
  have hStd := exact_frame_limit_generic rv64Standard16mConfig standard16mExactMaxPayload
    (by rw [standard16mExactMaxPayload, List.length_replicate]; decide)
  have hBlk := exact_frame_limit_generic rv64Bulk64mConfig bulk64mExactMaxPayload
    (by rw [bulk64mExactMaxPayload, List.length_replicate]; decide)
  have hstVal : rv64Standard16mTarget.abi.validLogicalState st := by
    show st.length ≤ rv64Standard16mLayout.maxArrayLen
    decide
  have hle : st.length ≤ rv64Standard16mLayout.maxArrayLen := hstVal
  have hstEnc : rv64Standard16mTarget.abi.encodeState st =
      some (encodeU32LE st.length ++ encodeWords64LE st) := by
    show rv64EncodeState rv64Standard16mLayout.maxArrayLen st = _
    unfold rv64EncodeState
    simp only [hle, ↓reduceIte]
  have hstDec := rv64Standard16mTarget.abi.state_roundtrip st _ hstVal hstEnc
  have heffEnc : rv64Standard16mTarget.abi.encodeEff eff =
      some (encodeU64LE eff.tag.toNat ++ encodeU64LE eff.arg0.toNat ++
            encodeU64LE eff.arg1.toNat ++ encodeU64LE eff.arg2.toNat) := rfl
  have heffDec := rv64Standard16mTarget.abi.eff_roundtrip eff _ trivial heffEnc
  have hckEnc : rv64Standard16mTarget.abi.encodeCheckpoint st =
      some (WRELA_CHECKPOINT_MAGIC ++ encodeU32LE 1 ++ encodeU32LE st.length ++ encodeWords64LE st) := by
    show rv64EncodeCheckpoint rv64Standard16mLayout.maxArrayLen st = _
    unfold rv64EncodeCheckpoint
    simp only [hle, ↓reduceIte]
  have hckDec := rv64Standard16mTarget.abi.checkpoint_roundtrip st _ hstVal hckEnc
  have hckTrail := rv64Standard16mTarget.abi.checkpoint_rejects_trailing _ st 0x00 [] hckDec
  exact ⟨hStd.2.2, hBlk.2.2, ⟨_, hstEnc, hstDec⟩, ⟨_, heffEnc, heffDec⟩,
         ⟨_, hckEnc, hckDec, hckTrail⟩, rv64Standard16mTarget.sem.runFuel_one⟩

/-! ============================================================================
    2. Positive Test — Concrete 7-Instruction Branchless RV64IM `min_u64` Binary
       Proved via `TotalCorrectAtTarget rv64Standard16mTarget`, Transferred to
       `TotalCorrectRv64`, Plus `WithinBudgetAtTarget` ↔ `WithinBudgetRv64`,
       `NonVacuousAtTarget`, and Full Generalized `HyperSafeAtTarget`!
    ============================================================================ -/

/-- Canonical behavior for `min_u64(a : U64, b : U64) -> U64`. -/
def minU64Pure : CanonPure where
  name   := "min_u64"
  params := [{ name := "a", ty := .u64 }, { name := "b", ty := .u64 }]
  retTy  := .u64
  dom    := .boolLit true
  accept := .boolLit true
  ensure := .binOp .eq (.var "result")
              (.ifE (.binOp .le (.var "a") (.var "b")) (.var "a") (.var "b"))
  tie    := .smallest

def minU64Beh : CanonBehavior := .pure minU64Pure

/-- Canonical deployment targeting `rv64im_standard_16m`. -/
def minU64Standard16mDeploy : CanonDeploy where
  checkerVersion   := CANON_CHECKER_VERSION
  target           := "rv64im_standard_16m"
  stepBudget       := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 }
  maxEffects       := 0
  maxMemBytes      := 4096
  memoryMode       := .privateMem
  extraConstraints := []

/-- Tight 4-axis cost bound for the 7-instruction branchless `min_u64` binary (6 ALU + 1 branch). -/
def minU64Bound : CostBound where
  alu    := { constVal := 6 }
  mem    := { constVal := 0 }
  branch := { constVal := 1 }
  mulDiv := { constVal := 0 }

/-- Concrete 7-instruction branchless (constant-time) RV64IM `min_u64` binary:
    computes `min(x11, x12)` into `x10` with ZERO data-dependent branches and ZERO memory accesses,
    sets `x11 := 0` (`.ok`), and returns to `x1 = haltAddr`. -/
def minU64Prog : List InstWord :=
  [ encode (.SLTU .x5 .x11 .x12)   -- +0:  x5 := if a < b then 1 else 0
  , encode (.SUB  .x5 .x0 .x5)     -- +4:  x5 := if a < b then 0xffffffffffffffff else 0
  , encode (.XOR  .x6 .x11 .x12)   -- +8:  x6 := a ^^^ b
  , encode (.AND  .x6 .x6 .x5)     -- +12: x6 := if a < b then a ^^^ b else 0
  , encode (.XOR  .x10 .x12 .x6)   -- +16: x10 := if a < b then a else b
  , encode (.ADDI .x11 .x0 0#12)   -- +20: x11 := 0 (`.ok` status)
  , encode (.JALR .x0 .x1 0#12) ]  -- +24: return to haltAddr

/-- Bitwise branchless select identity for 64-bit `BitVec`:
    `b ^^^ ((a ^^^ b) &&& -(if a <u b then 1 else 0)) = if a.toNat ≤ b.toNat then a else b`. -/
private theorem bitvec_branchless_min (a b : Word) :
    (b ^^^ ((a ^^^ b) &&& -(if BitVec.ult a b then 1#64 else 0#64))) =
      (if a.toNat ≤ b.toNat then a else b) := by
  by_cases hlt : a.toNat < b.toNat
  · have hult : BitVec.ult a b = true := by
      simp [BitVec.ult, hlt]
    have hle : a.toNat ≤ b.toNat := Nat.le_of_lt hlt
    simp only [hult, hle, ↓reduceIte]
    have hall : (-(1#64) : Word) = BitVec.allOnes 64 := rfl
    rw [hall]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi,
               decide_true, Bool.and_true]
    cases b.getLsbD i <;> cases a.getLsbD i <;> rfl
  · have hult : BitVec.ult a b = false := by
      simp [BitVec.ult, hlt]
    simp only [hult, Bool.false_eq_true, ↓reduceIte]
    have hzero : (-(0#64) : Word) = 0#64 := rfl
    rw [hzero]
    have heq : (b ^^^ ((a ^^^ b) &&& 0#64)) = b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp
    rw [heq]
    by_cases hle : a.toNat ≤ b.toNat
    · have hab : a = b := BitVec.eq_of_toNat_eq (by omega)
      simp [hab]
    · simp [hle]

/-- Per-step constant-time observation events of `minU64Prog` on `rv64Standard16mConfig`. -/
private def minU64Ev0 : TargetObsEvent CostVec :=
  { controlDecision := CODE_BASE.toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { alu := 1 } }
private def minU64Ev1 : TargetObsEvent CostVec :=
  { controlDecision := (CODE_BASE + 4#64).toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { alu := 1 } }
private def minU64Ev2 : TargetObsEvent CostVec :=
  { controlDecision := (CODE_BASE + 8#64).toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { alu := 1 } }
private def minU64Ev3 : TargetObsEvent CostVec :=
  { controlDecision := (CODE_BASE + 12#64).toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { alu := 1 } }
private def minU64Ev4 : TargetObsEvent CostVec :=
  { controlDecision := (CODE_BASE + 16#64).toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { alu := 1 } }
private def minU64Ev5 : TargetObsEvent CostVec :=
  { controlDecision := (CODE_BASE + 20#64).toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { alu := 1 } }
private def minU64Ev6 : TargetObsEvent CostVec :=
  { controlDecision := (CODE_BASE + 24#64).toNat, touchedRanges := [], varLatencyOps := none, trapped := false, stepCost := { branch := 1 } }

/-- Expected constant-time 7-step observation trace of `minU64Prog` (100% independent of `a`, `b`,
    and exogenous entropy tapes). -/
def minU64ConstObsTrace : TargetObsTrace CostVec where
  events     := [minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3, minU64Ev4, minU64Ev5, minU64Ev6]
  terminated := true
  totalCost  := { alu := 6, mem := 0, branch := 1, mulDiv := 0 }

/-- Constant-time prefix trace of `minU64Prog` at any bounded fuel `k < 7` (`.timeout`). -/
private def minU64PrefixTrace : Nat → TargetObsTrace CostVec
  | 0 => { events := [], terminated := false, totalCost := CostVec.zero }
  | 1 => { events := [minU64Ev0], terminated := false, totalCost := { alu := 1 } }
  | 2 => { events := [minU64Ev0, minU64Ev1], terminated := false, totalCost := { alu := 2 } }
  | 3 => { events := [minU64Ev0, minU64Ev1, minU64Ev2], terminated := false, totalCost := { alu := 3 } }
  | 4 => { events := [minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3], terminated := false, totalCost := { alu := 4 } }
  | 5 => { events := [minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3, minU64Ev4], terminated := false, totalCost := { alu := 5 } }
  | 6 => { events := [minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3, minU64Ev4, minU64Ev5], terminated := false, totalCost := { alu := 6 } }
  | _ => minU64ConstObsTrace

private theorem rv64Std_execFuelObs_eq (k : Nat) (prog : List InstWord) (inp : Rv64Input) :
    rv64Standard16mTarget.obs.execFuelObs k prog inp =
      ObservationModel.execFuelObsFrom (rv64StepObs rv64Standard16mConfig)
        (rv64Classify rv64Standard16mConfig) (fun _ => "rv64_trap") (fun st => st.cost)
        (fun st => { controlDecision := st.pc.toNat, touchedRanges := rv64TouchedRanges st,
                     varLatencyOps := none, trapped := true, stepCost := CostVec.zero })
        k (rv64InitState rv64Standard16mConfig prog inp) := rfl

private theorem rv64Std_obsStep_zero_nonhalt
    {s : MachineState} (hne : s.pc ≠ rv64Standard16mConfig.haltAddr) :
    ObservationModel.execFuelObsFrom (rv64StepObs rv64Standard16mConfig)
      (rv64Classify rv64Standard16mConfig) (fun _ => "rv64_trap") (fun st => st.cost)
      (fun st => { controlDecision := st.pc.toNat, touchedRanges := rv64TouchedRanges st,
                   varLatencyOps := none, trapped := true, stepCost := CostVec.zero }) 0 s =
      (.timeout, { events := [], terminated := false, totalCost := s.cost }) := by
  have hcl : rv64Classify rv64Standard16mConfig s = none := by
    unfold rv64Classify
    rw [beq_false_of_ne hne]
    rfl
  simp only [ObservationModel.execFuelObsFrom, hcl]

private theorem rv64Std_obsStep_cons
    {k : Nat} {s s1 : MachineState} {ev : TargetObsEvent CostVec}
    {out : ExecOutcome Rv64Output CostVec} {tr : TargetObsTrace CostVec}
    (hne : s.pc ≠ rv64Standard16mConfig.haltAddr)
    (hso : rv64StepObs rv64Standard16mConfig s = some (s1, ev))
    (hrest : ObservationModel.execFuelObsFrom (rv64StepObs rv64Standard16mConfig)
      (rv64Classify rv64Standard16mConfig) (fun _ => "rv64_trap") (fun st => st.cost)
      (fun st => { controlDecision := st.pc.toNat, touchedRanges := rv64TouchedRanges st,
                   varLatencyOps := none, trapped := true, stepCost := CostVec.zero }) k s1 = (out, tr)) :
    ObservationModel.execFuelObsFrom (rv64StepObs rv64Standard16mConfig)
      (rv64Classify rv64Standard16mConfig) (fun _ => "rv64_trap") (fun st => st.cost)
      (fun st => { controlDecision := st.pc.toNat, touchedRanges := rv64TouchedRanges st,
                   varLatencyOps := none, trapped := true, stepCost := CostVec.zero }) (k + 1) s =
      (out, { events := ev :: tr.events, terminated := tr.terminated, totalCost := tr.totalCost }) := by
  have hcl : rv64Classify rv64Standard16mConfig s = none := by
    unfold rv64Classify
    rw [beq_false_of_ne hne]
    rfl
  simp only [ObservationModel.execFuelObsFrom, hcl, hso, hrest]

private theorem rv64Std_stepObs_of_pure_instr
    (s s' : MachineState) (i : Instr) (pcVal : Word) (c : CostVec)
    (hpc : s.pc = pcVal)
    (hne : pcVal ≠ rv64Standard16mConfig.haltAddr)
    (hf : s.code pcVal = some (encode i))
    (hv : i.validEncoding)
    (hNoRead : instrReadFootprint s i = none)
    (hNoWrite : instrWriteFootprint s i = none)
    (hNoVarLat : instrVarLatencyObs s i = none)
    (hCost : instrCost i = c)
    (hst : WrelaCore.Isa.Rv64.step s = some s') :
    rv64StepObs rv64Standard16mConfig s =
      some (s',
        { controlDecision := pcVal.toNat
          touchedRanges := []
          varLatencyOps := none
          trapped := false
          stepCost := c }) := by
  unfold rv64StepObs stepWithObs liftRv64ObsEvent rv64TouchedRanges
  change (if (s.pc == rv64Standard16mConfig.haltAddr) = true then none else _) = _
  rw [hpc, beq_false_of_ne hne]
  simp only [Bool.false_eq_true, ↓reduceIte, hst, hf, decode_encode i hv]
  rw [← hpc, hNoRead, hNoWrite, hNoVarLat, hCost, hpc]
  rfl

/-- Symbolic observed execution proof for `minU64Prog` on `rv64Standard16mTarget` across
    ALL fuel bounds `k : Nat`, ANY `(a, b)`, and ANY exogenous entropy tapes! -/
private theorem minU64Prog_execFuelObs_all
    (a b : Word) (env : Rv64Exogenous) :
    let inp : Rv64Input := { call := .pureCall { arrays := [], scalars := [a, b] }, exo := env }
    ∃ s7 : MachineState,
      rv64Standard16mTarget.obs.execFuelObs 7 minU64Prog inp =
        (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
         minU64ConstObsTrace) ∧
      (∀ k, k < 7 →
        rv64Standard16mTarget.obs.execFuelObs k minU64Prog inp =
          (.timeout, minU64PrefixTrace k)) ∧
      (∀ k, 7 ≤ k →
        rv64Standard16mTarget.obs.execFuelObs k minU64Prog inp =
          (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
           minU64ConstObsTrace)) ∧
      s7.pc = rv64Standard16mConfig.haltAddr ∧
      s7.getReg .x10 = (if a.toNat ≤ b.toNat then a else b) ∧
      s7.getReg .x11 = 0#64 ∧
      s7.cost = { alu := 6, mem := 0, branch := 1, mulDiv := 0 } := by
  intro inp
  let haltA := rv64Standard16mConfig.haltAddr
  let s0 := rv64InitState rv64Standard16mConfig minU64Prog inp
  have hcode : s0.code = loadWords CODE_BASE minU64Prog := rfl
  have hc0 : s0.code CODE_BASE = some (encode (.SLTU .x5 .x11 .x12)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 0 (by decide)
  have hc1 : s0.code (CODE_BASE + 4#64) = some (encode (.SUB .x5 .x0 .x5)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 1 (by decide)
  have hc2 : s0.code (CODE_BASE + 8#64) = some (encode (.XOR .x6 .x11 .x12)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 2 (by decide)
  have hc3 : s0.code (CODE_BASE + 12#64) = some (encode (.AND .x6 .x6 .x5)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 3 (by decide)
  have hc4 : s0.code (CODE_BASE + 16#64) = some (encode (.XOR .x10 .x12 .x6)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 4 (by decide)
  have hc5 : s0.code (CODE_BASE + 20#64) = some (encode (.ADDI .x11 .x0 0#12)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 5 (by decide)
  have hc6 : s0.code (CODE_BASE + 24#64) = some (encode (.JALR .x0 .x1 0#12)) := by
    simpa [hcode, minU64Prog] using loadWords_at CODE_BASE minU64Prog 6 (by decide)
  -- Step 0: SLTU x5, x11, x12
  have hs0pc : s0.pc = CODE_BASE := rfl
  have hs0x11 : s0.getReg .x11 = a := rfl
  have hs0x12 : s0.getReg .x12 = b := rfl
  have hs0x1 : s0.getReg .x1 = haltA := rfl
  have hs0cost : s0.cost = CostVec.zero := rfl
  have hst0 := step_SLTU s0 .x5 .x11 .x12 (by rw [hs0pc]; exact hc0)
  obtain ⟨s1, hs1def⟩ : ∃ s1,
      ((s0.setReg .x5 (if BitVec.ult (s0.getReg .x11) (s0.getReg .x12) then 1#64 else 0#64)).setPC
        (s0.pc + 4#64)).addCost { alu := 1 } = s1 := ⟨_, rfl⟩
  rw [hs1def] at hst0
  have ho0 := rv64Std_stepObs_of_pure_instr s0 s1 (.SLTU .x5 .x11 .x12) CODE_BASE { alu := 1 }
    hs0pc (by decide) hc0 trivial rfl rfl rfl rfl hst0
  have hs1pc : s1.pc = CODE_BASE + 4#64 := by rw [← hs1def]; simp [hs0pc]
  have hs1code : s1.code = s0.code := by rw [← hs1def]; simp
  have hs1x5 : s1.getReg .x5 = if BitVec.ult a b then 1#64 else 0#64 := by
    rw [← hs1def]; simp [hs0x11, hs0x12]
  have hs1x11 : s1.getReg .x11 = a := by rw [← hs1def]; simp [hs0x11]
  have hs1x12 : s1.getReg .x12 = b := by rw [← hs1def]; simp [hs0x12]
  have hs1x1 : s1.getReg .x1 = haltA := by rw [← hs1def]; simp [hs0x1]
  have hs1cost : s1.cost = { alu := 1 } := by rw [← hs1def]; simp [hs0cost]
  -- Step 1: SUB x5, x0, x5
  have hst1 := step_SUB s1 .x5 .x0 .x5 (by rw [hs1code, hs1pc]; exact hc1)
  obtain ⟨s2, hs2def⟩ : ∃ s2,
      ((s1.setReg .x5 (s1.getReg .x0 - s1.getReg .x5)).setPC (s1.pc + 4#64)).addCost { alu := 1 } = s2 := ⟨_, rfl⟩
  rw [hs2def] at hst1
  have ho1 := rv64Std_stepObs_of_pure_instr s1 s2 (.SUB .x5 .x0 .x5) (CODE_BASE + 4#64) { alu := 1 }
    hs1pc (by decide) (by rw [hs1code]; exact hc1) trivial rfl rfl rfl rfl hst1
  have hs2pc : s2.pc = CODE_BASE + 8#64 := by rw [← hs2def]; simp [hs1pc]; decide
  have hs2code : s2.code = s0.code := by rw [← hs2def]; simp [hs1code]
  have hs2x5 : s2.getReg .x5 = -(if BitVec.ult a b then 1#64 else 0#64) := by
    rw [← hs2def]; simp [hs1x5]
  have hs2x11 : s2.getReg .x11 = a := by rw [← hs2def]; simp [hs1x11]
  have hs2x12 : s2.getReg .x12 = b := by rw [← hs2def]; simp [hs1x12]
  have hs2x1 : s2.getReg .x1 = haltA := by rw [← hs2def]; simp [hs1x1]
  have hs2cost : s2.cost = { alu := 2 } := by rw [← hs2def]; simp [hs1cost]; rfl
  -- Step 2: XOR x6, x11, x12
  have hst2 := step_XOR s2 .x6 .x11 .x12 (by rw [hs2code, hs2pc]; exact hc2)
  obtain ⟨s3, hs3def⟩ : ∃ s3,
      ((s2.setReg .x6 (s2.getReg .x11 ^^^ s2.getReg .x12)).setPC (s2.pc + 4#64)).addCost { alu := 1 } = s3 := ⟨_, rfl⟩
  rw [hs3def] at hst2
  have ho2 := rv64Std_stepObs_of_pure_instr s2 s3 (.XOR .x6 .x11 .x12) (CODE_BASE + 8#64) { alu := 1 }
    hs2pc (by decide) (by rw [hs2code]; exact hc2) trivial rfl rfl rfl rfl hst2
  have hs3pc : s3.pc = CODE_BASE + 12#64 := by rw [← hs3def]; simp [hs2pc]; decide
  have hs3code : s3.code = s0.code := by rw [← hs3def]; simp [hs2code]
  have hs3x5 : s3.getReg .x5 = -(if BitVec.ult a b then 1#64 else 0#64) := by
    rw [← hs3def]; simp [hs2x5]
  have hs3x6 : s3.getReg .x6 = a ^^^ b := by rw [← hs3def]; simp [hs2x11, hs2x12]
  have hs3x12 : s3.getReg .x12 = b := by rw [← hs3def]; simp [hs2x12]
  have hs3x1 : s3.getReg .x1 = haltA := by rw [← hs3def]; simp [hs2x1]
  have hs3cost : s3.cost = { alu := 3 } := by rw [← hs3def]; simp [hs2cost]; rfl
  -- Step 3: AND x6, x6, x5
  have hst3 := step_AND s3 .x6 .x6 .x5 (by rw [hs3code, hs3pc]; exact hc3)
  obtain ⟨s4, hs4def⟩ : ∃ s4,
      ((s3.setReg .x6 (s3.getReg .x6 &&& s3.getReg .x5)).setPC (s3.pc + 4#64)).addCost { alu := 1 } = s4 := ⟨_, rfl⟩
  rw [hs4def] at hst3
  have ho3 := rv64Std_stepObs_of_pure_instr s3 s4 (.AND .x6 .x6 .x5) (CODE_BASE + 12#64) { alu := 1 }
    hs3pc (by decide) (by rw [hs3code]; exact hc3) trivial rfl rfl rfl rfl hst3
  have hs4pc : s4.pc = CODE_BASE + 16#64 := by rw [← hs4def]; simp [hs3pc]; decide
  have hs4code : s4.code = s0.code := by rw [← hs4def]; simp [hs3code]
  have hs4x6 : s4.getReg .x6 = (a ^^^ b) &&& -(if BitVec.ult a b then 1#64 else 0#64) := by
    rw [← hs4def]; simp [hs3x6, hs3x5]
  have hs4x12 : s4.getReg .x12 = b := by rw [← hs4def]; simp [hs3x12]
  have hs4x1 : s4.getReg .x1 = haltA := by rw [← hs4def]; simp [hs3x1]
  have hs4cost : s4.cost = { alu := 4 } := by rw [← hs4def]; simp [hs3cost]; rfl
  -- Step 4: XOR x10, x12, x6
  have hst4 := step_XOR s4 .x10 .x12 .x6 (by rw [hs4code, hs4pc]; exact hc4)
  obtain ⟨s5, hs5def⟩ : ∃ s5,
      ((s4.setReg .x10 (s4.getReg .x12 ^^^ s4.getReg .x6)).setPC (s4.pc + 4#64)).addCost { alu := 1 } = s5 := ⟨_, rfl⟩
  rw [hs5def] at hst4
  have ho4 := rv64Std_stepObs_of_pure_instr s4 s5 (.XOR .x10 .x12 .x6) (CODE_BASE + 16#64) { alu := 1 }
    hs4pc (by decide) (by rw [hs4code]; exact hc4) trivial rfl rfl rfl rfl hst4
  have hs5pc : s5.pc = CODE_BASE + 20#64 := by rw [← hs5def]; simp [hs4pc]; decide
  have hs5code : s5.code = s0.code := by rw [← hs5def]; simp [hs4code]
  have hs5x10 : s5.getReg .x10 = (if a.toNat ≤ b.toNat then a else b) := by
    rw [← hs5def]; simp [hs4x12, hs4x6, bitvec_branchless_min]
  have hs5x1 : s5.getReg .x1 = haltA := by rw [← hs5def]; simp [hs4x1]
  have hs5cost : s5.cost = { alu := 5 } := by rw [← hs5def]; simp [hs4cost]; rfl
  -- Step 5: ADDI x11, x0, 0
  have hst5 := step_ADDI s5 .x11 .x0 0#12 (by rw [hs5code, hs5pc]; exact hc5)
  obtain ⟨s6, hs6def⟩ : ∃ s6,
      ((s5.setReg .x11 (s5.getReg .x0 + BitVec.signExtend 64 0#12)).setPC (s5.pc + 4#64)).addCost { alu := 1 } = s6 := ⟨_, rfl⟩
  rw [hs6def] at hst5
  have ho5 := rv64Std_stepObs_of_pure_instr s5 s6 (.ADDI .x11 .x0 0#12) (CODE_BASE + 20#64) { alu := 1 }
    hs5pc (by decide) (by rw [hs5code]; exact hc5) trivial rfl rfl rfl rfl hst5
  have hs6pc : s6.pc = CODE_BASE + 24#64 := by rw [← hs6def]; simp [hs5pc]; decide
  have hs6code : s6.code = s0.code := by rw [← hs6def]; simp [hs5code]
  have hs6x10 : s6.getReg .x10 = (if a.toNat ≤ b.toNat then a else b) := by
    rw [← hs6def]; simp [hs5x10]
  have hs6x11 : s6.getReg .x11 = 0#64 := by rw [← hs6def]; simp
  have hs6x1 : s6.getReg .x1 = haltA := by rw [← hs6def]; simp [hs5x1]
  have hs6cost : s6.cost = { alu := 6 } := by rw [← hs6def]; simp [hs5cost]; rfl
  -- Step 6: JALR x0, x1, 0
  have hst6 := step_JALR s6 .x0 .x1 0#12 (by rw [hs6code, hs6pc]; exact hc6) (by rw [hs6x1]; decide)
  obtain ⟨s7, hs7def⟩ : ∃ s7,
      ((s6.setReg .x0 (s6.pc + 4#64)).setPC ((s6.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 } = s7 := ⟨_, rfl⟩
  rw [hs7def] at hst6
  have ho6 := rv64Std_stepObs_of_pure_instr s6 s7 (.JALR .x0 .x1 0#12) (CODE_BASE + 24#64) { branch := 1 }
    hs6pc (by decide) (by rw [hs6code]; exact hc6) trivial rfl rfl rfl rfl hst6
  have hs7pc : s7.pc = haltA := by rw [← hs7def]; simp [hs6x1]; decide
  have hs7x10 : s7.getReg .x10 = (if a.toNat ≤ b.toNat then a else b) := by
    rw [← hs7def]; simp [hs6x10]
  have hs7x11 : s7.getReg .x11 = 0#64 := by rw [← hs7def]; simp [hs6x11]
  have hs7cost : s7.cost = { alu := 6, mem := 0, branch := 1, mulDiv := 0 } := by
    rw [← hs7def]; simp [hs6cost]; rfl
  -- Non-halt PC inequalities for steps 0..6
  have hne0 : s0.pc ≠ haltA := by rw [hs0pc]; decide
  have hne1 : s1.pc ≠ haltA := by rw [hs1pc]; decide
  have hne2 : s2.pc ≠ haltA := by rw [hs2pc]; decide
  have hne3 : s3.pc ≠ haltA := by rw [hs3pc]; decide
  have hne4 : s4.pc ≠ haltA := by rw [hs4pc]; decide
  have hne5 : s5.pc ≠ haltA := by rw [hs5pc]; decide
  have hne6 : s6.pc ≠ haltA := by rw [hs6pc]; decide
  -- Full 7-step run
  have hrun7 :
      ObservationModel.execFuelObsFrom (rv64StepObs rv64Standard16mConfig)
        (rv64Classify rv64Standard16mConfig) (fun _ => "rv64_trap") (fun st => st.cost)
        (fun st => { controlDecision := st.pc.toNat, touchedRanges := rv64TouchedRanges st,
                     varLatencyOps := none, trapped := true, stepCost := CostVec.zero }) 0 s7 =
        (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
         { events := [], terminated := true, totalCost := { alu := 6, mem := 0, branch := 1, mulDiv := 0 } }) := by
    have hcl7 : rv64Classify rv64Standard16mConfig s7 =
        some (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 }) := by
      unfold rv64Classify
      change (if (s7.pc == haltA) = true then _ else none) = _
      rw [hs7pc, hs7cost]
      rfl
    unfold ObservationModel.execFuelObsFrom
    rw [hcl7, hs7cost]
  have hrun6 := rv64Std_obsStep_cons hne6 ho6 hrun7
  have hrun5 := rv64Std_obsStep_cons hne5 ho5 hrun6
  have hrun4 := rv64Std_obsStep_cons hne4 ho4 hrun5
  have hrun3 := rv64Std_obsStep_cons hne3 ho3 hrun4
  have hrun2 := rv64Std_obsStep_cons hne2 ho2 hrun3
  have hrun1 := rv64Std_obsStep_cons hne1 ho1 hrun2
  have hrun0 := rv64Std_obsStep_cons hne0 ho0 hrun1
  have hObs7 : rv64Standard16mTarget.obs.execFuelObs 7 minU64Prog inp =
      (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
       minU64ConstObsTrace) := by
    rw [rv64Std_execFuelObs_eq]
    exact hrun0
  -- Bounded-fuel prefixes `k < 7` (exact `.timeout` traces)
  have hLt7 : ∀ k, k < 7 →
      rv64Standard16mTarget.obs.execFuelObs k minU64Prog inp =
        (.timeout, minU64PrefixTrace k) := by
    intro k hk
    rw [rv64Std_execFuelObs_eq]
    match k with
    | 0 => simpa [minU64PrefixTrace, hs0cost] using rv64Std_obsStep_zero_nonhalt hne0
    | 1 =>
      have t := rv64Std_obsStep_cons hne0 ho0 (rv64Std_obsStep_zero_nonhalt hne1)
      simpa [minU64PrefixTrace, minU64Ev0, hs1cost] using t
    | 2 =>
      have t := rv64Std_obsStep_cons hne0 ho0
        (rv64Std_obsStep_cons hne1 ho1 (rv64Std_obsStep_zero_nonhalt hne2))
      simpa [minU64PrefixTrace, minU64Ev0, minU64Ev1, hs2cost] using t
    | 3 =>
      have t := rv64Std_obsStep_cons hne0 ho0
        (rv64Std_obsStep_cons hne1 ho1
          (rv64Std_obsStep_cons hne2 ho2 (rv64Std_obsStep_zero_nonhalt hne3)))
      simpa [minU64PrefixTrace, minU64Ev0, minU64Ev1, minU64Ev2, hs3cost] using t
    | 4 =>
      have t := rv64Std_obsStep_cons hne0 ho0
        (rv64Std_obsStep_cons hne1 ho1
          (rv64Std_obsStep_cons hne2 ho2
            (rv64Std_obsStep_cons hne3 ho3 (rv64Std_obsStep_zero_nonhalt hne4))))
      simpa [minU64PrefixTrace, minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3, hs4cost] using t
    | 5 =>
      have t := rv64Std_obsStep_cons hne0 ho0
        (rv64Std_obsStep_cons hne1 ho1
          (rv64Std_obsStep_cons hne2 ho2
            (rv64Std_obsStep_cons hne3 ho3
              (rv64Std_obsStep_cons hne4 ho4 (rv64Std_obsStep_zero_nonhalt hne5)))))
      simpa [minU64PrefixTrace, minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3, minU64Ev4, hs5cost] using t
    | 6 =>
      have t := rv64Std_obsStep_cons hne0 ho0
        (rv64Std_obsStep_cons hne1 ho1
          (rv64Std_obsStep_cons hne2 ho2
            (rv64Std_obsStep_cons hne3 ho3
              (rv64Std_obsStep_cons hne4 ho4
                (rv64Std_obsStep_cons hne5 ho5 (rv64Std_obsStep_zero_nonhalt hne6))))))
      simpa [minU64PrefixTrace, minU64Ev0, minU64Ev1, minU64Ev2, minU64Ev3, minU64Ev4, minU64Ev5, hs6cost] using t
    | k' + 7 => omega
  have hGe7 : ∀ k, 7 ≤ k →
      rv64Standard16mTarget.obs.execFuelObs k minU64Prog inp =
        (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
         minU64ConstObsTrace) := by
    intro k hk
    rw [rv64Std_execFuelObs_eq]
    exact ObservationModel.execFuelObsFrom_mono
      (rv64StepObs rv64Standard16mConfig) (rv64Classify rv64Standard16mConfig)
      (fun _ => "rv64_trap") (fun st => st.cost)
      (fun st => { controlDecision := st.pc.toNat, touchedRanges := rv64TouchedRanges st,
                   varLatencyOps := none, trapped := true, stepCost := CostVec.zero })
      7 k s0 _ hrun0 rfl hk
  exact ⟨s7, hObs7, hLt7, hGe7, hs7pc, hs7x10, hs7x11, hs7cost⟩

/-- Concrete 7-instruction branchless `min_u64` RV64 binary proved via
    `TotalCorrectAtTarget rv64Standard16mTarget`, transferred via
    `rv64Standard16m_totalCorrect_iff` to `TotalCorrectRv64 rv64Standard16mFrame`,
    plus `WithinBudgetAtTarget` transferred to `WithinBudgetRv64`, `NonVacuousAtTarget`
    (target-independent), and FULL generalized `HyperSafeAtTarget` across ALL five
    `ExecOutcome` variants (`.haltOk`, `.haltReject`, `.fault`, `.timeout`, `.diverge`)! -/
theorem pos_min_u64_totalCorrect_at_target_and_transferred :
    let rawBytes := rv64Standard16mTarget.progEnc.encode minU64Prog
    TotalCorrectAtTarget rv64Standard16mTarget minU64Beh rawBytes minU64Bound ∧
    WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Standard16mFrame minU64Beh minU64Prog minU64Bound ∧
    WithinBudgetAtTarget rv64Standard16mTarget minU64Beh minU64Standard16mDeploy rawBytes minU64Bound 1 1 ∧
    WrelaCore.Core.Canonical.WithinBudgetRv64 minU64Beh minU64Standard16mDeploy minU64Prog minU64Bound 1 1 ∧
    NonVacuousAtTarget rv64Standard16mTarget minU64Beh ∧
    NonVacuousAtTarget rv64Bulk64mTarget minU64Beh ∧
    HyperSafeAtTarget rv64Standard16mTarget rawBytes
      (fun inp => ∃ a b, inp.call = .pureCall { arrays := [], scalars := [a, b] })
      (fun _ _ => True)
      (fun inp => match inp.call with
                  | .pureCall p => match p.scalars with
                                   | [a, b] => if a.toNat ≤ b.toNat then a else b
                                   | _ => 0#64
                  | _ => 0#64)
      (fun out => out.regX10) := by
  intro rawBytes
  have hLen : rv64Standard16mTarget.progEnc.validate minU64Prog := by
    show minU64Prog.length ≤ rv64Standard16mConfig.maxCodeWords
    decide
  have hDec : rv64Standard16mTarget.progEnc.decode rawBytes = some minU64Prog :=
    rv64Standard16mTarget.progEnc.decode_encode minU64Prog hLen
  have hBV : minU64Bound.valid := ⟨by decide, by decide, by decide, by decide⟩
  have hCostLe : ∀ n, CostVec.le { alu := 6, mem := 0, branch := 1, mulDiv := 0 } (minU64Bound.eval n) := by
    intro n
    simp [CostVec.le, CostBound.eval, minU64Bound, AxisBound.eval, ceilDiv]
  -- 1. `TotalCorrectAtTarget rv64Standard16mTarget`
  have hTC : TotalCorrectAtTarget rv64Standard16mTarget minU64Beh rawBytes minU64Bound := by
    refine ⟨minU64Prog, hDec, hBV,
      ⟨by decide, by intro p hp; simp [minU64Pure] at hp; rcases hp with rfl | rfl <;> rfl⟩, ?_⟩
    intro inp argVals env hargs _ _
    cases har : inp.arrays with
    | cons _ _ =>
      cases hsc : inp.scalars with
      | nil => simp [minU64Pure, pureInputToArgs, har, hsc] at hargs
      | cons _ r1 =>
        cases r1 <;> simp [minU64Pure, pureInputToArgs, har, hsc] at hargs
    | nil =>
      cases hsc : inp.scalars with
      | nil => simp [minU64Pure, pureInputToArgs, har, hsc] at hargs
      | cons a r1 =>
        cases r1 with
        | nil => simp [minU64Pure, pureInputToArgs, har, hsc] at hargs
        | cons b r2 =>
          cases r2 with
          | cons _ _ => simp [minU64Pure, pureInputToArgs, har, hsc] at hargs
          | nil =>
            simp only [minU64Pure, pureInputToArgs, har, hsc, Option.map_some,
                       Option.some.injEq] at hargs
            subst hargs
            have hinpEq : inp = { arrays := [], scalars := [a, b] } := by
              cases inp; simp only [PureInput.mk.injEq]; exact ⟨har, hsc⟩
            subst hinpEq
            obtain ⟨s7, hobs7, _, _, _, hx10, hx11, _⟩ := minU64Prog_execFuelObs_all a b env
            have hexec : rv64Standard16mTarget.sem.exec minU64Prog
                { call := .pureCall { arrays := [], scalars := [a, b] }, exo := env }
                (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 }) :=
              (rv64Standard16mTarget.obs.eraseObs_eq_exec _ _ _).mp
                ⟨minU64ConstObsTrace, 7, hobs7⟩
            refine ⟨extractRv64Output s7, { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
                    hexec, ⟨hBV, hCostLe _⟩, ?_⟩
            have hOut : rv64Standard16mTarget.driver.pureOut (extractRv64Output s7) =
                Outcome.ok (wordToCanonVal (if a.toNat ≤ b.toNat then a else b)) := by
              show (if s7.getReg .x11 == 0#64 then Outcome.ok (wordToCanonVal (s7.getReg .x10))
                    else Outcome.reject (wordToCanonVal (s7.getReg .x10))) = _
              rw [hx11, hx10]
              rfl
            rw [hOut]
            refine ⟨rfl, rfl, rfl, [("a", wordToCanonVal a), ("b", wordToCanonVal b)], rfl, rfl, ?_⟩
            unfold evalProp
            by_cases hle : a.toNat ≤ b.toNat
            · simp only [minU64Pure, hle, ↓reduceIte, wordToCanonVal, envBind]
              change WrelaCore.Core.Canonical.evalExpr 256 [] [("result", .u64 a.toNat), ("a", .u64 a.toNat), ("b", .u64 b.toNat)] []
                (.binOp .eq (.var "result") (.ifE (.binOp .le (.var "a") (.var "b")) (.var "a") (.var "b"))) =
                some (.bool true)
              simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hle]
            · simp only [minU64Pure, hle, ↓reduceIte, wordToCanonVal, envBind]
              change WrelaCore.Core.Canonical.evalExpr 256 [] [("result", .u64 b.toNat), ("a", .u64 a.toNat), ("b", .u64 b.toNat)] []
                (.binOp .eq (.var "result") (.ifE (.binOp .le (.var "a") (.var "b")) (.var "a") (.var "b"))) =
                some (.bool true)
              simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, hle]
  -- 2. Transfer to `TotalCorrectRv64 rv64Standard16mFrame`
  have hRv64 :
      WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Standard16mFrame minU64Beh minU64Prog minU64Bound :=
    (rv64Standard16m_totalCorrect_iff minU64Beh minU64Prog minU64Bound).mp hTC
  -- 3. `WithinBudgetAtTarget rv64Standard16mTarget`
  have hBudget :
      WithinBudgetAtTarget rv64Standard16mTarget minU64Beh minU64Standard16mDeploy rawBytes minU64Bound 1 1 := by
    refine ⟨minU64Prog, hDec, rfl, by decide, hBV,
      ⟨rfl, by decide, rfl, by decide, fun kv hkv => by cases hkv⟩,
      by decide, by decide, by decide, trivial, ?_⟩
    intro n _ _
    simp [rv64Standard16mTarget, rv64TargetMachine, rv64ContractDriver,
          CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, minU64Bound, minU64Standard16mDeploy, ceilDiv]
  -- 4. Transfer to `WithinBudgetRv64`
  have hBudgetRv64 :
      WrelaCore.Core.Canonical.WithinBudgetRv64 minU64Beh minU64Standard16mDeploy minU64Prog minU64Bound 1 1 :=
    ((rv64Standard16m_withinBudget_iff minU64Beh minU64Standard16mDeploy minU64Prog minU64Bound 1 1).mp hBudget).2
  -- 5. `NonVacuousAtTarget` (standard & bulk via target-independence)
  have hNVStd : NonVacuousAtTarget rv64Standard16mTarget minU64Beh := by
    refine ⟨rv64Standard16mLayout_valid, ⟨[], rfl⟩, ?_, ?_⟩
    · refine ⟨[], ("min_u64", [.u64 0, .u64 1]), [], .u64 0, [],
        ⟨[], rfl, ReachableFrom.refl []⟩,
        ⟨rfl, [("a", .u64 0), ("b", .u64 1)], rfl, rfl⟩,
        ⟨rfl, [("a", .u64 0), ("b", .u64 1)], rfl, rfl⟩,
        ⟨rfl, rfl, rfl, [("a", .u64 0), ("b", .u64 1)], rfl, rfl, rfl⟩⟩
    · rintro ⟨_, inp, _, hdom, hna⟩
      rcases hdom with ⟨hnm, pEnv, hbp, _⟩
      exact absurd ⟨hnm, pEnv, hbp, rfl⟩ hna
  have hNVBlk : NonVacuousAtTarget rv64Bulk64mTarget minU64Beh :=
    (nonVacuousAtTarget_target_independent rv64Standard16mTarget rv64Bulk64mTarget minU64Beh).mp hNVStd
  -- 6. Generalized `HyperSafeAtTarget` covering ALL 5 `ExecOutcome` variants (including `∀ k` `.timeout`!)
  have hMkObs : ∀ (prog : List InstWord) (inp : Rv64Input) (out : Rv64Output)
      (c : CostVec) (tr : TargetObsTrace CostVec) (k : Nat),
      rv64Standard16mTarget.obs.execFuelObs k prog inp = (.haltOk out c, tr) →
      rv64Standard16mTarget.obs.execObs prog inp (.haltOk out c) tr :=
    fun _ _ _ _ _ k h => ⟨k, h⟩
  have hHyper :
      HyperSafeAtTarget rv64Standard16mTarget rawBytes
        (fun inp => ∃ a b, inp.call = .pureCall { arrays := [], scalars := [a, b] })
        (fun _ _ => True)
        (fun inp => match inp.call with
                    | .pureCall p => match p.scalars with
                                     | [a, b] => if a.toNat ≤ b.toNat then a else b
                                     | _ => 0#64
                    | _ => 0#64)
        (fun out => out.regX10) := by
    refine ⟨minU64Prog, hDec, ?_, ?_, ?_⟩
    · intro in1 in2 o1 obs1 ⟨a1, b1, hc1⟩ ⟨a2, b2, hc2⟩ _ hdecl hrun1
      cases in1 with | mk c1 e1 =>
      cases in2 with | mk c2 e2 =>
      dsimp only at hc1 hc2; subst hc1; subst hc2
      dsimp only at hdecl
      obtain ⟨s1, hobs1, _, _, _, hx10_1, _, _⟩ := minU64Prog_execFuelObs_all a1 b1 e1
      obtain ⟨s2, hobs2, _, _, _, hx10_2, _, _⟩ := minU64Prog_execFuelObs_all a2 b2 e2
      have hExec1 := hMkObs minU64Prog _ _ _ _ 7 hobs1
      have hExec2 := hMkObs minU64Prog _ _ _ _ 7 hobs2
      have hdet1 := rv64Standard16mTarget.obs.execObs_deterministic minU64Prog _
        o1 obs1 (.haltOk (extractRv64Output s1) { alu := 6, mem := 0, branch := 1, mulDiv := 0 })
        minU64ConstObsTrace hrun1 hExec1
      refine ⟨.haltOk (extractRv64Output s2) { alu := 6, mem := 0, branch := 1, mulDiv := 0 },
              minU64ConstObsTrace, hExec2, ?_, hdet1.2⟩
      rw [hdet1.1]
      simp only [ExecOutcome.mapOutput_haltOk]
      have hout : (extractRv64Output s1).regX10 = (extractRv64Output s2).regX10 := by
        show s1.getReg .x10 = s2.getReg .x10
        rw [hx10_1, hx10_2]
        exact hdecl
      rw [hout]
    · intro in1 in2 o1 obs1 o2 obs2 ⟨a1, b1, hc1⟩ ⟨a2, b2, hc2⟩ _ hdecl hrun1 hrun2
      cases in1 with | mk c1 e1 =>
      cases in2 with | mk c2 e2 =>
      dsimp only at hc1 hc2; subst hc1; subst hc2
      dsimp only at hdecl
      obtain ⟨s1, hobs1, _, _, _, hx10_1, _, _⟩ := minU64Prog_execFuelObs_all a1 b1 e1
      obtain ⟨s2, hobs2, _, _, _, hx10_2, _, _⟩ := minU64Prog_execFuelObs_all a2 b2 e2
      have hExec1 := hMkObs minU64Prog _ _ _ _ 7 hobs1
      have hExec2 := hMkObs minU64Prog _ _ _ _ 7 hobs2
      have hdet1 := rv64Standard16mTarget.obs.execObs_deterministic minU64Prog _
        o1 obs1 (.haltOk (extractRv64Output s1) { alu := 6, mem := 0, branch := 1, mulDiv := 0 })
        minU64ConstObsTrace hrun1 hExec1
      have hdet2 := rv64Standard16mTarget.obs.execObs_deterministic minU64Prog _
        o2 obs2 (.haltOk (extractRv64Output s2) { alu := 6, mem := 0, branch := 1, mulDiv := 0 })
        minU64ConstObsTrace hrun2 hExec2
      refine ⟨?_, hdet1.2.trans hdet2.2.symm⟩
      rw [hdet1.1, hdet2.1]
      simp only [ExecOutcome.mapOutput_haltOk]
      have hout : (extractRv64Output s1).regX10 = (extractRv64Output s2).regX10 := by
        show s1.getReg .x10 = s2.getReg .x10
        rw [hx10_1, hx10_2]
        exact hdecl
      rw [hout]
    · intro k in1 in2 ⟨a1, b1, hc1⟩ ⟨a2, b2, hc2⟩ _ hdecl
      cases in1 with | mk c1 e1 =>
      cases in2 with | mk c2 e2 =>
      dsimp only at hc1 hc2; subst hc1; subst hc2
      dsimp only at hdecl
      obtain ⟨s1, _, hlt1, hge1, _, hx10_1, _, _⟩ := minU64Prog_execFuelObs_all a1 b1 e1
      obtain ⟨s2, _, hlt2, hge2, _, hx10_2, _, _⟩ := minU64Prog_execFuelObs_all a2 b2 e2
      dsimp only
      by_cases hk : k < 7
      · rw [hlt1 k hk, hlt2 k hk]
        exact ⟨rfl, rfl⟩
      · have hge : 7 ≤ k := by omega
        rw [hge1 k hge, hge2 k hge]
        refine ⟨?_, rfl⟩
        simp only [ExecOutcome.mapOutput_haltOk]
        have hout : (extractRv64Output s1).regX10 = (extractRv64Output s2).regX10 := by
          show s1.getReg .x10 = s2.getReg .x10
          rw [hx10_1, hx10_2]
          exact hdecl
        rw [hout]
  exact ⟨hTC, hRv64, hBudget, hBudgetRv64, hNVStd, hNVBlk, hHyper⟩

/-! ============================================================================
    3. Negative Tests (`¬ ...` Refutations)
    ============================================================================ -/

/-- Negative #1 (`neg_code_oob_one_word_and_one_byte`):
    - `65,537`-word binary (1 word past standard 256 KiB ceiling) FAILS `rv64Standard16mTarget`
      (`¬ validate`, `decode = none`, `¬ TotalCorrectAtTarget`) while accepted on `rv64Bulk64mTarget`.
    - `262,145`-word binary (1 word past bulk 1 MiB ceiling) FAILS `rv64Bulk64mTarget`.
    - 1-byte over-ceiling suffix past exact ceiling binaries FAILS `decode` and `TotalCorrectAtTarget`
      on BOTH `rv64Standard16mTarget` and `rv64Bulk64mTarget`. -/
def standard16mOobOneWordProg : List InstWord :=
  List.replicate 65537 (encode (.ADDI .x0 .x0 0#12))

def bulk64mOobOneWordProg : List InstWord :=
  List.replicate 262145 (encode (.ADDI .x0 .x0 0#12))

private theorem code_oob_one_word_generic (cfg : Rv64FrameConfig)
    (words : List InstWord) (hlen : words.length = cfg.maxCodeWords + 1)
    (hU32Cfg : cfg.maxCodeWords + 1 < 2 ^ 32) :
    ¬ (words.length * 4 ≤ cfg.layout.maxCodeBytes) ∧
    ¬ (rv64TargetMachine cfg).progEnc.validate words ∧
    (rv64TargetMachine cfg).progEnc.decode
      ((rv64TargetMachine cfg).progEnc.encode words) = none ∧
    (∀ beh b childMap,
      ¬ TotalCorrectAtTarget (rv64TargetMachine cfg) beh
          ((rv64TargetMachine cfg).progEnc.encode words) b childMap) := by
  have hU32 : words.length < 2 ^ 32 := by omega
  have hdecNone : (rv64TargetMachine cfg).progEnc.decode
      ((rv64TargetMachine cfg).progEnc.encode words) = none :=
    decodeRv64Program_encode_none_of_overlong cfg words (by omega) hU32
  refine ⟨?_, ?_, hdecNone, ?_⟩
  · have hdiv := cfg.maxCode_div4
    unfold Rv64FrameConfig.maxCodeWords at hlen
    omega
  · intro hv
    have hle : words.length ≤ cfg.maxCodeWords := hv
    omega
  · intro beh b childMap ⟨prog, hdec, _⟩
    rw [hdecNone] at hdec
    cases hdec

theorem neg_code_oob_one_word_and_one_byte :
    (¬ rv64Standard16mTarget.progEnc.validate standard16mOobOneWordProg ∧
     rv64Standard16mTarget.progEnc.decode
       (rv64Standard16mTarget.progEnc.encode standard16mOobOneWordProg) = none ∧
     (∀ beh b childMap,
       ¬ TotalCorrectAtTarget rv64Standard16mTarget beh
           (rv64Standard16mTarget.progEnc.encode standard16mOobOneWordProg) b childMap) ∧
     rv64Bulk64mTarget.progEnc.validate standard16mOobOneWordProg) ∧
    (¬ rv64Bulk64mTarget.progEnc.validate bulk64mOobOneWordProg ∧
     rv64Bulk64mTarget.progEnc.decode
       (rv64Bulk64mTarget.progEnc.encode bulk64mOobOneWordProg) = none ∧
     (∀ beh b childMap,
       ¬ TotalCorrectAtTarget rv64Bulk64mTarget beh
           (rv64Bulk64mTarget.progEnc.encode bulk64mOobOneWordProg) b childMap)) ∧
    (rv64Standard16mTarget.progEnc.decode
       (rv64Standard16mTarget.progEnc.encode standard16mExactLimitWords ++ [0x00]) = none ∧
     rv64Bulk64mTarget.progEnc.decode
       (rv64Bulk64mTarget.progEnc.encode bulk64mExactLimitWords ++ [0x00]) = none) := by
  have hStdWord := code_oob_one_word_generic rv64Standard16mConfig standard16mOobOneWordProg
    List.length_replicate (by decide)
  have hBlkWord := code_oob_one_word_generic rv64Bulk64mConfig bulk64mOobOneWordProg
    List.length_replicate (by decide)
  have hFitsBlk : rv64Bulk64mTarget.progEnc.validate standard16mOobOneWordProg := by
    show standard16mOobOneWordProg.length ≤ rv64Bulk64mConfig.maxCodeWords
    rw [standard16mOobOneWordProg, List.length_replicate]
    decide
  have hStdByte := rv64_code_oob_one_byte_rejected rv64Standard16mConfig
    standard16mExactLimitWords (by rw [standard16mExactLimitWords, List.length_replicate]; decide) 0x00
  have hBlkByte := rv64_code_oob_one_byte_rejected rv64Bulk64mConfig
    bulk64mExactLimitWords (by rw [bulk64mExactLimitWords, List.length_replicate]; decide) 0x00
  exact ⟨⟨hStdWord.2.1, hStdWord.2.2.1, hStdWord.2.2.2, hFitsBlk⟩,
         ⟨hBlkWord.2.1, hBlkWord.2.2.1, hBlkWord.2.2.2⟩,
         ⟨hStdByte.1, hBlkByte.1⟩⟩

/-- Negative #2 (`neg_frame_oob_one_byte`):
    A 1-byte out-of-bounds payload/frame past frame capacity FAILS `ExternalABI` and `MemoryLayout`:
    - On `rv64im_standard_16m` (`maxFrameBytes = 4 MiB`): `4 MiB + 1` raw frame (`decodeIn = none`)
      and `4 MiB - 3` payload (`encodeIn = none`, `¬ validLogicalIn`).
    - On `rv64im_bulk_64m` (`maxFrameBytes = 16 MiB`): `16 MiB + 1` raw frame (`decodeIn = none`)
      and `16 MiB - 3` payload (`encodeIn = none`, `¬ validLogicalIn`). -/
def standard16mOobOneByteRaw : List UInt8 :=
  List.replicate (rv64Standard16mLayout.maxFrameBytes + 1) 0x00

def standard16mOobOneBytePayload : List UInt8 :=
  List.replicate (rv64Standard16mLayout.maxFrameBytes - 3) 0x55

def bulk64mOobOneByteRaw : List UInt8 :=
  List.replicate (rv64Bulk64mLayout.maxFrameBytes + 1) 0x00

def bulk64mOobOneBytePayload : List UInt8 :=
  List.replicate (rv64Bulk64mLayout.maxFrameBytes - 3) 0x55

theorem neg_frame_oob_one_byte :
    (rv64Standard16mTarget.abi.decodeIn standard16mOobOneByteRaw = none ∧
     rv64Standard16mTarget.abi.encodeIn standard16mOobOneBytePayload = none ∧
     ¬ rv64Standard16mTarget.abi.validLogicalIn standard16mOobOneBytePayload) ∧
    (rv64Bulk64mTarget.abi.decodeIn bulk64mOobOneByteRaw = none ∧
     rv64Bulk64mTarget.abi.encodeIn bulk64mOobOneBytePayload = none ∧
     ¬ rv64Bulk64mTarget.abi.validLogicalIn bulk64mOobOneBytePayload) := by
  have hStd := rv64_frame_oob_one_byte_rejected rv64Standard16mConfig
    standard16mOobOneByteRaw standard16mOobOneBytePayload
    List.length_replicate (by rw [standard16mOobOneBytePayload, List.length_replicate]; decide)
  have hBlk := rv64_frame_oob_one_byte_rejected rv64Bulk64mConfig
    bulk64mOobOneByteRaw bulk64mOobOneBytePayload
    List.length_replicate (by rw [bulk64mOobOneBytePayload, List.length_replicate]; decide)
  exact ⟨hStd, hBlk⟩

/-- Negative #3 (`neg_inconsistent_obs_erasure`):
    An observation model whose `execObs` / `execFuelObs` returns a DIFFERENT outcome
    (`.fault "spoofed_obs"`) than `sem.exec` (`.haltOk ...`) strictly FAILS `ObservationModel`'s
    `eraseObs_eq_exec` and `eraseObs_fuel_eq` laws! -/
def bogusExecFuelObs (_k : Nat) (_prog : List InstWord) (_inp : Rv64Input) :
    ExecOutcome Rv64Output CostVec × Unit :=
  (.fault "spoofed_obs", ())

def bogusExecObs (_prog : List InstWord) (_inp : Rv64Input)
    (out : ExecOutcome Rv64Output CostVec) (_obs : Unit) : Prop :=
  out = .fault "spoofed_obs"

theorem neg_inconsistent_obs_erasure :
    ¬ (∀ prog inp out,
        (∃ obs, bogusExecObs prog inp out obs) ↔
          rv64Standard16mTarget.sem.exec prog inp out) ∧
    ¬ (∀ k prog inp,
        Prod.fst (bogusExecFuelObs k prog inp) =
          rv64Standard16mTarget.sem.execFuel k prog inp) := by
  let env0 : Rv64Exogenous := rv64Standard16mTarget.driver.defaultEnv
  let inp0 : Rv64Input := { call := .pureCall { arrays := [], scalars := [3#64, 7#64] }, exo := env0 }
  obtain ⟨s7, hobs7, _, _, _, _, _, _⟩ := minU64Prog_execFuelObs_all 3#64 7#64 env0
  have hSemFuel : rv64Standard16mTarget.sem.execFuel 7 minU64Prog inp0 =
      .haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 } := by
    have he := rv64Standard16mTarget.obs.eraseObs_fuel_eq 7 minU64Prog inp0
    rw [rv64Standard16mTarget.obs.eraseObs_def, hobs7] at he
    exact he.symm
  have hSemExec : rv64Standard16mTarget.sem.exec minU64Prog inp0
      (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 }) :=
    (rv64Standard16mTarget.obs.eraseObs_eq_exec minU64Prog inp0 _).mp
      ⟨minU64ConstObsTrace, 7, hobs7⟩
  constructor
  · exact observationModel_rejects_inconsistent_run
      rv64Standard16mTarget.sem bogusExecObs minU64Prog inp0
      (.haltOk (extractRv64Output s7) { alu := 6, mem := 0, branch := 1, mulDiv := 0 })
      hSemExec (fun _ hEq => by cases hEq)
  · intro hFuelEq
    have h7 := hFuelEq 7 minU64Prog inp0
    rw [hSemFuel] at h7
    cases h7

/-- Negative #4 (`neg_incompatible_layout_projection`):
    Proves all three incompatible layout projection failures:
    1. Overlapping `secret` & `output` regions FAIL `MemoryLayout.Valid` (`checkValid = false`).
    2. Pairing `rv64Bulk64mTarget.abi` (`16 MiB` frames) with `rv64Standard16mLayout` (`4 MiB` frames)
       FAILS `abiFitsLayout` (`layoutAbi_incompatible_rejects`).
    3. Cross-profile deployment (`dep.target = "rv64im_bulk_64m"`) and over-RAM deployment
       (`maxMemBytes = 16 MiB + 1`) FAIL `WithinBudgetAtTarget rv64Standard16mTarget`. -/
def overlappingSecretOutputLayout : MemoryLayout :=
  { rv64Standard16mLayout with
    layoutId := "bad_overlapping_secret_output"
    secret   := { base := 0x40500000, len := 1048576 } }

theorem neg_incompatible_layout_projection :
    (¬ overlappingSecretOutputLayout.Valid ∧
     overlappingSecretOutputLayout.checkValid = false) ∧
    ¬ (rv64Bulk64mTarget.abi.maxInBytes ≤ rv64Standard16mLayout.maxFrameBytes ∧
       rv64Bulk64mTarget.abi.maxOutBytes ≤ rv64Standard16mLayout.maxFrameBytes) ∧
    (let rawBytes := rv64Standard16mTarget.progEnc.encode minU64Prog
     let bulkDep : CanonDeploy := { minU64Standard16mDeploy with target := "rv64im_bulk_64m" }
     let overRamDep : CanonDeploy :=
       { minU64Standard16mDeploy with maxMemBytes := rv64Standard16mLayout.ram.len + 1 }
     ¬ WithinBudgetAtTarget rv64Standard16mTarget minU64Beh bulkDep rawBytes minU64Bound 1 1 ∧
     ¬ WithinBudgetAtTarget rv64Standard16mTarget minU64Beh overRamDep rawBytes minU64Bound 1 1) := by
  have hF : overlappingSecretOutputLayout.checkValid = false := by decide
  have hNotV : ¬ overlappingSecretOutputLayout.Valid := by
    intro hV
    have hT := (MemoryLayout.checkValid_eq_true_iff overlappingSecretOutputLayout).mpr hV
    rw [hF] at hT
    cases hT
  have hAbiMismatch := layoutAbi_incompatible_rejects rv64Standard16mLayout rv64Bulk64mTarget.abi
    (Or.inl (by decide))
  refine ⟨⟨hNotV, hF⟩, hAbiMismatch, ?_, ?_⟩
  · exact rv64Standard16m_rejects_bulk_deploy_target minU64Beh _ _ minU64Bound 1 1 [] rfl
  · rintro ⟨_, _, _, _, _, _, _, hMemHi, _⟩
    change rv64Standard16mLayout.ram.len + 1 ≤ rv64Standard16mLayout.ram.len at hMemHi
    omega

/-- Negative #5 (`neg_trailing_program_bytes`):
    Appending either 1 trailing byte (`[0x00]`) or 4 trailing bytes (`[0x13, 0x00, 0x00, 0x00]`)
    past a valid canonical RV64 binary FAILS `ProgramEncoding.decode` and `TotalCorrectAtTarget`. -/
theorem neg_trailing_program_bytes :
    let goodBytes := rv64Standard16mTarget.progEnc.encode minU64Prog
    rv64Standard16mTarget.progEnc.decode (goodBytes ++ [0x00]) = none ∧
    rv64Standard16mTarget.progEnc.decode (goodBytes ++ [0x13, 0x00, 0x00, 0x00]) = none ∧
    (∀ beh b childMap,
      ¬ TotalCorrectAtTarget rv64Standard16mTarget beh (goodBytes ++ [0x00]) b childMap) := by
  intro goodBytes
  have hVal : rv64Standard16mTarget.progEnc.validate minU64Prog := by
    show minU64Prog.length ≤ rv64Standard16mConfig.maxCodeWords
    decide
  have hDec : rv64Standard16mTarget.progEnc.decode goodBytes = some minU64Prog :=
    rv64Standard16mTarget.progEnc.decode_encode minU64Prog hVal
  have h1 := rv64Standard16mTarget.progEnc.rejects_trailing goodBytes minU64Prog 0x00 [] hDec
  have h4 := rv64Standard16mTarget.progEnc.rejects_trailing goodBytes minU64Prog
    0x13 [0x00, 0x00, 0x00] hDec
  refine ⟨h1, h4, ?_⟩
  intro beh b childMap ⟨prog, hdecBad, _⟩
  rw [h1] at hdecBad
  cases hdecBad

/-! ============================================================================
    4. Umbrella Sanity Proposition & Theorem (Wired into `WrelaCI.All`)
    ============================================================================ -/

/-- Aggregate proposition bundling all positive and negative `TargetMachine` checks
    plus the unconditional RV64 `TotalCorrectAtTarget` ↔ `TotalCorrectRv64` and
    `WithinBudgetAtTarget` ↔ `WithinBudgetRv64` equivalence theorems for
    `WrelaCI.All.wrela_all_sanity_check`. -/
def TargetMachineSanityProp : Prop :=
  (rv64Standard16mLayout.Valid ∧ rv64Bulk64mLayout.Valid) ∧
  (standard16mExactLimitWords.length = 65536 ∧
   rv64Standard16mTarget.progEnc.decode
     (rv64Standard16mTarget.progEnc.encode standard16mExactLimitWords) =
     some standard16mExactLimitWords) ∧
  (bulk64mExactLimitWords.length = 262144 ∧
   rv64Bulk64mTarget.progEnc.decode
     (rv64Bulk64mTarget.progEnc.encode bulk64mExactLimitWords) =
     some bulk64mExactLimitWords) ∧
  (TotalCorrectAtTarget rv64Standard16mTarget minU64Beh
     (rv64Standard16mTarget.progEnc.encode minU64Prog) minU64Bound ∧
   WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Standard16mFrame minU64Beh minU64Prog minU64Bound ∧
   WithinBudgetAtTarget rv64Standard16mTarget minU64Beh minU64Standard16mDeploy
     (rv64Standard16mTarget.progEnc.encode minU64Prog) minU64Bound 1 1 ∧
   WrelaCore.Core.Canonical.WithinBudgetRv64 minU64Beh minU64Standard16mDeploy minU64Prog minU64Bound 1 1) ∧
  (∀ beh words bound childMap,
    TotalCorrectAtTarget rv64Standard16mTarget beh
      (rv64Standard16mTarget.progEnc.encode words) bound childMap ↔
    WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Standard16mFrame beh words bound childMap) ∧
  (∀ beh words bound childMap,
    TotalCorrectAtTarget rv64Bulk64mTarget beh
      (rv64Bulk64mTarget.progEnc.encode words) bound childMap ↔
    WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Bulk64mFrame beh words bound childMap) ∧
  (∀ beh dep words bound minN maxN childMap,
    WithinBudgetAtTarget rv64Standard16mTarget beh dep
      (rv64Standard16mTarget.progEnc.encode words) bound minN maxN childMap ↔
    (dep.target = "rv64im_standard_16m" ∧
     WrelaCore.Core.Canonical.WithinBudgetRv64 beh dep words bound minN maxN childMap)) ∧
  (∀ beh dep words bound minN maxN childMap,
    WithinBudgetAtTarget rv64Bulk64mTarget beh dep
      (rv64Bulk64mTarget.progEnc.encode words) bound minN maxN childMap ↔
    (dep.target = "rv64im_bulk_64m" ∧
     WrelaCore.Core.Canonical.WithinBudgetRv64 beh dep words bound minN maxN childMap)) ∧
  (¬ rv64Standard16mTarget.progEnc.validate standard16mOobOneWordProg ∧
   rv64Standard16mTarget.progEnc.decode
     (rv64Standard16mTarget.progEnc.encode standard16mOobOneWordProg) = none ∧
   ¬ rv64Bulk64mTarget.progEnc.validate bulk64mOobOneWordProg) ∧
  (rv64Standard16mTarget.abi.decodeIn standard16mOobOneByteRaw = none ∧
   rv64Bulk64mTarget.abi.decodeIn bulk64mOobOneByteRaw = none) ∧
  (¬ overlappingSecretOutputLayout.Valid ∧
   ¬ (rv64Bulk64mTarget.abi.maxInBytes ≤ rv64Standard16mLayout.maxFrameBytes ∧
      rv64Bulk64mTarget.abi.maxOutBytes ≤ rv64Standard16mLayout.maxFrameBytes)) ∧
  (¬ (∀ prog inp out,
        (∃ obs, bogusExecObs prog inp out obs) ↔
          rv64Standard16mTarget.sem.exec prog inp out)) ∧
  (rv64Standard16mTarget.progEnc.decode
     (rv64Standard16mTarget.progEnc.encode minU64Prog ++ [0x00]) = none)

theorem target_machine_sanity_check : TargetMachineSanityProp :=
  ⟨ ⟨pos_rv64_layouts_valid.1, pos_rv64_layouts_valid.2.1⟩
  , ⟨pos_rv64_exact_code_limits.1.1, pos_rv64_exact_code_limits.1.2.2.1⟩
  , ⟨pos_rv64_exact_code_limits.2.1, pos_rv64_exact_code_limits.2.2.2.1⟩
  , ⟨pos_min_u64_totalCorrect_at_target_and_transferred.1,
     pos_min_u64_totalCorrect_at_target_and_transferred.2.1,
     pos_min_u64_totalCorrect_at_target_and_transferred.2.2.1,
     pos_min_u64_totalCorrect_at_target_and_transferred.2.2.2.1⟩
  , fun beh words bound childMap => rv64Standard16m_totalCorrect_iff beh words bound childMap
  , fun beh words bound childMap => rv64Bulk64m_totalCorrect_iff beh words bound childMap
  , fun beh dep words bound minN maxN childMap =>
      rv64Standard16m_withinBudget_iff beh dep words bound minN maxN childMap
  , fun beh dep words bound minN maxN childMap =>
      rv64Bulk64m_withinBudget_iff beh dep words bound minN maxN childMap
  , ⟨neg_code_oob_one_word_and_one_byte.1.1,
     neg_code_oob_one_word_and_one_byte.1.2.1,
     neg_code_oob_one_word_and_one_byte.2.1.1⟩
  , ⟨neg_frame_oob_one_byte.1.1, neg_frame_oob_one_byte.2.1⟩
  , ⟨neg_incompatible_layout_projection.1.1, neg_incompatible_layout_projection.2.1⟩
  , neg_inconsistent_obs_erasure.1
  , neg_trailing_program_bytes.1 ⟩

end WrelaCI.TargetMachineTests
