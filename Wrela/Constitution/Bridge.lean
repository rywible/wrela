/-
  Wrela.Constitution.Bridge: Flat-memory RV64IM ABI bridge connecting pure
  mathematical `Wrela.Semantics` and `Wrela.Constitution.Defaults` to
  `Wrela.Isa.Rv64`.
-/
import Wrela.Semantics
import Wrela.Constitution.Defaults
import Wrela.Isa.Rv64

namespace Wrela.Constitution

open Wrela.Semantics
open Wrela.Isa.Rv64

/-! ## Four-Axis Linear Cost Bounds -/

/-- Linear upper bound over the four-axis RV64IM `CostVec`. -/
structure LinearCostBound where
  aluPerN     : Nat
  aluConst    : Nat
  memPerN     : Nat
  memConst    : Nat
  branchPerN  : Nat
  branchConst : Nat
  mulDivPerN  : Nat
  mulDivConst : Nat
  deriving DecidableEq, BEq, Repr

/-- Evaluate a `LinearCostBound` at input size `n`. -/
def LinearCostBound.eval (b : LinearCostBound) (n : Nat) : CostVec :=
  { alu    := b.aluPerN * n + b.aluConst
    mem    := b.memPerN * n + b.memConst
    branch := b.branchPerN * n + b.branchConst
    mulDiv := b.mulDivPerN * n + b.mulDivConst }

/-- Total instruction step upper bound across all four axes at input size `n`. -/
def LinearCostBound.totalSteps (b : LinearCostBound) (n : Nat) : Nat :=
  (b.eval n).total

/-- Strict Pareto dominance of bound `a` over bound `b` at input size `n`. -/
def LinearCostBound.dominatesAt (n : Nat) (a b : LinearCostBound) : Prop :=
  (a.eval n).le (b.eval n) ∧ a.eval n ≠ b.eval n

@[simp] theorem LinearCostBound.eval_alu (b : LinearCostBound) (n : Nat) :
    (b.eval n).alu = b.aluPerN * n + b.aluConst := rfl
@[simp] theorem LinearCostBound.eval_mem (b : LinearCostBound) (n : Nat) :
    (b.eval n).mem = b.memPerN * n + b.memConst := rfl
@[simp] theorem LinearCostBound.eval_branch (b : LinearCostBound) (n : Nat) :
    (b.eval n).branch = b.branchPerN * n + b.branchConst := rfl
@[simp] theorem LinearCostBound.eval_mulDiv (b : LinearCostBound) (n : Nat) :
    (b.eval n).mulDiv = b.mulDivPerN * n + b.mulDivConst := rfl

/-! ## Flat-Memory RV64IM Calling Convention -/

/-- Initial register file for pure specifications (`wrela/GRAMMAR.md`). -/
def initPureRegs (len : Nat) (arg : Word) : Reg → Word
  | .x1  => HALT_ADDR
  | .x2  => INIT_SP
  | .x10 => IN_BASE
  | .x11 => BitVec.ofNat 64 len
  | .x12 => arg
  | _    => 0#64

/-- Initial RV64IM machine state for pure specifications. -/
def initPureState (words : List InstWord) (xs : List Word) (arg : Word) : MachineState :=
  { regs := initPureRegs xs.length arg
    mem  := initMemWords IN_BASE xs
    code := loadWords CODE_BASE words
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Initial register file for stateful machine specifications (`wrela/GRAMMAR.md`). -/
def initMachineRegs (stLen : Nat) (cmd a0 a1 a2 : Word) : Reg → Word
  | .x1  => HALT_ADDR
  | .x2  => INIT_SP
  | .x10 => IN_BASE
  | .x11 => BitVec.ofNat 64 stLen
  | .x12 => cmd
  | .x13 => a0
  | .x14 => a1
  | .x15 => a2
  | .x16 => OUT_BASE
  | _    => 0#64

/-- Initial RV64IM machine state for stateful machine specifications. -/
def initMachineState (words : List InstWord) (st : List Word)
    (cmd a0 a1 a2 : Word) : MachineState :=
  { regs := initMachineRegs st.length cmd a0 a1 a2
    mem  := initMemWords IN_BASE st
    code := loadWords CODE_BASE words
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Read `count` contiguous little-endian `U64` words from `OUT_BASE`. -/
def readOutWords (m : Word → BitVec 8) (count : Nat) : List Word :=
  (List.range count).map (fun k => readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)))

/-! ## Foundational Proof Obligations -/

/-- Maximum RV64IM instruction word count between `CODE_BASE` (`0x80000000`) and
    `START_ADDR` (`0x80000ff0`). -/
def MAX_CODE_WORDS : Nat := 1020

/-- Total correctness and resource-bound obligation for a candidate RV64IM binary
    against a canonical `WrelaSpec`. -/
def TotalCorrect (spec : WrelaSpec) (words : List InstWord) (bound : LinearCostBound) : Prop :=
  match spec with
  | .pureSpec minLen maxLen task _ =>
    words.length ≤ MAX_CODE_WORDS ∧
    ∀ (xs : List Word) (arg : Word),
      pureDomain minLen maxLen xs →
      ∃ steps s',
        stepN steps (initPureState words xs arg) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (bound.eval xs.length) ∧
        denotePureValid task xs arg (s'.getReg .x10)
  | .machineSpec task _ =>
    words.length ≤ MAX_CODE_WORDS ∧
    ∀ (st : List Word) (cmd a0 a1 a2 : Word),
      machineDomain task st →
      ∃ steps s',
        stepN steps (initMachineState words st cmd a0 a1 a2) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (bound.eval st.length) ∧
        denoteMachineValid task st cmd a0 a1 a2
          { status    := s'.getReg .x10
            reply     := s'.getReg .x11
            postState := readOutWords s'.mem (machineStateLen task) }

/-- Linear deployment step-budget admissibility obligation. -/
def WithinBudget (spec : WrelaSpec) (bound : LinearCostBound) : Prop :=
  match spec with
  | .pureSpec minLen maxLen _ budget =>
    ∀ n, minLen ≤ n → n ≤ maxLen →
      bound.totalSteps n ≤ budget.maxStepsPerN * n + budget.maxStepsConst
  | .machineSpec task budget =>
    bound.totalSteps (machineStateLen task) ≤
      budget.maxStepsPerN * (machineStateLen task) + budget.maxStepsConst

/-- Constitutional non-vacuity obligation exported into `Wrela.Constitution`. -/
def NonVacuous (spec : WrelaSpec) : Prop :=
  Wrela.Semantics.specNonVacuous spec

/-- Automatic non-vacuity proof for any well-formed pure specification. -/
theorem nonVacuous_pureSpec (minLen maxLen : Nat) (task : PureTask) (budget : BudgetSpec)
    (h1 : 1 ≤ minLen) (h2 : minLen ≤ maxLen) (h3 : maxLen ≤ MAX_ARRAY_LEN) :
    NonVacuous (.pureSpec minLen maxLen task budget) :=
  Wrela.Semantics.nonVacuous_pureSpec minLen maxLen task budget h1 h2 h3

/-- Automatic non-vacuity proof for any well-formed `seats` machine specification. -/
theorem nonVacuous_seats (cap : Nat) (budget : BudgetSpec)
    (h1 : 1 ≤ cap) (h2 : cap ≤ 64) :
    NonVacuous (.machineSpec (.seats cap) budget) :=
  Wrela.Semantics.nonVacuous_seats cap budget h1 h2

/-- Automatic non-vacuity proof for any well-formed `ledger` machine specification. -/
theorem nonVacuous_ledger (accounts : Nat) (budget : BudgetSpec)
    (h1 : 2 ≤ accounts) (h2 : accounts ≤ 64) :
    NonVacuous (.machineSpec (.ledger accounts) budget) :=
  Wrela.Semantics.nonVacuous_ledger accounts budget h1 h2

/-! ## Canonical Wire-Format Decoders for Stage-2 Checkers & Compilers -/

/-- Decode a fixed-tag `U64` wire word into `CmpOp`. -/
def decodeCmpOpWire (w : Word) : Option CmpOp :=
  match w with
  | 0#64 => some .eq
  | 1#64 => some .ne
  | 2#64 => some .lt
  | 3#64 => some .le
  | 4#64 => some .gt
  | 5#64 => some .ge
  | _    => none

/-- Decode a fixed-tag `U64` wire word into `TiePolicy`. -/
def decodeTiePolicyWire (w : Word) : Option TiePolicy :=
  match w with
  | 0#64 => some .any
  | 1#64 => some .smallest
  | 2#64 => some .largest
  | _    => none

/-- Decode a 2-word `[taskTag, taskSub]` wire record into `PureTask`. -/
def decodePureTaskWire : List Word → Option PureTask
  | [0#64, sub] => (decodeTiePolicyWire sub).map PureTask.argmin
  | [1#64, sub] => (decodeTiePolicyWire sub).map PureTask.argmax
  | [2#64, sub] => (decodeCmpOpWire sub).map PureTask.contains
  | [3#64, sub] => (decodeCmpOpWire sub).map PureTask.firstIndex
  | [4#64, sub] => (decodeCmpOpWire sub).map PureTask.countPred
  | [5#64, 0#64] => some .sumMod64
  | _ => none

/-- Decode a 2-word `[machineTag, param]` wire record into `MachineTask`. -/
def decodeMachineTaskWire : List Word → Option MachineTask
  | [0#64, cap]      => some (.seats cap.toNat)
  | [1#64, accounts] => some (.ledger accounts.toNat)
  | _                => none

/-- Decode a leading `WrelaSpec` wire prefix, returning the spec and trailing words.
    Pure specs occupy 7 `U64` words:
      `[0, minLen, maxLen, taskTag, taskSub, maxStepsPerN, maxStepsConst]`
    Machine specs occupy 5 `U64` words:
      `[1, machineTag, param, maxStepsPerN, maxStepsConst]` -/
def decodeSpecWirePrefix : List Word → Option (WrelaSpec × List Word)
  | 0#64 :: minLen :: maxLen :: taskTag :: taskSub :: perN :: kConst :: rest =>
    match decodePureTaskWire [taskTag, taskSub] with
    | some task =>
      some (.pureSpec minLen.toNat maxLen.toNat task
        { maxStepsPerN := perN.toNat, maxStepsConst := kConst.toNat }, rest)
    | none => none
  | 1#64 :: machTag :: machParam :: perN :: kConst :: rest =>
    match decodeMachineTaskWire [machTag, machParam] with
    | some task =>
      some (.machineSpec task
        { maxStepsPerN := perN.toNat, maxStepsConst := kConst.toNat }, rest)
    | none => none
  | _ => none

/-- Decode an exact `List Word` wire payload into a canonical `WrelaSpec`. -/
def decodeSpecWire (ws : List Word) : Option WrelaSpec :=
  match decodeSpecWirePrefix ws with
  | some (spec, []) => some spec
  | _ => none

/-- Decode an 8-word `LinearCostBound` prefix, returning the bound and trailing words. -/
def decodeLinearCostBoundWirePrefix : List Word → Option (LinearCostBound × List Word)
  | aPerN :: aConst :: mPerN :: mConst :: bPerN :: bConst :: dPerN :: dConst :: rest =>
    some ({ aluPerN     := aPerN.toNat
            aluConst    := aConst.toNat
            memPerN     := mPerN.toNat
            memConst    := mConst.toNat
            branchPerN  := bPerN.toNat
            branchConst := bConst.toNat
            mulDivPerN  := dPerN.toNat
            mulDivConst := dConst.toNat }, rest)
  | _ => none

/-- Decode an exact 8-word `List Word` into a `LinearCostBound`. -/
def decodeLinearCostBoundWire (ws : List Word) : Option LinearCostBound :=
  match decodeLinearCostBoundWirePrefix ws with
  | some (bound, []) => some bound
  | _ => none

/-- Unpack `count` little-endian 32-bit RV64IM instruction words packed two per
    64-bit `Word` (instruction `2*k` in bits `0..31`, instruction `2*k+1` in bits
    `32..63`; when `count` is odd, bits `32..63` of the final `Word` must be zero).
    Returns the unpacked instruction list and any trailing words. -/
def unpackInstWords : Nat → List Word → Option (List InstWord × List Word)
  | 0, rest => some ([], rest)
  | 1, w :: rest =>
    if w.extractLsb' 32 32 == 0#32 then
      some ([w.extractLsb' 0 32], rest)
    else
      none
  | n + 2, w :: rest =>
    match unpackInstWords n rest with
    | some (ws, tail) =>
      some (w.extractLsb' 0 32 :: w.extractLsb' 32 32 :: ws, tail)
    | none => none
  | _ + 1, [] => none

/-- Decode a Stage-2 checker input buffer from `IN_BASE`:
    `specPrefix ++ candBound (8 words) ++ [candWordCount] ++ packedCandWords ++ proofPayload`.
    Allows arbitrary trailing `proofPayload` words for the checker's proof certificate. -/
def decodeCheckerInputWire (ws : List Word) :
    Option (WrelaSpec × List InstWord × LinearCostBound) :=
  match decodeSpecWirePrefix ws with
  | none => none
  | some (spec, r1) =>
    match decodeLinearCostBoundWirePrefix r1 with
    | none => none
    | some (candBound, r2) =>
      match r2 with
      | countWord :: r3 =>
        if countWord.toNat ≤ MAX_CODE_WORDS then
          match unpackInstWords countWord.toNat r3 with
          | some (candWords, _proofPayload) => some (spec, candWords, candBound)
          | none => none
        else
          none
      | [] => none

/-- Decode a Stage-2 compiler output buffer from `OUT_BASE`:
    `outBound (8 words) ++ [outWordCount] ++ packedOutWords` (exact length match).
    Fits every valid `≤ MAX_CODE_WORDS` program in at most `9 + 510 = 519 ≤ MAX_ARRAY_LEN` words. -/
def decodeCompilerOutWire (ws : List Word) :
    Option (List InstWord × LinearCostBound) :=
  match decodeLinearCostBoundWirePrefix ws with
  | none => none
  | some (outBound, r1) =>
    match r1 with
    | countWord :: r2 =>
      if countWord.toNat ≤ MAX_CODE_WORDS then
        match unpackInstWords countWord.toNat r2 with
        | some (outWords, []) => some (outWords, outBound)
        | _ => none
      else
        none
    | [] => none

private theorem unpackInstWords_length_aux :
    ∀ (k : Nat) (n : Nat) (ws : List Word) (insts : List InstWord) (tail : List Word),
      n ≤ k →
      unpackInstWords n ws = some (insts, tail) →
      insts.length = n ∧ ws.length = (n + 1) / 2 + tail.length := by
  intro k
  induction k with
  | zero =>
    intro n ws insts tail hle h
    have hn : n = 0 := by omega
    subst hn
    simp only [unpackInstWords, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ k ih =>
    intro n ws insts tail hle h
    match n, ws with
    | 0, rest =>
      simp only [unpackInstWords, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    | 1, w :: rest =>
      simp only [unpackInstWords] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Nat.add_comm]
      · cases h
    | n' + 2, w :: rest =>
      simp only [unpackInstWords] at h
      cases hrec : unpackInstWords n' rest with
      | none => simp [hrec] at h
      | some p =>
        rcases p with ⟨ws', tail'⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨hlen1, hlen2⟩ := ih n' rest ws' tail' (by omega) hrec
        constructor
        · simp [hlen1]
        · simp only [List.length_cons]
          omega
    | _ + 1, [] =>
      simp [unpackInstWords] at h

theorem unpackInstWords_length (n : Nat) (ws : List Word)
    (insts : List InstWord) (tail : List Word)
    (h : unpackInstWords n ws = some (insts, tail)) :
    insts.length = n ∧ ws.length = (n + 1) / 2 + tail.length :=
  unpackInstWords_length_aux n n ws insts tail (Nat.le_refl n) h

/-- Any successfully decoded compiler output satisfies the RV64IM code-size bound
    and fits strictly inside the `OUT_BASE` ABI buffer (`≤ MAX_ARRAY_LEN` words). -/
theorem decodeCompilerOutWire_bounds {ws : List Word} {outWords : List InstWord}
    {outBound : LinearCostBound}
    (h : decodeCompilerOutWire ws = some (outWords, outBound)) :
    outWords.length ≤ MAX_CODE_WORDS ∧ ws.length ≤ MAX_ARRAY_LEN := by
  unfold decodeCompilerOutWire at h
  cases ws with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a0 r0 =>
  cases r0 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a1 r1 =>
  cases r1 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a2 r2 =>
  cases r2 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a3 r3 =>
  cases r3 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a4 r4 =>
  cases r4 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a5 r5 =>
  cases r5 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a6 r6 =>
  cases r6 with
  | nil => simp [decodeLinearCostBoundWirePrefix] at h
  | cons a7 r7 =>
    simp only [decodeLinearCostBoundWirePrefix] at h
    cases r7 with
    | nil => cases h
    | cons countWord r8 =>
      dsimp only at h
      split at h
      · next hcnt =>
        cases hunp : unpackInstWords countWord.toNat r8 with
        | none => simp [hunp] at h
        | some p =>
          rcases p with ⟨ws', tail'⟩
          cases tail' with
          | nil =>
            simp only [hunp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ⟨h1, h2⟩ := unpackInstWords_length countWord.toNat r8 ws' [] hunp
            simp only [List.length_cons, List.length_nil, Nat.add_zero] at h2 ⊢
            unfold MAX_CODE_WORDS MAX_ARRAY_LEN at *
            omega
          | cons _ _ => simp [hunp] at h
      · cases h

/-- Non-triviality sanity check: `decodeSpecWire` decodes real pure specifications. -/
theorem decodeSpecWire_pure_nontrivial :
    decodeSpecWire [0#64, 1#64, 1024#64, 5#64, 0#64, 16#64, 32#64] =
      some (.pureSpec 1 1024 .sumMod64 { maxStepsPerN := 16, maxStepsConst := 32 }) := rfl

/-- Non-triviality sanity check: `decodeSpecWire` decodes real stateful machine specifications. -/
theorem decodeSpecWire_machine_nontrivial :
    decodeSpecWire [1#64, 1#64, 4#64, 0#64, 128#64] =
      some (.machineSpec (.ledger 4) { maxStepsPerN := 0, maxStepsConst := 128 }) := rfl

/-- Non-triviality sanity check: `decodeCheckerInputWire` decodes a full
    `(spec, candWords, candBound)` input with trailing proof payload words. -/
theorem decodeCheckerInputWire_nontrivial :
    decodeCheckerInputWire
      [0#64, 1#64, 1024#64, 5#64, 0#64, 16#64, 32#64,
       4#64, 8#64, 2#64, 4#64, 1#64, 2#64, 0#64, 0#64,
       1#64, 0x0000000000008067#64, 0xdeadbeef#64] =
      some (.pureSpec 1 1024 .sumMod64 { maxStepsPerN := 16, maxStepsConst := 32 },
            [0x00008067#32],
            { aluPerN := 4, aluConst := 8, memPerN := 2, memConst := 4,
              branchPerN := 1, branchConst := 2, mulDivPerN := 0, mulDivConst := 0 }) := rfl

/-- Non-triviality sanity check: `decodeCompilerOutWire` decodes packed RV64IM output words
    together with their `LinearCostBound`. -/
theorem decodeCompilerOutWire_nontrivial :
    decodeCompilerOutWire
      [4#64, 8#64, 2#64, 4#64, 1#64, 2#64, 0#64, 0#64,
       2#64, 0x0000806700000513#64] =
      some ([0x00000513#32, 0x00008067#32],
            { aluPerN := 4, aluConst := 8, memPerN := 2, memConst := 4,
              branchPerN := 1, branchConst := 2, mulDivPerN := 0, mulDivConst := 0 }) := rfl

/-! ## Stage-2 Checker & Compiler Soundness Obligations -/

/-- Soundness, total termination, and non-triviality obligation for a self-hosted
    RV64IM proof checker binary:
    1. Code fits within `MAX_CODE_WORDS`.
    2. Total termination & soundness: for EVERY `payload` (`1 ≤ payload.length ≤ MAX_ARRAY_LEN`),
       execution from `initPureState checkerWords payload 0#64` MUST terminate at `HALT_ADDR`
       within `checkerBound.eval payload.length` (ruling out fault-based and cost-overflow
       Trojans), and whenever it accepts (`x10 = 0#64`), `payload` MUST decode via
       `decodeCheckerInputWire` to `(spec, candWords, candBound)` satisfying `TotalCorrect`,
       `WithinBudget`, and `NonVacuous`.
    3. Non-triviality: admits at least one valid decoded accepting execution (`x10 = 0#64`)
       and at least one valid decoded rejecting execution (`x10 ≠ 0#64`) within `checkerBound`. -/
def CheckerSound
    (checkerWords : List InstWord)
    (checkerBound : LinearCostBound) : Prop :=
  checkerWords.length ≤ MAX_CODE_WORDS ∧
  (∀ (payload : List Word),
    1 ≤ payload.length →
    payload.length ≤ MAX_ARRAY_LEN →
    ∃ steps s',
      stepN steps (initPureState checkerWords payload 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (checkerBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 →
        ∃ spec candWords candBound,
          decodeCheckerInputWire payload = some (spec, candWords, candBound) ∧
          TotalCorrect spec candWords candBound ∧
          WithinBudget spec candBound ∧
          NonVacuous spec)) ∧
  (∃ (payload : List Word) (spec : WrelaSpec) (candWords : List InstWord)
     (candBound : LinearCostBound) (steps : Nat) (s' : MachineState),
    1 ≤ payload.length ∧
    payload.length ≤ MAX_ARRAY_LEN ∧
    decodeCheckerInputWire payload = some (spec, candWords, candBound) ∧
    stepN steps (initPureState checkerWords payload 0#64) = some s' ∧
    s'.pc = HALT_ADDR ∧
    s'.cost.le (checkerBound.eval payload.length) ∧
    s'.getReg .x10 = 0#64) ∧
  (∃ (payload' : List Word) (spec' : WrelaSpec) (candWords' : List InstWord)
     (candBound' : LinearCostBound) (steps' : Nat) (s'' : MachineState),
    1 ≤ payload'.length ∧
    payload'.length ≤ MAX_ARRAY_LEN ∧
    decodeCheckerInputWire payload' = some (spec', candWords', candBound') ∧
    stepN steps' (initPureState checkerWords payload' 0#64) = some s'' ∧
    s''.pc = HALT_ADDR ∧
    s''.cost.le (checkerBound.eval payload'.length) ∧
    s''.getReg .x10 ≠ 0#64)

/-- Soundness, total termination, and non-triviality obligation for a verified
    RV64IM compiler binary under the `ElfMode::Machine` ABI (`x16 = OUT_BASE`):
    1. Code fits within `MAX_CODE_WORDS`.
    2. Total termination & soundness: for EVERY `payload` (`1 ≤ payload.length ≤ MAX_ARRAY_LEN`),
       execution from `initMachineState compilerWords payload 0#64 0#64 0#64 0#64` MUST
       terminate at `HALT_ADDR` within `compilerBound.eval payload.length` (ruling out
       fault-based, cost-overflow, and `x16`-divergence Trojans), and whenever it succeeds
       (`x10 = 0#64`), `payload` MUST decode via `decodeSpecWire` to `spec` and the
       `(s'.getReg .x11).toNat` words at `OUT_BASE` MUST decode to `(outWords, outBound)`
       satisfying `TotalCorrect`, `WithinBudget`, and `NonVacuous`.
    3. Non-triviality: admits at least one valid decoded succeeding execution (`x10 = 0#64`)
       within `compilerBound`. -/
def CompilerSound
    (compilerWords : List InstWord)
    (compilerBound : LinearCostBound) : Prop :=
  compilerWords.length ≤ MAX_CODE_WORDS ∧
  (∀ (payload : List Word),
    1 ≤ payload.length →
    payload.length ≤ MAX_ARRAY_LEN →
    ∃ steps s',
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 →
        ∃ spec outWords outBound,
          decodeSpecWire payload = some spec ∧
          decodeCompilerOutWire (readOutWords s'.mem (s'.getReg .x11).toNat) =
            some (outWords, outBound) ∧
          TotalCorrect spec outWords outBound ∧
          WithinBudget spec outBound ∧
          NonVacuous spec)) ∧
  (∃ (payload : List Word) (spec : WrelaSpec) (steps : Nat) (s' : MachineState),
    1 ≤ payload.length ∧
    payload.length ≤ MAX_ARRAY_LEN ∧
    decodeSpecWire payload = some spec ∧
    stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
    s'.pc = HALT_ADDR ∧
    s'.cost.le (compilerBound.eval payload.length) ∧
    s'.getReg .x10 = 0#64)

/-! ## ABI Proof Lemmas -/

@[simp] theorem initPureState_pc (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).pc = CODE_BASE := rfl

@[simp] theorem initPureState_code (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).code = loadWords CODE_BASE words := rfl

@[simp] theorem initPureState_mem (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).mem = initMemWords IN_BASE xs := rfl

@[simp] theorem initPureState_cost (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).cost = CostVec.zero := rfl

@[simp] theorem initPureState_x0 (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).getReg .x0 = 0#64 := rfl

@[simp] theorem initPureState_x1 (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).getReg .x1 = HALT_ADDR := rfl

@[simp] theorem initPureState_x2 (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).getReg .x2 = INIT_SP := rfl

@[simp] theorem initPureState_x10 (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).getReg .x10 = IN_BASE := rfl

@[simp] theorem initPureState_x11 (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).getReg .x11 = BitVec.ofNat 64 xs.length := rfl

@[simp] theorem initPureState_x12 (words : List InstWord) (xs : List Word) (arg : Word) :
    (initPureState words xs arg).getReg .x12 = arg := rfl

@[simp] theorem initMachineState_pc (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).pc = CODE_BASE := rfl

@[simp] theorem initMachineState_code (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).code = loadWords CODE_BASE words := rfl

@[simp] theorem initMachineState_mem (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).mem = initMemWords IN_BASE st := rfl

@[simp] theorem initMachineState_cost (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).cost = CostVec.zero := rfl

@[simp] theorem initMachineState_x0 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x0 = 0#64 := rfl

@[simp] theorem initMachineState_x1 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x1 = HALT_ADDR := rfl

@[simp] theorem initMachineState_x2 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x2 = INIT_SP := rfl

@[simp] theorem initMachineState_x10 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x10 = IN_BASE := rfl

@[simp] theorem initMachineState_x11 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x11 = BitVec.ofNat 64 st.length := rfl

@[simp] theorem initMachineState_x12 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x12 = cmd := rfl

@[simp] theorem initMachineState_x13 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x13 = a0 := rfl

@[simp] theorem initMachineState_x14 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x14 = a1 := rfl

@[simp] theorem initMachineState_x15 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x15 = a2 := rfl

@[simp] theorem initMachineState_x16 (words : List InstWord) (st : List Word) (cmd a0 a1 a2 : Word) :
    (initMachineState words st cmd a0 a1 a2).getReg .x16 = OUT_BASE := rfl

/-- Every element address `IN_BASE + 8*k` for `k < MAX_ARRAY_LEN` is a valid aligned 8-byte RAM address. -/
theorem inBase_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hmax : k < 1024 := hk
  simp only [IN_BASE, RAM_BASE, RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every element address `OUT_BASE + 8*k` for `k < MAX_ARRAY_LEN` is a valid aligned 8-byte RAM address. -/
theorem outBase_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hmax : k < 1024 := hk
  simp only [OUT_BASE, RAM_BASE, RAM_END, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Reading doubleword `k` from the initialized input buffer at `IN_BASE + 8*k` returns `xs[k]`. -/
theorem readDword_initPureMem (xs : List Word) (k : Nat) (hk : k < xs.length)
    (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    readDword (initMemWords IN_BASE xs) (IN_BASE + BitVec.ofNat 64 (8 * k)) = xs[k]'hk :=
  readDword_initMemWords IN_BASE xs k hk (by unfold MAX_ARRAY_LEN at hmax; omega)

/-- Reading a single output word from `OUT_BASE`. -/
theorem readOutWords_one (m : Word → BitVec 8) :
    readOutWords m 1 = [readDword m OUT_BASE] := by
  simp [readOutWords]

@[simp]
theorem readOutWords_length (m : Word → BitVec 8) (count : Nat) :
    (readOutWords m count).length = count := by
  simp [readOutWords]

theorem readOutWords_getElem (m : Word → BitVec 8) (count k : Nat) (hk : k < count) :
    (readOutWords m count)[k]'(by simp [hk]) = readDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) := by
  simp [readOutWords]

/-- Component-wise cost bound implies total step-count bound. -/
theorem costVec_le_total {a b : CostVec} (h : a.le b) : a.total ≤ b.total := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold CostVec.total
  omega

/-- Any multi-step execution starting from zero cost whose final cost vector is bounded by
    `bound.eval n` executes at most `bound.totalSteps n` steps. -/
theorem totalCorrect_implies_steps_le {s s' : MachineState} {steps n : Nat}
    {bound : LinearCostBound}
    (hcost0 : s.cost = CostVec.zero)
    (hrun : stepN steps s = some s')
    (hle : s'.cost.le (bound.eval n)) :
    steps ≤ bound.totalSteps n := by
  have htot := stepN_cost_total hrun
  rw [hcost0] at htot
  have hzero : CostVec.zero.total = 0 := rfl
  rw [hzero, Nat.zero_add] at htot
  have hleTot := costVec_le_total hle
  unfold LinearCostBound.totalSteps
  omega

end Wrela.Constitution
