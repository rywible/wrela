/-
  WrelaCore.TargetMachine: Law-Carrying TargetMachine Interfaces, Target-Parametric
  Constitutional Obligations, and Extensible RV64 Instantiations & Equivalence Proofs.

  Architecture:
  Factors target execution semantics into six open, parametric, law-carrying interfaces
  with ZERO closed architecture enum or switch in the mathematical core, so any target
  ISA instantiates `TargetMachine` without modifying `WrelaCore`:
    1. `MachineSemantics`  — step composition (`runFuel_zero`, `runFuel_one`, `runFuel_add`),
                             determinism (`exec_deterministic`), halt consistency
                             (`halt_stable`), and fuel monotonicity (`runFuel_mono_halt`).
    2. `ProgramEncoding`   — canonical raw-byte encode/decode round-trip (`decode_encode`,
                             `encode_decode`), accepted-decode validation (`decode_implies_valid`),
                             unconditional trailing-byte rejection (`rejects_trailing`), and
                             entry-point consistency (`decode_entry_consistent`).
    3. `MemoryLayout`      — exact `Nat` half-open regions (`code`, `ram`, `stack`, `scratch`,
                             `input`, `output`, `effects`, `entropy`, `secret`) with proved
                             pairwise non-overlap (`regions_pairwise_disjoint`), alignment
                             (`regions_aligned`), and overflow-free bounds (`layout_in_bounds`).
    4. `ExternalABI`       — canonical bounded input/output/state/effect/checkpoint codecs with
                             totality on valid values, decode well-formedness, round-trip,
                             framing bounds, oversize rejection, and trailing-byte rejection.
    5. `ObservationModel`  — single observed execution `execObs` with proved erasure equivalence
                             (`eraseObs_eq_exec`, `eraseObs_fuel_eq`) over control decisions,
                             touched byte ranges, variable-latency ops, traps, termination, costs.
    6. `ResourceModel`     — additive monotone cost algebra (`add_assoc`, `zero_add`, `add_zero`,
                             `le_refl`, `le_trans`, `cost_monotone`, `le_add_right`,
                             `withinBudget_mono`).

  Target-parametric constitutional obligations:
    - `TotalCorrectAtTarget`
    - `WithinBudgetAtTarget`
    - `NonVacuousAtTarget` (with proved target-independence)
    - `HyperSafeAtTarget` (termination-sensitive paired-run NI generalized across ALL five
      `ExecOutcome` variants: `.haltOk`, `.haltReject`, `.fault`, `.timeout`, `.diverge`)
    - `TotalCorrectContractAtTarget` (direct bridge for `RelationalContract.TransitionContract`)

  Extensible RV64 instantiations & unconditional equivalences:
    - `rv64Standard16mLayout` (`rv64im_standard_16m`: 16 MiB RAM, 256 KiB code, 4 MiB frames)
    - `rv64Bulk64mLayout` (`rv64im_bulk_64m`: 64 MiB RAM, 1 MiB code, 16 MiB frames)
    - `rv64Standard16mTarget`, `rv64Bulk64mTarget`
    - `rv64_totalCorrect_iff`, `rv64Standard16m_totalCorrect_iff`, `rv64Bulk64m_totalCorrect_iff`
    - `rv64Standard16m_withinBudget_iff`, `rv64Bulk64m_withinBudget_iff`

  Soundness discipline:
    - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
      zero floats.
    - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Defaults
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Core.Canonical

namespace WrelaCore.TargetMachine

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.Canonical

/-! ============================================================================
    Section 1: Interface 1 — `MachineSemantics` (Law-Carrying Execution)
    ============================================================================ -/

/-- Exact target execution outcome distinguishing accepted halt, business rejection,
    architectural fault/trap, bounded fuel exhaustion (`timeout`), and unbounded
    non-termination (`diverge`). -/
inductive ExecOutcome (Output Cost : Type) where
  | haltOk     (out : Output) (cost : Cost)
  | haltReject (code : Nat) (cost : Cost)
  | fault      (reason : String)
  | timeout
  | diverge
  deriving DecidableEq, BEq, Repr

namespace ExecOutcome

/-- True iff the outcome represents a completed finite execution (`haltOk`, `haltReject`, or `fault`). -/
def isTerminal {Output Cost : Type} : ExecOutcome Output Cost → Bool
  | .haltOk _ _     => true
  | .haltReject _ _ => true
  | .fault _        => true
  | .timeout        => false
  | .diverge        => false

/-- True iff the outcome represents a clean non-faulting halt (`haltOk` or `haltReject`). -/
def isHalt {Output Cost : Type} : ExecOutcome Output Cost → Bool
  | .haltOk _ _     => true
  | .haltReject _ _ => true
  | .fault _        => false
  | .timeout        => false
  | .diverge        => false

/-- Extract accumulated execution cost from a halting outcome. -/
def cost? {Output Cost : Type} : ExecOutcome Output Cost → Option Cost
  | .haltOk _ c     => some c
  | .haltReject _ c => some c
  | _               => none

/-- Project the output payload of an `ExecOutcome` across all five variants,
    preserving `.haltReject`, `.fault`, `.timeout`, and `.diverge` verbatim so no
    non-halting or rejection channel can be erased or collapsed. -/
def mapOutput {Output PubOut Cost : Type}
    (f : Output → PubOut) : ExecOutcome Output Cost → ExecOutcome PubOut Cost
  | .haltOk out cost     => .haltOk (f out) cost
  | .haltReject code cost => .haltReject code cost
  | .fault reason        => .fault reason
  | .timeout             => .timeout
  | .diverge             => .diverge

@[simp] theorem isTerminal_haltOk {O C : Type} (o : O) (c : C) :
    (ExecOutcome.haltOk o c).isTerminal = true := rfl
@[simp] theorem isTerminal_haltReject {O C : Type} (k : Nat) (c : C) :
    (ExecOutcome.haltReject k c : ExecOutcome O C).isTerminal = true := rfl
@[simp] theorem isTerminal_fault {O C : Type} (r : String) :
    (ExecOutcome.fault r : ExecOutcome O C).isTerminal = true := rfl
@[simp] theorem isTerminal_timeout {O C : Type} :
    (ExecOutcome.timeout : ExecOutcome O C).isTerminal = false := rfl
@[simp] theorem isTerminal_diverge {O C : Type} :
    (ExecOutcome.diverge : ExecOutcome O C).isTerminal = false := rfl

@[simp] theorem mapOutput_haltOk {O P C : Type} (f : O → P) (o : O) (c : C) :
    (ExecOutcome.haltOk o c).mapOutput f = .haltOk (f o) c := rfl
@[simp] theorem mapOutput_haltReject {O P C : Type} (f : O → P) (k : Nat) (c : C) :
    (ExecOutcome.haltReject k c : ExecOutcome O C).mapOutput f = .haltReject k c := rfl
@[simp] theorem mapOutput_fault {O P C : Type} (f : O → P) (r : String) :
    (ExecOutcome.fault r : ExecOutcome O C).mapOutput f = .fault r := rfl
@[simp] theorem mapOutput_timeout {O P C : Type} (f : O → P) :
    (ExecOutcome.timeout : ExecOutcome O C).mapOutput f = .timeout := rfl
@[simp] theorem mapOutput_diverge {O P C : Type} (f : O → P) :
    (ExecOutcome.diverge : ExecOutcome O C).mapOutput f = .diverge := rfl

end ExecOutcome

/-- Law-carrying execution semantics interface (`MachineSemantics`).
    Every target ISA instance MUST supply proved laws for zero/one/additive step
    composition, halt stability, fuel monotonicity, and determinism under fixed
    external inputs. -/
structure MachineSemantics (State Prog Input Output Cost : Type) where
  initState : Prog → Input → State
  step      : State → Option State
  classify  : State → Option (ExecOutcome Output Cost)
  runFuel   : Nat → State → Option State
  execFuel  : Nat → Prog → Input → ExecOutcome Output Cost
  exec      : Prog → Input → ExecOutcome Output Cost → Prop
  /-- Zero fuel is the identity state transition. -/
  runFuel_zero : ∀ s, runFuel 0 s = some s
  /-- Single-step consistency law: running 1 step of fuel matches `step`. -/
  runFuel_one  : ∀ s, runFuel 1 s = step s
  /-- Step composition law: running `m + n` steps composes `runFuel m` then `runFuel n`. -/
  runFuel_add  : ∀ m n s, runFuel (m + n) s = (runFuel m s).bind (runFuel n)
  /-- Halt consistency law: any classified terminal state cannot step further and
      produces a terminal outcome. -/
  halt_stable : ∀ s o, classify s = some o →
    o.isTerminal = true ∧ step s = none
  /-- Fuel monotonicity law: once `execFuel m` reaches a terminal outcome, any larger
      fuel `n ≥ m` produces the exact same outcome and cost. -/
  runFuel_mono_halt : ∀ prog inp m n o,
    execFuel m prog inp = o → o.isTerminal = true → m ≤ n →
    execFuel n prog inp = o
  /-- Unbounded execution agrees with finite fuel on all terminal outcomes. -/
  exec_terminal_iff : ∀ prog inp o,
    o.isTerminal = true → (exec prog inp o ↔ ∃ k, execFuel k prog inp = o)
  /-- Divergence characterizes executions that time out under every finite fuel bound. -/
  exec_diverge_iff : ∀ prog inp,
    exec prog inp .diverge ↔ ∀ k, execFuel k prog inp = .timeout
  /-- `.timeout` is strictly a bounded-fuel outcome and never an unbounded `exec` outcome. -/
  exec_not_timeout : ∀ prog inp, ¬ exec prog inp .timeout
  /-- Determinism law under fixed external inputs / entropy tapes. -/
  exec_deterministic : ∀ prog inp o1 o2,
    exec prog inp o1 → exec prog inp o2 → o1 = o2

namespace MachineSemantics

/-- Generic multi-step state iteration derived from a single `step` function. -/
def iterStep {State : Type} (step : State → Option State) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match step s with
    | none => none
    | some s' => iterStep step n s'

theorem iterStep_one {State : Type} (step : State → Option State) (s : State) :
    iterStep step 1 s = step s := by
  unfold iterStep
  cases step s <;> rfl

theorem iterStep_add {State : Type} (step : State → Option State) (m n : Nat) (s : State) :
    iterStep step (m + n) s = (iterStep step m s).bind (iterStep step n) := by
  induction m generalizing s with
  | zero => simp [iterStep]
  | succ m ih =>
    rw [Nat.succ_add]
    unfold iterStep
    cases h : step s with
    | none => rfl
    | some s1 => exact ih s1

/-- Corollary: `runFuel_zero`, `runFuel_one`, and `runFuel_add` uniquely determine
    `runFuel n = iterStep step n` for every `n : Nat`. -/
theorem runFuel_eq_iterStep {State Prog Input Output Cost : Type}
    (sem : MachineSemantics State Prog Input Output Cost) :
    ∀ n s, sem.runFuel n s = iterStep sem.step n s := by
  intro n
  induction n with
  | zero => intro s; exact sem.runFuel_zero s
  | succ n ih =>
    intro s
    calc sem.runFuel (n + 1) s
        = sem.runFuel (1 + n) s := by rw [show n + 1 = 1 + n by omega]
      _ = (sem.runFuel 1 s).bind (sem.runFuel n) := sem.runFuel_add 1 n s
      _ = (sem.step s).bind (sem.runFuel n) := by rw [sem.runFuel_one s]
      _ = iterStep sem.step (n + 1) s := by
          unfold iterStep
          cases h : sem.step s with
          | none => rfl
          | some s' => exact ih s'

/-- Generic fuel-bounded execution from a state, distinguishing halt, fault, and timeout. -/
def execFuelFrom {State Output Cost : Type}
    (step : State → Option State)
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String) :
    Nat → State → ExecOutcome Output Cost
  | 0, s =>
    match classify s with
    | some o => o
    | none => .timeout
  | k + 1, s =>
    match classify s with
    | some o => o
    | none =>
      match step s with
      | none => .fault (faultReason s)
      | some s' => execFuelFrom step classify faultReason k s'

theorem execFuelFrom_classified {State Output Cost : Type}
    (step : State → Option State)
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    {s : State} {o : ExecOutcome Output Cost}
    (hcl : classify s = some o) (k : Nat) :
    execFuelFrom step classify faultReason k s = o := by
  cases k <;> simp [execFuelFrom, hcl]

theorem execFuelFrom_mono {State Output Cost : Type}
    (step : State → Option State)
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    (m n : Nat) (s : State) (o : ExecOutcome Output Cost)
    (hrun : execFuelFrom step classify faultReason m s = o)
    (hterm : o.isTerminal = true) (hle : m ≤ n) :
    execFuelFrom step classify faultReason n s = o := by
  induction m generalizing n s with
  | zero =>
    unfold execFuelFrom at hrun
    cases hcl : classify s with
    | none =>
      rw [hcl] at hrun
      subst hrun
      cases hterm
    | some o' =>
      rw [hcl] at hrun
      subst hrun
      exact execFuelFrom_classified step classify faultReason hcl n
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold execFuelFrom at hrun ⊢
      cases hcl : classify s with
      | some o' =>
        rw [hcl] at hrun
        exact hrun
      | none =>
        rw [hcl] at hrun
        cases hst : step s with
        | none =>
          rw [hst] at hrun
          exact hrun
        | some s' =>
          rw [hst] at hrun
          exact ih n s' hrun (Nat.le_of_succ_le_succ hle)

/-- Canonical unbounded execution relation induced by `execFuelFrom`. -/
def execOfFuel {Prog Input Output Cost : Type}
    (execFuel : Nat → Prog → Input → ExecOutcome Output Cost)
    (prog : Prog) (inp : Input) (o : ExecOutcome Output Cost) : Prop :=
  match o with
  | .haltOk _ _ | .haltReject _ _ | .fault _ => ∃ k, execFuel k prog inp = o
  | .diverge => ∀ k, execFuel k prog inp = .timeout
  | .timeout => False

/-- Helper reducing determinism across any two terminal outcomes via fuel monotonicity. -/
private theorem execOfFuel_deterministic {Prog Input Output Cost : Type}
    (execFuel : Nat → Prog → Input → ExecOutcome Output Cost)
    (hMono : ∀ prog inp m n o,
      execFuel m prog inp = o → o.isTerminal = true → m ≤ n → execFuel n prog inp = o)
    (prog : Prog) (inp : Input) (o1 o2 : ExecOutcome Output Cost)
    (h1 : execOfFuel execFuel prog inp o1)
    (h2 : execOfFuel execFuel prog inp o2) : o1 = o2 := by
  have hPair : ∀ {a b : ExecOutcome Output Cost},
      a.isTerminal = true → b.isTerminal = true →
      (∃ k, execFuel k prog inp = a) → (∃ k, execFuel k prog inp = b) → a = b := by
    intro a b ha hb ⟨k1, hk1⟩ ⟨k2, hk2⟩
    have e1 := hMono prog inp k1 (max k1 k2) a hk1 ha (Nat.le_max_left _ _)
    have e2 := hMono prog inp k2 (max k1 k2) b hk2 hb (Nat.le_max_right _ _)
    exact e1.symm.trans e2
  have hTermDiv : ∀ {a : ExecOutcome Output Cost},
      a.isTerminal = true →
      (∃ k, execFuel k prog inp = a) → (∀ k, execFuel k prog inp = .timeout) → False := by
    intro a ha ⟨k, hk⟩ hdiv
    have hto := hdiv k
    rw [hk] at hto
    subst hto
    cases ha
  cases o1 <;> cases o2
  all_goals
    first
    | rfl
    | exact False.elim h1
    | exact False.elim h2
    | exact hPair rfl rfl h1 h2
    | exact False.elim (hTermDiv rfl h1 h2)
    | exact False.elim (hTermDiv rfl h2 h1)

/-- Canonical law-carrying constructor deriving a complete `MachineSemantics` with all
    proved laws from `(initState, step, classify, faultReason)` and `halt_stable`. -/
def ofStep {State Prog Input Output Cost : Type}
    (initState : Prog → Input → State)
    (step : State → Option State)
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    (hHalt : ∀ s o, classify s = some o → o.isTerminal = true ∧ step s = none) :
    MachineSemantics State Prog Input Output Cost where
  initState := initState
  step := step
  classify := classify
  runFuel := iterStep step
  execFuel := fun k prog inp => execFuelFrom step classify faultReason k (initState prog inp)
  exec := execOfFuel (fun k prog inp => execFuelFrom step classify faultReason k (initState prog inp))
  runFuel_zero := fun _ => rfl
  runFuel_one := fun s => iterStep_one step s
  runFuel_add := fun m n s => iterStep_add step m n s
  halt_stable := hHalt
  runFuel_mono_halt := fun prog inp m n o hrun hterm hle =>
    execFuelFrom_mono step classify faultReason m n (initState prog inp) o hrun hterm hle
  exec_terminal_iff := by
    intro prog inp o hterm
    cases o with
    | haltOk _ _ => exact Iff.rfl
    | haltReject _ _ => exact Iff.rfl
    | fault _ => exact Iff.rfl
    | timeout => cases hterm
    | diverge => cases hterm
  exec_diverge_iff := fun _ _ => Iff.rfl
  exec_not_timeout := fun _ _ h => h
  exec_deterministic := fun prog inp o1 o2 h1 h2 =>
    execOfFuel_deterministic
      (fun k p i => execFuelFrom step classify faultReason k (initState p i))
      (fun p i m n o hr ht hle => execFuelFrom_mono step classify faultReason m n (initState p i) o hr ht hle)
      prog inp o1 o2 h1 h2

end MachineSemantics

/-! ============================================================================
    Section 2: Interface 2 — `ProgramEncoding` (Canonical Byte Validation)
    ============================================================================ -/

/-- Law-carrying canonical program binary encoding interface (`ProgramEncoding`).
    Binds exact raw artifact bytes to decoded programs with proved round-trip,
    validation correspondence, unconditional trailing-byte rejection, and
    entry-point consistency. -/
structure ProgramEncoding (Prog : Type) where
  profileId       : String
  encode          : Prog → List UInt8
  decode          : List UInt8 → Option Prog
  validate        : Prog → Prop
  validBytes      : List UInt8 → Prop
  entryConsistent : Prog → Prop
  /-- Canonical round-trip law: encoding any valid program decodes back to itself. -/
  decode_encode : ∀ p, validate p → decode (encode p) = some p
  /-- Canonical uniqueness law: accepted bytes re-encode identically (no non-canonical aliases). -/
  encode_decode : ∀ bs p, decode bs = some p → encode p = bs
  /-- Validation correspondence: every accepted decode implies program and byte validity. -/
  decode_implies_valid : ∀ bs p, decode bs = some p → validate p ∧ validBytes bs
  /-- Byte-validity correspondence: `validBytes bs` holds iff `decode bs` succeeds. -/
  validBytes_iff : ∀ bs, validBytes bs ↔ (decode bs).isSome = true
  /-- Unconditional trailing-byte rejection: appending any non-empty suffix causes rejection. -/
  rejects_trailing : ∀ bs p b extra, decode bs = some p → decode (bs ++ (b :: extra)) = none
  /-- Entry-point consistency: every decoded program has a valid target entry point. -/
  decode_entry_consistent : ∀ bs p, decode bs = some p → entryConsistent p

/-- Corollary: `decode (encode p) = some p` iff `validate p`. -/
theorem ProgramEncoding.decode_encode_iff {Prog : Type} (pe : ProgramEncoding Prog) (p : Prog) :
    pe.decode (pe.encode p) = some p ↔ pe.validate p :=
  ⟨fun h => (pe.decode_implies_valid (pe.encode p) p h).1, pe.decode_encode p⟩

/-- Corollary: an invalid program can never decode back to itself. -/
theorem ProgramEncoding.decode_encode_ne_some_of_invalid {Prog : Type}
    (pe : ProgramEncoding Prog) {p : Prog} (hinv : ¬ pe.validate p) :
    pe.decode (pe.encode p) ≠ some p :=
  fun h => hinv ((pe.decode_implies_valid (pe.encode p) p h).1)

/-! ============================================================================
    Section 3: Interface 3 — `MemoryLayout` (Disjoint Aligned Bounded Regions)
    ============================================================================ -/

/-- Exact half-open byte address interval `[base, base + len)` in natural-number arithmetic
    (eliminating 32-bit/64-bit modular wraparound silently hiding overlaps). -/
structure MemRegion where
  base : Nat
  len  : Nat
  deriving DecidableEq, BEq, Repr

namespace MemRegion

def endAddr (r : MemRegion) : Nat := r.base + r.len

def contains (r : MemRegion) (addr : Nat) : Prop :=
  r.base ≤ addr ∧ addr < r.base + r.len

def disjoint (a b : MemRegion) : Prop :=
  a.base + a.len ≤ b.base ∨ b.base + b.len ≤ a.base

def subsetOf (inner outer : MemRegion) : Prop :=
  outer.base ≤ inner.base ∧ inner.base + inner.len ≤ outer.base + outer.len

def aligned (align : Nat) (r : MemRegion) : Prop :=
  0 < align ∧ r.base % align = 0 ∧ r.len % align = 0

instance (a b : MemRegion) : Decidable (disjoint a b) :=
  inferInstanceAs (Decidable (a.base + a.len ≤ b.base ∨ b.base + b.len ≤ a.base))

instance (a b : MemRegion) : Decidable (subsetOf a b) :=
  inferInstanceAs (Decidable (b.base ≤ a.base ∧ a.base + a.len ≤ b.base + b.len))

instance (align : Nat) (r : MemRegion) : Decidable (aligned align r) :=
  inferInstanceAs (Decidable (0 < align ∧ r.base % align = 0 ∧ r.len % align = 0))

theorem disjoint_symm {a b : MemRegion} (h : disjoint a b) : disjoint b a :=
  h.symm

theorem disjoint_no_common_addr {a b : MemRegion} (h : disjoint a b) {x : Nat}
    (ha : a.contains x) (hb : b.contains x) : False := by
  rcases h with h1 | h2
  · have := ha.2; have := hb.1; omega
  · have := hb.2; have := ha.1; omega

end MemRegion

/-- Target-parametric memory layout specifying all nine architectural regions
    (`code`, `ram`, `stack`, `scratch`, `input`, `output`, `effects`, `entropy`, `secret`)
    and profile-derived capacity bounds (zero hardcoded universal constants). -/
structure MemoryLayout where
  layoutId       : String
  code           : MemRegion
  ram            : MemRegion
  stack          : MemRegion
  scratch        : MemRegion
  input          : MemRegion
  output         : MemRegion
  effects        : MemRegion
  entropy        : MemRegion
  secret         : MemRegion
  maxCodeBytes   : Nat
  maxFrameBytes  : Nat
  maxArrayLen    : Nat
  alignBytes     : Nat
  addrSpaceLimit : Nat := 2 ^ 64
  deriving DecidableEq, BEq, Repr

namespace MemoryLayout

/-- The 7 elementary data sub-regions partitioned inside `ram`. -/
def dataSubregions (L : MemoryLayout) : List MemRegion :=
  [L.input, L.output, L.effects, L.entropy, L.secret, L.scratch, L.stack]

/-- All 8 elementary non-overlapping regions (`code` plus the 7 data sub-regions). -/
def elementaryRegions (L : MemoryLayout) : List MemRegion :=
  L.code :: L.dataSubregions

/-- Decidable pairwise disjointness predicate over a region list. -/
def pairwiseDisjoint : List MemRegion → Prop
  | [] => True
  | r :: rs => (∀ r' ∈ rs, r.disjoint r') ∧ pairwiseDisjoint rs

def decPairwiseDisjoint : (rs : List MemRegion) → Decidable (pairwiseDisjoint rs)
  | [] => isTrue trivial
  | r :: rs =>
    letI : Decidable (pairwiseDisjoint rs) := decPairwiseDisjoint rs
    inferInstanceAs (Decidable ((∀ r' ∈ rs, r.disjoint r') ∧ pairwiseDisjoint rs))

instance (rs : List MemRegion) : Decidable (pairwiseDisjoint rs) :=
  decPairwiseDisjoint rs

/-- All 8 elementary regions are pairwise disjoint, AND `code` is disjoint from `ram`. -/
def regions_pairwise_disjoint (L : MemoryLayout) : Prop :=
  L.code.disjoint L.ram ∧ pairwiseDisjoint L.elementaryRegions

/-- Every elementary data sub-region lies entirely within `[ram.base, ram.base + ram.len)`. -/
def subregions_within_ram (L : MemoryLayout) : Prop :=
  ∀ r ∈ L.dataSubregions, r.subsetOf L.ram

/-- Positive alignment dividing base and length of `ram` and every elementary region. -/
def regions_aligned (L : MemoryLayout) : Prop :=
  0 < L.alignBytes ∧
  L.ram.aligned L.alignBytes ∧
  ∀ r ∈ L.elementaryRegions, r.aligned L.alignBytes

/-- Exact checked size arithmetic with zero modular overflow past `addrSpaceLimit`. -/
def layout_in_bounds (L : MemoryLayout) : Prop :=
  0 < L.code.len ∧
  0 < L.ram.len ∧
  L.code.base + L.code.len ≤ L.addrSpaceLimit ∧
  L.ram.base + L.ram.len ≤ L.addrSpaceLimit ∧
  L.maxCodeBytes ≤ L.code.len ∧
  L.maxFrameBytes ≤ L.input.len ∧
  L.maxFrameBytes ≤ L.output.len ∧
  L.maxArrayLen * 8 ≤ L.maxFrameBytes ∧
  (L.dataSubregions.map (·.len)).sum ≤ L.ram.len

/-- Complete law-carrying validity judgment for a `MemoryLayout`. -/
structure Valid (L : MemoryLayout) : Prop where
  disjoint   : L.regions_pairwise_disjoint
  within_ram : L.subregions_within_ram
  aligned    : L.regions_aligned
  in_bounds  : L.layout_in_bounds

instance (L : MemoryLayout) : Decidable L.regions_pairwise_disjoint :=
  inferInstanceAs (Decidable (L.code.disjoint L.ram ∧ pairwiseDisjoint L.elementaryRegions))

instance (L : MemoryLayout) : Decidable L.subregions_within_ram :=
  inferInstanceAs (Decidable (∀ r ∈ L.dataSubregions, r.subsetOf L.ram))

instance (L : MemoryLayout) : Decidable L.regions_aligned :=
  inferInstanceAs (Decidable (0 < L.alignBytes ∧ L.ram.aligned L.alignBytes ∧
    ∀ r ∈ L.elementaryRegions, r.aligned L.alignBytes))

instance (L : MemoryLayout) : Decidable L.layout_in_bounds :=
  inferInstanceAs (Decidable (
    0 < L.code.len ∧
    0 < L.ram.len ∧
    L.code.base + L.code.len ≤ L.addrSpaceLimit ∧
    L.ram.base + L.ram.len ≤ L.addrSpaceLimit ∧
    L.maxCodeBytes ≤ L.code.len ∧
    L.maxFrameBytes ≤ L.input.len ∧
    L.maxFrameBytes ≤ L.output.len ∧
    L.maxArrayLen * 8 ≤ L.maxFrameBytes ∧
    (L.dataSubregions.map (·.len)).sum ≤ L.ram.len))

/-- Executable decidable validator for `MemoryLayout.Valid`. -/
def checkValid (L : MemoryLayout) : Bool :=
  decide L.regions_pairwise_disjoint &&
  decide L.subregions_within_ram &&
  decide L.regions_aligned &&
  decide L.layout_in_bounds

theorem checkValid_eq_true_iff (L : MemoryLayout) :
    L.checkValid = true ↔ L.Valid := by
  unfold checkValid
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- Corollary: `Valid` implies `secret` and `output` are strictly disjoint. -/
theorem Valid.secret_disjoint_output {L : MemoryLayout} (hV : L.Valid) :
    L.secret.disjoint L.output := by
  have hp := hV.disjoint.2
  simp only [elementaryRegions, dataSubregions, pairwiseDisjoint,
             List.mem_cons, List.not_mem_nil, or_false] at hp
  have hout := hp.2.2.1 L.secret (Or.inr (Or.inr (Or.inl rfl)))
  exact MemRegion.disjoint_symm hout

/-- Project a `MemoryLayout` to a `RelocatableFrame` given explicit `haltAddr` and `spInit`,
    propagating the exact RAM upper bound `L.ram.endAddr` into `ramEnd`. -/
def toRelocatableFrame (L : MemoryLayout) (haltAddr spInit : Word) : RelocatableFrame where
  codeBase     := BitVec.ofNat 64 L.code.base
  inBase       := BitVec.ofNat 64 L.input.base
  outBase      := BitVec.ofNat 64 L.output.base
  effectBase   := BitVec.ofNat 64 L.effects.base
  scratchBase  := BitVec.ofNat 64 L.scratch.base
  haltAddr     := haltAddr
  spInit       := spInit
  maxCodeWords := L.maxCodeBytes / 4
  maxArrayLen  := L.maxArrayLen
  ramEnd       := BitVec.ofNat 64 L.ram.endAddr

end MemoryLayout

/-- Law-carrying bundle pairing a `MemoryLayout` with its validity proof. -/
structure ValidMemoryLayout where
  layout : MemoryLayout
  valid  : layout.Valid

/-! ### Extensible RV64 Memory Layouts (`rv64im_standard_16m`, `rv64im_bulk_64m`) -/

/-- Standard RV64 layout (`rv64im_standard_16m`): 256 KiB code (`65,536` words),
    16 MiB RAM, 4 MiB input/output frames, 524,288-word array ceiling. -/
def rv64Standard16mLayout : MemoryLayout where
  layoutId       := "rv64im_standard_16m"
  code           := { base := 0x80000000, len := 262144 }    -- 256 KiB
  ram            := { base := 0x40000000, len := 16777216 }  -- 16 MiB
  input          := { base := 0x40000000, len := 4194304 }   -- 4 MiB
  output         := { base := 0x40400000, len := 4194304 }   -- 4 MiB
  effects        := { base := 0x40800000, len := 1048576 }   -- 1 MiB
  entropy        := { base := 0x40900000, len := 1048576 }   -- 1 MiB
  secret         := { base := 0x40a00000, len := 1048576 }   -- 1 MiB
  scratch        := { base := 0x40b00000, len := 4194304 }   -- 4 MiB
  stack          := { base := 0x40f00000, len := 1048576 }   -- 1 MiB
  maxCodeBytes   := 262144
  maxFrameBytes  := 4194304
  maxArrayLen    := 524288
  alignBytes     := 16
  addrSpaceLimit := 2 ^ 64

/-- Bulk RV64 layout (`rv64im_bulk_64m`): 1 MiB code (`262,144` words),
    64 MiB RAM, 16 MiB input/output frames, 2,097,152-word array ceiling. -/
def rv64Bulk64mLayout : MemoryLayout where
  layoutId       := "rv64im_bulk_64m"
  code           := { base := 0x80000000, len := 1048576 }   -- 1 MiB
  ram            := { base := 0x40000000, len := 67108864 }  -- 64 MiB
  input          := { base := 0x40000000, len := 16777216 }  -- 16 MiB
  output         := { base := 0x41000000, len := 16777216 }  -- 16 MiB
  effects        := { base := 0x42000000, len := 4194304 }   -- 4 MiB
  entropy        := { base := 0x42400000, len := 4194304 }   -- 4 MiB
  secret         := { base := 0x42800000, len := 4194304 }   -- 4 MiB
  scratch        := { base := 0x42c00000, len := 16777216 }  -- 16 MiB
  stack          := { base := 0x43c00000, len := 4194304 }   -- 4 MiB
  maxCodeBytes   := 1048576
  maxFrameBytes  := 16777216
  maxArrayLen    := 2097152
  alignBytes     := 16
  addrSpaceLimit := 2 ^ 64

theorem rv64Standard16mLayout_valid : rv64Standard16mLayout.Valid :=
  (MemoryLayout.checkValid_eq_true_iff rv64Standard16mLayout).mp (by decide)

theorem rv64Bulk64mLayout_valid : rv64Bulk64mLayout.Valid :=
  (MemoryLayout.checkValid_eq_true_iff rv64Bulk64mLayout).mp (by decide)

/-! ============================================================================
    Section 4: Interface 4 — `ExternalABI` (Canonical Bounded Framing Codecs)
    ============================================================================ -/

/-- Law-carrying canonical external ABI interface (`ExternalABI`).
    Separates portable logical interchange types from target raw frame encodings,
    proving positive capacities, totality on all valid logical values (blocking vacuous
    `encode* := none` implementations), decode well-formedness, round-trip, framing/length
    limits, oversize rejection, and cross-target checkpoint trailing-byte rejection. -/
structure ExternalABI
    (LogicalIn LogicalOut LogicalState LogicalEff
     RawIn RawOut RawState RawEff : Type) where
  abiId             : String
  maxInBytes        : Nat
  maxOutBytes       : Nat
  validLogicalIn    : LogicalIn → Prop
  validLogicalOut   : LogicalOut → Prop
  validLogicalState : LogicalState → Prop
  validLogicalEff   : LogicalEff → Prop
  encodeIn          : LogicalIn → Option RawIn
  decodeIn          : RawIn → Option LogicalIn
  rawInBytes        : RawIn → Nat
  encodeOut         : LogicalOut → Option RawOut
  decodeOut         : RawOut → Option LogicalOut
  rawOutBytes       : RawOut → Nat
  encodeState       : LogicalState → Option RawState
  decodeState       : RawState → Option LogicalState
  encodeEff         : LogicalEff → Option RawEff
  decodeEff         : RawEff → Option LogicalEff
  encodeCheckpoint  : LogicalState → Option (List UInt8)
  decodeCheckpoint  : List UInt8 → Option LogicalState
  /-- Positive frame capacities. -/
  maxInBytes_pos    : 0 < maxInBytes
  maxOutBytes_pos   : 0 < maxOutBytes
  /-- Totality laws: every valid logical value MUST encode to `some`. -/
  in_total          : ∀ x, validLogicalIn x → (encodeIn x).isSome = true
  out_total         : ∀ y, validLogicalOut y → (encodeOut y).isSome = true
  state_total       : ∀ s, validLogicalState s → (encodeState s).isSome = true
  eff_total         : ∀ e, validLogicalEff e → (encodeEff e).isSome = true
  checkpoint_total  : ∀ s, validLogicalState s → (encodeCheckpoint s).isSome = true
  /-- Input encode/decode round-trip and frame bound law. -/
  in_roundtrip : ∀ x raw, validLogicalIn x → encodeIn x = some raw →
    rawInBytes raw ≤ maxInBytes ∧ decodeIn raw = some x
  /-- Oversize input framing rejection law. -/
  in_rejects_oversize : ∀ raw, maxInBytes < rawInBytes raw → decodeIn raw = none
  /-- Accepted decoded inputs satisfy `validLogicalIn`. -/
  decodeIn_valid : ∀ raw x, decodeIn raw = some x → validLogicalIn x
  /-- Output encode/decode round-trip and frame bound law. -/
  out_roundtrip : ∀ y raw, validLogicalOut y → encodeOut y = some raw →
    rawOutBytes raw ≤ maxOutBytes ∧ decodeOut raw = some y
  /-- Oversize output framing rejection law. -/
  out_rejects_oversize : ∀ raw, maxOutBytes < rawOutBytes raw → decodeOut raw = none
  /-- Accepted decoded outputs satisfy `validLogicalOut`. -/
  decodeOut_valid : ∀ raw y, decodeOut raw = some y → validLogicalOut y
  /-- State encode/decode round-trip law. -/
  state_roundtrip : ∀ s raw, validLogicalState s → encodeState s = some raw →
    decodeState raw = some s
  /-- Accepted decoded states satisfy `validLogicalState`. -/
  decodeState_valid : ∀ raw s, decodeState raw = some s → validLogicalState s
  /-- Effect record encode/decode round-trip law. -/
  eff_roundtrip : ∀ e raw, validLogicalEff e → encodeEff e = some raw →
    decodeEff raw = some e
  /-- Accepted decoded effects satisfy `validLogicalEff`. -/
  decodeEff_valid : ∀ raw e, decodeEff raw = some e → validLogicalEff e
  /-- Canonical cross-target checkpoint round-trip law. -/
  checkpoint_roundtrip : ∀ s bs, validLogicalState s → encodeCheckpoint s = some bs →
    decodeCheckpoint bs = some s
  /-- Accepted decoded checkpoints satisfy `validLogicalState`. -/
  decodeCheckpoint_valid : ∀ bs s, decodeCheckpoint bs = some s → validLogicalState s
  /-- Unconditional checkpoint trailing-byte rejection law. -/
  checkpoint_rejects_trailing : ∀ bs s b extra,
    decodeCheckpoint bs = some s → decodeCheckpoint (bs ++ (b :: extra)) = none

/-! ============================================================================
    Section 5: Interface 5 — `ObservationModel` (Single Observed Execution)
    ============================================================================ -/

/-- Target-parametric per-step side-channel & architectural observation event covering
    control decisions, actual touched byte ranges `(base, len)`, variable-latency operands,
    traps, and declared per-step cost. -/
structure TargetObsEvent (Cost : Type) where
  controlDecision : Nat
  touchedRanges   : List (Nat × Nat)
  varLatencyOps   : Option (Nat × Nat)
  trapped         : Bool
  stepCost        : Cost
  deriving DecidableEq, BEq, Repr

/-- Target-parametric execution observation trace capturing per-step events,
    termination status, and total declared cost. -/
structure TargetObsTrace (Cost : Type) where
  events     : List (TargetObsEvent Cost)
  terminated : Bool
  totalCost  : Cost
  deriving DecidableEq, BEq, Repr

/-- Law-carrying observation model interface (`ObservationModel`) parameterized by a
    `MachineSemantics` instance `sem`.
    Guarantees a SINGLE execution semantics: erasing observations recovers the exact
    same execution outcome and cost as `sem.exec` and `sem.execFuel`. -/
structure ObservationModel (State Prog Input Output Cost Obs : Type)
    (sem : MachineSemantics State Prog Input Output Cost) where
  obsModelId      : String
  execFuelObs     : Nat → Prog → Input → ExecOutcome Output Cost × Obs
  execObs         : Prog → Input → ExecOutcome Output Cost → Obs → Prop
  eraseObs        : ExecOutcome Output Cost × Obs → ExecOutcome Output Cost := Prod.fst
  /-- Erasure identity: `eraseObs` projects the outcome component. -/
  eraseObs_def : ∀ p, eraseObs p = p.1
  /-- Bounded-fuel erasure law: erasing observations yields exact `sem.execFuel`. -/
  eraseObs_fuel_eq : ∀ k prog inp,
    eraseObs (execFuelObs k prog inp) = sem.execFuel k prog inp
  /-- Unbounded erasure equivalence law: an observed execution exists iff `sem.exec` holds
      with the exact same outcome and cost. -/
  eraseObs_eq_exec : ∀ prog inp out,
    (∃ obs, execObs prog inp out obs) ↔ sem.exec prog inp out
  /-- Determinism of observed execution under fixed external inputs. -/
  execObs_deterministic : ∀ prog inp o1 obs1 o2 obs2,
    execObs prog inp o1 obs1 → execObs prog inp o2 obs2 →
    o1 = o2 ∧ obs1 = obs2

/-- Structural rejection theorem: any candidate observed execution relation `candExecObs`
    that disagrees with `sem.exec` on a single `(prog, inp, out)` triple CANNOT satisfy
    `ObservationModel.eraseObs_eq_exec`. -/
theorem observationModel_rejects_inconsistent_run
    {State Prog Input Output Cost Obs : Type}
    (sem : MachineSemantics State Prog Input Output Cost)
    (candExecObs : Prog → Input → ExecOutcome Output Cost → Obs → Prop)
    (prog : Prog) (inp : Input) (out : ExecOutcome Output Cost)
    (hExec : sem.exec prog inp out)
    (hNoObs : ∀ obs, ¬ candExecObs prog inp out obs) :
    ¬ (∀ p i o, (∃ obs, candExecObs p i o obs) ↔ sem.exec p i o) := by
  intro hErase
  obtain ⟨obs, hObs⟩ := (hErase prog inp out).mpr hExec
  exact hNoObs obs hObs

namespace ObservationModel

/-- Fuel-bounded observed execution derived directly from a single-step `stepObs` wrapper. -/
def execFuelObsFrom {State Output Cost : Type}
    (stepObs : State → Option (State × TargetObsEvent Cost))
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    (costOf : State → Cost)
    (trapEvent : State → TargetObsEvent Cost) :
    Nat → State → ExecOutcome Output Cost × TargetObsTrace Cost
  | 0, s =>
    match classify s with
    | some o => (o, { events := [], terminated := true, totalCost := costOf s })
    | none   => (.timeout, { events := [], terminated := false, totalCost := costOf s })
  | k + 1, s =>
    match classify s with
    | some o => (o, { events := [], terminated := true, totalCost := costOf s })
    | none =>
      match stepObs s with
      | none =>
        (.fault (faultReason s),
         { events := [trapEvent s], terminated := true, totalCost := costOf s })
      | some (s', ev) =>
        let (out, tr) := execFuelObsFrom stepObs classify faultReason costOf trapEvent k s'
        (out, { events := ev :: tr.events, terminated := tr.terminated, totalCost := tr.totalCost })

theorem execFuelObsFrom_fst_eq {State Output Cost : Type}
    (step : State → Option State)
    (stepObs : State → Option (State × TargetObsEvent Cost))
    (hStep : ∀ s, (stepObs s).map Prod.fst = step s)
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    (costOf : State → Cost)
    (trapEvent : State → TargetObsEvent Cost)
    (k : Nat) (s : State) :
    (execFuelObsFrom stepObs classify faultReason costOf trapEvent k s).1 =
      MachineSemantics.execFuelFrom step classify faultReason k s := by
  induction k generalizing s with
  | zero =>
    unfold execFuelObsFrom MachineSemantics.execFuelFrom
    cases classify s <;> rfl
  | succ k ih =>
    unfold execFuelObsFrom MachineSemantics.execFuelFrom
    cases classify s with
    | some o => rfl
    | none =>
      have hs := hStep s
      cases hso : stepObs s with
      | none =>
        rw [hso] at hs
        simp only [Option.map_none] at hs
        rw [← hs]
      | some p =>
        rcases p with ⟨s', ev⟩
        rw [hso] at hs
        simp only [Option.map_some] at hs
        rw [← hs]
        dsimp only
        exact ih s'

theorem execFuelObsFrom_mono {State Output Cost : Type}
    (stepObs : State → Option (State × TargetObsEvent Cost))
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    (costOf : State → Cost)
    (trapEvent : State → TargetObsEvent Cost)
    (m n : Nat) (s : State) (res : ExecOutcome Output Cost × TargetObsTrace Cost)
    (hrun : execFuelObsFrom stepObs classify faultReason costOf trapEvent m s = res)
    (hterm : res.1.isTerminal = true) (hle : m ≤ n) :
    execFuelObsFrom stepObs classify faultReason costOf trapEvent n s = res := by
  induction m generalizing n s res with
  | zero =>
    unfold execFuelObsFrom at hrun
    cases hcl : classify s with
    | none =>
      rw [hcl] at hrun
      subst hrun
      cases hterm
    | some o =>
      rw [hcl] at hrun
      subst hrun
      cases n <;> simp [execFuelObsFrom, hcl]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      unfold execFuelObsFrom at hrun ⊢
      cases hcl : classify s with
      | some o =>
        rw [hcl] at hrun
        exact hrun
      | none =>
        rw [hcl] at hrun
        cases hso : stepObs s with
        | none =>
          rw [hso] at hrun
          exact hrun
        | some p =>
          rcases p with ⟨s', ev⟩
          rw [hso] at hrun
          dsimp only at hrun ⊢
          let sub := execFuelObsFrom stepObs classify faultReason costOf trapEvent m s'
          have hsub : sub.1 = res.1 := by
            have := congrArg Prod.fst hrun
            exact this
          have hih := ih n s' sub rfl ((congrArg ExecOutcome.isTerminal hsub).trans hterm)
            (Nat.le_of_succ_le_succ hle)
          rw [hih]
          exact hrun

/-- Unbounded observed execution relation induced by `execFuelObsFrom` and `zeroCost`. -/
def execObsOfFuel {Prog Input Output Cost : Type}
    (execFuelObs : Nat → Prog → Input → ExecOutcome Output Cost × TargetObsTrace Cost)
    (zeroCost : Cost)
    (prog : Prog) (inp : Input) (o : ExecOutcome Output Cost) (tr : TargetObsTrace Cost) : Prop :=
  match o with
  | .haltOk _ _ | .haltReject _ _ | .fault _ =>
    ∃ k, execFuelObs k prog inp = (o, tr)
  | .diverge =>
    (∀ k, (execFuelObs k prog inp).1 = .timeout) ∧
    tr = { events := [], terminated := false, totalCost := zeroCost }
  | .timeout => False

/-- Construct a complete law-carrying `ObservationModel` directly from a single-step
    `stepObs` wrapper whose first projection equals `step` (zero duplicated evaluators). -/
def ofStepObs {State Prog Input Output Cost : Type}
    (obsModelId : String)
    (initState : Prog → Input → State)
    (step : State → Option State)
    (stepObs : State → Option (State × TargetObsEvent Cost))
    (hStep : ∀ s, (stepObs s).map Prod.fst = step s)
    (classify : State → Option (ExecOutcome Output Cost))
    (faultReason : State → String)
    (costOf : State → Cost)
    (zeroCost : Cost)
    (trapEvent : State → TargetObsEvent Cost)
    (hHalt : ∀ s o, classify s = some o → o.isTerminal = true ∧ step s = none) :
    ObservationModel State Prog Input Output Cost (TargetObsTrace Cost)
      (MachineSemantics.ofStep initState step classify faultReason hHalt) :=
  let runObs := fun k prog inp =>
    execFuelObsFrom stepObs classify faultReason costOf trapEvent k (initState prog inp)
  { obsModelId      := obsModelId
    execFuelObs     := runObs
    execObs         := execObsOfFuel runObs zeroCost
    eraseObs        := Prod.fst
    eraseObs_def    := fun _ => rfl
    eraseObs_fuel_eq := fun k prog inp =>
      execFuelObsFrom_fst_eq step stepObs hStep classify faultReason costOf trapEvent k
        (initState prog inp)
    eraseObs_eq_exec := by
      intro prog inp out
      have hFst : ∀ k, (runObs k prog inp).1 =
          MachineSemantics.execFuelFrom step classify faultReason k (initState prog inp) := fun k =>
        execFuelObsFrom_fst_eq step stepObs hStep classify faultReason costOf trapEvent k
          (initState prog inp)
      cases out with
      | timeout =>
        constructor
        · rintro ⟨_, h⟩; exact False.elim h
        · intro h; exact False.elim h
      | diverge =>
        constructor
        · rintro ⟨tr, hdiv, _⟩ k
          change MachineSemantics.execFuelFrom step classify faultReason k (initState prog inp) = .timeout
          rw [← hFst k]
          exact hdiv k
        · intro hdiv
          refine ⟨{ events := [], terminated := false, totalCost := zeroCost }, ?_, rfl⟩
          intro k
          rw [hFst k]
          exact hdiv k
      | haltOk o c =>
        constructor
        · rintro ⟨tr, k, hk⟩
          refine ⟨k, ?_⟩
          change MachineSemantics.execFuelFrom step classify faultReason k (initState prog inp) = .haltOk o c
          rw [← hFst k, hk]
        · rintro ⟨k, hk⟩
          refine ⟨(runObs k prog inp).2, k, ?_⟩
          have hf : (runObs k prog inp).1 = .haltOk o c := (hFst k).trans hk
          cases hpair : runObs k prog inp with
          | mk fst snd =>
            rw [hpair] at hf
            dsimp only at hf ⊢
            rw [hf]
      | haltReject code c =>
        constructor
        · rintro ⟨tr, k, hk⟩
          refine ⟨k, ?_⟩
          change MachineSemantics.execFuelFrom step classify faultReason k (initState prog inp) = .haltReject code c
          rw [← hFst k, hk]
        · rintro ⟨k, hk⟩
          refine ⟨(runObs k prog inp).2, k, ?_⟩
          have hf : (runObs k prog inp).1 = .haltReject code c := (hFst k).trans hk
          cases hpair : runObs k prog inp with
          | mk fst snd =>
            rw [hpair] at hf
            dsimp only at hf ⊢
            rw [hf]
      | fault r =>
        constructor
        · rintro ⟨tr, k, hk⟩
          refine ⟨k, ?_⟩
          change MachineSemantics.execFuelFrom step classify faultReason k (initState prog inp) = .fault r
          rw [← hFst k, hk]
        · rintro ⟨k, hk⟩
          refine ⟨(runObs k prog inp).2, k, ?_⟩
          have hf : (runObs k prog inp).1 = .fault r := (hFst k).trans hk
          cases hpair : runObs k prog inp with
          | mk fst snd =>
            rw [hpair] at hf
            dsimp only at hf ⊢
            rw [hf]
    execObs_deterministic := by
      intro prog inp o1 obs1 o2 obs2 h1 h2
      have hMono : ∀ m n p, runObs m prog inp = p → p.1.isTerminal = true → m ≤ n →
          runObs n prog inp = p := fun m n p hr ht hle =>
        execFuelObsFrom_mono stepObs classify faultReason costOf trapEvent m n
          (initState prog inp) p hr ht hle
      have hPair : ∀ {a b : ExecOutcome Output Cost} {ta tb : TargetObsTrace Cost},
          a.isTerminal = true → b.isTerminal = true →
          (∃ k, runObs k prog inp = (a, ta)) →
          (∃ k, runObs k prog inp = (b, tb)) → a = b ∧ ta = tb := by
        intro a b ta tb ha hb ⟨k1, hk1⟩ ⟨k2, hk2⟩
        have e1 := hMono k1 (max k1 k2) (a, ta) hk1 ha (Nat.le_max_left _ _)
        have e2 := hMono k2 (max k1 k2) (b, tb) hk2 hb (Nat.le_max_right _ _)
        have heq := e1.symm.trans e2
        exact Prod.mk.inj heq
      have hTermDiv : ∀ {a : ExecOutcome Output Cost} {ta : TargetObsTrace Cost},
          a.isTerminal = true →
          (∃ k, runObs k prog inp = (a, ta)) →
          (∀ k, (runObs k prog inp).1 = .timeout) → False := by
        intro a ta ha ⟨k, hk⟩ hdiv
        have hto := hdiv k
        rw [hk] at hto
        dsimp only at hto
        subst hto
        cases ha
      cases o1 <;> cases o2
      all_goals
        first
        | exact False.elim h1
        | exact False.elim h2
        | exact hPair rfl rfl h1 h2
        | exact False.elim (hTermDiv rfl h1 h2.1)
        | exact False.elim (hTermDiv rfl h2 h1.1)
        | exact ⟨rfl, h1.2.trans h2.2.symm⟩ }

end ObservationModel

/-! ============================================================================
    Section 6: Interface 6 — `ResourceModel` (Additive Monotone Costs)
    ============================================================================ -/

/-- Law-carrying resource/cost model interface (`ResourceModel`).
    Tags cost interpretation per target so distinct ISA cost models are never
    conflated as interchangeable wall-clock units. -/
structure ResourceModel (Cost Budget : Type) where
  costModelId      : String
  zero             : Cost
  add              : Cost → Cost → Cost
  le               : Cost → Cost → Prop
  budgetValid      : Budget → Prop
  budgetEval       : Budget → Nat → Cost
  withinBudget     : Budget → Nat → Cost → Prop
  /-- Associativity of cost accumulation. -/
  add_assoc        : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Left identity of zero cost. -/
  zero_add         : ∀ a, add zero a = a
  /-- Right identity of zero cost. -/
  add_zero         : ∀ a, add a zero = a
  /-- Reflexivity of cost partial order. -/
  le_refl          : ∀ a, le a a
  /-- Transitivity of cost partial order. -/
  le_trans         : ∀ a b c, le a b → le b c → le a c
  /-- Monotonicity of cost addition. -/
  cost_monotone    : ∀ a b c d, le a c → le b d → le (add a b) (add c d)
  /-- Non-negativity / non-decreasing accumulation law. -/
  le_add_right     : ∀ a b, le a (add a b)
  /-- Downward closure of budget compliance under `le`. -/
  withinBudget_mono : ∀ b n c1 c2, le c1 c2 → withinBudget b n c2 → withinBudget b n c1

/-! ============================================================================
    Section 7: `TargetMachine` Assembly & Target-Parametric Constitutional Obligations
    ============================================================================ -/

/-- Open, target-supplied contract driver bridging Wrela's target-independent canonical
    contracts (`CanonBehavior` / `CanonDeploy`) to a target's concrete `Input`, `Output`,
    `Budget`, `Prog`, and exogenous tape space `Env`.
    Zero closed architecture enum: any Tier 0B ISA supplies its own `TargetContractDriver`. -/
structure TargetContractDriver (Input Output Budget Prog Env : Type) where
  defaultEnv       : Env
  -- Canonical behavior invocation & projection
  pureSupported    : CanonPure → Prop
  pureCall         : PureInput → Env → Input
  pureOut          : Output → Outcome CanonVal CanonVal
  transSupported   : CanonTransition → Prop
  transCall        : List Word → Nat → Word → Word → Word → Env → Input
  transOut         : List CanonStateField → List CanonEffectCall → Output →
                       Option (CanonEnv × Outcome CanonVal CanonVal × List (String × List CanonVal) × Nat)
  biRelSupported   : CanonBiRel → Prop
  biRelCall        : Word → Word → Env → Input
  biRelOut         : Output → Outcome CanonVal CanonVal
  composeSupported : CanonCompose → CanonChildMap →
                       List (String × CanonStateField) → List (String × CanonTransition × CanonHandler) → Prop
  composeOut       : List (String × CanonStateField) → List CanonEffectCall → Output →
                       Option (CanonEnv × Outcome CanonVal CanonVal × List (String × List CanonVal) × Nat)
  -- Deployment budget projection
  budgetTotalSteps : Budget → Nat → Nat
  acceptsDeploy    : CanonDeploy → Prog → Prop

/-- Complete open, target-parametric `TargetMachine` assembly combining all six
    law-carrying interfaces, layout-ABI compatibility proofs, and contract driver.
    Zero closed architecture switch in `WrelaCore`. -/
structure TargetMachine
    (State Prog Input Output Cost Budget Obs : Type)
    (LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type) where
  targetId      : String
  sem           : MachineSemantics State Prog Input Output Cost
  progEnc       : ProgramEncoding Prog
  layout        : MemoryLayout
  layoutValid   : layout.Valid
  abi           : ExternalABI LogicalIn LogicalOut LogicalState LogicalEff
                    RawIn RawOut RawState RawEff
  abiFitsLayout : abi.maxInBytes ≤ layout.maxFrameBytes ∧
                  abi.maxOutBytes ≤ layout.maxFrameBytes
  obs           : ObservationModel State Prog Input Output Cost Obs sem
  res           : ResourceModel Cost Budget
  driver        : TargetContractDriver Input Output Budget Prog Env

/-- Structural rejection theorem: whenever an `ExternalABI`'s framing ceiling exceeds a
    `MemoryLayout`'s `maxFrameBytes`, the `abiFitsLayout` projection law is unsatisfiable. -/
theorem layoutAbi_incompatible_rejects
    {LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff : Type}
    (layout : MemoryLayout)
    (abi : ExternalABI LogicalIn LogicalOut LogicalState LogicalEff
             RawIn RawOut RawState RawEff)
    (hOver : layout.maxFrameBytes < abi.maxInBytes ∨ layout.maxFrameBytes < abi.maxOutBytes) :
    ¬ (abi.maxInBytes ≤ layout.maxFrameBytes ∧ abi.maxOutBytes ≤ layout.maxFrameBytes) := by
  rintro ⟨hIn, hOut⟩
  rcases hOver with h1 | h2 <;> omega

/-- Single-call target-parametric `birel` execution predicate. -/
def targetBiRelExecutes
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    (prog : Prog) (bound : Budget)
    (dirWord argWord : Word) (env : Env)
    (out : Outcome CanonVal CanonVal) : Prop :=
  ∃ rawOut cost,
    tm.sem.exec prog (tm.driver.biRelCall dirWord argWord env) (.haltOk rawOut cost) ∧
    tm.res.withinBudget bound 1 cost ∧
    out = tm.driver.biRelOut rawOut

/-- Target-parametric canonical correctness obligation for a decoded `prog`. -/
def TotalCorrectCanonAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    (beh : CanonBehavior) (childMap : CanonChildMap) (prog : Prog) (bound : Budget) : Prop :=
  match beh with
  | .pure p =>
    tm.driver.pureSupported p ∧
    ∀ (inp : PureInput) (argVals : List CanonVal) (env : Env),
      pureInputToArgs p.params inp.arrays inp.scalars = some argVals →
      (toTransitionContract (.pure p)).dom [] (p.name, argVals) →
      (inp.arrays.map List.length).sum ≤ tm.layout.maxArrayLen →
      ∃ rawOut cost,
        tm.sem.exec prog (tm.driver.pureCall inp env) (.haltOk rawOut cost) ∧
        tm.res.withinBudget bound (pureInputSize inp.arrays) cost ∧
        (toTransitionContract (.pure p)).step [] (p.name, argVals) [] (tm.driver.pureOut rawOut) []
  | .transition t =>
    t.handlers.length > 0 ∧
    t.states.length ≤ tm.layout.maxArrayLen ∧
    tm.driver.transSupported t ∧
    ∀ (st : List Word) (hIdx : Nat) (hh : hIdx < t.handlers.length)
      (a0 a1 a2 : Word) (env : Env),
      let h := t.handlers[hIdx]'hh
      let sEnv := wordsToStateEnv t.states st
      let args := ([a0, a1, a2].take h.params.length).map wordToCanonVal
      st.length = t.states.length →
      (toTransitionContract (.transition t)).inv sEnv →
      (toTransitionContract (.transition t)).dom sEnv (h.name, args) →
      ∃ rawOut cost sEnv' out effs effCnt,
        tm.sem.exec prog (tm.driver.transCall st hIdx a0 a1 a2 env) (.haltOk rawOut cost) ∧
        tm.res.withinBudget bound t.states.length cost ∧
        effCnt ≤ CANON_MAX_EFFECTS_PER_STEP ∧
        tm.driver.transOut t.states h.emits rawOut = some (sEnv', out, effs, effCnt) ∧
        (toTransitionContract (.transition t)).inv sEnv' ∧
        (toTransitionContract (.transition t)).step sEnv (h.name, args) sEnv' out effs
  | .birel b =>
    tm.driver.biRelSupported b ∧
    (∀ (dirWord argWord : Word) (env : Env),
      dirWord = 0#64 ∨ dirWord = 1#64 →
      let dirName := if dirWord == 0#64 then "fwd" else "inv"
      ∃ out,
        targetBiRelExecutes tm prog bound dirWord argWord env out ∧
        (toTransitionContract (.birel b)).step [] (dirName, [wordToCanonVal argWord]) [] out []) ∧
    (∀ (aWord bWord : Word) (e1 e2 : Env),
      evalProp [] [(b.aName, wordToCanonVal aWord)] [] b.domFwd →
      evalProp [] [(b.aName, wordToCanonVal aWord)] [] b.canonA →
      targetBiRelExecutes tm prog bound 0#64 aWord e1 (.ok (wordToCanonVal bWord)) →
      targetBiRelExecutes tm prog bound 1#64 bWord e2 (.ok (wordToCanonVal aWord))) ∧
    (∀ (bWord aWord : Word) (e1 e2 : Env),
      evalProp [] [(b.bName, wordToCanonVal bWord)] [] b.domInv →
      evalProp [] [(b.bName, wordToCanonVal bWord)] [] b.canonB →
      targetBiRelExecutes tm prog bound 1#64 bWord e1 (.ok (wordToCanonVal aWord)) →
      targetBiRelExecutes tm prog bound 0#64 aWord e2 (.ok (wordToCanonVal bWord)))
  | .compose c =>
    composeWellFormed c childMap ∧
    ∃ allFields allCmds visDecls,
      composeAllStateFields c childMap = some allFields ∧
      composeAllCommands c childMap = some allCmds ∧
      composeVisibleEffects c childMap = some visDecls ∧
      allFields.length ≤ tm.layout.maxArrayLen ∧
      allCmds.length > 0 ∧
      tm.driver.composeSupported c childMap allFields allCmds ∧
      ∀ (st : List Word) (cmdIdx : Nat) (hcmd : cmdIdx < allCmds.length)
        (a0 a1 a2 : Word) (env : Env),
        let entry := allCmds[cmdIdx]'hcmd
        let aliasName := entry.1
        let h := entry.2.2
        let sEnv := composeWordsToEnv allFields st
        let args := ([a0, a1, a2].take h.params.length).map wordToCanonVal
        st.length = allFields.length →
        (toTransitionContract (.compose c) childMap).inv sEnv →
        (toTransitionContract (.compose c) childMap).dom sEnv (aliasName ++ "." ++ h.name, args) →
        ∃ rawOut cost sEnv' out effs effCnt,
          tm.sem.exec prog (tm.driver.transCall st cmdIdx a0 a1 a2 env) (.haltOk rawOut cost) ∧
          tm.res.withinBudget bound allFields.length cost ∧
          effCnt ≤ CANON_MAX_EFFECTS_PER_STEP ∧
          tm.driver.composeOut allFields visDecls rawOut = some (sEnv', out, effs, effCnt) ∧
          (toTransitionContract (.compose c) childMap).inv sEnv' ∧
          (toTransitionContract (.compose c) childMap).step sEnv (aliasName ++ "." ++ h.name, args) sEnv' out effs

/-- Unified target-parametric constitutional correctness obligation (`TotalCorrectAtTarget`):
    verifies raw-byte decoding via `ProgramEncoding.decode`, `ResourceModel.budgetValid`,
    layout capacity bounds, termination, exact observable reply/state/effects, and
    `ResourceModel.withinBudget` across ALL valid inputs and exogenous entropy tapes. -/
def TotalCorrectAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    (beh : CanonBehavior) (rawBytes : List UInt8) (bound : Budget)
    (childMap : CanonChildMap := []) : Prop :=
  ∃ prog,
    tm.progEnc.decode rawBytes = some prog ∧
    tm.res.budgetValid bound ∧
    TotalCorrectCanonAtTarget tm beh childMap prog bound

/-- Direct target-parametric correctness obligation for an arbitrary relational
    `TransitionContract S I O E Eff` under an explicit input/output/size codec projection. -/
def TotalCorrectContractAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env
     S I O E Eff : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    (c : TransitionContract S I O E Eff)
    (toTargetIn : S → I → Env → Input)
    (fromTargetOut : Output → Option (S × Outcome O E × List Eff))
    (sizeOf : S → I → Nat)
    (rawBytes : List UInt8) (bound : Budget) : Prop :=
  ∃ prog,
    tm.progEnc.decode rawBytes = some prog ∧
    tm.res.budgetValid bound ∧
    ∀ (s : S) (i : I) (env : Env),
      c.inv s → c.dom s i →
      ∃ rawOut cost s' out effs,
        tm.sem.exec prog (toTargetIn s i env) (.haltOk rawOut cost) ∧
        tm.res.withinBudget bound (sizeOf s i) cost ∧
        fromTargetOut rawOut = some (s', out, effs) ∧
        c.inv s' ∧
        c.step s i s' out effs

/-- Target-parametric deployment budget compliance obligation (`WithinBudgetAtTarget`).
    Binds raw program decoding, checker version, step budget, layout RAM ceiling,
    target-specific deployment checks, effect caps, and range-quantified total steps. -/
def WithinBudgetAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    (beh : CanonBehavior) (dep : CanonDeploy) (rawBytes : List UInt8)
    (bound : Budget) (minN maxN : Nat) (childMap : CanonChildMap := []) : Prop :=
  ∃ prog,
    tm.progEnc.decode rawBytes = some prog ∧
    dep.checkerVersion = CANON_CHECKER_VERSION ∧
    1 ≤ dep.stepBudget.linDen ∧
    tm.res.budgetValid bound ∧
    tm.driver.acceptsDeploy dep prog ∧
    4096 ≤ dep.maxMemBytes ∧
    dep.maxMemBytes ≤ tm.layout.ram.len ∧
    dep.maxEffects ≤ CANON_MAX_EFFECTS_PER_STEP ∧
    behaviorFitsMaxEffects beh dep.maxEffects childMap ∧
    (∀ n, minN ≤ n → n ≤ maxN →
      tm.driver.budgetTotalSteps bound n ≤ dep.stepBudget.toAxisBound.eval n)

/-- Target-parametric non-vacuity obligation (`NonVacuousAtTarget`). -/
def NonVacuousAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    (beh : CanonBehavior) (childMap : CanonChildMap := []) : Prop :=
  tm.layout.Valid ∧ WrelaCore.Core.Canonical.NonVacuous beh childMap

/-- Non-vacuity is strictly target-independent across any two valid `TargetMachine`s. -/
theorem nonVacuousAtTarget_target_independent
    {S1 P1 I1 O1 C1 B1 Ob1 LI1 LO1 LS1 LE1 RI1 RO1 RS1 RE1 E1 : Type}
    {S2 P2 I2 O2 C2 B2 Ob2 LI2 LO2 LS2 LE2 RI2 RO2 RS2 RE2 E2 : Type}
    (tm1 : TargetMachine S1 P1 I1 O1 C1 B1 Ob1 LI1 LO1 LS1 LE1 RI1 RO1 RS1 RE1 E1)
    (tm2 : TargetMachine S2 P2 I2 O2 C2 B2 Ob2 LI2 LO2 LS2 LE2 RI2 RO2 RS2 RE2 E2)
    (beh : CanonBehavior) (childMap : CanonChildMap := []) :
    NonVacuousAtTarget tm1 beh childMap ↔ NonVacuousAtTarget tm2 beh childMap :=
  ⟨fun h => ⟨tm2.layoutValid, h.2⟩, fun h => ⟨tm1.layoutValid, h.2⟩⟩

/-- Target-parametric termination-sensitive paired-run declassifying noninterference
    directly under `tm.obs : ObservationModel` (`HyperSafeAtTarget`), generalized over
    ALL five `ExecOutcome` variants (`.haltOk`, `.haltReject`, `.fault`, `.timeout`, `.diverge`):
      1. Valid raw program decoding via `tm.progEnc.decode`.
      2. Unbounded outcome & observation equivalence across ALL outcomes (`haltOk`,
         `haltReject`, `fault`, `diverge`): whenever `in1` achieves `(o1, obs1)`, `in2`
         achieves `(o2, obs2)` with identical public projection `o1.mapOutput pubOutOf = o2.mapOutput pubOutOf`
         and identical `ObservationModel` trace `obs1 = obs2`, and any two observed runs agree.
      3. Fuel-bounded outcome & observation equivalence at every fuel bound `k : Nat`
         (explicitly covering `.timeout` timing/prefix channels alongside finite halts/faults). -/
def HyperSafeAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env)
    {PubOut Decl : Type}
    (rawBytes : List UInt8)
    (domain : Input → Prop)
    (publicEq : Input → Input → Prop)
    (declassify : Input → Decl)
    (pubOutOf : Output → PubOut) : Prop :=
  ∃ prog,
    tm.progEnc.decode rawBytes = some prog ∧
    (∀ in1 in2 o1 obs1,
      domain in1 → domain in2 →
      publicEq in1 in2 →
      declassify in1 = declassify in2 →
      tm.obs.execObs prog in1 o1 obs1 →
      ∃ o2 obs2,
        tm.obs.execObs prog in2 o2 obs2 ∧
        o1.mapOutput pubOutOf = o2.mapOutput pubOutOf ∧
        obs1 = obs2) ∧
    (∀ in1 in2 o1 obs1 o2 obs2,
      domain in1 → domain in2 →
      publicEq in1 in2 →
      declassify in1 = declassify in2 →
      tm.obs.execObs prog in1 o1 obs1 →
      tm.obs.execObs prog in2 o2 obs2 →
      o1.mapOutput pubOutOf = o2.mapOutput pubOutOf ∧
      obs1 = obs2) ∧
    (∀ k in1 in2,
      domain in1 → domain in2 →
      publicEq in1 in2 →
      declassify in1 = declassify in2 →
      let r1 := tm.obs.execFuelObs k prog in1
      let r2 := tm.obs.execFuelObs k prog in2
      r1.1.mapOutput pubOutOf = r2.1.mapOutput pubOutOf ∧
      r1.2 = r2.2)

/-- Bridge theorem: by `ObservationModel.eraseObs_eq_exec` and `eraseObs_fuel_eq`, any
    `HyperSafeAtTarget` binary also satisfies full outcome equivalence across ALL five
    `ExecOutcome` variants (`.haltOk`, `.haltReject`, `.fault`, `.timeout`, `.diverge`)
    under ordinary `tm.sem.exec` and `tm.sem.execFuel`. -/
theorem hyperSafeAtTarget_implies_exec_eq
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env
     PubOut Decl : Type}
    {tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Env}
    {rawBytes : List UInt8}
    {domain : Input → Prop} {publicEq : Input → Input → Prop}
    {declassify : Input → Decl} {pubOutOf : Output → PubOut}
    (hs : HyperSafeAtTarget tm rawBytes domain publicEq declassify pubOutOf) :
    ∃ prog,
      tm.progEnc.decode rawBytes = some prog ∧
      (∀ in1 in2 o1,
        domain in1 → domain in2 →
        publicEq in1 in2 →
        declassify in1 = declassify in2 →
        tm.sem.exec prog in1 o1 →
        ∃ o2,
          tm.sem.exec prog in2 o2 ∧
          o1.mapOutput pubOutOf = o2.mapOutput pubOutOf) ∧
      (∀ in1 in2 o1 o2,
        domain in1 → domain in2 →
        publicEq in1 in2 →
        declassify in1 = declassify in2 →
        tm.sem.exec prog in1 o1 →
        tm.sem.exec prog in2 o2 →
        o1.mapOutput pubOutOf = o2.mapOutput pubOutOf) ∧
      (∀ k in1 in2,
        domain in1 → domain in2 →
        publicEq in1 in2 →
        declassify in1 = declassify in2 →
        (tm.sem.execFuel k prog in1).mapOutput pubOutOf =
          (tm.sem.execFuel k prog in2).mapOutput pubOutOf) := by
  obtain ⟨prog, hdec, hexists, heq, hfuel⟩ := hs
  refine ⟨prog, hdec, ?_, ?_, ?_⟩
  · intro in1 in2 o1 hd1 hd2 hpub hdecl hex1
    obtain ⟨obs1, hobs1⟩ := (tm.obs.eraseObs_eq_exec prog in1 o1).mpr hex1
    obtain ⟨o2, obs2, hobs2, hmap, _⟩ := hexists in1 in2 o1 obs1 hd1 hd2 hpub hdecl hobs1
    exact ⟨o2, (tm.obs.eraseObs_eq_exec prog in2 o2).mp ⟨obs2, hobs2⟩, hmap⟩
  · intro in1 in2 o1 o2 hd1 hd2 hpub hdecl hex1 hex2
    obtain ⟨obs1, hobs1⟩ := (tm.obs.eraseObs_eq_exec prog in1 o1).mpr hex1
    obtain ⟨obs2, hobs2⟩ := (tm.obs.eraseObs_eq_exec prog in2 o2).mpr hex2
    exact (heq in1 in2 o1 obs1 o2 obs2 hd1 hd2 hpub hdecl hobs1 hobs2).1
  · intro k in1 in2 hd1 hd2 hpub hdecl
    have hf1 : (tm.obs.execFuelObs k prog in1).1 = tm.sem.execFuel k prog in1 := by
      rw [← tm.obs.eraseObs_def, tm.obs.eraseObs_fuel_eq]
    have hf2 : (tm.obs.execFuelObs k prog in2).1 = tm.sem.execFuel k prog in2 := by
      rw [← tm.obs.eraseObs_def, tm.obs.eraseObs_fuel_eq]
    rw [← hf1, ← hf2]
    exact (hfuel k in1 in2 hd1 hd2 hpub hdecl).1

/-! ============================================================================
    Section 8: Canonical Little-Endian Byte Codecs (Proved Round-Trip & Trailing Rejection)
    ============================================================================ -/

def encodeU32LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / 256) % 256),
    UInt8.ofNat ((v / 65536) % 256),
    UInt8.ofNat ((v / 16777216) % 256) ]

def decodeU32LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216, rest)
  | _ => none

def encodeU64LE (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256),
    UInt8.ofNat ((v / (2 ^ 8)) % 256),
    UInt8.ofNat ((v / (2 ^ 16)) % 256),
    UInt8.ofNat ((v / (2 ^ 24)) % 256),
    UInt8.ofNat ((v / (2 ^ 32)) % 256),
    UInt8.ofNat ((v / (2 ^ 40)) % 256),
    UInt8.ofNat ((v / (2 ^ 48)) % 256),
    UInt8.ofNat ((v / (2 ^ 56)) % 256) ]

def decodeU64LE : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    some (b0.toNat +
          b1.toNat * (2 ^ 8) +
          b2.toNat * (2 ^ 16) +
          b3.toNat * (2 ^ 24) +
          b4.toNat * (2 ^ 32) +
          b5.toNat * (2 ^ 40) +
          b6.toNat * (2 ^ 48) +
          b7.toNat * (2 ^ 56), rest)
  | _ => none

private theorem uint8_toNat_ofNat_mod256 (k : Nat) : (UInt8.ofNat (k % 256)).toNat = k % 256 := by
  have hlt : k % 256 < 256 := Nat.mod_lt k (by decide)
  change (k % 256) % 256 = k % 256
  exact Nat.mod_eq_of_lt hlt

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    change UInt8.ofBitVec (BitVec.ofNat 8 bv.toNat) = UInt8.ofBitVec bv
    simp

private theorem base256_fold_step (v p : Nat) :
    ((v / p) % 256) * p + (v / (p * 256)) * (p * 256) = (v / p) * p := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm p 256, ← Nat.mul_assoc, ← Nat.add_mul,
      Nat.mul_comm ((v / p) / 256) 256, Nat.add_comm, Nat.div_add_mod]

theorem decodeU32LE_encodeU32LE (v : Nat) (hv : v < 2 ^ 32) (rest : List UInt8) :
    decodeU32LE (encodeU32LE v ++ rest) = some (v, rest) := by
  simp only [encodeU32LE, List.cons_append, List.nil_append, decodeU32LE, uint8_toNat_ofNat_mod256]
  congr 1; congr 1
  have h3 : (v / 16777216) % 256 = v / 16777216 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega))
  rw [h3]
  omega

theorem encodeU32LE_decodeU32LE {bs rest : List UInt8} {v : Nat}
    (h : decodeU32LE bs = some (v, rest)) :
    encodeU32LE v ++ rest = bs ∧ v < 2 ^ 32 := by
  cases bs with
  | nil => cases h
  | cons b0 r0 =>
    cases r0 with
    | nil => cases h
    | cons b1 r1 =>
      cases r1 with
      | nil => cases h
      | cons b2 r2 =>
        cases r2 with
        | nil => cases h
        | cons b3 r3 =>
          simp only [decodeU32LE, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
          have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
          refine ⟨?_, by omega⟩
          simp only [encodeU32LE, List.cons_append, List.nil_append, List.cons.injEq]
          refine ⟨?_, ?_, ?_, ?_, trivial⟩
          · rw [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) % 256 =
                b0.toNat by omega]
            exact uint8_ofNat_toNat b0
          · rw [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 256 % 256 =
                b1.toNat by omega]
            exact uint8_ofNat_toNat b1
          · rw [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 65536 % 256 =
                b2.toNat by omega]
            exact uint8_ofNat_toNat b2
          · rw [show (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) / 16777216 % 256 =
                b3.toNat by omega]
            exact uint8_ofNat_toNat b3

theorem decodeU64LE_encodeU64LE (v : Nat) (hv : v < 2 ^ 64) (rest : List UInt8) :
    decodeU64LE (encodeU64LE v ++ rest) = some (v, rest) := by
  simp only [encodeU64LE, List.cons_append, List.nil_append, decodeU64LE, uint8_toNat_ofNat_mod256]
  congr 1; congr 1
  have h7 : (v / 2 ^ 56) % 256 = v / 2 ^ 56 :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact hv))
  rw [h7]
  have f6 := base256_fold_step v (2 ^ 48)
  have f5 := base256_fold_step v (2 ^ 40)
  have f4 := base256_fold_step v (2 ^ 32)
  have f3 := base256_fold_step v (2 ^ 24)
  have f2 := base256_fold_step v (2 ^ 16)
  have f1 := base256_fold_step v (2 ^ 8)
  have f0 : v % 256 + (v / 256) * 256 = v := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  simp only [Nat.add_assoc]
  rw [show (2 ^ 56 : Nat) = 2 ^ 48 * 256 from rfl, f6]
  rw [show (2 ^ 48 : Nat) = 2 ^ 40 * 256 from rfl, f5]
  rw [show (2 ^ 40 : Nat) = 2 ^ 32 * 256 from rfl, f4]
  rw [show (2 ^ 32 : Nat) = 2 ^ 24 * 256 from rfl, f3]
  rw [show (2 ^ 24 : Nat) = 2 ^ 16 * 256 from rfl, f2]
  rw [show (2 ^ 16 : Nat) = 2 ^ 8 * 256 from rfl, f1]
  exact f0

/-- Encode a list of 32-bit `InstWord`s as contiguous little-endian bytes. -/
def encodeInstWordsLE : List InstWord → List UInt8
  | [] => []
  | w :: ws => encodeU32LE w.toNat ++ encodeInstWordsLE ws

/-- Decode exactly `n` little-endian 32-bit `InstWord`s, returning the remaining bytes. -/
def decodeInstWordsLE : Nat → List UInt8 → Option (List InstWord × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (v, rest1) ← decodeU32LE bs
    let (ws, rest2) ← decodeInstWordsLE n rest1
    some (BitVec.ofNat 32 v :: ws, rest2)

theorem decodeInstWordsLE_encodeInstWordsLE (ws : List InstWord) (rest : List UInt8) :
    decodeInstWordsLE ws.length (encodeInstWordsLE ws ++ rest) = some (ws, rest) := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.length_cons, encodeInstWordsLE, List.append_assoc, decodeInstWordsLE]
    rw [decodeU32LE_encodeU32LE w.toNat w.isLt]
    dsimp only [bind, Option.bind]
    rw [ih]
    dsimp only
    rw [BitVec.ofNat_toNat]
    rfl

theorem encodeInstWordsLE_decodeInstWordsLE :
    ∀ (n : Nat) (bs rest : List UInt8) (ws : List InstWord),
      decodeInstWordsLE n bs = some (ws, rest) →
      ws.length = n ∧ encodeInstWordsLE ws ++ rest = bs
  | 0, bs, rest, ws, h => by
    simp only [decodeInstWordsLE, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | n + 1, bs, rest, ws, h => by
    simp only [decodeInstWordsLE, bind, Option.bind] at h
    cases h1 : decodeU32LE bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨v, r1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : decodeInstWordsLE n r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨tl, r2⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hvEq, hvLt⟩ := encodeU32LE_decodeU32LE h1
        obtain ⟨htlLen, htlEq⟩ := encodeInstWordsLE_decodeInstWordsLE n r1 r2 tl h2
        refine ⟨by simp [htlLen], ?_⟩
        simp only [encodeInstWordsLE, List.append_assoc]
        have htoNat : (BitVec.ofNat 32 v).toNat = v := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvLt]
        rw [htoNat, htlEq, hvEq]

/-- Encode a list of 64-bit `Word`s as contiguous little-endian bytes. -/
def encodeWords64LE : List Word → List UInt8
  | [] => []
  | w :: ws => encodeU64LE w.toNat ++ encodeWords64LE ws

/-- Decode exactly `n` little-endian 64-bit `Word`s, returning the remaining bytes. -/
def decodeWords64LE : Nat → List UInt8 → Option (List Word × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let (v, rest1) ← decodeU64LE bs
    let (ws, rest2) ← decodeWords64LE n rest1
    some (BitVec.ofNat 64 v :: ws, rest2)

theorem decodeWords64LE_encodeWords64LE (ws : List Word) (rest : List UInt8) :
    decodeWords64LE ws.length (encodeWords64LE ws ++ rest) = some (ws, rest) := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.length_cons, encodeWords64LE, List.append_assoc, decodeWords64LE]
    rw [decodeU64LE_encodeU64LE w.toNat w.isLt]
    dsimp only [bind, Option.bind]
    rw [ih]
    dsimp only
    rw [BitVec.ofNat_toNat]
    rfl

theorem decodeWords64LE_length :
    ∀ (n : Nat) (bs rest : List UInt8) (ws : List Word),
      decodeWords64LE n bs = some (ws, rest) → ws.length = n
  | 0, _, _, ws, h => by
    simp only [decodeWords64LE, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    rfl
  | n + 1, bs, rest, ws, h => by
    simp only [decodeWords64LE, bind, Option.bind] at h
    cases h1 : decodeU64LE bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨v, r1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : decodeWords64LE n r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨tl, r2⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        simp [decodeWords64LE_length n r1 r2 tl h2]

theorem decodeWords64LE_append_extra :
    ∀ (n : Nat) (bs extra : List UInt8) (ws : List Word),
      decodeWords64LE n bs = some (ws, []) →
      decodeWords64LE n (bs ++ extra) = some (ws, extra)
  | 0, bs, extra, ws, h => by
    simp only [decodeWords64LE, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | n + 1, bs, extra, ws, h => by
    cases bs with
    | nil => cases h
    | cons b0 r0 =>
      cases r0 with
      | nil => cases h
      | cons b1 r1 =>
        cases r1 with
        | nil => cases h
        | cons b2 r2 =>
          cases r2 with
          | nil => cases h
          | cons b3 r3 =>
            cases r3 with
            | nil => cases h
            | cons b4 r4 =>
              cases r4 with
              | nil => cases h
              | cons b5 r5 =>
                cases r5 with
                | nil => cases h
                | cons b6 r6 =>
                  cases r6 with
                  | nil => cases h
                  | cons b7 r7 =>
                    simp only [decodeWords64LE, decodeU64LE, bind, Option.bind] at h ⊢
                    cases htl : decodeWords64LE n r7 with
                    | none => rw [htl] at h; cases h
                    | some p =>
                      rcases p with ⟨tl, rem⟩
                      rw [htl] at h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      simp only [List.cons_append]
                      rw [decodeWords64LE_append_extra n r7 extra tl htl]

/-! ============================================================================
    Section 9: Concrete RV64 Instantiation of ALL 6 Law-Carrying Interfaces
    ============================================================================ -/

/-- Validated extensible RV64 profile configuration bundling a `ValidMemoryLayout`
    with exact `haltAddr`, `spInit`, and proved non-overlap/alignment/capacity invariants. -/
structure Rv64FrameConfig where
  targetId         : String
  profileId        : String
  layout           : MemoryLayout
  layoutValid      : layout.Valid
  haltAddr         : Word
  spInit           : Word
  codeBase_lt_halt : layout.code.base + layout.maxCodeBytes ≤ haltAddr.toNat
  codeBase_aligned : layout.code.base % 4 = 0
  maxCode_div4     : layout.maxCodeBytes % 4 = 0
  maxCode_lt_u32   : layout.maxCodeBytes / 4 < 2 ^ 32
  ramEnd_le_u64    : layout.ram.endAddr < 2 ^ 64
  maxFrame_pos     : 0 < layout.maxFrameBytes
  maxFrame_lt_u32  : layout.maxFrameBytes < 2 ^ 32
  maxArray_lt_u32  : layout.maxArrayLen < 2 ^ 32

namespace Rv64FrameConfig

def maxCodeWords (cfg : Rv64FrameConfig) : Nat := cfg.layout.maxCodeBytes / 4

def toRelocatableFrame (cfg : Rv64FrameConfig) : RelocatableFrame :=
  cfg.layout.toRelocatableFrame cfg.haltAddr cfg.spInit

def ramEndWord (cfg : Rv64FrameConfig) : Word :=
  BitVec.ofNat 64 cfg.layout.ram.endAddr

end Rv64FrameConfig

/-- Standard extensible RV64 profile (`rv64im_standard_16m`: 256 KiB code, 16 MiB RAM). -/
def rv64Standard16mConfig : Rv64FrameConfig where
  targetId         := "rv64im_standard_16m"
  profileId        := "wrela.prog.rv64im_standard_16m"
  layout           := rv64Standard16mLayout
  layoutValid      := rv64Standard16mLayout_valid
  haltAddr         := 0x80040000#64
  spInit           := 0x40fffff0#64
  codeBase_lt_halt := by decide
  codeBase_aligned := by decide
  maxCode_div4     := by decide
  maxCode_lt_u32   := by decide
  ramEnd_le_u64    := by decide
  maxFrame_pos     := by decide
  maxFrame_lt_u32  := by decide
  maxArray_lt_u32  := by decide

/-- Bulk extensible RV64 profile (`rv64im_bulk_64m`: 1 MiB code, 64 MiB RAM). -/
def rv64Bulk64mConfig : Rv64FrameConfig where
  targetId         := "rv64im_bulk_64m"
  profileId        := "wrela.prog.rv64im_bulk_64m"
  layout           := rv64Bulk64mLayout
  layoutValid      := rv64Bulk64mLayout_valid
  haltAddr         := 0x80100000#64
  spInit           := 0x43fffff0#64
  codeBase_lt_halt := by decide
  codeBase_aligned := by decide
  maxCode_div4     := by decide
  maxCode_lt_u32   := by decide
  ramEnd_le_u64    := by decide
  maxFrame_pos     := by decide
  maxFrame_lt_u32  := by decide
  maxArray_lt_u32  := by decide

/-- Extensible `RelocatableFrame` projections for standard 16 MiB and bulk 64 MiB RV64 profiles. -/
def rv64Standard16mFrame : RelocatableFrame := rv64Standard16mConfig.toRelocatableFrame
def rv64Bulk64mFrame : RelocatableFrame := rv64Bulk64mConfig.toRelocatableFrame

/-! ### 9.1 RV64 `MachineSemantics` Instance -/

/-- Unified RV64 invocation frame covering pure, stateful machine, and composite calls. -/
inductive Rv64CallFrame where
  | pureCall    (inp : PureInput)
  | machineCall (st : List Word) (cmd a0 a1 a2 : Word)
  deriving DecidableEq, BEq, Repr

/-- RV64 exogenous hardware inputs (Zkr entropy tape and OPST tape). -/
structure Rv64Exogenous where
  entropyTape  : Nat → Word     := fun _ => 0#64
  seedOpstTape : Nat → SeedOpst := fun _ => .es16

/-- Deterministic RV64 execution input pairing an invocation frame with fixed exogenous tapes. -/
structure Rv64Input where
  call : Rv64CallFrame
  exo  : Rv64Exogenous

/-- Architectural output snapshot captured at `haltAddr`. -/
structure Rv64Output where
  regX10 : Word
  regX11 : Word
  regX12 : Word
  mem    : Word → BitVec 8

def extractRv64Output (s : MachineState) : Rv64Output where
  regX10 := s.getReg .x10
  regX11 := s.getReg .x11
  regX12 := s.getReg .x12
  mem    := s.mem

/-- Initial RV64 `MachineState` for any `Rv64FrameConfig` and `Rv64Input`.
    Definitionally equal to `initPureStateAtFrame cfg.toRelocatableFrame` /
    `initMachineStateAtFrame cfg.toRelocatableFrame` with exact `ramEnd = cfg.ramEndWord`. -/
def rv64InitState (cfg : Rv64FrameConfig) (words : List InstWord) (inp : Rv64Input) : MachineState :=
  let frame := cfg.toRelocatableFrame
  match inp.call with
  | .pureCall pInp =>
    initPureStateAtFrame frame words pInp inp.exo.entropyTape inp.exo.seedOpstTape
  | .machineCall st cmd a0 a1 a2 =>
    initMachineStateAtFrame frame words st cmd a0 a1 a2 inp.exo.entropyTape inp.exo.seedOpstTape

def rv64Classify (cfg : Rv64FrameConfig) (s : MachineState) :
    Option (ExecOutcome Rv64Output CostVec) :=
  if s.pc == cfg.haltAddr then
    some (.haltOk (extractRv64Output s) s.cost)
  else
    none

def rv64Step (cfg : Rv64FrameConfig) (s : MachineState) : Option MachineState :=
  if s.pc == cfg.haltAddr then none else WrelaCore.Isa.Rv64.step s

theorem rv64HaltStable (cfg : Rv64FrameConfig) (s : MachineState)
    (o : ExecOutcome Rv64Output CostVec)
    (hcl : rv64Classify cfg s = some o) :
    o.isTerminal = true ∧ rv64Step cfg s = none := by
  unfold rv64Classify at hcl
  cases hpc : (s.pc == cfg.haltAddr) with
  | false => simp [hpc] at hcl
  | true =>
    simp only [hpc, ↓reduceIte, Option.some.injEq] at hcl
    subst hcl
    exact ⟨rfl, by simp [rv64Step, hpc]⟩

/-- Concrete law-carrying RV64 `MachineSemantics` instance for any `Rv64FrameConfig`. -/
def rv64MachineSemantics (cfg : Rv64FrameConfig) :
    MachineSemantics MachineState (List InstWord) Rv64Input Rv64Output CostVec :=
  MachineSemantics.ofStep
    (rv64InitState cfg)
    (rv64Step cfg)
    (rv64Classify cfg)
    (fun _ => "rv64_trap")
    (rv64HaltStable cfg)

/-! ### Key Bridge Lemmas Relating `rv64MachineSemantics.exec` ↔ `Rv64.stepN` -/

theorem rv64_step_preserves_code {s s' : MachineState}
    (h : WrelaCore.Isa.Rv64.step s = some s') : s'.code = s.code := by
  unfold WrelaCore.Isa.Rv64.step at h
  cases hf : s.code s.pc with
  | none => simp [hf] at h
  | some w =>
    simp only [hf] at h
    cases hd : decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s0 =>
        simp only [he, Option.some.injEq] at h
        subst h
        simpa using execInstr_code he
    | none =>
      simp only [hd] at h
      cases hde : decodeExt w with
      | none => simp [hde] at h
      | some ext =>
        simp only [hde] at h
        cases he : execExt s ext with
        | none => simp [he] at h
        | some s0 =>
          simp only [he, Option.some.injEq] at h
          subst h
          simpa using execExt_code he

theorem loadWords_haltAddr_none (cfg : Rv64FrameConfig) (words : List InstWord)
    (hlen : words.length ≤ cfg.maxCodeWords) :
    loadWords cfg.toRelocatableFrame.codeBase words cfg.haltAddr = none := by
  unfold loadWords
  dsimp only [Rv64FrameConfig.toRelocatableFrame, MemoryLayout.toRelocatableFrame]
  have hcodeToNat : (BitVec.ofNat 64 cfg.layout.code.base).toNat = cfg.layout.code.base := by
    rw [BitVec.toNat_ofNat]
    have hlt : cfg.layout.code.base < 2 ^ 64 := by
      have h1 := cfg.codeBase_lt_halt
      have h2 := cfg.haltAddr.isLt
      omega
    exact Nat.mod_eq_of_lt hlt
  have hle : (BitVec.ofNat 64 cfg.layout.code.base).toNat ≤ cfg.haltAddr.toNat := by
    rw [hcodeToNat]
    have := cfg.codeBase_lt_halt
    omega
  have hsub : (cfg.haltAddr - BitVec.ofNat 64 cfg.layout.code.base).toNat =
      cfg.haltAddr.toNat - cfg.layout.code.base := by
    rw [BitVec.toNat_sub_of_le hle, hcodeToNat]
  rw [hsub]
  split
  · rename_i hmod
    have hge : words.length ≤ (cfg.haltAddr.toNat - cfg.layout.code.base) / 4 := by
      have h1 := cfg.codeBase_lt_halt
      have h2 := cfg.maxCode_div4
      unfold Rv64FrameConfig.maxCodeWords at hlen
      omega
    exact List.getElem?_eq_none hge
  · rfl

private theorem rv64Step_eq_step_of_halt_none (cfg : Rv64FrameConfig) {s : MachineState}
    (hnone : s.code cfg.haltAddr = none) :
    rv64Step cfg s = WrelaCore.Isa.Rv64.step s := by
  unfold rv64Step
  cases hpc : (s.pc == cfg.haltAddr) with
  | false => rfl
  | true =>
    have heq : s.pc = cfg.haltAddr := beq_iff_eq.mp hpc
    simp only [↓reduceIte]
    unfold WrelaCore.Isa.Rv64.step
    rw [heq, hnone]

private theorem rv64ExecFuelFrom_haltOk_iff_stepN (cfg : Rv64FrameConfig)
    (out : Rv64Output) (cost : CostVec) :
    ∀ (s : MachineState), s.code cfg.haltAddr = none →
      ((∃ k, MachineSemantics.execFuelFrom (rv64Step cfg) (rv64Classify cfg)
               (fun _ => "rv64_trap") k s = .haltOk out cost) ↔
       (∃ steps s', WrelaCore.Isa.Rv64.stepN steps s = some s' ∧
         s'.pc = cfg.haltAddr ∧ extractRv64Output s' = out ∧ s'.cost = cost)) := by
  intro s hnone
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing s with
    | zero =>
      unfold MachineSemantics.execFuelFrom rv64Classify at hk
      cases hpc : (s.pc == cfg.haltAddr) with
      | false => simp [hpc] at hk
      | true =>
        simp only [hpc, ↓reduceIte, ExecOutcome.haltOk.injEq] at hk
        exact ⟨0, s, rfl, beq_iff_eq.mp hpc, hk.1, hk.2⟩
    | succ k ih =>
      unfold MachineSemantics.execFuelFrom rv64Classify at hk
      cases hpc : (s.pc == cfg.haltAddr) with
      | true =>
        simp only [hpc, ↓reduceIte, ExecOutcome.haltOk.injEq] at hk
        exact ⟨0, s, rfl, beq_iff_eq.mp hpc, hk.1, hk.2⟩
      | false =>
        simp only [hpc, Bool.false_eq_true, ↓reduceIte] at hk
        rw [rv64Step_eq_step_of_halt_none cfg hnone] at hk
        cases hst : WrelaCore.Isa.Rv64.step s with
        | none => rw [hst] at hk; cases hk
        | some s1 =>
          rw [hst] at hk
          have hnone1 : s1.code cfg.haltAddr = none := by
            rw [rv64_step_preserves_code hst]; exact hnone
          obtain ⟨steps, s', hrun, hpc', hout', hcost'⟩ := ih s1 hnone1 hk
          exact ⟨steps + 1, s', by rw [stepN_cons _ _ _ hst]; exact hrun, hpc', hout', hcost'⟩
  · rintro ⟨steps, s', hrun, hpc', hout', hcost'⟩
    induction steps generalizing s with
    | zero =>
      simp only [stepN_zero, Option.some.injEq] at hrun
      subst hrun
      refine ⟨0, ?_⟩
      unfold MachineSemantics.execFuelFrom rv64Classify
      rw [beq_iff_eq.mpr hpc']
      simp [hout', hcost']
    | succ steps ih =>
      unfold stepN at hrun
      cases hst : WrelaCore.Isa.Rv64.step s with
      | none => rw [hst] at hrun; cases hrun
      | some s1 =>
        rw [hst] at hrun
        have hne : s.pc ≠ cfg.haltAddr := by
          intro heq
          unfold WrelaCore.Isa.Rv64.step at hst
          rw [heq, hnone] at hst
          cases hst
        have hnone1 : s1.code cfg.haltAddr = none := by
          rw [rv64_step_preserves_code hst]; exact hnone
        obtain ⟨k, hk⟩ := ih s1 hnone1 hrun
        refine ⟨k + 1, ?_⟩
        unfold MachineSemantics.execFuelFrom rv64Classify
        rw [beq_false_of_ne hne]
        simp only [Bool.false_eq_true, ↓reduceIte, rv64Step_eq_step_of_halt_none cfg hnone, hst]
        exact hk

/-- Exact equivalence between `rv64MachineSemantics.exec` and `Rv64.stepN` for every valid
    RV64 program (`words.length ≤ cfg.maxCodeWords`). -/
theorem rv64MachineSemantics_exec_haltOk_iff_stepN (cfg : Rv64FrameConfig)
    (words : List InstWord) (inp : Rv64Input) (out : Rv64Output) (cost : CostVec)
    (hlen : words.length ≤ cfg.maxCodeWords) :
    (rv64MachineSemantics cfg).exec words inp (.haltOk out cost) ↔
      ∃ steps s',
        WrelaCore.Isa.Rv64.stepN steps (rv64InitState cfg words inp) = some s' ∧
        s'.pc = cfg.haltAddr ∧
        extractRv64Output s' = out ∧
        s'.cost = cost := by
  have hcodeNone : (rv64InitState cfg words inp).code cfg.haltAddr = none := by
    cases hcall : inp.call <;>
      simpa [rv64InitState, hcall, initPureStateAtFrame, initMachineStateAtFrame] using
        loadWords_haltAddr_none cfg words hlen
  exact rv64ExecFuelFrom_haltOk_iff_stepN cfg out cost (rv64InitState cfg words inp) hcodeNone

/-! ### 9.2 RV64 `ProgramEncoding` Instance (Canonical Self-Delimiting `"WRV6"` Image) -/

/-- Canonical 4-byte RV64 program image magic `"WRV6"`. -/
def RV64_PROG_MAGIC : List UInt8 := [0x57, 0x52, 0x56, 0x36]

/-- Canonical RV64 program binary encoding:
    `magic ("WRV6") || wordCount (u32 LE) || entryWordIdx = 0 (u32 LE) || words (4 * wordCount bytes LE)`. -/
def encodeRv64Program (words : List InstWord) : List UInt8 :=
  RV64_PROG_MAGIC ++ encodeU32LE words.length ++ encodeU32LE 0 ++ encodeInstWordsLE words

/-- Canonical RV64 program binary decoder enforcing exact header, `wordCount ≤ cfg.maxCodeWords`,
    `entryWordIdx == 0`, exact payload length, and ZERO trailing bytes. -/
def decodeRv64Program (cfg : Rv64FrameConfig) (bs : List UInt8) : Option (List InstWord) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: r0 =>
    if b0 == 0x57 && b1 == 0x52 && b2 == 0x56 && b3 == 0x36 then
      match decodeU32LE r0 with
      | none => none
      | some (cnt, r1) =>
        if cnt ≤ cfg.maxCodeWords then
          match decodeU32LE r1 with
          | none => none
          | some (entryIdx, r2) =>
            if entryIdx == 0 then
              match decodeInstWordsLE cnt r2 with
              | some (words, []) => some words
              | _ => none
            else none
        else none
    else none
  | _ => none

theorem decodeRv64Program_encodeRv64Program (cfg : Rv64FrameConfig) (words : List InstWord)
    (hlen : words.length ≤ cfg.maxCodeWords) :
    decodeRv64Program cfg (encodeRv64Program words) = some words := by
  have hlt : words.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlen cfg.maxCode_lt_u32
  unfold encodeRv64Program RV64_PROG_MAGIC decodeRv64Program
  simp only [List.cons_append, List.nil_append, List.append_assoc,
             beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decodeU32LE_encodeU32LE words.length hlt]
  simp only [hlen, ↓reduceIte]
  rw [decodeU32LE_encodeU32LE 0 (by decide)]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hdec := decodeInstWordsLE_encodeInstWordsLE words []
  rw [List.append_nil] at hdec
  rw [hdec]

theorem decodeRv64Program_implies (cfg : Rv64FrameConfig) {bs : List UInt8} {words : List InstWord}
    (h : decodeRv64Program cfg bs = some words) :
    words.length ≤ cfg.maxCodeWords ∧ encodeRv64Program words = bs := by
  cases bs with
  | nil => simp [decodeRv64Program] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [decodeRv64Program] at h
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [decodeRv64Program] at h
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [decodeRv64Program] at h
        | cons b3 r0 =>
          unfold decodeRv64Program at h
          cases hm : (b0 == 0x57 && b1 == 0x52 && b2 == 0x56 && b3 == 0x36) with
          | false => simp [hm] at h
          | true =>
            simp only [hm, ↓reduceIte] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hm
            rcases hm with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
            cases hc : decodeU32LE r0 with
            | none => rw [hc] at h; cases h
            | some pc =>
              rcases pc with ⟨cnt, r1⟩
              rw [hc] at h
              by_cases hle : cnt ≤ cfg.maxCodeWords
              · simp only [hle, ↓reduceIte] at h
                cases he : decodeU32LE r1 with
                | none => rw [he] at h; cases h
                | some pe =>
                  rcases pe with ⟨eidx, r2⟩
                  rw [he] at h
                  by_cases hez : eidx = 0
                  · subst hez
                    simp only [beq_self_eq_true, ↓reduceIte] at h
                    cases hw : decodeInstWordsLE cnt r2 with
                    | none => rw [hw] at h; cases h
                    | some pw =>
                      rcases pw with ⟨ws, rem⟩
                      rw [hw] at h
                      cases rem with
                      | cons _ _ => cases h
                      | nil =>
                        simp only [Option.some.injEq] at h
                        subst h
                        obtain ⟨hcntEq, _⟩ := encodeU32LE_decodeU32LE hc
                        obtain ⟨heEq, _⟩ := encodeU32LE_decodeU32LE he
                        obtain ⟨hwLen, hwEq⟩ := encodeInstWordsLE_decodeInstWordsLE cnt r2 [] ws hw
                        rw [List.append_nil] at hwEq
                        refine ⟨hwLen ▸ hle, ?_⟩
                        unfold encodeRv64Program RV64_PROG_MAGIC
                        rw [hwLen, List.append_assoc, List.append_assoc, hwEq, heEq, hcntEq]
                        rfl
                  · simp only [beq_false_of_ne hez, Bool.false_eq_true, ↓reduceIte] at h
                    cases h
              · simp only [hle, ↓reduceIte] at h; cases h

theorem decodeRv64Program_rejects_trailing (cfg : Rv64FrameConfig)
    (bs : List UInt8) (words : List InstWord) (b : UInt8) (extra : List UInt8)
    (h : decodeRv64Program cfg bs = some words) :
    decodeRv64Program cfg (bs ++ (b :: extra)) = none := by
  obtain ⟨hlen, henc⟩ := decodeRv64Program_implies cfg h
  have hlt : words.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlen cfg.maxCode_lt_u32
  rw [← henc]
  unfold encodeRv64Program RV64_PROG_MAGIC decodeRv64Program
  simp only [List.cons_append, List.nil_append, List.append_assoc,
             beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decodeU32LE_encodeU32LE words.length hlt]
  simp only [hlen, ↓reduceIte]
  rw [decodeU32LE_encodeU32LE 0 (by decide)]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [decodeInstWordsLE_encodeInstWordsLE words (b :: extra)]

/-- Any RV64 binary strictly exceeding `cfg.maxCodeWords` fails `decodeRv64Program` on its
    own canonical encoding. -/
theorem decodeRv64Program_encode_none_of_overlong (cfg : Rv64FrameConfig)
    (words : List InstWord)
    (hOver : cfg.maxCodeWords < words.length)
    (hU32 : words.length < 2 ^ 32) :
    decodeRv64Program cfg (encodeRv64Program words) = none := by
  unfold encodeRv64Program RV64_PROG_MAGIC decodeRv64Program
  simp only [List.cons_append, List.nil_append, List.append_assoc,
             beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decodeU32LE_encodeU32LE words.length hU32]
  have hnot : ¬ words.length ≤ cfg.maxCodeWords := by omega
  simp [hnot]

/-- Concrete law-carrying RV64 `ProgramEncoding` instance for any `Rv64FrameConfig`. -/
def rv64ProgramEncoding (cfg : Rv64FrameConfig) : ProgramEncoding (List InstWord) where
  profileId       := cfg.profileId
  encode          := encodeRv64Program
  decode          := decodeRv64Program cfg
  validate        := fun ws => ws.length ≤ cfg.maxCodeWords
  validBytes      := fun bs => (decodeRv64Program cfg bs).isSome = true
  entryConsistent := fun ws =>
    cfg.layout.code.base % 4 = 0 ∧
    cfg.layout.code.base + 4 * ws.length ≤ cfg.haltAddr.toNat
  decode_encode   := fun ws h => decodeRv64Program_encodeRv64Program cfg ws h
  encode_decode   := fun bs ws h => (decodeRv64Program_implies cfg h).2
  decode_implies_valid := fun bs ws h =>
    ⟨(decodeRv64Program_implies cfg h).1, by rw [h]; rfl⟩
  validBytes_iff  := fun _ => Iff.rfl
  rejects_trailing := fun bs ws b extra h =>
    decodeRv64Program_rejects_trailing cfg bs ws b extra h
  decode_entry_consistent := by
    intro bs ws h
    have hlen := (decodeRv64Program_implies cfg h).1
    refine ⟨cfg.codeBase_aligned, ?_⟩
    have h1 := cfg.codeBase_lt_halt
    have h2 := cfg.maxCode_div4
    unfold Rv64FrameConfig.maxCodeWords at hlen
    omega

/-! ### 9.3 RV64 `ExternalABI` Instance (Framed Bytes, Words, Effects, Checkpoints) -/

/-- Canonical 4-byte cross-target checkpoint magic `"WCHK"`. -/
def WRELA_CHECKPOINT_MAGIC : List UInt8 := [0x57, 0x43, 0x48, 0x4B]

def rv64EncodeFrame (maxBytes : Nat) (payload : List UInt8) : Option (List UInt8) :=
  if payload.length + 4 ≤ maxBytes then
    some (encodeU32LE payload.length ++ payload)
  else
    none

def rv64DecodeFrame (maxBytes : Nat) (raw : List UInt8) : Option (List UInt8) :=
  if maxBytes < raw.length then none
  else
    match decodeU32LE raw with
    | none => none
    | some (len, rest) =>
      if rest.length == len then some rest else none

def rv64EncodeState (maxWords : Nat) (st : List Word) : Option (List UInt8) :=
  if st.length ≤ maxWords then
    some (encodeU32LE st.length ++ encodeWords64LE st)
  else
    none

def rv64DecodeState (maxWords : Nat) (raw : List UInt8) : Option (List Word) :=
  match decodeU32LE raw with
  | none => none
  | some (cnt, rest) =>
    if cnt ≤ maxWords then
      match decodeWords64LE cnt rest with
      | some (ws, []) => some ws
      | _ => none
    else none

def rv64EncodeEff (e : EffectRecord) : Option (List UInt8) :=
  some (encodeU64LE e.tag.toNat ++ encodeU64LE e.arg0.toNat ++
        encodeU64LE e.arg1.toNat ++ encodeU64LE e.arg2.toNat)

def rv64DecodeEff (raw : List UInt8) : Option EffectRecord :=
  match decodeWords64LE 4 raw with
  | some ([t, a0, a1, a2], []) => some { tag := t, arg0 := a0, arg1 := a1, arg2 := a2 }
  | _ => none

def rv64EncodeCheckpoint (maxWords : Nat) (st : List Word) : Option (List UInt8) :=
  if st.length ≤ maxWords then
    some (WRELA_CHECKPOINT_MAGIC ++ encodeU32LE 1 ++ encodeU32LE st.length ++ encodeWords64LE st)
  else
    none

def rv64DecodeCheckpoint (maxWords : Nat) (raw : List UInt8) : Option (List Word) :=
  match raw with
  | b0 :: b1 :: b2 :: b3 :: r0 =>
    if b0 == 0x57 && b1 == 0x43 && b2 == 0x48 && b3 == 0x4B then
      match decodeU32LE r0 with
      | none => none
      | some (ver, r1) =>
        if ver == 1 then
          match decodeU32LE r1 with
          | none => none
          | some (cnt, r2) =>
            if cnt ≤ maxWords then
              match decodeWords64LE cnt r2 with
              | some (ws, []) => some ws
              | _ => none
            else none
        else none
    else none
  | _ => none

private theorem rv64Frame_roundtrip (maxBytes : Nat) (hU32 : maxBytes < 2 ^ 32)
    (payload raw : List UInt8)
    (hEnc : rv64EncodeFrame maxBytes payload = some raw) :
    raw.length ≤ maxBytes ∧ rv64DecodeFrame maxBytes raw = some payload := by
  unfold rv64EncodeFrame at hEnc
  split at hEnc
  · rename_i hle
    simp only [Option.some.injEq] at hEnc
    subst hEnc
    have hRawLen : (encodeU32LE payload.length ++ payload).length = payload.length + 4 := by
      simp only [List.length_append, encodeU32LE, List.length_cons, List.length_nil]; omega
    have hFit : (encodeU32LE payload.length ++ payload).length ≤ maxBytes := by omega
    refine ⟨hFit, ?_⟩
    unfold rv64DecodeFrame
    have hNotGt : ¬ maxBytes < (encodeU32LE payload.length ++ payload).length := by omega
    simp only [hNotGt, ↓reduceIte]
    rw [decodeU32LE_encodeU32LE payload.length (by omega) payload]
    simp
  · cases hEnc

private theorem rv64Frame_decode_valid (maxBytes : Nat) (raw payload : List UInt8)
    (hDec : rv64DecodeFrame maxBytes raw = some payload) :
    payload.length + 4 ≤ maxBytes := by
  unfold rv64DecodeFrame at hDec
  by_cases hgt : maxBytes < raw.length
  · simp [hgt] at hDec
  · simp only [hgt, ↓reduceIte] at hDec
    cases hu : decodeU32LE raw with
    | none => rw [hu] at hDec; cases hDec
    | some p =>
      rcases p with ⟨len, rest⟩
      rw [hu] at hDec
      cases hlen : (rest.length == len) with
      | false => simp [hlen] at hDec
      | true =>
        simp only [hlen, ↓reduceIte, Option.some.injEq] at hDec
        obtain ⟨hEnc, _⟩ := encodeU32LE_decodeU32LE hu
        have hLenEq : raw.length = rest.length + 4 := by
          rw [← hEnc, List.length_append]
          simp only [encodeU32LE, List.length_cons, List.length_nil]
          omega
        rw [← hDec]
        omega

private theorem rv64State_roundtrip (maxWords : Nat) (hU32 : maxWords < 2 ^ 32)
    (st : List Word) (raw : List UInt8)
    (hEnc : rv64EncodeState maxWords st = some raw) :
    rv64DecodeState maxWords raw = some st := by
  unfold rv64EncodeState at hEnc
  split at hEnc
  · rename_i hle
    simp only [Option.some.injEq] at hEnc
    subst hEnc
    unfold rv64DecodeState
    rw [decodeU32LE_encodeU32LE st.length (by omega)]
    simp only [hle, ↓reduceIte]
    have hd := decodeWords64LE_encodeWords64LE st []
    rw [List.append_nil] at hd
    rw [hd]
  · cases hEnc

private theorem rv64State_decode_valid (maxWords : Nat) (raw : List UInt8) (st : List Word)
    (hDec : rv64DecodeState maxWords raw = some st) :
    st.length ≤ maxWords := by
  unfold rv64DecodeState at hDec
  cases hu : decodeU32LE raw with
  | none => rw [hu] at hDec; cases hDec
  | some p =>
    rcases p with ⟨cnt, rest⟩
    rw [hu] at hDec
    by_cases hle : cnt ≤ maxWords
    · simp only [hle, ↓reduceIte] at hDec
      cases hw : decodeWords64LE cnt rest with
      | none => rw [hw] at hDec; cases hDec
      | some pw =>
        rcases pw with ⟨ws, rem⟩
        rw [hw] at hDec
        cases rem with
        | cons _ _ => cases hDec
        | nil =>
          simp only [Option.some.injEq] at hDec
          subst hDec
          have hl := decodeWords64LE_length cnt rest [] ws hw
          omega
    · simp only [hle, ↓reduceIte] at hDec; cases hDec

private theorem rv64Eff_roundtrip (e : EffectRecord) (raw : List UInt8)
    (hEnc : rv64EncodeEff e = some raw) :
    rv64DecodeEff raw = some e := by
  simp only [rv64EncodeEff, Option.some.injEq] at hEnc
  subst hEnc
  unfold rv64DecodeEff
  have hd := decodeWords64LE_encodeWords64LE [e.tag, e.arg0, e.arg1, e.arg2] []
  simp only [List.length_cons, List.length_nil, encodeWords64LE, List.append_nil] at hd
  simp only [List.append_assoc]
  rw [hd]

private theorem rv64Checkpoint_roundtrip (maxWords : Nat) (hU32 : maxWords < 2 ^ 32)
    (st : List Word) (bs : List UInt8)
    (hEnc : rv64EncodeCheckpoint maxWords st = some bs) :
    rv64DecodeCheckpoint maxWords bs = some st := by
  unfold rv64EncodeCheckpoint at hEnc
  split at hEnc
  · rename_i hle
    simp only [Option.some.injEq] at hEnc
    subst hEnc
    unfold WRELA_CHECKPOINT_MAGIC rv64DecodeCheckpoint
    simp only [List.cons_append, List.nil_append, List.append_assoc,
               beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [decodeU32LE_encodeU32LE 1 (by decide)]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [decodeU32LE_encodeU32LE st.length (by omega)]
    simp only [hle, ↓reduceIte]
    have hd := decodeWords64LE_encodeWords64LE st []
    rw [List.append_nil] at hd
    rw [hd]
  · cases hEnc

private theorem rv64Checkpoint_decode_valid (maxWords : Nat) (bs : List UInt8) (st : List Word)
    (hDec : rv64DecodeCheckpoint maxWords bs = some st) :
    st.length ≤ maxWords := by
  cases bs with
  | nil => simp [rv64DecodeCheckpoint] at hDec
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [rv64DecodeCheckpoint] at hDec
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [rv64DecodeCheckpoint] at hDec
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [rv64DecodeCheckpoint] at hDec
        | cons b3 r0 =>
          unfold rv64DecodeCheckpoint at hDec
          cases hm : (b0 == 0x57 && b1 == 0x43 && b2 == 0x48 && b3 == 0x4B) with
          | false => simp [hm] at hDec
          | true =>
            simp only [hm, ↓reduceIte] at hDec
            cases hv : decodeU32LE r0 with
            | none => rw [hv] at hDec; cases hDec
            | some pv =>
              rcases pv with ⟨ver, r1⟩
              rw [hv] at hDec
              cases hv1 : (ver == 1) with
              | false => simp [hv1] at hDec
              | true =>
                simp only [hv1, ↓reduceIte] at hDec
                cases hc : decodeU32LE r1 with
                | none => rw [hc] at hDec; cases hDec
                | some pc =>
                  rcases pc with ⟨cnt, r2⟩
                  rw [hc] at hDec
                  by_cases hle : cnt ≤ maxWords
                  · simp only [hle, ↓reduceIte] at hDec
                    cases hw : decodeWords64LE cnt r2 with
                    | none => rw [hw] at hDec; cases hDec
                    | some pw =>
                      rcases pw with ⟨ws, rem⟩
                      rw [hw] at hDec
                      cases rem with
                      | cons _ _ => cases hDec
                      | nil =>
                        simp only [Option.some.injEq] at hDec
                        subst hDec
                        have hl := decodeWords64LE_length cnt r2 [] ws hw
                        omega
                  · simp only [hle, ↓reduceIte] at hDec; cases hDec

private theorem rv64Checkpoint_rejects_trailing (maxWords : Nat)
    (bs : List UInt8) (st : List Word) (b : UInt8) (extra : List UInt8)
    (h : rv64DecodeCheckpoint maxWords bs = some st) :
    rv64DecodeCheckpoint maxWords (bs ++ (b :: extra)) = none := by
  cases bs with
  | nil => simp [rv64DecodeCheckpoint] at h
  | cons b0 t0 =>
    cases t0 with
    | nil => simp [rv64DecodeCheckpoint] at h
    | cons b1 t1 =>
      cases t1 with
      | nil => simp [rv64DecodeCheckpoint] at h
      | cons b2 t2 =>
        cases t2 with
        | nil => simp [rv64DecodeCheckpoint] at h
        | cons b3 r0 =>
          unfold rv64DecodeCheckpoint at h ⊢
          cases hm : (b0 == 0x57 && b1 == 0x43 && b2 == 0x48 && b3 == 0x4B) with
          | false => simp [hm] at h
          | true =>
            simp only [hm, ↓reduceIte] at h
            simp only [List.cons_append, hm, ↓reduceIte]
            cases hv : decodeU32LE r0 with
            | none => rw [hv] at h; cases h
            | some pv =>
              rcases pv with ⟨ver, r1⟩
              rw [hv] at h
              obtain ⟨hvEq, hvLt⟩ := encodeU32LE_decodeU32LE hv
              rw [← hvEq, List.append_assoc, decodeU32LE_encodeU32LE ver hvLt]
              by_cases hv1 : ver = 1
              · subst hv1
                simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
                cases hc : decodeU32LE r1 with
                | none => rw [hc] at h; cases h
                | some pc =>
                  rcases pc with ⟨cnt, r2⟩
                  rw [hc] at h
                  obtain ⟨hcEq, hcLt⟩ := encodeU32LE_decodeU32LE hc
                  rw [← hcEq, List.append_assoc, decodeU32LE_encodeU32LE cnt hcLt]
                  by_cases hle : cnt ≤ maxWords
                  · simp only [hle, ↓reduceIte] at h ⊢
                    cases hw : decodeWords64LE cnt r2 with
                    | none => rw [hw] at h; cases h
                    | some pw =>
                      rcases pw with ⟨ws, rem⟩
                      rw [hw] at h
                      cases rem with
                      | cons _ _ => cases h
                      | nil =>
                        rw [decodeWords64LE_append_extra cnt r2 (b :: extra) ws hw]
                  · simp only [hle, ↓reduceIte] at h; cases h
              · simp only [beq_false_of_ne hv1, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Concrete law-carrying RV64 `ExternalABI` instance derived from `cfg.layout`. -/
def rv64ExternalABI (cfg : Rv64FrameConfig) :
    ExternalABI (List UInt8) (List UInt8) (List Word) EffectRecord
      (List UInt8) (List UInt8) (List UInt8) (List UInt8) where
  abiId             := "wrela.abi.rv64_flat:" ++ cfg.layout.layoutId
  maxInBytes        := cfg.layout.maxFrameBytes
  maxOutBytes       := cfg.layout.maxFrameBytes
  validLogicalIn    := fun bs => bs.length + 4 ≤ cfg.layout.maxFrameBytes
  validLogicalOut   := fun bs => bs.length + 4 ≤ cfg.layout.maxFrameBytes
  validLogicalState := fun st => st.length ≤ cfg.layout.maxArrayLen
  validLogicalEff   := fun _ => True
  encodeIn          := rv64EncodeFrame cfg.layout.maxFrameBytes
  decodeIn          := rv64DecodeFrame cfg.layout.maxFrameBytes
  rawInBytes        := List.length
  encodeOut         := rv64EncodeFrame cfg.layout.maxFrameBytes
  decodeOut         := rv64DecodeFrame cfg.layout.maxFrameBytes
  rawOutBytes       := List.length
  encodeState       := rv64EncodeState cfg.layout.maxArrayLen
  decodeState       := rv64DecodeState cfg.layout.maxArrayLen
  encodeEff         := rv64EncodeEff
  decodeEff         := rv64DecodeEff
  encodeCheckpoint  := rv64EncodeCheckpoint cfg.layout.maxArrayLen
  decodeCheckpoint  := rv64DecodeCheckpoint cfg.layout.maxArrayLen
  maxInBytes_pos    := cfg.maxFrame_pos
  maxOutBytes_pos   := cfg.maxFrame_pos
  in_total          := fun x hx => by
    unfold rv64EncodeFrame
    simp only [hx, ↓reduceIte, Option.isSome_some]
  out_total         := fun y hy => by
    unfold rv64EncodeFrame
    simp only [hy, ↓reduceIte, Option.isSome_some]
  state_total       := fun s hs => by
    unfold rv64EncodeState
    simp only [hs, ↓reduceIte, Option.isSome_some]
  eff_total         := fun _ _ => rfl
  checkpoint_total  := fun s hs => by
    unfold rv64EncodeCheckpoint
    simp only [hs, ↓reduceIte, Option.isSome_some]
  in_roundtrip      := fun x raw _ hEnc =>
    rv64Frame_roundtrip cfg.layout.maxFrameBytes cfg.maxFrame_lt_u32 x raw hEnc
  in_rejects_oversize := fun raw hgt => by
    simp [rv64DecodeFrame, hgt]
  decodeIn_valid    := fun raw x hDec =>
    rv64Frame_decode_valid cfg.layout.maxFrameBytes raw x hDec
  out_roundtrip     := fun y raw _ hEnc =>
    rv64Frame_roundtrip cfg.layout.maxFrameBytes cfg.maxFrame_lt_u32 y raw hEnc
  out_rejects_oversize := fun raw hgt => by
    simp [rv64DecodeFrame, hgt]
  decodeOut_valid   := fun raw y hDec =>
    rv64Frame_decode_valid cfg.layout.maxFrameBytes raw y hDec
  state_roundtrip   := fun st raw _ hEnc =>
    rv64State_roundtrip cfg.layout.maxArrayLen cfg.maxArray_lt_u32 st raw hEnc
  decodeState_valid := fun raw st hDec =>
    rv64State_decode_valid cfg.layout.maxArrayLen raw st hDec
  eff_roundtrip     := fun e raw _ hEnc => rv64Eff_roundtrip e raw hEnc
  decodeEff_valid   := fun _ _ _ => trivial
  checkpoint_roundtrip := fun st bs _ hEnc =>
    rv64Checkpoint_roundtrip cfg.layout.maxArrayLen cfg.maxArray_lt_u32 st bs hEnc
  decodeCheckpoint_valid := fun bs st hDec =>
    rv64Checkpoint_decode_valid cfg.layout.maxArrayLen bs st hDec
  checkpoint_rejects_trailing := fun bs st b extra h =>
    rv64Checkpoint_rejects_trailing cfg.layout.maxArrayLen bs st b extra h

/-! ### 9.4 RV64 `ObservationModel` Instance (Single Execution Over `stepWithObs`) -/

/-- Exact touched byte ranges `(base, len)` of the RV64 instruction at `s.pc`. -/
def rv64TouchedRanges (s : MachineState) : List (Nat × Nat) :=
  match s.code s.pc with
  | none => []
  | some w =>
    match decode w with
    | some i =>
      (match instrReadFootprint s i with
       | some (base, sz) => [(base.toNat, sz)]
       | none => []) ++
      (match instrWriteFootprint s i with
       | some (base, sz) => [(base.toNat, sz)]
       | none => [])
    | none =>
      match decodeExt w with
      | some e =>
        (extReadFootprints s e).map (fun (base, sz) => (base.toNat, sz)) ++
        (extWriteFootprints s e).map (fun (base, sz) => (base.toNat, sz))
      | none => []

/-- Lift a `WrelaCore.Core.HyperProbReflect.ObsEvent` into `TargetObsEvent CostVec`. -/
def liftRv64ObsEvent (s : MachineState) (ev : ObsEvent) : TargetObsEvent CostVec where
  controlDecision := ev.pc.toNat
  touchedRanges   := rv64TouchedRanges s
  varLatencyOps   := ev.varLatencyOps.map (fun (a, b) => (a.toNat, b.toNat))
  trapped         := false
  stepCost        := ev.cost

/-- Single observed RV64 step directly wrapping `WrelaCore.Core.HyperProbReflect.stepWithObs`. -/
def rv64StepObs (cfg : Rv64FrameConfig) (s : MachineState) :
    Option (MachineState × TargetObsEvent CostVec) :=
  if s.pc == cfg.haltAddr then none
  else (stepWithObs s).map (fun (s', ev) => (s', liftRv64ObsEvent s ev))

theorem rv64StepObs_fst_eq_step (cfg : Rv64FrameConfig) (s : MachineState) :
    (rv64StepObs cfg s).map Prod.fst = rv64Step cfg s := by
  unfold rv64StepObs rv64Step
  cases hpc : (s.pc == cfg.haltAddr) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h := stepWithObs_fst_eq_step s
    cases hso : stepWithObs s with
    | none =>
      rw [hso] at h
      simpa using h
    | some p =>
      rcases p with ⟨s', ev⟩
      rw [hso] at h
      simpa using h

/-- Concrete law-carrying RV64 `ObservationModel` instance with proved `eraseObs_eq_exec`. -/
def rv64ObservationModel (cfg : Rv64FrameConfig) :
    ObservationModel MachineState (List InstWord) Rv64Input Rv64Output CostVec
      (TargetObsTrace CostVec) (rv64MachineSemantics cfg) :=
  ObservationModel.ofStepObs
    "wrela.obs.rv64_ct_ranges"
    (rv64InitState cfg)
    (rv64Step cfg)
    (rv64StepObs cfg)
    (rv64StepObs_fst_eq_step cfg)
    (rv64Classify cfg)
    (fun _ => "rv64_trap")
    (fun s => s.cost)
    CostVec.zero
    (fun s => { controlDecision := s.pc.toNat, touchedRanges := rv64TouchedRanges s,
                varLatencyOps := none, trapped := true, stepCost := CostVec.zero })
    (rv64HaltStable cfg)

/-! ### 9.5 RV64 `ResourceModel` Instance (`CostVec` + `CostBound`) -/

/-- Concrete law-carrying RV64 `ResourceModel` instance over 4-axis `CostVec` and `CostBound`. -/
def rv64ResourceModel : ResourceModel CostVec CostBound where
  costModelId       := "wrela.cost.rv64_4axis"
  zero              := CostVec.zero
  add               := CostVec.add
  le                := CostVec.le
  budgetValid       := CostBound.valid
  budgetEval        := CostBound.eval
  withinBudget      := fun b n c => b.valid ∧ c.le (b.eval n)
  add_assoc         := CostVec.add_assoc
  zero_add          := CostVec.zero_add
  add_zero          := CostVec.add_zero
  le_refl           := CostVec.le_refl
  le_trans          := fun _ _ _ => CostVec.le_trans
  cost_monotone     := fun _ _ _ _ => CostVec.add_le_add
  le_add_right      := CostVec.le_add_right
  withinBudget_mono := fun _ _ _ _ hle ⟨hv, hcb⟩ => ⟨hv, CostVec.le_trans hle hcb⟩

/-! ### 9.6 RV64 `TargetContractDriver` & Assembled `TargetMachine` Instances -/

/-- RV64 contract driver projecting `CanonBehavior` and `CanonDeploy` to `Rv64Input`/`Rv64Output`. -/
def rv64ContractDriver (cfg : Rv64FrameConfig) :
    TargetContractDriver Rv64Input Rv64Output CostBound (List InstWord) Rv64Exogenous where
  defaultEnv       := { entropyTape := fun _ => 0#64, seedOpstTape := fun _ => .es16 }
  pureSupported    := fun p =>
    p.params.length ≤ 5 ∧ ∀ param ∈ p.params, isRv64PureParamType param.ty = true
  pureCall         := fun inp env => { call := .pureCall inp, exo := env }
  pureOut          := fun out =>
    if out.regX11 == 0#64 then .ok (wordToCanonVal out.regX10)
    else .reject (wordToCanonVal out.regX10)
  transSupported   := fun t =>
    ∀ h ∈ t.handlers,
      h.params.length ≤ 3 ∧
      (∀ param ∈ h.params, isRv64ScalarParamType param.ty = true) ∧
      (∀ ec ∈ h.emits, ec.args.length ≤ 3)
  transCall        := fun st hIdx a0 a1 a2 env =>
    { call := .machineCall st (BitVec.ofNat 64 hIdx) a0 a1 a2, exo := env }
  transOut         := fun states emits out =>
    let postWords := readOutWordsAt cfg.toRelocatableFrame.outBase out.mem states.length
    let sEnv' := wordsToStateEnv states postWords
    let res : Outcome CanonVal CanonVal :=
      if out.regX10 == 0#64 then .ok (wordToCanonVal out.regX11)
      else .reject (wordToCanonVal out.regX11)
    (rv64EffectsToCanon? emits
      (readEffectsAt cfg.toRelocatableFrame.effectBase out.mem out.regX12.toNat)).map
      (fun effs => (sEnv', res, effs, out.regX12.toNat))
  biRelSupported   := fun b =>
    isRv64ScalarParamType b.aTy = true ∧ isRv64ScalarParamType b.bTy = true
  biRelCall        := fun dirWord argWord env =>
    { call := .pureCall { arrays := [], scalars := [dirWord, argWord] }, exo := env }
  biRelOut         := fun out =>
    if out.regX11 == 0#64 then .ok (wordToCanonVal out.regX10)
    else .reject (wordToCanonVal out.regX10)
  composeSupported := fun _ _ _ allCmds =>
    ∀ entry ∈ allCmds,
      entry.2.2.params.length ≤ 3 ∧
      (∀ param ∈ entry.2.2.params, isRv64ScalarParamType param.ty = true) ∧
      (∀ ec ∈ entry.2.2.emits, ec.args.length ≤ 3)
  composeOut       := fun allFields visDecls out =>
    let postWords := readOutWordsAt cfg.toRelocatableFrame.outBase out.mem allFields.length
    let sEnv' := composeWordsToEnv allFields postWords
    let res : Outcome CanonVal CanonVal :=
      if out.regX10 == 0#64 then .ok (wordToCanonVal out.regX11)
      else .reject (wordToCanonVal out.regX11)
    (rv64EffectsToCanon? visDecls
      (readEffectsAt cfg.toRelocatableFrame.effectBase out.mem out.regX12.toNat)).map
      (fun effs => (sEnv', res, effs, out.regX12.toNat))
  budgetTotalSteps := CostBound.totalSteps
  acceptsDeploy    := fun dep words =>
    dep.target = cfg.targetId ∧
    isAcceptedRv64Target dep.target = true ∧
    dep.memoryMode = .privateMem ∧
    words.length * 4 ≤ dep.maxMemBytes ∧
    (∀ kv ∈ dep.extraConstraints, SatisfiesExtraConstraint dep words kv)

/-- Assemble the complete law-carrying RV64 `TargetMachine` for any `Rv64FrameConfig`. -/
def rv64TargetMachine (cfg : Rv64FrameConfig) :
    TargetMachine
      MachineState (List InstWord) Rv64Input Rv64Output CostVec CostBound (TargetObsTrace CostVec)
      (List UInt8) (List UInt8) (List Word) EffectRecord
      (List UInt8) (List UInt8) (List UInt8) (List UInt8)
      Rv64Exogenous where
  targetId      := cfg.targetId
  sem           := rv64MachineSemantics cfg
  progEnc       := rv64ProgramEncoding cfg
  layout        := cfg.layout
  layoutValid   := cfg.layoutValid
  abi           := rv64ExternalABI cfg
  abiFitsLayout := ⟨Nat.le_refl _, Nat.le_refl _⟩
  obs           := rv64ObservationModel cfg
  res           := rv64ResourceModel
  driver        := rv64ContractDriver cfg

/-- Standard RV64 `TargetMachine` (`rv64im_standard_16m`: 256 KiB code, 16 MiB RAM). -/
abbrev rv64Standard16mTarget := rv64TargetMachine rv64Standard16mConfig

/-- Bulk RV64 `TargetMachine` (`rv64im_bulk_64m`: 1 MiB code, 64 MiB RAM). -/
abbrev rv64Bulk64mTarget := rv64TargetMachine rv64Bulk64mConfig

/-! ============================================================================
    Section 10: Proved Unconditional RV64 Equivalence & Rejection Theorems
    ============================================================================ -/

/-- Helper: `decodeRv64Program cfg (encodeRv64Program words) = some prog` iff
    `words.length ≤ cfg.maxCodeWords ∧ prog = words`. -/
theorem rv64_decode_encode_iff (cfg : Rv64FrameConfig) (words prog : List InstWord) :
    (rv64TargetMachine cfg).progEnc.decode ((rv64TargetMachine cfg).progEnc.encode words) = some prog ↔
      words.length ≤ cfg.maxCodeWords ∧ prog = words := by
  change decodeRv64Program cfg (encodeRv64Program words) = some prog ↔ _
  constructor
  · intro h
    obtain ⟨hlenP, hencP⟩ := decodeRv64Program_implies cfg h
    have hEq : prog = words := by
      unfold encodeRv64Program RV64_PROG_MAGIC at hencP
      simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hencP
      have htail := hencP.2.2.2.2
      have h4 : (encodeU32LE prog.length).length = 4 := rfl
      have h4w : (encodeU32LE words.length).length = 4 := rfl
      have hsplit := List.append_inj htail (h4.trans h4w.symm)
      have htail2 := hsplit.2
      have hsplit2 := List.append_inj htail2 rfl
      have hwordsBytes : encodeInstWordsLE prog = encodeInstWordsLE words := hsplit2.2
      have hlenEq : prog.length = words.length := by
        have hlenBytes : ∀ xs : List InstWord, (encodeInstWordsLE xs).length = 4 * xs.length := by
          intro xs; induction xs with
          | nil => rfl
          | cons _ tl ih => simp [encodeInstWordsLE, encodeU32LE, ih]; omega
        have hb := congrArg List.length hwordsBytes
        rw [hlenBytes prog, hlenBytes words] at hb
        omega
      have hd1 := decodeInstWordsLE_encodeInstWordsLE prog []
      have hd2 := decodeInstWordsLE_encodeInstWordsLE words []
      rw [List.append_nil] at hd1 hd2
      rw [hlenEq, hwordsBytes, hd2] at hd1
      injection hd1 with hp
      exact (Prod.mk.inj hp).1.symm
    subst hEq
    exact ⟨hlenP, rfl⟩
  · rintro ⟨hlen, rfl⟩
    exact decodeRv64Program_encodeRv64Program cfg prog hlen

/-- Helper equivalence for `targetBiRelExecutes` vs `rv64BiRelExecutes` on any `Rv64FrameConfig`. -/
private theorem rv64_biRelExecutes_iff (cfg : Rv64FrameConfig)
    (words : List InstWord) (bound : CostBound)
    (hlen : words.length ≤ cfg.maxCodeWords) (hbv : bound.valid)
    (dirWord argWord : Word) (env : Rv64Exogenous)
    (out : Outcome CanonVal CanonVal) :
    targetBiRelExecutes (rv64TargetMachine cfg) words bound dirWord argWord env out ↔
      rv64BiRelExecutes cfg.toRelocatableFrame words bound dirWord argWord
        env.entropyTape env.seedOpstTape out := by
  unfold targetBiRelExecutes rv64BiRelExecutes
  constructor
  · rintro ⟨rawOut, cost, hexec, ⟨_, hcost⟩, hout⟩
    obtain ⟨steps, s', hrun, hpc, rfl, rfl⟩ :=
      (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
        ⟨.pureCall { arrays := [], scalars := [dirWord, argWord] }, env⟩ rawOut cost hlen).mp hexec
    exact ⟨steps, s', hrun, hpc, hcost, hout⟩
  · rintro ⟨steps, s', hrun, hpc, hcost, hout⟩
    refine ⟨extractRv64Output s', s'.cost, ?_, ⟨hbv, hcost⟩, hout⟩
    exact (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
      ⟨.pureCall { arrays := [], scalars := [dirWord, argWord] }, env⟩
      (extractRv64Output s') s'.cost hlen).mpr ⟨steps, s', hrun, hpc, rfl, rfl⟩

/-- Universal unconditional `↔` bridge between `TotalCorrectAtTarget (rv64TargetMachine cfg)`
    on canonical encoded bytes and `WrelaCore.Core.Canonical.TotalCorrectRv64 cfg.toRelocatableFrame`
    for EVERY `Rv64FrameConfig` and ALL canonical behavior forms (`.pure`, `.transition`,
    `.birel`, `.compose`). -/
theorem rv64_totalCorrect_iff
    (cfg : Rv64FrameConfig) (beh : CanonBehavior) (words : List InstWord) (bound : CostBound)
    (childMap : CanonChildMap := []) :
    TotalCorrectAtTarget (rv64TargetMachine cfg) beh
      ((rv64TargetMachine cfg).progEnc.encode words) bound childMap ↔
    WrelaCore.Core.Canonical.TotalCorrectRv64 cfg.toRelocatableFrame beh words bound childMap := by
  unfold TotalCorrectAtTarget TotalCorrectCanonAtTarget TotalCorrectRv64
  cases beh with
  | pure p =>
    constructor
    · rintro ⟨prog, hdec, hbv, ⟨hpLen, hpTy⟩, hall⟩
      obtain ⟨hlen, hprog⟩ := (rv64_decode_encode_iff cfg words prog).mp hdec
      subst prog
      refine ⟨hbv, hlen, hpLen, hpTy, ?_⟩
      intro inp argVals ent opst hargs hdom harr
      obtain ⟨rawOut, cost, hexec, ⟨_, hcost⟩, hstep⟩ := hall inp argVals ⟨ent, opst⟩ hargs hdom harr
      obtain ⟨steps, s', hrun, hpc, rfl, rfl⟩ :=
        (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
          ⟨.pureCall inp, ⟨ent, opst⟩⟩ rawOut cost hlen).mp hexec
      exact ⟨steps, s', hrun, hpc, hcost, hstep⟩
    · rintro ⟨hbv, hlen, hpLen, hpTy, hall⟩
      refine ⟨words, (rv64_decode_encode_iff cfg words words).mpr ⟨hlen, rfl⟩,
        hbv, ⟨hpLen, hpTy⟩, ?_⟩
      intro inp argVals env hargs hdom harr
      obtain ⟨steps, s', hrun, hpc, hcost, hstep⟩ :=
        hall inp argVals env.entropyTape env.seedOpstTape hargs hdom harr
      refine ⟨extractRv64Output s', s'.cost, ?_, ⟨hbv, hcost⟩, hstep⟩
      exact (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
        ⟨.pureCall inp, env⟩ (extractRv64Output s') s'.cost hlen).mpr
        ⟨steps, s', hrun, hpc, rfl, rfl⟩
  | transition t =>
    constructor
    · rintro ⟨prog, hdec, hbv, hne, hstLen, hsupp, hall⟩
      obtain ⟨hlen, hprog⟩ := (rv64_decode_encode_iff cfg words prog).mp hdec
      subst prog
      refine ⟨hbv, hlen, hne, hstLen, hsupp, ?_⟩
      intro st hIdx hh a0 a1 a2 ent opst
      dsimp only
      intro hlenSt hinv hdom
      obtain ⟨rawOut, cost, sEnv', out, effs, effCnt, hexec, ⟨_, hcost⟩, heffCnt, houtMap, hinv', hstep⟩ :=
        hall st hIdx hh a0 a1 a2 ⟨ent, opst⟩ hlenSt hinv hdom
      obtain ⟨steps, s', hrun, hpc, rfl, rfl⟩ :=
        (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
          ⟨.machineCall st (BitVec.ofNat 64 hIdx) a0 a1 a2, ⟨ent, opst⟩⟩ rawOut cost hlen).mp hexec
      dsimp only [rv64TargetMachine, rv64ContractDriver] at houtMap
      rw [Option.map_eq_some_iff] at houtMap
      obtain ⟨effs', heffs', htuple⟩ := houtMap
      rcases Prod.mk.inj htuple with ⟨hsEnvEq, hrest1⟩
      rcases Prod.mk.inj hrest1 with ⟨houtEq, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨heffEq, hcntEq⟩
      subst hsEnvEq; subst houtEq; subst heffEq; subst hcntEq
      exact ⟨steps, s', effs', hrun, hpc, hcost, heffCnt, heffs', hinv', hstep⟩
    · rintro ⟨hbv, hlen, hne, hstLen, hsupp, hall⟩
      refine ⟨words, (rv64_decode_encode_iff cfg words words).mpr ⟨hlen, rfl⟩,
        hbv, hne, hstLen, hsupp, ?_⟩
      intro st hIdx hh a0 a1 a2 env
      dsimp only
      intro hlenSt hinv hdom
      obtain ⟨steps, s', effs, hrun, hpc, hcost, heffCnt, heffs, hinv', hstep⟩ :=
        hall st hIdx hh a0 a1 a2 env.entropyTape env.seedOpstTape hlenSt hinv hdom
      let rawOut := extractRv64Output s'
      let postWords := readOutWordsAt cfg.toRelocatableFrame.outBase s'.mem t.states.length
      let sEnv' := wordsToStateEnv t.states postWords
      let out : Outcome CanonVal CanonVal :=
        if s'.getReg .x10 == 0#64 then .ok (wordToCanonVal (s'.getReg .x11))
        else .reject (wordToCanonVal (s'.getReg .x11))
      refine ⟨rawOut, s'.cost, sEnv', out, effs, (s'.getReg .x12).toNat, ?_, ⟨hbv, hcost⟩,
        heffCnt, ?_, hinv', hstep⟩
      · exact (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
          ⟨.machineCall st (BitVec.ofNat 64 hIdx) a0 a1 a2, env⟩ rawOut s'.cost hlen).mpr
          ⟨steps, s', hrun, hpc, rfl, rfl⟩
      · dsimp only [rv64TargetMachine, rv64ContractDriver, rawOut, extractRv64Output]
        change (rv64EffectsToCanon? t.handlers[hIdx].emits
          (readEffectsAt cfg.toRelocatableFrame.effectBase s'.mem (s'.getReg .x12).toNat)).map _ = _
        rw [heffs]
        rfl
  | birel b =>
    constructor
    · rintro ⟨prog, hdec, hbv, ⟨haTy, hbTy⟩, hsingle, hfwdInv, hinvFwd⟩
      obtain ⟨hlen, hprog⟩ := (rv64_decode_encode_iff cfg words prog).mp hdec
      subst prog
      refine ⟨hbv, hlen, haTy, hbTy, ?_, ?_, ?_⟩
      · intro dirWord argWord ent opst hdir
        obtain ⟨out, hex, hstep⟩ := hsingle dirWord argWord ⟨ent, opst⟩ hdir
        exact ⟨out, (rv64_biRelExecutes_iff cfg words bound hlen hbv dirWord argWord ⟨ent, opst⟩ out).mp hex, hstep⟩
      · intro aWord bWord e1 e2 so1 so2 hdom hcanon hex
        exact (rv64_biRelExecutes_iff cfg words bound hlen hbv 1#64 bWord ⟨e2, so2⟩ _).mp
          (hfwdInv aWord bWord ⟨e1, so1⟩ ⟨e2, so2⟩ hdom hcanon
            ((rv64_biRelExecutes_iff cfg words bound hlen hbv 0#64 aWord ⟨e1, so1⟩ _).mpr hex))
      · intro bWord aWord e1 e2 so1 so2 hdom hcanon hex
        exact (rv64_biRelExecutes_iff cfg words bound hlen hbv 0#64 aWord ⟨e2, so2⟩ _).mp
          (hinvFwd bWord aWord ⟨e1, so1⟩ ⟨e2, so2⟩ hdom hcanon
            ((rv64_biRelExecutes_iff cfg words bound hlen hbv 1#64 bWord ⟨e1, so1⟩ _).mpr hex))
    · rintro ⟨hbv, hlen, haTy, hbTy, hsingle, hfwdInv, hinvFwd⟩
      refine ⟨words, (rv64_decode_encode_iff cfg words words).mpr ⟨hlen, rfl⟩,
        hbv, ⟨haTy, hbTy⟩, ?_, ?_, ?_⟩
      · intro dirWord argWord env hdir
        obtain ⟨out, hex, hstep⟩ := hsingle dirWord argWord env.entropyTape env.seedOpstTape hdir
        exact ⟨out, (rv64_biRelExecutes_iff cfg words bound hlen hbv dirWord argWord env out).mpr hex, hstep⟩
      · intro aWord bWord e1 e2 hdom hcanon hex
        exact (rv64_biRelExecutes_iff cfg words bound hlen hbv 1#64 bWord e2 _).mpr
          (hfwdInv aWord bWord e1.entropyTape e2.entropyTape e1.seedOpstTape e2.seedOpstTape hdom hcanon
            ((rv64_biRelExecutes_iff cfg words bound hlen hbv 0#64 aWord e1 _).mp hex))
      · intro bWord aWord e1 e2 hdom hcanon hex
        exact (rv64_biRelExecutes_iff cfg words bound hlen hbv 0#64 aWord e2 _).mpr
          (hinvFwd bWord aWord e1.entropyTape e2.entropyTape e1.seedOpstTape e2.seedOpstTape hdom hcanon
            ((rv64_biRelExecutes_iff cfg words bound hlen hbv 1#64 bWord e1 _).mp hex))
  | compose c =>
    constructor
    · rintro ⟨prog, hdec, hbv, hwf, allFields, allCmds, visDecls, hf, hc, hv, hfl, hcn, hsupp, hall⟩
      obtain ⟨hlen, hprog⟩ := (rv64_decode_encode_iff cfg words prog).mp hdec
      subst prog
      refine ⟨hbv, hlen, hwf, allFields, allCmds, visDecls, hf, hc, hv, hfl, hcn, hsupp, ?_⟩
      intro st cmdIdx hcmd a0 a1 a2 ent opst
      dsimp only
      intro hlenSt hinv hdom
      obtain ⟨rawOut, cost, sEnv', out, effs, effCnt, hexec, ⟨_, hcost⟩, heffCnt, houtMap, hinv', hstep⟩ :=
        hall st cmdIdx hcmd a0 a1 a2 ⟨ent, opst⟩ hlenSt hinv hdom
      obtain ⟨steps, s', hrun, hpc, rfl, rfl⟩ :=
        (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
          ⟨.machineCall st (BitVec.ofNat 64 cmdIdx) a0 a1 a2, ⟨ent, opst⟩⟩ rawOut cost hlen).mp hexec
      dsimp only [rv64TargetMachine, rv64ContractDriver] at houtMap
      rw [Option.map_eq_some_iff] at houtMap
      obtain ⟨effs', heffs', htuple⟩ := houtMap
      rcases Prod.mk.inj htuple with ⟨hsEnvEq, hrest1⟩
      rcases Prod.mk.inj hrest1 with ⟨houtEq, hrest2⟩
      rcases Prod.mk.inj hrest2 with ⟨heffEq, hcntEq⟩
      subst hsEnvEq; subst houtEq; subst heffEq; subst hcntEq
      exact ⟨steps, s', effs', hrun, hpc, hcost, heffCnt, heffs', hinv', hstep⟩
    · rintro ⟨hbv, hlen, hwf, allFields, allCmds, visDecls, hf, hc, hv, hfl, hcn, hsupp, hall⟩
      refine ⟨words, (rv64_decode_encode_iff cfg words words).mpr ⟨hlen, rfl⟩,
        hbv, hwf, allFields, allCmds, visDecls, hf, hc, hv, hfl, hcn, hsupp, ?_⟩
      intro st cmdIdx hcmd a0 a1 a2 env
      dsimp only
      intro hlenSt hinv hdom
      obtain ⟨steps, s', effs, hrun, hpc, hcost, heffCnt, heffs, hinv', hstep⟩ :=
        hall st cmdIdx hcmd a0 a1 a2 env.entropyTape env.seedOpstTape hlenSt hinv hdom
      let rawOut := extractRv64Output s'
      let postWords := readOutWordsAt cfg.toRelocatableFrame.outBase s'.mem allFields.length
      let sEnv' := composeWordsToEnv allFields postWords
      let out : Outcome CanonVal CanonVal :=
        if s'.getReg .x10 == 0#64 then .ok (wordToCanonVal (s'.getReg .x11))
        else .reject (wordToCanonVal (s'.getReg .x11))
      refine ⟨rawOut, s'.cost, sEnv', out, effs, (s'.getReg .x12).toNat, ?_, ⟨hbv, hcost⟩,
        heffCnt, ?_, hinv', hstep⟩
      · exact (rv64MachineSemantics_exec_haltOk_iff_stepN cfg words
          ⟨.machineCall st (BitVec.ofNat 64 cmdIdx) a0 a1 a2, env⟩ rawOut s'.cost hlen).mpr
          ⟨steps, s', hrun, hpc, rfl, rfl⟩
      · dsimp only [rv64TargetMachine, rv64ContractDriver, rawOut, extractRv64Output]
        change (rv64EffectsToCanon? visDecls
          (readEffectsAt cfg.toRelocatableFrame.effectBase s'.mem (s'.getReg .x12).toNat)).map _ = _
        rw [heffs]
        rfl

/-- Exact unconditional `↔` bridge for `rv64Standard16mTarget` (`rv64im_standard_16m`). -/
theorem rv64Standard16m_totalCorrect_iff
    (beh : CanonBehavior) (words : List InstWord) (bound : CostBound)
    (childMap : CanonChildMap := []) :
    TotalCorrectAtTarget rv64Standard16mTarget beh
      (rv64Standard16mTarget.progEnc.encode words) bound childMap ↔
    WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Standard16mFrame beh words bound childMap :=
  rv64_totalCorrect_iff rv64Standard16mConfig beh words bound childMap

/-- Exact unconditional `↔` bridge for `rv64Bulk64mTarget` (`rv64im_bulk_64m`). -/
theorem rv64Bulk64m_totalCorrect_iff
    (beh : CanonBehavior) (words : List InstWord) (bound : CostBound)
    (childMap : CanonChildMap := []) :
    TotalCorrectAtTarget rv64Bulk64mTarget beh
      (rv64Bulk64mTarget.progEnc.encode words) bound childMap ↔
    WrelaCore.Core.Canonical.TotalCorrectRv64 rv64Bulk64mFrame beh words bound childMap :=
  rv64_totalCorrect_iff rv64Bulk64mConfig beh words bound childMap

/-- Universal unconditional `↔` bridge between `WithinBudgetAtTarget` and `WithinBudgetRv64`
    for any `Rv64FrameConfig` synced with `WrelaCore.Core.Canonical`'s target limits. -/
theorem rv64_withinBudget_iff
    (cfg : Rv64FrameConfig)
    (hCodeSync : cfg.maxCodeWords = rv64TargetMaxCodeWords cfg.targetId)
    (hMemSync : cfg.layout.ram.len = rv64TargetMaxMemBytes cfg.targetId)
    (beh : CanonBehavior) (dep : CanonDeploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat) (childMap : CanonChildMap := []) :
    WithinBudgetAtTarget (rv64TargetMachine cfg) beh dep
      ((rv64TargetMachine cfg).progEnc.encode words) bound minN maxN childMap ↔
    (dep.target = cfg.targetId ∧
     WrelaCore.Core.Canonical.WithinBudgetRv64 beh dep words bound minN maxN childMap) := by
  unfold WithinBudgetAtTarget WithinBudgetRv64
  constructor
  · rintro ⟨prog, hdec, hcv, hden, hbv, ⟨hTgt, hAccTgt, hMm, hCodeMem, hExtra⟩,
            hMemLo, hMemHi, hEffCap, hBehEff, hSteps⟩
    obtain ⟨hlen, hprog⟩ := (rv64_decode_encode_iff cfg words prog).mp hdec
    subst prog
    rw [hTgt] at *
    rw [hCodeSync] at hlen
    dsimp only [rv64TargetMachine] at hMemHi
    rw [hMemSync] at hMemHi
    exact ⟨rfl, hcv, hAccTgt, hMm, hden, hbv, hlen, hMemLo, hMemHi, hCodeMem,
           hEffCap, hBehEff, hSteps, hExtra⟩
  · rintro ⟨hTgt, hcv, hAccTgt, hMm, hden, hbv, hlen, hMemLo, hMemHi, hCodeMem,
            hEffCap, hBehEff, hSteps, hExtra⟩
    have hlenCfg : words.length ≤ cfg.maxCodeWords := by
      rw [hCodeSync, ← hTgt]; exact hlen
    have hMemCfg : dep.maxMemBytes ≤ cfg.layout.ram.len := by
      rw [hMemSync, ← hTgt]; exact hMemHi
    refine ⟨words, (rv64_decode_encode_iff cfg words words).mpr ⟨hlenCfg, rfl⟩,
            hcv, hden, hbv, ⟨hTgt, hAccTgt, hMm, hCodeMem, hExtra⟩,
            hMemLo, hMemCfg, hEffCap, hBehEff, hSteps⟩

/-- Exact unconditional `↔` bridge for `WithinBudgetAtTarget rv64Standard16mTarget`
    with `WithinBudgetRv64`. -/
theorem rv64Standard16m_withinBudget_iff
    (beh : CanonBehavior) (dep : CanonDeploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat) (childMap : CanonChildMap := []) :
    WithinBudgetAtTarget rv64Standard16mTarget beh dep
      (rv64Standard16mTarget.progEnc.encode words) bound minN maxN childMap ↔
    (dep.target = "rv64im_standard_16m" ∧
     WrelaCore.Core.Canonical.WithinBudgetRv64 beh dep words bound minN maxN childMap) :=
  rv64_withinBudget_iff rv64Standard16mConfig rfl rfl beh dep words bound minN maxN childMap

/-- Exact unconditional `↔` bridge for `WithinBudgetAtTarget rv64Bulk64mTarget`
    with `WithinBudgetRv64`. -/
theorem rv64Bulk64m_withinBudget_iff
    (beh : CanonBehavior) (dep : CanonDeploy) (words : List InstWord)
    (bound : CostBound) (minN maxN : Nat) (childMap : CanonChildMap := []) :
    WithinBudgetAtTarget rv64Bulk64mTarget beh dep
      (rv64Bulk64mTarget.progEnc.encode words) bound minN maxN childMap ↔
    (dep.target = "rv64im_bulk_64m" ∧
     WrelaCore.Core.Canonical.WithinBudgetRv64 beh dep words bound minN maxN childMap) :=
  rv64_withinBudget_iff rv64Bulk64mConfig rfl rfl beh dep words bound minN maxN childMap

/-- Concrete 1-byte out-of-bounds frame rejection theorem for any `Rv64FrameConfig`:
    a raw frame of `maxFrameBytes + 1` bytes fails `abi.decodeIn`, and a payload of
    `maxFrameBytes - 3` bytes (`+ 4` header = `maxFrameBytes + 1`) fails `abi.encodeIn`. -/
theorem rv64_frame_oob_one_byte_rejected (cfg : Rv64FrameConfig)
    (raw payload : List UInt8)
    (hRaw : raw.length = cfg.layout.maxFrameBytes + 1)
    (hPay : payload.length + 4 = cfg.layout.maxFrameBytes + 1) :
    (rv64TargetMachine cfg).abi.decodeIn raw = none ∧
    (rv64TargetMachine cfg).abi.encodeIn payload = none ∧
    ¬ (rv64TargetMachine cfg).abi.validLogicalIn payload := by
  have hGt : (rv64TargetMachine cfg).abi.maxInBytes <
      (rv64TargetMachine cfg).abi.rawInBytes raw := by
    change cfg.layout.maxFrameBytes < raw.length
    omega
  have hNotFit : ¬ (payload.length + 4 ≤ cfg.layout.maxFrameBytes) := by omega
  refine ⟨(rv64TargetMachine cfg).abi.in_rejects_oversize raw hGt, ?_, hNotFit⟩
  show rv64EncodeFrame cfg.layout.maxFrameBytes payload = none
  unfold rv64EncodeFrame
  simp only [hNotFit, ↓reduceIte]

/-- Concrete 1-byte out-of-bounds code image rejection theorem for any `Rv64FrameConfig`:
    appending 1 trailing byte past any valid canonical code image (including at the exact
    `maxCodeWords` ceiling) causes `progEnc.decode = none` and rejects `TotalCorrectAtTarget`. -/
theorem rv64_code_oob_one_byte_rejected (cfg : Rv64FrameConfig)
    (words : List InstWord) (hlen : words.length ≤ cfg.maxCodeWords) (extraByte : UInt8) :
    let overBytes := (rv64TargetMachine cfg).progEnc.encode words ++ [extraByte]
    (rv64TargetMachine cfg).progEnc.decode overBytes = none ∧
    (∀ beh bound childMap, ¬ TotalCorrectAtTarget (rv64TargetMachine cfg) beh overBytes bound childMap) := by
  intro overBytes
  have hDec := (rv64TargetMachine cfg).progEnc.decode_encode words hlen
  have hNone := (rv64TargetMachine cfg).progEnc.rejects_trailing
    ((rv64TargetMachine cfg).progEnc.encode words) words extraByte [] hDec
  refine ⟨hNone, ?_⟩
  intro beh bound childMap ⟨prog, hBad, _⟩
  rw [hNone] at hBad
  cases hBad

/-- Cross-profile deployment projection rejection: a `rv64im_bulk_64m` deployment target
    cannot pass `WithinBudgetAtTarget rv64Standard16mTarget` (and vice versa). -/
theorem rv64Standard16m_rejects_bulk_deploy_target
    (beh : CanonBehavior) (dep : CanonDeploy) (rawBytes : List UInt8)
    (bound : CostBound) (minN maxN : Nat) (childMap : CanonChildMap := [])
    (hBulk : dep.target = "rv64im_bulk_64m") :
    ¬ WithinBudgetAtTarget rv64Standard16mTarget beh dep rawBytes bound minN maxN childMap := by
  rintro ⟨_, _, _, _, _, ⟨hTgt, _⟩, _⟩
  rw [hBulk] at hTgt
  exact absurd hTgt (by decide)

end WrelaCore.TargetMachine
