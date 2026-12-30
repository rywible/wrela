/-
  WrelaCore.TargetInterface: Pure Target-Neutral Execution, Encoding, Framing,
  Observation, Resource, and Obligation Interfaces (AU-T1).

  Trust & Independence Contract (Contract A / AU-T1):
  - ZERO transitive import of `WrelaCore.Isa.Rv64`, `WrelaCore.Semantics`,
    `WrelaCore.Constitution.Defaults`, `WrelaCore.Constitution.Bridge`, or
    `WrelaCore.Core.Canonical` (zero project imports at all: Lean Prelude only).
  - Houses the six law-carrying generic interfaces:
      1. `MachineSemantics`  (plus `ExecOutcome`)
      2. `ProgramEncoding`
      3. `MemoryLayout`      (plus `MemRegion`, `ValidMemoryLayout`)
      4. `ExternalABI`
      5. `ObservationModel`  (plus `TargetObsEvent`, `TargetObsTrace`)
      6. `ResourceModel`
    plus the driver-parametric `TargetMachine` bundle and the register/PC/linear-memory-free
    `ProgramEntryObsInterface` (with `FrameCodec` and canonical `TargetMachine.toProgramEntryObs`
    projection) capable of describing BOTH G4 ISA instances (RV64, Wasm, WasmSimd,
    WasmSharedRegions) AND non-register combinational dataflow targets.
  - Houses the target-parametric obligations (`TotalCorrectAtTarget`, `WithinBudgetAtTarget`,
    `NonVacuousAtTarget`, `HyperSafeAtTarget`, `HyperSafeAtInterface`,
    `TotalCorrectContractAtTarget`) over `NeutralBehaviorSpec` and `NeutralDeploySpec`.

  Soundness discipline:
    - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
      zero floats.
    - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets`, `WrelaCI`, or
      `WrelaCore.Isa.Rv64`.
-/

namespace WrelaCore.TargetInterface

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
    Every target instance MUST supply proved laws for zero/one/additive step
    composition, halt stability, fuel monotonicity, and determinism under fixed
    external inputs. Makes zero assumptions about registers, PCs, or linear memory. -/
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

/-- Structural loader rejection: any candidate decoder accepting both `bs` and a
    trailing-byte extension `bs ++ (b :: extra)` CANNOT satisfy `ProgramEncoding.rejects_trailing`. -/
theorem programEncoding_rejects_trailing_loader {Prog : Type}
    (candDecode : List UInt8 → Option Prog) (bs : List UInt8) (p q : Prog)
    (b : UInt8) (extra : List UInt8)
    (h1 : candDecode bs = some p)
    (h2 : candDecode (bs ++ (b :: extra)) = some q) :
    ¬ (∀ xs prog hd tl, candDecode xs = some prog → candDecode (xs ++ (hd :: tl)) = none) := by
  intro hLaw
  have hNone := hLaw bs p b extra h1
  rw [h2] at hNone
  cases hNone

/-- Structural entry-mismatch rejection: any candidate decoder accepting `bs` to a program `p`
    violating `entryConsistent p` CANNOT satisfy `ProgramEncoding.decode_entry_consistent`. -/
theorem programEncoding_rejects_entry_mismatch_loader {Prog : Type}
    (candDecode : List UInt8 → Option Prog) (entryConsistent : Prog → Prop)
    (bs : List UInt8) (p : Prog)
    (hDec : candDecode bs = some p)
    (hBadEntry : ¬ entryConsistent p) :
    ¬ (∀ xs prog, candDecode xs = some prog → entryConsistent prog) :=
  fun hLaw => hBadEntry (hLaw bs p hDec)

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

end MemoryLayout

/-- Law-carrying bundle pairing a `MemoryLayout` with its validity proof. -/
structure ValidMemoryLayout where
  layout : MemoryLayout
  valid  : layout.Valid

/-! ============================================================================
    Section 4: Interface 4 — `ExternalABI` & Memory-Free `FrameCodec`
    ============================================================================ -/

/-- Minimal deterministic bounded I/O framing interface (`FrameCodec`) without any
    assumption of linear RAM addresses, mutable state segments, or checkpoints.
    Directly instantiable by both register/linear-memory ISAs (via `ExternalABI.toFrameCodec`)
    and non-register combinational dataflow targets. -/
structure FrameCodec (LogicalIn LogicalOut RawIn RawOut : Type) where
  framingId           : String
  maxInBytes          : Nat
  maxOutBytes         : Nat
  validLogicalIn      : LogicalIn → Prop
  validLogicalOut     : LogicalOut → Prop
  encodeIn            : LogicalIn → Option RawIn
  decodeIn            : RawIn → Option LogicalIn
  rawInBytes          : RawIn → Nat
  encodeOut           : LogicalOut → Option RawOut
  decodeOut           : RawOut → Option LogicalOut
  rawOutBytes         : RawOut → Nat
  maxInBytes_pos      : 0 < maxInBytes
  maxOutBytes_pos     : 0 < maxOutBytes
  in_total            : ∀ x, validLogicalIn x → (encodeIn x).isSome = true
  out_total           : ∀ y, validLogicalOut y → (encodeOut y).isSome = true
  in_roundtrip        : ∀ x raw, validLogicalIn x → encodeIn x = some raw →
                          rawInBytes raw ≤ maxInBytes ∧ decodeIn raw = some x
  in_rejects_oversize : ∀ raw, maxInBytes < rawInBytes raw → decodeIn raw = none
  decodeIn_valid      : ∀ raw x, decodeIn raw = some x → validLogicalIn x
  out_roundtrip       : ∀ y raw, validLogicalOut y → encodeOut y = some raw →
                          rawOutBytes raw ≤ maxOutBytes ∧ decodeOut raw = some y
  out_rejects_oversize : ∀ raw, maxOutBytes < rawOutBytes raw → decodeOut raw = none
  decodeOut_valid     : ∀ raw y, decodeOut raw = some y → validLogicalOut y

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

/-- Forgetful projection from a full `ExternalABI` to its memory-free `FrameCodec`. -/
def ExternalABI.toFrameCodec
    {LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff : Type}
    (abi : ExternalABI LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff) :
    FrameCodec LogicalIn LogicalOut RawIn RawOut where
  framingId            := abi.abiId
  maxInBytes           := abi.maxInBytes
  maxOutBytes          := abi.maxOutBytes
  validLogicalIn       := abi.validLogicalIn
  validLogicalOut      := abi.validLogicalOut
  encodeIn             := abi.encodeIn
  decodeIn             := abi.decodeIn
  rawInBytes           := abi.rawInBytes
  encodeOut            := abi.encodeOut
  decodeOut            := abi.decodeOut
  rawOutBytes          := abi.rawOutBytes
  maxInBytes_pos       := abi.maxInBytes_pos
  maxOutBytes_pos      := abi.maxOutBytes_pos
  in_total             := abi.in_total
  out_total            := abi.out_total
  in_roundtrip         := abi.in_roundtrip
  in_rejects_oversize  := abi.in_rejects_oversize
  decodeIn_valid       := abi.decodeIn_valid
  out_roundtrip        := abi.out_roundtrip
  out_rejects_oversize := abi.out_rejects_oversize
  decodeOut_valid      := abi.decodeOut_valid

/-! ============================================================================
    Section 5: Interface 5 — `ObservationModel` (Single Observed Execution)
    ============================================================================ -/

/-- Target-parametric per-step side-channel & architectural observation event covering
    control decisions, actual touched byte ranges `(base, len)` (or stage/port extents),
    variable-latency operands, traps, and declared per-step cost. -/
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
    Tags cost interpretation per target so distinct target cost models are never
    conflated as interchangeable wall-clock units. -/
structure ResourceModel (Cost Budget : Type) where
  costModelId       : String
  zero              : Cost
  add               : Cost → Cost → Cost
  le                : Cost → Cost → Prop
  budgetValid       : Budget → Prop
  budgetEval        : Budget → Nat → Cost
  withinBudget      : Budget → Nat → Cost → Prop
  /-- Associativity of cost accumulation. -/
  add_assoc         : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Left identity of zero cost. -/
  zero_add          : ∀ a, add zero a = a
  /-- Right identity of zero cost. -/
  add_zero          : ∀ a, add a zero = a
  /-- Reflexivity of cost partial order. -/
  le_refl           : ∀ a, le a a
  /-- Transitivity of cost partial order. -/
  le_trans          : ∀ a b c, le a b → le b c → le a c
  /-- Monotonicity of cost addition. -/
  cost_monotone     : ∀ a b c d, le a c → le b d → le (add a b) (add c d)
  /-- Non-negativity / non-decreasing accumulation law. -/
  le_add_right      : ∀ a b, le a (add a b)
  /-- Downward closure of budget compliance under `le`. -/
  withinBudget_mono : ∀ b n c1 c2, le c1 c2 → withinBudget b n c2 → withinBudget b n c1

/-! ============================================================================
    Section 7: Driver-Parametric `TargetMachine` & Register-Free `ProgramEntryObsInterface`
    ============================================================================ -/

/-- Complete open, target-parametric `TargetMachine` assembly combining all six
    law-carrying interfaces, layout-ABI compatibility proofs, and an open `Driver`
    slot (zero dependency on any ISA, canonical AST, or closed architecture enum). -/
structure TargetMachine
    (State Prog Input Output Cost Budget Obs : Type)
    (LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver : Type) where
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
  driver        : Driver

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

/-- Target-independent program / designated-entry / observation / framing / resource
    interface (`ProgramEntryObsInterface`).
    Does NOT assume registers, PCs, stack pointers, or linear instruction/RAM memory,
    enabling both G4 ISA instances (`TargetMachine.toProgramEntryObs`) and non-register
    combinational dataflow targets (`WrelaTargets.Isa.DataflowWitness`) to satisfy the
    exact same neutral obligation interface. -/
structure ProgramEntryObsInterface
    (State Prog Entry Input Output Cost Budget Obs LogicalIn LogicalOut RawIn RawOut : Type) where
  targetId               : String
  entryOf                : Prog → Entry
  validEntry             : Prog → Entry → Prop
  sem                    : MachineSemantics State Prog Input Output Cost
  progEnc                : ProgramEncoding Prog
  /-- Every canonically decoded program has a valid designated entry point. -/
  entry_consistent_sound : ∀ bs p, progEnc.decode bs = some p → validEntry p (entryOf p)
  framing                : FrameCodec LogicalIn LogicalOut RawIn RawOut
  obs                    : ObservationModel State Prog Input Output Cost Obs sem
  res                    : ResourceModel Cost Budget

/-- Canonical projection embedding ANY G4 `TargetMachine` (RV64, Wasm, WasmSimd,
    WasmSharedRegions) into `ProgramEntryObsInterface`. -/
def TargetMachine.toProgramEntryObs
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver)
    (entryOf : Prog → Entry)
    (validEntry : Prog → Entry → Prop)
    (hEntry : ∀ bs p, tm.progEnc.decode bs = some p → validEntry p (entryOf p)) :
    ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut where
  targetId               := tm.targetId
  entryOf                := entryOf
  validEntry             := validEntry
  sem                    := tm.sem
  progEnc                := tm.progEnc
  entry_consistent_sound := hEntry
  framing                := tm.abi.toFrameCodec
  obs                    := tm.obs
  res                    := tm.res

/-! ============================================================================
    Section 8: Target-Neutral Specifications & Parametric Obligations
    ============================================================================ -/

/-- Pure target- and language-independent relational behavioral specification
    (zero ISA, register, PC, linear-memory, or canonical-AST assumptions). -/
structure NeutralBehaviorSpec (S I Res Eff : Type) where
  init : S → Prop
  inv  : S → Prop
  dom  : S → I → Prop
  step : S → I → S → Res → List Eff → Prop

/-- Pure target- and language-independent deployment budget specification. -/
structure NeutralDeploySpec (Prog Budget : Type) where
  checkerVersion  : Nat
  expectedVersion : Nat
  acceptsProg     : Prog → Prop
  stepCeiling     : Nat → Nat
  budgetSteps     : Budget → Nat → Nat

/-- Target-neutral total correctness obligation directly over `ProgramEntryObsInterface`
    (`TotalCorrectAtTarget`): binds exact canonical decoding, designated entry validity,
    resource budget validity, deterministic halting execution, budget compliance, and
    exact relational output/state/effect preservation across all admissible inputs. -/
def TotalCorrectAtTarget
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut RawIn RawOut Env S I Res Eff : Type}
    (iface : ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut)
    (spec : NeutralBehaviorSpec S I Res Eff)
    (toTargetIn : S → I → Env → Input)
    (fromTargetOut : Output → Option (S × Res × List Eff))
    (sizeOf : S → I → Nat)
    (rawBytes : List UInt8) (bound : Budget) : Prop :=
  ∃ prog,
    iface.progEnc.decode rawBytes = some prog ∧
    iface.validEntry prog (iface.entryOf prog) ∧
    iface.res.budgetValid bound ∧
    ∀ (s : S) (i : I) (env : Env),
      spec.inv s → spec.dom s i →
      ∃ rawOut cost s' out effs,
        iface.sem.exec prog (toTargetIn s i env) (.haltOk rawOut cost) ∧
        iface.res.withinBudget bound (sizeOf s i) cost ∧
        fromTargetOut rawOut = some (s', out, effs) ∧
        spec.inv s' ∧
        spec.step s i s' out effs

/-- Direct target-parametric correctness obligation for a `TargetInterface.TargetMachine`
    against a `NeutralBehaviorSpec`. -/
def TotalCorrectContractAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver
     Env S I Res Eff : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver)
    (spec : NeutralBehaviorSpec S I Res Eff)
    (toTargetIn : S → I → Env → Input)
    (fromTargetOut : Output → Option (S × Res × List Eff))
    (sizeOf : S → I → Nat)
    (rawBytes : List UInt8) (bound : Budget) : Prop :=
  ∃ prog,
    tm.progEnc.decode rawBytes = some prog ∧
    tm.res.budgetValid bound ∧
    ∀ (s : S) (i : I) (env : Env),
      spec.inv s → spec.dom s i →
      ∃ rawOut cost s' out effs,
        tm.sem.exec prog (toTargetIn s i env) (.haltOk rawOut cost) ∧
        tm.res.withinBudget bound (sizeOf s i) cost ∧
        fromTargetOut rawOut = some (s', out, effs) ∧
        spec.inv s' ∧
        spec.step s i s' out effs

/-- Exact equivalence between `TotalCorrectContractAtTarget` on a `TargetMachine` and
    `TotalCorrectAtTarget` on its `ProgramEntryObsInterface` projection. -/
theorem totalCorrectContractAtTarget_iff_interface
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver
     Env S I Res Eff : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver)
    (entryOf : Prog → Entry) (validEntry : Prog → Entry → Prop)
    (hEntry : ∀ bs p, tm.progEnc.decode bs = some p → validEntry p (entryOf p))
    (spec : NeutralBehaviorSpec S I Res Eff)
    (toTargetIn : S → I → Env → Input)
    (fromTargetOut : Output → Option (S × Res × List Eff))
    (sizeOf : S → I → Nat)
    (rawBytes : List UInt8) (bound : Budget) :
    TotalCorrectContractAtTarget tm spec toTargetIn fromTargetOut sizeOf rawBytes bound ↔
    TotalCorrectAtTarget (tm.toProgramEntryObs entryOf validEntry hEntry)
      spec toTargetIn fromTargetOut sizeOf rawBytes bound := by
  constructor
  · rintro ⟨prog, hdec, hbv, hall⟩
    exact ⟨prog, hdec, hEntry rawBytes prog hdec, hbv, hall⟩
  · rintro ⟨prog, hdec, _, hbv, hall⟩
    exact ⟨prog, hdec, hbv, hall⟩

/-- Target-neutral deployment budget compliance obligation over `ProgramEntryObsInterface`. -/
def WithinBudgetAtTarget
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut RawIn RawOut : Type}
    (iface : ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut)
    (dep : NeutralDeploySpec Prog Budget)
    (rawBytes : List UInt8) (bound : Budget) (minN maxN : Nat) : Prop :=
  ∃ prog,
    iface.progEnc.decode rawBytes = some prog ∧
    iface.validEntry prog (iface.entryOf prog) ∧
    dep.checkerVersion = dep.expectedVersion ∧
    iface.res.budgetValid bound ∧
    dep.acceptsProg prog ∧
    (∀ n, minN ≤ n → n ≤ maxN → dep.budgetSteps bound n ≤ dep.stepCeiling n)

/-- Target-neutral non-vacuity obligation over `ProgramEntryObsInterface` and
    `NeutralBehaviorSpec`: requires an inhabited valid initial invariant state AND at
    least one admissible legal transition witness. -/
def NonVacuousAtTarget
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut RawIn RawOut S I Res Eff : Type}
    (_iface : ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut)
    (spec : NeutralBehaviorSpec S I Res Eff) : Prop :=
  (∃ s0, spec.init s0 ∧ spec.inv s0) ∧
  (∃ s i s' out effs, spec.init s ∧ spec.inv s ∧ spec.dom s i ∧
    spec.inv s' ∧ spec.step s i s' out effs)

/-- Non-vacuity is strictly target-independent across any two `ProgramEntryObsInterface`s
    (including across register-based ISAs and non-register combinational dataflow). -/
theorem nonVacuousAtTarget_target_independent
    {S1 P1 En1 I1 O1 C1 B1 Ob1 LI1 LO1 RI1 RO1 : Type}
    {S2 P2 En2 I2 O2 C2 B2 Ob2 LI2 LO2 RI2 RO2 : Type}
    {S I Res Eff : Type}
    (iface1 : ProgramEntryObsInterface S1 P1 En1 I1 O1 C1 B1 Ob1 LI1 LO1 RI1 RO1)
    (iface2 : ProgramEntryObsInterface S2 P2 En2 I2 O2 C2 B2 Ob2 LI2 LO2 RI2 RO2)
    (spec : NeutralBehaviorSpec S I Res Eff) :
    NonVacuousAtTarget iface1 spec ↔ NonVacuousAtTarget iface2 spec :=
  Iff.rfl

/-- Target-parametric termination-sensitive paired-run declassifying noninterference
    directly under `obs : ObservationModel` over `TargetMachine` (`HyperSafeAtTarget`),
    generalized over ALL five `ExecOutcome` variants (`.haltOk`, `.haltReject`, `.fault`,
    `.timeout`, `.diverge`). -/
def HyperSafeAtTarget
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver : Type}
    (tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver)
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
    `ExecOutcome` variants under ordinary `tm.sem.exec` and `tm.sem.execFuel`. -/
theorem hyperSafeAtTarget_implies_exec_eq
    {State Prog Input Output Cost Budget Obs
     LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver
     PubOut Decl : Type}
    {tm : TargetMachine State Prog Input Output Cost Budget Obs
      LogicalIn LogicalOut LogicalState LogicalEff RawIn RawOut RawState RawEff Driver}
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

/-- General paired-run noninterference obligation directly over `ProgramEntryObsInterface`
    (covering both register ISAs and non-register combinational dataflow). -/
def HyperSafeAtInterface
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut RawIn RawOut PubOut Decl : Type}
    (iface : ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut)
    (rawBytes : List UInt8)
    (domain : Input → Prop)
    (publicEq : Input → Input → Prop)
    (declassify : Input → Decl)
    (pubOutOf : Output → PubOut) : Prop :=
  ∃ prog,
    iface.progEnc.decode rawBytes = some prog ∧
    (∀ in1 in2 o1 obs1,
      domain in1 → domain in2 →
      publicEq in1 in2 →
      declassify in1 = declassify in2 →
      iface.obs.execObs prog in1 o1 obs1 →
      ∃ o2 obs2,
        iface.obs.execObs prog in2 o2 obs2 ∧
        o1.mapOutput pubOutOf = o2.mapOutput pubOutOf ∧
        obs1 = obs2) ∧
    (∀ k in1 in2,
      domain in1 → domain in2 →
      publicEq in1 in2 →
      declassify in1 = declassify in2 →
      let r1 := iface.obs.execFuelObs k prog in1
      let r2 := iface.obs.execFuelObs k prog in2
      r1.1.mapOutput pubOutOf = r2.1.mapOutput pubOutOf ∧
      r1.2 = r2.2)

/-- Structural rejection: any artifact rejected by `iface.progEnc.decode` cannot satisfy
    `TotalCorrectAtTarget`. -/
theorem totalCorrectAtTarget_rejects_bad_decode
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut RawIn RawOut Env S I Res Eff : Type}
    (iface : ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut)
    (spec : NeutralBehaviorSpec S I Res Eff)
    (toTargetIn : S → I → Env → Input)
    (fromTargetOut : Output → Option (S × Res × List Eff))
    (sizeOf : S → I → Nat)
    (rawBytes : List UInt8) (bound : Budget)
    (hNone : iface.progEnc.decode rawBytes = none) :
    ¬ TotalCorrectAtTarget iface spec toTargetIn fromTargetOut sizeOf rawBytes bound := by
  rintro ⟨prog, hDec, _⟩
  rw [hNone] at hDec
  cases hDec

/-- Structural rejection: if a decoded program executes deterministically on an admissible
    `(s, i, env)` to a concrete output `badOut` whose projection violates `spec.step`, then
    it CANNOT satisfy `TotalCorrectAtTarget` for ANY budget. -/
theorem totalCorrectAtTarget_rejects_output_mismatch
    {State Prog Entry Input Output Cost Budget Obs
     LogicalIn LogicalOut RawIn RawOut Env S I Res Eff : Type}
    (iface : ProgramEntryObsInterface State Prog Entry Input Output Cost Budget Obs
      LogicalIn LogicalOut RawIn RawOut)
    (spec : NeutralBehaviorSpec S I Res Eff)
    (toTargetIn : S → I → Env → Input)
    (fromTargetOut : Output → Option (S × Res × List Eff))
    (sizeOf : S → I → Nat)
    (rawBytes : List UInt8) (prog : Prog) (bound : Budget)
    (s : S) (i : I) (env : Env) (badOut : Output) (badCost : Cost)
    (hDec : iface.progEnc.decode rawBytes = some prog)
    (hInv : spec.inv s) (hDom : spec.dom s i)
    (hExec : iface.sem.exec prog (toTargetIn s i env) (.haltOk badOut badCost))
    (hReject : ∀ s' out effs, fromTargetOut badOut = some (s', out, effs) →
      ¬ spec.step s i s' out effs) :
    ¬ TotalCorrectAtTarget iface spec toTargetIn fromTargetOut sizeOf rawBytes bound := by
  rintro ⟨prog', hDec', _, _, hall⟩
  rw [hDec] at hDec'
  injection hDec' with hEq
  subst hEq
  obtain ⟨rawOut, cost, s', out, effs, hExec', _, hFrom, _, hStep⟩ := hall s i env hInv hDom
  have hDet := iface.sem.exec_deterministic prog (toTargetIn s i env) _ _ hExec hExec'
  injection hDet with hOutEq _
  subst hOutEq
  exact hReject s' out effs hFrom hStep

end WrelaCore.TargetInterface
