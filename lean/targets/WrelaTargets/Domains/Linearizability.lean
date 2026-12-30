/-
  WrelaTargets.Domains.Linearizability: Tier 0B linearizability, step-to-history
  correspondence, schedule-sample separation, and bounded concurrent register
  witness (AU-R2).

  Provides:
  1. `Linearizable` with explicit completion of pending calls (preserving every
     committed pending obligation across crash cuts — never silently dropping a
     committed call!) and explicit sequential witness matching real-time and
     crash-commit precedence (`precedes` / `happensBefore`).
  2. Generic concrete step-to-history correspondence (`ExecSteps`,
     `StepTraceToHistory`) connecting multi-step concurrent execution traces to
     emitted `History` and universal `Linearizable` theorems.
  3. Strict mathematical separation between finite schedule samples
     (`ScheduleSample`) and universal linearizability (`Linearizable`), proved
     via `scheduleSample_not_implies_linearizable`.
  4. Bounded concurrent multi-key versioned register (`BoundedReg`) supporting
     `read`, `write`, and versioned `cas`, arbitrary overlapping clients (>= 2),
     disjoint owners for independent keys (`OwnerId = op.keyOf`), contended
     same-key serialization, bounded internal scrub steps (`WFStutter`), and
     durable crash/recovery cuts preserving committed pending calls:
     - `concReg_stepTraceToHistory`: universal `Linearizable` theorem for ALL
       reachable concurrent traces.
     - `concReg_refines_absReg`: `TotalRefinementJudgment` connecting the
       bounded register implementation to the abstract sequential register.
     - `concReg_disjoint_keys_local`: disjoint-owner locality across independent
       keys via `WrelaCore.Refinement.disjoint_owner_locality`.
     - `concReg_same_key_serialized`: contended same-key calls serialize with
       monotonic version progression.

  Architectural invariants:
  - Tier 0B (`WrelaTargets`) plugin: imports ONLY `WrelaCore.Refinement.Histories`
    (ZERO transitive imports of `WrelaCore.Isa.Rv64` or `WrelaCI`).
  - Soundness discipline: strictly `{propext, Quot.sound, Classical.choice}`;
    zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`,
    `partial`, `implemented_by`, or floats.
-/
import WrelaCore.Refinement.Histories

namespace WrelaTargets.Domains.Linearizability

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement

/-! ============================================================================
    1. Linearizability, Step-to-History Correspondence & Schedule Samples
    ============================================================================ -/

/-- Abstract sequential specification predicate over sequential call histories. -/
abbrev SeqSpec (Op Res : Type) := SeqHistory Op Res → Prop

/-- Linearizability of a concurrent history `h` against sequential specification `spec`:
    requires `WellFormedHistory h`, an explicit pending-call completion `hComp`
    preserving EVERY completed call and EVERY committed pending obligation across
    crash cuts, and a sequential witness `seq` satisfying `spec seq` and respecting
    both real-time precedence (`precedes`) and crash-commit order (`crashPrecedes`). -/
def Linearizable {Op Res : Type} (spec : SeqSpec Op Res) (h : History Op Res) : Prop :=
  HistoryLinearizable spec h

/-- Multi-step concrete execution relation for a concurrent transition system. -/
inductive ExecSteps {State Action : Type} (step : State → Action → State → Prop) :
    State → List Action → State → Prop where
  | nil (s : State) : ExecSteps step s [] s
  | cons {s s1 s2 : State} {a : Action} {rest : List Action} :
      step s a s1 → ExecSteps step s1 rest s2 → ExecSteps step s (a :: rest) s2

/-- Concrete step-to-history correspondence: EVERY reachable finite execution trace
    of `(init, step)` emits a well-formed history via `emitEvent` that universally
    satisfies `Linearizable spec`. -/
structure StepTraceToHistory {State Action Op Res : Type}
    (init : State → Prop)
    (step : State → Action → State → Prop)
    (emitEvent : Action → Option (HistoryEvent Op Res))
    (spec : SeqSpec Op Res) : Prop where
  trace_wellFormed   : ∀ s0 acts sFin, init s0 → ExecSteps step s0 acts sFin →
    WellFormedHistory (acts.filterMap emitEvent)
  trace_linearizable : ∀ s0 acts sFin, init s0 → ExecSteps step s0 acts sFin →
    Linearizable spec (acts.filterMap emitEvent)

/-- A single finite concrete schedule sample (explicitly distinct from the universal
    `StepTraceToHistory` / `Linearizable` theorem!). Passing a `ScheduleSample`
    verifies only one observed execution, NEVER all interleavings. -/
structure ScheduleSample (Action Op Res : Type) where
  label           : String
  actions         : List Action
  observedHistory : History Op Res
  witnessSeq      : SeqHistory Op Res
  deriving DecidableEq, BEq, Repr

/-- Validity of a single finite `ScheduleSample` against a concrete step system. -/
def ScheduleSample.validFor {State Action Op Res : Type}
    (init : State → Prop) (step : State → Action → State → Prop)
    (emitEvent : Action → Option (HistoryEvent Op Res))
    (spec : SeqSpec Op Res) (sample : ScheduleSample Action Op Res) : Prop :=
  (∃ s0 sFin, init s0 ∧ ExecSteps step s0 sample.actions sFin) ∧
  sample.actions.filterMap emitEvent = sample.observedHistory ∧
  WellFormedHistory sample.observedHistory ∧
  ∃ hComp, CompletedHistoryExt sample.observedHistory hComp sample.witnessSeq ∧
    spec sample.witnessSeq

/-- Accessor: any `Linearizable` history is `WellFormedHistory`. -/
theorem Linearizable.wellFormed {Op Res : Type} {spec : SeqSpec Op Res} {h : History Op Res}
    (hl : Linearizable spec h) : WellFormedHistory h := hl.1

/-- Accessor: any `Linearizable` history respects real-time `precedes` on its witness. -/
theorem Linearizable.respects_precedes {Op Res : Type} {spec : SeqSpec Op Res}
    {h : History Op Res} (hl : Linearizable spec h) :
    ∃ hComp seq, CompletedHistoryExt h hComp seq ∧ spec seq ∧
      ∀ c1 c2, c1 ∈ seq.map (·.callId) → c2 ∈ seq.map (·.callId) →
        precedes h c1 c2 → SeqBefore seq c1 c2 := by
  obtain ⟨_, hComp, seq, hex, hsp⟩ := hl
  obtain ⟨suf, rfl, _⟩ := hex.extends_h
  refine ⟨h ++ suf, seq, hex, hsp, fun c1 c2 hc1 hc2 hp => ?_⟩
  exact hex.respects_order c1 c2 hc1 hc2 (Or.inl (precedes_append_left hp))

/-- Accessor: any `Linearizable` witness preserves every committed pending obligation
    recorded at any `crashCut` (never silently dropping committed pending work). -/
theorem Linearizable.preserves_committed_pending {Op Res : Type} {spec : SeqSpec Op Res}
    {h : History Op Res} (hl : Linearizable spec h) :
    ∃ hComp seq, CompletedHistoryExt h hComp seq ∧ spec seq ∧
      ∀ c ∈ committedPendingIds h, ∃ e ∈ seq, e.callId = c := by
  obtain ⟨_, hComp, seq, hex, hsp⟩ := hl
  exact ⟨hComp, seq, hex, hsp, hex.covers_committed_pending⟩

/-- Disjoint-owner locality lift for `Linearizable` directly reusing Tier 0A
    `WrelaCore.Refinement.disjoint_owner_locality`. -/
theorem Linearizable.of_disjoint_owners {Op Res : Type}
    {ow1 ow2 : OwnerId} (hne : ow1 ≠ ow2)
    {spec1 spec2 : SeqSpec Op Res} {h : History Op Res}
    (hw : WellFormedHistory h)
    (hpart : ∀ ev ∈ h, ev.ownerOf = ow1 ∨ ev.ownerOf = ow2)
    (hlin1 : Linearizable spec1 (filterOwner ow1 h))
    (hlin2 : Linearizable spec2 (filterOwner ow2 h)) :
    Linearizable
      (fun seq =>
        spec1 (seq.filter (fun e => e.owner == ow1)) ∧
        spec2 (seq.filter (fun e => e.owner == ow2))) h :=
  disjoint_owner_locality hne hw hpart hlin1 hlin2

/-! ============================================================================
    2. Abstract Bounded Multi-Key Versioned Register Specification
    ============================================================================ -/

/-- Single versioned register cell `(val, ver)` with monotonic write/CAS version. -/
structure RegCell where
  val : Nat
  ver : Nat
  deriving DecidableEq, BEq, Repr

/-- Register operations targeting a bounded key `key` (`OwnerId = key`). -/
inductive RegOp where
  | read  (key : Nat)
  | write (key : Nat) (val : Nat)
  | cas   (key : Nat) (expectedVer : Nat) (newVal : Nat)
  deriving DecidableEq, BEq, Repr

/-- Key (and disjoint owner ID) targeted by a register operation. -/
def RegOp.keyOf : RegOp → Nat
  | .read k      => k
  | .write k _   => k
  | .cas k _ _   => k

/-- Register operation result carrying exact read value/version or CAS version outcome. -/
inductive RegRes where
  | readVal (val : Nat) (ver : Nat)
  | wrote   (newVer : Nat)
  | casOk   (newVer : Nat)
  | casFail (curVal : Nat) (curVer : Nat)
  deriving DecidableEq, BEq, Repr

/-- Bounded rejection reasons for out-of-domain register requests. -/
inductive RegErr where
  | invalidKey
  | valueOutOfRange
  deriving DecidableEq, BEq, Repr

/-- Abstract multi-key register bank mapping each key to its versioned cell. -/
abbrev RegState := Nat → RegCell

/-- Initial register bank: all keys start at value `0`, version `0`. -/
def initRegState : RegState := fun _ => ⟨0, 0⟩

/-- Legal input domain for a `K`-key register bounded by `maxVal`. -/
def absRegDom (K maxVal : Nat) : RegOp → Prop
  | .read k      => k < K
  | .write k v   => k < K ∧ v ≤ maxVal
  | .cas k _ v   => k < K ∧ v ≤ maxVal

/-- Atomic sequential semantics of `read`, `write`, and versioned `cas`. -/
def absRegEval (st : RegState) : RegOp → RegState × RegRes
  | .read k => (st, .readVal (st k).val (st k).ver)
  | .write k v =>
    (fun k' => if k' = k then ⟨v, (st k).ver + 1⟩ else st k',
     .wrote ((st k).ver + 1))
  | .cas k expVer newVal =>
    if (st k).ver = expVer then
      (fun k' => if k' = k then ⟨newVal, (st k).ver + 1⟩ else st k',
       .casOk ((st k).ver + 1))
    else
      (st, .casFail (st k).val (st k).ver)

/-- Inductive sequential execution relation for the abstract bounded register. -/
inductive AbsRegSeqExec (K maxVal : Nat) :
    RegState → SeqHistory RegOp RegRes → RegState → Prop where
  | nil (st : RegState) : AbsRegSeqExec K maxVal st [] st
  | cons {st stFin : RegState} {call : SeqCall RegOp RegRes} {rest : SeqHistory RegOp RegRes} :
      call.owner = call.op.keyOf →
      absRegDom K maxVal call.op →
      (absRegEval st call.op).2 = call.res →
      AbsRegSeqExec K maxVal (absRegEval st call.op).1 rest stFin →
      AbsRegSeqExec K maxVal st (call :: rest) stFin

/-- Sequential specification of a `K`-key register bounded by `maxVal`. -/
def absRegSeqSpec (K maxVal : Nat) : SeqSpec RegOp RegRes :=
  fun seq => ∃ stFin, AbsRegSeqExec K maxVal initRegState seq stFin

/-- Untouched-key framing of `absRegEval`: operating on `op.keyOf` leaves every
    distinct key `k' ≠ op.keyOf` untouched. -/
theorem absRegEval_other_key (st : RegState) (op : RegOp) {k' : Nat}
    (hne : k' ≠ op.keyOf) : (absRegEval st op).1 k' = st k' := by
  cases op with
  | read k => rfl
  | write k v =>
    simp only [absRegEval, RegOp.keyOf] at hne ⊢
    simp [hne]
  | cas k expV newV =>
    simp only [absRegEval, RegOp.keyOf] at hne ⊢
    split <;> simp [hne]

/-- Version monotonicity of `absRegEval`: every operation preserves or increments
    each key's version number. -/
theorem absRegEval_ver_mono (st : RegState) (op : RegOp) (k : Nat) :
    (st k).ver ≤ ((absRegEval st op).1 k).ver := by
  cases op with
  | read k0 => exact Nat.le_refl _
  | write k0 v =>
    simp only [absRegEval]
    by_cases h : k = k0
    · subst h; simp
    · simp [h]
  | cas k0 expV newV =>
    simp only [absRegEval]
    split
    · by_cases h : k = k0
      · subst h; simp
      · simp [h]
    · exact Nat.le_refl _

/-- Value bound preservation of `absRegEval`: every in-domain step keeps all keys `≤ maxVal`. -/
theorem absRegEval_val_bounded {K maxVal : Nat} {st : RegState} {op : RegOp}
    (hb : ∀ k, (st k).val ≤ maxVal) (hdom : absRegDom K maxVal op) (k : Nat) :
    ((absRegEval st op).1 k).val ≤ maxVal := by
  cases op with
  | read k0 => exact hb k
  | write k0 v =>
    simp only [absRegEval]
    by_cases h : k = k0
    · subst h; simp [hdom.2]
    · simp [h, hb k]
  | cas k0 expV newV =>
    simp only [absRegEval]
    split
    · by_cases h : k = k0
      · subst h; simp [hdom.2]
      · simp [h, hb k]
    · exact hb k

/-- Single-step append lemma for `AbsRegSeqExec`. -/
theorem AbsRegSeqExec.snoc {K maxVal : Nat} {st0 st1 : RegState}
    {seq : SeqHistory RegOp RegRes} {call : SeqCall RegOp RegRes}
    (hpre : AbsRegSeqExec K maxVal st0 seq st1)
    (hown : call.owner = call.op.keyOf)
    (hdom : absRegDom K maxVal call.op)
    (hres : (absRegEval st1 call.op).2 = call.res) :
    AbsRegSeqExec K maxVal st0 (seq ++ [call]) (absRegEval st1 call.op).1 := by
  induction hpre with
  | nil st =>
    exact AbsRegSeqExec.cons hown hdom hres (AbsRegSeqExec.nil _)
  | cons ho hd hr _ ih =>
    exact AbsRegSeqExec.cons ho hd hr (ih hres)

/-- Per-key projection of `AbsRegSeqExec`: filtering a sequential register witness
    to a single key `k` yields an exact valid sequential execution for key `k`! -/
theorem absRegSeqExec_filterKey {K maxVal : Nat} (k : Nat) :
    ∀ {st0 stFin : RegState} {seq : SeqHistory RegOp RegRes},
      AbsRegSeqExec K maxVal st0 seq stFin →
      ∃ stFinK, stFinK k = stFin k ∧
        AbsRegSeqExec K maxVal (fun j => if j = k then st0 k else ⟨0, 0⟩)
          (seq.filter (fun e => e.owner == k)) stFinK := by
  intro st0 stFin seq hex
  induction hex with
  | nil st =>
    exact ⟨fun j => if j = k then st k else ⟨0, 0⟩, by simp, AbsRegSeqExec.nil _⟩
  | @cons st stFin call rest hown hdom hres htail ih =>
    obtain ⟨stFinK, hEqK, hExecK⟩ := ih
    simp only [List.filter_cons]
    by_cases hck : call.owner = k
    · have hkey : call.op.keyOf = k := hown.symm.trans hck
      have hbeq : (call.owner == k) = true := by simp [hck]
      simp only [hbeq, ↓reduceIte]
      have hevalRes : (absRegEval (fun j => if j = k then st k else ⟨0, 0⟩) call.op).2 = call.res := by
        rw [← hres]
        cases hop : call.op with
        | read k0 =>
          have hk0 : k0 = k := by simpa [hop, RegOp.keyOf] using hkey
          subst hk0; simp [absRegEval]
        | write k0 v =>
          have hk0 : k0 = k := by simpa [hop, RegOp.keyOf] using hkey
          subst hk0; simp [absRegEval]
        | cas k0 expV newV =>
          have hk0 : k0 = k := by simpa [hop, RegOp.keyOf] using hkey
          subst hk0
          by_cases hcond : (st k0).ver = expV <;> simp [absRegEval, hcond]
      have hevalSt :
          (absRegEval (fun j => if j = k then st k else ⟨0, 0⟩) call.op).1 =
          (fun j => if j = k then (absRegEval st call.op).1 k else ⟨0, 0⟩) := by
        funext j
        cases hop : call.op with
        | read k0 =>
          have hk0 : k0 = k := by simpa [hop, RegOp.keyOf] using hkey
          subst hk0; by_cases hj : j = k0 <;> simp [absRegEval, hj]
        | write k0 v =>
          have hk0 : k0 = k := by simpa [hop, RegOp.keyOf] using hkey
          subst hk0; by_cases hj : j = k0 <;> simp [absRegEval, hj]
        | cas k0 expV newV =>
          have hk0 : k0 = k := by simpa [hop, RegOp.keyOf] using hkey
          subst hk0
          by_cases hcond : (st k0).ver = expV <;> by_cases hj : j = k0 <;> simp [absRegEval, hcond, hj]
      refine ⟨stFinK, hEqK, AbsRegSeqExec.cons hown hdom hevalRes ?_⟩
      rw [hevalSt]
      exact hExecK
    · have hbf : (call.owner == k) = false := beq_false_of_ne hck
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ call.op.keyOf := fun heq => hck (hown.trans heq.symm)
      have hsame : (absRegEval st call.op).1 k = st k := absRegEval_other_key st call.op hne
      rw [hsame] at hExecK
      exact ⟨stFinK, hEqK, hExecK⟩

/-- Recomposition of two disjoint keys (`k0 = 0`, `k1 = 1`): any interleaving `seq`
    whose key-0 calls are valid and key-1 calls are valid is a valid 2-key register
    execution! -/
theorem absRegSeqExec_combine_two_keys {maxVal : Nat} :
    ∀ (seq : SeqHistory RegOp RegRes)
      {st0 st1 stFin0 stFin1 : RegState},
      (∀ e ∈ seq, e.owner = 0 ∨ e.owner = 1) →
      AbsRegSeqExec 2 maxVal st0 (seq.filter (fun e => e.owner == 0)) stFin0 →
      AbsRegSeqExec 2 maxVal st1 (seq.filter (fun e => e.owner == 1)) stFin1 →
      AbsRegSeqExec 2 maxVal
        (fun j => if j = 0 then st0 0 else st1 j) seq
        (fun j => if j = 0 then stFin0 0 else stFin1 j)
  | [], st0, st1, stFin0, stFin1, _, h0, h1 => by
    cases h0; cases h1
    exact AbsRegSeqExec.nil _
  | call :: rest, st0, st1, stFin0, stFin1, hpart, h0, h1 => by
    rcases hpart call (List.Mem.head _) with ho0 | ho1
    · have hb0 : (call.owner == 0) = true := by simp [ho0]
      have hb1 : (call.owner == 1) = false := by rw [ho0]; decide
      simp only [List.filter_cons, hb0, ↓reduceIte] at h0
      simp only [List.filter_cons, hb1, Bool.false_eq_true, ↓reduceIte] at h1
      cases h0 with
      | @cons _ _ _ _ hown hdom hres htail0 =>
        have hk0 : call.op.keyOf = 0 := hown.symm.trans ho0
        have hevalRes : (absRegEval (fun j => if j = 0 then st0 0 else st1 j) call.op).2 = call.res := by
          rw [← hres]
          cases hop : call.op with
          | read k => have : k = 0 := by simpa [hop, RegOp.keyOf] using hk0
                      subst this; simp [absRegEval]
          | write k v => have : k = 0 := by simpa [hop, RegOp.keyOf] using hk0
                         subst this; simp [absRegEval]
          | cas k e v => have : k = 0 := by simpa [hop, RegOp.keyOf] using hk0
                         subst this
                         by_cases hcond : (st0 0).ver = e <;> simp [absRegEval, hcond]
        have hevalSt :
            (absRegEval (fun j => if j = 0 then st0 0 else st1 j) call.op).1 =
            (fun j => if j = 0 then (absRegEval st0 call.op).1 0 else st1 j) := by
          funext j
          cases hop : call.op with
          | read k => have : k = 0 := by simpa [hop, RegOp.keyOf] using hk0
                      subst this; by_cases hj : j = 0 <;> simp [absRegEval, hj]
          | write k v => have : k = 0 := by simpa [hop, RegOp.keyOf] using hk0
                         subst this; by_cases hj : j = 0 <;> simp [absRegEval, hj]
          | cas k e v => have : k = 0 := by simpa [hop, RegOp.keyOf] using hk0
                         subst this
                         by_cases hcond : (st0 0).ver = e <;> by_cases hj : j = 0 <;> simp [absRegEval, hcond, hj]
        refine AbsRegSeqExec.cons hown hdom hevalRes ?_
        rw [hevalSt]
        exact absRegSeqExec_combine_two_keys rest (fun e he => hpart e (List.Mem.tail _ he)) htail0 h1
    · have hb0 : (call.owner == 0) = false := by rw [ho1]; decide
      have hb1 : (call.owner == 1) = true := by simp [ho1]
      simp only [List.filter_cons, hb0, Bool.false_eq_true, ↓reduceIte] at h0
      simp only [List.filter_cons, hb1, ↓reduceIte] at h1
      cases h1 with
      | @cons _ _ _ _ hown hdom hres htail1 =>
        have hk1 : call.op.keyOf = 1 := hown.symm.trans ho1
        have hevalRes : (absRegEval (fun j => if j = 0 then st0 0 else st1 j) call.op).2 = call.res := by
          rw [← hres]
          cases hop : call.op with
          | read k => have : k = 1 := by simpa [hop, RegOp.keyOf] using hk1
                      subst this; simp [absRegEval]
          | write k v => have : k = 1 := by simpa [hop, RegOp.keyOf] using hk1
                         subst this; simp [absRegEval]
          | cas k e v => have : k = 1 := by simpa [hop, RegOp.keyOf] using hk1
                         subst this
                         by_cases hcond : (st1 1).ver = e <;> simp [absRegEval, hcond]
        have hevalSt :
            (absRegEval (fun j => if j = 0 then st0 0 else st1 j) call.op).1 =
            (fun j => if j = 0 then st0 0 else (absRegEval st1 call.op).1 j) := by
          funext j
          cases hop : call.op with
          | read k => have : k = 1 := by simpa [hop, RegOp.keyOf] using hk1
                      subst this; by_cases hj : j = 0 <;> simp [absRegEval, hj]
          | write k v => have : k = 1 := by simpa [hop, RegOp.keyOf] using hk1
                         subst this; by_cases hj : j = 0 <;> simp [absRegEval, hj]
          | cas k e v => have : k = 1 := by simpa [hop, RegOp.keyOf] using hk1
                         subst this
                         by_cases hcond : (st1 1).ver = e <;> by_cases hj : j = 0 <;> simp [absRegEval, hcond, hj]
        refine AbsRegSeqExec.cons hown hdom hevalRes ?_
        rw [hevalSt]
        exact absRegSeqExec_combine_two_keys rest (fun e he => hpart e (List.Mem.tail _ he)) h0 htail1

/-- Disjoint-owner locality instantiated on the 2-key bounded register:
    independent key owners `0 ≠ 1` compose their linearizable per-key histories
    into a global 2-key `Linearizable (absRegSeqSpec 2 maxVal)` history! -/
theorem concReg_disjoint_keys_local {maxVal : Nat} {h : History RegOp RegRes}
    (hw : WellFormedHistory h)
    (hpart : ∀ ev ∈ h, ev.ownerOf = 0 ∨ ev.ownerOf = 1)
    (hlin0 : Linearizable (absRegSeqSpec 2 maxVal) (filterOwner 0 h))
    (hlin1 : Linearizable (absRegSeqSpec 2 maxVal) (filterOwner 1 h)) :
    Linearizable (absRegSeqSpec 2 maxVal) h := by
  have hloc := Linearizable.of_disjoint_owners (by decide : (0 : OwnerId) ≠ 1) hw hpart hlin0 hlin1
  obtain ⟨hw', hComp, seq, hex, ⟨⟨stFin0, hex0⟩, ⟨stFin1, hex1⟩⟩⟩ := hloc
  have hpartSeq : ∀ e ∈ seq, e.owner = 0 ∨ e.owner = 1 := by
    intro e hem
    obtain ⟨i, _, _, hi, _⟩ := hex.seq_sound e hem
    obtain ⟨suf, hEq, hSuf⟩ := hex.extends_h
    rcases Nat.lt_or_ge i h.length with hlt | hge
    · rw [hEq, List.getElem?_append_left hlt] at hi
      simpa [HistoryEvent.ownerOf] using hpart _ (List.mem_of_getElem? hi)
    · rw [hEq, List.getElem?_append_right hge] at hi
      obtain ⟨_, _, _, _, hcontra⟩ := hSuf _ (List.mem_of_getElem? hi)
      cases hcontra
  have hcomb := absRegSeqExec_combine_two_keys seq hpartSeq hex0 hex1
  have hinitEq : (fun j => if j = 0 then initRegState 0 else initRegState j) = initRegState := by
    funext j; by_cases hj : j = 0 <;> simp [hj, initRegState]
  rw [hinitEq] at hcomb
  exact ⟨hw', hComp, seq, hex, _, hcomb⟩

/-! ============================================================================
    3. Concrete Concurrent Register Machine & Universal Linearizability Theorem
    ============================================================================ -/

/-- In-flight invoked call awaiting its atomic commit point. -/
structure InFlightCall where
  callId : CallId
  client : ClientId
  op     : RegOp
  deriving DecidableEq, BEq, Repr

/-- Committed call whose durable register transition has occurred and whose
    response is pending delivery (preserved across crash cuts!). -/
structure CommittedPending where
  callId : CallId
  client : ClientId
  op     : RegOp
  res    : RegRes
  deriving DecidableEq, BEq, Repr

/-- Full state of the concrete concurrent versioned multi-key register. -/
structure ConcRegState where
  cells     : RegState
  invoked   : List InFlightCall
  ready     : List CommittedPending
  usedIds   : List CallId
  crashed   : Nat → Bool
  crashEp   : Nat → Nat
  scrubRank : Nat
  hist      : History RegOp RegRes
  linSeq    : SeqHistory RegOp RegRes

/-- Initial state of the concrete concurrent register. -/
def concRegInit (s : ConcRegState) : Prop :=
  s.cells = initRegState ∧
  s.invoked = [] ∧
  s.ready = [] ∧
  s.usedIds = [] ∧
  s.crashed = (fun _ => false) ∧
  s.crashEp = (fun _ => 0) ∧
  s.hist = [] ∧
  s.linSeq = []

/-- Concrete concurrent execution actions supporting overlapping multi-client calls,
    atomic same-key commit serialization, bounded internal scrubbing, and crash/recovery. -/
inductive ConcRegAction where
  | invoke      (callId : CallId) (client : ClientId) (op : RegOp)
  | commit      (callId : CallId)
  | respond     (callId : CallId) (client : ClientId) (owner : OwnerId) (res : RegRes)
  | silentScrub
  | crash       (epoch : Nat) (owner : OwnerId) (committedPending : List CallId)
  | recover     (epoch : Nat) (owner : OwnerId) (restoredPending : List CallId)
  deriving DecidableEq, BEq, Repr

/-- Observable history event emitted by each concrete action (`commit` and `silentScrub`
    are internal transitions emitting `none`). -/
def concRegEmit : ConcRegAction → Option (HistoryEvent RegOp RegRes)
  | .invoke c cl op      => some (.invoke c cl op.keyOf op)
  | .commit _            => none
  | .respond c cl ow res => some (.respond c cl ow res)
  | .silentScrub         => none
  | .crash ep ow comm    => some (.crashCut ep ow comm)
  | .recover ep ow rest  => some (.recover ep ow rest)

/-- Concrete concurrent step relation for a `K`-key register bounded by `maxVal`. -/
inductive ConcRegStep (K maxVal : Nat) : ConcRegState → ConcRegAction → ConcRegState → Prop where
  | invoke {s : ConcRegState} {cid : CallId} {cl : ClientId} {op : RegOp} :
      absRegDom K maxVal op →
      cid ∉ s.usedIds →
      s.crashed op.keyOf = false →
      ConcRegStep K maxVal s (.invoke cid cl op)
        { s with
          invoked := s.invoked ++ [⟨cid, cl, op⟩]
          usedIds := cid :: s.usedIds
          hist    := s.hist ++ [.invoke cid cl op.keyOf op] }
  | commit {s : ConcRegState} {rec : InFlightCall} :
      rec ∈ s.invoked →
      s.crashed rec.op.keyOf = false →
      ConcRegStep K maxVal s (.commit rec.callId)
        { s with
          cells   := (absRegEval s.cells rec.op).1
          invoked := s.invoked.filter (fun r => r.callId != rec.callId)
          ready   := s.ready ++ [⟨rec.callId, rec.client, rec.op, (absRegEval s.cells rec.op).2⟩]
          linSeq  := s.linSeq ++ [⟨rec.callId, rec.client, rec.op.keyOf, rec.op, (absRegEval s.cells rec.op).2⟩] }
  | respond {s : ConcRegState} {rec : CommittedPending} :
      rec ∈ s.ready →
      s.crashed rec.op.keyOf = false →
      ConcRegStep K maxVal s (.respond rec.callId rec.client rec.op.keyOf rec.res)
        { s with
          ready := s.ready.filter (fun r => r.callId != rec.callId)
          hist  := s.hist ++ [.respond rec.callId rec.client rec.op.keyOf rec.res] }
  | silentScrub {s : ConcRegState} :
      0 < s.scrubRank →
      ConcRegStep K maxVal s .silentScrub { s with scrubRank := s.scrubRank - 1 }
  | crash {s : ConcRegState} {ow : OwnerId} :
      ow < K →
      s.crashed ow = false →
      ConcRegStep K maxVal s
        (.crash (s.crashEp ow + 1) ow ((s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId)))
        { s with
          crashed := fun k => if k = ow then true else s.crashed k
          crashEp := fun k => if k = ow then s.crashEp ow + 1 else s.crashEp k
          hist    := s.hist ++ [.crashCut (s.crashEp ow + 1) ow
            ((s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId))] }
  | recover {s : ConcRegState} {ow : OwnerId} :
      ow < K →
      s.crashed ow = true →
      ConcRegStep K maxVal s
        (.recover (s.crashEp ow) ow ((s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId)))
        { s with
          crashed := fun k => if k = ow then false else s.crashed k
          hist    := s.hist ++ [.recover (s.crashEp ow) ow
            ((s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId))] }

/-- Inductive invariant establishing universal linearizability and crash durability
    for every reachable `ConcRegState`. -/
structure ConcRegInv (K maxVal : Nat) (s : ConcRegState) : Prop where
  hist_wf        : WellFormedHistory s.hist
  lin_valid      : AbsRegSeqExec K maxVal initRegState s.linSeq s.cells
  used_inv       : ∀ (i : Nat) c cl ow op,
    s.hist[i]? = some (HistoryEvent.invoke c cl ow op) → c ∈ s.usedIds
  invoked_ok     : ∀ r ∈ s.invoked,
    r.callId ∈ s.usedIds ∧
    absRegDom K maxVal r.op ∧
    (∃ i : Nat, s.hist[i]? = some (HistoryEvent.invoke r.callId r.client r.op.keyOf r.op)) ∧
    (∀ (j : Nat) cl' ow' res', s.hist[j]? ≠ some (HistoryEvent.respond r.callId cl' ow' res')) ∧
    r.callId ∉ s.linSeq.map (·.callId)
  invoked_nodup  : (s.invoked.map (·.callId)).Nodup
  ready_ok       : ∀ r ∈ s.ready,
    r.callId ∈ s.usedIds ∧
    (∃ i : Nat, s.hist[i]? = some (HistoryEvent.invoke r.callId r.client r.op.keyOf r.op)) ∧
    (∀ (j : Nat) cl' ow' res', s.hist[j]? ≠ some (HistoryEvent.respond r.callId cl' ow' res')) ∧
    (⟨r.callId, r.client, r.op.keyOf, r.op, r.res⟩ : SeqCall RegOp RegRes) ∈ s.linSeq
  ready_nodup    : (s.ready.map (·.callId)).Nodup
  lin_nodup      : (s.linSeq.map (·.callId)).Nodup
  lin_sound      : ∀ e ∈ s.linSeq,
    e.callId ∈ s.usedIds ∧
    (∃ i : Nat, s.hist[i]? = some (HistoryEvent.invoke e.callId e.client e.owner e.op)) ∧
    ((∃ j : Nat, s.hist[j]? = some (HistoryEvent.respond e.callId e.client e.owner e.res)) ∨
     (∃ r ∈ s.ready, r.callId = e.callId ∧ r.client = e.client ∧
       r.op = e.op ∧ r.res = e.res ∧ r.op.keyOf = e.owner))
  hist_resp_lin  : ∀ (j : Nat) c cl ow res,
    s.hist[j]? = some (HistoryEvent.respond c cl ow res) →
    ∃ e ∈ s.linSeq, e.callId = c ∧ e.client = cl ∧ e.owner = ow ∧ e.res = res
  comm_in_lin    : ∀ c ∈ committedPendingIds s.hist, ∃ e ∈ s.linSeq, e.callId = c
  cut_ep_bound   : ∀ (k ep : Nat) ow comm,
    s.hist[k]? = some (HistoryEvent.crashCut ep ow comm) → ep ≤ s.crashEp ow
  crashed_has_cut : ∀ ow, s.crashed ow = true →
    (∃ (k : Nat) (comm : List CallId), s.hist[k]? = some (HistoryEvent.crashCut (s.crashEp ow) ow comm)) ∧
    (∀ (k : Nat) (comm : List CallId), s.hist[k]? = some (HistoryEvent.crashCut (s.crashEp ow) ow comm) →
      ∀ c ∈ comm, c ∈ (s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId))
  no_rev_hb      : NoRevHappensBefore s.hist s.linSeq

private theorem lt_len_of_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length := by
  rcases Nat.lt_or_ge i xs.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h; cases h

private theorem getElem?_snoc_cases {α : Type} {xs : List α} {x : α} {i : Nat} {a : α}
    (h : (xs ++ [x])[i]? = some a) :
    (i < xs.length ∧ xs[i]? = some a) ∨ (i = xs.length ∧ a = x) := by
  rcases Nat.lt_or_ge i xs.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at h
    exact Or.inl ⟨hlt, h⟩
  · rw [List.getElem?_append_right hge] at h
    cases hk : i - xs.length with
    | zero =>
      rw [hk] at h; simp at h
      exact Or.inr ⟨by omega, h.symm⟩
    | succ n =>
      rw [hk] at h; simp at h

private theorem getElem?_snoc_left {α : Type} {xs : List α} {x : α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : (xs ++ [x])[i]? = some a := by
  rw [List.getElem?_append_left (lt_len_of_some h)]
  exact h

private theorem committedPendingIds_append {Op Res : Type} (h1 h2 : History Op Res) :
    committedPendingIds (h1 ++ h2) = committedPendingIds h1 ++ committedPendingIds h2 := by
  induction h1 with
  | nil => rfl
  | cons ev rest ih =>
    cases ev <;> simp [committedPendingIds, ih, List.append_assoc]

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) {xs : List α}
    (hnd : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2
    | true =>
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      obtain ⟨y, hym, hfy⟩ := List.mem_map.mp hmem
      have ⟨hyR, _⟩ := List.mem_filter.mp hym
      exact hnd.1 (List.mem_map.mpr ⟨y, hyR, hfy⟩)

private theorem nodup_snoc {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun hm => hnot (List.Mem.tail _ hm))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hnd.1 h1
    · simp at h2; subst h2; exact hnot (List.Mem.head _)

private theorem concRegInv_init {K maxVal : Nat} {s : ConcRegState}
    (hinit : concRegInit s) : ConcRegInv K maxVal s := by
  rcases hinit with ⟨hcells, hinv, hready, hused, hcr, hep, hhist, hlin⟩
  refine
    { hist_wf := by rw [hhist]; exact wellFormed_nil
      lin_valid := by rw [hcells, hlin]; exact AbsRegSeqExec.nil _
      used_inv := by rw [hhist]; intro _ _ _ _ _ h; simp at h
      invoked_ok := by rw [hinv]; intro _ h; cases h
      invoked_nodup := by rw [hinv]; simp
      ready_ok := by rw [hready]; intro _ h; cases h
      ready_nodup := by rw [hready]; simp
      lin_nodup := by rw [hlin]; simp
      lin_sound := by rw [hlin]; intro _ h; cases h
      hist_resp_lin := by rw [hhist]; intro _ _ _ _ _ h; simp at h
      comm_in_lin := by rw [hhist]; intro _ h; simp [committedPendingIds] at h
      cut_ep_bound := by rw [hhist]; intro _ _ _ _ h; simp at h
      crashed_has_cut := by rw [hcr]; intro _ h; cases h
      no_rev_hb := by rw [hlin]; intro _ _ _ _ _ h; simp at h }

/-- Every single concrete transition preserves `ConcRegInv`. -/
theorem concRegStep_preserves_inv {K maxVal : Nat} {s s' : ConcRegState} {act : ConcRegAction}
    (hinv : ConcRegInv K maxVal s) (hstep : ConcRegStep K maxVal s act s') :
    ConcRegInv K maxVal s' := by
  cases hstep with
  | @invoke cid cl op hdom hfresh hnotCr =>
    have hnotInv : ∀ i cl' ow' op', s.hist[i]? ≠ some (HistoryEvent.invoke cid cl' ow' op') :=
      fun i cl' ow' op' hi => hfresh (hinv.used_inv i cid cl' ow' op' hi)
    have hwf' : WellFormedHistory (s.hist ++ [HistoryEvent.invoke cid cl op.keyOf op]) := by
      refine
        { unique_invoke := ?_
          unique_respond := ?_
          matched_respond := ?_
          crashCut_pending_valid := ?_
          crashCut_recover_preserves := ?_
          recover_has_crashCut := ?_ }
      · intro i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨rfl, heq1⟩ <;>
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, heq2⟩
        · exact hinv.hist_wf.unique_invoke i j c cl1 cl2 ow1 ow2 op1 op2 hi0 hj0
        · cases heq2; exact False.elim (hnotInv i cl1 ow1 op1 hi0)
        · cases heq1; exact False.elim (hnotInv j cl2 ow2 op2 hj0)
        · rfl
      · intro i j c cl1 cl2 ow1 ow2 r1 r2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq1⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.unique_respond i j c cl1 cl2 ow1 ow2 r1 r2 hi0 hj0
          · cases heq2
        · cases heq1
      · intro j c cl' ow' res hj
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
        · obtain ⟨i, op0, hlt, hi⟩ := hinv.hist_wf.matched_respond j c cl' ow' res hj0
          exact ⟨i, op0, hlt, getElem?_snoc_left hi⟩
        · cases heq
      · intro k ep ow comm c hk hmem
        rcases getElem?_snoc_cases hk with ⟨hklt, hk0⟩ | ⟨_, heq⟩
        · obtain ⟨i, cl0, op0, hlt, hi, hnr⟩ := hinv.hist_wf.crashCut_pending_valid k ep ow comm c hk0 hmem
          refine ⟨i, cl0, op0, hlt, getElem?_snoc_left hi, ?_⟩
          intro j cl' ow' res hjlt hj
          rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, _⟩
          · exact hnr j cl' ow' res hjlt hj0
          · omega
        · cases heq
      · intro k m ep ow comm rest hlt hk hm c hmem
        rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.crashCut_recover_preserves k m ep ow comm rest hlt hk0 hm0 c hmem
          · cases heq2
        · cases heq
      · intro m ep ow rest hm
        rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨_, heq⟩
        · obtain ⟨k, comm, hlt, hk⟩ := hinv.hist_wf.recover_has_crashCut m ep ow rest hm0
          exact ⟨k, comm, hlt, getElem?_snoc_left hk⟩
        · cases heq
    refine
      { hist_wf := hwf'
        lin_valid := hinv.lin_valid
        used_inv := ?_
        invoked_ok := ?_
        invoked_nodup := ?_
        ready_ok := ?_
        ready_nodup := hinv.ready_nodup
        lin_nodup := hinv.lin_nodup
        lin_sound := ?_
        hist_resp_lin := ?_
        comm_in_lin := ?_
        cut_ep_bound := ?_
        crashed_has_cut := ?_
        no_rev_hb := ?_ }
    · intro i c cl' ow' op' hi
      rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
      · exact List.Mem.tail _ (hinv.used_inv i c cl' ow' op' hi0)
      · cases heq; exact List.Mem.head _
    · intro r hr
      rcases List.mem_append.mp hr with hr0 | hr1
      · obtain ⟨hu, hd, ⟨i, hi⟩, hnr, hnl⟩ := hinv.invoked_ok r hr0
        refine ⟨List.Mem.tail _ hu, hd, ⟨i, getElem?_snoc_left hi⟩, ?_, hnl⟩
        intro j cl' ow' res' hj
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
        · exact hnr j cl' ow' res' hj0
        · cases heq
      · simp at hr1; subst hr1
        refine ⟨List.Mem.head _, hdom, ⟨s.hist.length, by simp⟩, ?_, ?_⟩
        · intro j cl' ow' res' hj
          rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
          · obtain ⟨i0, op0, _, hi0⟩ := hinv.hist_wf.matched_respond j cid cl' ow' res' hj0
            exact hnotInv i0 cl' ow' op0 hi0
          · cases heq
        · intro hmem
          obtain ⟨e, he, hcid⟩ := List.mem_map.mp hmem
          have hu := (hinv.lin_sound e he).1
          rw [hcid] at hu
          exact hfresh hu
    · rw [List.map_append]
      refine nodup_snoc hinv.invoked_nodup ?_
      intro hm
      obtain ⟨r, hr, hcid⟩ := List.mem_map.mp hm
      have hu := (hinv.invoked_ok r hr).1
      rw [hcid] at hu
      exact hfresh hu
    · intro r hr
      obtain ⟨hu, ⟨i, hi⟩, hnr, hlin⟩ := hinv.ready_ok r hr
      refine ⟨List.Mem.tail _ hu, ⟨i, getElem?_snoc_left hi⟩, ?_, hlin⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · cases heq
    · intro e he
      obtain ⟨hu, ⟨i, hi⟩, hrOr⟩ := hinv.lin_sound e he
      refine ⟨List.Mem.tail _ hu, ⟨i, getElem?_snoc_left hi⟩, ?_⟩
      rcases hrOr with ⟨j, hj⟩ | hr
      · exact Or.inl ⟨j, getElem?_snoc_left hj⟩
      · exact Or.inr hr
    · intro j c cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hinv.hist_resp_lin j c cl' ow' res' hj0
      · cases heq
    · intro c hc
      rw [committedPendingIds_append] at hc
      simp [committedPendingIds] at hc
      exact hinv.comm_in_lin c hc
    · intro k ep ow comm hk
      rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
      · exact hinv.cut_ep_bound k ep ow comm hk0
      · cases heq
    · intro ow hcr
      obtain ⟨⟨k, comm, hk⟩, hmem⟩ := hinv.crashed_has_cut ow hcr
      refine ⟨⟨k, comm, getElem?_snoc_left hk⟩, ?_⟩
      intro k' comm' hk'
      rcases getElem?_snoc_cases hk' with ⟨_, hk0⟩ | ⟨_, heq⟩
      · exact hmem k' comm' hk0
      · cases heq
    · intro p q e1 e2 hlt hp hq hhb
      have he1Used := (hinv.lin_sound e1 (List.mem_of_getElem? hp)).1
      rcases hhb with
        ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi, hj⟩ |
        ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hkj, hk, hcm, hj⟩
      · rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inl ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi0, hj0⟩)
          · cases heq2; exact hfresh he1Used
        · cases heq
      · rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inr ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hkj, hk0, hcm, hj0⟩)
          · cases heq2; exact hfresh he1Used
        · cases heq
  | @commit rec hrec hnotCr =>
    obtain ⟨husedRec, hdomRec, ⟨iRec, hiRec⟩, hnoRespRec, hnotInLin⟩ := hinv.invoked_ok rec hrec
    let res := (absRegEval s.cells rec.op).2
    let newCall : SeqCall RegOp RegRes := ⟨rec.callId, rec.client, rec.op.keyOf, rec.op, res⟩
    have hnotInReady : rec.callId ∉ s.ready.map (·.callId) := by
      intro hm
      obtain ⟨r, hr, hcid⟩ := List.mem_map.mp hm
      have hlinR := (hinv.ready_ok r hr).2.2.2
      have hinL : r.callId ∈ s.linSeq.map (·.callId) :=
        List.mem_map.mpr ⟨⟨r.callId, r.client, r.op.keyOf, r.op, r.res⟩, hlinR, rfl⟩
      rw [hcid] at hinL
      exact hnotInLin hinL
    refine
      { hist_wf := hinv.hist_wf
        lin_valid := hinv.lin_valid.snoc rfl hdomRec rfl
        used_inv := hinv.used_inv
        invoked_ok := ?_
        invoked_nodup := nodup_map_filter (fun r : InFlightCall => r.callId) _ hinv.invoked_nodup
        ready_ok := ?_
        ready_nodup := by rw [List.map_append]; exact nodup_snoc hinv.ready_nodup hnotInReady
        lin_nodup := by rw [List.map_append]; exact nodup_snoc hinv.lin_nodup hnotInLin
        lin_sound := ?_
        hist_resp_lin := ?_
        comm_in_lin := ?_
        cut_ep_bound := hinv.cut_ep_bound
        crashed_has_cut := ?_
        no_rev_hb := ?_ }
    · intro r hr
      have ⟨hr0, hneB⟩ := List.mem_filter.mp hr
      have hne : r.callId ≠ rec.callId := by simpa using hneB
      obtain ⟨hu, hd, hi, hnr, hnl⟩ := hinv.invoked_ok r hr0
      refine ⟨hu, hd, hi, hnr, ?_⟩
      intro hm
      rw [List.map_append] at hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hnl h1
      · simp at h2; exact hne h2
    · intro r hr
      rcases List.mem_append.mp hr with hr0 | hr1
      · obtain ⟨hu, hi, hnr, hlin⟩ := hinv.ready_ok r hr0
        exact ⟨hu, hi, hnr, List.mem_append_left _ hlin⟩
      · simp at hr1; subst hr1
        exact ⟨husedRec, ⟨iRec, hiRec⟩, hnoRespRec, List.mem_append_right _ (List.Mem.head _)⟩
    · intro e he
      rcases List.mem_append.mp he with he0 | he1
      · obtain ⟨hu, hi, hrOr⟩ := hinv.lin_sound e he0
        refine ⟨hu, hi, ?_⟩
        rcases hrOr with hj | ⟨r, hr, hrest⟩
        · exact Or.inl hj
        · exact Or.inr ⟨r, List.mem_append_left _ hr, hrest⟩
      · simp at he1; subst he1
        exact ⟨husedRec, ⟨iRec, hiRec⟩, Or.inr ⟨⟨rec.callId, rec.client, rec.op, res⟩,
          List.mem_append_right _ (List.Mem.head _), rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro j c cl ow r hj
      obtain ⟨e, he, hrest⟩ := hinv.hist_resp_lin j c cl ow r hj
      exact ⟨e, List.mem_append_left _ he, hrest⟩
    · intro c hc
      obtain ⟨e, he, hrest⟩ := hinv.comm_in_lin c hc
      exact ⟨e, List.mem_append_left _ he, hrest⟩
    · intro ow hcr
      obtain ⟨hcut, hmem⟩ := hinv.crashed_has_cut ow hcr
      refine ⟨hcut, fun k comm hk c hc => ?_⟩
      have hm0 := hmem k comm hk c hc
      obtain ⟨r, hr, hrc⟩ := List.mem_map.mp hm0
      have ⟨hrR, hrOw⟩ := List.mem_filter.mp hr
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_append_left _ hrR, hrOw⟩, hrc⟩
    · intro p q e1 e2 hlt hp hq hhb
      rcases getElem?_snoc_cases hp with ⟨_, hp0⟩ | ⟨rfl, _⟩
      · rcases getElem?_snoc_cases hq with ⟨_, hq0⟩ | ⟨_, heq2⟩
        · exact hinv.no_rev_hb p q e1 e2 hlt hp0 hq0 hhb
        · subst heq2
          rcases hhb with
            ⟨i, _, cl1, ow1, r1, _, _, _, _, hi, _⟩ |
            ⟨k, _, ep, ow1, comm, _, _, _, _, hk, hcm, _⟩
          · exact hnoRespRec i cl1 ow1 r1 hi
          · have hcomm : rec.callId ∈ committedPendingIds s.hist := by
              have hidx : ∀ (xs : History RegOp RegRes) (k : Nat),
                  xs[k]? = some (HistoryEvent.crashCut ep ow1 comm) → rec.callId ∈ comm →
                  rec.callId ∈ committedPendingIds xs := by
                intro xs
                induction xs with
                | nil => intro _ h; simp at h
                | cons ev rest ih =>
                  intro k' hk' hm'
                  cases k' with
                  | zero =>
                    simp at hk'; subst hk'
                    simp [committedPendingIds, hm']
                  | succ k0 =>
                    cases ev <;> simp [committedPendingIds, ih k0 hk' hm']
              exact hidx s.hist k hk hcm
            obtain ⟨e', he', hec'⟩ := hinv.comm_in_lin rec.callId hcomm
            exact hnotInLin (List.mem_map.mpr ⟨e', he', hec'⟩)
      · rcases getElem?_snoc_cases hq with ⟨hqlt, _⟩ | ⟨hqeq, _⟩ <;> omega
  | @respond rec hrec hnotCr =>
    obtain ⟨husedRec, ⟨iRec, hiRec⟩, hnoRespRec, hlinRec⟩ := hinv.ready_ok rec hrec
    have hiRecLt : iRec < s.hist.length := lt_len_of_some hiRec
    have hwf' : WellFormedHistory (s.hist ++ [HistoryEvent.respond rec.callId rec.client rec.op.keyOf rec.res]) := by
      refine
        { unique_invoke := ?_
          unique_respond := ?_
          matched_respond := ?_
          crashCut_pending_valid := ?_
          crashCut_recover_preserves := ?_
          recover_has_crashCut := ?_ }
      · intro i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.unique_invoke i j c cl1 cl2 ow1 ow2 op1 op2 hi0 hj0
          · cases heq2
        · cases heq
      · intro i j c cl1 cl2 ow1 ow2 r1 r2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨rfl, heq1⟩ <;>
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, heq2⟩
        · exact hinv.hist_wf.unique_respond i j c cl1 cl2 ow1 ow2 r1 r2 hi0 hj0
        · cases heq2; exact False.elim (hnoRespRec i cl1 ow1 r1 hi0)
        · cases heq1; exact False.elim (hnoRespRec j cl2 ow2 r2 hj0)
        · rfl
      · intro j c cl' ow' res' hj
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, heq⟩
        · obtain ⟨i, op0, hlt, hi⟩ := hinv.hist_wf.matched_respond j c cl' ow' res' hj0
          exact ⟨i, op0, hlt, getElem?_snoc_left hi⟩
        · cases heq
          exact ⟨iRec, rec.op, hiRecLt, getElem?_snoc_left hiRec⟩
      · intro k ep ow comm c hk hmem
        rcases getElem?_snoc_cases hk with ⟨hklt, hk0⟩ | ⟨_, heq⟩
        · obtain ⟨i, cl0, op0, hlt, hi, hnr⟩ := hinv.hist_wf.crashCut_pending_valid k ep ow comm c hk0 hmem
          refine ⟨i, cl0, op0, hlt, getElem?_snoc_left hi, ?_⟩
          intro j cl' ow' res' hjlt hj
          rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, _⟩
          · exact hnr j cl' ow' res' hjlt hj0
          · omega
        · cases heq
      · intro k m ep ow comm rest hlt hk hm c hmem
        rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.crashCut_recover_preserves k m ep ow comm rest hlt hk0 hm0 c hmem
          · cases heq2
        · cases heq
      · intro m ep ow rest hm
        rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨_, heq⟩
        · obtain ⟨k, comm, hlt, hk⟩ := hinv.hist_wf.recover_has_crashCut m ep ow rest hm0
          exact ⟨k, comm, hlt, getElem?_snoc_left hk⟩
        · cases heq
    refine
      { hist_wf := hwf'
        lin_valid := hinv.lin_valid
        used_inv := ?_
        invoked_ok := ?_
        invoked_nodup := hinv.invoked_nodup
        ready_ok := ?_
        ready_nodup := nodup_map_filter (fun r : CommittedPending => r.callId) _ hinv.ready_nodup
        lin_nodup := hinv.lin_nodup
        lin_sound := ?_
        hist_resp_lin := ?_
        comm_in_lin := ?_
        cut_ep_bound := ?_
        crashed_has_cut := ?_
        no_rev_hb := ?_ }
    · intro i c cl' ow' op' hi
      rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
      · exact hinv.used_inv i c cl' ow' op' hi0
      · cases heq
    · intro r hr
      obtain ⟨hu, hd, ⟨i, hi⟩, hnr, hnl⟩ := hinv.invoked_ok r hr
      refine ⟨hu, hd, ⟨i, getElem?_snoc_left hi⟩, ?_, hnl⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · have hcidEq : r.callId = rec.callId := by injection heq
        rw [hcidEq] at hnl
        exact hnl (List.mem_map.mpr ⟨⟨rec.callId, rec.client, rec.op.keyOf, rec.op, rec.res⟩, hlinRec, rfl⟩)
    · intro r hr
      have ⟨hr0, hneB⟩ := List.mem_filter.mp hr
      have hne : r.callId ≠ rec.callId := by simpa using hneB
      obtain ⟨hu, ⟨i, hi⟩, hnr, hlin⟩ := hinv.ready_ok r hr0
      refine ⟨hu, ⟨i, getElem?_snoc_left hi⟩, ?_, hlin⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · have hcidEq : r.callId = rec.callId := by injection heq
        exact hne hcidEq
    · intro e he
      obtain ⟨hu, ⟨i, hi⟩, hrOr⟩ := hinv.lin_sound e he
      refine ⟨hu, ⟨i, getElem?_snoc_left hi⟩, ?_⟩
      rcases hrOr with ⟨j, hj⟩ | ⟨r, hr, hrc, hrcl, hrop, hrres, hrow⟩
      · exact Or.inl ⟨j, getElem?_snoc_left hj⟩
      · by_cases hsame : r.callId = rec.callId
        · -- `r` and `rec` are both in `s.ready` with same `callId`, hence `r = rec` by `ready_nodup`!
          have hrEq : r = rec := by
            obtain ⟨p1, hp1lt, hp1eq⟩ := List.mem_iff_getElem.mp hr
            obtain ⟨p2, hp2lt, hp2eq⟩ := List.mem_iff_getElem.mp hrec
            have hnodupInj : ∀ {α : Type} {xs : List α} {a b : Nat} {v : α},
                xs.Nodup → xs[a]? = some v → xs[b]? = some v → a = b := by
              intro α xs
              induction xs with
              | nil => intro _ _ _ _ ha; simp at ha
              | cons x rest ih =>
                intro a b v hnd ha hb
                rw [List.nodup_cons] at hnd
                cases a with
                | zero =>
                  simp at ha; subst ha
                  cases b with
                  | zero => rfl
                  | succ b0 => exact False.elim (hnd.1 (List.mem_of_getElem? hb))
                | succ a0 =>
                  cases b with
                  | zero =>
                    simp at hb; subst hb
                    exact False.elim (hnd.1 (List.mem_of_getElem? ha))
                  | succ b0 => exact congrArg Nat.succ (ih hnd.2 ha hb)
            have hp1m : (s.ready.map (·.callId))[p1]? = some rec.callId := by
              simp [List.getElem?_eq_getElem hp1lt, hp1eq, hsame]
            have hp2m : (s.ready.map (·.callId))[p2]? = some rec.callId := by
              simp [List.getElem?_eq_getElem hp2lt, hp2eq]
            have hpEq := hnodupInj hinv.ready_nodup hp1m hp2m
            subst hpEq
            exact hp1eq.symm.trans hp2eq
          subst hrEq
          exact Or.inl ⟨s.hist.length, by simp [hrc, hrcl, hrres, hrow]⟩
        · exact Or.inr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hsame]⟩, hrc, hrcl, hrop, hrres, hrow⟩
    · intro j c cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hinv.hist_resp_lin j c cl' ow' res' hj0
      · cases heq
        exact ⟨⟨rec.callId, rec.client, rec.op.keyOf, rec.op, rec.res⟩, hlinRec, rfl, rfl, rfl, rfl⟩
    · intro c hc
      rw [committedPendingIds_append] at hc
      simp [committedPendingIds] at hc
      exact hinv.comm_in_lin c hc
    · intro k ep ow comm hk
      rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
      · exact hinv.cut_ep_bound k ep ow comm hk0
      · cases heq
    · intro ow hcr
      obtain ⟨⟨k, comm, hk⟩, hmem⟩ := hinv.crashed_has_cut ow hcr
      refine ⟨⟨k, comm, getElem?_snoc_left hk⟩, ?_⟩
      intro k' comm' hk' c hc
      rcases getElem?_snoc_cases hk' with ⟨_, hk0⟩ | ⟨_, heq⟩
      · have hm0 := hmem k' comm' hk0 c hc
        obtain ⟨r, hr, hrc⟩ := List.mem_map.mp hm0
        have ⟨hrR, hrOw⟩ := List.mem_filter.mp hr
        have hrowEq : r.op.keyOf = ow := by simpa using hrOw
        have hne : r.callId ≠ rec.callId := by
          intro hsame
          have hrEq : r = rec := by
            obtain ⟨p1, hp1lt, hp1eq⟩ := List.mem_iff_getElem.mp hrR
            obtain ⟨p2, hp2lt, hp2eq⟩ := List.mem_iff_getElem.mp hrec
            have hnodupInj : ∀ {α : Type} {xs : List α} {a b : Nat} {v : α},
                xs.Nodup → xs[a]? = some v → xs[b]? = some v → a = b := by
              intro α xs
              induction xs with
              | nil => intro _ _ _ _ ha; simp at ha
              | cons x rest ih =>
                intro a b v hnd ha hb
                rw [List.nodup_cons] at hnd
                cases a with
                | zero =>
                  simp at ha; subst ha
                  cases b with
                  | zero => rfl
                  | succ b0 => exact False.elim (hnd.1 (List.mem_of_getElem? hb))
                | succ a0 =>
                  cases b with
                  | zero =>
                    simp at hb; subst hb
                    exact False.elim (hnd.1 (List.mem_of_getElem? ha))
                  | succ b0 => exact congrArg Nat.succ (ih hnd.2 ha hb)
            have hp1m : (s.ready.map (·.callId))[p1]? = some rec.callId := by
              simp [List.getElem?_eq_getElem hp1lt, hp1eq, hsame]
            have hp2m : (s.ready.map (·.callId))[p2]? = some rec.callId := by
              simp [List.getElem?_eq_getElem hp2lt, hp2eq]
            have hpEq := hnodupInj hinv.ready_nodup hp1m hp2m
            subst hpEq; exact hp1eq.symm.trans hp2eq
          subst hrEq; rw [hrowEq] at hnotCr; rw [hcr] at hnotCr; cases hnotCr
        exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hrR, by simp [hne]⟩, hrOw⟩, hrc⟩
      · cases heq
    · intro p q e1 e2 hlt hp hq hhb
      rcases hhb with
        ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi, hj⟩ |
        ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hkj, hk, hcm, hj⟩
      · rcases getElem?_snoc_cases hj with ⟨hjlt, hj0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨rfl, _⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inl ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi0, hj0⟩)
          · omega
        · cases heq2
      · rcases getElem?_snoc_cases hj with ⟨hjlt, hj0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq1⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inr ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hkj, hk0, hcm, hj0⟩)
          · cases heq1
        · cases heq2
  | @silentScrub _ =>
    exact
      { hist_wf := hinv.hist_wf
        lin_valid := hinv.lin_valid
        used_inv := hinv.used_inv
        invoked_ok := hinv.invoked_ok
        invoked_nodup := hinv.invoked_nodup
        ready_ok := hinv.ready_ok
        ready_nodup := hinv.ready_nodup
        lin_nodup := hinv.lin_nodup
        lin_sound := hinv.lin_sound
        hist_resp_lin := hinv.hist_resp_lin
        comm_in_lin := hinv.comm_in_lin
        cut_ep_bound := hinv.cut_ep_bound
        crashed_has_cut := hinv.crashed_has_cut
        no_rev_hb := hinv.no_rev_hb }
  | @crash ow _ hnotCr =>
    let ep' := s.crashEp ow + 1
    let comm := (s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId)
    have hwf' : WellFormedHistory (s.hist ++ [HistoryEvent.crashCut ep' ow comm]) := by
      refine
        { unique_invoke := ?_
          unique_respond := ?_
          matched_respond := ?_
          crashCut_pending_valid := ?_
          crashCut_recover_preserves := ?_
          recover_has_crashCut := ?_ }
      · intro i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.unique_invoke i j c cl1 cl2 ow1 ow2 op1 op2 hi0 hj0
          · cases heq2
        · cases heq
      · intro i j c cl1 cl2 ow1 ow2 r1 r2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.unique_respond i j c cl1 cl2 ow1 ow2 r1 r2 hi0 hj0
          · cases heq2
        · cases heq
      · intro j c cl' ow' res' hj
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
        · obtain ⟨i, op0, hlt, hi⟩ := hinv.hist_wf.matched_respond j c cl' ow' res' hj0
          exact ⟨i, op0, hlt, getElem?_snoc_left hi⟩
        · cases heq
      · intro k ep0 ow0 comm0 c hk hmem
        rcases getElem?_snoc_cases hk with ⟨hklt, hk0⟩ | ⟨rfl, heq⟩
        · obtain ⟨i, cl0, op0, hlt, hi, hnr⟩ := hinv.hist_wf.crashCut_pending_valid k ep0 ow0 comm0 c hk0 hmem
          refine ⟨i, cl0, op0, hlt, getElem?_snoc_left hi, ?_⟩
          intro j cl' ow' res' hjlt hj
          rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, _⟩
          · exact hnr j cl' ow' res' hjlt hj0
          · omega
        · cases heq
          obtain ⟨r, hr, hrc⟩ := List.mem_map.mp hmem
          have ⟨hrR, hrOw⟩ := List.mem_filter.mp hr
          have howEq : r.op.keyOf = ow := by simpa using hrOw
          obtain ⟨_, ⟨i, hi⟩, hnr, _⟩ := hinv.ready_ok r hrR
          subst hrc
          rw [howEq] at hi
          refine ⟨i, r.client, r.op, lt_len_of_some hi, getElem?_snoc_left hi, ?_⟩
          intro j cl' ow' res' hjlt hj
          rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, _⟩
          · exact hnr j cl' ow' res' hj0
          · omega
      · intro k m ep0 ow0 comm0 rest hlt hk hm c hmem
        rcases getElem?_snoc_cases hm with ⟨hmlt, hm0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨rfl, _⟩
          · exact hinv.hist_wf.crashCut_recover_preserves k m ep0 ow0 comm0 rest hlt hk0 hm0 c hmem
          · omega
        · cases heq2
      · intro m ep0 ow0 rest hm
        rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨_, heq⟩
        · obtain ⟨k, comm0, hlt, hk⟩ := hinv.hist_wf.recover_has_crashCut m ep0 ow0 rest hm0
          exact ⟨k, comm0, hlt, getElem?_snoc_left hk⟩
        · cases heq
    refine
      { hist_wf := hwf'
        lin_valid := hinv.lin_valid
        used_inv := ?_
        invoked_ok := ?_
        invoked_nodup := hinv.invoked_nodup
        ready_ok := ?_
        ready_nodup := hinv.ready_nodup
        lin_nodup := hinv.lin_nodup
        lin_sound := ?_
        hist_resp_lin := ?_
        comm_in_lin := ?_
        cut_ep_bound := ?_
        crashed_has_cut := ?_
        no_rev_hb := ?_ }
    · intro i c cl' ow' op' hi
      rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
      · exact hinv.used_inv i c cl' ow' op' hi0
      · cases heq
    · intro r hr
      obtain ⟨hu, hd, ⟨i, hi⟩, hnr, hnl⟩ := hinv.invoked_ok r hr
      refine ⟨hu, hd, ⟨i, getElem?_snoc_left hi⟩, ?_, hnl⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · cases heq
    · intro r hr
      obtain ⟨hu, ⟨i, hi⟩, hnr, hlin⟩ := hinv.ready_ok r hr
      refine ⟨hu, ⟨i, getElem?_snoc_left hi⟩, ?_, hlin⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · cases heq
    · intro e he
      obtain ⟨hu, ⟨i, hi⟩, hrOr⟩ := hinv.lin_sound e he
      refine ⟨hu, ⟨i, getElem?_snoc_left hi⟩, ?_⟩
      rcases hrOr with ⟨j, hj⟩ | hr
      · exact Or.inl ⟨j, getElem?_snoc_left hj⟩
      · exact Or.inr hr
    · intro j c cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hinv.hist_resp_lin j c cl' ow' res' hj0
      · cases heq
    · intro c hc
      rw [committedPendingIds_append] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hinv.comm_in_lin c h1
      · simp [committedPendingIds] at h2
        obtain ⟨r, ⟨hrR, _⟩, hrc⟩ := h2
        exact ⟨⟨r.callId, r.client, r.op.keyOf, r.op, r.res⟩, (hinv.ready_ok r hrR).2.2.2, hrc⟩
    · intro k ep0 ow0 comm0 hk
      rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
      · have hb := hinv.cut_ep_bound k ep0 ow0 comm0 hk0
        by_cases hsame : ow0 = ow
        · subst hsame; simp; omega
        · simp [hsame]; exact hb
      · cases heq; simp
    · intro ow0 hcr0
      by_cases hsame : ow0 = ow
      · subst hsame
        simp only [↓reduceIte]
        refine ⟨⟨s.hist.length, comm, by simp [comm]⟩, ?_⟩
        intro k comm0 hk c hc
        rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
        · have hb := hinv.cut_ep_bound k ep' ow0 comm0 hk0
          omega
        · cases heq; exact hc
      · simp only [hsame, ↓reduceIte] at hcr0 ⊢
        obtain ⟨⟨k, comm0, hk⟩, hmem⟩ := hinv.crashed_has_cut ow0 hcr0
        refine ⟨⟨k, comm0, getElem?_snoc_left hk⟩, ?_⟩
        intro k' comm' hk'
        rcases getElem?_snoc_cases hk' with ⟨_, hk0⟩ | ⟨_, heq⟩
        · exact hmem k' comm' hk0
        · have howEq : ow0 = ow := by injection heq
          exact False.elim (hsame howEq)
    · intro p q e1 e2 hlt hp hq hhb
      rcases hhb with
        ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi, hj⟩ |
        ⟨k, j, ep0, ow1, comm0, cl2, ow2, op2, hkj, hk, hcm, hj⟩
      · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq1⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inl ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi0, hj0⟩)
          · cases heq1
        · cases heq2
      · rcases getElem?_snoc_cases hj with ⟨hjlt, hj0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨rfl, _⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inr ⟨k, j, ep0, ow1, comm0, cl2, ow2, op2, hkj, hk0, hcm, hj0⟩)
          · omega
        · cases heq2
  | @recover ow _ hcr =>
    let ep := s.crashEp ow
    let rest := (s.ready.filter (fun r => r.op.keyOf == ow)).map (·.callId)
    obtain ⟨⟨kCut, commCut, hkCut⟩, hcutInReady⟩ := hinv.crashed_has_cut ow hcr
    have hwf' : WellFormedHistory (s.hist ++ [HistoryEvent.recover ep ow rest]) := by
      refine
        { unique_invoke := ?_
          unique_respond := ?_
          matched_respond := ?_
          crashCut_pending_valid := ?_
          crashCut_recover_preserves := ?_
          recover_has_crashCut := ?_ }
      · intro i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.unique_invoke i j c cl1 cl2 ow1 ow2 op1 op2 hi0 hj0
          · cases heq2
        · cases heq
      · intro i j c cl1 cl2 ow1 ow2 r1 r2 hi hj
        rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
        · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.unique_respond i j c cl1 cl2 ow1 ow2 r1 r2 hi0 hj0
          · cases heq2
        · cases heq
      · intro j c cl' ow' res' hj
        rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
        · obtain ⟨i, op0, hlt, hi⟩ := hinv.hist_wf.matched_respond j c cl' ow' res' hj0
          exact ⟨i, op0, hlt, getElem?_snoc_left hi⟩
        · cases heq
      · intro k ep0 ow0 comm0 c hk hmem
        rcases getElem?_snoc_cases hk with ⟨hklt, hk0⟩ | ⟨_, heq⟩
        · obtain ⟨i, cl0, op0, hlt, hi, hnr⟩ := hinv.hist_wf.crashCut_pending_valid k ep0 ow0 comm0 c hk0 hmem
          refine ⟨i, cl0, op0, hlt, getElem?_snoc_left hi, ?_⟩
          intro j cl' ow' res' hjlt hj
          rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨rfl, _⟩
          · exact hnr j cl' ow' res' hjlt hj0
          · omega
        · cases heq
      · intro k m ep0 ow0 comm0 rest0 hlt hk hm c hmem
        rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq1⟩
        · rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨_, heq2⟩
          · exact hinv.hist_wf.crashCut_recover_preserves k m ep0 ow0 comm0 rest0 hlt hk0 hm0 c hmem
          · cases heq2
            exact hcutInReady k comm0 hk0 c hmem
        · cases heq1
      · intro m ep0 ow0 rest0 hm
        rcases getElem?_snoc_cases hm with ⟨_, hm0⟩ | ⟨rfl, heq⟩
        · obtain ⟨k, comm0, hlt, hk⟩ := hinv.hist_wf.recover_has_crashCut m ep0 ow0 rest0 hm0
          exact ⟨k, comm0, hlt, getElem?_snoc_left hk⟩
        · cases heq
          exact ⟨kCut, commCut, lt_len_of_some hkCut, getElem?_snoc_left hkCut⟩
    refine
      { hist_wf := hwf'
        lin_valid := hinv.lin_valid
        used_inv := ?_
        invoked_ok := ?_
        invoked_nodup := hinv.invoked_nodup
        ready_ok := ?_
        ready_nodup := hinv.ready_nodup
        lin_nodup := hinv.lin_nodup
        lin_sound := ?_
        hist_resp_lin := ?_
        comm_in_lin := ?_
        cut_ep_bound := ?_
        crashed_has_cut := ?_
        no_rev_hb := ?_ }
    · intro i c cl' ow' op' hi
      rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq⟩
      · exact hinv.used_inv i c cl' ow' op' hi0
      · cases heq
    · intro r hr
      obtain ⟨hu, hd, ⟨i, hi⟩, hnr, hnl⟩ := hinv.invoked_ok r hr
      refine ⟨hu, hd, ⟨i, getElem?_snoc_left hi⟩, ?_, hnl⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · cases heq
    · intro r hr
      obtain ⟨hu, ⟨i, hi⟩, hnr, hlin⟩ := hinv.ready_ok r hr
      refine ⟨hu, ⟨i, getElem?_snoc_left hi⟩, ?_, hlin⟩
      intro j cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hnr j cl' ow' res' hj0
      · cases heq
    · intro e he
      obtain ⟨hu, ⟨i, hi⟩, hrOr⟩ := hinv.lin_sound e he
      refine ⟨hu, ⟨i, getElem?_snoc_left hi⟩, ?_⟩
      rcases hrOr with ⟨j, hj⟩ | hr
      · exact Or.inl ⟨j, getElem?_snoc_left hj⟩
      · exact Or.inr hr
    · intro j c cl' ow' res' hj
      rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq⟩
      · exact hinv.hist_resp_lin j c cl' ow' res' hj0
      · cases heq
    · intro c hc
      rw [committedPendingIds_append] at hc
      simp [committedPendingIds] at hc
      exact hinv.comm_in_lin c hc
    · intro k ep0 ow0 comm0 hk
      rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq⟩
      · exact hinv.cut_ep_bound k ep0 ow0 comm0 hk0
      · cases heq
    · intro ow0 hcr0
      by_cases hsame : ow0 = ow
      · subst hsame; simp at hcr0
      · simp only [hsame, ↓reduceIte] at hcr0
        obtain ⟨⟨k, comm0, hk⟩, hmem⟩ := hinv.crashed_has_cut ow0 hcr0
        refine ⟨⟨k, comm0, getElem?_snoc_left hk⟩, ?_⟩
        intro k' comm' hk'
        rcases getElem?_snoc_cases hk' with ⟨_, hk0⟩ | ⟨_, heq⟩
        · exact hmem k' comm' hk0
        · cases heq
    · intro p q e1 e2 hlt hp hq hhb
      rcases hhb with
        ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi, hj⟩ |
        ⟨k, j, ep0, ow1, comm0, cl2, ow2, op2, hkj, hk, hcm, hj⟩
      · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hi with ⟨_, hi0⟩ | ⟨_, heq1⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inl ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi0, hj0⟩)
          · cases heq1
        · cases heq2
      · rcases getElem?_snoc_cases hj with ⟨_, hj0⟩ | ⟨_, heq2⟩
        · rcases getElem?_snoc_cases hk with ⟨_, hk0⟩ | ⟨_, heq1⟩
          · exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inr ⟨k, j, ep0, ow1, comm0, cl2, ow2, op2, hkj, hk0, hcm, hj0⟩)
          · cases heq1
        · cases heq2

/-- Every reachable `ConcRegState` has `sFin.hist = s0.hist ++ acts.filterMap concRegEmit`
    and satisfies `ConcRegInv`. -/
theorem concRegExec_inv_and_hist {K maxVal : Nat} {s0 sFin : ConcRegState}
    {acts : List ConcRegAction}
    (hinv0 : ConcRegInv K maxVal s0)
    (hex : ExecSteps (ConcRegStep K maxVal) s0 acts sFin) :
    ConcRegInv K maxVal sFin ∧ sFin.hist = s0.hist ++ acts.filterMap concRegEmit := by
  induction hex with
  | nil s => exact ⟨hinv0, by simp⟩
  | @cons s s1 s2 a rest hstep hrest ih =>
    have hinv1 := concRegStep_preserves_inv hinv0 hstep
    obtain ⟨hinv2, hhist2⟩ := ih hinv1
    refine ⟨hinv2, ?_⟩
    cases hstep <;> simp [concRegEmit, List.filterMap_cons, hhist2, List.append_assoc]

/-- Completing a `ConcRegInv` state by appending responses for every committed-pending
    call in `s.ready` yields a full `Linearizable (absRegSeqSpec K maxVal) s.hist` witness! -/
theorem concRegInv_linearizable {K maxVal : Nat} {s : ConcRegState}
    (hinv : ConcRegInv K maxVal s) :
    Linearizable (absRegSeqSpec K maxVal) s.hist := by
  let suf : History RegOp RegRes :=
    s.ready.map (fun r => HistoryEvent.respond r.callId r.client r.op.keyOf r.res)
  let hComp := s.hist ++ suf
  have hSufResp : ∀ ev ∈ suf, ∃ c cl ow res, ev = HistoryEvent.respond c cl ow res := by
    intro ev hev
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hev
    exact ⟨r.callId, r.client, r.op.keyOf, r.res, rfl⟩
  have hwfComp : WellFormedHistory hComp := by
    refine
      { unique_invoke := ?_
        unique_respond := ?_
        matched_respond := ?_
        crashCut_pending_valid := ?_
        crashCut_recover_preserves := ?_
        recover_has_crashCut := ?_ }
    · intro i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
      rcases Nat.lt_or_ge i s.hist.length with hiH | hiS
      · rcases Nat.lt_or_ge j s.hist.length with hjH | hjS
        · rw [List.getElem?_append_left hiH] at hi
          rw [List.getElem?_append_left hjH] at hj
          exact hinv.hist_wf.unique_invoke i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
        · rw [List.getElem?_append_right hjS] at hj
          obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hj)
          cases hcontra
      · rw [List.getElem?_append_right hiS] at hi
        obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hi)
        cases hcontra
    · intro i j c cl1 cl2 ow1 ow2 r1 r2 hi hj
      rcases Nat.lt_or_ge i s.hist.length with hiH | hiS <;>
      rcases Nat.lt_or_ge j s.hist.length with hjH | hjS
      · rw [List.getElem?_append_left hiH] at hi
        rw [List.getElem?_append_left hjH] at hj
        exact hinv.hist_wf.unique_respond i j c cl1 cl2 ow1 ow2 r1 r2 hi hj
      · rw [List.getElem?_append_left hiH] at hi
        rw [List.getElem?_append_right hjS] at hj
        obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (List.mem_of_getElem? hj)
        cases hreq
        exact False.elim ((hinv.ready_ok r hr).2.2.1 i cl1 ow1 r1 hi)
      · rw [List.getElem?_append_right hiS] at hi
        rw [List.getElem?_append_left hjH] at hj
        obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
        cases hreq
        exact False.elim ((hinv.ready_ok r hr).2.2.1 j cl2 ow2 r2 hj)
      · rw [List.getElem?_append_right hiS] at hi
        rw [List.getElem?_append_right hjS] at hj
        have hnodupInj : ∀ {α : Type} {xs : List α} {a b : Nat} {v : α},
            xs.Nodup → xs[a]? = some v → xs[b]? = some v → a = b := by
          intro α xs
          induction xs with
          | nil => intro _ _ _ _ ha; simp at ha
          | cons x rest ih =>
            intro a b v hnd ha hb
            rw [List.nodup_cons] at hnd
            cases a with
            | zero =>
              simp at ha; subst ha
              cases b with
              | zero => rfl
              | succ b0 => exact False.elim (hnd.1 (List.mem_of_getElem? hb))
            | succ a0 =>
              cases b with
              | zero =>
                simp at hb; subst hb
                exact False.elim (hnd.1 (List.mem_of_getElem? ha))
              | succ b0 => exact congrArg Nat.succ (ih hnd.2 ha hb)
        simp only [suf, List.getElem?_map] at hi hj
        cases hri : s.ready[i - s.hist.length]? with
        | none => simp [hri] at hi
        | some ri =>
          cases hrj : s.ready[j - s.hist.length]? with
          | none => simp [hrj] at hj
          | some rj =>
            simp [hri] at hi; simp [hrj] at hj
            have hci : (s.ready.map (·.callId))[i - s.hist.length]? = some c := by
              simp [hri, hi.1]
            have hcj : (s.ready.map (·.callId))[j - s.hist.length]? = some c := by
              simp [hrj, hj.1]
            have heq := hnodupInj hinv.ready_nodup hci hcj
            omega
    · intro j c cl ow res hj
      rcases Nat.lt_or_ge j s.hist.length with hjH | hjS
      · rw [List.getElem?_append_left hjH] at hj
        obtain ⟨i, op0, hlt, hi⟩ := hinv.hist_wf.matched_respond j c cl ow res hj
        exact ⟨i, op0, hlt, by rw [List.getElem?_append_left (Nat.lt_trans hlt hjH)]; exact hi⟩
      · rw [List.getElem?_append_right hjS] at hj
        obtain ⟨r, hr, hreq⟩ := List.mem_map.mp (List.mem_of_getElem? hj)
        cases hreq
        obtain ⟨_, ⟨i, hi⟩, _, _⟩ := hinv.ready_ok r hr
        have hilt := lt_len_of_some hi
        exact ⟨i, r.op, by omega, by rw [List.getElem?_append_left hilt]; exact hi⟩
    · intro k ep ow comm c hk hmem
      rcases Nat.lt_or_ge k s.hist.length with hkH | hkS
      · rw [List.getElem?_append_left hkH] at hk
        obtain ⟨i, cl0, op0, hlt, hi, hnr⟩ := hinv.hist_wf.crashCut_pending_valid k ep ow comm c hk hmem
        refine ⟨i, cl0, op0, hlt, by rw [List.getElem?_append_left (Nat.lt_trans hlt hkH)]; exact hi, ?_⟩
        intro j cl' ow' res' hjlt hj
        rw [List.getElem?_append_left (Nat.lt_trans hjlt hkH)] at hj
        exact hnr j cl' ow' res' hjlt hj
      · rw [List.getElem?_append_right hkS] at hk
        obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hk)
        cases hcontra
    · intro k m ep ow comm rest hlt hk hm c hmem
      rcases Nat.lt_or_ge k s.hist.length with hkH | hkS
      · rcases Nat.lt_or_ge m s.hist.length with hmH | hmS
        · rw [List.getElem?_append_left hkH] at hk
          rw [List.getElem?_append_left hmH] at hm
          exact hinv.hist_wf.crashCut_recover_preserves k m ep ow comm rest hlt hk hm c hmem
        · rw [List.getElem?_append_right hmS] at hm
          obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hm)
          cases hcontra
      · rw [List.getElem?_append_right hkS] at hk
        obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hk)
        cases hcontra
    · intro m ep ow rest hm
      rcases Nat.lt_or_ge m s.hist.length with hmH | hmS
      · rw [List.getElem?_append_left hmH] at hm
        obtain ⟨k, comm, hlt, hk⟩ := hinv.hist_wf.recover_has_crashCut m ep ow rest hm
        exact ⟨k, comm, hlt, by rw [List.getElem?_append_left (Nat.lt_trans hlt hmH)]; exact hk⟩
      · rw [List.getElem?_append_right hmS] at hm
        obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hm)
        cases hcontra
  have hNoRevComp : NoRevHappensBefore hComp s.linSeq := by
    intro p q e1 e2 hlt hp hq hhb
    rcases hhb with
      ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi, hj⟩ |
      ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hkj, hk, hcm, hj⟩
    · rcases Nat.lt_or_ge j s.hist.length with hjH | hjS
      · have hiH : i < s.hist.length := Nat.lt_trans hij hjH
        rw [List.getElem?_append_left hiH] at hi
        rw [List.getElem?_append_left hjH] at hj
        exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inl ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hij, hi, hj⟩)
      · rw [List.getElem?_append_right hjS] at hj
        obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hj)
        cases hcontra
    · rcases Nat.lt_or_ge j s.hist.length with hjH | hjS
      · have hkH : k < s.hist.length := Nat.lt_trans hkj hjH
        rw [List.getElem?_append_left hkH] at hk
        rw [List.getElem?_append_left hjH] at hj
        exact hinv.no_rev_hb p q e1 e2 hlt hp hq (Or.inr ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hkj, hk, hcm, hj⟩)
      · rw [List.getElem?_append_right hjS] at hj
        obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hj)
        cases hcontra
  refine ⟨hinv.hist_wf, hComp, s.linSeq, ?_, s.cells, hinv.lin_valid⟩
  refine
    { wf_comp := hwfComp
      extends_h := ⟨suf, rfl, hSufResp⟩
      nodup_calls := hinv.lin_nodup
      seq_sound := ?_
      covers_completed := hinv.hist_resp_lin
      covers_committed_pending := hinv.comm_in_lin
      respects_order := noRevHappensBefore_to_respectsPrecedence hwfComp hNoRevComp }
  intro e he
  obtain ⟨_, ⟨i, hi⟩, hrOr⟩ := hinv.lin_sound e he
  have hiLt := lt_len_of_some hi
  rcases hrOr with ⟨j, hj⟩ | ⟨r, hr, hrc, hrcl, hrop, hrres, hrow⟩
  · have hjLt := lt_len_of_some hj
    obtain ⟨i0, op0, hlt, hi0⟩ := hinv.hist_wf.matched_respond j e.callId e.client e.owner e.res hj
    have hiEq := hinv.hist_wf.unique_invoke i i0 e.callId e.client e.client e.owner e.owner e.op op0 hi hi0
    subst hiEq
    exact ⟨i, j, hlt,
      by rw [List.getElem?_append_left hiLt]; exact hi,
      by rw [List.getElem?_append_left hjLt]; exact hj⟩
  · obtain ⟨k, hklt, hkeq⟩ := List.mem_iff_getElem.mp hr
    refine ⟨i, s.hist.length + k, by omega,
      by rw [List.getElem?_append_left hiLt]; exact hi, ?_⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    have hkeyEq : r.op.keyOf = e.owner := hrow
    simp [suf, List.getElem?_eq_getElem hklt, hkeq, hrc, hrcl, hrop, hrres]
    rw [← hrop]; exact hkeyEq

/-- Flagship Universal Step-to-History Linearizability Theorem for the bounded
    concurrent multi-key versioned register:
    EVERY reachable trace (arbitrary clients, overlapping calls, contended keys,
    disjoint keys, silent scrub steps, and crash/recovery cuts) produces a
    well-formed history that is `Linearizable` against `absRegSeqSpec K maxVal`! -/
theorem concReg_stepTraceToHistory (K maxVal : Nat) :
    StepTraceToHistory concRegInit (ConcRegStep K maxVal) concRegEmit (absRegSeqSpec K maxVal) where
  trace_wellFormed := by
    intro s0 acts sFin hinit hex
    obtain ⟨hinvF, hhistF⟩ := concRegExec_inv_and_hist (concRegInv_init hinit) hex
    rw [hinit.2.2.2.2.2.2.1, List.nil_append] at hhistF
    rw [← hhistF]
    exact hinvF.hist_wf
  trace_linearizable := by
    intro s0 acts sFin hinit hex
    obtain ⟨hinvF, hhistF⟩ := concRegExec_inv_and_hist (concRegInv_init hinit) hex
    rw [hinit.2.2.2.2.2.2.1, List.nil_append] at hhistF
    rw [← hhistF]
    exact concRegInv_linearizable hinvF

/-- Same-key serialization theorem on a contended key:
    whenever two distinct committed write/CAS-success operations target the same
    contended key `k` in a valid `AbsRegSeqExec`, the earlier operation strictly
    produces a lower version than the later operation! -/
theorem concReg_same_key_serialized {K maxVal : Nat} :
    ∀ {st0 stFin : RegState} {seq : SeqHistory RegOp RegRes},
      AbsRegSeqExec K maxVal st0 seq stFin →
      ∀ (p q : Nat) (e1 e2 : SeqCall RegOp RegRes) (k v1 v2 : Nat),
        p < q →
        seq[p]? = some e1 →
        seq[q]? = some e2 →
        e1.op.keyOf = k →
        e2.op.keyOf = k →
        (e1.res = .wrote v1 ∨ e1.res = .casOk v1) →
        (e2.res = .wrote v2 ∨ e2.res = .casOk v2) →
        v1 < v2 := by
  have hmono : ∀ {st0 stFin : RegState} {seq : SeqHistory RegOp RegRes},
      AbsRegSeqExec K maxVal st0 seq stFin → ∀ k, (st0 k).ver ≤ (stFin k).ver := by
    intro st0 stFin seq hex
    induction hex with
    | nil _ => intro _; exact Nat.le_refl _
    | @cons st _ call _ _ _ _ _ ih =>
      intro k
      exact Nat.le_trans (absRegEval_ver_mono st call.op k) (ih k)
  have hstepVer : ∀ (st : RegState) (op : RegOp) (v : Nat),
      ((absRegEval st op).2 = .wrote v ∨ (absRegEval st op).2 = .casOk v) →
      (st op.keyOf).ver < v ∧ ((absRegEval st op).1 op.keyOf).ver = v := by
    intro st op v hres
    cases op with
    | read k => rcases hres with h | h <;> cases h
    | write k x =>
      rcases hres with h | h
      · simp only [absRegEval, RegRes.wrote.injEq] at h
        subst h; simp [absRegEval, RegOp.keyOf]
      · simp [absRegEval] at h
    | cas k expV newV =>
      simp only [absRegEval] at hres ⊢
      split at hres
      · rename_i hveq
        rcases hres with h | h
        · cases h
        · cases h
          simp [RegOp.keyOf, hveq]
      · rcases hres with h | h <;> cases h
  intro st0 stFin seq hex
  induction hex with
  | nil _ => intro _ _ _ _ _ _ _ _ hp; simp at hp
  | @cons st stFin call rest hown hdom hres htail ih =>
    intro p q e1 e2 k v1 v2 hlt hp hq hk1 hk2 hr1 hr2
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q0 =>
        simp at hp; subst hp
        have hv1 : ((absRegEval st call.op).1 k).ver = v1 := by
          rw [← hk1]
          exact (hstepVer st call.op v1 (by rw [hres]; exact hr1)).2
        have hfind : ∀ {sA sB : RegState} {xs : SeqHistory RegOp RegRes} {idx : Nat},
            AbsRegSeqExec K maxVal sA xs sB →
            xs[idx]? = some e2 →
            (sA k).ver < v2 := by
          intro sA sB xs idx hx
          induction hx generalizing idx with
          | nil _ => intro h; simp at h
          | @cons sA _ c0 r0 _ _ hres0 htail0 ih0 =>
            intro hidx
            cases idx with
            | zero =>
              simp at hidx; subst hidx
              rw [← hk2]
              exact (hstepVer sA c0.op v2 (by rw [hres0]; exact hr2)).1
            | succ idx0 =>
              exact Nat.lt_of_le_of_lt (absRegEval_ver_mono sA c0.op k) (ih0 hidx)
        rw [← hv1]
        exact hfind htail hq
    | succ p0 =>
      cases q with
      | zero => omega
      | succ q0 =>
        exact ih p0 q0 e1 e2 k v1 v2 (Nat.lt_of_succ_lt_succ hlt) hp hq hk1 hk2 hr1 hr2

/-! ============================================================================
    4. Connecting Bounded Register to Tier 0A `TotalRefinementJudgment`
    ============================================================================ -/

/-- Abstract observable register commit effect. -/
inductive AbsRegEff where
  | committed (key : Nat) (res : RegRes)
  deriving DecidableEq, BEq, Repr

/-- Concrete register effect including an internal housekeeping event hidden by `ObsMap`. -/
inductive ConcRegEff where
  | internalTouch (key : Nat)
  | durableCommit (key : Nat) (res : RegRes)
  deriving DecidableEq, BEq, Repr

/-- Concrete serialized register state carrying bounded internal scrub countdown (`WFStutter`). -/
structure ConcSerialState where
  cells     : RegState
  scrubLeft : Nat

/-- Contract profile for the bounded register: framing, bounded hidden work,
    unit-compatible cost bound, and durable crash recovery. -/
def regContractProfile : ContractProfile where
  hasFraming       := true
  hasHiddenWork    := true
  hasCostBound     := true
  hasEnvAssumption := false
  hasDurability    := true

/-- Nominal cost unit for register step accounting. -/
def regCostUnit : CostUnit := ⟨"reg_ops"⟩

/-- Abstract sequential register `TransitionContract`. -/
def absRegContract (K maxVal : Nat) :
    TransitionContract RegState RegOp RegRes RegErr AbsRegEff where
  init   := fun s => s = initRegState
  dom    := fun _ op => absRegDom K maxVal op
  accept := fun _ op => absRegDom K maxVal op
  inv    := fun s => ∀ k, (s k).val ≤ maxVal
  step   := fun s op s' out effs =>
    let (sNext, res) := absRegEval s op
    s' = sNext ∧ out = .ok res ∧ effs = [.committed op.keyOf res]

/-- Abstract sequential register `LayerSystem` with untouched-key framing and durability. -/
def absRegLayer (K maxVal : Nat) :
    LayerSystem regCostUnit Nat RegState RegOp RegRes RegErr AbsRegEff
      (Nat → RegCell) RegState RegState Unit where
  contract   := absRegContract K maxVal
  silent     := fun _ _ => False
  silent_inv := fun _ _ _ h => False.elim h
  frameOf    := fun op s => fun k => if k = op.keyOf then ⟨0, 0⟩ else s k
  costAlg    := CostAlgebra.nat regCostUnit
  costOf     := fun _ _ => 1
  durable    :=
    { durableOf := id
      ackOf     := id
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s
      recover   := id }

/-- Concrete register `TransitionContract` emitting an internal trace event plus
    the durable commit effect, resetting `scrubLeft` to `1` on writes/CAS. -/
def concSerialContract (K maxVal : Nat) :
    TransitionContract ConcSerialState RegOp RegRes RegErr ConcRegEff where
  init   := fun s => s.cells = initRegState ∧ s.scrubLeft ≤ 1
  dom    := fun _ op => absRegDom K maxVal op
  accept := fun _ op => absRegDom K maxVal op
  inv    := fun s => (∀ k, (s.cells k).val ≤ maxVal) ∧ s.scrubLeft ≤ 1
  step   := fun s op s' out effs =>
    let (cellsNext, res) := absRegEval s.cells op
    s'.cells = cellsNext ∧ s'.scrubLeft = 1 ∧ out = .ok res ∧
    effs = [.internalTouch op.keyOf, .durableCommit op.keyOf res]

/-- Concrete register `LayerSystem` with bounded silent scrub steps (`WFStutter`),
    untouched-key framing, `reg_ops` cost = 2, and durable recovery. -/
def concSerialLayer (K maxVal : Nat) :
    LayerSystem regCostUnit Nat ConcSerialState RegOp RegRes RegErr ConcRegEff
      (Nat → RegCell) RegState RegState Unit where
  contract   := concSerialContract K maxVal
  silent     := fun s s' => 0 < s.scrubLeft ∧ s' = { s with scrubLeft := s.scrubLeft - 1 }
  silent_inv := by
    intro s s' ⟨hb, hsc⟩ ⟨_, hs'⟩
    subst hs'
    exact ⟨hb, by dsimp only; omega⟩
  frameOf    := fun op s => fun k => if k = op.keyOf then ⟨0, 0⟩ else s.cells k
  costAlg    := CostAlgebra.nat regCostUnit
  costOf     := fun _ _ => 2
  durable    :=
    { durableOf := fun s => s.cells
      ackOf     := fun s => s.cells
      outboxOf  := fun _ => ()
      crashCut  := fun s d => d = s.cells
      recover   := fun d => ⟨d, 0⟩ }

/-- Observation map hiding `.internalTouch` and projecting `.durableCommit` to `.committed`. -/
def concRegObsMap : ObsMap RegRes RegErr ConcRegEff RegRes RegErr AbsRegEff where
  mapOk   := id
  mapErr  := id
  effProj := ⟨fun
    | .internalTouch _      => none
    | .durableCommit k res  => some (.committed k res)⟩

/-- State refinement relation tying `ConcSerialState` to `RegState`. -/
def concRegRel (sc : ConcSerialState) (sa : RegState) : Prop := sc.cells = sa

/-- Flagship Tier 0B Refinement Theorem connecting the bounded register implementation
    directly to the abstract sequential register via `TotalRefinementJudgment`
    (framing + `WFStutter` + `reg_ops` cost bound + durable crash recovery)! -/
theorem concReg_refines_absReg (K maxVal : Nat) (hK : 0 < K) :
    TotalRefinementJudgment regContractProfile concRegRel concRegObsMap
      (EnvAssumption.trivial () (.read 0))
      (concSerialLayer K maxVal) (absRegLayer K maxVal)
      (CostBridge.ofSameAlg (CostAlgebra.nat regCostUnit) 1) := by
  have hwfC : WellFormedContract (concSerialContract K maxVal) := by
    have hinvP : InvPreserved (concSerialContract K maxVal) := by
      refine ⟨?_, ?_⟩
      · intro s ⟨hc, hs⟩
        refine ⟨fun k => ?_, hs⟩
        rw [hc]; simp [initRegState]
      · intro s op s' out effs ⟨hb, _⟩ hdom ⟨hc', hs', _, _⟩
        refine ⟨fun k => ?_, by omega⟩
        rw [hc']; exact absRegEval_val_bounded hb hdom k
    have haccP : AcceptIffLaw (concSerialContract K maxVal) := by
      intro s op s' out effs _ hdom ⟨_, _, hout, _⟩
      subst hout
      exact ⟨fun _ => hdom, fun _ => rfl⟩
    have htotP : TotalOnDomain (concSerialContract K maxVal) := by
      intro s op _ _
      exact ⟨⟨(absRegEval s.cells op).1, 1⟩, .ok (absRegEval s.cells op).2,
        [.internalTouch op.keyOf, .durableCommit op.keyOf (absRegEval s.cells op).2],
        rfl, rfl, rfl, rfl⟩
    have hrejP : RejectPreservesLaw (concSerialContract K maxVal) := by
      intro _ _ _ _ _ _ _ ⟨_, _, hout, _⟩
      cases hout
    refine ⟨hinvP, haccP, htotP, hrejP, nonVacuous_of_laws hinvP htotP haccP ?_ ?_⟩
    · exact ⟨⟨initRegState, 0⟩, rfl, Nat.zero_le 1⟩
    · exact ⟨⟨initRegState, 0⟩, .read 0,
        ⟨⟨initRegState, 0⟩, ⟨rfl, Nat.zero_le 1⟩, ReachableFrom.refl _⟩, hK, hK⟩
  refine ⟨hwfC, ?_⟩
  refine
    { init_sim := ?_
      dom_preserve := ?_
      accept_preserve := ?_
      step_sim := ?_
      env_discipline := ?_
      frame_law := ?_
      stutter_law := ?_
      stutter_discipline := ?_
      cost_law := ?_
      recovery_law := ?_ }
  · intro _ sc ⟨hc, _⟩
    exact ⟨initRegState, rfl, hc⟩
  · intro _ _ _ _ _ _ _ _ _ _ hd; exact hd
  · intro _ _ _ _ _ _ _ _ _ _ _; exact Iff.rfl
  · intro _ _ _ _ sc sa op sc' outC effsC _ hR _ _ _ ⟨hc', _, hout, heffs⟩
    subst hR; subst hout; subst heffs
    refine ⟨(absRegEval sc.cells op).1, ?_, hc'⟩
    dsimp only [absRegLayer, absRegContract, concRegObsMap, ObsMap.mapOutcome, ObsMap.projectEffs,
      EventProj.projectTrace]
    exact ⟨rfl, rfl, rfl⟩
  · intro _ _ _ _; trivial
  · intro _
    refine ⟨fun sc sa op hR _ _ => by simp [concSerialLayer, absRegLayer, concRegRel] at hR ⊢; rw [hR], ?_⟩
    intro _ _ sc sa op sc' outC effsC _ _ _ _ _ ⟨hc', _, _, _⟩
    funext k
    simp only [concSerialLayer]
    by_cases hk : k = op.keyOf
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [hc']
      exact absRegEval_other_key sc.cells op hk
  · intro _
    exact WFStutter.ofRankFn (· < ·) (fun s => s.scrubLeft) Nat.lt_wfRel.wf (by
      intro sc sa sc' hR _ _ ⟨hpos, hs'⟩
      subst hs'
      exact Or.inl ⟨hR, by dsimp only; omega⟩)
  · intro h; cases h
  · intro _ _ _ _ _ _ _ _ _ _ _
    simp [concSerialLayer, absRegLayer, CostBridge.ofSameAlg, CostAlgebra.nat]
  · intro _
    refine
      { durable_agree := fun sc sa hR _ _ => ⟨hR, rfl⟩
        clean_cut_admissible_c := fun _ _ => rfl
        clean_cut_admissible_a := fun _ _ => rfl
        crash_cut_valid := fun sc dC ⟨hb, _⟩ hd => by subst hd; exact ⟨hb, Nat.zero_le 1⟩
        recover_sim := fun sc sa dC hR ⟨hb, _⟩ hsInv hd => by
          subst hR; subst hd
          exact ⟨sc.cells, rfl, ⟨hb, Nat.zero_le 1⟩, hsInv, rfl, rfl, rfl, rfl, rfl⟩ }

/-! ============================================================================
    5. Strict Separation: Passing a Finite `ScheduleSample` ≠ Universal `Linearizable`
    ============================================================================ -/

/-- Deliberately buggy register step allowing an unguarded stale read (`val = 0, ver = 0`)
    even after a completed write. Used to prove `scheduleSample_not_implies_linearizable`. -/
inductive BuggyRegStep : ConcRegState → ConcRegAction → ConcRegState → Prop where
  | valid {s s' : ConcRegState} {act : ConcRegAction} :
      ConcRegStep 2 1000 s act s' → BuggyRegStep s act s'
  | staleReadRespond {s : ConcRegState} {rec : InFlightCall} :
      rec ∈ s.invoked →
      rec.op = .read 0 →
      BuggyRegStep s (.respond rec.callId rec.client 0 (.readVal 0 0))
        { s with
          invoked := s.invoked.filter (fun r => r.callId != rec.callId)
          hist    := s.hist ++ [.respond rec.callId rec.client 0 (.readVal 0 0)] }

/-- Machine-checked stale-read refutation theorem:
    a read returning `(val=0, ver=0)` invoked STRICTLY AFTER a completed `write(0, 42)`
    strictly violates `Linearizable (absRegSeqSpec 2 1000)`. -/
theorem stale_read_after_write_not_linearizable :
    let hStale : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 42)
      , .respond 1 0 0 (.wrote 1)
      , .invoke 2 1 0 (.read 0)
      , .respond 2 1 0 (.readVal 0 0) ]
    ¬ Linearizable (absRegSeqSpec 2 1000) hStale := by
  intro hStale hlin
  obtain ⟨hw, hComp, seq, hex, stFin, hExec⟩ := hlin
  obtain ⟨suf, hEq, hSuf⟩ := hex.extends_h
  obtain ⟨e1, he1m, he1c, _, _, he1r⟩ := hex.covers_completed 1 1 0 0 (.wrote 1) rfl
  obtain ⟨e2, he2m, he2c, _, _, he2r⟩ := hex.covers_completed 3 2 1 0 (.readVal 0 0) rfl
  have hp12 : precedes hStale 1 2 := ⟨1, 2, 0, 0, .wrote 1, 1, 0, .read 0, by decide, rfl, rfl⟩
  have hsb : SeqBefore seq 1 2 :=
    hex.respects_order 1 2
      (List.mem_map.mpr ⟨e1, he1m, he1c⟩)
      (List.mem_map.mpr ⟨e2, he2m, he2c⟩)
      (Or.inl (hEq ▸ precedes_append_left hp12))
  -- Every call in `seq` has `callId = 1` or `callId = 2` (the only invokes in `hComp`).
  have hCallInfo : ∀ e ∈ seq,
      (e.callId = 1 ∧ e.op = .write 0 42 ∧ e.res = .wrote 1) ∨
      (e.callId = 2 ∧ e.op = .read 0 ∧ e.res = .readVal 0 0) := by
    intro e hem
    obtain ⟨i, j, _, hi, hj⟩ := hex.seq_sound e hem
    have hiH : i < hStale.length := by
      rcases Nat.lt_or_ge i hStale.length with hlt | hge
      · exact hlt
      · rw [hEq, List.getElem?_append_right hge] at hi
        obtain ⟨_, _, _, _, hcontra⟩ := hSuf _ (List.mem_of_getElem? hi)
        cases hcontra
    rw [hEq, List.getElem?_append_left hiH] at hi
    match i with
    | 0 =>
      simp [hStale] at hi
      rcases hi with ⟨h1, h2, h3, h4⟩
      have hj1 : hComp[1]? = some (HistoryEvent.respond 1 0 0 (.wrote 1)) := by
        rw [hEq]; rfl
      have hj' : hComp[j]? = some (HistoryEvent.respond 1 e.client e.owner e.res) := by
        rw [h1]; exact hj
      have heqj := hex.wf_comp.unique_respond j 1 1 e.client 0 e.owner 0 e.res (.wrote 1) hj' hj1
      subst heqj
      have hinj := Option.some.inj (hj'.symm.trans hj1)
      have hresEq : e.res = .wrote 1 := by injection hinj
      exact Or.inl ⟨h1.symm, h4.symm, hresEq⟩
    | 1 => simp [hStale] at hi
    | 2 =>
      simp [hStale] at hi
      rcases hi with ⟨h1, h2, h3, h4⟩
      have hj3 : hComp[3]? = some (HistoryEvent.respond 2 1 0 (.readVal 0 0)) := by
        rw [hEq]; rfl
      have hj' : hComp[j]? = some (HistoryEvent.respond 2 e.client e.owner e.res) := by
        rw [h1]; exact hj
      have heqj := hex.wf_comp.unique_respond j 3 2 e.client 1 e.owner 0 e.res (.readVal 0 0) hj' hj3
      subst heqj
      have hinj := Option.some.inj (hj'.symm.trans hj3)
      have hresEq : e.res = .readVal 0 0 := by injection hinj
      exact Or.inr ⟨h1.symm, h4.symm, hresEq⟩
    | 3 => simp [hStale] at hi
    | n + 4 => simp [hStale] at hiH; omega
  -- Walk `hExec` using `hsb`: after call 1 (`write 0 42`), key 0's version is >= 1,
  -- so later call 2 cannot return `.readVal 0 0`!
  obtain ⟨p, q, a1, a2, hlt, hp, hq, ha1, ha2⟩ := hsb
  have ha1Write : a1.op = .write 0 42 := by
    rcases hCallInfo a1 (List.mem_of_getElem? hp) with ⟨_, hop, _⟩ | ⟨hc, _, _⟩
    · exact hop
    · rw [ha1] at hc; cases hc
  have ha2Read : a2.op = .read 0 ∧ a2.res = .readVal 0 0 := by
    rcases hCallInfo a2 (List.mem_of_getElem? hq) with ⟨hc, _, _⟩ | ⟨_, hop, hres⟩
    · rw [ha2] at hc; cases hc
    · exact ⟨hop, hres⟩
  have hcontra : ∀ {sA sB : RegState} {xs : SeqHistory RegOp RegRes} {p q : Nat},
      AbsRegSeqExec 2 1000 sA xs sB →
      p < q → xs[p]? = some a1 → xs[q]? = some a2 → False := by
    intro sA sB xs p q hx
    induction hx generalizing p q with
    | nil _ => intro _ hp'; simp at hp'
    | @cons sA _ c0 r0 _ _ hres0 htail0 ih0 =>
      intro hlt' hp' hq'
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q0 =>
          simp at hp'; subst hp'
          have hpos : 1 ≤ ((absRegEval sA c0.op).1 0).ver := by
            rw [ha1Write]; simp [absRegEval]
          have hwalk : ∀ {sX sY : RegState} {ys : SeqHistory RegOp RegRes} {idx : Nat},
              AbsRegSeqExec 2 1000 sX ys sY →
              1 ≤ (sX 0).ver →
              ys[idx]? = some a2 → False := by
            intro sX sY ys idx hy
            induction hy generalizing idx with
            | nil _ => intro _ h; simp at h
            | @cons sX _ c1 r1 _ _ hres1 htail1 ih1 =>
              intro hge hidx
              cases idx with
              | zero =>
                simp at hidx; subst hidx
                rw [ha2Read.1, ha2Read.2] at hres1
                simp [absRegEval] at hres1
                omega
              | succ idx0 =>
                exact ih1 (Nat.le_trans hge (absRegEval_ver_mono sX c1.op 0)) hidx
          exact hwalk htail0 hpos hq'
      | succ p0 =>
        cases q with
        | zero => omega
        | succ q0 => exact ih0 (Nat.lt_of_succ_lt_succ hlt') hp' hq'
  exact hcontra hExec hlt hp hq

/-- Theorem formally separating finite `ScheduleSample` from universal `Linearizable`:
    `BuggyRegStep` passes a valid finite `ScheduleSample` (single benign trace)
    YET strictly fails universal `StepTraceToHistory` (`¬ StepTraceToHistory ...`)! -/
theorem scheduleSample_not_implies_linearizable :
    (∃ sample : ScheduleSample ConcRegAction RegOp RegRes,
      sample.validFor concRegInit BuggyRegStep concRegEmit (absRegSeqSpec 2 1000)) ∧
    ¬ StepTraceToHistory concRegInit BuggyRegStep concRegEmit (absRegSeqSpec 2 1000) := by
  constructor
  · -- Passing finite schedule sample: a benign 1-write trace `[invoke 1, commit 1, respond 1]`
    let acts : List ConcRegAction :=
      [ .invoke 1 0 (.write 0 42), .commit 1, .respond 1 0 0 (.wrote 1) ]
    let obsH : History RegOp RegRes :=
      [ .invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1) ]
    let wSeq : SeqHistory RegOp RegRes := [⟨1, 0, 0, .write 0 42, .wrote 1⟩]
    refine ⟨⟨"benign_single_write_sample", acts, obsH, wSeq⟩, ?_, rfl, ?_⟩
    · let s0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 0, [], []⟩
      let s1 : ConcRegState :=
        { s0 with
          invoked := [⟨1, 0, .write 0 42⟩]
          usedIds := [1]
          hist    := [.invoke 1 0 0 (.write 0 42)] }
      let s2 : ConcRegState :=
        { s1 with
          cells   := (absRegEval initRegState (.write 0 42)).1
          invoked := []
          ready   := [⟨1, 0, .write 0 42, .wrote 1⟩]
          linSeq  := [⟨1, 0, 0, .write 0 42, .wrote 1⟩] }
      let s3 : ConcRegState :=
        { s2 with
          ready := []
          hist  := [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1)] }
      have h1 : ConcRegStep 2 1000 s0 (.invoke 1 0 (.write 0 42)) s1 :=
        ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s0]) rfl
      have h2 : ConcRegStep 2 1000 s1 (.commit 1) s2 :=
        ConcRegStep.commit (rec := ⟨1, 0, .write 0 42⟩) (List.Mem.head _) rfl
      have h3 : ConcRegStep 2 1000 s2 (.respond 1 0 0 (.wrote 1)) s3 :=
        ConcRegStep.respond (rec := ⟨1, 0, .write 0 42, .wrote 1⟩) (List.Mem.head _) rfl
      exact ⟨s0, s3, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ExecSteps.cons (BuggyRegStep.valid h1)
          (ExecSteps.cons (BuggyRegStep.valid h2)
            (ExecSteps.cons (BuggyRegStep.valid h3) (ExecSteps.nil _)))⟩
    · let s0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 0, [], []⟩
      let s1 : ConcRegState :=
        { s0 with
          invoked := [⟨1, 0, .write 0 42⟩]
          usedIds := [1]
          hist    := [.invoke 1 0 0 (.write 0 42)] }
      let s2 : ConcRegState :=
        { s1 with
          cells   := (absRegEval initRegState (.write 0 42)).1
          invoked := []
          ready   := [⟨1, 0, .write 0 42, .wrote 1⟩]
          linSeq  := [⟨1, 0, 0, .write 0 42, .wrote 1⟩] }
      let s3 : ConcRegState :=
        { s2 with
          ready := []
          hist  := [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1)] }
      have hlin := (concReg_stepTraceToHistory 2 1000).trace_linearizable s0 acts s3
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (ExecSteps.cons (ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s0]) rfl)
          (ExecSteps.cons (ConcRegStep.commit (rec := ⟨1, 0, .write 0 42⟩) (List.Mem.head _) rfl)
            (ExecSteps.cons (ConcRegStep.respond (rec := ⟨1, 0, .write 0 42, .wrote 1⟩)
              (List.Mem.head _) rfl) (ExecSteps.nil _))))
      have hwf : WellFormedHistory obsH := hlin.1
      refine ⟨hwf, obsH, ?_, _, AbsRegSeqExec.cons rfl ⟨by decide, by decide⟩ rfl (AbsRegSeqExec.nil _)⟩
      refine
        { wf_comp := hwf
          extends_h := ⟨[], by simp, fun _ h => by cases h⟩
          nodup_calls := by simp [wSeq]
          seq_sound := by
            intro e he; simp [wSeq] at he; subst he
            exact ⟨0, 1, by decide, rfl, rfl⟩
          covers_completed := by
            intro j c cl ow res hj
            match j with
            | 0 => simp [obsH] at hj
            | 1 =>
              simp [obsH] at hj
              rcases hj with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨⟨1, 0, 0, .write 0 42, .wrote 1⟩, List.Mem.head _, rfl, rfl, rfl, rfl⟩
            | n + 2 => simp [obsH] at hj
          covers_committed_pending := by intro c hc; simp [obsH, committedPendingIds] at hc
          respects_order := by
            intro c1 c2 hc1 hc2 hhb
            simp [wSeq] at hc1 hc2; subst hc1; subst hc2
            exact False.elim (happensBefore_irrefl hwf hhb) }
  · -- Universal `StepTraceToHistory` FAILS via the stale-read trace!
    intro hAll
    let s0 : ConcRegState := ⟨initRegState, [], [], [], fun _ => false, fun _ => 0, 0, [], []⟩
    let s1 : ConcRegState :=
      { s0 with
        invoked := [⟨1, 0, .write 0 42⟩]
        usedIds := [1]
        hist    := [.invoke 1 0 0 (.write 0 42)] }
    let s2 : ConcRegState :=
      { s1 with
        cells   := (absRegEval initRegState (.write 0 42)).1
        invoked := []
        ready   := [⟨1, 0, .write 0 42, .wrote 1⟩]
        linSeq  := [⟨1, 0, 0, .write 0 42, .wrote 1⟩] }
    let s3 : ConcRegState :=
      { s2 with
        ready := []
        hist  := [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1)] }
    let s4 : ConcRegState :=
      { s3 with
        invoked := [⟨2, 1, .read 0⟩]
        usedIds := [2, 1]
        hist    := [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1), .invoke 2 1 0 (.read 0)] }
    let s5 : ConcRegState :=
      { s4 with
        invoked := []
        hist    := [.invoke 1 0 0 (.write 0 42), .respond 1 0 0 (.wrote 1),
                    .invoke 2 1 0 (.read 0), .respond 2 1 0 (.readVal 0 0)] }
    let badActs : List ConcRegAction :=
      [ .invoke 1 0 (.write 0 42)
      , .commit 1
      , .respond 1 0 0 (.wrote 1)
      , .invoke 2 1 (.read 0)
      , .respond 2 1 0 (.readVal 0 0) ]
    have h1 : BuggyRegStep s0 (.invoke 1 0 (.write 0 42)) s1 :=
      BuggyRegStep.valid (ConcRegStep.invoke ⟨by decide, by decide⟩ (by simp [s0]) rfl)
    have h2 : BuggyRegStep s1 (.commit 1) s2 :=
      BuggyRegStep.valid (ConcRegStep.commit (rec := ⟨1, 0, .write 0 42⟩) (List.Mem.head _) rfl)
    have h3 : BuggyRegStep s2 (.respond 1 0 0 (.wrote 1)) s3 :=
      BuggyRegStep.valid (ConcRegStep.respond (rec := ⟨1, 0, .write 0 42, .wrote 1⟩)
        (List.Mem.head _) rfl)
    have h4 : BuggyRegStep s3 (.invoke 2 1 (.read 0)) s4 :=
      BuggyRegStep.valid (ConcRegStep.invoke (by show 0 < 2; decide) (by simp [s3, s2, s1]) rfl)
    have h5 : BuggyRegStep s4 (.respond 2 1 0 (.readVal 0 0)) s5 :=
      BuggyRegStep.staleReadRespond (rec := ⟨2, 1, .read 0⟩) (List.Mem.head _) rfl
    have hex : ExecSteps BuggyRegStep s0 badActs s5 :=
      ExecSteps.cons h1 (ExecSteps.cons h2 (ExecSteps.cons h3
        (ExecSteps.cons h4 (ExecSteps.cons h5 (ExecSteps.nil _)))))
    have hlin := hAll.trace_linearizable s0 badActs s5 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hex
    exact stale_read_after_write_not_linearizable hlin

end WrelaTargets.Domains.Linearizability
