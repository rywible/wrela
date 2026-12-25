/-
  Wrela.Devices.ITree: Audited coinductive / step-indexed Streaming Capability `ECALL`
  Interaction Tree (`EcallITree`) modeling unbounded capability-mediated syscalls
  (`emit_uart`, `blk_read`, `blk_write`, `yield`) with productive silent-step (`tau`)
  bounds and the capability-allowlist soundness theorem (`itree_respects_caps`).
-/

namespace Wrela.Devices.ITree

/-! ## Capabilities & Streaming `ECALL` Syscall Events -/

/-- Fine-grained capability tokens governing bare-metal OS syscalls. -/
inductive EcallCap where
  | uartTx
  | blkRead
  | blkWrite
  | yield
  deriving DecidableEq, Repr

/-- Exact 512-byte sector payload carried across block syscalls. -/
abbrev SectorBytes := Fin 512 → BitVec 8

/-- Capability-mediated bare-metal OS `ECALL` events. -/
inductive EcallEvent where
  | emit_uart (byte : BitVec 8)
  | blk_read  (sector : Nat)
  | blk_write (sector : Nat) (data : SectorBytes)
  | yield

/-- Required capability token for each `EcallEvent`. -/
def EcallEvent.requiredCap : EcallEvent → EcallCap
  | .emit_uart _   => .uartTx
  | .blk_read _    => .blkRead
  | .blk_write _ _ => .blkWrite
  | .yield         => .yield

/-- Response payload returned by the kernel/hypervisor for each `EcallEvent`. -/
def EcallResponse : EcallEvent → Type
  | .emit_uart _   => Unit
  | .blk_read _    => SectorBytes
  | .blk_write _ _ => Bool
  | .yield         => Unit

/-- Capability allowlist predicate. -/
def CapAllowed (allowed : List EcallCap) (ev : EcallEvent) : Prop :=
  ev.requiredCap ∈ allowed

/-- Decidable capability allowlist check. -/
def capAllowedBool (allowed : List EcallCap) (ev : EcallEvent) : Bool :=
  allowed.contains ev.requiredCap

theorem capAllowedBool_eq_true_iff (allowed : List EcallCap) (ev : EcallEvent) :
    capAllowedBool allowed ev = true ↔ CapAllowed allowed ev := by
  unfold capAllowedBool CapAllowed
  induction allowed with
  | nil => simp
  | cons c cs ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (ih.mp htail)
    · intro h
      cases h with
      | inl heq => exact Or.inl heq
      | inr htail => exact Or.inr (ih.mpr htail)

/-! ## Coinductive / Step-Indexed `EcallITree` -/

/-- One productive unfolding layer of an `EcallITree` over continuation state `κ`. -/
inductive EcallNode (α : Type) (κ : Type) where
  | ret (a : α)
  | tau (next : κ)
  | vis (ev : EcallEvent) (k : EcallResponse ev → κ)

/-- Coinductive (coalgebraic) unbounded Streaming Capability `ECALL` Interaction Tree.
    Models both finite computations and infinite streaming OS daemons via a hidden
    state space `State`, initial state `init`, and single-step unfolding `unfold`. -/
structure EcallITree (α : Type) where
  State  : Type
  init   : State
  unfold : State → EcallNode α State

/-- Step-indexed execution outcome after running up to `fuel` unfolding steps. -/
inductive RunResult (α : Type) where
  | halted       (val : α) (trace : List EcallEvent)
  | ongoing      (trace : List EcallEvent)
  | capViolation (ev : EcallEvent) (trace : List EcallEvent)

/-- Extract the syscall event trace recorded by a `RunResult`. -/
def RunResult.trace {α : Type} : RunResult α → List EcallEvent
  | .halted _ tr         => tr
  | .ongoing tr          => tr
  | .capViolation _ tr   => tr

/-- True iff execution did not trigger any capability violation. -/
def RunResult.noViolation {α : Type} : RunResult α → Prop
  | .halted _ _          => True
  | .ongoing _           => True
  | .capViolation _ _    => False

/-- Environment response oracle supplying responses to allowed syscalls. -/
abbrev EcallEnv := (ev : EcallEvent) → EcallResponse ev

/-- Step-indexed interpreter for an `EcallITree` from an arbitrary internal state `s`,
    enforcing the capability allowlist `allowed` before every `vis` syscall. -/
def runFrom {α : Type} (t : EcallITree α) (allowed : List EcallCap) (env : EcallEnv) :
    Nat → t.State → List EcallEvent → RunResult α
  | 0, _, acc => .ongoing acc
  | n + 1, s, acc =>
    match t.unfold s with
    | .ret a => .halted a acc
    | .tau s' => runFrom t allowed env n s' acc
    | .vis ev k =>
      if capAllowedBool allowed ev then
        runFrom t allowed env n (k (env ev)) (acc ++ [ev])
      else
        .capViolation ev acc

/-- Execute up to `fuel` steps of an `EcallITree` from its initial state. -/
def runITree {α : Type} (fuel : Nat) (allowed : List EcallCap) (env : EcallEnv)
    (t : EcallITree α) : RunResult α :=
  runFrom t allowed env fuel t.init []

/-! ## Productive Silent-Step (`tau`) Bounds & Coinductive Capability Invariants -/

/-- State `s` reaches a visible syscall (`vis`) or return (`ret`) in at most `k` silent `tau` steps. -/
inductive ReachesObsWithin {α : Type} (t : EcallITree α) : Nat → t.State → Prop where
  | ret (k : Nat) (s : t.State) (a : α) (h : t.unfold s = .ret a) :
      ReachesObsWithin t k s
  | vis (k : Nat) (s : t.State) (ev : EcallEvent) (cont : EcallResponse ev → t.State)
      (h : t.unfold s = .vis ev cont) :
      ReachesObsWithin t k s
  | tau (k : Nat) (s s' : t.State) (h : t.unfold s = .tau s')
      (hnext : ReachesObsWithin t k s') :
      ReachesObsWithin t (k + 1) s

/-- Coinductive invariant closure: `Inv` holds on `t.init` and is preserved by every `tau`
    and every `vis` continuation. -/
def CoindInv {α : Type} (t : EcallITree α) (Inv : t.State → Prop) : Prop :=
  Inv t.init ∧
  ∀ s, Inv s →
    match t.unfold s with
    | .ret _ => True
    | .tau s' => Inv s'
    | .vis _ k => ∀ r, Inv (k r)

/-- An `EcallITree` has a productive step bound `maxTau` if every reachable state (under some
    coinductive invariant `Inv`) reaches a `ret` or visible `vis` event within `maxTau` `tau` steps. -/
def ProductiveBound {α : Type} (t : EcallITree α) (maxTau : Nat) : Prop :=
  ∃ Inv : t.State → Prop,
    CoindInv t Inv ∧
    ∀ s, Inv s → ReachesObsWithin t maxTau s

/-- Coinductive capability-allowlist safety specification for an unbounded `EcallITree`:
    every reachable `vis` syscall requests only capabilities in `allowed`. -/
def AllowlistSafe {α : Type} (allowed : List EcallCap) (t : EcallITree α) : Prop :=
  ∃ Inv : t.State → Prop,
    Inv t.init ∧
    ∀ s, Inv s →
      match t.unfold s with
      | .ret _ => True
      | .tau s' => Inv s'
      | .vis ev k => CapAllowed allowed ev ∧ ∀ r, Inv (k r)

/-! ## Core Theorems: Capability-Allowlist Soundness & Productive Progress -/

private theorem runFrom_respects_caps {α : Type} (t : EcallITree α)
    (allowed : List EcallCap) (env : EcallEnv)
    (Inv : t.State → Prop)
    (hInv : ∀ s, Inv s →
      match t.unfold s with
      | .ret _ => True
      | .tau s' => Inv s'
      | .vis ev k => CapAllowed allowed ev ∧ ∀ r, Inv (k r)) :
    ∀ (fuel : Nat) (s : t.State) (acc : List EcallEvent),
      Inv s →
      (∀ e ∈ acc, CapAllowed allowed e) →
      (runFrom t allowed env fuel s acc).noViolation ∧
      (∀ e ∈ (runFrom t allowed env fuel s acc).trace, CapAllowed allowed e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s acc _ hacc
    exact ⟨trivial, hacc⟩
  | succ n ih =>
    intro s acc hs hacc
    unfold runFrom
    have hstep := hInv s hs
    cases hu : t.unfold s with
    | ret a =>
      exact ⟨trivial, hacc⟩
    | tau s' =>
      rw [hu] at hstep
      exact ih s' acc hstep hacc
    | vis ev k =>
      rw [hu] at hstep
      have hcap : CapAllowed allowed ev := hstep.1
      have hbool : capAllowedBool allowed ev = true := (capAllowedBool_eq_true_iff allowed ev).mpr hcap
      simp only [hbool, ↓reduceIte]
      apply ih (k (env ev)) (acc ++ [ev]) (hstep.2 (env ev))
      intro e he
      rw [List.mem_append] at he
      cases he with
      | inl hm => exact hacc e hm
      | inr hsing =>
        simp only [List.mem_singleton] at hsing
        rw [hsing]
        exact hcap

/-- Capability-Allowlist Soundness Theorem (`itree_respects_caps`):
    For ANY unbounded `EcallITree` satisfying `AllowlistSafe allowed t`, ANY finite observation
    horizon `fuel`, and ANY environment response oracle `env`:
    1. Execution NEVER suffers a capability violation (`noViolation`), AND
    2. Every emitted syscall event in the trace requires only capabilities in `allowed`. -/
theorem itree_respects_caps {α : Type} {allowed : List EcallCap} {t : EcallITree α}
    (hsafe : AllowlistSafe allowed t) (fuel : Nat) (env : EcallEnv) :
    (runITree fuel allowed env t).noViolation ∧
    ∀ ev ∈ (runITree fuel allowed env t).trace, CapAllowed allowed ev := by
  obtain ⟨Inv, hinit, hstep⟩ := hsafe
  exact runFrom_respects_caps t allowed env Inv hstep fuel t.init [] hinit (by intro e he; cases he)

/-- Runtime Monitor Soundness (even for untrusted trees): EVERY event recorded in the
    trace of `runITree` is guaranteed to lie inside `allowed`, because any disallowed
    syscall immediately traps before being emitted. -/
theorem runITree_monitor_trace_sound {α : Type} (t : EcallITree α)
    (allowed : List EcallCap) (env : EcallEnv) (fuel : Nat) :
    ∀ ev ∈ (runITree fuel allowed env t).trace, CapAllowed allowed ev := by
  suffices h : ∀ (n : Nat) (s : t.State) (acc : List EcallEvent),
      (∀ e ∈ acc, CapAllowed allowed e) →
      ∀ ev ∈ (runFrom t allowed env n s acc).trace, CapAllowed allowed ev by
    exact h fuel t.init [] (by intro e he; cases he)
  intro n
  induction n with
  | zero =>
    intro s acc hacc; exact hacc
  | succ m ih =>
    intro s acc hacc
    unfold runFrom
    cases hu : t.unfold s with
    | ret a => exact hacc
    | tau s' => exact ih s' acc hacc
    | vis ev k =>
      cases hb : capAllowedBool allowed ev with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hacc
      | true =>
        simp only [hb, ↓reduceIte]
        apply ih (k (env ev)) (acc ++ [ev])
        intro e he
        rw [List.mem_append] at he
        cases he with
        | inl hm => exact hacc e hm
        | inr hsing =>
          simp only [List.mem_singleton] at hsing
          rw [hsing]
          exact (capAllowedBool_eq_true_iff allowed ev).mp hb

/-- Productive Progress Theorem: from any state satisfying `ReachesObsWithin t k s`,
    running `k + 1` steps cannot silently livelock on `tau`: if execution is still
    `ongoing`, it strictly emitted at least one visible syscall (`acc.length < tr.length`). -/
theorem productive_progress {α : Type} (t : EcallITree α)
    (allowed : List EcallCap) (env : EcallEnv) :
    ∀ (k : Nat) (s : t.State) (acc : List EcallEvent),
      ReachesObsWithin t k s →
      match runFrom t allowed env (k + 1) s acc with
      | .halted _ tr       => acc.length ≤ tr.length
      | .capViolation _ tr => acc.length ≤ tr.length
      | .ongoing tr        => acc.length < tr.length := by
  have hmono : ∀ (m : Nat) (s : t.State) (acc : List EcallEvent),
      acc.length ≤ (runFrom t allowed env m s acc).trace.length := by
    intro m
    induction m with
    | zero => intro s acc; exact Nat.le_refl _
    | succ r ihr =>
      intro s acc
      unfold runFrom
      cases hu : t.unfold s with
      | ret a => simp [RunResult.trace]
      | tau s' => exact ihr s' acc
      | vis ev k =>
        dsimp only
        cases hb : capAllowedBool allowed ev with
        | false => simp [RunResult.trace]
        | true =>
          simp only [↓reduceIte]
          have h1 := ihr (k (env ev)) (acc ++ [ev])
          simp only [List.length_append, List.length_singleton] at h1
          omega
  intro k s acc hreach
  induction hreach generalizing acc with
  | ret k s a hu =>
    unfold runFrom; rw [hu]; exact Nat.le_refl _
  | vis k s ev cont hu =>
    unfold runFrom; rw [hu]; dsimp only
    cases hb : capAllowedBool allowed ev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_refl _
    | true =>
      simp only [↓reduceIte]
      have hlen := hmono k (cont (env ev)) (acc ++ [ev])
      simp only [List.length_append, List.length_singleton] at hlen
      cases hr : runFrom t allowed env k (cont (env ev)) (acc ++ [ev]) with
      | halted v tr => rw [hr] at hlen; simp [RunResult.trace] at hlen; omega
      | ongoing tr => rw [hr] at hlen; simp [RunResult.trace] at hlen; omega
      | capViolation e tr => rw [hr] at hlen; simp [RunResult.trace] at hlen; omega
  | tau k s s' hu hnext ih =>
    unfold runFrom; rw [hu]
    exact ih acc

/-! ## Streaming Kernel ITree Constructors -/

/-- Emit a finite list of `EcallEvent`s sequentially, then return `retVal` (0 `tau` steps!). -/
def ofEventList {α : Type} (events : List EcallEvent) (retVal : α) : EcallITree α where
  State  := List EcallEvent
  init   := events
  unfold := fun
    | [] => .ret retVal
    | ev :: rest => .vis ev (fun _ => rest)

/-- Unbounded streaming OS daemon: emits an initial boot event list, then loops forever
    issuing `EcallEvent.yield` (strictly 0-`tau` productive!). -/
def bootThenYieldStream (bootEvents : List EcallEvent) : EcallITree Empty where
  State  := List EcallEvent
  init   := bootEvents
  unfold := fun
    | [] => .vis .yield (fun _ => [])
    | ev :: rest => .vis ev (fun _ => rest)

theorem ofEventList_allowlistSafe {α : Type} (allowed : List EcallCap)
    (events : List EcallEvent) (retVal : α)
    (hall : ∀ ev ∈ events, CapAllowed allowed ev) :
    AllowlistSafe allowed (ofEventList events retVal) := by
  refine ⟨fun (st : List EcallEvent) => ∀ ev ∈ st, CapAllowed allowed ev, hall, ?_⟩
  intro (st : List EcallEvent) hst
  cases st with
  | nil => exact trivial
  | cons ev rest =>
    refine ⟨hst ev (by simp), fun _ => ?_⟩
    intro e he
    exact hst e (by simp [he])

theorem ofEventList_productive {α : Type} (events : List EcallEvent) (retVal : α) :
    ProductiveBound (ofEventList events retVal) 0 := by
  refine ⟨fun (_ : List EcallEvent) => True, ⟨trivial, ?_⟩, ?_⟩
  · intro (st : List EcallEvent) _
    cases st <;> simp [ofEventList]
  · intro (st : List EcallEvent) _
    cases st with
    | nil => exact @ReachesObsWithin.ret _ (ofEventList events retVal) 0 [] retVal rfl
    | cons ev rest => exact @ReachesObsWithin.vis _ (ofEventList events retVal) 0 (ev :: rest) ev (fun _ => rest) rfl

theorem bootThenYieldStream_allowlistSafe (allowed : List EcallCap)
    (bootEvents : List EcallEvent)
    (hyield : EcallCap.yield ∈ allowed)
    (hall : ∀ ev ∈ bootEvents, CapAllowed allowed ev) :
    AllowlistSafe allowed (bootThenYieldStream bootEvents) := by
  refine ⟨fun (st : List EcallEvent) => ∀ ev ∈ st, CapAllowed allowed ev, hall, ?_⟩
  intro (st : List EcallEvent) hst
  cases st with
  | nil =>
    refine ⟨hyield, fun _ => ?_⟩
    intro e he; cases he
  | cons ev rest =>
    refine ⟨hst ev (by simp), fun _ => ?_⟩
    intro e he
    exact hst e (by simp [he])

theorem bootThenYieldStream_productive (bootEvents : List EcallEvent) :
    ProductiveBound (bootThenYieldStream bootEvents) 0 := by
  refine ⟨fun (_ : List EcallEvent) => True, ⟨trivial, ?_⟩, ?_⟩
  · intro (st : List EcallEvent) _
    cases st <;> simp [bootThenYieldStream]
  · intro (st : List EcallEvent) _
    cases st with
    | nil => exact @ReachesObsWithin.vis _ (bootThenYieldStream bootEvents) 0 [] .yield (fun _ => []) rfl
    | cons ev rest => exact @ReachesObsWithin.vis _ (bootThenYieldStream bootEvents) 0 (ev :: rest) ev (fun _ => rest) rfl

end Wrela.Devices.ITree
