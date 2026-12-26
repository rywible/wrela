/-
  WrelaTargets.Devices.ITree: Audited coinductive / step-indexed Streaming Capability `ECALL`
  Interaction Tree (`EcallITree`) parameterized by a stateful world transition
  `StatefulEcallEnv World := World → (ev : EcallEvent) → EcallResponse ev × World`,
  modeling capability-mediated syscalls (`emit_uart`, `blk_read`, `blk_write`, `yield`)
  with productive silent-step (`tau`) bounds, capability-allowlist soundness
  (`itree_respects_caps`), and stateful `blk_write` -> `blk_read` read-your-writes
  consistency (`blk_write_read_consistent`).
-/

import WrelaTargets.Isa.Rv64Priv

namespace WrelaTargets.Devices.ITree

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

theorem capAllowedBool_eq_false_iff (allowed : List EcallCap) (ev : EcallEvent) :
    capAllowedBool allowed ev = false ↔ ¬ CapAllowed allowed ev := by
  constructor
  · intro hf hallow
    have ht := (capAllowedBool_eq_true_iff allowed ev).mpr hallow
    rw [hf] at ht
    cases ht
  · intro hn
    cases hb : capAllowedBool allowed ev with
    | false => rfl
    | true => exact absurd ((capAllowedBool_eq_true_iff allowed ev).mp hb) hn

/-! ## Coinductive / Step-Indexed `EcallITree` Over Stateful World Transitions -/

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

/-- Step-indexed execution outcome after running up to `fuel` unfolding steps over `World`. -/
inductive RunResult (World : Type) (α : Type) where
  | halted       (val : α) (world : World) (trace : List EcallEvent)
  | ongoing      (world : World) (trace : List EcallEvent)
  | capViolation (ev : EcallEvent) (world : World) (trace : List EcallEvent)

/-- Extract the syscall event trace recorded by a `RunResult`. -/
def RunResult.trace {World α : Type} : RunResult World α → List EcallEvent
  | .halted _ _ tr       => tr
  | .ongoing _ tr        => tr
  | .capViolation _ _ tr => tr

/-- Extract the final `World` state recorded by a `RunResult`. -/
def RunResult.world {World α : Type} : RunResult World α → World
  | .halted _ w _        => w
  | .ongoing w _         => w
  | .capViolation _ w _  => w

/-- True iff execution did not trigger any capability violation. -/
def RunResult.noViolation {World α : Type} : RunResult World α → Prop
  | .halted _ _ _        => True
  | .ongoing _ _         => True
  | .capViolation _ _ _  => False

/-- Stateful world-transition environment supplying syscall responses and updated world state. -/
abbrev StatefulEcallEnv (World : Type) :=
  World → (ev : EcallEvent) → EcallResponse ev × World

/-- Stateless response oracle (retained as a special case over `World = Unit`). -/
abbrev EcallEnv := (ev : EcallEvent) → EcallResponse ev

/-- Lift a stateless `EcallEnv` to a `StatefulEcallEnv Unit`. -/
def liftStatelessEnv (env : EcallEnv) : StatefulEcallEnv Unit :=
  fun w ev => (env ev, w)

/-- Step-indexed stateful interpreter for an `EcallITree` from an arbitrary internal state `s`
    and world state `w`, enforcing the capability allowlist `allowed` before every `vis`
    syscall and threading the updated world `w'` into the continuation. -/
def runFrom {World α : Type} (t : EcallITree α) (allowed : List EcallCap)
    (env : StatefulEcallEnv World) :
    Nat → t.State → World → List EcallEvent → RunResult World α
  | 0, _, w, acc => .ongoing w acc
  | n + 1, s, w, acc =>
    match t.unfold s with
    | .ret a => .halted a w acc
    | .tau s' => runFrom t allowed env n s' w acc
    | .vis ev k =>
      if capAllowedBool allowed ev then
        let (resp, w') := env w ev
        runFrom t allowed env n (k resp) w' (acc ++ [ev])
      else
        .capViolation ev w acc

/-- Execute up to `fuel` steps of an `EcallITree` from its initial state and initial world `w0`. -/
def runITree {World α : Type} (fuel : Nat) (allowed : List EcallCap)
    (env : StatefulEcallEnv World) (w0 : World) (t : EcallITree α) : RunResult World α :=
  runFrom t allowed env fuel t.init w0 []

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

/-! ## Core Theorems: Stateful Capability-Allowlist Soundness & Productive Progress -/

private theorem runFrom_respects_caps {World α : Type} (t : EcallITree α)
    (allowed : List EcallCap) (env : StatefulEcallEnv World)
    (Inv : t.State → Prop)
    (hInv : ∀ s, Inv s →
      match t.unfold s with
      | .ret _ => True
      | .tau s' => Inv s'
      | .vis ev k => CapAllowed allowed ev ∧ ∀ r, Inv (k r)) :
    ∀ (fuel : Nat) (s : t.State) (w : World) (acc : List EcallEvent),
      Inv s →
      (∀ e ∈ acc, CapAllowed allowed e) →
      (runFrom t allowed env fuel s w acc).noViolation ∧
      (∀ e ∈ (runFrom t allowed env fuel s w acc).trace, CapAllowed allowed e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s w acc _ hacc
    exact ⟨trivial, hacc⟩
  | succ n ih =>
    intro s w acc hs hacc
    unfold runFrom
    have hstep := hInv s hs
    cases hu : t.unfold s with
    | ret a =>
      exact ⟨trivial, hacc⟩
    | tau s' =>
      rw [hu] at hstep
      exact ih s' w acc hstep hacc
    | vis ev k =>
      rw [hu] at hstep
      have hcap : CapAllowed allowed ev := hstep.1
      have hbool : capAllowedBool allowed ev = true := (capAllowedBool_eq_true_iff allowed ev).mpr hcap
      simp only [hbool, ↓reduceIte]
      apply ih (k (env w ev).1) (env w ev).2 (acc ++ [ev]) (hstep.2 (env w ev).1)
      intro e he
      rw [List.mem_append] at he
      cases he with
      | inl hm => exact hacc e hm
      | inr hsing =>
        simp only [List.mem_singleton] at hsing
        rw [hsing]
        exact hcap

/-- Stateful Capability-Allowlist Soundness Theorem (`itree_respects_caps`):
    For ANY `EcallITree` satisfying `AllowlistSafe allowed t`, ANY finite observation
    horizon `fuel`, ANY stateful world transition `env`, and ANY initial world `w0`:
    1. Execution NEVER suffers a capability violation (`noViolation`), AND
    2. Every emitted syscall event in the trace requires only capabilities in `allowed`. -/
theorem itree_respects_caps {World α : Type} {allowed : List EcallCap} {t : EcallITree α}
    (hsafe : AllowlistSafe allowed t) (fuel : Nat) (env : StatefulEcallEnv World) (w0 : World) :
    (runITree fuel allowed env w0 t).noViolation ∧
    ∀ ev ∈ (runITree fuel allowed env w0 t).trace, CapAllowed allowed ev := by
  obtain ⟨Inv, hinit, hstep⟩ := hsafe
  exact runFrom_respects_caps t allowed env Inv hstep fuel t.init w0 [] hinit (by intro e he; cases he)

/-- Runtime Monitor Soundness (even for untrusted trees): EVERY event recorded in the
    trace of `runITree` is guaranteed to lie inside `allowed`, because any disallowed
    syscall immediately traps before being executed against the world. -/
theorem runITree_monitor_trace_sound {World α : Type} (t : EcallITree α)
    (allowed : List EcallCap) (env : StatefulEcallEnv World) (w0 : World) (fuel : Nat) :
    ∀ ev ∈ (runITree fuel allowed env w0 t).trace, CapAllowed allowed ev := by
  suffices h : ∀ (n : Nat) (s : t.State) (w : World) (acc : List EcallEvent),
      (∀ e ∈ acc, CapAllowed allowed e) →
      ∀ ev ∈ (runFrom t allowed env n s w acc).trace, CapAllowed allowed ev by
    exact h fuel t.init w0 [] (by intro e he; cases he)
  intro n
  induction n with
  | zero =>
    intro s w acc hacc; exact hacc
  | succ m ih =>
    intro s w acc hacc
    unfold runFrom
    cases hu : t.unfold s with
    | ret a => exact hacc
    | tau s' => exact ih s' w acc hacc
    | vis ev k =>
      cases hb : capAllowedBool allowed ev with
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hacc
      | true =>
        simp only [hb, ↓reduceIte]
        apply ih (k (env w ev).1) (env w ev).2 (acc ++ [ev])
        intro e he
        rw [List.mem_append] at he
        cases he with
        | inl hm => exact hacc e hm
        | inr hsing =>
          simp only [List.mem_singleton] at hsing
          rw [hsing]
          exact (capAllowedBool_eq_true_iff allowed ev).mp hb

/-- Productive Progress Theorem: from any state satisfying `ReachesObsWithin t k s`,
    running `k + 1` steps over any stateful world cannot silently livelock on `tau`:
    if execution is still `ongoing`, it strictly emitted at least one visible syscall. -/
theorem productive_progress {World α : Type} (t : EcallITree α)
    (allowed : List EcallCap) (env : StatefulEcallEnv World) :
    ∀ (k : Nat) (s : t.State) (w : World) (acc : List EcallEvent),
      ReachesObsWithin t k s →
      match runFrom t allowed env (k + 1) s w acc with
      | .halted _ _ tr       => acc.length ≤ tr.length
      | .capViolation _ _ tr => acc.length ≤ tr.length
      | .ongoing _ tr        => acc.length < tr.length := by
  have hmono : ∀ (m : Nat) (s : t.State) (w : World) (acc : List EcallEvent),
      acc.length ≤ (runFrom t allowed env m s w acc).trace.length := by
    intro m
    induction m with
    | zero => intro s w acc; exact Nat.le_refl _
    | succ r ihr =>
      intro s w acc
      unfold runFrom
      cases hu : t.unfold s with
      | ret a => simp [RunResult.trace]
      | tau s' => exact ihr s' w acc
      | vis ev k =>
        dsimp only
        cases hb : capAllowedBool allowed ev with
        | false => simp [RunResult.trace]
        | true =>
          simp only [↓reduceIte]
          have h1 := ihr (k (env w ev).1) (env w ev).2 (acc ++ [ev])
          simp only [List.length_append, List.length_singleton] at h1
          omega
  intro k s w acc hreach
  induction hreach generalizing w acc with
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
      have hlen := hmono k (cont (env w ev).1) (env w ev).2 (acc ++ [ev])
      simp only [List.length_append, List.length_singleton] at hlen
      cases hr : runFrom t allowed env k (cont (env w ev).1) (env w ev).2 (acc ++ [ev]) with
      | halted v w' tr => rw [hr] at hlen; simp [RunResult.trace] at hlen; omega
      | ongoing w' tr => rw [hr] at hlen; simp [RunResult.trace] at hlen; omega
      | capViolation e w' tr => rw [hr] at hlen; simp [RunResult.trace] at hlen; omega
  | tau k s s' hu hnext ih =>
    unfold runFrom; rw [hu]
    exact ih w acc

/-! ## Concrete Stateful OS World & Block Read-Your-Writes Consistency -/

/-- Stateful bare-metal OS syscall world tracking UART TX output, 512B block storage,
    and scheduler yield count. -/
structure OsWorld where
  uartLog : List (BitVec 8) := []
  disk    : Nat → SectorBytes
  yields  : Nat := 0

/-- Stateful OS syscall handler implementing `emit_uart`, `blk_read`, `blk_write`, and `yield`. -/
def osWorldEnv : StatefulEcallEnv OsWorld
  | w, .emit_uart b => ((), { w with uartLog := w.uartLog ++ [b] })
  | w, .blk_read sec => (w.disk sec, w)
  | w, .blk_write sec data =>
    (true, { w with disk := fun s => if s = sec then data else w.disk s })
  | w, .yield => ((), { w with yields := w.yields + 1 })

/-- State machine for a finite capability-monitored `blk_write` -> `blk_read` program. -/
inductive WriteReadState where
  | doWrite
  | doRead (writeOk : Bool)
  | done   (writeOk : Bool) (readData : SectorBytes)

/-- Finite `EcallITree` that writes `data` to `sector`, then reads `sector` back and
    returns `(writeOk, readBack)`. -/
def writeThenReadITree (sector : Nat) (data : SectorBytes) : EcallITree (Bool × SectorBytes) where
  State  := WriteReadState
  init   := .doWrite
  unfold := fun
    | .doWrite        => .vis (.blk_write sector data) (fun ok => .doRead ok)
    | .doRead ok      => .vis (.blk_read sector)       (fun rd => .done ok rd)
    | .done ok rd     => .ret (ok, rd)

theorem writeThenReadITree_allowlistSafe (allowed : List EcallCap)
    (sector : Nat) (data : SectorBytes)
    (hW : EcallCap.blkWrite ∈ allowed) (hR : EcallCap.blkRead ∈ allowed) :
    AllowlistSafe allowed (writeThenReadITree sector data) := by
  refine ⟨fun _ => True, trivial, ?_⟩
  intro st _
  cases st with
  | doWrite => exact ⟨hW, fun _ => trivial⟩
  | doRead _ => exact ⟨hR, fun _ => trivial⟩
  | done _ _ => exact trivial

theorem writeThenReadITree_productive (sector : Nat) (data : SectorBytes) :
    ProductiveBound (writeThenReadITree sector data) 0 := by
  refine ⟨fun _ => True, ⟨trivial, ?_⟩, ?_⟩
  · intro st _
    cases st <;> simp [writeThenReadITree]
  · intro st _
    cases st with
    | doWrite =>
      exact @ReachesObsWithin.vis _ (writeThenReadITree sector data) 0 .doWrite
        (.blk_write sector data) (fun ok => .doRead ok) rfl
    | doRead ok =>
      exact @ReachesObsWithin.vis _ (writeThenReadITree sector data) 0 (.doRead ok)
        (.blk_read sector) (fun rd => .done ok rd) rfl
    | done ok rd =>
      exact @ReachesObsWithin.ret _ (writeThenReadITree sector data) 0 (.done ok rd)
        (ok, rd) rfl

/-- Stateful Block Read-Your-Writes Consistency Theorem (`blk_write_read_consistent`):
    Under any capability allowlist permitting `.blkWrite` and `.blkRead`, running
    `writeThenReadITree sector data` against `osWorldEnv` with `fuel ≥ 3`:
    1. Halts cleanly returning `(true, data)` (exact read-your-writes consistency!),
    2. Updates `wFinal.disk sector = data` while preserving every other sector and `uartLog`,
    3. Suffers ZERO capability violations, and emits only allowed syscalls. -/
theorem blk_write_read_consistent
    (w0 : OsWorld) (sector : Nat) (data : SectorBytes)
    (allowed : List EcallCap)
    (hW : EcallCap.blkWrite ∈ allowed)
    (hR : EcallCap.blkRead ∈ allowed)
    (fuel : Nat) (hfuel : 3 ≤ fuel) :
    ∃ wFinal,
      runITree fuel allowed osWorldEnv w0 (writeThenReadITree sector data) =
        .halted (true, data) wFinal [.blk_write sector data, .blk_read sector] ∧
      wFinal.disk sector = data ∧
      (∀ other, other ≠ sector → wFinal.disk other = w0.disk other) ∧
      wFinal.uartLog = w0.uartLog ∧
      (runITree fuel allowed osWorldEnv w0 (writeThenReadITree sector data)).noViolation ∧
      ∀ ev ∈ (runITree fuel allowed osWorldEnv w0 (writeThenReadITree sector data)).trace,
        CapAllowed allowed ev := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  have hcapW : capAllowedBool allowed (.blk_write sector data) = true :=
    (capAllowedBool_eq_true_iff allowed _).mpr hW
  have hcapR : capAllowedBool allowed (.blk_read sector) = true :=
    (capAllowedBool_eq_true_iff allowed _).mpr hR
  let w1 : OsWorld := { w0 with disk := fun s => if s = sector then data else w0.disk s }
  have hrun :
      runITree (k + 3) allowed osWorldEnv w0 (writeThenReadITree sector data) =
        .halted (true, data) w1 [.blk_write sector data, .blk_read sector] := by
    unfold runITree
    simp only [runFrom, writeThenReadITree, hcapW, hcapR, osWorldEnv, ↓reduceIte,
               List.nil_append, List.cons_append]
    rfl
  have hsafe := writeThenReadITree_allowlistSafe allowed sector data hW hR
  have ⟨hnoViol, htr⟩ := itree_respects_caps hsafe (k + 3) osWorldEnv w0
  refine ⟨w1, hrun, ?_, ?_, rfl, hnoViol, htr⟩
  · simp [w1]
  · intro other hne; simp [w1, hne]

/-- Negative Capability Enforcement: without `.blkWrite ∈ allowed`, `writeThenReadITree`
    immediately traps with `.capViolation` BEFORE modifying `w0.disk`. -/
theorem blk_write_denied_without_cap
    (w0 : OsWorld) (sector : Nat) (data : SectorBytes)
    (allowed : List EcallCap) (hnoW : EcallCap.blkWrite ∉ allowed)
    (fuel : Nat) (hfuel : 1 ≤ fuel) :
    runITree fuel allowed osWorldEnv w0 (writeThenReadITree sector data) =
      .capViolation (.blk_write sector data) w0 [] := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have hfalse : capAllowedBool allowed (.blk_write sector data) = false :=
    (capAllowedBool_eq_false_iff allowed _).mpr hnoW
  unfold runITree
  simp only [runFrom, writeThenReadITree, hfalse, Bool.false_eq_true, ↓reduceIte]

/-! ## Streaming Kernel ITree Constructors -/

/-- Emit a finite list of `EcallEvent`s sequentially, then return `retVal` (0 `tau` steps). -/
def ofEventList {α : Type} (events : List EcallEvent) (retVal : α) : EcallITree α where
  State  := List EcallEvent
  init   := events
  unfold := fun
    | [] => .ret retVal
    | ev :: rest => .vis ev (fun _ => rest)

/-- Unbounded streaming OS daemon: emits an initial boot event list, then loops forever
    issuing `EcallEvent.yield` (strictly 0-`tau` productive). -/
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

/-! ## Unified `PrivSystemState` Bridge (Connecting `EcallITree` to Real RV64Priv + UART16550 + VirtIO-Blk) -/

open WrelaCore.Isa.Rv64
open WrelaTargets.Isa.Rv64Priv
open WrelaTargets.Devices.Uart16550
open WrelaTargets.Devices.VirtioBlk

/-- Exact byte-level round-trip between `SectorBytes` (`Fin 512 → BitVec 8`) and
    64 little-endian 64-bit disk dwords in `VirtioMmioDevice`. -/
theorem dwordsToSectorData_sectorDataToDwords (data : SectorBytes) :
    dwordsToSectorData (sectorDataToDwords data) = data := by
  funext i
  unfold dwordsToSectorData sectorDataToDwords
  have hilt : i.val < 512 := i.isLt
  have hdw : i.val / 8 < 64 := by omega
  have hdw7 : (i.val / 8) * 8 + 7 < 512 := by omega
  have hgetD : ∀ {α : Type} (xs : List α) (n : Nat) (d : α) (h : n < xs.length),
      xs.getD n d = xs[n] := by
    intro α xs n d h
    simp [List.getD, List.getElem?_eq_getElem h]
  let f : Nat → Word := fun dw =>
    let b (k : Nat) (hk : dw * 8 + k < 512) : Nat := (data ⟨dw * 8 + k, hk⟩).toNat
    if h : dw * 8 + 7 < 512 then
      BitVec.ofNat 64
        (b 0 (by omega) + b 1 (by omega) * 2 ^ 8 + b 2 (by omega) * 2 ^ 16 +
         b 3 (by omega) * 2 ^ 24 + b 4 (by omega) * 2 ^ 32 +
         b 5 (by omega) * 2 ^ 40 + b 6 (by omega) * 2 ^ 48 +
         b 7 (by omega) * 2 ^ 56)
    else 0#64
  change (((List.range 64).map f).getD (i.val / 8) 0#64).extractLsb' ((i.val % 8) * 8) 8 = data i
  have hlen : ((List.range 64).map f).length = 64 := by simp
  rw [hgetD _ _ _ (by rw [hlen]; exact hdw), List.getElem_map, List.getElem_range]
  dsimp only [f]
  simp only [hdw7, ↓reduceDIte]
  have hb0 := (data ⟨(i.val / 8) * 8 + 0, by omega⟩).isLt
  have hb1 := (data ⟨(i.val / 8) * 8 + 1, by omega⟩).isLt
  have hb2 := (data ⟨(i.val / 8) * 8 + 2, by omega⟩).isLt
  have hb3 := (data ⟨(i.val / 8) * 8 + 3, by omega⟩).isLt
  have hb4 := (data ⟨(i.val / 8) * 8 + 4, by omega⟩).isLt
  have hb5 := (data ⟨(i.val / 8) * 8 + 5, by omega⟩).isLt
  have hb6 := (data ⟨(i.val / 8) * 8 + 6, by omega⟩).isLt
  have hb7 := (data ⟨(i.val / 8) * 8 + 7, by omega⟩).isLt
  have hrem : i.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have hdecomp : (i.val / 8) * 8 + i.val % 8 = i.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.val 8
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hfit :
      (data ⟨(i.val / 8) * 8 + 0, by omega⟩).toNat +
      (data ⟨(i.val / 8) * 8 + 1, by omega⟩).toNat * 2 ^ 8 +
      (data ⟨(i.val / 8) * 8 + 2, by omega⟩).toNat * 2 ^ 16 +
      (data ⟨(i.val / 8) * 8 + 3, by omega⟩).toNat * 2 ^ 24 +
      (data ⟨(i.val / 8) * 8 + 4, by omega⟩).toNat * 2 ^ 32 +
      (data ⟨(i.val / 8) * 8 + 5, by omega⟩).toNat * 2 ^ 40 +
      (data ⟨(i.val / 8) * 8 + 6, by omega⟩).toNat * 2 ^ 48 +
      (data ⟨(i.val / 8) * 8 + 7, by omega⟩).toNat * 2 ^ 56 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hfit]
  match hr : i.val % 8 with
  | 0 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 0, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 0; omega))
    rw [hd]; omega
  | 1 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 1, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 1; omega))
    rw [hd]; omega
  | 2 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 2, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 2; omega))
    rw [hd]; omega
  | 3 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 3, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 3; omega))
    rw [hd]; omega
  | 4 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 4, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 4; omega))
    rw [hd]; omega
  | 5 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 5, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 5; omega))
    rw [hd]; omega
  | 6 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 6, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 6; omega))
    rw [hd]; omega
  | 7 =>
    have hd : (data i).toNat = (data ⟨(i.val / 8) * 8 + 7, by omega⟩).toNat :=
      congrArg (fun idx => (data idx).toNat) (Fin.ext (by change i.val = (i.val / 8) * 8 + 7; omega))
    rw [hd]; omega
  | _ + 8 => omega

/-- Real `PrivSystemState`-backed `StatefulEcallEnv`: dispatches `EcallEvent`s directly
    onto the unified RV64Priv QEMU `virt` hardware state (`Uart16550State` at `UART0_BASE`
    and `VirtioMmioDevice.diskSectors`), unifying `ITree` with the real privileged machine! -/
def privSystemEcallEnv : StatefulEcallEnv PrivSystemState
  | s, .emit_uart b =>
    ((), { s with uart := uartMmioWrite s.uart UART0_BASE b })
  | s, .blk_read sec =>
    (dwordsToSectorData (s.virtio.readDiskDwords sec), s)
  | s, .blk_write sec data =>
    (true, { s with virtio := s.virtio.writeDiskDwords sec (sectorDataToDwords data) })
  | s, .yield =>
    ((), { s with trapCount := s.trapCount + 1 })

private theorem find?_filter_ne {α : Type} (l : List (Nat × α)) (sec other : Nat)
    (hne : other ≠ sec) :
    (l.filter (fun p => p.1 != sec)).find? (fun p => p.1 == other) =
    l.find? (fun p => p.1 == other) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    by_cases h1 : hd.1 = sec
    · have hneq : (hd.1 == other) = false := by
        rw [h1]; exact beq_false_of_ne (Ne.symm hne)
      have hfilt : (hd.1 != sec) = false := by simp [h1]
      simp only [List.filter_cons, hfilt, List.find?_cons, hneq]
      exact ih
    · have hfilt : (hd.1 != sec) = true := by simp [h1]
      simp only [List.filter_cons, hfilt]
      cases hc : hd.1 == other with
      | true => simp [hc]
      | false => simp [hc, ih]

/-- **Unified `PrivSystemState` Block Read-Your-Writes Theorem (`privSystem_blk_write_read_consistent`):**
    Executing `writeThenReadITree sector data` against `privSystemEcallEnv` on ANY real
    `PrivSystemState` `s0` halts returning `(true, data)` backed directly by `sFinal.virtio`,
    preserves every other VirtIO sector and `s0.uart`, and respects capability allowlists! -/
theorem privSystem_blk_write_read_consistent
    (s0 : PrivSystemState) (sector : Nat) (data : SectorBytes)
    (allowed : List EcallCap)
    (hW : EcallCap.blkWrite ∈ allowed)
    (hR : EcallCap.blkRead ∈ allowed)
    (fuel : Nat) (hfuel : 3 ≤ fuel) :
    ∃ sFinal : PrivSystemState,
      runITree fuel allowed privSystemEcallEnv s0 (writeThenReadITree sector data) =
        .halted (true, data) sFinal [.blk_write sector data, .blk_read sector] ∧
      dwordsToSectorData (sFinal.virtio.readDiskDwords sector) = data ∧
      (∀ other, other ≠ sector → sFinal.virtio.readDiskDwords other = s0.virtio.readDiskDwords other) ∧
      sFinal.uart = s0.uart ∧
      (runITree fuel allowed privSystemEcallEnv s0 (writeThenReadITree sector data)).noViolation := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  have hcapW : capAllowedBool allowed (.blk_write sector data) = true :=
    (capAllowedBool_eq_true_iff allowed _).mpr hW
  have hcapR : capAllowedBool allowed (.blk_read sector) = true :=
    (capAllowedBool_eq_true_iff allowed _).mpr hR
  let s1 : PrivSystemState :=
    { s0 with virtio := s0.virtio.writeDiskDwords sector (sectorDataToDwords data) }
  have hread1 : s1.virtio.readDiskDwords sector = sectorDataToDwords data := by
    unfold s1 VirtioMmioDevice.readDiskDwords VirtioMmioDevice.writeDiskDwords
    simp
  have hread1_data : dwordsToSectorData (s1.virtio.readDiskDwords sector) = data := by
    rw [hread1]; exact dwordsToSectorData_sectorDataToDwords data
  have hrun :
      runITree (k + 3) allowed privSystemEcallEnv s0 (writeThenReadITree sector data) =
        .halted (true, data) s1 [.blk_write sector data, .blk_read sector] := by
    unfold runITree
    simp only [runFrom, writeThenReadITree, hcapW, hcapR, privSystemEcallEnv, ↓reduceIte,
               List.nil_append, List.cons_append]
    change RunResult.halted (true, dwordsToSectorData (s1.virtio.readDiskDwords sector)) s1
      [.blk_write sector data, .blk_read sector] = _
    rw [hread1_data]
    rfl
  have hsafe := writeThenReadITree_allowlistSafe allowed sector data hW hR
  have ⟨hnoViol, _⟩ := itree_respects_caps hsafe (k + 3) privSystemEcallEnv s0
  refine ⟨s1, hrun, hread1_data, ?_, rfl, hnoViol⟩
  intro other hne
  unfold s1 VirtioMmioDevice.readDiskDwords VirtioMmioDevice.writeDiskDwords
  dsimp only
  have hbeq : (sector == other) = false := beq_false_of_ne (Ne.symm hne)
  simp only [List.find?_cons, hbeq]
  rw [find?_filter_ne s0.virtio.diskSectors sector other hne]

/-- **Unified `PrivSystemState` UART16550 TX Theorem (`privSystem_uart_emit_updates_16550`):**
    Executing `.emit_uart b` through `privSystemEcallEnv` (with `DLAB = 0, txReady = true`)
    appends `b` directly to the real `Uart16550State.uartTxTrace` inside `PrivSystemState`! -/
theorem privSystem_uart_emit_updates_16550
    (s0 : PrivSystemState) (b : BitVec 8)
    (hdlab : s0.uart.dlab = false) (htx : s0.uart.txReady = true)
    (allowed : List EcallCap) (hU : EcallCap.uartTx ∈ allowed)
    (fuel : Nat) (hfuel : 2 ≤ fuel) :
    ∃ sFinal : PrivSystemState,
      runITree fuel allowed privSystemEcallEnv s0 (ofEventList [.emit_uart b] ()) =
        .halted () sFinal [.emit_uart b] ∧
      sFinal.uart.uartTxTrace = s0.uart.uartTxTrace ++ [b] ∧
      sFinal.virtio = s0.virtio := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
  have hcapU : capAllowedBool allowed (.emit_uart b) = true :=
    (capAllowedBool_eq_true_iff allowed _).mpr hU
  let s1 : PrivSystemState := { s0 with uart := uartMmioWrite s0.uart UART0_BASE b }
  have hrun :
      runITree (k + 2) allowed privSystemEcallEnv s0 (ofEventList [.emit_uart b] ()) =
        .halted () s1 [.emit_uart b] := by
    unfold runITree
    simp only [runFrom, ofEventList, hcapU, privSystemEcallEnv, ↓reduceIte, List.nil_append]
    rfl
  refine ⟨s1, hrun, ?_, rfl⟩
  unfold s1 uartMmioWrite
  have hoff : uartOffset UART0_BASE = 0 := rfl
  rw [hoff]
  simp [hdlab, htx]

/-- **Real U-Mode `ECALL` Trap-to-Syscall Dispatch Theorem (`privSystem_umode_ecall_traps`):**
    Executing `PrivInstr.ECALL` from U-mode (`s.priv = .U`) via `execPrivInstrSys` traps cleanly
    with `TRAP_ECALL_U` (`mcause = 8` in M-mode when undelegated, or `scause = 8` in S-mode
    when `medeleg[8] = 1`), preserving all device state ready for `privSystemEcallEnv` dispatch! -/
theorem privSystem_umode_ecall_traps (s : PrivSystemState) (hU : s.priv = .U) :
    let s' := execPrivInstrSys s (encodePriv .ECALL) .ECALL
    s' = takeSystemTrap s TRAP_ECALL_U 0#64 ∧
    (testBit64 s.csrs.medeleg 8 = false →
      s'.priv = .M ∧ s'.csrs.mcause = TRAP_ECALL_U.toWord ∧
      s'.csrs.mepc = s.pc ∧ s'.pc = trapVectorTarget s.csrs.mtvec TRAP_ECALL_U) ∧
    (testBit64 s.csrs.medeleg 8 = true →
      s'.priv = .S ∧ s'.csrs.scause = TRAP_ECALL_U.toWord ∧
      s'.csrs.sepc = s.pc ∧ s'.pc = trapVectorTarget s.csrs.stvec TRAP_ECALL_U) := by
  dsimp only
  have hstep : execPrivInstrSys s (encodePriv .ECALL) .ECALL = takeSystemTrap s TRAP_ECALL_U 0#64 := by
    unfold execPrivInstrSys; simp [hU]
  have hne : (PrivMode.U == PrivMode.M) = false := rfl
  refine ⟨hstep, ?_, ?_⟩
  · intro hnd
    rw [hstep]
    unfold takeSystemTrap sysIsDelegatedToS TRAP_ECALL_U
    simp [hU, hne, hnd]
  · intro hdel
    rw [hstep]
    unfold takeSystemTrap sysIsDelegatedToS TRAP_ECALL_U
    simp [hU, hne, hdel]

end WrelaTargets.Devices.ITree
