/-
  WrelaTargets.Domains.ParallelPlan: Tier 0B formal multicore
  execution plan composition semantics.

  Provides the complete formal semantics and verified composition laws for Wrela's
  Contract D multicore execution contract without modifying `WrelaCore`:
  1. Execution Plan DAG & Identity Model (`ExecutionPlanKind`, `ExecutionPlanNode`,
     `ExecutionPlanDAG`, `dag_acyclic`, `dag_no_self_ref`, `serial_no_deps`).
  2. Mode 1 — Independent Pure Requests & Ordered Batch Gather
     (`IndependentBatchPlan`, `independent_batch_order_preserved`,
      `independent_batch_no_stale_dup`, `independent_batch_no_partial_commit`).
  3. Mode 2 — Partitioned Stateful Services with Epoch Fencing
     (`PartitionedOwnerPlan`, `DisjointStateAndEffectDomains`,
      `partitioned_disjoint_commute`, `partitioned_stale_epoch_fenced`,
      `partitioned_no_cross_partition_tx`, `partitioned_same_key_serialized`).
  4. Mode 3 — Single-Request Split -> Parallel Pure Workers -> Verified Join
     (`IndexRange`, `splitBalanced`, `PartitionCompleteDisjoint`,
      `SplitWorkerJoinPlan`, `ordered_gather_refines_serial`,
      `assoc_reduce_refines_serial`, `comm_assoc_reduce_schedule_indep`,
      `split_join_gap_or_fail_no_partial`), directly instantiated on:
     - Ordered `U32` feature-mask batch (`feature_mask_batch_parallel_refines_serial`)
     - Exact non-overflowing `U16 -> U64` dot-product sum (`dot_u16_parallel_refines_serial`)
  5. Resource Composition Laws (`WorkSpanBound`, `AggregateMemBound`,
     `work_span_within_cap`, `aggregate_mem_and_msg_within_cap`).

  Soundness discipline:
  - Tier 0B (`WrelaTargets`) plugin: `WrelaCore` never imports this module.
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
-/
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.RelationsAndOwnership

namespace WrelaTargets.Domains.ParallelPlan

open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.RelationsAndOwnership

/-! ============================================================================
    0. Small Self-Contained List & Permutation Helpers
    ============================================================================ -/

private theorem perm_eq_singleton {α : Type} {l : List α} {x : α} (h : List.Perm l [x]) :
    l = [x] := by
  have hlen := h.length_eq
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil =>
      have ha : a ∈ [x] := h.mem_iff.mp (List.Mem.head [])
      simp only [List.mem_singleton] at ha
      subst ha
      rfl
    | cons _ _ => simp at hlen

private theorem find?_some_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hmem : x ∈ xs) (hp : p x = true) : ∃ y, xs.find? p = some y ∧ y ∈ xs ∧ p y = true := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    unfold List.find?
    cases hpa : p a with
    | true => exact ⟨a, rfl, List.Mem.head _, hpa⟩
    | false =>
      cases hmem with
      | head =>
        rw [hp] at hpa
        cases hpa
      | tail _ hrest =>
        obtain ⟨y, hf, hym, hyp⟩ := ih hrest
        exact ⟨y, hf, List.Mem.tail _ hym, hyp⟩

private theorem find?_none_of_all_false {α : Type} {p : α → Bool} {xs : List α}
    (hall : ∀ a ∈ xs, p a = false) :
    xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.find?]
    rw [hall a (List.Mem.head _)]
    exact ih (fun b hb => hall b (List.Mem.tail _ hb))

private theorem map_some_injective {α : Type} {xs ys : List α}
    (h : xs.map some = ys.map some) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x rest ih =>
    cases ys with
    | nil => simp at h
    | cons y rest' =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih h.2]

/-- Exact sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | []      => 0
  | x :: xs => x + listSum xs

/-- Exact maximum of a list of natural numbers (0 on empty list). -/
def listMax : List Nat → Nat
  | []      => 0
  | x :: xs => max x (listMax xs)

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    simp only [List.cons_append, listSum, ih]
    omega

theorem listSum_le_mul_of_all_le (xs : List Nat) (cap : Nat)
    (hle : ∀ x ∈ xs, x ≤ cap) :
    listSum xs ≤ xs.length * cap := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    have hx : x ≤ cap := hle x (List.Mem.head _)
    have hrest : listSum rest ≤ rest.length * cap :=
      ih (fun y hy => hle y (List.Mem.tail _ hy))
    simp only [listSum, List.length_cons, Nat.succ_mul]
    omega

theorem listMax_le_of_all_le (xs : List Nat) (cap : Nat)
    (hle : ∀ x ∈ xs, x ≤ cap) :
    listMax xs ≤ cap := by
  induction xs with
  | nil => exact Nat.zero_le cap
  | cons x rest ih =>
    have hx : x ≤ cap := hle x (List.Mem.head _)
    have hrest : listMax rest ≤ cap := ih (fun y hy => hle y (List.Mem.tail _ hy))
    simp only [listMax]
    omega

theorem listMax_le_listSum (xs : List Nat) :
    listMax xs ≤ listSum xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [listMax, listSum]
    omega

theorem listSum_le_of_pointwise {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hle : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    listSum xs ≤ listSum ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y rest' =>
      have h0 : x ≤ y := hle 0 (by simp) (by simp)
      have htail : listSum rest ≤ listSum rest' :=
        ih (by simp at hlen; exact hlen) (fun i hx hy => by
          have := hle (i + 1) (by simp; omega) (by simp; omega)
          simpa using this)
      simp only [listSum]
      omega

theorem listMax_le_of_pointwise {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hle : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) :
    listMax xs ≤ listMax ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y rest' =>
      have h0 : x ≤ y := hle 0 (by simp) (by simp)
      have htail : listMax rest ≤ listMax rest' :=
        ih (by simp at hlen; exact hlen) (fun i hx hy => by
          have := hle (i + 1) (by simp; omega) (by simp; omega)
          simpa using this)
      simp only [listMax]
      omega

/-! ============================================================================
    1. Execution Plan DAG & Identity Model
    ============================================================================ -/

/-- Compatible target/ABI/observation profile pinned into an execution plan node. -/
structure TargetAbiProfile where
  targetArch        : String
  isaProfile        : String
  memoryMode        : String
  abiSchemaId       : String
  observationPolicy : String
  deriving DecidableEq, BEq, Repr

/-- Component artifact digests bound by an execution plan node. -/
structure ComponentDigests where
  splitDigest  : Option String
  workerDigest : String
  joinDigest   : Option String
  deriving DecidableEq, BEq, Repr

/-- Execution plan kinds covering the serial base case and all three Contract D
    multicore execution modes. -/
inductive ExecutionPlanKind where
  | serial
  | independentBatch
  | partitionedOwners
  | splitWorkerJoin
  deriving DecidableEq, BEq, Repr

/-- Single node in a verified `ExecutionPlanDAG`.
    Binds:
    - plan identity (`planId`), kind, explicit topological `rank`, and child `deps`
    - component digests (`splitDigest`, `workerDigest`, `joinDigest`)
    - compatible target/ABI profile
    - admitted worker range `[minWorkers, maxWorkers]` and bounded retry limit
    - aggregate work, span, memory, and message-byte caps. -/
structure ExecutionPlanNode where
  planId      : Nat
  kind        : ExecutionPlanKind
  rank        : Nat
  deps        : List Nat
  components  : ComponentDigests
  profile     : TargetAbiProfile
  minWorkers  : Nat
  maxWorkers  : Nat
  maxRetries  : Nat
  workCap     : Nat
  spanCap     : Nat
  memCap      : Nat
  msgBytesCap : Nat
  deriving DecidableEq, BEq, Repr

/-- Explicit execution plan DAG containing serial base nodes and composite plans. -/
structure ExecutionPlanDAG where
  nodes : List ExecutionPlanNode
  deriving DecidableEq, BEq, Repr

/-- Lookup a plan node in `dag` by `planId`. -/
def ExecutionPlanDAG.lookup (dag : ExecutionPlanDAG) (pid : Nat) : Option ExecutionPlanNode :=
  dag.nodes.find? (fun n => n.planId == pid)

/-- Direct dependency edge `u -> v`: node `u` in `dag` lists `v` in its `deps`. -/
def DependsOn (dag : ExecutionPlanDAG) (u v : Nat) : Prop :=
  ∃ nu ∈ dag.nodes, nu.planId = u ∧ v ∈ nu.deps

/-- Non-empty transitive dependency path from `u` to `v` in `dag`. -/
inductive DependsTrans (dag : ExecutionPlanDAG) : Nat → Nat → Prop where
  | single {u v : Nat} : DependsOn dag u v → DependsTrans dag u v
  | step {u m v : Nat} : DependsOn dag u m → DependsTrans dag m v → DependsTrans dag u v

/-- Well-formedness of an `ExecutionPlanDAG`:
    1. Unique `planId` across all nodes (`Nodup`).
    2. Every node has a valid admitted worker range `1 ≤ minWorkers ≤ maxWorkers`
       and a non-empty `workerDigest`.
    3. `serial` base nodes have ZERO dependencies (`deps = []`) and `minWorkers = 1 ∧ maxWorkers = 1`.
    4. Composite nodes (`independentBatch`, `partitionedOwners`, `splitWorkerJoin`) have
       at least one child dependency; `splitWorkerJoin` additionally binds both
       `splitDigest` and `joinDigest`.
    5. Every dependency edge `u -> v` resolves to a node `nv ∈ dag.nodes` with:
       - strictly decreasing topological rank (`nv.rank < nu.rank`)
       - identical compatible `TargetAbiProfile` (`nv.profile = nu.profile`). -/
structure ExecutionPlanDAG.WellFormed (dag : ExecutionPlanDAG) : Prop where
  uniqueIds : (dag.nodes.map (·.planId)).Nodup
  workerRangeValid : ∀ n ∈ dag.nodes, 1 ≤ n.minWorkers ∧ n.minWorkers ≤ n.maxWorkers
  workerDigestNonEmpty : ∀ n ∈ dag.nodes, n.components.workerDigest ≠ ""
  serialBaseCase : ∀ n ∈ dag.nodes, n.kind = .serial →
    n.deps = [] ∧ n.minWorkers = 1 ∧ n.maxWorkers = 1
  compositeBindings : ∀ n ∈ dag.nodes, n.kind ≠ .serial →
    n.deps ≠ [] ∧
    (n.kind = .splitWorkerJoin →
      (∃ s, n.components.splitDigest = some s ∧ s ≠ "") ∧
      (∃ s, n.components.joinDigest = some s ∧ s ≠ ""))
  depsValid : ∀ n ∈ dag.nodes, ∀ depId ∈ n.deps,
    ∃ depNode ∈ dag.nodes,
      depNode.planId = depId ∧
      depNode.rank < n.rank ∧
      depNode.profile = n.profile

/-- Uniqueness of nodes sharing a `planId` in a well-formed DAG. -/
theorem ExecutionPlanDAG.WellFormed.node_unique {dag : ExecutionPlanDAG} (hwf : dag.WellFormed)
    {n1 n2 : ExecutionPlanNode} (h1 : n1 ∈ dag.nodes) (h2 : n2 ∈ dag.nodes)
    (hid : n1.planId = n2.planId) : n1 = n2 := by
  have hnd := hwf.uniqueIds
  clear hwf
  cases dag with
  | mk ns =>
    dsimp only at h1 h2 hnd
    induction ns with
    | nil => cases h1
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases h1 with
      | head =>
        cases h2 with
        | head => rfl
        | tail _ h2r =>
          exfalso
          apply hnd.1
          rw [hid]
          exact List.mem_map.mpr ⟨n2, h2r, rfl⟩
      | tail _ h1r =>
        cases h2 with
        | head =>
          exfalso
          apply hnd.1
          rw [← hid]
          exact List.mem_map.mpr ⟨n1, h1r, rfl⟩
        | tail _ h2r =>
          exact ih h1r h2r hnd.2

/-- Every direct dependency edge strictly decreases topological rank. -/
theorem dependsOn_rank_lt {dag : ExecutionPlanDAG} (hwf : dag.WellFormed)
    {u v : Nat} (hedge : DependsOn dag u v) :
    ∃ nu nv, nu ∈ dag.nodes ∧ nv ∈ dag.nodes ∧
      nu.planId = u ∧ nv.planId = v ∧ nv.rank < nu.rank := by
  obtain ⟨nu, hnuMem, hnuId, hvDep⟩ := hedge
  obtain ⟨nv, hnvMem, hnvId, hrank, _⟩ := hwf.depsValid nu hnuMem v hvDep
  exact ⟨nu, nv, hnuMem, hnvMem, hnuId, hnvId, hrank⟩

/-- Every non-empty transitive dependency path strictly decreases topological rank. -/
theorem dependsTrans_rank_lt {dag : ExecutionPlanDAG} (hwf : dag.WellFormed)
    {u v : Nat} (hpath : DependsTrans dag u v) :
    ∃ nu nv, nu ∈ dag.nodes ∧ nv ∈ dag.nodes ∧
      nu.planId = u ∧ nv.planId = v ∧ nv.rank < nu.rank := by
  induction hpath with
  | single hedge => exact dependsOn_rank_lt hwf hedge
  | step hedge _ ih =>
    obtain ⟨nu, nm1, hnuMem, hnm1Mem, hnuId, hnm1Id, hlt1⟩ := dependsOn_rank_lt hwf hedge
    obtain ⟨nm2, nv, hnm2Mem, hnvMem, hnm2Id, hnvId, hlt2⟩ := ih
    have hmeq : nm1 = nm2 := hwf.node_unique hnm1Mem hnm2Mem (hnm1Id.trans hnm2Id.symm)
    subst hmeq
    exact ⟨nu, nv, hnuMem, hnvMem, hnuId, hnvId, Nat.lt_trans hlt2 hlt1⟩

/-- Fundamental DAG acyclicity theorem: a well-formed `ExecutionPlanDAG` contains
    NO cycle of any length ≥ 1 (and therefore NO self-reference). -/
theorem dag_acyclic {dag : ExecutionPlanDAG} (hwf : dag.WellFormed) :
    ∀ pid : Nat, ¬ DependsTrans dag pid pid := by
  intro pid hcyc
  obtain ⟨n1, n2, h1Mem, h2Mem, h1Id, h2Id, hlt⟩ := dependsTrans_rank_lt hwf hcyc
  have heq : n1 = n2 := hwf.node_unique h1Mem h2Mem (h1Id.trans h2Id.symm)
  subst heq
  exact Nat.lt_irrefl n1.rank hlt

/-- Immediate corollary: no node in a well-formed DAG may reference itself directly. -/
theorem dag_no_self_ref {dag : ExecutionPlanDAG} (hwf : dag.WellFormed) :
    ∀ pid : Nat, ¬ DependsOn dag pid pid :=
  fun pid hedge => dag_acyclic hwf pid (.single hedge)

/-- Serial base nodes have zero dependencies and no outgoing dependency edges. -/
theorem serial_no_deps {dag : ExecutionPlanDAG} (hwf : dag.WellFormed)
    {n : ExecutionPlanNode} (hn : n ∈ dag.nodes) (hser : n.kind = .serial) :
    n.deps = [] ∧ ∀ v, ¬ DependsOn dag n.planId v := by
  have hbase := (hwf.serialBaseCase n hn hser).1
  refine ⟨hbase, fun v hedge => ?_⟩
  obtain ⟨nu, hnuMem, hnuId, hvDep⟩ := hedge
  have heq : nu = n := hwf.node_unique hnuMem hn hnuId
  subst heq
  rw [hbase] at hvDep
  cases hvDep

/-- Transitive profile compatibility: every reachable dependency shares the same
    `TargetAbiProfile`. -/
theorem dependsTrans_profile_eq {dag : ExecutionPlanDAG} (hwf : dag.WellFormed)
    {u v : Nat} (hpath : DependsTrans dag u v)
    {nu nv : ExecutionPlanNode} (hnu : nu ∈ dag.nodes) (hnv : nv ∈ dag.nodes)
    (hu : nu.planId = u) (hv : nv.planId = v) :
    nv.profile = nu.profile := by
  induction hpath generalizing nu nv with
  | @single u' v' hedge =>
    obtain ⟨nu', hnu'Mem, hnu'Id, hvDep⟩ := hedge
    have hnuEq : nu' = nu := hwf.node_unique hnu'Mem hnu (hnu'Id.trans hu.symm)
    subst hnuEq
    obtain ⟨nv', hnv'Mem, hnv'Id, _, hprof⟩ := hwf.depsValid nu' hnu'Mem v' hvDep
    have hnvEq : nv' = nv := hwf.node_unique hnv'Mem hnv (hnv'Id.trans hv.symm)
    subst hnvEq
    exact hprof
  | @step u' m' v' hedge _ ih =>
    obtain ⟨nu', hnu'Mem, hnu'Id, hmDep⟩ := hedge
    have hnuEq : nu' = nu := hwf.node_unique hnu'Mem hnu (hnu'Id.trans hu.symm)
    subst hnuEq
    obtain ⟨nm, hnmMem, hnmId, _, hprof1⟩ := hwf.depsValid nu' hnu'Mem m' hmDep
    have hprof2 := ih hnmMem hnv hnmId hv
    exact hprof2.trans hprof1

/-! ============================================================================
    2. Mode 1 — Independent Pure Requests & Ordered Batch Gather
    ============================================================================ -/

/-- A single submitted request in an ordered independent pure batch. -/
structure BatchItem (I : Type) where
  reqId   : Nat
  origIdx : Nat
  attempt : Nat
  input   : I
  deriving DecidableEq, BEq, Repr

/-- Per-worker completion status for a single pure batch item. -/
inductive WorkerOutcome (O E : Type) where
  | ok (val : O)
  | failed (err : E)
  | cancelled
  | timedOut
  deriving DecidableEq, BEq, Repr

/-- Tagged worker completion message arriving in arbitrary schedule order. -/
structure WorkerCompletion (O E : Type) where
  reqId   : Nat
  origIdx : Nat
  attempt : Nat
  outcome : WorkerOutcome O E
  deriving DecidableEq, BEq, Repr

/-- Atomic rejection reasons for Mode 1 batch gathering (zero partial publication). -/
inductive BatchGatherErr (E : Type) where
  | missingResult (reqId : Nat) (origIdx : Nat)
  | conflictingResult (reqId : Nat) (origIdx : Nat)
  | itemFailed (reqId : Nat) (origIdx : Nat) (err : E)
  | itemCancelled (reqId : Nat) (origIdx : Nat)
  | itemTimedOut (reqId : Nat) (origIdx : Nat)
  deriving DecidableEq, BEq, Repr

/-- Mode 1 independent pure batch execution plan.
    Each worker evaluates the isolated pure `TransitionContract.ofPure` function
    with zero shared scratch, entropy, secrets, or ambient effects. -/
structure IndependentBatchPlan (I O E : Type) where
  dom              : I → Prop
  pureWorker       : I → Outcome O E
  minWorkers       : Nat
  maxWorkers       : Nat
  maxRetries       : Nat
  workerRangeValid : 1 ≤ minWorkers ∧ minWorkers ≤ maxWorkers

/-- Mode 1 pure worker contract lifted into `WrelaCore.Core.RelationalContract`. -/
def IndependentBatchPlan.workerContract {I O E : Type} (plan : IndependentBatchPlan I O E) :
    TransitionContract Unit I O E Empty :=
  TransitionContract.ofPure plan.dom plan.pureWorker

/-- A worker completion matches a batch item if and only if `(reqId, origIdx, attempt)`
    all agree — filtering out stale attempts and foreign-request completions. -/
def isFreshCompletion {I O E : Type} (item : BatchItem I) (c : WorkerCompletion O E) : Bool :=
  (c.reqId == item.reqId) && (c.origIdx == item.origIdx) && (c.attempt == item.attempt)

/-- Ordered batch gather: walks `items` in exact input order, collects ALL fresh
    completions matching each `(reqId, origIdx, attempt)` via `filter`, verifies that
    at least one fresh completion exists and that all fresh completions agree on
    `outcome` (failing closed with `.conflictingResult` on any equivocating duplicate),
    and commits ONLY if every item completed with `.ok`. Any missing item, conflict,
    failure, cancellation, or timeout aborts atomically with `.error` (zero partial
    publication). -/
def gatherBatch {I O E : Type} [DecidableEq O] [DecidableEq E] :
    List (BatchItem I) → List (WorkerCompletion O E) → Except (BatchGatherErr E) (List O)
  | [], _ => .ok []
  | item :: rest, completions =>
    match completions.filter (isFreshCompletion item) with
    | [] => .error (.missingResult item.reqId item.origIdx)
    | c :: more =>
      if more.all (fun c' => decide (c'.outcome = c.outcome)) then
        match c.outcome with
        | .ok v =>
          match gatherBatch rest completions with
          | .ok vs => .ok (v :: vs)
          | .error err => .error err
        | .failed e => .error (.itemFailed item.reqId item.origIdx e)
        | .cancelled => .error (.itemCancelled item.reqId item.origIdx)
        | .timedOut => .error (.itemTimedOut item.reqId item.origIdx)
      else
        .error (.conflictingResult item.reqId item.origIdx)

/-- Soundness predicate on worker completions: every fresh completion matching an item
    faithfully reports the pure worker's exact outcome (the scheduler cannot fabricate
    a result). -/
def HonestCompletions {I O E : Type} (worker : I → Outcome O E)
    (items : List (BatchItem I)) (completions : List (WorkerCompletion O E)) : Prop :=
  ∀ item ∈ items, ∀ c ∈ completions, isFreshCompletion item c = true →
    (∀ v, c.outcome = .ok v → worker item.input = .ok v) ∧
    (∀ e, c.outcome = .failed e → worker item.input = .reject e)

/-- Every item in `items` has a fresh completion in `completions` with `.ok` outcome. -/
def AllItemsCompletedOk {I O E : Type}
    (items : List (BatchItem I)) (completions : List (WorkerCompletion O E)) : Prop :=
  ∀ item ∈ items, ∃ c ∈ completions, isFreshCompletion item c = true ∧
    ∃ v, c.outcome = .ok v

/-- Functional consistency of fresh completions: any two fresh completions matching the
    same `(reqId, origIdx, attempt)` carry the exact same `outcome` (preventing
    equivocating workers on duplicate deliveries). -/
def ConsistentFresh {I O E : Type}
    (items : List (BatchItem I)) (completions : List (WorkerCompletion O E)) : Prop :=
  ∀ item ∈ items, ∀ c1 ∈ completions, ∀ c2 ∈ completions,
    isFreshCompletion item c1 = true → isFreshCompletion item c2 = true →
    c1.outcome = c2.outcome

/-- Mode 1 Theorem 1 (`independent_batch_order_preserved`):
    For ANY completion list (in arbitrary worker completion schedule order) that is
    honest and contains a fresh `.ok` completion for every item, gathering by
    `(reqId, origIdx, attempt)` restores the EXACT input order of `items` matching the
    pure serial specification `items.map (fun it => f it.input)`. -/
theorem independent_batch_order_preserved {I O E : Type} [DecidableEq O] [DecidableEq E]
    (plan : IndependentBatchPlan I O E) (f : I → O)
    (items : List (BatchItem I)) (completions : List (WorkerCompletion O E))
    (hspec : ∀ it ∈ items, plan.pureWorker it.input = .ok (f it.input))
    (hhonest : HonestCompletions plan.pureWorker items completions)
    (hdone : AllItemsCompletedOk items completions)
    (hcons : ConsistentFresh items completions) :
    gatherBatch items completions = .ok (items.map (fun it => f it.input)) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨c0, hc0Mem, hc0Fresh, v0, hc0Ok⟩ := hdone item (List.Mem.head _)
    unfold gatherBatch
    cases hf : completions.filter (isFreshCompletion item) with
    | nil =>
      have hmem : c0 ∈ completions.filter (isFreshCompletion item) :=
        List.mem_filter.mpr ⟨hc0Mem, hc0Fresh⟩
      rw [hf] at hmem
      cases hmem
    | cons c more =>
      have hcIn : c ∈ completions.filter (isFreshCompletion item) := hf ▸ List.Mem.head _
      obtain ⟨hcMem, hcFresh⟩ := List.mem_filter.mp hcIn
      have hceqv : c.outcome = c0.outcome :=
        hcons item (List.Mem.head _) c hcMem c0 hc0Mem hcFresh hc0Fresh
      have hcOk : c.outcome = .ok v0 := hceqv.trans hc0Ok
      have hall : more.all (fun c' => decide (c'.outcome = c.outcome)) = true := by
        rw [List.all_eq_true]
        intro c' hc'
        have hc'In : c' ∈ completions.filter (isFreshCompletion item) :=
          hf ▸ List.Mem.tail _ hc'
        obtain ⟨hc'Mem, hc'Fresh⟩ := List.mem_filter.mp hc'In
        exact decide_eq_true (hcons item (List.Mem.head _) c' hc'Mem c hcMem hc'Fresh hcFresh)
      have hwOk : plan.pureWorker item.input = .ok v0 :=
        (hhonest item (List.Mem.head _) c hcMem hcFresh).1 v0 hcOk
      have hfOk : plan.pureWorker item.input = .ok (f item.input) := hspec item (List.Mem.head _)
      rw [hfOk] at hwOk
      cases hwOk
      have hrest := ih
        (fun it hit => hspec it (List.Mem.tail _ hit))
        (fun it hit c' hc' hf' => hhonest it (List.Mem.tail _ hit) c' hc' hf')
        (fun it hit => hdone it (List.Mem.tail _ hit))
        (fun it hit c1 hc1 c2 hc2 hf1 hf2 => hcons it (List.Mem.tail _ hit) c1 hc1 c2 hc2 hf1 hf2)
      dsimp only
      rw [hall]
      simp only [↓reduceIte, hcOk, hrest, List.map_cons]

/-- Permutation schedule corollary for Mode 1: any `List.Perm` of ANY completion list
    (consistent or conflicting) produces the exact same `gatherBatch` result (full
    schedule independence). -/
theorem independent_batch_perm_invariant {I O E : Type} [DecidableEq O] [DecidableEq E]
    (items : List (BatchItem I)) {c1 c2 : List (WorkerCompletion O E)}
    (hperm : List.Perm c1 c2) :
    gatherBatch items c1 = gatherBatch items c2 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    unfold gatherBatch
    have hfp : List.Perm (c1.filter (isFreshCompletion item))
        (c2.filter (isFreshCompletion item)) := hperm.filter _
    cases hf1 : c1.filter (isFreshCompletion item) with
    | nil =>
      cases hf2 : c2.filter (isFreshCompletion item) with
      | nil => rfl
      | cons _ _ =>
        have hlen := hfp.length_eq
        rw [hf1, hf2] at hlen
        simp at hlen
    | cons a r1 =>
      cases hf2 : c2.filter (isFreshCompletion item) with
      | nil =>
        have hlen := hfp.length_eq
        rw [hf1, hf2] at hlen
        simp at hlen
      | cons b r2 =>
        rw [hf1, hf2] at hfp
        cases hall1 : r1.all (fun c' => decide (c'.outcome = a.outcome)) with
        | true =>
          have hallA : ∀ x ∈ a :: r1, x.outcome = a.outcome := by
            intro x hx
            cases hx with
            | head => rfl
            | tail _ hxr =>
              exact of_decide_eq_true (List.all_eq_true.mp hall1 x hxr)
          have hbEq : b.outcome = a.outcome :=
            hallA b (hfp.mem_iff.mpr (List.Mem.head _))
          have hall2 : r2.all (fun c' => decide (c'.outcome = b.outcome)) = true := by
            rw [List.all_eq_true]
            intro y hy
            have hyEq : y.outcome = a.outcome :=
              hallA y (hfp.mem_iff.mpr (List.Mem.tail _ hy))
            exact decide_eq_true (hyEq.trans hbEq.symm)
          dsimp only
          rw [hall1, hall2]
          simp only [↓reduceIte, hbEq, ih]
        | false =>
          have hall2 : r2.all (fun c' => decide (c'.outcome = b.outcome)) = false := by
            cases h2 : r2.all (fun c' => decide (c'.outcome = b.outcome)) with
            | false => rfl
            | true =>
              exfalso
              have hallB : ∀ x ∈ b :: r2, x.outcome = b.outcome := by
                intro x hx
                cases hx with
                | head => rfl
                | tail _ hxr =>
                  exact of_decide_eq_true (List.all_eq_true.mp h2 x hxr)
              have haEq : a.outcome = b.outcome :=
                hallB a (hfp.mem_iff.mp (List.Mem.head _))
              have h1true : r1.all (fun c' => decide (c'.outcome = a.outcome)) = true := by
                rw [List.all_eq_true]
                intro x hx
                have hxEq : x.outcome = b.outcome :=
                  hallB x (hfp.mem_iff.mp (List.Mem.tail _ hx))
                exact decide_eq_true (hxEq.trans haEq.symm)
              rw [h1true] at hall1
              cases hall1
          dsimp only
          rw [hall1, hall2]
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- Mode 1 Theorem 2 (`independent_batch_no_stale_dup`):
    Injecting ANY stale completions (wrong `attempt`, wrong `reqId`, or wrong `origIdx`)
    OR harmless duplicate fresh completions anywhere in the completion stream leaves
    `gatherBatch` completely unchanged. -/
theorem independent_batch_no_stale_dup {I O E : Type} [DecidableEq O] [DecidableEq E]
    (items : List (BatchItem I))
    (completions extra : List (WorkerCompletion O E))
    (hstaleOrDup : ∀ e ∈ extra, ∀ it ∈ items, isFreshCompletion it e = true →
      ∃ c ∈ completions, isFreshCompletion it c = true ∧ c.outcome = e.outcome)
    (hcons : ConsistentFresh items completions) :
    gatherBatch items (extra ++ completions) = gatherBatch items completions ∧
    gatherBatch items (completions ++ extra) = gatherBatch items completions := by
  have hprefix : gatherBatch items (extra ++ completions) = gatherBatch items completions := by
    induction items with
    | nil => rfl
    | cons item rest ih =>
      have hrest := ih
        (fun e he it hit hf => hstaleOrDup e he it (List.Mem.tail _ hit) hf)
        (fun it hit a ha b hb hfa hfb => hcons it (List.Mem.tail _ hit) a ha b hb hfa hfb)
      unfold gatherBatch
      rw [List.filter_append]
      cases hfC : completions.filter (isFreshCompletion item) with
      | nil =>
        have hfE : extra.filter (isFreshCompletion item) = [] := by
          cases hfe : extra.filter (isFreshCompletion item) with
          | nil => rfl
          | cons e _ =>
            have heIn : e ∈ extra.filter (isFreshCompletion item) := hfe ▸ List.Mem.head _
            obtain ⟨heMem, heFresh⟩ := List.mem_filter.mp heIn
            obtain ⟨c0, hc0Mem, hc0Fresh, _⟩ := hstaleOrDup e heMem item (List.Mem.head _) heFresh
            have hc0In : c0 ∈ completions.filter (isFreshCompletion item) :=
              List.mem_filter.mpr ⟨hc0Mem, hc0Fresh⟩
            rw [hfC] at hc0In
            cases hc0In
        rw [hfE]
        rfl
      | cons c more =>
        have hcIn : c ∈ completions.filter (isFreshCompletion item) := hfC ▸ List.Mem.head _
        obtain ⟨hcMem, hcFresh⟩ := List.mem_filter.mp hcIn
        have hallC : ∀ x ∈ c :: more, x.outcome = c.outcome := by
          intro x hx
          have hxIn : x ∈ completions.filter (isFreshCompletion item) := hfC ▸ hx
          obtain ⟨hxMem, hxFresh⟩ := List.mem_filter.mp hxIn
          exact hcons item (List.Mem.head _) x hxMem c hcMem hxFresh hcFresh
        have hallE : ∀ e ∈ extra.filter (isFreshCompletion item), e.outcome = c.outcome := by
          intro e he
          obtain ⟨heMem, heFresh⟩ := List.mem_filter.mp he
          obtain ⟨c0, hc0Mem, hc0Fresh, hc0Out⟩ := hstaleOrDup e heMem item (List.Mem.head _) heFresh
          exact hc0Out.symm.trans (hcons item (List.Mem.head _) c0 hc0Mem c hcMem hc0Fresh hcFresh)
        have hallMore : more.all (fun c' => decide (c'.outcome = c.outcome)) = true := by
          rw [List.all_eq_true]
          intro c' hc'
          exact decide_eq_true (hallC c' (List.Mem.tail _ hc'))
        cases hfe : extra.filter (isFreshCompletion item) with
        | nil =>
          simp only [List.nil_append, hallMore, ↓reduceIte]
          cases c.outcome <;> simp [hrest]
        | cons e erest =>
          have heEq : e.outcome = c.outcome := hallE e (hfe ▸ List.Mem.head _)
          have hallApp : (erest ++ c :: more).all (fun c' => decide (c'.outcome = e.outcome)) = true := by
            rw [List.all_eq_true]
            intro x hx
            rcases List.mem_append.mp hx with hxe | hxc
            · exact decide_eq_true ((hallE x (hfe ▸ List.Mem.tail _ hxe)).trans heEq.symm)
            · exact decide_eq_true ((hallC x hxc).trans heEq.symm)
          simp only [List.cons_append]
          rw [hallApp, hallMore]
          simp only [↓reduceIte, heEq]
          cases c.outcome <;> simp [hrest]
  refine ⟨hprefix, ?_⟩
  have hperm : List.Perm (completions ++ extra) (extra ++ completions) :=
    List.perm_append_comm
  exact (independent_batch_perm_invariant items hperm).trans hprefix

private theorem gatherBatch_ok_implies_all_fresh_ok {I O E : Type} [DecidableEq O] [DecidableEq E]
    {items : List (BatchItem I)} {completions : List (WorkerCompletion O E)} {vals : List O}
    (hok : gatherBatch items completions = .ok vals) :
    ∀ item ∈ items, ∃ v : O,
      (∃ c ∈ completions, isFreshCompletion item c = true) ∧
      (∀ c ∈ completions, isFreshCompletion item c = true → c.outcome = .ok v) := by
  induction items generalizing vals with
  | nil =>
    intro _ hmem
    cases hmem
  | cons item rest ih =>
    unfold gatherBatch at hok
    cases hf : completions.filter (isFreshCompletion item) with
    | nil => simp [hf] at hok
    | cons c more =>
      simp only [hf] at hok
      cases hall : more.all (fun c' => decide (c'.outcome = c.outcome)) with
      | false => simp [hall] at hok
      | true =>
        simp only [hall, ↓reduceIte] at hok
        cases hco : c.outcome with
        | failed _ => simp [hco] at hok
        | cancelled => simp [hco] at hok
        | timedOut => simp [hco] at hok
        | ok v =>
          simp only [hco] at hok
          cases hgr : gatherBatch rest completions with
          | error _ => simp [hgr] at hok
          | ok vs =>
            intro it hit
            cases hit with
            | head =>
              have hcIn : c ∈ completions.filter (isFreshCompletion item) := hf ▸ List.Mem.head _
              obtain ⟨hcMem, hcFresh⟩ := List.mem_filter.mp hcIn
              refine ⟨v, ⟨c, hcMem, hcFresh⟩, ?_⟩
              intro c' hc'Mem hc'Fresh
              have hc'In : c' ∈ c :: more := hf ▸ List.mem_filter.mpr ⟨hc'Mem, hc'Fresh⟩
              cases hc'In with
              | head => exact hco
              | tail _ hc'More =>
                have heq : c'.outcome = c.outcome :=
                  of_decide_eq_true (List.all_eq_true.mp hall c' hc'More)
                exact heq.trans hco
            | tail _ hrestMem =>
              exact ih hgr it hrestMem

/-- Mode 1 Theorem 3 (`independent_batch_no_partial_commit`):
    If ANY item in the batch has:
    1. no fresh completion, OR
    2. ANY non-`.ok` fresh completion (failed / cancelled / timedOut) anywhere in
       `completions`, OR
    3. ANY two conflicting fresh completions for the same item,
    then `gatherBatch` rejects atomically (`≠ .ok vals` for every `vals`), guaranteeing
    zero partial publication. -/
theorem independent_batch_no_partial_commit {I O E : Type} [DecidableEq O] [DecidableEq E]
    (items : List (BatchItem I)) (completions : List (WorkerCompletion O E))
    (hbad : ∃ item ∈ items,
      (∀ c ∈ completions, isFreshCompletion item c = false) ∨
      (∃ c ∈ completions, isFreshCompletion item c = true ∧ ∀ v, c.outcome ≠ .ok v) ∨
      (∃ c1 ∈ completions, ∃ c2 ∈ completions,
        isFreshCompletion item c1 = true ∧ isFreshCompletion item c2 = true ∧
        c1.outcome ≠ c2.outcome)) :
    ∀ vals : List O, gatherBatch items completions ≠ .ok vals := by
  intro vals hok
  obtain ⟨badItem, hbadMem, hbadCond⟩ := hbad
  obtain ⟨v0, ⟨c0, hc0Mem, hc0Fresh⟩, hallOk⟩ :=
    gatherBatch_ok_implies_all_fresh_ok hok badItem hbadMem
  rcases hbadCond with hmissing | hnonOk | hconflict
  · rw [hmissing c0 hc0Mem] at hc0Fresh
    cases hc0Fresh
  · obtain ⟨c, hcMem, hcFresh, hne⟩ := hnonOk
    exact hne v0 (hallOk c hcMem hcFresh)
  · obtain ⟨c1, hc1Mem, c2, hc2Mem, hc1Fresh, hc2Fresh, hne⟩ := hconflict
    exact hne ((hallOk c1 hc1Mem hc1Fresh).trans (hallOk c2 hc2Mem hc2Fresh).symm)

/-! ============================================================================
    3. Mode 2 — Partitioned Stateful Services with Epoch Fencing
    ============================================================================ -/

/-- State and current fencing epoch of a single authoritative partition owner. -/
structure PartitionSlot (PartState : Type) where
  state : PartState
  epoch : Nat
  deriving DecidableEq, BEq, Repr

/-- Global partitioned service state mapping each `PartitionId` to its own isolated
    `PartitionSlot`. -/
structure PartitionedState (PartitionId PartState : Type) where
  slots : PartitionId → PartitionSlot PartState

@[ext]
theorem PartitionedState.ext {PartitionId PartState : Type}
    {s1 s2 : PartitionedState PartitionId PartState}
    (h : ∀ p, s1.slots p = s2.slots p) : s1 = s2 := by
  cases s1; cases s2
  congr 1
  funext p
  exact h p

/-- Outbound effect tagged with its owning partition's durability/outbox domain. -/
structure TaggedEffect (PartitionId Eff : Type) where
  partition : PartitionId
  effect    : Eff
  deriving DecidableEq, BEq, Repr

/-- Epoch-tagged client request directed at key `key`. -/
structure PartitionedReq (Key Req : Type) where
  key      : Key
  reqEpoch : Nat
  payload  : Req
  deriving DecidableEq, BEq, Repr

/-- Rejection reason for a partitioned owner call: fenced due to stale or future epoch
    (`reqEpoch ≠ currentEpoch`), or a business rejection from the partition owner. -/
inductive PartitionExecErr (Err : Type) where
  | staleEpoch (reqEpoch : Nat) (currentEpoch : Nat)
  | futureEpoch (reqEpoch : Nat) (currentEpoch : Nat)
  | businessReject (err : Err)
  deriving DecidableEq, BEq, Repr

/-- Mode 2 partitioned stateful service plan:
    - `ownerOf`: assigns each state key to its unique authoritative partition owner
    - `effectDomainOf`: assigns each outbound effect to its durability/outbox partition
    - `stepPartition`: authoritative single-partition transition function. -/
structure PartitionedOwnerPlan (Key PartitionId PartState Req Reply Err Eff : Type) where
  ownerOf        : Key → PartitionId
  effectDomainOf : Eff → PartitionId
  stepPartition  : PartitionId → PartState → Key → Req →
                   (PartState × Outcome Reply Err × List Eff)

/-- Disjointness of state and effect/durability domains:
    1. Every emitted effect of partition `p` belongs strictly to `p`'s effect domain
       (`effectDomainOf e = p`), so distinct partitions never share an outbox/durability
       domain.
    2. Rejected transitions emit zero effects and leave the partition state unchanged. -/
def DisjointStateAndEffectDomains {Key PartitionId PartState Req Reply Err Eff : Type}
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff) : Prop :=
  (∀ p ps k req, plan.ownerOf k = p →
    let res := plan.stepPartition p ps k req
    (∀ e ∈ res.2.2, plan.effectDomainOf e = p) ∧
    (∀ err, res.2.1 = .reject err → res.1 = ps ∧ res.2.2 = []))

/-- Execute a single epoch-fenced request against `plan`:
    - If `r.reqEpoch < slot.epoch`: fenced immediately with `.reject (.staleEpoch ...)`,
      zero state mutation, zero emitted effects.
    - If `slot.epoch < r.reqEpoch`: fenced immediately with `.reject (.futureEpoch ...)`,
      zero state mutation, zero emitted effects.
    - Otherwise (`r.reqEpoch = slot.epoch`): executes ONLY on owner `p = plan.ownerOf r.key`,
      leaving every other partition `q ≠ p` strictly untouched. -/
def applyPartitionedReq {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req) :
    PartitionedState PartitionId PartState ×
      Outcome Reply (PartitionExecErr Err) ×
      List (TaggedEffect PartitionId Eff) :=
  let p := plan.ownerOf r.key
  let slot := st.slots p
  if r.reqEpoch < slot.epoch then
    (st, .reject (.staleEpoch r.reqEpoch slot.epoch), [])
  else if slot.epoch < r.reqEpoch then
    (st, .reject (.futureEpoch r.reqEpoch slot.epoch), [])
  else
    let (ps', out, effs) := plan.stepPartition p slot.state r.key r.payload
    match out with
    | .ok v =>
      let st' : PartitionedState PartitionId PartState :=
        ⟨fun q => if q = p then { state := ps', epoch := slot.epoch } else st.slots q⟩
      (st', .ok v, effs.map (TaggedEffect.mk p))
    | .reject e =>
      (st, .reject (.businessReject e), [])

/-- Advance partition `p`'s fencing epoch on ownership migration (strictly leaving all
    other partitions `q ≠ p` unchanged). -/
def advancePartitionEpoch {PartitionId PartState : Type} [DecidableEq PartitionId]
    (st : PartitionedState PartitionId PartState)
    (p : PartitionId) (newEpoch : Nat) :
    PartitionedState PartitionId PartState :=
  ⟨fun q => if q = p then { (st.slots p) with epoch := max (st.slots p).epoch newEpoch }
            else st.slots q⟩

/-- Sequential execution of a request trace on a partitioned service. -/
def runPartitionedTrace {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState) :
    List (PartitionedReq Key Req) →
    PartitionedState PartitionId PartState ×
      List (Outcome Reply (PartitionExecErr Err) × List (TaggedEffect PartitionId Eff))
  | [] => (st, [])
  | r :: rest =>
    let (st1, out1, eff1) := applyPartitionedReq plan st r
    let (stF, outs) := runPartitionedTrace plan st1 rest
    (stF, (out1, eff1) :: outs)

/-- Frame lemma: applying a request for partition `p` leaves every other partition
    `q ≠ p` strictly unchanged. -/
theorem applyPartitionedReq_other_slot {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req) {q : PartitionId}
    (hne : q ≠ plan.ownerOf r.key) :
    (applyPartitionedReq plan st r).1.slots q = st.slots q := by
  unfold applyPartitionedReq
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> simp [hne]

/-- Slot-locality lemma: two global states agreeing on `plan.ownerOf r.key` produce the
    exact same `(outcome, effects)` and identical post-state at `plan.ownerOf r.key`. -/
private theorem applyPartitionedReq_eq_of_slot {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    {st1 st2 : PartitionedState PartitionId PartState}
    (r : PartitionedReq Key Req)
    (hslot : st1.slots (plan.ownerOf r.key) = st2.slots (plan.ownerOf r.key)) :
    (applyPartitionedReq plan st1 r).2 = (applyPartitionedReq plan st2 r).2 ∧
    (applyPartitionedReq plan st1 r).1.slots (plan.ownerOf r.key) =
      (applyPartitionedReq plan st2 r).1.slots (plan.ownerOf r.key) := by
  unfold applyPartitionedReq
  dsimp only
  rw [hslot]
  split
  · exact ⟨rfl, hslot⟩
  · split
    · exact ⟨rfl, hslot⟩
    · split
      · exact ⟨rfl, by simp⟩
      · exact ⟨rfl, hslot⟩

/-- Mode 2 Theorem 1 (`partitioned_disjoint_commute`):
    Concurrent requests to distinct partitions (`ownerOf r1.key ≠ ownerOf r2.key`)
    commute identically: both interleavings reach the exact same global state AND
    produce the exact same per-request `(outcome, effects)`. -/
theorem partitioned_disjoint_commute {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r1 r2 : PartitionedReq Key Req)
    (hdisj : plan.ownerOf r1.key ≠ plan.ownerOf r2.key) :
    let res12_a := applyPartitionedReq plan st r1
    let res12_b := applyPartitionedReq plan res12_a.1 r2
    let res21_a := applyPartitionedReq plan st r2
    let res21_b := applyPartitionedReq plan res21_a.1 r1
    res12_b.1 = res21_b.1 ∧
    res12_a.2 = res21_b.2 ∧
    res12_b.2 = res21_a.2 := by
  have hslot_r2_after_r1 :
      (applyPartitionedReq plan st r1).1.slots (plan.ownerOf r2.key) =
        st.slots (plan.ownerOf r2.key) :=
    applyPartitionedReq_other_slot plan st r1 hdisj.symm
  have hslot_r1_after_r2 :
      (applyPartitionedReq plan st r2).1.slots (plan.ownerOf r1.key) =
        st.slots (plan.ownerOf r1.key) :=
    applyPartitionedReq_other_slot plan st r2 hdisj
  have ⟨hstep2_out, hstep2_slot⟩ :=
    applyPartitionedReq_eq_of_slot plan r2 hslot_r2_after_r1
  have ⟨hstep1_out, hstep1_slot⟩ :=
    applyPartitionedReq_eq_of_slot plan r1 hslot_r1_after_r2
  refine ⟨?_, hstep1_out.symm, hstep2_out⟩
  apply PartitionedState.ext
  intro q
  by_cases hq1 : q = plan.ownerOf r1.key
  · subst hq1
    rw [applyPartitionedReq_other_slot plan _ r2 hdisj, hstep1_slot]
  · by_cases hq2 : q = plan.ownerOf r2.key
    · subst hq2
      rw [applyPartitionedReq_other_slot plan _ r1 hdisj.symm, hstep2_slot]
    · rw [applyPartitionedReq_other_slot plan _ r2 hq2,
          applyPartitionedReq_other_slot plan _ r1 hq1,
          applyPartitionedReq_other_slot plan _ r1 hq1,
          applyPartitionedReq_other_slot plan _ r2 hq2]

/-- Partition trace isolation: after executing ANY interleaved global trace `reqs`,
    partition `p`'s final slot depends ONLY on the order-preserving subsequence of
    requests owned by `p` (`reqs.filter (fun r => plan.ownerOf r.key == p)`). -/
theorem partitioned_slot_depends_only_on_owner
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (p : PartitionId)
    (st1 st2 : PartitionedState PartitionId PartState)
    (hslot : st1.slots p = st2.slots p)
    (reqs : List (PartitionedReq Key Req)) :
    (runPartitionedTrace plan st1 reqs).1.slots p =
      (runPartitionedTrace plan st2
        (reqs.filter (fun r => decide (plan.ownerOf r.key = p)))).1.slots p := by
  induction reqs generalizing st1 st2 with
  | nil => exact hslot
  | cons r rest ih =>
    by_cases hown : plan.ownerOf r.key = p
    · simp only [List.filter_cons, hown, decide_true, ↓reduceIte, runPartitionedTrace]
      apply ih
      unfold applyPartitionedReq
      dsimp only
      rw [hown, hslot]
      split
      · exact hslot
      · split
        · exact hslot
        · split <;> simp [hslot]
    · simp only [List.filter_cons, hown, decide_false, Bool.false_eq_true, ↓reduceIte,
                 runPartitionedTrace]
      apply ih
      have hother := applyPartitionedReq_other_slot plan st1 r (Ne.symm hown)
      exact hother.trans hslot

/-- Mode 2 Theorem 2 (`partitioned_stale_epoch_fenced`):
    Any request arriving with `reqEpoch < currentEpoch` for its target partition is
    strictly rejected with `.staleEpoch`, zero state change, and zero emitted effects. -/
theorem partitioned_stale_epoch_fenced
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req)
    (hstale : r.reqEpoch < (st.slots (plan.ownerOf r.key)).epoch) :
    applyPartitionedReq plan st r =
      (st, .reject (.staleEpoch r.reqEpoch (st.slots (plan.ownerOf r.key)).epoch), []) := by
  unfold applyPartitionedReq
  simp [hstale]

/-- Mode 2 Theorem 2b (`partitioned_future_epoch_fenced`):
    Any request arriving with `currentEpoch < reqEpoch` for its target partition is
    strictly rejected with `.futureEpoch`, zero state change, and zero emitted effects. -/
theorem partitioned_future_epoch_fenced
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req)
    (hfuture : (st.slots (plan.ownerOf r.key)).epoch < r.reqEpoch) :
    applyPartitionedReq plan st r =
      (st, .reject (.futureEpoch r.reqEpoch (st.slots (plan.ownerOf r.key)).epoch), []) := by
  unfold applyPartitionedReq
  have hnotlt : ¬ r.reqEpoch < (st.slots (plan.ownerOf r.key)).epoch := by omega
  simp [hnotlt, hfuture]

/-- Mode 2 Theorem 2c (`partitioned_epoch_mismatch_fenced`):
    Any request whose `reqEpoch ≠ currentEpoch` (either stale OR future) is strictly
    fenced with zero state mutation, zero emitted effects, and `.reject` outcome. -/
theorem partitioned_epoch_mismatch_fenced
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req)
    (hmismatch : r.reqEpoch ≠ (st.slots (plan.ownerOf r.key)).epoch) :
    (applyPartitionedReq plan st r).1 = st ∧
    (applyPartitionedReq plan st r).2.2 = [] ∧
    (∀ v, (applyPartitionedReq plan st r).2.1 ≠ .ok v) ∧
    ((applyPartitionedReq plan st r).2.1 =
       .reject (.staleEpoch r.reqEpoch (st.slots (plan.ownerOf r.key)).epoch) ∨
     (applyPartitionedReq plan st r).2.1 =
       .reject (.futureEpoch r.reqEpoch (st.slots (plan.ownerOf r.key)).epoch)) := by
  rcases Nat.lt_or_gt_of_ne hmismatch with hlt | hgt
  · rw [partitioned_stale_epoch_fenced plan st r hlt]
    exact ⟨rfl, rfl, (fun _ h => by cases h), Or.inl rfl⟩
  · rw [partitioned_future_epoch_fenced plan st r hgt]
    exact ⟨rfl, rfl, (fun _ h => by cases h), Or.inr rfl⟩

/-- Migration fencing corollary: after advancing partition `p`'s epoch to `newEpoch`,
    any request targeting `p` with `reqEpoch < newEpoch` is strictly fenced. -/
theorem partitioned_migration_fences_old_epoch
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req) (newEpoch : Nat)
    (hold : r.reqEpoch < newEpoch) :
    let st' := advancePartitionEpoch st (plan.ownerOf r.key) newEpoch
    (applyPartitionedReq plan st' r).1 = st' ∧
    (applyPartitionedReq plan st' r).2.1 =
      .reject (.staleEpoch r.reqEpoch (st'.slots (plan.ownerOf r.key)).epoch) ∧
    (applyPartitionedReq plan st' r).2.2 = [] := by
  have hlt : r.reqEpoch <
      ((advancePartitionEpoch st (plan.ownerOf r.key) newEpoch).slots
        (plan.ownerOf r.key)).epoch := by
    simp only [advancePartitionEpoch, ↓reduceIte]
    omega
  have hfenced := partitioned_stale_epoch_fenced plan
    (advancePartitionEpoch st (plan.ownerOf r.key) newEpoch) r hlt
  simp [hfenced]

/-- Predicate asserting that an atomic multi-key transaction touching `txKeys` can be
    executed by a single authoritative partition owner without cross-partition split. -/
def CanExecuteUnderSingleOwner {Key PartitionId : Type}
    (ownerOf : Key → PartitionId) (txKeys : List Key) : Prop :=
  ∃ p : PartitionId, ∀ k ∈ txKeys, ownerOf k = p

/-- Mode 2 Theorem 3 (`partitioned_no_cross_partition_tx`):
    An atomic transaction touching two keys owned by distinct partitions (`ownerOf k1 ≠
    ownerOf k2`) CANNOT execute under any single partition owner — and splitting it into
    two independent single-partition steps exposes an intermediate torn state where
    partition `p1` has committed while partition `p2` has not (violating atomicity). -/
theorem partitioned_no_cross_partition_tx
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (txKeys : List Key) {k1 k2 : Key}
    (hk1 : k1 ∈ txKeys) (hk2 : k2 ∈ txKeys)
    (hdiff : plan.ownerOf k1 ≠ plan.ownerOf k2) :
    ¬ CanExecuteUnderSingleOwner plan.ownerOf txKeys ∧
    (∀ (st : PartitionedState PartitionId PartState) (r1 : PartitionedReq Key Req),
      r1.key = k1 →
      (applyPartitionedReq plan st r1).1.slots (plan.ownerOf k2) = st.slots (plan.ownerOf k2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hall⟩
    have h1 := hall k1 hk1
    have h2 := hall k2 hk2
    exact hdiff (h1.trans h2.symm)
  · intro st r1 hr1
    rw [← hr1] at hdiff
    exact applyPartitionedReq_other_slot plan st r1 hdiff.symm

/-- Mode 2 Theorem 4 (`partitioned_same_key_serialized`):
    Updates targeting the same key `k` map to the same owner `p = ownerOf k` and execute
    strictly serialized in exact arrival order: `r2` always observes `r1`'s post-state
    (and in any global trace, same-key requests retain their exact relative arrival order). -/
theorem partitioned_same_key_serialized
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    (plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff)
    (st : PartitionedState PartitionId PartState)
    (r1 r2 : PartitionedReq Key Req)
    (hsame : r1.key = r2.key) :
    plan.ownerOf r1.key = plan.ownerOf r2.key ∧
    let st1 := (applyPartitionedReq plan st r1).1
    let st2 := (applyPartitionedReq plan st1 r2).1
    (runPartitionedTrace plan st [r1, r2]).1 = st2 ∧
    (runPartitionedTrace plan st [r1, r2]).2 =
      [(applyPartitionedReq plan st r1).2, (applyPartitionedReq plan st1 r2).2] := by
  refine ⟨congrArg plan.ownerOf hsame, rfl, rfl⟩

/-- Domain soundness: under `DisjointStateAndEffectDomains`, every emitted tagged effect
    carries the exact partition matching `plan.effectDomainOf e.effect`. -/
theorem applyPartitionedReq_effects_in_domain
    {Key PartitionId PartState Req Reply Err Eff : Type}
    [DecidableEq PartitionId]
    {plan : PartitionedOwnerPlan Key PartitionId PartState Req Reply Err Eff}
    (hdisj : DisjointStateAndEffectDomains plan)
    (st : PartitionedState PartitionId PartState)
    (r : PartitionedReq Key Req) :
    ∀ te ∈ (applyPartitionedReq plan st r).2.2,
      plan.effectDomainOf te.effect = te.partition ∧ te.partition = plan.ownerOf r.key := by
  unfold applyPartitionedReq
  dsimp only
  split
  · intro _ hmem; cases hmem
  · split
    · intro _ hmem; cases hmem
    · have hdom := (hdisj (plan.ownerOf r.key) (st.slots (plan.ownerOf r.key)).state r.key r.payload rfl).1
      split
      · intro te hmem
        obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hmem
        exact ⟨hdom e heMem, rfl⟩
      · intro _ hmem; cases hmem

/-! ============================================================================
    4. Mode 3 — Single-Request Split -> Parallel Pure Workers -> Verified Join
    ============================================================================ -/

/-- Half-open logical index range `[start, stop)`. -/
structure IndexRange where
  start : Nat
  stop  : Nat
  deriving DecidableEq, Repr

namespace IndexRange

def len (r : IndexRange) : Nat := r.stop - r.start

def contains (r : IndexRange) (idx : Nat) : Prop :=
  r.start ≤ idx ∧ idx < r.stop

def Disjoint (r1 r2 : IndexRange) : Prop :=
  ∀ idx : Nat, ¬ (r1.contains idx ∧ r2.contains idx)

def toIndices (r : IndexRange) : List Nat :=
  (List.range (r.stop - r.start)).map (· + r.start)

def slice {α : Type} (xs : List α) (r : IndexRange) : List α :=
  (xs.drop r.start).take (r.stop - r.start)

theorem mem_toIndices_iff (r : IndexRange) (idx : Nat) :
    idx ∈ r.toIndices ↔ r.contains idx := by
  unfold toIndices contains
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨idx - r.start, List.mem_range.mpr (by omega), by omega⟩

theorem toIndices_append {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    toIndices { start := a, stop := b } ++ toIndices { start := b, stop := c } =
      toIndices { start := a, stop := c } := by
  unfold toIndices
  have hsum : (b - a) + (c - b) = c - a := by omega
  rw [← hsum, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  omega

theorem toIndices_zero (n : Nat) :
    toIndices { start := 0, stop := n } = List.range n := by
  unfold toIndices
  simp

theorem slice_map {α β : Type} (f : α → β) (xs : List α) (r : IndexRange) :
    r.slice (xs.map f) = (r.slice xs).map f := by
  unfold slice
  rw [← List.map_drop, ← List.map_take]

theorem toIndices_map_getElem? {α : Type} (xs : List α) (r : IndexRange)
    (hvalid : r.start ≤ r.stop) (hbound : r.stop ≤ xs.length) :
    r.toIndices.map (fun k => xs[k]?) = (r.slice xs).map some := by
  unfold toIndices slice
  rw [List.map_map]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
               List.getElem_take, List.getElem_drop]
    have hlt : i + r.start < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    congr 1
    omega

end IndexRange

/-- Partition well-formedness (`PartitionCompleteDisjoint`):
    1. Every range is valid and within `[0, n]`.
    2. Exact coverage: every `idx < n` belongs to some range in `ranges`.
    3. Single inclusion / pairwise disjointness: distinct slots are disjoint.
    4. Exact index/order preservation: flattening `toIndices` equals `List.range n`. -/
structure PartitionCompleteDisjoint (n : Nat) (ranges : List IndexRange) : Prop where
  allValid   : ∀ r ∈ ranges, r.start ≤ r.stop ∧ r.stop ≤ n
  complete   : ∀ idx, idx < n → ∃ r ∈ ranges, r.contains idx
  singleIncl : ∀ i j, (hi : i < ranges.length) → (hj : j < ranges.length) →
                 i ≠ j → IndexRange.Disjoint (ranges[i]) (ranges[j])
  orderExact : (ranges.map IndexRange.toIndices).flatten = List.range n

/-- Fundamental slice-reconstruction theorem: for ANY valid partition
    `PartitionCompleteDisjoint xs.length ranges`, flattening the slices recovers `xs`
    with exact element order and multiplicities. -/
theorem partition_flatten_slices {α : Type} {xs : List α} {ranges : List IndexRange}
    (hpart : PartitionCompleteDisjoint xs.length ranges) :
    (ranges.map (fun r => r.slice xs)).flatten = xs := by
  apply map_some_injective
  have hrange : (List.range xs.length).map (fun k => xs[k]?) = xs.map some := by
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem h1]
  have h1 := congrArg (List.map (fun k => xs[k]?)) hpart.orderExact
  rw [hrange, List.map_flatten, List.map_map] at h1
  have hcongr :
      ranges.map (List.map (fun k => xs[k]?) ∘ IndexRange.toIndices) =
        ranges.map (fun r => (r.slice xs).map some) := by
    apply List.map_congr_left
    intro r hr
    have ⟨hv, hb⟩ := hpart.allValid r hr
    exact IndexRange.toIndices_map_getElem? xs r hv hb
  rw [hcongr] at h1
  have hflat :
      ((ranges.map (fun r => r.slice xs)).flatten).map some =
        (ranges.map (fun r => (r.slice xs).map some)).flatten := by
    rw [List.map_flatten, List.map_map]
    rfl
  rw [hflat]
  exact h1

/-- Closed-form boundary function for balanced contiguous splitting of `n` items across
    `w` worker slots: `splitBoundary n w i = i * (n / w) + min i (n % w)`.
    Handles even splits, uneven splits (`n % w ≠ 0`), `w = 1`, `n = 0`, AND `w > n`
    (assigning empty ranges `[n, n)` to surplus worker slots `i ≥ n`). -/
def splitBoundary (n w i : Nat) : Nat :=
  i * (n / w) + min i (n % w)

/-- Canonical balanced contiguous split of `n` items into `w` worker slot ranges. -/
def splitBalanced (n w : Nat) : List IndexRange :=
  (List.range w).map (fun i =>
    { start := splitBoundary n w i, stop := splitBoundary n w (i + 1) })

theorem splitBalanced_length (n w : Nat) : (splitBalanced n w).length = w := by
  simp [splitBalanced]

private theorem splitBoundary_zero (n w : Nat) : splitBoundary n w 0 = 0 := by
  simp [splitBoundary]

private theorem splitBoundary_end (n w : Nat) (hw : 1 ≤ w) :
    splitBoundary n w w = n := by
  unfold splitBoundary
  have hmod : n % w < w := Nat.mod_lt n (by omega)
  have hmin : min w (n % w) = n % w := by omega
  rw [hmin]
  have hdiv := Nat.div_add_mod n w
  omega

private theorem splitBoundary_step_le (n w i : Nat) :
    splitBoundary n w i ≤ splitBoundary n w (i + 1) := by
  unfold splitBoundary
  have h1 : i * (n / w) ≤ (i + 1) * (n / w) := Nat.mul_le_mul_right (n / w) (Nat.le_succ i)
  have h2 : min i (n % w) ≤ min (i + 1) (n % w) := by omega
  exact Nat.add_le_add h1 h2

private theorem splitBoundary_mono (n w : Nat) {i j : Nat} (hij : i ≤ j) :
    splitBoundary n w i ≤ splitBoundary n w j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (splitBoundary_step_le n w _)

private theorem contiguous_toIndices_flatten (f : Nat → Nat)
    (hmono : ∀ i, f i ≤ f (i + 1)) (k : Nat) :
    (((List.range k).map (fun i => IndexRange.toIndices { start := f i, stop := f (i + 1) })).flatten) =
      IndexRange.toIndices { start := f 0, stop := f k } := by
  have hle : ∀ {a b}, a ≤ b → f a ≤ f b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (hmono _)
  induction k with
  | zero =>
    simp [IndexRange.toIndices]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, ih]
    exact IndexRange.toIndices_append (hle (Nat.zero_le m)) (hmono m)

/-- Surplus worker slots (`w > n`) receive empty ranges `[n, n)` cleanly. -/
theorem splitBalanced_surplus_empty {n w i : Nat} (hi_ge : n ≤ i) (hi_lt : i < w) :
    (splitBalanced n w)[i]'(by simp [splitBalanced_length, hi_lt]) =
      { start := n, stop := n } := by
  have hdiv : n / w = 0 := Nat.div_eq_of_lt (by omega)
  have hmod : n % w = n := Nat.mod_eq_of_lt (by omega)
  simp only [splitBalanced, List.getElem_map, List.getElem_range, splitBoundary, hdiv, hmod,
             Nat.mul_zero, Nat.zero_add]
  congr 1 <;> omega

/-- Universal partition well-formedness theorem for `splitBalanced n w` across EVERY
    `n : Nat` and EVERY `w ≥ 1` (covering `w = 1`, even splits, uneven `n % w ≠ 0`,
    empty input `n = 0`, and surplus slots `w > n`). -/
theorem splitBalanced_complete_disjoint (n w : Nat) (hw : 1 ≤ w) :
    PartitionCompleteDisjoint n (splitBalanced n w) := by
  have horder : ((splitBalanced n w).map IndexRange.toIndices).flatten = List.range n := by
    unfold splitBalanced
    rw [List.map_map]
    have hflat := contiguous_toIndices_flatten (splitBoundary n w) (splitBoundary_step_le n w) w
    rw [splitBoundary_zero, splitBoundary_end n w hw, IndexRange.toIndices_zero] at hflat
    exact hflat
  refine ⟨?_, ?_, ?_, horder⟩
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    rw [List.mem_range] at hi
    refine ⟨splitBoundary_step_le n w i, ?_⟩
    calc splitBoundary n w (i + 1) ≤ splitBoundary n w w := splitBoundary_mono n w (by omega)
      _ = n := splitBoundary_end n w hw
  · intro idx hidx
    have hmem : idx ∈ ((splitBalanced n w).map IndexRange.toIndices).flatten := by
      rw [horder]
      exact List.mem_range.mpr hidx
    obtain ⟨l, hlMem, hidxL⟩ := List.mem_flatten.mp hmem
    obtain ⟨r, hrMem, rfl⟩ := List.mem_map.mp hlMem
    exact ⟨r, hrMem, (IndexRange.mem_toIndices_iff r idx).mp hidxL⟩
  · intro i j hi hj hne idx ⟨h1, h2⟩
    simp only [splitBalanced_length] at hi hj
    simp only [splitBalanced, List.getElem_map, List.getElem_range, IndexRange.contains] at h1 h2
    by_cases hlt : i < j
    · have hmono : splitBoundary n w (i + 1) ≤ splitBoundary n w j :=
        splitBoundary_mono n w (by omega)
      omega
    · have hmono : splitBoundary n w (j + 1) ≤ splitBoundary n w i :=
        splitBoundary_mono n w (by omega)
      omega

/-- Tagged chunk result returned by worker slot `chunkIdx` for logical range `range`. -/
structure ChunkResult (β : Type) where
  chunkIdx : Nat
  range    : IndexRange
  payload  : β
  deriving DecidableEq, BEq, Repr

/-- Checked failure reasons during Mode 3 join / gather (zero partial publication). -/
inductive SplitJoinErr where
  | missingChunk (chunkIdx : Nat)
  | duplicateChunk (chunkIdx : Nat)
  | mismatchedRange (chunkIdx : Nat) (expected : IndexRange) (actual : IndexRange)
  | extraOutOfRangeChunk (chunkIdx : Nat)
  | joinFailed
  deriving DecidableEq, BEq, Repr

/-- Extract the unique chunk payload for slot `idx`, rejecting missing chunks,
    duplicate chunks, or range mismatches. -/
def extractUniqueChunk {β : Type} (idx : Nat) (expected : IndexRange)
    (results : List (ChunkResult β)) : Except SplitJoinErr β :=
  match results.filter (fun c => c.chunkIdx == idx) with
  | []  => .error (.missingChunk idx)
  | [c] =>
    if c.range == expected then .ok c.payload
    else .error (.mismatchedRange idx expected c.range)
  | _ :: _ :: _ => .error (.duplicateChunk idx)

/-- Verify no stray out-of-range chunk indices appear in `results`. -/
def checkNoExtraChunks {β : Type} (numChunks : Nat)
    (results : List (ChunkResult β)) : Except SplitJoinErr Unit :=
  match results.find? (fun c => decide (numChunks ≤ c.chunkIdx)) with
  | none   => .ok ()
  | some c => .error (.extraOutOfRangeChunk c.chunkIdx)

/-- Walk chunk slots `idx, idx + 1, ...` extracting each verified unique chunk payload
    in exact range order. -/
def collectVerifiedChunksAux {β : Type} (results : List (ChunkResult β)) :
    Nat → List IndexRange → Except SplitJoinErr (List β)
  | _, [] => .ok []
  | idx, r :: rest =>
    match extractUniqueChunk idx r results with
    | .error err => .error err
    | .ok p =>
      match collectVerifiedChunksAux results (idx + 1) rest with
      | .error err => .error err
      | .ok ps => .ok (p :: ps)

/-- Collect verified unique chunk payloads in exact range order `0 .. ranges.length - 1`. -/
def collectVerifiedChunks {β : Type} (ranges : List IndexRange)
    (results : List (ChunkResult β)) : Except SplitJoinErr (List β) :=
  match checkNoExtraChunks ranges.length results with
  | .error err => .error err
  | .ok ()     => collectVerifiedChunksAux results 0 ranges

/-- Mode 3 verified ordered gather: collects verified unique chunk output lists in exact
    range order and flattens them (zero partial publication on any error). -/
def gatherOrderedChunks {β : Type} (ranges : List IndexRange)
    (results : List (ChunkResult (List β))) : Except SplitJoinErr (List β) :=
  match collectVerifiedChunks ranges results with
  | .error err   => .error err
  | .ok payloads => .ok payloads.flatten

/-- Mode 3 verified associative reduction join: collects verified unique chunk reductions
    in range order, folds with `op` from `zero`, and validates `joinCheck`. -/
def gatherReduceChunks {β : Type} (ranges : List IndexRange)
    (results : List (ChunkResult β))
    (op : β → β → β) (zero : β)
    (joinCheck : β → Bool := fun _ => true) : Except SplitJoinErr β :=
  match collectVerifiedChunks ranges results with
  | .error err   => .error err
  | .ok payloads =>
    let acc := payloads.foldl op zero
    if joinCheck acc then .ok acc else .error .joinFailed

/-- Canonical honest chunk outputs produced by running `workerChunk` on each range. -/
def mkHonestChunks {β : Type} (ranges : List IndexRange)
    (workerChunk : IndexRange → β) : List (ChunkResult β) :=
  (List.range ranges.length).map (fun i =>
    let r := ranges.getD i { start := 0, stop := 0 }
    { chunkIdx := i, range := r, payload := workerChunk r })

/-- Mode 3 `SplitWorkerJoinPlan` packaging a split rule, isolated pure chunk worker,
    join policy, and admitted worker range. -/
structure SplitWorkerJoinPlan (α β γ : Type) where
  split            : Nat → Nat → List IndexRange
  chunkWorker      : List α → IndexRange → β
  join             : List IndexRange → List (ChunkResult β) → Except SplitJoinErr γ
  minWorkers       : Nat
  maxWorkers       : Nat
  workerRangeValid : 1 ≤ minWorkers ∧ minWorkers ≤ maxWorkers
  splitValid       : ∀ n w, 1 ≤ w → PartitionCompleteDisjoint n (split n w)

private theorem filter_mkHonestChunks {β : Type} (ranges : List IndexRange)
    (workerChunk : IndexRange → β) (i : Nat) (hi : i < ranges.length) :
    (mkHonestChunks ranges workerChunk).filter (fun c => c.chunkIdx == i) =
      [{ chunkIdx := i, range := ranges[i], payload := workerChunk (ranges[i]) }] := by
  have haux : ∀ (k : Nat),
      ((List.range k).map (fun j =>
        let r := ranges.getD j { start := 0, stop := 0 }
        ({ chunkIdx := j, range := r, payload := workerChunk r } : ChunkResult β))).filter
          (fun c => c.chunkIdx == i) =
      if h : i < k then
        [{ chunkIdx := i,
           range := ranges.getD i { start := 0, stop := 0 },
           payload := workerChunk (ranges.getD i { start := 0, stop := 0 }) }]
      else [] := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append, ih]
      by_cases hlt : i < m
      · have hne : (m == i) = false := beq_false_of_ne (by omega)
        have hlt2 : i < m + 1 := by omega
        simp [hlt, hlt2, hne]
      · by_cases heq : i = m
        · subst heq
          simp
        · have hne : (m == i) = false := beq_false_of_ne (by omega)
          have hlt2 : ¬ i < m + 1 := by omega
          simp [hlt, hlt2, hne]
  have h := haux ranges.length
  simp only [hi, ↓reduceDIte] at h
  have hget : ranges.getD i { start := 0, stop := 0 } = ranges[i] := by
    simp [List.getD, hi]
  rw [hget] at h
  exact h

private theorem checkNoExtraChunks_perm_honest {β : Type} (ranges : List IndexRange)
    (workerChunk : IndexRange → β) {results : List (ChunkResult β)}
    (hperm : List.Perm results (mkHonestChunks ranges workerChunk)) :
    checkNoExtraChunks ranges.length results = .ok () := by
  unfold checkNoExtraChunks
  have hall : ∀ c ∈ results, decide (ranges.length ≤ c.chunkIdx) = false := by
    intro c hc
    have hmem : c ∈ mkHonestChunks ranges workerChunk := hperm.mem_iff.mp hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    rw [List.mem_range] at hj
    simp only [decide_eq_false_iff_not]
    omega
  rw [find?_none_of_all_false hall]

private theorem collectVerifiedChunks_perm_honest {β : Type} (ranges : List IndexRange)
    (workerChunk : IndexRange → β) {results : List (ChunkResult β)}
    (hperm : List.Perm results (mkHonestChunks ranges workerChunk)) :
    collectVerifiedChunks ranges results = .ok (ranges.map workerChunk) := by
  unfold collectVerifiedChunks
  rw [checkNoExtraChunks_perm_honest ranges workerChunk hperm]
  suffices h : ∀ (idx : Nat) (suf : List IndexRange),
      ranges.drop idx = suf →
      collectVerifiedChunksAux results idx suf = .ok (suf.map workerChunk) by
    exact h 0 ranges (by simp)
  intro idx suf
  induction suf generalizing idx with
  | nil => intro _; rfl
  | cons r rest ih =>
    intro hdrop
    have hidxLt : idx < ranges.length := by
      cases Nat.lt_or_ge idx ranges.length with
      | inl hlt => exact hlt
      | inr hge =>
        rw [List.drop_eq_nil_of_le hge] at hdrop
        cases hdrop
    have hrEq : ranges[idx] = r := by
      have h0 : (ranges.drop idx)[0]'(by rw [hdrop]; simp) = r := by simp [hdrop]
      simpa using h0
    have hfiltH := filter_mkHonestChunks ranges workerChunk idx hidxLt
    have hfiltR : results.filter (fun c => c.chunkIdx == idx) =
        [{ chunkIdx := idx, range := ranges[idx], payload := workerChunk (ranges[idx]) }] :=
      perm_eq_singleton ((hperm.filter (fun c => c.chunkIdx == idx)).trans (hfiltH ▸ List.Perm.refl _))
    have hextr : extractUniqueChunk idx r results = .ok (workerChunk r) := by
      unfold extractUniqueChunk
      rw [hfiltR, hrEq]
      simp
    have hdropNext : ranges.drop (idx + 1) = rest := by
      have h1 : (ranges.drop idx).drop 1 = rest := by rw [hdrop]; rfl
      simpa [List.drop_drop, Nat.add_comm] using h1
    simp only [collectVerifiedChunksAux, hextr, ih (idx + 1) hdropNext, List.map_cons]

/-- Mode 3 Theorem 1 (`ordered_gather_refines_serial`):
    For ANY element map `f : α → β`, ANY input list `xs`, ANY valid partition
    `PartitionCompleteDisjoint xs.length ranges`, and ANY worker completion permutation
    `results` of the honest chunk outputs, `gatherOrderedChunks ranges results` produces
    the EXACT unsplit serial output `xs.map f`. -/
theorem ordered_gather_refines_serial {α β : Type}
    (f : α → β) (xs : List α) (ranges : List IndexRange)
    (hpart : PartitionCompleteDisjoint xs.length ranges)
    {results : List (ChunkResult (List β))}
    (hperm : List.Perm results
      (mkHonestChunks ranges (fun r => (r.slice xs).map f))) :
    gatherOrderedChunks ranges results = .ok (xs.map f) := by
  unfold gatherOrderedChunks
  rw [collectVerifiedChunks_perm_honest ranges (fun r => (r.slice xs).map f) hperm]
  have h1 : (ranges.map (fun r => (r.slice xs).map f)).flatten =
      ((ranges.map (fun r => r.slice xs)).flatten).map f := by
    rw [List.map_flatten, List.map_map]
    rfl
  simp only [h1, partition_flatten_slices hpart]

/-- Direct corollary of `ordered_gather_refines_serial` for `splitBalanced` across EVERY
    worker count `w ≥ 1` (including `w = 1`, uneven `xs.length % w ≠ 0`, and `w > xs.length`). -/
theorem ordered_gather_splitBalanced_refines_serial {α β : Type}
    (f : α → β) (xs : List α) (w : Nat) (hw : 1 ≤ w)
    {results : List (ChunkResult (List β))}
    (hperm : List.Perm results
      (mkHonestChunks (splitBalanced xs.length w) (fun r => (r.slice xs).map f))) :
    gatherOrderedChunks (splitBalanced xs.length w) results = .ok (xs.map f) :=
  ordered_gather_refines_serial f xs (splitBalanced xs.length w)
    (splitBalanced_complete_disjoint xs.length w hw) hperm

/-! ### Monoid Reduction & Commutative Schedule-Independence Laws -/

private theorem foldl_shift_monoid {β : Type} (op : β → β → β) (zero : β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op zero a = a)
    (hright : ∀ a, op a zero = a)
    (acc : β) (xs : List β) :
    xs.foldl op acc = op acc (xs.foldl op zero) := by
  induction xs generalizing acc with
  | nil => simp [hright]
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (op acc x), ih (op zero x), hleft x, hassoc]

theorem foldl_append_monoid {β : Type} (op : β → β → β) (zero : β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op zero a = a)
    (hright : ∀ a, op a zero = a)
    (xs ys : List β) :
    (xs ++ ys).foldl op zero = op (xs.foldl op zero) (ys.foldl op zero) := by
  rw [List.foldl_append, foldl_shift_monoid op zero hassoc hleft hright]

theorem foldl_flatten_monoid {β : Type} (op : β → β → β) (zero : β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op zero a = a)
    (hright : ∀ a, op a zero = a)
    (xss : List (List β)) :
    xss.flatten.foldl op zero = (xss.map (fun xs => xs.foldl op zero)).foldl op zero := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.foldl_cons, hleft]
    rw [foldl_append_monoid op zero hassoc hleft hright, ih,
        ← foldl_shift_monoid op zero hassoc hleft hright]

/-- Mode 3 Theorem 2 (`assoc_reduce_refines_serial`):
    For ANY associative monoid `(β, op, zero)`, ANY element map `f : α → β`, ANY input
    list `xs`, ANY valid partition `PartitionCompleteDisjoint xs.length ranges`, and ANY
    worker completion permutation `results` of the honest chunk reductions,
    `gatherReduceChunks ranges results op zero` equals the unsplit serial fold
    `(xs.map f).foldl op zero`. -/
theorem assoc_reduce_refines_serial {α β : Type}
    (op : β → β → β) (zero : β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op zero a = a)
    (hright : ∀ a, op a zero = a)
    (f : α → β) (xs : List α) (ranges : List IndexRange)
    (hpart : PartitionCompleteDisjoint xs.length ranges)
    {results : List (ChunkResult β)}
    (hperm : List.Perm results
      (mkHonestChunks ranges (fun r => ((r.slice xs).map f).foldl op zero))) :
    gatherReduceChunks ranges results op zero = .ok ((xs.map f).foldl op zero) := by
  unfold gatherReduceChunks
  rw [collectVerifiedChunks_perm_honest ranges
        (fun r => ((r.slice xs).map f).foldl op zero) hperm]
  simp only [↓reduceIte, Except.ok.injEq]
  have hflat : (ranges.map (fun r => (r.slice xs).map f)).flatten = xs.map f := by
    have h1 : (ranges.map (fun r => (r.slice xs).map f)).flatten =
        ((ranges.map (fun r => r.slice xs)).flatten).map f := by
      rw [List.map_flatten, List.map_map]
      rfl
    rw [h1, partition_flatten_slices hpart]
  have hfold := foldl_flatten_monoid op zero hassoc hleft hright
    (ranges.map (fun r => (r.slice xs).map f))
  rw [hflat, List.map_map] at hfold
  exact hfold.symm

/-- Direct corollary of `assoc_reduce_refines_serial` for `splitBalanced` across EVERY
    worker count `w ≥ 1` (including `w = 1`, uneven splits, and `w > xs.length`). -/
theorem assoc_reduce_splitBalanced_refines_serial {α β : Type}
    (op : β → β → β) (zero : β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hleft : ∀ a, op zero a = a)
    (hright : ∀ a, op a zero = a)
    (f : α → β) (xs : List α) (w : Nat) (hw : 1 ≤ w)
    {results : List (ChunkResult β)}
    (hperm : List.Perm results
      (mkHonestChunks (splitBalanced xs.length w)
        (fun r => ((r.slice xs).map f).foldl op zero))) :
    gatherReduceChunks (splitBalanced xs.length w) results op zero =
      .ok ((xs.map f).foldl op zero) :=
  assoc_reduce_refines_serial op zero hassoc hleft hright f xs (splitBalanced xs.length w)
    (splitBalanced_complete_disjoint xs.length w hw) hperm

private theorem foldl_perm_comm_assoc {β : Type} (op : β → β → β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a)
    {xs ys : List β} (hperm : List.Perm xs ys) (acc : β) :
    xs.foldl op acc = ys.foldl op acc := by
  induction hperm generalizing acc with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (op acc x)
  | swap x y rest =>
    simp only [List.foldl_cons]
    have hsw : op (op acc y) x = op (op acc x) y := by
      rw [hassoc acc y x, hcomm y x, ← hassoc acc x y]
    rw [hsw]
  | trans _ _ ih1 ih2 =>
    exact (ih1 acc).trans (ih2 acc)

/-- Mode 3 Theorem 3 (`comm_assoc_reduce_schedule_indep`):
    When `op` is ALSO commutative, folding chunk reductions directly in ANY arrival
    schedule order `arrivalOrder` (without even sorting by `chunkIdx` first!) equals
    the unsplit serial fold `(xs.map f).foldl op zero`. -/
theorem comm_assoc_reduce_schedule_indep {α β : Type}
    (op : β → β → β) (zero : β)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a)
    (hleft : ∀ a, op zero a = a)
    (hright : ∀ a, op a zero = a)
    (f : α → β) (xs : List α) (ranges : List IndexRange)
    (hpart : PartitionCompleteDisjoint xs.length ranges)
    (arrivalOrder : List β)
    (hperm : List.Perm arrivalOrder
      (ranges.map (fun r => ((r.slice xs).map f).foldl op zero))) :
    arrivalOrder.foldl op zero = (xs.map f).foldl op zero := by
  rw [foldl_perm_comm_assoc op hassoc hcomm hperm zero]
  have hflat : (ranges.map (fun r => (r.slice xs).map f)).flatten = xs.map f := by
    have h1 : (ranges.map (fun r => (r.slice xs).map f)).flatten =
        ((ranges.map (fun r => r.slice xs)).flatten).map f := by
      rw [List.map_flatten, List.map_map]
      rfl
    rw [h1, partition_flatten_slices hpart]
  have hfold := foldl_flatten_monoid op zero hassoc hleft hright
    (ranges.map (fun r => (r.slice xs).map f))
  rw [hflat, List.map_map] at hfold
  exact hfold.symm

private theorem collectVerifiedChunksAux_error_of_bad_slot {β : Type}
    (results : List (ChunkResult β)) (startIdx : Nat) (suf : List IndexRange)
    {k : Nat} (hk : k < suf.length)
    (herr : ∃ e, extractUniqueChunk (startIdx + k) (suf[k]) results = .error e) :
    ∃ e, collectVerifiedChunksAux results startIdx suf = .error e := by
  induction suf generalizing startIdx k with
  | nil => cases hk
  | cons r rest ih =>
    cases k with
    | zero =>
      obtain ⟨e, he⟩ := herr
      simp only [Nat.add_zero, List.getElem_cons_zero] at he
      exact ⟨e, by simp [collectVerifiedChunksAux, he]⟩
    | succ k' =>
      unfold collectVerifiedChunksAux
      cases h0 : extractUniqueChunk startIdx r results with
      | error e0 => exact ⟨e0, rfl⟩
      | ok p0 =>
        have hstep : startIdx + 1 + k' = startIdx + (k' + 1) := by omega
        obtain ⟨e, he⟩ := herr
        simp only [List.getElem_cons_succ, ← hstep] at he
        obtain ⟨er, her⟩ := ih (startIdx + 1) (by simp at hk; omega) ⟨e, he⟩
        exact ⟨er, by simp [her]⟩

/-- Mode 3 Theorem 4 (`split_join_gap_or_fail_no_partial`):
    A missing chunk, duplicate chunk, mismatched chunk range, failed `joinCheck`, or
    stray out-of-range chunk ALWAYS yields `.error _` with ZERO partial result. -/
theorem split_join_gap_or_fail_no_partial {β : Type}
    (ranges : List IndexRange) (results : List (ChunkResult β)) :
    -- (a) Missing chunk -> error
    ((∃ i, i < ranges.length ∧ results.filter (fun c => c.chunkIdx == i) = []) →
      ∀ vals, collectVerifiedChunks ranges results ≠ .ok vals) ∧
    -- (b) Duplicate chunk -> error
    ((∃ i, i < ranges.length ∧ 2 ≤ (results.filter (fun c => c.chunkIdx == i)).length) →
      ∀ vals, collectVerifiedChunks ranges results ≠ .ok vals) ∧
    -- (c) Mismatched chunk range -> error
    ((∃ (i : Nat) (hi : i < ranges.length) (c : ChunkResult β),
        results.filter (fun c => c.chunkIdx == i) = [c] ∧ c.range ≠ ranges[i]) →
      ∀ vals, collectVerifiedChunks ranges results ≠ .ok vals) ∧
    -- (d) Failed joinCheck -> error in gatherReduceChunks
    (∀ (op : β → β → β) (zero : β) (joinCheck : β → Bool),
      (∀ acc, joinCheck acc = false) →
      ∀ out, gatherReduceChunks ranges results op zero joinCheck ≠ .ok out) ∧
    -- (e) Stray out-of-range chunk -> error
    ((∃ c ∈ results, ranges.length ≤ c.chunkIdx) →
      ∀ vals, collectVerifiedChunks ranges results ≠ .ok vals) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, hi, hnil⟩ vals hok
    unfold collectVerifiedChunks at hok
    cases hc : checkNoExtraChunks ranges.length results with
    | error _ => simp [hc] at hok
    | ok _ =>
      rw [hc] at hok
      have hextr : extractUniqueChunk (0 + i) (ranges[i]) results = .error (.missingChunk i) := by
        simp [extractUniqueChunk, hnil]
      obtain ⟨e, he⟩ := collectVerifiedChunksAux_error_of_bad_slot results 0 ranges hi ⟨_, hextr⟩
      rw [he] at hok
      cases hok
  · rintro ⟨i, hi, hdup⟩ vals hok
    unfold collectVerifiedChunks at hok
    cases hc : checkNoExtraChunks ranges.length results with
    | error _ => simp [hc] at hok
    | ok _ =>
      rw [hc] at hok
      have hextr : ∃ e, extractUniqueChunk (0 + i) (ranges[i]) results = .error e := by
        unfold extractUniqueChunk
        cases hf : results.filter (fun c => c.chunkIdx == 0 + i) with
        | nil =>
          simp only [Nat.zero_add] at hf
          rw [hf] at hdup; simp at hdup
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [Nat.zero_add] at hf
            rw [hf] at hdup; simp at hdup
          | cons b rest' => exact ⟨.duplicateChunk (0 + i), rfl⟩
      obtain ⟨e, he⟩ := collectVerifiedChunksAux_error_of_bad_slot results 0 ranges hi hextr
      rw [he] at hok
      cases hok
  · rintro ⟨i, hi, c, hsing, hne⟩ vals hok
    unfold collectVerifiedChunks at hok
    cases hc : checkNoExtraChunks ranges.length results with
    | error _ => simp [hc] at hok
    | ok _ =>
      rw [hc] at hok
      have hbeq : (c.range == ranges[i]) = false := beq_false_of_ne hne
      have hextr : extractUniqueChunk (0 + i) (ranges[i]) results =
          .error (.mismatchedRange i (ranges[i]) c.range) := by
        simp [extractUniqueChunk, hsing, hbeq]
      obtain ⟨e, he⟩ := collectVerifiedChunksAux_error_of_bad_slot results 0 ranges hi ⟨_, hextr⟩
      rw [he] at hok
      cases hok
  · intro op zero joinCheck hfail out hok
    unfold gatherReduceChunks at hok
    cases hc : collectVerifiedChunks ranges results with
    | error _ => simp [hc] at hok
    | ok ps =>
      rw [hc] at hok
      simp [hfail] at hok
  · rintro ⟨c, hcMem, hge⟩ vals hok
    unfold collectVerifiedChunks checkNoExtraChunks at hok
    have hpred : decide (ranges.length ≤ c.chunkIdx) = true := decide_eq_true hge
    obtain ⟨y, hyFind, _, _⟩ :=
      find?_some_of_mem (p := fun c : ChunkResult β => decide (ranges.length ≤ c.chunkIdx)) hcMem hpred
    simp [hyFind] at hok

/-! ### Direct Instantiation on Contract D Workloads (`feature_mask_batch` & `dot_u16`) -/

/-- Exact Contract D `U32` feature-mask predicate: `(required & available) == required`. -/
def featureMaskEval (available : BitVec 32) (required : BitVec 32) : Bool :=
  (required &&& available) == required

/-- Serial specification of ordered `U32` feature-mask batch evaluation. -/
def featureMaskBatchSerial (available : BitVec 32) (reqs : List (BitVec 32)) : List Bool :=
  reqs.map (featureMaskEval available)

/-- Verified Mode 3 theorem for ordered `U32` feature-mask batch:
    For EVERY `w ≥ 1` (including `w = 1`, uneven splits, and `w > reqs.length`) and EVERY
    arbitrary worker completion permutation, parallel split -> worker -> ordered gather
    equals `featureMaskBatchSerial`. -/
theorem feature_mask_batch_parallel_refines_serial
    (available : BitVec 32) (reqs : List (BitVec 32)) (w : Nat) (hw : 1 ≤ w)
    {results : List (ChunkResult (List Bool))}
    (hperm : List.Perm results
      (mkHonestChunks (splitBalanced reqs.length w)
        (fun r => (r.slice reqs).map (featureMaskEval available)))) :
    gatherOrderedChunks (splitBalanced reqs.length w) results =
      .ok (featureMaskBatchSerial available reqs) :=
  ordered_gather_splitBalanced_refines_serial (featureMaskEval available) reqs w hw hperm

/-- Widened exact `U16 × U16 -> U64` element product. -/
def dotU16Pair (p : BitVec 16 × BitVec 16) : BitVec 64 :=
  BitVec.ofNat 64 (p.1.toNat * p.2.toNat)

/-- Exact mathematical `Nat` dot-product sum over `U16` pairs. -/
def dotU16Nat (pairs : List (BitVec 16 × BitVec 16)) : Nat :=
  (pairs.map (fun p => p.1.toNat * p.2.toNat)).foldl (· + ·) 0

/-- Serial `U64` dot-product specification over bounded `U16` input pairs. -/
def dotU16Serial (pairs : List (BitVec 16 × BitVec 16)) : BitVec 64 :=
  (pairs.map dotU16Pair).foldl (· + ·) 0#64

private theorem bv16_mul_lt_two_pow_32 (a b : BitVec 16) :
    a.toNat * b.toNat < 2 ^ 32 := by
  have ha : a.toNat ≤ 65535 := by
    have := a.isLt; omega
  have hb : b.toNat ≤ 65535 := by
    have := b.isLt; omega
  have hmul : a.toNat * b.toNat ≤ 65535 * 65535 := Nat.mul_le_mul ha hb
  omega

private theorem foldl_nat_add_shift (acc : Nat) (xs : List Nat) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 :=
  foldl_shift_monoid (· + ·) 0 Nat.add_assoc Nat.zero_add Nat.add_zero acc xs

private theorem foldl_bv64_add_toNat_aux (acc : BitVec 64) (xs : List Nat)
    (hbound : acc.toNat + xs.foldl (· + ·) 0 < 2 ^ 64) :
    ((xs.map (BitVec.ofNat 64)).foldl (· + ·) acc).toNat =
      acc.toNat + xs.foldl (· + ·) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add] at hbound ⊢
    rw [foldl_nat_add_shift x rest] at hbound ⊢
    have hxLt : x < 2 ^ 64 := by omega
    have haccNext : (acc + BitVec.ofNat 64 x).toNat = acc.toNat + x := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hxMod : x % 2 ^ 64 = x := Nat.mod_eq_of_lt hxLt
      rw [hxMod]
      exact Nat.mod_eq_of_lt (by omega)
    have hnextBound : (acc + BitVec.ofNat 64 x).toNat + rest.foldl (· + ·) 0 < 2 ^ 64 := by
      rw [haccNext]; omega
    rw [ih (acc + BitVec.ofNat 64 x) hnextBound, haccNext]
    omega

/-- Exact overflow-freedom bound: for ANY list of `≤ 2^32` pairs of `U16` inputs, the
    exact mathematical dot-product sum is strictly `< 2^64`. -/
theorem dotU16Nat_lt_two_pow_64 (pairs : List (BitVec 16 × BitVec 16))
    (hlen : pairs.length ≤ 2 ^ 32) :
    dotU16Nat pairs < 2 ^ 64 := by
  unfold dotU16Nat
  suffices h : ∀ (ps : List (BitVec 16 × BitVec 16)),
      (ps.map (fun p => p.1.toNat * p.2.toNat)).foldl (· + ·) 0 ≤ ps.length * (2 ^ 32 - 1) by
    have h1 := h pairs
    have h2 : pairs.length * (2 ^ 32 - 1) ≤ 2 ^ 32 * (2 ^ 32 - 1) :=
      Nat.mul_le_mul_right (2 ^ 32 - 1) hlen
    omega
  intro ps
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
    rw [foldl_nat_add_shift]
    have hp : p.1.toNat * p.2.toNat ≤ 2 ^ 32 - 1 := by
      have := bv16_mul_lt_two_pow_32 p.1 p.2
      omega
    omega

/-- Exact `U64` non-overflow theorem: `dotU16Serial` equals the exact mathematical sum
    `dotU16Nat` with zero modular wrap for all `pairs.length ≤ 2^32`. -/
theorem dotU16Serial_no_overflow (pairs : List (BitVec 16 × BitVec 16))
    (hlen : pairs.length ≤ 2 ^ 32) :
    (dotU16Serial pairs).toNat = dotU16Nat pairs := by
  unfold dotU16Serial dotU16Nat dotU16Pair
  have hmap : pairs.map (fun p => BitVec.ofNat 64 (p.1.toNat * p.2.toNat)) =
      (pairs.map (fun p => p.1.toNat * p.2.toNat)).map (BitVec.ofNat 64) := by
    rw [List.map_map]; rfl
  rw [hmap]
  have hbound : (0#64 : BitVec 64).toNat +
      (pairs.map (fun p => p.1.toNat * p.2.toNat)).foldl (· + ·) 0 < 2 ^ 64 := by
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]
    exact dotU16Nat_lt_two_pow_64 pairs hlen
  have h := foldl_bv64_add_toNat_aux 0#64 (pairs.map (fun p => p.1.toNat * p.2.toNat)) hbound
  simpa using h

/-- Verified Mode 3 theorem for exact `U16 -> U64` dot-product parallel split/reduce/join:
    For EVERY `w ≥ 1` (including `w = 1`, uneven splits, and `w > pairs.length`), EVERY
    `pairs` with `pairs.length ≤ 2^32`, and EVERY worker completion permutation, parallel
    reduction equals `dotU16Serial pairs` AND satisfies exact non-overflowing `Nat` equality! -/
theorem dot_u16_parallel_refines_serial
    (pairs : List (BitVec 16 × BitVec 16)) (hlen : pairs.length ≤ 2 ^ 32)
    (w : Nat) (hw : 1 ≤ w)
    {results : List (ChunkResult (BitVec 64))}
    (hperm : List.Perm results
      (mkHonestChunks (splitBalanced pairs.length w)
        (fun r => ((r.slice pairs).map dotU16Pair).foldl (· + ·) 0#64))) :
    gatherReduceChunks (splitBalanced pairs.length w) results (· + ·) 0#64 =
      .ok (dotU16Serial pairs) ∧
    (dotU16Serial pairs).toNat = dotU16Nat pairs := by
  refine ⟨?_, dotU16Serial_no_overflow pairs hlen⟩
  exact assoc_reduce_splitBalanced_refines_serial (· + ·) 0#64
    BitVec.add_assoc BitVec.zero_add BitVec.add_zero
    dotU16Pair pairs w hw hperm

/-- Arrival-order schedule independence for `dot_u16` (using commutativity of `BitVec 64`
    addition): reducing chunk sums in ANY arrival order yields the exact `dotU16Serial`. -/
theorem dot_u16_schedule_indep
    (pairs : List (BitVec 16 × BitVec 16)) (w : Nat) (hw : 1 ≤ w)
    (arrivalOrder : List (BitVec 64))
    (hperm : List.Perm arrivalOrder
      ((splitBalanced pairs.length w).map
        (fun r => ((r.slice pairs).map dotU16Pair).foldl (· + ·) 0#64))) :
    arrivalOrder.foldl (· + ·) 0#64 = dotU16Serial pairs :=
  comm_assoc_reduce_schedule_indep (· + ·) 0#64
    BitVec.add_assoc BitVec.add_comm BitVec.zero_add BitVec.add_zero
    dotU16Pair pairs (splitBalanced pairs.length w)
    (splitBalanced_complete_disjoint pairs.length w hw) arrivalOrder hperm

/-! ============================================================================
    5. Resource Composition Laws (`WorkSpanBound`, `AggregateMemBound`)
    ============================================================================ -/

/-- Composed work/span execution cost profile for one invocation at worker count `w`. -/
structure WorkSpanProfile where
  splitWork  : Nat
  splitSpan  : Nat
  workerWork : List Nat
  workerSpan : List Nat
  joinWork   : Nat
  joinSpan   : Nat
  deriving DecidableEq, BEq, Repr

/-- Total composed work: `W_total = splitWork + Σ workerWork + joinWork`. -/
def WorkSpanProfile.totalWork (p : WorkSpanProfile) : Nat :=
  p.splitWork + listSum p.workerWork + p.joinWork

/-- Total composed span: `S_total = splitSpan + max workerSpan + joinSpan`. -/
def WorkSpanProfile.totalSpan (p : WorkSpanProfile) : Nat :=
  p.splitSpan + listMax p.workerSpan + p.joinSpan

/-- Declared work/span budget certificate for a plan across `[minWorkers, maxWorkers]`. -/
structure WorkSpanBound where
  minWorkers       : Nat
  maxWorkers       : Nat
  splitWorkCap     : Nat
  splitSpanCap     : Nat
  perWorkerWorkCap : Nat
  perWorkerSpanCap : Nat
  joinWorkCap      : Nat
  joinSpanCap      : Nat
  totalWorkCap     : Nat
  totalSpanCap     : Nat
  workerRangeValid : 1 ≤ minWorkers ∧ minWorkers ≤ maxWorkers
  workCapValid     : splitWorkCap + maxWorkers * perWorkerWorkCap + joinWorkCap ≤ totalWorkCap
  spanCapValid     : splitSpanCap + perWorkerSpanCap + joinSpanCap ≤ totalSpanCap

/-- Composed work/span theorem (`work_span_within_cap`):
    For EVERY worker count `w ∈ [minWorkers, maxWorkers]` and EVERY execution profile
    whose components stay within their per-stage caps, BOTH `totalWork ≤ totalWorkCap`
    AND `totalSpan ≤ totalSpanCap` hold! -/
theorem work_span_within_cap (b : WorkSpanBound) (p : WorkSpanProfile) (w : Nat)
    (hwRange : b.minWorkers ≤ w ∧ w ≤ b.maxWorkers)
    (hLenW : p.workerWork.length = w)
    (hSplitW : p.splitWork ≤ b.splitWorkCap)
    (hSplitS : p.splitSpan ≤ b.splitSpanCap)
    (hWorkerW : ∀ x ∈ p.workerWork, x ≤ b.perWorkerWorkCap)
    (hWorkerS : ∀ x ∈ p.workerSpan, x ≤ b.perWorkerSpanCap)
    (hJoinW : p.joinWork ≤ b.joinWorkCap)
    (hJoinS : p.joinSpan ≤ b.joinSpanCap) :
    p.totalWork ≤ b.totalWorkCap ∧ p.totalSpan ≤ b.totalSpanCap := by
  unfold WorkSpanProfile.totalWork WorkSpanProfile.totalSpan
  have hsum : listSum p.workerWork ≤ w * b.perWorkerWorkCap := by
    rw [← hLenW]
    exact listSum_le_mul_of_all_le p.workerWork b.perWorkerWorkCap hWorkerW
  have hmul : w * b.perWorkerWorkCap ≤ b.maxWorkers * b.perWorkerWorkCap :=
    Nat.mul_le_mul_right b.perWorkerWorkCap hwRange.2
  have hmax : listMax p.workerSpan ≤ b.perWorkerSpanCap :=
    listMax_le_of_all_le p.workerSpan b.perWorkerSpanCap hWorkerS
  have hWCap := b.workCapValid
  have hSCap := b.spanCapValid
  constructor <;> omega

/-- Span never exceeds work whenever each stage's span is bounded by its work. -/
theorem totalSpan_le_totalWork (p : WorkSpanProfile)
    (hLen : p.workerSpan.length = p.workerWork.length)
    (hSplit : p.splitSpan ≤ p.splitWork)
    (hWorker : ∀ i (hs : i < p.workerSpan.length) (hw : i < p.workerWork.length),
      p.workerSpan[i] ≤ p.workerWork[i])
    (hJoin : p.joinSpan ≤ p.joinWork) :
    p.totalSpan ≤ p.totalWork := by
  unfold WorkSpanProfile.totalSpan WorkSpanProfile.totalWork
  have h1 : listMax p.workerSpan ≤ listMax p.workerWork :=
    listMax_le_of_pointwise hLen hWorker
  have h2 : listMax p.workerWork ≤ listSum p.workerWork :=
    listMax_le_listSum p.workerWork
  omega

/-- Aggregate memory & message-byte budget certificate across `[minWorkers, maxWorkers]`:
    - `M_total(w) = hostOverhead + w * workerMem + joinMem`
    - `B_total(w) = splitMsgBytes + w * perWorkerMsgBytes + joinMsgBytes`. -/
structure AggregateMemBound where
  minWorkers        : Nat
  maxWorkers        : Nat
  hostOverhead      : Nat
  workerMem         : Nat
  joinMem           : Nat
  memCap            : Nat
  splitMsgBytes     : Nat
  perWorkerMsgBytes : Nat
  joinMsgBytes      : Nat
  msgBytesCap       : Nat
  workerRangeValid  : 1 ≤ minWorkers ∧ minWorkers ≤ maxWorkers
  memCapValid       : hostOverhead + maxWorkers * workerMem + joinMem ≤ memCap
  msgCapValid       : splitMsgBytes + maxWorkers * perWorkerMsgBytes + joinMsgBytes ≤ msgBytesCap

/-- Aggregate memory footprint at worker count `w`. -/
def AggregateMemBound.totalMem (b : AggregateMemBound) (w : Nat) : Nat :=
  b.hostOverhead + w * b.workerMem + b.joinMem

/-- Aggregate message bytes across host/workers/join at worker count `w`. -/
def AggregateMemBound.totalMsgBytes (b : AggregateMemBound) (w : Nat) : Nat :=
  b.splitMsgBytes + w * b.perWorkerMsgBytes + b.joinMsgBytes

/-- Monotonicity of aggregate memory and message bytes in worker count `w`. -/
theorem aggregate_mem_msg_mono (b : AggregateMemBound) {w1 w2 : Nat} (hle : w1 ≤ w2) :
    b.totalMem w1 ≤ b.totalMem w2 ∧ b.totalMsgBytes w1 ≤ b.totalMsgBytes w2 := by
  unfold AggregateMemBound.totalMem AggregateMemBound.totalMsgBytes
  have hm1 : w1 * b.workerMem ≤ w2 * b.workerMem := Nat.mul_le_mul_right b.workerMem hle
  have hm2 : w1 * b.perWorkerMsgBytes ≤ w2 * b.perWorkerMsgBytes :=
    Nat.mul_le_mul_right b.perWorkerMsgBytes hle
  constructor <;> omega

/-- Aggregate memory & message-byte composition theorem (`aggregate_mem_and_msg_within_cap`):
    BOTH `M_total(w) ≤ memCap` AND `B_total(w) ≤ msgBytesCap` hold for EVERY admitted
    worker count `w ∈ [minWorkers, maxWorkers]`. -/
theorem aggregate_mem_and_msg_within_cap (b : AggregateMemBound) (w : Nat)
    (hwRange : b.minWorkers ≤ w ∧ w ≤ b.maxWorkers) :
    b.totalMem w ≤ b.memCap ∧ b.totalMsgBytes w ≤ b.msgBytesCap := by
  have ⟨hm, hb⟩ := aggregate_mem_msg_mono b hwRange.2
  exact ⟨Nat.le_trans hm b.memCapValid, Nat.le_trans hb b.msgCapValid⟩

/-- Full plan-node resource safety theorem: connects a plan node's declared caps
    (`workCap`, `spanCap`, `memCap`, `msgBytesCap`) to `WorkSpanBound` and
    `AggregateMemBound` across every admitted `w ∈ [node.minWorkers, node.maxWorkers]`. -/
theorem planNode_resources_within_caps (node : ExecutionPlanNode)
    (wsb : WorkSpanBound) (amb : AggregateMemBound)
    (hwsMin : wsb.minWorkers = node.minWorkers) (hwsMax : wsb.maxWorkers = node.maxWorkers)
    (hwsW : wsb.totalWorkCap ≤ node.workCap) (hwsS : wsb.totalSpanCap ≤ node.spanCap)
    (hambMin : amb.minWorkers = node.minWorkers) (hambMax : amb.maxWorkers = node.maxWorkers)
    (hambM : amb.memCap ≤ node.memCap) (hambB : amb.msgBytesCap ≤ node.msgBytesCap)
    (p : WorkSpanProfile) (w : Nat)
    (hwRange : node.minWorkers ≤ w ∧ w ≤ node.maxWorkers)
    (hLenW : p.workerWork.length = w)
    (hSplitW : p.splitWork ≤ wsb.splitWorkCap) (hSplitS : p.splitSpan ≤ wsb.splitSpanCap)
    (hWorkerW : ∀ x ∈ p.workerWork, x ≤ wsb.perWorkerWorkCap)
    (hWorkerS : ∀ x ∈ p.workerSpan, x ≤ wsb.perWorkerSpanCap)
    (hJoinW : p.joinWork ≤ wsb.joinWorkCap) (hJoinS : p.joinSpan ≤ wsb.joinSpanCap) :
    p.totalWork ≤ node.workCap ∧
    p.totalSpan ≤ node.spanCap ∧
    amb.totalMem w ≤ node.memCap ∧
    amb.totalMsgBytes w ≤ node.msgBytesCap := by
  have ⟨hW, hS⟩ := work_span_within_cap wsb p w
    ⟨hwsMin ▸ hwRange.1, hwsMax ▸ hwRange.2⟩
    hLenW hSplitW hSplitS hWorkerW hWorkerS hJoinW hJoinS
  have ⟨hM, hB⟩ := aggregate_mem_and_msg_within_cap amb w
    ⟨hambMin ▸ hwRange.1, hambMax ▸ hwRange.2⟩
  exact ⟨Nat.le_trans hW hwsW, Nat.le_trans hS hwsS,
         Nat.le_trans hM hambM, Nat.le_trans hB hambB⟩

end WrelaTargets.Domains.ParallelPlan
