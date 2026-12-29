/-
  WrelaCI.ParallelPlanTests: Live machine-checked positive & negative test suite for
  Tier 0B multicore execution plan composition semantics
  (`WrelaTargets.Domains.ParallelPlan`).

  Positive checked theorems:
  1. `pos_dot_u16_parallel_refinement`: exact `U16 -> U64` dot-product parallel
     split/reduce/join refinement across `W = 1, 2, 4`, uneven `N = 7, W = 4`, AND
     surplus worker slots `N = 2, W = 4` (`W > N`), including reversed worker completion
     schedules, commutative arrival-order fold, and overflow-free `Nat` equality.
  2. `pos_feature_mask_batch_parallel_refinement`: exact ordered `U32` feature-mask
     batch parallel split/gather refinement across arbitrary worker completion
     permutations, uneven `N = 5, W = 3`, and surplus slots `N = 2, W = 4`.
  3. `pos_independent_batch_mode1`: Mode 1 ordered batch gather restoring exact input
     order under reversed completion schedules, discarding stale/wrong-reqId duplicates,
     and rejecting atomically with zero partial publication on item cancellation.
  4. `pos_partitioned_kv_commute_and_serialize`: Mode 2 2-owner disjoint key-value
     service proving `DisjointStateAndEffectDomains`, disjoint-key commutation,
     strict same-key serialization (with non-vacuous order-sensitivity witness), and
     epoch-migration fencing.
  5. `pos_dag_and_resource_bounds`: concrete acyclic 2-level `ExecutionPlanDAG`
     satisfying `WellFormed`, `dag_acyclic`, `WorkSpanBound`, `AggregateMemBound`,
     and `planNode_resources_within_caps` across every `W ∈ [1, 4]`.

  Negative checked refutation theorems (`¬ ...`):
  1. `neg_plan_cycle`: self-referential 1-node plan AND 2-node mutual cycle both fail
     `ExecutionPlanDAG.WellFormed`.
  2. `neg_coverage_gap`: partition of `N = 5` missing element `2` violates
     `PartitionCompleteDisjoint`.
  3. `neg_overlapping_chunks`: overlapping chunk ranges violate
     `PartitionCompleteDisjoint` (single inclusion / pairwise disjointness).
  4. `neg_non_assoc_reduce`: non-associative operator (`Int` subtraction) fails
     parallel reduction equivalence on a concrete valid partition.
  5. `neg_cross_partition_effect`: unauthorized cross-partition effect violates
     `DisjointStateAndEffectDomains`, and cross-partition atomic multi-key tx fails
     `CanExecuteUnderSingleOwner`.
  6. `neg_stale_epoch_write`: stale epoch write (`reqEpoch < currentEpoch`) is strictly
     rejected by epoch fence with zero state change and zero emitted effects.
  7. `neg_future_epoch_write`: future epoch write (`currentEpoch < reqEpoch`) is strictly
     rejected by epoch fence with zero state change and zero emitted effects.
  8. `neg_mode1_conflicting_completions`: conflicting fresh completions (`[ceOk20, ceOk999]`
     and `[ceOk20, ceFail]`) fail closed with `.conflictingResult` and zero partial output.
  9. `neg_split_join_gap_dup_mismatch_rejected`: missing chunk, duplicate chunk,
     mismatched range, failing `joinCheck`, and stray out-of-range chunk all yield `.error`
     with zero partial result.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaTargets.Domains.ParallelPlan

namespace WrelaCI.ParallelPlanTests

open WrelaCore.Core.RelationalContract
open WrelaTargets.Domains.ParallelPlan

/-! ============================================================================
    POSITIVE #1: Exact `U16 -> U64` Dot-Product Parallel Split/Reduce/Join
                 (`W = 1, 2, 4`, uneven `N = 7, W = 4`, surplus `N = 2, W = 4`)
    ============================================================================ -/

def dotPairs7 : List (BitVec 16 × BitVec 16) :=
  [(10#16, 2#16), (3#16, 4#16), (5#16, 6#16), (7#16, 8#16),
   (9#16, 10#16), (11#16, 12#16), (13#16, 14#16)]

def dotPairs2 : List (BitVec 16 × BitVec 16) :=
  [(65535#16, 65535#16), (1000#16, 2000#16)]

/-- Concrete reversed-schedule chunk results for `dotPairs7` with `W = 4` (uneven 7/4). -/
def dot7W4Reversed : List (ChunkResult (BitVec 64)) :=
  (mkHonestChunks (splitBalanced dotPairs7.length 4)
    (fun r => ((r.slice dotPairs7).map dotU16Pair).foldl (· + ·) 0#64)).reverse

/-- Concrete reversed-schedule chunk results for `dotPairs2` with `W = 4` (`W > N`!). -/
def dot2W4Reversed : List (ChunkResult (BitVec 64)) :=
  (mkHonestChunks (splitBalanced dotPairs2.length 4)
    (fun r => ((r.slice dotPairs2).map dotU16Pair).foldl (· + ·) 0#64)).reverse

theorem pos_dot_u16_parallel_refinement :
    -- Universal refinement for W = 1, 2, 4 across all bounded inputs and worker permutations
    (∀ (pairs : List (BitVec 16 × BitVec 16)), pairs.length ≤ 2 ^ 32 →
      ∀ (w : Nat), (w = 1 ∨ w = 2 ∨ w = 4) →
      ∀ (results : List (ChunkResult (BitVec 64))),
        List.Perm results (mkHonestChunks (splitBalanced pairs.length w)
          (fun r => ((r.slice pairs).map dotU16Pair).foldl (· + ·) 0#64)) →
        gatherReduceChunks (splitBalanced pairs.length w) results (· + ·) 0#64 =
          .ok (dotU16Serial pairs) ∧
        (dotU16Serial pairs).toNat = dotU16Nat pairs) ∧
    -- Concrete uneven N = 7, W = 4 under reversed completion schedule
    (splitBalanced dotPairs7.length 4 =
      [{ start := 0, stop := 2 }, { start := 2, stop := 4 },
       { start := 4, stop := 6 }, { start := 6, stop := 7 }] ∧
     gatherReduceChunks (splitBalanced dotPairs7.length 4) dot7W4Reversed (· + ·) 0#64 =
       .ok 522#64 ∧
     dotU16Serial dotPairs7 = 522#64 ∧
     (dotU16Serial dotPairs7).toNat = dotU16Nat dotPairs7) ∧
    -- Concrete W > N (N = 2, W = 4): surplus slots 2 and 3 get empty ranges [2, 2)
    (splitBalanced dotPairs2.length 4 =
      [{ start := 0, stop := 1 }, { start := 1, stop := 2 },
       { start := 2, stop := 2 }, { start := 2, stop := 2 }] ∧
     gatherReduceChunks (splitBalanced dotPairs2.length 4) dot2W4Reversed (· + ·) 0#64 =
       .ok (dotU16Serial dotPairs2) ∧
     (dotU16Serial dotPairs2).toNat = 4296836225 ∧
     dotU16Nat dotPairs2 = 4296836225) ∧
    -- Schedule-independent arrival-order fold using commutativity of U64 addition
    ((dot7W4Reversed.map (·.payload)).foldl (· + ·) 0#64 = dotU16Serial dotPairs7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pairs hlen w hw results hperm
    have hw1 : 1 ≤ w := by rcases hw with rfl | rfl | rfl <;> omega
    exact dot_u16_parallel_refines_serial pairs hlen w hw1 hperm
  · refine ⟨by decide, ?_, by decide, dotU16Serial_no_overflow dotPairs7 (by decide)⟩
    have hperm : List.Perm dot7W4Reversed
        (mkHonestChunks (splitBalanced dotPairs7.length 4)
          (fun r => ((r.slice dotPairs7).map dotU16Pair).foldl (· + ·) 0#64)) :=
      List.reverse_perm _
    have href := (dot_u16_parallel_refines_serial dotPairs7 (by decide) 4 (by omega) hperm).1
    simpa [show dotU16Serial dotPairs7 = 522#64 by decide] using href
  · refine ⟨by decide, ?_, by decide, by decide⟩
    have hperm : List.Perm dot2W4Reversed
        (mkHonestChunks (splitBalanced dotPairs2.length 4)
          (fun r => ((r.slice dotPairs2).map dotU16Pair).foldl (· + ·) 0#64)) :=
      List.reverse_perm _
    exact (dot_u16_parallel_refines_serial dotPairs2 (by decide) 4 (by omega) hperm).1
  · have hrev : dot7W4Reversed.map (·.payload) =
        ((splitBalanced dotPairs7.length 4).map
          (fun r => ((r.slice dotPairs7).map dotU16Pair).foldl (· + ·) 0#64)).reverse := by
      decide
    rw [hrev]
    exact dot_u16_schedule_indep dotPairs7 4 (by omega) _ (List.reverse_perm _)

/-! ============================================================================
    POSITIVE #2: Exact Ordered `U32` Feature-Mask Batch Parallel Split/Gather
    ============================================================================ -/

def hostAvailMask : BitVec 32 := 0x0000000B#32  -- bits 0, 1, 3 set

def reqMasks5 : List (BitVec 32) :=
  [0x00000001#32, 0x00000004#32, 0x0000000B#32, 0x0000000A#32, 0x0000000F#32]

def reqMasks2 : List (BitVec 32) :=
  [0x00000009#32, 0x00000004#32]

theorem pos_feature_mask_batch_parallel_refinement :
    -- Universal ordered gather across ALL w >= 1 and ALL worker completion permutations
    (∀ (avail : BitVec 32) (reqs : List (BitVec 32)) (w : Nat), 1 ≤ w →
      ∀ (results : List (ChunkResult (List Bool))),
        List.Perm results (mkHonestChunks (splitBalanced reqs.length w)
          (fun r => (r.slice reqs).map (featureMaskEval avail))) →
        gatherOrderedChunks (splitBalanced reqs.length w) results =
          .ok (featureMaskBatchSerial avail reqs)) ∧
    -- Concrete uneven N = 5, W = 3 under reversed completion schedule
    (let honest := mkHonestChunks (splitBalanced reqMasks5.length 3)
       (fun r => (r.slice reqMasks5).map (featureMaskEval hostAvailMask))
     gatherOrderedChunks (splitBalanced reqMasks5.length 3) honest.reverse =
       .ok [true, false, true, true, false]) ∧
    -- Concrete surplus W > N (N = 2, W = 4) under reversed completion schedule
    (let honest := mkHonestChunks (splitBalanced reqMasks2.length 4)
       (fun r => (r.slice reqMasks2).map (featureMaskEval hostAvailMask))
     gatherOrderedChunks (splitBalanced reqMasks2.length 4) honest.reverse =
       .ok [true, false]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro avail reqs w hw results hperm
    exact feature_mask_batch_parallel_refines_serial avail reqs w hw hperm
  · dsimp only
    have h := feature_mask_batch_parallel_refines_serial hostAvailMask reqMasks5 3 (by omega)
      (List.reverse_perm _)
    simpa [show featureMaskBatchSerial hostAvailMask reqMasks5 = [true, false, true, true, false]
           by decide] using h
  · dsimp only
    have h := feature_mask_batch_parallel_refines_serial hostAvailMask reqMasks2 4 (by omega)
      (List.reverse_perm _)
    simpa [show featureMaskBatchSerial hostAvailMask reqMasks2 = [true, false]
           by decide] using h

/-! ============================================================================
    POSITIVE #3: Mode 1 — Independent Batch Gather, Stale Filtering, Atomic Reject
    ============================================================================ -/

def doubleBatchPlan : IndependentBatchPlan Nat Nat Unit where
  dom              := fun _ => True
  pureWorker       := fun x => .ok (x * 2)
  minWorkers       := 1
  maxWorkers       := 4
  maxRetries       := 2
  workerRangeValid := by omega

def batchItems3 : List (BatchItem Nat) :=
  [{ reqId := 100, origIdx := 0, attempt := 1, input := 10 },
   { reqId := 101, origIdx := 1, attempt := 2, input := 25 },
   { reqId := 102, origIdx := 2, attempt := 1, input := 7 }]

def batchCompletionsReversed : List (WorkerCompletion Nat Unit) :=
  [{ reqId := 102, origIdx := 2, attempt := 1, outcome := .ok 14 },
   { reqId := 101, origIdx := 1, attempt := 2, outcome := .ok 50 },
   { reqId := 100, origIdx := 0, attempt := 1, outcome := .ok 20 }]

def staleAndForeignCompletions : List (WorkerCompletion Nat Unit) :=
  -- Stale attempt (attempt = 0 instead of 1) with corrupted value 999
  [{ reqId := 100, origIdx := 0, attempt := 0, outcome := .ok 999 },
   -- Stale attempt (attempt = 1 instead of 2) carrying failed outcome
   { reqId := 101, origIdx := 1, attempt := 1, outcome := .cancelled },
   -- Foreign request ID 999
   { reqId := 999, origIdx := 0, attempt := 1, outcome := .ok 777 }]

def batchCompletionsWithCancel : List (WorkerCompletion Nat Unit) :=
  [{ reqId := 100, origIdx := 0, attempt := 1, outcome := .ok 20 },
   { reqId := 101, origIdx := 1, attempt := 2, outcome := .cancelled },
   { reqId := 102, origIdx := 2, attempt := 1, outcome := .ok 14 }]

theorem pos_independent_batch_mode1 :
    -- Reversed completion order restores exact input order [20, 50, 14]
    gatherBatch batchItems3 batchCompletionsReversed = .ok [20, 50, 14] ∧
    -- Prepending or appending stale/foreign completions leaves result identical
    gatherBatch batchItems3 (staleAndForeignCompletions ++ batchCompletionsReversed) =
      .ok [20, 50, 14] ∧
    gatherBatch batchItems3 (batchCompletionsReversed ++ staleAndForeignCompletions) =
      .ok [20, 50, 14] ∧
    -- Cancelling item 1 rejects atomically with zero partial publication
    (∀ vals, gatherBatch batchItems3 batchCompletionsWithCancel ≠ .ok vals) := by
  have hstale : ∀ e ∈ staleAndForeignCompletions, ∀ it ∈ batchItems3,
      isFreshCompletion it e = true →
      ∃ c ∈ batchCompletionsReversed, isFreshCompletion it c = true ∧ c.outcome = e.outcome := by
    intro e he it hit hf
    simp only [staleAndForeignCompletions, batchItems3, List.mem_cons, List.not_mem_nil,
               or_false] at he hit
    rcases he with rfl | rfl | rfl <;> rcases hit with rfl | rfl | rfl <;>
      simp [isFreshCompletion] at hf
  have hcons : ConsistentFresh batchItems3 batchCompletionsReversed := by
    intro it hit c1 hc1 c2 hc2 hf1 hf2
    simp only [batchItems3, batchCompletionsReversed, List.mem_cons, List.not_mem_nil,
               or_false] at hit hc1 hc2
    rcases hit with rfl | rfl | rfl <;>
      rcases hc1 with rfl | rfl | rfl <;>
      rcases hc2 with rfl | rfl | rfl <;>
      simp [isFreshCompletion] at hf1 hf2 ⊢
  have hnoStale := independent_batch_no_stale_dup batchItems3 batchCompletionsReversed
    staleAndForeignCompletions hstale hcons
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hnoStale.1]; rfl
  · rw [hnoStale.2]; rfl
  · apply independent_batch_no_partial_commit
    refine ⟨{ reqId := 101, origIdx := 1, attempt := 2, input := 25 },
            by simp [batchItems3], Or.inr (Or.inl ?_)⟩
    exact ⟨{ reqId := 101, origIdx := 1, attempt := 2, outcome := .cancelled },
           by simp [batchCompletionsWithCancel], by decide, fun _ h => by cases h⟩

/-! ============================================================================
    POSITIVE #4: Mode 2 — Partitioned 2-Owner Disjoint Key-Value Service
    ============================================================================ -/

/-- Simple 2-owner partitioned KV store: even keys owned by `false`, odd keys by `true`. -/
inductive KvReq where
  | put (val : Nat)
  | get
  deriving DecidableEq, Repr

structure KvEffect where
  targetPartition : Bool
  key             : Nat
  writtenVal      : Nat
  deriving DecidableEq, Repr

def kvOwner (k : Nat) : Bool := decide (k % 2 = 1)

def kvPartitionedPlan : PartitionedOwnerPlan Nat Bool (Nat → Nat) KvReq Nat Unit KvEffect where
  ownerOf        := kvOwner
  effectDomainOf := fun e => e.targetPartition
  stepPartition  := fun p st k req =>
    match req with
    | .put v =>
      (fun j => if j = k then v else st j, .ok v,
       [{ targetPartition := p, key := k, writtenVal := v }])
    | .get =>
      (st, .ok (st k), [])

def kvInitState : PartitionedState Bool (Nat → Nat) :=
  ⟨fun _ => { state := fun _ => 0, epoch := 1 }⟩

theorem kvPartitionedPlan_disjoint_domains :
    DisjointStateAndEffectDomains kvPartitionedPlan := by
  intro p ps k req _
  cases req with
  | put v =>
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [kvPartitionedPlan, List.mem_singleton] at he
      subst he
      rfl
    · intro err herr
      simp [kvPartitionedPlan] at herr
  | get =>
    refine ⟨?_, ?_⟩
    · intro e he
      simp [kvPartitionedPlan] at he
    · intro err herr
      simp [kvPartitionedPlan] at herr

theorem pos_partitioned_kv_commute_and_serialize :
    -- 1. Disjoint state & effect/durability domains hold
    DisjointStateAndEffectDomains kvPartitionedPlan ∧
    -- 2. Disjoint-partition updates (key 0 vs key 1) commute identically
    (let r0 : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 42 }
     let r1 : PartitionedReq Nat KvReq := { key := 1, reqEpoch := 1, payload := .put 99 }
     let res12_a := applyPartitionedReq kvPartitionedPlan kvInitState r0
     let res12_b := applyPartitionedReq kvPartitionedPlan res12_a.1 r1
     let res21_a := applyPartitionedReq kvPartitionedPlan kvInitState r1
     let res21_b := applyPartitionedReq kvPartitionedPlan res21_a.1 r0
     res12_b.1 = res21_b.1 ∧
     res12_a.2 = res21_b.2 ∧
     res12_b.2 = res21_a.2 ∧
     (res12_b.1.slots false).state 0 = 42 ∧
     (res12_b.1.slots true).state 1 = 99) ∧
    -- 3. Same-key updates remain strictly serialized in arrival order (non-vacuous: order matters!)
    (let rA : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 10 }
     let rB : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 20 }
     let stAB := (runPartitionedTrace kvPartitionedPlan kvInitState [rA, rB]).1
     let stBA := (runPartitionedTrace kvPartitionedPlan kvInitState [rB, rA]).1
     (stAB.slots false).state 0 = 20 ∧
     (stBA.slots false).state 0 = 10 ∧
     (stAB.slots false).state 0 ≠ (stBA.slots false).state 0) := by
  refine ⟨kvPartitionedPlan_disjoint_domains, ?_, ?_⟩
  · dsimp only
    have hdisj : kvPartitionedPlan.ownerOf 0 ≠ kvPartitionedPlan.ownerOf 1 := by decide
    have ⟨h1, h2, h3⟩ := partitioned_disjoint_commute kvPartitionedPlan kvInitState
      { key := 0, reqEpoch := 1, payload := .put 42 }
      { key := 1, reqEpoch := 1, payload := .put 99 } hdisj
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rfl
    · rfl
  · refine ⟨rfl, rfl, by decide⟩

/-! ============================================================================
    POSITIVE #5: Acyclic ExecutionPlanDAG + Work/Span & Aggregate Memory Bounds
    ============================================================================ -/

def wasmSimdProfile : TargetAbiProfile where
  targetArch        := "wasm32"
  isaProfile        := "wasm_simd128"
  memoryMode        := "private"
  abiSchemaId       := "wrela.abi.dot_u16"
  observationPolicy := "wasm_obs"

def serialLeafNode : ExecutionPlanNode where
  planId      := 1
  kind        := .serial
  rank        := 0
  deps        := []
  components  := { splitDigest := none, workerDigest := "sha256:dot_worker", joinDigest := none }
  profile     := wasmSimdProfile
  minWorkers  := 1
  maxWorkers  := 1
  maxRetries  := 0
  workCap     := 10000
  spanCap     := 10000
  memCap      := 16777216
  msgBytesCap := 65536

def parallelDotNode : ExecutionPlanNode where
  planId      := 2
  kind        := .splitWorkerJoin
  rank        := 1
  deps        := [1]
  components  := { splitDigest := some "sha256:split_balanced",
                   workerDigest := "sha256:dot_worker",
                   joinDigest := some "sha256:join_u64_sum" }
  profile     := wasmSimdProfile
  minWorkers  := 1
  maxWorkers  := 4
  maxRetries  := 2
  workCap     := 20000
  spanCap     := 6000
  memCap      := 68000000
  msgBytesCap := 262144

def validDotDag : ExecutionPlanDAG where
  nodes := [serialLeafNode, parallelDotNode]

def dotWorkSpanBound : WorkSpanBound where
  minWorkers       := 1
  maxWorkers       := 4
  splitWorkCap     := 500
  splitSpanCap     := 500
  perWorkerWorkCap := 4500
  perWorkerSpanCap := 4500
  joinWorkCap      := 500
  joinSpanCap      := 500
  totalWorkCap     := 19000
  totalSpanCap     := 5500
  workerRangeValid := by omega
  workCapValid     := by omega
  spanCapValid     := by omega

def dotAggregateMemBound : AggregateMemBound where
  minWorkers        := 1
  maxWorkers        := 4
  hostOverhead      := 524288
  workerMem         := 16777216
  joinMem           := 262144
  memCap            := 67895296
  splitMsgBytes     := 4096
  perWorkerMsgBytes := 32768
  joinMsgBytes      := 4096
  msgBytesCap       := 139264
  workerRangeValid  := by omega
  memCapValid       := by omega
  msgCapValid       := by omega

theorem validDotDag_wellFormed : validDotDag.WellFormed where
  uniqueIds := by decide
  workerRangeValid := by
    intro n hn
    simp only [validDotDag, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> simp [serialLeafNode, parallelDotNode]
  workerDigestNonEmpty := by
    intro n hn
    simp only [validDotDag, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  serialBaseCase := by
    intro n hn hser
    simp only [validDotDag, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · simp [serialLeafNode]
    · cases hser
  compositeBindings := by
    intro n hn hne
    simp only [validDotDag, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨by decide, fun _ => ⟨⟨"sha256:split_balanced", rfl, by decide⟩,
                                   ⟨"sha256:join_u64_sum", rfl, by decide⟩⟩⟩
  depsValid := by
    intro n hn depId hdep
    simp only [validDotDag, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · simp [serialLeafNode] at hdep
    · simp only [parallelDotNode, List.mem_singleton] at hdep
      subst hdep
      exact ⟨serialLeafNode, List.Mem.head _, rfl, by decide, rfl⟩

theorem pos_dag_and_resource_bounds :
    validDotDag.WellFormed ∧
    (∀ pid, ¬ DependsTrans validDotDag pid pid) ∧
    (∀ w, 1 ≤ w → w ≤ 4 →
      dotAggregateMemBound.totalMem w ≤ parallelDotNode.memCap ∧
      dotAggregateMemBound.totalMsgBytes w ≤ parallelDotNode.msgBytesCap) ∧
    (∀ (p : WorkSpanProfile) (w : Nat),
      1 ≤ w → w ≤ 4 →
      p.workerWork.length = w →
      p.splitWork ≤ 500 → p.splitSpan ≤ 500 →
      (∀ x ∈ p.workerWork, x ≤ 4500) →
      (∀ x ∈ p.workerSpan, x ≤ 4500) →
      p.joinWork ≤ 500 → p.joinSpan ≤ 500 →
      p.totalWork ≤ parallelDotNode.workCap ∧
      p.totalSpan ≤ parallelDotNode.spanCap ∧
      dotAggregateMemBound.totalMem w ≤ parallelDotNode.memCap ∧
      dotAggregateMemBound.totalMsgBytes w ≤ parallelDotNode.msgBytesCap) := by
  refine ⟨validDotDag_wellFormed, dag_acyclic validDotDag_wellFormed, ?_, ?_⟩
  · intro w h1 h4
    have ⟨hm, hb⟩ := aggregate_mem_and_msg_within_cap dotAggregateMemBound w ⟨h1, h4⟩
    exact ⟨Nat.le_trans hm (by decide), Nat.le_trans hb (by decide)⟩
  · intro p w h1 h4 hlen hsw hss hww hws hjw hjs
    exact planNode_resources_within_caps parallelDotNode dotWorkSpanBound dotAggregateMemBound
      rfl rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
      p w ⟨h1, h4⟩ hlen hsw hss hww hws hjw hjs

/-! ============================================================================
    NEGATIVE #1: Self-Referential & Cyclic Execution Plan DAGs Rejected
    ============================================================================ -/

def selfRefNode : ExecutionPlanNode :=
  { parallelDotNode with planId := 10, rank := 1, deps := [10] }

def selfRefDag : ExecutionPlanDAG :=
  { nodes := [selfRefNode] }

def cycleNodeA : ExecutionPlanNode :=
  { parallelDotNode with planId := 20, rank := 1, deps := [21] }

def cycleNodeB : ExecutionPlanNode :=
  { parallelDotNode with planId := 21, rank := 2, deps := [20] }

def cyclic2Dag : ExecutionPlanDAG :=
  { nodes := [cycleNodeA, cycleNodeB] }

/-- Negative refutation #1 (`neg_plan_cycle`): BOTH a 1-node self-referential plan AND
    a 2-node mutual cycle (`20 -> 21 -> 20`) are strictly rejected by
    `ExecutionPlanDAG.WellFormed`. -/
theorem neg_plan_cycle :
    ¬ selfRefDag.WellFormed ∧ ¬ cyclic2Dag.WellFormed := by
  constructor
  · intro hwf
    have hedge : DependsOn selfRefDag 10 10 :=
      ⟨selfRefNode, List.Mem.head _, rfl, List.Mem.head _⟩
    exact dag_no_self_ref hwf 10 hedge
  · intro hwf
    have h20_21 : DependsOn cyclic2Dag 20 21 :=
      ⟨cycleNodeA, List.Mem.head _, rfl, List.Mem.head _⟩
    have h21_20 : DependsOn cyclic2Dag 21 20 :=
      ⟨cycleNodeB, List.Mem.tail _ (List.Mem.head _), rfl, List.Mem.head _⟩
    exact dag_acyclic hwf 20 (.step h20_21 (.single h21_20))

/-! ============================================================================
    NEGATIVE #2: Partition Coverage Gap Rejected
    ============================================================================ -/

def gappedPartition : List IndexRange :=
  [{ start := 0, stop := 2 }, { start := 3, stop := 5 }]

/-- Negative refutation #2 (`neg_coverage_gap`): partition `[[0, 2), [3, 5)]` of `N = 5`
    misses index `2` and strictly violates `PartitionCompleteDisjoint 5`. -/
theorem neg_coverage_gap : ¬ PartitionCompleteDisjoint 5 gappedPartition := by
  intro hpart
  obtain ⟨r, hrMem, hcont⟩ := hpart.complete 2 (by omega)
  simp only [gappedPartition, List.mem_cons, List.not_mem_nil, or_false] at hrMem
  rcases hrMem with rfl | rfl
  · simp [IndexRange.contains] at hcont
  · simp [IndexRange.contains] at hcont

/-! ============================================================================
    NEGATIVE #3: Overlapping Chunk Ranges Violate Single Inclusion
    ============================================================================ -/

def overlappingPartition : List IndexRange :=
  [{ start := 0, stop := 3 }, { start := 2, stop := 5 }]

/-- Negative refutation #3 (`neg_overlapping_chunks`): overlapping chunks `[[0, 3), [2, 5)]`
    violate `PartitionCompleteDisjoint 5` (specifically `singleIncl` at shared index `2`). -/
theorem neg_overlapping_chunks : ¬ PartitionCompleteDisjoint 5 overlappingPartition := by
  intro hpart
  have hdisj := hpart.singleIncl 0 1 (by decide) (by decide) (by decide)
  exact hdisj 2 ⟨by simp [overlappingPartition, IndexRange.contains],
                 by simp [overlappingPartition, IndexRange.contains]⟩

/-! ============================================================================
    NEGATIVE #4: Non-Associative Operator (`Int` Subtraction) Fails Parallel Reduce
    ============================================================================ -/

def subSampleInput : List Int := [10, 3, 2]

def subValidRanges : List IndexRange :=
  [{ start := 0, stop := 1 }, { start := 1, stop := 3 }]

theorem subValidRanges_complete_disjoint :
    PartitionCompleteDisjoint subSampleInput.length subValidRanges where
  allValid := by
    intro r hr
    simp only [subValidRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  complete := by
    intro idx hidx
    simp only [subSampleInput, List.length_cons, List.length_nil] at hidx
    by_cases h0 : idx < 1
    · exact ⟨{ start := 0, stop := 1 }, List.Mem.head _, by simp [IndexRange.contains]; omega⟩
    · exact ⟨{ start := 1, stop := 3 }, List.Mem.tail _ (List.Mem.head _),
             by simp [IndexRange.contains]; omega⟩
  singleIncl := by
    intro i j hi hj hne idx ⟨h1, h2⟩
    simp only [subValidRanges, List.length_cons, List.length_nil] at hi hj
    have hi01 : i = 0 ∨ i = 1 := by omega
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
    · exact hne rfl
    · simp [subValidRanges, IndexRange.contains] at h1 h2; omega
    · simp [subValidRanges, IndexRange.contains] at h1 h2; omega
    · exact hne rfl
  orderExact := by decide

/-- Negative refutation #4 (`neg_non_assoc_reduce`): non-associative operator (`Int`
    subtraction `· - ·`) FAILS parallel split/reduce/join equivalence even on a valid
    `PartitionCompleteDisjoint` split (`15 ≠ -15`). -/
theorem neg_non_assoc_reduce :
    (¬ ∀ (xs : List Int) (ranges : List IndexRange),
        PartitionCompleteDisjoint xs.length ranges →
        gatherReduceChunks ranges
          (mkHonestChunks ranges (fun r => (r.slice xs).foldl (· - ·) 0)) (· - ·) 0 =
          .ok (xs.foldl (· - ·) 0)) ∧
    gatherReduceChunks subValidRanges
      (mkHonestChunks subValidRanges (fun r => (r.slice subSampleInput).foldl (· - ·) 0))
      (· - ·) 0 = .ok 15 ∧
    subSampleInput.foldl (· - ·) 0 = -15 := by
  refine ⟨?_, rfl, rfl⟩
  intro hall
  have hbad := hall subSampleInput subValidRanges subValidRanges_complete_disjoint
  have hpar : gatherReduceChunks subValidRanges
      (mkHonestChunks subValidRanges (fun r => (r.slice subSampleInput).foldl (· - ·) 0))
      (· - ·) 0 = .ok 15 := rfl
  have hser : subSampleInput.foldl (· - ·) 0 = -15 := rfl
  rw [hpar, hser] at hbad
  cases hbad

/-! ============================================================================
    NEGATIVE #5: Unauthorized Cross-Partition Effect & Cross-Partition Atomic Tx
    ============================================================================ -/

/-- Rogue partitioned service where partition `false` illegally emits an effect into
    partition `true`'s durability/outbox domain. -/
def rogueCrossEffectPlan : PartitionedOwnerPlan Nat Bool (Nat → Nat) KvReq Nat Unit KvEffect where
  ownerOf        := kvOwner
  effectDomainOf := fun e => e.targetPartition
  stepPartition  := fun _p st k req =>
    match req with
    | .put v =>
      (fun j => if j = k then v else st j, .ok v,
       -- BUG: hardcodes targetPartition := true even when ownerOf k = false!
       [{ targetPartition := true, key := k, writtenVal := v }])
    | .get =>
      (st, .ok (st k), [])

/-- Negative refutation #5 (`neg_cross_partition_effect`):
    1. Unauthorized cross-partition effect violates `DisjointStateAndEffectDomains`.
    2. An atomic multi-key transaction touching keys `0` and `1` (owned by distinct
       partitions `false` and `true`) CANNOT execute under any single partition owner. -/
theorem neg_cross_partition_effect :
    ¬ DisjointStateAndEffectDomains rogueCrossEffectPlan ∧
    ¬ CanExecuteUnderSingleOwner kvPartitionedPlan.ownerOf [0, 1] := by
  refine ⟨?_, ?_⟩
  · intro hdisj
    have h := (hdisj false (fun _ => 0) 0 (.put 7) rfl).1
      { targetPartition := true, key := 0, writtenVal := 7 }
      (by simp [rogueCrossEffectPlan])
    cases h
  · exact (partitioned_no_cross_partition_tx kvPartitionedPlan [0, 1]
      (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) (by decide)).1

/-! ============================================================================
    NEGATIVE #6: Stale Epoch Write Strictly Rejected by Epoch Fence
    ============================================================================ -/

/-- Negative refutation #6 (`neg_stale_epoch_write`): after advancing partition `false`
    to epoch `2`, a write arriving with stale `reqEpoch = 1` is strictly fenced with
    zero state change, zero emitted effects, and `≠ .ok`. -/
theorem neg_stale_epoch_write :
    let stMigrated := advancePartitionEpoch kvInitState false 2
    let staleReq : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 777 }
    let res := applyPartitionedReq kvPartitionedPlan stMigrated staleReq
    res.1 = stMigrated ∧
    res.2.1 = .reject (.staleEpoch 1 2) ∧
    res.2.2 = [] ∧
    (∀ v, res.2.1 ≠ .ok v) ∧
    (res.1.slots false).state 0 = 0 := by
  dsimp only
  have hmig := partitioned_migration_fences_old_epoch kvPartitionedPlan kvInitState
    { key := 0, reqEpoch := 1, payload := .put 777 } 2 (by decide)
  have hown0 : kvPartitionedPlan.ownerOf 0 = false := rfl
  have heqEpoch :
      ((advancePartitionEpoch kvInitState false 2).slots false).epoch = 2 := by
    simp [advancePartitionEpoch, kvInitState]
  dsimp only at hmig
  rw [hown0] at hmig
  refine ⟨hmig.1, ?_, hmig.2.2, ?_, ?_⟩
  · rw [heqEpoch] at hmig
    exact hmig.2.1
  · intro v hv
    rw [heqEpoch] at hmig
    rw [hmig.2.1] at hv
    cases hv
  · rw [hmig.1]
    rfl

/-! ============================================================================
    NEGATIVE #7: Future Epoch Write Strictly Rejected by Epoch Fence
    ============================================================================ -/

/-- Negative refutation #7 (`neg_future_epoch_write`): against `kvInitState`
    (`slot.epoch = 1`), a write arriving with future `reqEpoch = 2` is strictly
    fenced with `.futureEpoch 2 1`, zero state change, zero emitted effects, and `≠ .ok`. -/
theorem neg_future_epoch_write :
    let futureReq : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 2, payload := .put 888 }
    let res := applyPartitionedReq kvPartitionedPlan kvInitState futureReq
    res.1 = kvInitState ∧
    res.2.1 = .reject (.futureEpoch 2 1) ∧
    res.2.2 = [] ∧
    (∀ v, res.2.1 ≠ .ok v) ∧
    (res.1.slots false).state 0 = 0 := by
  dsimp only
  have hfut := partitioned_future_epoch_fenced kvPartitionedPlan kvInitState
    { key := 0, reqEpoch := 2, payload := .put 888 } (by decide)
  have hmismatch := partitioned_epoch_mismatch_fenced kvPartitionedPlan kvInitState
    { key := 0, reqEpoch := 2, payload := .put 888 } (by decide)
  refine ⟨hmismatch.1, ?_, hmismatch.2.1, hmismatch.2.2.1, ?_⟩
  · rw [hfut]; rfl
  · rw [hmismatch.1]; rfl

/-! ============================================================================
    NEGATIVE #8: Mode 1 Conflicting Fresh Completions Fail Closed
    ============================================================================ -/

def batchItem0 : List (BatchItem Nat) :=
  [{ reqId := 100, origIdx := 0, attempt := 1, input := 10 }]

def ceOk20 : WorkerCompletion Nat Unit :=
  { reqId := 100, origIdx := 0, attempt := 1, outcome := .ok 20 }

def ceOk999 : WorkerCompletion Nat Unit :=
  { reqId := 100, origIdx := 0, attempt := 1, outcome := .ok 999 }

def ceFail : WorkerCompletion Nat Unit :=
  { reqId := 100, origIdx := 0, attempt := 1, outcome := .failed () }

def batchCompletionsRestOk : List (WorkerCompletion Nat Unit) :=
  [{ reqId := 101, origIdx := 1, attempt := 2, outcome := .ok 50 },
   { reqId := 102, origIdx := 2, attempt := 1, outcome := .ok 14 }]

/-- Negative refutation #8 (`neg_mode1_conflicting_completions`): equivocating fresh
    completions `[ceOk20, ceOk999]` and `[ceOk20, ceFail]` BOTH fail closed with
    `.conflictingResult 100 0` and zero partial output (even when all other items in a
    multi-item batch succeeded). -/
theorem neg_mode1_conflicting_completions :
    gatherBatch batchItem0 [ceOk20, ceOk999] = .error (.conflictingResult 100 0) ∧
    (∀ vals, gatherBatch batchItem0 [ceOk20, ceOk999] ≠ .ok vals) ∧
    gatherBatch batchItem0 [ceOk20, ceFail] = .error (.conflictingResult 100 0) ∧
    (∀ vals, gatherBatch batchItem0 [ceOk20, ceFail] ≠ .ok vals) ∧
    (∀ vals, gatherBatch batchItems3 ([ceOk20, ceOk999] ++ batchCompletionsRestOk) ≠ .ok vals) ∧
    (∀ vals, gatherBatch batchItems3 ([ceOk20, ceFail] ++ batchCompletionsRestOk) ≠ .ok vals) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · apply independent_batch_no_partial_commit
    refine ⟨{ reqId := 100, origIdx := 0, attempt := 1, input := 10 },
            by simp [batchItem0], Or.inr (Or.inr ?_)⟩
    exact ⟨ceOk20, by simp, ceOk999, by simp, by decide, by decide, by decide⟩
  · apply independent_batch_no_partial_commit
    refine ⟨{ reqId := 100, origIdx := 0, attempt := 1, input := 10 },
            by simp [batchItem0], Or.inr (Or.inl ?_)⟩
    exact ⟨ceFail, by simp, by decide, fun _ h => by cases h⟩
  · apply independent_batch_no_partial_commit
    refine ⟨{ reqId := 100, origIdx := 0, attempt := 1, input := 10 },
            by simp [batchItems3], Or.inr (Or.inr ?_)⟩
    exact ⟨ceOk20, by simp, ceOk999, by simp, by decide, by decide, by decide⟩
  · apply independent_batch_no_partial_commit
    refine ⟨{ reqId := 100, origIdx := 0, attempt := 1, input := 10 },
            by simp [batchItems3], Or.inr (Or.inl ?_)⟩
    exact ⟨ceFail, by simp, by decide, fun _ h => by cases h⟩

/-! ============================================================================
    NEGATIVE #9: Split/Join Missing, Duplicate, Mismatched, Join Fail, Extra Chunk
    ============================================================================ -/

def ranges2 : List IndexRange :=
  [{ start := 0, stop := 2 }, { start := 2, stop := 4 }]

def chunksMissing1 : List (ChunkResult (BitVec 64)) :=
  [{ chunkIdx := 0, range := { start := 0, stop := 2 }, payload := 10#64 }]

def chunksDuplicate0 : List (ChunkResult (BitVec 64)) :=
  [{ chunkIdx := 0, range := { start := 0, stop := 2 }, payload := 10#64 },
   { chunkIdx := 0, range := { start := 0, stop := 2 }, payload := 10#64 },
   { chunkIdx := 1, range := { start := 2, stop := 4 }, payload := 20#64 }]

def chunksMismatchedRange1 : List (ChunkResult (BitVec 64)) :=
  [{ chunkIdx := 0, range := { start := 0, stop := 2 }, payload := 10#64 },
   { chunkIdx := 1, range := { start := 1, stop := 4 }, payload := 20#64 }]

def chunksValid2 : List (ChunkResult (BitVec 64)) :=
  [{ chunkIdx := 0, range := { start := 0, stop := 2 }, payload := 10#64 },
   { chunkIdx := 1, range := { start := 2, stop := 4 }, payload := 20#64 }]

def chunksExtraOutOfRange : List (ChunkResult (BitVec 64)) :=
  [{ chunkIdx := 0, range := { start := 0, stop := 2 }, payload := 10#64 },
   { chunkIdx := 1, range := { start := 2, stop := 4 }, payload := 20#64 },
   { chunkIdx := 2, range := { start := 4, stop := 6 }, payload := 30#64 }]

theorem neg_split_join_gap_dup_mismatch_rejected :
    (∀ out, gatherReduceChunks ranges2 chunksMissing1 (· + ·) 0#64 ≠ .ok out) ∧
    (∀ out, gatherReduceChunks ranges2 chunksDuplicate0 (· + ·) 0#64 ≠ .ok out) ∧
    (∀ out, gatherReduceChunks ranges2 chunksMismatchedRange1 (· + ·) 0#64 ≠ .ok out) ∧
    (∀ out, gatherReduceChunks ranges2 chunksValid2 (· + ·) 0#64 (fun _ => false) ≠ .ok out) ∧
    (∀ out, gatherReduceChunks ranges2 chunksExtraOutOfRange (· + ·) 0#64 ≠ .ok out) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro out hok
    have hno := (split_join_gap_or_fail_no_partial ranges2 chunksMissing1).1
      ⟨1, by decide, by decide⟩
    unfold gatherReduceChunks at hok
    cases hc : collectVerifiedChunks ranges2 chunksMissing1 with
    | error _ => simp [hc] at hok
    | ok ps => exact hno ps hc
  · intro out hok
    have hno := (split_join_gap_or_fail_no_partial ranges2 chunksDuplicate0).2.1
      ⟨0, by decide, by decide⟩
    unfold gatherReduceChunks at hok
    cases hc : collectVerifiedChunks ranges2 chunksDuplicate0 with
    | error _ => simp [hc] at hok
    | ok ps => exact hno ps hc
  · intro out hok
    have hno := (split_join_gap_or_fail_no_partial ranges2 chunksMismatchedRange1).2.2.1
      ⟨1, by decide, { chunkIdx := 1, range := { start := 1, stop := 4 }, payload := 20#64 },
       by decide, by decide⟩
    unfold gatherReduceChunks at hok
    cases hc : collectVerifiedChunks ranges2 chunksMismatchedRange1 with
    | error _ => simp [hc] at hok
    | ok ps => exact hno ps hc
  · exact (split_join_gap_or_fail_no_partial ranges2 chunksValid2).2.2.2.1
      (· + ·) 0#64 (fun _ => false) (fun _ => rfl)
  · intro out hok
    have hno := (split_join_gap_or_fail_no_partial ranges2 chunksExtraOutOfRange).2.2.2.2
      ⟨{ chunkIdx := 2, range := { start := 4, stop := 6 }, payload := 30#64 },
       by simp [chunksExtraOutOfRange], by decide⟩
    unfold gatherReduceChunks at hok
    cases hc : collectVerifiedChunks ranges2 chunksExtraOutOfRange with
    | error _ => simp [hc] at hok
    | ok ps => exact hno ps hc

/-! ============================================================================
    UNIFIED PARALLEL PLAN SANITY BUNDLE (Wired into `WrelaCI.All`)
    ============================================================================ -/

def ParallelPlanSanityProp : Prop :=
  -- Positive #1: U16 -> U64 dot-product parallel split/reduce/join (W = 1,2,4; N=7,W=4; N=2,W=4)
  ((∀ (pairs : List (BitVec 16 × BitVec 16)), pairs.length ≤ 2 ^ 32 →
      ∀ (w : Nat), (w = 1 ∨ w = 2 ∨ w = 4) →
      ∀ (results : List (ChunkResult (BitVec 64))),
        List.Perm results (mkHonestChunks (splitBalanced pairs.length w)
          (fun r => ((r.slice pairs).map dotU16Pair).foldl (· + ·) 0#64)) →
        gatherReduceChunks (splitBalanced pairs.length w) results (· + ·) 0#64 =
          .ok (dotU16Serial pairs) ∧
        (dotU16Serial pairs).toNat = dotU16Nat pairs) ∧
    (splitBalanced dotPairs7.length 4 =
      [{ start := 0, stop := 2 }, { start := 2, stop := 4 },
       { start := 4, stop := 6 }, { start := 6, stop := 7 }] ∧
     gatherReduceChunks (splitBalanced dotPairs7.length 4) dot7W4Reversed (· + ·) 0#64 =
       .ok 522#64 ∧
     dotU16Serial dotPairs7 = 522#64 ∧
     (dotU16Serial dotPairs7).toNat = dotU16Nat dotPairs7) ∧
    (splitBalanced dotPairs2.length 4 =
      [{ start := 0, stop := 1 }, { start := 1, stop := 2 },
       { start := 2, stop := 2 }, { start := 2, stop := 2 }] ∧
     gatherReduceChunks (splitBalanced dotPairs2.length 4) dot2W4Reversed (· + ·) 0#64 =
       .ok (dotU16Serial dotPairs2) ∧
     (dotU16Serial dotPairs2).toNat = 4296836225 ∧
     dotU16Nat dotPairs2 = 4296836225) ∧
    ((dot7W4Reversed.map (·.payload)).foldl (· + ·) 0#64 = dotU16Serial dotPairs7)) ∧
  -- Positive #2: Ordered U32 feature-mask batch parallel split/gather
  ((∀ (avail : BitVec 32) (reqs : List (BitVec 32)) (w : Nat), 1 ≤ w →
      ∀ (results : List (ChunkResult (List Bool))),
        List.Perm results (mkHonestChunks (splitBalanced reqs.length w)
          (fun r => (r.slice reqs).map (featureMaskEval avail))) →
        gatherOrderedChunks (splitBalanced reqs.length w) results =
          .ok (featureMaskBatchSerial avail reqs)) ∧
    (let honest := mkHonestChunks (splitBalanced reqMasks5.length 3)
       (fun r => (r.slice reqMasks5).map (featureMaskEval hostAvailMask))
     gatherOrderedChunks (splitBalanced reqMasks5.length 3) honest.reverse =
       .ok [true, false, true, true, false]) ∧
    (let honest := mkHonestChunks (splitBalanced reqMasks2.length 4)
       (fun r => (r.slice reqMasks2).map (featureMaskEval hostAvailMask))
     gatherOrderedChunks (splitBalanced reqMasks2.length 4) honest.reverse =
       .ok [true, false])) ∧
  -- Positive #3: Mode 1 independent batch gather + stale filtering + atomic reject
  (gatherBatch batchItems3 batchCompletionsReversed = .ok [20, 50, 14] ∧
   gatherBatch batchItems3 (staleAndForeignCompletions ++ batchCompletionsReversed) =
     .ok [20, 50, 14] ∧
   gatherBatch batchItems3 (batchCompletionsReversed ++ staleAndForeignCompletions) =
     .ok [20, 50, 14] ∧
   (∀ vals, gatherBatch batchItems3 batchCompletionsWithCancel ≠ .ok vals)) ∧
  -- Positive #4: Mode 2 partitioned 2-owner disjoint KV service
  (DisjointStateAndEffectDomains kvPartitionedPlan ∧
   (let r0 : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 42 }
    let r1 : PartitionedReq Nat KvReq := { key := 1, reqEpoch := 1, payload := .put 99 }
    let res12_a := applyPartitionedReq kvPartitionedPlan kvInitState r0
    let res12_b := applyPartitionedReq kvPartitionedPlan res12_a.1 r1
    let res21_a := applyPartitionedReq kvPartitionedPlan kvInitState r1
    let res21_b := applyPartitionedReq kvPartitionedPlan res21_a.1 r0
    res12_b.1 = res21_b.1 ∧
    res12_a.2 = res21_b.2 ∧
    res12_b.2 = res21_a.2 ∧
    (res12_b.1.slots false).state 0 = 42 ∧
    (res12_b.1.slots true).state 1 = 99) ∧
   (let rA : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 10 }
    let rB : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 20 }
    let stAB := (runPartitionedTrace kvPartitionedPlan kvInitState [rA, rB]).1
    let stBA := (runPartitionedTrace kvPartitionedPlan kvInitState [rB, rA]).1
    (stAB.slots false).state 0 = 20 ∧
    (stBA.slots false).state 0 = 10 ∧
    (stAB.slots false).state 0 ≠ (stBA.slots false).state 0)) ∧
  -- Positive #5: Acyclic DAG + Work/Span & Aggregate Memory bounds
  (validDotDag.WellFormed ∧
   (∀ pid, ¬ DependsTrans validDotDag pid pid) ∧
   (∀ w, 1 ≤ w → w ≤ 4 →
     dotAggregateMemBound.totalMem w ≤ parallelDotNode.memCap ∧
     dotAggregateMemBound.totalMsgBytes w ≤ parallelDotNode.msgBytesCap) ∧
   (∀ (p : WorkSpanProfile) (w : Nat),
     1 ≤ w → w ≤ 4 →
     p.workerWork.length = w →
     p.splitWork ≤ 500 → p.splitSpan ≤ 500 →
     (∀ x ∈ p.workerWork, x ≤ 4500) →
     (∀ x ∈ p.workerSpan, x ≤ 4500) →
     p.joinWork ≤ 500 → p.joinSpan ≤ 500 →
     p.totalWork ≤ parallelDotNode.workCap ∧
     p.totalSpan ≤ parallelDotNode.spanCap ∧
     dotAggregateMemBound.totalMem w ≤ parallelDotNode.memCap ∧
     dotAggregateMemBound.totalMsgBytes w ≤ parallelDotNode.msgBytesCap)) ∧
  -- Negative #1..#9
  (¬ selfRefDag.WellFormed ∧ ¬ cyclic2Dag.WellFormed) ∧
  (¬ PartitionCompleteDisjoint 5 gappedPartition) ∧
  (¬ PartitionCompleteDisjoint 5 overlappingPartition) ∧
  ((¬ ∀ (xs : List Int) (ranges : List IndexRange),
      PartitionCompleteDisjoint xs.length ranges →
      gatherReduceChunks ranges
        (mkHonestChunks ranges (fun r => (r.slice xs).foldl (· - ·) 0)) (· - ·) 0 =
        .ok (xs.foldl (· - ·) 0)) ∧
   gatherReduceChunks subValidRanges
     (mkHonestChunks subValidRanges (fun r => (r.slice subSampleInput).foldl (· - ·) 0))
     (· - ·) 0 = .ok 15 ∧
   subSampleInput.foldl (· - ·) 0 = -15) ∧
  (¬ DisjointStateAndEffectDomains rogueCrossEffectPlan ∧
   ¬ CanExecuteUnderSingleOwner kvPartitionedPlan.ownerOf [0, 1]) ∧
  (let stMigrated := advancePartitionEpoch kvInitState false 2
   let staleReq : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 1, payload := .put 777 }
   let res := applyPartitionedReq kvPartitionedPlan stMigrated staleReq
   res.1 = stMigrated ∧
   res.2.1 = .reject (.staleEpoch 1 2) ∧
   res.2.2 = [] ∧
   (∀ v, res.2.1 ≠ .ok v) ∧
   (res.1.slots false).state 0 = 0) ∧
  (let futureReq : PartitionedReq Nat KvReq := { key := 0, reqEpoch := 2, payload := .put 888 }
   let res := applyPartitionedReq kvPartitionedPlan kvInitState futureReq
   res.1 = kvInitState ∧
   res.2.1 = .reject (.futureEpoch 2 1) ∧
   res.2.2 = [] ∧
   (∀ v, res.2.1 ≠ .ok v) ∧
   (res.1.slots false).state 0 = 0) ∧
  (gatherBatch batchItem0 [ceOk20, ceOk999] = .error (.conflictingResult 100 0) ∧
   (∀ vals, gatherBatch batchItem0 [ceOk20, ceOk999] ≠ .ok vals) ∧
   gatherBatch batchItem0 [ceOk20, ceFail] = .error (.conflictingResult 100 0) ∧
   (∀ vals, gatherBatch batchItem0 [ceOk20, ceFail] ≠ .ok vals) ∧
   (∀ vals, gatherBatch batchItems3 ([ceOk20, ceOk999] ++ batchCompletionsRestOk) ≠ .ok vals) ∧
   (∀ vals, gatherBatch batchItems3 ([ceOk20, ceFail] ++ batchCompletionsRestOk) ≠ .ok vals)) ∧
  ((∀ out, gatherReduceChunks ranges2 chunksMissing1 (· + ·) 0#64 ≠ .ok out) ∧
   (∀ out, gatherReduceChunks ranges2 chunksDuplicate0 (· + ·) 0#64 ≠ .ok out) ∧
   (∀ out, gatherReduceChunks ranges2 chunksMismatchedRange1 (· + ·) 0#64 ≠ .ok out) ∧
   (∀ out, gatherReduceChunks ranges2 chunksValid2 (· + ·) 0#64 (fun _ => false) ≠ .ok out) ∧
   (∀ out, gatherReduceChunks ranges2 chunksExtraOutOfRange (· + ·) 0#64 ≠ .ok out))

theorem parallel_plan_sanity_check : ParallelPlanSanityProp :=
  ⟨ pos_dot_u16_parallel_refinement
  , pos_feature_mask_batch_parallel_refinement
  , pos_independent_batch_mode1
  , pos_partitioned_kv_commute_and_serialize
  , pos_dag_and_resource_bounds
  , neg_plan_cycle
  , neg_coverage_gap
  , neg_overlapping_chunks
  , neg_non_assoc_reduce
  , neg_cross_partition_effect
  , neg_stale_epoch_write
  , neg_future_epoch_write
  , neg_mode1_conflicting_completions
  , neg_split_join_gap_dup_mismatch_rejected
  ⟩

end WrelaCI.ParallelPlanTests
