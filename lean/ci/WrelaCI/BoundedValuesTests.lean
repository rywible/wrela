/-
  WrelaCI.BoundedValuesTests: Live machine-checked positive & negative test suite for
  bounded values, finite least fixed points, traces, and finite
  distributions (`WrelaCore.Core.BoundedValues`, `WrelaCore.Core.LeastFixedPoint`,
  `WrelaCore.Core.TracesAndDist`).

  Covers every required live positive and negative test for bounded values, LFP, traces, and finite distributions:
  1.  Cyclic graph (`0 -> 1 -> 2 -> 0`, `2 -> 3`, disconnected `4`): `path 0 0`,
      `path 0 3`, `¬ path 3 0`, `¬ path 0 4`, `reachable 4 4`, `¬ path 4 4`.
  2.  Shortest-path optimal witness & lexicographic `(cost, hops)` tie-breaking +
      negative wrong-tie refutation + unreachable empty-domain outcome.
  3.  Invalid negative recursion rejected (`isPositive = false`).
  4.  Bounded strictly-positive tree round-trip, structural `fold`, and rejections
      for over-depth, over-node-cap, truncated, and trailing token encodings.
  5.  256-entry `BoundedMap` well-formed byte round-trip + full-map (`256` entries)
      insert rejection (`MapErr.full`) + overwrite at capacity `256` + duplicate key,
      unsorted key, over-capacity, trailing bytes, size limit, and malformed rejections.
  6.  `BoundedSeq` codec round-trip, stable filter, `groupBy`, `distinct`,
      `sumInt_append`, `countPred_append`, and invalid slice/concat/bounds rejections.
  7.  `CanonRat` normalization, codec round-trip, zero-denominator & non-canonical
      rejections, division-by-zero rejection, `I64` `INT_MIN / -1` overflow vs
      `INT_MIN % -1 = 0`, `U64` overflow & shift-out-of-range rejections, `ApproxSpec`.
  8.  Reflection stratification self-level rejection (`¬ StratValid L L`) and
      `¬ QuotedSubterm q q`.
  9.  Deadline boundary tests (`tick = K` satisfied, `tick = K + 1` violated +
      `monitor_violated_implies_inf_violated`, unmatched response ID ignored,
      simultaneous event, cancellation, stalled clock stays `.pending`, separate
      `assumptionViolated`, same-epoch clock regression rejected, epoch change
      invalidates lease authority until explicit recovery, `Until` vs `WeakUntil`).
  10. Non-normalized probability mass rejected, `uniform_thirds_impossible_on_fair_bits`,
      unbounded `Prob(eventually(P))` rejected, universal safety vs `RealizesDist`.

  Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
  zero `native_decide` / `bv_decide`.
-/
import WrelaCore.Core.BoundedValues
import WrelaCore.Core.LeastFixedPoint
import WrelaCore.Core.TracesAndDist

namespace WrelaCI.BoundedValuesTests

open WrelaCore.Semantics
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues
open WrelaCore.Core.LeastFixedPoint
open WrelaCore.Core.TracesAndDist

/-! ============================================================================
    1. Cyclic Graph Reachability (`0 -> 1 -> 2 -> 0`, `2 -> 3`, disconnected `4`)
    ============================================================================ -/

def cyclicEdge (a b : Fin 5) : Bool :=
  (a.val == 0 && b.val == 1) ||
  (a.val == 1 && b.val == 2) ||
  (a.val == 2 && b.val == 0) ||
  (a.val == 2 && b.val == 3)

def n0 : Fin 5 := ⟨0, by decide⟩
def n1 : Fin 5 := ⟨1, by decide⟩
def n2 : Fin 5 := ⟨2, by decide⟩
def n3 : Fin 5 := ⟨3, by decide⟩
def n4 : Fin 5 := ⟨4, by decide⟩

theorem pos_cyclic_path_0_0 : graphPath cyclicEdge n0 n0 := by
  have h01 : graphPath cyclicEdge n0 n1 := graphPath_of_edge (by decide)
  have h02 : graphPath cyclicEdge n0 n2 := graphPath_snoc h01 (by decide)
  exact graphPath_snoc h02 (by decide)

theorem pos_cyclic_path_0_3 : graphPath cyclicEdge n0 n3 := by
  have h01 : graphPath cyclicEdge n0 n1 := graphPath_of_edge (by decide)
  have h02 : graphPath cyclicEdge n0 n2 := graphPath_snoc h01 (by decide)
  exact graphPath_snoc h02 (by decide)

theorem neg_cyclic_not_path_3_0 : ¬ graphPath cyclicEdge n3 n0 := by
  apply not_graphPath_of_closed (fun u _ => u ≠ n3)
  · intro u v he hu
    subst hu
    simp [cyclicEdge, n3] at he
    omega
  · intro u _ _ hu _; exact hu
  · intro h; exact h rfl

theorem neg_cyclic_not_path_0_4 : ¬ graphPath cyclicEdge n0 n4 := by
  apply not_graphPath_of_closed (fun _ v => v ≠ n4)
  · intro u v he hv
    subst hv
    simp [cyclicEdge, n4] at he
    omega
  · intro _ m v _ he hv
    subst hv
    simp [cyclicEdge, n4] at he
    omega
  · intro h; exact h rfl

theorem pos_cyclic_reachable_4_4_not_path :
    graphReachable cyclicEdge n4 n4 ∧ ¬ graphPath cyclicEdge n4 n4 := by
  refine ⟨graphReachable_refl cyclicEdge n4, ?_⟩
  apply not_graphPath_of_closed (fun _ v => v ≠ n4)
  · intro u v he hv
    subst hv
    simp [cyclicEdge, n4] at he
    omega
  · intro _ m v _ he hv
    subst hv
    simp [cyclicEdge, n4] at he
    omega
  · intro h; exact h rfl

/-! ============================================================================
    2. Shortest-Path Optimal Witness & Lexicographic `(cost, hops)` Tie-Breaking
    ============================================================================ -/

def v0 : Fin 4 := ⟨0, by decide⟩
def v1 : Fin 4 := ⟨1, by decide⟩
def v2 : Fin 4 := ⟨2, by decide⟩
def v3 : Fin 4 := ⟨3, by decide⟩

/-- Graph A: equal-cost paths with different hop counts:
    - `0 -> 3`: cost 5, 1 hop (wins on fewer hops!)
    - `0 -> 1 -> 3`: cost 2 + 3 = 5, 2 hops. -/
def hopTieAdj : WeightedAdj 4
  | u, v =>
    if u == v0 && v == v3 then some 5
    else if u == v0 && v == v1 then some 2
    else if u == v1 && v == v3 then some 3
    else none

theorem pos_shortestPath_hops_tie :
    [v0, v3] ∈ simplePathDomain hopTieAdj v0 v3 ∧
    [v0, v1, v3] ∈ simplePathDomain hopTieAdj v0 v3 ∧
    findShortestPath hopTieAdj v0 v3 = some [v0, v3] ∧
    (shortestPathBest hopTieAdj v0 v3).Satisfies (some [v0, v3]) := by
  have hfind : findShortestPath hopTieAdj v0 v3 = some [v0, v3] := by decide
  refine ⟨by decide, by decide, hfind, ?_⟩
  rw [← hfind]
  exact findShortestPath_satisfies hopTieAdj v0 v3

/-- Negative refutation: the 2-hop equal-cost path `[0, 1, 3]` fails `shortestPathBest`! -/
theorem neg_shortestPath_wrong_hops_rejected :
    ¬ (shortestPathBest hopTieAdj v0 v3).Satisfies (some [v0, v1, v3]) := by
  intro hbad
  have hgood := pos_shortestPath_hops_tie.2.2.2
  have heq := BestSpec.lex_determines_winner (spec := shortestPathBest hopTieAdj v0 v3) rfl hgood hbad
  cases heq

/-- Graph B: equal `(cost = 4, hops = 2)` paths broken by lexicographic node order:
    - `[0, 1, 3]`: cost 4, 2 hops (lexicographic winner!)
    - `[0, 2, 3]`: cost 4, 2 hops (loses tie!). -/
def lexTieAdj : WeightedAdj 4
  | u, v =>
    if u == v0 && v == v1 then some 2
    else if u == v1 && v == v3 then some 2
    else if u == v0 && v == v2 then some 2
    else if u == v2 && v == v3 then some 2
    else none

theorem pos_shortestPath_lex_tie :
    [v0, v1, v3] ∈ simplePathDomain lexTieAdj v0 v3 ∧
    [v0, v2, v3] ∈ simplePathDomain lexTieAdj v0 v3 ∧
    findShortestPath lexTieAdj v0 v3 = some [v0, v1, v3] ∧
    (shortestPathBest lexTieAdj v0 v3).Satisfies (some [v0, v1, v3]) := by
  have hfind : findShortestPath lexTieAdj v0 v3 = some [v0, v1, v3] := by decide
  refine ⟨by decide, by decide, hfind, ?_⟩
  rw [← hfind]
  exact findShortestPath_satisfies lexTieAdj v0 v3

/-- Negative refutation: wrong lexicographic tie `[0, 2, 3]` is strictly rejected! -/
theorem neg_shortestPath_wrong_lex_tie_rejected :
    ¬ (shortestPathBest lexTieAdj v0 v3).Satisfies (some [v0, v2, v3]) := by
  intro hbad
  have hgood := pos_shortestPath_lex_tie.2.2.2
  have heq := BestSpec.lex_determines_winner (spec := shortestPathBest lexTieAdj v0 v3) rfl hgood hbad
  cases heq

/-- Empty-domain outcome: unreachable pair `3 ~> 0` explicitly evaluates to `none`. -/
theorem pos_shortestPath_empty_none :
    findShortestPath lexTieAdj v3 v0 = none ∧
    (shortestPathBest lexTieAdj v3 v0).Satisfies none := by
  have hfind : findShortestPath lexTieAdj v3 v0 = none := by decide
  refine ⟨hfind, ?_⟩
  rw [← hfind]
  exact findShortestPath_satisfies lexTieAdj v3 v0

/-! ============================================================================
    3. Invalid Negative Recursion Rejected (`isPositive = false`)
    ============================================================================ -/

def negRecDirectFormula : RelFormula (Fin 5 × Fin 5) :=
  .notF (.recCall id)

def negRecNestedFormula : RelFormula (Fin 5 × Fin 5) :=
  .conj (.baseFact (fun _ => True))
    (.notF (.existsFin 5 (fun m => .recCall (fun p => (p.1, m)))))

def posWithBaseNegFormula : RelFormula (Fin 5 × Fin 5) :=
  .conj (.notF (.baseFact (fun p => p.1 = p.2))) (.recCall id)

theorem neg_recursive_negation_rejected :
    isPositive negRecDirectFormula = false ∧
    isPositive negRecNestedFormula = false ∧
    isPositive posWithBaseNegFormula = true := by
  refine ⟨rfl, ?_, rfl⟩
  decide

/-! ============================================================================
    4. Bounded Strictly-Positive Recursive Trees (`BoundedTree`)
    ============================================================================ -/

def sampleTree : RawTree Nat :=
  .node 10 [.leaf 1, .node 20 [.leaf 2, .leaf 3]]

def sampleBoundedTree : BoundedTree Nat 5 3 where
  tree    := sampleTree
  nodesOk := by decide
  depthOk := by decide

def deepTree4 : RawTree Nat :=
  .node 1 [.node 2 [.node 3 [.leaf 4]]]

theorem pos_boundedTree_roundTrip_and_fold :
    BoundedTree.decodeTree 5 3 (BoundedTree.encodeTree sampleBoundedTree) = .ok sampleBoundedTree ∧
    sampleTree.fold (fun a => a) (fun a cs => a + cs.foldl (· + ·) 0) = 36 :=
  ⟨BoundedTree.decodeTree_encodeTree sampleBoundedTree, rfl⟩

theorem neg_boundedTree_rejections :
    BoundedTree.decodeTree 10 3 deepTree4.encodePreorder = .error .overMaxDepth ∧
    BoundedTree.decodeTree 4 10 sampleTree.encodePreorder = .error .overMaxNodes ∧
    BoundedTree.decodeTree (A := Nat) 10 10 [.nodeTok 1 2, .leafTok 2] = .error .truncated ∧
    BoundedTree.decodeTree 10 10 (sampleTree.encodePreorder ++ [.leafTok 99]) =
      .error .trailingTokens := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact BoundedTree.decodeTree_rejects_overMaxDepth 10 3 deepTree4 (by decide) (by decide)
  · exact BoundedTree.decodeTree_rejects_overMaxNodes 4 10 sampleTree (by decide)
  · simp [BoundedTree.decodeTree, RawTree.decodePreorderFuel, RawTree.decodePreorderFuel.decodeForestFuel]
  · exact BoundedTree.decodeTree_rejects_trailingTokens 10 10 sampleTree (.leafTok 99) []

/-! ============================================================================
    5. 256-Entry `BoundedMap` Round-Trip, Full-Map Rejection & Wire Negatives
    ============================================================================ -/

/-- Strict total order on `BitVec 32` keys. -/
def u32Order : DecStrictOrder (BitVec 32) where
  lt         := fun a b => decide (a.toNat < b.toNat)
  irrefl     := fun k => by simp
  trans      := fun a b c h1 h2 => by simp at h1 h2 ⊢; omega
  trichotomy := fun a b => by
    by_cases h1 : a.toNat < b.toNat
    · left; simp [h1]
    · by_cases h2 : a.toNat = b.toNat
      · right; left; exact BitVec.eq_of_toNat_eq h2
      · right; right; simp; omega

/-- Symbolic sorted entry generator `[(start, v0), ..., (start + count - 1, v_{count-1})]`. -/
def mkU32RangeEntries (start : Nat) : Nat → List (BitVec 32 × BitVec 32)
  | 0 => []
  | n + 1 =>
    (BitVec.ofNat 32 start, BitVec.ofNat 32 (start * 10 + 1)) :: mkU32RangeEntries (start + 1) n

private theorem mkU32RangeEntries_length (start n : Nat) :
    (mkU32RangeEntries start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [mkU32RangeEntries, ih]

private theorem mkU32RangeEntries_sorted :
    ∀ (n start : Nat), start + n ≤ 2 ^ 32 →
      StrictlySorted u32Order.lt (mkU32RangeEntries start n)
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | k + 2, start, hbound => by
    unfold mkU32RangeEntries StrictlySorted
    have hlt : u32Order.lt (BitVec.ofNat 32 start) (BitVec.ofNat 32 (start + 1)) = true := by
      unfold u32Order
      simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨hlt, mkU32RangeEntries_sorted (k + 1) (start + 1) (by omega)⟩

private theorem mkU32RangeEntries_lookup_none :
    ∀ (n start k : Nat), start + n ≤ k → k < 2 ^ 32 →
      BoundedMap.lookupEntries u32Order (BitVec.ofNat 32 k) (mkU32RangeEntries start n) = none
  | 0, _, _, _, _ => rfl
  | m + 1, start, k, hle, hlt32 => by
    unfold mkU32RangeEntries BoundedMap.lookupEntries
    have hlt : u32Order.lt (BitVec.ofNat 32 start) (BitVec.ofNat 32 k) = true := by
      unfold u32Order
      simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt32]
      omega
    have hnot : u32Order.lt (BitVec.ofNat 32 k) (BitVec.ofNat 32 start) = false :=
      u32Order.asymm hlt
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, hlt]
    exact mkU32RangeEntries_lookup_none m (start + 1) k (by omega) hlt32

private theorem mkU32RangeEntries_lookup_some :
    ∀ (n start k : Nat), start ≤ k → k < start + n → start + n ≤ 2 ^ 32 →
      BoundedMap.lookupEntries u32Order (BitVec.ofNat 32 k) (mkU32RangeEntries start n) =
        some (BitVec.ofNat 32 (k * 10 + 1))
  | 0, _, _, _, hlt, _ => by omega
  | m + 1, start, k, hge, hlt, hbound => by
    unfold mkU32RangeEntries BoundedMap.lookupEntries
    by_cases heq : k = start
    · subst heq
      simp [u32Order.irrefl]
    · have hgt : u32Order.lt (BitVec.ofNat 32 start) (BitVec.ofNat 32 k) = true := by
        unfold u32Order
        simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hnot : u32Order.lt (BitVec.ofNat 32 k) (BitVec.ofNat 32 start) = false :=
        u32Order.asymm hgt
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, hgt]
      exact mkU32RangeEntries_lookup_some m (start + 1) k (by omega) (by omega) (by omega)

/-- Concrete 256-entry `BoundedMap` (proving NO 4-slot cap exists!). -/
def map256 : BoundedMap (BitVec 32) (BitVec 32) u32Order 256 where
  entries := mkU32RangeEntries 0 256
  sorted  := mkU32RangeEntries_sorted 256 0 (by decide)
  capOk   := by rw [mkU32RangeEntries_length]; exact Nat.le_refl 256

/-- 256-entry `BoundedMap` positive + full-map rejection + overwrite-at-cap theorem! -/
theorem pos_map256_roundTrip_and_full_reject :
    map256.size = 256 ∧
    (BoundedMap.encodeMap u32WireCodec u32WireCodec map256).length ≤ 4 + 256 * 8 ∧
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 (4 + 256 * 8)
      (BoundedMap.encodeMap u32WireCodec u32WireCodec map256) = .ok map256 ∧
    map256.insert 256#32 999#32 = .error .full ∧
    (∃ m', map256.insert 42#32 999#32 = .ok m' ∧ m'.size = 256 ∧ m'.lookup 42#32 = some 999#32) := by
  have hsize : map256.size = 256 := mkU32RangeEntries_length 0 256
  have hbound : (BoundedMap.encodeMap u32WireCodec u32WireCodec map256).length ≤ 4 + 256 * 8 :=
    BoundedMap.encodeMap_size_bound u32WireCodec u32WireCodec map256
  have hrt := BoundedMap.decodeMap_encodeMap u32WireCodec u32WireCodec map256 (by decide) hbound
  have hfresh : map256.lookup 256#32 = none :=
    mkU32RangeEntries_lookup_none 256 0 256 (by decide) (by decide)
  have hfull := BoundedMap.insert_full_rejects map256 256#32 999#32 hsize hfresh
  have hex42 : map256.lookup 42#32 = some (BitVec.ofNat 32 (42 * 10 + 1)) :=
    mkU32RangeEntries_lookup_some 256 0 42 (by decide) (by decide) (by decide)
  have hovw := BoundedMap.insert_overwrite_at_cap map256 42#32 _ 999#32 hex42
  exact ⟨hsize, hbound, hrt, hfull, by simpa [hsize] using hovw⟩

/-- Negative wire rejections for `BoundedMap`: duplicate key, unsorted key, over-capacity (257 > 256),
    trailing bytes, size-limit exceeded, and malformed short buffer. -/
theorem neg_map_wire_rejections :
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
      (encodeU32LE 2 ++ BoundedMap.encodePairs u32WireCodec u32WireCodec [(5#32, 1#32), (5#32, 2#32)]) =
      .error .duplicateKey ∧
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
      (encodeU32LE 2 ++ BoundedMap.encodePairs u32WireCodec u32WireCodec [(9#32, 1#32), (3#32, 2#32)]) =
      .error .unsortedKeys ∧
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
      (encodeU32LE 257 ++ []) = .error .overCapacity ∧
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
      (BoundedMap.encodeMap u32WireCodec u32WireCodec map256 ++ [0xFF]) =
      .error .trailingBytes ∧
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 16
      (BoundedMap.encodeMap u32WireCodec u32WireCodec map256) =
      .error .sizeLimitExceeded ∧
    BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096 [0x01, 0x02] =
      .error .malformedEncoding := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BoundedMap.decodeMap_rejects_duplicateKey u32WireCodec u32WireCodec u32Order 256 4096
      5#32 1#32 2#32 (by decide) (by decide)
  · exact BoundedMap.decodeMap_rejects_unsortedKeys u32WireCodec u32WireCodec u32Order 256 4096
      9#32 3#32 1#32 2#32 (by decide) (by decide) (by decide)
  · exact BoundedMap.decodeMap_rejects_overCapacity u32WireCodec u32WireCodec u32Order 256 4096
      257 [] (by decide) (by decide) (by decide)
  · have hbound : (BoundedMap.encodeMap u32WireCodec u32WireCodec map256 ++ [0xFF]).length ≤ 4096 := by
      have hb : (BoundedMap.encodeMap u32WireCodec u32WireCodec map256).length ≤ 4 + 256 * (4 + 4) :=
        BoundedMap.encodeMap_size_bound u32WireCodec u32WireCodec map256
      rw [List.length_append, List.length_singleton]
      omega
    exact BoundedMap.decodeMap_rejects_trailingBytes u32WireCodec u32WireCodec map256 0xFF []
      (by decide) hbound
  · apply BoundedMap.decodeMap_rejects_sizeLimitExceeded
    unfold BoundedMap.encodeMap
    rw [List.length_append, encodeU32LE_length]
    have hlen : (BoundedMap.encodePairs u32WireCodec u32WireCodec map256.entries).length = 256 * 8 := by
      have hall : ∀ xs : List (BitVec 32 × BitVec 32),
          (BoundedMap.encodePairs u32WireCodec u32WireCodec xs).length = xs.length * 8 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons p rest ih =>
          rcases p with ⟨k, v⟩
          simp only [BoundedMap.encodePairs, List.length_append, List.length_cons, ih]
          have hk : (u32WireCodec.encode k).length = 4 := rfl
          have hv : (u32WireCodec.encode v).length = 4 := rfl
          rw [hk, hv]; omega
      rw [hall]
      have hsize : map256.entries.length = 256 := mkU32RangeEntries_length 0 256
      rw [hsize]
    omega
  · exact BoundedMap.decodeMap_rejects_malformed_short u32WireCodec u32WireCodec u32Order 256 4096
      [0x01, 0x02] (by decide) (by decide)

/-! ============================================================================
    6. `BoundedSeq`, Comprehensions, Stable Filter & Bounds Rejections
    ============================================================================ -/

def sampleByteSeq : BoundedSeq UInt8 2 8 where
  data  := [5, 2, 5, 1, 7]
  minOk := by decide
  maxOk := by decide

theorem pos_boundedSeq_ops_and_laws :
    BoundedSeq.decodeSeq u8WireCodec 2 8 64 (BoundedSeq.encodeSeq u8WireCodec sampleByteSeq) =
      .ok sampleByteSeq ∧
    (sampleByteSeq.filterStable (fun b => decide (5 ≤ b.toNat))).data = [5, 5, 7] ∧
    BoundedSeq.distinct [3, 1, 3, 2, 1] = [3, 1, 2] ∧
    BoundedSeq.groupBy (fun x : Nat × Nat => x.1) [(1, 10), (2, 20), (1, 30)] =
      [(1, [(1, 10), (1, 30)]), (2, [(2, 20)])] ∧
    BoundedSeq.sumInt (fun x : Int => x) ([10, -3] ++ [4, 5]) =
      BoundedSeq.sumInt (fun x : Int => x) [10, -3] +
        BoundedSeq.sumInt (fun x : Int => x) [4, 5] ∧
    BoundedSeq.countPred (fun n : Nat => decide (n > 2)) ([1, 3, 5] ++ [2, 4]) =
      BoundedSeq.countPred (fun n : Nat => decide (n > 2)) [1, 3, 5] +
        BoundedSeq.countPred (fun n : Nat => decide (n > 2)) [2, 4] :=
  ⟨ BoundedSeq.decodeSeq_encodeSeq u8WireCodec sampleByteSeq (by decide) (by decide)
  , rfl, rfl, rfl
  , BoundedSeq.sumInt_append _ _ _
  , BoundedSeq.countPred_append _ _ _ ⟩

theorem neg_boundedSeq_rejections :
    sampleByteSeq.slice 4 2 0 8 = .error .invalidRange ∧
    sampleByteSeq.slice 0 6 0 8 = .error .outOfBounds ∧
    sampleByteSeq.concat sampleByteSeq 0 8 = .error .capacityExceeded ∧
    BoundedSeq.mkChecked (T := UInt8) 3 8 [1, 2] = .error .belowMinLen :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    7. `CanonRat`, Checked Arithmetic & `ApproxSpec`
    ============================================================================ -/

def ratNeg3Over2 : CanonRat := CanonRat.normalize (-6) 4 (by decide)
def ratZeroNorm  : CanonRat := CanonRat.normalize 0 7 (by decide)

def approx11Over10 : ApproxSpec Nat where
  domain     := [10, 11, 12]
  feasible   := fun _ => True
  cost       := CanonRat.ofNat
  ratio      := CanonRat.normalize 11 10 (by decide)
  ratioGeOne := by decide
  nonEmpty   := ⟨10, by simp, trivial⟩
  nonNeg     := fun x _ _ => by unfold CanonRat.le CanonRat.zero CanonRat.ofNat CanonRat.ofInt; simp

theorem pos_canonRat_and_approx :
    ratNeg3Over2.num = -3 ∧ ratNeg3Over2.den = 2 ∧
    ratZeroNorm = CanonRat.zero ∧
    CanonRat.decode (CanonRat.encode ratNeg3Over2) = .ok ratNeg3Over2 ∧
    approx11Over10.Satisfies 10 ∧
    approx11Over10.Satisfies 11 ∧
    ¬ approx11Over10.Satisfies 12 := by
  refine ⟨rfl, rfl, rfl, CanonRat.decode_encode ratNeg3Over2, ?_, ?_, ?_⟩
  · exact approx11Over10.optimal_satisfies (by simp [approx11Over10]) trivial
      (fun y hy _ => by
        simp only [approx11Over10, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> decide)
  · refine ⟨by simp [approx11Over10], trivial, 10, by simp [approx11Over10], trivial, ?_, by decide⟩
    intro y hy _
    simp only [approx11Over10, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  · rintro ⟨_, _, opt, hoptMem, _, hoptMin, hratio⟩
    have hle10 := hoptMin 10 (by simp [approx11Over10]) trivial
    simp only [approx11Over10, List.mem_cons, List.not_mem_nil, or_false] at hoptMem
    rcases hoptMem with rfl | rfl | rfl
    · exact absurd hratio (by decide)
    · exact absurd hle10 (by decide)
    · exact absurd hle10 (by decide)

theorem neg_canonRat_and_arith_rejections :
    CanonRat.decode (3, 0) = .error .zeroDen ∧
    CanonRat.decode (2, 4) = .error .nonCanonical ∧
    CanonRat.decode (0, 2) = .error .nonCanonical ∧
    CanonRat.div ratNeg3Over2 CanonRat.zero = .error .divByZero ∧
    i64DivChecked I64_MIN I64_NEG_ONE = .error .overflow ∧
    i64DivChecked 1#64 0#64 = .error .divByZero ∧
    i64RemChecked I64_MIN I64_NEG_ONE = .ok 0#64 ∧
    u64AddChecked 0xffffffffffffffff#64 1#64 = .error .overflow ∧
    u64ShlChecked 1#64 64 = .error .shiftOutOfRange := by
  refine ⟨CanonRat.decode_rejects_zeroDen 3,
          CanonRat.decode_rejects_nonCanonical_gcd 2 4 (by decide) (by decide),
          CanonRat.decode_rejects_nonCanonical_zero 2 (by decide),
          CanonRat.div_zero_err ratNeg3Over2,
          i64DivChecked_minDivNegOne,
          i64DivChecked_divByZero 1#64,
          i64RemChecked_minRemNegOne,
          rfl,
          u64ShlChecked_oob 1#64 64 (Nat.le_refl 64)⟩

/-! ============================================================================
    8. Reflection Stratification Self-Level Rejection
    ============================================================================ -/

theorem neg_reflection_stratification :
    (∀ L : StratLevel, ¬ StratValid L L) ∧
    (∀ L : StratLevel, ¬ StratValid L 0) ∧
    (∀ {L : StratLevel} (q : QuotedSpec L), ¬ QuotedSubterm q q) :=
  ⟨stratValid_irrefl, stratValid_zero_impossible, fun q => stratified_no_self_quotation q⟩

/-! ============================================================================
    9. Trace Deadlines (`K` vs `K + 1`), Correlation, Stalled Clock & Epoch Policy
    ============================================================================ -/

inductive TraceEv where
  | trigger (id : Nat)
  | response (id : Nat)
  | cancel (id : Nat)
  | tick
  | idle
  | badEnv
  | trigAndResp (id : Nat)
  deriving DecidableEq, BEq, Repr

def respMon2 : ResponseMonitorSpec TraceEv Nat where
  deadlineK := 2
  triggerId := fun e => match e with | .trigger id | .trigAndResp id => some id | _ => none
  responseId := fun e => match e with | .response id | .trigAndResp id => some id | _ => none
  cancelId := fun e => match e with | .cancel id => some id | _ => none
  isTick := fun e => match e with | .tick => true | _ => false
  assumeStepOk := fun e => match e with | .badEnv => false | _ => true

def prefTickK : FinTrace TraceEv := [.trigger 1, .tick, .tick, .response 1]
def prefTickKPlus1 : FinTrace TraceEv := [.trigger 1, .tick, .tick, .tick, .response 1]
def prefUnmatchedId : FinTrace TraceEv := [.trigger 1, .tick, .response 2, .tick, .tick]
def prefStalled : FinTrace TraceEv := [.trigger 1, .idle, .idle]
def prefSimultaneous : FinTrace TraceEv := [.trigAndResp 7]
def prefCancelled : FinTrace TraceEv := [.trigger 3, .tick, .cancel 3]
def prefBadEnv : FinTrace TraceEv := [.trigger 1, .badEnv, .response 1]

/-- Exact deadline boundary, correlation, simultaneous, cancellation, stalled clock,
    and assumption violation tests. -/
theorem pos_neg_trace_monitor_boundaries :
    -- 1. Response at tick K = 2 satisfies BOTH the finite monitor AND infinite `WithinTicks`!
    (respMon2.evalPrefix prefTickK = { verdict := .satisfied, assumptionViolated := false, activeCount := 0 }) ∧
    respMon2.toWithinTicks (fun i => prefTickK.getD i .idle) ∧
    -- 2. Response at tick K + 1 = 3 violates, and EVERY infinite extension violates `WithinTicks`!
    (respMon2.evalPrefix prefTickKPlus1).verdict = .violated ∧
    (∀ tr : InfTrace TraceEv, IsPrefix prefTickKPlus1 tr → ¬ respMon2.toWithinTicks tr) ∧
    -- 3. Unmatched response ID (2 ≠ 1) is ignored and fails at tick 3!
    (respMon2.evalPrefix prefUnmatchedId).verdict = .violated ∧
    -- 4. Simultaneous trigger+response and matching cancellation both satisfy!
    (respMon2.evalPrefix prefSimultaneous).verdict = .satisfied ∧
    (respMon2.evalPrefix prefCancelled).verdict = .satisfied ∧
    -- 5. Stalled clock stays `.pending` (NEVER falsely `.satisfied`), and admits violating infinite
    --    extensions for BOTH `WithinTicks` and `Eventually`!
    (respMon2.evalPrefix prefStalled = { verdict := .pending, assumptionViolated := false, activeCount := 1 }) ∧
    (∃ tr : InfTrace TraceEv, IsPrefix prefStalled tr ∧ ¬ respMon2.toWithinTicks tr) ∧
    (∃ tr : InfTrace TraceEv, IsPrefix prefStalled tr ∧
      ¬ Eventually (fun s t => (respMon2.responseId (s t)).isSome = true) tr) ∧
    -- 6. Environment assumption violation is tracked independently of guarantee verdict!
    (respMon2.evalPrefix prefBadEnv = { verdict := .satisfied, assumptionViolated := true, activeCount := 0 }) ∧
    -- 7. Strong `Until` vs weak `WeakUntil` separation!
    (let tr : InfTrace Bool := fun _ => true
     WeakUntil (fun s t => s t = true) (fun s t => s t = false) tr ∧
     ¬ Until (fun s t => s t = true) (fun s t => s t = false) tr) := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, rfl, weakUntil_strictly_weaker_than_until⟩
  · intro t0 htrig
    match t0 with
    | 0 => exact ⟨3, by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
    | 1 | 2 | 3 => simp [prefTickK, respMon2] at htrig
    | n + 4 =>
      have hge : prefTickK.length ≤ n + 4 := by simp [prefTickK]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, respMon2] at htrig
  · intro tr hpref
    exact respMon2.monitor_violated_implies_inf_violated prefTickKPlus1 tr hpref rfl
  · exact respMon2.monitor_pending_not_proved prefStalled rfl .idle rfl rfl
  · exact ResponseMonitorSpec.monitorEventually_pending_not_proved
      (fun e => (respMon2.responseId e).isSome) prefStalled rfl .idle rfl

/-- Clock/epoch policy tests: same-epoch regression rejected, stalled clock valid,
    epoch change suspends lease authority until explicit proved recovery! -/
theorem pos_neg_clock_epoch_policy :
    let st0 : ClockEpochState := { lastEpoch := 1, lastTicks := 10, authorityValid := true }
    clockAdvance st0 { epoch := 1, ticks := 9 } = .error .sameEpochRegression ∧
    clockAdvance st0 { epoch := 1, ticks := 10 } = .ok st0 ∧
    (∃ st1,
      clockAdvance st0 { epoch := 2, ticks := 0 } = .ok st1 ∧
      st1.authorityValid = false ∧
      clockAuthorizeLease st1 100 = .error .authoritySuspended ∧
      clockAuthorizeLease (clockRecoverEpoch st1 true) 100 = .ok true) := by
  dsimp only
  refine ⟨clockAdvance_rejects_sameEpoch_regression _ _ rfl (by decide),
          clockAdvance_stalled_ok _, ?_⟩
  obtain ⟨st1, hadv, hauth, hlease⟩ :=
    clockAdvance_epoch_change_suspends_authority
      { lastEpoch := 1, lastTicks := 10, authorityValid := true }
      { epoch := 2, ticks := 0 } (by decide) 100
  refine ⟨st1, hadv, hauth, hlease, ?_⟩
  unfold clockAdvance at hadv
  simp only [beq_iff_eq, show ¬ (2 = 1) by decide, ↓reduceIte, Except.ok.injEq] at hadv
  subst hadv
  rfl

/-! ============================================================================
    10. Finite Distributions, Non-Normalized Mass, Uniform-Thirds Impossibility
        & Unbounded `Prob(eventually(P))` Rejection
    ============================================================================ -/

def halfRat : CanonRat := CanonRat.normalize 1 2 (by decide)
def thirdRat : CanonRat := CanonRat.normalize 1 3 (by decide)
def twoThirdsRat : CanonRat := CanonRat.normalize 2 3 (by decide)

theorem pos_neg_distributions_and_thirds :
    (mkNormalizedDist [(true, thirdRat), (false, twoThirdsRat)]).isOk = true ∧
    mkNormalizedDist (A := Bool) [] = .error .emptySupport ∧
    mkNormalizedDist [(true, CanonRat.zero), (false, CanonRat.one)] = .error .nonPositiveWeight ∧
    mkNormalizedDist [(true, halfRat), (false, thirdRat)] = .error .massNotOne ∧
    (∀ (k : Nat) (f : BitVec k → Fin 3), ¬ RealizesFairBitUniform3 k f) ∧
    classifyDistQuery .unboundedEventuallyProb = .error .unboundedHorizonNotFinite ∧
    (let source : FinDist Bool := FinDist.pure true
     RealizesDist source id (FinDist.pure true) ∧ ¬ (∀ b : Bool, b = true)) ∧
    ((∀ _ : Bool, True) ∧ ¬ RealizesDist DistRefines.biasedCoin id DistRefines.fairCoin) :=
  ⟨ by decide
  , mkNormalizedDist_rejects_empty
  , rfl
  , mkNormalizedDist_rejects_massNotOne [(true, halfRat), (false, thirdRat)]
      (by decide)
      (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide)
      (by decide)
  , uniform_thirds_impossible_on_fair_bits
  , unbounded_eventually_prob_rejected
  , distRealized_not_implies_universalSafety
  , universalSafety_not_implies_distRealized ⟩

/-! ============================================================================
    Aggregate Sanity Theorem for `WrelaCI.All` Axiom Closure
    ============================================================================ -/

/-- Proposition bundling every positive and negative theorem so a single `#print axioms`
    query over `WrelaCI.All.wrela_all_sanity_check` audits all transitive axioms. -/
def BoundedValuesSanityProp : Prop :=
    -- 1. Cyclic graph reachability
    graphPath cyclicEdge n0 n0 ∧
    graphPath cyclicEdge n0 n3 ∧
    ¬ graphPath cyclicEdge n3 n0 ∧
    ¬ graphPath cyclicEdge n0 n4 ∧
    (graphReachable cyclicEdge n4 n4 ∧ ¬ graphPath cyclicEdge n4 n4) ∧
    -- 2. Shortest-path optimality & lexicographic tie-breaking
    ([v0, v3] ∈ simplePathDomain hopTieAdj v0 v3 ∧
     [v0, v1, v3] ∈ simplePathDomain hopTieAdj v0 v3 ∧
     findShortestPath hopTieAdj v0 v3 = some [v0, v3] ∧
     (shortestPathBest hopTieAdj v0 v3).Satisfies (some [v0, v3])) ∧
    ¬ (shortestPathBest hopTieAdj v0 v3).Satisfies (some [v0, v1, v3]) ∧
    ([v0, v1, v3] ∈ simplePathDomain lexTieAdj v0 v3 ∧
     [v0, v2, v3] ∈ simplePathDomain lexTieAdj v0 v3 ∧
     findShortestPath lexTieAdj v0 v3 = some [v0, v1, v3] ∧
     (shortestPathBest lexTieAdj v0 v3).Satisfies (some [v0, v1, v3])) ∧
    ¬ (shortestPathBest lexTieAdj v0 v3).Satisfies (some [v0, v2, v3]) ∧
    (findShortestPath lexTieAdj v3 v0 = none ∧
     (shortestPathBest lexTieAdj v3 v0).Satisfies none) ∧
    -- 3. Negative recursion rejected
    (isPositive negRecDirectFormula = false ∧
     isPositive negRecNestedFormula = false ∧
     isPositive posWithBaseNegFormula = true) ∧
    -- 4. Bounded trees
    (BoundedTree.decodeTree 5 3 (BoundedTree.encodeTree sampleBoundedTree) = .ok sampleBoundedTree ∧
     sampleTree.fold (fun a => a) (fun a cs => a + cs.foldl (· + ·) 0) = 36) ∧
    (BoundedTree.decodeTree 10 3 deepTree4.encodePreorder = .error .overMaxDepth ∧
     BoundedTree.decodeTree 4 10 sampleTree.encodePreorder = .error .overMaxNodes ∧
     BoundedTree.decodeTree (A := Nat) 10 10 [.nodeTok 1 2, .leafTok 2] = .error .truncated ∧
     BoundedTree.decodeTree 10 10 (sampleTree.encodePreorder ++ [.leafTok 99]) =
       .error .trailingTokens) ∧
    -- 5. 256-entry BoundedMap + full-map & wire rejections
    (map256.size = 256 ∧
     (BoundedMap.encodeMap u32WireCodec u32WireCodec map256).length ≤ 4 + 256 * 8 ∧
     BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 (4 + 256 * 8)
       (BoundedMap.encodeMap u32WireCodec u32WireCodec map256) = .ok map256 ∧
     map256.insert 256#32 999#32 = .error .full ∧
     (∃ m', map256.insert 42#32 999#32 = .ok m' ∧ m'.size = 256 ∧ m'.lookup 42#32 = some 999#32)) ∧
    (BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
       (encodeU32LE 2 ++ BoundedMap.encodePairs u32WireCodec u32WireCodec [(5#32, 1#32), (5#32, 2#32)]) =
       .error .duplicateKey ∧
     BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
       (encodeU32LE 2 ++ BoundedMap.encodePairs u32WireCodec u32WireCodec [(9#32, 1#32), (3#32, 2#32)]) =
       .error .unsortedKeys ∧
     BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
       (encodeU32LE 257 ++ []) = .error .overCapacity ∧
     BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096
       (BoundedMap.encodeMap u32WireCodec u32WireCodec map256 ++ [0xFF]) =
       .error .trailingBytes ∧
     BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 16
       (BoundedMap.encodeMap u32WireCodec u32WireCodec map256) =
       .error .sizeLimitExceeded ∧
     BoundedMap.decodeMap u32WireCodec u32WireCodec u32Order 256 4096 [0x01, 0x02] =
       .error .malformedEncoding) ∧
    -- 6. BoundedSeq & aggregations
    (BoundedSeq.decodeSeq u8WireCodec 2 8 64 (BoundedSeq.encodeSeq u8WireCodec sampleByteSeq) =
       .ok sampleByteSeq ∧
     (sampleByteSeq.filterStable (fun b => decide (5 ≤ b.toNat))).data = [5, 5, 7] ∧
     BoundedSeq.distinct [3, 1, 3, 2, 1] = [3, 1, 2] ∧
     BoundedSeq.groupBy (fun x : Nat × Nat => x.1) [(1, 10), (2, 20), (1, 30)] =
       [(1, [(1, 10), (1, 30)]), (2, [(2, 20)])] ∧
     BoundedSeq.sumInt (fun x : Int => x) ([10, -3] ++ [4, 5]) =
       BoundedSeq.sumInt (fun x : Int => x) [10, -3] +
         BoundedSeq.sumInt (fun x : Int => x) [4, 5] ∧
     BoundedSeq.countPred (fun n : Nat => decide (n > 2)) ([1, 3, 5] ++ [2, 4]) =
       BoundedSeq.countPred (fun n : Nat => decide (n > 2)) [1, 3, 5] +
         BoundedSeq.countPred (fun n : Nat => decide (n > 2)) [2, 4]) ∧
    (sampleByteSeq.slice 4 2 0 8 = .error .invalidRange ∧
     sampleByteSeq.slice 0 6 0 8 = .error .outOfBounds ∧
     sampleByteSeq.concat sampleByteSeq 0 8 = .error .capacityExceeded ∧
     BoundedSeq.mkChecked (T := UInt8) 3 8 [1, 2] = .error .belowMinLen) ∧
    -- 7. CanonRat, checked arithmetic & ApproxSpec
    (ratNeg3Over2.num = -3 ∧ ratNeg3Over2.den = 2 ∧
     ratZeroNorm = CanonRat.zero ∧
     CanonRat.decode (CanonRat.encode ratNeg3Over2) = .ok ratNeg3Over2 ∧
     approx11Over10.Satisfies 10 ∧
     approx11Over10.Satisfies 11 ∧
     ¬ approx11Over10.Satisfies 12) ∧
    (CanonRat.decode (3, 0) = .error .zeroDen ∧
     CanonRat.decode (2, 4) = .error .nonCanonical ∧
     CanonRat.decode (0, 2) = .error .nonCanonical ∧
     CanonRat.div ratNeg3Over2 CanonRat.zero = .error .divByZero ∧
     i64DivChecked I64_MIN I64_NEG_ONE = .error .overflow ∧
     i64DivChecked 1#64 0#64 = .error .divByZero ∧
     i64RemChecked I64_MIN I64_NEG_ONE = .ok 0#64 ∧
     u64AddChecked 0xffffffffffffffff#64 1#64 = .error .overflow ∧
     u64ShlChecked 1#64 64 = .error .shiftOutOfRange) ∧
    -- 8. Reflection stratification
    ((∀ L : StratLevel, ¬ StratValid L L) ∧
     (∀ L : StratLevel, ¬ StratValid L 0) ∧
     (∀ {L : StratLevel} (q : QuotedSpec L), ¬ QuotedSubterm q q)) ∧
    -- 9. Trace deadlines, monitor soundness & clock/epoch policy
    ((respMon2.evalPrefix prefTickK = { verdict := .satisfied, assumptionViolated := false, activeCount := 0 }) ∧
     respMon2.toWithinTicks (fun i => prefTickK.getD i .idle) ∧
     (respMon2.evalPrefix prefTickKPlus1).verdict = .violated ∧
     (∀ tr : InfTrace TraceEv, IsPrefix prefTickKPlus1 tr → ¬ respMon2.toWithinTicks tr) ∧
     (respMon2.evalPrefix prefUnmatchedId).verdict = .violated ∧
     (respMon2.evalPrefix prefSimultaneous).verdict = .satisfied ∧
     (respMon2.evalPrefix prefCancelled).verdict = .satisfied ∧
     (respMon2.evalPrefix prefStalled = { verdict := .pending, assumptionViolated := false, activeCount := 1 }) ∧
     (∃ tr : InfTrace TraceEv, IsPrefix prefStalled tr ∧ ¬ respMon2.toWithinTicks tr) ∧
     (∃ tr : InfTrace TraceEv, IsPrefix prefStalled tr ∧
       ¬ Eventually (fun s t => (respMon2.responseId (s t)).isSome = true) tr) ∧
     (respMon2.evalPrefix prefBadEnv = { verdict := .satisfied, assumptionViolated := true, activeCount := 0 }) ∧
     (let tr : InfTrace Bool := fun _ => true
      WeakUntil (fun s t => s t = true) (fun s t => s t = false) tr ∧
      ¬ Until (fun s t => s t = true) (fun s t => s t = false) tr)) ∧
    (let st0 : ClockEpochState := { lastEpoch := 1, lastTicks := 10, authorityValid := true }
     clockAdvance st0 { epoch := 1, ticks := 9 } = .error .sameEpochRegression ∧
     clockAdvance st0 { epoch := 1, ticks := 10 } = .ok st0 ∧
     (∃ st1,
       clockAdvance st0 { epoch := 2, ticks := 0 } = .ok st1 ∧
       st1.authorityValid = false ∧
       clockAuthorizeLease st1 100 = .error .authoritySuspended ∧
       clockAuthorizeLease (clockRecoverEpoch st1 true) 100 = .ok true)) ∧
    -- 10. Distributions, uniform-thirds impossibility & unbounded horizon rejection
    ((mkNormalizedDist [(true, thirdRat), (false, twoThirdsRat)]).isOk = true ∧
     mkNormalizedDist (A := Bool) [] = .error .emptySupport ∧
     mkNormalizedDist [(true, CanonRat.zero), (false, CanonRat.one)] = .error .nonPositiveWeight ∧
     mkNormalizedDist [(true, halfRat), (false, thirdRat)] = .error .massNotOne ∧
     (∀ (k : Nat) (f : BitVec k → Fin 3), ¬ RealizesFairBitUniform3 k f) ∧
     classifyDistQuery .unboundedEventuallyProb = .error .unboundedHorizonNotFinite ∧
     (let source : FinDist Bool := FinDist.pure true
      RealizesDist source id (FinDist.pure true) ∧ ¬ (∀ b : Bool, b = true)) ∧
     ((∀ _ : Bool, True) ∧ ¬ RealizesDist DistRefines.biasedCoin id DistRefines.fairCoin))

theorem bounded_values_sanity_check : BoundedValuesSanityProp :=
  ⟨ pos_cyclic_path_0_0
  , pos_cyclic_path_0_3
  , neg_cyclic_not_path_3_0
  , neg_cyclic_not_path_0_4
  , pos_cyclic_reachable_4_4_not_path
  , pos_shortestPath_hops_tie
  , neg_shortestPath_wrong_hops_rejected
  , pos_shortestPath_lex_tie
  , neg_shortestPath_wrong_lex_tie_rejected
  , pos_shortestPath_empty_none
  , neg_recursive_negation_rejected
  , pos_boundedTree_roundTrip_and_fold
  , neg_boundedTree_rejections
  , pos_map256_roundTrip_and_full_reject
  , neg_map_wire_rejections
  , pos_boundedSeq_ops_and_laws
  , neg_boundedSeq_rejections
  , pos_canonRat_and_approx
  , neg_canonRat_and_arith_rejections
  , neg_reflection_stratification
  , pos_neg_trace_monitor_boundaries
  , pos_neg_clock_epoch_policy
  , pos_neg_distributions_and_thirds
  ⟩

end WrelaCI.BoundedValuesTests
