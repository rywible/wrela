/-
  DelegatedCertProof.lean:
  v4 AC 3 — Core #8 stratified reflection (`Spec` as data + runtime `verify_cert`)
  and 6-kernel proof of `delegated_compute_satisfies_host_spec` &
  `delegated_with_fallback_satisfies_host_spec` (`specs/v4/delegated_cert.wrela`).

  Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide`, zero floats.
-/
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Core.DataAndStreams

namespace WrelaDomainTargets.DelegatedCert

open WrelaCore.Semantics
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.DataAndStreams

/-- Target 256-bit `BehaviorId` digest for delegated shortest-path routing offload. -/
def TARGET_ROUTING_BID : BehaviorId := 0x726f7574696e6730#256

/-- 6-edge weighted routing query payload `(w01, w02, w21, w13, w23, w03)`. -/
structure RoutingWeights where
  w01 : Nat
  w02 : Nat
  w21 : Nat
  w13 : Nat
  w23 : Nat
  w03 : Nat
  deriving DecidableEq, BEq, Repr

/-- Weighted 4-node directed graph corresponding to `RoutingWeights`. -/
def routingGraphOf (w : RoutingWeights) : FinGraph :=
  { numNodes := 4
    edges :=
      [ { src := 0, dst := 1, weight := w.w01 }
      , { src := 0, dst := 2, weight := w.w02 }
      , { src := 2, dst := 1, weight := w.w21 }
      , { src := 1, dst := 3, weight := w.w13 }
      , { src := 2, dst := 3, weight := w.w23 }
      , { src := 0, dst := 3, weight := w.w03 } ] }

/-- Succinct O(1) Bellman-potential + witness-path certificate produced by an untrusted worker. -/
structure ShortestPathCert where
  d1      : Nat
  d2      : Nat
  pathTag : Nat  -- 0 => 0->3, 1 => 0->2->3, 2 => 0->1->3, 3 => 0->2->1->3
  deriving DecidableEq, BEq, Repr

/-- Runtime O(1) `CertVerifier` checking the Bellman dual inequalities and witness path cost. -/
def routingCertVerifier : CertVerifier RoutingWeights Nat ShortestPathCert where
  verifyCert bid w d3 cert :=
    (bid == TARGET_ROUTING_BID) &&
    decide (cert.d1 ≤ w.w01) &&
    decide (cert.d2 ≤ w.w02) &&
    decide (cert.d1 ≤ cert.d2 + w.w21) &&
    decide (d3 ≤ cert.d1 + w.w13) &&
    decide (d3 ≤ cert.d2 + w.w23) &&
    decide (d3 ≤ w.w03) &&
    match cert.pathTag with
    | 0 => decide (w.w03 = d3)
    | 1 => decide (w.w02 + w.w23 = d3)
    | 2 => decide (w.w01 + w.w13 = d3)
    | 3 => decide (w.w02 + w.w21 + w.w13 = d3)
    | _ => false

/-- Proved soundness of `routingCertVerifier`: whenever `verifyCert` accepts `(w, d3, cert)`,
    `HasShortestPath (routingGraphOf w) 0 3 d3` is mathematically guaranteed to hold! -/
theorem routingCertVerifier_sound :
    verifyCertSound routingCertVerifier TARGET_ROUTING_BID
      (fun w d3 => HasShortestPath (routingGraphOf w) 0 3 d3) := by
  intro w d3 cert hv
  unfold routingCertVerifier at hv
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hd1_01, hd2_02⟩, hd1_21⟩, hd3_13⟩, hd3_23⟩, hd3_03⟩, htag⟩ := hv
  let g := routingGraphOf w
  let dist : Nat → Nat
    | 0 => 0
    | 1 => cert.d1
    | 2 => cert.d2
    | _ => d3
  have hrelax : ∀ e ∈ g.edges, dist e.dst ≤ dist e.src + e.weight := by
    intro e he
    simp only [g, routingGraphOf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dist] <;> omega
  let e01 : WEdge := { src := 0, dst := 1, weight := w.w01 }
  let e02 : WEdge := { src := 0, dst := 2, weight := w.w02 }
  let e21 : WEdge := { src := 2, dst := 1, weight := w.w21 }
  let e13 : WEdge := { src := 1, dst := 3, weight := w.w13 }
  let e23 : WEdge := { src := 2, dst := 3, weight := w.w23 }
  let e03 : WEdge := { src := 0, dst := 3, weight := w.w03 }
  have h0 : 0 < g.numNodes := by simp [g, routingGraphOf]
  have h1 : 1 < g.numNodes := by simp [g, routingGraphOf]
  have h2 : 2 < g.numNodes := by simp [g, routingGraphOf]
  have h3 : 3 < g.numNodes := by simp [g, routingGraphOf]
  cases hpt : cert.pathTag with
  | zero =>
    rw [hpt] at htag
    simp only [decide_eq_true_eq] at htag
    let wit : GraphPath g 0 3 :=
      GraphPath.cons e03 (by simp [g, routingGraphOf, e03]) rfl rfl h0 h3
        (GraphPath.nil 3 h3)
    exact shortestPath_of_potential dist 0 3 rfl hrelax wit (by simp [wit, GraphPath.cost, e03, dist, htag])
  | succ k =>
    cases k with
    | zero =>
      rw [hpt] at htag
      simp only [decide_eq_true_eq] at htag
      let wit : GraphPath g 0 3 :=
        GraphPath.cons e02 (by simp [g, routingGraphOf, e02]) rfl rfl h0 h2
          (GraphPath.cons e23 (by simp [g, routingGraphOf, e23]) rfl rfl h2 h3
            (GraphPath.nil 3 h3))
      exact shortestPath_of_potential dist 0 3 rfl hrelax wit (by simp [wit, GraphPath.cost, e02, e23, dist]; omega)
    | succ k2 =>
      cases k2 with
      | zero =>
        rw [hpt] at htag
        simp only [decide_eq_true_eq] at htag
        let wit : GraphPath g 0 3 :=
          GraphPath.cons e01 (by simp [g, routingGraphOf, e01]) rfl rfl h0 h1
            (GraphPath.cons e13 (by simp [g, routingGraphOf, e13]) rfl rfl h1 h3
              (GraphPath.nil 3 h3))
        exact shortestPath_of_potential dist 0 3 rfl hrelax wit (by simp [wit, GraphPath.cost, e01, e13, dist]; omega)
      | succ k3 =>
        cases k3 with
        | zero =>
          rw [hpt] at htag
          simp only [decide_eq_true_eq] at htag
          let wit : GraphPath g 0 3 :=
            GraphPath.cons e02 (by simp [g, routingGraphOf, e02]) rfl rfl h0 h2
              (GraphPath.cons e21 (by simp [g, routingGraphOf, e21]) rfl rfl h2 h1
                (GraphPath.cons e13 (by simp [g, routingGraphOf, e13]) rfl rfl h1 h3
                  (GraphPath.nil 3 h3)))
          exact shortestPath_of_potential dist 0 3 rfl hrelax wit (by simp [wit, GraphPath.cost, e02, e21, e13, dist]; omega)
        | succ _ =>
          rw [hpt] at htag
          simp at htag

/-- Verified local fallback shortest-path solver used whenever an untrusted coprocessor
    supplies an invalid or forged certificate. -/
def localRoutingFallback (w : RoutingWeights) : Nat :=
  min (min (min w.w01 (w.w02 + w.w21) + w.w13) (w.w02 + w.w23)) w.w03

/-- Proved correctness of `localRoutingFallback`. -/
theorem localRoutingFallback_sound (w : RoutingWeights) :
    HasShortestPath (routingGraphOf w) 0 3 (localRoutingFallback w) := by
  let d1 := min w.w01 (w.w02 + w.w21)
  let d3 := localRoutingFallback w
  have hv : ∃ tag, routingCertVerifier.verifyCert TARGET_ROUTING_BID w d3 ⟨d1, w.w02, tag⟩ = true := by
    by_cases h0 : w.w03 ≤ min (d1 + w.w13) (w.w02 + w.w23)
    · refine ⟨0, ?_⟩
      unfold routingCertVerifier; simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [d3, d1, localRoutingFallback] <;> omega
    · by_cases h1 : w.w02 + w.w23 ≤ d1 + w.w13
      · refine ⟨1, ?_⟩
        unfold routingCertVerifier; simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [d3, d1, localRoutingFallback] <;> omega
      · by_cases h2 : w.w01 ≤ w.w02 + w.w21
        · refine ⟨2, ?_⟩
          unfold routingCertVerifier; simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [d3, d1, localRoutingFallback] <;> omega
        · refine ⟨3, ?_⟩
          unfold routingCertVerifier; simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [d3, d1, localRoutingFallback] <;> omega
  obtain ⟨tag, hok⟩ := hv
  exact routingCertVerifier_sound w d3 ⟨d1, w.w02, tag⟩ hok

/-- Core #8 runtime verifiable offload theorem (`delegated_compute_satisfies_host_spec`):
    for ANY (even arbitrarily adversarial) untrusted remote coprocessor `untrustedWorker`,
    every output admitted through `runDelegated routingCertVerifier TARGET_ROUTING_BID`
    is guaranteed to satisfy `HasShortestPath (routingGraphOf w) 0 3 out`! -/
theorem delegated_routing_satisfies_host_spec
    (untrustedWorker : RoutingWeights → Nat × ShortestPathCert)
    (w : RoutingWeights) (out : Nat)
    (hrun : runDelegated routingCertVerifier TARGET_ROUTING_BID untrustedWorker w = some out) :
    HasShortestPath (routingGraphOf w) 0 3 out :=
  delegated_compute_satisfies_host_spec routingCertVerifier_sound untrustedWorker w out hrun

/-- Total verifiable offload with verified fallback (`delegated_with_fallback_satisfies_host_spec`):
    for ANY adversarial worker (including one returning forged certificates), the gateway
    ALWAYS produces the exact shortest path! -/
theorem delegated_routing_with_fallback_sound
    (untrustedWorker : RoutingWeights → Nat × ShortestPathCert)
    (w : RoutingWeights) :
    HasShortestPath (routingGraphOf w) 0 3
      (runDelegatedWithFallback routingCertVerifier TARGET_ROUTING_BID
        untrustedWorker localRoutingFallback w) :=
  delegated_with_fallback_satisfies_host_spec (domain := fun _ => True) routingCertVerifier_sound
    untrustedWorker localRoutingFallback (fun x _ => localRoutingFallback_sound x) w trivial

/-- General Core #8 `PureSpecDef` runtime delegation soundness via `pureSpecCertVerifier_sound`. -/
theorem pureSpec_delegated_compute_sound (bid : BehaviorId) (d : PureSpecDef) (htie : d.tie = .any)
    (untrustedWorker : PureInput → List U64 × Unit) (inp : PureInput) (out : List U64)
    (hrun : runDelegated (pureSpecCertVerifier bid d) bid untrustedWorker inp = some out) :
    denotePureValid d inp out :=
  delegated_compute_satisfies_host_spec (pureSpecCertVerifier_sound bid d htie) untrustedWorker inp out hrun

/-- Concrete Core #8 stratified reflection witness: a level-1 gateway spec quoting a level-0
    target spec strictly satisfies `depth ≤ level` and cannot quote itself (`¬ QuotedSubterm q q`). -/
def quotedTargetLevel0 : QuotedSpec 0 :=
  QuotedSpec.base [TARGET_ROUTING_BID.extractLsb' 0 64]

def quotedGatewayLevel1 : QuotedSpec 1 :=
  QuotedSpec.metaSpec [0x6761746577617931#64] quotedTargetLevel0 (by decide)

theorem stratified_reflection_anti_paradox :
    quotedTargetLevel0.depth = 0 ∧
    quotedGatewayLevel1.depth = 1 ∧
    quotedGatewayLevel1.depth ≤ 1 ∧
    (∀ lvl : StratLevel, ¬ (lvl < lvl)) ∧
    (∀ {lvl : StratLevel} (q : QuotedSpec lvl), ¬ QuotedSubterm q q) :=
  ⟨rfl, rfl, quotedSpec_depth_le_level quotedGatewayLevel1,
   fun lvl => Nat.lt_irrefl lvl,
   fun q => quotedSpec_no_self_level q⟩

end WrelaDomainTargets.DelegatedCert
