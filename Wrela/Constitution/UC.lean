/-
  Wrela.Constitution.UC: Core #5 distributed traces, pi-calculus channel-handle
  mobility, async unreliable network & crash-recovery semantics, Byzantine fault
  thresholds with cryptographic accountability/blame, game-theoretic incentives,
  causal partial order & temporal liveness, and Universal Composability (UC)
  simulation refinement with the UC Composition Theorem.

  Zero ISA dependence: depends strictly on `Wrela.Semantics`.
  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import Wrela.Semantics

namespace Wrela.Constitution.UC

open Wrela.Semantics

/-! ## Section 1: Identifiers, Mobility Events, and Dynamic Cluster State -/

/-- Cryptographic trust-domain principal identifier. -/
abbrev PrincipalId := Nat

/-- First-class passable communication channel / capability identifier. -/
abbrev ChanId := Nat

/-- Dynamic actor / node identifier inside a distributed cluster. -/
abbrev NodeId := Nat

/-- Core #5 observable actor events covering messaging, pi-calculus channel
    allocation and capability mobility, dynamic actor spawn, crash-recovery,
    and Byzantine equivocation. -/
inductive ActorEvent where
  | send                (src : NodeId) (chan : ChanId) (payload : List U64)
  | recv                (dst : NodeId) (chan : ChanId) (payload : List U64)
  | spawn               (parent : NodeId) (child : NodeId) (owner : PrincipalId) (initCaps : List ChanId)
  | newChan             (creator : NodeId) (chan : ChanId)
  | passCap             (src : NodeId) (dst : NodeId) (viaChan : ChanId) (cap : ChanId)
  | crash               (node : NodeId)
  | recover             (node : NodeId)
  | byzantineEquivocate (node : NodeId) (principal : PrincipalId) (round : Nat) (val1 val2 : U64)
  deriving DecidableEq, BEq, Repr

/-- Actor node performing a given `ActorEvent`. -/
def ActorEvent.actorNode : ActorEvent → NodeId
  | .send src _ _                     => src
  | .recv dst _ _                     => dst
  | .spawn parent _ _ _               => parent
  | .newChan creator _                => creator
  | .passCap src _ _ _                => src
  | .crash node                       => node
  | .recover node                     => node
  | .byzantineEquivocate node _ _ _ _ => node

/-- Per-node state separating durable WAL state from volatile ephemeral state
    and tracking dynamically held channel capabilities. -/
structure NodeState where
  owner      : PrincipalId
  durableWal : List U64
  ephemeral  : List U64
  caps       : List ChanId
  alive      : Bool
  byzantine  : Bool
  deriving DecidableEq, BEq, Repr

/-- Packet in transit over an asynchronous unreliable network, optionally
    carrying a delegated channel capability (pi-calculus link mobility). -/
structure NetPacket where
  chan           : ChanId
  src            : NodeId
  dst            : NodeId
  payload        : List U64
  transferredCap : Option ChanId := none
  deriving DecidableEq, BEq, Repr

/-- Asymmetric network partition map: `part src dst = true` blocks delivery
    from `src` to `dst` while still permitting `part dst src = false`. -/
abbrev PartitionMap := NodeId → NodeId → Bool

/-- No active network partitions. -/
def PartitionMap.none : PartitionMap := fun _ _ => false

/-- One-way (asymmetric) partition blocking `src → dst` only. -/
def PartitionMap.oneWay (src dst : NodeId) : PartitionMap :=
  fun u v => u == src && v == dst

theorem PartitionMap.oneWay_asymmetric (u v : NodeId) (hne : u ≠ v) :
    PartitionMap.oneWay u v u v = true ∧ PartitionMap.oneWay u v v u = false := by
  simp [PartitionMap.oneWay, hne, Ne.symm hne]

/-- Dynamic actor cluster configuration. -/
structure ClusterState where
  nodes     : NodeId → Option NodeState
  nextNode  : NodeId
  nextChan  : ChanId
  inFlight  : List NetPacket
  partition : PartitionMap
  history   : List ActorEvent

/-- Functional update of a single node slot in `ClusterState`. -/
def ClusterState.setNode (st : ClusterState) (nid : NodeId) (ns : NodeState) : ClusterState :=
  { st with nodes := fun k => if k = nid then some ns else st.nodes k }

@[simp]
theorem ClusterState.setNode_same (st : ClusterState) (nid : NodeId) (ns : NodeState) :
    (st.setNode nid ns).nodes nid = some ns := by
  simp [ClusterState.setNode]

@[simp]
theorem ClusterState.setNode_ne (st : ClusterState) (nid other : NodeId) (ns : NodeState)
    (hne : other ≠ nid) :
    (st.setNode nid ns).nodes other = st.nodes other := by
  simp [ClusterState.setNode, hne]

/-- Byzantine fault threshold predicate: at most `f` of the `n` principals
    `0 .. n - 1` are Byzantine. -/
def atMostFaulty (f n : Nat) (isByz : PrincipalId → Bool) : Prop :=
  (List.range n).countP isByz ≤ f

/-- Cluster-level Byzantine consistency: every cluster node's `byzantine` flag
    agrees with the principal fault assignment `isByz`, which satisfies
    `atMostFaulty f n`. -/
def ClusterByzantineBounded (f n : Nat) (isByz : PrincipalId → Bool) (st : ClusterState) : Prop :=
  atMostFaulty f n isByz ∧
  ∀ nid ns, st.nodes nid = some ns → ns.owner < n ∧ ns.byzantine = isByz ns.owner

/-- Helper: append a sent packet and event to `ClusterState`. -/
def sendMsgState (st : ClusterState) (src dst : NodeId) (chan : ChanId) (payload : List U64) :
    ClusterState :=
  let pkt : NetPacket := { chan := chan, src := src, dst := dst, payload := payload }
  let ev := ActorEvent.send src chan payload
  { st with inFlight := pkt :: st.inFlight, history := st.history ++ [ev] }

/-- Helper: deliver a packet to `pkt.dst`, transferring any carried capability. -/
def recvMsgState (st : ClusterState) (pre post : List NetPacket) (pkt : NetPacket)
    (ns : NodeState) : ClusterState :=
  let newCaps := match pkt.transferredCap with
    | none   => ns.caps
    | some c => if c ∈ ns.caps then ns.caps else c :: ns.caps
  let ns' := { ns with caps := newCaps }
  let ev := ActorEvent.recv pkt.dst pkt.chan pkt.payload
  { (st.setNode pkt.dst ns') with
    inFlight := pre ++ post
    history := st.history ++ [ev] }

/-- Helper: allocate fresh channel `st.nextChan` for `creator`. -/
def newChanState (st : ClusterState) (creator : NodeId) (ns : NodeState) : ClusterState :=
  let c := st.nextChan
  let ns' := { ns with caps := c :: ns.caps }
  let ev := ActorEvent.newChan creator c
  { (st.setNode creator ns') with
    nextChan := c + 1
    history := st.history ++ [ev] }

/-- Helper: send capability `cap` from `src` to `dst` over `viaChan`. -/
def passCapState (st : ClusterState) (src dst : NodeId) (viaChan cap : ChanId) : ClusterState :=
  let pkt : NetPacket :=
    { chan := viaChan, src := src, dst := dst, payload := [], transferredCap := some cap }
  let ev := ActorEvent.passCap src dst viaChan cap
  { st with inFlight := pkt :: st.inFlight, history := st.history ++ [ev] }

/-- Helper: dynamically spawn a new node at `st.nextNode`. -/
def spawnNodeState (st : ClusterState) (parent : NodeId) (owner : PrincipalId)
    (initWal : List U64) (initCaps : List ChanId) : ClusterState :=
  let child := st.nextNode
  let childState : NodeState :=
    { owner := owner, durableWal := initWal, ephemeral := [],
      caps := initCaps, alive := true, byzantine := false }
  let ev := ActorEvent.spawn parent child owner initCaps
  { (st.setNode child childState) with
    nextNode := child + 1
    history := st.history ++ [ev] }

/-- Helper: crash `nid`, preserving `durableWal` and wiping `ephemeral`. -/
def crashNodeState (st : ClusterState) (nid : NodeId) (ns : NodeState) : ClusterState :=
  let ns' := { ns with alive := false, ephemeral := [] }
  let ev := ActorEvent.crash nid
  { (st.setNode nid ns') with history := st.history ++ [ev] }

/-- Helper: recover `nid`, preserving `durableWal` with empty `ephemeral`. -/
def recoverNodeState (st : ClusterState) (nid : NodeId) (ns : NodeState) : ClusterState :=
  let ns' := { ns with alive := true, ephemeral := [] }
  let ev := ActorEvent.recover nid
  { (st.setNode nid ns') with history := st.history ++ [ev] }

/-- Asynchronous unreliable network and dynamic mobility transition relation.
    Models arbitrary delay and reordering (delivering any packet from `inFlight`),
    packet drop, packet duplication, arbitrary asymmetric partitions, crash-stop
    and crash-recovery with durable WAL preservation and ephemeral state wipe,
    fresh channel allocation, capability passing, dynamic actor spawn, and
    Byzantine equivocation. -/
inductive AsyncNetStep : ClusterState → Option ActorEvent → ClusterState → Prop
  | sendMsg {st : ClusterState} {src dst : NodeId} {ns : NodeState}
      {chan : ChanId} {payload : List U64}
      (hnode : st.nodes src = some ns)
      (halive : ns.alive = true)
      (hcap : chan ∈ ns.caps) :
      AsyncNetStep st (some (.send src chan payload)) (sendMsgState st src dst chan payload)

  | recvMsg {st : ClusterState} {pre post : List NetPacket} {pkt : NetPacket}
      {ns : NodeState}
      (hflight : st.inFlight = pre ++ pkt :: post)
      (hnode : st.nodes pkt.dst = some ns)
      (halive : ns.alive = true)
      (hcap : pkt.chan ∈ ns.caps)
      (hpart : st.partition pkt.src pkt.dst = false) :
      AsyncNetStep st (some (.recv pkt.dst pkt.chan pkt.payload)) (recvMsgState st pre post pkt ns)

  | dropMsg {st : ClusterState} {pre post : List NetPacket} {pkt : NetPacket}
      (hflight : st.inFlight = pre ++ pkt :: post) :
      AsyncNetStep st none { st with inFlight := pre ++ post }

  | dupMsg {st : ClusterState} {pkt : NetPacket}
      (hin : pkt ∈ st.inFlight) :
      AsyncNetStep st none { st with inFlight := pkt :: st.inFlight }

  | reorderMsg {st : ClusterState} {p1 p2 : NetPacket} {pre post : List NetPacket}
      (hflight : st.inFlight = pre ++ p1 :: p2 :: post) :
      AsyncNetStep st none { st with inFlight := pre ++ p2 :: p1 :: post }

  | setPartition {st : ClusterState} (part' : PartitionMap) :
      AsyncNetStep st none { st with partition := part' }

  | newChan {st : ClusterState} {creator : NodeId} {ns : NodeState}
      (hnode : st.nodes creator = some ns)
      (halive : ns.alive = true) :
      AsyncNetStep st (some (.newChan creator st.nextChan)) (newChanState st creator ns)

  | passCap {st : ClusterState} {src dst : NodeId} {ns : NodeState}
      {viaChan cap : ChanId}
      (hnode : st.nodes src = some ns)
      (halive : ns.alive = true)
      (hvia : viaChan ∈ ns.caps)
      (hcap : cap ∈ ns.caps) :
      AsyncNetStep st (some (.passCap src dst viaChan cap)) (passCapState st src dst viaChan cap)

  | spawnNode {st : ClusterState} {parent : NodeId} {ns : NodeState}
      {owner : PrincipalId} {initWal : List U64} {initCaps : List ChanId}
      (hnode : st.nodes parent = some ns)
      (halive : ns.alive = true)
      (hcaps : ∀ c, c ∈ initCaps → c ∈ ns.caps)
      (hfresh : st.nodes st.nextNode = none) :
      AsyncNetStep st (some (.spawn parent st.nextNode owner initCaps))
        (spawnNodeState st parent owner initWal initCaps)

  | appendWal {st : ClusterState} {nid : NodeId} {ns : NodeState} {entry : U64}
      (hnode : st.nodes nid = some ns)
      (halive : ns.alive = true) :
      AsyncNetStep st none (st.setNode nid { ns with durableWal := ns.durableWal ++ [entry] })

  | crashNode {st : ClusterState} {nid : NodeId} {ns : NodeState}
      (hnode : st.nodes nid = some ns)
      (halive : ns.alive = true) :
      AsyncNetStep st (some (.crash nid)) (crashNodeState st nid ns)

  | recoverNode {st : ClusterState} {nid : NodeId} {ns : NodeState}
      (hnode : st.nodes nid = some ns)
      (hcrashed : ns.alive = false) :
      AsyncNetStep st (some (.recover nid)) (recoverNodeState st nid ns)

  | byzantineEquivocateStep {st : ClusterState} {nid : NodeId} {ns : NodeState}
      {round : Nat} {val1 val2 : U64}
      (hnode : st.nodes nid = some ns)
      (halive : ns.alive = true)
      (hbyz : ns.byzantine = true)
      (hne : val1 ≠ val2) :
      AsyncNetStep st (some (.byzantineEquivocate nid ns.owner round val1 val2))
        { st with history := st.history ++ [.byzantineEquivocate nid ns.owner round val1 val2] }

/-- Multi-step reflexive-transitive closure of `AsyncNetStep`. -/
inductive AsyncNetSteps : ClusterState → ClusterState → Prop
  | refl (st : ClusterState) : AsyncNetSteps st st
  | step {s0 s1 s2 : ClusterState} {ev : Option ActorEvent}
      (h1 : AsyncNetStep s0 ev s1) (h2 : AsyncNetSteps s1 s2) :
      AsyncNetSteps s0 s2

/-- Fresh channel and node allocators are strictly monotone across every network step. -/
theorem asyncNetStep_counters_mono {s s' : ClusterState} {ev : Option ActorEvent}
    (h : AsyncNetStep s ev s') :
    s.nextChan ≤ s'.nextChan ∧ s.nextNode ≤ s'.nextNode := by
  cases h <;> simp [sendMsgState, recvMsgState, newChanState, passCapState,
    spawnNodeState, crashNodeState, recoverNodeState, ClusterState.setNode]

/-- Crash followed by recovery preserves a node's durable WAL bit-for-bit while
    resetting ephemeral state to empty. -/
theorem crash_recover_preserves_durableWal (st : ClusterState) (nid : NodeId) (ns : NodeState)
    (hnode : st.nodes nid = some ns) (halive : ns.alive = true) :
    ∃ st1 st2 : ClusterState,
      AsyncNetStep st (some (.crash nid)) st1 ∧
      AsyncNetStep st1 (some (.recover nid)) st2 ∧
      ∃ ns2, st2.nodes nid = some ns2 ∧
        ns2.durableWal = ns.durableWal ∧
        ns2.ephemeral = [] ∧
        ns2.alive = true := by
  let st1 : ClusterState := crashNodeState st nid ns
  have hcrash : AsyncNetStep st (some (.crash nid)) st1 :=
    AsyncNetStep.crashNode hnode halive
  have hnode1 : st1.nodes nid = some { ns with alive := false, ephemeral := [] } := by
    simp [st1, crashNodeState]
  have hrec : AsyncNetStep st1 (some (.recover nid))
      (recoverNodeState st1 nid { ns with alive := false, ephemeral := [] }) :=
    AsyncNetStep.recoverNode hnode1 rfl
  refine ⟨st1, _, hcrash, hrec, { ns with alive := true, ephemeral := [] }, ?_, rfl, rfl, rfl⟩
  simp [recoverNodeState, ClusterState.setNode]

/-- Capability freshness confinement: if all existing capabilities in a cluster
    (held by nodes or carried in flight) are `< st.nextChan`, then every
    `AsyncNetStep` preserves this upper bound against `st'.nextChan`. -/
def CapsBounded (st : ClusterState) : Prop :=
  (∀ nid ns c, st.nodes nid = some ns → c ∈ ns.caps → c < st.nextChan) ∧
  (∀ pkt c, pkt ∈ st.inFlight → pkt.transferredCap = some c → c < st.nextChan)

theorem asyncNetStep_preserves_capsBounded {st st' : ClusterState} {ev : Option ActorEvent}
    (hb : CapsBounded st) (hstep : AsyncNetStep st ev st') :
    CapsBounded st' := by
  rcases hb with ⟨hnodes, hflight⟩
  cases hstep with
  | @sendMsg src dst ns chan payload hnode _ _ =>
    refine ⟨hnodes, fun pkt c hin hcap => ?_⟩
    simp only [sendMsgState] at hin
    rcases List.mem_cons.mp hin with rfl | hrest
    · cases hcap
    · exact hflight pkt c hrest hcap
  | @recvMsg pre post pkt ns hfl hnode _ _ _ =>
    refine ⟨fun nid ns' c hlookup hc => ?_, fun p c hin hcap => ?_⟩
    · simp only [recvMsgState] at hlookup
      by_cases heq : nid = pkt.dst
      · subst heq
        simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
        subst hlookup
        cases htc : pkt.transferredCap with
        | none =>
          simp only [htc] at hc
          exact hnodes pkt.dst ns c hnode hc
        | some tc =>
          simp only [htc] at hc
          split at hc
          · exact hnodes pkt.dst ns c hnode hc
          · rcases List.mem_cons.mp hc with rfl | hrest
            · have hinPkt : pkt ∈ st.inFlight := by rw [hfl]; simp
              exact hflight pkt c hinPkt htc
            · exact hnodes pkt.dst ns c hnode hrest
      · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
        exact hnodes nid ns' c hlookup hc
    · simp only [recvMsgState] at hin
      have hinOrig : p ∈ st.inFlight := by
        rw [hfl]
        rcases List.mem_append.mp hin with hpre | hpost
        · exact List.mem_append.mpr (Or.inl hpre)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
      exact hflight p c hinOrig hcap
  | @dropMsg pre post pkt hfl =>
    refine ⟨hnodes, fun p c hin hcap => ?_⟩
    have hinOrig : p ∈ st.inFlight := by
      rw [hfl]
      rcases List.mem_append.mp hin with hpre | hpost
      · exact List.mem_append.mpr (Or.inl hpre)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
    exact hflight p c hinOrig hcap
  | @dupMsg pkt hinPkt =>
    refine ⟨hnodes, fun p c hin hcap => ?_⟩
    rcases List.mem_cons.mp hin with rfl | hrest
    · exact hflight p c hinPkt hcap
    · exact hflight p c hrest hcap
  | @reorderMsg p1 p2 pre post hfl =>
    refine ⟨hnodes, fun p c hin hcap => ?_⟩
    have hinOrig : p ∈ st.inFlight := by
      rw [hfl]
      simp only [List.mem_append, List.mem_cons] at hin ⊢
      rcases hin with hpre | rfl | rfl | hpost
      · exact Or.inl hpre
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hpost))
    exact hflight p c hinOrig hcap
  | setPartition _ =>
    exact ⟨hnodes, hflight⟩
  | @newChan creator ns hnode _ =>
    refine ⟨fun nid ns' c hlookup hc => ?_, fun p c hin hcap => ?_⟩
    · simp only [newChanState] at hlookup ⊢
      by_cases heq : nid = creator
      · subst heq
        simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
        subst hlookup
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hnodes nid ns c hnode hrest)
      · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
        exact Nat.lt_succ_of_lt (hnodes nid ns' c hlookup hc)
    · simp only [newChanState] at hin ⊢
      exact Nat.lt_succ_of_lt (hflight p c hin hcap)
  | @passCap src dst ns viaChan cap hnode _ _ hcap =>
    refine ⟨hnodes, fun p c hin htc => ?_⟩
    simp only [passCapState] at hin ⊢
    rcases List.mem_cons.mp hin with rfl | hrest
    · simp only [Option.some.injEq] at htc
      subst htc
      exact hnodes src ns cap hnode hcap
    · exact hflight p c hrest htc
  | @spawnNode parent ns owner initWal initCaps hnode _ hcaps _ =>
    refine ⟨fun nid ns' c hlookup hc => ?_, hflight⟩
    simp only [spawnNodeState] at hlookup ⊢
    by_cases heq : nid = st.nextNode
    · subst heq
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes parent ns c hnode (hcaps c hc)
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' c hlookup hc
  | @appendWal nid0 ns entry hnode _ =>
    refine ⟨fun nid ns' c hlookup hc => ?_, hflight⟩
    by_cases heq : nid = nid0
    · subst heq
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes nid ns c hnode hc
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' c hlookup hc
  | @crashNode nid0 ns hnode _ =>
    refine ⟨fun nid ns' c hlookup hc => ?_, hflight⟩
    simp only [crashNodeState] at hlookup ⊢
    by_cases heq : nid = nid0
    · subst heq
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes nid ns c hnode hc
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' c hlookup hc
  | @recoverNode nid0 ns hnode _ =>
    refine ⟨fun nid ns' c hlookup hc => ?_, hflight⟩
    simp only [recoverNodeState] at hlookup ⊢
    by_cases heq : nid = nid0
    · subst heq
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes nid ns c hnode hc
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' c hlookup hc
  | byzantineEquivocateStep _ _ _ _ =>
    exact ⟨hnodes, hflight⟩

/-! ## Section 2: Causal Partial Order (`HappensBefore`) & Temporal Trace Logic -/

/-- A causal trace pairs an event sequence with explicit direct causal
    dependencies (local program order, send-before-receive, spawn-before-child,
    and channel-creation-before-use). -/
structure CausalTrace where
  events      : List ActorEvent
  directEdges : List (Nat × Nat)
  deriving DecidableEq, BEq, Repr

/-- A causal trace is well-formed when every direct causal dependency `(i, j)`
    references valid event indices and respects causal order (`i < j`, i.e., no
    effect precedes or equals its cause). -/
def CausalTrace.wellFormed (tr : CausalTrace) : Prop :=
  ∀ e, e ∈ tr.directEdges → e.1 < e.2 ∧ e.2 < tr.events.length

/-- Direct causal edge relation on a `CausalTrace`. -/
def DirectCausal (tr : CausalTrace) (e1 e2 : Nat) : Prop :=
  (e1, e2) ∈ tr.directEdges

/-- Lamport happens-before relation `e1 ≺ e2`: transitive closure of
    direct causal dependencies on `tr`. -/
inductive HappensBefore (tr : CausalTrace) : Nat → Nat → Prop
  | single {e1 e2 : Nat} (h : DirectCausal tr e1 e2) :
      HappensBefore tr e1 e2
  | trans {e1 e2 e3 : Nat}
      (h12 : HappensBefore tr e1 e2) (h23 : HappensBefore tr e2 e3) :
      HappensBefore tr e1 e3

/-- Every happens-before pair strictly increases the causal linearization index
    in a well-formed trace. -/
theorem happensBefore_lt {tr : CausalTrace} (hwf : tr.wellFormed) {e1 e2 : Nat}
    (h : HappensBefore tr e1 e2) : e1 < e2 := by
  induction h with
  | single hd => exact (hwf _ hd).1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- Transitivity of `HappensBefore`. -/
theorem happensBefore_trans {tr : CausalTrace} {e1 e2 e3 : Nat}
    (h12 : HappensBefore tr e1 e2) (h23 : HappensBefore tr e2 e3) :
    HappensBefore tr e1 e3 :=
  HappensBefore.trans h12 h23

/-- Irreflexivity (strictness) of `HappensBefore` on any well-formed causal trace. -/
theorem happensBefore_irrefl {tr : CausalTrace} (hwf : tr.wellFormed) (e : Nat) :
    ¬ HappensBefore tr e e := by
  intro h
  exact Nat.lt_irrefl e (happensBefore_lt hwf h)

/-- Asymmetry of `HappensBefore` on any well-formed causal trace:
    together with `happensBefore_irrefl` and `happensBefore_trans`, this
    proves `HappensBefore tr` is a strict partial order. -/
theorem happensBefore_asymm {tr : CausalTrace} (hwf : tr.wellFormed) {e1 e2 : Nat}
    (h12 : HappensBefore tr e1 e2) : ¬ HappensBefore tr e2 e1 := by
  intro h21
  exact happensBefore_irrefl hwf e1 (HappensBefore.trans h12 h21)

/-- Concurrency predicate: neither event causally precedes the other. -/
def Concurrent (tr : CausalTrace) (e1 e2 : Nat) : Prop :=
  ¬ HappensBefore tr e1 e2 ∧ ¬ HappensBefore tr e2 e1

/-- Lamport logical clock consistency: every well-formed causal trace admits a
    monotone clock `L : Nat → Nat` strictly respecting `HappensBefore`. -/
theorem lamport_clock_consistent {tr : CausalTrace} (hwf : tr.wellFormed) :
    ∃ L : Nat → Nat, ∀ e1 e2, HappensBefore tr e1 e2 → L e1 < L e2 :=
  ⟨fun e => e, fun _ _ h => happensBefore_lt hwf h⟩

/-- Infinite execution trace over state/event domain `α`. -/
abbrev InfTrace (α : Type) := Nat → α

/-- Temporal predicate over infinite traces. -/
abbrev TracePred (α : Type) := InfTrace α → Prop

/-- Suffix of an infinite trace starting at position `k`. -/
def suffix {α : Type} (t : InfTrace α) (k : Nat) : InfTrace α :=
  fun n => t (n + k)

@[simp]
theorem suffix_zero {α : Type} (t : InfTrace α) : suffix t 0 = t := by
  funext n; simp [suffix]

theorem suffix_add {α : Type} (t : InfTrace α) (j k : Nat) :
    suffix (suffix t j) k = suffix t (j + k) := by
  funext n; simp [suffix, Nat.add_assoc, Nat.add_comm k j]

/-- LTL `□ P` (`Always`): `P` holds on every suffix of the trace. -/
def Always {α : Type} (P : TracePred α) : TracePred α :=
  fun t => ∀ k : Nat, P (suffix t k)

/-- LTL `◇ P` (`Eventually`): `P` holds on some suffix of the trace. -/
def Eventually {α : Type} (P : TracePred α) : TracePred α :=
  fun t => ∃ k : Nat, P (suffix t k)

/-- LTL `P U Q` (`Until`): `Q` eventually holds at some `k`, and `P` holds at
    every strict prefix `j < k`. -/
def Until {α : Type} (P Q : TracePred α) : TracePred α :=
  fun t => ∃ k : Nat, Q (suffix t k) ∧ ∀ j : Nat, j < k → P (suffix t j)

/-- Weak fairness (`◇□ enabled → □◇ taken`): if an action remains continuously
    enabled from some point onward, it is taken infinitely often. -/
def WeakFair {α : Type} (enabled taken : TracePred α) : TracePred α :=
  fun t => Eventually (Always enabled) t → Always (Eventually taken) t

theorem always_now {α : Type} {P : TracePred α} {t : InfTrace α}
    (h : Always P t) : P t := by
  simpa using h 0

theorem always_idemp {α : Type} {P : TracePred α} {t : InfTrace α} :
    Always (Always P) t ↔ Always P t := by
  constructor
  · intro h k
    simpa using h k 0
  · intro h j k
    rw [suffix_add]
    exact h (j + k)

theorem eventually_now {α : Type} {P : TracePred α} {t : InfTrace α}
    (h : P t) : Eventually P t :=
  ⟨0, by simpa using h⟩

theorem until_imp_eventually {α : Type} {P Q : TracePred α} {t : InfTrace α}
    (h : Until P Q t) : Eventually Q t := by
  rcases h with ⟨k, hq, _⟩
  exact ⟨k, hq⟩

theorem always_imp_eventually {α : Type} {P : TracePred α} {t : InfTrace α}
    (h : Always P t) : Always (Eventually P) t :=
  fun k => ⟨0, by simpa using h k⟩

/-- Weak-fairness liveness: if `enabled` holds always and the trace is weakly
    fair for `(enabled, taken)`, then `taken` happens infinitely often. -/
theorem weakFair_infinitely_often {α : Type} {enabled taken : TracePred α}
    {t : InfTrace α} (hen : Always enabled t) (hwf : WeakFair enabled taken t) :
    Always (Eventually taken) t :=
  hwf ⟨0, by simpa using hen⟩

/-- Weak-fairness progress: if whenever `¬ Q` holds continuously from some point
    `enabled` is always satisfied, and any `taken` immediately achieves `Q`,
    then weak fairness guarantees `Eventually Q`. -/
theorem weakFair_progress {α : Type} {enabled taken Q : TracePred α}
    {t : InfTrace α}
    (hen : ∀ k, (∀ j, ¬ Q (suffix t (k + j))) → enabled (suffix t k))
    (htake : ∀ k, taken (suffix t k) → Q (suffix t k))
    (hwf : WeakFair enabled taken t) :
    Eventually Q t := by
  by_cases hq : Eventually Q t
  · exact hq
  · have hnotQ : ∀ m, ¬ Q (suffix t m) := fun m hm => hq ⟨m, hm⟩
    have halwEn : Always enabled t := fun k => hen k (fun j => hnotQ (k + j))
    have htaken := weakFair_infinitely_often halwEn hwf 0
    rcases htaken with ⟨k, hk⟩
    rw [suffix_zero] at hk
    exact ⟨k, htake k hk⟩

/-! ## Section 3: Cryptographic Accountability / Blame & BFT Quorum Forensics -/

/-- Cryptographically signed protocol vote message. -/
structure SignedMsg where
  sender : PrincipalId
  round  : Nat
  view   : Nat
  value  : U64
  sig    : U64
  deriving DecidableEq, BEq, Repr

/-- Abstract signature verification oracle. -/
structure SigScheme where
  verify : PrincipalId → Nat → Nat → U64 → U64 → Bool

/-- Concrete, non-repudiable cryptographic proof of equivocation: two validly
    signed messages from the same `accused` principal in the same `(round, view)`
    endorsing two conflicting values. -/
structure EquivocationProof where
  accused : PrincipalId
  round   : Nat
  view    : Nat
  msg1    : SignedMsg
  msg2    : SignedMsg
  deriving DecidableEq, BEq, Repr

/-- Validity of an `EquivocationProof` under `scheme`. -/
def EquivocationProof.valid (scheme : SigScheme) (p : EquivocationProof) : Prop :=
  p.msg1.sender = p.accused ∧
  p.msg2.sender = p.accused ∧
  p.msg1.round = p.round ∧
  p.msg2.round = p.round ∧
  p.msg1.view = p.view ∧
  p.msg2.view = p.view ∧
  p.msg1.value ≠ p.msg2.value ∧
  scheme.verify p.msg1.sender p.msg1.round p.msg1.view p.msg1.value p.msg1.sig = true ∧
  scheme.verify p.msg2.sender p.msg2.round p.msg2.view p.msg2.value p.msg2.sig = true

/-- Honest-node unforgeability & single-voting law: any valid equivocation proof
    proves the accused principal is Byzantine. -/
def HonestNeverEquivocates (scheme : SigScheme) (isByz : PrincipalId → Bool) : Prop :=
  ∀ p : EquivocationProof, p.valid scheme → isByz p.accused = true

/-- A quorum certificate collecting distinct signed votes for `(round, view, value)`. -/
structure QuorumCert where
  round : Nat
  view  : Nat
  value : U64
  votes : List SignedMsg
  deriving DecidableEq, BEq, Repr

/-- List duplicate-freedom predicate (pure Lean 4, zero external dependencies). -/
def NoDup {α : Type} : List α → Prop
  | []      => True
  | x :: xs => x ∉ xs ∧ NoDup xs

/-- A `QuorumCert` is valid for cluster size `n` and quorum size `qSize` when
    it has at least `qSize` validly signed votes from pairwise distinct
    principals in `{0, ..., n - 1}`, all for `(qc.round, qc.view, qc.value)`. -/
def QuorumCert.valid (scheme : SigScheme) (n qSize : Nat) (qc : QuorumCert) : Prop :=
  qc.votes.length ≥ qSize ∧
  NoDup (qc.votes.map (·.sender)) ∧
  ∀ m, m ∈ qc.votes →
    m.sender < n ∧
    m.round = qc.round ∧
    m.view = qc.view ∧
    m.value = qc.value ∧
    scheme.verify m.sender m.round m.view m.value m.sig = true

private theorem countP_and_add_or {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x && q x) + xs.countP (fun x => p x || q x) =
      xs.countP p + xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> simp <;> omega

private theorem countP_le_length {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem countP_mono {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, x ∈ xs → p x = true → q x = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hp : p x with
    | false =>
      cases q x <;> simp <;> omega
    | true =>
      have hq : q x = true := h x (List.mem_cons_self ..) hp
      rw [hq]
      simp; omega

private theorem countP_filter_eq {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p x <;> simp [ih]

private theorem noDup_range (n : Nat) : NoDup (List.range n) := by
  suffices ∀ a b, NoDup ((List.range b).map (· + a)) by
    simpa using this 0 n
  intro a b
  induction b generalizing a with
  | zero => trivial
  | succ b ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      simp only [Function.comp_apply] at hx
      omega
    · have hfn : ((fun y => y + a) ∘ Nat.succ) = (fun y => y + (a + 1)) := by
        funext y; simp only [Function.comp_apply]; omega
      rw [hfn]
      exact ih (a + 1)

private theorem noDup_filter {α : Type} {xs : List α} (h : NoDup xs) (p : α → Bool) :
    NoDup (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hnot, hnd⟩
    simp only [List.filter_cons]
    cases p x with
    | false => exact ih hnd
    | true =>
      refine ⟨fun hmem => hnot (List.mem_filter.mp hmem).1, ih hnd⟩

private theorem noDup_map_inj {α β : Type} {f : α → β} {xs : List α}
    (hnd : NoDup xs) (hinj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) :
    NoDup (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases hnd with ⟨hnot, hnd'⟩
    refine ⟨?_, ih hnd' (fun a b ha hb => hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy : y = x := hinj y x (List.mem_cons_of_mem _ hy) (List.mem_cons_self ..) hfy
    subst hxy
    exact hnot hy

private theorem countP_eq_zero_of_not_mem (xs : List Nat) (a : Nat) (hnot : a ∉ xs) :
    xs.countP (fun y => y == a) = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.countP_cons]
    have hya : y ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hbe : (y == a) = false := beq_false_of_ne hya
    rw [hbe]
    have hrest := ih (fun hm => hnot (List.mem_cons_of_mem _ hm))
    simp [hrest]

private theorem countP_eq_one_of_mem_noDup (xs : List Nat) (a : Nat)
    (hnd : NoDup xs) (hmem : a ∈ xs) :
    xs.countP (fun x => x == a) = 1 := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    rcases hnd with ⟨hnot, hnd'⟩
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [countP_eq_zero_of_not_mem xs a hnot]
      simp
    · have hxa : x ≠ a := fun h => hnot (h ▸ hrest)
      have hbe : (x == a) = false := beq_false_of_ne hxa
      rw [hbe]
      simp [ih hnd' hrest]

private theorem countP_contains_eq_length (xs ys : List Nat)
    (hndX : NoDup xs) (hndY : NoDup ys) (hsub : ∀ y, y ∈ ys → y ∈ xs) :
    xs.countP (fun x => ys.contains x) = ys.length := by
  induction ys with
  | nil =>
    have h0 : ∀ l : List Nat, l.countP (fun _ => false) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    have hfn : (fun x : Nat => ([] : List Nat).contains x) = (fun _ => false) := by
      funext x; rfl
    rw [hfn, h0 xs]
    rfl
  | cons y ys ih =>
    rcases hndY with ⟨hnotY, hndY'⟩
    have hsub' : ∀ z, z ∈ ys → z ∈ xs := fun z hz => hsub z (List.mem_cons_of_mem _ hz)
    have hrec := ih hndY' hsub'
    have hsplit : ∀ l : List Nat,
        l.countP (fun x => (y :: ys).contains x) =
        l.countP (fun x => x == y) + l.countP (fun x => ys.contains x) := by
      intro l
      induction l with
      | nil => rfl
      | cons z zs ihz =>
        simp only [List.countP_cons]
        by_cases hzy : z = y
        · subst hzy
          have hnotC : ys.contains z = false := by
            cases hc : ys.contains z with
            | false => rfl
            | true => exact absurd (List.contains_iff_mem.mp hc) hnotY
          have hconC : (z :: ys).contains z = true :=
            List.contains_iff_mem.mpr (List.mem_cons_self ..)
          have hzz : (z == z) = true := beq_self_eq_true z
          rw [hconC, hzz, hnotC]
          simp only [↓reduceIte, Bool.false_eq_true, ihz]
          omega
        · have hbe : (z == y) = false := beq_false_of_ne hzy
          have hconEq : (y :: ys).contains z = ys.contains z := by
            cases h1 : (y :: ys).contains z <;> cases h2 : ys.contains z
            · rfl
            · have hm := List.contains_iff_mem.mp h2
              have hm' := List.contains_iff_mem.mpr (List.mem_cons_of_mem y hm)
              rw [hm'] at h1; cases h1
            · have hm := List.contains_iff_mem.mp h1
              rcases List.mem_cons.mp hm with rfl | hrest
              · exact absurd rfl hzy
              · have hm' := List.contains_iff_mem.mpr hrest
                rw [hm'] at h2; cases h2
            · rfl
          rw [hbe, hconEq]
          cases ys.contains z <;> simp only [↓reduceIte, Bool.false_eq_true, ihz] <;> omega
    rw [hsplit xs, countP_eq_one_of_mem_noDup xs y hndX (hsub y (List.mem_cons_self ..)), hrec]
    simp only [List.length_cons]
    omega

private theorem findVote_of_mem {votes : List SignedMsg} {p : PrincipalId}
    (hmem : p ∈ votes.map (·.sender)) :
    ∃ m, m ∈ votes ∧ m.sender = p := by
  rcases List.mem_map.mp hmem with ⟨m, hm, hmp⟩
  exact ⟨m, hm, hmp⟩

/-- Construct a concrete non-repudiable `EquivocationProof` for any principal
    `p` voting in two conflicting valid quorum certificates for the same `(round, view)`. -/
private def buildEquivProof (qc1 qc2 : QuorumCert) (p : PrincipalId) : Option EquivocationProof :=
  match qc1.votes.find? (fun m => m.sender == p), qc2.votes.find? (fun m => m.sender == p) with
  | some m1, some m2 =>
    some { accused := p, round := qc1.round, view := qc1.view, msg1 := m1, msg2 := m2 }
  | _, _ => none

private theorem buildEquivProof_some {scheme : SigScheme} {n q1 q2 : Nat}
    {qc1 qc2 : QuorumCert} {p : PrincipalId}
    (hv1 : qc1.valid scheme n q1) (hv2 : qc2.valid scheme n q2)
    (hround : qc1.round = qc2.round) (hview : qc1.view = qc2.view)
    (hdiff : qc1.value ≠ qc2.value)
    (hp1 : p ∈ qc1.votes.map (·.sender)) (hp2 : p ∈ qc2.votes.map (·.sender)) :
    ∃ ep, buildEquivProof qc1 qc2 p = some ep ∧ ep.accused = p ∧ ep.valid scheme := by
  obtain ⟨m1, hm1, hs1⟩ := findVote_of_mem hp1
  obtain ⟨m2, hm2, hs2⟩ := findVote_of_mem hp2
  have hfind1 : ∃ x, qc1.votes.find? (fun m => m.sender == p) = some x := by
    cases hf : qc1.votes.find? (fun m => m.sender == p) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      have hfalse := List.find?_eq_none.mp hf m1 hm1
      simp [hs1] at hfalse
  have hfind2 : ∃ y, qc2.votes.find? (fun m => m.sender == p) = some y := by
    cases hf : qc2.votes.find? (fun m => m.sender == p) with
    | some y => exact ⟨y, rfl⟩
    | none =>
      have hfalse := List.find?_eq_none.mp hf m2 hm2
      simp [hs2] at hfalse
  rcases hfind1 with ⟨x, hx⟩
  rcases hfind2 with ⟨y, hy⟩
  have hxMem : x ∈ qc1.votes := List.mem_of_find?_eq_some hx
  have hyMem : y ∈ qc2.votes := List.mem_of_find?_eq_some hy
  have hxB := List.find?_some hx
  have hyB := List.find?_some hy
  have hxSender : x.sender = p := beq_iff_eq.mp hxB
  have hySender : y.sender = p := beq_iff_eq.mp hyB
  have ⟨_, hxr, hxv, hxval, hxsig⟩ := hv1.2.2 x hxMem
  have ⟨_, hyr, hyv, hyval, hysig⟩ := hv2.2.2 y hyMem
  refine ⟨{ accused := p, round := qc1.round, view := qc1.view, msg1 := x, msg2 := y }, ?_, rfl, ?_⟩
  · simp [buildEquivProof, hx, hy]
  · refine ⟨hxSender, hySender, hxr, hyr.trans hround.symm, hxv, hyv.trans hview.symm, ?_, hxsig, hysig⟩
    rw [hxval, hyval]
    exact hdiff

/-- **BFT Quorum Intersection OR Cryptographic Blame Theorem (`bft_quorum_intersection_or_blame`)**:
    In a `3f + 1` cluster where two valid quorum certificates `qc1`, `qc2` of
    size `2f + 1` exist for the same `(round, view)`:
    1. Either both quorums agree on the exact same value (`qc1.value = qc2.value`), OR
    2. Their intersection contains an honest principal `h` (`isByz h = false`) that
       signed both conflicting values (linearizable safety boundary), OR
    3. There exists a concrete, non-repudiable list `proofs : List EquivocationProof`
       of length `> f` (`≥ f + 1`) naming pairwise distinct accused principals,
       every one of which has a valid `EquivocationProof` and is Byzantine! -/
theorem bft_quorum_intersection_or_blame
    (scheme : SigScheme) (f : Nat) (isByz : PrincipalId → Bool)
    (qc1 qc2 : QuorumCert)
    (hv1 : qc1.valid scheme (3 * f + 1) (2 * f + 1))
    (hv2 : qc2.valid scheme (3 * f + 1) (2 * f + 1))
    (hround : qc1.round = qc2.round)
    (hview : qc1.view = qc2.view) :
    qc1.value = qc2.value ∨
    (∃ h : PrincipalId, h < 3 * f + 1 ∧ isByz h = false ∧
      h ∈ qc1.votes.map (·.sender) ∧ h ∈ qc2.votes.map (·.sender)) ∨
    (∃ proofs : List EquivocationProof,
      f < proofs.length ∧
      NoDup (proofs.map (·.accused)) ∧
      ∀ ep, ep ∈ proofs → ep.valid scheme ∧ isByz ep.accused = true) := by
  by_cases hval : qc1.value = qc2.value
  · exact Or.inl hval
  · let n := 3 * f + 1
    let s1 := qc1.votes.map (·.sender)
    let s2 := qc2.votes.map (·.sender)
    let p1 : Nat → Bool := fun x => s1.contains x
    let p2 : Nat → Bool := fun x => s2.contains x
    have hsub1 : ∀ x, x ∈ s1 → x ∈ List.range n := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hv1.2.2 m hm).1
    have hsub2 : ∀ x, x ∈ s2 → x ∈ List.range n := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hv2.2.2 m hm).1
    have hc1 : (List.range n).countP p1 = s1.length :=
      countP_contains_eq_length (List.range n) s1 (noDup_range n) hv1.2.1 hsub1
    have hc2 : (List.range n).countP p2 = s2.length :=
      countP_contains_eq_length (List.range n) s2 (noDup_range n) hv2.2.1 hsub2
    have hlen1 : s1.length ≥ 2 * f + 1 := by simp [s1]; exact hv1.1
    have hlen2 : s2.length ≥ 2 * f + 1 := by simp [s2]; exact hv2.1
    have hsum := countP_and_add_or (List.range n) p1 p2
    have horLe : (List.range n).countP (fun x => p1 x || p2 x) ≤ n := by
      simpa [List.length_range] using countP_le_length (List.range n) (fun x => p1 x || p2 x)
    have hinterCnt : (List.range n).countP (fun x => p1 x && p2 x) ≥ f + 1 := by
      omega
    let inter := (List.range n).filter (fun x => p1 x && p2 x)
    have hinterLen : f < inter.length := by
      change f < ((List.range n).filter (fun x => p1 x && p2 x)).length
      rw [countP_filter_eq]
      omega
    have hinterNoDup : NoDup inter := noDup_filter (noDup_range n) _
    have hinterMem : ∀ x, x ∈ inter → x < n ∧ x ∈ s1 ∧ x ∈ s2 := by
      intro x hx
      have ⟨hr, hp⟩ := List.mem_filter.mp hx
      simp only [Bool.and_eq_true, p1, p2, List.contains_iff_mem] at hp
      exact ⟨List.mem_range.mp hr, hp.1, hp.2⟩
    by_cases hHonest : ∃ h, h ∈ inter ∧ isByz h = false
    · rcases hHonest with ⟨h, hmem, hbyz⟩
      have ⟨hlt, hs1, hs2⟩ := hinterMem h hmem
      exact Or.inr (Or.inl ⟨h, hlt, hbyz, hs1, hs2⟩)
    · have hallByz : ∀ x, x ∈ inter → isByz x = true := by
        intro x hx
        cases hb : isByz x with
        | true => rfl
        | false => exact absurd ⟨x, hx, hb⟩ hHonest
      let proofs := inter.filterMap (buildEquivProof qc1 qc2)
      have hproofSpec : ∀ l : List Nat, (∀ x, x ∈ l → x ∈ inter) →
          (l.filterMap (buildEquivProof qc1 qc2)).length = l.length ∧
          (l.filterMap (buildEquivProof qc1 qc2)).map (·.accused) = l ∧
          (∀ ep, ep ∈ l.filterMap (buildEquivProof qc1 qc2) →
            ep.valid scheme ∧ isByz ep.accused = true) := by
        intro l hl
        induction l with
        | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
        | cons x xs ih =>
          have hxIn : x ∈ inter := hl x (List.mem_cons_self ..)
          have ⟨_, hxs1, hxs2⟩ := hinterMem x hxIn
          obtain ⟨ep, hepEq, hepAcc, hepVal⟩ :=
            buildEquivProof_some hv1 hv2 hround hview hval hxs1 hxs2
          have ⟨ihLen, ihMap, ihVal⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          simp only [List.filterMap_cons, hepEq, List.length_cons, List.map_cons, hepAcc]
          refine ⟨by omega, by rw [ihMap], fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | hrest
          · exact ⟨hepVal, by rw [hepAcc]; exact hallByz x hxIn⟩
          · exact ihVal e hrest
      have ⟨hpLen, hpMap, hpVal⟩ := hproofSpec inter (fun _ hx => hx)
      refine Or.inr (Or.inr ⟨proofs, ?_, ?_, hpVal⟩)
      · change f < (inter.filterMap (buildEquivProof qc1 qc2)).length
        rw [hpLen]; exact hinterLen
      · change NoDup ((inter.filterMap (buildEquivProof qc1 qc2)).map (·.accused))
        rw [hpMap]; exact hinterNoDup

/-- **Linearizable BFT Safety under `atMostFaulty f (3f + 1)`**:
    Whenever at most `f` of `3f + 1` principals are Byzantine and honest
    principals never equivocate, any two valid `2f + 1` quorum certificates
    for the same `(round, view)` MUST agree on the exact same value. -/
theorem bft_linearizable_safety_under_threshold
    (scheme : SigScheme) (f : Nat) (isByz : PrincipalId → Bool)
    (hbound : atMostFaulty f (3 * f + 1) isByz)
    (hhonest : HonestNeverEquivocates scheme isByz)
    (qc1 qc2 : QuorumCert)
    (hv1 : qc1.valid scheme (3 * f + 1) (2 * f + 1))
    (hv2 : qc2.valid scheme (3 * f + 1) (2 * f + 1))
    (hround : qc1.round = qc2.round)
    (hview : qc1.view = qc2.view) :
    qc1.value = qc2.value := by
  by_cases hval : qc1.value = qc2.value
  · exact hval
  · exfalso
    rcases bft_quorum_intersection_or_blame scheme f isByz qc1 qc2 hv1 hv2 hround hview with
      heq | ⟨h, _, hhon, hs1, hs2⟩ | ⟨proofs, hgt, hnd, hvalid⟩
    · exact hval heq
    · obtain ⟨ep, _, hacc, hepVal⟩ :=
        buildEquivProof_some hv1 hv2 hround hview hval hs1 hs2
      have hbyz : isByz h = true := by
        rw [← hacc]
        exact hhonest ep hepVal
      rw [hhon] at hbyz
      cases hbyz
    · -- Direct pigeonhole contradiction on `List.range (3 * f + 1)`
      let n := 3 * f + 1
      let s1 := qc1.votes.map (·.sender)
      let s2 := qc2.votes.map (·.sender)
      let p1 : Nat → Bool := fun x => s1.contains x
      let p2 : Nat → Bool := fun x => s2.contains x
      have hs1 : ∀ x, x ∈ s1 → x ∈ List.range n := fun x hx => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (hv1.2.2 m hm).1
      have hs2 : ∀ x, x ∈ s2 → x ∈ List.range n := fun x hx => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (hv2.2.2 m hm).1
      have hc1 : (List.range n).countP p1 = s1.length :=
        countP_contains_eq_length (List.range n) s1 (noDup_range n) hv1.2.1 hs1
      have hc2 : (List.range n).countP p2 = s2.length :=
        countP_contains_eq_length (List.range n) s2 (noDup_range n) hv2.2.1 hs2
      have hsum := countP_and_add_or (List.range n) p1 p2
      have horLe : (List.range n).countP (fun x => p1 x || p2 x) ≤ n := by
        simpa [List.length_range] using countP_le_length (List.range n) (fun x => p1 x || p2 x)
      have hlen1 : s1.length ≥ 2 * f + 1 := by simp [s1]; exact hv1.1
      have hlen2 : s2.length ≥ 2 * f + 1 := by simp [s2]; exact hv2.1
      have hinter : (List.range n).countP (fun x => p1 x && p2 x) ≥ f + 1 := by omega
      have hmono : (List.range n).countP (fun x => p1 x && p2 x) ≤ (List.range n).countP isByz := by
        apply countP_mono
        intro x _ hboth
        simp only [Bool.and_eq_true, p1, p2, List.contains_iff_mem] at hboth
        obtain ⟨ep, _, hacc, hepVal⟩ :=
          buildEquivProof_some hv1 hv2 hround hview hval hboth.1 hboth.2
        rw [← hacc]
        exact hhonest ep hepVal
      have hbound' : (List.range n).countP isByz ≤ f := hbound
      omega

/-- **Forensic BFT Blame Theorem**: Any conflicting pair of `2f + 1` quorum
    certificates in a `3f + 1` cluster unconditionally yields `> f` distinct
    concrete non-repudiable `EquivocationProof`s (even without knowing which
    principals are Byzantine), proving `¬ atMostFaulty f (3f + 1) isByz` under
    honest single-voting. -/
theorem bft_fork_implies_forensic_blame
    (scheme : SigScheme) (f : Nat)
    (qc1 qc2 : QuorumCert)
    (hv1 : qc1.valid scheme (3 * f + 1) (2 * f + 1))
    (hv2 : qc2.valid scheme (3 * f + 1) (2 * f + 1))
    (hround : qc1.round = qc2.round)
    (hview : qc1.view = qc2.view)
    (hfork : qc1.value ≠ qc2.value) :
    ∃ proofs : List EquivocationProof,
      f < proofs.length ∧
      NoDup (proofs.map (·.accused)) ∧
      ∀ ep, ep ∈ proofs → ep.valid scheme := by
  rcases bft_quorum_intersection_or_blame scheme f (fun _ => true) qc1 qc2 hv1 hv2 hround hview with
    heq | ⟨_, _, hfalse, _, _⟩ | ⟨proofs, hgt, hnd, hval⟩
  · exact absurd heq hfork
  · cases hfalse
  · exact ⟨proofs, hgt, hnd, fun ep h => (hval ep h).1⟩

/-! ## Section 4: Game-Theoretic Incentives & Truth-Telling Vickrey Mechanism -/

/-- Exact float-free integer utility. -/
abbrev Utility := Int

/-- Strategy profile assigning an action to each of `n` strategic principals. -/
abbrev StrategyProfile (n : Nat) (Action : Type) := Fin n → Action

/-- Unilateral deviation of player `i` to action `a'` inside strategy profile `s`. -/
def updateProfile {n : Nat} {Action : Type}
    (s : StrategyProfile n Action) (i : Fin n) (a' : Action) :
    StrategyProfile n Action :=
  fun j => if j = i then a' else s j

@[simp]
theorem updateProfile_same {n : Nat} {Action : Type}
    (s : StrategyProfile n Action) (i : Fin n) (a' : Action) :
    updateProfile s i a' i = a' := by
  simp [updateProfile]

@[simp]
theorem updateProfile_ne {n : Nat} {Action : Type}
    (s : StrategyProfile n Action) {i j : Fin n} (a' : Action) (hne : j ≠ i) :
    updateProfile s i a' j = s j := by
  simp [updateProfile, hne]

/-- Normal-form `n`-player game with exact integer payoffs. -/
structure NormalFormGame (n : Nat) (Action : Type) where
  payoff : Fin n → StrategyProfile n Action → Utility

/-- A strategy profile `s` is a **Nash equilibrium** when no player `i` can
    strictly increase their exact integer utility by unilaterally deviating. -/
def NashEquilibrium {n : Nat} {Action : Type}
    (G : NormalFormGame n Action) (s : StrategyProfile n Action) : Prop :=
  ∀ (i : Fin n) (a' : Action), G.payoff i (updateProfile s i a') ≤ G.payoff i s

/-- Direct-revelation single-item auction / reporting mechanism over exact
    non-negative integer valuations and bids. -/
structure AuctionMechanism (n : Nat) where
  wins    : Fin n → StrategyProfile n Nat → Bool
  payment : Fin n → StrategyProfile n Nat → Nat

/-- Exact quasi-linear integer utility of player `i` with true valuation `trueVal`. -/
def AuctionMechanism.utility {n : Nat} (M : AuctionMechanism n)
    (i : Fin n) (trueVal : Nat) (bids : StrategyProfile n Nat) : Utility :=
  (if M.wins i bids then (trueVal : Int) else 0) - (M.payment i bids : Int)

/-- **Dominant-Strategy Incentive Compatibility (DSIC)**: truthfully reporting
    `trueVal` maximizes every player's exact utility regardless of rivals' bids. -/
def IncentiveCompatible {n : Nat} (M : AuctionMechanism n) : Prop :=
  ∀ (i : Fin n) (trueVal altBid : Nat) (bids : StrategyProfile n Nat),
    M.utility i trueVal (updateProfile bids i altBid) ≤
    M.utility i trueVal (updateProfile bids i trueVal)

/-- Any incentive-compatible mechanism makes truthful reporting a Nash
    equilibrium for every true valuation profile `vals`. -/
theorem incentiveCompatible_truthful_nash {n : Nat} (M : AuctionMechanism n)
    (hic : IncentiveCompatible M) (vals : StrategyProfile n Nat) :
    NashEquilibrium
      { payoff := fun i bids => M.utility i (vals i) bids } vals := by
  intro i altBid
  have hEq : updateProfile vals i (vals i) = vals := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h := hic i (vals i) altBid vals
  rwa [hEq] at h

/-- Highest competing bid among all players `j ≠ i` (0 when no rivals exist). -/
def maxOtherBid {n : Nat} (i : Fin n) (bids : StrategyProfile n Nat) : Nat :=
  (List.finRange n).foldl
    (fun acc j => if j = i then acc else Nat.max acc (bids j)) 0

/-- Whether player `i` beats rival `j` under deterministic lowest-index
    tie-breaking (`j < i` requires strict `bids j < bids i`; `i < j` requires `bids j ≤ bids i`). -/
def beatsRival {n : Nat} (i j : Fin n) (bi bj : Nat) : Bool :=
  if j.val < i.val then decide (bj < bi) else decide (bj ≤ bi)

/-- Vickrey second-price sealed-bid auction allocation rule. -/
def vickreyWins {n : Nat} (i : Fin n) (bids : StrategyProfile n Nat) : Bool :=
  (List.finRange n).all (fun j => if j = i then true else beatsRival i j (bids i) (bids j))

/-- Exact `n`-player Vickrey second-price sealed-bid auction mechanism. -/
def vickreyMechanism (n : Nat) : AuctionMechanism n :=
  { wins    := vickreyWins
    payment := fun i bids => if vickreyWins i bids then maxOtherBid i bids else 0 }

private theorem foldl_max_ge_init {n : Nat} (i : Fin n) (bids : StrategyProfile n Nat)
    (l : List (Fin n)) (acc : Nat) :
    acc ≤ l.foldl (fun a j => if j = i then a else Nat.max a (bids j)) acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · exact ih acc
    · exact Nat.le_trans (Nat.le_max_left acc (bids x)) (ih (Nat.max acc (bids x)))

private theorem foldl_max_ge_elem {n : Nat} (i : Fin n) (bids : StrategyProfile n Nat)
    (l : List (Fin n)) (acc : Nat) {j : Fin n} (hj : j ∈ l) (hne : j ≠ i) :
    bids j ≤ l.foldl (fun a k => if k = i then a else Nat.max a (bids k)) acc := by
  induction l generalizing acc with
  | nil => cases hj
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hj with rfl | hrest
    · simp only [hne, ↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right acc (bids j))
        (foldl_max_ge_init i bids xs (Nat.max acc (bids j)))
    · split
      · exact ih acc hrest
      · exact ih (Nat.max acc (bids x)) hrest

private theorem foldl_max_achieved {n : Nat} (i : Fin n) (bids : StrategyProfile n Nat)
    (l : List (Fin n)) (acc : Nat) :
    l.foldl (fun a k => if k = i then a else Nat.max a (bids k)) acc = acc ∨
    ∃ j, j ∈ l ∧ j ≠ i ∧
      bids j = l.foldl (fun a k => if k = i then a else Nat.max a (bids k)) acc := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rcases ih acc with hEq | ⟨j, hj, hne, hbj⟩
      · exact Or.inl hEq
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hne, hbj⟩
    · next hxne =>
      rcases ih (Nat.max acc (bids x)) with hEq | ⟨j, hj, hne, hbj⟩
      · by_cases hle : acc ≤ bids x
        · have hmax : Nat.max acc (bids x) = bids x := Nat.max_eq_right hle
          exact Or.inr ⟨x, List.mem_cons_self .., hxne, by rw [hEq, hmax]⟩
        · have hmax : Nat.max acc (bids x) = acc := Nat.max_eq_left (by omega)
          exact Or.inl (by rw [hEq, hmax])
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hne, hbj⟩

private theorem foldl_max_congr {n : Nat} (i : Fin n) (b1 b2 : StrategyProfile n Nat)
    (h : ∀ j, j ≠ i → b1 j = b2 j) (l : List (Fin n)) (acc : Nat) :
    l.foldl (fun a k => if k = i then a else Nat.max a (b1 k)) acc =
    l.foldl (fun a k => if k = i then a else Nat.max a (b2 k)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hxi : x = i
    · simp only [hxi, ↓reduceIte]; exact ih acc
    · simp only [hxi, ↓reduceIte, h x hxi]; exact ih (Nat.max acc (b2 x))

private theorem maxOtherBid_update_same {n : Nat} (i : Fin n)
    (bids : StrategyProfile n Nat) (b : Nat) :
    maxOtherBid i (updateProfile bids i b) = maxOtherBid i bids := by
  unfold maxOtherBid
  exact foldl_max_congr i (updateProfile bids i b) bids
    (fun j hne => updateProfile_ne bids b hne) (List.finRange n) 0

private theorem maxOtherBid_ge {n : Nat} (i j : Fin n)
    (bids : StrategyProfile n Nat) (hne : j ≠ i) :
    bids j ≤ maxOtherBid i bids :=
  foldl_max_ge_elem i bids (List.finRange n) 0 (List.mem_finRange j) hne

private theorem vickreyWins_iff_forall {n : Nat} (i : Fin n) (bids : StrategyProfile n Nat) :
    vickreyWins i bids = true ↔
    ∀ j : Fin n, j ≠ i → (j.val < i.val → bids j < bids i) ∧ (¬ j.val < i.val → bids j ≤ bids i) := by
  unfold vickreyWins
  rw [List.all_eq_true]
  constructor
  · intro hall j hne
    have hj := hall j (List.mem_finRange j)
    simp only [hne, ↓reduceIte, beatsRival] at hj
    constructor
    · intro hlt; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hj; exact hj
    · intro hge; simp only [hge, ↓reduceIte, decide_eq_true_eq] at hj; exact hj
  · intro hall j _
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte, beatsRival]
      have ⟨h1, h2⟩ := hall j hji
      split
      · next hlt => exact decide_eq_true (h1 hlt)
      · next hge => exact decide_eq_true (h2 hge)

private theorem vickrey_gt_maxOther_wins {n : Nat} (i : Fin n)
    (bids : StrategyProfile n Nat) (b : Nat) (hgt : maxOtherBid i bids < b) :
    vickreyWins i (updateProfile bids i b) = true := by
  rw [vickreyWins_iff_forall]
  intro j hne
  rw [updateProfile_same, updateProfile_ne _ _ hne]
  have hle := maxOtherBid_ge i j bids hne
  exact ⟨fun _ => by omega, fun _ => by omega⟩

private theorem vickrey_lt_maxOther_loses {n : Nat} (i : Fin n)
    (bids : StrategyProfile n Nat) (b : Nat) (hlt : b < maxOtherBid i bids) :
    vickreyWins i (updateProfile bids i b) = false := by
  cases hw : vickreyWins i (updateProfile bids i b) with
  | false => rfl
  | true =>
    exfalso
    have hall := (vickreyWins_iff_forall i (updateProfile bids i b)).mp hw
    rcases foldl_max_achieved i bids (List.finRange n) 0 with h0 | ⟨j, _, hne, hbj⟩
    · change maxOtherBid i bids = 0 at h0
      omega
    · change bids j = maxOtherBid i bids at hbj
      have ⟨h1, h2⟩ := hall j hne
      rw [updateProfile_same, updateProfile_ne _ _ hne] at h1 h2
      by_cases hjlt : j.val < i.val
      · have := h1 hjlt; omega
      · have := h2 hjlt; omega

/-- **Vickrey Second-Price Auction Truth-Telling Theorem (`vickrey_incentive_compatible`)**:
    For every cluster size `n`, every player `i`, every true valuation `trueVal`,
    every alternative bid `altBid`, and every rival bid profile `bids`, truthful
    bidding weakly dominates every possible misreport! -/
theorem vickrey_incentive_compatible (n : Nat) :
    IncentiveCompatible (vickreyMechanism n) := by
  intro i trueVal altBid bids
  change ((vickreyMechanism n).utility i trueVal (updateProfile bids i altBid) : Int) ≤
         ((vickreyMechanism n).utility i trueVal (updateProfile bids i trueVal) : Int)
  unfold AuctionMechanism.utility vickreyMechanism
  dsimp only
  by_cases hwa : vickreyWins i (updateProfile bids i altBid) = true <;>
  by_cases hwt : vickreyWins i (updateProfile bids i trueVal) = true
  · simp [hwa, hwt, maxOtherBid_update_same]
  · have hle : trueVal ≤ maxOtherBid i bids := by
      by_cases hgt : maxOtherBid i bids < trueVal
      · exact absurd (vickrey_gt_maxOther_wins i bids trueVal hgt) hwt
      · omega
    simp only [hwa, hwt, ↓reduceIte, maxOtherBid_update_same]
    have hsub : (trueVal : Int) - (maxOtherBid i bids : Int) ≤ 0 - (0 : Int) := by omega
    exact hsub
  · have hge : maxOtherBid i bids ≤ trueVal := by
      by_cases hlt : trueVal < maxOtherBid i bids
      · have hfl := vickrey_lt_maxOther_loses i bids trueVal hlt
        rw [hfl] at hwt; cases hwt
      · omega
    simp only [hwa, hwt, ↓reduceIte, maxOtherBid_update_same]
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr hge)
  · simp [hwa, hwt]

/-- Truthful bidding in the `n`-player Vickrey auction is a Nash equilibrium. -/
theorem vickrey_truthful_nash (n : Nat) (vals : StrategyProfile n Nat) :
    NashEquilibrium
      { payoff := fun i bids => (vickreyMechanism n).utility i (vals i) bids } vals :=
  incentiveCompatible_truthful_nash (vickreyMechanism n) (vickrey_incentive_compatible n) vals

/-- Individual rationality: truthful bidders in the Vickrey auction always obtain
    non-negative exact integer utility (`≥ 0`). -/
theorem vickrey_individual_rationality (n : Nat) (i : Fin n)
    (trueVal : Nat) (bids : StrategyProfile n Nat) :
    0 ≤ (vickreyMechanism n).utility i trueVal (updateProfile bids i trueVal) := by
  unfold AuctionMechanism.utility vickreyMechanism
  dsimp only
  rw [maxOtherBid_update_same]
  by_cases hwt : vickreyWins i (updateProfile bids i trueVal) = true
  · have hge : maxOtherBid i bids ≤ trueVal := by
      by_cases hlt : trueVal < maxOtherBid i bids
      · have hfl := vickrey_lt_maxOther_loses i bids trueVal hlt
        rw [hfl] at hwt; cases hwt
      · omega
    simp [hwt]; omega
  · simp [hwt]

/-- Mutual exclusion of allocation: at most one player wins the Vickrey auction. -/
theorem vickrey_unique_winner {n : Nat} (bids : StrategyProfile n Nat) {i k : Fin n}
    (hi : vickreyWins i bids = true) (hk : vickreyWins k bids = true) : i = k := by
  apply Classical.byContradiction
  intro hne
  have hiAll := (vickreyWins_iff_forall i bids).mp hi k (Ne.symm hne)
  have hkAll := (vickreyWins_iff_forall k bids).mp hk i hne
  by_cases hlt : i.val < k.val
  · have h1 := hkAll.1 hlt
    have h2 := hiAll.2 (by omega)
    omega
  · have hgt : k.val < i.val := by
      have : i.val ≠ k.val := fun h => hne (Fin.ext h)
      omega
    have h1 := hiAll.1 hgt
    have h2 := hkAll.2 (by omega)
    omega

/-! ## Section 5: Universal Composability (UC) Simulation Refinement & Composition -/

/-- Indexed port signature: each query `q : Q` determines its exact response type `R q`. -/
structure PortSig where
  Query : Type
  Resp  : Query → Type

/-- Sum (disjoint union) of two indexed port signatures: a left query strictly
    receives a left response and a right query strictly receives a right response! -/
@[reducible]
def PortSig.sum (P1 P2 : PortSig) : PortSig where
  Query := P1.Query ⊕ P2.Query
  Resp  := fun
    | .inl q => P1.Resp q
    | .inr q => P2.Resp q

/-- Convert a simple `(In, Out)` pair into a constant `PortSig`. -/
@[reducible]
def PortSig.simple (In Out : Type) : PortSig where
  Query := In
  Resp  := fun _ => Out

/-- Indexed adaptive oracle program over a `PortSig`. -/
inductive IOracleProg (P : PortSig) (Res : Type) where
  | ret  (r : Res)
  | call (req : P.Query) (cont : P.Resp req → IOracleProg P Res)

/-- Run an `IOracleProg` against a stateful port handler. -/
def runIOracle {S Res : Type} {P : PortSig}
    (handler : S → (q : P.Query) → S × P.Resp q) :
    IOracleProg P Res → S → S × Res
  | .ret r, s => (s, r)
  | .call req cont, s =>
    let (s1, resp) := handler s req
    runIOracle handler (cont resp) s1

/-- Monadic bind on `IOracleProg`. -/
def IOracleProg.bind {P : PortSig} {A B : Type} :
    IOracleProg P A → (A → IOracleProg P B) → IOracleProg P B
  | .ret a, k        => k a
  | .call req cont, k => .call req (fun resp => (cont resp).bind k)

theorem runIOracle_bind {S A B : Type} {P : PortSig}
    (handler : S → (q : P.Query) → S × P.Resp q)
    (p : IOracleProg P A) (k : A → IOracleProg P B) (s : S) :
    runIOracle handler (p.bind k) s =
      let (s1, a) := runIOracle handler p s
      runIOracle handler (k a) s1 := by
  induction p generalizing s with
  | ret a => rfl
  | call req cont ih =>
    simp only [IOracleProg.bind, runIOracle]
    exact ih _ _

/-- UC Interactive Protocol / Ideal Functionality with indexed I/O and
    adversarial ports. -/
structure UcSystem (IoPort AdvPort : PortSig) where
  State   : Type
  init    : State
  stepIo  : State → (q : IoPort.Query) → State × IoPort.Resp q
  stepAdv : State → (q : AdvPort.Query) → State × AdvPort.Resp q

/-- UC Hybrid Protocol `Ρ` calling a subroutine `SubIoPort` via `IOracleProg`. -/
structure UcHybrid (OuterIoPort SubIoPort OuterAdvPort : PortSig) where
  State   : Type
  init    : State
  stepIo  : State → (q : OuterIoPort.Query) → IOracleProg SubIoPort (State × OuterIoPort.Resp q)
  stepAdv : State → (q : OuterAdvPort.Query) → IOracleProg SubIoPort (State × OuterAdvPort.Resp q)

/-- Compose hybrid protocol `Ρ` with concrete subroutine `Sub` (`Ρ^Π` or `Ρ^F`). -/
@[reducible]
def UcHybrid.plug {OuterIo SubIo OuterAdv SubAdv : PortSig}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (Sub : UcSystem SubIo SubAdv) :
    UcSystem OuterIo (PortSig.sum OuterAdv SubAdv) where
  State := P.State × Sub.State
  init  := (P.init, Sub.init)
  stepIo := fun (stP, stS) q =>
    let (stS', (stP', resp)) := runIOracle Sub.stepIo (P.stepIo stP q) stS
    ((stP', stS'), resp)
  stepAdv := fun (stP, stS) q =>
    match q with
    | .inl qP =>
      let (stS', (stP', respP)) := runIOracle Sub.stepIo (P.stepAdv stP qP) stS
      ((stP', stS'), respP)
    | .inr qS =>
      let (stS', respS) := Sub.stepAdv stS qS
      ((stP, stS'), respS)

/-- UC Adversary / Simulator translating queries on `UpperAdv` into adaptive
    queries on `LowerAdv`. -/
structure UcAdversary (UpperAdv LowerAdv : PortSig) where
  State : Type
  init  : State
  step  : State → (q : UpperAdv.Query) → IOracleProg LowerAdv (State × UpperAdv.Resp q)

/-- Dummy pass-through UC adversary. -/
@[reducible]
def UcAdversary.dummy (P : PortSig) : UcAdversary P P where
  State := Unit
  init  := ()
  step  := fun _ q => .call q (fun r => .ret ((), r))

/-- Translate an `IOracleProg` over `MidP` through a stateful simulator `Sim` into
    an `IOracleProg` over `LowP`. -/
def liftThroughSim {Res : Type} {MidP LowP : PortSig}
    (Sim : UcAdversary MidP LowP) :
    IOracleProg MidP Res → Sim.State → IOracleProg LowP (Sim.State × Res)
  | .ret r, stSim => .ret (stSim, r)
  | .call q cont, stSim =>
    (Sim.step stSim q).bind (fun (stSim', resp) => liftThroughSim Sim (cont resp) stSim')

/-- Sequential composition of UC adversaries/simulators `A` and `Sim`. -/
@[reducible]
def UcAdversary.comp {Up Mid Low : PortSig}
    (A : UcAdversary Up Mid) (Sim : UcAdversary Mid Low) :
    UcAdversary Up Low where
  State := A.State × Sim.State
  init  := (A.init, Sim.init)
  step  := fun (stA, stSim) q =>
    (liftThroughSim Sim (A.step stA q) stSim).bind (fun (stSim', (stA', resp)) =>
      .ret ((stA', stSim'), resp))

/-- Lift a subroutine simulator `SimSub` onto the right summand of a hybrid
    adversarial interface `PortSig.sum OuterAdv SubRealAdv`. -/
def liftProgRight {OuterAdv SubIdeal : PortSig} {Res : Type} :
    IOracleProg SubIdeal Res → IOracleProg (PortSig.sum OuterAdv SubIdeal) Res
  | .ret r        => .ret r
  | .call q cont  => .call (.inr q) (fun resp => liftProgRight (cont resp))

@[reducible]
def UcAdversary.liftRight {OuterAdv SubReal SubIdeal : PortSig}
    (SimSub : UcAdversary SubReal SubIdeal) :
    UcAdversary (PortSig.sum OuterAdv SubReal) (PortSig.sum OuterAdv SubIdeal) where
  State := SimSub.State
  init  := SimSub.init
  step  := fun stSim q =>
    match q with
    | .inl qO => .call (.inl qO) (fun respO => .ret (stSim, respO))
    | .inr qS => liftProgRight (SimSub.step stSim qS)

/-- Interactive UC Environment `Z` issuing adaptive queries to both the system's
    I/O port (`IoPort`) and the adversary's environment port (`ZAdvPort`),
    terminating with an observable decision/view `Obs`. -/
inductive UcEnv (IoPort ZAdvPort : PortSig) (Obs : Type) where
  | done    (obs : Obs)
  | callIo  (req : IoPort.Query) (cont : IoPort.Resp req → UcEnv IoPort ZAdvPort Obs)
  | callAdv (req : ZAdvPort.Query) (cont : ZAdvPort.Resp req → UcEnv IoPort ZAdvPort Obs)

/-- Execute environment `Z` interacting with system `Sys` and adversary `A`
    from explicit intermediate states. -/
def execUcFrom {IoPort AdvPort ZAdvPort : PortSig} {Obs : Type}
    (Sys : UcSystem IoPort AdvPort) (A : UcAdversary ZAdvPort AdvPort) :
    UcEnv IoPort ZAdvPort Obs → Sys.State → A.State → Obs
  | .done obs, _, _ => obs
  | .callIo q cont, stS, stA =>
    let (stS', resp) := Sys.stepIo stS q
    execUcFrom Sys A (cont resp) stS' stA
  | .callAdv q cont, stS, stA =>
    let (stS', (stA', resp)) := runIOracle Sys.stepAdv (A.step stA q) stS
    execUcFrom Sys A (cont resp) stS' stA'

/-- Real-world UC execution of environment `Z` with protocol `Π` and adversary `A`. -/
def execReal {IoPort AdvPort ZAdvPort : PortSig} {Obs : Type}
    (Z : UcEnv IoPort ZAdvPort Obs)
    (Pi : UcSystem IoPort AdvPort)
    (A : UcAdversary ZAdvPort AdvPort) : Obs :=
  execUcFrom Pi A Z Pi.init A.init

/-- Ideal-world UC execution of environment `Z` with ideal functionality `F`,
    simulator `Sim`, and real-world adversary `A`. -/
def execIdeal {IoPort RealAdv IdealAdv ZAdvPort : PortSig} {Obs : Type}
    (Z : UcEnv IoPort ZAdvPort Obs)
    (F : UcSystem IoPort IdealAdv)
    (Sim : UcAdversary RealAdv IdealAdv)
    (A : UcAdversary ZAdvPort RealAdv) : Obs :=
  execUcFrom F (A.comp Sim) Z F.init (A.init, Sim.init)

/-- **Universal Composability (UC) Simulation Refinement (`UcRealizes Π F Sim`)**:
    Protocol `Π` UC-realizes ideal functionality `F` via simulator `Sim` when,
    for EVERY environment `Z` (with arbitrary observation type `Obs` and
    adversarial channel `ZAdvPort`) and EVERY adversary `A`, the real-world
    execution `(Z, Π, A)` produces an indistinguishable (identical) view to the
    ideal-world execution `(Z, F, A ∘ Sim)`. -/
def UcRealizes {IoPort RealAdv IdealAdv : PortSig}
    (Pi : UcSystem IoPort RealAdv)
    (F : UcSystem IoPort IdealAdv)
    (Sim : UcAdversary RealAdv IdealAdv) : Prop :=
  ∀ (ZAdvPort : PortSig) (Obs : Type)
    (Z : UcEnv IoPort ZAdvPort Obs)
    (A : UcAdversary ZAdvPort RealAdv),
    execReal Z Pi A = execIdeal Z F Sim A

/-! ### Auxiliary Lemmas for Adversary Composition and Hybrid Reduction -/

private theorem execUcFrom_comp_assoc {IoPort ZAdv Mid1 Mid2 Low : PortSig} {Obs : Type}
    (Sys : UcSystem IoPort Low)
    (A : UcAdversary ZAdv Mid1)
    (S1 : UcAdversary Mid1 Mid2)
    (S2 : UcAdversary Mid2 Low)
    (Z : UcEnv IoPort ZAdv Obs)
    (stSys : Sys.State) (stA : A.State) (st1 : S1.State) (st2 : S2.State) :
    execUcFrom Sys ((A.comp S1).comp S2) Z stSys ((stA, st1), st2) =
    execUcFrom Sys (A.comp (S1.comp S2)) Z stSys (stA, (st1, st2)) := by
  induction Z generalizing stSys stA st1 st2 with
  | done obs => rfl
  | callIo q cont ih =>
    simp only [execUcFrom]
    exact ih _ _ _ _ _
  | callAdv q cont ih =>
    simp only [execUcFrom, UcAdversary.comp, runIOracle_bind]
    have hstep : ∀ {R : Type} (p : IOracleProg Mid1 R)
        (s : Sys.State) (a1 : S1.State) (a2 : S2.State),
        let rL := runIOracle Sys.stepAdv
          (liftThroughSim S2
            ((liftThroughSim S1 p a1).bind (fun (a1', r) => .ret (a1', r))) a2) s
        let rR := runIOracle Sys.stepAdv
          (liftThroughSim (S1.comp S2) p (a1, a2)) s
        rL.1 = rR.1 ∧ rL.2.1 = rR.2.1.2 ∧ rL.2.2.1 = rR.2.1.1 ∧ rL.2.2.2 = rR.2.2 := by
      intro R p
      induction p with
      | ret r =>
        intro s a1 a2
        simp [liftThroughSim, IOracleProg.bind, runIOracle]
      | call mq mcont ihm =>
        intro s a1 a2
        simp only [liftThroughSim, UcAdversary.comp]
        have hbindLift : ∀ {X Y : Type} (u : IOracleProg Mid2 X) (k : X → IOracleProg Mid2 Y)
            (s0 : Sys.State) (b2 : S2.State),
            runIOracle Sys.stepAdv (liftThroughSim S2 (u.bind k) b2) s0 =
              let (s1, (b2', x)) := runIOracle Sys.stepAdv (liftThroughSim S2 u b2) s0
              runIOracle Sys.stepAdv (liftThroughSim S2 (k x) b2') s1 := by
          intro X Y u k
          induction u with
          | ret x =>
            intro s0 b2
            simp [IOracleProg.bind, liftThroughSim, runIOracle]
          | call q2 k2 ihu =>
            intro s0 b2
            simp only [IOracleProg.bind, liftThroughSim, runIOracle_bind]
            exact ihu _ _ _
        have hbindAssoc : ∀ {X Y Zt : Type} (u : IOracleProg Mid2 X)
            (k1 : X → IOracleProg Mid2 Y) (k2 : Y → IOracleProg Mid2 Zt),
            (u.bind k1).bind k2 = u.bind (fun x => (k1 x).bind k2) := by
          intro X Y Zt u k1 k2
          induction u with
          | ret x => rfl
          | call q2 k ihu =>
            simp only [IOracleProg.bind]
            congr 1; funext resp; exact ihu resp
        rw [hbindAssoc, hbindLift, runIOracle_bind, runIOracle_bind]
        dsimp only
        exact ihm _ _ _ _
    have hEq := hstep (A.step stA q) stSys st1 st2
    -- Wait: check exact shape of `(A.comp S1).comp S2` vs `A.comp (S1.comp S2)`
    have hL :
      runIOracle Sys.stepAdv
        (liftThroughSim S2
          ((liftThroughSim S1 (A.step stA q) st1).bind (fun (stSim', (stA', resp)) =>
            .ret ((stA', stSim'), resp))) st2) stSys =
      let rL := runIOracle Sys.stepAdv
        (liftThroughSim S2
          ((liftThroughSim S1 (A.step stA q) st1).bind (fun (a1', r) => .ret (a1', r))) st2) stSys
      (rL.1, (rL.2.1, ((rL.2.2.2.1, rL.2.2.1), rL.2.2.2.2))) := by
      -- Prove map commutes with `liftThroughSim` and `runIOracle`
      have hmap : ∀ {X Y : Type} (f : X → Y) (u : IOracleProg Mid2 X)
          (s0 : Sys.State) (b2 : S2.State),
          runIOracle Sys.stepAdv (liftThroughSim S2 (u.bind (fun x => .ret (f x))) b2) s0 =
            let r := runIOracle Sys.stepAdv (liftThroughSim S2 u b2) s0
            (r.1, (r.2.1, f r.2.2)) := by
        intro X Y f u
        induction u with
        | ret x => intro s0 b2; simp [IOracleProg.bind, liftThroughSim, runIOracle]
        | call q2 k ihu =>
          intro s0 b2
          simp only [IOracleProg.bind, liftThroughSim, runIOracle_bind]
          exact ihu _ _ _
      have h1 := hmap (fun p : S1.State × (A.State × ZAdv.Resp q) => ((p.2.1, p.1), p.2.2))
        (liftThroughSim S1 (A.step stA q) st1) stSys st2
      have h2 := hmap (fun p : S1.State × (A.State × ZAdv.Resp q) => p)
        (liftThroughSim S1 (A.step stA q) st1) stSys st2
      rw [h1, h2]
    rw [hL]
    dsimp only at hEq ⊢
    rcases hEq with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
    exact ih _ _ _ _ _

/-- Embedding an `IOracleProg SubIoPort R` into a subroutine `UcEnv` by issuing
    `callIo` queries and passing the result to continuation `k`. -/
def embedIoProg {SubIoPort SubAdvPort : PortSig} {R Obs : Type}
    (p : IOracleProg SubIoPort R) (k : R → UcEnv SubIoPort SubAdvPort Obs) :
    UcEnv SubIoPort SubAdvPort Obs :=
  match p with
  | .ret r       => k r
  | .call q cont => .callIo q (fun resp => embedIoProg (cont resp) k)

/-- Embedding an adversary query program targeting `PortSig.sum OuterAdv SubAdv`
    into a subroutine `UcEnv`: left queries run `P.stepAdv` against `callIo`,
    while right queries emit `callAdv` directly to the subroutine adversary. -/
def embedAdvProg {OuterIo SubIo OuterAdv SubAdv : PortSig} {R Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (p : IOracleProg (PortSig.sum OuterAdv SubAdv) R)
    (stP : P.State)
    (k : P.State → R → UcEnv SubIo SubAdv Obs) :
    UcEnv SubIo SubAdv Obs :=
  match p with
  | .ret r => k stP r
  | .call (.inl qO) cont =>
    embedIoProg (P.stepAdv stP qO) (fun (stP', respO) =>
      embedAdvProg P (cont respO) stP' k)
  | .call (.inr qS) cont =>
    .callAdv qS (fun respS => embedAdvProg P (cont respS) stP k)

/-- **Reduction Environment `reduceEnv`**: folds an outer environment `Z`, hybrid
    protocol `P`, and outer adversary `A` into a single subroutine environment
    interacting directly with the subroutine (`Π` or `F`) and the dummy/simulated
    subroutine adversary. -/
def reduceEnv {OuterIo SubIo OuterAdv SubAdv ZAdv : PortSig} {Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv))
    (Z : UcEnv OuterIo ZAdv Obs)
    (stP : P.State) (stA : A.State) :
    UcEnv SubIo SubAdv Obs :=
  match Z with
  | .done obs => .done obs
  | .callIo q cont =>
    embedIoProg (P.stepIo stP q) (fun (stP', resp) =>
      reduceEnv P A (cont resp) stP' stA)
  | .callAdv q cont =>
    embedAdvProg P (A.step stA q) stP (fun stP' (stA', resp) =>
      reduceEnv P A (cont resp) stP' stA')

private theorem execUcFrom_embedIoProg {SubIo SubAdv LowAdv : PortSig} {R Obs : Type}
    (Sub : UcSystem SubIo LowAdv) (B : UcAdversary SubAdv LowAdv)
    (p : IOracleProg SubIo R) (k : R → UcEnv SubIo SubAdv Obs)
    (stS : Sub.State) (stB : B.State) :
    execUcFrom Sub B (embedIoProg p k) stS stB =
      let (stS', r) := runIOracle Sub.stepIo p stS
      execUcFrom Sub B (k r) stS' stB := by
  induction p generalizing stS with
  | ret r => rfl
  | call q cont ih =>
    simp only [embedIoProg, execUcFrom, runIOracle]
    exact ih _ _

private theorem execUcFrom_embedAdvProg_real
    {OuterIo SubIo OuterAdv SubReal : PortSig} {R Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (Pi : UcSystem SubIo SubReal)
    (p : IOracleProg (PortSig.sum OuterAdv SubReal) R)
    (k : P.State → R → UcEnv SubIo SubReal Obs)
    (stP : P.State) (stS : Pi.State) :
    execUcFrom Pi (UcAdversary.dummy SubReal) (embedAdvProg P p stP k) stS () =
      let ((stP', stS'), r) := runIOracle (P.plug Pi).stepAdv p (stP, stS)
      execUcFrom Pi (UcAdversary.dummy SubReal) (k stP' r) stS' () := by
  induction p generalizing stP stS with
  | ret r => rfl
  | call q cont ih =>
    cases q with
    | inl qO =>
      dsimp only [embedAdvProg]
      rw [execUcFrom_embedIoProg]
      dsimp only [runIOracle, UcHybrid.plug]
      exact ih _ _ _
    | inr qS =>
      dsimp only [embedAdvProg, execUcFrom, UcAdversary.dummy, runIOracle, UcHybrid.plug]
      exact ih _ _ _

private theorem runIOracle_liftProgRight {OuterIo SubIo OuterAdv SubIdeal : PortSig} {R : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv) (F : UcSystem SubIo SubIdeal)
    (p : IOracleProg SubIdeal R) (stP : P.State) (stF : F.State) :
    runIOracle (P.plug F).stepAdv (liftProgRight p) (stP, stF) =
      let (stF', r) := runIOracle F.stepAdv p stF
      ((stP, stF'), r) := by
  induction p generalizing stF with
  | ret r => rfl
  | call q cont ih =>
    simp only [liftProgRight, runIOracle, UcHybrid.plug]
    exact ih _ _

private theorem execUcFrom_embedAdvProg_ideal
    {OuterIo SubIo OuterAdv SubReal SubIdeal : PortSig} {R Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (F : UcSystem SubIo SubIdeal)
    (SimSub : UcAdversary SubReal SubIdeal)
    (p : IOracleProg (PortSig.sum OuterAdv SubReal) R)
    (k : P.State → R → UcEnv SubIo SubReal Obs)
    (stP : P.State) (stF : F.State) (stSim : SimSub.State) :
    execUcFrom F ((UcAdversary.dummy SubReal).comp SimSub)
      (embedAdvProg P p stP k) stF ((), stSim) =
      let ((stP', stF'), (stSim', r)) :=
        runIOracle (P.plug F).stepAdv (liftThroughSim SimSub.liftRight p stSim) (stP, stF)
      execUcFrom F ((UcAdversary.dummy SubReal).comp SimSub)
        (k stP' r) stF' ((), stSim') := by
  induction p generalizing stP stF stSim with
  | ret r => rfl
  | call q cont ih =>
    cases q with
    | inl qO =>
      dsimp only [embedAdvProg]
      rw [execUcFrom_embedIoProg]
      dsimp only [liftThroughSim, UcAdversary.liftRight, IOracleProg.bind, runIOracle, UcHybrid.plug]
      exact ih _ _ _ _
    | inr qS =>
      dsimp only [embedAdvProg, execUcFrom, UcAdversary.comp, UcAdversary.dummy,
        liftThroughSim, UcAdversary.liftRight, IOracleProg.bind]
      rw [runIOracle_bind, runIOracle_bind, runIOracle_bind, runIOracle_liftProgRight]
      dsimp only [runIOracle]
      exact ih _ _ _ _

/-- Structural Absorption Lemma (Real World): executing `(Z, Ρ^Π, A)` yields the
    exact same observation as executing `(reduceEnv P A Z, Π, dummyAdv)`. -/
private theorem execReal_plug_eq_reduce
    {OuterIo SubIo OuterAdv SubReal ZAdv : PortSig} {Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (Pi : UcSystem SubIo SubReal)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubReal))
    (Z : UcEnv OuterIo ZAdv Obs)
    (stP : P.State) (stPi : Pi.State) (stA : A.State) :
    execUcFrom (P.plug Pi) A Z (stP, stPi) stA =
    execUcFrom Pi (UcAdversary.dummy SubReal) (reduceEnv P A Z stP stA) stPi () := by
  induction Z generalizing stP stPi stA with
  | done obs => rfl
  | callIo q cont ih =>
    dsimp only [execUcFrom, reduceEnv]
    rw [execUcFrom_embedIoProg]
    dsimp only [UcHybrid.plug]
    exact ih _ _ _ _
  | callAdv q cont ih =>
    dsimp only [execUcFrom, reduceEnv]
    rw [execUcFrom_embedAdvProg_real]
    dsimp only
    exact ih _ _ _ _

/-- Structural Absorption Lemma (Hybrid-Ideal World): executing
    `(Z, Ρ^F, A ∘ liftRight SimSub)` yields the exact same observation as
    executing `(reduceEnv P A Z, F, dummyAdv ∘ SimSub)`. -/
private theorem execHybridIdeal_plug_eq_reduce
    {OuterIo SubIo OuterAdv SubReal SubIdeal ZAdv : PortSig} {Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (F : UcSystem SubIo SubIdeal)
    (SimSub : UcAdversary SubReal SubIdeal)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubReal))
    (Z : UcEnv OuterIo ZAdv Obs)
    (stP : P.State) (stF : F.State) (stA : A.State) (stSim : SimSub.State) :
    execUcFrom (P.plug F) (A.comp SimSub.liftRight) Z (stP, stF) (stA, stSim) =
    execUcFrom F ((UcAdversary.dummy SubReal).comp SimSub)
      (reduceEnv P A Z stP stA) stF ((), stSim) := by
  induction Z generalizing stP stF stA stSim with
  | done obs => rfl
  | callIo q cont ih =>
    dsimp only [execUcFrom, reduceEnv]
    rw [execUcFrom_embedIoProg]
    dsimp only [UcHybrid.plug]
    exact ih _ _ _ _ _
  | callAdv q cont ih =>
    dsimp only [execUcFrom, UcAdversary.comp, reduceEnv]
    rw [runIOracle_bind, execUcFrom_embedAdvProg_ideal]
    dsimp only [runIOracle]
    exact ih _ _ _ _ _

/-- Reflexivity of UC realization via the dummy simulator. -/
theorem uc_realizes_refl {IoPort AdvPort : PortSig}
    (S : UcSystem IoPort AdvPort) :
    UcRealizes S S (UcAdversary.dummy AdvPort) := by
  intro ZAdv Obs Z A
  unfold execReal execIdeal
  suffices ∀ (Z' : UcEnv IoPort ZAdv Obs) (stS : S.State) (stA : A.State),
      execUcFrom S A Z' stS stA =
      execUcFrom S (A.comp (UcAdversary.dummy AdvPort)) Z' stS (stA, ()) from
    this Z S.init A.init
  intro Z'
  induction Z' with
  | done obs => intro _ _; rfl
  | callIo q cont ih =>
    intro stS stA
    simp only [execUcFrom]
    exact ih _ _ _
  | callAdv q cont ih =>
    intro stS stA
    simp only [execUcFrom, UcAdversary.comp, runIOracle_bind]
    have hlift : ∀ {R : Type} (p : IOracleProg AdvPort R) (s : S.State),
        runIOracle S.stepAdv (liftThroughSim (UcAdversary.dummy AdvPort) p ()) s =
          let (s', r) := runIOracle S.stepAdv p s
          (s', ((), r)) := by
      intro R p
      induction p with
      | ret r => intro s; rfl
      | call aq ak ihp =>
        intro s
        simp only [liftThroughSim, UcAdversary.dummy, IOracleProg.bind, runIOracle]
        exact ihp _ _
    rw [hlift]
    dsimp only
    exact ih _ _ _

/-- Transitivity of UC realization via sequential simulator composition. -/
theorem uc_realizes_trans {IoPort Adv1 Adv2 Adv3 : PortSig}
    {S1 : UcSystem IoPort Adv1}
    {S2 : UcSystem IoPort Adv2}
    {S3 : UcSystem IoPort Adv3}
    {Sim12 : UcAdversary Adv1 Adv2}
    {Sim23 : UcAdversary Adv2 Adv3}
    (h12 : UcRealizes S1 S2 Sim12)
    (h23 : UcRealizes S2 S3 Sim23) :
    UcRealizes S1 S3 (Sim12.comp Sim23) := by
  intro ZAdv Obs Z A
  have step1 := h12 ZAdv Obs Z A
  have step2 := h23 ZAdv Obs Z (A.comp Sim12)
  unfold execReal execIdeal at step1 step2 ⊢
  rw [step1, step2]
  exact execUcFrom_comp_assoc S3 A Sim12 Sim23 Z S3.init A.init Sim12.init Sim23.init

/-- **Universal Composability (UC) Composition Theorem (`uc_compose_sound`)**:
    If concrete protocol `Π` UC-realizes ideal functionality `F` via simulator
    `SimΠ`, and hybrid protocol `Ρ^F` UC-realizes top-level ideal functionality
    `G` via simulator `SimΡ`, then replacing the ideal subroutine `F` with the
    real protocol `Π` yields a composed protocol `Ρ^Π` that UC-realizes `G`
    via the composed simulator `SimΠ.liftRight.comp SimΡ`! -/
theorem uc_compose_sound
    {OuterIo SubIo OuterAdv SubReal SubIdeal GAdv : PortSig}
    (Pi : UcSystem SubIo SubReal)
    (F : UcSystem SubIo SubIdeal)
    (G : UcSystem OuterIo GAdv)
    (P : UcHybrid OuterIo SubIo OuterAdv)
    (SimPi : UcAdversary SubReal SubIdeal)
    (SimP : UcAdversary (PortSig.sum OuterAdv SubIdeal) GAdv)
    (hSub : UcRealizes Pi F SimPi)
    (hOuter : UcRealizes (P.plug F) G SimP) :
    UcRealizes (P.plug Pi) G (SimPi.liftRight.comp SimP) := by
  intro ZAdv Obs Z A
  -- Step 1: Real execution (Z, Ρ^Π, A) = (reduceEnv P A Z, Π, dummy)
  have h1 : execReal Z (P.plug Pi) A =
      execReal (reduceEnv P A Z P.init A.init) Pi (UcAdversary.dummy SubReal) :=
    execReal_plug_eq_reduce P Pi A Z P.init Pi.init A.init
  -- Step 2: Apply subroutine UC realization `UcRealizes Pi F SimPi`
  have h2 : execReal (reduceEnv P A Z P.init A.init) Pi (UcAdversary.dummy SubReal) =
      execIdeal (reduceEnv P A Z P.init A.init) F SimPi (UcAdversary.dummy SubReal) :=
    hSub SubReal Obs (reduceEnv P A Z P.init A.init) (UcAdversary.dummy SubReal)
  -- Step 3: Fold back into hybrid-ideal execution (Z, Ρ^F, A ∘ liftRight SimPi)
  have h3 : execReal Z (P.plug F) (A.comp SimPi.liftRight) =
      execIdeal (reduceEnv P A Z P.init A.init) F SimPi (UcAdversary.dummy SubReal) :=
    execHybridIdeal_plug_eq_reduce P F SimPi A Z P.init F.init A.init SimPi.init
  -- Step 4: Apply outer UC realization `UcRealizes (P.plug F) G SimP`
  have h4 : execReal Z (P.plug F) (A.comp SimPi.liftRight) =
      execIdeal Z G SimP (A.comp SimPi.liftRight) :=
    hOuter ZAdv Obs Z (A.comp SimPi.liftRight)
  -- Step 5: Reassociate `(A ∘ liftRight SimPi) ∘ SimP = A ∘ (liftRight SimPi ∘ SimP)`
  have h5 : execIdeal Z G SimP (A.comp SimPi.liftRight) =
      execIdeal Z G (SimPi.liftRight.comp SimP) A :=
    execUcFrom_comp_assoc G A SimPi.liftRight SimP Z G.init A.init SimPi.init SimP.init
  exact h1.trans (h2.trans (h3.symm.trans (h4.trans h5)))

/-! ### Non-Vacuity Witness: Authenticated Echo Protocol UC-Realizing `F_AUTH` -/

/-- Simple authenticated-channel I/O port: send a payload word and receive a
    delivery acknowledgement. -/
@[reducible]
def authIoPort : PortSig := PortSig.simple U64 U64

/-- Authenticated-channel adversarial port: leak the last transmitted payload. -/
@[reducible]
def authAdvPort : PortSig := PortSig.simple Unit U64

/-- Concrete protocol storing `(msg, tag)` where `tag = msg ^^^ 0xa5a5a5a5a5a5a5a5#64`. -/
@[reducible]
def realAuthProto : UcSystem authIoPort authAdvPort where
  State := U64 × U64
  init  := (0#64, 0xa5a5a5a5a5a5a5a5#64)
  stepIo := fun _ msg => ((msg, msg ^^^ 0xa5a5a5a5a5a5a5a5#64), msg)
  stepAdv := fun st _ => (st, st.1)

/-- Ideal authenticated channel functionality `F_AUTH` storing only `msg`. -/
@[reducible]
def idealAuthFunc : UcSystem authIoPort authAdvPort where
  State := U64
  init  := 0#64
  stepIo := fun _ msg => (msg, msg)
  stepAdv := fun st _ => (st, st)

/-- Concrete UC realization witness proving `realAuthProto` UC-realizes `idealAuthFunc`. -/
theorem realAuthProto_uc_realizes_idealAuth :
    UcRealizes realAuthProto idealAuthFunc (UcAdversary.dummy authAdvPort) := by
  intro ZAdv Obs Z A
  unfold execReal execIdeal
  suffices ∀ (Z' : UcEnv authIoPort ZAdv Obs) (m t : U64) (stA : A.State),
      execUcFrom realAuthProto A Z' (m, t) stA =
      execUcFrom idealAuthFunc (A.comp (UcAdversary.dummy authAdvPort)) Z' m (stA, ()) from
    this Z 0#64 0xa5a5a5a5a5a5a5a5#64 A.init
  intro Z'
  induction Z' with
  | done obs => intro _ _ _; rfl
  | callIo q cont ih =>
    intro m t stA
    dsimp only [execUcFrom, realAuthProto, idealAuthFunc]
    exact ih q q (q ^^^ 0xa5a5a5a5a5a5a5a5#64) stA
  | callAdv q cont ih =>
    intro m t stA
    dsimp only [execUcFrom, UcAdversary.comp]
    rw [runIOracle_bind]
    have hsim : ∀ {R : Type} (p : IOracleProg authAdvPort R) (m0 t0 : U64),
        let r1 := runIOracle realAuthProto.stepAdv p (m0, t0)
        let r2 := runIOracle idealAuthFunc.stepAdv
          (liftThroughSim (UcAdversary.dummy authAdvPort) p ()) m0
        r1.1 = (m0, t0) ∧ r2.1 = m0 ∧ r2.2.1 = () ∧ r1.2 = r2.2.2 := by
      intro R p
      induction p with
      | ret r =>
        intro m0 t0
        exact ⟨rfl, rfl, rfl, rfl⟩
      | call aq ak ihp =>
        intro m0 t0
        dsimp only [runIOracle, realAuthProto, idealAuthFunc, liftThroughSim,
          UcAdversary.dummy, IOracleProg.bind]
        exact ihp m0 m0 t0
    have h := hsim (A.step stA q) m t
    rcases h with ⟨h1, h2, h3, h4⟩
    dsimp only [runIOracle] at h1 h2 h3 h4 ⊢
    have h4a := congrArg Prod.fst h4
    have h4b := congrArg Prod.snd h4
    rw [h1, h2, h3, h4a, h4b]
    exact ih _ m t _

end Wrela.Constitution.UC
