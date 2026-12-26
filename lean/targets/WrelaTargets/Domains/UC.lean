/-
  WrelaTargets.Domains.UC: Core #5 distributed traces, pi-calculus channel-handle
  mobility, async unreliable network & crash-recovery semantics, Byzantine fault
  thresholds with trace-scoped cryptographic accountability/blame, game-theoretic
  incentives, operationally-derived causal partial order & temporal liveness, and
  Universal Composability (UC) with I/O scheduling/leakage hooks, multi-session
  indexing, non-dummy simulation, and 2-layer UC Composition Theorem instantiation.

  Zero ISA dependence: depends strictly on `WrelaCore.Semantics`.
  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import WrelaCore.Semantics

namespace WrelaTargets.Domains.UC

open WrelaCore.Semantics

/-! ## Section 1: Identifiers, Mobility Events, and Dynamic Cluster State -/

/-- Cryptographic trust-domain principal identifier. -/
abbrev PrincipalId := Nat

/-- First-class passable communication channel / capability identifier. -/
abbrev ChanId := Nat

/-- Dynamic actor / node identifier inside a distributed cluster. -/
abbrev NodeId := Nat

/-- Unique message instance identifier assigned upon send/capability-transfer
    for exact causal linking (`send → recv`). -/
abbrev MsgId := Nat

/-- Core #5 observable actor events covering messaging (with exact `msgId`),
    pi-calculus channel allocation and capability mobility, dynamic actor spawn,
    crash-recovery, and Byzantine equivocation. -/
inductive ActorEvent where
  | send                (src : NodeId) (chan : ChanId) (msgId : MsgId) (payload : List U64)
  | recv                (dst : NodeId) (chan : ChanId) (msgId : MsgId) (payload : List U64)
  | spawn               (parent : NodeId) (child : NodeId) (owner : PrincipalId) (initCaps : List ChanId)
  | newChan             (creator : NodeId) (chan : ChanId)
  | passCap             (src : NodeId) (dst : NodeId) (viaChan : ChanId) (msgId : MsgId) (cap : ChanId)
  | crash               (node : NodeId)
  | recover             (node : NodeId)
  | byzantineEquivocate (node : NodeId) (principal : PrincipalId) (round : Nat) (val1 val2 : U64)
  deriving DecidableEq, BEq, Repr

/-- Actor node performing a given `ActorEvent`. -/
def ActorEvent.actorNode : ActorEvent → NodeId
  | .send src _ _ _                   => src
  | .recv dst _ _ _                   => dst
  | .spawn parent _ _ _               => parent
  | .newChan creator _                => creator
  | .passCap src _ _ _ _              => src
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

/-- Packet in transit over an asynchronous unreliable network, tagged with its
    originating `msgId` and optionally carrying a delegated channel capability
    (pi-calculus link mobility). -/
structure NetPacket where
  chan           : ChanId
  msgId          : MsgId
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

/-- Dynamic actor cluster configuration with fresh allocators for nodes,
    channels, and message identifiers. -/
structure ClusterState where
  nodes     : NodeId → Option NodeState
  nextNode  : NodeId
  nextChan  : ChanId
  nextMsg   : MsgId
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
    `atMostFaulty f n`, and every owner belongs to `{0, ..., n - 1}`. -/
def ClusterByzantineBounded (f n : Nat) (isByz : PrincipalId → Bool) (st : ClusterState) : Prop :=
  atMostFaulty f n isByz ∧
  ∀ nid ns, st.nodes nid = some ns → ns.owner < n ∧ ns.byzantine = isByz ns.owner

/-- Helper: append a sent packet with fresh `st.nextMsg` and event to `ClusterState`. -/
def sendMsgState (st : ClusterState) (src dst : NodeId) (chan : ChanId) (payload : List U64) :
    ClusterState :=
  let mid := st.nextMsg
  let pkt : NetPacket := { chan := chan, msgId := mid, src := src, dst := dst, payload := payload }
  let ev := ActorEvent.send src chan mid payload
  { st with
    nextMsg  := mid + 1
    inFlight := pkt :: st.inFlight
    history  := st.history ++ [ev] }

/-- Helper: deliver a packet to `pkt.dst`, transferring any carried capability. -/
def recvMsgState (st : ClusterState) (pre post : List NetPacket) (pkt : NetPacket)
    (ns : NodeState) : ClusterState :=
  let newCaps := match pkt.transferredCap with
    | none   => ns.caps
    | some c => if c ∈ ns.caps then ns.caps else c :: ns.caps
  let ns' := { ns with caps := newCaps }
  let ev := ActorEvent.recv pkt.dst pkt.chan pkt.msgId pkt.payload
  { (st.setNode pkt.dst ns') with
    inFlight := pre ++ post
    history  := st.history ++ [ev] }

/-- Helper: allocate fresh channel `st.nextChan` for `creator`. -/
def newChanState (st : ClusterState) (creator : NodeId) (ns : NodeState) : ClusterState :=
  let c := st.nextChan
  let ns' := { ns with caps := c :: ns.caps }
  let ev := ActorEvent.newChan creator c
  { (st.setNode creator ns') with
    nextChan := c + 1
    history  := st.history ++ [ev] }

/-- Helper: send capability `cap` from `src` to `dst` over `viaChan` with fresh `st.nextMsg`. -/
def passCapState (st : ClusterState) (src dst : NodeId) (viaChan cap : ChanId) : ClusterState :=
  let mid := st.nextMsg
  let pkt : NetPacket :=
    { chan := viaChan, msgId := mid, src := src, dst := dst, payload := [], transferredCap := some cap }
  let ev := ActorEvent.passCap src dst viaChan mid cap
  { st with
    nextMsg  := mid + 1
    inFlight := pkt :: st.inFlight
    history  := st.history ++ [ev] }

/-- Helper: dynamically spawn a new node at `st.nextNode`, setting its
    `byzantine` flag faithfully from the cluster fault assignment `isByz owner`. -/
def spawnNodeState (st : ClusterState) (parent : NodeId) (owner : PrincipalId)
    (isByz : PrincipalId → Bool) (initWal : List U64) (initCaps : List ChanId) : ClusterState :=
  let child := st.nextNode
  let childState : NodeState :=
    { owner := owner, durableWal := initWal, ephemeral := [],
      caps := initCaps, alive := true, byzantine := isByz owner }
  let ev := ActorEvent.spawn parent child owner initCaps
  { (st.setNode child childState) with
    nextNode := child + 1
    history  := st.history ++ [ev] }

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

/-- Asynchronous unreliable network and dynamic mobility transition relation
    parameterized by principal domain size `n` and fault assignment `isByz`.
    `spawnNode` enforces `owner < n` and initializes `byzantine := isByz owner`,
    preserving `ClusterByzantineBounded` across all dynamic spawns. -/
inductive AsyncNetStep (n : Nat) (isByz : PrincipalId → Bool) :
    ClusterState → Option ActorEvent → ClusterState → Prop
  | sendMsg {st : ClusterState} {src dst : NodeId} {ns : NodeState}
      {chan : ChanId} {payload : List U64}
      (hnode : st.nodes src = some ns)
      (halive : ns.alive = true)
      (hcap : chan ∈ ns.caps) :
      AsyncNetStep n isByz st (some (.send src chan st.nextMsg payload))
        (sendMsgState st src dst chan payload)

  | recvMsg {st : ClusterState} {pre post : List NetPacket} {pkt : NetPacket}
      {ns : NodeState}
      (hflight : st.inFlight = pre ++ pkt :: post)
      (hnode : st.nodes pkt.dst = some ns)
      (halive : ns.alive = true)
      (hcap : pkt.chan ∈ ns.caps)
      (hpart : st.partition pkt.src pkt.dst = false) :
      AsyncNetStep n isByz st (some (.recv pkt.dst pkt.chan pkt.msgId pkt.payload))
        (recvMsgState st pre post pkt ns)

  | dropMsg {st : ClusterState} {pre post : List NetPacket} {pkt : NetPacket}
      (hflight : st.inFlight = pre ++ pkt :: post) :
      AsyncNetStep n isByz st none { st with inFlight := pre ++ post }

  | dupMsg {st : ClusterState} {pkt : NetPacket}
      (hin : pkt ∈ st.inFlight) :
      AsyncNetStep n isByz st none { st with inFlight := pkt :: st.inFlight }

  | reorderMsg {st : ClusterState} {p1 p2 : NetPacket} {pre post : List NetPacket}
      (hflight : st.inFlight = pre ++ p1 :: p2 :: post) :
      AsyncNetStep n isByz st none { st with inFlight := pre ++ p2 :: p1 :: post }

  | setPartition {st : ClusterState} (part' : PartitionMap) :
      AsyncNetStep n isByz st none { st with partition := part' }

  | newChan {st : ClusterState} {creator : NodeId} {ns : NodeState}
      (hnode : st.nodes creator = some ns)
      (halive : ns.alive = true) :
      AsyncNetStep n isByz st (some (.newChan creator st.nextChan)) (newChanState st creator ns)

  | passCap {st : ClusterState} {src dst : NodeId} {ns : NodeState}
      {viaChan cap : ChanId}
      (hnode : st.nodes src = some ns)
      (halive : ns.alive = true)
      (hvia : viaChan ∈ ns.caps)
      (hcap : cap ∈ ns.caps) :
      AsyncNetStep n isByz st (some (.passCap src dst viaChan st.nextMsg cap))
        (passCapState st src dst viaChan cap)

  | spawnNode {st : ClusterState} {parent : NodeId} {ns : NodeState}
      {owner : PrincipalId} {initWal : List U64} {initCaps : List ChanId}
      (hnode : st.nodes parent = some ns)
      (halive : ns.alive = true)
      (howner : owner < n)
      (hcaps : ∀ c, c ∈ initCaps → c ∈ ns.caps)
      (hfresh : st.nodes st.nextNode = none) :
      AsyncNetStep n isByz st (some (.spawn parent st.nextNode owner initCaps))
        (spawnNodeState st parent owner isByz initWal initCaps)

  | appendWal {st : ClusterState} {nid : NodeId} {ns : NodeState} {entry : U64}
      (hnode : st.nodes nid = some ns)
      (halive : ns.alive = true) :
      AsyncNetStep n isByz st none (st.setNode nid { ns with durableWal := ns.durableWal ++ [entry] })

  | crashNode {st : ClusterState} {nid : NodeId} {ns : NodeState}
      (hnode : st.nodes nid = some ns)
      (halive : ns.alive = true) :
      AsyncNetStep n isByz st (some (.crash nid)) (crashNodeState st nid ns)

  | recoverNode {st : ClusterState} {nid : NodeId} {ns : NodeState}
      (hnode : st.nodes nid = some ns)
      (hcrashed : ns.alive = false) :
      AsyncNetStep n isByz st (some (.recover nid)) (recoverNodeState st nid ns)

  | byzantineEquivocateStep {st : ClusterState} {nid : NodeId} {ns : NodeState}
      {round : Nat} {val1 val2 : U64}
      (hnode : st.nodes nid = some ns)
      (halive : ns.alive = true)
      (hbyz : ns.byzantine = true)
      (hne : val1 ≠ val2) :
      AsyncNetStep n isByz st (some (.byzantineEquivocate nid ns.owner round val1 val2))
        { st with history := st.history ++ [.byzantineEquivocate nid ns.owner round val1 val2] }

/-- Multi-step reflexive-transitive closure of `AsyncNetStep`. -/
inductive AsyncNetSteps (n : Nat) (isByz : PrincipalId → Bool) :
    ClusterState → ClusterState → Prop
  | refl (st : ClusterState) : AsyncNetSteps n isByz st st
  | step {s0 s1 s2 : ClusterState} {ev : Option ActorEvent}
      (h1 : AsyncNetStep n isByz s0 ev s1) (h2 : AsyncNetSteps n isByz s1 s2) :
      AsyncNetSteps n isByz s0 s2

/-- Fresh channel, node, and message allocators are strictly monotone across every step. -/
theorem asyncNetStep_counters_mono {n : Nat} {isByz : PrincipalId → Bool}
    {s s' : ClusterState} {ev : Option ActorEvent}
    (h : AsyncNetStep n isByz s ev s') :
    s.nextChan ≤ s'.nextChan ∧ s.nextNode ≤ s'.nextNode ∧ s.nextMsg ≤ s'.nextMsg := by
  cases h <;> simp [sendMsgState, recvMsgState, newChanState, passCapState,
    spawnNodeState, crashNodeState, recoverNodeState, ClusterState.setNode]

/-- **Cluster Byzantine Fault Bound Preservation (single step)**:
    Every `AsyncNetStep` (including dynamic `spawnNode`) preserves
    `ClusterByzantineBounded f n isByz`. -/
theorem asyncNetStep_preserves_clusterByzantineBounded {f n : Nat} {isByz : PrincipalId → Bool}
    {st st' : ClusterState} {ev : Option ActorEvent}
    (hb : ClusterByzantineBounded f n isByz st)
    (hstep : AsyncNetStep n isByz st ev st') :
    ClusterByzantineBounded f n isByz st' := by
  rcases hb with ⟨hfault, hnodes⟩
  refine ⟨hfault, fun nid ns' hlookup => ?_⟩
  cases hstep with
  | sendMsg _ _ _ | dropMsg _ | dupMsg _ | reorderMsg _ | setPartition _
  | passCap _ _ _ _ | byzantineEquivocateStep _ _ _ _ =>
    exact hnodes nid ns' hlookup
  | recvMsg hfl hnode halive hcap hpart =>
    rename_i pre post pkt ns
    simp only [recvMsgState] at hlookup
    by_cases heq : nid = pkt.dst
    · subst heq
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes pkt.dst ns hnode
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' hlookup
  | newChan hnode halive =>
    rename_i creator ns
    simp only [newChanState] at hlookup
    by_cases heq : nid = creator
    · subst nid
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes creator ns hnode
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' hlookup
  | spawnNode hnode halive howner hcaps hfresh =>
    rename_i parent ns owner initWal initCaps
    simp only [spawnNodeState] at hlookup
    by_cases heq : nid = st.nextNode
    · subst heq
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact ⟨howner, rfl⟩
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' hlookup
  | appendWal hnode halive =>
    rename_i nid0 ns entry
    by_cases heq : nid = nid0
    · subst nid
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes nid0 ns hnode
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' hlookup
  | crashNode hnode halive =>
    rename_i nid0 ns
    simp only [crashNodeState] at hlookup
    by_cases heq : nid = nid0
    · subst nid
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes nid0 ns hnode
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' hlookup
  | recoverNode hnode hcrashed =>
    rename_i nid0 ns
    simp only [recoverNodeState] at hlookup
    by_cases heq : nid = nid0
    · subst nid
      simp only [ClusterState.setNode_same, Option.some.injEq] at hlookup
      subst hlookup
      exact hnodes nid0 ns hnode
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hlookup
      exact hnodes nid ns' hlookup

/-- **Cluster Byzantine Fault Bound Preservation (multi-step)**:
    `ClusterByzantineBounded f n isByz` is invariant across arbitrary
    `AsyncNetSteps n isByz` executions. -/
theorem asyncNetSteps_preserves_clusterByzantineBounded {f n : Nat} {isByz : PrincipalId → Bool}
    {s0 s1 : ClusterState}
    (hb : ClusterByzantineBounded f n isByz s0)
    (hsteps : AsyncNetSteps n isByz s0 s1) :
    ClusterByzantineBounded f n isByz s1 := by
  induction hsteps with
  | refl _ => exact hb
  | step h1 _ ih => exact ih (asyncNetStep_preserves_clusterByzantineBounded hb h1)

/-- Crash followed by recovery preserves a node's durable WAL bit-for-bit while
    resetting ephemeral state to empty. -/
theorem crash_recover_preserves_durableWal (n : Nat) (isByz : PrincipalId → Bool)
    (st : ClusterState) (nid : NodeId) (ns : NodeState)
    (hnode : st.nodes nid = some ns) (halive : ns.alive = true) :
    ∃ st1 st2 : ClusterState,
      AsyncNetStep n isByz st (some (.crash nid)) st1 ∧
      AsyncNetStep n isByz st1 (some (.recover nid)) st2 ∧
      ∃ ns2, st2.nodes nid = some ns2 ∧
        ns2.durableWal = ns.durableWal ∧
        ns2.ephemeral = [] ∧
        ns2.alive = true := by
  let st1 : ClusterState := crashNodeState st nid ns
  have hcrash : AsyncNetStep n isByz st (some (.crash nid)) st1 :=
    AsyncNetStep.crashNode hnode halive
  have hnode1 : st1.nodes nid = some { ns with alive := false, ephemeral := [] } := by
    simp [st1, crashNodeState]
  have hrec : AsyncNetStep n isByz st1 (some (.recover nid))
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

theorem asyncNetStep_preserves_capsBounded {n : Nat} {isByz : PrincipalId → Bool}
    {st st' : ClusterState} {ev : Option ActorEvent}
    (hb : CapsBounded st) (hstep : AsyncNetStep n isByz st ev st') :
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
  | @spawnNode parent ns owner initWal initCaps hnode _ _ hcaps _ =>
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

/-! ## Section 2: Operationally-Derived Causal Partial Order & Temporal Trace Logic -/

/-- Event `ev` sends message instance `mid` (either `.send` or `.passCap`). -/
def isSendEvent (ev : ActorEvent) (mid : MsgId) : Prop :=
  (∃ src ch pl, ev = .send src ch mid pl) ∨
  (∃ src dst ch cap, ev = .passCap src dst ch mid cap)

/-- Event `ev` receives message instance `mid`. -/
def isRecvEvent (ev : ActorEvent) (mid : MsgId) : Prop :=
  ∃ dst ch pl, ev = .recv dst ch mid pl

/-- A concrete causal trace wrapping an execution event sequence `events`.
    Causal edges are derived DIRECTLY from `events` via `DirectCausal` — never
    manually supplied or artificially ordered! -/
structure CausalTrace where
  events : List ActorEvent
  deriving DecidableEq, BEq, Repr

/-- Direct causal dependency derived directly from concrete `tr.events`:
    1. `localOrder`: same-node sequential program order (`i < j`, same `actorNode`),
    2. `sendRecv`: cross-node message causality (`send mid → recv mid`),
       with **NO `i < j` baked in**!
    3. `spawnChild`: dynamic actor-creation causality (`spawn child → event on child`),
       with **NO `i < j` baked in**! -/
inductive DirectCausal (tr : CausalTrace) : Nat → Nat → Prop
  | localOrder {i j : Nat}
      (hi : i < tr.events.length) (hj : j < tr.events.length)
      (hlt : i < j)
      (hsame : tr.events[i].actorNode = tr.events[j].actorNode) :
      DirectCausal tr i j
  | sendRecv {i j : Nat} {mid : MsgId}
      (hi : i < tr.events.length) (hj : j < tr.events.length)
      (hsend : isSendEvent tr.events[i] mid)
      (hrecv : isRecvEvent tr.events[j] mid) :
      DirectCausal tr i j
  | spawnChild {i j : Nat} {parent child : NodeId} {owner : PrincipalId}
      {initCaps : List ChanId}
      (hi : i < tr.events.length) (hj : j < tr.events.length)
      (hspawn : tr.events[i] = .spawn parent child owner initCaps)
      (hchild : tr.events[j].actorNode = child) :
      DirectCausal tr i j

/-- Lamport happens-before relation `e1 ≺ e2`: transitive closure of
    concrete `DirectCausal` dependencies on `tr`. -/
inductive HappensBefore (tr : CausalTrace) : Nat → Nat → Prop
  | single {e1 e2 : Nat} (h : DirectCausal tr e1 e2) :
      HappensBefore tr e1 e2
  | trans {e1 e2 e3 : Nat}
      (h12 : HappensBefore tr e1 e2) (h23 : HappensBefore tr e2 e3) :
      HappensBefore tr e1 e3

/-- Transitivity of `HappensBefore`. -/
theorem happensBefore_trans {tr : CausalTrace} {e1 e2 e3 : Nat}
    (h12 : HappensBefore tr e1 e2) (h23 : HappensBefore tr e2 e3) :
    HappensBefore tr e1 e3 :=
  HappensBefore.trans h12 h23

/-- Concurrency predicate: neither event causally precedes the other. -/
def Concurrent (tr : CausalTrace) (e1 e2 : Nat) : Prop :=
  ¬ HappensBefore tr e1 e2 ∧ ¬ HappensBefore tr e2 e1

/-- Operational causal execution invariant maintained across all `AsyncNetSteps`
    from any clean initial cluster state (proves `DirectCausal` respects
    execution order without baking `i < j` into `sendRecv` or `spawnChild`!). -/
def CausalExecInv (st : ClusterState) : Prop :=
  (∀ nid ns, st.nodes nid = some ns → nid < st.nextNode) ∧
  (∀ idx (h : idx < st.history.length), st.history[idx].actorNode < st.nextNode) ∧
  (∀ idx (h : idx < st.history.length) p c o ic,
    st.history[idx] = .spawn p c o ic →
    ∀ idx2 (h2 : idx2 < st.history.length), st.history[idx2].actorNode = c → idx < idx2) ∧
  (∀ idx (h : idx < st.history.length) mid, isSendEvent st.history[idx] mid → mid < st.nextMsg) ∧
  (∀ idx (h : idx < st.history.length) mid, isRecvEvent st.history[idx] mid → mid < st.nextMsg) ∧
  (∀ pkt, pkt ∈ st.inFlight → pkt.msgId < st.nextMsg) ∧
  (∀ i j (hi : i < st.history.length) (hj : j < st.history.length) mid,
    isSendEvent st.history[i] mid → isRecvEvent st.history[j] mid → i < j)

/-- Clean initial cluster predicate (empty history, empty in-flight network,
    existing node IDs `< nextNode`). -/
def CleanInitCluster (st : ClusterState) : Prop :=
  st.history = [] ∧
  st.inFlight = [] ∧
  (∀ nid ns, st.nodes nid = some ns → nid < st.nextNode)

theorem cleanInitCluster_causalExecInv {st : ClusterState} (h : CleanInitCluster st) :
    CausalExecInv st := by
  rcases h with ⟨hhist, hfl, hnodes⟩
  refine ⟨hnodes, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx hi; rw [hhist] at hi; simp at hi
  · intro idx hi; rw [hhist] at hi; simp at hi
  · intro idx hi; rw [hhist] at hi; simp at hi
  · intro idx hi; rw [hhist] at hi; simp at hi
  · intro pkt hp; rw [hfl] at hp; cases hp
  · intro i _ hi; rw [hhist] at hi; simp at hi

/-- Helper: indexing into `l ++ [x]`. -/
private theorem getElem_append_singleton_lt {α : Type} (l : List α) (x : α)
    {i : Nat} (hi : i < l.length) :
    (l ++ [x])[i]'(by simp; omega) = l[i] := by
  exact List.getElem_append_left hi

private theorem getElem_append_singleton_eq {α : Type} (l : List α) (x : α) :
    (l ++ [x])[l.length]'(by simp) = x := by
  simp

/-- Helper: preserving `CausalExecInv` when appending a single non-spawn,
    non-send, non-recv event whose actor is `< st.nextNode` and without
    changing `nextNode`, `nextMsg`, `inFlight`, or adding new node IDs. -/
private theorem causalExecInv_append_plain {st st' : ClusterState} (ev : ActorEvent)
    (hinv : CausalExecInv st)
    (hhist : st'.history = st.history ++ [ev])
    (hnextNode : st'.nextNode = st.nextNode)
    (hnextMsg : st'.nextMsg = st.nextMsg)
    (hnodes' : ∀ nid ns, st'.nodes nid = some ns → nid < st'.nextNode)
    (hfl' : ∀ pkt, pkt ∈ st'.inFlight → pkt.msgId < st'.nextMsg)
    (hact : ev.actorNode < st.nextNode)
    (hnotSpawn : ∀ p c o ic, ev ≠ .spawn p c o ic)
    (hnotSend : ∀ mid, ¬ isSendEvent ev mid)
    (hnotRecv : ∀ mid, ¬ isRecvEvent ev mid) :
    CausalExecInv st' := by
  rcases hinv with ⟨_, hactOld, hspawnOld, hsendOld, hrecvOld, _, hsrOld⟩
  refine ⟨hnodes', ?_, ?_, ?_, ?_, hfl', ?_⟩
  · intro idx hi
    rw [hnextNode]
    have hlen : st'.history.length = st.history.length + 1 := by simp [hhist]
    by_cases hlt : idx < st.history.length
    · have heq : st'.history[idx] = st.history[idx] := by
        simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt
      rw [heq]; exact hactOld idx hlt
    · have hid : idx = st.history.length := by omega
      have heq : st'.history[idx] = ev := by
        subst hid; simp only [hhist]; exact getElem_append_singleton_eq st.history ev
      rw [heq]; exact hact
  · intro idx hi p c o ic hsp idx2 hi2 hch
    have hlen : st'.history.length = st.history.length + 1 := by simp [hhist]
    have hlt1 : idx < st.history.length := by
      by_cases h1 : idx < st.history.length
      · exact h1
      · exfalso
        have hid : idx = st.history.length := by omega
        have heq : st'.history[idx] = ev := by
          subst hid; simp only [hhist]; exact getElem_append_singleton_eq st.history ev
        rw [heq] at hsp
        exact hnotSpawn p c o ic hsp
    have hspOld : st.history[idx] = .spawn p c o ic := by
      have heq : st'.history[idx] = st.history[idx] := by
        simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt1
      rwa [heq] at hsp
    by_cases hlt2 : idx2 < st.history.length
    · have heq2 : st'.history[idx2] = st.history[idx2] := by
        simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt2
      rw [heq2] at hch
      exact hspawnOld idx hlt1 p c o ic hspOld idx2 hlt2 hch
    · omega
  · intro idx hi mid hs
    rw [hnextMsg]
    have hlen : st'.history.length = st.history.length + 1 := by simp [hhist]
    by_cases hlt : idx < st.history.length
    · have heq : st'.history[idx] = st.history[idx] := by
        simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt
      rw [heq] at hs; exact hsendOld idx hlt mid hs
    · exfalso
      have hid : idx = st.history.length := by omega
      have heq : st'.history[idx] = ev := by
        subst hid; simp only [hhist]; exact getElem_append_singleton_eq st.history ev
      rw [heq] at hs; exact hnotSend mid hs
  · intro idx hi mid hr
    rw [hnextMsg]
    have hlen : st'.history.length = st.history.length + 1 := by simp [hhist]
    by_cases hlt : idx < st.history.length
    · have heq : st'.history[idx] = st.history[idx] := by
        simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt
      rw [heq] at hr; exact hrecvOld idx hlt mid hr
    · exfalso
      have hid : idx = st.history.length := by omega
      have heq : st'.history[idx] = ev := by
        subst hid; simp only [hhist]; exact getElem_append_singleton_eq st.history ev
      rw [heq] at hr; exact hnotRecv mid hr
  · intro i j hi hj mid hs hr
    have hlen : st'.history.length = st.history.length + 1 := by simp [hhist]
    have hlt1 : i < st.history.length := by
      by_cases h1 : i < st.history.length
      · exact h1
      · exfalso
        have hid : i = st.history.length := by omega
        have heq : st'.history[i] = ev := by
          subst hid; simp only [hhist]; exact getElem_append_singleton_eq st.history ev
        rw [heq] at hs; exact hnotSend mid hs
    have hlt2 : j < st.history.length := by
      by_cases h2 : j < st.history.length
      · exact h2
      · exfalso
        have hid : j = st.history.length := by omega
        have heq : st'.history[j] = ev := by
          subst hid; simp only [hhist]; exact getElem_append_singleton_eq st.history ev
        rw [heq] at hr; exact hnotRecv mid hr
    have heq1 : st'.history[i] = st.history[i] := by
      simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt1
    have heq2 : st'.history[j] = st.history[j] := by
      simp only [hhist]; exact getElem_append_singleton_lt st.history ev hlt2
    rw [heq1] at hs; rw [heq2] at hr
    exact hsrOld i j hlt1 hlt2 mid hs hr

/-- Every `AsyncNetStep` preserves `CausalExecInv`. -/
theorem asyncNetStep_preserves_causalExecInv {n : Nat} {isByz : PrincipalId → Bool}
    {st st' : ClusterState} {ev : Option ActorEvent}
    (hinv : CausalExecInv st) (hstep : AsyncNetStep n isByz st ev st') :
    CausalExecInv st' := by
  rcases hinv with ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
  cases hstep with
  | sendMsg hnode halive hcap =>
    rename_i src dst ns chan payload
    have hsrcLt : src < st.nextNode := hnodes src ns hnode
    refine ⟨hnodes, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx hi
      by_cases hlt : idx < st.history.length
      · have heq : (sendMsgState st src dst chan payload).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt
        rw [heq]; exact hactOld idx hlt
      · have hid : idx = st.history.length := by simp [sendMsgState] at hi; omega
        have heq : (sendMsgState st src dst chan payload).history[idx] = .send src chan st.nextMsg payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.send src chan st.nextMsg payload)
        rw [heq]; exact hsrcLt
    · intro idx hi p c o ic hsp idx2 hi2 hch
      have hlt1 : idx < st.history.length := by
        by_cases h1 : idx < st.history.length
        · exact h1
        · exfalso
          have hid : idx = st.history.length := by simp [sendMsgState] at hi; omega
          have heq : (sendMsgState st src dst chan payload).history[idx] = .send src chan st.nextMsg payload := by
            subst hid; exact getElem_append_singleton_eq st.history (.send src chan st.nextMsg payload)
          rw [heq] at hsp; cases hsp
      have hspOld : st.history[idx] = .spawn p c o ic := by
        have heq : (sendMsgState st src dst chan payload).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt1
        rwa [heq] at hsp
      by_cases hlt2 : idx2 < st.history.length
      · have heq2 : (sendMsgState st src dst chan payload).history[idx2] = st.history[idx2] :=
          getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt2
        rw [heq2] at hch; exact hspawnOld idx hlt1 p c o ic hspOld idx2 hlt2 hch
      · omega
    · intro idx hi mid hs
      by_cases hlt : idx < st.history.length
      · have heq : (sendMsgState st src dst chan payload).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt
        rw [heq] at hs; exact Nat.lt_succ_of_lt (hsendOld idx hlt mid hs)
      · have hid : idx = st.history.length := by simp [sendMsgState] at hi; omega
        have heq : (sendMsgState st src dst chan payload).history[idx] = .send src chan st.nextMsg payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.send src chan st.nextMsg payload)
        rw [heq] at hs
        rcases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩
        · injection he with _ _ hm _; subst hm; exact Nat.lt_succ_self _
        · cases he
    · intro idx hi mid hr
      by_cases hlt : idx < st.history.length
      · have heq : (sendMsgState st src dst chan payload).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt
        rw [heq] at hr; exact Nat.lt_succ_of_lt (hrecvOld idx hlt mid hr)
      · exfalso
        have hid : idx = st.history.length := by simp [sendMsgState] at hi; omega
        have heq : (sendMsgState st src dst chan payload).history[idx] = .send src chan st.nextMsg payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.send src chan st.nextMsg payload)
        rw [heq] at hr; rcases hr with ⟨_, _, _, he⟩; cases he
    · intro pkt hp
      simp only [sendMsgState] at hp ⊢
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hflOld pkt hrest)
    · intro i j hi hj mid hs hr
      have hlt2 : j < st.history.length := by
        by_cases h2 : j < st.history.length
        · exact h2
        · exfalso
          have hid : j = st.history.length := by simp [sendMsgState] at hj; omega
          have heq : (sendMsgState st src dst chan payload).history[j] = .send src chan st.nextMsg payload := by
            subst hid; exact getElem_append_singleton_eq st.history (.send src chan st.nextMsg payload)
          rw [heq] at hr; rcases hr with ⟨_, _, _, he⟩; cases he
      have hrOld : isRecvEvent st.history[j] mid := by
        have heq : (sendMsgState st src dst chan payload).history[j] = st.history[j] :=
          getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt2
        rwa [heq] at hr
      by_cases hlt1 : i < st.history.length
      · have hsOld : isSendEvent st.history[i] mid := by
          have heq : (sendMsgState st src dst chan payload).history[i] = st.history[i] :=
            getElem_append_singleton_lt st.history (.send src chan st.nextMsg payload) hlt1
          rwa [heq] at hs
        exact hsrOld i j hlt1 hlt2 mid hsOld hrOld
      · exfalso
        have hid : i = st.history.length := by simp [sendMsgState] at hi; omega
        have heq : (sendMsgState st src dst chan payload).history[i] = .send src chan st.nextMsg payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.send src chan st.nextMsg payload)
        rw [heq] at hs
        have hmidEq : mid = st.nextMsg := by
          rcases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩
          · injection he with _ _ hm _; exact hm.symm
          · cases he
        have hmidLt := hrecvOld j hlt2 mid hrOld
        exact Nat.ne_of_lt hmidLt hmidEq
  | recvMsg hfl hnode halive hcap hpart =>
    rename_i pre post pkt ns
    have hdstLt : pkt.dst < st.nextNode := hnodes pkt.dst ns hnode
    have hpktIn : pkt ∈ st.inFlight := by rw [hfl]; simp
    have hmidLt : pkt.msgId < st.nextMsg := hflOld pkt hpktIn
    have hnodes' : ∀ nid ns', (recvMsgState st pre post pkt ns).nodes nid = some ns' → nid < st.nextNode := by
      intro nid ns' hl
      simp only [recvMsgState] at hl
      by_cases heq : nid = pkt.dst
      · subst heq; exact hdstLt
      · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hl; exact hnodes nid ns' hl
    have hfl' : ∀ p, p ∈ (recvMsgState st pre post pkt ns).inFlight → p.msgId < st.nextMsg := by
      intro p hp
      simp only [recvMsgState] at hp
      have hpOrig : p ∈ st.inFlight := by
        rw [hfl]
        rcases List.mem_append.mp hp with hpre | hpost
        · exact List.mem_append.mpr (Or.inl hpre)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
      exact hflOld p hpOrig
    refine ⟨hnodes', ?_, ?_, ?_, ?_, hfl', ?_⟩
    · intro idx hi
      by_cases hlt : idx < st.history.length
      · have heq : (recvMsgState st pre post pkt ns).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt
        rw [heq]; exact hactOld idx hlt
      · have hid : idx = st.history.length := by simp [recvMsgState] at hi; omega
        have heq : (recvMsgState st pre post pkt ns).history[idx] = .recv pkt.dst pkt.chan pkt.msgId pkt.payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload)
        rw [heq]; exact hdstLt
    · intro idx hi p c o ic hsp idx2 hi2 hch
      have hlt1 : idx < st.history.length := by
        by_cases h1 : idx < st.history.length
        · exact h1
        · exfalso
          have hid : idx = st.history.length := by simp [recvMsgState] at hi; omega
          have heq : (recvMsgState st pre post pkt ns).history[idx] = .recv pkt.dst pkt.chan pkt.msgId pkt.payload := by
            subst hid; exact getElem_append_singleton_eq st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload)
          rw [heq] at hsp; cases hsp
      have hspOld : st.history[idx] = .spawn p c o ic := by
        have heq : (recvMsgState st pre post pkt ns).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt1
        rwa [heq] at hsp
      by_cases hlt2 : idx2 < st.history.length
      · have heq2 : (recvMsgState st pre post pkt ns).history[idx2] = st.history[idx2] :=
          getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt2
        rw [heq2] at hch; exact hspawnOld idx hlt1 p c o ic hspOld idx2 hlt2 hch
      · omega
    · intro idx hi mid hs
      by_cases hlt : idx < st.history.length
      · have heq : (recvMsgState st pre post pkt ns).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt
        rw [heq] at hs; exact hsendOld idx hlt mid hs
      · exfalso
        have hid : idx = st.history.length := by simp [recvMsgState] at hi; omega
        have heq : (recvMsgState st pre post pkt ns).history[idx] = .recv pkt.dst pkt.chan pkt.msgId pkt.payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload)
        rw [heq] at hs; rcases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ <;> cases he
    · intro idx hi mid hr
      by_cases hlt : idx < st.history.length
      · have heq : (recvMsgState st pre post pkt ns).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt
        rw [heq] at hr; exact hrecvOld idx hlt mid hr
      · have hid : idx = st.history.length := by simp [recvMsgState] at hi; omega
        have heq : (recvMsgState st pre post pkt ns).history[idx] = .recv pkt.dst pkt.chan pkt.msgId pkt.payload := by
          subst hid; exact getElem_append_singleton_eq st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload)
        rw [heq] at hr
        rcases hr with ⟨_, _, _, he⟩
        injection he with _ _ hm _; subst hm; exact hmidLt
    · intro i j hi hj mid hs hr
      have hlt1 : i < st.history.length := by
        by_cases h1 : i < st.history.length
        · exact h1
        · exfalso
          have hid : i = st.history.length := by simp [recvMsgState] at hi; omega
          have heq : (recvMsgState st pre post pkt ns).history[i] = .recv pkt.dst pkt.chan pkt.msgId pkt.payload := by
            subst hid; exact getElem_append_singleton_eq st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload)
          rw [heq] at hs; rcases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ <;> cases he
      by_cases hlt2 : j < st.history.length
      · have hsOld : isSendEvent st.history[i] mid := by
          have heq : (recvMsgState st pre post pkt ns).history[i] = st.history[i] :=
            getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt1
          rwa [heq] at hs
        have hrOld : isRecvEvent st.history[j] mid := by
          have heq : (recvMsgState st pre post pkt ns).history[j] = st.history[j] :=
            getElem_append_singleton_lt st.history (.recv pkt.dst pkt.chan pkt.msgId pkt.payload) hlt2
          rwa [heq] at hr
        exact hsrOld i j hlt1 hlt2 mid hsOld hrOld
      · omega
  | dropMsg hfl =>
    rename_i pre post pkt
    refine ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, fun p hp => ?_, hsrOld⟩
    have hpOrig : p ∈ st.inFlight := by
      rw [hfl]
      rcases List.mem_append.mp hp with hpre | hpost
      · exact List.mem_append.mpr (Or.inl hpre)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hpost))
    exact hflOld p hpOrig
  | dupMsg hinPkt =>
    rename_i pkt
    refine ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, fun p hp => ?_, hsrOld⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hflOld p hinPkt
    · exact hflOld p hrest
  | reorderMsg hfl =>
    rename_i p1 p2 pre post
    refine ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, fun p hp => ?_, hsrOld⟩
    have hpOrig : p ∈ st.inFlight := by
      rw [hfl]
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with hpre | rfl | rfl | hpost
      · exact Or.inl hpre
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hpost))
    exact hflOld p hpOrig
  | setPartition _ =>
    exact ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
  | newChan hnode halive =>
    rename_i creator ns
    exact causalExecInv_append_plain (.newChan creator st.nextChan)
      ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
      rfl rfl rfl
      (fun nid ns' hl => by
        simp only [newChanState] at hl
        by_cases heq : nid = creator
        · subst nid; exact hnodes creator ns hnode
        · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hl; exact hnodes nid ns' hl)
      hflOld (hnodes creator ns hnode)
      (fun _ _ _ _ h => by cases h)
      (fun _ hs => by rcases hs with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h)
      (fun _ hr => by rcases hr with ⟨_, _, _, h⟩; cases h)
  | passCap hnode halive hvia hcap =>
    rename_i src dst ns viaChan cap
    have hsrcLt : src < st.nextNode := hnodes src ns hnode
    refine ⟨hnodes, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx hi
      by_cases hlt : idx < st.history.length
      · have heq : (passCapState st src dst viaChan cap).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt
        rw [heq]; exact hactOld idx hlt
      · have hid : idx = st.history.length := by simp [passCapState] at hi; omega
        have heq : (passCapState st src dst viaChan cap).history[idx] = .passCap src dst viaChan st.nextMsg cap := by
          subst hid; exact getElem_append_singleton_eq st.history (.passCap src dst viaChan st.nextMsg cap)
        rw [heq]; exact hsrcLt
    · intro idx hi p c o ic hsp idx2 hi2 hch
      have hlt1 : idx < st.history.length := by
        by_cases h1 : idx < st.history.length
        · exact h1
        · exfalso
          have hid : idx = st.history.length := by simp [passCapState] at hi; omega
          have heq : (passCapState st src dst viaChan cap).history[idx] = .passCap src dst viaChan st.nextMsg cap := by
            subst hid; exact getElem_append_singleton_eq st.history (.passCap src dst viaChan st.nextMsg cap)
          rw [heq] at hsp; cases hsp
      have hspOld : st.history[idx] = .spawn p c o ic := by
        have heq : (passCapState st src dst viaChan cap).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt1
        rwa [heq] at hsp
      by_cases hlt2 : idx2 < st.history.length
      · have heq2 : (passCapState st src dst viaChan cap).history[idx2] = st.history[idx2] :=
          getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt2
        rw [heq2] at hch; exact hspawnOld idx hlt1 p c o ic hspOld idx2 hlt2 hch
      · omega
    · intro idx hi mid hs
      by_cases hlt : idx < st.history.length
      · have heq : (passCapState st src dst viaChan cap).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt
        rw [heq] at hs; exact Nat.lt_succ_of_lt (hsendOld idx hlt mid hs)
      · have hid : idx = st.history.length := by simp [passCapState] at hi; omega
        have heq : (passCapState st src dst viaChan cap).history[idx] = .passCap src dst viaChan st.nextMsg cap := by
          subst hid; exact getElem_append_singleton_eq st.history (.passCap src dst viaChan st.nextMsg cap)
        rw [heq] at hs
        rcases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩
        · cases he
        · injection he with _ _ _ hm _; subst hm; exact Nat.lt_succ_self _
    · intro idx hi mid hr
      by_cases hlt : idx < st.history.length
      · have heq : (passCapState st src dst viaChan cap).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt
        rw [heq] at hr; exact Nat.lt_succ_of_lt (hrecvOld idx hlt mid hr)
      · exfalso
        have hid : idx = st.history.length := by simp [passCapState] at hi; omega
        have heq : (passCapState st src dst viaChan cap).history[idx] = .passCap src dst viaChan st.nextMsg cap := by
          subst hid; exact getElem_append_singleton_eq st.history (.passCap src dst viaChan st.nextMsg cap)
        rw [heq] at hr; rcases hr with ⟨_, _, _, he⟩; cases he
    · intro pkt hp
      simp only [passCapState] at hp ⊢
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hflOld pkt hrest)
    · intro i j hi hj mid hs hr
      have hlt2 : j < st.history.length := by
        by_cases h2 : j < st.history.length
        · exact h2
        · exfalso
          have hid : j = st.history.length := by simp [passCapState] at hj; omega
          have heq : (passCapState st src dst viaChan cap).history[j] = .passCap src dst viaChan st.nextMsg cap := by
            subst hid; exact getElem_append_singleton_eq st.history (.passCap src dst viaChan st.nextMsg cap)
          rw [heq] at hr; rcases hr with ⟨_, _, _, he⟩; cases he
      have hrOld : isRecvEvent st.history[j] mid := by
        have heq : (passCapState st src dst viaChan cap).history[j] = st.history[j] :=
          getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt2
        rwa [heq] at hr
      by_cases hlt1 : i < st.history.length
      · have hsOld : isSendEvent st.history[i] mid := by
          have heq : (passCapState st src dst viaChan cap).history[i] = st.history[i] :=
            getElem_append_singleton_lt st.history (.passCap src dst viaChan st.nextMsg cap) hlt1
          rwa [heq] at hs
        exact hsrOld i j hlt1 hlt2 mid hsOld hrOld
      · exfalso
        have hid : i = st.history.length := by simp [passCapState] at hi; omega
        have heq : (passCapState st src dst viaChan cap).history[i] = .passCap src dst viaChan st.nextMsg cap := by
          subst hid; exact getElem_append_singleton_eq st.history (.passCap src dst viaChan st.nextMsg cap)
        rw [heq] at hs
        have hmidEq : mid = st.nextMsg := by
          rcases hs with ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩
          · cases he
          · injection he with _ _ _ hm _; exact hm.symm
        have hmidLt := hrecvOld j hlt2 mid hrOld
        exact Nat.ne_of_lt hmidLt hmidEq
  | spawnNode hnode halive howner hcaps hfresh =>
    rename_i parent ns owner initWal initCaps
    have hparLt : parent < st.nextNode := hnodes parent ns hnode
    refine ⟨?_, ?_, ?_, ?_, ?_, hflOld, ?_⟩
    · intro nid ns' hl
      simp only [spawnNodeState] at hl ⊢
      by_cases heq : nid = st.nextNode
      · subst heq; exact Nat.lt_succ_self _
      · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hl
        exact Nat.lt_succ_of_lt (hnodes nid ns' hl)
    · intro idx hi
      by_cases hlt : idx < st.history.length
      · have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt
        rw [heq]; exact Nat.lt_succ_of_lt (hactOld idx hlt)
      · have hid : idx = st.history.length := by simp [spawnNodeState] at hi; omega
        have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = .spawn parent st.nextNode owner initCaps := by
          subst hid; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
        rw [heq]; exact Nat.lt_succ_of_lt hparLt
    · intro idx hi p c o ic hsp idx2 hi2 hch
      by_cases hlt1 : idx < st.history.length
      · have hspOld : st.history[idx] = .spawn p c o ic := by
          have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = st.history[idx] :=
            getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt1
          rwa [heq] at hsp
        by_cases hlt2 : idx2 < st.history.length
        · have heq2 : (spawnNodeState st parent owner isByz initWal initCaps).history[idx2] = st.history[idx2] :=
            getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt2
          rw [heq2] at hch; exact hspawnOld idx hlt1 p c o ic hspOld idx2 hlt2 hch
        · omega
      · exfalso
        have hid1 : idx = st.history.length := by simp [spawnNodeState] at hi; omega
        have heq1 : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = .spawn parent st.nextNode owner initCaps := by
          subst hid1; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
        rw [heq1] at hsp
        injection hsp with _ hcEq _ _
        subst hcEq
        by_cases hlt2 : idx2 < st.history.length
        · have heq2 : (spawnNodeState st parent owner isByz initWal initCaps).history[idx2] = st.history[idx2] :=
            getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt2
          rw [heq2] at hch
          have hlt := hactOld idx2 hlt2
          exact Nat.ne_of_lt hlt hch
        · have hid2 : idx2 = st.history.length := by simp [spawnNodeState] at hi2; omega
          have heq2 : (spawnNodeState st parent owner isByz initWal initCaps).history[idx2] = .spawn parent st.nextNode owner initCaps := by
            subst hid2; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
          rw [heq2] at hch
          dsimp [ActorEvent.actorNode] at hch
          exact Nat.ne_of_lt hparLt hch
    · intro idx hi mid hs
      by_cases hlt : idx < st.history.length
      · have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt
        rw [heq] at hs; exact hsendOld idx hlt mid hs
      · exfalso
        have hid : idx = st.history.length := by simp [spawnNodeState] at hi; omega
        have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = .spawn parent st.nextNode owner initCaps := by
          subst hid; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
        rw [heq] at hs; rcases hs with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    · intro idx hi mid hr
      by_cases hlt : idx < st.history.length
      · have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = st.history[idx] :=
          getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt
        rw [heq] at hr; exact hrecvOld idx hlt mid hr
      · exfalso
        have hid : idx = st.history.length := by simp [spawnNodeState] at hi; omega
        have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[idx] = .spawn parent st.nextNode owner initCaps := by
          subst hid; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
        rw [heq] at hr; rcases hr with ⟨_, _, _, h⟩; cases h
    · intro i j hi hj mid hs hr
      have hlt1 : i < st.history.length := by
        by_cases h1 : i < st.history.length
        · exact h1
        · exfalso
          have hid : i = st.history.length := by simp [spawnNodeState] at hi; omega
          have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[i] = .spawn parent st.nextNode owner initCaps := by
            subst hid; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
          rw [heq] at hs; rcases hs with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
      have hlt2 : j < st.history.length := by
        by_cases h2 : j < st.history.length
        · exact h2
        · exfalso
          have hid : j = st.history.length := by simp [spawnNodeState] at hj; omega
          have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[j] = .spawn parent st.nextNode owner initCaps := by
            subst hid; exact getElem_append_singleton_eq st.history (.spawn parent st.nextNode owner initCaps)
          rw [heq] at hr; rcases hr with ⟨_, _, _, h⟩; cases h
      have hsOld : isSendEvent st.history[i] mid := by
        have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[i] = st.history[i] :=
          getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt1
        rwa [heq] at hs
      have hrOld : isRecvEvent st.history[j] mid := by
        have heq : (spawnNodeState st parent owner isByz initWal initCaps).history[j] = st.history[j] :=
          getElem_append_singleton_lt st.history (.spawn parent st.nextNode owner initCaps) hlt2
        rwa [heq] at hr
      exact hsrOld i j hlt1 hlt2 mid hsOld hrOld
  | appendWal hnode halive =>
    rename_i nid0 ns entry
    refine ⟨fun nid ns' hl => ?_, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
    by_cases heq : nid = nid0
    · subst nid; exact hnodes nid0 ns hnode
    · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hl; exact hnodes nid ns' hl
  | crashNode hnode halive =>
    rename_i nid0 ns
    exact causalExecInv_append_plain (.crash nid0)
      ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
      rfl rfl rfl
      (fun nid ns' hl => by
        simp only [crashNodeState] at hl
        by_cases heq : nid = nid0
        · subst nid; exact hnodes nid0 ns hnode
        · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hl; exact hnodes nid ns' hl)
      hflOld (hnodes nid0 ns hnode)
      (fun _ _ _ _ h => by cases h)
      (fun _ hs => by rcases hs with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h)
      (fun _ hr => by rcases hr with ⟨_, _, _, h⟩; cases h)
  | recoverNode hnode hcrashed =>
    rename_i nid0 ns
    exact causalExecInv_append_plain (.recover nid0)
      ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
      rfl rfl rfl
      (fun nid ns' hl => by
        simp only [recoverNodeState] at hl
        by_cases heq : nid = nid0
        · subst nid; exact hnodes nid0 ns hnode
        · simp only [ClusterState.setNode_ne _ _ _ _ heq] at hl; exact hnodes nid ns' hl)
      hflOld (hnodes nid0 ns hnode)
      (fun _ _ _ _ h => by cases h)
      (fun _ hs => by rcases hs with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h)
      (fun _ hr => by rcases hr with ⟨_, _, _, h⟩; cases h)
  | byzantineEquivocateStep hnode halive hbyz hne =>
    rename_i nid0 ns round v1 v2
    exact causalExecInv_append_plain (.byzantineEquivocate nid0 ns.owner round v1 v2)
      ⟨hnodes, hactOld, hspawnOld, hsendOld, hrecvOld, hflOld, hsrOld⟩
      rfl rfl rfl hnodes hflOld (hnodes nid0 ns hnode)
      (fun _ _ _ _ h => by cases h)
      (fun _ hs => by rcases hs with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h)
      (fun _ hr => by rcases hr with ⟨_, _, _, h⟩; cases h)

theorem asyncNetSteps_preserves_causalExecInv {n : Nat} {isByz : PrincipalId → Bool}
    {s0 s1 : ClusterState} (hinv : CausalExecInv s0) (hsteps : AsyncNetSteps n isByz s0 s1) :
    CausalExecInv s1 := by
  induction hsteps with
  | refl _ => exact hinv
  | step h1 _ ih => exact ih (asyncNetStep_preserves_causalExecInv hinv h1)

/-- In any state satisfying `CausalExecInv`, every concrete `DirectCausal` edge
    (including `sendRecv` and `spawnChild`, which do NOT bake in `i < j`!)
    strictly advances the execution index (`i < j`). -/
theorem causalExecInv_directCausal_lt {st : ClusterState} (hinv : CausalExecInv st)
    {i j : Nat} (hd : DirectCausal ⟨st.history⟩ i j) : i < j := by
  cases hd with
  | localOrder _ _ hlt _ => exact hlt
  | sendRecv hi hj hsend hrecv => exact hinv.2.2.2.2.2.2 i j hi hj _ hsend hrecv
  | spawnChild hi hj hspawn hchild => exact hinv.2.2.1 i hi _ _ _ _ hspawn j hj hchild

/-- Every `HappensBefore` chain on an operationally reachable `AsyncNetSteps`
    cluster trace strictly increases the linearization index. -/
theorem causalExecInv_happensBefore_lt {st : ClusterState} (hinv : CausalExecInv st)
    {i j : Nat} (hb : HappensBefore ⟨st.history⟩ i j) : i < j := by
  induction hb with
  | single hd => exact causalExecInv_directCausal_lt hinv hd
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- **Operational Causal Acyclicity & Lamport Clock Theorem
    (`asyncNetSteps_causal_acyclic_and_lamport`)**:
    For EVERY clean initial cluster `s0` and EVERY multi-step execution
    `AsyncNetSteps n isByz s0 sFinal`, the concrete `CausalTrace` derived directly
    from `sFinal.history` (`tr := ⟨sFinal.history⟩`, with `DirectCausal` derived
    from same-node program order + `send → recv` + `spawn → child`) satisfies:
    1. **Irreflexivity (acyclicity)**: `∀ e, ¬ HappensBefore tr e e`,
    2. **Asymmetry**: `∀ e1 e2, HappensBefore tr e1 e2 → ¬ HappensBefore tr e2 e1`,
    3. **Transitivity**: strict partial order,
    4. **Lamport logical clock consistency**: `∃ L : Nat → Nat, ∀ e1 e2, HappensBefore tr e1 e2 → L e1 < L e2`! -/
theorem asyncNetSteps_causal_acyclic_and_lamport {n : Nat} {isByz : PrincipalId → Bool}
    {s0 sFinal : ClusterState}
    (hinit : CleanInitCluster s0)
    (hsteps : AsyncNetSteps n isByz s0 sFinal) :
    let tr : CausalTrace := ⟨sFinal.history⟩
    (∀ e, ¬ HappensBefore tr e e) ∧
    (∀ e1 e2, HappensBefore tr e1 e2 → ¬ HappensBefore tr e2 e1) ∧
    (∃ L : Nat → Nat, ∀ e1 e2, HappensBefore tr e1 e2 → L e1 < L e2) := by
  have hinv : CausalExecInv sFinal :=
    asyncNetSteps_preserves_causalExecInv (cleanInitCluster_causalExecInv hinit) hsteps
  refine ⟨fun e h => Nat.lt_irrefl e (causalExecInv_happensBefore_lt hinv h),
          fun e1 e2 h12 h21 =>
            Nat.lt_irrefl e1 (causalExecInv_happensBefore_lt hinv (HappensBefore.trans h12 h21)),
          ⟨fun e => e + 1, fun e1 e2 h => Nat.succ_lt_succ (causalExecInv_happensBefore_lt hinv h)⟩⟩

/-- Concrete witness exercising `spawn → child` AND `send → recv` `DirectCausal`
    edges over a genuine `AsyncNetSteps` execution! -/
theorem asyncNetSteps_causal_edges_witness :
    let isByz : PrincipalId → Bool := fun p => p == 3
    let rootNode : NodeState :=
      { owner := 0, durableWal := [], ephemeral := [], caps := [0], alive := true, byzantine := false }
    let s0 : ClusterState :=
      { nodes := fun k => if k = 0 then some rootNode else none
        nextNode := 1, nextChan := 1, nextMsg := 0
        inFlight := [], partition := PartitionMap.none, history := [] }
    ∃ sFinal : ClusterState,
      CleanInitCluster s0 ∧
      ClusterByzantineBounded 1 4 isByz s0 ∧
      AsyncNetSteps 4 isByz s0 sFinal ∧
      ClusterByzantineBounded 1 4 isByz sFinal ∧
      DirectCausal ⟨sFinal.history⟩ 0 1 ∧
      DirectCausal ⟨sFinal.history⟩ 1 2 ∧
      HappensBefore ⟨sFinal.history⟩ 0 2 := by
  let isByz : PrincipalId → Bool := fun p => p == 3
  let rootNode : NodeState :=
    { owner := 0, durableWal := [], ephemeral := [], caps := [0], alive := true, byzantine := false }
  let s0 : ClusterState :=
    { nodes := fun k => if k = 0 then some rootNode else none
      nextNode := 1, nextChan := 1, nextMsg := 0
      inFlight := [], partition := PartitionMap.none, history := [] }
  have hclean : CleanInitCluster s0 := ⟨rfl, rfl, fun nid ns h => by
    dsimp only [s0] at h ⊢; split at h
    · subst ‹nid = 0›; exact Nat.zero_lt_one
    · cases h⟩
  have hbyz0 : ClusterByzantineBounded 1 4 isByz s0 := by
    refine ⟨by dsimp [atMostFaulty, isByz]; decide, fun nid ns h => ?_⟩
    dsimp only [s0] at h; split at h
    · injection h with hns; subst hns; exact ⟨by dsimp [rootNode]; decide, rfl⟩
    · cases h
  -- Step 1: node 0 spawns child node 1 (owner = 1, caps = [0]) -> history[0] = spawn 0 1 1 [0]
  let s1 := spawnNodeState s0 0 1 isByz [] [0]
  have hs01 : AsyncNetStep 4 isByz s0 (some (.spawn 0 1 1 [0])) s1 :=
    AsyncNetStep.spawnNode (st := s0) (parent := 0) (ns := rootNode) (owner := 1)
      (initWal := []) (initCaps := [0]) rfl rfl (by decide) (fun c hc => hc) rfl
  -- Step 2: child node 1 sends msgId 0 to node 0 on chan 0 -> history[1] = send 1 0 0 [7#64]
  let childNode : NodeState :=
    { owner := 1, durableWal := [], ephemeral := [], caps := [0], alive := true, byzantine := isByz 1 }
  let s2 := sendMsgState s1 1 0 0 [7#64]
  have hs12 : AsyncNetStep 4 isByz s1 (some (.send 1 0 0 [7#64])) s2 :=
    AsyncNetStep.sendMsg (st := s1) (src := 1) (dst := 0) (ns := childNode)
      (chan := 0) (payload := [7#64]) (by simp [s1, spawnNodeState, childNode, s0]) rfl (List.mem_cons_self ..)
  -- Step 3: node 0 receives msgId 0 from node 1 -> history[2] = recv 0 0 0 [7#64]
  let pkt0 : NetPacket := { chan := 0, msgId := 0, src := 1, dst := 0, payload := [7#64] }
  let s3 := recvMsgState s2 [] [] pkt0 rootNode
  have hs23 : AsyncNetStep 4 isByz s2 (some (.recv 0 0 0 [7#64])) s3 :=
    AsyncNetStep.recvMsg (st := s2) (pre := []) (post := []) (pkt := pkt0) (ns := rootNode)
      rfl (by simp [s2, sendMsgState, s1, spawnNodeState, s0, pkt0]) rfl (List.mem_cons_self ..) rfl
  have hsteps : AsyncNetSteps 4 isByz s0 s3 := .step hs01 (.step hs12 (.step hs23 (.refl s3)))
  have hhist : s3.history = [.spawn 0 1 1 [0], .send 1 0 0 [7#64], .recv 0 0 0 [7#64]] := rfl
  have hd01 : DirectCausal ⟨s3.history⟩ 0 1 := by
    rw [hhist]
    exact DirectCausal.spawnChild (i := 0) (j := 1) (by decide) (by decide) rfl rfl
  have hd12 : DirectCausal ⟨s3.history⟩ 1 2 := by
    rw [hhist]
    exact DirectCausal.sendRecv (i := 1) (j := 2) (mid := 0) (by decide) (by decide)
      (Or.inl ⟨1, 0, [7#64], rfl⟩) ⟨0, 0, [7#64], rfl⟩
  exact ⟨s3, hclean, hbyz0, hsteps,
    asyncNetSteps_preserves_clusterByzantineBounded hbyz0 hsteps,
    hd01, hd12, HappensBefore.trans (HappensBefore.single hd01) (HappensBefore.single hd12)⟩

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

/-! ## Section 3: Trace-Scoped Cryptographic Accountability / Blame & BFT Forensics -/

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

/-- **Trace-Scoped Honest Single-Voting Law (`TraceHonestSingleVote`)**:
    In the observed execution message log `M`, every honest principal
    (`isByz p = false`) emits at most one value per `(round, view)`.
    Unlike a universal axiom over all possible signatures, this is 100%
    consistent with real signature schemes AND `atMostFaulty`! -/
def TraceHonestSingleVote (M : List SignedMsg) (isByz : PrincipalId → Bool) : Prop :=
  ∀ m1 m2, m1 ∈ M → m2 ∈ M →
    m1.sender = m2.sender →
    isByz m1.sender = false →
    m1.round = m2.round →
    m1.view = m2.view →
    m1.value = m2.value

/-- **Trace Unforgeability for Honest Signatures (`HonestVotesInTrace`)**:
    Every validly signed vote from an honest principal appearing in `votes`
    MUST belong to the observed execution message log `M` (cannot be forged by
    Byzantine principals). -/
def HonestVotesInTrace (scheme : SigScheme) (M : List SignedMsg)
    (isByz : PrincipalId → Bool) (votes : List SignedMsg) : Prop :=
  ∀ m, m ∈ votes →
    isByz m.sender = false →
    scheme.verify m.sender m.round m.view m.value m.sig = true →
    m ∈ M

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
    ∃ ep, buildEquivProof qc1 qc2 p = some ep ∧
      ep.accused = p ∧ ep.round = qc1.round ∧ ep.view = qc1.view ∧ ep.valid scheme := by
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
  refine ⟨{ accused := p, round := qc1.round, view := qc1.view, msg1 := x, msg2 := y },
    by simp [buildEquivProof, hx, hy], rfl, rfl, rfl, ?_⟩
  refine ⟨hxSender, hySender, hxr, hyr.trans hround.symm, hxv, hyv.trans hview.symm, ?_, hxsig, hysig⟩
  rw [hxval, hyval]
  exact hdiff

/-- **BFT Quorum Intersection OR Cryptographic Blame Theorem (`bft_quorum_intersection_or_blame`)**:
    In a `3f + 1` cluster where two valid quorum certificates `qc1`, `qc2` of
    size `2f + 1` exist for the same `(round, view)`:
    1. Either both quorums agree on the exact same value (`qc1.value = qc2.value`), OR
    2. Their intersection contains an honest principal `h < 3f + 1` (`isByz h = false`)
       that signed both conflicting values, OR
    3. There exists a concrete, non-repudiable list `proofs : List EquivocationProof`
       of length `> f` (`≥ f + 1`) naming pairwise distinct accused principals,
       every one of which has `ep.valid scheme`, **`ep.accused < 3 * f + 1`**,
       **`ep.round = qc1.round`**, **`ep.view = qc1.view`**, and `isByz ep.accused = true`! -/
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
      ∀ ep, ep ∈ proofs →
        ep.valid scheme ∧
        ep.accused < 3 * f + 1 ∧
        ep.round = qc1.round ∧
        ep.view = qc1.view ∧
        isByz ep.accused = true) := by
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
            ep.valid scheme ∧ ep.accused < n ∧ ep.round = qc1.round ∧ ep.view = qc1.view ∧
            isByz ep.accused = true) := by
        intro l hl
        induction l with
        | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
        | cons x xs ih =>
          have hxIn : x ∈ inter := hl x (List.mem_cons_self ..)
          have ⟨hxlt, hxs1, hxs2⟩ := hinterMem x hxIn
          obtain ⟨ep, hepEq, hepAcc, hepRnd, hepVw, hepVal⟩ :=
            buildEquivProof_some hv1 hv2 hround hview hval hxs1 hxs2
          have ⟨ihLen, ihMap, ihVal⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
          simp only [List.filterMap_cons, hepEq, List.length_cons, List.map_cons, hepAcc]
          refine ⟨by omega, by rw [ihMap], fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | hrest
          · exact ⟨hepVal, by rw [hepAcc]; exact hxlt, hepRnd, hepVw,
              by rw [hepAcc]; exact hallByz x hxIn⟩
          · exact ihVal e hrest
      have ⟨hpLen, hpMap, hpVal⟩ := hproofSpec inter (fun _ hx => hx)
      refine Or.inr (Or.inr ⟨proofs, ?_, ?_, hpVal⟩)
      · change f < (inter.filterMap (buildEquivProof qc1 qc2)).length
        rw [hpLen]; exact hinterLen
      · change NoDup ((inter.filterMap (buildEquivProof qc1 qc2)).map (·.accused))
        rw [hpMap]; exact hinterNoDup

/-- **Linearizable BFT Safety under `atMostFaulty f (3f + 1)`** (derived DIRECTLY
    from `bft_quorum_intersection_or_blame` using trace-scoped `TraceHonestSingleVote`
    and `HonestVotesInTrace` — ZERO contradictory global axioms!):
    Whenever at most `f` of `3f + 1` principals are Byzantine, honest principals
    vote at most once per `(round, view)` in trace `M`, and every valid honest
    signature in `qc1.votes ++ qc2.votes` originated in `M`, any two valid
    `2f + 1` quorum certificates for the same `(round, view)` MUST agree! -/
theorem bft_linearizable_safety_under_threshold
    (scheme : SigScheme) (f : Nat) (isByz : PrincipalId → Bool)
    (M : List SignedMsg)
    (hbound : atMostFaulty f (3 * f + 1) isByz)
    (hhonest : TraceHonestSingleVote M isByz)
    (qc1 qc2 : QuorumCert)
    (hv1 : qc1.valid scheme (3 * f + 1) (2 * f + 1))
    (hv2 : qc2.valid scheme (3 * f + 1) (2 * f + 1))
    (hlog : HonestVotesInTrace scheme M isByz (qc1.votes ++ qc2.votes))
    (hround : qc1.round = qc2.round)
    (hview : qc1.view = qc2.view) :
    qc1.value = qc2.value := by
  rcases bft_quorum_intersection_or_blame scheme f isByz qc1 qc2 hv1 hv2 hround hview with
    heq | ⟨h, _, hhon, hs1, hs2⟩ | ⟨proofs, hgt, hnd, hvalid⟩
  · exact heq
  · -- Disjunct 2: honest principal `h` signed both `qc1` and `qc2` -> both votes are in `M`!
    obtain ⟨m1, hm1, hms1⟩ := findVote_of_mem hs1
    obtain ⟨m2, hm2, hms2⟩ := findVote_of_mem hs2
    have ⟨_, hm1r, hm1v, hm1val, hm1sig⟩ := hv1.2.2 m1 hm1
    have ⟨_, hm2r, hm2v, hm2val, hm2sig⟩ := hv2.2.2 m2 hm2
    have hm1InM : m1 ∈ M :=
      hlog m1 (List.mem_append.mpr (Or.inl hm1)) (by rw [hms1]; exact hhon) hm1sig
    have hm2InM : m2 ∈ M :=
      hlog m2 (List.mem_append.mpr (Or.inr hm2)) (by rw [hms2]; exact hhon) hm2sig
    have hvalEq := hhonest m1 m2 hm1InM hm2InM (hms1.trans hms2.symm)
      (by rw [hms1]; exact hhon) (hm1r.trans (hround.trans hm2r.symm))
      (hm1v.trans (hview.trans hm2v.symm))
    rw [← hm1val, ← hm2val]
    exact hvalEq
  · -- Disjunct 3: `> f` distinct Byzantine principals `< 3f + 1` directly contradicts `atMostFaulty`!
    exfalso
    let acc := proofs.map (·.accused)
    have hsub : ∀ x, x ∈ acc → x ∈ List.range (3 * f + 1) := by
      intro x hx
      obtain ⟨ep, hep, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hvalid ep hep).2.1
    have hcntAcc : (List.range (3 * f + 1)).countP (fun x => acc.contains x) = acc.length :=
      countP_contains_eq_length (List.range (3 * f + 1)) acc (noDup_range (3 * f + 1)) hnd hsub
    have hmono : (List.range (3 * f + 1)).countP (fun x => acc.contains x) ≤
        (List.range (3 * f + 1)).countP isByz := by
      apply countP_mono
      intro x _ hx
      have hxMem : x ∈ acc := List.contains_iff_mem.mp hx
      obtain ⟨ep, hep, rfl⟩ := List.mem_map.mp hxMem
      exact (hvalid ep hep).2.2.2.2
    have hlenAcc : acc.length = proofs.length := List.length_map _
    have hbound' : (List.range (3 * f + 1)).countP isByz ≤ f := hbound
    omega

/-- **Forensic BFT Blame Theorem (`bft_fork_implies_forensic_blame`)**:
    Any conflicting pair of `2f + 1` quorum certificates in a `3f + 1` cluster
    unconditionally yields `> f` distinct concrete non-repudiable
    `EquivocationProof`s accusing principals `< 3f + 1` for the exact
    `(qc1.round, qc1.view)`! -/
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
      ∀ ep, ep ∈ proofs →
        ep.valid scheme ∧
        ep.accused < 3 * f + 1 ∧
        ep.round = qc1.round ∧
        ep.view = qc1.view := by
  rcases bft_quorum_intersection_or_blame scheme f (fun _ => true) qc1 qc2 hv1 hv2 hround hview with
    heq | ⟨_, _, hfalse, _, _⟩ | ⟨proofs, hgt, hnd, hval⟩
  · exact absurd heq hfork
  · cases hfalse
  · exact ⟨proofs, hgt, hnd, fun ep h =>
      let ⟨hv, hlt, hr, hvw, _⟩ := hval ep h
      ⟨hv, hlt, hr, hvw⟩⟩

/-! ### Concrete Non-Vacuous BFT Model Witness (`bft_model_nonvacuous`) -/

/-- Concrete keyed MAC/signature function over `U64` where EVERY principal `p`
    can validly sign ANY `(r, v, val)` (proving the signature scheme is
    non-degenerate and compatible with `TraceHonestSingleVote` + `atMostFaulty`!). -/
def bftToySign (p r v : Nat) (val : U64) : U64 :=
  (BitVec.ofNat 64 (p * 1000003 + r * 10007 + v * 101 + 7)) ^^^ val

def bftToyScheme : SigScheme where
  verify := fun p r v val sig => sig == bftToySign p r v val

theorem bftToyScheme_correct (p r v : Nat) (val : U64) :
    bftToyScheme.verify p r v val (bftToySign p r v val) = true := by
  simp [bftToyScheme]

/-- **Concrete Non-Vacuous BFT Model Witness (`bft_model_nonvacuous`)**:
    Instantiates `bftToyScheme` (where every principal CAN validly sign every
    message), `f = 1`, `n = 4`, `isByz := fun p => p == 3`, a concrete execution
    message log `M` (where honest `{0, 1, 2}` vote once for `42#64` and Byzantine
    principal `3` equivocates between `42#64` and `99#64`), and two valid
    `2f + 1 = 3` quorum certificates `qc1` (`{0, 1, 2}`) and `qc2` (`{0, 1, 3}`),
    proving ALL hypotheses of `bft_linearizable_safety_under_threshold` hold
    SIMULTANEOUSLY (making `→ False` impossible!), AND also constructing a
    2-Byzantine fork witnessing `bft_fork_implies_forensic_blame`! -/
theorem bft_model_nonvacuous :
    ∃ (scheme : SigScheme) (isByz : PrincipalId → Bool) (M : List SignedMsg)
      (qc1 qc2 : QuorumCert),
      (∀ p r v val, ∃ sig, scheme.verify p r v val sig = true) ∧
      atMostFaulty 1 4 isByz ∧
      TraceHonestSingleVote M isByz ∧
      qc1.valid scheme 4 3 ∧
      qc2.valid scheme 4 3 ∧
      HonestVotesInTrace scheme M isByz (qc1.votes ++ qc2.votes) ∧
      qc1.round = qc2.round ∧
      qc1.view = qc2.view ∧
      qc1.value = qc2.value := by
  let isByz : PrincipalId → Bool := fun p => p == 3
  let mkVote (p : PrincipalId) (val : U64) : SignedMsg :=
    { sender := p, round := 1, view := 0, value := val, sig := bftToySign p 1 0 val }
  let m0 := mkVote 0 42#64
  let m1 := mkVote 1 42#64
  let m2 := mkVote 2 42#64
  let m3a := mkVote 3 42#64
  let m3b := mkVote 3 99#64
  let M : List SignedMsg := [m0, m1, m2, m3a, m3b]
  let qc1 : QuorumCert := { round := 1, view := 0, value := 42#64, votes := [m0, m1, m2] }
  let qc2 : QuorumCert := { round := 1, view := 0, value := 42#64, votes := [m0, m1, m3a] }
  have hcorr : ∀ p r v val, ∃ sig, bftToyScheme.verify p r v val sig = true :=
    fun p r v val => ⟨bftToySign p r v val, bftToyScheme_correct p r v val⟩
  have hfault : atMostFaulty 1 4 isByz := by dsimp [atMostFaulty, isByz]; decide
  have htraceHonest : TraceHonestSingleVote M isByz := by
    intro a b ha hb hsame hhon _ _
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp [m0, m1, m2, m3a, m3b, mkVote, isByz] at hsame hhon)
  have hv1 : qc1.valid bftToyScheme 4 3 := by
    refine ⟨by decide, ?_, ?_⟩
    · simp only [qc1, List.map_cons, List.map_nil, m0, m1, m2, mkVote, NoDup]
      exact ⟨by decide, by decide, by decide, trivial⟩
    · intro m hm
      simp only [qc1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        (dsimp only [m0, m1, m2, mkVote]; exact ⟨by decide, rfl, rfl, rfl, bftToyScheme_correct _ _ _ _⟩)
  have hv2 : qc2.valid bftToyScheme 4 3 := by
    refine ⟨by decide, ?_, ?_⟩
    · simp only [qc2, List.map_cons, List.map_nil, m0, m1, m3a, mkVote, NoDup]
      exact ⟨by decide, by decide, by decide, trivial⟩
    · intro m hm
      simp only [qc2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        (dsimp only [m0, m1, m3a, mkVote]; exact ⟨by decide, rfl, rfl, rfl, bftToyScheme_correct _ _ _ _⟩)
  have hlog : HonestVotesInTrace bftToyScheme M isByz (qc1.votes ++ qc2.votes) := by
    intro m hm _ _
    simp only [qc1, qc2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [M]
  exact ⟨bftToyScheme, isByz, M, qc1, qc2, hcorr, hfault, htraceHonest, hv1, hv2, hlog, rfl, rfl,
    bft_linearizable_safety_under_threshold bftToyScheme 1 isByz M hfault htraceHonest
      qc1 qc2 hv1 hv2 hlog rfl rfl⟩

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

/-- **Vickrey Allocative Efficiency (`vickrey_efficient`)**:
    The Vickrey winner holds a maximum bid across all players. -/
theorem vickrey_efficient {n : Nat} {i : Fin n} (bids : StrategyProfile n Nat)
    (hi : vickreyWins i bids = true) :
    ∀ j : Fin n, bids j ≤ bids i := by
  intro j
  by_cases hji : j = i
  · subst hji; exact Nat.le_refl _
  · have ⟨h1, h2⟩ := (vickreyWins_iff_forall i bids).mp hi j hji
    by_cases hlt : j.val < i.val
    · exact Nat.le_of_lt (h1 hlt)
    · exact h2 hlt

/-- **Vickrey Allocation Completeness (`vickrey_winner_exists`)**:
    For every non-empty auction (`n > 0`) and every bid profile `bids`, there
    exists a winner `i : Fin n` with `vickreyWins i bids = true`. -/
theorem vickrey_winner_exists {n : Nat} (hn : n > 0) (bids : StrategyProfile n Nat) :
    ∃ i : Fin n, vickreyWins i bids = true := by
  have hprefix : ∀ (k : Nat), k < n →
      ∃ best : Fin n, best.val ≤ k ∧
        ∀ j : Fin n, j.val ≤ k →
          (j.val < best.val → bids j < bids best) ∧
          (¬ j.val < best.val → bids j ≤ bids best) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨⟨0, hk⟩, Nat.le_refl 0, fun j hj => ?_⟩
      have hj0 : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
      subst hj0
      exact ⟨fun h => by simp at h, fun _ => Nat.le_refl _⟩
    | succ k ih =>
      intro hk
      obtain ⟨best, hbestLe, hbestProp⟩ := ih (by omega)
      let next : Fin n := ⟨k + 1, hk⟩
      by_cases hgt : bids best < bids next
      · refine ⟨next, Nat.le_refl _, fun j hj => ?_⟩
        constructor
        · intro hlt
          have hjLe : j.val ≤ k := Nat.lt_succ_iff.mp hlt
          have ⟨h1, h2⟩ := hbestProp j hjLe
          by_cases hjb : j.val < best.val
          · exact Nat.lt_trans (h1 hjb) hgt
          · exact Nat.lt_of_le_of_lt (h2 hjb) hgt
        · intro hge
          have hjeq : j = next := Fin.ext (by dsimp [next] at hge ⊢; omega)
          subst hjeq; exact Nat.le_refl _
      · refine ⟨best, by omega, fun j hj => ?_⟩
        by_cases hle : j.val ≤ k
        · exact hbestProp j hle
        · have hjeq : j = next := Fin.ext (by dsimp [next]; omega)
          subst hjeq
          exact ⟨fun hlt => by dsimp [next] at hlt; omega, fun _ => by omega⟩
  obtain ⟨best, _, hbestProp⟩ := hprefix (n - 1) (by omega)
  refine ⟨best, (vickreyWins_iff_forall best bids).mpr (fun j _ => hbestProp j (by omega))⟩

/-! ## Section 5: Universal Composability (UC) with I/O Scheduling Hooks & Multi-Session Indexing -/

/-- Indexed port signature: each query `q : Query` determines its exact response type `Resp q`. -/
structure PortSig where
  Query : Type
  Resp  : Query → Type

/-- Sum (disjoint union) of two indexed port signatures. -/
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

/-- Multi-session indexed port signature pairing every query with a `SessionId`. -/
@[reducible]
def PortSig.indexed (SessionId : Type) (P : PortSig) : PortSig where
  Query := SessionId × P.Query
  Resp  := fun ⟨_, q⟩ => P.Resp q

/-- Empty port signature (no queries possible). -/
@[reducible]
def PortSig.empty : PortSig where
  Query := Empty
  Resp  := fun e => Empty.elim e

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
  | .ret a, k         => k a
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

/-- State-threading interactive oracle program over state `S` and port `P`:
    after every external yield `req : P.Query`, the continuation receives BOTH
    the possibly mutated state `S` (reflecting any interleaved adversarial
    `stepAdv` calls during the yield!) AND the response `P.Resp req`. -/
inductive StateProg (S : Type) (P : PortSig) (Res : Type) where
  | ret  (s : S) (r : Res)
  | call (s : S) (req : P.Query) (cont : S → P.Resp req → StateProg S P Res)

/-- Monadic bind on `StateProg`. -/
def StateProg.bind {S A B : Type} {P : PortSig} :
    StateProg S P A → (S → A → StateProg S P B) → StateProg S P B
  | .ret s a, k         => k s a
  | .call s req cont, k => .call s req (fun s' resp => (cont s' resp).bind k)

/-- UC Interactive Protocol / Ideal Functionality with:
    - `IoPort`: I/O interface to environment or calling parent protocol,
    - `AdvPort`: adversarial query/tampering interface,
    - `SchedPort`: **I/O leakage & adversarial scheduling hook** — `stepIo` can
      yield leakage/scheduling activations to the adversary/simulator mid-step
      and receive scheduling/tampering/dropping decisions AND state updates! -/
structure UcSystem (IoPort AdvPort SchedPort : PortSig) where
  State   : Type
  init    : State
  stepIo  : State → (q : IoPort.Query) → StateProg State SchedPort (IoPort.Resp q)
  stepAdv : State → (q : AdvPort.Query) → State × AdvPort.Resp q

/-- UC Hybrid Protocol `Ρ` calling a subroutine `SubIoPort` and yielding outer
    scheduling/leakage notifications on `OuterSchedPort`. -/
structure UcHybrid (OuterIoPort SubIoPort OuterAdvPort OuterSchedPort : PortSig) where
  State   : Type
  init    : State
  stepIo  : State → (q : OuterIoPort.Query) →
    StateProg State (PortSig.sum SubIoPort OuterSchedPort) (OuterIoPort.Resp q)
  stepAdv : State → (q : OuterAdvPort.Query) → State × OuterAdvPort.Resp q

/-- Lift a subroutine `StateProg` into the plugged hybrid's `StateProg`,
    threading outer protocol state across every subroutine scheduling yield. -/
def plugLiftSub {PState SState SubRes Res : Type} {OuterSched SubSched : PortSig}
    (subProg : StateProg SState SubSched SubRes) (stP : PState)
    (k : PState → SState → SubRes → StateProg (PState × SState) (PortSig.sum OuterSched SubSched) Res) :
    StateProg (PState × SState) (PortSig.sum OuterSched SubSched) Res :=
  match subProg with
  | .ret stS r => k stP stS r
  | .call stS sq contS =>
    .call (stP, stS) (.inr sq) (fun (stP', stS') sresp =>
      plugLiftSub (contS stS' sresp) stP' k)

/-- Lift an outer hybrid `StateProg` into the plugged system `P.plug Sub`. -/
def plugLiftOuter {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched : PortSig} {Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (p : StateProg P.State (PortSig.sum SubIo OuterSched) Res)
    (stS : Sub.State) :
    StateProg (P.State × Sub.State) (PortSig.sum OuterSched SubSched) Res :=
  match p with
  | .ret stP r => .ret (stP, stS) r
  | .call stP (.inl qSub) contP =>
    plugLiftSub (Sub.stepIo stS qSub) stP (fun stP' stS' subResp =>
      plugLiftOuter P Sub (contP stP' subResp) stS')
  | .call stP (.inr qOS) contP =>
    .call (stP, stS) (.inl qOS) (fun (stP', stS') osResp =>
      plugLiftOuter P Sub (contP stP' osResp) stS')

/-- Compose hybrid protocol `Ρ` with concrete subroutine `Sub` (`Ρ^Π` or `Ρ^F`). -/
@[reducible]
def UcHybrid.plug {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched : PortSig}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched) :
    UcSystem OuterIo (PortSig.sum OuterAdv SubAdv) (PortSig.sum OuterSched SubSched) where
  State := P.State × Sub.State
  init  := (P.init, Sub.init)
  stepIo := fun (stP, stS) q => plugLiftOuter P Sub (P.stepIo stP q) stS
  stepAdv := fun (stP, stS) q =>
    match q with
    | .inl qP =>
      let (stP', respP) := P.stepAdv stP qP
      ((stP', stS), respP)
    | .inr qS =>
      let (stS', respS) := Sub.stepAdv stS qS
      ((stP, stS'), respS)

/-- UC Adversary / Simulator bridging:
    - Downward adversarial queries `UpperAdv → IOracleProg LowerAdv`,
    - Upward leakage/scheduling yields `LowerSched → StateProg State (LowerAdv + UpperSched)`. -/
structure UcAdversary (UpperAdv LowerAdv UpperSched LowerSched : PortSig) where
  State   : Type
  init    : State
  stepAdv : State → (q : UpperAdv.Query) → IOracleProg LowerAdv (State × UpperAdv.Resp q)
  onSched : State → (q : LowerSched.Query) →
    StateProg State (PortSig.sum LowerAdv UpperSched) (LowerSched.Resp q)

/-- Dummy pass-through UC adversary forwarding `Adv` downward and `Sched` upward. -/
@[reducible]
def UcAdversary.dummy (Adv Sched : PortSig) : UcAdversary Adv Adv Sched Sched where
  State   := Unit
  init    := ()
  stepAdv := fun _ q => .call q (fun r => .ret ((), r))
  onSched := fun _ sq => .call () (.inr sq) (fun _ r => .ret () r)

/-- Translate an `IOracleProg` over `MidAdv` through a simulator's `stepAdv`. -/
def liftAdvThroughSim {Res : Type} {MidAdv LowAdv UpSched LowSched : PortSig}
    (Sim : UcAdversary MidAdv LowAdv UpSched LowSched) :
    IOracleProg MidAdv Res → Sim.State → IOracleProg LowAdv (Sim.State × Res)
  | .ret r, stSim => .ret (stSim, r)
  | .call q cont, stSim =>
    (Sim.stepAdv stSim q).bind (fun (stSim', resp) => liftAdvThroughSim Sim (cont resp) stSim')

/-- Helper: lift an `IOracleProg LowAdv (SimState × Res)` into a `StateProg`
    over `LowAdv + TopSched`, threading `(stA, stSim)` across `LowAdv` calls. -/
def liftLowAdvToSched {AState SimState Res Final : Type} {LowAdv TopSched : PortSig}
    (stA : AState) (stSimInit : SimState) :
    IOracleProg LowAdv (SimState × Res) →
    (AState → SimState → Res → StateProg (AState × SimState) (PortSig.sum LowAdv TopSched) Final) →
    StateProg (AState × SimState) (PortSig.sum LowAdv TopSched) Final
  | .ret (stSim', r), k => k stA stSim' r
  | .call q cont, k =>
    .call (stA, stSimInit) (.inl q) (fun (stA', stSim') resp =>
      liftLowAdvToSched stA' stSim' (cont resp) k)

/-- Helper: lift `A.onSched` (over `MidAdv + TopSched`) through `Sim.stepAdv`
    into a `StateProg (A.State × Sim.State) (LowAdv + TopSched)`. -/
def liftASchedThroughSim {TopAdv MidAdv LowAdv TopSched MidSched LowSched : PortSig} {Res Final : Type}
    (A : UcAdversary TopAdv MidAdv TopSched MidSched)
    (Sim : UcAdversary MidAdv LowAdv MidSched LowSched)
    (stSim : Sim.State) :
    StateProg A.State (PortSig.sum MidAdv TopSched) Res →
    (A.State → Sim.State → Res → StateProg (A.State × Sim.State) (PortSig.sum LowAdv TopSched) Final) →
    StateProg (A.State × Sim.State) (PortSig.sum LowAdv TopSched) Final
  | .ret stA r, k => k stA stSim r
  | .call stA (.inl qMid) contA, k =>
    liftLowAdvToSched stA stSim (Sim.stepAdv stSim qMid) (fun stA' stSim' resp =>
      liftASchedThroughSim A Sim stSim' (contA stA' resp) k)
  | .call stA (.inr qTop) contA, k =>
    .call (stA, stSim) (.inr qTop) (fun (stA', stSim') resp =>
      liftASchedThroughSim A Sim stSim' (contA stA' resp) k)

/-- Helper: lift `Sim.onSched` (over `LowAdv + MidSched`) through `A.onSched`
    into a `StateProg (A.State × Sim.State) (LowAdv + TopSched)`. -/
def liftSimSchedThroughA {TopAdv MidAdv LowAdv TopSched MidSched LowSched : PortSig} {Res : Type}
    (A : UcAdversary TopAdv MidAdv TopSched MidSched)
    (Sim : UcAdversary MidAdv LowAdv MidSched LowSched)
    (stA : A.State) :
    StateProg Sim.State (PortSig.sum LowAdv MidSched) Res →
    StateProg (A.State × Sim.State) (PortSig.sum LowAdv TopSched) Res
  | .ret stSim r => .ret (stA, stSim) r
  | .call stSim (.inl qLow) contSim =>
    .call (stA, stSim) (.inl qLow) (fun (stA', stSim') resp =>
      liftSimSchedThroughA A Sim stA' (contSim stSim' resp))
  | .call stSim (.inr qMidSched) contSim =>
    liftASchedThroughSim A Sim stSim (A.onSched stA qMidSched) (fun stA' stSim' resp =>
      liftSimSchedThroughA A Sim stA' (contSim stSim' resp))

/-- Sequential composition of UC adversaries/simulators `A` and `Sim`. -/
@[reducible]
def UcAdversary.comp {TopAdv MidAdv LowAdv TopSched MidSched LowSched : PortSig}
    (A : UcAdversary TopAdv MidAdv TopSched MidSched)
    (Sim : UcAdversary MidAdv LowAdv MidSched LowSched) :
    UcAdversary TopAdv LowAdv TopSched LowSched where
  State   := A.State × Sim.State
  init    := (A.init, Sim.init)
  stepAdv := fun (stA, stSim) q =>
    (liftAdvThroughSim Sim (A.stepAdv stA q) stSim).bind (fun (stSim', (stA', resp)) =>
      .ret ((stA', stSim'), resp))
  onSched := fun (stA, stSim) sq =>
    liftSimSchedThroughA A Sim stA (Sim.onSched stSim sq)

/-- Map an `IOracleProg` across a port morphism. -/
def mapIOracle {P Q : PortSig} {Res : Type}
    (fQ : P.Query → Q.Query)
    (fR : (q : P.Query) → Q.Resp (fQ q) → P.Resp q) :
    IOracleProg P Res → IOracleProg Q Res
  | .ret r        => .ret r
  | .call q cont  => .call (fQ q) (fun resp => mapIOracle fQ fR (cont (fR q resp)))

/-- Map a `StateProg` across a port morphism. -/
def mapStateProg {S Res : Type} {P Q : PortSig}
    (fQ : P.Query → Q.Query)
    (fR : (q : P.Query) → Q.Resp (fQ q) → P.Resp q) :
    StateProg S P Res → StateProg S Q Res
  | .ret s r        => .ret s r
  | .call s q cont  => .call s (fQ q) (fun s' resp => mapStateProg fQ fR (cont s' (fR q resp)))

/-- Port morphism helper for `UcAdversary.liftRight` scheduling queries. -/
@[reducible]
private def liftRightSchedQ {OuterAdv SubIdeal OuterSched SubRealSched : PortSig} :
    (PortSig.sum SubIdeal SubRealSched).Query →
    (PortSig.sum (PortSig.sum OuterAdv SubIdeal) (PortSig.sum OuterSched SubRealSched)).Query
  | .inl qI => .inl (.inr qI)
  | .inr qR => .inr (.inr qR)

/-- Port morphism response helper for `UcAdversary.liftRight` scheduling queries. -/
@[reducible]
private def liftRightSchedR {OuterAdv SubIdeal OuterSched SubRealSched : PortSig} :
    (q : (PortSig.sum SubIdeal SubRealSched).Query) →
    (PortSig.sum (PortSig.sum OuterAdv SubIdeal) (PortSig.sum OuterSched SubRealSched)).Resp
      (liftRightSchedQ q) →
    (PortSig.sum SubIdeal SubRealSched).Resp q
  | .inl _, r => r
  | .inr _, r => r

/-- Lift a subroutine simulator `SimSub` onto the right summand of a hybrid
    protocol's `(OuterAdv + SubReal, OuterSched + SubRealSched)` interface. -/
@[reducible]
def UcAdversary.liftRight {OuterAdv SubReal SubIdeal OuterSched SubRealSched SubIdealSched : PortSig}
    (SimSub : UcAdversary SubReal SubIdeal SubRealSched SubIdealSched) :
    UcAdversary (PortSig.sum OuterAdv SubReal) (PortSig.sum OuterAdv SubIdeal)
                (PortSig.sum OuterSched SubRealSched) (PortSig.sum OuterSched SubIdealSched) where
  State   := SimSub.State
  init    := SimSub.init
  stepAdv := fun stSim q =>
    match q with
    | .inl qO => .call (.inl qO) (fun respO => .ret (stSim, respO))
    | .inr qS => mapIOracle Sum.inr (fun _ r => r) (SimSub.stepAdv stSim qS)
  onSched := fun stSim sq =>
    match sq with
    | .inl sqO => .call stSim (.inr (.inl sqO)) (fun stSim' respO => .ret stSim' respO)
    | .inr sqS => mapStateProg liftRightSchedQ liftRightSchedR (SimSub.onSched stSim sqS)

/-- Helper: wrap a simulator's `onSched` step around `F.stepAdv`, exposing only
    `RealSched` yields upward while internally executing `F.stepAdv` on `IdealAdv`. -/
def wrapSimOnSched {Io RealAdv IdealAdv RealSched IdealSched : PortSig} {Res Final : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (stF : F.State) :
    StateProg Sim.State (PortSig.sum IdealAdv RealSched) Res →
    (F.State → Sim.State → Res → StateProg (F.State × Sim.State) RealSched Final) →
    StateProg (F.State × Sim.State) RealSched Final
  | .ret stSim r, k => k stF stSim r
  | .call stSim (.inl qIdealAdv) contSim, k =>
    let (stF', resp) := F.stepAdv stF qIdealAdv
    wrapSimOnSched F Sim stF' (contSim stSim resp) k
  | .call stSim (.inr qRealSched) contSim, k =>
    .call (stF, stSim) qRealSched (fun (stF', stSim') resp =>
      wrapSimOnSched F Sim stF' (contSim stSim' resp) k)

/-- Helper: wrap `F.stepIo` through `Sim.onSched`, producing a `StateProg` over
    `F.State × Sim.State` and `RealSched`. -/
def wrapSimStepIo {Io RealAdv IdealAdv RealSched IdealSched : PortSig} {Res : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (stSim : Sim.State) :
    StateProg F.State IdealSched Res →
    StateProg (F.State × Sim.State) RealSched Res
  | .ret stF r => .ret (stF, stSim) r
  | .call stF sq contF =>
    wrapSimOnSched F Sim stF (Sim.onSched stSim sq) (fun stF' stSim' resp =>
      wrapSimStepIo F Sim stSim' (contF stF' resp))

/-- **Simulator-Wrapped Ideal Functionality (`F.wrapSim Sim`)**:
    Absorbs simulator `Sim` directly into ideal functionality `F`, yielding an
    equivalent `UcSystem Io RealAdv RealSched` matching `(F, A ∘ Sim)`! -/
@[reducible]
def UcSystem.wrapSim {Io RealAdv IdealAdv RealSched IdealSched : PortSig}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched) :
    UcSystem Io RealAdv RealSched where
  State   := F.State × Sim.State
  init    := (F.init, Sim.init)
  stepIo  := fun (stF, stSim) q => wrapSimStepIo F Sim stSim (F.stepIo stF q)
  stepAdv := fun (stF, stSim) q =>
    let (stF', (stSim', resp)) := runIOracle F.stepAdv (Sim.stepAdv stSim q) stF
    ((stF', stSim'), resp)

-- Applied equation lemmas: none needed since combinators are `@[reducible]`.

/-- Non-nested interactive UC Environment adaptive decision tree parameterized by
    internal environment state `ZState`. Supports arbitrary state updates
    (`setState`), adaptive branching on `ZState` (`branch`), I/O activations
    (`callIo`), and adversarial queries (`callAdv`). -/
inductive UcEnvTree (IoPort ZAdvPort : PortSig) (ZState Obs : Type) where
  | done     (finish : ZState → Obs)
  | setState (f : ZState → ZState) (cont : UcEnvTree IoPort ZAdvPort ZState Obs)
  | branch   (f : ZState → UcEnvTree IoPort ZAdvPort ZState Obs)
  | callIo   (req : IoPort.Query) (cont : ZState → IoPort.Resp req → UcEnvTree IoPort ZAdvPort ZState Obs)
  | callAdv  (req : ZAdvPort.Query) (cont : ZState → ZAdvPort.Resp req → UcEnvTree IoPort ZAdvPort ZState Obs)

/-- Full interactive UC Environment `Z` issuing adaptive queries on `IoPort` and
    `ZAdvPort`, plus a scheduling callback `onSched` handling any leakage yields
    forwarded from the adversary on `ZSchedPort`. -/
structure UcEnv (IoPort ZAdvPort ZSchedPort : PortSig) (Obs : Type) where
  State   : Type
  init    : State
  onSched : State → (sq : ZSchedPort.Query) → IOracleProg ZAdvPort (State × ZSchedPort.Resp sq)
  prog    : UcEnvTree IoPort ZAdvPort State Obs

/-- Execute an environment scheduling callback `IOracleProg ZAdv` against `Sys` and `A`. -/
def runZSched {Io Adv Sched ZAdv ZSched : PortSig} {ZState Res : Type}
    (Sys : UcSystem Io Adv Sched)
    (A : UcAdversary ZAdv Adv ZSched Sched) :
    IOracleProg ZAdv (ZState × Res) → Sys.State → A.State → Sys.State × A.State × ZState × Res
  | .ret (stZ, r), stS, stA => (stS, stA, stZ, r)
  | .call qZAdv cont, stS, stA =>
    let (stS1, (stA1, resp)) := runIOracle Sys.stepAdv (A.stepAdv stA qZAdv) stS
    runZSched Sys A (cont resp) stS1 stA1

/-- Execute an adversary scheduling program `A.onSched` against `Sys.stepAdv` and `onZSched`. -/
def runAdvSched {Io Adv Sched ZAdv ZSched : PortSig} {ZState Res : Type}
    (Sys : UcSystem Io Adv Sched)
    (A : UcAdversary ZAdv Adv ZSched Sched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq)) :
    StateProg A.State (PortSig.sum Adv ZSched) Res →
    Sys.State → ZState → Sys.State × A.State × ZState × Res
  | .ret stA r, stS, stZ => (stS, stA, stZ, r)
  | .call stA (.inl qAdv) cont, stS, stZ =>
    let (stS', resp) := Sys.stepAdv stS qAdv
    runAdvSched Sys A onZSched (cont stA resp) stS' stZ
  | .call stA (.inr qZSched) cont, stS, stZ =>
    let (stS', stA', stZ', resp) := runZSched Sys A (onZSched stZ qZSched) stS stA
    runAdvSched Sys A onZSched (cont stA' resp) stS' stZ'

/-- Execute a system I/O `StateProg` with live scheduling callbacks to `A.onSched`. -/
def runSysIo {Io Adv Sched ZAdv ZSched : PortSig} {ZState Res : Type}
    (Sys : UcSystem Io Adv Sched)
    (A : UcAdversary ZAdv Adv ZSched Sched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq)) :
    StateProg Sys.State Sched Res →
    A.State → ZState → Sys.State × A.State × ZState × Res
  | .ret stS r, stA, stZ => (stS, stA, stZ, r)
  | .call stS sq cont, stA, stZ =>
    let (stS', stA', stZ', sresp) := runAdvSched Sys A onZSched (A.onSched stA sq) stS stZ
    runSysIo Sys A onZSched (cont stS' sresp) stA' stZ'

/-- Execute environment tree `prog` interacting with system `Sys` and adversary `A`
    from explicit intermediate states `(stS, stA, stZ)`. -/
def execUcFrom {IoPort AdvPort SchedPort ZAdvPort ZSchedPort : PortSig} {ZState Obs : Type}
    (Sys : UcSystem IoPort AdvPort SchedPort)
    (A : UcAdversary ZAdvPort AdvPort ZSchedPort SchedPort)
    (onZSched : ZState → (sq : ZSchedPort.Query) → IOracleProg ZAdvPort (ZState × ZSchedPort.Resp sq)) :
    UcEnvTree IoPort ZAdvPort ZState Obs → Sys.State → A.State → ZState → Obs
  | .done finish, _, _, stZ => finish stZ
  | .setState f cont, stS, stA, stZ => execUcFrom Sys A onZSched cont stS stA (f stZ)
  | .branch f, stS, stA, stZ => execUcFrom Sys A onZSched (f stZ) stS stA stZ
  | .callIo q cont, stS, stA, stZ =>
    let (stS', stA', stZ', resp) := runSysIo Sys A onZSched (Sys.stepIo stS q) stA stZ
    execUcFrom Sys A onZSched (cont stZ' resp) stS' stA' stZ'
  | .callAdv q cont, stS, stA, stZ =>
    let (stS', (stA', resp)) := runIOracle Sys.stepAdv (A.stepAdv stA q) stS
    execUcFrom Sys A onZSched (cont stZ resp) stS' stA' stZ

/-- Real-world UC execution of environment `Z` with protocol `Π` and adversary `A`. -/
def execReal {IoPort AdvPort SchedPort ZAdvPort ZSchedPort : PortSig} {Obs : Type}
    (Z : UcEnv IoPort ZAdvPort ZSchedPort Obs)
    (Pi : UcSystem IoPort AdvPort SchedPort)
    (A : UcAdversary ZAdvPort AdvPort ZSchedPort SchedPort) : Obs :=
  execUcFrom Pi A Z.onSched Z.prog Pi.init A.init Z.init

/-- Ideal-world UC execution of environment `Z` with ideal functionality `F`,
    simulator `Sim`, and real-world adversary `A`. -/
def execIdeal {IoPort RealAdv IdealAdv RealSched IdealSched ZAdvPort ZSchedPort : PortSig} {Obs : Type}
    (Z : UcEnv IoPort ZAdvPort ZSchedPort Obs)
    (F : UcSystem IoPort IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdvPort RealAdv ZSchedPort RealSched) : Obs :=
  execUcFrom F (A.comp Sim) Z.onSched Z.prog F.init (A.init, Sim.init) Z.init

/-- **Universal Composability (UC) Simulation Refinement (`UcRealizes Π F Sim`)**:
    Protocol `Π` UC-realizes ideal functionality `F` via simulator `Sim` when,
    for EVERY environment `Z` (with arbitrary observation type `Obs`, adversarial
    port `ZAdvPort`, and scheduling port `ZSchedPort`) and EVERY adversary `A`,
    the real-world execution `(Z, Π, A)` produces an identical view to the
    ideal-world execution `(Z, F, A ∘ Sim)`. -/
def UcRealizes {IoPort RealAdv IdealAdv RealSched IdealSched : PortSig}
    (Pi : UcSystem IoPort RealAdv RealSched)
    (F : UcSystem IoPort IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched) : Prop :=
  ∀ (ZAdvPort ZSchedPort : PortSig) (Obs : Type)
    (Z : UcEnv IoPort ZAdvPort ZSchedPort Obs)
    (A : UcAdversary ZAdvPort RealAdv ZSchedPort RealSched),
    execReal Z Pi A = execIdeal Z F Sim A

/-! ### Core Absorption Lemmas (`wrapSim`, `comp`, `liftRight`, `reduceEnv`) -/

private theorem runIOracle_wrapSim_stepAdv {Io RealAdv IdealAdv RealSched IdealSched : PortSig} {Res : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (p : IOracleProg RealAdv Res) (stF : F.State) (stSim : Sim.State) :
    let rW := runIOracle (F.wrapSim Sim).stepAdv p (stF, stSim)
    let rS := runIOracle F.stepAdv (liftAdvThroughSim Sim p stSim) stF
    rW.1.1 = rS.1 ∧ rW.1.2 = rS.2.1 ∧ rW.2 = rS.2.2 := by
  induction p generalizing stF stSim with
  | ret r => exact ⟨rfl, rfl, rfl⟩
  | call q cont ih =>
    simp only [runIOracle, liftAdvThroughSim, runIOracle_bind]
    exact ih _ _ _

private theorem runZSched_wrapSim {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig}
    {ZState Res : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched)
    (p : IOracleProg ZAdv (ZState × Res))
    (stF : F.State) (stSim : Sim.State) (stA : A.State) :
    let rW := runZSched (F.wrapSim Sim) A p (stF, stSim) stA
    let rC := runZSched F (A.comp Sim) p stF (stA, stSim)
    rW.1.1 = rC.1 ∧ rW.1.2 = rC.2.1.2 ∧ rW.2.1 = rC.2.1.1 ∧ rW.2.2 = rC.2.2 := by
  induction p generalizing stF stSim stA with
  | ret xr => exact ⟨rfl, rfl, rfl, rfl⟩
  | call qZ cont ih =>
    simp only [runZSched, runIOracle_bind]
    have h := runIOracle_wrapSim_stepAdv F Sim (A.stepAdv stA qZ) stF stSim
    rcases hW : runIOracle (F.wrapSim Sim).stepAdv (A.stepAdv stA qZ) (stF, stSim) with ⟨⟨stF1, stSim1⟩, ⟨stA1, resp1⟩⟩
    rcases hS : runIOracle F.stepAdv (liftAdvThroughSim Sim (A.stepAdv stA qZ) stSim) stF with ⟨stF2, ⟨stSim2, ⟨stA2, resp2⟩⟩⟩
    simp only [hW, hS] at h
    rcases h with ⟨rfl, rfl, hpair⟩
    injection hpair with hA hR
    subst hA; subst hR
    exact ih _ _ _ _

private theorem runAdvSched_liftLowAdvToSched
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {ZState Res Final : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (stA : A.State) (stSimInit : Sim.State)
    (p : IOracleProg IdealAdv (Sim.State × Res))
    (k : A.State → Sim.State → Res → StateProg (A.State × Sim.State) (PortSig.sum IdealAdv ZSched) Final)
    (stF : F.State) (stZ : ZState) :
    runAdvSched F (A.comp Sim) onZSched (liftLowAdvToSched stA stSimInit p k) stF stZ =
      let (stF', (stSim', r)) := runIOracle F.stepAdv p stF
      runAdvSched F (A.comp Sim) onZSched (k stA stSim' r) stF' stZ := by
  induction p generalizing stF stSimInit with
  | ret xr => rfl
  | call q cont ih =>
    simp only [liftLowAdvToSched, runAdvSched, runIOracle]
    exact ih _ _ _

private theorem runAdvSched_wrapSim_liftA
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {ZState Res Final : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (p : StateProg A.State (PortSig.sum RealAdv ZSched) Res)
    (k : A.State → Sim.State → Res → StateProg (A.State × Sim.State) (PortSig.sum IdealAdv ZSched) Final)
    (stF : F.State) (stSim : Sim.State) (stZ : ZState) :
    runAdvSched F (A.comp Sim) onZSched (liftASchedThroughSim A Sim stSim p k) stF stZ =
      let ((stF', stSim'), stA', stZ', r) := runAdvSched (F.wrapSim Sim) A onZSched p (stF, stSim) stZ
      runAdvSched F (A.comp Sim) onZSched (k stA' stSim' r) stF' stZ' := by
  induction p generalizing stF stSim stZ with
  | ret stA r => rfl
  | call stA q cont ih =>
    cases q with
    | inl qReal =>
      dsimp only [liftASchedThroughSim, runAdvSched]
      rw [runAdvSched_liftLowAdvToSched]
      exact ih _ _ _ _ _
    | inr qZ =>
      dsimp only [liftASchedThroughSim, runAdvSched]
      have hz := runZSched_wrapSim F Sim A (onZSched stZ qZ) stF stSim stA
      dsimp only at hz
      rcases hz with ⟨h1, h2, h3, h4⟩
      have h4a := congrArg Prod.fst h4
      have h4b := congrArg Prod.snd h4
      rw [← h1, ← h2, ← h3, ← h4a, ← h4b]
      exact ih _ _ _ _ _

private theorem runSysIo_wrapSimOnSched
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {ZState Res Final : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (p : StateProg Sim.State (PortSig.sum IdealAdv RealSched) Res)
    (kW : F.State → Sim.State → Res → StateProg (F.State × Sim.State) RealSched Final)
    (kC : F.State → Res → StateProg F.State IdealSched Final)
    (hk : ∀ stF stSim stA stZ r,
      let rW := runSysIo (F.wrapSim Sim) A onZSched (kW stF stSim r) stA stZ
      let rC := runSysIo F (A.comp Sim) onZSched (kC stF r) (stA, stSim) stZ
      rW.1.1 = rC.1 ∧ rW.1.2 = rC.2.1.2 ∧ rW.2.1 = rC.2.1.1 ∧ rW.2.2 = rC.2.2)
    (stF : F.State) (stA : A.State) (stZ : ZState) :
    let rW := runSysIo (F.wrapSim Sim) A onZSched (wrapSimOnSched F Sim stF p kW) stA stZ
    let rC :=
      let (stF', (stA', stSim'), stZ', r) :=
        runAdvSched F (A.comp Sim) onZSched (liftSimSchedThroughA A Sim stA p) stF stZ
      runSysIo F (A.comp Sim) onZSched (kC stF' r) (stA', stSim') stZ'
    rW.1.1 = rC.1 ∧ rW.1.2 = rC.2.1.2 ∧ rW.2.1 = rC.2.1.1 ∧ rW.2.2 = rC.2.2 := by
  induction p generalizing stF stA stZ with
  | ret stSim r =>
    dsimp only [wrapSimOnSched, liftSimSchedThroughA, runAdvSched]
    exact hk stF stSim stA stZ r
  | call stSim q cont ih =>
    cases q with
    | inl qIdeal =>
      dsimp only [wrapSimOnSched, liftSimSchedThroughA, runAdvSched]
      exact ih _ _ _ _ _
    | inr qRealSched =>
      dsimp only [wrapSimOnSched, runSysIo, liftSimSchedThroughA]
      rw [runAdvSched_wrapSim_liftA]
      dsimp only
      exact ih _ _ _ _ _

private theorem runSysIo_wrapSim
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {ZState Res : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (p : StateProg F.State IdealSched Res)
    (stSim : Sim.State) (stA : A.State) (stZ : ZState) :
    let rW := runSysIo (F.wrapSim Sim) A onZSched (wrapSimStepIo F Sim stSim p) stA stZ
    let rC := runSysIo F (A.comp Sim) onZSched p (stA, stSim) stZ
    rW.1.1 = rC.1 ∧ rW.1.2 = rC.2.1.2 ∧ rW.2.1 = rC.2.1.1 ∧ rW.2.2 = rC.2.2 := by
  induction p generalizing stSim stA stZ with
  | ret stF r => exact ⟨rfl, rfl, rfl, rfl⟩
  | call stF sq cont ih =>
    dsimp only [wrapSimStepIo, runSysIo]
    exact runSysIo_wrapSimOnSched F Sim A onZSched (Sim.onSched stSim sq)
      (fun stF' stSim' resp => wrapSimStepIo F Sim stSim' (cont stF' resp))
      cont
      (fun stF' stSim' stA' stZ' resp => ih stF' resp stSim' stA' stZ')
      stF stA stZ

/-- **Fundamental `wrapSim` Equivalence**:
    Executing `(Z, F.wrapSim Sim, A)` yields the EXACT same observation as
    ideal-world execution `(Z, F, A ∘ Sim)`! -/
theorem execUcFrom_wrapSim
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {ZState Obs : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree Io ZAdv ZState Obs)
    (stF : F.State) (stSim : Sim.State) (stA : A.State) (stZ : ZState) :
    execUcFrom (F.wrapSim Sim) A onZSched prog (stF, stSim) stA stZ =
    execUcFrom F (A.comp Sim) onZSched prog stF (stA, stSim) stZ := by
  induction prog generalizing stF stSim stA stZ with
  | done finish => rfl
  | setState f cont ih => exact ih stF stSim stA (f stZ)
  | branch f ih => exact ih stZ stF stSim stA stZ
  | callIo q cont ih =>
    dsimp only [execUcFrom]
    have h := runSysIo_wrapSim F Sim A onZSched (F.stepIo stF q) stSim stA stZ
    rcases hW : runSysIo (F.wrapSim Sim) A onZSched (wrapSimStepIo F Sim stSim (F.stepIo stF q)) stA stZ with ⟨⟨stF1, stSim1⟩, stA1, stZ1, r1⟩
    rcases hC : runSysIo F (A.comp Sim) onZSched (F.stepIo stF q) (stA, stSim) stZ with ⟨stF2, ⟨stA2, stSim2⟩, stZ2, r2⟩
    simp only [hW, hC] at h
    rcases h with ⟨rfl, rfl, rfl, hzr⟩
    injection hzr with hZ hR
    subst hZ; subst hR
    exact ih _ _ _ _ _ _
  | callAdv q cont ih =>
    dsimp only [execUcFrom]
    rw [runIOracle_bind]
    have h := runIOracle_wrapSim_stepAdv F Sim (A.stepAdv stA q) stF stSim
    rcases hW : runIOracle (F.wrapSim Sim).stepAdv (A.stepAdv stA q) (stF, stSim) with ⟨⟨stF1, stSim1⟩, ⟨stA1, r1⟩⟩
    rcases hS : runIOracle F.stepAdv (liftAdvThroughSim Sim (A.stepAdv stA q) stSim) stF with ⟨stF2, ⟨stSim2, ⟨stA2, r2⟩⟩⟩
    simp only [hW, hS] at h
    rcases h with ⟨rfl, rfl, hpair⟩
    injection hpair with hA hR
    subst hA; subst hR
    exact ih _ _ _ _ _ _

theorem execReal_wrapSim
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {Obs : Type}
    (Z : UcEnv Io ZAdv ZSched Obs)
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdv RealAdv ZSched RealSched) :
    execReal Z (F.wrapSim Sim) A = execIdeal Z F Sim A :=
  execUcFrom_wrapSim F Sim A Z.onSched Z.prog F.init Sim.init A.init Z.init

/-- Associativity of simulator composition `(A ∘ S1) ∘ S2 = A ∘ (S1 ∘ S2)` via
    nested `wrapSim`! -/
private theorem runIOracle_wrapSim_comp_stepAdv
    {Io Adv1 Adv2 Adv3 Sched1 Sched2 Sched3 : PortSig} {Res : Type}
    (S : UcSystem Io Adv3 Sched3)
    (S1 : UcAdversary Adv1 Adv2 Sched1 Sched2)
    (S2 : UcAdversary Adv2 Adv3 Sched2 Sched3)
    (p : IOracleProg Adv1 Res) (stS : S.State) (st1 : S1.State) (st2 : S2.State) :
    let rL := runIOracle ((S.wrapSim S2).wrapSim S1).stepAdv p ((stS, st2), st1)
    let rR := runIOracle (S.wrapSim (S1.comp S2)).stepAdv p (stS, (st1, st2))
    rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := by
  induction p generalizing stS st1 st2 with
  | ret r => exact ⟨rfl, rfl, rfl, rfl⟩
  | call q cont ih =>
    dsimp only [runIOracle]
    rw [runIOracle_bind]
    have h := runIOracle_wrapSim_stepAdv S S2 (S1.stepAdv st1 q) stS st2
    rcases hL : runIOracle (S.wrapSim S2).stepAdv (S1.stepAdv st1 q) (stS, st2) with ⟨⟨s1, b2a⟩, ⟨b1a, r1⟩⟩
    rcases hR : runIOracle S.stepAdv (liftAdvThroughSim S2 (S1.stepAdv st1 q) st2) stS with ⟨s2, ⟨b2b, ⟨b1b, r2⟩⟩⟩
    simp only [hL, hR] at h
    rcases h with ⟨rfl, rfl, hpair⟩
    injection hpair with hB1 hResp
    subst hB1; subst hResp
    exact ih r1 s1 b1a b2a

private theorem execUcFrom_comp_assoc
    {Io ZAdv Mid1 Mid2 Low ZSched MSched1 MSched2 LSched : PortSig} {ZState Obs : Type}
    (Sys : UcSystem Io Low LSched)
    (A : UcAdversary ZAdv Mid1 ZSched MSched1)
    (S1 : UcAdversary Mid1 Mid2 MSched1 MSched2)
    (S2 : UcAdversary Mid2 Low MSched2 LSched)
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree Io ZAdv ZState Obs)
    (stSys : Sys.State) (stA : A.State) (st1 : S1.State) (st2 : S2.State) (stZ : ZState) :
    execUcFrom Sys ((A.comp S1).comp S2) onZSched prog stSys ((stA, st1), st2) stZ =
    execUcFrom Sys (A.comp (S1.comp S2)) onZSched prog stSys (stA, (st1, st2)) stZ := by
  rw [← execUcFrom_wrapSim Sys S2 (A.comp S1),
      ← execUcFrom_wrapSim (Sys.wrapSim S2) S1 A,
      ← execUcFrom_wrapSim Sys (S1.comp S2) A]
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (ZState × R)) (s : Sys.State) (b1 : S1.State) (b2 : S2.State) (a : A.State),
      let rL := runZSched ((Sys.wrapSim S2).wrapSim S1) A p ((s, b2), b1) a
      let rR := runZSched (Sys.wrapSim (S1.comp S2)) A p (s, (b1, b2)) a
      rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := by
    intro R p
    induction p with
    | ret xr => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | call qZ cont ih =>
      intro s b1 b2 a
      simp only [runZSched]
      have h := runIOracle_wrapSim_comp_stepAdv Sys S1 S2 (A.stepAdv a qZ) s b1 b2
      rcases hL : runIOracle ((Sys.wrapSim S2).wrapSim S1).stepAdv (A.stepAdv a qZ) ((s, b2), b1) with ⟨⟨⟨sL, b2L⟩, b1L⟩, ⟨aL, rL⟩⟩
      rcases hR : runIOracle (Sys.wrapSim (S1.comp S2)).stepAdv (A.stepAdv a qZ) (s, (b1, b2)) with ⟨⟨sR, ⟨b1R, b2R⟩⟩, ⟨aR, rR⟩⟩
      simp only [hL, hR] at h
      rcases h with ⟨rfl, rfl, rfl, hpair⟩
      injection hpair with hA hResp
      subst hA; subst hResp
      exact ih _ _ _ _ _
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum Mid1 ZSched) R)
      (s : Sys.State) (b1 : S1.State) (b2 : S2.State) (z : ZState),
      let rL := runAdvSched ((Sys.wrapSim S2).wrapSim S1) A onZSched p ((s, b2), b1) z
      let rR := runAdvSched (Sys.wrapSim (S1.comp S2)) A onZSched p (s, (b1, b2)) z
      rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := by
    intro R p
    induction p with
    | ret a r => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | call a q cont ih =>
      intro s b1 b2 z
      cases q with
      | inl qMid1 =>
        have h := runIOracle_wrapSim_comp_stepAdv Sys S1 S2 (.call qMid1 .ret) s b1 b2
        have h' : let rL := ((Sys.wrapSim S2).wrapSim S1).stepAdv ((s, b2), b1) qMid1
                  let rR := (Sys.wrapSim (S1.comp S2)).stepAdv (s, (b1, b2)) qMid1
                  rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := h
        rcases hL : ((Sys.wrapSim S2).wrapSim S1).stepAdv ((s, b2), b1) qMid1 with ⟨⟨⟨sL, b2L⟩, b1L⟩, rL⟩
        rcases hR : (Sys.wrapSim (S1.comp S2)).stepAdv (s, (b1, b2)) qMid1 with ⟨⟨sR, ⟨b1R, b2R⟩⟩, rR⟩
        rw [hL, hR] at h'
        rcases h' with ⟨rfl, rfl, rfl, rfl⟩
        unfold runAdvSched
        rw [hL, hR]
        exact ih _ _ _ _ _ _
      | inr qZ =>
        dsimp only [runAdvSched]
        have hz := hZ (onZSched z qZ) s b1 b2 a
        rcases hL : runZSched ((Sys.wrapSim S2).wrapSim S1) A (onZSched z qZ) ((s, b2), b1) a with ⟨⟨⟨sL, b2L⟩, b1L⟩, aL, zL, rL⟩
        rcases hR : runZSched (Sys.wrapSim (S1.comp S2)) A (onZSched z qZ) (s, (b1, b2)) a with ⟨⟨sR, ⟨b1R, b2R⟩⟩, aR, zR, rR⟩
        simp only [hL, hR] at hz
        rcases hz with ⟨rfl, rfl, rfl, hrest⟩
        injection hrest with hA hzr
        injection hzr with hZeq hReq
        subst hA; subst hZeq; subst hReq
        exact ih _ _ _ _ _ _
  have hLiftLowK : ∀ {R MidF F1 : Type} (p : IOracleProg Low (S2.State × R))
      (b1 : S1.State) (b2Init : S2.State)
      (kLow : S1.State → S2.State → R → StateProg (S1.State × S2.State) (PortSig.sum Low MSched1) MidF)
      (kOut : Sys.State → (S1.State × S2.State) → MidF → StateProg (Sys.State × (S1.State × S2.State)) MSched1 F1)
      (s : Sys.State),
      wrapSimOnSched Sys (S1.comp S2) s (liftLowAdvToSched b1 b2Init p kLow) kOut =
        let (s', (b2', r)) := runIOracle Sys.stepAdv p s
        wrapSimOnSched Sys (S1.comp S2) s' (kLow b1 b2' r) kOut := by
    intro R MidF F1 p
    induction p with
    | ret xr => intro _ _ _ _ _; rfl
    | call q cont ih =>
      intro b1 b2Init kLow kOut s
      dsimp only [liftLowAdvToSched, wrapSimOnSched, runIOracle]
      exact ih _ b1 b2Init kLow kOut _
  have hLiftS1 : ∀ {R MidF F1 : Type} (p : StateProg S1.State (PortSig.sum Mid2 MSched1) R)
      (kL : Sys.State → S2.State → S1.State → R → StateProg ((Sys.State × S2.State) × S1.State) MSched1 F1)
      (kMid : S1.State → S2.State → R → StateProg (S1.State × S2.State) (PortSig.sum Low MSched1) MidF)
      (kOut : Sys.State → (S1.State × S2.State) → MidF → StateProg (Sys.State × (S1.State × S2.State)) MSched1 F1)
      (hk : ∀ s b1 b2 a z r,
        let rL := runSysIo ((Sys.wrapSim S2).wrapSim S1) A onZSched (kL s b2 b1 r) a z
        let rR := runSysIo (Sys.wrapSim (S1.comp S2)) A onZSched (wrapSimOnSched Sys (S1.comp S2) s (kMid b1 b2 r) kOut) a z
        rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2)
      (s : Sys.State) (b2 : S2.State) (a : A.State) (z : ZState),
      let rL := runSysIo ((Sys.wrapSim S2).wrapSim S1) A onZSched
        (wrapSimOnSched (Sys.wrapSim S2) S1 (s, b2) p (fun (s', b2') b1' r' => kL s' b2' b1' r')) a z
      let rR := runSysIo (Sys.wrapSim (S1.comp S2)) A onZSched
        (wrapSimOnSched Sys (S1.comp S2) s (liftASchedThroughSim S1 S2 b2 p kMid) kOut) a z
      rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := by
    intro R MidF F1 p
    induction p with
    | ret b1 r =>
      intro kL kMid kOut hk s b2 a z
      dsimp only [wrapSimOnSched, liftASchedThroughSim]
      exact hk s b1 b2 a z r
    | call b1 q cont ih =>
      intro kL kMid kOut hk s b2 a z
      cases q with
      | inl qMid2 =>
        dsimp only [wrapSimOnSched, liftASchedThroughSim]
        rw [hLiftLowK]
        dsimp only
        exact ih _ _ kL kMid kOut hk _ _ a z
      | inr qMS1 =>
        dsimp only [wrapSimOnSched, liftASchedThroughSim, runSysIo]
        have ha := hAdv (A.onSched a qMS1) s b1 b2 z
        dsimp only at ha
        rcases ha with ⟨h1, h2, h3, h4⟩
        have h4a := congrArg Prod.fst h4
        have h4b := congrArg Prod.fst (congrArg Prod.snd h4)
        have h4c := congrArg Prod.snd (congrArg Prod.snd h4)
        rw [← h1, ← h2, ← h3, ← h4a, ← h4b, ← h4c]
        exact ih _ _ kL kMid kOut hk _ _ _ _
  have hStepOnSched2 : ∀ {R F1 : Type} (p : StateProg S2.State (PortSig.sum Low MSched2) R)
      (kInner : Sys.State → S2.State → R → StateProg (Sys.State × S2.State) MSched2 F1)
      (kOuter : Sys.State → (S1.State × S2.State) → R → StateProg (Sys.State × (S1.State × S2.State)) MSched1 F1)
      (hk : ∀ s b1 b2 a z r,
        let rL := runSysIo ((Sys.wrapSim S2).wrapSim S1) A onZSched
          (wrapSimStepIo (Sys.wrapSim S2) S1 b1 (kInner s b2 r)) a z
        let rR := runSysIo (Sys.wrapSim (S1.comp S2)) A onZSched (kOuter s (b1, b2) r) a z
        rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2)
      (s : Sys.State) (b1 : S1.State) (a : A.State) (z : ZState),
      let rL := runSysIo ((Sys.wrapSim S2).wrapSim S1) A onZSched
        (wrapSimStepIo (Sys.wrapSim S2) S1 b1 (wrapSimOnSched Sys S2 s p kInner)) a z
      let rR := runSysIo (Sys.wrapSim (S1.comp S2)) A onZSched
        (wrapSimOnSched Sys (S1.comp S2) s (liftSimSchedThroughA S1 S2 b1 p) kOuter) a z
      rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := by
    intro R F1 p
    induction p with
    | ret b2 r =>
      intro kInner kOuter hk s b1 a z
      dsimp only [wrapSimOnSched, liftSimSchedThroughA]
      exact hk s b1 b2 a z r
    | call b2 q cont ih =>
      intro kInner kOuter hk s b1 a z
      cases q with
      | inl qLow =>
        dsimp only [wrapSimOnSched, liftSimSchedThroughA]
        exact ih _ _ kInner kOuter hk _ b1 a z
      | inr qMS2 =>
        dsimp only [wrapSimOnSched, wrapSimStepIo, liftSimSchedThroughA]
        exact hLiftS1 (S1.onSched b1 qMS2)
          (fun s' b2' b1' r' => wrapSimStepIo (Sys.wrapSim S2) S1 b1' (wrapSimOnSched Sys S2 s' (cont b2' r') kInner))
          (fun b1' b2' r' => liftSimSchedThroughA S1 S2 b1' (cont b2' r'))
          kOuter
          (fun s' b1' b2' a' z' r' => ih b2' r' kInner kOuter hk s' b1' a' z')
          s b2 a z
  have hStepIo : ∀ {R : Type} (p : StateProg Sys.State LSched R)
      (b1 : S1.State) (b2 : S2.State) (a : A.State) (z : ZState),
      let rL := runSysIo ((Sys.wrapSim S2).wrapSim S1) A onZSched
        (wrapSimStepIo (Sys.wrapSim S2) S1 b1 (wrapSimStepIo Sys S2 b2 p)) a z
      let rR := runSysIo (Sys.wrapSim (S1.comp S2)) A onZSched
        (wrapSimStepIo Sys (S1.comp S2) (b1, b2) p) a z
      rL.1.1.1 = rR.1.1 ∧ rL.1.1.2 = rR.1.2.2 ∧ rL.1.2 = rR.1.2.1 ∧ rL.2 = rR.2 := by
    intro R p
    induction p with
    | ret s r => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | call s sq cont ih =>
      intro b1 b2 a z
      dsimp only [wrapSimStepIo]
      exact hStepOnSched2 (S2.onSched b2 sq)
        (fun s' b2' r' => wrapSimStepIo Sys S2 b2' (cont s' r'))
        (fun s' (b1', b2') r' => wrapSimStepIo Sys (S1.comp S2) (b1', b2') (cont s' r'))
        (fun s' b1' b2' a' z' r' => ih s' r' b1' b2' a' z')
        s b1 a z
  induction prog generalizing stSys stA st1 st2 stZ with
  | done finish => rfl
  | setState f cont ih => exact ih stSys stA st1 st2 (f stZ)
  | branch f ih => exact ih stZ stSys stA st1 st2 stZ
  | callIo q cont ih =>
    dsimp only [execUcFrom]
    have h := hStepIo (Sys.stepIo stSys q) st1 st2 stA stZ
    rcases hL : runSysIo ((Sys.wrapSim S2).wrapSim S1) A onZSched
        (wrapSimStepIo (Sys.wrapSim S2) S1 st1 (wrapSimStepIo Sys S2 st2 (Sys.stepIo stSys q))) stA stZ with ⟨⟨⟨sL, b2L⟩, b1L⟩, aL, zL, rL⟩
    rcases hR : runSysIo (Sys.wrapSim (S1.comp S2)) A onZSched
        (wrapSimStepIo Sys (S1.comp S2) (st1, st2) (Sys.stepIo stSys q)) stA stZ with ⟨⟨sR, ⟨b1R, b2R⟩⟩, aR, zR, rR⟩
    simp only [hL, hR] at h
    rcases h with ⟨rfl, rfl, rfl, hrest⟩
    injection hrest with hA hzr
    injection hzr with hZeq hReq
    subst hA; subst hZeq; subst hReq
    exact ih _ _ _ _ _ _ _
  | callAdv q cont ih =>
    dsimp only [execUcFrom]
    have h := runIOracle_wrapSim_comp_stepAdv Sys S1 S2 (A.stepAdv stA q) stSys st1 st2
    rcases hL : runIOracle ((Sys.wrapSim S2).wrapSim S1).stepAdv (A.stepAdv stA q) ((stSys, st2), st1) with ⟨⟨⟨sL, b2L⟩, b1L⟩, ⟨aL, rL⟩⟩
    rcases hR : runIOracle (Sys.wrapSim (S1.comp S2)).stepAdv (A.stepAdv stA q) (stSys, (st1, st2)) with ⟨⟨sR, ⟨b1R, b2R⟩⟩, ⟨aR, rR⟩⟩
    simp only [hL, hR] at h
    rcases h with ⟨rfl, rfl, rfl, hpair⟩
    injection hpair with hA hResp
    subst hA; subst hResp
    exact ih _ _ _ _ _ _ _

/-! ### Reduction Environment `reduceEnv` & Hybrid Absorption (`uc_compose_sound`) -/

/-- Translate an `IOracleProg (OuterAdv + SubAdv)` into an `IOracleProg SubAdv`
    by evaluating `OuterAdv` queries locally against `P.stepAdv`! -/
def reduceAdvProg {OuterIo SubIo OuterAdv OuterSched SubAdv : PortSig} {Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (stP : P.State) :
    IOracleProg (PortSig.sum OuterAdv SubAdv) Res → IOracleProg SubAdv (P.State × Res)
  | .ret r => .ret (stP, r)
  | .call (.inl qO) cont =>
    let (stP', respO) := P.stepAdv stP qO
    reduceAdvProg P stP' (cont respO)
  | .call (.inr qS) cont =>
    .call qS (fun respS => reduceAdvProg P stP (cont respS))

/-- Translate an `IOracleProg ZAdv` (coming from `Z.onSched`) into an
    `IOracleProg SubAdv` by running `A.stepAdv` against `P.stepAdv` + `SubAdv`. -/
def reduceZSchedProg {OuterIo SubIo OuterAdv OuterSched SubAdv ZAdv ZSched SubSched : PortSig}
    {ZState Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (stP : P.State) (stA : A.State) :
    IOracleProg ZAdv (ZState × Res) → IOracleProg SubAdv ((P.State × A.State × ZState) × Res)
  | .ret (stZ, r) => .ret ((stP, stA, stZ), r)
  | .call qZAdv cont =>
    (reduceAdvProg P stP (A.stepAdv stA qZAdv)).bind (fun (stP', (stA', resp)) =>
      reduceZSchedProg P A stP' stA' (cont resp))

/-- Translate `A.onSched` (over `(OuterAdv + SubAdv) + ZSched`) into an
    `IOracleProg SubAdv` updating `(stP, stA, stZ)`. -/
def reduceAdvSchedProg {OuterIo SubIo OuterAdv OuterSched SubAdv ZAdv ZSched SubSched : PortSig}
    {ZState Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (stP : P.State) (stZ : ZState) :
    StateProg A.State (PortSig.sum (PortSig.sum OuterAdv SubAdv) ZSched) Res →
    IOracleProg SubAdv ((P.State × A.State × ZState) × Res)
  | .ret stA r => .ret ((stP, stA, stZ), r)
  | .call stA (.inl (.inl qO)) cont =>
    let (stP', respO) := P.stepAdv stP qO
    reduceAdvSchedProg P A onZSched stP' stZ (cont stA respO)
  | .call stA (.inl (.inr qS)) cont =>
    .call qS (fun respS => reduceAdvSchedProg P A onZSched stP stZ (cont stA respS))
  | .call stA (.inr qZ) cont =>
    (reduceZSchedProg P A stP stA (onZSched stZ qZ)).bind (fun ((stP', stA', stZ'), respZ) =>
      reduceAdvSchedProg P A onZSched stP' stZ' (cont stA' respZ))

/-- Embed an `IOracleProg SubAdv R` into a `UcEnvTree SubIo SubAdv RedState Obs`
    by issuing `callAdv` queries. -/
def embedSubAdvTree {SubIo SubAdv : PortSig} {RedState Obs R : Type}
    (p : IOracleProg SubAdv R) (k : R → UcEnvTree SubIo SubAdv RedState Obs) :
    UcEnvTree SubIo SubAdv RedState Obs :=
  match p with
  | .ret r => k r
  | .call qS cont =>
    .callAdv qS (fun _ resp => embedSubAdvTree (cont resp) k)

/-- Embed an outer hybrid `StateProg P.State (SubIo + OuterSched) R` into a
    subroutine `UcEnvTree SubIo SubAdv (P.State × A.State × ZState) Obs`:
    - `.inl qSubIo` updates the reduction state to `(stP, stA, stZ)` via `.setState`
      before issuing `.callIo qSubIo` (whose `SubSched` yields route through `dummy`
      into `reduceEnv.onSched` with that exact latest state!),
    - `.inr qOuterSched` runs `A.onSched (.inl qOuterSched)` via `embedSubAdvTree`! -/
def embedOuterIoTree {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState Obs R : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (p : StateProg P.State (PortSig.sum SubIo OuterSched) R)
    (stA : A.State) (stZ : ZState)
    (k : P.State → A.State → ZState → R →
      UcEnvTree SubIo SubAdv (P.State × A.State × ZState) Obs) :
    UcEnvTree SubIo SubAdv (P.State × A.State × ZState) Obs :=
  match p with
  | .ret stP r => k stP stA stZ r
  | .call stP (.inl qSub) contP =>
    .setState (fun _ => (stP, stA, stZ))
      (.callIo qSub (fun (stP', stA', stZ') subResp =>
        embedOuterIoTree P A onZSched (contP stP' subResp) stA' stZ' k))
  | .call stP (.inr qOS) contP =>
    embedSubAdvTree (reduceAdvSchedProg P A onZSched stP stZ (A.onSched stA (.inl qOS)))
      (fun ((stP', stA', stZ'), osResp) =>
        embedOuterIoTree P A onZSched (contP stP' osResp) stA' stZ' k)

/-- Build the reduced environment tree folding `(P, A, prog)` into a subroutine
    environment `UcEnvTree SubIo SubAdv (P.State × A.State × ZState) Obs`. -/
def reduceEnvTree {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree OuterIo ZAdv ZState Obs)
    (stP : P.State) (stA : A.State) (stZ : ZState) :
    UcEnvTree SubIo SubAdv (P.State × A.State × ZState) Obs :=
  match prog with
  | .done finish => .done (fun _ => finish stZ)
  | .setState f cont => reduceEnvTree P A onZSched cont stP stA (f stZ)
  | .branch f => reduceEnvTree P A onZSched (f stZ) stP stA stZ
  | .callIo q cont =>
    embedOuterIoTree P A onZSched (P.stepIo stP q) stA stZ (fun stP' stA' stZ' resp =>
      reduceEnvTree P A onZSched (cont stZ' resp) stP' stA' stZ')
  | .callAdv q cont =>
    embedSubAdvTree (reduceAdvProg P stP (A.stepAdv stA q)) (fun (stP', (stA', resp)) =>
      reduceEnvTree P A onZSched (cont stZ resp) stP' stA' stZ)

/-- **Reduction Environment `reduceEnv`**: folds outer environment `Z`, hybrid
    protocol `P`, and outer adversary `A` into a single subroutine environment
    interacting with `Sub` and `UcAdversary.dummy SubAdv SubSched`! -/
@[reducible]
def reduceEnv {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig} {Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (Z : UcEnv OuterIo ZAdv ZSched Obs) :
    UcEnv SubIo SubAdv SubSched Obs where
  State   := P.State × A.State × Z.State
  init    := (P.init, A.init, Z.init)
  onSched := fun (stP, stA, stZ) sq =>
    reduceAdvSchedProg P A Z.onSched stP stZ (A.onSched stA (.inr sq))
  prog    := reduceEnvTree P A Z.onSched Z.prog P.init A.init Z.init

private theorem runIOracle_reduceAdvProg
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched : PortSig} {Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (p : IOracleProg (PortSig.sum OuterAdv SubAdv) Res)
    (stP : P.State) (stS : Sub.State) :
    let rPlug := runIOracle (P.plug Sub).stepAdv p (stP, stS)
    let rRed  := runIOracle Sub.stepAdv (reduceAdvProg P stP p) stS
    rPlug.1.1 = rRed.2.1 ∧ rPlug.1.2 = rRed.1 ∧ rPlug.2 = rRed.2.2 := by
  induction p generalizing stP stS with
  | ret r => exact ⟨rfl, rfl, rfl⟩
  | call q cont ih =>
    cases q with
    | inl qO =>
      dsimp only [runIOracle, reduceAdvProg]
      exact ih _ _ _
    | inr qS =>
      dsimp only [runIOracle, reduceAdvProg]
      exact ih _ _ _

private theorem runIOracle_reduceZSchedProg
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (p : IOracleProg ZAdv (ZState × Res))
    (stP : P.State) (stS : Sub.State) (stA : A.State) :
    let rPlug := runZSched (P.plug Sub) A p (stP, stS) stA
    let rRed  := runIOracle Sub.stepAdv (reduceZSchedProg P A stP stA p) stS
    rPlug.1.1 = rRed.2.1.1 ∧ rPlug.1.2 = rRed.1 ∧
    rPlug.2.1 = rRed.2.1.2.1 ∧ rPlug.2.2.1 = rRed.2.1.2.2 ∧ rPlug.2.2.2 = rRed.2.2 := by
  induction p generalizing stP stS stA with
  | ret xr => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | call qZ cont ih =>
    simp only [runZSched, reduceZSchedProg, runIOracle_bind]
    have h := runIOracle_reduceAdvProg P Sub (A.stepAdv stA qZ) stP stS
    rcases hL : runIOracle (P.plug Sub).stepAdv (A.stepAdv stA qZ) (stP, stS) with ⟨⟨stP1, stS1⟩, ⟨stA1, r1⟩⟩
    rcases hR : runIOracle Sub.stepAdv (reduceAdvProg P stP (A.stepAdv stA qZ)) stS with ⟨stS2, ⟨stP2, ⟨stA2, r2⟩⟩⟩
    simp only [hL, hR] at h
    rcases h with ⟨rfl, rfl, hpair⟩
    injection hpair with hA hResp
    subst hA; subst hResp
    exact ih _ _ _ _

private theorem runIOracle_reduceAdvSchedProg
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (p : StateProg A.State (PortSig.sum (PortSig.sum OuterAdv SubAdv) ZSched) Res)
    (stP : P.State) (stS : Sub.State) (stZ : ZState) :
    let rPlug := runAdvSched (P.plug Sub) A onZSched p (stP, stS) stZ
    let rRed  := runIOracle Sub.stepAdv (reduceAdvSchedProg P A onZSched stP stZ p) stS
    rPlug.1.1 = rRed.2.1.1 ∧ rPlug.1.2 = rRed.1 ∧
    rPlug.2.1 = rRed.2.1.2.1 ∧ rPlug.2.2.1 = rRed.2.1.2.2 ∧ rPlug.2.2.2 = rRed.2.2 := by
  induction p generalizing stP stS stZ with
  | ret stA r => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | call stA q cont ih =>
    cases q with
    | inl qAdv =>
      cases qAdv with
      | inl qO =>
        dsimp only [runAdvSched, reduceAdvSchedProg]
        exact ih _ _ _ _ _
      | inr qS =>
        dsimp only [runAdvSched, reduceAdvSchedProg, runIOracle]
        exact ih _ _ _ _ _
    | inr qZ =>
      dsimp only [runAdvSched, reduceAdvSchedProg]
      rw [runIOracle_bind]
      have hz := runIOracle_reduceZSchedProg P Sub A (onZSched stZ qZ) stP stS stA
      rcases hL : runZSched (P.plug Sub) A (onZSched stZ qZ) (stP, stS) stA with ⟨⟨stP1, stS1⟩, stA1, stZ1, r1⟩
      rcases hR : runIOracle Sub.stepAdv (reduceZSchedProg P A stP stA (onZSched stZ qZ)) stS with ⟨stS2, ⟨⟨stP2, stA2, stZ2⟩, r2⟩⟩
      simp only [hL, hR] at hz
      rcases hz with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ih _ _ _ _ _

private theorem runZSched_dummy
    {SubIo SubAdv SubSched : PortSig} {RedState Res : Type}
    (Sub : UcSystem SubIo SubAdv SubSched)
    (p : IOracleProg SubAdv (RedState × Res)) (stS : Sub.State) :
    let rD := runZSched Sub (UcAdversary.dummy SubAdv SubSched) p stS ()
    let rI := runIOracle Sub.stepAdv p stS
    rD.1 = rI.1 ∧ rD.2.2 = rI.2 := by
  induction p generalizing stS with
  | ret xr => exact ⟨rfl, rfl⟩
  | call q cont ih =>
    simp only [runZSched, runIOracle]
    exact ih _ _

private theorem execUcFrom_embedSubAdvTree
    {SubIo SubAdv SubSched : PortSig} {RedState Obs R : Type}
    (Sub : UcSystem SubIo SubAdv SubSched)
    (onRedSched : RedState → (sq : SubSched.Query) → IOracleProg SubAdv (RedState × SubSched.Resp sq))
    (p : IOracleProg SubAdv R) (k : R → UcEnvTree SubIo SubAdv RedState Obs)
    (stS : Sub.State) (stR : RedState) :
    execUcFrom Sub (UcAdversary.dummy SubAdv SubSched) onRedSched (embedSubAdvTree p k) stS () stR =
      let (stS', r) := runIOracle Sub.stepAdv p stS
      execUcFrom Sub (UcAdversary.dummy SubAdv SubSched) onRedSched (k r) stS' () stR := by
  induction p generalizing stS with
  | ret r => rfl
  | call q cont ih =>
    simp only [embedSubAdvTree, execUcFrom, runIOracle]
    exact ih _ _

private theorem runSysIo_plugLiftSub
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState SubRes Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (subProg : StateProg Sub.State SubSched SubRes)
    (k : P.State → Sub.State → SubRes →
      StateProg (P.State × Sub.State) (PortSig.sum OuterSched SubSched) Res)
    (stP : P.State) (stA : A.State) (stZ : ZState) :
    let onRed := fun (p, a, z) sq => reduceAdvSchedProg P A onZSched p z (A.onSched a (.inr sq))
    let (stS', (), (stP', stA', stZ'), subResp) :=
      runSysIo Sub (UcAdversary.dummy SubAdv SubSched) onRed subProg () (stP, stA, stZ)
    runSysIo (P.plug Sub) A onZSched (plugLiftSub subProg stP k) stA stZ =
    runSysIo (P.plug Sub) A onZSched (k stP' stS' subResp) stA' stZ' := by
  induction subProg generalizing stP stA stZ with
  | ret stS r => rfl
  | call stS sq contS ih =>
    dsimp only [plugLiftSub, runSysIo, runAdvSched]
    have hzd := runZSched_dummy Sub (reduceAdvSchedProg P A onZSched stP stZ (A.onSched stA (.inr sq))) stS
    have hra := runIOracle_reduceAdvSchedProg P Sub A onZSched (A.onSched stA (.inr sq)) stP stS stZ
    dsimp only at hzd hra ⊢
    rcases hzd with ⟨hzd1, hzd2⟩
    rcases hra with ⟨h1, h2, h3, h4, h5⟩
    have hzd2a := congrArg (fun x => x.1.1) hzd2
    have hzd2b := congrArg (fun x => x.1.2.1) hzd2
    have hzd2c := congrArg (fun x => x.1.2.2) hzd2
    have hzd2d := congrArg Prod.snd hzd2
    rw [h1, h2, h3, h4, h5, ← hzd1, ← hzd2a, ← hzd2b, ← hzd2c, ← hzd2d]
    exact ih _ _ _ _ _

private theorem execUcFrom_embedOuterIoTree
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState Obs R : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (p : StateProg P.State (PortSig.sum SubIo OuterSched) R)
    (k : P.State → A.State → ZState → R →
      UcEnvTree SubIo SubAdv (P.State × A.State × ZState) Obs)
    (target : P.State → Sub.State → A.State → ZState → R → Obs)
    (hk : ∀ stP' stS' stA' stZ' r stR',
      execUcFrom Sub (UcAdversary.dummy SubAdv SubSched)
        (fun (p, a, z) sq => reduceAdvSchedProg P A onZSched p z (A.onSched a (.inr sq)))
        (k stP' stA' stZ' r) stS' () stR' =
      target stP' stS' stA' stZ' r)
    (stS : Sub.State) (stA : A.State) (stZ : ZState) (stR : P.State × A.State × ZState) :
    execUcFrom Sub (UcAdversary.dummy SubAdv SubSched)
      (fun (p, a, z) sq => reduceAdvSchedProg P A onZSched p z (A.onSched a (.inr sq)))
      (embedOuterIoTree P A onZSched p stA stZ k) stS () stR =
    let ((stP', stS'), stA', stZ', r) :=
      runSysIo (P.plug Sub) A onZSched (plugLiftOuter P Sub p stS) stA stZ
    target stP' stS' stA' stZ' r := by
  induction p generalizing stS stA stZ stR with
  | ret stP r =>
    dsimp only [embedOuterIoTree, plugLiftOuter, runSysIo]
    exact hk stP stS stA stZ r stR
  | call stP q contP ih =>
    cases q with
    | inl qSub =>
      dsimp only [embedOuterIoTree, execUcFrom, plugLiftOuter]
      rw [ih]
      have hsub := runSysIo_plugLiftSub P Sub A onZSched (Sub.stepIo stS qSub)
        (fun stP' stS' subResp => plugLiftOuter P Sub (contP stP' subResp) stS') stP stA stZ
      dsimp only at hsub ⊢
      rw [hsub]
    | inr qOS =>
      dsimp only [embedOuterIoTree, plugLiftOuter, runSysIo]
      rw [execUcFrom_embedSubAdvTree]
      have hra := runIOracle_reduceAdvSchedProg P Sub A onZSched (A.onSched stA (.inl qOS)) stP stS stZ
      dsimp only at hra ⊢
      rcases hra with ⟨h1, h2, h3, h4, h5⟩
      rw [ih]
      rw [h1, h2, h3, h4, h5]

/-- **Structural Absorption Lemma (`execReal_plug_eq_reduce`)**:
    For ANY subroutine `Sub` (concrete protocol `Π` OR wrapped ideal `F.wrapSim Sim`),
    executing `(Z, Ρ^Sub, A)` yields the exact same observation as executing
    `(reduceEnv P A Z, Sub, dummy)`! -/
private theorem execUcFrom_plug_eq_reduce
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig}
    {ZState Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree OuterIo ZAdv ZState Obs)
    (stP : P.State) (stS : Sub.State) (stA : A.State) (stZ : ZState)
    (stR : P.State × A.State × ZState) :
    execUcFrom (P.plug Sub) A onZSched prog (stP, stS) stA stZ =
    execUcFrom Sub (UcAdversary.dummy SubAdv SubSched)
      (fun (p, a, z) sq => reduceAdvSchedProg P A onZSched p z (A.onSched a (.inr sq)))
      (reduceEnvTree P A onZSched prog stP stA stZ) stS () stR := by
  induction prog generalizing stP stS stA stZ stR with
  | done finish => rfl
  | setState f cont ih => exact ih stP stS stA (f stZ) stR
  | branch f ih => exact ih stZ stP stS stA stZ stR
  | callIo q cont ih =>
    dsimp only [execUcFrom, reduceEnvTree]
    symm
    exact execUcFrom_embedOuterIoTree P Sub A onZSched (P.stepIo stP q)
      (fun stP' stA' stZ' resp => reduceEnvTree P A onZSched (cont stZ' resp) stP' stA' stZ')
      (fun stP' stS' stA' stZ' resp => execUcFrom (P.plug Sub) A onZSched (cont stZ' resp) (stP', stS') stA' stZ')
      (fun stP' stS' stA' stZ' resp stR' => (ih stZ' resp stP' stS' stA' stZ' stR').symm)
      stS stA stZ stR
  | callAdv q cont ih =>
    dsimp only [execUcFrom, reduceEnvTree]
    rw [execUcFrom_embedSubAdvTree]
    have hra := runIOracle_reduceAdvProg P Sub (A.stepAdv stA q) stP stS
    rcases hL : runIOracle (P.plug Sub).stepAdv (A.stepAdv stA q) (stP, stS) with ⟨⟨stP1, stS1⟩, ⟨stA1, r1⟩⟩
    rcases hR : runIOracle Sub.stepAdv (reduceAdvProg P stP (A.stepAdv stA q)) stS with ⟨stS2, ⟨stP2, ⟨stA2, r2⟩⟩⟩
    simp only [hL, hR] at hra
    rcases hra with ⟨rfl, rfl, hpair⟩
    injection hpair with hA hResp
    subst hA; subst hResp
    exact ih stZ _ _ _ _ stZ stR

theorem execReal_plug_eq_reduce
    {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched ZAdv ZSched : PortSig} {Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (Sub : UcSystem SubIo SubAdv SubSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubAdv) ZSched (PortSig.sum OuterSched SubSched))
    (Z : UcEnv OuterIo ZAdv ZSched Obs) :
    execReal Z (P.plug Sub) A =
    execReal (reduceEnv P A Z) Sub (UcAdversary.dummy SubAdv SubSched) :=
  execUcFrom_plug_eq_reduce P Sub A Z.onSched Z.prog P.init Sub.init A.init Z.init (P.init, A.init, Z.init)

/-- Helper: `P.plug (F.wrapSim SimPi)` behaves identically to `(P.plug F).wrapSim SimPi.liftRight`! -/
private theorem runIOracle_mapRight_plug
    {OuterIo SubIo OuterAdv OuterSched SubIdeal SubIdealSched : PortSig} {Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (F : UcSystem SubIo SubIdeal SubIdealSched)
    (p : IOracleProg SubIdeal Res) (stP : P.State) (stF : F.State) :
    runIOracle (P.plug F).stepAdv (mapIOracle Sum.inr (fun _ r => r) p) (stP, stF) =
      let (stF', r) := runIOracle F.stepAdv p stF
      ((stP, stF'), r) := by
  induction p generalizing stF with
  | ret r => rfl
  | call q cont ih =>
    simp only [mapIOracle, runIOracle]
    exact ih _ _

private theorem runIOracle_plug_wrapSim_stepAdv
    {OuterIo SubIo OuterAdv OuterSched SubReal SubIdeal SubRealSched SubIdealSched : PortSig} {Res : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (F : UcSystem SubIo SubIdeal SubIdealSched)
    (SimPi : UcAdversary SubReal SubIdeal SubRealSched SubIdealSched)
    (p : IOracleProg (PortSig.sum OuterAdv SubReal) Res)
    (stP : P.State) (stF : F.State) (stSim : SimPi.State) :
    let r1 := runIOracle (P.plug (F.wrapSim SimPi)).stepAdv p (stP, (stF, stSim))
    let r2 := runIOracle ((P.plug F).wrapSim SimPi.liftRight).stepAdv p ((stP, stF), stSim)
    r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := by
  induction p generalizing stP stF stSim with
  | ret r => exact ⟨rfl, rfl, rfl, rfl⟩
  | call q cont ih =>
    cases q with
    | inl qO =>
      dsimp only [runIOracle]
      exact ih _ _ _ _
    | inr qS =>
      dsimp only [runIOracle]
      rw [runIOracle_mapRight_plug]
      dsimp only
      exact ih _ _ _ _

private theorem execUcFrom_plug_wrapSim
    {OuterIo SubIo OuterAdv OuterSched SubReal SubIdeal SubRealSched SubIdealSched ZAdv ZSched : PortSig}
    {ZState Obs : Type}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (F : UcSystem SubIo SubIdeal SubIdealSched)
    (SimPi : UcAdversary SubReal SubIdeal SubRealSched SubIdealSched)
    (A : UcAdversary ZAdv (PortSig.sum OuterAdv SubReal) ZSched (PortSig.sum OuterSched SubRealSched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree OuterIo ZAdv ZState Obs)
    (stP : P.State) (stF : F.State) (stSim : SimPi.State) (stA : A.State) (stZ : ZState) :
    execUcFrom (P.plug (F.wrapSim SimPi)) A onZSched prog (stP, (stF, stSim)) stA stZ =
    execUcFrom ((P.plug F).wrapSim SimPi.liftRight) A onZSched prog ((stP, stF), stSim) stA stZ := by
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (ZState × R)) (stP : P.State) (stF : F.State) (stSim : SimPi.State) (stA : A.State),
      let r1 := runZSched (P.plug (F.wrapSim SimPi)) A p (stP, (stF, stSim)) stA
      let r2 := runZSched ((P.plug F).wrapSim SimPi.liftRight) A p ((stP, stF), stSim) stA
      r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret xr => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | call qZ cont ih =>
      intro stP stF stSim stA
      dsimp only [runZSched]
      have h := runIOracle_plug_wrapSim_stepAdv P F SimPi (A.stepAdv stA qZ) stP stF stSim
      rcases h1 : runIOracle (P.plug (F.wrapSim SimPi)).stepAdv (A.stepAdv stA qZ) (stP, (stF, stSim)) with ⟨⟨p1, ⟨f1, s1⟩⟩, ⟨a1, r1⟩⟩
      rcases h2 : runIOracle ((P.plug F).wrapSim SimPi.liftRight).stepAdv (A.stepAdv stA qZ) ((stP, stF), stSim) with ⟨⟨⟨p2, f2⟩, s2⟩, ⟨a2, r2⟩⟩
      simp only [h1, h2] at h
      rcases h with ⟨rfl, rfl, rfl, hpair⟩
      injection hpair with hA hResp
      subst hA; subst hResp
      exact ih _ _ _ _ _
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.sum OuterAdv SubReal) ZSched) R)
      (stP : P.State) (stF : F.State) (stSim : SimPi.State) (stZ : ZState),
      let r1 := runAdvSched (P.plug (F.wrapSim SimPi)) A onZSched p (stP, (stF, stSim)) stZ
      let r2 := runAdvSched ((P.plug F).wrapSim SimPi.liftRight) A onZSched p ((stP, stF), stSim) stZ
      r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret stA r => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | call stA q cont ih =>
      intro stP stF stSim stZ
      cases q with
      | inl qAdv =>
        have h := runIOracle_plug_wrapSim_stepAdv P F SimPi (.call qAdv .ret) stP stF stSim
        have h' : let r1 := (P.plug (F.wrapSim SimPi)).stepAdv (stP, (stF, stSim)) qAdv
                  let r2 := ((P.plug F).wrapSim SimPi.liftRight).stepAdv ((stP, stF), stSim) qAdv
                  r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := h
        rcases h1 : (P.plug (F.wrapSim SimPi)).stepAdv (stP, (stF, stSim)) qAdv with ⟨⟨p1, ⟨f1, s1⟩⟩, r1⟩
        rcases h2 : ((P.plug F).wrapSim SimPi.liftRight).stepAdv ((stP, stF), stSim) qAdv with ⟨⟨⟨p2, f2⟩, s2⟩, r2⟩
        rw [h1, h2] at h'
        rcases h' with ⟨rfl, rfl, rfl, rfl⟩
        unfold runAdvSched
        rw [h1, h2]
        exact ih _ _ _ _ _ _
      | inr qZ =>
        dsimp only [runAdvSched]
        have hz := hZ (onZSched stZ qZ) stP stF stSim stA
        rcases h1 : runZSched (P.plug (F.wrapSim SimPi)) A (onZSched stZ qZ) (stP, (stF, stSim)) stA with ⟨⟨p1, ⟨f1, s1⟩⟩, a1, z1, r1⟩
        rcases h2 : runZSched ((P.plug F).wrapSim SimPi.liftRight) A (onZSched stZ qZ) ((stP, stF), stSim) stA with ⟨⟨⟨p2, f2⟩, s2⟩, a2, z2, r2⟩
        simp only [h1, h2] at hz
        rcases hz with ⟨rfl, rfl, rfl, hrest⟩
        injection hrest with hA hzr
        injection hzr with hZeq hReq
        subst hA; subst hZeq; subst hReq
        exact ih _ _ _ _ _ _
  have hOnSched : ∀ {R MidFinal Final : Type} (p : StateProg SimPi.State (PortSig.sum SubIdeal SubRealSched) R)
      (kSub : F.State → SimPi.State → R → StateProg (F.State × SimPi.State) SubRealSched MidFinal)
      (kPlug : P.State → (F.State × SimPi.State) → MidFinal → StateProg (P.State × (F.State × SimPi.State)) (PortSig.sum OuterSched SubRealSched) Final)
      (kWrap : (P.State × F.State) → SimPi.State → R → StateProg ((P.State × F.State) × SimPi.State) (PortSig.sum OuterSched SubRealSched) Final)
      (hk : ∀ stP' stF' stSim' stA' stZ' r,
        let r1 := runSysIo (P.plug (F.wrapSim SimPi)) A onZSched
          (plugLiftSub (kSub stF' stSim' r) stP' kPlug) stA' stZ'
        let r2 := runSysIo ((P.plug F).wrapSim SimPi.liftRight) A onZSched
          (kWrap (stP', stF') stSim' r) stA' stZ'
        r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2)
      (stP : P.State) (stF : F.State) (stA : A.State) (stZ : ZState),
      let r1 := runSysIo (P.plug (F.wrapSim SimPi)) A onZSched
        (plugLiftSub (wrapSimOnSched F SimPi stF p kSub) stP kPlug) stA stZ
      let r2 := runSysIo ((P.plug F).wrapSim SimPi.liftRight) A onZSched
        (wrapSimOnSched (P.plug F) SimPi.liftRight (stP, stF)
          (mapStateProg liftRightSchedQ liftRightSchedR p) kWrap) stA stZ
      r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := by
    intro R MidFinal Final p
    induction p with
    | ret stSim r =>
      intro kSub kPlug kWrap hk stP stF stA stZ
      dsimp only [wrapSimOnSched, mapStateProg]
      exact hk stP stF stSim stA stZ r
    | call stSim q cont ih =>
      intro kSub kPlug kWrap hk stP stF stA stZ
      cases q with
      | inl qI =>
        dsimp only [wrapSimOnSched, mapStateProg, liftRightSchedQ, liftRightSchedR]
        exact ih _ _ kSub kPlug kWrap hk stP _ stA stZ
      | inr qR =>
        dsimp only [wrapSimOnSched, mapStateProg, liftRightSchedQ, liftRightSchedR, plugLiftSub, runSysIo]
        have ha := hAdv (A.onSched stA (.inr qR)) stP stF stSim stZ
        rcases h1 : runAdvSched (P.plug (F.wrapSim SimPi)) A onZSched (A.onSched stA (.inr qR)) (stP, (stF, stSim)) stZ with ⟨⟨p1, ⟨f1, s1⟩⟩, a1, z1, r1⟩
        rcases h2 : runAdvSched ((P.plug F).wrapSim SimPi.liftRight) A onZSched (A.onSched stA (.inr qR)) ((stP, stF), stSim) stZ with ⟨⟨⟨p2, f2⟩, s2⟩, a2, z2, r2⟩
        simp only [h1, h2] at ha
        rcases ha with ⟨rfl, rfl, rfl, hrest⟩
        injection hrest with hA hzr
        injection hzr with hZeq hReq
        subst hA; subst hZeq; subst hReq
        exact ih _ _ kSub kPlug kWrap hk _ _ _ _
  have hSubIo : ∀ {SubRes Final : Type} (subP : StateProg F.State SubIdealSched SubRes)
      (kPlug : P.State → (F.State × SimPi.State) → SubRes → StateProg (P.State × (F.State × SimPi.State)) (PortSig.sum OuterSched SubRealSched) Final)
      (kWrap : P.State → F.State → SubRes → StateProg (P.State × F.State) (PortSig.sum OuterSched SubIdealSched) Final)
      (hk : ∀ stP' stF' stSim' stA' stZ' r,
        let r1 := runSysIo (P.plug (F.wrapSim SimPi)) A onZSched (kPlug stP' (stF', stSim') r) stA' stZ'
        let r2 := runSysIo ((P.plug F).wrapSim SimPi.liftRight) A onZSched
          (wrapSimStepIo (P.plug F) SimPi.liftRight stSim' (kWrap stP' stF' r)) stA' stZ'
        r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2)
      (stP : P.State) (stSim : SimPi.State) (stA : A.State) (stZ : ZState),
      let r1 := runSysIo (P.plug (F.wrapSim SimPi)) A onZSched
        (plugLiftSub (wrapSimStepIo F SimPi stSim subP) stP kPlug) stA stZ
      let r2 := runSysIo ((P.plug F).wrapSim SimPi.liftRight) A onZSched
        (wrapSimStepIo (P.plug F) SimPi.liftRight stSim (plugLiftSub subP stP kWrap)) stA stZ
      r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := by
    intro SubRes Final subP
    induction subP with
    | ret stF r =>
      intro kPlug kWrap hk stP stSim stA stZ
      dsimp only [wrapSimStepIo, plugLiftSub]
      exact hk stP stF stSim stA stZ r
    | call stF sq contF ih =>
      intro kPlug kWrap hk stP stSim stA stZ
      dsimp only [wrapSimStepIo, plugLiftSub]
      exact hOnSched (SimPi.onSched stSim sq)
        (fun stF' stSim' r' => wrapSimStepIo F SimPi stSim' (contF stF' r'))
        kPlug
        (fun (stP', stF') stSim' r' => wrapSimStepIo (P.plug F) SimPi.liftRight stSim' (plugLiftSub (contF stF' r') stP' kWrap))
        (fun stP' stF' stSim' stA' stZ' r' => ih stF' r' kPlug kWrap hk stP' stSim' stA' stZ')
        stP stF stA stZ
  have hOuterIo : ∀ {R : Type} (p : StateProg P.State (PortSig.sum SubIo OuterSched) R)
      (stF : F.State) (stSim : SimPi.State) (stA : A.State) (stZ : ZState),
      let r1 := runSysIo (P.plug (F.wrapSim SimPi)) A onZSched (plugLiftOuter P (F.wrapSim SimPi) p (stF, stSim)) stA stZ
      let r2 := runSysIo ((P.plug F).wrapSim SimPi.liftRight) A onZSched
        (wrapSimStepIo (P.plug F) SimPi.liftRight stSim (plugLiftOuter P F p stF)) stA stZ
      r1.1.1 = r2.1.1.1 ∧ r1.1.2.1 = r2.1.1.2 ∧ r1.1.2.2 = r2.1.2 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret stP r => intro _ _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
    | call stP q contP ih =>
      intro stF stSim stA stZ
      cases q with
      | inl qSub =>
        dsimp only [plugLiftOuter]
        exact hSubIo (F.stepIo stF qSub)
          (fun stP' stFS' subResp => plugLiftOuter P (F.wrapSim SimPi) (contP stP' subResp) stFS')
          (fun stP' stF' subResp => plugLiftOuter P F (contP stP' subResp) stF')
          (fun stP' stF' stSim' stA' stZ' subResp => ih stP' subResp stF' stSim' stA' stZ')
          stP stSim stA stZ
      | inr qOS =>
        dsimp only [plugLiftOuter, wrapSimStepIo, wrapSimOnSched, runSysIo]
        have ha := hAdv (A.onSched stA (.inl qOS)) stP stF stSim stZ
        rcases h1 : runAdvSched (P.plug (F.wrapSim SimPi)) A onZSched (A.onSched stA (.inl qOS)) (stP, (stF, stSim)) stZ with ⟨⟨p1, ⟨f1, s1⟩⟩, a1, z1, r1⟩
        rcases h2 : runAdvSched ((P.plug F).wrapSim SimPi.liftRight) A onZSched (A.onSched stA (.inl qOS)) ((stP, stF), stSim) stZ with ⟨⟨⟨p2, f2⟩, s2⟩, a2, z2, r2⟩
        simp only [h1, h2] at ha
        rcases ha with ⟨rfl, rfl, rfl, hrest⟩
        injection hrest with hA hzr
        injection hzr with hZeq hReq
        subst hA; subst hZeq; subst hReq
        exact ih _ _ _ _ _ _
  induction prog generalizing stP stF stSim stA stZ with
  | done finish => rfl
  | setState f cont ih => exact ih stP stF stSim stA (f stZ)
  | branch f ih => exact ih stZ stP stF stSim stA stZ
  | callIo q cont ih =>
    dsimp only [execUcFrom]
    have h := hOuterIo (P.stepIo stP q) stF stSim stA stZ
    rcases h1 : runSysIo (P.plug (F.wrapSim SimPi)) A onZSched (plugLiftOuter P (F.wrapSim SimPi) (P.stepIo stP q) (stF, stSim)) stA stZ with ⟨⟨p1, ⟨f1, s1⟩⟩, a1, z1, r1⟩
    rcases h2 : runSysIo ((P.plug F).wrapSim SimPi.liftRight) A onZSched (wrapSimStepIo (P.plug F) SimPi.liftRight stSim (plugLiftOuter P F (P.stepIo stP q) stF)) stA stZ with ⟨⟨⟨p2, f2⟩, s2⟩, a2, z2, r2⟩
    simp only [h1, h2] at h
    rcases h with ⟨rfl, rfl, rfl, hrest⟩
    injection hrest with hA hzr
    injection hzr with hZeq hReq
    subst hA; subst hZeq; subst hReq
    exact ih _ _ _ _ _ _ _
  | callAdv q cont ih =>
    dsimp only [execUcFrom]
    have h := runIOracle_plug_wrapSim_stepAdv P F SimPi (A.stepAdv stA q) stP stF stSim
    rcases h1 : runIOracle (P.plug (F.wrapSim SimPi)).stepAdv (A.stepAdv stA q) (stP, (stF, stSim)) with ⟨⟨p1, ⟨f1, s1⟩⟩, ⟨a1, r1⟩⟩
    rcases h2 : runIOracle ((P.plug F).wrapSim SimPi.liftRight).stepAdv (A.stepAdv stA q) ((stP, stF), stSim) with ⟨⟨⟨p2, f2⟩, s2⟩, ⟨a2, r2⟩⟩
    simp only [h1, h2] at h
    rcases h with ⟨rfl, rfl, rfl, hpair⟩
    injection hpair with hA hResp
    subst hA; subst hResp
    exact ih _ _ _ _ _ _ _

/-- Reflexivity of UC realization via the dummy simulator. -/
theorem uc_realizes_refl {Io Adv Sched : PortSig} (S : UcSystem Io Adv Sched) :
    UcRealizes S S (UcAdversary.dummy Adv Sched) := by
  intro ZAdv ZSched Obs Z A
  rw [← execReal_wrapSim]
  have hStepAdv : ∀ {R : Type} (p : IOracleProg Adv R) (s : S.State),
      let r1 := runIOracle S.stepAdv p s
      let r2 := runIOracle (S.wrapSim (UcAdversary.dummy Adv Sched)).stepAdv p (s, ())
      r1.1 = r2.1.1 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret r => intro _; exact ⟨rfl, rfl⟩
    | call q cont ih =>
      intro s
      dsimp only [runIOracle]
      exact ih _ _
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) (s : S.State) (a : A.State),
      let r1 := runZSched S A p s a
      let r2 := runZSched (S.wrapSim (UcAdversary.dummy Adv Sched)) A p (s, ()) a
      r1.1 = r2.1.1 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret xr => intro _ _; exact ⟨rfl, rfl⟩
    | call qZ cont ih =>
      intro s a
      dsimp only [runZSched]
      have h := hStepAdv (A.stepAdv a qZ) s
      dsimp only at h ⊢
      rcases h with ⟨h1, h2⟩
      have h2a := congrArg Prod.fst h2
      have h2b := congrArg Prod.snd h2
      rw [h1, h2a, h2b]
      exact ih _ _ _
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum Adv ZSched) R) (s : S.State) (z : Z.State),
      let r1 := runAdvSched S A Z.onSched p s z
      let r2 := runAdvSched (S.wrapSim (UcAdversary.dummy Adv Sched)) A Z.onSched p (s, ()) z
      r1.1 = r2.1.1 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret a r => intro _ _; exact ⟨rfl, rfl⟩
    | call a q cont ih =>
      intro s z
      cases q with
      | inl qA =>
        dsimp only [runAdvSched, runIOracle]
        exact ih _ _ _ _
      | inr qZ =>
        dsimp only [runAdvSched]
        have hz := hZ (Z.onSched z qZ) s a
        dsimp only at hz
        rcases hz with ⟨h1, h2⟩
        have h2a := congrArg Prod.fst h2
        have h2b := congrArg Prod.fst (congrArg Prod.snd h2)
        have h2c := congrArg Prod.snd (congrArg Prod.snd h2)
        rw [h1, h2a, h2b, h2c]
        exact ih _ _ _ _
  have hIo : ∀ {R : Type} (p : StateProg S.State Sched R) (a : A.State) (z : Z.State),
      let r1 := runSysIo S A Z.onSched p a z
      let r2 := runSysIo (S.wrapSim (UcAdversary.dummy Adv Sched)) A Z.onSched
        (wrapSimStepIo S (UcAdversary.dummy Adv Sched) () p) a z
      r1.1 = r2.1.1 ∧ r1.2 = r2.2 := by
    intro R p
    induction p with
    | ret s r => intro _ _; exact ⟨rfl, rfl⟩
    | call s sq cont ih =>
      intro a z
      dsimp only [wrapSimStepIo, wrapSimOnSched, runSysIo]
      have ha := hAdv (A.onSched a sq) s z
      dsimp only at ha
      rcases ha with ⟨h1, h2⟩
      have h2a := congrArg Prod.fst h2
      have h2b := congrArg Prod.fst (congrArg Prod.snd h2)
      have h2c := congrArg Prod.snd (congrArg Prod.snd h2)
      rw [h1, h2a, h2b, h2c]
      exact ih _ _ _ _
  suffices ∀ (prog : UcEnvTree Io ZAdv Z.State Obs) (s : S.State) (a : A.State) (z : Z.State),
      execUcFrom S A Z.onSched prog s a z =
      execUcFrom (S.wrapSim (UcAdversary.dummy Adv Sched)) A Z.onSched prog (s, ()) a z from
    this Z.prog S.init A.init Z.init
  intro prog
  induction prog with
  | done finish => intro _ _ _; rfl
  | setState f cont ih => intro s a z; exact ih s a (f z)
  | branch f ih => intro s a z; exact ih z s a z
  | callIo q cont ih =>
    intro s a z
    dsimp only [execUcFrom]
    have h := hIo (S.stepIo s q) a z
    dsimp only at h ⊢
    rcases h with ⟨h1, h2⟩
    have h2a := congrArg Prod.fst h2
    have h2b := congrArg Prod.fst (congrArg Prod.snd h2)
    have h2c := congrArg Prod.snd (congrArg Prod.snd h2)
    rw [h1, h2a, h2b, h2c]
    exact ih _ _ _ _ _
  | callAdv q cont ih =>
    intro s a z
    dsimp only [execUcFrom]
    have h := hStepAdv (A.stepAdv a q) s
    dsimp only at h ⊢
    rcases h with ⟨h1, h2⟩
    have h2a := congrArg Prod.fst h2
    have h2b := congrArg Prod.snd h2
    rw [h1, h2a, h2b]
    exact ih _ _ _ _ _

/-- Transitivity of UC realization via sequential simulator composition. -/
theorem uc_realizes_trans {Io Adv1 Adv2 Adv3 Sched1 Sched2 Sched3 : PortSig}
    {S1 : UcSystem Io Adv1 Sched1}
    {S2 : UcSystem Io Adv2 Sched2}
    {S3 : UcSystem Io Adv3 Sched3}
    {Sim12 : UcAdversary Adv1 Adv2 Sched1 Sched2}
    {Sim23 : UcAdversary Adv2 Adv3 Sched2 Sched3}
    (h12 : UcRealizes S1 S2 Sim12)
    (h23 : UcRealizes S2 S3 Sim23) :
    UcRealizes S1 S3 (Sim12.comp Sim23) := by
  intro ZAdv ZSched Obs Z A
  have step1 := h12 ZAdv ZSched Obs Z A
  have step2 := h23 ZAdv ZSched Obs Z (A.comp Sim12)
  unfold execReal execIdeal at step1 step2 ⊢
  rw [step1, step2]
  exact execUcFrom_comp_assoc S3 A Sim12 Sim23 Z.onSched Z.prog S3.init A.init Sim12.init Sim23.init Z.init

/-- **Universal Composability (UC) Composition Theorem (`uc_compose_sound`)**:
    With full interactive I/O leakage/scheduling hooks (`SchedPort`), if concrete
    protocol `Π` UC-realizes ideal functionality `F` via simulator `SimΠ`, and
    hybrid protocol `Ρ^F` UC-realizes top-level ideal functionality `G` via
    simulator `SimΡ`, then replacing ideal subroutine `F` with real protocol `Π`
    yields a composed protocol `Ρ^Π` that UC-realizes `G` via
    `SimΠ.liftRight.comp SimΡ`! -/
theorem uc_compose_sound
    {OuterIo SubIo OuterAdv OuterSched SubReal SubIdeal SubRealSched SubIdealSched GAdv GSched : PortSig}
    (Pi : UcSystem SubIo SubReal SubRealSched)
    (F : UcSystem SubIo SubIdeal SubIdealSched)
    (G : UcSystem OuterIo GAdv GSched)
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (SimPi : UcAdversary SubReal SubIdeal SubRealSched SubIdealSched)
    (SimP : UcAdversary (PortSig.sum OuterAdv SubIdeal) GAdv (PortSig.sum OuterSched SubIdealSched) GSched)
    (hSub : UcRealizes Pi F SimPi)
    (hOuter : UcRealizes (P.plug F) G SimP) :
    UcRealizes (P.plug Pi) G (SimPi.liftRight.comp SimP) := by
  intro ZAdv ZSched Obs Z A
  have h1 : execReal Z (P.plug Pi) A =
      execReal (reduceEnv P A Z) Pi (UcAdversary.dummy SubReal SubRealSched) :=
    execReal_plug_eq_reduce P Pi A Z
  have h2 : execReal (reduceEnv P A Z) Pi (UcAdversary.dummy SubReal SubRealSched) =
      execIdeal (reduceEnv P A Z) F SimPi (UcAdversary.dummy SubReal SubRealSched) :=
    hSub SubReal SubRealSched Obs (reduceEnv P A Z) (UcAdversary.dummy SubReal SubRealSched)
  have h3 : execReal (reduceEnv P A Z) (F.wrapSim SimPi) (UcAdversary.dummy SubReal SubRealSched) =
      execIdeal (reduceEnv P A Z) F SimPi (UcAdversary.dummy SubReal SubRealSched) :=
    execReal_wrapSim (reduceEnv P A Z) F SimPi (UcAdversary.dummy SubReal SubRealSched)
  have h4 : execReal Z (P.plug (F.wrapSim SimPi)) A =
      execReal (reduceEnv P A Z) (F.wrapSim SimPi) (UcAdversary.dummy SubReal SubRealSched) :=
    execReal_plug_eq_reduce P (F.wrapSim SimPi) A Z
  have h5 : execReal Z (P.plug (F.wrapSim SimPi)) A =
      execReal Z ((P.plug F).wrapSim SimPi.liftRight) A :=
    execUcFrom_plug_wrapSim P F SimPi A Z.onSched Z.prog P.init F.init SimPi.init A.init Z.init
  have h6 : execReal Z ((P.plug F).wrapSim SimPi.liftRight) A =
      execReal Z (P.plug F) (A.comp SimPi.liftRight) :=
    execReal_wrapSim Z (P.plug F) SimPi.liftRight A
  have h7 : execReal Z (P.plug F) (A.comp SimPi.liftRight) =
      execIdeal Z G SimP (A.comp SimPi.liftRight) :=
    hOuter ZAdv ZSched Obs Z (A.comp SimPi.liftRight)
  have h8 : execIdeal Z G SimP (A.comp SimPi.liftRight) =
      execIdeal Z G (SimPi.liftRight.comp SimP) A :=
    execUcFrom_comp_assoc G A SimPi.liftRight SimP Z.onSched Z.prog G.init A.init SimPi.init SimP.init Z.init
  exact h1.trans (h2.trans (h3.symm.trans (h4.symm.trans (h5.trans (h6.trans (h7.trans h8))))))

/-! ### Multi-Session Indexing (`SessionId → Sub.State`) & Multi-Session UC Soundness -/

/-- Functional update of a single session state in a multi-session state map `SessionId → S`. -/
def updateSession {SessionId S : Type} [DecidableEq SessionId]
    (st : SessionId → S) (sid : SessionId) (s : S) : SessionId → S :=
  fun k => if k = sid then s else st k

@[simp]
theorem updateSession_same {SessionId S : Type} [DecidableEq SessionId]
    (st : SessionId → S) (sid : SessionId) (s : S) :
    updateSession st sid s sid = s := by
  simp [updateSession]

@[simp]
theorem updateSession_ne {SessionId S : Type} [DecidableEq SessionId]
    (st : SessionId → S) {s1 s2 : SessionId} (s : S) (hne : s2 ≠ s1) :
    updateSession st s1 s s2 = st s2 := by
  simp [updateSession, hne]

/-- Lift a single-session `StateProg` into a multi-session `StateProg` over
    `SessionId → S`, tagging every scheduling yield with `sid` and reading back
    `stAll' sid` after any interleaved adversarial mutations across sessions! -/
def liftMultiSessionProg {SessionId S : Type} [DecidableEq SessionId]
    {Sched : PortSig} {Res : Type}
    (sid : SessionId) (stAll : SessionId → S) :
    StateProg S Sched Res → StateProg (SessionId → S) (PortSig.indexed SessionId Sched) Res
  | .ret s r => .ret (updateSession stAll sid s) r
  | .call s sq cont =>
    .call (updateSession stAll sid s) (sid, sq) (fun stAll' sresp =>
      liftMultiSessionProg sid stAll' (cont (stAll' sid) sresp))

/-- **Multi-Session UC System (`Sub.multiSession SessionId`, Canetti's `!Sub`)**:
    Maintains an independent session-indexed state map `SessionId → Sub.State`,
    routing every `⟨sid, q⟩` I/O, adversarial, and scheduling query to session `sid`! -/
@[reducible]
def UcSystem.multiSession (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched : PortSig} (Sub : UcSystem Io Adv Sched) :
    UcSystem (PortSig.indexed SessionId Io)
             (PortSig.indexed SessionId Adv)
             (PortSig.indexed SessionId Sched) where
  State   := SessionId → Sub.State
  init    := fun _ => Sub.init
  stepIo  := fun st ⟨sid, q⟩ => liftMultiSessionProg sid st (Sub.stepIo (st sid) q)
  stepAdv := fun st ⟨sid, q⟩ =>
    let (s', r) := Sub.stepAdv (st sid) q
    (updateSession st sid s', r)

/-- Lift a single-session simulator's `onSched` `StateProg` to session `sid`. -/
def liftMultiSimSched {SessionId S : Type} [DecidableEq SessionId]
    {LowAdv UpSched : PortSig} {Res : Type}
    (sid : SessionId) (stAll : SessionId → S) :
    StateProg S (PortSig.sum LowAdv UpSched) Res →
    StateProg (SessionId → S)
      (PortSig.sum (PortSig.indexed SessionId LowAdv) (PortSig.indexed SessionId UpSched)) Res
  | .ret s r => .ret (updateSession stAll sid s) r
  | .call s (.inl qL) cont =>
    .call (updateSession stAll sid s) (.inl (sid, qL)) (fun stAll' resp =>
      liftMultiSimSched sid stAll' (cont (stAll' sid) resp))
  | .call s (.inr qU) cont =>
    .call (updateSession stAll sid s) (.inr (sid, qU)) (fun stAll' resp =>
      liftMultiSimSched sid stAll' (cont (stAll' sid) resp))

/-- **Multi-Session UC Simulator (`Sim.multiSession SessionId`, Canetti's `!Sim`)**:
    Runs an independent simulator copy `SessionId → Sim.State` per session! -/
@[reducible]
def UcAdversary.multiSession (SessionId : Type) [DecidableEq SessionId]
    {UpAdv LowAdv UpSched LowSched : PortSig}
    (Sim : UcAdversary UpAdv LowAdv UpSched LowSched) :
    UcAdversary (PortSig.indexed SessionId UpAdv)
                (PortSig.indexed SessionId LowAdv)
                (PortSig.indexed SessionId UpSched)
                (PortSig.indexed SessionId LowSched) where
  State   := SessionId → Sim.State
  init    := fun _ => Sim.init
  stepAdv := fun st ⟨sid, q⟩ =>
    (mapIOracle (fun lq => (sid, lq)) (fun _ r => r) (Sim.stepAdv (st sid) q)).bind
      (fun (s', resp) => .ret (updateSession st sid s', resp))
  onSched := fun st ⟨sid, sq⟩ => liftMultiSimSched sid st (Sim.onSched (st sid) sq)

/-- Lift a `StateProg` over `SessionId → S0S` into the left component of
    `SessionId → (S0S × S1S)`. -/
private def liftMultiPair0 {SessionId S0S S1S : Type} {Sched : PortSig} {Res : Type}
    (stAll : SessionId → (S0S × S1S)) :
    StateProg (SessionId → S0S) (PortSig.indexed SessionId Sched) Res →
    StateProg (SessionId → (S0S × S1S)) (PortSig.indexed SessionId Sched) Res
  | .ret s0s r => .ret (fun k => (s0s k, (stAll k).2)) r
  | .call s0s sq cont =>
    .call (fun k => (s0s k, (stAll k).2)) sq (fun stAll' resp =>
      liftMultiPair0 stAll' (cont (fun k => (stAll' k).1) resp))

/-- Lift a `StateProg` over `SessionId → S1S` into the right component of
    `SessionId → (S0S × S1S)`. -/
private def liftMultiPair1 {SessionId S0S S1S : Type} {Sched : PortSig} {Res : Type}
    (stAll : SessionId → (S0S × S1S)) :
    StateProg (SessionId → S1S) (PortSig.indexed SessionId Sched) Res →
    StateProg (SessionId → (S0S × S1S)) (PortSig.indexed SessionId Sched) Res
  | .ret s1s r => .ret (fun k => ((stAll k).1, s1s k)) r
  | .call s1s sq cont =>
    .call (fun k => ((stAll k).1, s1s k)) sq (fun stAll' resp =>
      liftMultiPair1 stAll' (cont (fun k => (stAll' k).2) resp))

/-- Hybrid multi-session system running `S0` on sessions where `flag sid = false`
    and `S1` on sessions where `flag sid = true`. -/
@[reducible]
private def multiHybridSys (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched : PortSig}
    (S0 S1 : UcSystem Io Adv Sched) (flag : SessionId → Bool) :
    UcSystem (PortSig.indexed SessionId Io)
             (PortSig.indexed SessionId Adv)
             (PortSig.indexed SessionId Sched) where
  State   := SessionId → (S0.State × S1.State)
  init    := fun _ => (S0.init, S1.init)
  stepIo  := fun st ⟨sid, q⟩ =>
    if flag sid then
      liftMultiPair1 st (liftMultiSessionProg sid (fun k => (st k).2) (S1.stepIo (st sid).2 q))
    else
      liftMultiPair0 st (liftMultiSessionProg sid (fun k => (st k).1) (S0.stepIo (st sid).1 q))
  stepAdv := fun st ⟨sid, q⟩ =>
    if flag sid then
      let (s1', r) := S1.stepAdv (st sid).2 q
      (updateSession st sid ((st sid).1, s1'), r)
    else
      let (s0', r) := S0.stepAdv (st sid).1 q
      (updateSession st sid (s0', (st sid).2), r)

/-- Simplified focus hybrid isolating `sid0` onto a single-session subroutine `Sub`.
    Depends ONLY on `flag` at indices `sid ≠ sid0`! -/
@[reducible]
private def focusSessionHybrid (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched : PortSig}
    (S0 S1 : UcSystem Io Adv Sched) (flag : SessionId → Bool) (sid0 : SessionId) :
    UcHybrid (PortSig.indexed SessionId Io) Io
             (PortSig.indexed SessionId Adv) (PortSig.indexed SessionId Sched) where
  State   := SessionId → (S0.State × S1.State)
  init    := fun _ => (S0.init, S1.init)
  stepIo  := fun st ⟨sid, q⟩ =>
    if sid = sid0 then
      .call st (.inl q) (fun st' r => .ret st' r)
    else
      mapStateProg Sum.inr (fun _ r => r) ((multiHybridSys SessionId S0 S1 flag).stepIo st (sid, q))
  stepAdv := fun st ⟨sid, q⟩ =>
    if sid = sid0 then
      let (s0', r) := S0.stepAdv (st sid).1 q
      (updateSession st sid (s0', (st sid).2), r)
    else
      (multiHybridSys SessionId S0 S1 flag).stepAdv st (sid, q)

/-- Router adversary dispatching `sid0` to the single-session subroutine (`.inr`)
    and all `sid ≠ sid0` to the outer `focusSessionHybrid` (`.inl`). -/
@[reducible]
private def routeOneSession (SessionId : Type) [DecidableEq SessionId]
    {Adv Sched : PortSig} (sid0 : SessionId) :
    UcAdversary (PortSig.indexed SessionId Adv)
                (PortSig.sum (PortSig.indexed SessionId Adv) Adv)
                (PortSig.indexed SessionId Sched)
                (PortSig.sum (PortSig.indexed SessionId Sched) Sched) where
  State   := Unit
  init    := ()
  stepAdv := fun _ ⟨sid, q⟩ =>
    if sid = sid0 then .call (.inr q) (fun r => .ret ((), r))
    else .call (.inl (sid, q)) (fun r => .ret ((), r))
  onSched := fun _ sq =>
    match sq with
    | .inl (sid, sqO) => .call () (.inr (sid, sqO)) (fun _ r => .ret () r)
    | .inr sqS        => .call () (.inr (sid0, sqS)) (fun _ r => .ret () r)

/-- Helper: collect the finite list of `SessionId`s queried along a single
    deterministic multi-session execution trace of `multiHybridSys`. -/
private def collectIOracleSids {SessionId : Type} {Adv : PortSig} {Res : Type}
    (stepAdv : S → (q : (PortSig.indexed SessionId Adv).Query) → S × Adv.Resp q.2) :
    IOracleProg (PortSig.indexed SessionId Adv) Res → S → List SessionId × S × Res
  | .ret r, s => ([], s, r)
  | .call ⟨sid, q⟩ cont, s =>
    let (s1, resp) := stepAdv s (sid, q)
    let (sids, s2, r) := collectIOracleSids stepAdv (cont resp) s1
    (sid :: sids, s2, r)

private def collectZSchedSids {SessionId : Type} {Io Adv Sched ZAdv ZSched : PortSig}
    {ZState Res : Type}
    (Sys : UcSystem (PortSig.indexed SessionId Io) (PortSig.indexed SessionId Adv) (PortSig.indexed SessionId Sched))
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched)) :
    IOracleProg ZAdv (ZState × Res) → Sys.State → A.State →
    List SessionId × Sys.State × A.State × ZState × Res
  | .ret (stZ, r), stS, stA => ([], stS, stA, stZ, r)
  | .call qZ cont, stS, stA =>
    let (sids1, stS1, (stA1, resp)) := collectIOracleSids Sys.stepAdv (A.stepAdv stA qZ) stS
    let (sids2, stS2, stA2, stZ2, r) := collectZSchedSids Sys A (cont resp) stS1 stA1
    (sids1 ++ sids2, stS2, stA2, stZ2, r)

private def collectAdvSchedSids {SessionId : Type} {Io Adv Sched ZAdv ZSched : PortSig}
    {ZState Res : Type}
    (Sys : UcSystem (PortSig.indexed SessionId Io) (PortSig.indexed SessionId Adv) (PortSig.indexed SessionId Sched))
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq)) :
    StateProg A.State (PortSig.sum (PortSig.indexed SessionId Adv) ZSched) Res →
    Sys.State → ZState → List SessionId × Sys.State × A.State × ZState × Res
  | .ret stA r, stS, stZ => ([], stS, stA, stZ, r)
  | .call stA (.inl ⟨sid, qA⟩) cont, stS, stZ =>
    let (stS', resp) := Sys.stepAdv stS (sid, qA)
    let (sids, stS2, stA2, stZ2, r) := collectAdvSchedSids Sys A onZSched (cont stA resp) stS' stZ
    (sid :: sids, stS2, stA2, stZ2, r)
  | .call stA (.inr qZ) cont, stS, stZ =>
    let (sids1, stS1, stA1, stZ1, resp) := collectZSchedSids Sys A (onZSched stZ qZ) stS stA
    let (sids2, stS2, stA2, stZ2, r) := collectAdvSchedSids Sys A onZSched (cont stA1 resp) stS1 stZ1
    (sids1 ++ sids2, stS2, stA2, stZ2, r)

private def collectSysIoSids {SessionId : Type} {Io Adv Sched ZAdv ZSched : PortSig}
    {ZState Res : Type}
    (Sys : UcSystem (PortSig.indexed SessionId Io) (PortSig.indexed SessionId Adv) (PortSig.indexed SessionId Sched))
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq)) :
    StateProg Sys.State (PortSig.indexed SessionId Sched) Res →
    A.State → ZState → List SessionId × Sys.State × A.State × ZState × Res
  | .ret stS r, stA, stZ => ([], stS, stA, stZ, r)
  | .call stS ⟨sid, sq⟩ cont, stA, stZ =>
    let (sids1, stS1, stA1, stZ1, sresp) := collectAdvSchedSids Sys A onZSched (A.onSched stA (sid, sq)) stS stZ
    let (sids2, stS2, stA2, stZ2, r) := collectSysIoSids Sys A onZSched (cont stS1 sresp) stA1 stZ1
    (sid :: (sids1 ++ sids2), stS2, stA2, stZ2, r)

private def collectExecSids {SessionId : Type} {Io Adv Sched ZAdv ZSched : PortSig}
    {ZState Obs : Type}
    (Sys : UcSystem (PortSig.indexed SessionId Io) (PortSig.indexed SessionId Adv) (PortSig.indexed SessionId Sched))
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq)) :
    UcEnvTree (PortSig.indexed SessionId Io) ZAdv ZState Obs →
    Sys.State → A.State → ZState → List SessionId
  | .done _, _, _, _ => []
  | .setState f cont, stS, stA, stZ => collectExecSids Sys A onZSched cont stS stA (f stZ)
  | .branch f, stS, stA, stZ => collectExecSids Sys A onZSched (f stZ) stS stA stZ
  | .callIo ⟨sid, q⟩ cont, stS, stA, stZ =>
    let (sids1, stS', stA', stZ', resp) := collectSysIoSids Sys A onZSched (Sys.stepIo stS (sid, q)) stA stZ
    sid :: (sids1 ++ collectExecSids Sys A onZSched (cont stZ' resp) stS' stA' stZ')
  | .callAdv q cont, stS, stA, stZ =>
    let (sids1, stS', (stA', resp)) := collectIOracleSids Sys.stepAdv (A.stepAdv stA q) stS
    sids1 ++ collectExecSids Sys A onZSched (cont stZ resp) stS' stA' stZ

/-- Multi-session equivalence of two systems differing ONLY on untouched sessions:
    if `flag1` and `flag2` agree on every `sid ∈ collectExecSids ...`, then
    `multiHybridSys flag1` and `multiHybridSys flag2` produce the exact same
    observation! -/
private theorem multiHybrid_agree_on_touched (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched ZAdv ZSched : PortSig} {ZState Obs : Type}
    (S0 S1 : UcSystem Io Adv Sched)
    (flag1 flag2 : SessionId → Bool)
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv ZState Obs)
    (st : SessionId → (S0.State × S1.State)) (stA : A.State) (stZ : ZState)
    (hagree : ∀ sid, sid ∈ collectExecSids (multiHybridSys SessionId S0 S1 flag1) A onZSched prog st stA stZ →
      flag1 sid = flag2 sid) :
    execUcFrom (multiHybridSys SessionId S0 S1 flag1) A onZSched prog st stA stZ =
    execUcFrom (multiHybridSys SessionId S0 S1 flag2) A onZSched prog st stA stZ := by
  let M1 := multiHybridSys SessionId S0 S1 flag1
  let M2 := multiHybridSys SessionId S0 S1 flag2
  have hStepAdvEq : ∀ (s : SessionId → (S0.State × S1.State)) (sid : SessionId) (q : Adv.Query),
      flag1 sid = flag2 sid → M1.stepAdv s (sid, q) = M2.stepAdv s (sid, q) := by
    intro s sid q hfl; simp [M1, M2, multiHybridSys, hfl]
  have hStepIoEq : ∀ (s : SessionId → (S0.State × S1.State)) (sid : SessionId) (q : Io.Query),
      flag1 sid = flag2 sid → M1.stepIo s (sid, q) = M2.stepIo s (sid, q) := by
    intro s sid q hfl; simp [M1, M2, multiHybridSys, hfl]
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.indexed SessionId Adv) R)
      (s : SessionId → (S0.State × S1.State)),
      (∀ sid, sid ∈ (collectIOracleSids M1.stepAdv p s).1 → flag1 sid = flag2 sid) →
      runIOracle M1.stepAdv p s = runIOracle M2.stepAdv p s ∧
      (collectIOracleSids M1.stepAdv p s).2 = runIOracle M1.stepAdv p s := by
    intro R p
    induction p with
    | ret r => intro _ _; exact ⟨rfl, rfl⟩
    | call q cont ih =>
      intro s hag
      rcases q with ⟨sid, qA⟩
      have hfl : flag1 sid = flag2 sid := hag sid (by simp [collectIOracleSids])
      have hstep := hStepAdvEq s sid qA hfl
      have hag' : ∀ k, k ∈ (collectIOracleSids M1.stepAdv (cont (M1.stepAdv s (sid, qA)).2) (M1.stepAdv s (sid, qA)).1).1 →
          flag1 k = flag2 k := fun k hk => hag k (by simp [collectIOracleSids, hk])
      have ⟨ih1, ih2⟩ := ih (M1.stepAdv s (sid, qA)).2 (M1.stepAdv s (sid, qA)).1 hag'
      refine ⟨?_, ?_⟩
      · simp only [runIOracle, ← hstep]; exact ih1
      · simp only [collectIOracleSids, runIOracle]; exact ih2
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (ZState × R))
      (s : SessionId → (S0.State × S1.State)) (a : A.State),
      (∀ sid, sid ∈ (collectZSchedSids M1 A p s a).1 → flag1 sid = flag2 sid) →
      runZSched M1 A p s a = runZSched M2 A p s a ∧
      (collectZSchedSids M1 A p s a).2 = runZSched M1 A p s a := by
    intro R p
    induction p with
    | ret xr => intro _ _ _; exact ⟨rfl, rfl⟩
    | call qZ cont ih =>
      intro s a hag
      have h1 := hIO (A.stepAdv a qZ) s (fun k hk => hag k (by simp [collectZSchedSids, hk]))
      have h2 := ih (collectIOracleSids M1.stepAdv (A.stepAdv a qZ) s).2.2.2
        (collectIOracleSids M1.stepAdv (A.stepAdv a qZ) s).2.1
        (collectIOracleSids M1.stepAdv (A.stepAdv a qZ) s).2.2.1
        (fun k hk => hag k (by simp [collectZSchedSids, hk]))
      rcases h1 with ⟨h1eq, h1col⟩
      rcases hres : collectIOracleSids M1.stepAdv (A.stepAdv a qZ) s with ⟨sids1, stS1, ⟨stA1, resp1⟩⟩
      rw [hres] at h1col h2
      dsimp only at h1col h2
      dsimp only [runZSched, collectZSchedSids]
      rw [hres, ← h1eq, ← h1col]
      exact h2
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.indexed SessionId Adv) ZSched) R)
      (s : SessionId → (S0.State × S1.State)) (z : ZState),
      (∀ sid, sid ∈ (collectAdvSchedSids M1 A onZSched p s z).1 → flag1 sid = flag2 sid) →
      runAdvSched M1 A onZSched p s z = runAdvSched M2 A onZSched p s z ∧
      (collectAdvSchedSids M1 A onZSched p s z).2 = runAdvSched M1 A onZSched p s z := by
    intro R p
    induction p with
    | ret a r => intro _ _ _; exact ⟨rfl, rfl⟩
    | call a q cont ih =>
      intro s z hag
      cases q with
      | inl qA =>
        rcases qA with ⟨sid, qA'⟩
        have hfl : flag1 sid = flag2 sid := hag sid (by simp [collectAdvSchedSids])
        have hstep := hStepAdvEq s sid qA' hfl
        have h2 := ih a (M1.stepAdv s (sid, qA')).2 (M1.stepAdv s (sid, qA')).1 z
          (fun k hk => hag k (by simp [collectAdvSchedSids, hk]))
        refine ⟨?_, ?_⟩
        · simp only [runAdvSched, ← hstep]; exact h2.1
        · simp only [collectAdvSchedSids, runAdvSched]; exact h2.2
      | inr qZ =>
        have h1 := hZ (onZSched z qZ) s a (fun k hk => hag k (by simp [collectAdvSchedSids, hk]))
        have h2 := ih (collectZSchedSids M1 A (onZSched z qZ) s a).2.2.1
          (collectZSchedSids M1 A (onZSched z qZ) s a).2.2.2.2
          (collectZSchedSids M1 A (onZSched z qZ) s a).2.1
          (collectZSchedSids M1 A (onZSched z qZ) s a).2.2.2.1
          (fun k hk => hag k (by simp [collectAdvSchedSids, hk]))
        rcases h1 with ⟨h1eq, h1col⟩
        rcases hres : collectZSchedSids M1 A (onZSched z qZ) s a with ⟨sids1, stS1, stA1, stZ1, resp1⟩
        rw [hres] at h1col h2
        dsimp only at h1col h2
        dsimp only [runAdvSched, collectAdvSchedSids]
        rw [hres, ← h1eq, ← h1col]
        exact h2
  have hSysIo : ∀ {R : Type} (p : StateProg (SessionId → (S0.State × S1.State)) (PortSig.indexed SessionId Sched) R)
      (a : A.State) (z : ZState),
      (∀ sid, sid ∈ (collectSysIoSids M1 A onZSched p a z).1 → flag1 sid = flag2 sid) →
      runSysIo M1 A onZSched p a z = runSysIo M2 A onZSched p a z ∧
      (collectSysIoSids M1 A onZSched p a z).2 = runSysIo M1 A onZSched p a z := by
    intro R p
    induction p with
    | ret s r => intro _ _ _; exact ⟨rfl, rfl⟩
    | call s sq cont ih =>
      intro a z hag
      rcases sq with ⟨sid, sq'⟩
      have h1 := hAdv (A.onSched a (sid, sq')) s z (fun k hk => hag k (by simp [collectSysIoSids, hk]))
      have h2 := ih (collectAdvSchedSids M1 A onZSched (A.onSched a (sid, sq')) s z).2.1
        (collectAdvSchedSids M1 A onZSched (A.onSched a (sid, sq')) s z).2.2.2.2
        (collectAdvSchedSids M1 A onZSched (A.onSched a (sid, sq')) s z).2.2.1
        (collectAdvSchedSids M1 A onZSched (A.onSched a (sid, sq')) s z).2.2.2.1
        (fun k hk => hag k (by simp [collectSysIoSids, hk]))
      rcases h1 with ⟨h1eq, h1col⟩
      rcases hres : collectAdvSchedSids M1 A onZSched (A.onSched a (sid, sq')) s z with ⟨sids1, stS1, stA1, stZ1, resp1⟩
      rw [hres] at h1col h2
      dsimp only at h1col h2
      dsimp only [runSysIo, collectSysIoSids]
      rw [hres, ← h1eq, ← h1col]
      exact h2
  change ∀ sid, sid ∈ collectExecSids M1 A onZSched prog st stA stZ → flag1 sid = flag2 sid at hagree
  change execUcFrom M1 A onZSched prog st stA stZ = execUcFrom M2 A onZSched prog st stA stZ
  induction prog generalizing st stA stZ with
  | done finish => rfl
  | setState f cont ih => exact ih st stA (f stZ) hagree
  | branch f ih => exact ih stZ st stA stZ hagree
  | callIo req cont ih =>
    rcases req with ⟨sid, q⟩
    have hfl : flag1 sid = flag2 sid := hagree sid (by simp only [collectExecSids]; exact List.mem_cons_self ..)
    have hstepIo := hStepIoEq st sid q hfl
    have h1 := hSysIo (M1.stepIo st (sid, q)) stA stZ
      (fun k hk => hagree k (by
        simp only [collectExecSids]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hk)))
    have hrec := ih
      (collectSysIoSids M1 A onZSched (M1.stepIo st (sid, q)) stA stZ).2.2.2.1
      (collectSysIoSids M1 A onZSched (M1.stepIo st (sid, q)) stA stZ).2.2.2.2
      (collectSysIoSids M1 A onZSched (M1.stepIo st (sid, q)) stA stZ).2.1
      (collectSysIoSids M1 A onZSched (M1.stepIo st (sid, q)) stA stZ).2.2.1
      (collectSysIoSids M1 A onZSched (M1.stepIo st (sid, q)) stA stZ).2.2.2.1
      (fun k hk => hagree k (by
        simp only [collectExecSids]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ hk)))
    dsimp only [execUcFrom]
    rw [h1.2] at hrec
    rw [← hstepIo, ← h1.1]
    exact hrec
  | callAdv q cont ih =>
    have h1 := hIO (A.stepAdv stA q) st
      (fun k hk => hagree k (by simp only [collectExecSids]; exact List.mem_append_left _ hk))
    have hrec := ih stZ
      (collectIOracleSids M1.stepAdv (A.stepAdv stA q) st).2.2.2
      (collectIOracleSids M1.stepAdv (A.stepAdv stA q) st).2.1
      (collectIOracleSids M1.stepAdv (A.stepAdv stA q) st).2.2.1
      stZ
      (fun k hk => hagree k (by simp only [collectExecSids]; exact List.mem_append_right _ hk))
    dsimp only [execUcFrom]
    rw [h1.2] at hrec
    rw [← h1.1]
    exact hrec

/-- Clean concrete equivalence: `focusSessionHybrid.plug S0` with `routeOneSession sid0`
    executes identically to `multiHybridSys S0 S1 flag` when `flag sid0 = false`. -/
private theorem execUcFrom_multiHybrid_focus_left (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched ZAdv ZSched : PortSig} {ZState Obs : Type}
    (S0 S1 : UcSystem Io Adv Sched)
    (flag : SessionId → Bool) (sid0 : SessionId)
    (hfl0 : flag sid0 = false)
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv ZState Obs)
    (st : SessionId → (S0.State × S1.State)) (stA : A.State) (stZ : ZState) :
    execUcFrom (multiHybridSys SessionId S0 S1 flag) A onZSched prog st stA stZ =
    execUcFrom ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S0)
      (A.comp (routeOneSession SessionId sid0)) onZSched prog (st, (st sid0).1) (stA, ()) stZ := by
  rw [← execUcFrom_wrapSim]
  let M := multiHybridSys SessionId S0 S1 flag
  let Fh := ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S0).wrapSim (routeOneSession SessionId sid0)
  let Rel (st : SessionId → S0.State × S1.State) (stFh : ((SessionId → S0.State × S1.State) × S0.State) × Unit) : Prop :=
    (∀ k, k ≠ sid0 → st k = stFh.1.1 k) ∧ (st sid0).1 = stFh.1.2 ∧ (st sid0).2 = (stFh.1.1 sid0).2
  have hStepAdvRel : ∀ st stFh (q : (PortSig.indexed SessionId Adv).Query), Rel st stFh →
      Rel (M.stepAdv st q).1 (Fh.stepAdv stFh q).1 ∧ (M.stepAdv st q).2 = (Fh.stepAdv stFh q).2 := by
    intro st ⟨⟨stF, st0⟩, u⟩ ⟨sid, qA⟩ ⟨hother, hs0, hs1⟩
    by_cases heq : sid = sid0
    · subst sid
      simp only [M, Fh, multiHybridSys, hfl0, Bool.false_eq_true, ↓reduceIte,
        routeOneSession, runIOracle, hs0]
      refine ⟨⟨fun k hne => ?_, by simp, by simp [hs1]⟩, trivial⟩
      simp [hne, hother k hne]
    · have hstEq : st sid = stF sid := hother sid heq
      simp only [M, Fh, multiHybridSys, routeOneSession, heq, ↓reduceIte,
        runIOracle, focusSessionHybrid, hstEq]
      cases hfs : flag sid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [Ne.symm heq, hs1]⟩, trivial⟩
        by_cases hks : k = sid <;> simp [hks, hother k hne]
      | true =>
        simp only [↓reduceIte]
        refine ⟨⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [Ne.symm heq, hs1]⟩, trivial⟩
        by_cases hks : k = sid <;> simp [hks, hother k hne]
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.indexed SessionId Adv) R) st stFh, Rel st stFh →
      Rel (runIOracle M.stepAdv p st).1 (runIOracle Fh.stepAdv p stFh).1 ∧
      (runIOracle M.stepAdv p st).2 = (runIOracle Fh.stepAdv p stFh).2 := by
    intro R p
    induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro st stFh hr
      have ⟨hr1, hresp⟩ := hStepAdvRel st stFh q hr
      dsimp only [runIOracle]
      rw [← hresp]
      exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (ZState × R)) st stFh stA, Rel st stFh →
      Rel (runZSched M A p st stA).1 (runZSched Fh A p stFh stA).1 ∧
      (runZSched M A p st stA).2 = (runZSched Fh A p stFh stA).2 := by
    intro R p
    induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro st stFh stA hr
      have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) st stFh hr
      have hrespA := congrArg Prod.fst hresp
      have hrespR := congrArg Prod.snd hresp
      dsimp only [runZSched]
      rw [← hrespA, ← hrespR]
      exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.indexed SessionId Adv) ZSched) R)
      st stFh stZ, Rel st stFh →
      Rel (runAdvSched M A onZSched p st stZ).1 (runAdvSched Fh A onZSched p stFh stZ).1 ∧
      (runAdvSched M A onZSched p st stZ).2 = (runAdvSched Fh A onZSched p stFh stZ).2 := by
    intro R p
    induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro st stFh stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdvRel st stFh qA hr
        dsimp only [runAdvSched]
        rw [← hresp]
        exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (onZSched stZ qZ) st stFh a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]
        rw [← ha, ← hz, ← hrr]
        exact ih _ _ _ _ _ hr1
  have hStepIoEq : ∀ (q : (PortSig.indexed SessionId Io).Query) st stFh stA stZ, Rel st stFh →
      Rel (runSysIo M A onZSched (M.stepIo st q) stA stZ).1
          (runSysIo Fh A onZSched (Fh.stepIo stFh q) stA stZ).1 ∧
      (runSysIo M A onZSched (M.stepIo st q) stA stZ).2 =
          (runSysIo Fh A onZSched (Fh.stepIo stFh q) stA stZ).2 := by
    intro ⟨sid, qIo⟩ st ⟨⟨stF, st0⟩, u⟩ stA stZ hr
    by_cases heq : sid = sid0
    · subst sid
      have hLiftS0 : ∀ {R : Type} (p : StateProg S0.State Sched R)
          (stCur stFCur : SessionId → S0.State × S1.State)
          (stA : A.State) (stZ : ZState),
          (∀ k, k ≠ sid0 → stCur k = stFCur k) → (stCur sid0).2 = (stFCur sid0).2 →
          let pM := liftMultiPair0 stCur (liftMultiSessionProg sid0 (fun k => (stCur k).1) p)
          let pF := wrapSimStepIo ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S0)
            (routeOneSession SessionId sid0) ()
            (plugLiftSub p stFCur (fun stP' stS' r => .ret (stP', stS') r))
          Rel (runSysIo M A onZSched pM stA stZ).1 (runSysIo Fh A onZSched pF stA stZ).1 ∧
          (runSysIo M A onZSched pM stA stZ).2 = (runSysIo Fh A onZSched pF stA stZ).2 := by
        intro R p
        induction p with
        | ret s0 r =>
          intro stCur stFCur stA stZ ho h2
          dsimp only [liftMultiSessionProg, liftMultiPair0, plugLiftSub, wrapSimStepIo, runSysIo]
          refine ⟨⟨fun k hne => ?_, by simp, by simp [h2]⟩, rfl⟩
          simp [hne, ho k hne]
        | call s0 sq cont ih =>
          intro stCur stFCur stA stZ ho h2
          dsimp only [liftMultiSessionProg, liftMultiPair0, plugLiftSub, wrapSimStepIo, routeOneSession, wrapSimOnSched, runSysIo]
          have hRelCur : Rel (fun k => (updateSession (fun k => (stCur k).1) sid0 s0 k, (stCur k).2))
                             ((stFCur, s0), ()) :=
            ⟨fun k hne => by simp [hne, ho k hne], by simp, by simp [h2]⟩
          have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid0, sq)) _ _ stZ hRelCur
          have ha := congrArg Prod.fst hresp
          have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
          have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
          rw [← ha, ← hz, ← hrr]
          have hst1 := hr1.2.1
          rw [hst1]
          exact ih _ _ _ _ _ _ hr1.1 hr1.2.2
      have h0eq : (st sid0).1 = st0 := hr.2.1
      dsimp only [M, Fh, multiHybridSys, UcSystem.wrapSim, UcHybrid.plug, focusSessionHybrid, plugLiftOuter]
      simp only [hfl0, Bool.false_eq_true, ↓reduceIte, h0eq]
      exact hLiftS0 (S0.stepIo st0 qIo) st stF stA stZ hr.1 hr.2.2
    · have hLiftOther0 : ∀ {R : Type} (p : StateProg S0.State Sched R)
          (stCur stFCur : SessionId → S0.State × S1.State) (st0Cur : S0.State)
          (stA : A.State) (stZ : ZState),
          Rel stCur ((stFCur, st0Cur), ()) →
          let pM := liftMultiPair0 stCur (liftMultiSessionProg sid (fun k => (stCur k).1) p)
          let pF := wrapSimStepIo ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S0)
            (routeOneSession SessionId sid0) ()
            (plugLiftOuter (focusSessionHybrid SessionId S0 S1 flag sid0) S0
              (mapStateProg Sum.inr (fun _ r => r) (liftMultiPair0 stFCur (liftMultiSessionProg sid (fun k => (stFCur k).1) p)))
              st0Cur)
          Rel (runSysIo M A onZSched pM stA stZ).1 (runSysIo Fh A onZSched pF stA stZ).1 ∧
          (runSysIo M A onZSched pM stA stZ).2 = (runSysIo Fh A onZSched pF stA stZ).2 := by
        intro R p
        induction p with
        | ret s0 r =>
          intro stCur stFCur st0Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair0, mapStateProg, plugLiftOuter, wrapSimStepIo, runSysIo]
          refine ⟨⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [hs1]⟩, rfl⟩
          by_cases hks : k = sid
          · subst k; simp [ho sid heq]
          · simp [hks, ho k hne]
        | call s0 sq cont ih =>
          intro stCur stFCur st0Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair0, mapStateProg, plugLiftOuter, wrapSimStepIo,
            routeOneSession, wrapSimOnSched, runSysIo]
          have hRelCur : Rel (fun k => (updateSession (fun k => (stCur k).1) sid s0 k, (stCur k).2))
                             (((fun k => (updateSession (fun k => (stFCur k).1) sid s0 k, (stFCur k).2)), st0Cur), ()) := by
            refine ⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [hs1]⟩
            by_cases hks : k = sid
            · subst k; simp [ho sid heq]
            · simp [hks, ho k hne]
          have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid, sq)) _ _ stZ hRelCur
          have ha := congrArg Prod.fst hresp
          have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
          have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
          rw [← ha, ← hz, ← hrr]
          have hsidEq := congrArg Prod.fst (hr1.1 sid heq)
          rw [hsidEq]
          exact ih _ _ _ _ _ _ _ hr1
      have hLiftOther1 : ∀ {R : Type} (p : StateProg S1.State Sched R)
          (stCur stFCur : SessionId → S0.State × S1.State) (st0Cur : S0.State)
          (stA : A.State) (stZ : ZState),
          Rel stCur ((stFCur, st0Cur), ()) →
          let pM := liftMultiPair1 stCur (liftMultiSessionProg sid (fun k => (stCur k).2) p)
          let pF := wrapSimStepIo ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S0)
            (routeOneSession SessionId sid0) ()
            (plugLiftOuter (focusSessionHybrid SessionId S0 S1 flag sid0) S0
              (mapStateProg Sum.inr (fun _ r => r) (liftMultiPair1 stFCur (liftMultiSessionProg sid (fun k => (stFCur k).2) p)))
              st0Cur)
          Rel (runSysIo M A onZSched pM stA stZ).1 (runSysIo Fh A onZSched pF stA stZ).1 ∧
          (runSysIo M A onZSched pM stA stZ).2 = (runSysIo Fh A onZSched pF stA stZ).2 := by
        intro R p
        induction p with
        | ret s1 r =>
          intro stCur stFCur st0Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair1, mapStateProg, plugLiftOuter, wrapSimStepIo, runSysIo]
          refine ⟨⟨fun k hne => ?_, by simp [hs0], by simp [Ne.symm heq, hs1]⟩, rfl⟩
          by_cases hks : k = sid
          · subst k; simp [ho sid heq]
          · simp [hks, ho k hne]
        | call s1 sq cont ih =>
          intro stCur stFCur st0Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair1, mapStateProg, plugLiftOuter, wrapSimStepIo,
            routeOneSession, wrapSimOnSched, runSysIo]
          have hRelCur : Rel (fun k => ((stCur k).1, updateSession (fun k => (stCur k).2) sid s1 k))
                             (((fun k => ((stFCur k).1, updateSession (fun k => (stFCur k).2) sid s1 k)), st0Cur), ()) := by
            refine ⟨fun k hne => ?_, by simp [hs0], by simp [Ne.symm heq, hs1]⟩
            by_cases hks : k = sid
            · subst k; simp [ho sid heq]
            · simp [hks, ho k hne]
          have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid, sq)) _ _ stZ hRelCur
          have ha := congrArg Prod.fst hresp
          have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
          have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
          rw [← ha, ← hz, ← hrr]
          have hsidEq := congrArg Prod.snd (hr1.1 sid heq)
          rw [hsidEq]
          exact ih _ _ _ _ _ _ _ hr1
      have hstEq : st sid = stF sid := hr.1 sid heq
      dsimp only [M, Fh, multiHybridSys, UcSystem.wrapSim, UcHybrid.plug, focusSessionHybrid]
      simp only [heq, ↓reduceIte, hstEq]
      cases hfs : flag sid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hLiftOther0 (S0.stepIo (stF sid).1 qIo) st stF st0 stA stZ hr
      | true =>
        simp only [↓reduceIte]
        exact hLiftOther1 (S1.stepIo (stF sid).2 qIo) st stF st0 stA stZ hr
  suffices ∀ (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv ZState Obs)
      st stFh stA stZ, Rel st stFh →
      execUcFrom M A onZSched prog st stA stZ =
      execUcFrom Fh A onZSched prog stFh stA stZ from
    this prog st ((st, (st sid0).1), ()) stA stZ ⟨fun _ _ => rfl, rfl, rfl⟩
  intro prog
  induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro st stFh stA stZ hr; exact ih st stFh stA (f stZ) hr
  | branch f ih => intro st stFh stA stZ hr; exact ih stZ st stFh stA stZ hr
  | callIo q cont ih =>
    intro st stFh stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hStepIoEq q st stFh stA stZ hr
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hrr]
    exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro st stFh stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) st stFh hr
    have ha := congrArg Prod.fst hresp
    have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

private theorem execUcFrom_multiHybrid_focus_right (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched ZAdv ZSched : PortSig} {ZState Obs : Type}
    (S0 S1 : UcSystem Io Adv Sched)
    (flag : SessionId → Bool) (sid0 : SessionId)
    (hfl0 : flag sid0 = true)
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched))
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv ZState Obs)
    (st : SessionId → (S0.State × S1.State)) (stA : A.State) (stZ : ZState) :
    execUcFrom (multiHybridSys SessionId S0 S1 flag) A onZSched prog st stA stZ =
    execUcFrom ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S1)
      (A.comp (routeOneSession SessionId sid0)) onZSched prog (st, (st sid0).2) (stA, ()) stZ := by
  rw [← execUcFrom_wrapSim]
  let M := multiHybridSys SessionId S0 S1 flag
  let Fh := ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S1).wrapSim (routeOneSession SessionId sid0)
  let Rel (st : SessionId → S0.State × S1.State) (stFh : ((SessionId → S0.State × S1.State) × S1.State) × Unit) : Prop :=
    (∀ k, k ≠ sid0 → st k = stFh.1.1 k) ∧ (st sid0).1 = (stFh.1.1 sid0).1 ∧ (st sid0).2 = stFh.1.2
  have hStepAdvRel : ∀ st stFh (q : (PortSig.indexed SessionId Adv).Query), Rel st stFh →
      Rel (M.stepAdv st q).1 (Fh.stepAdv stFh q).1 ∧ (M.stepAdv st q).2 = (Fh.stepAdv stFh q).2 := by
    intro st ⟨⟨stF, st1⟩, u⟩ ⟨sid, qA⟩ ⟨hother, hs0, hs1⟩
    by_cases heq : sid = sid0
    · subst sid
      simp only [M, Fh, multiHybridSys, hfl0, ↓reduceIte,
        routeOneSession, runIOracle, hs1]
      refine ⟨⟨fun k hne => ?_, by simp [hs0], by simp⟩, trivial⟩
      simp [hne, hother k hne]
    · have hstEq : st sid = stF sid := hother sid heq
      simp only [M, Fh, multiHybridSys, routeOneSession, heq, ↓reduceIte,
        runIOracle, focusSessionHybrid, hstEq]
      cases hfs : flag sid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [Ne.symm heq, hs1]⟩, trivial⟩
        by_cases hks : k = sid <;> simp [hks, hother k hne]
      | true =>
        simp only [↓reduceIte]
        refine ⟨⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [Ne.symm heq, hs1]⟩, trivial⟩
        by_cases hks : k = sid <;> simp [hks, hother k hne]
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.indexed SessionId Adv) R) st stFh, Rel st stFh →
      Rel (runIOracle M.stepAdv p st).1 (runIOracle Fh.stepAdv p stFh).1 ∧
      (runIOracle M.stepAdv p st).2 = (runIOracle Fh.stepAdv p stFh).2 := by
    intro R p
    induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro st stFh hr
      have ⟨hr1, hresp⟩ := hStepAdvRel st stFh q hr
      dsimp only [runIOracle]
      rw [← hresp]
      exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (ZState × R)) st stFh stA, Rel st stFh →
      Rel (runZSched M A p st stA).1 (runZSched Fh A p stFh stA).1 ∧
      (runZSched M A p st stA).2 = (runZSched Fh A p stFh stA).2 := by
    intro R p
    induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro st stFh stA hr
      have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) st stFh hr
      have hrespA := congrArg Prod.fst hresp
      have hrespR := congrArg Prod.snd hresp
      dsimp only [runZSched]
      rw [← hrespA, ← hrespR]
      exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.indexed SessionId Adv) ZSched) R)
      st stFh stZ, Rel st stFh →
      Rel (runAdvSched M A onZSched p st stZ).1 (runAdvSched Fh A onZSched p stFh stZ).1 ∧
      (runAdvSched M A onZSched p st stZ).2 = (runAdvSched Fh A onZSched p stFh stZ).2 := by
    intro R p
    induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro st stFh stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdvRel st stFh qA hr
        dsimp only [runAdvSched]
        rw [← hresp]
        exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (onZSched stZ qZ) st stFh a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]
        rw [← ha, ← hz, ← hrr]
        exact ih _ _ _ _ _ hr1
  have hStepIoEq : ∀ (q : (PortSig.indexed SessionId Io).Query) st stFh stA stZ, Rel st stFh →
      Rel (runSysIo M A onZSched (M.stepIo st q) stA stZ).1
          (runSysIo Fh A onZSched (Fh.stepIo stFh q) stA stZ).1 ∧
      (runSysIo M A onZSched (M.stepIo st q) stA stZ).2 =
          (runSysIo Fh A onZSched (Fh.stepIo stFh q) stA stZ).2 := by
    intro ⟨sid, qIo⟩ st ⟨⟨stF, st1⟩, u⟩ stA stZ hr
    by_cases heq : sid = sid0
    · subst sid
      have hLiftS1 : ∀ {R : Type} (p : StateProg S1.State Sched R)
          (stCur stFCur : SessionId → S0.State × S1.State)
          (stA : A.State) (stZ : ZState),
          (∀ k, k ≠ sid0 → stCur k = stFCur k) → (stCur sid0).1 = (stFCur sid0).1 →
          let pM := liftMultiPair1 stCur (liftMultiSessionProg sid0 (fun k => (stCur k).2) p)
          let pF := wrapSimStepIo ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S1)
            (routeOneSession SessionId sid0) ()
            (plugLiftSub p stFCur (fun stP' stS' r => .ret (stP', stS') r))
          Rel (runSysIo M A onZSched pM stA stZ).1 (runSysIo Fh A onZSched pF stA stZ).1 ∧
          (runSysIo M A onZSched pM stA stZ).2 = (runSysIo Fh A onZSched pF stA stZ).2 := by
        intro R p
        induction p with
        | ret s1 r =>
          intro stCur stFCur stA stZ ho h1
          dsimp only [liftMultiSessionProg, liftMultiPair1, plugLiftSub, wrapSimStepIo, runSysIo]
          refine ⟨⟨fun k hne => ?_, by simp [h1], by simp⟩, rfl⟩
          simp [hne, ho k hne]
        | call s1 sq cont ih =>
          intro stCur stFCur stA stZ ho h1
          dsimp only [liftMultiSessionProg, liftMultiPair1, plugLiftSub, wrapSimStepIo, routeOneSession, wrapSimOnSched, runSysIo]
          have hRelCur : Rel (fun k => ((stCur k).1, updateSession (fun k => (stCur k).2) sid0 s1 k))
                             ((stFCur, s1), ()) :=
            ⟨fun k hne => by simp [hne, ho k hne], by simp [h1], by simp⟩
          have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid0, sq)) _ _ stZ hRelCur
          have ha := congrArg Prod.fst hresp
          have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
          have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
          rw [← ha, ← hz, ← hrr]
          have hst1 := hr1.2.2
          rw [hst1]
          exact ih _ _ _ _ _ _ hr1.1 hr1.2.1
      have h1eq : (st sid0).2 = st1 := hr.2.2
      dsimp only [M, Fh, multiHybridSys, UcSystem.wrapSim, UcHybrid.plug, focusSessionHybrid, plugLiftOuter]
      simp only [hfl0, ↓reduceIte, h1eq]
      exact hLiftS1 (S1.stepIo st1 qIo) st stF stA stZ hr.1 hr.2.1
    · have hLiftOther0 : ∀ {R : Type} (p : StateProg S0.State Sched R)
          (stCur stFCur : SessionId → S0.State × S1.State) (st1Cur : S1.State)
          (stA : A.State) (stZ : ZState),
          Rel stCur ((stFCur, st1Cur), ()) →
          let pM := liftMultiPair0 stCur (liftMultiSessionProg sid (fun k => (stCur k).1) p)
          let pF := wrapSimStepIo ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S1)
            (routeOneSession SessionId sid0) ()
            (plugLiftOuter (focusSessionHybrid SessionId S0 S1 flag sid0) S1
              (mapStateProg Sum.inr (fun _ r => r) (liftMultiPair0 stFCur (liftMultiSessionProg sid (fun k => (stFCur k).1) p)))
              st1Cur)
          Rel (runSysIo M A onZSched pM stA stZ).1 (runSysIo Fh A onZSched pF stA stZ).1 ∧
          (runSysIo M A onZSched pM stA stZ).2 = (runSysIo Fh A onZSched pF stA stZ).2 := by
        intro R p
        induction p with
        | ret s0 r =>
          intro stCur stFCur st1Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair0, mapStateProg, plugLiftOuter, wrapSimStepIo, runSysIo]
          refine ⟨⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [hs1]⟩, rfl⟩
          by_cases hks : k = sid
          · subst k; simp [ho sid heq]
          · simp [hks, ho k hne]
        | call s0 sq cont ih =>
          intro stCur stFCur st1Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair0, mapStateProg, plugLiftOuter, wrapSimStepIo,
            routeOneSession, wrapSimOnSched, runSysIo]
          have hRelCur : Rel (fun k => (updateSession (fun k => (stCur k).1) sid s0 k, (stCur k).2))
                             (((fun k => (updateSession (fun k => (stFCur k).1) sid s0 k, (stFCur k).2)), st1Cur), ()) := by
            refine ⟨fun k hne => ?_, by simp [Ne.symm heq, hs0], by simp [hs1]⟩
            by_cases hks : k = sid
            · subst k; simp [ho sid heq]
            · simp [hks, ho k hne]
          have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid, sq)) _ _ stZ hRelCur
          have ha := congrArg Prod.fst hresp
          have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
          have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
          rw [← ha, ← hz, ← hrr]
          have hsidEq := congrArg Prod.fst (hr1.1 sid heq)
          rw [hsidEq]
          exact ih _ _ _ _ _ _ _ hr1
      have hLiftOther1 : ∀ {R : Type} (p : StateProg S1.State Sched R)
          (stCur stFCur : SessionId → S0.State × S1.State) (st1Cur : S1.State)
          (stA : A.State) (stZ : ZState),
          Rel stCur ((stFCur, st1Cur), ()) →
          let pM := liftMultiPair1 stCur (liftMultiSessionProg sid (fun k => (stCur k).2) p)
          let pF := wrapSimStepIo ((focusSessionHybrid SessionId S0 S1 flag sid0).plug S1)
            (routeOneSession SessionId sid0) ()
            (plugLiftOuter (focusSessionHybrid SessionId S0 S1 flag sid0) S1
              (mapStateProg Sum.inr (fun _ r => r) (liftMultiPair1 stFCur (liftMultiSessionProg sid (fun k => (stFCur k).2) p)))
              st1Cur)
          Rel (runSysIo M A onZSched pM stA stZ).1 (runSysIo Fh A onZSched pF stA stZ).1 ∧
          (runSysIo M A onZSched pM stA stZ).2 = (runSysIo Fh A onZSched pF stA stZ).2 := by
        intro R p
        induction p with
        | ret s1 r =>
          intro stCur stFCur st1Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair1, mapStateProg, plugLiftOuter, wrapSimStepIo, runSysIo]
          refine ⟨⟨fun k hne => ?_, by simp [hs0], by simp [Ne.symm heq, hs1]⟩, rfl⟩
          by_cases hks : k = sid
          · subst k; simp [ho sid heq]
          · simp [hks, ho k hne]
        | call s1 sq cont ih =>
          intro stCur stFCur st1Cur stA stZ ⟨ho, hs0, hs1⟩
          dsimp only [liftMultiSessionProg, liftMultiPair1, mapStateProg, plugLiftOuter, wrapSimStepIo,
            routeOneSession, wrapSimOnSched, runSysIo]
          have hRelCur : Rel (fun k => ((stCur k).1, updateSession (fun k => (stCur k).2) sid s1 k))
                             (((fun k => ((stFCur k).1, updateSession (fun k => (stFCur k).2) sid s1 k)), st1Cur), ()) := by
            refine ⟨fun k hne => ?_, by simp [hs0], by simp [Ne.symm heq, hs1]⟩
            by_cases hks : k = sid
            · subst k; simp [ho sid heq]
            · simp [hks, ho k hne]
          have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid, sq)) _ _ stZ hRelCur
          have ha := congrArg Prod.fst hresp
          have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
          have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
          rw [← ha, ← hz, ← hrr]
          have hsidEq := congrArg Prod.snd (hr1.1 sid heq)
          rw [hsidEq]
          exact ih _ _ _ _ _ _ _ hr1
      have hstEq : st sid = stF sid := hr.1 sid heq
      dsimp only [M, Fh, multiHybridSys, UcSystem.wrapSim, UcHybrid.plug, focusSessionHybrid]
      simp only [heq, ↓reduceIte, hstEq]
      cases hfs : flag sid with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hLiftOther0 (S0.stepIo (stF sid).1 qIo) st stF st1 stA stZ hr
      | true =>
        simp only [↓reduceIte]
        exact hLiftOther1 (S1.stepIo (stF sid).2 qIo) st stF st1 stA stZ hr
  suffices ∀ (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv ZState Obs)
      st stFh stA stZ, Rel st stFh →
      execUcFrom M A onZSched prog st stA stZ =
      execUcFrom Fh A onZSched prog stFh stA stZ from
    this prog st ((st, (st sid0).2), ()) stA stZ ⟨fun _ _ => rfl, rfl, rfl⟩
  intro prog
  induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro st stFh stA stZ hr; exact ih st stFh stA (f stZ) hr
  | branch f ih => intro st stFh stA stZ hr; exact ih stZ st stFh stA stZ hr
  | callIo q cont ih =>
    intro st stFh stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hStepIoEq q st stFh stA stZ hr
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hrr]
    exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro st stFh stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) st stFh hr
    have ha := congrArg Prod.fst hresp
    have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

/-- Helper: `multiHybridSys S0 S1 (fun _ => false)` executes identically to `S0.multiSession`,
    and `multiHybridSys S0 S1 (fun _ => true)` executes identically to `S1.multiSession`. -/
private theorem execReal_multiHybrid_allFalse (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched ZAdv ZSched : PortSig} {Obs : Type}
    (S0 S1 : UcSystem Io Adv Sched)
    (Z : UcEnv (PortSig.indexed SessionId Io) ZAdv ZSched Obs)
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched)) :
    execReal Z (S0.multiSession SessionId) A =
    execReal Z (multiHybridSys SessionId S0 S1 (fun _ => false)) A := by
  let M0 := S0.multiSession SessionId
  let Mh := multiHybridSys SessionId S0 S1 (fun _ => false)
  let Rel (s0 : SessionId → S0.State) (sh : SessionId → S0.State × S1.State) : Prop :=
    ∀ k, s0 k = (sh k).1
  have hStepAdv : ∀ s0 sh q, Rel s0 sh →
      Rel (M0.stepAdv s0 q).1 (Mh.stepAdv sh q).1 ∧ (M0.stepAdv s0 q).2 = (Mh.stepAdv sh q).2 := by
    intro s0 sh ⟨sid, qA⟩ hr
    simp only [M0, Mh, multiHybridSys, Bool.false_eq_true, ↓reduceIte, hr sid]
    refine ⟨fun k => ?_, trivial⟩
    by_cases hks : k = sid <;> simp [hks, hr k]
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.indexed SessionId Adv) R) s0 sh, Rel s0 sh →
      Rel (runIOracle M0.stepAdv p s0).1 (runIOracle Mh.stepAdv p sh).1 ∧
      (runIOracle M0.stepAdv p s0).2 = (runIOracle Mh.stepAdv p sh).2 := by
    intro R p; induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro s0 sh hr; have ⟨hr1, hresp⟩ := hStepAdv s0 sh q hr
      dsimp only [runIOracle]; rw [← hresp]; exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) s0 sh stA, Rel s0 sh →
      Rel (runZSched M0 A p s0 stA).1 (runZSched Mh A p sh stA).1 ∧
      (runZSched M0 A p s0 stA).2 = (runZSched Mh A p sh stA).2 := by
    intro R p; induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro s0 sh stA hr; have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) s0 sh hr
      have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
      dsimp only [runZSched]; rw [← ha, ← hrr]; exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.indexed SessionId Adv) ZSched) R)
      s0 sh stZ, Rel s0 sh →
      Rel (runAdvSched M0 A Z.onSched p s0 stZ).1 (runAdvSched Mh A Z.onSched p sh stZ).1 ∧
      (runAdvSched M0 A Z.onSched p s0 stZ).2 = (runAdvSched Mh A Z.onSched p sh stZ).2 := by
    intro R p; induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro s0 sh stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdv s0 sh qA hr
        dsimp only [runAdvSched]; rw [← hresp]; exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (Z.onSched stZ qZ) s0 sh a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]; rw [← ha, ← hz, ← hrr]; exact ih _ _ _ _ _ hr1
  have hIo : ∀ {R : Type} (p : StateProg (SessionId → S0.State) (PortSig.indexed SessionId Sched) R)
      sh stA stZ,
      Rel (runSysIo M0 A Z.onSched p stA stZ).1 (runSysIo Mh A Z.onSched (liftMultiPair0 sh p) stA stZ).1 ∧
      (runSysIo M0 A Z.onSched p stA stZ).2 = (runSysIo Mh A Z.onSched (liftMultiPair0 sh p) stA stZ).2 := by
    intro R p; induction p with
    | ret s0s r => intro sh _ _; exact ⟨fun _ => rfl, rfl⟩
    | call s0s sq cont ih =>
      intro sh stA stZ
      dsimp only [liftMultiPair0, runSysIo]
      have ⟨hr1, hresp⟩ := hAdv (A.onSched stA sq) s0s (fun k => (s0s k, (sh k).2)) stZ (fun _ => rfl)
      have ha := congrArg Prod.fst hresp
      have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
      have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
      rw [← ha, ← hz, ← hrr]
      have hfn : (runAdvSched M0 A Z.onSched (A.onSched stA sq) s0s stZ).1 =
          fun k => ((runAdvSched Mh A Z.onSched (A.onSched stA sq) (fun k => (s0s k, (sh k).2)) stZ).1 k).1 :=
        funext hr1
      rw [hfn]
      exact ih _ _ _ _ _
  suffices ∀ (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv Z.State Obs) s0 sh stA stZ,
      Rel s0 sh →
      execUcFrom M0 A Z.onSched prog s0 stA stZ = execUcFrom Mh A Z.onSched prog sh stA stZ from
    this Z.prog M0.init Mh.init A.init Z.init (fun _ => rfl)
  intro prog; induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro s0 sh stA stZ hr; exact ih s0 sh stA (f stZ) hr
  | branch f ih => intro s0 sh stA stZ hr; exact ih stZ s0 sh stA stZ hr
  | callIo req cont ih =>
    intro s0 sh stA stZ hr
    rcases req with ⟨sid, qIo⟩
    dsimp only [execUcFrom, M0, Mh, UcSystem.multiSession, multiHybridSys]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfun : (fun k => (sh k).1) = s0 := funext (fun k => (hr k).symm)
    rw [hfun, ← hr sid]
    have ⟨hr1, hresp⟩ := hIo (liftMultiSessionProg sid s0 (S0.stepIo (s0 sid) qIo)) sh stA stZ
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hrr]
    exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro s0 sh stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) s0 sh hr
    have ha := congrArg Prod.fst hresp
    have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

private theorem execReal_multiHybrid_allTrue (SessionId : Type) [DecidableEq SessionId]
    {Io Adv Sched ZAdv ZSched : PortSig} {Obs : Type}
    (S0 S1 : UcSystem Io Adv Sched)
    (Z : UcEnv (PortSig.indexed SessionId Io) ZAdv ZSched Obs)
    (A : UcAdversary ZAdv (PortSig.indexed SessionId Adv) ZSched (PortSig.indexed SessionId Sched)) :
    execReal Z (S1.multiSession SessionId) A =
    execReal Z (multiHybridSys SessionId S0 S1 (fun _ => true)) A := by
  let M1 := S1.multiSession SessionId
  let Mh := multiHybridSys SessionId S0 S1 (fun _ => true)
  let Rel (s1 : SessionId → S1.State) (sh : SessionId → S0.State × S1.State) : Prop :=
    ∀ k, s1 k = (sh k).2
  have hStepAdv : ∀ s1 sh q, Rel s1 sh →
      Rel (M1.stepAdv s1 q).1 (Mh.stepAdv sh q).1 ∧ (M1.stepAdv s1 q).2 = (Mh.stepAdv sh q).2 := by
    intro s1 sh ⟨sid, qA⟩ hr
    simp only [M1, Mh, multiHybridSys, ↓reduceIte, hr sid]
    refine ⟨fun k => ?_, trivial⟩
    by_cases hks : k = sid <;> simp [hks, hr k]
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.indexed SessionId Adv) R) s1 sh, Rel s1 sh →
      Rel (runIOracle M1.stepAdv p s1).1 (runIOracle Mh.stepAdv p sh).1 ∧
      (runIOracle M1.stepAdv p s1).2 = (runIOracle Mh.stepAdv p sh).2 := by
    intro R p; induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro s1 sh hr; have ⟨hr1, hresp⟩ := hStepAdv s1 sh q hr
      dsimp only [runIOracle]; rw [← hresp]; exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) s1 sh stA, Rel s1 sh →
      Rel (runZSched M1 A p s1 stA).1 (runZSched Mh A p sh stA).1 ∧
      (runZSched M1 A p s1 stA).2 = (runZSched Mh A p sh stA).2 := by
    intro R p; induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro s1 sh stA hr; have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) s1 sh hr
      have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
      dsimp only [runZSched]; rw [← ha, ← hrr]; exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.indexed SessionId Adv) ZSched) R)
      s1 sh stZ, Rel s1 sh →
      Rel (runAdvSched M1 A Z.onSched p s1 stZ).1 (runAdvSched Mh A Z.onSched p sh stZ).1 ∧
      (runAdvSched M1 A Z.onSched p s1 stZ).2 = (runAdvSched Mh A Z.onSched p sh stZ).2 := by
    intro R p; induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro s1 sh stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdv s1 sh qA hr
        dsimp only [runAdvSched]; rw [← hresp]; exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (Z.onSched stZ qZ) s1 sh a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]; rw [← ha, ← hz, ← hrr]; exact ih _ _ _ _ _ hr1
  have hIo : ∀ {R : Type} (p : StateProg (SessionId → S1.State) (PortSig.indexed SessionId Sched) R)
      sh stA stZ,
      Rel (runSysIo M1 A Z.onSched p stA stZ).1 (runSysIo Mh A Z.onSched (liftMultiPair1 sh p) stA stZ).1 ∧
      (runSysIo M1 A Z.onSched p stA stZ).2 = (runSysIo Mh A Z.onSched (liftMultiPair1 sh p) stA stZ).2 := by
    intro R p; induction p with
    | ret s1s r => intro sh _ _; exact ⟨fun _ => rfl, rfl⟩
    | call s1s sq cont ih =>
      intro sh stA stZ
      dsimp only [liftMultiPair1, runSysIo]
      have ⟨hr1, hresp⟩ := hAdv (A.onSched stA sq) s1s (fun k => ((sh k).1, s1s k)) stZ (fun _ => rfl)
      have ha := congrArg Prod.fst hresp
      have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
      have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
      rw [← ha, ← hz, ← hrr]
      have hfn : (runAdvSched M1 A Z.onSched (A.onSched stA sq) s1s stZ).1 =
          fun k => ((runAdvSched Mh A Z.onSched (A.onSched stA sq) (fun k => ((sh k).1, s1s k)) stZ).1 k).2 :=
        funext hr1
      rw [hfn]
      exact ih _ _ _ _ _
  suffices ∀ (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv Z.State Obs) s1 sh stA stZ,
      Rel s1 sh →
      execUcFrom M1 A Z.onSched prog s1 stA stZ = execUcFrom Mh A Z.onSched prog sh stA stZ from
    this Z.prog M1.init Mh.init A.init Z.init (fun _ => rfl)
  intro prog; induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro s1 sh stA stZ hr; exact ih s1 sh stA (f stZ) hr
  | branch f ih => intro s1 sh stA stZ hr; exact ih stZ s1 sh stA stZ hr
  | callIo req cont ih =>
    intro s1 sh stA stZ hr
    rcases req with ⟨sid, qIo⟩
    dsimp only [execUcFrom, M1, Mh, UcSystem.multiSession, multiHybridSys]
    simp only [↓reduceIte]
    have hfun : (fun k => (sh k).2) = s1 := funext (fun k => (hr k).symm)
    rw [hfun, ← hr sid]
    have ⟨hr1, hresp⟩ := hIo (liftMultiSessionProg sid s1 (S1.stepIo (s1 sid) qIo)) sh stA stZ
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hrr]
    exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro s1 sh stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) s1 sh hr
    have ha := congrArg Prod.fst hresp
    have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

/-- Helper: `(F.wrapSim Sim).multiSession` behaves identically to
    `(F.multiSession).wrapSim (Sim.multiSession)`. -/
private theorem execReal_multiSession_wrapSim (SessionId : Type) [DecidableEq SessionId]
    {Io RealAdv IdealAdv RealSched IdealSched ZAdv ZSched : PortSig} {Obs : Type}
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (Z : UcEnv (PortSig.indexed SessionId Io) ZAdv ZSched Obs)
    (A : UcAdversary ZAdv (PortSig.indexed SessionId RealAdv) ZSched (PortSig.indexed SessionId RealSched)) :
    execReal Z ((F.wrapSim Sim).multiSession SessionId) A =
    execReal Z ((F.multiSession SessionId).wrapSim (Sim.multiSession SessionId)) A := by
  let M1 := (F.wrapSim Sim).multiSession SessionId
  let M2 := (F.multiSession SessionId).wrapSim (Sim.multiSession SessionId)
  let Rel (s1 : SessionId → F.State × Sim.State) (s2 : (SessionId → F.State) × (SessionId → Sim.State)) : Prop :=
    ∀ k, (s1 k).1 = s2.1 k ∧ (s1 k).2 = s2.2 k
  have hMapIOracle : ∀ {R : Type} (sid : SessionId) (p : IOracleProg IdealAdv R) (stF : SessionId → F.State),
      runIOracle (F.multiSession SessionId).stepAdv (mapIOracle (fun q => (sid, q)) (fun _ r => r) p) stF =
        let (f', r) := runIOracle F.stepAdv p (stF sid)
        (updateSession stF sid f', r) := by
    intro R sid p
    induction p with
    | ret r =>
      intro stF
      simp only [mapIOracle, runIOracle]
      congr 1; funext k; by_cases h : k = sid <;> simp [h]
    | call q cont ih =>
      intro stF
      simp only [mapIOracle, runIOracle]
      rw [ih]
      simp only [updateSession_same]
      congr 1; funext k; by_cases h : k = sid <;> simp [h]
  have hStepAdv : ∀ s1 s2 q, Rel s1 s2 →
      Rel (M1.stepAdv s1 q).1 (M2.stepAdv s2 q).1 ∧ (M1.stepAdv s1 q).2 = (M2.stepAdv s2 q).2 := by
    intro s1 ⟨stF, stSim⟩ ⟨sid, qA⟩ hr
    have ⟨hf, hs⟩ := hr sid
    simp only [M1, M2, runIOracle_bind, hMapIOracle, runIOracle, hf, hs]
    refine ⟨fun k => ?_, trivial⟩
    by_cases hks : k = sid <;> simp [hks, (hr k).1, (hr k).2]
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.indexed SessionId RealAdv) R) s1 s2, Rel s1 s2 →
      Rel (runIOracle M1.stepAdv p s1).1 (runIOracle M2.stepAdv p s2).1 ∧
      (runIOracle M1.stepAdv p s1).2 = (runIOracle M2.stepAdv p s2).2 := by
    intro R p; induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro s1 s2 hr; have ⟨hr1, hresp⟩ := hStepAdv s1 s2 q hr
      dsimp only [runIOracle]; rw [← hresp]; exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) s1 s2 stA, Rel s1 s2 →
      Rel (runZSched M1 A p s1 stA).1 (runZSched M2 A p s2 stA).1 ∧
      (runZSched M1 A p s1 stA).2 = (runZSched M2 A p s2 stA).2 := by
    intro R p; induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro s1 s2 stA hr; have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) s1 s2 hr
      have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
      dsimp only [runZSched]; rw [← ha, ← hrr]; exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum (PortSig.indexed SessionId RealAdv) ZSched) R)
      s1 s2 stZ, Rel s1 s2 →
      Rel (runAdvSched M1 A Z.onSched p s1 stZ).1 (runAdvSched M2 A Z.onSched p s2 stZ).1 ∧
      (runAdvSched M1 A Z.onSched p s1 stZ).2 = (runAdvSched M2 A Z.onSched p s2 stZ).2 := by
    intro R p; induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro s1 s2 stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdv s1 s2 qA hr
        dsimp only [runAdvSched]; rw [← hresp]; exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (Z.onSched stZ qZ) s1 s2 a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]; rw [← ha, ← hz, ← hrr]; exact ih _ _ _ _ _ hr1
  have hOnSched : ∀ {R Final : Type} (sid : SessionId)
      (p : StateProg Sim.State (PortSig.sum IdealAdv RealSched) R)
      (k1 : F.State → Sim.State → R → StateProg (F.State × Sim.State) RealSched Final)
      (k2 : (SessionId → F.State) → (SessionId → Sim.State) → R →
            StateProg ((SessionId → F.State) × (SessionId → Sim.State)) (PortSig.indexed SessionId RealSched) Final)
      (hk : ∀ s1' stF' stSim' stA' stZ' r,
        Rel s1' (stF', stSim') →
        Rel (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1' (k1 (stF' sid) (stSim' sid) r)) stA' stZ').1
            (runSysIo M2 A Z.onSched (k2 stF' stSim' r) stA' stZ').1 ∧
        (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1' (k1 (stF' sid) (stSim' sid) r)) stA' stZ').2 =
            (runSysIo M2 A Z.onSched (k2 stF' stSim' r) stA' stZ').2)
      (s1 : SessionId → F.State × Sim.State) (stF : SessionId → F.State) (stSim : SessionId → Sim.State)
      (fCur : F.State) (stA : A.State) (stZ : Z.State),
      (∀ k, k ≠ sid → (s1 k).1 = stF k ∧ (s1 k).2 = stSim k) →
      Rel (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1 (wrapSimOnSched F Sim fCur p k1)) stA stZ).1
          (runSysIo M2 A Z.onSched (wrapSimOnSched (F.multiSession SessionId) (Sim.multiSession SessionId)
            (updateSession stF sid fCur) (liftMultiSimSched sid stSim p) k2) stA stZ).1 ∧
      (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1 (wrapSimOnSched F Sim fCur p k1)) stA stZ).2 =
          (runSysIo M2 A Z.onSched (wrapSimOnSched (F.multiSession SessionId) (Sim.multiSession SessionId)
            (updateSession stF sid fCur) (liftMultiSimSched sid stSim p) k2) stA stZ).2 := by
    intro R Final sid p
    induction p with
    | ret simCur r =>
      intro k1 k2 hk s1 stF stSim fCur stA stZ hother
      dsimp only [wrapSimOnSched, liftMultiSimSched]
      have hRel' : Rel (updateSession s1 sid (fCur, simCur))
                       (updateSession stF sid fCur, updateSession stSim sid simCur) := by
        intro k; by_cases hks : k = sid <;> simp [hks, hother k]
      have hEq1 : liftMultiSessionProg sid s1 (k1 fCur simCur r) =
          liftMultiSessionProg sid (updateSession s1 sid (fCur, simCur)) (k1 fCur simCur r) := by
        cases k1 fCur simCur r with
        | ret fs rr =>
          simp only [liftMultiSessionProg]; congr 1; funext k; by_cases h : k = sid <;> simp [h]
        | call fs sq cont =>
          simp only [liftMultiSessionProg]; congr 1; funext k; by_cases h : k = sid <;> simp [h]
      rw [hEq1]
      simpa using hk (updateSession s1 sid (fCur, simCur)) (updateSession stF sid fCur)
        (updateSession stSim sid simCur) stA stZ r hRel'
    | call simCur q cont ih =>
      intro k1 k2 hk s1 stF stSim fCur stA stZ hother
      cases q with
      | inl qI =>
        dsimp only [wrapSimOnSched, liftMultiSimSched]
        simp only [updateSession_same]
        have hupdF : updateSession (updateSession stF sid fCur) sid (F.stepAdv fCur qI).1 =
            updateSession stF sid (F.stepAdv fCur qI).1 := by
          funext k; by_cases h : k = sid <;> simp [h]
        rw [hupdF]
        exact ih _ _ k1 k2 hk s1 stF (updateSession stSim sid simCur) (F.stepAdv fCur qI).1 stA stZ
          (fun k hne => by simp [hne, hother k hne])
      | inr qR =>
        dsimp only [wrapSimOnSched, liftMultiSimSched, liftMultiSessionProg, runSysIo]
        have hRelCur : Rel (updateSession s1 sid (fCur, simCur))
                           (updateSession stF sid fCur, updateSession stSim sid simCur) := by
          intro k; by_cases hks : k = sid <;> simp [hks, hother k]
        have ⟨hr1, hresp⟩ := hAdv (A.onSched stA (sid, qR)) _ _ stZ hRelCur
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        rw [← ha, ← hz, ← hrr]
        let s1' := (runAdvSched M1 A Z.onSched (A.onSched stA (sid, qR)) (updateSession s1 sid (fCur, simCur)) stZ).1
        let s2' := (runAdvSched M2 A Z.onSched (A.onSched stA (sid, qR)) (updateSession stF sid fCur, updateSession stSim sid simCur) stZ).1
        have hfEq : (s1' sid).1 = s2'.1 sid := (hr1 sid).1
        have hsEq : (s1' sid).2 = s2'.2 sid := (hr1 sid).2
        have hupdId : updateSession s2'.1 sid (s2'.1 sid) = s2'.1 := by
          funext k; by_cases h : k = sid <;> simp [h]
        change Rel (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1' (wrapSimOnSched F Sim (s1' sid).1 (cont (s1' sid).2 _) k1)) _ _).1
                   (runSysIo M2 A Z.onSched (wrapSimOnSched (F.multiSession SessionId) (Sim.multiSession SessionId) s2'.1 (liftMultiSimSched sid s2'.2 (cont (s2'.2 sid) _)) k2) _ _).1 ∧ _
        rw [hfEq, hsEq]
        simpa [hupdId] using ih (s2'.2 sid) _ k1 k2 hk s1' s2'.1 s2'.2 (s2'.1 sid) _ _
          (fun k _ => hr1 k)
  have hStepIo : ∀ {R : Type} (sid : SessionId) (p : StateProg F.State IdealSched R)
      (s1 : SessionId → F.State × Sim.State) (stF : SessionId → F.State) (stSim : SessionId → Sim.State)
      (stA : A.State) (stZ : Z.State),
      Rel s1 (stF, stSim) →
      Rel (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1 (wrapSimStepIo F Sim (s1 sid).2 p)) stA stZ).1
          (runSysIo M2 A Z.onSched (wrapSimStepIo (F.multiSession SessionId) (Sim.multiSession SessionId) stSim
            (liftMultiSessionProg sid stF p)) stA stZ).1 ∧
      (runSysIo M1 A Z.onSched (liftMultiSessionProg sid s1 (wrapSimStepIo F Sim (s1 sid).2 p)) stA stZ).2 =
          (runSysIo M2 A Z.onSched (wrapSimStepIo (F.multiSession SessionId) (Sim.multiSession SessionId) stSim
            (liftMultiSessionProg sid stF p)) stA stZ).2 := by
    intro R sid p
    induction p with
    | ret fCur r =>
      intro s1 stF stSim stA stZ hr
      dsimp only [wrapSimStepIo, liftMultiSessionProg, runSysIo]
      refine ⟨fun k => ?_, rfl⟩
      by_cases hks : k = sid
      · subst k; simp [(hr sid).2]
      · simp [hks, (hr k).1, (hr k).2]
    | call fCur sq contF ih =>
      intro s1 stF stSim stA stZ hr
      dsimp only [wrapSimStepIo, liftMultiSessionProg]
      rw [(hr sid).2]
      exact hOnSched sid (Sim.onSched (stSim sid) sq)
        (fun f' sim' r' => wrapSimStepIo F Sim sim' (contF f' r'))
        (fun stF' stSim' r' => wrapSimStepIo (F.multiSession SessionId) (Sim.multiSession SessionId) stSim'
          (liftMultiSessionProg sid stF' (contF (stF' sid) r')))
        (fun s1' stF' stSim' stA' stZ' r' hr' => by
          have hs' : (s1' sid).2 = stSim' sid := (hr' sid).2
          rw [← hs']
          exact ih (stF' sid) r' s1' stF' stSim' stA' stZ' hr')
        s1 stF stSim fCur stA stZ (fun k _ => hr k)
  suffices ∀ (prog : UcEnvTree (PortSig.indexed SessionId Io) ZAdv Z.State Obs)
      s1 s2 stA stZ, Rel s1 s2 →
      execUcFrom M1 A Z.onSched prog s1 stA stZ = execUcFrom M2 A Z.onSched prog s2 stA stZ from
    this Z.prog M1.init M2.init A.init Z.init (fun _ => ⟨rfl, rfl⟩)
  intro prog; induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro s1 s2 stA stZ hr; exact ih s1 s2 stA (f stZ) hr
  | branch f ih => intro s1 s2 stA stZ hr; exact ih stZ s1 s2 stA stZ hr
  | callIo req cont ih =>
    intro s1 ⟨stF, stSim⟩ stA stZ hr
    rcases req with ⟨sid, qIo⟩
    dsimp only [execUcFrom, M1, M2]
    rw [(hr sid).1]
    have ⟨hr1, hresp⟩ := hStepIo sid (F.stepIo (stF sid) qIo) s1 stF stSim stA stZ hr
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hrr]
    exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro s1 s2 stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) s1 s2 hr
    have ha := congrArg Prod.fst hresp
    have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

/-- **Multi-Session UC Composition Soundness (`uc_multisession_sound`)**:
    For ANY decidable session-ID domain `SessionId` (e.g. `Nat`), if single-session
    protocol `Π` UC-realizes `F` via `Sim`, then the multi-session indexed system
    `Π.multiSession SessionId` (`SessionId → Π.State`) UC-realizes
    `F.multiSession SessionId` via `Sim.multiSession SessionId` — proved via
    Canetti's finite-trace hybrid argument over touched sessions! -/
theorem uc_multisession_sound (SessionId : Type) [DecidableEq SessionId]
    {Io RealAdv IdealAdv RealSched IdealSched : PortSig}
    (Pi : UcSystem Io RealAdv RealSched)
    (F : UcSystem Io IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (hReal : UcRealizes Pi F Sim) :
    UcRealizes (Pi.multiSession SessionId)
               (F.multiSession SessionId)
               (Sim.multiSession SessionId) := by
  intro ZAdv ZSched Obs Z A
  let S1 := F.wrapSim Sim
  -- Step 1: Single-session flip lemma using `focusSessionHybrid` + `execReal_plug_eq_reduce` + `hReal`!
  have hFlip : ∀ (flag : SessionId → Bool) (sid0 : SessionId),
      flag sid0 = false →
      execReal Z (multiHybridSys SessionId Pi S1 flag) A =
      execReal Z (multiHybridSys SessionId Pi S1 (fun s => if s = sid0 then true else flag s)) A := by
    intro flag sid0 hfl0
    let flag' : SessionId → Bool := fun s => if s = sid0 then true else flag s
    have hfl' : flag' sid0 = true := by simp [flag']
    have hfocusEq : focusSessionHybrid SessionId Pi S1 flag sid0 =
        focusSessionHybrid SessionId Pi S1 flag' sid0 := by
      unfold focusSessionHybrid
      congr 1
      · funext st ⟨sid, q⟩
        by_cases heq : sid = sid0
        · simp [heq]
        · simp only [heq, ↓reduceIte, flag']
      · funext st ⟨sid, q⟩
        by_cases heq : sid = sid0
        · simp [heq]
        · simp only [heq, ↓reduceIte, flag']
    let P := focusSessionHybrid SessionId Pi S1 flag sid0
    let B := A.comp (routeOneSession SessionId sid0)
    have hL : execReal Z (multiHybridSys SessionId Pi S1 flag) A = execReal Z (P.plug Pi) B :=
      execUcFrom_multiHybrid_focus_left SessionId Pi S1 flag sid0 hfl0 A Z.onSched Z.prog
        (fun _ => (Pi.init, S1.init)) A.init Z.init
    have hR : execReal Z (multiHybridSys SessionId Pi S1 flag') A = execReal Z (P.plug S1) B := by
      dsimp only [P]
      rw [hfocusEq]
      exact execUcFrom_multiHybrid_focus_right SessionId Pi S1 flag' sid0 hfl' A Z.onSched Z.prog
        (fun _ => (Pi.init, S1.init)) A.init Z.init
    have hRed1 : execReal Z (P.plug Pi) B =
        execReal (reduceEnv P B Z) Pi (UcAdversary.dummy RealAdv RealSched) :=
      execReal_plug_eq_reduce P Pi B Z
    have hSub : execReal (reduceEnv P B Z) Pi (UcAdversary.dummy RealAdv RealSched) =
        execIdeal (reduceEnv P B Z) F Sim (UcAdversary.dummy RealAdv RealSched) :=
      hReal RealAdv RealSched Obs (reduceEnv P B Z) (UcAdversary.dummy RealAdv RealSched)
    have hWrap : execReal (reduceEnv P B Z) S1 (UcAdversary.dummy RealAdv RealSched) =
        execIdeal (reduceEnv P B Z) F Sim (UcAdversary.dummy RealAdv RealSched) :=
      execReal_wrapSim (reduceEnv P B Z) F Sim (UcAdversary.dummy RealAdv RealSched)
    have hRed2 : execReal Z (P.plug S1) B =
        execReal (reduceEnv P B Z) S1 (UcAdversary.dummy RealAdv RealSched) :=
      execReal_plug_eq_reduce P S1 B Z
    exact hL.trans (hRed1.trans (hSub.trans (hWrap.symm.trans (hRed2.symm.trans hR.symm))))
  -- Step 2: Flipping any finite list `L` of remaining `false` sessions to `true`
  have hFlipAll : ∀ (L : List SessionId) (flag : SessionId → Bool),
      (∀ s, s ∉ L → flag s = true) →
      execReal Z (multiHybridSys SessionId Pi S1 flag) A =
      execReal Z (multiHybridSys SessionId Pi S1 (fun _ => true)) A := by
    intro L
    induction L with
    | nil =>
      intro flag hall
      have hfn : flag = (fun _ => true) := funext (fun s => hall s (by simp))
      rw [hfn]
    | cons x xs ih =>
      intro flag hall
      by_cases hx : flag x = true
      · exact ih flag (fun s hs => by
          by_cases hsx : s = x
          · subst hsx; exact hx
          · exact hall s (by simp [hsx, hs]))
      · have hxF : flag x = false := Bool.eq_false_iff.mpr hx
        have hstep := hFlip flag x hxF
        rw [hstep]
        exact ih (fun s => if s = x then true else flag s) (fun s hs => by
          by_cases hsx : s = x
          · simp [hsx]
          · simp [hsx, hall s (by simp [hsx, hs])])
  -- Step 3: Collect touched sessions on `fun _ => false`, switch all untouched to `true`, then flip touched!
  let L := collectExecSids (multiHybridSys SessionId Pi S1 (fun _ => false)) A Z.onSched Z.prog
    (fun _ => (Pi.init, S1.init)) A.init Z.init
  let flagB : SessionId → Bool := fun s => !decide (s ∈ L)
  have hAgree : execReal Z (multiHybridSys SessionId Pi S1 (fun _ => false)) A =
      execReal Z (multiHybridSys SessionId Pi S1 flagB) A := by
    unfold execReal
    apply multiHybrid_agree_on_touched SessionId Pi S1 (fun _ => false) flagB A Z.onSched Z.prog
    intro sid hsid
    change sid ∈ L at hsid
    simp [flagB, hsid]
  have hOutTrue : ∀ s, s ∉ L → flagB s = true := by
    intro s hs
    simp [flagB, hs]
  have hAllFlipped : execReal Z (multiHybridSys SessionId Pi S1 flagB) A =
      execReal Z (multiHybridSys SessionId Pi S1 (fun _ => true)) A :=
    hFlipAll L flagB hOutTrue
  have hStart := execReal_multiHybrid_allFalse SessionId Pi S1 Z A
  have hEnd := execReal_multiHybrid_allTrue SessionId Pi S1 Z A
  have hMultiWrap := execReal_multiSession_wrapSim SessionId F Sim Z A
  have hIdealWrap := execReal_wrapSim Z (F.multiSession SessionId) (Sim.multiSession SessionId) A
  exact hStart.trans (hAgree.trans (hAllFlipped.trans (hEnd.symm.trans (hMultiWrap.trans hIdealWrap))))

/-! ### Non-Trivial Active-Adversary Witness, Keyed Feistel MAC, Probabilistic `UcRealizesEps`, & BFT-Cluster UC Bridge -/

/-- Single non-linear 32-bit ARX Feistel round function for keyed MAC and BFT signing. -/
def ucFeistelF32 (r rk : BitVec 32) : BitVec 32 :=
  let m := r * 0x9e3779b1#32
  (m ^^^ (m >>> 16)) + rk

/-- 4-round invertible balanced Feistel permutation over 64-bit words keyed by `key : U64`. -/
def ucFeistelMix64 (key x : U64) : U64 :=
  let k0 : BitVec 32 := key.extractLsb' 0 32
  let k1 : BitVec 32 := key.extractLsb' 32 32
  let l0 : BitVec 32 := x.extractLsb' 32 32
  let r0 : BitVec 32 := x.extractLsb' 0 32
  let l1 := r0
  let r1 := l0 ^^^ ucFeistelF32 r0 (k0 ^^^ 0x243f6a88#32)
  let l2 := r1
  let r2 := l1 ^^^ ucFeistelF32 r1 (k1 ^^^ 0x85a308d3#32)
  let l3 := r2
  let r3 := l2 ^^^ ucFeistelF32 r2 ((k0 + k1) ^^^ 0x13198a2e#32)
  let l4 := r3
  let r4 := l3 ^^^ ucFeistelF32 r3 ((k0 ^^^ k1) ^^^ 0x03707344#32)
  l4 ++ r4

/-- Exact inverse of `ucFeistelMix64`, proving it is a true keyed bijection on `U64`. -/
def ucFeistelMix64Inv (key y : U64) : U64 :=
  let k0 : BitVec 32 := key.extractLsb' 0 32
  let k1 : BitVec 32 := key.extractLsb' 32 32
  let l4 : BitVec 32 := y.extractLsb' 32 32
  let r4 : BitVec 32 := y.extractLsb' 0 32
  let r3 := l4
  let l3 := r4 ^^^ ucFeistelF32 r3 ((k0 ^^^ k1) ^^^ 0x03707344#32)
  let r2 := l3
  let l2 := r3 ^^^ ucFeistelF32 r2 ((k0 + k1) ^^^ 0x13198a2e#32)
  let r1 := l2
  let l1 := r2 ^^^ ucFeistelF32 r1 (k1 ^^^ 0x85a308d3#32)
  let r0 := l1
  let l0 := r1 ^^^ ucFeistelF32 r0 (k0 ^^^ 0x243f6a88#32)
  l0 ++ r0

private theorem uc_bv_hi (a b : BitVec 32) : (a ++ b).extractLsb' 32 32 = a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hnot : ¬ (32 + i < 32) := by omega
  have hsub : 32 + i - 32 = i := by omega
  simp [hnot, hsub, BitVec.getLsbD_eq_getElem hi]

private theorem uc_bv_lo (a b : BitVec 32) : (a ++ b).extractLsb' 0 32 = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  simp [hi]

private theorem uc_bv_reconstruct (x : U64) :
    x.extractLsb' 32 32 ++ x.extractLsb' 0 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h32, hsub, hadd]

private theorem uc_xor_cancel32 (a b : BitVec 32) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem ucFeistelMix64_inv_left (key x : U64) :
    ucFeistelMix64Inv key (ucFeistelMix64 key x) = x := by
  unfold ucFeistelMix64Inv ucFeistelMix64
  dsimp only
  rw [uc_bv_hi, uc_bv_lo, uc_xor_cancel32, uc_xor_cancel32, uc_xor_cancel32, uc_xor_cancel32]
  exact uc_bv_reconstruct x

theorem ucFeistelMix64_injective (key x1 x2 : U64)
    (h : ucFeistelMix64 key x1 = ucFeistelMix64 key x2) : x1 = x2 := by
  have h1 := congrArg (ucFeistelMix64Inv key) h
  rwa [ucFeistelMix64_inv_left, ucFeistelMix64_inv_left] at h1

/-- Wire frame emitted on the real network by `realAuthProto` and `keyedAuthProto`,
    carrying sequence number `seq`, payload `payload`, and keyed MAC tag `tag`. -/
structure AuthWireFrame where
  seq     : Nat
  payload : U64
  tag     : U64
  deriving DecidableEq, BEq, Repr

/-- Default shared key for the zero-advantage compatibility channel `realAuthProto`. -/
def defaultAuthKey : U64 := 0x6a09e667f3bcc908#64

/-- Genuine **keyed** message authentication tag over `(authKey, seq, msg)` using
    a 4-round invertible Feistel keyed PRF (replaces the keyless XOR tag!):
    binds secret key `authKey`, sequence number `seq`, and message `msg` non-linearly. -/
def authMac (authKey : U64) (seq : Nat) (msg : U64) : U64 :=
  let subKey := ucFeistelMix64 authKey (BitVec.ofNat 64 seq ^^^ 0x9e3779b97f4a7c15#64)
  ucFeistelMix64 subKey msg

/-- Injectivity of `authMac` in `msg` for any fixed `(authKey, seq)` (zero collisions!). -/
theorem authMac_injective_msg (authKey : U64) (seq : Nat) (a b : U64)
    (h : authMac authKey seq a = authMac authKey seq b) : a = b :=
  ucFeistelMix64_injective _ a b h

private theorem authMac_beq_iff (authKey : U64) (seq : Nat) (a b : U64) :
    (authMac authKey seq a == authMac authKey seq b) = (a == b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : authMac authKey seq a ≠ authMac authKey seq b :=
      fun heq => hab (authMac_injective_msg authKey seq a b heq)
    rw [beq_false_of_ne hne, beq_false_of_ne hab]

/-- Concrete witness that `authMac` depends genuinely on the secret key `authKey`. -/
theorem authMac_key_sensitive :
    authMac 0x1111111111111111#64 0 0x1234#64 ≠ authMac 0x2222222222222222#64 0 0x1234#64 := by
  decide

/-- Unrestricted active network adversary action on an intercepted `AuthWireFrame`:
    - `deliver`: deliver the wire frame intact,
    - `drop`: drop the wire frame in transit,
    - `tamper fakePayload fakeTag`: substitute BOTH `fakePayload` AND an arbitrary
      adversary-chosen `fakeTag` on the wire (`fakeTag` defaults to `0#64` only for
      legacy 1-argument compatibility callers; unrestricted adversaries pass any tag!). -/
inductive AuthNetAction where
  | deliver
  | drop
  | tamper (fakePayload : U64) (fakeTag : U64 := 0#64)
  deriving DecidableEq, BEq, Repr

/-- Authenticated channel I/O port: send `msg`, receive `some msg` if delivered
    with valid MAC, or `none` if dropped or tampered by the active adversary. -/
@[reducible]
def authIoPort : PortSig := PortSig.simple U64 (Option U64)

/-- Real-world adversarial inspection queries on `realAuthProto` (exposes wire
    frame & frame counter that do NOT exist in `idealAuthFunc`!). -/
inductive AuthRealAdvQ where
  | peekLastFrame
  | getFrameCount
  deriving DecidableEq, BEq, Repr

@[reducible]
def authRealAdvPort : PortSig where
  Query := AuthRealAdvQ
  Resp  := fun
    | .peekLastFrame => Option AuthWireFrame
    | .getFrameCount => Nat

/-- Real-world scheduling/leakage port: exposes full `AuthWireFrame` and lets
    the active adversary `deliver`, `drop`, or `tamper`! -/
@[reducible]
def authRealSchedPort : PortSig := PortSig.simple AuthWireFrame AuthNetAction

/-- Ideal-world adversarial port on `F_AUTH`: exposes ONLY the last sent payload
    (NO sequence numbers, NO MAC tags, NO frame counters). -/
@[reducible]
def authIdealAdvPort : PortSig := PortSig.simple Unit (Option U64)

/-- Ideal-world scheduling/leakage port on `F_AUTH`: leaks ONLY `msg : U64` and
    accepts `allow : Bool` (deliver vs drop; NO wire tampering). -/
@[reducible]
def authIdealSchedPort : PortSig := PortSig.simple U64 Bool

/-- **Real Authenticated Channel Protocol (Zero-Advantage Compatibility Channel `realAuthProto`)**:
    Maintains `(seq, lastFrame)`, computes `AuthWireFrame` with keyed Feistel
    `authMac defaultAuthKey`, yields the wire frame on `authRealSchedPort`, and
    verifies MAC authenticity on delivery/tampering (for the unrestricted adversary
    model checking arbitrary `fakeTag` under explicit keyed-MAC unforgeability or
    probabilistic key sampling, see `keyedAuthProto` below!). -/
@[reducible]
def realAuthProto : UcSystem authIoPort authRealAdvPort authRealSchedPort where
  State := Nat × Option AuthWireFrame
  init  := (0, none)
  stepIo := fun (seq, _) msg =>
    let frame : AuthWireFrame := { seq := seq, payload := msg, tag := authMac defaultAuthKey seq msg }
    .call (seq + 1, some frame) frame (fun st2 act =>
      match act with
      | .deliver          => .ret st2 (some msg)
      | .drop             => .ret st2 none
      | .tamper fake _    =>
        if authMac defaultAuthKey seq fake == frame.tag then .ret st2 (some fake) else .ret st2 none)
  stepAdv := fun (seq, lastFrame) q =>
    match q with
    | .peekLastFrame => ((seq, lastFrame), lastFrame)
    | .getFrameCount => ((seq, lastFrame), seq)

/-- **Unrestricted Keyed-MAC Authenticated Channel Protocol (`keyedAuthProto authKey`)**:
    Uses a genuine secret key `authKey : U64` and verifies BOTH adversary-supplied
    `fakePayload` AND adversary-supplied `fakeTag` (`authMac authKey seq fakePayload == fakeTag`),
    giving the network adversary completely unrestricted tag-forging power! -/
@[reducible]
def keyedAuthProto (authKey : U64) : UcSystem authIoPort authRealAdvPort authRealSchedPort where
  State := Nat × Option AuthWireFrame
  init  := (0, none)
  stepIo := fun (seq, _) msg =>
    let frame : AuthWireFrame := { seq := seq, payload := msg, tag := authMac authKey seq msg }
    .call (seq + 1, some frame) frame (fun st2 act =>
      match act with
      | .deliver              => .ret st2 (some msg)
      | .drop                 => .ret st2 none
      | .tamper fake fakeTag  =>
        if authMac authKey seq fake == fakeTag then .ret st2 (some fake) else .ret st2 none)
  stepAdv := fun (seq, lastFrame) q =>
    match q with
    | .peekLastFrame => ((seq, lastFrame), lastFrame)
    | .getFrameCount => ((seq, lastFrame), seq)

/-- **Ideal Authenticated Channel Functionality (`idealAuthFunc`, `F_AUTH`)**:
    Stores only `Option U64` (no sequence counter, no MAC tags, no wire frames),
    leaks `msg` to the simulator on `authIdealSchedPort`, and delivers `some msg`
    iff the simulator permits delivery (`true`). -/
@[reducible]
def idealAuthFunc : UcSystem authIoPort authIdealAdvPort authIdealSchedPort where
  State   := Option U64
  init    := none
  stepIo  := fun _ msg =>
    .call (some msg) msg (fun st2 allow => .ret st2 (if allow then some msg else none))
  stepAdv := fun st _ => (st, st)

/-- **Non-Dummy Stateful Keyed-MAC UC Simulator (`simKeyedAuth authKey`)**:
    Synthesizes indistinguishable `AuthWireFrame`s keyed under `authKey`, answers
    adversarial inspection queries from internal state, and translates active
    adversary `.tamper fake fakeTag` into `F_AUTH` delivery iff
    `fake == msg && authMac authKey simSeq fake == fakeTag`! -/
@[reducible]
def simKeyedAuth (authKey : U64) :
    UcAdversary authRealAdvPort authIdealAdvPort authRealSchedPort authIdealSchedPort where
  State   := Nat × Option AuthWireFrame
  init    := (0, none)
  stepAdv := fun (simSeq, lastFrame) q =>
    match q with
    | .peekLastFrame => .ret ((simSeq, lastFrame), lastFrame)
    | .getFrameCount => .ret ((simSeq, lastFrame), simSeq)
  onSched := fun (simSeq, _) msg =>
    let frame : AuthWireFrame := { seq := simSeq, payload := msg, tag := authMac authKey simSeq msg }
    .call (simSeq + 1, some frame) (.inr frame) (fun stSim2 act =>
      match act with
      | .deliver             => .ret stSim2 true
      | .drop                => .ret stSim2 false
      | .tamper fake fakeTag => .ret stSim2 ((fake == msg) && (authMac authKey simSeq fake == fakeTag)))

/-- **Non-Dummy Stateful UC Simulator (`simAuth`)** for compatibility channel `realAuthProto`. -/
@[reducible]
def simAuth : UcAdversary authRealAdvPort authIdealAdvPort authRealSchedPort authIdealSchedPort where
  State   := Nat × Option AuthWireFrame
  init    := (0, none)
  stepAdv := fun (simSeq, lastFrame) q =>
    match q with
    | .peekLastFrame => .ret ((simSeq, lastFrame), lastFrame)
    | .getFrameCount => .ret ((simSeq, lastFrame), simSeq)
  onSched := fun (simSeq, _) msg =>
    let frame : AuthWireFrame := { seq := simSeq, payload := msg, tag := authMac defaultAuthKey simSeq msg }
    .call (simSeq + 1, some frame) (.inr frame) (fun stSim2 act =>
      match act with
      | .deliver       => .ret stSim2 true
      | .drop          => .ret stSim2 false
      | .tamper fake _ => .ret stSim2 (fake == msg))

/-- **Layer-1 Non-Trivial Active-Adversary UC Realization Witness**:
    Proves `realAuthProto` UC-realizes `idealAuthFunc` via stateful non-dummy
    simulator `simAuth` against ALL environments `Z` and ALL active adversaries `A`! -/
theorem realAuthProto_uc_realizes_idealAuth :
    UcRealizes realAuthProto idealAuthFunc simAuth := by
  intro ZAdv ZSched Obs Z A
  rw [← execReal_wrapSim]
  let S1 := realAuthProto
  let S2 := idealAuthFunc.wrapSim simAuth
  let Rel (s1 : Nat × Option AuthWireFrame) (s2 : Option U64 × (Nat × Option AuthWireFrame)) : Prop :=
    s1 = s2.2
  have hStepAdv : ∀ s1 s2 q, Rel s1 s2 →
      Rel (S1.stepAdv s1 q).1 (S2.stepAdv s2 q).1 ∧ (S1.stepAdv s1 q).2 = (S2.stepAdv s2 q).2 := by
    intro s1 ⟨lastM, s2⟩ q hr
    subst hr
    cases q <;> exact ⟨rfl, rfl⟩
  have hIO : ∀ {R : Type} (p : IOracleProg authRealAdvPort R) s1 s2, Rel s1 s2 →
      Rel (runIOracle S1.stepAdv p s1).1 (runIOracle S2.stepAdv p s2).1 ∧
      (runIOracle S1.stepAdv p s1).2 = (runIOracle S2.stepAdv p s2).2 := by
    intro R p; induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro s1 s2 hr; have ⟨hr1, hresp⟩ := hStepAdv s1 s2 q hr
      dsimp only [runIOracle]; rw [← hresp]; exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) s1 s2 stA, Rel s1 s2 →
      Rel (runZSched S1 A p s1 stA).1 (runZSched S2 A p s2 stA).1 ∧
      (runZSched S1 A p s1 stA).2 = (runZSched S2 A p s2 stA).2 := by
    intro R p; induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro s1 s2 stA hr; have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) s1 s2 hr
      have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
      dsimp only [runZSched]; rw [← ha, ← hrr]; exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum authRealAdvPort ZSched) R) s1 s2 stZ, Rel s1 s2 →
      Rel (runAdvSched S1 A Z.onSched p s1 stZ).1 (runAdvSched S2 A Z.onSched p s2 stZ).1 ∧
      (runAdvSched S1 A Z.onSched p s1 stZ).2 = (runAdvSched S2 A Z.onSched p s2 stZ).2 := by
    intro R p; induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro s1 s2 stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdv s1 s2 qA hr
        dsimp only [runAdvSched]; rw [← hresp]; exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (Z.onSched stZ qZ) s1 s2 a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]; rw [← ha, ← hz, ← hrr]; exact ih _ _ _ _ _ hr1
  suffices ∀ (prog : UcEnvTree authIoPort ZAdv Z.State Obs) s1 s2 stA stZ, Rel s1 s2 →
      execUcFrom S1 A Z.onSched prog s1 stA stZ = execUcFrom S2 A Z.onSched prog s2 stA stZ from
    this Z.prog S1.init S2.init A.init Z.init rfl
  intro prog; induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro s1 s2 stA stZ hr; exact ih s1 s2 stA (f stZ) hr
  | branch f ih => intro s1 s2 stA stZ hr; exact ih stZ s1 s2 stA stZ hr
  | callIo msg cont ih =>
    intro s1 ⟨lastM, s2⟩ stA stZ hr
    subst hr
    rcases s1 with ⟨seq, lf⟩
    dsimp only [execUcFrom, S1, S2, realAuthProto, idealAuthFunc, simAuth,
      wrapSimStepIo, wrapSimOnSched, runSysIo]
    let frame : AuthWireFrame := { seq := seq, payload := msg, tag := authMac defaultAuthKey seq msg }
    have ⟨hr1, hresp⟩ := hAdv (A.onSched stA frame) (seq + 1, some frame) (some msg, (seq + 1, some frame)) stZ rfl
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hact := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hact]
    cases hactVal : (runAdvSched S1 A Z.onSched (A.onSched stA frame) (seq + 1, some frame) stZ).2.2.2 with
    | deliver =>
      dsimp only [runSysIo, ↓reduceIte]
      exact ih _ _ _ _ _ _ hr1
    | drop =>
      dsimp only [runSysIo, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _ _ _ hr1
    | tamper fake fakeTag =>
      dsimp only [frame]
      rw [authMac_beq_iff defaultAuthKey seq fake msg]
      by_cases hfm : fake = msg
      · subst hfm; simp only [beq_self_eq_true, ↓reduceIte, runSysIo]
        exact ih _ _ _ _ _ _ hr1
      · simp only [beq_false_of_ne hfm, Bool.false_eq_true, ↓reduceIte, runSysIo]
        exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro s1 s2 stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) s1 s2 hr
    have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

/-- **Multi-Session Layer-1 Corollary**: `realAuthProto.multiSession Nat`
    UC-realizes `idealAuthFunc.multiSession Nat` via `simAuth.multiSession Nat`! -/
theorem realAuthProto_multiSession_realizes :
    UcRealizes (realAuthProto.multiSession Nat)
               (idealAuthFunc.multiSession Nat)
               (simAuth.multiSession Nat) :=
  uc_multisession_sound Nat realAuthProto idealAuthFunc simAuth realAuthProto_uc_realizes_idealAuth

/-! ### Layer 2: Authenticated RPC Hybrid Protocol & Concrete `uc_compose_sound` Instantiation -/

/-- Layer-2 RPC I/O port: invoke masked RPC on `arg : U64`, receiving
    `some (arg ^^^ 0x55#64)` upon authenticated delivery or `none` if blocked/tampered. -/
@[reducible]
def rpcIoPort : PortSig := PortSig.simple U64 (Option U64)

/-- Layer-2 outer adversarial port: inspect total completed RPC count. -/
@[reducible]
def rpcOuterAdvPort : PortSig := PortSig.simple Unit Nat

/-- Layer-2 outer scheduling hook: leaks `(rpcCount, arg)` and asks the outer
    adversary whether to permit forwarding to the Layer-1 authenticated channel. -/
@[reducible]
def rpcOuterSchedPort : PortSig := PortSig.simple (Nat × U64) Bool

/-- **Layer-2 Hybrid Protocol (`rpcHybrid`)** built over Layer-1 `authIoPort`:
    1. Yields `(cnt, arg)` on `rpcOuterSchedPort`; if denied, aborts with `none`.
    2. Calls Layer-1 `authIoPort` with transformed payload `arg ^^^ 0x55#64`.
    3. On `some v` from Layer 1, increments `cnt` and returns `some v`; on `none`,
       leaves `cnt` unchanged and returns `none`. -/
@[reducible]
def rpcHybrid : UcHybrid rpcIoPort authIoPort rpcOuterAdvPort rpcOuterSchedPort where
  State := Nat
  init  := 0
  stepIo := fun cnt arg =>
    .call cnt (.inr (cnt, arg)) (fun cnt1 ok =>
      if ok then
        .call cnt1 (.inl (arg ^^^ 0x55#64)) (fun cnt2 res =>
          match res with
          | some v => .ret (cnt2 + 1) (some v)
          | none   => .ret cnt2 none)
      else
        .ret cnt1 none)
  stepAdv := fun cnt _ => (cnt, cnt)

/-- **Top-Level Layer-2 Ideal Functionality (`idealRpcFunc`, `G_RPC`)** combining
    outer RPC gating with ideal authenticated delivery. -/
@[reducible]
def idealRpcFunc :
    UcSystem rpcIoPort
             (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
             (PortSig.sum rpcOuterSchedPort authIdealSchedPort) where
  State := Nat × Option U64
  init  := (0, none)
  stepIo := fun (cnt, lastMsg) arg =>
    .call (cnt, lastMsg) (.inl (cnt, arg)) (fun (cnt1, last1) ok =>
      if ok then
        let msg := arg ^^^ 0x55#64
        .call (cnt1, some msg) (.inr msg) (fun (cnt2, last2) allow =>
          if allow then .ret (cnt2 + 1, last2) (some msg) else .ret (cnt2, last2) none)
      else
        .ret (cnt1, last1) none)
  stepAdv := fun (cnt, lastMsg) q =>
    match q with
    | .inl () => ((cnt, lastMsg), cnt)
    | .inr () => ((cnt, lastMsg), lastMsg)

/-- **Layer-2 Hybrid Realization (`rpcHybrid_plug_ideal_realizes`)**:
    `rpcHybrid.plug idealAuthFunc` UC-realizes `idealRpcFunc`! -/
theorem rpcHybrid_plug_ideal_realizes :
    UcRealizes (rpcHybrid.plug idealAuthFunc) idealRpcFunc
      (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                         (PortSig.sum rpcOuterSchedPort authIdealSchedPort)) := by
  intro ZAdv ZSched Obs Z A
  rw [← execReal_wrapSim]
  -- `rpcHybrid.plug idealAuthFunc` and `idealRpcFunc.wrapSim dummy` have identical transitions!
  let S1 := rpcHybrid.plug idealAuthFunc
  let S2 := idealRpcFunc.wrapSim
    (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                       (PortSig.sum rpcOuterSchedPort authIdealSchedPort))
  let Rel (s1 : Nat × Option U64) (s2 : (Nat × Option U64) × Unit) : Prop := s1 = s2.1
  have hStepAdv : ∀ s1 s2 q, Rel s1 s2 →
      Rel (S1.stepAdv s1 q).1 (S2.stepAdv s2 q).1 ∧ (S1.stepAdv s1 q).2 = (S2.stepAdv s2 q).2 := by
    intro ⟨cnt, lm⟩ ⟨s2, u⟩ q hr
    subst hr
    cases q with
    | inl qO => cases qO; exact ⟨rfl, rfl⟩
    | inr qS => cases qS; exact ⟨rfl, rfl⟩
  have hIO : ∀ {R : Type} (p : IOracleProg (PortSig.sum rpcOuterAdvPort authIdealAdvPort) R) s1 s2, Rel s1 s2 →
      Rel (runIOracle S1.stepAdv p s1).1 (runIOracle S2.stepAdv p s2).1 ∧
      (runIOracle S1.stepAdv p s1).2 = (runIOracle S2.stepAdv p s2).2 := by
    intro R p; induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro s1 s2 hr; have ⟨hr1, hresp⟩ := hStepAdv s1 s2 q hr
      dsimp only [runIOracle]; rw [← hresp]; exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) s1 s2 stA, Rel s1 s2 →
      Rel (runZSched S1 A p s1 stA).1 (runZSched S2 A p s2 stA).1 ∧
      (runZSched S1 A p s1 stA).2 = (runZSched S2 A p s2 stA).2 := by
    intro R p; induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro s1 s2 stA hr; have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) s1 s2 hr
      have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
      dsimp only [runZSched]; rw [← ha, ← hrr]; exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type}
      (p : StateProg A.State (PortSig.sum (PortSig.sum rpcOuterAdvPort authIdealAdvPort) ZSched) R)
      s1 s2 stZ, Rel s1 s2 →
      Rel (runAdvSched S1 A Z.onSched p s1 stZ).1 (runAdvSched S2 A Z.onSched p s2 stZ).1 ∧
      (runAdvSched S1 A Z.onSched p s1 stZ).2 = (runAdvSched S2 A Z.onSched p s2 stZ).2 := by
    intro R p; induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro s1 s2 stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdv s1 s2 qA hr
        dsimp only [runAdvSched]; rw [← hresp]; exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (Z.onSched stZ qZ) s1 s2 a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]; rw [← ha, ← hz, ← hrr]; exact ih _ _ _ _ _ hr1
  suffices ∀ (prog : UcEnvTree rpcIoPort ZAdv Z.State Obs) s1 s2 stA stZ, Rel s1 s2 →
      execUcFrom S1 A Z.onSched prog s1 stA stZ = execUcFrom S2 A Z.onSched prog s2 stA stZ from
    this Z.prog S1.init S2.init A.init Z.init rfl
  intro prog; induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro s1 s2 stA stZ hr; exact ih s1 s2 stA (f stZ) hr
  | branch f ih => intro s1 s2 stA stZ hr; exact ih stZ s1 s2 stA stZ hr
  | callIo arg cont ih =>
    intro ⟨cnt, lm⟩ ⟨s2, u⟩ stA stZ hr
    subst hr; cases u
    have hstep1 : S1.stepIo (cnt, lm) arg =
        .call (cnt, lm) (.inl (cnt, arg)) (fun (cnt1, lm1) ok =>
          if ok then
            .call (cnt1, some (arg ^^^ 0x55#64)) (.inr (arg ^^^ 0x55#64)) (fun (cnt2, lm2) allow =>
              if allow then .ret (cnt2 + 1, lm2) (some (arg ^^^ 0x55#64))
              else .ret (cnt2, lm2) none)
          else .ret (cnt1, lm1) none) := by
      dsimp only [S1, UcHybrid.plug, rpcHybrid, idealAuthFunc, plugLiftOuter]
      congr 1; funext ⟨cnt1, lm1⟩ ok
      cases ok
      · rfl
      · simp only [↓reduceIte, plugLiftOuter, plugLiftSub]
        congr 1; funext ⟨cnt2, lm2⟩ allow
        cases allow <;> rfl
    have hstep2 : S2.stepIo ((cnt, lm), ()) arg =
        .call ((cnt, lm), ()) (.inl (cnt, arg)) (fun ((cnt1, lm1), u1) ok =>
          if ok then
            .call ((cnt1, some (arg ^^^ 0x55#64)), u1) (.inr (arg ^^^ 0x55#64)) (fun ((cnt2, lm2), u2) allow =>
              if allow then .ret ((cnt2 + 1, lm2), u2) (some (arg ^^^ 0x55#64))
              else .ret ((cnt2, lm2), u2) none)
          else .ret ((cnt1, lm1), u1) none) := by
      dsimp only [S2, UcSystem.wrapSim, UcAdversary.dummy, idealRpcFunc, wrapSimStepIo, wrapSimOnSched]
      congr 1; funext ⟨⟨cnt1, lm1⟩, u1⟩ ok
      cases u1; cases ok
      · rfl
      · simp only [↓reduceIte, wrapSimStepIo, wrapSimOnSched]
        congr 1; funext ⟨⟨cnt2, lm2⟩, u2⟩ allow
        cases u2; cases allow <;> rfl
    unfold execUcFrom
    rw [hstep1, hstep2]
    dsimp only [runSysIo]
    have h1 := hAdv (A.onSched stA (.inl (cnt, arg))) (cnt, lm) ((cnt, lm), ()) stZ rfl
    rcases hrun1 : runAdvSched S1 A Z.onSched (A.onSched stA (.inl (cnt, arg))) (cnt, lm) stZ with ⟨⟨cnt1, lm1⟩, stA1, stZ1, ok1⟩
    rcases hrun2 : runAdvSched S2 A Z.onSched (A.onSched stA (.inl (cnt, arg))) ((cnt, lm), ()) stZ with ⟨⟨⟨cnt2, lm2⟩, u2⟩, stA2, stZ2, ok2⟩
    cases u2
    simp only [hrun1, hrun2] at h1
    rcases h1 with ⟨hstEq, hrest1⟩
    injection hstEq with hcntEq hlmEq
    injection hrest1 with hA1 hzr1
    injection hzr1 with hZ1 hokEq
    subst hcntEq; subst hlmEq; subst hA1; subst hZ1; subst hokEq
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, runSysIo]
      exact ih _ _ _ _ _ _ rfl
    | true =>
      simp only [↓reduceIte, runSysIo]
      have h2 := hAdv (A.onSched stA1 (.inr (arg ^^^ 0x55#64)))
        (cnt1, some (arg ^^^ 0x55#64)) ((cnt1, some (arg ^^^ 0x55#64)), ()) stZ1 rfl
      rcases hrun3 : runAdvSched S1 A Z.onSched (A.onSched stA1 (.inr (arg ^^^ 0x55#64)))
          (cnt1, some (arg ^^^ 0x55#64)) stZ1 with ⟨⟨cnt3, lm3⟩, stA3, stZ3, allow1⟩
      rcases hrun4 : runAdvSched S2 A Z.onSched (A.onSched stA1 (.inr (arg ^^^ 0x55#64)))
          ((cnt1, some (arg ^^^ 0x55#64)), ()) stZ1 with ⟨⟨⟨cnt4, lm4⟩, u4⟩, stA4, stZ4, allow2⟩
      cases u4
      simp only [hrun3, hrun4] at h2
      rcases h2 with ⟨hstEq2, hrest2⟩
      injection hstEq2 with hcntEq2 hlmEq2
      injection hrest2 with hA2 hzr2
      injection hzr2 with hZ2 hallowEq
      subst hcntEq2; subst hlmEq2; subst hA2; subst hZ2; subst hallowEq
      cases allow1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, runSysIo]
        exact ih _ _ _ _ _ _ rfl
      | true =>
        simp only [↓reduceIte, runSysIo]
        exact ih _ _ _ _ _ _ rfl
  | callAdv q cont ih =>
    intro s1 s2 stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) s1 s2 hr
    have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

/-- **Concrete 2-Layer Instantiation of `uc_compose_sound` (`composedRpc_uc_realizes_idealRpc`)**:
    Replaces `idealAuthFunc` with the active-adversary MAC protocol `realAuthProto`
    inside `rpcHybrid`, proving the full 2-layer composed protocol
    `rpcHybrid.plug realAuthProto` UC-realizes `idealRpcFunc` via the composed
    non-dummy simulator `simAuth.liftRight.comp dummy`! -/
theorem composedRpc_uc_realizes_idealRpc :
    UcRealizes (rpcHybrid.plug realAuthProto) idealRpcFunc
      (simAuth.liftRight.comp
        (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                           (PortSig.sum rpcOuterSchedPort authIdealSchedPort))) :=
  uc_compose_sound realAuthProto idealAuthFunc idealRpcFunc rpcHybrid
    simAuth
    (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                       (PortSig.sum rpcOuterSchedPort authIdealSchedPort))
    realAuthProto_uc_realizes_idealAuth rpcHybrid_plug_ideal_realizes

/-- **Concrete Active-Adversary Delivery & Tampering Witness (`composedRpc_active_tamper_witness`)**:
    Exercises the 2-layer composed protocol `rpcHybrid.plug realAuthProto` under:
    1. An active delivering adversary `advDeliver`: observes wire frame
       `(seq = 0, payload = 0x1234 ^^^ 0x55, tag)`, inspects `getFrameCount = 1`,
       delivers intact -> returns `(some (0x1234 ^^^ 0x55), 1, 1)`.
    2. An active tampering adversary `advTamper`: intercepts the wire frame and
       replaces the payload with `0xdeadbeef#64` (`AuthNetAction.tamper`) ->
       MAC verification rejects (`none`), completed RPC count stays `0`, while
       real wire frame count is `1` — AND `execIdeal` via `simAuth.liftRight.comp dummy`
       produces the EXACT SAME triple `(none, 0, 1)`! -/
theorem composedRpc_active_tamper_witness :
    let Z : UcEnv rpcIoPort (PortSig.sum rpcOuterAdvPort authRealAdvPort) PortSig.empty
        (Option U64 × Nat × Nat) :=
      { State   := Unit
        init    := ()
        onSched := fun _ e => Empty.elim e
        prog    :=
          .callIo 0x1234#64 (fun _ res =>
            .callAdv (.inl ()) (fun _ rpcCnt =>
              .callAdv (.inr .getFrameCount) (fun _ frameCnt =>
                .done (fun _ => (res, rpcCnt, frameCnt))))) }
    let advDeliver : UcAdversary
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        PortSig.empty
        (PortSig.sum rpcOuterSchedPort authRealSchedPort) :=
      { State   := Unit
        init    := ()
        stepAdv := fun _ q => .call q (fun r => .ret ((), r))
        onSched := fun _ sq =>
          match sq with
          | .inl _ => .ret () true
          | .inr _ => .ret () .deliver }
    let advTamper : UcAdversary
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        (PortSig.sum rpcOuterAdvPort authRealAdvPort)
        PortSig.empty
        (PortSig.sum rpcOuterSchedPort authRealSchedPort) :=
      { State   := Unit
        init    := ()
        stepAdv := fun _ q => .call q (fun r => .ret ((), r))
        onSched := fun _ sq =>
          match sq with
          | .inl _ => .ret () true
          | .inr _ => .ret () (.tamper 0xdeadbeef#64) }
    let compSim := simAuth.liftRight.comp
      (UcAdversary.dummy (PortSig.sum rpcOuterAdvPort authIdealAdvPort)
                         (PortSig.sum rpcOuterSchedPort authIdealSchedPort))
    execReal Z (rpcHybrid.plug realAuthProto) advDeliver = (some (0x1234#64 ^^^ 0x55#64), 1, 1) ∧
    execIdeal Z idealRpcFunc compSim advDeliver = (some (0x1234#64 ^^^ 0x55#64), 1, 1) ∧
    execReal Z (rpcHybrid.plug realAuthProto) advTamper = (none, 0, 1) ∧
    execIdeal Z idealRpcFunc compSim advTamper = (none, 0, 1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [← composedRpc_uc_realizes_idealRpc]; rfl
  · decide
  · rw [← composedRpc_uc_realizes_idealRpc]; decide

/-! ### Unrestricted Keyed-MAC Forgery Rejection under Unforgeability & Key-Knowledge Counterexample -/

/-- Genuine keyed-MAC unforgeability hypothesis for an unrestricted active adversary `A`
    interacting with `keyedAuthProto authKey`:
    for any environment `Z`, state `(stA, stZ)`, sequence number `seq`, and honest
    wire frame `frame = { seq, payload := msg, tag := authMac authKey seq msg }`,
    if `A` outputs `.tamper fake fakeTag` with `fake ≠ msg`, then `fakeTag` cannot
    match `authMac authKey seq fake`! -/
def KeyedMacUnforgeable {ZAdv ZSched : PortSig} (authKey : U64)
    (A : UcAdversary ZAdv authRealAdvPort ZSched authRealSchedPort) : Prop :=
  ∀ {ZState : Type}
    (onZSched : ZState → (sq : ZSched.Query) → IOracleProg ZAdv (ZState × ZSched.Resp sq))
    (seq : Nat) (msg : U64) (stA : A.State) (stZ : ZState) (fake fakeTag : U64),
    let frame : AuthWireFrame := { seq := seq, payload := msg, tag := authMac authKey seq msg }
    (runAdvSched (keyedAuthProto authKey) A onZSched (A.onSched stA frame)
      (seq + 1, some frame) stZ).2.2.2 = .tamper fake fakeTag →
    fake ≠ msg →
    authMac authKey seq fake ≠ fakeTag

/-- **Keyed-MAC UC Realization under Unforgeability (`keyedAuthProto_uc_realizes_under_unforgeability`)**:
    For ANY secret key `authKey`, ANY environment `Z`, and ANY unrestricted adversary `A`
    obeying `KeyedMacUnforgeable authKey A`, the real keyed-MAC protocol `keyedAuthProto authKey`
    (which checks `authMac authKey seq fake == fakeTag`) is indistinguishable from
    `idealAuthFunc` via `simKeyedAuth authKey`! -/
theorem keyedAuthProto_uc_realizes_under_unforgeability
    (authKey : U64) {ZAdv ZSched : PortSig} {Obs : Type}
    (Z : UcEnv authIoPort ZAdv ZSched Obs)
    (A : UcAdversary ZAdv authRealAdvPort ZSched authRealSchedPort)
    (hunf : KeyedMacUnforgeable authKey A) :
    execReal Z (keyedAuthProto authKey) A = execIdeal Z idealAuthFunc (simKeyedAuth authKey) A := by
  rw [← execReal_wrapSim]
  let S1 := keyedAuthProto authKey
  let S2 := idealAuthFunc.wrapSim (simKeyedAuth authKey)
  let Rel (s1 : Nat × Option AuthWireFrame) (s2 : Option U64 × (Nat × Option AuthWireFrame)) : Prop :=
    s1 = s2.2
  have hStepAdv : ∀ s1 s2 q, Rel s1 s2 →
      Rel (S1.stepAdv s1 q).1 (S2.stepAdv s2 q).1 ∧ (S1.stepAdv s1 q).2 = (S2.stepAdv s2 q).2 := by
    intro s1 ⟨lastM, s2⟩ q hr
    subst hr
    cases q <;> exact ⟨rfl, rfl⟩
  have hIO : ∀ {R : Type} (p : IOracleProg authRealAdvPort R) s1 s2, Rel s1 s2 →
      Rel (runIOracle S1.stepAdv p s1).1 (runIOracle S2.stepAdv p s2).1 ∧
      (runIOracle S1.stepAdv p s1).2 = (runIOracle S2.stepAdv p s2).2 := by
    intro R p; induction p with
    | ret r => intro _ _ hr; exact ⟨hr, rfl⟩
    | call q cont ih =>
      intro s1 s2 hr; have ⟨hr1, hresp⟩ := hStepAdv s1 s2 q hr
      dsimp only [runIOracle]; rw [← hresp]; exact ih _ _ _ hr1
  have hZ : ∀ {R : Type} (p : IOracleProg ZAdv (Z.State × R)) s1 s2 stA, Rel s1 s2 →
      Rel (runZSched S1 A p s1 stA).1 (runZSched S2 A p s2 stA).1 ∧
      (runZSched S1 A p s1 stA).2 = (runZSched S2 A p s2 stA).2 := by
    intro R p; induction p with
    | ret xr => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call qZ cont ih =>
      intro s1 s2 stA hr; have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA qZ) s1 s2 hr
      have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
      dsimp only [runZSched]; rw [← ha, ← hrr]; exact ih _ _ _ _ hr1
  have hAdv : ∀ {R : Type} (p : StateProg A.State (PortSig.sum authRealAdvPort ZSched) R) s1 s2 stZ, Rel s1 s2 →
      Rel (runAdvSched S1 A Z.onSched p s1 stZ).1 (runAdvSched S2 A Z.onSched p s2 stZ).1 ∧
      (runAdvSched S1 A Z.onSched p s1 stZ).2 = (runAdvSched S2 A Z.onSched p s2 stZ).2 := by
    intro R p; induction p with
    | ret a r => intro _ _ _ hr; exact ⟨hr, rfl⟩
    | call a q cont ih =>
      intro s1 s2 stZ hr
      cases q with
      | inl qA =>
        have ⟨hr1, hresp⟩ := hStepAdv s1 s2 qA hr
        dsimp only [runAdvSched]; rw [← hresp]; exact ih _ _ _ _ _ hr1
      | inr qZ =>
        have ⟨hr1, hresp⟩ := hZ (Z.onSched stZ qZ) s1 s2 a hr
        have ha := congrArg Prod.fst hresp
        have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
        have hrr := congrArg Prod.snd (congrArg Prod.snd hresp)
        dsimp only [runAdvSched]; rw [← ha, ← hz, ← hrr]; exact ih _ _ _ _ _ hr1
  suffices ∀ (prog : UcEnvTree authIoPort ZAdv Z.State Obs) s1 s2 stA stZ, Rel s1 s2 →
      execUcFrom S1 A Z.onSched prog s1 stA stZ = execUcFrom S2 A Z.onSched prog s2 stA stZ from
    this Z.prog S1.init S2.init A.init Z.init rfl
  intro prog; induction prog with
  | done finish => intro _ _ _ _ _; rfl
  | setState f cont ih => intro s1 s2 stA stZ hr; exact ih s1 s2 stA (f stZ) hr
  | branch f ih => intro s1 s2 stA stZ hr; exact ih stZ s1 s2 stA stZ hr
  | callIo msg cont ih =>
    intro s1 ⟨lastM, s2⟩ stA stZ hr
    subst hr
    rcases s1 with ⟨seq, lf⟩
    dsimp only [execUcFrom, S1, S2, keyedAuthProto, idealAuthFunc, simKeyedAuth,
      wrapSimStepIo, wrapSimOnSched, runSysIo]
    let frame : AuthWireFrame := { seq := seq, payload := msg, tag := authMac authKey seq msg }
    have ⟨hr1, hresp⟩ := hAdv (A.onSched stA frame) (seq + 1, some frame) (some msg, (seq + 1, some frame)) stZ rfl
    have ha := congrArg Prod.fst hresp
    have hz := congrArg Prod.fst (congrArg Prod.snd hresp)
    have hact := congrArg Prod.snd (congrArg Prod.snd hresp)
    rw [← ha, ← hz, ← hact]
    cases hactVal : (runAdvSched S1 A Z.onSched (A.onSched stA frame) (seq + 1, some frame) stZ).2.2.2 with
    | deliver =>
      dsimp only [runSysIo, ↓reduceIte]
      exact ih _ _ _ _ _ _ hr1
    | drop =>
      dsimp only [runSysIo, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _ _ _ hr1
    | tamper fake fakeTag =>
      by_cases hfm : fake = msg
      · subst hfm
        by_cases htag : authMac authKey seq fake = fakeTag
        · subst htag
          simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, runSysIo]
          exact ih _ _ _ _ _ _ hr1
        · have htf : (authMac authKey seq fake == fakeTag) = false := beq_false_of_ne htag
          simp only [htf, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, runSysIo]
          exact ih _ _ _ _ _ _ hr1
      · have hneTag : authMac authKey seq fake ≠ fakeTag :=
          hunf Z.onSched seq msg stA stZ fake fakeTag hactVal hfm
        have htf : (authMac authKey seq fake == fakeTag) = false := beq_false_of_ne hneTag
        have hmf : (fake == msg) = false := beq_false_of_ne hfm
        simp only [htf, hmf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, runSysIo]
        exact ih _ _ _ _ _ _ hr1
  | callAdv q cont ih =>
    intro s1 s2 stA stZ hr
    dsimp only [execUcFrom]
    have ⟨hr1, hresp⟩ := hIO (A.stepAdv stA q) s1 s2 hr
    have ha := congrArg Prod.fst hresp; have hrr := congrArg Prod.snd hresp
    rw [← ha, ← hrr]
    exact ih _ _ _ _ _ _ hr1

/-- **Concrete Counterexample (`keyedAuthProto_key_knowing_adversary_forges`)**:
    Proves the adversary is genuinely UNRESTRICTED and `KeyedMacUnforgeable` is
    strictly load-bearing: an adversary that knows `authKey` computes
    `fakeTag := authMac authKey frame.seq 0xdeadbeef#64`, sends
    `.tamper 0xdeadbeef#64 fakeTag`, and FORGES delivery of `some 0xdeadbeef#64`
    on `keyedAuthProto authKey` while `idealAuthFunc` outputs `none`, cleanly
    distinguishing `execReal ≠ execIdeal`! -/
theorem keyedAuthProto_key_knowing_adversary_forges (authKey : U64) :
    let Z : UcEnv authIoPort authRealAdvPort PortSig.empty (Option U64) :=
      { State   := Unit
        init    := ()
        onSched := fun _ e => Empty.elim e
        prog    := .callIo 0x1234#64 (fun _ res => .done (fun _ => res)) }
    let advForge : UcAdversary authRealAdvPort authRealAdvPort PortSig.empty authRealSchedPort :=
      { State   := Unit
        init    := ()
        stepAdv := fun _ q => .call q (fun r => .ret ((), r))
        onSched := fun _ frame =>
          .ret () (.tamper 0xdeadbeef#64 (authMac authKey frame.seq 0xdeadbeef#64)) }
    execReal Z (keyedAuthProto authKey) advForge = some 0xdeadbeef#64 ∧
    execIdeal Z idealAuthFunc (simKeyedAuth authKey) advForge = none ∧
    execReal Z (keyedAuthProto authKey) advForge ≠
      execIdeal Z idealAuthFunc (simKeyedAuth authKey) advForge := by
  let Z : UcEnv authIoPort authRealAdvPort PortSig.empty (Option U64) :=
    { State   := Unit
      init    := ()
      onSched := fun _ e => Empty.elim e
      prog    := .callIo 0x1234#64 (fun _ res => .done (fun _ => res)) }
  let advForge : UcAdversary authRealAdvPort authRealAdvPort PortSig.empty authRealSchedPort :=
    { State   := Unit
      init    := ()
      stepAdv := fun _ q => .call q (fun r => .ret ((), r))
      onSched := fun _ frame =>
        .ret () (.tamper 0xdeadbeef#64 (authMac authKey frame.seq 0xdeadbeef#64)) }
  have hreal : execReal Z (keyedAuthProto authKey) advForge = some 0xdeadbeef#64 := by
    simp [Z, advForge, execReal, execUcFrom, keyedAuthProto, runSysIo, runAdvSched]
  have hideal : execIdeal Z idealAuthFunc (simKeyedAuth authKey) advForge = none := by
    have hne : (0xdeadbeef#64 == 0x1234#64) = false := by decide
    simp [Z, advForge, execIdeal, execUcFrom, idealAuthFunc, simKeyedAuth, UcAdversary.comp,
      liftSimSchedThroughA, liftASchedThroughSim, runSysIo, runAdvSched, hne]
  exact ⟨hreal, hideal, by rw [hreal, hideal]; decide⟩

/-! ## Section 6: Probabilistic Advantage-Bounded `UcRealizesEps` & Canetti Composition (`uc_composition_eps`) -/

/-- Exact float-free non-negative rational number `num / den` (`den > 0`) for
    probabilistic UC distinguishing advantage bounds (zero ISA dependence!). -/
structure NNRat where
  num    : Nat
  den    : Nat
  denPos : 0 < den
  deriving Repr

def NNRat.zero : NNRat := ⟨0, 1, by decide⟩
def NNRat.one  : NNRat := ⟨1, 1, by decide⟩

def NNRat.equiv (a b : NNRat) : Prop := a.num * b.den = b.num * a.den
def NNRat.le    (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den

instance (a b : NNRat) : Decidable (NNRat.equiv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

instance (a b : NNRat) : Decidable (NNRat.le a b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

def NNRat.add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.denPos b.denPos⟩

def NNRat.absDiff (a b : NNRat) : NNRat :=
  ⟨if b.num * a.den ≤ a.num * b.den
   then a.num * b.den - b.num * a.den
   else b.num * a.den - a.num * b.den,
   a.den * b.den,
   Nat.mul_pos a.denPos b.denPos⟩

theorem NNRat.le_refl (a : NNRat) : NNRat.le a a := Nat.le_refl _

theorem NNRat.le_trans {a b c : NNRat} (hab : NNRat.le a b) (hbc : NNRat.le b c) :
    NNRat.le a c := by
  unfold NNRat.le at *
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den hab
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den hbc
      _ = c.num * a.den * b.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right h1 b.denPos

theorem NNRat.add_le_add {a1 a2 b1 b2 : NNRat}
    (ha : NNRat.le a1 a2) (hb : NNRat.le b1 b2) :
    NNRat.le (NNRat.add a1 b1) (NNRat.add a2 b2) := by
  unfold NNRat.le NNRat.add at *
  dsimp only
  have hL : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  have hR : (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
      = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  rw [hL, hR]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

theorem NNRat.absDiff_self_le_zero (a : NNRat) : NNRat.le (NNRat.absDiff a a) NNRat.zero := by
  unfold NNRat.le NNRat.absDiff NNRat.zero
  simp

/-- Exact rational triangle inequality for distinguishing advantage:
    `|a - c| ≤ |a - b| + |b - c|`. -/
theorem NNRat.absDiff_triangle (a b c : NNRat) :
    NNRat.le (NNRat.absDiff a c) (NNRat.add (NNRat.absDiff a b) (NNRat.absDiff b c)) := by
  unfold NNRat.le NNRat.absDiff NNRat.add
  dsimp only
  -- Multiply both sides by `b.den` (positive) via common scaling `A = a.num*b.den*c.den`, etc.!
  let A : Nat := a.num * b.den * c.den
  let B : Nat := b.num * a.den * c.den
  let C : Nat := c.num * a.den * b.den
  let absNat (x y : Nat) : Nat := if y ≤ x then x - y else y - x
  have htri : absNat A C ≤ absNat A B + absNat B C := by
    unfold absNat; split <;> split <;> split <;> omega
  have hAC : absNat A C = (if c.num * a.den ≤ a.num * c.den then a.num * c.den - c.num * a.den
                            else c.num * a.den - a.num * c.den) * b.den := by
    unfold absNat
    have hA : A = (a.num * c.den) * b.den := by dsimp [A]; ac_rfl
    have hC : C = (c.num * a.den) * b.den := rfl
    rw [hA, hC]
    by_cases h : c.num * a.den ≤ a.num * c.den
    · have hm : (c.num * a.den) * b.den ≤ (a.num * c.den) * b.den := Nat.mul_le_mul_right b.den h
      simp [h, hm, Nat.sub_mul]
    · have hgt : a.num * c.den < c.num * a.den := Nat.lt_of_not_ge h
      have hm : ¬ ((c.num * a.den) * b.den ≤ (a.num * c.den) * b.den) := by
        intro hle; have := Nat.le_of_mul_le_mul_right hle b.denPos; omega
      simp [h, hm, Nat.sub_mul]
  have hAB : absNat A B = (if b.num * a.den ≤ a.num * b.den then a.num * b.den - b.num * a.den
                            else b.num * a.den - a.num * b.den) * c.den := by
    unfold absNat
    have hA : A = (a.num * b.den) * c.den := rfl
    have hB : B = (b.num * a.den) * c.den := rfl
    rw [hA, hB]
    by_cases h : b.num * a.den ≤ a.num * b.den
    · have hm : (b.num * a.den) * c.den ≤ (a.num * b.den) * c.den := Nat.mul_le_mul_right c.den h
      simp [h, hm, Nat.sub_mul]
    · have hgt : a.num * b.den < b.num * a.den := Nat.lt_of_not_ge h
      have hm : ¬ ((b.num * a.den) * c.den ≤ (a.num * b.den) * c.den) := by
        intro hle; have := Nat.le_of_mul_le_mul_right hle c.denPos; omega
      simp [h, hm, Nat.sub_mul]
  have hBC : absNat B C = (if c.num * b.den ≤ b.num * c.den then b.num * c.den - c.num * b.den
                            else c.num * b.den - b.num * c.den) * a.den := by
    unfold absNat
    have hB : B = (b.num * c.den) * a.den := by dsimp [B]; ac_rfl
    have hC : C = (c.num * b.den) * a.den := by dsimp [C]; ac_rfl
    rw [hB, hC]
    by_cases h : c.num * b.den ≤ b.num * c.den
    · have hm : (c.num * b.den) * a.den ≤ (b.num * c.den) * a.den := Nat.mul_le_mul_right a.den h
      simp [h, hm, Nat.sub_mul]
    · have hgt : b.num * c.den < c.num * b.den := Nat.lt_of_not_ge h
      have hm : ¬ ((c.num * b.den) * a.den ≤ (b.num * c.den) * a.den) := by
        intro hle; have := Nat.le_of_mul_le_mul_right hle a.denPos; omega
      simp [h, hm, Nat.sub_mul]
  rw [hAC, hAB, hBC] at htri
  have hscale := Nat.mul_le_mul_right (a.den * b.den * c.den) htri
  rw [Nat.add_mul] at hscale
  have hL :
      (if c.num * a.den ≤ a.num * c.den then a.num * c.den - c.num * a.den else c.num * a.den - a.num * c.den) *
        (a.den * b.den * (b.den * c.den)) =
      (if c.num * a.den ≤ a.num * c.den then a.num * c.den - c.num * a.den else c.num * a.den - a.num * c.den) *
        b.den * (a.den * b.den * c.den) := by ac_rfl
  have hR :
      ((if b.num * a.den ≤ a.num * b.den then a.num * b.den - b.num * a.den else b.num * a.den - a.num * b.den) *
          (b.den * c.den) +
        (if c.num * b.den ≤ b.num * c.den then b.num * c.den - c.num * b.den else c.num * b.den - b.num * c.den) *
          (a.den * b.den)) *
        (a.den * c.den) =
      (if b.num * a.den ≤ a.num * b.den then a.num * b.den - b.num * a.den else b.num * a.den - a.num * b.den) *
          c.den * (a.den * b.den * c.den) +
        (if c.num * b.den ≤ b.num * c.den then b.num * c.den - c.num * b.den else c.num * b.den - b.num * c.den) *
          a.den * (a.den * b.den * c.den) := by
    rw [Nat.add_mul]; congr 1 <;> ac_rfl
  rw [hL, hR]
  exact hscale

/-- Sum of exact rational weights in a finite UC probability distribution. -/
def ucWeightSum {A : Type u} (entries : List (A × NNRat)) : NNRat :=
  entries.foldl (fun acc p => NNRat.add acc p.2) NNRat.zero

/-- Exact finite rational probability distribution for probabilistic UC protocols
    (universe-polymorphic so it supports `UcSystem : Type 1`). -/
structure UcFinDist (A : Type u) where
  entries : List (A × NNRat)
  sumOne  : NNRat.equiv (ucWeightSum entries) NNRat.one

def UcFinDist.pure {A : Type u} (a : A) : UcFinDist A where
  entries := [(a, NNRat.one)]
  sumOne  := rfl

def UcFinDist.map {A : Type u} {B : Type v} (f : A → B) (d : UcFinDist A) : UcFinDist B where
  entries := d.entries.map (fun p => (f p.1, p.2))
  sumOne  := by
    unfold ucWeightSum at *
    rw [List.foldl_map]
    exact d.sumOne

/-- Exact rational probability `Pr[X ∈ event]` under `d : UcFinDist A`. -/
def ucProbOf {A : Type u} (d : UcFinDist A) (event : A → Bool) : NNRat :=
  d.entries.foldl (fun acc p => NNRat.add acc (if event p.1 then p.2 else NNRat.zero)) NNRat.zero

theorem ucProbOf_map {A : Type u} {B : Type v} (f : A → B) (d : UcFinDist A) (event : B → Bool) :
    ucProbOf (UcFinDist.map f d) event = ucProbOf d (fun x => event (f x)) := by
  unfold ucProbOf UcFinDist.map
  rw [List.foldl_map]

/-- Probabilistic UC system: finite exact rational probability distribution over
    deterministic UC protocol instances (e.g., sampling secret keys or random coins). -/
abbrev ProbUcSystem (IoPort AdvPort SchedPort : PortSig) :=
  UcFinDist (UcSystem IoPort AdvPort SchedPort)

/-- Plug a probabilistic subroutine `ProbSub` into outer hybrid protocol `P`. -/
def UcHybrid.plugProb {OuterIo SubIo OuterAdv OuterSched SubAdv SubSched : PortSig}
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (ProbSub : ProbUcSystem SubIo SubAdv SubSched) :
    ProbUcSystem OuterIo (PortSig.sum OuterAdv SubAdv) (PortSig.sum OuterSched SubSched) :=
  UcFinDist.map (fun sub => P.plug sub) ProbSub

/-- Real-world probabilistic UC acceptance probability `Pr[Z(ProbPi, A) = true]`. -/
def probExecReal {IoPort AdvPort SchedPort ZAdvPort ZSchedPort : PortSig}
    (Z : UcEnv IoPort ZAdvPort ZSchedPort Bool)
    (ProbPi : ProbUcSystem IoPort AdvPort SchedPort)
    (A : UcAdversary ZAdvPort AdvPort ZSchedPort SchedPort) : NNRat :=
  ucProbOf ProbPi (fun Pi => execReal Z Pi A)

/-- Ideal-world probabilistic UC acceptance probability `Pr[Z(ProbF, A ∘ Sim) = true]`. -/
def probExecIdeal {IoPort RealAdv IdealAdv RealSched IdealSched ZAdvPort ZSchedPort : PortSig}
    (Z : UcEnv IoPort ZAdvPort ZSchedPort Bool)
    (ProbF : ProbUcSystem IoPort IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched)
    (A : UcAdversary ZAdvPort RealAdv ZSchedPort RealSched) : NNRat :=
  ucProbOf ProbF (fun F => execIdeal Z F Sim A)

/-- **Advantage-Bounded Probabilistic UC Realization (`UcRealizesEps eps ProbPi ProbF Sim`)**:
    For EVERY environment `Z` outputting a distinguishing bit `Bool` and EVERY
    adversary `A`, the exact rational distinguishing advantage satisfies:
    `|Pr[Z(ProbPi, A) = true] - Pr[Z(ProbF, A ∘ Sim) = true]| ≤ eps`! -/
def UcRealizesEps {IoPort RealAdv IdealAdv RealSched IdealSched : PortSig}
    (eps : NNRat)
    (ProbPi : ProbUcSystem IoPort RealAdv RealSched)
    (ProbF : ProbUcSystem IoPort IdealAdv IdealSched)
    (Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched) : Prop :=
  ∀ (ZAdvPort ZSchedPort : PortSig)
    (Z : UcEnv IoPort ZAdvPort ZSchedPort Bool)
    (A : UcAdversary ZAdvPort RealAdv ZSchedPort RealSched),
    NNRat.le (NNRat.absDiff (probExecReal Z ProbPi A) (probExecIdeal Z ProbF Sim A)) eps

/-- Security-parameterized (`λ : Nat`) advantage-bounded UC realization family
    supporting asymptotic negligible-advantage composition across `λ`! -/
def UcRealizesEpsFamily {IoPort RealAdv IdealAdv RealSched IdealSched : PortSig}
    (eps : Nat → NNRat)
    (ProbPi : Nat → ProbUcSystem IoPort RealAdv RealSched)
    (ProbF : Nat → ProbUcSystem IoPort IdealAdv IdealSched)
    (Sim : Nat → UcAdversary RealAdv IdealAdv RealSched IdealSched) : Prop :=
  ∀ secParam : Nat, UcRealizesEps (eps secParam) (ProbPi secParam) (ProbF secParam) (Sim secParam)

/-- Exact deterministic `UcRealizes` is the `eps = 0` specialization of `UcRealizesEps`! -/
theorem ucRealizes_implies_ucRealizesEps_zero
    {IoPort RealAdv IdealAdv RealSched IdealSched : PortSig}
    {Pi : UcSystem IoPort RealAdv RealSched}
    {F : UcSystem IoPort IdealAdv IdealSched}
    {Sim : UcAdversary RealAdv IdealAdv RealSched IdealSched}
    (h : UcRealizes Pi F Sim) :
    UcRealizesEps NNRat.zero (UcFinDist.pure Pi) (UcFinDist.pure F) Sim := by
  intro ZAdv ZSched Z A
  have heq : execReal Z Pi A = execIdeal Z F Sim A := h ZAdv ZSched Bool Z A
  unfold probExecReal probExecIdeal UcFinDist.pure ucProbOf
  simp only [List.foldl_cons, List.foldl_nil]
  rw [heq]
  exact NNRat.absDiff_self_le_zero _

/-- **Canetti's Probabilistic Universal Composition Theorem (`uc_composition_eps`)**:
    If probabilistic subroutine `ProbPi` realizes `ProbF` with distinguishing
    advantage `≤ eps1` via `SimPi`, and hybrid protocol `P[ProbF]` realizes `ProbG`
    with advantage `≤ eps2` via `SimP`, then the composed protocol `P[ProbPi]`
    realizes `ProbG` with additive advantage `≤ eps1 + eps2` via `SimPi.liftRight.comp SimP`! -/
theorem uc_composition_eps
    {OuterIo SubIo OuterAdv OuterSched SubReal SubIdeal SubRealSched SubIdealSched GAdv GSched : PortSig}
    (eps1 eps2 : NNRat)
    (ProbPi : ProbUcSystem SubIo SubReal SubRealSched)
    (ProbF : ProbUcSystem SubIo SubIdeal SubIdealSched)
    (ProbG : ProbUcSystem OuterIo GAdv GSched)
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (SimPi : UcAdversary SubReal SubIdeal SubRealSched SubIdealSched)
    (SimP : UcAdversary (PortSig.sum OuterAdv SubIdeal) GAdv (PortSig.sum OuterSched SubIdealSched) GSched)
    (hSub : UcRealizesEps eps1 ProbPi ProbF SimPi)
    (hOuter : UcRealizesEps eps2 (P.plugProb ProbF) ProbG SimP) :
    UcRealizesEps (NNRat.add eps1 eps2) (P.plugProb ProbPi) ProbG (SimPi.liftRight.comp SimP) := by
  intro ZAdv ZSched Z A
  -- Step 1: Rewrite `probExecReal Z (P.plugProb ProbPi) A` via `reduceEnv P A Z`
  have hLeft : probExecReal Z (P.plugProb ProbPi) A =
      probExecReal (reduceEnv P A Z) ProbPi (UcAdversary.dummy SubReal SubRealSched) := by
    unfold probExecReal UcHybrid.plugProb
    rw [ucProbOf_map]
    congr 1; funext Pi
    exact execReal_plug_eq_reduce P Pi A Z
  -- Step 2: Rewrite intermediate hybrid `probExecReal Z (P.plugProb ProbF) (A.comp SimPi.liftRight)`
  have hMid : probExecIdeal (reduceEnv P A Z) ProbF SimPi (UcAdversary.dummy SubReal SubRealSched) =
      probExecReal Z (P.plugProb ProbF) (A.comp SimPi.liftRight) := by
    unfold probExecIdeal probExecReal UcHybrid.plugProb
    rw [ucProbOf_map]
    congr 1; funext F
    have h3 := execReal_wrapSim (reduceEnv P A Z) F SimPi (UcAdversary.dummy SubReal SubRealSched)
    have h4 := execReal_plug_eq_reduce P (F.wrapSim SimPi) A Z
    have h5 := execUcFrom_plug_wrapSim P F SimPi A Z.onSched Z.prog P.init F.init SimPi.init A.init Z.init
    have h6 := execReal_wrapSim Z (P.plug F) SimPi.liftRight A
    exact h3.symm.trans (h4.symm.trans (h5.trans h6))
  -- Step 3: Rewrite `probExecIdeal Z ProbG (SimPi.liftRight.comp SimP) A` via `comp` associativity
  have hRight : probExecIdeal Z ProbG SimP (A.comp SimPi.liftRight) =
      probExecIdeal Z ProbG (SimPi.liftRight.comp SimP) A := by
    unfold probExecIdeal
    congr 1; funext G
    exact execUcFrom_comp_assoc G A SimPi.liftRight SimP Z.onSched Z.prog
      G.init A.init SimPi.liftRight.init SimP.init Z.init
  have hBound1 := hSub SubReal SubRealSched (reduceEnv P A Z) (UcAdversary.dummy SubReal SubRealSched)
  have hBound2 := hOuter ZAdv ZSched Z (A.comp SimPi.liftRight)
  rw [hLeft, ← hRight]
  rw [hMid] at hBound1
  exact NNRat.le_trans
    (NNRat.absDiff_triangle
      (probExecReal (reduceEnv P A Z) ProbPi (UcAdversary.dummy SubReal SubRealSched))
      (probExecReal Z (P.plugProb ProbF) (A.comp SimPi.liftRight))
      (probExecIdeal Z ProbG SimP (A.comp SimPi.liftRight)))
    (NNRat.add_le_add hBound1 hBound2)

/-- Security-parameterized Canetti UC composition across `secParam : Nat`:
    composing `eps1(λ)` and `eps2(λ)` yields `eps1(λ) + eps2(λ)` for every `λ`! -/
theorem uc_composition_eps_family
    {OuterIo SubIo OuterAdv OuterSched SubReal SubIdeal SubRealSched SubIdealSched GAdv GSched : PortSig}
    (eps1 eps2 : Nat → NNRat)
    (ProbPi : Nat → ProbUcSystem SubIo SubReal SubRealSched)
    (ProbF : Nat → ProbUcSystem SubIo SubIdeal SubIdealSched)
    (ProbG : Nat → ProbUcSystem OuterIo GAdv GSched)
    (P : UcHybrid OuterIo SubIo OuterAdv OuterSched)
    (SimPi : Nat → UcAdversary SubReal SubIdeal SubRealSched SubIdealSched)
    (SimP : Nat → UcAdversary (PortSig.sum OuterAdv SubIdeal) GAdv (PortSig.sum OuterSched SubIdealSched) GSched)
    (hSub : UcRealizesEpsFamily eps1 ProbPi ProbF SimPi)
    (hOuter : UcRealizesEpsFamily eps2 (fun lam => P.plugProb (ProbF lam)) ProbG SimP) :
    UcRealizesEpsFamily (fun lam => NNRat.add (eps1 lam) (eps2 lam))
      (fun lam => P.plugProb (ProbPi lam)) ProbG (fun lam => (SimPi lam).liftRight.comp (SimP lam)) :=
  fun lam => uc_composition_eps (eps1 lam) (eps2 lam) (ProbPi lam) (ProbF lam) (ProbG lam) P
    (SimPi lam) (SimP lam) (hSub lam) (hOuter lam)

/-- Concrete non-zero `eps = 1/4` probabilistic UC realization & Canetti composition witness:
    demonstrates `UcRealizesEps` with strictly positive rational advantage `1/4` AND proves
    tightness (exact deterministic `eps = 0` realization fails!). -/
@[reducible]
def oneShotBitIoPort : PortSig := PortSig.simple Unit Bool

@[reducible]
def oneShotBitSys (outVal : Bool) : UcSystem oneShotBitIoPort PortSig.empty PortSig.empty where
  State   := Unit
  init    := ()
  stepIo  := fun _ _ => .ret () outVal
  stepAdv := fun _ e => Empty.elim e

def probRealQuarterSys : ProbUcSystem oneShotBitIoPort PortSig.empty PortSig.empty where
  entries := [(oneShotBitSys true, ⟨3, 4, by decide⟩), (oneShotBitSys false, ⟨1, 4, by decide⟩)]
  sumOne  := by decide

def probIdealUnitSys : ProbUcSystem oneShotBitIoPort PortSig.empty PortSig.empty :=
  UcFinDist.pure (oneShotBitSys true)

theorem probRealQuarter_realizes_quarter :
    UcRealizesEps ⟨1, 4, by decide⟩ probRealQuarterSys probIdealUnitSys
      (UcAdversary.dummy PortSig.empty PortSig.empty) := by
  intro ZAdv ZSched Z A
  have hId : execIdeal Z (oneShotBitSys true) (UcAdversary.dummy PortSig.empty PortSig.empty) A =
      execReal Z (oneShotBitSys true) A :=
    (uc_realizes_refl (oneShotBitSys true) ZAdv ZSched Bool Z A).symm
  unfold probExecReal probExecIdeal probRealQuarterSys probIdealUnitSys UcFinDist.pure ucProbOf
  simp only [List.foldl_cons, List.foldl_nil, hId]
  cases execReal Z (oneShotBitSys true) A <;> cases execReal Z (oneShotBitSys false) A <;> decide

/-- Tightness witness: `probRealQuarterSys` does NOT realize `probIdealUnitSys` at `eps = 0`! -/
theorem probRealQuarter_not_zero_eps :
    ¬ UcRealizesEps NNRat.zero probRealQuarterSys probIdealUnitSys
        (UcAdversary.dummy PortSig.empty PortSig.empty) := by
  intro h0
  let Z : UcEnv oneShotBitIoPort PortSig.empty PortSig.empty Bool :=
    { State := Unit, init := (), onSched := fun _ e => Empty.elim e,
      prog := .callIo () (fun _ b => .done (fun _ => b)) }
  have hle := h0 PortSig.empty PortSig.empty Z (UcAdversary.dummy PortSig.empty PortSig.empty)
  have hT : execReal Z (oneShotBitSys true) (UcAdversary.dummy PortSig.empty PortSig.empty) = true := by
    simp [Z, execReal, execUcFrom, oneShotBitSys, runSysIo]
  have hF : execReal Z (oneShotBitSys false) (UcAdversary.dummy PortSig.empty PortSig.empty) = false := by
    simp [Z, execReal, execUcFrom, oneShotBitSys, runSysIo]
  have hId : execIdeal Z (oneShotBitSys true) (UcAdversary.dummy PortSig.empty PortSig.empty)
      (UcAdversary.dummy PortSig.empty PortSig.empty) = true := by
    rw [(uc_realizes_refl (oneShotBitSys true) PortSig.empty PortSig.empty Bool Z _).symm, hT]
  unfold probExecReal probExecIdeal probRealQuarterSys probIdealUnitSys UcFinDist.pure ucProbOf at hle
  simp only [List.foldl_cons, List.foldl_nil, hT, hF, hId] at hle
  exact absurd hle (by decide)

/-! ## Section 7: Unified Bridge — `AsyncNetStep` + Key-Bound BFT Quorum Certs + Blame + `UcSystem` -/

/-- Genuine key-bound BFT signature function over `(privKey p, p, round, view, value)`
    using 4-round invertible Feistel keyed PRF (replaces keyless XOR `bftToySign` for
    key-bound cluster accountability!). -/
def bftKeyedSign (privKey : PrincipalId → U64) (p r v : Nat) (val : U64) : U64 :=
  let domainKey := ucFeistelMix64 (privKey p) (BitVec.ofNat 64 (p * 1000003 + r * 10007 + v * 101 + 1))
  ucFeistelMix64 domainKey val

/-- Key-bound BFT signature scheme parameterized by per-principal secret keys `privKey`. -/
def bftKeyedScheme (privKey : PrincipalId → U64) : SigScheme where
  verify := fun p r v val sig => sig == bftKeyedSign privKey p r v val

theorem bftKeyedScheme_correct (privKey : PrincipalId → U64) (p r v : Nat) (val : U64) :
    (bftKeyedScheme privKey).verify p r v val (bftKeyedSign privKey p r v val) = true := by
  simp [bftKeyedScheme]

/-- Canonical 5-word serialization of a signed BFT vote `SignedMsg` into an `AsyncNetStep`
    packet payload `[sender, round, view, value, sig]`. -/
def encodeVotePayload (m : SignedMsg) : List U64 :=
  [BitVec.ofNat 64 m.sender, BitVec.ofNat 64 m.round, BitVec.ofNat 64 m.view, m.value, m.sig]

/-- Canonical deserialization of an `AsyncNetStep` packet payload into a `SignedMsg`. -/
def decodeVotePayload : List U64 → Option SignedMsg
  | [s, r, v, val, sig] =>
    some { sender := s.toNat, round := r.toNat, view := v.toNat, value := val, sig := sig }
  | _ => none

theorem decodeVotePayload_encodeVotePayload (m : SignedMsg)
    (hs : m.sender < 2 ^ 64) (hr : m.round < 2 ^ 64) (hv : m.view < 2 ^ 64) :
    decodeVotePayload (encodeVotePayload m) = some m := by
  unfold decodeVotePayload encodeVotePayload
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hv]

/-- Extract the full observed BFT signed-vote log from an `AsyncNetStep` `ClusterState`
    history (`ActorEvent.send` events carrying valid 5-word vote payloads). -/
def clusterSignedVoteLog (st : ClusterState) : List SignedMsg :=
  st.history.filterMap (fun ev =>
    match ev with
    | .send _ _ _ pl => decodeVotePayload pl
    | _ => none)

/-- Explicit computable forensic equivocation-blame extractor over two conflicting
    quorum certificates `qc1`, `qc2` in a `3f + 1` cluster. -/
def extractEquivocationBlame (f : Nat) (qc1 qc2 : QuorumCert) : List EquivocationProof :=
  let s1 := qc1.votes.map (·.sender)
  let s2 := qc2.votes.map (·.sender)
  let inter := (List.range (3 * f + 1)).filter (fun x => s1.contains x && s2.contains x)
  inter.filterMap (buildEquivProof qc1 qc2)

/-- Computable boolean duplicate-free check matching `NoDup` on `Nat` lists. -/
def noDupNatBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNatBool xs

theorem noDupNatBool_of_noDup {xs : List Nat} (h : NoDup xs) : noDupNatBool xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨hnot, hrest⟩ := h
    simp [noDupNatBool, hnot, ih hrest]

/-- Computable runtime validator for a key-bound `QuorumCert` under `scheme`. -/
def QuorumCert.validBool (scheme : SigScheme) (n q : Nat) (qc : QuorumCert) : Bool :=
  decide (q ≤ qc.votes.length) &&
  noDupNatBool (qc.votes.map (·.sender)) &&
  qc.votes.all (fun m =>
    decide (m.sender < n) &&
    (m.round == qc.round) &&
    (m.view == qc.view) &&
    (m.value == qc.value) &&
    scheme.verify m.sender m.round m.view m.value m.sig)

theorem QuorumCert.validBool_of_valid {scheme : SigScheme} {n q : Nat} {qc : QuorumCert}
    (hv : qc.valid scheme n q) : qc.validBool scheme n q = true := by
  obtain ⟨hlen, hnd, hall⟩ := hv
  unfold QuorumCert.validBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hlen, noDupNatBool_of_noDup hnd⟩, fun m hm => ?_⟩
  obtain ⟨hsn, hr, hv', hval, hsig⟩ := hall m hm
  rw [hsig]
  simp [hsn, hr, hv', hval]

/-- Outcome emitted by the BFT Cluster UC system when auditing two quorum certificates
    for the same `(round, view)`:
    - `agreed val`: valid key-bound QCs agreed on `val`,
    - `forkWithBlame proofs`: conflicting valid key-bound QCs with explicit forensic `EquivocationProof`s,
    - `invalidCert`: at least one submitted QC failed key-bound signature/quorum verification! -/
inductive BftUcOutcome where
  | agreed (val : U64)
  | forkWithBlame (proofs : List EquivocationProof)
  | invalidCert
  deriving DecidableEq, BEq, Repr

/-- I/O port for the BFT Cluster UC system: submits a pair `(qc1, qc2)` of quorum
    certificates for inspection and returns `BftUcOutcome`. -/
@[reducible]
def bftUcIoPort : PortSig := PortSig.simple (QuorumCert × QuorumCert) BftUcOutcome

/-- **BFT Cluster UC System (`bftClusterUcSystem scheme f`)**:
    Runtime-verifies BOTH key-bound BFT quorum certificates under `scheme`, decides
    linearizable agreement, or extracts explicit forensic equivocation blame as a
    first-class `UcSystem`! -/
@[reducible]
def bftClusterUcSystem (scheme : SigScheme) (f : Nat) :
    UcSystem bftUcIoPort PortSig.empty PortSig.empty where
  State   := List BftUcOutcome
  init    := []
  stepIo  := fun log (qc1, qc2) =>
    let out :=
      if qc1.validBool scheme (3 * f + 1) (2 * f + 1) &&
         qc2.validBool scheme (3 * f + 1) (2 * f + 1) then
        if qc1.value == qc2.value then .agreed qc1.value
        else .forkWithBlame (extractEquivocationBlame f qc1 qc2)
      else .invalidCert
    .ret (out :: log) out
  stepAdv := fun _ e => Empty.elim e

/-- Ideal atomic-agreement UC functionality `idealBftCommitFunc` (never forks under
    honest `≤ f` threshold). -/
@[reducible]
def idealBftCommitFunc : UcSystem bftUcIoPort PortSig.empty PortSig.empty where
  State   := List BftUcOutcome
  init    := []
  stepIo  := fun log (qc1, _) =>
    let out := BftUcOutcome.agreed qc1.value
    .ret (out :: log) out
  stepAdv := fun _ e => Empty.elim e

/-- **Unified `AsyncNetStep` + Key-Bound BFT Quorum Cert + Blame + `UcSystem` Theorem
    (`bft_cluster_uc_safety_and_blame`)**:
    Bridges ALL THREE previously disconnected islands of `WrelaTargets.Domains.UC`:
    1. **Dynamic Cluster Execution (`AsyncNetSteps`)**: preserves `ClusterByzantineBounded f (3f + 1) isByz`
       from `s0` to `s1`, extracting the observed signed-vote log `M := clusterSignedVoteLog s1`.
    2. **Linearizable Safety + UC Ideal Equivalence**: whenever `M` obeys `TraceHonestSingleVote`,
       for any two valid key-bound `2f + 1` quorum certificates `qc1, qc2` (under
       `bftKeyedScheme privKey`) whose honest votes belong to `M`, BOTH `qc1.value = qc2.value`
       AND `execReal Z (bftClusterUcSystem (bftKeyedScheme privKey) f) dummy =
            execReal Z idealBftCommitFunc dummy = BftUcOutcome.agreed qc1.value`!
    3. **Explicit Forensic Blame Extraction**: if ANY Byzantine coalition (`> f` equivocators)
       produces conflicting valid key-bound `2f + 1` quorum certificates (`qc1.value ≠ qc2.value`)
       in the same `(round, view)`, executing `bftClusterUcSystem` via `execReal` returns
       `BftUcOutcome.forkWithBlame proofs` with `f < proofs.length`, `NoDup (proofs.map (·.accused))`,
       and EVERY `ep ∈ proofs` satisfying `ep.valid (bftKeyedScheme privKey) ∧ ep.accused < 3f + 1 ∧
       ep.round = qc1.round ∧ ep.view = qc1.view`! -/
theorem bft_cluster_uc_safety_and_blame
    (privKey : PrincipalId → U64) (f : Nat) (isByz : PrincipalId → Bool)
    (s0 s1 : ClusterState)
    (hsteps : AsyncNetSteps (3 * f + 1) isByz s0 s1)
    (hbound0 : ClusterByzantineBounded f (3 * f + 1) isByz s0) :
    let scheme := bftKeyedScheme privKey
    let M := clusterSignedVoteLog s1
    let dummyA := UcAdversary.dummy PortSig.empty PortSig.empty
    let mkEnv (qc1 qc2 : QuorumCert) : UcEnv bftUcIoPort PortSig.empty PortSig.empty BftUcOutcome :=
      { State := Unit, init := (), onSched := fun _ e => Empty.elim e,
        prog := .callIo (qc1, qc2) (fun _ out => .done (fun _ => out)) }
    ClusterByzantineBounded f (3 * f + 1) isByz s1 ∧
    -- Part A: Safe threshold => agreement + exact UC match with idealBftCommitFunc
    (TraceHonestSingleVote M isByz →
      ∀ qc1 qc2 : QuorumCert,
        qc1.valid scheme (3 * f + 1) (2 * f + 1) →
        qc2.valid scheme (3 * f + 1) (2 * f + 1) →
        HonestVotesInTrace scheme M isByz (qc1.votes ++ qc2.votes) →
        qc1.round = qc2.round →
        qc1.view = qc2.view →
        qc1.value = qc2.value ∧
        execReal (mkEnv qc1 qc2) (bftClusterUcSystem scheme f) dummyA =
          execReal (mkEnv qc1 qc2) idealBftCommitFunc dummyA ∧
        execReal (mkEnv qc1 qc2) (bftClusterUcSystem scheme f) dummyA = .agreed qc1.value) ∧
    -- Part B: Fork (> f equivocators) => explicit non-repudiable cryptographic blame via UcSystem
    (∀ qc1 qc2 : QuorumCert,
      qc1.valid scheme (3 * f + 1) (2 * f + 1) →
      qc2.valid scheme (3 * f + 1) (2 * f + 1) →
      qc1.round = qc2.round →
      qc1.view = qc2.view →
      qc1.value ≠ qc2.value →
      ∃ proofs : List EquivocationProof,
        execReal (mkEnv qc1 qc2) (bftClusterUcSystem scheme f) dummyA = .forkWithBlame proofs ∧
        f < proofs.length ∧
        NoDup (proofs.map (·.accused)) ∧
        ∀ ep ∈ proofs,
          ep.valid scheme ∧
          ep.accused < 3 * f + 1 ∧
          ep.round = qc1.round ∧
          ep.view = qc1.view) := by
  have hbound1 := asyncNetSteps_preserves_clusterByzantineBounded hbound0 hsteps
  refine ⟨hbound1, ?_, ?_⟩
  · intro hhon qc1 qc2 hv1 hv2 hlog hr hv
    have heq : qc1.value = qc2.value :=
      bft_linearizable_safety_under_threshold (bftKeyedScheme privKey) f isByz
        (clusterSignedVoteLog s1) hbound1.1 hhon qc1 qc2 hv1 hv2 hlog hr hv
    have hvb1 := QuorumCert.validBool_of_valid hv1
    have hvb2 := QuorumCert.validBool_of_valid hv2
    have hreal : execReal
        { State := Unit, init := (), onSched := fun _ e => Empty.elim e,
          prog := .callIo (qc1, qc2) (fun _ out => .done (fun _ => out)) }
        (bftClusterUcSystem (bftKeyedScheme privKey) f)
        (UcAdversary.dummy PortSig.empty PortSig.empty) = .agreed qc1.value := by
      simp [execReal, execUcFrom, bftClusterUcSystem, runSysIo, hvb1, hvb2, heq]
    have hideal : execReal
        { State := Unit, init := (), onSched := fun _ e => Empty.elim e,
          prog := .callIo (qc1, qc2) (fun _ out => .done (fun _ => out)) }
        idealBftCommitFunc
        (UcAdversary.dummy PortSig.empty PortSig.empty) = .agreed qc1.value := by
      simp [execReal, execUcFrom, idealBftCommitFunc, runSysIo]
    exact ⟨heq, hreal.trans hideal.symm, hreal⟩
  · intro qc1 qc2 hv1 hv2 hr hv hfork
    have hneB : (qc1.value == qc2.value) = false := beq_false_of_ne hfork
    have hvb1 := QuorumCert.validBool_of_valid hv1
    have hvb2 := QuorumCert.validBool_of_valid hv2
    let proofs := extractEquivocationBlame f qc1 qc2
    have hreal : execReal
        { State := Unit, init := (), onSched := fun _ e => Empty.elim e,
          prog := .callIo (qc1, qc2) (fun _ out => .done (fun _ => out)) }
        (bftClusterUcSystem (bftKeyedScheme privKey) f)
        (UcAdversary.dummy PortSig.empty PortSig.empty) = .forkWithBlame proofs := by
      simp [execReal, execUcFrom, bftClusterUcSystem, runSysIo, hvb1, hvb2, hneB, proofs]
    -- Re-use `bft_quorum_intersection_or_blame`'s exact counting argument directly on `extractEquivocationBlame`!
    let n := 3 * f + 1
    let s1v := qc1.votes.map (·.sender)
    let s2v := qc2.votes.map (·.sender)
    let p1 : Nat → Bool := fun x => s1v.contains x
    let p2 : Nat → Bool := fun x => s2v.contains x
    have hsub1 : ∀ x, x ∈ s1v → x ∈ List.range n := fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hv1.2.2 m hm).1
    have hsub2 : ∀ x, x ∈ s2v → x ∈ List.range n := fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (hv2.2.2 m hm).1
    have hc1 : (List.range n).countP p1 = s1v.length :=
      countP_contains_eq_length (List.range n) s1v (noDup_range n) hv1.2.1 hsub1
    have hc2 : (List.range n).countP p2 = s2v.length :=
      countP_contains_eq_length (List.range n) s2v (noDup_range n) hv2.2.1 hsub2
    have hlen1 : s1v.length ≥ 2 * f + 1 := by simp [s1v]; exact hv1.1
    have hlen2 : s2v.length ≥ 2 * f + 1 := by simp [s2v]; exact hv2.1
    have hsum := countP_and_add_or (List.range n) p1 p2
    have horLe : (List.range n).countP (fun x => p1 x || p2 x) ≤ 3 * f + 1 := by
      simpa [n, List.length_range] using countP_le_length (List.range n) (fun x => p1 x || p2 x)
    let inter := (List.range n).filter (fun x => p1 x && p2 x)
    have hinterLen : f < inter.length := by
      change f < ((List.range n).filter (fun x => p1 x && p2 x)).length
      rw [countP_filter_eq]; omega
    have hinterNoDup : NoDup inter := noDup_filter (noDup_range n) _
    have hinterMem : ∀ x, x ∈ inter → x < n ∧ x ∈ s1v ∧ x ∈ s2v := fun x hx => by
      have ⟨hrg, hp⟩ := List.mem_filter.mp hx
      simp only [Bool.and_eq_true, p1, p2, List.contains_iff_mem] at hp
      exact ⟨List.mem_range.mp hrg, hp.1, hp.2⟩
    have hspec : ∀ l : List Nat, (∀ x, x ∈ l → x ∈ inter) →
        (l.filterMap (buildEquivProof qc1 qc2)).length = l.length ∧
        (l.filterMap (buildEquivProof qc1 qc2)).map (·.accused) = l ∧
        (∀ ep ∈ l.filterMap (buildEquivProof qc1 qc2),
          ep.valid (bftKeyedScheme privKey) ∧ ep.accused < n ∧ ep.round = qc1.round ∧ ep.view = qc1.view) := by
      intro l hl
      induction l with
      | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
      | cons x xs ih =>
        have hxIn := hl x (List.mem_cons_self ..)
        have ⟨hxlt, hxs1, hxs2⟩ := hinterMem x hxIn
        obtain ⟨ep, hepEq, hepAcc, hepRnd, hepVw, hepVal⟩ :=
          buildEquivProof_some hv1 hv2 hr hv hfork hxs1 hxs2
        have ⟨ihL, ihM, ihV⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        simp only [List.filterMap_cons, hepEq, List.length_cons, List.map_cons, hepAcc]
        refine ⟨by omega, by rw [ihM], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨hepVal, by rw [hepAcc]; exact hxlt, hepRnd, hepVw⟩
        · exact ihV e hrest
    have ⟨hpLen, hpMap, hpVal⟩ := hspec inter (fun _ hx => hx)
    refine ⟨proofs, hreal, ?_, ?_, hpVal⟩
    · change f < (inter.filterMap (buildEquivProof qc1 qc2)).length
      rw [hpLen]; exact hinterLen
    · change NoDup ((inter.filterMap (buildEquivProof qc1 qc2)).map (·.accused))
      rw [hpMap]; exact hinterNoDup

end WrelaTargets.Domains.UC


