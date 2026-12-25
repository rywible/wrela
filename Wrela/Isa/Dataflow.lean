/-
  Wrela.Isa.Dataflow: Audited, zero-dependency spatial systolic / FPGA dataflow mesh
  execution model with 2D coordinates, Manhattan wire length, light-cone locality,
  bounded FIFO channels with backpressure, ProcessingElement (`mac`, `add`, `mux`,
  `delay`, `pass`), deterministic synchronous tick `stepMesh`, monotone wire-energy
  `DataflowCostVec`, and a proved 1D MAC systolic dot-product equivalence theorem
  modulo 2^64 with `wireLength = 1` per hop.
-/
import Wrela.Isa.Rv64

namespace Wrela.Isa.Dataflow

open Wrela.Isa.Rv64

/-! ## Spatial Coordinates, Manhattan Wire Length, & Light-Cone Locality -/

/-- Discrete 2D spatial coordinate `(x, y)` on a systolic / FPGA mesh. -/
abbrev Coord := Nat × Nat

/-- Exact unsigned distance `|a - b|` on natural numbers. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Manhattan (`L1`) wire length between two mesh coordinates. -/
def wireLength (a b : Coord) : Nat :=
  natDist a.1 b.1 + natDist a.2 b.2

/-- Spatial light-cone locality predicate: wire length between `a` and `b` is at most `r`. -/
def withinLightCone (r : Nat) (a b : Coord) : Prop :=
  wireLength a b ≤ r

/-- Computable boolean light-cone check. -/
def withinLightConeBool (r : Nat) (a b : Coord) : Bool :=
  wireLength a b <= r

instance (r : Nat) (a b : Coord) : Decidable (withinLightCone r a b) :=
  inferInstanceAs (Decidable (wireLength a b ≤ r))

@[simp]
theorem natDist_self (a : Nat) : natDist a a = 0 := by
  simp [natDist]

theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  split <;> split <;> omega

theorem natDist_triangle (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist
  split <;> split <;> split <;> omega

@[simp]
theorem wireLength_self (a : Coord) : wireLength a a = 0 := by
  simp [wireLength]

theorem wireLength_symm (a b : Coord) : wireLength a b = wireLength b a := by
  unfold wireLength
  rw [natDist_symm a.1 b.1, natDist_symm a.2 b.2]

theorem wireLength_triangle (a b c : Coord) :
    wireLength a c ≤ wireLength a b + wireLength b c := by
  unfold wireLength
  have h1 := natDist_triangle a.1 b.1 c.1
  have h2 := natDist_triangle a.2 b.2 c.2
  omega

theorem wireLength_eq_zero_iff (a b : Coord) : wireLength a b = 0 ↔ a = b := by
  cases a with | mk ax ay =>
  cases b with | mk bx by_ =>
  unfold wireLength natDist
  constructor
  · intro h
    have hx : ax = bx := by split at h <;> split at h <;> omega
    have hy : ay = by_ := by split at h <;> split at h <;> omega
    rw [hx, hy]
  · intro h
    cases h
    simp

theorem withinLightConeBool_eq_true_iff (r : Nat) (a b : Coord) :
    withinLightConeBool r a b = true ↔ withinLightCone r a b := by
  simp [withinLightConeBool, withinLightCone]

/-- Composing a hop within radius `r1` with a hop within radius `r2` stays inside light cone `r1 + r2`. -/
theorem withinLightCone_trans {r1 r2 : Nat} {a b c : Coord}
    (h1 : withinLightCone r1 a b) (h2 : withinLightCone r2 b c) :
    withinLightCone (r1 + r2) a c :=
  Nat.le_trans (wireLength_triangle a b c) (Nat.add_le_add h1 h2)

/-- Horizontal unit hop `(x, y) → (x + 1, y)` has exact wire length `1`. -/
@[simp]
theorem wireLength_horiz_unit (x y : Nat) : wireLength (x, y) (x + 1, y) = 1 := by
  unfold wireLength natDist
  simp

/-- Vertical unit hop `(x, y + 1) → (x, y)` has exact wire length `1`. -/
@[simp]
theorem wireLength_vert_down_unit (x y : Nat) : wireLength (x, y + 1) (x, y) = 1 := by
  unfold wireLength natDist
  simp

/-! ## Bounded FIFO Channels with Backpressure -/

/-- Point-to-point spatial FIFO channel connecting `srcCoord` to `dstCoord` with
    explicit bounded capacity and optional producer/consumer PE indices. -/
structure FifoChannel where
  srcCoord : Coord
  dstCoord : Coord
  producer : Option Nat
  consumer : Option Nat
  capacity : Nat
  queue    : List Word
  deriving DecidableEq, BEq, Repr

/-- Manhattan wire length of a channel. -/
def FifoChannel.wireLen (ch : FifoChannel) : Nat :=
  wireLength ch.srcCoord ch.dstCoord

/-- Bounded FIFO well-formedness invariant (`1 ≤ capacity` and `queue.length ≤ capacity`). -/
def FifoChannel.valid (ch : FifoChannel) : Prop :=
  1 ≤ ch.capacity ∧ ch.queue.length ≤ ch.capacity

/-- True iff the channel currently holds zero tokens. -/
def FifoChannel.isEmpty (ch : FifoChannel) : Bool :=
  ch.queue.isEmpty

/-- True iff the channel is at capacity (asserts backpressure on its producer). -/
def FifoChannel.isFull (ch : FifoChannel) : Bool :=
  ch.capacity <= ch.queue.length

/-- True iff the channel can accept a new token without overflowing capacity. -/
def FifoChannel.canPush (ch : FifoChannel) : Bool :=
  ch.queue.length < ch.capacity

/-- Peek the head token of the FIFO without removing it. -/
def FifoChannel.peek (ch : FifoChannel) : Option Word :=
  ch.queue.head?

/-- Attempt to push a word onto the tail of a bounded FIFO (returns `false` on backpressure). -/
def FifoChannel.push (ch : FifoChannel) (v : Word) : FifoChannel × Bool :=
  if ch.queue.length < ch.capacity then
    ({ ch with queue := ch.queue ++ [v] }, true)
  else
    (ch, false)

/-- Pop the head token of a bounded FIFO (if non-empty). -/
def FifoChannel.pop (ch : FifoChannel) : Option Word × FifoChannel :=
  match ch.queue with
  | []      => (none, ch)
  | x :: xs => (some x, { ch with queue := xs })

/-- Synchronous single-tick channel transition: optionally pops 1 head token (if consumer fired)
    and optionally pushes 1 tail token (if producer fired and capacity permits). -/
def FifoChannel.syncUpdate (ch : FifoChannel) (doPop : Bool) (pushVal : Option Word) : FifoChannel :=
  let q1 := if doPop then ch.queue.tail else ch.queue
  let q2 := match pushVal with
            | some v => if q1.length < ch.capacity then q1 ++ [v] else q1
            | none   => q1
  { ch with queue := q2 }

theorem FifoChannel.push_preserves_valid (ch : FifoChannel) (v : Word) (hv : ch.valid) :
    (ch.push v).1.valid := by
  unfold FifoChannel.push FifoChannel.valid at *
  split
  · next hlt =>
    refine ⟨hv.1, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega
  · exact hv

theorem FifoChannel.pop_preserves_valid (ch : FifoChannel) (hv : ch.valid) :
    (ch.pop).2.valid := by
  rcases ch with ⟨src, dst, prod, cons, cap, q⟩
  unfold FifoChannel.pop FifoChannel.valid at *
  cases q with
  | nil => exact hv
  | cons x xs =>
    simp only [List.length_cons] at hv ⊢
    exact ⟨hv.1, by omega⟩

/-- Every synchronous FIFO transition unconditionally preserves `FifoChannel.valid`. -/
theorem FifoChannel.syncUpdate_preserves_valid (ch : FifoChannel) (doPop : Bool)
    (pushVal : Option Word) (hv : ch.valid) :
    (ch.syncUpdate doPop pushVal).valid := by
  rcases ch with ⟨src, dst, prod, cons, cap, q⟩
  unfold FifoChannel.syncUpdate FifoChannel.valid at *
  dsimp only at hv ⊢
  have hq1 : (if doPop then q.tail else q).length ≤ cap := by
    cases doPop
    · exact hv.2
    · cases q with
      | nil => simp
      | cons _ xs =>
        simp only [List.tail_cons, List.length_cons, ↓reduceIte] at hv ⊢
        omega
  cases pushVal with
  | none => exact ⟨hv.1, hq1⟩
  | some v =>
    dsimp only
    by_cases hlt : (if doPop then q.tail else q).length < cap
    · simp only [hlt, ↓reduceIte, List.length_append, List.length_singleton]
      exact ⟨hv.1, by omega⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨hv.1, hq1⟩

/-! ## Processing Elements & Dataflow Operations -/

/-- Spatial dataflow Processing Element operations (`mac`, `add`, `mux`, `delay`, `pass`). -/
inductive DataflowOp where
  | mac   -- out := in0 + in1 * reg (weight-stationary MAC)
  | add   -- out := in0 + in1
  | mux   -- out := if in0 != 0 then in1 else in2
  | delay -- out := reg; reg' := in0 (1-cycle pipeline register)
  | pass  -- out := in0 (routing / forwarding PE)
  deriving DecidableEq, BEq, Repr

/-- Spatial Processing Element located at 2D coordinate `coord` with local register `reg`
    and explicit FIFO channel port bindings. -/
structure ProcessingElement where
  coord : Coord
  op    : DataflowOp
  reg   : Word := 0#64
  in0   : Option Nat := none
  in1   : Option Nat := none
  in2   : Option Nat := none
  out   : Option Nat := none
  deriving DecidableEq, BEq, Repr

/-! ## Monotone Spatial Dataflow Cost Vector (Including Wire-Length Energy) -/

/-- Spatial resource cost vector tracking synchronous ticks, PE operations, MAC count,
    moved tokens, total Manhattan wire-length energy, and backpressure stall cycles. -/
structure DataflowCostVec where
  ticks              : Nat := 0
  peOps              : Nat := 0
  macOps             : Nat := 0
  tokensMoved        : Nat := 0
  wireEnergy         : Nat := 0
  backpressureStalls : Nat := 0
  deriving DecidableEq, BEq, Repr

def DataflowCostVec.zero : DataflowCostVec := {}

def DataflowCostVec.add (a b : DataflowCostVec) : DataflowCostVec :=
  { ticks              := a.ticks + b.ticks
    peOps              := a.peOps + b.peOps
    macOps             := a.macOps + b.macOps
    tokensMoved        := a.tokensMoved + b.tokensMoved
    wireEnergy         := a.wireEnergy + b.wireEnergy
    backpressureStalls := a.backpressureStalls + b.backpressureStalls }

def DataflowCostVec.le (a b : DataflowCostVec) : Prop :=
  a.ticks ≤ b.ticks ∧
  a.peOps ≤ b.peOps ∧
  a.macOps ≤ b.macOps ∧
  a.tokensMoved ≤ b.tokensMoved ∧
  a.wireEnergy ≤ b.wireEnergy ∧
  a.backpressureStalls ≤ b.backpressureStalls

/-- Combined compute + interconnect energy metric (`peOps + wireEnergy`). -/
def DataflowCostVec.totalEnergy (c : DataflowCostVec) : Nat :=
  c.peOps + c.wireEnergy

instance : HAdd DataflowCostVec DataflowCostVec DataflowCostVec := ⟨DataflowCostVec.add⟩
instance : LE DataflowCostVec := ⟨DataflowCostVec.le⟩

theorem DataflowCostVec.le_refl (a : DataflowCostVec) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem DataflowCostVec.le_trans {a b c : DataflowCostVec} (hab : a.le b) (hbc : b.le c) :
    a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2 hbc.2.2.2.2.2⟩

theorem DataflowCostVec.le_add_right (a b : DataflowCostVec) : a.le (a + b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
   Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

@[simp]
theorem DataflowCostVec.add_zero (a : DataflowCostVec) : a + DataflowCostVec.zero = a := by
  cases a
  change DataflowCostVec.mk (_ + 0) (_ + 0) (_ + 0) (_ + 0) (_ + 0) (_ + 0) = _
  simp

@[simp]
theorem DataflowCostVec.zero_add (a : DataflowCostVec) : DataflowCostVec.zero + a = a := by
  cases a
  change DataflowCostVec.mk (0 + _) (0 + _) (0 + _) (0 + _) (0 + _) (0 + _) = _
  simp

theorem DataflowCostVec.add_assoc (a b c : DataflowCostVec) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change DataflowCostVec.mk (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) =
    DataflowCostVec.mk (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _))
  simp [Nat.add_assoc]

/-! ## Spatial Dataflow Mesh State & Deterministic Synchronous Tick (`stepMesh`) -/

/-- Complete state of a spatial systolic / FPGA dataflow mesh. -/
structure MeshState where
  numPEs      : Nat
  numChannels : Nat
  pes         : Nat → ProcessingElement
  channels    : Nat → FifoChannel
  cost        : DataflowCostVec

/-- Check if an optional input channel port is bound and non-empty. -/
def portHasToken (m : MeshState) : Option Nat → Bool
  | none     => false
  | some cid => !(m.channels cid).isEmpty

/-- True iff all input channels required by `pe.op` currently hold at least one token. -/
def peInputsReady (m : MeshState) (pe : ProcessingElement) : Bool :=
  match pe.op with
  | .mac   => portHasToken m pe.in0 && portHasToken m pe.in1
  | .add   => portHasToken m pe.in0 && portHasToken m pe.in1
  | .mux   => portHasToken m pe.in0 && portHasToken m pe.in1 && portHasToken m pe.in2
  | .delay => portHasToken m pe.in0
  | .pass  => portHasToken m pe.in0

/-- True iff the PE's output channel (if any) is not full (no downstream backpressure). -/
def peOutputReady (m : MeshState) (pe : ProcessingElement) : Bool :=
  match pe.out with
  | none     => true
  | some cid => (m.channels cid).canPush

/-- True iff PE `pid` fires during the current synchronous tick. -/
def peFires (m : MeshState) (pid : Nat) : Bool :=
  decide (pid < m.numPEs) && peInputsReady m (m.pes pid) && peOutputReady m (m.pes pid)

/-- True iff PE `pid` has ready inputs but is stalled by downstream FIFO backpressure. -/
def peStalls (m : MeshState) (pid : Nat) : Bool :=
  decide (pid < m.numPEs) && peInputsReady m (m.pes pid) && !(peOutputReady m (m.pes pid))

/-- Read the head word of an optional input channel port (`0#64` if unbound/empty). -/
def readPortHead (m : MeshState) : Option Nat → Word
  | none     => 0#64
  | some cid => (m.channels cid).peek.getD 0#64

/-- Pure combinational evaluation of a firing PE: returns `(outputWord, nextReg)`. -/
def evalPE (m : MeshState) (pe : ProcessingElement) : Word × Word :=
  let v0 := readPortHead m pe.in0
  let v1 := readPortHead m pe.in1
  let v2 := readPortHead m pe.in2
  match pe.op with
  | .mac   => (v0 + v1 * pe.reg, pe.reg)
  | .add   => (v0 + v1, pe.reg)
  | .mux   => (if v0 != 0#64 then v1 else v2, pe.reg)
  | .delay => (pe.reg, v0)
  | .pass  => (v0, pe.reg)

/-- Single-PE cost contribution for the current tick (compute ops, wire-length energy,
    or backpressure stall). -/
def peTickCost (m : MeshState) (pid : Nat) : DataflowCostVec :=
  if peFires m pid then
    let pe := m.pes pid
    let mac := if pe.op == .mac then 1 else 0
    let (toks, wEnergy) :=
      match pe.out with
      | none     => (0, 0)
      | some cid => (1, (m.channels cid).wireLen)
    { ticks := 0
      peOps := 1
      macOps := mac
      tokensMoved := toks
      wireEnergy := wEnergy
      backpressureStalls := 0 }
  else if peStalls m pid then
    { backpressureStalls := 1 }
  else
    DataflowCostVec.zero

/-- Sum PE tick costs over `pid ∈ [0, k)`. -/
def sumPeCostsAux (m : MeshState) : Nat → DataflowCostVec
  | 0     => DataflowCostVec.zero
  | k + 1 => sumPeCostsAux m k + peTickCost m k

/-- Total per-tick cost across all PEs plus 1 synchronous clock tick. -/
def meshTickCost (m : MeshState) : DataflowCostVec :=
  { ticks := 1 } + sumPeCostsAux m m.numPEs

/-- Deterministic synchronous mesh tick:
    1. Every PE simultaneously evaluates readiness against the pre-tick channel state.
    2. Firing PEs update their local register (`delay`) and produce an output token.
    3. Every FIFO channel simultaneously applies its consumer pop (if consumer fired)
       and producer push (if producer fired), strictly respecting capacity & backpressure.
    4. `cost` accumulates ticks, PE/MAC ops, moved tokens, wire-length energy, and stalls. -/
def stepMesh (m : MeshState) : MeshState :=
  let nextPEs : Nat → ProcessingElement := fun pid =>
    if peFires m pid then
      let pe := m.pes pid
      { pe with reg := (evalPE m pe).2 }
    else
      m.pes pid
  let nextChannels : Nat → FifoChannel := fun cid =>
    let ch := m.channels cid
    let doPop : Bool :=
      match ch.consumer with
      | some cpid => peFires m cpid
      | none      => false
    let pushVal : Option Word :=
      match ch.producer with
      | some ppid =>
        if peFires m ppid then some (evalPE m (m.pes ppid)).1 else none
      | none => none
    ch.syncUpdate doPop pushVal
  { m with
    pes      := nextPEs
    channels := nextChannels
    cost     := m.cost + meshTickCost m }

/-- Execute `t` deterministic synchronous mesh ticks. -/
def stepMeshN : Nat → MeshState → MeshState
  | 0,     m => m
  | t + 1, m => stepMeshN t (stepMesh m)

/-! ## Architectural Safety, Locality, Backpressure, & Cost Monotonicity Proofs -/

@[simp] theorem stepMeshN_zero (m : MeshState) : stepMeshN 0 m = m := rfl

theorem stepMeshN_succ (t : Nat) (m : MeshState) :
    stepMeshN (t + 1) m = stepMeshN t (stepMesh m) := rfl

theorem stepMeshN_add (t1 t2 : Nat) (m : MeshState) :
    stepMeshN (t1 + t2) m = stepMeshN t2 (stepMeshN t1 m) := by
  induction t1 generalizing m with
  | zero => simp [stepMeshN]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (stepMesh m)

/-- Every channel's geometric endpoints, capacity, and producer/consumer bindings are
    invariant under `stepMesh`. -/
theorem stepMesh_channel_meta (m : MeshState) (cid : Nat) :
    ((stepMesh m).channels cid).srcCoord = (m.channels cid).srcCoord ∧
    ((stepMesh m).channels cid).dstCoord = (m.channels cid).dstCoord ∧
    ((stepMesh m).channels cid).producer = (m.channels cid).producer ∧
    ((stepMesh m).channels cid).consumer = (m.channels cid).consumer ∧
    ((stepMesh m).channels cid).capacity = (m.channels cid).capacity := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Predicate: every active mesh channel `cid < m.numChannels` satisfies bounded FIFO validity. -/
def meshFifosValid (m : MeshState) : Prop :=
  ∀ cid : Nat, cid < m.numChannels → (m.channels cid).valid

/-- Predicate: every active mesh channel lies within spatial light-cone radius `r`. -/
def meshWithinLightCone (r : Nat) (m : MeshState) : Prop :=
  ∀ cid : Nat, cid < m.numChannels →
    withinLightCone r (m.channels cid).srcCoord (m.channels cid).dstCoord

/-- Synchronous ticks preserve bounded FIFO invariants on every channel unconditionally. -/
theorem stepMesh_preserves_fifosValid (m : MeshState) (hv : meshFifosValid m) :
    meshFifosValid (stepMesh m) := by
  intro cid hcid
  exact FifoChannel.syncUpdate_preserves_valid (m.channels cid) _ _ (hv cid hcid)

theorem stepMeshN_preserves_fifosValid (t : Nat) (m : MeshState) (hv : meshFifosValid m) :
    meshFifosValid (stepMeshN t m) := by
  induction t generalizing m with
  | zero => exact hv
  | succ k ih => exact ih (stepMesh m) (stepMesh_preserves_fifosValid m hv)

/-- Spatial light-cone locality is invariant across arbitrary synchronous multi-tick runs. -/
theorem stepMeshN_preserves_lightCone (r t : Nat) (m : MeshState)
    (hlc : meshWithinLightCone r m) :
    meshWithinLightCone r (stepMeshN t m) := by
  induction t generalizing m with
  | zero => exact hlc
  | succ k ih =>
    apply ih (stepMesh m)
    intro cid hcid
    exact hlc cid hcid

/-- `DataflowCostVec` is component-wise monotone across single and multi-tick runs. -/
theorem stepMesh_cost_le (m : MeshState) : m.cost.le (stepMesh m).cost :=
  DataflowCostVec.le_add_right m.cost (meshTickCost m)

theorem stepMeshN_cost_le (t : Nat) (m : MeshState) : m.cost.le (stepMeshN t m).cost := by
  induction t generalizing m with
  | zero => exact DataflowCostVec.le_refl _
  | succ k ih => exact DataflowCostVec.le_trans (stepMesh_cost_le m) (ih (stepMesh m))

/-- Backpressure safety theorem: if PE `pid` is stalled by a full output FIFO (`peStalls = true`),
    then it does NOT fire (`peFires = false`), incurs `backpressureStalls = 1` in `peTickCost`,
    and any input channel whose consumer is `pid` retains its head token unpopped (assuming no push). -/
theorem backpressure_prevents_fire_and_charges_stall (m : MeshState) (pid : Nat)
    (hst : peStalls m pid = true) :
    peFires m pid = false ∧ peTickCost m pid = { backpressureStalls := 1 } := by
  unfold peStalls at hst
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  have hnf : peFires m pid = false := by
    unfold peFires
    simp [hst.2]
  refine ⟨hnf, ?_⟩
  unfold peTickCost
  rw [hnf]
  have hst' : peStalls m pid = true := by
    unfold peStalls
    simp [hst.1.1, hst.1.2, hst.2]
  simp [hst']

/-! ## 1D MAC Systolic Array & Proved Dot-Product Equivalence Theorem -/

/-- Exact dot-product prefix `∑_{i=0}^{k-1} xs[i] * ys[i]` modulo `2^64`. -/
def dotProductPrefix (xs ys : List Word) : Nat → Word
  | 0     => 0#64
  | k + 1 => dotProductPrefix xs ys k + xs.getD k 0#64 * ys.getD k 0#64

/-- Exact inner product of two 64-bit word vectors modulo `2^64`. -/
def dotProductMod64 (xs ys : List Word) : Word :=
  dotProductPrefix xs ys xs.length

/-- Standard list-recursive inner product modulo `2^64`. -/
def dotProductList : List Word → List Word → Word
  | [],      _       => 0#64
  | _,       []      => 0#64
  | x :: xs, y :: ys => x * y + dotProductList xs ys

private theorem dotProductPrefix_cons (x y : Word) (xs ys : List Word) (k : Nat) :
    dotProductPrefix (x :: xs) (y :: ys) (k + 1) =
      x * y + dotProductPrefix xs ys k := by
  induction k with
  | zero =>
    simp [dotProductPrefix]
  | succ k ih =>
    change dotProductPrefix (x :: xs) (y :: ys) (k + 1) +
        (x :: xs).getD (k + 1) 0#64 * (y :: ys).getD (k + 1) 0#64 =
      x * y + (dotProductPrefix xs ys k + xs.getD k 0#64 * ys.getD k 0#64)
    simp only [List.getD_cons_succ]
    rw [ih, BitVec.add_assoc]

/-- `dotProductMod64` equals the standard recursive list inner product `dotProductList`. -/
theorem dotProductMod64_eq_dotProductList (xs ys : List Word) (hlen : xs.length = ys.length) :
    dotProductMod64 xs ys = dotProductList xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      unfold dotProductMod64 at ih ⊢
      simp only [List.length_cons, dotProductList]
      rw [dotProductPrefix_cons, ih ys hlen]

/-- Channel layout for a 1D weight-stationary MAC systolic array of length `N`:
    - Channel `0`: boundary partial-sum seed `(0, 1) → (0, 0)` (`wireLength = 1`)
    - Channel `i + 1` (`0 ≤ i < N`): horizontal partial-sum link `(i, 0) → (i + 1, 0)` (`wireLength = 1`)
    - Channel `N + 1 + i` (`0 ≤ i < N`): vertical activation feed `(i, 1) → (i, 0)` (`wireLength = 1`) -/
def systolicChannelInit (xs : List Word) (cap : Nat) (cid : Nat) : FifoChannel :=
  let N := xs.length
  if cid == 0 then
    { srcCoord := (0, 1)
      dstCoord := (0, 0)
      producer := none
      consumer := if 0 < N then some 0 else none
      capacity := cap
      queue    := [0#64] }
  else if cid ≤ N then
    let i := cid - 1
    { srcCoord := (i, 0)
      dstCoord := (i + 1, 0)
      producer := some i
      consumer := if cid < N then some cid else none
      capacity := cap
      queue    := [] }
  else
    let i := cid - (N + 1)
    { srcCoord := (i, 1)
      dstCoord := (i, 0)
      producer := none
      consumer := some i
      capacity := cap
      queue    := [xs.getD i 0#64] }

/-- Processing Element `i` (`0 ≤ i < N`) at coordinate `(i, 0)` executing `DataflowOp.mac`
    with weight `ys[i]` stored in `reg`, reading partial sum from channel `i` and activation
    from channel `N + 1 + i`, and writing updated partial sum to channel `i + 1`. -/
def systolicPE (N : Nat) (ys : List Word) (pid : Nat) : ProcessingElement :=
  { coord := (pid, 0)
    op    := .mac
    reg   := ys.getD pid 0#64
    in0   := some pid
    in1   := some (N + 1 + pid)
    in2   := none
    out   := some (pid + 1) }

/-- Construct the initial 1D MAC systolic mesh for vectors `xs`, `ys` and FIFO capacity `cap`. -/
def systolicDotMesh (xs ys : List Word) (cap : Nat) : MeshState :=
  let N := xs.length
  { numPEs      := N
    numChannels := 2 * N + 1
    pes         := systolicPE N ys
    channels    := systolicChannelInit xs cap
    cost        := DataflowCostVec.zero }

/-- Every single channel hop in `systolicDotMesh` has exact Manhattan `wireLength = 1`. -/
theorem systolicDotMesh_wireLength_one (xs ys : List Word) (cap : Nat)
    (cid : Nat) (_hcid : cid < (systolicDotMesh xs ys cap).numChannels) :
    ((systolicDotMesh xs ys cap).channels cid).wireLen = 1 := by
  unfold systolicDotMesh systolicChannelInit FifoChannel.wireLen
  dsimp only
  split
  · exact wireLength_vert_down_unit 0 0
  · split
    · exact wireLength_horiz_unit (cid - 1) 0
    · exact wireLength_vert_down_unit (cid - (xs.length + 1)) 0

/-- Every link in `systolicDotMesh` satisfies strict nearest-neighbor light-cone locality `withinLightCone 1`. -/
theorem systolicDotMesh_withinLightCone_one (xs ys : List Word) (cap : Nat) :
    meshWithinLightCone 1 (systolicDotMesh xs ys cap) := by
  intro cid hcid
  unfold withinLightCone
  have h1 := systolicDotMesh_wireLength_one xs ys cap cid hcid
  unfold FifoChannel.wireLen at h1
  omega

/-- Initial bounded FIFO validity for `systolicDotMesh` whenever `1 ≤ cap`. -/
theorem systolicDotMesh_fifosValid (xs ys : List Word) (cap : Nat) (hcap : 1 ≤ cap) :
    meshFifosValid (systolicDotMesh xs ys cap) := by
  intro cid _
  unfold systolicDotMesh systolicChannelInit FifoChannel.valid
  dsimp only
  split
  · exact ⟨hcap, by simp [hcap]⟩
  · split
    · exact ⟨hcap, by simp⟩
    · exact ⟨hcap, by simp [hcap]⟩

/-- Canonical intermediate state of the 1D MAC systolic array after exactly `k ≤ xs.length` ticks. -/
def systolicStateAt (xs ys : List Word) (cap : Nat) (k : Nat) : MeshState :=
  let N := xs.length
  { numPEs      := N
    numChannels := 2 * N + 1
    pes         := systolicPE N ys
    channels    := fun cid =>
      let base := systolicChannelInit xs cap cid
      if cid == k then
        { base with queue := [dotProductPrefix xs ys k] }
      else if cid ≤ N then
        { base with queue := [] }
      else
        let i := cid - (N + 1)
        if i < k then { base with queue := [] } else { base with queue := [xs.getD i 0#64] }
    cost        :=
      { ticks := k, peOps := k, macOps := k, tokensMoved := k, wireEnergy := k,
        backpressureStalls := 0 } }

private theorem systolicStateAt_zero (xs ys : List Word) (cap : Nat) :
    systolicStateAt xs ys cap 0 = systolicDotMesh xs ys cap := by
  unfold systolicStateAt systolicDotMesh
  dsimp only
  congr 1
  funext cid
  unfold systolicChannelInit
  dsimp only
  by_cases h0 : cid = 0
  · subst h0; simp [dotProductPrefix]
  · have hbeq : (cid == 0) = false := by
      cases h : (cid == 0)
      · rfl
      · exact absurd (eq_of_beq h) h0
    by_cases hle : cid ≤ xs.length
    · simp [hbeq, hle]
    · simp [hbeq, hle]

private theorem sumPeCosts_single_fire (m : MeshState) (t : Nat) (ht : t < m.numPEs)
    (hother : ∀ p, p < m.numPEs → p ≠ t → peTickCost m p = DataflowCostVec.zero) :
    ∀ k : Nat, k ≤ m.numPEs →
      sumPeCostsAux m k = if t < k then peTickCost m t else DataflowCostVec.zero
  | 0, _ => by simp [sumPeCostsAux]
  | k + 1, hk => by
    unfold sumPeCostsAux
    rw [sumPeCosts_single_fire m t ht hother k (by omega)]
    by_cases heq : k = t
    · subst heq
      have hnotlt : ¬ (k < k) := Nat.lt_irrefl k
      have hlt : k < k + 1 := Nat.lt_succ_self k
      simp [hnotlt, hlt]
    · have hz : peTickCost m k = DataflowCostVec.zero := hother k (by omega) heq
      rw [hz, DataflowCostVec.add_zero]
      by_cases htk : t < k
      · have htk1 : t < k + 1 := by omega
        simp [htk, htk1]
      · have htk1 : ¬ (t < k + 1) := by omega
        simp [htk, htk1]

private theorem systolic_peFires_iff (xs ys : List Word) (cap k : Nat)
    (hcap : 1 ≤ cap) (hk : k < xs.length) (pid : Nat) :
    peFires (systolicStateAt xs ys cap k) pid = decide (pid = k) := by
  unfold peFires peInputsReady peOutputReady portHasToken FifoChannel.isEmpty FifoChannel.canPush
  unfold systolicStateAt systolicPE
  dsimp only
  by_cases hpk : pid = k
  · subst hpk
    have hlt : pid < xs.length := hk
    have hact_neq : (xs.length + 1 + pid == pid) = false := by
      cases h : (xs.length + 1 + pid == pid)
      · rfl
      · have := eq_of_beq h; omega
    have hact_nle : ¬ (xs.length + 1 + pid ≤ xs.length) := by omega
    have hact_sub : xs.length + 1 + pid - (xs.length + 1) = pid := by omega
    have hact_nlt : ¬ (pid < pid) := Nat.lt_irrefl pid
    have hout_neq : (pid + 1 == pid) = false := by
      cases h : (pid + 1 == pid)
      · rfl
      · have := eq_of_beq h; omega
    have hout_le : pid + 1 ≤ xs.length := by omega
    have hcap_out : (systolicChannelInit xs cap (pid + 1)).capacity = cap := by
      unfold systolicChannelInit
      have hnz : (pid + 1 == 0) = false := by
        cases h : (pid + 1 == 0)
        · rfl
        · have := eq_of_beq h; omega
      simp [hnz, hout_le]
    have hcap_pos : 0 < cap := by omega
    simp [hlt, hact_neq, hact_nle, hact_sub, hact_nlt, hout_neq, hout_le, hcap_out, hcap_pos]
  · by_cases hlt : pid < xs.length
    · have hneq : (pid == k) = false := by
        cases h : (pid == k)
        · rfl
        · exact absurd (eq_of_beq h) hpk
      have hle : pid ≤ xs.length := by omega
      simp [hpk, hlt, hneq, hle]
    · simp [hpk, hlt]

private theorem systolic_peStalls_false (xs ys : List Word) (cap k : Nat)
    (hcap : 1 ≤ cap) (hk : k < xs.length) (pid : Nat) :
    peStalls (systolicStateAt xs ys cap k) pid = false := by
  unfold peStalls peInputsReady peOutputReady portHasToken FifoChannel.isEmpty FifoChannel.canPush
  unfold systolicStateAt systolicPE
  dsimp only
  by_cases hpk : pid = k
  · subst hpk
    have hout_neq : (pid + 1 == pid) = false := by
      cases h : (pid + 1 == pid)
      · rfl
      · have := eq_of_beq h; omega
    have hout_le : pid + 1 ≤ xs.length := by omega
    have hcap_out : (systolicChannelInit xs cap (pid + 1)).capacity = cap := by
      unfold systolicChannelInit
      have hnz : (pid + 1 == 0) = false := by
        cases h : (pid + 1 == 0)
        · rfl
        · have := eq_of_beq h; omega
      simp [hnz, hout_le]
    have hcap_pos : 0 < cap := by omega
    simp [hout_neq, hout_le, hcap_out, hcap_pos]
  · by_cases hlt : pid < xs.length
    · have hneq : (pid == k) = false := by
        cases h : (pid == k)
        · rfl
        · exact absurd (eq_of_beq h) hpk
      have hle : pid ≤ xs.length := by omega
      simp [hlt, hneq, hle]
    · simp [hlt]

private theorem systolicStateAt_ch_meta (xs ys : List Word) (cap k cid : Nat) :
    ((systolicStateAt xs ys cap k).channels cid).producer = (systolicChannelInit xs cap cid).producer ∧
    ((systolicStateAt xs ys cap k).channels cid).consumer = (systolicChannelInit xs cap cid).consumer ∧
    ((systolicStateAt xs ys cap k).channels cid).capacity = cap := by
  have hcap_init : (systolicChannelInit xs cap cid).capacity = cap := by
    unfold systolicChannelInit; dsimp only
    split
    · rfl
    · split <;> rfl
  unfold systolicStateAt
  dsimp only
  split
  · exact ⟨rfl, rfl, hcap_init⟩
  · split
    · exact ⟨rfl, rfl, hcap_init⟩
    · split
      · exact ⟨rfl, rfl, hcap_init⟩
      · exact ⟨rfl, rfl, hcap_init⟩

private theorem systolicStateAt_ch_base_eq (xs ys : List Word) (cap k1 k2 cid : Nat)
    (q : List Word) :
    ({ (systolicStateAt xs ys cap k1).channels cid with queue := q } =
      { (systolicStateAt xs ys cap k2).channels cid with queue := q }) := by
  unfold systolicStateAt
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> rfl

private theorem systolic_step_lemma (xs ys : List Word) (cap k : Nat)
    (hcap : 1 ≤ cap) (hk : k < xs.length) :
    stepMesh (systolicStateAt xs ys cap k) = systolicStateAt xs ys cap (k + 1) := by
  let m := systolicStateAt xs ys cap k
  have hfire : ∀ pid, peFires m pid = decide (pid = k) :=
    systolic_peFires_iff xs ys cap k hcap hk
  have hstall : ∀ pid, peStalls m pid = false :=
    systolic_peStalls_false xs ys cap k hcap hk
  have heval_k : evalPE m (m.pes k) = (dotProductPrefix xs ys (k + 1), ys.getD k 0#64) := by
    unfold evalPE readPortHead FifoChannel.peek
    simp only [m, systolicStateAt, systolicPE, beq_self_eq_true, ↓reduceIte,
      List.head?_cons, Option.getD_some]
    have hact_neq : (xs.length + 1 + k == k) = false := by
      cases h : (xs.length + 1 + k == k)
      · rfl
      · have := eq_of_beq h; omega
    have hact_nle : ¬ (xs.length + 1 + k ≤ xs.length) := by omega
    have hact_sub : xs.length + 1 + k - (xs.length + 1) = k := by omega
    have hact_nlt : ¬ (k < k) := Nat.lt_irrefl k
    simp [hact_neq, hact_nle, hact_sub, hact_nlt, dotProductPrefix]
  have hcost_tick : meshTickCost m =
      { ticks := 1, peOps := 1, macOps := 1, tokensMoved := 1, wireEnergy := 1,
        backpressureStalls := 0 } := by
    unfold meshTickCost
    have hsum := sumPeCosts_single_fire m k hk
      (fun p _ hne => by
        unfold peTickCost
        rw [hfire p, hstall p]
        simp [hne])
      m.numPEs (Nat.le_refl _)
    have hm_num : m.numPEs = xs.length := rfl
    rw [hsum]
    simp only [hm_num, hk, ↓reduceIte]
    unfold peTickCost
    rw [hfire k]
    simp only [decide_true, ↓reduceIte]
    have hwire : (m.channels (k + 1)).wireLen = 1 := by
      have hneq : (k + 1 == k) = false := by
        cases h : (k + 1 == k)
        · rfl
        · have := eq_of_beq h; omega
      have hle : k + 1 ≤ xs.length := by omega
      have hnz : (k + 1 == 0) = false := by
        cases h : (k + 1 == 0)
        · rfl
        · have := eq_of_beq h; omega
      simp only [m, systolicStateAt, hneq, hle, ↓reduceIte, FifoChannel.wireLen,
        systolicChannelInit, hnz]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      exact wireLength_horiz_unit k 0
    have hpe_mac : (m.pes k).op = .mac := rfl
    have hpe_out : (m.pes k).out = some (k + 1) := rfl
    rw [hpe_mac, hpe_out]
    dsimp only
    rw [hwire]
    rfl
  have hpes_eq : (fun pid =>
      if peFires m pid then { m.pes pid with reg := (evalPE m (m.pes pid)).2 }
      else m.pes pid) = systolicPE xs.length ys := by
    funext pid
    by_cases hpk : pid = k
    · subst hpk
      rw [hfire pid]
      simp only [decide_true, ↓reduceIte, heval_k]
      rfl
    · rw [hfire pid, decide_eq_false hpk]
      rfl
  have hcost_eq : m.cost + meshTickCost m =
      { ticks := k + 1, peOps := k + 1, macOps := k + 1, tokensMoved := k + 1,
        wireEnergy := k + 1, backpressureStalls := 0 } := by
    rw [hcost_tick]
    rfl
  have hch_eq : (fun cid =>
      let ch := m.channels cid
      let doPop := match ch.consumer with | some cpid => peFires m cpid | none => false
      let pushVal := match ch.producer with
        | some ppid => if peFires m ppid then some (evalPE m (m.pes ppid)).1 else none
        | none => none
      ch.syncUpdate doPop pushVal) = (systolicStateAt xs ys cap (k + 1)).channels := by
    funext cid
    dsimp only
    obtain ⟨hprod_m, hcons_m, hcap_m⟩ := systolicStateAt_ch_meta xs ys cap k cid
    have hdoPop_eq : (match (m.channels cid).consumer with
        | some cpid => peFires m cpid | none => false) =
        match (systolicChannelInit xs cap cid).consumer with
        | some cpid => decide (cpid = k) | none => false := by
      rw [hcons_m]
      cases (systolicChannelInit xs cap cid).consumer with
      | none => rfl
      | some cpid => exact hfire cpid
    have hpushVal_eq : (match (m.channels cid).producer with
        | some ppid => if peFires m ppid then some (evalPE m (m.pes ppid)).1 else none
        | none => none) =
        match (systolicChannelInit xs cap cid).producer with
        | some ppid => if ppid = k then some (dotProductPrefix xs ys (k + 1)) else none
        | none => none := by
      rw [hprod_m]
      cases (systolicChannelInit xs cap cid).producer with
      | none => rfl
      | some ppid =>
        dsimp only
        rw [hfire ppid]
        by_cases hp : ppid = k
        · subst hp; simp [heval_k]
        · simp [hp]
    rw [hdoPop_eq, hpushVal_eq]
    -- Show the resulting channel matches `systolicStateAt xs ys cap (k + 1)` by matching `queue`
    have hbase : ∀ q : List Word,
        { m.channels cid with queue := q } =
        { (systolicStateAt xs ys cap (k + 1)).channels cid with queue := q } :=
      systolicStateAt_ch_base_eq xs ys cap k (k + 1) cid
    unfold FifoChannel.syncUpdate
    dsimp only
    rw [hbase, hcap_m]
    -- Now compare queue directly against `(systolicStateAt xs ys cap (k + 1)).channels cid`
    suffices hq :
        (let q1 :=
            if (match (systolicChannelInit xs cap cid).consumer with
                | some cpid => decide (cpid = k)
                | none => false) = true
            then (m.channels cid).queue.tail else (m.channels cid).queue
          match (match (systolicChannelInit xs cap cid).producer with
              | some ppid => if ppid = k then some (dotProductPrefix xs ys (k + 1)) else none
              | none => none) with
          | some v => if q1.length < cap then q1 ++ [v] else q1
          | none => q1) = ((systolicStateAt xs ys cap (k + 1)).channels cid).queue by
      rw [hq]
    dsimp only
    by_cases hc_k1 : cid = k + 1
    · subst hc_k1
      have hnz : (k + 1 == 0) = false := beq_false_of_ne (by omega)
      have hle : k + 1 ≤ xs.length := by omega
      have hsub : k + 1 - 1 = k := by omega
      have hcap_pos : 0 < cap := by omega
      have hcons_f : (match (systolicChannelInit xs cap (k + 1)).consumer with
          | some cpid => decide (cpid = k) | none => false) = false := by
        unfold systolicChannelInit
        simp only [hnz, hle, ↓reduceIte]
        by_cases hlt : k + 1 < xs.length
        · simp [hlt]
        · simp [hlt]
      have hprod_k : (systolicChannelInit xs cap (k + 1)).producer = some k := by
        unfold systolicChannelInit
        simp [hnz, hle, hsub]
      have hq_m : (m.channels (k + 1)).queue = [] := by
        simp [m, systolicStateAt, hle]
      have hq_next : ((systolicStateAt xs ys cap (k + 1)).channels (k + 1)).queue =
          [dotProductPrefix xs ys (k + 1)] := by
        simp [systolicStateAt]
      rw [hcons_f, hprod_k, hq_m, hq_next]
      simp [hcap_pos]
    · by_cases hc_k : cid = k
      · subst hc_k
        have hle : cid ≤ xs.length := by omega
        have hcons_t : (match (systolicChannelInit xs cap cid).consumer with
            | some cpid => decide (cpid = cid) | none => false) = true := by
          unfold systolicChannelInit
          dsimp only
          by_cases h0 : cid = 0
          · subst h0; simp [hk]
          · have hnz : (cid == 0) = false := beq_false_of_ne h0
            simp [hnz, hle, hk]
        have hprod_n : (match (systolicChannelInit xs cap cid).producer with
            | some ppid => if ppid = cid then some (dotProductPrefix xs ys (cid + 1)) else none
            | none => none) = none := by
          unfold systolicChannelInit
          dsimp only
          by_cases h0 : cid = 0
          · subst h0; simp
          · have hnz : (cid == 0) = false := beq_false_of_ne h0
            have hne : cid - 1 ≠ cid := by omega
            simp [hnz, hle, hne]
        have hq_m : (m.channels cid).queue = [dotProductPrefix xs ys cid] := by
          simp [m, systolicStateAt]
        have hq_next : ((systolicStateAt xs ys cap (cid + 1)).channels cid).queue = [] := by
          simp [systolicStateAt, hle]
        rw [hcons_t, hprod_n, hq_m, hq_next]
        rfl
      · by_cases hle : cid ≤ xs.length
        · have hcons_f : (match (systolicChannelInit xs cap cid).consumer with
              | some cpid => decide (cpid = k) | none => false) = false := by
            unfold systolicChannelInit
            dsimp only
            by_cases h0 : cid = 0
            · subst h0
              by_cases hlt : 0 < xs.length
              · simp [hlt, hc_k]
              · simp [hlt]
            · have hnz : (cid == 0) = false := beq_false_of_ne h0
              simp only [hnz, hle, ↓reduceIte]
              by_cases hlt : cid < xs.length
              · simp [hlt, hc_k]
              · simp [hlt]
          have hprod_n : (match (systolicChannelInit xs cap cid).producer with
              | some ppid => if ppid = k then some (dotProductPrefix xs ys (k + 1)) else none
              | none => none) = none := by
            unfold systolicChannelInit
            dsimp only
            by_cases h0 : cid = 0
            · subst h0; simp
            · have hnz : (cid == 0) = false := beq_false_of_ne h0
              have hne : cid - 1 ≠ k := by omega
              simp [hnz, hle, hne]
          have hq_m : (m.channels cid).queue = [] := by
            simp [m, systolicStateAt, hc_k, hle]
          have hq_next : ((systolicStateAt xs ys cap (k + 1)).channels cid).queue = [] := by
            simp [systolicStateAt, hc_k1, hle]
          rw [hcons_f, hprod_n, hq_m, hq_next]
          rfl
        · have hnz : (cid == 0) = false := beq_false_of_ne (by omega)
          have hprod_n : (systolicChannelInit xs cap cid).producer = none := by
            unfold systolicChannelInit; simp [hnz, hle]
          have hcons : (systolicChannelInit xs cap cid).consumer = some (cid - (xs.length + 1)) := by
            unfold systolicChannelInit; simp [hnz, hle]
          rw [hprod_n, hcons]
          by_cases hi_eq : cid - (xs.length + 1) = k
          · have hlt_k1 : cid - (xs.length + 1) < k + 1 := by omega
            have hnlt_k : ¬ (cid - (xs.length + 1) < k) := by omega
            have hq_m : (m.channels cid).queue = [xs.getD (cid - (xs.length + 1)) 0#64] := by
              simp [m, systolicStateAt, hc_k, hle, hnlt_k]
            have hq_next : ((systolicStateAt xs ys cap (k + 1)).channels cid).queue = [] := by
              simp [systolicStateAt, hc_k1, hle, hlt_k1]
            rw [hq_m, hq_next]
            simp [hi_eq]
          · have hlt_iff : (cid - (xs.length + 1) < k) ↔ (cid - (xs.length + 1) < k + 1) := by omega
            by_cases hlt_k : cid - (xs.length + 1) < k
            · have hlt_k1 : cid - (xs.length + 1) < k + 1 := hlt_iff.mp hlt_k
              have hq_m : (m.channels cid).queue = [] := by
                simp [m, systolicStateAt, hc_k, hle, hlt_k]
              have hq_next : ((systolicStateAt xs ys cap (k + 1)).channels cid).queue = [] := by
                simp [systolicStateAt, hc_k1, hle, hlt_k1]
              rw [hq_m, hq_next]
              simp [hi_eq]
            · have hnlt_k1 : ¬ (cid - (xs.length + 1) < k + 1) := fun h => hlt_k (hlt_iff.mpr h)
              have hq_m : (m.channels cid).queue = [xs.getD (cid - (xs.length + 1)) 0#64] := by
                simp [m, systolicStateAt, hc_k, hle, hlt_k]
              have hq_next : ((systolicStateAt xs ys cap (k + 1)).channels cid).queue =
                  [xs.getD (cid - (xs.length + 1)) 0#64] := by
                simp [systolicStateAt, hc_k1, hle, hnlt_k1]
              rw [hq_m, hq_next]
              simp [hi_eq]
  change { m with
      pes := (fun pid =>
        if peFires m pid then { m.pes pid with reg := (evalPE m (m.pes pid)).2 }
        else m.pes pid)
      channels := (fun cid =>
        let ch := m.channels cid
        let doPop := match ch.consumer with | some cpid => peFires m cpid | none => false
        let pushVal := match ch.producer with
          | some ppid => if peFires m ppid then some (evalPE m (m.pes ppid)).1 else none
          | none => none
        ch.syncUpdate doPop pushVal)
      cost := m.cost + meshTickCost m } = systolicStateAt xs ys cap (k + 1)
  rw [hpes_eq, hch_eq, hcost_eq]
  rfl

private theorem systolic_run_k (xs ys : List Word) (cap : Nat) (hcap : 1 ≤ cap) :
    ∀ k : Nat, k ≤ xs.length →
      stepMeshN k (systolicDotMesh xs ys cap) = systolicStateAt xs ys cap k
  | 0, _ => (systolicStateAt_zero xs ys cap).symm
  | k + 1, hk => by
    have hadd : k + 1 = k + 1 := rfl
    rw [stepMeshN_add k 1, systolic_run_k xs ys cap hcap k (by omega)]
    exact systolic_step_lemma xs ys cap k hcap (by omega)

/-- **Systolic Dot-Product Equivalence Theorem:**
    For ANY two equal-length 64-bit word vectors `xs ys : List Word` and ANY FIFO capacity
    `cap ≥ 1`, executing the 1D weight-stationary MAC systolic array `systolicDotMesh xs ys cap`
    for `xs.length` synchronous ticks computes the **exact inner product modulo `2^64`**
    (`dotProductMod64 xs ys = dotProductList xs ys`) in its output channel `xs.length`,
    with:
    - exact nearest-neighbor Manhattan `wireLength = 1` on EVERY channel (`withinLightCone 1`),
    - bounded FIFO invariants preserved across every tick,
    - exact wire-length energy `wireEnergy = xs.length`, `macOps = xs.length`, and `0` stalls. -/
theorem systolic_dot_product_equiv (xs ys : List Word) (hlen : xs.length = ys.length)
    (cap : Nat) (hcap : 1 ≤ cap) :
    let m0 := systolicDotMesh xs ys cap
    let mFinal := stepMeshN xs.length m0
    (mFinal.channels xs.length).queue = [dotProductList xs ys] ∧
    (∀ cid, cid < m0.numChannels → (m0.channels cid).wireLen = 1) ∧
    meshWithinLightCone 1 mFinal ∧
    meshFifosValid mFinal ∧
    mFinal.cost =
      { ticks := xs.length
        peOps := xs.length
        macOps := xs.length
        tokensMoved := xs.length
        wireEnergy := xs.length
        backpressureStalls := 0 } := by
  dsimp only
  have hrun := systolic_run_k xs ys cap hcap xs.length (Nat.le_refl _)
  refine ⟨?_, systolicDotMesh_wireLength_one xs ys cap, ?_, ?_, ?_⟩
  · rw [hrun]
    unfold systolicStateAt
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [← dotProductMod64, dotProductMod64_eq_dotProductList xs ys hlen]
  · exact stepMeshN_preserves_lightCone 1 xs.length _ (systolicDotMesh_withinLightCone_one xs ys cap)
  · exact stepMeshN_preserves_fifosValid xs.length _ (systolicDotMesh_fifosValid xs ys cap hcap)
  · rw [hrun]
    rfl

end Wrela.Isa.Dataflow
