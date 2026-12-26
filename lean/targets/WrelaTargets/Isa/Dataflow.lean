/-
  WrelaTargets.Isa.Dataflow: Audited, zero-dependency spatial systolic / FPGA dataflow mesh
  execution model with 2D coordinates, Manhattan wire length, light-cone locality,
  bounded FIFO channels with backpressure, ProcessingElement (`mac`, `add`, `mux`,
  `delay`, `pass`), deterministic synchronous tick `stepMesh`, monotone wire-energy
  `DataflowCostVec`, and a proved 1D MAC systolic dot-product equivalence theorem
  modulo 2^64 with `wireLength = 1` per hop.
-/
import WrelaCore.Isa.Rv64

namespace WrelaTargets.Isa.Dataflow

open WrelaCore.Isa.Rv64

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

/-- Spatial dataflow Processing Element operations (`mac`, `add`, `sub`, `cmpLt`, `cmpEq`,
    `mux`, `delay`, `pass`, `fork`). -/
inductive DataflowOp where
  | mac   -- out := in0 + in1 * reg (weight-stationary MAC)
  | add   -- out := in0 + in1
  | sub   -- out := in0 - in1
  | cmpLt -- out := if BitVec.ult in0 in1 then 1#64 else 0#64
  | cmpEq -- out := if in0 == in1 then 1#64 else 0#64
  | mux   -- out := if in0 != 0 then in1 else in2
  | delay -- out := reg; reg' := in0 (1-cycle pipeline register)
  | pass  -- out := in0 (routing / forwarding PE)
  | fork  -- out := in0, out1 := in0 (1-to-2 spatial fan-out duplicator)
  deriving DecidableEq, BEq, Repr

/-- Spatial Processing Element located at 2D coordinate `coord` with local register `reg`
    and explicit FIFO channel port bindings (including secondary fan-out port `out1` for `fork`). -/
structure ProcessingElement where
  coord : Coord
  op    : DataflowOp
  reg   : Word := 0#64
  in0   : Option Nat := none
  in1   : Option Nat := none
  in2   : Option Nat := none
  out   : Option Nat := none
  out1  : Option Nat := none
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
  | .sub   => portHasToken m pe.in0 && portHasToken m pe.in1
  | .cmpLt => portHasToken m pe.in0 && portHasToken m pe.in1
  | .cmpEq => portHasToken m pe.in0 && portHasToken m pe.in1
  | .mux   => portHasToken m pe.in0 && portHasToken m pe.in1 && portHasToken m pe.in2
  | .delay => portHasToken m pe.in0
  | .pass  => portHasToken m pe.in0
  | .fork  => portHasToken m pe.in0

/-- True iff the PE's output channel(s) are not full (no downstream backpressure).
    For `.fork`, BOTH `pe.out` and `pe.out1` must have available capacity so fan-out never drops tokens. -/
def peOutputReady (m : MeshState) (pe : ProcessingElement) : Bool :=
  match pe.op with
  | .fork =>
    (match pe.out with | none => true | some cid => (m.channels cid).canPush) &&
    (match pe.out1 with | none => true | some cid => (m.channels cid).canPush)
  | _ =>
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
  | .sub   => (v0 - v1, pe.reg)
  | .cmpLt => (if BitVec.ult v0 v1 then 1#64 else 0#64, pe.reg)
  | .cmpEq => (if v0 == v1 then 1#64 else 0#64, pe.reg)
  | .mux   => (if v0 != 0#64 then v1 else v2, pe.reg)
  | .delay => (pe.reg, v0)
  | .pass  => (v0, pe.reg)
  | .fork  => (v0, pe.reg)

/-- Single-PE cost contribution for the current tick (compute ops, wire-length energy,
    or backpressure stall). For `.fork`, accounts for BOTH fan-out output channels! -/
def peTickCost (m : MeshState) (pid : Nat) : DataflowCostVec :=
  if peFires m pid then
    let pe := m.pes pid
    let mac := if pe.op == .mac then 1 else 0
    let (toks, wEnergy) :=
      match pe.op with
      | .fork =>
        let (t0, w0) := match pe.out with | none => (0, 0) | some cid => (1, (m.channels cid).wireLen)
        let (t1, w1) := match pe.out1 with | none => (0, 0) | some cid => (1, (m.channels cid).wireLen)
        (t0 + t1, w0 + w1)
      | _ =>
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

/-- True iff `cid` is bound to an input port actually consumed by `pe.op`. -/
def peUsesInputPort (pe : ProcessingElement) (cid : Nat) : Prop :=
  match pe.op with
  | .mac   => pe.in0 = some cid ∨ pe.in1 = some cid
  | .add   => pe.in0 = some cid ∨ pe.in1 = some cid
  | .sub   => pe.in0 = some cid ∨ pe.in1 = some cid
  | .cmpLt => pe.in0 = some cid ∨ pe.in1 = some cid
  | .cmpEq => pe.in0 = some cid ∨ pe.in1 = some cid
  | .mux   => pe.in0 = some cid ∨ pe.in1 = some cid ∨ pe.in2 = some cid
  | .delay => pe.in0 = some cid
  | .pass  => pe.in0 = some cid
  | .fork  => pe.in0 = some cid

/-- True iff `cid` is bound to any input port (`in0`, `in1`, or `in2`) of `pe`. -/
def peHasInputPort (pe : ProcessingElement) (cid : Nat) : Prop :=
  pe.in0 = some cid ∨ pe.in1 = some cid ∨ pe.in2 = some cid

/-- True iff `cid` is bound to an active output port of `pe` (`out`, or `out1` when `pe.op = .fork`).
    Definitionally equals `pe.out = some cid` for all single-output ops. -/
def peHasOutputPort (pe : ProcessingElement) (cid : Nat) : Prop :=
  match pe.op with
  | .fork => pe.out = some cid ∨ pe.out1 = some cid
  | _     => pe.out = some cid

/-- Structural topology well-formedness of a spatial dataflow mesh:
    enforces exact bidirectional agreement between PE port IDs (`in0/in1/in2/out/out1`),
    channel `producer`/`consumer`, geometric endpoints `srcCoord`/`dstCoord` = PE `coord`,
    `< numChannels` / `< numPEs` bounds, and op-port discipline (`peHasInputPort → peUsesInputPort`). -/
def meshWellFormed (m : MeshState) : Prop :=
  (∀ cid, cid < m.numChannels →
    (∀ p, (m.channels cid).producer = some p →
      p < m.numPEs ∧ peHasOutputPort (m.pes p) cid ∧ (m.channels cid).srcCoord = (m.pes p).coord) ∧
    (∀ c, (m.channels cid).consumer = some c →
      c < m.numPEs ∧ peUsesInputPort (m.pes c) cid ∧ (m.channels cid).dstCoord = (m.pes c).coord)) ∧
  (∀ p, p < m.numPEs →
    (∀ cid, peHasInputPort (m.pes p) cid →
      peUsesInputPort (m.pes p) cid ∧ cid < m.numChannels ∧
      (m.channels cid).consumer = some p ∧ (m.channels cid).dstCoord = (m.pes p).coord) ∧
    (∀ cid, peHasOutputPort (m.pes p) cid →
      cid < m.numChannels ∧ (m.channels cid).producer = some p ∧
      (m.channels cid).srcCoord = (m.pes p).coord))

/-- Every PE's geometric coordinate, op, and port bindings are invariant under `stepMesh`. -/
theorem stepMesh_pe_meta (m : MeshState) (pid : Nat) :
    ((stepMesh m).pes pid).coord = (m.pes pid).coord ∧
    ((stepMesh m).pes pid).op = (m.pes pid).op ∧
    ((stepMesh m).pes pid).in0 = (m.pes pid).in0 ∧
    ((stepMesh m).pes pid).in1 = (m.pes pid).in1 ∧
    ((stepMesh m).pes pid).in2 = (m.pes pid).in2 ∧
    ((stepMesh m).pes pid).out = (m.pes pid).out := by
  unfold stepMesh
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stepMesh_pe_out1 (m : MeshState) (pid : Nat) :
    ((stepMesh m).pes pid).out1 = (m.pes pid).out1 := by
  unfold stepMesh; dsimp only; split <;> rfl

/-- `meshWellFormed` is strictly invariant across single and multi-tick synchronous runs. -/
theorem stepMesh_preserves_wellFormed (m : MeshState) (hwf : meshWellFormed m) :
    meshWellFormed (stepMesh m) := by
  obtain ⟨hch, hpe⟩ := hwf
  have huses : ∀ pid cid, peUsesInputPort ((stepMesh m).pes pid) cid ↔ peUsesInputPort (m.pes pid) cid := by
    intro pid cid
    obtain ⟨_, hop, hi0, hi1, hi2, _⟩ := stepMesh_pe_meta m pid
    unfold peUsesInputPort
    rw [hop, hi0, hi1, hi2]
  have hhas : ∀ pid cid, peHasInputPort ((stepMesh m).pes pid) cid ↔ peHasInputPort (m.pes pid) cid := by
    intro pid cid
    obtain ⟨_, _, hi0, hi1, hi2, _⟩ := stepMesh_pe_meta m pid
    unfold peHasInputPort
    rw [hi0, hi1, hi2]
  have houtP : ∀ pid cid, peHasOutputPort ((stepMesh m).pes pid) cid ↔ peHasOutputPort (m.pes pid) cid := by
    intro pid cid
    obtain ⟨_, hop, _, _, _, hout⟩ := stepMesh_pe_meta m pid
    have hout1 := stepMesh_pe_out1 m pid
    unfold peHasOutputPort
    rw [hop, hout, hout1]
  refine ⟨fun cid hcid => ⟨fun p hp => ?_, fun c hc => ?_⟩,
          fun p hp => ⟨fun cid hcid => ?_, fun cid hcid => ?_⟩⟩
  · obtain ⟨hpLt, hout, hsrc⟩ := (hch cid hcid).1 p hp
    obtain ⟨hcoord, _, _, _, _, _⟩ := stepMesh_pe_meta m p
    exact ⟨hpLt, (houtP p cid).mpr hout, hsrc.trans hcoord.symm⟩
  · obtain ⟨hcLt, hu, hdst⟩ := (hch cid hcid).2 c hc
    obtain ⟨hcoord, _, _, _, _, _⟩ := stepMesh_pe_meta m c
    exact ⟨hcLt, (huses c cid).mpr hu, hdst.trans hcoord.symm⟩
  · have hhas' := (hhas p cid).mp hcid
    obtain ⟨hu, hcidLt, hcons, hdst⟩ := (hpe p hp).1 cid hhas'
    obtain ⟨hcoord, _, _, _, _, _⟩ := stepMesh_pe_meta m p
    exact ⟨(huses p cid).mpr hu, hcidLt, hcons, hdst.trans hcoord.symm⟩
  · obtain ⟨hcoord, _, _, _, _, _⟩ := stepMesh_pe_meta m p
    obtain ⟨hcidLt, hprod, hsrc⟩ := (hpe p hp).2 cid ((houtP p cid).mp hcid)
    exact ⟨hcidLt, hprod, hsrc.trans hcoord.symm⟩

theorem stepMeshN_preserves_wellFormed (t : Nat) (m : MeshState) (hwf : meshWellFormed m) :
    meshWellFormed (stepMeshN t m) := by
  induction t generalizing m with
  | zero => exact hwf
  | succ k ih => exact ih (stepMesh m) (stepMesh_preserves_wellFormed m hwf)

private theorem peInputsReady_implies_nonempty {m : MeshState} {pe : ProcessingElement} {cid : Nat}
    (huse : peUsesInputPort pe cid) (hready : peInputsReady m pe = true) :
    (m.channels cid).queue ≠ [] := by
  unfold peUsesInputPort at huse
  unfold peInputsReady portHasToken FifoChannel.isEmpty at hready
  cases hop : pe.op <;> simp only [hop] at huse hready
  · rcases huse with h0 | h1
    · rw [h0] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1
    · rw [h1] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.2
  · rcases huse with h0 | h1
    · rw [h0] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1
    · rw [h1] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.2
  · rcases huse with h0 | h1
    · rw [h0] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1
    · rw [h1] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.2
  · rcases huse with h0 | h1
    · rw [h0] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1
    · rw [h1] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.2
  · rcases huse with h0 | h1
    · rw [h0] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1
    · rw [h1] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.2
  · rcases huse with h0 | h1 | h2
    · rw [h0] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1.1
    · rw [h1] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.1.2
    · rw [h2] at hready; simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready.2
  · rw [huse] at hready; simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready
  · rw [huse] at hready; simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready
  · rw [huse] at hready; simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hready; exact hready

private theorem peOutputReady_implies_canPush {m : MeshState} {pe : ProcessingElement} {cid : Nat}
    (hout : peHasOutputPort pe cid) (hready : peOutputReady m pe = true) :
    (m.channels cid).canPush = true := by
  unfold peHasOutputPort at hout
  unfold peOutputReady at hready
  cases hop : pe.op <;> simp only [hop] at hout hready
  case fork =>
    simp only [Bool.and_eq_true] at hready
    rcases hout with h0 | h1
    · rw [h0] at hready; exact hready.1
    · rw [h1] at hready; exact hready.2
  all_goals
    rw [hout] at hready; exact hready

/-- **No-Drop Token Conservation Theorem (`stepMesh_no_drop_token_conservation`):**
    Under `meshWellFormed m`, whenever channel `cid`'s producer `ppid` fires (`peFires m ppid = true`),
    `stepMesh` GUARANTEES the channel has available capacity (`q1.length < ch.capacity`) so the
    pushed token `(evalPE m (m.pes ppid)).1` is NEVER silently dropped (including both outputs of `.fork`)! -/
theorem stepMesh_no_drop_token_conservation (m : MeshState) (cid ppid : Nat)
    (hwf : meshWellFormed m) (hcid : cid < m.numChannels)
    (hprod : (m.channels cid).producer = some ppid)
    (hfire : peFires m ppid = true) :
    let ch := m.channels cid
    let doPop := match ch.consumer with | some cpid => peFires m cpid | none => false
    let q1 := if doPop then ch.queue.tail else ch.queue
    ((stepMesh m).channels cid).queue = q1 ++ [(evalPE m (m.pes ppid)).1] ∧
    ((stepMesh m).channels cid).queue.length = q1.length + 1 := by
  have hfireOrig := hfire
  obtain ⟨_, hout, _⟩ := (hwf.1 cid hcid).1 ppid hprod
  unfold peFires at hfire
  simp only [Bool.and_eq_true] at hfire
  have houtReady : peOutputReady m (m.pes ppid) = true := hfire.2
  have hcan := peOutputReady_implies_canPush hout houtReady
  unfold FifoChannel.canPush at hcan
  have hlt : (m.channels cid).queue.length < (m.channels cid).capacity := of_decide_eq_true hcan
  have hq1_le : (if (match (m.channels cid).consumer with
      | some cpid => peFires m cpid | none => false) = true
      then (m.channels cid).queue.tail else (m.channels cid).queue).length ≤
      (m.channels cid).queue.length := by
    by_cases hcond : (match (m.channels cid).consumer with
        | some cpid => peFires m cpid | none => false) = true
    · simp only [hcond, ↓reduceIte]
      cases (m.channels cid).queue <;> simp
    · simp only [hcond]
      exact Nat.le_refl _
  have hq1_lt : (if (match (m.channels cid).consumer with
      | some cpid => peFires m cpid | none => false) = true
      then (m.channels cid).queue.tail else (m.channels cid).queue).length <
      (m.channels cid).capacity := Nat.lt_of_le_of_lt hq1_le hlt
  dsimp only
  unfold stepMesh FifoChannel.syncUpdate
  dsimp only
  rw [hprod]
  simp only [hfireOrig, ↓reduceIte, hq1_lt]
  exact ⟨trivial, by simp⟩

/-- **Exact Per-Channel 1-for-1 Token Balance Theorem (`stepMesh_channel_token_balance`):**
    Under `meshWellFormed m`, every channel `cid < m.numChannels` satisfies exact conservation
    `q_after.length + popped = q_before.length + pushed` (zero silent drops, zero phantom pops). -/
theorem stepMesh_channel_token_balance (m : MeshState) (cid : Nat)
    (hwf : meshWellFormed m) (hcid : cid < m.numChannels) :
    let ch := m.channels cid
    let popped : Nat := match ch.consumer with
      | some cpid => if peFires m cpid then 1 else 0
      | none => 0
    let pushed : Nat := match ch.producer with
      | some ppid => if peFires m ppid then 1 else 0
      | none => 0
    ((stepMesh m).channels cid).queue.length + popped = ch.queue.length + pushed := by
  dsimp only
  have hpop_len :
      (if (match (m.channels cid).consumer with
          | some cpid => peFires m cpid | none => false) = true
        then (m.channels cid).queue.tail else (m.channels cid).queue).length +
      (match (m.channels cid).consumer with
        | some cpid => if peFires m cpid then 1 else 0 | none => 0) =
      (m.channels cid).queue.length := by
    cases hcons : (m.channels cid).consumer with
    | none => simp
    | some cpid =>
      dsimp only
      by_cases hf : peFires m cpid = true
      · simp only [hf, ↓reduceIte]
        obtain ⟨_, huse, _⟩ := (hwf.1 cid hcid).2 cpid hcons
        have hready : peInputsReady m (m.pes cpid) = true := by
          unfold peFires at hf; simp only [Bool.and_eq_true] at hf; exact hf.1.2
        have hne := peInputsReady_implies_nonempty huse hready
        have htail : ∀ (l : List Word), l ≠ [] → l.tail.length + 1 = l.length := by
          intro l hl
          cases l with
          | nil => exact absurd rfl hl
          | cons _ _ => simp
        exact htail (m.channels cid).queue hne
      · simp [hf]
  cases hprod : (m.channels cid).producer with
  | none =>
    unfold stepMesh FifoChannel.syncUpdate
    dsimp only
    rw [hprod]
    simpa [Nat.add_zero] using hpop_len
  | some ppid =>
    cases hfp : peFires m ppid with
    | false =>
      unfold stepMesh FifoChannel.syncUpdate
      dsimp only
      rw [hprod]
      simp only [hfp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hpop_len
    | true =>
      have ⟨_, hlen⟩ := stepMesh_no_drop_token_conservation m cid ppid hwf hcid hprod hfp
      simp only [hfp, ↓reduceIte]
      omega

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

/-- **Backpressure Safety Theorem (`backpressure_prevents_fire_and_charges_stall`):**
    If PE `pid` is stalled by a full output FIFO (`peStalls m pid = true`), then:
    1. `pid` does NOT fire (`peFires m pid = false`),
    2. `peTickCost m pid` charges strictly `{ backpressureStalls := 1 }`,
    3. across `stepMesh m`, PE `pid`'s local register `reg` remains strictly unchanged, AND
    4. across `stepMesh m`, EVERY non-empty input channel whose consumer is `pid` keeps its
       head token strictly unpopped (even if an upstream producer pushes on the same tick!). -/
theorem backpressure_prevents_fire_and_charges_stall (m : MeshState) (pid : Nat)
    (hst : peStalls m pid = true) :
    peFires m pid = false ∧
    peTickCost m pid = { backpressureStalls := 1 } ∧
    ((stepMesh m).pes pid).reg = (m.pes pid).reg ∧
    (∀ cid, (m.channels cid).consumer = some pid →
      (m.channels cid).queue ≠ [] →
      ((stepMesh m).channels cid).peek = (m.channels cid).peek) := by
  unfold peStalls at hst
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  have hnf : peFires m pid = false := by
    unfold peFires
    simp [hst.2]
  have hst' : peStalls m pid = true := by
    unfold peStalls
    simp [hst.1.1, hst.1.2, hst.2]
  refine ⟨hnf, ?_, ?_, ?_⟩
  · unfold peTickCost
    rw [hnf]
    simp [hst']
  · unfold stepMesh
    dsimp only
    rw [hnf]
    rfl
  · intro cid hcons hne
    unfold stepMesh FifoChannel.syncUpdate FifoChannel.peek
    dsimp only
    rw [hcons]
    dsimp only
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    cases hq : (m.channels cid).queue with
    | nil => exact absurd hq hne
    | cons x xs =>
      cases (match (m.channels cid).producer with
          | some ppid => if peFires m ppid then some (evalPE m (m.pes ppid)).1 else none
          | none => none) with
      | none => rfl
      | some v =>
        dsimp only
        split <;> rfl

/-- Under `meshWellFormed m`, every bound input channel of a stalled PE is guaranteed
    non-empty and retains its exact head token unpopped across `stepMesh m`. -/
theorem backpressure_preserves_bound_input_heads (m : MeshState) (pid cid : Nat)
    (hwf : meshWellFormed m) (hst : peStalls m pid = true)
    (hin : peHasInputPort (m.pes pid) cid) :
    ((stepMesh m).channels cid).peek = (m.channels cid).peek := by
  have hstCopy := hst
  unfold peStalls at hstCopy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstCopy
  have hpLt : pid < m.numPEs := of_decide_eq_true hstCopy.1.1
  obtain ⟨huse, _, hcons, _⟩ := (hwf.2 pid hpLt).1 cid hin
  have hne := peInputsReady_implies_nonempty huse hstCopy.1.2
  exact (backpressure_prevents_fire_and_charges_stall m pid hst).2.2.2 cid hcons hne

/-! ## Genuine Causal Light-Cone Independence Theorem -/

/-- Structural topology equivalence of two meshes: identical PE and channel geometry/bindings
    (may differ in dynamic state: PE registers, channel FIFO queues, and accumulated cost). -/
def meshSameTopology (m1 m2 : MeshState) : Prop :=
  m1.numPEs = m2.numPEs ∧
  m1.numChannels = m2.numChannels ∧
  (∀ p, p < m1.numPEs →
    (m1.pes p).coord = (m2.pes p).coord ∧
    (m1.pes p).op = (m2.pes p).op ∧
    (m1.pes p).in0 = (m2.pes p).in0 ∧
    (m1.pes p).in1 = (m2.pes p).in1 ∧
    (m1.pes p).in2 = (m2.pes p).in2 ∧
    (m1.pes p).out = (m2.pes p).out ∧
    (m1.pes p).out1 = (m2.pes p).out1) ∧
  (∀ cid, cid < m1.numChannels →
    (m1.channels cid).srcCoord = (m2.channels cid).srcCoord ∧
    (m1.channels cid).dstCoord = (m2.channels cid).dstCoord ∧
    (m1.channels cid).producer = (m2.channels cid).producer ∧
    (m1.channels cid).consumer = (m2.channels cid).consumer ∧
    (m1.channels cid).capacity = (m2.channels cid).capacity)

/-- True iff channel `cid` is incident (as producer or consumer) to some PE within
    Manhattan distance `R` of `center`. -/
def channelTouchesWithin (m : MeshState) (center : Coord) (R : Nat) (cid : Nat) : Prop :=
  (∃ p, (m.channels cid).producer = some p ∧ wireLength (m.pes p).coord center ≤ R) ∨
  (∃ c, (m.channels cid).consumer = some c ∧ wireLength (m.pes c).coord center ≤ R)

/-- Spatial state agreement within Manhattan ball `B(center, R)`:
    all PEs within distance `R` of `center` agree on `reg`, and all channels touching
    any PE within distance `R` of `center` agree on `queue`. -/
def meshAgreeWithin (m1 m2 : MeshState) (center : Coord) (R : Nat) : Prop :=
  (∀ p, p < m1.numPEs → wireLength (m1.pes p).coord center ≤ R →
    (m1.pes p).reg = (m2.pes p).reg) ∧
  (∀ cid, cid < m1.numChannels → channelTouchesWithin m1 center R cid →
    (m1.channels cid).queue = (m2.channels cid).queue)

theorem stepMesh_preserves_sameTopology {m1 m2 : MeshState} (ht : meshSameTopology m1 m2) :
    meshSameTopology (stepMesh m1) (stepMesh m2) := by
  obtain ⟨hnPE, hnCh, hpe, hch⟩ := ht
  refine ⟨hnPE, hnCh, fun p hp => ?_, fun cid hcid => ?_⟩
  · obtain ⟨c1, o1, i01, i11, i21, out1⟩ := stepMesh_pe_meta m1 p
    obtain ⟨c2, o2, i02, i12, i22, out2⟩ := stepMesh_pe_meta m2 p
    have o11 := stepMesh_pe_out1 m1 p
    have o12 := stepMesh_pe_out1 m2 p
    obtain ⟨hc, ho, hi0, hi1, hi2, hout, hout1⟩ := hpe p hp
    exact ⟨c1.trans (hc.trans c2.symm), o1.trans (ho.trans o2.symm),
           i01.trans (hi0.trans i02.symm), i11.trans (hi1.trans i12.symm),
           i21.trans (hi2.trans i22.symm), out1.trans (hout.trans out2.symm),
           o11.trans (hout1.trans o12.symm)⟩
  · exact hch cid hcid

private theorem pe_local_agree {m1 m2 : MeshState} {center : Coord} {R p : Nat}
    (ht : meshSameTopology m1 m2) (hwf : meshWellFormed m1)
    (hag : meshAgreeWithin m1 m2 center R)
    (hp : p < m1.numPEs) (hdist : wireLength (m1.pes p).coord center ≤ R) :
    peFires m1 p = peFires m2 p ∧ evalPE m1 (m1.pes p) = evalPE m2 (m2.pes p) := by
  obtain ⟨hnPE, _, hpe, hch⟩ := ht
  obtain ⟨_, hop, hi0, hi1, hi2, hout, hout1⟩ := hpe p hp
  have hreg : (m1.pes p).reg = (m2.pes p).reg := hag.1 p hp hdist
  have hport : ∀ (opt : Option Nat),
      (∀ cid, opt = some cid → peHasInputPort (m1.pes p) cid) →
      portHasToken m1 opt = portHasToken m2 opt ∧ readPortHead m1 opt = readPortHead m2 opt := by
    intro opt hopt
    cases opt with
    | none => exact ⟨rfl, rfl⟩
    | some cid =>
      obtain ⟨_, hcidLt, hcons, _⟩ := (hwf.2 p hp).1 cid (hopt cid rfl)
      have htouch : channelTouchesWithin m1 center R cid := Or.inr ⟨p, hcons, hdist⟩
      have hq := hag.2 cid hcidLt htouch
      unfold portHasToken readPortHead FifoChannel.isEmpty FifoChannel.peek
      dsimp only
      rw [hq]
      exact ⟨rfl, rfl⟩
  have hp0 := hport (m1.pes p).in0 (fun _ h => Or.inl h)
  have hp1 := hport (m1.pes p).in1 (fun _ h => Or.inr (Or.inl h))
  have hp2 := hport (m1.pes p).in2 (fun _ h => Or.inr (Or.inr h))
  have hinReady : peInputsReady m1 (m1.pes p) = peInputsReady m2 (m2.pes p) := by
    unfold peInputsReady
    rw [← hop, ← hi0, ← hi1, ← hi2]
    cases (m1.pes p).op <;> simp [hp0.1, hp1.1, hp2.1]
  have houtPortEq : ∀ (opt : Option Nat),
      (∀ cid, opt = some cid → peHasOutputPort (m1.pes p) cid) →
      (match opt with | none => true | some cid => (m1.channels cid).canPush) =
      (match opt with | none => true | some cid => (m2.channels cid).canPush) := by
    intro opt hopt
    cases opt with
    | none => rfl
    | some cid =>
      obtain ⟨hcidLt, hprod, _⟩ := (hwf.2 p hp).2 cid (hopt cid rfl)
      have htouch : channelTouchesWithin m1 center R cid := Or.inl ⟨p, hprod, hdist⟩
      have hq := hag.2 cid hcidLt htouch
      have hcap := (hch cid hcidLt).2.2.2.2
      unfold FifoChannel.canPush; dsimp only; rw [hq, hcap]
  have houtReady : peOutputReady m1 (m1.pes p) = peOutputReady m2 (m2.pes p) := by
    unfold peOutputReady
    rw [← hop, ← hout, ← hout1]
    cases hop1 : (m1.pes p).op
    case fork =>
      have h0 := houtPortEq (m1.pes p).out (fun cid h => by unfold peHasOutputPort; rw [hop1]; exact Or.inl h)
      have h1 := houtPortEq (m1.pes p).out1 (fun cid h => by unfold peHasOutputPort; rw [hop1]; exact Or.inr h)
      rw [h0, h1]
    all_goals
      exact houtPortEq (m1.pes p).out (fun cid h => by unfold peHasOutputPort; rw [hop1]; exact h)
  have hfires : peFires m1 p = peFires m2 p := by
    unfold peFires
    rw [hnPE, hinReady, houtReady]
  have heval : evalPE m1 (m1.pes p) = evalPE m2 (m2.pes p) := by
    unfold evalPE
    rw [← hop, ← hi0, ← hi1, ← hi2, ← hreg, hp0.2, hp1.2, hp2.2]
  exact ⟨hfires, heval⟩

/-- Single-tick light-cone contraction lemma: under `meshWithinLightCone r m1`, agreement on
    the Manhattan ball of radius `R + r` around `center` implies agreement on radius `R`
    after one synchronous tick `stepMesh` (accounting for BOTH forward dataflow and backward
    backpressure!). -/
theorem stepMesh_lightCone_shrink {m1 m2 : MeshState} {center : Coord} {r R : Nat}
    (ht : meshSameTopology m1 m2) (hwf : meshWellFormed m1) (hlc : meshWithinLightCone r m1)
    (hag : meshAgreeWithin m1 m2 center (R + r)) :
    meshAgreeWithin (stepMesh m1) (stepMesh m2) center R := by
  have hch := ht.2.2.2
  refine ⟨fun p hp hdist => ?_, fun cid hcid htouch => ?_⟩
  · have hcoord : ((stepMesh m1).pes p).coord = (m1.pes p).coord := (stepMesh_pe_meta m1 p).1
    rw [hcoord] at hdist
    have hdist' : wireLength (m1.pes p).coord center ≤ R + r := Nat.le_trans hdist (Nat.le_add_right R r)
    have ⟨hf, hev⟩ := pe_local_agree ht hwf hag hp hdist'
    have hreg := hag.1 p hp hdist'
    unfold stepMesh
    dsimp only
    rw [hf]
    split
    · exact congrArg Prod.snd hev
    · exact hreg
  · have htouch1 : channelTouchesWithin m1 center R cid := by
      rcases htouch with ⟨p, hp, hd⟩ | ⟨c, hc, hd⟩
      · exact Or.inl ⟨p, hp, (stepMesh_pe_meta m1 p).1 ▸ hd⟩
      · exact Or.inr ⟨c, hc, (stepMesh_pe_meta m1 c).1 ▸ hd⟩
    have htouchR : channelTouchesWithin m1 center (R + r) cid := by
      rcases htouch1 with ⟨p, hp, hd⟩ | ⟨c, hc, hd⟩
      · exact Or.inl ⟨p, hp, Nat.le_trans hd (Nat.le_add_right R r)⟩
      · exact Or.inr ⟨c, hc, Nat.le_trans hd (Nat.le_add_right R r)⟩
    have hq : (m1.channels cid).queue = (m2.channels cid).queue := hag.2 cid hcid htouchR
    obtain ⟨_, _, hprodEq, hconsEq, hcapEq⟩ := hch cid hcid
    have hwl : wireLength (m1.channels cid).srcCoord (m1.channels cid).dstCoord ≤ r := hlc cid hcid
    have hprod_dist : ∀ p, (m1.channels cid).producer = some p →
        wireLength (m1.pes p).coord center ≤ R + r := by
      intro p hp
      rcases htouch1 with ⟨p', hp', hd⟩ | ⟨c', hc', hd⟩
      · have heq : p = p' := Option.some.inj (hp.symm.trans hp')
        subst heq; exact Nat.le_trans hd (Nat.le_add_right R r)
      · obtain ⟨_, _, hsrc⟩ := (hwf.1 cid hcid).1 p hp
        obtain ⟨_, _, hdst⟩ := (hwf.1 cid hcid).2 c' hc'
        have hd' : wireLength (m1.channels cid).dstCoord center ≤ R := by rw [hdst]; exact hd
        rw [← hsrc]
        have htri := wireLength_triangle (m1.channels cid).srcCoord (m1.channels cid).dstCoord center
        omega
    have hcons_dist : ∀ c, (m1.channels cid).consumer = some c →
        wireLength (m1.pes c).coord center ≤ R + r := by
      intro c hc
      rcases htouch1 with ⟨p', hp', hd⟩ | ⟨c', hc', hd⟩
      · obtain ⟨_, _, hsrc⟩ := (hwf.1 cid hcid).1 p' hp'
        obtain ⟨_, _, hdst⟩ := (hwf.1 cid hcid).2 c hc
        have hd' : wireLength (m1.channels cid).srcCoord center ≤ R := by rw [hsrc]; exact hd
        rw [← hdst]
        have htri := wireLength_triangle (m1.channels cid).dstCoord (m1.channels cid).srcCoord center
        rw [wireLength_symm (m1.channels cid).dstCoord (m1.channels cid).srcCoord] at htri
        omega
      · have heq : c = c' := Option.some.inj (hc.symm.trans hc')
        subst heq; exact Nat.le_trans hd (Nat.le_add_right R r)
    have hdoPop : (match (m1.channels cid).consumer with | some c => peFires m1 c | none => false) =
        (match (m2.channels cid).consumer with | some c => peFires m2 c | none => false) := by
      rw [← hconsEq]
      cases hc : (m1.channels cid).consumer with
      | none => rfl
      | some c =>
        have hcLt := ((hwf.1 cid hcid).2 c hc).1
        exact (pe_local_agree ht hwf hag hcLt (hcons_dist c hc)).1
    have hpushVal :
        (match (m1.channels cid).producer with
          | some p => if peFires m1 p then some (evalPE m1 (m1.pes p)).1 else none | none => none) =
        (match (m2.channels cid).producer with
          | some p => if peFires m2 p then some (evalPE m2 (m2.pes p)).1 else none | none => none) := by
      rw [← hprodEq]
      cases hp : (m1.channels cid).producer with
      | none => rfl
      | some p =>
        dsimp only
        have hpLt := ((hwf.1 cid hcid).1 p hp).1
        have ⟨hf, hev⟩ := pe_local_agree ht hwf hag hpLt (hprod_dist p hp)
        rw [hf, hev]
    unfold stepMesh FifoChannel.syncUpdate
    dsimp only
    rw [hdoPop, hpushVal, hq, hcapEq]

private theorem stepMeshN_preserves_sameTopology (t : Nat) {m1 m2 : MeshState}
    (ht : meshSameTopology m1 m2) :
    meshSameTopology (stepMeshN t m1) (stepMeshN t m2) := by
  induction t generalizing m1 m2 with
  | zero => exact ht
  | succ k ih => exact ih (stepMesh_preserves_sameTopology ht)

private theorem stepMeshN_numPEs (t : Nat) (m : MeshState) :
    (stepMeshN t m).numPEs = m.numPEs := by
  induction t generalizing m with
  | zero => rfl
  | succ k ih => exact ih (stepMesh m)

private theorem stepMeshN_numChannels (t : Nat) (m : MeshState) :
    (stepMeshN t m).numChannels = m.numChannels := by
  induction t generalizing m with
  | zero => rfl
  | succ k ih => exact ih (stepMesh m)

private theorem stepMeshN_pe_coord (t : Nat) (m : MeshState) (q : Nat) :
    ((stepMeshN t m).pes q).coord = (m.pes q).coord := by
  induction t generalizing m with
  | zero => rfl
  | succ k ih => exact (ih (stepMesh m)).trans (stepMesh_pe_meta m q).1

/-- Multi-tick light-cone contraction theorem: agreement within radius `R + t * r` at tick `0`
    implies agreement within radius `R` after `t` synchronous ticks. -/
theorem stepMeshN_lightCone_shrink (t : Nat) {m1 m2 : MeshState} {center : Coord} {r R : Nat}
    (ht : meshSameTopology m1 m2) (hwf : meshWellFormed m1) (hlc : meshWithinLightCone r m1)
    (hag : meshAgreeWithin m1 m2 center (R + t * r)) :
    meshAgreeWithin (stepMeshN t m1) (stepMeshN t m2) center R := by
  induction t generalizing m1 m2 R with
  | zero =>
    simpa [stepMeshN] using hag
  | succ k ih =>
    have hmul : R + (k + 1) * r = (R + k * r) + r := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hmul] at hag
    have hstep := stepMesh_lightCone_shrink ht hwf hlc hag
    exact ih (stepMesh_preserves_sameTopology ht)
      (stepMesh_preserves_wellFormed m1 hwf)
      (fun cid hcid => hlc cid hcid)
      hstep

/-- **Causal Light-Cone Independence Theorem (`causal_light_cone_independence`):**
    Suppose two well-formed meshes `m1` and `m2` share identical topology with spatial
    light-cone radius `r`, and differ ONLY at source PE `p` (its local register and/or any
    external input channels with `producer = none, consumer = some p`).
    Then for ANY target PE `q < m1.numPEs` and ANY tick count `t` strictly inside the causal
    horizon **`t * r < wireLength (m1.pes p).coord (m1.pes q).coord`** (equivalently
    `t < dist(p, q) / r` for `r > 0`), after `t` synchronous ticks:
    1. PE `q`'s local register is bit-for-bit identical,
    2. PE `q`'s firing decision and combinational output are bit-for-bit identical, AND
    3. EVERY channel touching PE `q` (all input & output FIFOs of `q`) has identical queue! -/
theorem causal_light_cone_independence {m1 m2 : MeshState} {r p q t : Nat}
    (ht : meshSameTopology m1 m2) (hwf : meshWellFormed m1) (hlc : meshWithinLightCone r m1)
    (hq : q < m1.numPEs)
    (hdiffPE : ∀ u, u < m1.numPEs → u ≠ p → (m1.pes u).reg = (m2.pes u).reg)
    (hdiffCh : ∀ cid, cid < m1.numChannels →
      ¬ ((m1.channels cid).producer = none ∧ (m1.channels cid).consumer = some p) →
      (m1.channels cid).queue = (m2.channels cid).queue)
    (hhorizon : t * r < wireLength (m1.pes p).coord (m1.pes q).coord) :
    let m1' := stepMeshN t m1
    let m2' := stepMeshN t m2
    (m1'.pes q).reg = (m2'.pes q).reg ∧
    peFires m1' q = peFires m2' q ∧
    evalPE m1' (m1'.pes q) = evalPE m2' (m2'.pes q) ∧
    (∀ cid, cid < m1.numChannels →
      ((m1.channels cid).producer = some q ∨ (m1.channels cid).consumer = some q) →
      (m1'.channels cid).queue = (m2'.channels cid).queue) := by
  have hag0 : meshAgreeWithin m1 m2 (m1.pes q).coord (0 + t * r) := by
    rw [Nat.zero_add]
    refine ⟨fun u hu hdist => ?_, fun cid hcid htouch => ?_⟩
    · apply hdiffPE u hu
      intro hup
      subst hup
      omega
    · apply hdiffCh cid hcid
      rintro ⟨hprodNone, hconsP⟩
      rcases htouch with ⟨u, hprodU, _⟩ | ⟨c, hconsC, hdist⟩
      · rw [hprodNone] at hprodU; cases hprodU
      · have hcp : c = p := Option.some.inj (hconsC.symm.trans hconsP)
        subst hcp
        omega
  have hagt := stepMeshN_lightCone_shrink t ht hwf hlc hag0
  have htop_t := stepMeshN_preserves_sameTopology t ht
  have hwf_t : meshWellFormed (stepMeshN t m1) := stepMeshN_preserves_wellFormed t m1 hwf
  have hnumPE := stepMeshN_numPEs t m1
  have hnumCh := stepMeshN_numChannels t m1
  have hcoordQ := stepMeshN_pe_coord t m1 q
  have hq' : q < (stepMeshN t m1).numPEs := hnumPE ▸ hq
  have hdist0 : wireLength ((stepMeshN t m1).pes q).coord (m1.pes q).coord ≤ 0 := by
    rw [hcoordQ, wireLength_self]; exact Nat.le_refl 0
  have hreg := hagt.1 q hq' hdist0
  have ⟨hf, hev⟩ := pe_local_agree htop_t hwf_t hagt hq' hdist0
  refine ⟨hreg, hf, hev, fun cid hcid hinc => ?_⟩
  have hchMeta : ∀ k (m : MeshState),
      ((stepMeshN k m).channels cid).producer = (m.channels cid).producer ∧
      ((stepMeshN k m).channels cid).consumer = (m.channels cid).consumer := by
    intro k
    induction k with
    | zero => intro m; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro m
      exact ih (stepMesh m)
  have htouch0 : channelTouchesWithin (stepMeshN t m1) (m1.pes q).coord 0 cid := by
    rcases hinc with hp | hc
    · exact Or.inl ⟨q, (hchMeta t m1).1.trans hp, hdist0⟩
    · exact Or.inr ⟨q, (hchMeta t m1).2.trans hc, hdist0⟩
  exact hagt.2 cid (hnumCh ▸ hcid) htouch0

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

/-- `systolicDotMesh xs ys cap` satisfies strict structural topology well-formedness `meshWellFormed`. -/
theorem systolicDotMesh_wellFormed (xs ys : List Word) (cap : Nat) :
    meshWellFormed (systolicDotMesh xs ys cap) := by
  unfold meshWellFormed systolicDotMesh systolicChannelInit systolicPE
  dsimp only
  constructor
  · intro cid hcid
    constructor
    · intro p hp
      by_cases h0 : cid = 0
      · subst h0; simp at hp
      · have hnz : (cid == 0) = false := beq_false_of_ne h0
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        by_cases hle : cid ≤ xs.length
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hp ⊢
          subst hp
          refine ⟨by omega, ?_, ?_⟩
          · unfold peHasOutputPort; dsimp only; congr 1; omega
          · rfl
        · simp [hle] at hp
    · intro c hc
      by_cases h0 : cid = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        by_cases hpos : 0 < xs.length
        · simp only [hpos, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact ⟨hpos, Or.inl rfl, rfl⟩
        · simp [hpos] at hc
      · have hnz : (cid == 0) = false := beq_false_of_ne h0
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        by_cases hle : cid ≤ xs.length
        · simp only [hle, ↓reduceIte] at hc ⊢
          by_cases hlt : cid < xs.length
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨hlt, Or.inl rfl, ?_⟩
            congr 1; omega
          · simp [hlt] at hc
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hc ⊢
          subst hc
          have hsubLt : cid - (xs.length + 1) < xs.length := by omega
          refine ⟨hsubLt, Or.inr ?_, rfl⟩
          exact congrArg some (Nat.add_sub_of_le (by omega))
  · intro p hp
    constructor
    · intro cid hhas
      unfold peHasInputPort at hhas
      rcases hhas with h0 | h1 | h2
      · simp only [Option.some.injEq] at h0
        subst h0
        refine ⟨Or.inl rfl, by omega, ?_, ?_⟩
        · by_cases hp0 : p = 0
          · subst hp0; simp [hp]
          · have hnz : (p == 0) = false := beq_false_of_ne hp0
            have hle : p ≤ xs.length := by omega
            simp [hnz, hle, hp]
        · by_cases hp0 : p = 0
          · subst hp0; simp
          · have hnz : (p == 0) = false := beq_false_of_ne hp0
            have hle : p ≤ xs.length := by omega
            simp only [hnz, Bool.false_eq_true, ↓reduceIte, hle]
            congr 1; omega
      · simp only [Option.some.injEq] at h1
        subst h1
        have hnz : (xs.length + 1 + p == 0) = false := beq_false_of_ne (by omega)
        have hnle : ¬ (xs.length + 1 + p ≤ xs.length) := by omega
        have hsub : xs.length + 1 + p - (xs.length + 1) = p := by omega
        refine ⟨Or.inr rfl, by omega, ?_, ?_⟩
        · simp [hnz, hnle, hsub]
        · simp [hnz, hnle, hsub]
      · cases h2
    · intro cid hout
      unfold peHasOutputPort at hout; dsimp only at hout
      simp only [Option.some.injEq] at hout
      subst hout
      have hnz : (p + 1 == 0) = false := beq_false_of_ne (by omega)
      have hle : p + 1 ≤ xs.length := by omega
      have hsub : p + 1 - 1 = p := by omega
      exact ⟨by omega, by simp [hnz, hle, hsub], by simp [hnz, hle, hsub]⟩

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

/-! ## Multi-Wave Pipelined Systolic Execution & Dynamic Backpressure-Stall Proofs -/

/-- 2-PE weight-stationary MAC systolic mesh pre-loaded with TWO pipelined input waves
    `waveA = [a0, a1]` and `waveB = [b0, b1]` against weights `[w0, w1]` (`cap = 2`).
    Exercises simultaneous multi-PE firing in tick 2 (2 MACs/cycle spatial pipelining). -/
def systolicTwoWaveMesh (a0 a1 b0 b1 w0 w1 : Word) : MeshState :=
  let base := systolicDotMesh [a0, a1] [w0, w1] 2
  { base with
    channels := fun cid =>
      let ch := base.channels cid
      match cid with
      | 0 => { ch with queue := [0#64, 0#64] }
      | 3 => { ch with queue := [a0, b0] }
      | 4 => { ch with queue := [a1, b1] }
      | _ => ch }

theorem systolicTwoWaveMesh_wellFormed (a0 a1 b0 b1 w0 w1 : Word) :
    meshWellFormed (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1) := by
  have hbase := systolicDotMesh_wellFormed [a0, a1] [w0, w1] 2
  have hmeta : ∀ cid,
      ((systolicTwoWaveMesh a0 a1 b0 b1 w0 w1).channels cid).srcCoord =
        ((systolicDotMesh [a0, a1] [w0, w1] 2).channels cid).srcCoord ∧
      ((systolicTwoWaveMesh a0 a1 b0 b1 w0 w1).channels cid).dstCoord =
        ((systolicDotMesh [a0, a1] [w0, w1] 2).channels cid).dstCoord ∧
      ((systolicTwoWaveMesh a0 a1 b0 b1 w0 w1).channels cid).producer =
        ((systolicDotMesh [a0, a1] [w0, w1] 2).channels cid).producer ∧
      ((systolicTwoWaveMesh a0 a1 b0 b1 w0 w1).channels cid).consumer =
        ((systolicDotMesh [a0, a1] [w0, w1] 2).channels cid).consumer := by
    intro cid
    unfold systolicTwoWaveMesh
    dsimp only
    match cid with
    | 0 | 3 | 4 => exact ⟨rfl, rfl, rfl, rfl⟩
    | 1 | 2 | _ + 5 => exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hch, hpe⟩ := hbase
  refine ⟨fun cid hcid => ⟨fun p hp => ?_, fun c hc => ?_⟩,
          fun p hp => ⟨fun cid hhas => ?_, fun cid hout => ?_⟩⟩
  · have ⟨hsrc, _, hprod, _⟩ := hmeta cid
    obtain ⟨hpLt, hout, hsrc0⟩ := (hch cid hcid).1 p (hprod ▸ hp)
    exact ⟨hpLt, hout, hsrc.trans hsrc0⟩
  · have ⟨_, hdst, _, hcons⟩ := hmeta cid
    obtain ⟨hcLt, hu, hdst0⟩ := (hch cid hcid).2 c (hcons ▸ hc)
    exact ⟨hcLt, hu, hdst.trans hdst0⟩
  · obtain ⟨hu, hcidLt, hcons0, hdst0⟩ := (hpe p hp).1 cid hhas
    have ⟨_, hdst, _, hcons⟩ := hmeta cid
    exact ⟨hu, hcidLt, hcons.trans hcons0, hdst.trans hdst0⟩
  · obtain ⟨hcidLt, hprod0, hsrc0⟩ := (hpe p hp).2 cid hout
    have ⟨hsrc, _, hprod, _⟩ := hmeta cid
    exact ⟨hcidLt, hprod.trans hprod0, hsrc.trans hsrc0⟩

theorem systolicTwoWaveMesh_fifosValid (a0 a1 b0 b1 w0 w1 : Word) :
    meshFifosValid (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1) := by
  intro cid hcid
  unfold systolicTwoWaveMesh systolicDotMesh at hcid ⊢
  dsimp only at hcid ⊢
  match cid with
  | 0 | 1 | 2 | 3 | 4 => simp [FifoChannel.valid, systolicChannelInit]
  | _ + 5 => simp only [List.length_cons, List.length_nil] at hcid; omega

private def twoWaveState (w0 w1 : Word) (q0 q1 q2 q3 q4 : List Word) (c : DataflowCostVec) : MeshState :=
  let base := systolicDotMesh [0#64, 0#64] [w0, w1] 2
  { base with
    channels := fun cid =>
      let ch := base.channels cid
      match cid with
      | 0 => { ch with queue := q0 }
      | 1 => { ch with queue := q1 }
      | 2 => { ch with queue := q2 }
      | 3 => { ch with queue := q3 }
      | 4 => { ch with queue := q4 }
      | _ => ch
    cost := c }

private theorem systolicTwoWaveMesh_eq_twoWaveState (a0 a1 b0 b1 w0 w1 : Word) :
    systolicTwoWaveMesh a0 a1 b0 b1 w0 w1 =
      twoWaveState w0 w1 [0#64, 0#64] [] [] [a0, b0] [a1, b1] DataflowCostVec.zero := by
  unfold systolicTwoWaveMesh twoWaveState systolicDotMesh
  dsimp only
  congr 1
  funext cid
  match cid with
  | 0 | 1 | 2 | 3 | 4 => simp [systolicChannelInit]
  | n + 5 => simp [systolicChannelInit]

private theorem twoWaveState_peFires_ge2 (w0 w1 : Word) (q0 q1 q2 q3 q4 : List Word)
    (c : DataflowCostVec) (n : Nat) :
    peFires (twoWaveState w0 w1 q0 q1 q2 q3 q4 c) (n + 2) = false := by
  unfold peFires
  have hlt : ¬ (n + 2 < 2) := by omega
  simp [twoWaveState, systolicDotMesh, hlt]

private theorem twoWaveState_ch_ge5 (w0 w1 : Word) (q0 q1 q2 q3 q4 : List Word)
    (c : DataflowCostVec) (n : Nat) :
    ((twoWaveState w0 w1 q0 q1 q2 q3 q4 c).channels (n + 5)).producer = none ∧
    ((twoWaveState w0 w1 q0 q1 q2 q3 q4 c).channels (n + 5)).consumer = some (n + 2) := by
  have hsub : n + 5 - 3 = n + 2 := by omega
  exact ⟨by simp [twoWaveState, systolicDotMesh, systolicChannelInit],
         by simp [twoWaveState, systolicDotMesh, systolicChannelInit, hsub]⟩

private theorem twoWaveState_step1 (a0 a1 b0 b1 w0 w1 : Word) :
    stepMesh (twoWaveState w0 w1 [0#64, 0#64] [] [] [a0, b0] [a1, b1] DataflowCostVec.zero) =
      twoWaveState w0 w1 [0#64] [a0 * w0] [] [b0] [a1, b1]
        { ticks := 1, peOps := 1, macOps := 1, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 0 } := by
  unfold stepMesh
  dsimp only
  congr 1
  · funext pid
    match pid with
    | 0 | 1 =>
      simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
            peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush, evalPE]
    | n + 2 =>
      rw [twoWaveState_peFires_ge2]; rfl
  · funext cid
    match cid with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
            peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush,
            FifoChannel.syncUpdate, evalPE, readPortHead, FifoChannel.peek]
    | n + 5 =>
      have ⟨hp, hc⟩ := twoWaveState_ch_ge5 w0 w1 [0#64, 0#64] [] [] [a0, b0] [a1, b1] DataflowCostVec.zero n
      rw [hp, hc]; dsimp only; rw [twoWaveState_peFires_ge2]; rfl

private theorem twoWaveState_step2 (a0 a1 b0 b1 w0 w1 : Word) :
    stepMesh (twoWaveState w0 w1 [0#64] [a0 * w0] [] [b0] [a1, b1]
      { ticks := 1, peOps := 1, macOps := 1, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 0 }) =
      twoWaveState w0 w1 [] [b0 * w0] [a0 * w0 + a1 * w1] [] [b1]
        { ticks := 2, peOps := 3, macOps := 3, tokensMoved := 3, wireEnergy := 3, backpressureStalls := 0 } := by
  unfold stepMesh
  dsimp only
  congr 1
  · funext pid
    match pid with
    | 0 | 1 =>
      simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
            peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush, evalPE]
    | n + 2 =>
      rw [twoWaveState_peFires_ge2]; rfl
  · funext cid
    match cid with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
            peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush,
            FifoChannel.syncUpdate, evalPE, readPortHead, FifoChannel.peek]
    | n + 5 =>
      have ⟨hp, hc⟩ := twoWaveState_ch_ge5 w0 w1 [0#64] [a0 * w0] [] [b0] [a1, b1]
        { ticks := 1, peOps := 1, macOps := 1, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 0 } n
      rw [hp, hc]; dsimp only; rw [twoWaveState_peFires_ge2]; rfl

private theorem twoWaveState_step3 (a0 a1 b0 b1 w0 w1 : Word) :
    stepMesh (twoWaveState w0 w1 [] [b0 * w0] [a0 * w0 + a1 * w1] [] [b1]
      { ticks := 2, peOps := 3, macOps := 3, tokensMoved := 3, wireEnergy := 3, backpressureStalls := 0 }) =
      twoWaveState w0 w1 [] [] [a0 * w0 + a1 * w1, b0 * w0 + b1 * w1] [] []
        { ticks := 3, peOps := 4, macOps := 4, tokensMoved := 4, wireEnergy := 4, backpressureStalls := 0 } := by
  unfold stepMesh
  dsimp only
  congr 1
  · funext pid
    match pid with
    | 0 | 1 =>
      simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
            peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush, evalPE]
    | n + 2 =>
      rw [twoWaveState_peFires_ge2]; rfl
  · funext cid
    match cid with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
            peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush,
            FifoChannel.syncUpdate, evalPE, readPortHead, FifoChannel.peek]
    | n + 5 =>
      have ⟨hp, hc⟩ := twoWaveState_ch_ge5 w0 w1 [] [b0 * w0] [a0 * w0 + a1 * w1] [] [b1]
        { ticks := 2, peOps := 3, macOps := 3, tokensMoved := 3, wireEnergy := 3, backpressureStalls := 0 } n
      rw [hp, hc]; dsimp only; rw [twoWaveState_peFires_ge2]; rfl

/-- **Multi-Wave Pipelined Systolic Execution Theorem (`systolic_two_wave_pipeline_equiv`):**
    Executing `systolicTwoWaveMesh a0 a1 b0 b1 w0 w1` for `3` ticks (`N + W - 1 = 2 + 2 - 1`)
    over arbitrary 64-bit words:
    1. Fires BOTH PE 0 (wave B) AND PE 1 (wave A) simultaneously during tick 2 (`macOps = 3` after 2 ticks),
    2. Emits BOTH exact inner products `[dotProductList [a0, a1] [w0, w1], dotProductList [b0, b1] [w0, w1]]`
       into output channel 2 after 3 ticks,
    3. Achieves 4 MAC ops in 3 ticks (`ticks = 3, macOps = 4, wireEnergy = 4, backpressureStalls = 0`)
       with `meshWellFormed` and `meshFifosValid` preserved! -/
theorem systolic_two_wave_pipeline_equiv (a0 a1 b0 b1 w0 w1 : Word) :
    let m0 := systolicTwoWaveMesh a0 a1 b0 b1 w0 w1
    let m1 := stepMesh m0
    let m2 := stepMesh m1
    let m3 := stepMeshN 3 m0
    peFires m1 0 = true ∧
    peFires m1 1 = true ∧
    m2.cost.macOps = 3 ∧
    (m3.channels 2).queue = [dotProductList [a0, a1] [w0, w1], dotProductList [b0, b1] [w0, w1]] ∧
    m3.cost = { ticks := 3, peOps := 4, macOps := 4, tokensMoved := 4,
                wireEnergy := 4, backpressureStalls := 0 } ∧
    meshWellFormed m3 ∧
    meshFifosValid m3 := by
  dsimp only
  have hm0 := systolicTwoWaveMesh_eq_twoWaveState a0 a1 b0 b1 w0 w1
  have hm1 : stepMesh (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1) =
      twoWaveState w0 w1 [0#64] [a0 * w0] [] [b0] [a1, b1]
        { ticks := 1, peOps := 1, macOps := 1, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 0 } := by
    rw [hm0]; exact twoWaveState_step1 a0 a1 b0 b1 w0 w1
  have hm2 : stepMesh (stepMesh (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1)) =
      twoWaveState w0 w1 [] [b0 * w0] [a0 * w0 + a1 * w1] [] [b1]
        { ticks := 2, peOps := 3, macOps := 3, tokensMoved := 3, wireEnergy := 3, backpressureStalls := 0 } := by
    rw [hm1]; exact twoWaveState_step2 a0 a1 b0 b1 w0 w1
  have hm3 : stepMeshN 3 (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1) =
      twoWaveState w0 w1 [] [] [a0 * w0 + a1 * w1, b0 * w0 + b1 * w1] [] []
        { ticks := 3, peOps := 4, macOps := 4, tokensMoved := 4, wireEnergy := 4, backpressureStalls := 0 } := by
    unfold stepMeshN; rw [hm1]; unfold stepMeshN; rw [twoWaveState_step2]; unfold stepMeshN
    rw [twoWaveState_step3]; rfl
  have hf0 : peFires (stepMesh (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1)) 0 = true := by
    rw [hm1]; simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
                    peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush]
  have hf1 : peFires (stepMesh (systolicTwoWaveMesh a0 a1 b0 b1 w0 w1)) 1 = true := by
    rw [hm1]; simp [twoWaveState, systolicDotMesh, systolicPE, systolicChannelInit, peFires,
                    peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush]
  have hdot : [a0 * w0 + a1 * w1, b0 * w0 + b1 * w1] =
      [dotProductList [a0, a1] [w0, w1], dotProductList [b0, b1] [w0, w1]] := by
    simp [dotProductList]
  refine ⟨hf0, hf1, ?_, ?_, ?_,
    stepMeshN_preserves_wellFormed 3 _ (systolicTwoWaveMesh_wellFormed a0 a1 b0 b1 w0 w1),
    stepMeshN_preserves_fifosValid 3 _ (systolicTwoWaveMesh_fifosValid a0 a1 b0 b1 w0 w1)⟩
  · rw [hm2]; rfl
  · rw [hm3]; exact hdot
  · rw [hm3]; rfl

/-- 2-PE spatial backpressure-stall-and-recovery test mesh:
    - PE 0 at `(0, 0)`: `.delay` with `reg = regInit`, `in0 = ch 0` (`[inTok]`), `out = ch 1`
    - PE 1 at `(1, 0)`: `.pass`, `in0 = ch 1` (capacity 1, FULL with `[fullTok]`), `out = ch 2` (`[]`, cap 2). -/
def backpressureChainMesh (inTok fullTok regInit : Word) : MeshState :=
  { numPEs      := 2
    numChannels := 3
    pes         := fun pid =>
      match pid with
      | 0 => { coord := (0, 0), op := .delay, reg := regInit, in0 := some 0, out := some 1 }
      | _ => { coord := (1, 0), op := .pass,  reg := 0#64,    in0 := some 1, out := some 2 }
    channels    := fun cid =>
      match cid with
      | 0 => { srcCoord := (0, 1), dstCoord := (0, 0), producer := none,   consumer := some 0, capacity := 1, queue := [inTok] }
      | 1 => { srcCoord := (0, 0), dstCoord := (1, 0), producer := some 0, consumer := some 1, capacity := 1, queue := [fullTok] }
      | _ => { srcCoord := (1, 0), dstCoord := (2, 0), producer := some 1, consumer := none,   capacity := 2, queue := [] }
    cost        := DataflowCostVec.zero }

theorem backpressureChainMesh_wellFormed (inTok fullTok regInit : Word) :
    meshWellFormed (backpressureChainMesh inTok fullTok regInit) := by
  unfold meshWellFormed backpressureChainMesh
  dsimp only
  constructor
  · intro cid hcid
    match cid with
    | 0 => exact ⟨fun _ h => (by cases h), fun c h => (by cases h; exact ⟨by omega, rfl, rfl⟩)⟩
    | 1 => exact ⟨fun p h => (by cases h; exact ⟨by omega, rfl, rfl⟩),
                  fun c h => (by cases h; exact ⟨by omega, rfl, rfl⟩)⟩
    | 2 => exact ⟨fun p h => (by cases h; exact ⟨by omega, rfl, rfl⟩),
                  fun _ h => (by cases h)⟩
    | _ + 3 => omega
  · intro p hp
    match p with
    | 0 =>
      refine ⟨fun cid hhas => ?_, fun cid hout => ?_⟩
      · rcases hhas with h0 | h1 | h2
        · cases h0; exact ⟨rfl, by omega, rfl, rfl⟩
        · cases h1
        · cases h2
      · cases hout; exact ⟨by omega, rfl, rfl⟩
    | 1 =>
      refine ⟨fun cid hhas => ?_, fun cid hout => ?_⟩
      · rcases hhas with h0 | h1 | h2
        · cases h0; exact ⟨rfl, by omega, rfl, rfl⟩
        · cases h1
        · cases h2
      · cases hout; exact ⟨by omega, rfl, rfl⟩
    | _ + 2 => omega

theorem backpressureChainMesh_fifosValid (inTok fullTok regInit : Word) :
    meshFifosValid (backpressureChainMesh inTok fullTok regInit) := by
  intro cid hcid
  unfold backpressureChainMesh at hcid ⊢
  dsimp only at hcid ⊢
  match cid with
  | 0 | 1 | 2 => simp [FifoChannel.valid]
  | _ + 3 => omega

private def bpState (reg0 : Word) (q0 q1 q2 : List Word) (c : DataflowCostVec) : MeshState :=
  { numPEs      := 2
    numChannels := 3
    pes         := fun pid =>
      match pid with
      | 0 => { coord := (0, 0), op := .delay, reg := reg0, in0 := some 0, out := some 1 }
      | _ => { coord := (1, 0), op := .pass,  reg := 0#64, in0 := some 1, out := some 2 }
    channels    := fun cid =>
      match cid with
      | 0 => { srcCoord := (0, 1), dstCoord := (0, 0), producer := none,   consumer := some 0, capacity := 1, queue := q0 }
      | 1 => { srcCoord := (0, 0), dstCoord := (1, 0), producer := some 0, consumer := some 1, capacity := 1, queue := q1 }
      | _ => { srcCoord := (1, 0), dstCoord := (2, 0), producer := some 1, consumer := none,   capacity := 2, queue := q2 }
    cost        := c }

private theorem bpState_peFires_ge2 (reg0 : Word) (q0 q1 q2 : List Word)
    (c : DataflowCostVec) (n : Nat) :
    peFires (bpState reg0 q0 q1 q2 c) (n + 2) = false := by
  unfold peFires
  have hlt : ¬ (n + 2 < 2) := by omega
  simp [bpState, hlt]

private theorem bpState_step1 (inTok fullTok regInit : Word) :
    stepMesh (bpState regInit [inTok] [fullTok] [] DataflowCostVec.zero) =
      bpState regInit [inTok] [] [fullTok]
        { ticks := 1, peOps := 1, macOps := 0, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 1 } := by
  unfold stepMesh
  dsimp only
  congr 1
  · funext pid
    match pid with
    | 0 | 1 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, evalPE]
    | n + 2 =>
      rw [bpState_peFires_ge2]; rfl
  · funext cid
    match cid with
    | 0 | 1 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate]
    | n + 2 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate, evalPE,
            readPortHead, FifoChannel.peek]

private theorem bpState_step2 (inTok fullTok regInit : Word) :
    stepMesh (bpState regInit [inTok] [] [fullTok]
      { ticks := 1, peOps := 1, macOps := 0, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 1 }) =
      bpState inTok [] [regInit] [fullTok]
        { ticks := 2, peOps := 2, macOps := 0, tokensMoved := 2, wireEnergy := 2, backpressureStalls := 1 } := by
  unfold stepMesh
  dsimp only
  congr 1
  · funext pid
    match pid with
    | 0 | 1 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, evalPE, readPortHead, FifoChannel.peek]
    | n + 2 =>
      rw [bpState_peFires_ge2]; rfl
  · funext cid
    match cid with
    | 0 | 1 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate, evalPE]
    | n + 2 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate]

private theorem bpState_step3 (inTok fullTok regInit : Word) :
    stepMesh (bpState inTok [] [regInit] [fullTok]
      { ticks := 2, peOps := 2, macOps := 0, tokensMoved := 2, wireEnergy := 2, backpressureStalls := 1 }) =
      bpState inTok [] [] [fullTok, regInit]
        { ticks := 3, peOps := 3, macOps := 0, tokensMoved := 3, wireEnergy := 3, backpressureStalls := 1 } := by
  unfold stepMesh
  dsimp only
  congr 1
  · funext pid
    match pid with
    | 0 | 1 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, evalPE]
    | n + 2 =>
      rw [bpState_peFires_ge2]; rfl
  · funext cid
    match cid with
    | 0 | 1 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate]
    | n + 2 =>
      simp [bpState, peFires, peInputsReady, peOutputReady, portHasToken,
            FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate, evalPE,
            readPortHead, FifoChannel.peek]

/-- **Dynamic Backpressure Stall & Recovery Execution Proof (`backpressure_stall_and_recovery_exec`):**
    On `backpressureChainMesh inTok fullTok regInit`:
    - Tick 1: PE 0 stalls on full `ch 1` (`peStalls = true`, `backpressureStalls = 1`,
      `ch 0` keeps `[inTok]` unpopped, `(pes 0).reg` stays `regInit`), while PE 1 drains `fullTok` into `ch 2`.
    - Tick 2: PE 0 unblocks and fires, latching `inTok` into `(pes 0).reg` and pushing `regInit` into `ch 1`.
    - Tick 3: PE 1 forwards `regInit` into `ch 2 = [fullTok, regInit]` with zero token loss! -/
theorem backpressure_stall_and_recovery_exec (inTok fullTok regInit : Word) :
    let m0 := backpressureChainMesh inTok fullTok regInit
    let m1 := stepMesh m0
    let m2 := stepMeshN 2 m0
    let m3 := stepMeshN 3 m0
    peStalls m0 0 = true ∧
    (m1.channels 0).queue = [inTok] ∧
    (m1.pes 0).reg = regInit ∧
    (m1.channels 1).queue = [] ∧
    (m1.channels 2).queue = [fullTok] ∧
    m1.cost.backpressureStalls = 1 ∧
    (m2.channels 0).queue = [] ∧
    (m2.pes 0).reg = inTok ∧
    (m2.channels 1).queue = [regInit] ∧
    (m3.channels 2).queue = [fullTok, regInit] ∧
    m3.cost = { ticks := 3, peOps := 3, macOps := 0, tokensMoved := 3,
                wireEnergy := 3, backpressureStalls := 1 } := by
  dsimp only
  have hm0 : backpressureChainMesh inTok fullTok regInit =
      bpState regInit [inTok] [fullTok] [] DataflowCostVec.zero := rfl
  have hm1 : stepMesh (backpressureChainMesh inTok fullTok regInit) =
      bpState regInit [inTok] [] [fullTok]
        { ticks := 1, peOps := 1, macOps := 0, tokensMoved := 1, wireEnergy := 1, backpressureStalls := 1 } := by
    rw [hm0]; exact bpState_step1 inTok fullTok regInit
  have hm2 : stepMeshN 2 (backpressureChainMesh inTok fullTok regInit) =
      bpState inTok [] [regInit] [fullTok]
        { ticks := 2, peOps := 2, macOps := 0, tokensMoved := 2, wireEnergy := 2, backpressureStalls := 1 } := by
    unfold stepMeshN; rw [hm1]; unfold stepMeshN; rw [bpState_step2]; rfl
  have hm3 : stepMeshN 3 (backpressureChainMesh inTok fullTok regInit) =
      bpState inTok [] [] [fullTok, regInit]
        { ticks := 3, peOps := 3, macOps := 0, tokensMoved := 3, wireEnergy := 3, backpressureStalls := 1 } := by
    unfold stepMeshN; rw [hm1]; unfold stepMeshN; rw [bpState_step2]; unfold stepMeshN; rw [bpState_step3]; rfl
  have hst0 : peStalls (backpressureChainMesh inTok fullTok regInit) 0 = true := by
    simp [backpressureChainMesh, peStalls, peInputsReady, peOutputReady, portHasToken,
          FifoChannel.isEmpty, FifoChannel.canPush]
  rw [hm1, hm2, hm3]
  exact ⟨hst0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## General Spatial Dataflow Fan-Out (`fork`), Subtraction (`sub`), & Comparison (`cmpLt`/`cmpEq`) -/

/-- Concrete 3-PE spatial mesh exercising `.fork` (1-to-2 fan-out), `.sub`, and `.cmpLt`
    simultaneously with exact nearest-neighbor `wireLength = 1` hops:
    - PE 0 at `(0, 0)`: `.fork` reads `a` from `ch 0` and fans out TWO exact copies to `ch 1` and `ch 2`,
    - PE 1 at `(1, 0)`: `.sub` computes `a - b` from `ch 1` and `ch 3`, writing to `ch 4`,
    - PE 2 at `(0, 1)`: `.cmpLt` computes `(if a <u b then 1 else 0)` from `ch 2` and `ch 5`, writing to `ch 6`! -/
def forkSubCmpMesh (a b : Word) : MeshState where
  numPEs      := 3
  numChannels := 7
  pes := fun pid =>
    match pid with
    | 0 => { coord := (0, 0), op := .fork,  in0 := some 0, out := some 1, out1 := some 2 }
    | 1 => { coord := (1, 0), op := .sub,   in0 := some 1, in1 := some 3, out := some 4 }
    | _ => { coord := (0, 1), op := .cmpLt, in0 := some 2, in1 := some 5, out := some 6 }
  channels := fun cid =>
    match cid with
    | 0 => { srcCoord := (0, 0), dstCoord := (0, 0), producer := none,   consumer := some 0, capacity := 2, queue := [a] }
    | 1 => { srcCoord := (0, 0), dstCoord := (1, 0), producer := some 0, consumer := some 1, capacity := 2, queue := [] }
    | 2 => { srcCoord := (0, 0), dstCoord := (0, 1), producer := some 0, consumer := some 2, capacity := 2, queue := [] }
    | 3 => { srcCoord := (1, 1), dstCoord := (1, 0), producer := none,   consumer := some 1, capacity := 2, queue := [b] }
    | 4 => { srcCoord := (1, 0), dstCoord := (2, 0), producer := some 1, consumer := none,   capacity := 2, queue := [] }
    | 5 => { srcCoord := (0, 2), dstCoord := (0, 1), producer := none,   consumer := some 2, capacity := 2, queue := [b] }
    | _ => { srcCoord := (0, 1), dstCoord := (1, 1), producer := some 2, consumer := none,   capacity := 2, queue := [] }
  cost := DataflowCostVec.zero

/-- `forkSubCmpMesh` is structurally well-formed (including dual-port `.fork` producer discipline)
    and respects strict `withinLightCone 1`. -/
theorem forkSubCmpMesh_wellFormed_and_local (a b : Word) :
    meshWellFormed (forkSubCmpMesh a b) ∧
    meshFifosValid (forkSubCmpMesh a b) ∧
    meshWithinLightCone 1 (forkSubCmpMesh a b) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold meshWellFormed forkSubCmpMesh; dsimp only
    constructor
    · intro cid hcid
      match cid with
      | 0 => exact ⟨(fun _ h => by cases h), (fun c h => by cases h; exact ⟨by omega, rfl, rfl⟩)⟩
      | 1 => exact ⟨(fun p h => by cases h; exact ⟨by omega, Or.inl rfl, rfl⟩),
                    (fun c h => by cases h; exact ⟨by omega, Or.inl rfl, rfl⟩)⟩
      | 2 => exact ⟨(fun p h => by cases h; exact ⟨by omega, Or.inr rfl, rfl⟩),
                    (fun c h => by cases h; exact ⟨by omega, Or.inl rfl, rfl⟩)⟩
      | 3 => exact ⟨(fun _ h => by cases h), (fun c h => by cases h; exact ⟨by omega, Or.inr rfl, rfl⟩)⟩
      | 4 => exact ⟨(fun p h => by cases h; exact ⟨by omega, rfl, rfl⟩), (fun _ h => by cases h)⟩
      | 5 => exact ⟨(fun _ h => by cases h), (fun c h => by cases h; exact ⟨by omega, Or.inr rfl, rfl⟩)⟩
      | 6 => exact ⟨(fun p h => by cases h; exact ⟨by omega, rfl, rfl⟩), (fun _ h => by cases h)⟩
      | _ + 7 => omega
    · intro p hp
      match p with
      | 0 =>
        refine ⟨fun cid hhas => ?_, fun cid hout => ?_⟩
        · rcases hhas with h0 | h1 | h2
          · cases h0; exact ⟨rfl, by omega, rfl, rfl⟩
          · cases h1
          · cases h2
        · rcases hout with h0 | h1
          · cases h0; exact ⟨by omega, rfl, rfl⟩
          · cases h1; exact ⟨by omega, rfl, rfl⟩
      | 1 =>
        refine ⟨fun cid hhas => ?_, fun cid hout => ?_⟩
        · rcases hhas with h0 | h1 | h2
          · cases h0; exact ⟨Or.inl rfl, by omega, rfl, rfl⟩
          · cases h1; exact ⟨Or.inr rfl, by omega, rfl, rfl⟩
          · cases h2
        · cases hout; exact ⟨by omega, rfl, rfl⟩
      | 2 =>
        refine ⟨fun cid hhas => ?_, fun cid hout => ?_⟩
        · rcases hhas with h0 | h1 | h2
          · cases h0; exact ⟨Or.inl rfl, by omega, rfl, rfl⟩
          · cases h1; exact ⟨Or.inr rfl, by omega, rfl, rfl⟩
          · cases h2
        · cases hout; exact ⟨by omega, rfl, rfl⟩
      | _ + 3 => omega
  · intro cid hcid
    match cid with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [forkSubCmpMesh, FifoChannel.valid]
    | _ + 7 => unfold forkSubCmpMesh at hcid; dsimp only at hcid; omega
  · intro cid hcid
    match cid with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [forkSubCmpMesh, withinLightCone, wireLength, natDist]
    | _ + 7 => unfold forkSubCmpMesh at hcid; dsimp only at hcid; omega

/-- **Verified Fan-Out (`fork`) + `sub` + `cmpLt` Execution Theorem (`dataflow_fork_sub_cmp_correct`):**
    For ALL 64-bit input words `a, b : Word`:
    - Tick 1: PE 0 (`.fork`) duplicates `a` simultaneously into BOTH `ch 1 = [a]` and `ch 2 = [a]`
      (charging `tokensMoved = 2`, `wireEnergy = 2` for both fan-out wires!),
    - Tick 2: PE 1 (`.sub`) and PE 2 (`.cmpLt`) fire in parallel, producing exact `ch 4 = [a - b]`
      and `ch 6 = [if BitVec.ult a b then 1#64 else 0#64]`! -/
theorem dataflow_fork_sub_cmp_correct (a b : Word) :
    let m1 := stepMesh (forkSubCmpMesh a b)
    let m2 := stepMeshN 2 (forkSubCmpMesh a b)
    (m1.channels 1).queue = [a] ∧
    (m1.channels 2).queue = [a] ∧
    m1.cost = { ticks := 1, peOps := 1, macOps := 0, tokensMoved := 2, wireEnergy := 2, backpressureStalls := 0 } ∧
    (m2.channels 4).queue = [a - b] ∧
    (m2.channels 6).queue = [if BitVec.ult a b then 1#64 else 0#64] ∧
    m2.cost = { ticks := 2, peOps := 3, macOps := 0, tokensMoved := 4, wireEnergy := 4, backpressureStalls := 0 } := by
  dsimp only
  let s1 : MeshState :=
    { forkSubCmpMesh a b with
      channels := fun cid =>
        let ch := (forkSubCmpMesh a b).channels cid
        match cid with
        | 0 => { ch with queue := [] }
        | 1 => { ch with queue := [a] }
        | 2 => { ch with queue := [a] }
        | _ => ch
      cost := { ticks := 1, peOps := 1, macOps := 0, tokensMoved := 2, wireEnergy := 2, backpressureStalls := 0 } }
  have hm1 : stepMesh (forkSubCmpMesh a b) = s1 := by
    unfold stepMesh; dsimp only; congr 1
    · funext pid; match pid with
      | 0 | 1 | 2 => simp [forkSubCmpMesh, peFires, peInputsReady, peOutputReady, portHasToken,
                           FifoChannel.isEmpty, FifoChannel.canPush, evalPE]
      | n + 3 =>
        have hnf : peFires (forkSubCmpMesh a b) (n + 3) = false := by
          unfold peFires forkSubCmpMesh; dsimp only
          have hlt : ¬ (n + 3 < 3) := by omega
          simp [hlt]
        simp [hnf]
    · funext cid; match cid with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp [forkSubCmpMesh, peFires, peInputsReady, peOutputReady, portHasToken,
              FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate, evalPE, readPortHead, FifoChannel.peek]
      | n + 6 =>
        simp [forkSubCmpMesh, peFires, peInputsReady, peOutputReady, portHasToken,
              FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate]
  have hm2_eq : stepMeshN 2 (forkSubCmpMesh a b) = stepMesh s1 := by
    unfold stepMeshN; rw [hm1]; rfl
  rw [hm1, hm2_eq]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [stepMesh, s1, forkSubCmpMesh, peFires, peInputsReady, peOutputReady, portHasToken,
          FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate, evalPE, readPortHead, FifoChannel.peek]
  · simp [stepMesh, s1, forkSubCmpMesh, peFires, peInputsReady, peOutputReady, portHasToken,
          FifoChannel.isEmpty, FifoChannel.canPush, FifoChannel.syncUpdate, evalPE, readPortHead, FifoChannel.peek]
  · simp only [stepMesh, s1, forkSubCmpMesh, meshTickCost, sumPeCostsAux, peTickCost, peFires, peStalls,
               peInputsReady, peOutputReady, portHasToken, FifoChannel.isEmpty, FifoChannel.canPush,
               FifoChannel.wireLen, wireLength, natDist, DataflowCostVec.zero, List.isEmpty, List.length]
    rfl

end WrelaTargets.Isa.Dataflow
