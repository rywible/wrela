/-
  WrelaTargets.Isa.DataflowWitness: Non-Register Combinational Stream Transform
  Witness Instantiated Directly Over `WrelaCore.TargetInterface` (AU-T1).

  Architectural Property (Contract A / AU-T1):
  - Imports ONLY `WrelaCore.TargetInterface` (ZERO transitive import of
    `WrelaCore.Isa.Rv64`, `WrelaCore.Semantics`, `WrelaCore.Constitution.Defaults`,
    `WrelaCore.Constitution.Bridge`, or `WrelaCore.Core.Canonical`).
  - Zero fictional registers, zero program counter (PC), zero linear instruction
    memory, and zero linear RAM layout: models a bounded combinational stream
    transform DAG (`StreamDag`) over `List Nat` streams with an explicit designated
    output tap (`entryTap`), deterministic bounded framing (`FrameCodec`), exact
    additive DAG resource costs (`ResourceModel`), single-semantics observation
    erasure (`ObservationModel`), and canonical self-delimiting binary encoding
    (`ProgramEncoding`).
  - Proves positive obligations (`TotalCorrectAtTarget`, `WithinBudgetAtTarget`,
    `NonVacuousAtTarget`, deterministic framing, exact additive costs, observation
    erasure equivalence, and `ProgramEncoding` round-trip + trailing-byte rejection)
    for a concrete 3-stage combinational pipeline (`affine 2 1 -> filterGe 5 -> windowSum2`).
  - Proves concrete negative counterexamples rejecting:
      (a) incompatible output ordering (`reorderedOutputDag` appends `.reverseOut`
          and fails `TotalCorrectAtTarget` for EVERY budget), AND
      (b) inconsistent loader/decoder views (`badTrailingLoader` accepting trailing
          bytes and `badEntryLoader` accepting mismatched `entryTap ≠ stages.length`
          break `ProgramEncoding`).

  Soundness discipline:
    - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
      zero floats.
-/
import WrelaCore.TargetInterface

namespace WrelaTargets.Isa.DataflowWitness

open WrelaCore.TargetInterface

/-! ============================================================================
    Section 1: Non-Register Combinational Stream DAG & Pure Evaluation
    ============================================================================ -/

/-- Sliding 2-element combinational window sum `[x0+x1, x1+x2, ...]`, preserving order. -/
def windowSum2Fn : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => (a + b) :: windowSum2Fn (b :: rest)

theorem windowSum2Fn_length_le : ∀ xs : List Nat, (windowSum2Fn xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | [_] => Nat.zero_le 1
  | _ :: b :: rest => by
    simp only [windowSum2Fn, List.length_cons]
    have ih := windowSum2Fn_length_le (b :: rest)
    simp only [List.length_cons] at ih
    omega

/-- Pure combinational stream stage operators (zero registers, zero PC, zero RAM). -/
inductive StreamOp where
  | affine     (gain bias : Nat) -- elementwise `x ↦ gain * x + bias`
  | clampMax   (hi : Nat)        -- elementwise `x ↦ min x hi`
  | filterGe   (thresh : Nat)    -- order-preserving filter keeping `x ≥ thresh`
  | windowSum2                   -- order-preserving 2-element sliding window sum
  | reverseOut                   -- order-reversing stage (counterexample witness)
  deriving DecidableEq, BEq, Repr

/-- Parameter byte-width validity for canonical `StreamOp` encoding. -/
def StreamOp.valid : StreamOp → Prop
  | .affine g b  => g < 256 ∧ b < 256
  | .clampMax hi => hi < 256
  | .filterGe th => th < 256
  | .windowSum2  => True
  | .reverseOut  => True

/-- Evaluate one combinational stream stage deterministically. -/
def evalStreamOp : StreamOp → List Nat → List Nat
  | .affine g b, xs  => xs.map (fun x => g * x + b)
  | .clampMax hi, xs => xs.map (fun x => min x hi)
  | .filterGe th, xs => xs.filter (fun x => decide (th ≤ x))
  | .windowSum2, xs  => windowSum2Fn xs
  | .reverseOut, xs  => xs.reverse

/-- Bounded combinational stream transform DAG: ordered acyclic stage pipeline
    with explicit designated output tap `entryTap` and stream length ceiling.
    ZERO registers, ZERO PC, ZERO linear instruction memory. -/
structure StreamDag where
  stages       : List StreamOp
  entryTap     : Nat
  maxStreamLen : Nat
  deriving DecidableEq, BEq, Repr

/-- Structural validity of a `StreamDag` against target stream ceiling `capLen`. -/
def StreamDag.valid (capLen : Nat) (d : StreamDag) : Prop :=
  1 ≤ d.stages.length ∧
  d.stages.length ≤ 16 ∧
  1 ≤ d.maxStreamLen ∧
  d.maxStreamLen ≤ capLen ∧
  d.entryTap = d.stages.length ∧
  (∀ op ∈ d.stages, op.valid)

/-! ============================================================================
    Section 2: Additive Monotone Combinational Resource Model (`ResourceModel`)
    ============================================================================ -/

/-- Exact combinational DAG resource cost (zero ISA instructions or register counts). -/
structure DataflowCost where
  stageEvals : Nat := 0
  elemOps    : Nat := 0
  wireTokens : Nat := 0
  deriving DecidableEq, BEq, Repr

def DataflowCost.zero : DataflowCost := {}

def DataflowCost.add (a b : DataflowCost) : DataflowCost where
  stageEvals := a.stageEvals + b.stageEvals
  elemOps    := a.elemOps + b.elemOps
  wireTokens := a.wireTokens + b.wireTokens

def DataflowCost.le (a b : DataflowCost) : Prop :=
  a.stageEvals ≤ b.stageEvals ∧
  a.elemOps ≤ b.elemOps ∧
  a.wireTokens ≤ b.wireTokens

def DataflowCost.total (c : DataflowCost) : Nat :=
  c.stageEvals + c.elemOps + c.wireTokens

/-- Linear combinational DAG resource budget in input stream length `n`. -/
structure DataflowBudget where
  maxStages    : Nat
  elemPerToken : Nat
  elemConst    : Nat
  wirePerToken : Nat
  wireConst    : Nat
  deriving DecidableEq, BEq, Repr

def DataflowBudget.eval (b : DataflowBudget) (n : Nat) : DataflowCost where
  stageEvals := b.maxStages
  elemOps    := b.elemPerToken * n + b.elemConst
  wireTokens := b.wirePerToken * n + b.wireConst

/-- Exact per-stage combinational cost charged when propagating `inStream` to `outStream`. -/
def stageStepCost (inStream outStream : List Nat) : DataflowCost where
  stageEvals := 1
  elemOps    := inStream.length
  wireTokens := outStream.length

/-- Law-carrying `ResourceModel` for combinational stream DAGs. -/
def dataflowResourceModel : ResourceModel DataflowCost DataflowBudget where
  costModelId       := "wrela.cost.combinational_dataflow_3axis"
  zero              := DataflowCost.zero
  add               := DataflowCost.add
  le                := DataflowCost.le
  budgetValid       := fun b => 1 ≤ b.maxStages
  budgetEval        := DataflowBudget.eval
  withinBudget      := fun b n c => 1 ≤ b.maxStages ∧ c.le (b.eval n)
  add_assoc := by
    intro a b c
    cases a; cases b; cases c
    simp only [DataflowCost.add, Nat.add_assoc]
  zero_add := by
    intro a; cases a; simp [DataflowCost.add, DataflowCost.zero]
  add_zero := by
    intro a; cases a; simp [DataflowCost.add, DataflowCost.zero]
  le_refl := fun a => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun _ _ _ h1 h2 =>
    ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩
  cost_monotone := fun _ _ _ _ hac hbd =>
    ⟨Nat.add_le_add hac.1 hbd.1,
     Nat.add_le_add hac.2.1 hbd.2.1,
     Nat.add_le_add hac.2.2 hbd.2.2⟩
  le_add_right := fun _ _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  withinBudget_mono := fun _ _ _ _ hle ⟨hv, hcb⟩ =>
    ⟨hv, ⟨Nat.le_trans hle.1 hcb.1, Nat.le_trans hle.2.1 hcb.2.1, Nat.le_trans hle.2.2 hcb.2.2⟩⟩

/-! ============================================================================
    Section 3: Stage-Propagation `MachineSemantics` & `ObservationModel`
    ============================================================================ -/

/-- Pure combinational stage-propagation snapshot (ZERO registers, ZERO PC, ZERO RAM). -/
structure DagEvalState where
  remaining : List StreamOp
  stream    : List Nat
  stageIdx  : Nat
  cost      : DataflowCost
  deriving DecidableEq, BEq, Repr

def dagInitState (d : StreamDag) (inp : List Nat) : DagEvalState where
  remaining := d.stages
  stream    := inp
  stageIdx  := 0
  cost      := DataflowCost.zero

def dagClassify (st : DagEvalState) : Option (ExecOutcome (List Nat) DataflowCost) :=
  match st.remaining with
  | [] => some (.haltOk st.stream st.cost)
  | _  => none

def dagStep (st : DagEvalState) : Option DagEvalState :=
  match st.remaining with
  | [] => none
  | op :: rest =>
    let out := evalStreamOp op st.stream
    let sc  := stageStepCost st.stream out
    some { remaining := rest
           stream    := out
           stageIdx  := st.stageIdx + 1
           cost      := st.cost.add sc }

theorem dagHaltStable (st : DagEvalState) (o : ExecOutcome (List Nat) DataflowCost)
    (hcl : dagClassify st = some o) :
    o.isTerminal = true ∧ dagStep st = none := by
  cases st with
  | mk rem stream idx cost =>
    cases rem with
    | nil =>
      simp only [dagClassify, Option.some.injEq] at hcl
      subst hcl
      exact ⟨rfl, rfl⟩
    | cons _ _ => simp [dagClassify] at hcl

/-- Law-carrying `MachineSemantics` for pure combinational stream DAG propagation. -/
def dataflowSemantics :
    MachineSemantics DagEvalState StreamDag (List Nat) (List Nat) DataflowCost :=
  MachineSemantics.ofStep dagInitState dagStep dagClassify (fun _ => "dag_fault") dagHaltStable

/-- Single observed combinational stage step directly wrapping `dagStep` (zero duplication). -/
def dagStepObs (st : DagEvalState) : Option (DagEvalState × TargetObsEvent DataflowCost) :=
  match st.remaining with
  | [] => none
  | op :: rest =>
    let out := evalStreamOp op st.stream
    let sc  := stageStepCost st.stream out
    some ({ remaining := rest
            stream    := out
            stageIdx  := st.stageIdx + 1
            cost      := st.cost.add sc },
          { controlDecision := st.stageIdx
            touchedRanges   := [(st.stageIdx, st.stream.length)]
            varLatencyOps   := none
            trapped         := false
            stepCost        := sc })

theorem dagStepObs_fst_eq_step (st : DagEvalState) :
    (dagStepObs st).map Prod.fst = dagStep st := by
  cases st with
  | mk rem stream idx cost =>
    cases rem <;> rfl

/-- Law-carrying `ObservationModel` with proved single-semantics erasure equivalence. -/
def dataflowObservationModel :
    ObservationModel DagEvalState StreamDag (List Nat) (List Nat) DataflowCost
      (TargetObsTrace DataflowCost) dataflowSemantics :=
  ObservationModel.ofStepObs
    "wrela.obs.combinational_dataflow_stage_trace"
    dagInitState
    dagStep
    dagStepObs
    dagStepObs_fst_eq_step
    dagClassify
    (fun _ => "dag_fault")
    (fun st => st.cost)
    DataflowCost.zero
    (fun st => { controlDecision := st.stageIdx, touchedRanges := [],
                 varLatencyOps := none, trapped := true, stepCost := DataflowCost.zero })
    dagHaltStable

/-! ============================================================================
    Section 4: Canonical Self-Delimiting `ProgramEncoding StreamDag`
    ============================================================================ -/

private theorem uint8_toNat_ofNat_lt {n : Nat} (hn : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  change n % 256 = n
  exact Nat.mod_eq_of_lt hn

private theorem uint8_ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  cases b with
  | ofBitVec bv =>
    change UInt8.ofBitVec (BitVec.ofNat 8 bv.toNat) = UInt8.ofBitVec bv
    simp

def encodeStreamOp : StreamOp → List UInt8
  | .affine g b  => [0x01, UInt8.ofNat g, UInt8.ofNat b]
  | .clampMax hi => [0x02, UInt8.ofNat hi]
  | .filterGe th => [0x03, UInt8.ofNat th]
  | .windowSum2  => [0x04]
  | .reverseOut  => [0x05]

def decodeStreamOp : List UInt8 → Option (StreamOp × List UInt8)
  | 0x01 :: g :: b :: rest => some (.affine g.toNat b.toNat, rest)
  | 0x02 :: hi :: rest     => some (.clampMax hi.toNat, rest)
  | 0x03 :: th :: rest     => some (.filterGe th.toNat, rest)
  | 0x04 :: rest           => some (.windowSum2, rest)
  | 0x05 :: rest           => some (.reverseOut, rest)
  | _                      => none

private theorem decodeStreamOp_encode (op : StreamOp) (hv : op.valid) (rest : List UInt8) :
    decodeStreamOp (encodeStreamOp op ++ rest) = some (op, rest) := by
  cases op with
  | affine g b =>
    simp only [encodeStreamOp, List.cons_append, List.nil_append, decodeStreamOp,
               uint8_toNat_ofNat_lt hv.1, uint8_toNat_ofNat_lt hv.2]
  | clampMax hi =>
    simp only [encodeStreamOp, List.cons_append, List.nil_append, decodeStreamOp,
               uint8_toNat_ofNat_lt hv]
  | filterGe th =>
    simp only [encodeStreamOp, List.cons_append, List.nil_append, decodeStreamOp,
               uint8_toNat_ofNat_lt hv]
  | windowSum2 => rfl
  | reverseOut => rfl

private theorem decodeStreamOp_implies {bs rest : List UInt8} {op : StreamOp}
    (h : decodeStreamOp bs = some (op, rest)) :
    op.valid ∧ encodeStreamOp op ++ rest = bs := by
  unfold decodeStreamOp at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rename_i g b tl
    exact ⟨⟨g.toNat_lt, b.toNat_lt⟩, by simp [encodeStreamOp]⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rename_i hi tl
    exact ⟨hi.toNat_lt, by simp [encodeStreamOp]⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rename_i th tl
    exact ⟨th.toNat_lt, by simp [encodeStreamOp]⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨trivial, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨trivial, rfl⟩
  · cases h

def encodeStreamOps : List StreamOp → List UInt8
  | [] => []
  | op :: ops => encodeStreamOp op ++ encodeStreamOps ops

def decodeStreamOps : Nat → List UInt8 → Option (List StreamOp × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match decodeStreamOp bs with
    | none => none
    | some (op, rest1) =>
      match decodeStreamOps n rest1 with
      | none => none
      | some (ops, rest2) => some (op :: ops, rest2)

private theorem decodeStreamOps_encode (ops : List StreamOp)
    (hv : ∀ op ∈ ops, op.valid) (rest : List UInt8) :
    decodeStreamOps ops.length (encodeStreamOps ops ++ rest) = some (ops, rest) := by
  induction ops with
  | nil => rfl
  | cons op tl ih =>
    simp only [List.length_cons, encodeStreamOps, List.append_assoc, decodeStreamOps]
    rw [decodeStreamOp_encode op (hv op (List.mem_cons_self ..))]
    dsimp only
    rw [ih (fun o ho => hv o (List.mem_cons_of_mem _ ho))]

private theorem decodeStreamOps_implies :
    ∀ (n : Nat) (bs rest : List UInt8) (ops : List StreamOp),
      decodeStreamOps n bs = some (ops, rest) →
      ops.length = n ∧ (∀ op ∈ ops, op.valid) ∧ encodeStreamOps ops ++ rest = bs
  | 0, bs, rest, ops, h => by
    simp only [decodeStreamOps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ hm => by cases hm), rfl⟩
  | n + 1, bs, rest, ops, h => by
    unfold decodeStreamOps at h
    cases h1 : decodeStreamOp bs with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨op, r1⟩
      rw [h1] at h
      dsimp only at h
      cases h2 : decodeStreamOps n r1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨tl, r2⟩
        rw [h2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hopV, hopEq⟩ := decodeStreamOp_implies h1
        obtain ⟨htlLen, htlV, htlEq⟩ := decodeStreamOps_implies n r1 r2 tl h2
        refine ⟨by simp [htlLen], ?_, ?_⟩
        · intro o ho
          rcases List.mem_cons.mp ho with rfl | hmem
          · exact hopV
          · exact htlV o hmem
        · simp only [encodeStreamOps, List.append_assoc, htlEq, hopEq]

/-- Canonical self-delimiting binary image for a `StreamDag`:
    `"WDF1" || stages.length (u8) || entryTap (u8) || maxStreamLen (u8) || stages`. -/
def encodeStreamDag (d : StreamDag) : List UInt8 :=
  [0x57, 0x44, 0x46, 0x31,
   UInt8.ofNat d.stages.length,
   UInt8.ofNat d.entryTap,
   UInt8.ofNat d.maxStreamLen] ++ encodeStreamOps d.stages

/-- Canonical strict decoder rejecting wrong magic, out-of-range counts,
    mismatched `entryTap ≠ stageCount`, invalid ops, and ANY trailing byte. -/
def decodeStreamDag (capLen : Nat) (bs : List UInt8) : Option StreamDag :=
  match bs with
  | 0x57 :: 0x44 :: 0x46 :: 0x31 :: cntB :: tapB :: maxB :: rest =>
    let cnt := cntB.toNat
    let tap := tapB.toNat
    let mlen := maxB.toNat
    if 1 ≤ cnt ∧ cnt ≤ 16 ∧ 1 ≤ mlen ∧ mlen ≤ capLen ∧ tap = cnt then
      match decodeStreamOps cnt rest with
      | some (ops, []) => some { stages := ops, entryTap := tap, maxStreamLen := mlen }
      | _ => none
    else
      none
  | _ => none

theorem decodeStreamDag_encode (capLen : Nat) (hCap : capLen < 256)
    (d : StreamDag) (hv : d.valid capLen) :
    decodeStreamDag capLen (encodeStreamDag d) = some d := by
  rcases hv with ⟨h1, h2, h3, h4, htap, hops⟩
  unfold encodeStreamDag decodeStreamDag
  simp only [List.cons_append, List.nil_append]
  rw [uint8_toNat_ofNat_lt (by omega : d.stages.length < 256),
      uint8_toNat_ofNat_lt (by omega : d.entryTap < 256),
      uint8_toNat_ofNat_lt (by omega : d.maxStreamLen < 256)]
  have hcond : 1 ≤ d.stages.length ∧ d.stages.length ≤ 16 ∧
      1 ≤ d.maxStreamLen ∧ d.maxStreamLen ≤ capLen ∧ d.entryTap = d.stages.length :=
    ⟨h1, h2, h3, h4, htap⟩
  simp only [hcond, and_self, ↓reduceIte]
  have hd := decodeStreamOps_encode d.stages hops []
  rw [List.append_nil] at hd
  rw [hd]
  dsimp only
  rw [← htap]

theorem decodeStreamDag_implies (capLen : Nat) {bs : List UInt8} {d : StreamDag}
    (h : decodeStreamDag capLen bs = some d) :
    d.valid capLen ∧ encodeStreamDag d = bs := by
  unfold decodeStreamDag at h
  split at h
  · rename_i cntB tapB maxB rest
    dsimp only at h
    split at h
    · rename_i hcond
      cases hd : decodeStreamOps cntB.toNat rest with
      | none => rw [hd] at h; cases h
      | some p =>
        rcases p with ⟨ops, rem⟩
        rw [hd] at h
        cases rem with
        | cons _ _ => cases h
        | nil =>
          injection h with hEq
          subst hEq
          obtain ⟨hlen, hopsV, hencOps⟩ := decodeStreamOps_implies cntB.toNat rest [] ops hd
          rw [List.append_nil] at hencOps
          refine ⟨?_, ?_⟩
          · dsimp only [StreamDag.valid]
            exact ⟨by omega, by omega, hcond.2.2.1, hcond.2.2.2.1, by omega, hopsV⟩
          · unfold encodeStreamDag
            simp only [hlen, List.cons_append, List.nil_append, uint8_ofNat_toNat, hencOps]
    · cases h
  · cases h

theorem decodeStreamDag_rejects_trailing (capLen : Nat) (hCap : capLen < 256)
    (bs : List UInt8) (d : StreamDag) (b : UInt8) (extra : List UInt8)
    (h : decodeStreamDag capLen bs = some d) :
    decodeStreamDag capLen (bs ++ (b :: extra)) = none := by
  obtain ⟨hv, henc⟩ := decodeStreamDag_implies capLen h
  rw [← henc]
  rcases hv with ⟨h1, h2, h3, h4, htap, hops⟩
  unfold encodeStreamDag decodeStreamDag
  simp only [List.cons_append, List.nil_append]
  rw [uint8_toNat_ofNat_lt (by omega : d.stages.length < 256),
      uint8_toNat_ofNat_lt (by omega : d.entryTap < 256),
      uint8_toNat_ofNat_lt (by omega : d.maxStreamLen < 256)]
  have hcond : 1 ≤ d.stages.length ∧ d.stages.length ≤ 16 ∧
      1 ≤ d.maxStreamLen ∧ d.maxStreamLen ≤ capLen ∧ d.entryTap = d.stages.length :=
    ⟨h1, h2, h3, h4, htap⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [decodeStreamOps_encode d.stages hops (b :: extra)]

/-- Law-carrying `ProgramEncoding StreamDag` with canonical round-trip, uniqueness,
    unconditional trailing-byte rejection, and designated entry-tap consistency. -/
def dataflowProgramEncoding (capLen : Nat) (hCap : capLen < 256) : ProgramEncoding StreamDag where
  profileId               := "wrela.prog.combinational_dataflow_v1"
  encode                  := encodeStreamDag
  decode                  := decodeStreamDag capLen
  validate                := StreamDag.valid capLen
  validBytes              := fun bs => (decodeStreamDag capLen bs).isSome = true
  entryConsistent         := fun d => d.entryTap = d.stages.length ∧ 1 ≤ d.stages.length
  decode_encode           := fun d hv => decodeStreamDag_encode capLen hCap d hv
  encode_decode           := fun bs d h => (decodeStreamDag_implies capLen h).2
  decode_implies_valid    := fun bs d h => ⟨(decodeStreamDag_implies capLen h).1, by rw [h]; rfl⟩
  validBytes_iff          := fun _ => Iff.rfl
  rejects_trailing        := fun bs d b extra h => decodeStreamDag_rejects_trailing capLen hCap bs d b extra h
  decode_entry_consistent := fun bs d h =>
    let hv := (decodeStreamDag_implies capLen h).1
    ⟨hv.2.2.2.2.1, hv.1⟩

/-! ============================================================================
    Section 5: Deterministic Bounded Stream Framing (`FrameCodec`, Zero RAM)
    ============================================================================ -/

def encodeU16s : List Nat → List UInt8
  | [] => []
  | v :: vs => UInt8.ofNat (v % 256) :: UInt8.ofNat ((v / 256) % 256) :: encodeU16s vs

def decodeU16s : Nat → List UInt8 → Option (List Nat × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, b0 :: b1 :: rest =>
    match decodeU16s n rest with
    | none => none
    | some (tl, rem) => some ((b0.toNat + b1.toNat * 256) :: tl, rem)
  | _ + 1, _ => none

private theorem encodeU16s_length : ∀ xs : List Nat, (encodeU16s xs).length = 2 * xs.length
  | [] => rfl
  | _ :: tl => by simp [encodeU16s, encodeU16s_length tl]; omega

private theorem decodeU16s_encode (xs : List Nat) (hb : ∀ x ∈ xs, x < 65536) (rest : List UInt8) :
    decodeU16s xs.length (encodeU16s xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hx := hb x (List.mem_cons_self ..)
    simp only [List.length_cons, encodeU16s, List.cons_append, decodeU16s]
    rw [ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))]
    dsimp only
    congr 1; congr 1; congr 1
    rw [uint8_toNat_ofNat_lt (Nat.mod_lt x (by decide)),
        uint8_toNat_ofNat_lt (Nat.mod_lt (x / 256) (by decide))]
    have hhi : (x / 256) % 256 = x / 256 := Nat.mod_eq_of_lt (by omega)
    rw [hhi]
    omega

private theorem decodeU16s_implies :
    ∀ (n : Nat) (bs rest : List UInt8) (xs : List Nat),
      decodeU16s n bs = some (xs, rest) →
      xs.length = n ∧ (∀ x ∈ xs, x < 65536) ∧ encodeU16s xs ++ rest = bs
  | 0, bs, rest, xs, h => by
    simp only [decodeU16s, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ hm => by cases hm), rfl⟩
  | n + 1, b0 :: b1 :: r0, rest, xs, h => by
    unfold decodeU16s at h
    cases hd : decodeU16s n r0 with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨tl, rem⟩
      rw [hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hl, hb, henc⟩ := decodeU16s_implies n r0 rem tl hd
      have h0 := b0.toNat_lt
      have h1 := b1.toNat_lt
      refine ⟨by simp [hl], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · omega
        · exact hb x hmem
      · simp only [encodeU16s, List.cons_append, List.cons.injEq]
        refine ⟨?_, ?_, henc⟩
        · rw [show (b0.toNat + b1.toNat * 256) % 256 = b0.toNat by omega]
          exact uint8_ofNat_toNat b0
        · rw [show (b0.toNat + b1.toNat * 256) / 256 % 256 = b1.toNat by omega]
          exact uint8_ofNat_toNat b1
  | _ + 1, [], _, _, h | _ + 1, [_], _, _, h => by cases h

/-- Canonical deterministic stream frame encoder: `"WS" || len (u8) || elems (u16 LE)*`. -/
def encodeStreamFrame (maxLen : Nat) (xs : List Nat) : Option (List UInt8) :=
  if decide (xs.length ≤ maxLen) && xs.all (fun x => decide (x < 65536)) then
    some ([0x57, 0x53, UInt8.ofNat xs.length] ++ encodeU16s xs)
  else
    none

/-- Canonical strict stream frame decoder rejecting oversize frames, bad magic,
    out-of-range counts, truncated payloads, and ANY trailing bytes. -/
def decodeStreamFrame (maxLen : Nat) (raw : List UInt8) : Option (List Nat) :=
  if 3 + 2 * maxLen < raw.length then none
  else
    match raw with
    | 0x57 :: 0x53 :: cntB :: rest =>
      if cntB.toNat ≤ maxLen then
        match decodeU16s cntB.toNat rest with
        | some (xs, []) => some xs
        | _ => none
      else none
    | _ => none

private theorem decodeStreamFrame_implies (maxLen : Nat) {raw : List UInt8} {xs : List Nat}
    (h : decodeStreamFrame maxLen raw = some xs) :
    xs.length ≤ maxLen ∧ (∀ x ∈ xs, x < 65536) ∧
    [0x57, 0x53, UInt8.ofNat xs.length] ++ encodeU16s xs = raw := by
  unfold decodeStreamFrame at h
  split at h
  · cases h
  · split at h
    · rename_i cntB rest hrawEq
      split at h
      · rename_i hle
        cases hd : decodeU16s cntB.toNat rest with
        | none => rw [hd] at h; cases h
        | some p =>
          rcases p with ⟨ys, rem⟩
          rw [hd] at h
          cases rem with
          | cons _ _ => cases h
          | nil =>
            injection h with hEq
            subst hEq
            obtain ⟨hl, hb, henc⟩ := decodeU16s_implies cntB.toNat rest [] ys hd
            rw [List.append_nil] at henc
            refine ⟨by omega, hb, ?_⟩
            simp only [hl, List.cons_append, List.nil_append, uint8_ofNat_toNat, henc]
      · cases h
    · cases h

theorem decodeStreamFrame_rejects_trailing (maxLen : Nat) (hCap : maxLen < 256)
    (bs : List UInt8) (xs : List Nat) (b : UInt8) (extra : List UInt8)
    (h : decodeStreamFrame maxLen bs = some xs) :
    decodeStreamFrame maxLen (bs ++ (b :: extra)) = none := by
  obtain ⟨hlen, hb, henc⟩ := decodeStreamFrame_implies maxLen h
  rw [← henc]
  unfold decodeStreamFrame
  split
  · rfl
  · simp only [List.cons_append, List.nil_append]
    rw [uint8_toNat_ofNat_lt (by omega : xs.length < 256)]
    simp only [hlen, ↓reduceIte]
    rw [decodeU16s_encode xs hb (b :: extra)]

private theorem streamFrame_roundtrip (maxLen : Nat) (hCap : maxLen < 256)
    (xs : List Nat) (raw : List UInt8)
    (hv : xs.length ≤ maxLen ∧ ∀ x ∈ xs, x < 65536)
    (hEnc : encodeStreamFrame maxLen xs = some raw) :
    raw.length ≤ 3 + 2 * maxLen ∧ decodeStreamFrame maxLen raw = some xs := by
  rcases hv with ⟨hlen, hb⟩
  unfold encodeStreamFrame at hEnc
  have hall : xs.all (fun x => decide (x < 65536)) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hb x hx))
  simp only [hlen, decide_true, hall, Bool.and_self, ↓reduceIte, Option.some.injEq] at hEnc
  subst hEnc
  have hrawLen : ([0x57, 0x53, UInt8.ofNat xs.length] ++ encodeU16s xs).length = 3 + 2 * xs.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, encodeU16s_length]
  refine ⟨by omega, ?_⟩
  unfold decodeStreamFrame
  have hnotgt : ¬ 3 + 2 * maxLen < ([0x57, 0x53, UInt8.ofNat xs.length] ++ encodeU16s xs).length := by omega
  simp only [hnotgt, ↓reduceIte]
  simp only [List.cons_append, List.nil_append]
  rw [uint8_toNat_ofNat_lt (by omega : xs.length < 256)]
  simp only [hlen, ↓reduceIte]
  have hd := decodeU16s_encode xs hb []
  rw [List.append_nil] at hd
  rw [hd]

/-- Law-carrying `FrameCodec` for bounded `List Nat` streams (zero linear RAM layout). -/
def dataflowFrameCodec (maxLen : Nat) (hCap : maxLen < 256) :
    FrameCodec (List Nat) (List Nat) (List UInt8) (List UInt8) where
  framingId           := "wrela.framing.combinational_stream_u16le"
  maxInBytes          := 3 + 2 * maxLen
  maxOutBytes         := 3 + 2 * maxLen
  validLogicalIn      := fun xs => xs.length ≤ maxLen ∧ ∀ x ∈ xs, x < 65536
  validLogicalOut     := fun ys => ys.length ≤ maxLen ∧ ∀ y ∈ ys, y < 65536
  encodeIn            := encodeStreamFrame maxLen
  decodeIn            := decodeStreamFrame maxLen
  rawInBytes          := List.length
  encodeOut           := encodeStreamFrame maxLen
  decodeOut           := decodeStreamFrame maxLen
  rawOutBytes         := List.length
  maxInBytes_pos      := by omega
  maxOutBytes_pos     := by omega
  in_total := by
    intro xs ⟨hlen, hb⟩
    unfold encodeStreamFrame
    have hall : xs.all (fun x => decide (x < 65536)) = true :=
      List.all_eq_true.mpr (fun x hx => decide_eq_true (hb x hx))
    simp [hlen, hall]
  out_total := by
    intro ys ⟨hlen, hb⟩
    unfold encodeStreamFrame
    have hall : ys.all (fun y => decide (y < 65536)) = true :=
      List.all_eq_true.mpr (fun y hy => decide_eq_true (hb y hy))
    simp [hlen, hall]
  in_roundtrip        := fun xs raw hv hEnc => streamFrame_roundtrip maxLen hCap xs raw hv hEnc
  in_rejects_oversize := fun raw hgt => by simp [decodeStreamFrame, hgt]
  decodeIn_valid      := fun _ _ hDec =>
    let hi := decodeStreamFrame_implies maxLen hDec
    ⟨hi.1, hi.2.1⟩
  out_roundtrip       := fun ys raw hv hEnc => streamFrame_roundtrip maxLen hCap ys raw hv hEnc
  out_rejects_oversize := fun raw hgt => by simp [decodeStreamFrame, hgt]
  decodeOut_valid     := fun _ _ hDec =>
    let hi := decodeStreamFrame_implies maxLen hDec
    ⟨hi.1, hi.2.1⟩

/-! ============================================================================
    Section 6: Assembled `ProgramEntryObsInterface` (Zero Registers, Zero PC, Zero RAM)
    ============================================================================ -/

/-- Complete non-register combinational stream transform interface directly over
    `WrelaCore.TargetInterface.ProgramEntryObsInterface` (Entry = designated output tap `Nat`). -/
def dataflowInterface (capLen : Nat) (hCap : capLen < 256) :
    ProgramEntryObsInterface
      DagEvalState StreamDag Nat (List Nat) (List Nat) DataflowCost DataflowBudget
      (TargetObsTrace DataflowCost) (List Nat) (List Nat) (List UInt8) (List UInt8) where
  targetId               := "combinational_dataflow_stream_v1"
  entryOf                := fun d => d.entryTap
  validEntry             := fun d tap => tap = d.stages.length ∧ 1 ≤ d.stages.length
  sem                    := dataflowSemantics
  progEnc                := dataflowProgramEncoding capLen hCap
  entry_consistent_sound := fun bs d h => (dataflowProgramEncoding capLen hCap).decode_entry_consistent bs d h
  framing                := dataflowFrameCodec capLen hCap
  obs                    := dataflowObservationModel
  res                    := dataflowResourceModel

/-- Concrete 32-element bounded combinational stream interface. -/
abbrev dataflowInterface32 := dataflowInterface 32 (by decide)

/-! ============================================================================
    Section 7: Concrete 3-Stage Combinational Stream Witness & Positive Proofs
    ============================================================================ -/

/-- Concrete 3-stage combinational stream pipeline:
    `affine(2, 1) -> filterGe(5) -> windowSum2`, tapped at output port `entryTap = 3`. -/
def affineFilterWindowDag : StreamDag where
  stages       := [.affine 2 1, .filterGe 5, .windowSum2]
  entryTap     := 3
  maxStreamLen := 32

/-- Pure behavioral specification for the order-preserving affine-filtered window sum. -/
def affineFilterWindowSpec : NeutralBehaviorSpec Unit (List Nat) (List Nat) Unit where
  init := fun _ => True
  inv  := fun _ => True
  dom  := fun _ xs => xs.length ≤ 32 ∧ ∀ x ∈ xs, x < 256
  step := fun _ xs _ out effs =>
    effs = [] ∧
    out = windowSum2Fn ((xs.map (fun x => 2 * x + 1)).filter (fun y => decide (5 ≤ y)))

/-- Exact linear DAG budget for `affineFilterWindowDag`: 3 stages, ≤ 3n elem ops, ≤ 3n wire tokens. -/
def affineFilterWindowBudget : DataflowBudget where
  maxStages    := 3
  elemPerToken := 3
  elemConst    := 0
  wirePerToken := 3
  wireConst    := 0

/-- Deployment ceiling permitting up to `3 + 6 * n` total combinational work units. -/
def affineFilterWindowDeploy : NeutralDeploySpec StreamDag DataflowBudget where
  checkerVersion  := 1
  expectedVersion := 1
  acceptsProg     := fun d => d.stages.length ≤ 4 ∧ d.maxStreamLen ≤ 32
  stepCeiling     := fun n => 3 + 6 * n
  budgetSteps     := fun b n => (b.eval n).total

private theorem affineFilterWindowDag_valid : affineFilterWindowDag.valid 32 := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, ?_⟩
  intro op hop
  simp only [affineFilterWindowDag, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact (by decide : 5 < 256)
  · trivial

/-- Positive proof: `affineFilterWindowDag` satisfies `TotalCorrectAtTarget` universally
    across ALL bounded streams `xs` (`xs.length ≤ 32`, `∀ x ∈ xs, x < 256`). -/
theorem affineFilterWindow_totalCorrect :
    TotalCorrectAtTarget dataflowInterface32 affineFilterWindowSpec
      (fun (_ : Unit) xs (_ : Unit) => xs)
      (fun out => some ((), out, []))
      (fun _ xs => xs.length)
      (encodeStreamDag affineFilterWindowDag)
      affineFilterWindowBudget := by
  have hDec : dataflowInterface32.progEnc.decode (encodeStreamDag affineFilterWindowDag) =
      some affineFilterWindowDag :=
    dataflowInterface32.progEnc.decode_encode affineFilterWindowDag affineFilterWindowDag_valid
  have hBv : dataflowInterface32.res.budgetValid affineFilterWindowBudget :=
    (by decide : 1 ≤ affineFilterWindowBudget.maxStages)
  refine ⟨affineFilterWindowDag, hDec, ⟨rfl, by decide⟩, hBv, ?_⟩
  intro _ xs _ _ _
  let s1 := xs.map (fun x => 2 * x + 1)
  let s2 := s1.filter (fun y => decide (5 ≤ y))
  let s3 := windowSum2Fn s2
  let cTotal : DataflowCost :=
    ((DataflowCost.zero.add (stageStepCost xs s1)).add (stageStepCost s1 s2)).add
      (stageStepCost s2 s3)
  have hExec : dataflowInterface32.sem.exec affineFilterWindowDag xs (.haltOk s3 cTotal) :=
    ⟨3, rfl⟩
  have hs1Len : s1.length = xs.length := List.length_map ..
  have hs2Len : s2.length ≤ xs.length := by
    calc s2.length ≤ s1.length := List.length_filter_le ..
      _ = xs.length := hs1Len
  have hs3Len : s3.length ≤ xs.length :=
    Nat.le_trans (windowSum2Fn_length_le s2) hs2Len
  have hCost : dataflowInterface32.res.withinBudget affineFilterWindowBudget xs.length cTotal := by
    refine ⟨by decide, ?_⟩
    simp only [cTotal, DataflowCost.le, DataflowCost.add, DataflowCost.zero,
               stageStepCost, DataflowBudget.eval, affineFilterWindowBudget]
    refine ⟨by omega, by omega, by omega⟩
  exact ⟨s3, cTotal, (), s3, [], hExec, hCost, rfl, trivial, ⟨rfl, rfl⟩⟩

/-- Positive proof: `affineFilterWindowDag` satisfies `WithinBudgetAtTarget` on `0..=32`. -/
theorem affineFilterWindow_withinBudget :
    WithinBudgetAtTarget dataflowInterface32 affineFilterWindowDeploy
      (encodeStreamDag affineFilterWindowDag) affineFilterWindowBudget 0 32 := by
  have hBv : dataflowInterface32.res.budgetValid affineFilterWindowBudget :=
    (by decide : 1 ≤ affineFilterWindowBudget.maxStages)
  refine ⟨affineFilterWindowDag,
    dataflowInterface32.progEnc.decode_encode affineFilterWindowDag affineFilterWindowDag_valid,
    ⟨rfl, by decide⟩, rfl, hBv, ⟨by decide, by decide⟩, ?_⟩
  intro n _ _
  simp [affineFilterWindowDeploy, affineFilterWindowBudget, DataflowBudget.eval, DataflowCost.total]
  omega

/-- Positive proof: `affineFilterWindowSpec` is non-vacuous (`[1, 2, 3, 4] ↦ [12, 16]`). -/
theorem affineFilterWindow_nonVacuous :
    NonVacuousAtTarget dataflowInterface32 affineFilterWindowSpec := by
  refine ⟨⟨(), trivial, trivial⟩,
          (), [1, 2, 3, 4], (), [12, 16], [], trivial, trivial, ?_, trivial, rfl, rfl⟩
  refine ⟨by decide, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

/-! ============================================================================
    Section 8: Concrete Negative Counterexamples (AU-T1 Mandatory Rejections)
    ============================================================================ -/

/-- Counterexample (a): valid combinational DAG computing the exact same multiset of
    window sums as `affineFilterWindowDag` EXCEPT in reversed output order. -/
def reorderedOutputDag : StreamDag where
  stages       := [.affine 2 1, .filterGe 5, .windowSum2, .reverseOut]
  entryTap     := 4
  maxStreamLen := 32

/-- Negative theorem (a): `reorderedOutputDag` (which reverses `[12, 18]` to `[18, 12]`
    on admissible stream `[2, 3, 5]`) is REJECTED by `TotalCorrectAtTarget` for EVERY budget. -/
theorem neg_reordered_output_fails_totalCorrect :
    ∀ (budget : DataflowBudget),
      ¬ TotalCorrectAtTarget dataflowInterface32 affineFilterWindowSpec
          (fun (_ : Unit) xs (_ : Unit) => xs)
          (fun out => some ((), out, []))
          (fun _ xs => xs.length)
          (encodeStreamDag reorderedOutputDag)
          budget := by
  intro budget
  have hVal : reorderedOutputDag.valid 32 := by
    refine ⟨by decide, by decide, by decide, by decide, rfl, ?_⟩
    intro op hop
    simp only [reorderedOutputDag, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact (by decide : 5 < 256)
    · trivial
    · trivial
  have hDec : dataflowInterface32.progEnc.decode (encodeStreamDag reorderedOutputDag) =
      some reorderedOutputDag :=
    dataflowInterface32.progEnc.decode_encode reorderedOutputDag hVal
  have hDom : affineFilterWindowSpec.dom () [2, 3, 5] := by
    refine ⟨by decide, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  let badCost : DataflowCost := { stageEvals := 4, elemOps := 11, wireTokens := 10 }
  have hExec : dataflowInterface32.sem.exec reorderedOutputDag [2, 3, 5]
      (.haltOk [18, 12] badCost) :=
    ⟨4, rfl⟩
  exact totalCorrectAtTarget_rejects_output_mismatch
    dataflowInterface32 affineFilterWindowSpec
    (fun _ xs (_ : Unit) => xs) (fun out => some ((), out, [])) (fun _ xs => xs.length)
    (encodeStreamDag reorderedOutputDag) reorderedOutputDag budget () [2, 3, 5] ()
    [18, 12] badCost hDec trivial hDom hExec
    (fun _ _ _ hFrom hStep => by
      injection hFrom with hEq
      rcases Prod.mk.inj hEq with ⟨_, hRest⟩
      rcases Prod.mk.inj hRest with ⟨rfl, _⟩
      have hOrd : ([18, 12] : List Nat) = [12, 18] := hStep.2
      cases hOrd)

/-- Counterexample (b1): broken loader that ignores trailing bytes after a valid DAG image. -/
def badTrailingLoader (bs : List UInt8) : Option StreamDag :=
  match bs with
  | 0x57 :: 0x44 :: 0x46 :: 0x31 :: cntB :: tapB :: maxB :: rest =>
    if 1 ≤ cntB.toNat ∧ cntB.toNat ≤ 16 ∧ 1 ≤ maxB.toNat ∧
       maxB.toNat ≤ 32 ∧ tapB.toNat = cntB.toNat then
      match decodeStreamOps cntB.toNat rest with
      | some (ops, _ignoredTrailing) =>
        some { stages := ops, entryTap := tapB.toNat, maxStreamLen := maxB.toNat }
      | none => none
    else none
  | _ => none

/-- Counterexample (b2): mismatched-entry DAG (`entryTap = 1 ≠ stages.length = 3`) and
    broken loader that fails to enforce `entryTap = stages.length`. -/
def mismatchedEntryDag : StreamDag :=
  { affineFilterWindowDag with entryTap := 1 }

def badEntryLoader (bs : List UInt8) : Option StreamDag :=
  match bs with
  | 0x57 :: 0x44 :: 0x46 :: 0x31 :: cntB :: tapB :: maxB :: rest =>
    if 1 ≤ cntB.toNat ∧ cntB.toNat ≤ 16 ∧ 1 ≤ maxB.toNat ∧ maxB.toNat ≤ 32 then
      match decodeStreamOps cntB.toNat rest with
      | some (ops, []) =>
        some { stages := ops, entryTap := tapB.toNat, maxStreamLen := maxB.toNat }
      | _ => none
    else none
  | _ => none

/-- Negative theorem (b): inconsistent loader/decoder views break `ProgramEncoding`:
    1. `badTrailingLoader` fails `ProgramEncoding.rejects_trailing`, while the real
       `dataflowInterface32.progEnc` rejects `encodeStreamDag affineFilterWindowDag ++ [0xFF]`.
    2. `badEntryLoader` fails `ProgramEncoding.decode_entry_consistent` on `mismatchedEntryDag`,
       while the real `dataflowInterface32.progEnc` rejects `encodeStreamDag mismatchedEntryDag`. -/
theorem neg_inconsistent_loader_breaks_programEncoding :
    (¬ (∀ xs prog hd tl, badTrailingLoader xs = some prog →
          badTrailingLoader (xs ++ (hd :: tl)) = none)) ∧
    dataflowInterface32.progEnc.decode (encodeStreamDag affineFilterWindowDag ++ [0xFF]) = none ∧
    (¬ (∀ xs prog, badEntryLoader xs = some prog →
          dataflowInterface32.progEnc.entryConsistent prog)) ∧
    dataflowInterface32.progEnc.decode (encodeStreamDag mismatchedEntryDag) = none := by
  have hBad1 : badTrailingLoader (encodeStreamDag affineFilterWindowDag) =
      some affineFilterWindowDag := rfl
  have hBad2 : badTrailingLoader (encodeStreamDag affineFilterWindowDag ++ [0xFF]) =
      some affineFilterWindowDag := rfl
  have hGoodDec : dataflowInterface32.progEnc.decode (encodeStreamDag affineFilterWindowDag) =
      some affineFilterWindowDag := rfl
  have hRealRejectTrail :
      dataflowInterface32.progEnc.decode (encodeStreamDag affineFilterWindowDag ++ [0xFF]) = none :=
    dataflowInterface32.progEnc.rejects_trailing
      (encodeStreamDag affineFilterWindowDag) affineFilterWindowDag 0xFF [] hGoodDec
  have hBadEntryDec : badEntryLoader (encodeStreamDag mismatchedEntryDag) =
      some mismatchedEntryDag := rfl
  have hBadEntryPred : ¬ dataflowInterface32.progEnc.entryConsistent mismatchedEntryDag := by
    intro hc
    have h1 : (1 : Nat) = 3 := hc.1
    cases h1
  have hRealRejectEntry :
      dataflowInterface32.progEnc.decode (encodeStreamDag mismatchedEntryDag) = none := rfl
  exact ⟨programEncoding_rejects_trailing_loader badTrailingLoader
           (encodeStreamDag affineFilterWindowDag) affineFilterWindowDag affineFilterWindowDag
           0xFF [] hBad1 hBad2,
         hRealRejectTrail,
         programEncoding_rejects_entry_mismatch_loader badEntryLoader
           dataflowInterface32.progEnc.entryConsistent
           (encodeStreamDag mismatchedEntryDag) mismatchedEntryDag
           hBadEntryDec hBadEntryPred,
         hRealRejectEntry⟩

end WrelaTargets.Isa.DataflowWitness
