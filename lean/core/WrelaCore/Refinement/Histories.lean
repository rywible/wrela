/-
  WrelaCore.Refinement.Histories: Target-neutral concurrent histories, legal
  projection preservation, progress under explicit fairness, and disjoint-owner
  locality (AU-R2, Tier 0A).

  Provides:
  1. Typed concurrent history model (`CallId`, `ClientId`, `OwnerId`,
     `HistoryEvent` with `invoke`/`respond`/`crashCut`/`recover`, `PendingCall`,
     `pendingCalls`, `committedPendingIds`).
  2. Real-time precedence (`precedes`), durable crash-commit precedence
     (`crashPrecedes`), unified causal order (`happensBefore`), and
     `WellFormedHistory` (unique call IDs, no orphan responses, exact
     `(callId, client, owner)` correlation, and crash-cut pending obligation
     preservation).
  3. Observation-map history projection (`mapHistory`, `projectHistory`,
     `filterOwner`) and `LegalHistoryStep` preservation under
     `RefinementJudgment` + `ObsMap`.
  4. Explicit separation of safety and liveness: `FairnessAssumption` is never
     hidden inside safety; `progress_under_fairness` derives `EventualResponse`
     from `RefinementJudgment` (`WFStutter`/`stutter_discipline`) + totality +
     explicit scheduler/environment fairness, while
     `safety_does_not_imply_liveness` proves safety alone cannot guarantee
     progress.
  5. Constructive Herlihy-Wing disjoint-owner locality (`mergeSeq`,
     `disjoint_owner_locality`) and disjoint-owner state/effect product
     preservation (`DisjointOwnerProduct`, `DisjointEffectChannels`,
     `disjoint_product_preserves_linearizable`).

  Architectural invariants:
  - Target-neutral Tier 0A module: imports ONLY `WrelaCore.Refinement.Basic`
    and `WrelaCore.Refinement.Composition` (zero transitive imports of
    `WrelaCore.Isa.Rv64`, `WrelaTargets`, or `WrelaCI`).
  - Soundness discipline: strictly `{propext, Quot.sound, Classical.choice}`;
    zero `sorry`, custom axioms, `native_decide`, `bv_decide`, `unsafe`,
    `partial`, `implemented_by`, or floats.
-/
import WrelaCore.Refinement.Basic
import WrelaCore.Refinement.Composition

namespace WrelaCore.Refinement

open WrelaCore.Core.RelationalContract

/-! ============================================================================
    1. Typed Concurrent Histories, Pending Calls & Crash Cuts
    ============================================================================ -/

/-- Unique logical identifier for an individual client invocation/response pair. -/
abbrev CallId := Nat

/-- Logical client identifier issuing concurrent calls. -/
abbrev ClientId := Nat

/-- Logical state/partition owner identifier (e.g., key or shard owner). -/
abbrev OwnerId := Nat

/-- Concurrent history event recording invocations, correlated responses,
    durable crash cuts carrying committed pending obligations, and recoveries. -/
inductive HistoryEvent (Op Res : Type) where
  | invoke   (callId : CallId) (client : ClientId) (owner : OwnerId) (op : Op)
  | respond  (callId : CallId) (client : ClientId) (owner : OwnerId) (res : Res)
  | crashCut (epoch : Nat) (owner : OwnerId) (committedPending : List CallId)
  | recover  (epoch : Nat) (owner : OwnerId) (restoredPending : List CallId)
  deriving DecidableEq, BEq, Repr

/-- Chronological (oldest-first) concurrent execution history. -/
abbrev History (Op Res : Type) := List (HistoryEvent Op Res)

/-- Record of an in-flight (invoked, not yet responded) call. -/
structure PendingCall (Op : Type) where
  callId : CallId
  client : ClientId
  owner  : OwnerId
  op     : Op
  deriving DecidableEq, BEq, Repr

/-- Owner associated with a history event. -/
def HistoryEvent.ownerOf {Op Res : Type} : HistoryEvent Op Res → OwnerId
  | .invoke _ _ ow _  => ow
  | .respond _ _ ow _ => ow
  | .crashCut _ ow _  => ow
  | .recover _ ow _   => ow

/-- Track all currently pending (invoked and not yet responded) calls across a history.
    Crash cuts and recoveries never erase pending calls. -/
def pendingCalls {Op Res : Type} (h : History Op Res) : List (PendingCall Op) :=
  h.foldl
    (fun ps ev =>
      match ev with
      | .invoke cid cl ow op => ps ++ [⟨cid, cl, ow, op⟩]
      | .respond cid _ _ _   => ps.filter (fun p => p.callId != cid)
      | .crashCut _ _ _      => ps
      | .recover _ _ _       => ps)
    []

/-- Collect all `CallId`s recorded as committed pending obligations at any `crashCut` in `h`. -/
def committedPendingIds {Op Res : Type} : History Op Res → List CallId
  | []                         => []
  | .crashCut _ _ comm :: rest => comm ++ committedPendingIds rest
  | _ :: rest                  => committedPendingIds rest

/-! ============================================================================
    2. Real-Time Precedence, Crash-Commit Precedence & Well-Formed Histories
    ============================================================================ -/

/-- Strict real-time precedence (`precedes h c1 c2`):
    call `c1` responds strictly before call `c2` is invoked in `h`. -/
def precedes {Op Res : Type} (h : History Op Res) (c1 c2 : CallId) : Prop :=
  ∃ (i j : Nat) (cl1 : ClientId) (ow1 : OwnerId) (res1 : Res)
    (cl2 : ClientId) (ow2 : OwnerId) (op2 : Op),
    i < j ∧
    h[i]? = some (HistoryEvent.respond c1 cl1 ow1 res1) ∧
    h[j]? = some (HistoryEvent.invoke c2 cl2 ow2 op2)

/-- Durable crash-commit precedence (`crashPrecedes h c1 c2`):
    call `c1` is recorded as a committed pending obligation at a `crashCut`
    strictly before call `c2` is invoked in `h`. -/
def crashPrecedes {Op Res : Type} (h : History Op Res) (c1 c2 : CallId) : Prop :=
  ∃ (k j ep : Nat) (ow1 : OwnerId) (comm : List CallId)
    (cl2 : ClientId) (ow2 : OwnerId) (op2 : Op),
    k < j ∧
    h[k]? = some (HistoryEvent.crashCut ep ow1 comm) ∧
    c1 ∈ comm ∧
    h[j]? = some (HistoryEvent.invoke c2 cl2 ow2 op2)

/-- Unified causal precedence: either `c1` completed (`precedes`) or durably committed
    at a crash cut (`crashPrecedes`) strictly before `c2` was invoked. -/
def happensBefore {Op Res : Type} (h : History Op Res) (c1 c2 : CallId) : Prop :=
  precedes h c1 c2 ∨ crashPrecedes h c1 c2

/-- Well-formed concurrent history enforcing:
    1. Unique invocation index per `CallId`.
    2. Unique response index per `CallId`.
    3. No orphan responses: every response correlates by `(callId, client, owner)`
       with a strictly earlier invocation.
    4. Crash-cut validity: every `CallId` in `crashCut.committedPending` is an
       active pending call of that owner at the cut (invoked earlier, not yet responded).
    5. Crash-cut obligation preservation: every `recover` following a `crashCut` for
       the same `(epoch, owner)` preserves every committed pending `CallId`.
    6. No orphan recovery without a prior matching `crashCut`. -/
structure WellFormedHistory {Op Res : Type} (h : History Op Res) : Prop where
  unique_invoke :
    ∀ (i j : Nat) (c : CallId) (cl1 cl2 : ClientId) (ow1 ow2 : OwnerId) (op1 op2 : Op),
      h[i]? = some (HistoryEvent.invoke c cl1 ow1 op1) →
      h[j]? = some (HistoryEvent.invoke c cl2 ow2 op2) →
      i = j
  unique_respond :
    ∀ (i j : Nat) (c : CallId) (cl1 cl2 : ClientId) (ow1 ow2 : OwnerId) (r1 r2 : Res),
      h[i]? = some (HistoryEvent.respond c cl1 ow1 r1) →
      h[j]? = some (HistoryEvent.respond c cl2 ow2 r2) →
      i = j
  matched_respond :
    ∀ (j : Nat) (c : CallId) (cl : ClientId) (ow : OwnerId) (res : Res),
      h[j]? = some (HistoryEvent.respond c cl ow res) →
      ∃ (i : Nat) (op : Op), i < j ∧ h[i]? = some (HistoryEvent.invoke c cl ow op)
  crashCut_pending_valid :
    ∀ (k ep : Nat) (ow : OwnerId) (comm : List CallId) (c : CallId),
      h[k]? = some (HistoryEvent.crashCut ep ow comm) →
      c ∈ comm →
      ∃ (i : Nat) (cl : ClientId) (op : Op),
        i < k ∧ h[i]? = some (HistoryEvent.invoke c cl ow op) ∧
        ∀ (j : Nat) (cl' : ClientId) (ow' : OwnerId) (res : Res),
          j < k → h[j]? ≠ some (HistoryEvent.respond c cl' ow' res)
  crashCut_recover_preserves :
    ∀ (k m ep : Nat) (ow : OwnerId) (comm restored : List CallId),
      k < m →
      h[k]? = some (HistoryEvent.crashCut ep ow comm) →
      h[m]? = some (HistoryEvent.recover ep ow restored) →
      ∀ c ∈ comm, c ∈ restored
  recover_has_crashCut :
    ∀ (m ep : Nat) (ow : OwnerId) (restored : List CallId),
      h[m]? = some (HistoryEvent.recover ep ow restored) →
      ∃ (k : Nat) (comm : List CallId), k < m ∧ h[k]? = some (HistoryEvent.crashCut ep ow comm)

private theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length := by
  rcases Nat.lt_or_ge i xs.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h
    cases h

/-- Empty history is well-formed. -/
theorem wellFormed_nil {Op Res : Type} : WellFormedHistory ([] : History Op Res) where
  unique_invoke              := fun _ _ _ _ _ _ _ _ _ h _ => by simp at h
  unique_respond             := fun _ _ _ _ _ _ _ _ _ h _ => by simp at h
  matched_respond            := fun _ _ _ _ _ h => by simp at h
  crashCut_pending_valid     := fun _ _ _ _ _ h => by simp at h
  crashCut_recover_preserves := fun _ _ _ _ _ _ _ h => by simp at h
  recover_has_crashCut       := fun _ _ _ _ h => by simp at h

/-- Causal order `happensBefore` is strictly irreflexive on every well-formed history. -/
theorem happensBefore_irrefl {Op Res : Type} {h : History Op Res}
    (hw : WellFormedHistory h) {c : CallId} : ¬ happensBefore h c c := by
  intro hhb
  rcases hhb with
    ⟨i, j, cl1, ow1, res1, cl2, ow2, op2, hlt, hresp, hinv⟩ |
    ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hlt, hcut, hmem, hinv⟩
  · obtain ⟨i0, op0, hi0lt, hinv0⟩ := hw.matched_respond i c cl1 ow1 res1 hresp
    have heq := hw.unique_invoke i0 j c cl1 cl2 ow1 ow2 op0 op2 hinv0 hinv
    omega
  · obtain ⟨i0, cl0, op0, hi0lt, hinv0, _⟩ := hw.crashCut_pending_valid k ep ow1 comm c hcut hmem
    have heq := hw.unique_invoke i0 j c cl0 cl2 ow1 ow2 op0 op2 hinv0 hinv
    omega

/-- Real-time precedence `precedes` is strictly irreflexive on every well-formed history. -/
theorem precedes_irrefl {Op Res : Type} {h : History Op Res}
    (hw : WellFormedHistory h) {c : CallId} : ¬ precedes h c c :=
  fun hp => happensBefore_irrefl hw (Or.inl hp)

/-- Real-time precedence `precedes` is strictly transitive on every well-formed history. -/
theorem precedes_trans {Op Res : Type} {h : History Op Res}
    (hw : WellFormedHistory h) {c1 c2 c3 : CallId}
    (h12 : precedes h c1 c2) (h23 : precedes h c2 c3) : precedes h c1 c3 := by
  obtain ⟨i1, j2, cl1, ow1, r1, cl2, ow2, op2, hlt1, hr1, hi2⟩ := h12
  obtain ⟨i2, j3, cl2', ow2', r2, cl3, ow3, op3, hlt2, hr2, hi3⟩ := h23
  obtain ⟨j2', op2', hltmid, hi2'⟩ := hw.matched_respond i2 c2 cl2' ow2' r2 hr2
  have heq := hw.unique_invoke j2 j2' c2 cl2 cl2' ow2 ow2' op2 op2' hi2 hi2'
  exact ⟨i1, j3, cl1, ow1, r1, cl3, ow3, op3, by omega, hr1, hi3⟩

/-- Real-time precedence `precedes` is asymmetric on every well-formed history. -/
theorem precedes_asymm {Op Res : Type} {h : History Op Res}
    (hw : WellFormedHistory h) {c1 c2 : CallId}
    (h12 : precedes h c1 c2) : ¬ precedes h c2 c1 :=
  fun h21 => precedes_irrefl hw (precedes_trans hw h12 h21)

/-- Appending events on the right preserves `precedes`. -/
theorem precedes_append_left {Op Res : Type} {h ext : History Op Res} {c1 c2 : CallId}
    (hp : precedes h c1 c2) : precedes (h ++ ext) c1 c2 := by
  obtain ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hlt, hr, hi⟩ := hp
  refine ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hlt, ?_, ?_⟩
  · rw [List.getElem?_append_left (lt_length_of_getElem?_some hr)]; exact hr
  · rw [List.getElem?_append_left (lt_length_of_getElem?_some hi)]; exact hi

/-- Appending events on the right preserves `happensBefore`. -/
theorem happensBefore_append_left {Op Res : Type} {h ext : History Op Res} {c1 c2 : CallId}
    (hhb : happensBefore h c1 c2) : happensBefore (h ++ ext) c1 c2 := by
  rcases hhb with hp | ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hlt, hcut, hmem, hi⟩
  · exact Or.inl (precedes_append_left hp)
  · refine Or.inr ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hlt, ?_, hmem, ?_⟩
    · rw [List.getElem?_append_left (lt_length_of_getElem?_some hcut)]; exact hcut
    · rw [List.getElem?_append_left (lt_length_of_getElem?_some hi)]; exact hi

/-- Direct refutation of dropped committed pending obligations at recovery. -/
theorem refute_dropped_crashCut_obligation {Op Res : Type} {h : History Op Res}
    {k m ep : Nat} {ow : OwnerId} {comm restored : List CallId} {c : CallId}
    (hlt : k < m)
    (hcut : h[k]? = some (HistoryEvent.crashCut ep ow comm))
    (hrec : h[m]? = some (HistoryEvent.recover ep ow restored))
    (hmem : c ∈ comm) (hdrop : c ∉ restored) :
    ¬ WellFormedHistory h :=
  fun hw => hdrop (hw.crashCut_recover_preserves k m ep ow comm restored hlt hcut hrec c hmem)

/-! ============================================================================
    3. History Projection (`mapHistory`, `projectHistory`, `filterOwner`)
    ============================================================================ -/

/-- Map invocation and response payloads while preserving call IDs, clients,
    owners, crash cuts, and recovery records verbatim. -/
def mapHistory {Op1 Res1 Op2 Res2 : Type}
    (fOp : Op1 → Op2) (fRes : Res1 → Res2) (h : History Op1 Res1) : History Op2 Res2 :=
  h.map fun
    | .invoke c cl ow op    => .invoke c cl ow (fOp op)
    | .respond c cl ow res  => .respond c cl ow (fRes res)
    | .crashCut ep ow comm  => .crashCut ep ow comm
    | .recover ep ow rest   => .recover ep ow rest

/-- Project a concrete `RefinementJudgment` history across an `ObsMap π`. -/
def projectHistory {I OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) (h : History I (Outcome OC EC)) :
    History I (Outcome OA EA) :=
  mapHistory id π.mapOutcome h

/-- Project a multi-owner history onto a single owner `ow`. -/
def filterOwner {Op Res : Type} (ow : OwnerId) (h : History Op Res) : History Op Res :=
  h.filter (fun ev => ev.ownerOf == ow)

private theorem getElem?_mapHistory {Op1 Res1 Op2 Res2 : Type}
    (fOp : Op1 → Op2) (fRes : Res1 → Res2) (h : History Op1 Res1) (i : Nat) :
    (mapHistory fOp fRes h)[i]? =
      h[i]?.map (fun
        | .invoke c cl ow op   => .invoke c cl ow (fOp op)
        | .respond c cl ow res => .respond c cl ow (fRes res)
        | .crashCut ep ow comm => .crashCut ep ow comm
        | .recover ep ow rest  => .recover ep ow rest) := by
  simp [mapHistory]

/-- `mapHistory` preserves `WellFormedHistory` unconditionally. -/
theorem wellFormed_mapHistory {Op1 Res1 Op2 Res2 : Type}
    (fOp : Op1 → Op2) (fRes : Res1 → Res2) {h : History Op1 Res1}
    (hw : WellFormedHistory h) : WellFormedHistory (mapHistory fOp fRes h) where
  unique_invoke := by
    intro i j c cl1 cl2 ow1 ow2 op1 op2 h1 h2
    rw [getElem?_mapHistory] at h1 h2
    cases he1 : h[i]? with
    | none => simp [he1] at h1
    | some e1 =>
      cases he2 : h[j]? with
      | none => simp [he2] at h2
      | some e2 =>
        cases e1 <;> cases e2 <;> simp [he1, he2] at h1 h2
        rcases h1 with ⟨rfl, rfl, rfl, _⟩
        rcases h2 with ⟨rfl, rfl, rfl, _⟩
        exact hw.unique_invoke i j _ _ _ _ _ _ _ he1 he2
  unique_respond := by
    intro i j c cl1 cl2 ow1 ow2 r1 r2 h1 h2
    rw [getElem?_mapHistory] at h1 h2
    cases he1 : h[i]? with
    | none => simp [he1] at h1
    | some e1 =>
      cases he2 : h[j]? with
      | none => simp [he2] at h2
      | some e2 =>
        cases e1 <;> cases e2 <;> simp [he1, he2] at h1 h2
        rcases h1 with ⟨rfl, rfl, rfl, _⟩
        rcases h2 with ⟨rfl, rfl, rfl, _⟩
        exact hw.unique_respond i j _ _ _ _ _ _ _ he1 he2
  matched_respond := by
    intro j c cl ow res hj
    rw [getElem?_mapHistory] at hj
    cases he : h[j]? with
    | none => simp [he] at hj
    | some e =>
      cases e <;> simp [he] at hj
      rcases hj with ⟨rfl, rfl, rfl, _⟩
      obtain ⟨i, op0, hlt, hi⟩ := hw.matched_respond j _ _ _ _ he
      exact ⟨i, fOp op0, hlt, by rw [getElem?_mapHistory, hi]; rfl⟩
  crashCut_pending_valid := by
    intro k ep ow comm c hk hmem
    rw [getElem?_mapHistory] at hk
    cases he : h[k]? with
    | none => simp [he] at hk
    | some e =>
      cases e <;> simp [he] at hk
      rcases hk with ⟨rfl, rfl, rfl⟩
      obtain ⟨i, cl, op0, hlt, hi, hnoresp⟩ := hw.crashCut_pending_valid k _ _ _ c he hmem
      refine ⟨i, cl, fOp op0, hlt, by rw [getElem?_mapHistory, hi]; rfl, ?_⟩
      intro j cl' ow' res hjlt hj
      rw [getElem?_mapHistory] at hj
      cases hej : h[j]? with
      | none => simp [hej] at hj
      | some ej =>
        cases ej <;> simp [hej] at hj
        rcases hj with ⟨rfl, _, _, _⟩
        exact hnoresp j _ _ _ hjlt hej
  crashCut_recover_preserves := by
    intro k m ep ow comm restored hlt hk hm c hmem
    rw [getElem?_mapHistory] at hk hm
    cases hek : h[k]? with
    | none => simp [hek] at hk
    | some ek =>
      cases hem : h[m]? with
      | none => simp [hem] at hm
      | some em =>
        cases ek <;> cases em <;> simp [hek, hem] at hk hm
        rcases hk with ⟨rfl, rfl, rfl⟩
        rcases hm with ⟨rfl, rfl, rfl⟩
        exact hw.crashCut_recover_preserves k m _ _ _ _ hlt hek hem c hmem
  recover_has_crashCut := by
    intro m ep ow restored hm
    rw [getElem?_mapHistory] at hm
    cases hem : h[m]? with
    | none => simp [hem] at hm
    | some em =>
      cases em <;> simp [hem] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      obtain ⟨k, comm, hlt, hk⟩ := hw.recover_has_crashCut m _ _ _ hem
      exact ⟨k, comm, hlt, by rw [getElem?_mapHistory, hk]; rfl⟩

/-- `projectHistory π` preserves `WellFormedHistory`. -/
theorem wellFormed_projectHistory {I OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) {h : History I (Outcome OC EC)}
    (hw : WellFormedHistory h) : WellFormedHistory (projectHistory π h) :=
  wellFormed_mapHistory id π.mapOutcome hw

/-- `mapHistory` preserves and reflects `precedes` exactly. -/
theorem precedes_mapHistory_iff {Op1 Res1 Op2 Res2 : Type}
    (fOp : Op1 → Op2) (fRes : Res1 → Res2) (h : History Op1 Res1) (c1 c2 : CallId) :
    precedes (mapHistory fOp fRes h) c1 c2 ↔ precedes h c1 c2 := by
  constructor
  · rintro ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hlt, h1, h2⟩
    rw [getElem?_mapHistory] at h1 h2
    cases he1 : h[i]? with
    | none => simp [he1] at h1
    | some e1 =>
      cases he2 : h[j]? with
      | none => simp [he2] at h2
      | some e2 =>
        cases e1 <;> cases e2 <;> simp [he1, he2] at h1 h2
        rcases h1 with ⟨rfl, rfl, rfl, _⟩
        rcases h2 with ⟨rfl, rfl, rfl, _⟩
        exact ⟨i, j, _, _, _, _, _, _, hlt, he1, he2⟩
  · rintro ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hlt, h1, h2⟩
    exact ⟨i, j, cl1, ow1, fRes r1, cl2, ow2, fOp op2, hlt,
      by rw [getElem?_mapHistory, h1]; rfl,
      by rw [getElem?_mapHistory, h2]; rfl⟩

/-- `projectHistory π` preserves and reflects `precedes` exactly. -/
theorem precedes_projectHistory_iff {I OC EC EffC OA EA EffA : Type}
    (π : ObsMap OC EC EffC OA EA EffA) (h : History I (Outcome OC EC)) (c1 c2 : CallId) :
    precedes (projectHistory π h) c1 c2 ↔ precedes h c1 c2 :=
  precedes_mapHistory_iff id π.mapOutcome h c1 c2

/-- Identity law for `projectHistory`. -/
theorem projectHistory_id {I O E Eff : Type} (h : History I (Outcome O E)) :
    projectHistory (ObsMap.id O E Eff) h = h := by
  induction h with
  | nil => rfl
  | cons ev rest ih =>
    cases ev <;> simp [projectHistory, mapHistory, ObsMap.id_mapOutcome] at ih ⊢ <;> exact ih

/-- Arrow-order composition law for `projectHistory` matching `ObsMap.comp`. -/
theorem projectHistory_comp {I OC EC EffC OM EM EffM OA EA EffA : Type}
    (π1 : ObsMap OC EC EffC OM EM EffM)
    (π2 : ObsMap OM EM EffM OA EA EffA)
    (h : History I (Outcome OC EC)) :
    projectHistory (π1.comp π2) h = projectHistory π2 (projectHistory π1 h) := by
  induction h with
  | nil => rfl
  | cons ev rest ih =>
    cases ev <;> simp [projectHistory, mapHistory, ObsMap.comp_mapOutcome] at ih ⊢ <;> exact ih

/-- `committedPendingIds` is invariant under `mapHistory` and `projectHistory`. -/
theorem committedPendingIds_mapHistory {Op1 Res1 Op2 Res2 : Type}
    (fOp : Op1 → Op2) (fRes : Res1 → Res2) (h : History Op1 Res1) :
    committedPendingIds (mapHistory fOp fRes h) = committedPendingIds h := by
  induction h with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | invoke _ _ _ _ => exact ih
    | respond _ _ _ _ => exact ih
    | crashCut ep ow comm =>
      change comm ++ committedPendingIds (mapHistory fOp fRes rest) = comm ++ committedPendingIds rest
      rw [ih]
    | recover _ _ _ => exact ih

private theorem filter_pullback {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {k' : Nat} {a : α},
      (xs.filter p)[k']? = some a →
      ∃ k : Nat, xs[k]? = some a ∧ p a = true ∧
        (∀ (i : Nat) (x : α), i < k → xs[i]? = some x → p x = true →
          ∃ i' : Nat, i' < k' ∧ (xs.filter p)[i']? = some x) ∧
        (∀ (j' : Nat) (y : α), j' < k' → (xs.filter p)[j']? = some y →
          ∃ j : Nat, j < k ∧ xs[j]? = some y ∧ p y = true)
  | [], _, _, h => by simp at h
  | x :: rest, k', a, hk' => by
    simp only [List.filter_cons] at hk'
    cases hpx : p x with
    | false =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hk'
      obtain ⟨k, hxk, hpa, hfwd, hbwd⟩ := filter_pullback p rest hk'
      refine ⟨k + 1, hxk, hpa, ?_, ?_⟩
      · intro i z hilt hxi hpz
        cases i with
        | zero =>
          simp at hxi; subst hxi
          rw [hpx] at hpz; cases hpz
        | succ i0 =>
          obtain ⟨i', hi'lt, hi'eq⟩ := hfwd i0 z (Nat.lt_of_succ_lt_succ hilt) hxi hpz
          exact ⟨i', hi'lt, by simp [hpx, hi'eq]⟩
      · intro j' y hj'lt hj'eq
        simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte] at hj'eq
        obtain ⟨j, hjlt, hxj, hpy⟩ := hbwd j' y hj'lt hj'eq
        exact ⟨j + 1, Nat.succ_lt_succ hjlt, hxj, hpy⟩
    | true =>
      simp only [hpx, ↓reduceIte] at hk'
      cases k' with
      | zero =>
        simp at hk'; subst hk'
        exact ⟨0, rfl, hpx, fun _ _ h _ _ => absurd h (Nat.not_lt_zero _),
          fun _ _ h _ => absurd h (Nat.not_lt_zero _)⟩
      | succ k0 =>
        obtain ⟨k, hxk, hpa, hfwd, hbwd⟩ := filter_pullback p rest hk'
        refine ⟨k + 1, hxk, hpa, ?_, ?_⟩
        · intro i z hilt hxi hpz
          cases i with
          | zero =>
            simp at hxi; subst hxi
            exact ⟨0, Nat.zero_lt_succ _, by simp [hpx]⟩
          | succ i0 =>
            obtain ⟨i', hi'lt, hi'eq⟩ := hfwd i0 z (Nat.lt_of_succ_lt_succ hilt) hxi hpz
            exact ⟨i' + 1, Nat.succ_lt_succ hi'lt, by simp [hpx, hi'eq]⟩
        · intro j' y hj'lt hj'eq
          simp only [List.filter_cons, hpx, ↓reduceIte] at hj'eq
          cases j' with
          | zero =>
            simp at hj'eq; subst hj'eq
            exact ⟨0, Nat.zero_lt_succ _, rfl, hpx⟩
          | succ j0 =>
            obtain ⟨j, hjlt, hxj, hpy⟩ := hbwd j0 y (Nat.lt_of_succ_lt_succ hj'lt) hj'eq
            exact ⟨j + 1, Nat.succ_lt_succ hjlt, hxj, hpy⟩

private theorem filter_unique_idx {α : Type} (p : α → Bool) (xs : List α)
    (q : α → Prop)
    (huniq : ∀ (i j : Nat) (a b : α), xs[i]? = some a → xs[j]? = some b → q a → q b → i = j) :
    ∀ (i' j' : Nat) (a b : α), (xs.filter p)[i']? = some a → (xs.filter p)[j']? = some b →
      q a → q b → i' = j' := by
  intro i' j' a b hi hj hqa hqb
  rcases Nat.lt_trichotomy i' j' with hlt | heq | hgt
  · obtain ⟨j, hxj, _, _, hbwd⟩ := filter_pullback p xs hj
    obtain ⟨i, hilt, hxi, _⟩ := hbwd i' a hlt hi
    have := huniq i j a b hxi hxj hqa hqb
    omega
  · exact heq
  · obtain ⟨i, hxi, _, _, hbwd⟩ := filter_pullback p xs hi
    obtain ⟨j, hjlt, hxj, _⟩ := hbwd j' b hgt hj
    have := huniq j i b a hxj hxi hqb hqa
    omega

/-- Projecting a well-formed multi-owner history to a single owner `ow` preserves
    `WellFormedHistory`. -/
theorem wellFormed_filterOwner {Op Res : Type} (ow : OwnerId) {h : History Op Res}
    (hw : WellFormedHistory h) : WellFormedHistory (filterOwner ow h) where
  unique_invoke := by
    intro i j c cl1 cl2 ow1 ow2 op1 op2 h1 h2
    exact filter_unique_idx (fun ev => ev.ownerOf == ow) h
      (fun ev => ∃ cl ow' op, ev = HistoryEvent.invoke c cl ow' op)
      (fun i0 j0 a b ha hb ⟨_, _, _, hqa⟩ ⟨_, _, _, hqb⟩ => by
        subst hqa; subst hqb; exact hw.unique_invoke i0 j0 c _ _ _ _ _ _ ha hb)
      i j _ _ h1 h2 ⟨cl1, ow1, op1, rfl⟩ ⟨cl2, ow2, op2, rfl⟩
  unique_respond := by
    intro i j c cl1 cl2 ow1 ow2 r1 r2 h1 h2
    exact filter_unique_idx (fun ev => ev.ownerOf == ow) h
      (fun ev => ∃ cl ow' r, ev = HistoryEvent.respond c cl ow' r)
      (fun i0 j0 a b ha hb ⟨_, _, _, hqa⟩ ⟨_, _, _, hqb⟩ => by
        subst hqa; subst hqb; exact hw.unique_respond i0 j0 c _ _ _ _ _ _ ha hb)
      i j _ _ h1 h2 ⟨cl1, ow1, r1, rfl⟩ ⟨cl2, ow2, r2, rfl⟩
  matched_respond := by
    intro j' c cl ow' res hj'
    obtain ⟨j, hjOrig, hpow, hfwd, _⟩ := filter_pullback (fun ev => ev.ownerOf == ow) h hj'
    obtain ⟨i, op, hlt, hiOrig⟩ := hw.matched_respond j c cl ow' res hjOrig
    have hpowInv : (HistoryEvent.invoke c cl ow' op : HistoryEvent Op Res).ownerOf == ow := by
      simpa [HistoryEvent.ownerOf] using hpow
    obtain ⟨i', hi'lt, hi'eq⟩ := hfwd i _ hlt hiOrig hpowInv
    exact ⟨i', op, hi'lt, hi'eq⟩
  crashCut_pending_valid := by
    intro k' ep ow' comm c hk' hmemC
    obtain ⟨k, hkOrig, hpow, hfwd, hbwd⟩ := filter_pullback (fun ev => ev.ownerOf == ow) h hk'
    obtain ⟨i, cl, op, hlt, hiOrig, hnoresp⟩ := hw.crashCut_pending_valid k ep ow' comm c hkOrig hmemC
    have hpowInv : (HistoryEvent.invoke c cl ow' op : HistoryEvent Op Res).ownerOf == ow := by
      simpa [HistoryEvent.ownerOf] using hpow
    obtain ⟨i', hi'lt, hi'eq⟩ := hfwd i _ hlt hiOrig hpowInv
    refine ⟨i', cl, op, hi'lt, hi'eq, ?_⟩
    intro j' cl' ow'' res hj'lt hj'eq
    obtain ⟨j, hjlt, hjOrig, _⟩ := hbwd j' _ hj'lt hj'eq
    exact hnoresp j cl' ow'' res hjlt hjOrig
  crashCut_recover_preserves := by
    intro k' m' ep ow' comm restored hlt' hk' hm' c hmemC
    obtain ⟨m, hmOrig, _, _, hbwd⟩ := filter_pullback (fun ev => ev.ownerOf == ow) h hm'
    obtain ⟨k, hlt, hkOrig, _⟩ := hbwd k' _ hlt' hk'
    exact hw.crashCut_recover_preserves k m ep ow' comm restored hlt hkOrig hmOrig c hmemC
  recover_has_crashCut := by
    intro m' ep ow' restored hm'
    obtain ⟨m, hmOrig, hpow, hfwd, _⟩ := filter_pullback (fun ev => ev.ownerOf == ow) h hm'
    obtain ⟨k, comm, hlt, hkOrig⟩ := hw.recover_has_crashCut m ep ow' restored hmOrig
    have hpowCut : (HistoryEvent.crashCut ep ow' comm : HistoryEvent Op Res).ownerOf == ow := by
      simpa [HistoryEvent.ownerOf] using hpow
    obtain ⟨k', hk'lt, hk'eq⟩ := hfwd k _ hlt hkOrig hpowCut
    exact ⟨k', comm, hk'lt, hk'eq⟩

/-- Causal precedence on owner `ow`'s calls is preserved by `filterOwner ow`. -/
theorem happensBefore_filterOwner {Op Res : Type} (ow : OwnerId) {h : History Op Res}
    (hw : WellFormedHistory h) {c1 c2 : CallId}
    (h1ow : ∃ (i : Nat) (cl : ClientId) (op : Op), h[i]? = some (HistoryEvent.invoke c1 cl ow op))
    (h2ow : ∃ (j : Nat) (cl : ClientId) (op : Op), h[j]? = some (HistoryEvent.invoke c2 cl ow op)) :
    happensBefore h c1 c2 → happensBefore (filterOwner ow h) c1 c2 := by
  intro hhb
  obtain ⟨i1, cl1_0, op1_0, hi1_0⟩ := h1ow
  obtain ⟨j2, cl2_0, op2_0, hj2_0⟩ := h2ow
  have hfilter_fwd : ∀ {a b : Nat} {ea eb : HistoryEvent Op Res},
      a < b → h[a]? = some ea → h[b]? = some eb →
      ea.ownerOf = ow → eb.ownerOf = ow →
      ∃ a' b' : Nat, a' < b' ∧
        (filterOwner ow h)[a']? = some ea ∧ (filterOwner ow h)[b']? = some eb := by
    intro a b ea eb hlt ha hb hoa hob
    have : ∀ (xs : History Op Res) (a b : Nat),
        a < b → xs[a]? = some ea → xs[b]? = some eb →
        ea.ownerOf = ow → eb.ownerOf = ow →
        ∃ a' b' : Nat, a' < b' ∧
          (filterOwner ow xs)[a']? = some ea ∧ (filterOwner ow xs)[b']? = some eb := by
      intro xs
      induction xs with
      | nil => intro _ _ _ ha'; simp at ha'
      | cons x rest ih =>
        intro a b hlt' ha' hb' hoa' hob'
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b0 =>
            simp at ha'; subst ha'
            have hbx : eb ∈ filterOwner ow rest :=
              List.mem_filter.mpr ⟨List.mem_of_getElem? hb', by simp [hob']⟩
            obtain ⟨b', hb'lt, hb'eq⟩ := List.mem_iff_getElem.mp hbx
            have hb'get : (filterOwner ow rest)[b']? = some eb := by
              rw [List.getElem?_eq_getElem hb'lt, hb'eq]
            refine ⟨0, b' + 1, Nat.zero_lt_succ _, ?_, ?_⟩
            · simp [filterOwner, hoa']
            · simpa [filterOwner, hoa'] using hb'get
        | succ a0 =>
          cases b with
          | zero => omega
          | succ b0 =>
            obtain ⟨a', b', hlt'', ha'', hb''⟩ :=
              ih a0 b0 (Nat.lt_of_succ_lt_succ hlt') ha' hb' hoa' hob'
            simp only [filterOwner, List.filter_cons]
            cases hx : (x.ownerOf == ow) with
            | false => exact ⟨a', b', hlt'', ha'', hb''⟩
            | true  => exact ⟨a' + 1, b' + 1, Nat.succ_lt_succ hlt'', ha'', hb''⟩
    exact this h a b hlt ha hb hoa hob
  rcases hhb with
    ⟨i, j, cl1, ow1, r1, cl2, ow2, op2, hlt, hr, hi⟩ |
    ⟨k, j, ep, ow1, comm, cl2, ow2, op2, hlt, hcut, hmem, hi⟩
  · obtain ⟨i0, op0, _, hi0⟩ := hw.matched_respond i c1 cl1 ow1 r1 hr
    have heq1 := hw.unique_invoke i0 i1 c1 cl1 cl1_0 ow1 ow op0 op1_0 hi0 hi1_0
    subst heq1
    have hinj1 := Option.some.inj (hi0.symm.trans hi1_0)
    have how1Eq : ow1 = ow := by injection hinj1
    have heq2 := hw.unique_invoke j j2 c2 cl2 cl2_0 ow2 ow op2 op2_0 hi hj2_0
    subst heq2
    have hinj2 := Option.some.inj (hi.symm.trans hj2_0)
    have how2Eq : ow2 = ow := by injection hinj2
    obtain ⟨i', j', hlt', hr', hi'⟩ := hfilter_fwd hlt hr hi how1Eq how2Eq
    exact Or.inl ⟨i', j', cl1, ow1, r1, cl2, ow2, op2, hlt', hr', hi'⟩
  · obtain ⟨i0, cl0, op0, _, hi0, _⟩ := hw.crashCut_pending_valid k ep ow1 comm c1 hcut hmem
    have heq1 := hw.unique_invoke i0 i1 c1 cl0 cl1_0 ow1 ow op0 op1_0 hi0 hi1_0
    subst heq1
    have hinj1 := Option.some.inj (hi0.symm.trans hi1_0)
    have how1Eq : ow1 = ow := by injection hinj1
    have heq2 := hw.unique_invoke j j2 c2 cl2 cl2_0 ow2 ow op2 op2_0 hi hj2_0
    subst heq2
    have hinj2 := Option.some.inj (hi.symm.trans hj2_0)
    have how2Eq : ow2 = ow := by injection hinj2
    obtain ⟨k', j', hlt', hcut', hi'⟩ := hfilter_fwd hlt hcut hi how1Eq how2Eq
    exact Or.inr ⟨k', j', ep, ow1, comm, cl2, ow2, op2, hlt', hcut', hmem, hi'⟩

/-! ============================================================================
    4. Sequential Witnesses, Completion & Constructive Herlihy-Wing Locality
    ============================================================================ -/

/-- A completed atomic call record in a sequential witness history. -/
structure SeqCall (Op Res : Type) where
  callId : CallId
  client : ClientId
  owner  : OwnerId
  op     : Op
  res    : Res
  deriving DecidableEq, BEq, Repr

/-- Sequential linearization witness: an ordered sequence of atomic calls. -/
abbrev SeqHistory (Op Res : Type) := List (SeqCall Op Res)

/-- Call `c1` appears strictly before call `c2` in sequential witness `seq`. -/
def SeqBefore {Op Res : Type} (seq : SeqHistory Op Res) (c1 c2 : CallId) : Prop :=
  ∃ (p q : Nat) (e1 e2 : SeqCall Op Res),
    p < q ∧ seq[p]? = some e1 ∧ seq[q]? = some e2 ∧
    e1.callId = c1 ∧ e2.callId = c2

/-- Sequential witness `seq` respects causal precedence of `h`:
    whenever `happensBefore h c1 c2` (either real-time `precedes` or durable
    `crashPrecedes`) and both calls appear in `seq`, `c1` precedes `c2` in `seq`. -/
def RespectsPrecedence {Op Res : Type} (h : History Op Res) (seq : SeqHistory Op Res) : Prop :=
  ∀ c1 c2,
    c1 ∈ seq.map (·.callId) →
    c2 ∈ seq.map (·.callId) →
    happensBefore h c1 c2 →
    SeqBefore seq c1 c2

/-- Equivalent local ordering characterization: no later element in `seq` causally
    precedes an earlier element in `h`. -/
def NoRevHappensBefore {Op Res : Type} (h : History Op Res) (seq : SeqHistory Op Res) : Prop :=
  ∀ (p q : Nat) (e1 e2 : SeqCall Op Res),
    p < q → seq[p]? = some e1 → seq[q]? = some e2 →
    ¬ happensBefore h e2.callId e1.callId

theorem noRevHappensBefore_to_respectsPrecedence {Op Res : Type}
    {h : History Op Res} {seq : SeqHistory Op Res}
    (hw : WellFormedHistory h)
    (hnorev : NoRevHappensBefore h seq) :
    RespectsPrecedence h seq := by
  intro c1 c2 hc1 hc2 hhb
  obtain ⟨e1, he1m, he1c⟩ := List.mem_map.mp hc1
  obtain ⟨e2, he2m, he2c⟩ := List.mem_map.mp hc2
  obtain ⟨p, hplt, hpeq⟩ := List.mem_iff_getElem.mp he1m
  obtain ⟨q, hqlt, hqeq⟩ := List.mem_iff_getElem.mp he2m
  have hp : seq[p]? = some e1 := by simp [List.getElem?_eq_getElem hplt, hpeq]
  have hq : seq[q]? = some e2 := by simp [List.getElem?_eq_getElem hqlt, hqeq]
  rcases Nat.lt_trichotomy p q with hlt | rfl | hgt
  · exact ⟨p, q, e1, e2, hlt, hp, hq, he1c, he2c⟩
  · rw [hp] at hq; cases hq
    rw [he1c] at he2c; subst he2c
    exact False.elim (happensBefore_irrefl hw hhb)
  · have hcontra := hnorev q p e2 e1 hgt hq hp
    rw [he1c, he2c] at hcontra
    exact False.elim (hcontra hhb)

theorem respectsPrecedence_to_noRevHappensBefore {Op Res : Type}
    {h : History Op Res} {seq : SeqHistory Op Res}
    (hnd : (seq.map (·.callId)).Nodup)
    (hresp : RespectsPrecedence h seq) :
    NoRevHappensBefore h seq := by
  intro p q e1 e2 hlt hp hq hhb
  have hc1 : e1.callId ∈ seq.map (·.callId) := List.mem_map.mpr ⟨e1, List.mem_of_getElem? hp, rfl⟩
  have hc2 : e2.callId ∈ seq.map (·.callId) := List.mem_map.mpr ⟨e2, List.mem_of_getElem? hq, rfl⟩
  obtain ⟨p', q', e2', e1', hlt', hp', hq', he2', he1'⟩ := hresp e2.callId e1.callId hc2 hc1 hhb
  have hnodupInj : ∀ {α : Type} {xs : List α} {a b : Nat} {v : α},
      xs.Nodup → xs[a]? = some v → xs[b]? = some v → a = b := by
    intro α xs
    induction xs with
    | nil => intro _ _ _ _ ha; simp at ha
    | cons x rest ih =>
      intro a b v hnd ha hb
      rw [List.nodup_cons] at hnd
      cases a with
      | zero =>
        simp at ha; subst ha
        cases b with
        | zero => rfl
        | succ b0 => exact False.elim (hnd.1 (List.mem_of_getElem? hb))
      | succ a0 =>
        cases b with
        | zero =>
          simp at hb; subst hb
          exact False.elim (hnd.1 (List.mem_of_getElem? ha))
        | succ b0 =>
          exact congrArg Nat.succ (ih hnd.2 ha hb)
  have hidxEq : ∀ {a b : Nat} {x y : SeqCall Op Res},
      seq[a]? = some x → seq[b]? = some y → x.callId = y.callId → a = b := by
    intro a b x y ha hb hceq
    have ha' : (seq.map (·.callId))[a]? = some x.callId := by simp [ha]
    have hb' : (seq.map (·.callId))[b]? = some y.callId := by simp [hb]
    rw [hceq] at ha'
    exact hnodupInj hnd ha' hb'
  have h1 : p' = q := hidxEq hp' hq he2'
  have h2 : q' = p := hidxEq hq' hp he1'
  omega

/-- Explicit pending-call completion witness connecting concurrent history `h`,
    completed well-formed extension `hComp`, and sequential linearization `seq`.
    Crucially, `covers_committed_pending` forbids silently omitting ANY committed
    pending call recorded at a `crashCut`. -/
structure CompletedHistoryExt {Op Res : Type}
    (h hComp : History Op Res) (seq : SeqHistory Op Res) : Prop where
  wf_comp                  : WellFormedHistory hComp
  extends_h                : ∃ suffix, hComp = h ++ suffix ∧
    ∀ ev ∈ suffix, ∃ c cl ow res, ev = HistoryEvent.respond c cl ow res
  nodup_calls              : (seq.map (·.callId)).Nodup
  seq_sound                : ∀ e ∈ seq,
    ∃ (i j : Nat), i < j ∧
      hComp[i]? = some (HistoryEvent.invoke e.callId e.client e.owner e.op) ∧
      hComp[j]? = some (HistoryEvent.respond e.callId e.client e.owner e.res)
  covers_completed         : ∀ (j : Nat) (c : CallId) (cl : ClientId) (ow : OwnerId) (res : Res),
    h[j]? = some (HistoryEvent.respond c cl ow res) →
    ∃ e ∈ seq, e.callId = c ∧ e.client = cl ∧ e.owner = ow ∧ e.res = res
  covers_committed_pending : ∀ c ∈ committedPendingIds h,
    ∃ e ∈ seq, e.callId = c
  respects_order           : RespectsPrecedence hComp seq

/-- Generic history-level linearizability against a sequential specification `spec`. -/
def HistoryLinearizable {Op Res : Type}
    (spec : SeqHistory Op Res → Prop) (h : History Op Res) : Prop :=
  WellFormedHistory h ∧ ∃ hComp seq, CompletedHistoryExt h hComp seq ∧ spec seq

/-- Earliest index in `h` at which call `c` either responds or is committed at a `crashCut`. -/
def commitBoundPos {Op Res : Type} (c : CallId) : History Op Res → Nat
  | [] => 0
  | e :: es =>
    match e with
    | .respond cid _ _ _ => if cid = c then 0 else commitBoundPos c es + 1
    | .crashCut _ _ comm => if c ∈ comm then 0 else commitBoundPos c es + 1
    | _                  => commitBoundPos c es + 1

/-- Minimum `commitBoundPos` across a non-empty sequential call list. -/
def minCommitPos {Op Res : Type} (h : History Op Res) : SeqHistory Op Res → Nat
  | []      => 0
  | [e]     => commitBoundPos e.callId h
  | e :: es => min (commitBoundPos e.callId h) (minCommitPos h es)

/-- Constructive Herlihy-Wing interleaving merge of two disjoint-owner sequential
    witnesses ordered by minimum commit-bound ceiling in `hComp`. -/
def mergeSeq {Op Res : Type} (h : History Op Res) :
    SeqHistory Op Res → SeqHistory Op Res → SeqHistory Op Res
  | [], s2 => s2
  | s1, [] => s1
  | a :: s1, b :: s2 =>
    if minCommitPos h (a :: s1) ≤ minCommitPos h (b :: s2) then
      a :: mergeSeq h s1 (b :: s2)
    else
      b :: mergeSeq h (a :: s1) s2

private theorem commitBoundPos_le_respond {Op Res : Type} {c : CallId} :
    ∀ (h : History Op Res) {i : Nat} {cl : ClientId} {ow : OwnerId} {res : Res},
      h[i]? = some (HistoryEvent.respond c cl ow res) → commitBoundPos c h ≤ i
  | [], _, _, _, _, hi => by simp at hi
  | e :: es, 0, _, _, _, hi => by
    simp at hi; subst hi; simp [commitBoundPos]
  | e :: es, i + 1, cl, ow, res, hi => by
    have ih := commitBoundPos_le_respond es hi
    cases e with
    | invoke _ _ _ _ => simp [commitBoundPos]; omega
    | recover _ _ _  => simp [commitBoundPos]; omega
    | respond cid _ _ _ =>
      simp only [commitBoundPos]
      split <;> omega
    | crashCut _ _ comm =>
      simp only [commitBoundPos]
      split <;> omega

private theorem commitBoundPos_le_crashCut {Op Res : Type} {c : CallId} :
    ∀ (h : History Op Res) {k ep : Nat} {ow : OwnerId} {comm : List CallId},
      h[k]? = some (HistoryEvent.crashCut ep ow comm) → c ∈ comm → commitBoundPos c h ≤ k
  | [], _, _, _, _, hk, _ => by simp at hk
  | e :: es, 0, _, _, _, hk, hmem => by
    simp at hk; subst hk
    simp [commitBoundPos, hmem]
  | e :: es, k + 1, ep, ow, comm, hk, hmem => by
    have ih := commitBoundPos_le_crashCut es hk hmem
    cases e with
    | invoke _ _ _ _ => simp [commitBoundPos]; omega
    | recover _ _ _  => simp [commitBoundPos]; omega
    | respond cid _ _ _ =>
      simp only [commitBoundPos]
      split <;> omega
    | crashCut _ _ comm' =>
      simp only [commitBoundPos]
      split <;> omega

private theorem commitBoundPos_witness {Op Res : Type} {c : CallId} :
    ∀ (h : History Op Res) {j : Nat} {cl : ClientId} {ow : OwnerId} {res : Res},
      h[j]? = some (HistoryEvent.respond c cl ow res) →
      (∃ cl' ow' r', h[commitBoundPos c h]? = some (HistoryEvent.respond c cl' ow' r')) ∨
      (∃ ep ow' comm, h[commitBoundPos c h]? = some (HistoryEvent.crashCut ep ow' comm) ∧ c ∈ comm)
  | [], _, _, _, _, hj => by simp at hj
  | e :: es, j, cl, ow, res, hj => by
    cases e with
    | invoke _ _ _ _ =>
      cases j with
      | zero => simp at hj
      | succ j0 => exact commitBoundPos_witness es hj
    | recover _ _ _ =>
      cases j with
      | zero => simp at hj
      | succ j0 => exact commitBoundPos_witness es hj
    | respond cid cl0 ow0 r0 =>
      by_cases hcid : cid = c
      · subst hcid
        left
        exact ⟨cl0, ow0, r0, by simp [commitBoundPos]⟩
      · cases j with
        | zero =>
          simp at hj; exact False.elim (hcid hj.1)
        | succ j0 =>
          have ih := commitBoundPos_witness es hj
          simpa [commitBoundPos, hcid] using ih
    | crashCut ep0 ow0 comm0 =>
      by_cases hmem : c ∈ comm0
      · right
        exact ⟨ep0, ow0, comm0, by simp [commitBoundPos, hmem], hmem⟩
      · cases j with
        | zero => simp at hj
        | succ j0 =>
          have ih := commitBoundPos_witness es hj
          simpa [commitBoundPos, hmem] using ih

private theorem minCommitPos_le {Op Res : Type} (h : History Op Res) :
    ∀ (s : SeqHistory Op Res) {e : SeqCall Op Res}, e ∈ s → minCommitPos h s ≤ commitBoundPos e.callId h
  | [], _, hm => by cases hm
  | [x], e, hm => by
    simp at hm; subst hm; exact Nat.le_refl _
  | x :: y :: rest, e, hm => by
    simp only [minCommitPos]
    cases hm with
    | head => exact Nat.min_le_left _ _
    | tail _ htail => exact Nat.le_trans (Nat.min_le_right _ _) (minCommitPos_le h (y :: rest) htail)

private theorem minCommitPos_mem {Op Res : Type} (h : History Op Res) :
    ∀ (s : SeqHistory Op Res), s ≠ [] → ∃ e ∈ s, commitBoundPos e.callId h = minCommitPos h s
  | [], hne => absurd rfl hne
  | [x], _ => ⟨x, List.Mem.head _, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨e, hem, heq⟩ := minCommitPos_mem h (y :: rest) (List.cons_ne_nil _ _)
    simp only [minCommitPos]
    by_cases hle : commitBoundPos x.callId h ≤ minCommitPos h (y :: rest)
    · exact ⟨x, List.Mem.head _, by rw [Nat.min_eq_left hle]⟩
    · exact ⟨e, List.Mem.tail _ hem, by rw [Nat.min_eq_right (Nat.le_of_not_le hle), heq]⟩

private theorem mem_mergeSeq_iff {Op Res : Type} (h : History Op Res) :
    ∀ (s1 s2 : SeqHistory Op Res) (e : SeqCall Op Res),
      e ∈ mergeSeq h s1 s2 ↔ e ∈ s1 ∨ e ∈ s2
  | [], s2, e => by simp [mergeSeq]
  | a :: s1, [], e => by simp [mergeSeq]
  | a :: s1, b :: s2, e => by
    unfold mergeSeq
    split
    · simp only [List.mem_cons, mem_mergeSeq_iff h s1 (b :: s2) e]
      constructor
      · rintro (rfl | h1 | rfl | h2)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h2)
      · rintro ((rfl | h1) | (rfl | h2))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr h2))
    · simp only [List.mem_cons, mem_mergeSeq_iff h (a :: s1) s2 e]
      constructor
      · rintro (rfl | (rfl | h1) | h2)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)
      · rintro ((rfl | h1) | (rfl | h2))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr h1))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h2)

private theorem filter_mergeSeq_left {Op Res : Type} (h : History Op Res) (ow1 ow2 : OwnerId)
    (hne : ow1 ≠ ow2) :
    ∀ (s1 s2 : SeqHistory Op Res),
      (∀ e ∈ s1, e.owner = ow1) → (∀ e ∈ s2, e.owner = ow2) →
      (mergeSeq h s1 s2).filter (fun e => e.owner == ow1) = s1
  | [], s2, _, h2 => by
    simp only [mergeSeq]
    exact List.filter_eq_nil_iff.mpr (fun e he => by
      simp [h2 e he, Ne.symm hne])
  | a :: s1, [], h1, _ => by
    simp only [mergeSeq]
    exact List.filter_eq_self.mpr (fun e he => by simp [h1 e he])
  | a :: s1, b :: s2, h1, h2 => by
    unfold mergeSeq
    split
    · have ha : a.owner = ow1 := h1 a (List.Mem.head _)
      simp only [List.filter_cons, ha, beq_self_eq_true, ↓reduceIte]
      rw [filter_mergeSeq_left h ow1 ow2 hne s1 (b :: s2)
        (fun e he => h1 e (List.Mem.tail _ he)) h2]
    · have hb : b.owner = ow2 := h2 b (List.Mem.head _)
      have hbf : (b.owner == ow1) = false := by
        rw [hb]; exact beq_false_of_ne (Ne.symm hne)
      simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte]
      exact filter_mergeSeq_left h ow1 ow2 hne (a :: s1) s2 h1
        (fun e he => h2 e (List.Mem.tail _ he))

private theorem filter_mergeSeq_right {Op Res : Type} (h : History Op Res) (ow1 ow2 : OwnerId)
    (hne : ow1 ≠ ow2) :
    ∀ (s1 s2 : SeqHistory Op Res),
      (∀ e ∈ s1, e.owner = ow1) → (∀ e ∈ s2, e.owner = ow2) →
      (mergeSeq h s1 s2).filter (fun e => e.owner == ow2) = s2
  | [], s2, _, h2 => by
    simp only [mergeSeq]
    exact List.filter_eq_self.mpr (fun e he => by simp [h2 e he])
  | a :: s1, [], h1, _ => by
    simp only [mergeSeq]
    exact List.filter_eq_nil_iff.mpr (fun e he => by
      simp [h1 e he, hne])
  | a :: s1, b :: s2, h1, h2 => by
    unfold mergeSeq
    split
    · have ha : a.owner = ow1 := h1 a (List.Mem.head _)
      have haf : (a.owner == ow2) = false := by rw [ha]; exact beq_false_of_ne hne
      simp only [List.filter_cons, haf, Bool.false_eq_true, ↓reduceIte]
      exact filter_mergeSeq_right h ow1 ow2 hne s1 (b :: s2)
        (fun e he => h1 e (List.Mem.tail _ he)) h2
    · have hb : b.owner = ow2 := h2 b (List.Mem.head _)
      simp only [List.filter_cons, hb, beq_self_eq_true, ↓reduceIte]
      rw [filter_mergeSeq_right h ow1 ow2 hne (a :: s1) s2 h1
        (fun e he => h2 e (List.Mem.tail _ he))]

private theorem nodup_mergeSeq {Op Res : Type} (h : History Op Res) :
    ∀ (s1 s2 : SeqHistory Op Res),
      (s1.map (·.callId)).Nodup →
      (s2.map (·.callId)).Nodup →
      (∀ e1 ∈ s1, ∀ e2 ∈ s2, e1.callId ≠ e2.callId) →
      ((mergeSeq h s1 s2).map (·.callId)).Nodup
  | [], s2, _, hnd2, _ => by simpa [mergeSeq] using hnd2
  | a :: s1, [], hnd1, _, _ => by simpa [mergeSeq] using hnd1
  | a :: s1, b :: s2, hnd1, hnd2, hdisj => by
    unfold mergeSeq
    split
    · simp only [List.map_cons, List.nodup_cons] at hnd1 ⊢
      refine ⟨?_, nodup_mergeSeq h s1 (b :: s2) hnd1.2 hnd2
        (fun e1 he1 e2 he2 => hdisj e1 (List.Mem.tail _ he1) e2 he2)⟩
      intro hmem
      obtain ⟨e, hem, heq⟩ := List.mem_map.mp hmem
      rcases (mem_mergeSeq_iff h s1 (b :: s2) e).mp hem with h1 | h2
      · exact hnd1.1 (List.mem_map.mpr ⟨e, h1, heq⟩)
      · exact hdisj a (List.Mem.head _) e h2 heq.symm
    · simp only [List.map_cons, List.nodup_cons] at hnd2 ⊢
      refine ⟨?_, nodup_mergeSeq h (a :: s1) s2 hnd1 hnd2.2
        (fun e1 he1 e2 he2 => hdisj e1 he1 e2 (List.Mem.tail _ he2))⟩
      intro hmem
      obtain ⟨e, hem, heq⟩ := List.mem_map.mp hmem
      rcases (mem_mergeSeq_iff h (a :: s1) s2 e).mp hem with h1 | h2
      · exact hdisj e h1 b (List.Mem.head _) heq
      · exact hnd2.1 (List.mem_map.mpr ⟨e, h2, heq⟩)

private theorem noRevHappensBefore_cons_tail {Op Res : Type} {h : History Op Res}
    {x : SeqCall Op Res} {xs : SeqHistory Op Res}
    (hnr : NoRevHappensBefore h (x :: xs)) :
    (∀ e ∈ xs, ¬ happensBefore h e.callId x.callId) ∧ NoRevHappensBefore h xs := by
  constructor
  · intro e hem
    obtain ⟨q, hqlt, hqeq⟩ := List.mem_iff_getElem.mp hem
    exact hnr 0 (q + 1) x e (Nat.zero_lt_succ _) rfl
      (by simp [List.getElem?_eq_getElem hqlt, hqeq])
  · intro p q e1 e2 hlt hp hq
    exact hnr (p + 1) (q + 1) e1 e2 (Nat.succ_lt_succ hlt) hp hq

private theorem noRevHappensBefore_cons {Op Res : Type} {h : History Op Res}
    {x : SeqCall Op Res} {xs : SeqHistory Op Res}
    (hhead : ∀ e ∈ xs, ¬ happensBefore h e.callId x.callId)
    (htail : NoRevHappensBefore h xs) :
    NoRevHappensBefore h (x :: xs) := by
  intro p q e1 e2 hlt hp hq
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q0 =>
      simp at hp; subst hp
      exact hhead e2 (List.mem_of_getElem? hq)
  | succ p0 =>
    cases q with
    | zero => omega
    | succ q0 =>
      exact htail p0 q0 e1 e2 (Nat.lt_of_succ_lt_succ hlt) hp hq

private theorem noRevHappensBefore_mergeSeq {Op Res : Type} {hComp : History Op Res}
    (hw : WellFormedHistory hComp) :
    ∀ (s1 s2 : SeqHistory Op Res),
      NoRevHappensBefore hComp s1 →
      NoRevHappensBefore hComp s2 →
      (∀ e ∈ s1, ∃ (j : Nat) (cl : ClientId) (ow : OwnerId) (r : Res),
        hComp[j]? = some (HistoryEvent.respond e.callId cl ow r)) →
      (∀ e ∈ s2, ∃ (j : Nat) (cl : ClientId) (ow : OwnerId) (r : Res),
        hComp[j]? = some (HistoryEvent.respond e.callId cl ow r)) →
      NoRevHappensBefore hComp (mergeSeq hComp s1 s2)
  | [], s2, _, h2, _, _ => by simpa [mergeSeq] using h2
  | a :: s1, [], h1, _, _, _ => by simpa [mergeSeq] using h1
  | a :: s1, b :: s2, h1, h2, hr1, hr2 => by
    have ⟨h1head, h1tail⟩ := noRevHappensBefore_cons_tail h1
    have ⟨h2head, h2tail⟩ := noRevHappensBefore_cons_tail h2
    unfold mergeSeq
    split
    · rename_i hle
      refine noRevHappensBefore_cons ?_
        (noRevHappensBefore_mergeSeq hw s1 (b :: s2) h1tail h2
          (fun e he => hr1 e (List.Mem.tail _ he)) hr2)
      intro e hem hhb
      rcases (mem_mergeSeq_iff hComp s1 (b :: s2) e).mp hem with he1 | he2
      · exact h1head e he1 hhb
      · obtain ⟨amin, haminMem, haminEq⟩ := minCommitPos_mem hComp (a :: s1) (List.cons_ne_nil _ _)
        obtain ⟨jm, clm, owm, rm, hrm⟩ := hr1 amin haminMem
        have hceBound : ∃ (ja : Nat) (cla : ClientId) (owa : OwnerId) (opa : Op),
            hComp[ja]? = some (HistoryEvent.invoke a.callId cla owa opa) ∧
            commitBoundPos e.callId hComp < ja := by
          rcases hhb with
            ⟨ie, ja, cle, owe, re, cla, owa, opa, hlt, hre, hia⟩ |
            ⟨ke, ja, epe, owe, comme, cla, owa, opa, hlt, hce, hme, hia⟩
          · exact ⟨ja, cla, owa, opa, hia,
              Nat.lt_of_le_of_lt (commitBoundPos_le_respond hComp hre) hlt⟩
          · exact ⟨ja, cla, owa, opa, hia,
              Nat.lt_of_le_of_lt (commitBoundPos_le_crashCut hComp hce hme) hlt⟩
        obtain ⟨ja, cla, owa, opa, hia, hceLt⟩ := hceBound
        have hmLt : commitBoundPos amin.callId hComp < ja := by
          have h2le := minCommitPos_le hComp (b :: s2) he2
          omega
        have hhbAmin : happensBefore hComp amin.callId a.callId := by
          rcases commitBoundPos_witness hComp hrm with
            ⟨cl', ow', r', hrw⟩ | ⟨ep', ow', comm', hcw, hmw⟩
          · exact Or.inl ⟨commitBoundPos amin.callId hComp, ja, cl', ow', r', cla, owa, opa, hmLt, hrw, hia⟩
          · exact Or.inr ⟨commitBoundPos amin.callId hComp, ja, ep', ow', comm', cla, owa, opa, hmLt, hcw, hmw, hia⟩
        cases haminMem with
        | head => exact happensBefore_irrefl hw hhbAmin
        | tail _ ht => exact h1head amin ht hhbAmin
    · rename_i hnotle
      have hlt21 : minCommitPos hComp (b :: s2) < minCommitPos hComp (a :: s1) :=
        Nat.lt_of_not_le hnotle
      refine noRevHappensBefore_cons ?_
        (noRevHappensBefore_mergeSeq hw (a :: s1) s2 h1 h2tail hr1
          (fun e he => hr2 e (List.Mem.tail _ he)))
      intro e hem hhb
      rcases (mem_mergeSeq_iff hComp (a :: s1) s2 e).mp hem with he1 | he2
      · obtain ⟨bmin, hbminMem, hbminEq⟩ := minCommitPos_mem hComp (b :: s2) (List.cons_ne_nil _ _)
        obtain ⟨jm, clm, owm, rm, hrm⟩ := hr2 bmin hbminMem
        have hceBound : ∃ (jb : Nat) (clb : ClientId) (owb : OwnerId) (opb : Op),
            hComp[jb]? = some (HistoryEvent.invoke b.callId clb owb opb) ∧
            commitBoundPos e.callId hComp < jb := by
          rcases hhb with
            ⟨ie, jb, cle, owe, re, clb, owb, opb, hlt, hre, hib⟩ |
            ⟨ke, jb, epe, owe, comme, clb, owb, opb, hlt, hce, hme, hib⟩
          · exact ⟨jb, clb, owb, opb, hib,
              Nat.lt_of_le_of_lt (commitBoundPos_le_respond hComp hre) hlt⟩
          · exact ⟨jb, clb, owb, opb, hib,
              Nat.lt_of_le_of_lt (commitBoundPos_le_crashCut hComp hce hme) hlt⟩
        obtain ⟨jb, clb, owb, opb, hib, hceLt⟩ := hceBound
        have hmLt : commitBoundPos bmin.callId hComp < jb := by
          have h1le := minCommitPos_le hComp (a :: s1) he1
          omega
        have hhbBmin : happensBefore hComp bmin.callId b.callId := by
          rcases commitBoundPos_witness hComp hrm with
            ⟨cl', ow', r', hrw⟩ | ⟨ep', ow', comm', hcw, hmw⟩
          · exact Or.inl ⟨commitBoundPos bmin.callId hComp, jb, cl', ow', r', clb, owb, opb, hmLt, hrw, hib⟩
          · exact Or.inr ⟨commitBoundPos bmin.callId hComp, jb, ep', ow', comm', clb, owb, opb, hmLt, hcw, hmw, hib⟩
        cases hbminMem with
        | head => exact happensBefore_irrefl hw hhbBmin
        | tail _ ht => exact h2head bmin ht hhbBmin
      · exact h2head e he2 hhb

private theorem committedPendingIds_filterOwner_mem {Op Res : Type}
    {ow : OwnerId} {h : History Op Res} {c : CallId} :
    ∀ (k ep : Nat) (comm : List CallId),
      h[k]? = some (HistoryEvent.crashCut ep ow comm) → c ∈ comm →
      c ∈ committedPendingIds (filterOwner ow h) := by
  induction h with
  | nil => intro k _ _ hk; simp at hk
  | cons ev rest ih =>
    intro k ep comm hk hmem
    cases k with
    | zero =>
      simp at hk; subst hk
      simp [filterOwner, HistoryEvent.ownerOf, committedPendingIds, hmem]
    | succ k0 =>
      have hrec := ih k0 ep comm hk hmem
      simp only [filterOwner, List.filter_cons]
      cases (ev.ownerOf == ow) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hrec
      | true =>
        simp only [↓reduceIte]
        cases ev with
        | crashCut _ _ comm' =>
          simp only [committedPendingIds, List.mem_append]
          exact Or.inr hrec
        | invoke _ _ _ _ => exact hrec
        | respond _ _ _ _ => exact hrec
        | recover _ _ _ => exact hrec

private theorem mem_committedPendingIds_iff_idx {Op Res : Type} {h : History Op Res} {c : CallId} :
    c ∈ committedPendingIds h ↔
      ∃ (k ep : Nat) (ow : OwnerId) (comm : List CallId),
        h[k]? = some (HistoryEvent.crashCut ep ow comm) ∧ c ∈ comm := by
  induction h with
  | nil => simp [committedPendingIds]
  | cons ev rest ih =>
    cases ev with
    | crashCut ep0 ow0 comm0 =>
      simp only [committedPendingIds, List.mem_append]
      constructor
      · rintro (h0 | hrest)
        · exact ⟨0, ep0, ow0, comm0, rfl, h0⟩
        · obtain ⟨k, ep, ow, comm, hk, hm⟩ := ih.mp hrest
          exact ⟨k + 1, ep, ow, comm, hk, hm⟩
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        cases k with
        | zero =>
          simp at hk; rcases hk with ⟨rfl, rfl, rfl⟩
          exact Or.inl hm
        | succ k0 =>
          exact Or.inr (ih.mpr ⟨k0, ep, ow, comm, hk, hm⟩)
    | invoke _ _ _ _ =>
      simp only [committedPendingIds, ih]
      constructor
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        exact ⟨k + 1, ep, ow, comm, hk, hm⟩
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        cases k with
        | zero => simp at hk
        | succ k0 => exact ⟨k0, ep, ow, comm, hk, hm⟩
    | respond _ _ _ _ =>
      simp only [committedPendingIds, ih]
      constructor
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        exact ⟨k + 1, ep, ow, comm, hk, hm⟩
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        cases k with
        | zero => simp at hk
        | succ k0 => exact ⟨k0, ep, ow, comm, hk, hm⟩
    | recover _ _ _ =>
      simp only [committedPendingIds, ih]
      constructor
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        exact ⟨k + 1, ep, ow, comm, hk, hm⟩
      · rintro ⟨k, ep, ow, comm, hk, hm⟩
        cases k with
        | zero => simp at hk
        | succ k0 => exact ⟨k0, ep, ow, comm, hk, hm⟩

/-- Flagship Herlihy-Wing Disjoint-Owner Locality Theorem (Tier 0A):
    Given two distinct owners `ow1 ≠ ow2` partitioning every event of a well-formed
    concurrent history `h`, if `filterOwner ow1 h` is linearizable against `spec1`
    and `filterOwner ow2 h` is linearizable against `spec2`, then `h` is globally
    linearizable via `mergeSeq` with exact per-owner projections matching `spec1`
    and `spec2`, preserving BOTH global real-time precedence AND all crash-cut
    committed obligations of both owners! -/
theorem disjoint_owner_locality {Op Res : Type}
    {ow1 ow2 : OwnerId} (hne : ow1 ≠ ow2)
    {spec1 spec2 : SeqHistory Op Res → Prop}
    {h : History Op Res}
    (hw : WellFormedHistory h)
    (hpart : ∀ ev ∈ h, ev.ownerOf = ow1 ∨ ev.ownerOf = ow2)
    (hlin1 : HistoryLinearizable spec1 (filterOwner ow1 h))
    (hlin2 : HistoryLinearizable spec2 (filterOwner ow2 h)) :
    HistoryLinearizable
      (fun seq =>
        spec1 (seq.filter (fun e => e.owner == ow1)) ∧
        spec2 (seq.filter (fun e => e.owner == ow2))) h := by
  obtain ⟨_, hComp1, seq1, hex1, hsp1⟩ := hlin1
  obtain ⟨_, hComp2, seq2, hex2, hsp2⟩ := hlin2
  obtain ⟨suf1, hEq1, hSuf1Resp⟩ := hex1.extends_h
  obtain ⟨suf2, hEq2, hSuf2Resp⟩ := hex2.extends_h
  have hSuf1Owner : ∀ ev ∈ suf1, ev.ownerOf = ow1 := by
    intro ev hev
    obtain ⟨c, cl, ow, res, rfl⟩ := hSuf1Resp ev hev
    obtain ⟨k, hklt, hkeq⟩ := List.mem_iff_getElem.mp hev
    have hidx : hComp1[(filterOwner ow1 h).length + k]? = some (HistoryEvent.respond c cl ow res) := by
      rw [hEq1, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [List.getElem?_eq_getElem hklt, hkeq]
    obtain ⟨i, op, _, hi⟩ := hex1.wf_comp.matched_respond _ c cl ow res hidx
    have hiLt : i < (filterOwner ow1 h).length := by
      rcases Nat.lt_or_ge i (filterOwner ow1 h).length with hlt | hge
      · exact hlt
      · rw [hEq1, List.getElem?_append_right hge] at hi
        obtain ⟨_, _, _, _, hcontra⟩ := hSuf1Resp _ (List.mem_of_getElem? hi)
        cases hcontra
    rw [hEq1, List.getElem?_append_left hiLt] at hi
    have hmemF := List.mem_of_getElem? hi
    have ⟨_, hfilt⟩ := List.mem_filter.mp hmemF
    simpa [HistoryEvent.ownerOf] using hfilt
  have hSuf2Owner : ∀ ev ∈ suf2, ev.ownerOf = ow2 := by
    intro ev hev
    obtain ⟨c, cl, ow, res, rfl⟩ := hSuf2Resp ev hev
    obtain ⟨k, hklt, hkeq⟩ := List.mem_iff_getElem.mp hev
    have hidx : hComp2[(filterOwner ow2 h).length + k]? = some (HistoryEvent.respond c cl ow res) := by
      rw [hEq2, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [List.getElem?_eq_getElem hklt, hkeq]
    obtain ⟨i, op, _, hi⟩ := hex2.wf_comp.matched_respond _ c cl ow res hidx
    have hiLt : i < (filterOwner ow2 h).length := by
      rcases Nat.lt_or_ge i (filterOwner ow2 h).length with hlt | hge
      · exact hlt
      · rw [hEq2, List.getElem?_append_right hge] at hi
        obtain ⟨_, _, _, _, hcontra⟩ := hSuf2Resp _ (List.mem_of_getElem? hi)
        cases hcontra
    rw [hEq2, List.getElem?_append_left hiLt] at hi
    have hmemF := List.mem_of_getElem? hi
    have ⟨_, hfilt⟩ := List.mem_filter.mp hmemF
    simpa [HistoryEvent.ownerOf] using hfilt
  let suf := suf1 ++ suf2
  let hComp := h ++ suf
  have hFilt1 : filterOwner ow1 hComp = hComp1 := by
    have hs1 : filterOwner ow1 suf1 = suf1 :=
      List.filter_eq_self.mpr (fun ev hev => by simp [hSuf1Owner ev hev])
    have hs2 : filterOwner ow1 suf2 = [] :=
      List.filter_eq_nil_iff.mpr (fun ev hev => by
        simp [hSuf2Owner ev hev, Ne.symm hne])
    simp only [hComp, suf, filterOwner, List.filter_append, hEq1]
    change filterOwner ow1 h ++ (filterOwner ow1 suf1 ++ filterOwner ow1 suf2) =
      filterOwner ow1 h ++ suf1
    rw [hs1, hs2, List.append_nil]
  have hFilt2 : filterOwner ow2 hComp = hComp2 := by
    have hs1 : filterOwner ow2 suf1 = [] :=
      List.filter_eq_nil_iff.mpr (fun ev hev => by
        simp [hSuf1Owner ev hev, hne])
    have hs2 : filterOwner ow2 suf2 = suf2 :=
      List.filter_eq_self.mpr (fun ev hev => by simp [hSuf2Owner ev hev])
    simp only [hComp, suf, filterOwner, List.filter_append, hEq2]
    change filterOwner ow2 h ++ (filterOwner ow2 suf1 ++ filterOwner ow2 suf2) =
      filterOwner ow2 h ++ suf2
    rw [hs1, hs2, List.nil_append]
  have hSufResp : ∀ ev ∈ suf, ∃ c cl ow res, ev = HistoryEvent.respond c cl ow res := by
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact hSuf1Resp ev h1
    · exact hSuf2Resp ev h2
  have hCompInvOnlyInH : ∀ (i : Nat) (c : CallId) (cl : ClientId) (ow : OwnerId) (op : Op),
      hComp[i]? = some (HistoryEvent.invoke c cl ow op) →
      i < h.length ∧ h[i]? = some (HistoryEvent.invoke c cl ow op) := by
    intro i c cl ow op hi
    rcases Nat.lt_or_ge i h.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      exact ⟨hlt, hi⟩
    · rw [List.getElem?_append_right hge] at hi
      obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hi)
      cases hcontra
  have hCompCutOnlyInH : ∀ (k ep : Nat) (ow : OwnerId) (comm : List CallId),
      hComp[k]? = some (HistoryEvent.crashCut ep ow comm) →
      k < h.length ∧ h[k]? = some (HistoryEvent.crashCut ep ow comm) := by
    intro k ep ow comm hk
    rcases Nat.lt_or_ge k h.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hk
      exact ⟨hlt, hk⟩
    · rw [List.getElem?_append_right hge] at hk
      obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hk)
      cases hcontra
  have hCompRecOnlyInH : ∀ (m ep : Nat) (ow : OwnerId) (rest : List CallId),
      hComp[m]? = some (HistoryEvent.recover ep ow rest) →
      m < h.length ∧ h[m]? = some (HistoryEvent.recover ep ow rest) := by
    intro m ep ow rest hm
    rcases Nat.lt_or_ge m h.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hm
      exact ⟨hlt, hm⟩
    · rw [List.getElem?_append_right hge] at hm
      obtain ⟨_, _, _, _, hcontra⟩ := hSufResp _ (List.mem_of_getElem? hm)
      cases hcontra
  have hSufRespMatch : ∀ {ev : HistoryEvent Op Res} {c : CallId} {cl : ClientId} {ow : OwnerId} {res : Res},
      ev ∈ suf → ev = HistoryEvent.respond c cl ow res →
      (∃ (i : Nat) (op : Op), i < h.length ∧ h[i]? = some (HistoryEvent.invoke c cl ow op)) ∧
      (∀ (j : Nat) (cl' : ClientId) (ow' : OwnerId) (r' : Res),
        h[j]? ≠ some (HistoryEvent.respond c cl' ow' r')) := by
    intro ev c cl ow res hev heq
    subst heq
    have hmatchFrom : ∀ {owk : OwnerId} {hCk sufk : History Op Res},
        WellFormedHistory hCk → hCk = filterOwner owk h ++ sufk →
        (∀ e ∈ sufk, ∃ c0 cl0 ow0 r0, e = HistoryEvent.respond c0 cl0 ow0 r0) →
        HistoryEvent.respond c cl ow res ∈ sufk →
        (∃ (i : Nat) (op : Op), i < h.length ∧ h[i]? = some (HistoryEvent.invoke c cl ow op)) ∧
        (∀ (j : Nat) (cl' : ClientId) (ow' : OwnerId) (r' : Res),
          h[j]? ≠ some (HistoryEvent.respond c cl' ow' r')) := by
      intro owk hCk sufk hwfCk hEqk hSkR hmemk
      obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hmemk
      have hrespCk : hCk[(filterOwner owk h).length + idx]? = some (HistoryEvent.respond c cl ow res) := by
        rw [hEqk, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp [List.getElem?_eq_getElem hidxLt, hidxEq]
      obtain ⟨i', op, _, hi'⟩ := hwfCk.matched_respond _ c cl ow res hrespCk
      have hi'Lt : i' < (filterOwner owk h).length := by
        rcases Nat.lt_or_ge i' (filterOwner owk h).length with hlt | hge
        · exact hlt
        · rw [hEqk, List.getElem?_append_right hge] at hi'
          obtain ⟨_, _, _, _, hcontra⟩ := hSkR _ (List.mem_of_getElem? hi')
          cases hcontra
      rw [hEqk, List.getElem?_append_left hi'Lt] at hi'
      obtain ⟨i, hiOrig, hpow, _, _⟩ := filter_pullback (fun e => e.ownerOf == owk) h hi'
      have hiLt : i < h.length := lt_length_of_getElem?_some hiOrig
      refine ⟨⟨i, op, hiLt, hiOrig⟩, ?_⟩
      intro j cl' ow' r' hj
      obtain ⟨i0, op0, _, hi0⟩ := hw.matched_respond j c cl' ow' r' hj
      have heqI := hw.unique_invoke i0 i c cl' cl ow' ow op0 op hi0 hiOrig
      subst heqI
      have hinj := Option.some.inj (hi0.symm.trans hiOrig)
      have howEq : ow' = ow := by injection hinj
      have hmemRF : HistoryEvent.respond c cl' ow' r' ∈ filterOwner owk h :=
        List.mem_filter.mpr ⟨List.mem_of_getElem? hj, by
          simp only [HistoryEvent.ownerOf, howEq]
          simpa [HistoryEvent.ownerOf] using hpow⟩
      obtain ⟨j', hj'Lt, hj'Eq⟩ := List.mem_iff_getElem.mp hmemRF
      have hjCk : hCk[j']? = some (HistoryEvent.respond c cl' ow' r') := by
        rw [hEqk, List.getElem?_append_left hj'Lt]
        simp [List.getElem?_eq_getElem hj'Lt, hj'Eq]
      have heqJ := hwfCk.unique_respond j' ((filterOwner owk h).length + idx) c cl' cl ow' ow r' res hjCk hrespCk
      omega
    rcases List.mem_append.mp hev with h1 | h2
    · exact hmatchFrom hex1.wf_comp hEq1 hSuf1Resp h1
    · exact hmatchFrom hex2.wf_comp hEq2 hSuf2Resp h2
  have hwfComp : WellFormedHistory hComp := by
    refine
      { unique_invoke := ?_
        unique_respond := ?_
        matched_respond := ?_
        crashCut_pending_valid := ?_
        crashCut_recover_preserves := ?_
        recover_has_crashCut := ?_ }
    · intro i j c cl1 cl2 ow1 ow2 op1 op2 hi hj
      exact hw.unique_invoke i j c cl1 cl2 ow1 ow2 op1 op2
        (hCompInvOnlyInH i c cl1 ow1 op1 hi).2 (hCompInvOnlyInH j c cl2 ow2 op2 hj).2
    · intro i j c clA clB owA owB r1 r2 hi hj
      by_cases hiH : i < h.length <;> by_cases hjH : j < h.length
      · rw [List.getElem?_append_left hiH] at hi
        rw [List.getElem?_append_left hjH] at hj
        exact hw.unique_respond i j c clA clB owA owB r1 r2 hi hj
      · rw [List.getElem?_append_left hiH] at hi
        rw [List.getElem?_append_right (Nat.le_of_not_lt hjH)] at hj
        exact False.elim ((hSufRespMatch (List.mem_of_getElem? hj) rfl).2 i clA owA r1 hi)
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hiH)] at hi
        rw [List.getElem?_append_left hjH] at hj
        exact False.elim ((hSufRespMatch (List.mem_of_getElem? hi) rfl).2 j clB owB r2 hj)
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hiH)] at hi
        rw [List.getElem?_append_right (Nat.le_of_not_lt hjH)] at hj
        have hmi := List.mem_of_getElem? hi
        have hmj := List.mem_of_getElem? hj
        obtain ⟨ii, opi, _, hii⟩ := (hSufRespMatch hmi rfl).1
        obtain ⟨ij, opj, _, hij⟩ := (hSufRespMatch hmj rfl).1
        have heqI := hw.unique_invoke ii ij c clA clB owA owB opi opj hii hij
        subst heqI
        have hinj := Option.some.inj (hii.symm.trans hij)
        have hclEq : clA = clB := by injection hinj
        have howEq : owA = owB := by injection hinj
        subst hclEq; subst howEq
        by_cases hi1 : i - h.length < suf1.length <;> by_cases hj1 : j - h.length < suf1.length
        · rw [List.getElem?_append_left hi1] at hi
          rw [List.getElem?_append_left hj1] at hj
          have hiCk : hComp1[(filterOwner ow1 h).length + (i - h.length)]? =
              some (HistoryEvent.respond c clA owA r1) := by
            rw [hEq1, List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hi
          have hjCk : hComp1[(filterOwner ow1 h).length + (j - h.length)]? =
              some (HistoryEvent.respond c clA owA r2) := by
            rw [hEq1, List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hj
          have heq := hex1.wf_comp.unique_respond _ _ c clA clA owA owA r1 r2 hiCk hjCk
          omega
        · rw [List.getElem?_append_left hi1] at hi
          rw [List.getElem?_append_right (Nat.le_of_not_lt hj1)] at hj
          have ho1 := hSuf1Owner _ (List.mem_of_getElem? hi)
          have ho2 := hSuf2Owner _ (List.mem_of_getElem? hj)
          simp [HistoryEvent.ownerOf] at ho1 ho2
          exact False.elim (hne (ho1.symm.trans ho2))
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi1)] at hi
          rw [List.getElem?_append_left hj1] at hj
          have ho1 := hSuf2Owner _ (List.mem_of_getElem? hi)
          have ho2 := hSuf1Owner _ (List.mem_of_getElem? hj)
          simp [HistoryEvent.ownerOf] at ho1 ho2
          exact False.elim (hne (ho2.symm.trans ho1))
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi1)] at hi
          rw [List.getElem?_append_right (Nat.le_of_not_lt hj1)] at hj
          have hiCk : hComp2[(filterOwner ow2 h).length + (i - h.length - suf1.length)]? =
              some (HistoryEvent.respond c clA owA r1) := by
            rw [hEq2, List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hi
          have hjCk : hComp2[(filterOwner ow2 h).length + (j - h.length - suf1.length)]? =
              some (HistoryEvent.respond c clA owA r2) := by
            rw [hEq2, List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hj
          have heq := hex2.wf_comp.unique_respond _ _ c clA clA owA owA r1 r2 hiCk hjCk
          omega
    · intro j c cl ow res hj
      by_cases hjH : j < h.length
      · rw [List.getElem?_append_left hjH] at hj
        obtain ⟨i, op, hlt, hi⟩ := hw.matched_respond j c cl ow res hj
        exact ⟨i, op, hlt, by rw [List.getElem?_append_left (Nat.lt_trans hlt hjH)]; exact hi⟩
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hjH)] at hj
        obtain ⟨i, op, hiLt, hi⟩ := (hSufRespMatch (List.mem_of_getElem? hj) rfl).1
        exact ⟨i, op, by omega, by rw [List.getElem?_append_left hiLt]; exact hi⟩
    · intro k ep ow comm c hk hmem
      obtain ⟨hkLt, hkH⟩ := hCompCutOnlyInH k ep ow comm hk
      obtain ⟨i, cl, op, hlt, hiH, hnoresp⟩ := hw.crashCut_pending_valid k ep ow comm c hkH hmem
      refine ⟨i, cl, op, hlt, by rw [List.getElem?_append_left (Nat.lt_trans hlt hkLt)]; exact hiH, ?_⟩
      intro j cl' ow' res hjlt hj
      rw [List.getElem?_append_left (Nat.lt_trans hjlt hkLt)] at hj
      exact hnoresp j cl' ow' res hjlt hj
    · intro k m ep ow comm restored hlt hk hm c hmem
      exact hw.crashCut_recover_preserves k m ep ow comm restored hlt
        (hCompCutOnlyInH k ep ow comm hk).2 (hCompRecOnlyInH m ep ow restored hm).2 c hmem
    · intro m ep ow restored hm
      obtain ⟨hmLt, hmH⟩ := hCompRecOnlyInH m ep ow restored hm
      obtain ⟨k, comm, hlt, hkH⟩ := hw.recover_has_crashCut m ep ow restored hmH
      exact ⟨k, comm, hlt, by rw [List.getElem?_append_left (Nat.lt_trans hlt hmLt)]; exact hkH⟩
  have hSeq1Owner : ∀ e ∈ seq1, e.owner = ow1 := by
    intro e hem
    obtain ⟨i, _, _, hi, _⟩ := hex1.seq_sound e hem
    rw [← hFilt1] at hi
    obtain ⟨_, _, hpow, _, _⟩ := filter_pullback (fun ev => ev.ownerOf == ow1) hComp hi
    simpa [HistoryEvent.ownerOf] using hpow
  have hSeq2Owner : ∀ e ∈ seq2, e.owner = ow2 := by
    intro e hem
    obtain ⟨i, _, _, hi, _⟩ := hex2.seq_sound e hem
    rw [← hFilt2] at hi
    obtain ⟨_, _, hpow, _, _⟩ := filter_pullback (fun ev => ev.ownerOf == ow2) hComp hi
    simpa [HistoryEvent.ownerOf] using hpow
  have hSeq1Sound : ∀ e ∈ seq1, ∃ (i j : Nat), i < j ∧
      hComp[i]? = some (HistoryEvent.invoke e.callId e.client e.owner e.op) ∧
      hComp[j]? = some (HistoryEvent.respond e.callId e.client e.owner e.res) := by
    intro e hem
    obtain ⟨i', j', hlt', hi', hj'⟩ := hex1.seq_sound e hem
    rw [← hFilt1] at hi' hj'
    obtain ⟨j, hj, _, _, hbwd⟩ := filter_pullback (fun ev => ev.ownerOf == ow1) hComp hj'
    obtain ⟨i, hlt, hi, _⟩ := hbwd i' _ hlt' hi'
    exact ⟨i, j, hlt, hi, hj⟩
  have hSeq2Sound : ∀ e ∈ seq2, ∃ (i j : Nat), i < j ∧
      hComp[i]? = some (HistoryEvent.invoke e.callId e.client e.owner e.op) ∧
      hComp[j]? = some (HistoryEvent.respond e.callId e.client e.owner e.res) := by
    intro e hem
    obtain ⟨i', j', hlt', hi', hj'⟩ := hex2.seq_sound e hem
    rw [← hFilt2] at hi' hj'
    obtain ⟨j, hj, _, _, hbwd⟩ := filter_pullback (fun ev => ev.ownerOf == ow2) hComp hj'
    obtain ⟨i, hlt, hi, _⟩ := hbwd i' _ hlt' hi'
    exact ⟨i, j, hlt, hi, hj⟩
  have hDisjIds : ∀ e1 ∈ seq1, ∀ e2 ∈ seq2, e1.callId ≠ e2.callId := by
    intro e1 h1 e2 h2 heq
    obtain ⟨i1, _, _, hi1, _⟩ := hSeq1Sound e1 h1
    obtain ⟨i2, _, _, hi2, _⟩ := hSeq2Sound e2 h2
    rw [heq] at hi1
    have hidx := hwfComp.unique_invoke i1 i2 e2.callId e1.client e2.client e1.owner e2.owner e1.op e2.op hi1 hi2
    subst hidx
    have hinj := Option.some.inj (hi1.symm.trans hi2)
    have howEq : e1.owner = e2.owner := by injection hinj
    have ho1 := hSeq1Owner e1 h1
    have ho2 := hSeq2Owner e2 h2
    exact hne (ho1.symm.trans (howEq.trans ho2))
  have hNoRev1 : NoRevHappensBefore hComp seq1 := by
    have hbase := respectsPrecedence_to_noRevHappensBefore hex1.nodup_calls hex1.respects_order
    intro p q e1 e2 hlt hp hq hhb
    obtain ⟨i1, _, _, hi1, _⟩ := hSeq1Sound e1 (List.mem_of_getElem? hp)
    obtain ⟨i2, _, _, hi2, _⟩ := hSeq1Sound e2 (List.mem_of_getElem? hq)
    rw [hSeq1Owner e1 (List.mem_of_getElem? hp)] at hi1
    rw [hSeq1Owner e2 (List.mem_of_getElem? hq)] at hi2
    have hhb1 : happensBefore hComp1 e2.callId e1.callId := by
      rw [← hFilt1]
      exact happensBefore_filterOwner ow1 hwfComp ⟨i2, _, _, hi2⟩ ⟨i1, _, _, hi1⟩ hhb
    exact hbase p q e1 e2 hlt hp hq hhb1
  have hNoRev2 : NoRevHappensBefore hComp seq2 := by
    have hbase := respectsPrecedence_to_noRevHappensBefore hex2.nodup_calls hex2.respects_order
    intro p q e1 e2 hlt hp hq hhb
    obtain ⟨i1, _, _, hi1, _⟩ := hSeq2Sound e1 (List.mem_of_getElem? hp)
    obtain ⟨i2, _, _, hi2, _⟩ := hSeq2Sound e2 (List.mem_of_getElem? hq)
    rw [hSeq2Owner e1 (List.mem_of_getElem? hp)] at hi1
    rw [hSeq2Owner e2 (List.mem_of_getElem? hq)] at hi2
    have hhb2 : happensBefore hComp2 e2.callId e1.callId := by
      rw [← hFilt2]
      exact happensBefore_filterOwner ow2 hwfComp ⟨i2, _, _, hi2⟩ ⟨i1, _, _, hi1⟩ hhb
    exact hbase p q e1 e2 hlt hp hq hhb2
  let seqG := mergeSeq hComp seq1 seq2
  have hNoRevG : NoRevHappensBefore hComp seqG :=
    noRevHappensBefore_mergeSeq hwfComp seq1 seq2 hNoRev1 hNoRev2
      (fun e he => let ⟨_, j, _, _, hj⟩ := hSeq1Sound e he; ⟨j, e.client, e.owner, e.res, hj⟩)
      (fun e he => let ⟨_, j, _, _, hj⟩ := hSeq2Sound e he; ⟨j, e.client, e.owner, e.res, hj⟩)
  refine ⟨hw, hComp, seqG, ?_, ?_⟩
  · refine
      { wf_comp := hwfComp
        extends_h := ⟨suf, rfl, hSufResp⟩
        nodup_calls := nodup_mergeSeq hComp seq1 seq2 hex1.nodup_calls hex2.nodup_calls hDisjIds
        seq_sound := ?_
        covers_completed := ?_
        covers_committed_pending := ?_
        respects_order := noRevHappensBefore_to_respectsPrecedence hwfComp hNoRevG }
    · intro e hem
      rcases (mem_mergeSeq_iff hComp seq1 seq2 e).mp hem with h1 | h2
      · exact hSeq1Sound e h1
      · exact hSeq2Sound e h2
    · intro j c cl ow res hj
      rcases hpart _ (List.mem_of_getElem? hj) with how1 | how2
      · simp only [HistoryEvent.ownerOf] at how1; subst how1
        have hmemF : HistoryEvent.respond c cl ow res ∈ filterOwner ow h :=
          List.mem_filter.mpr ⟨List.mem_of_getElem? hj, by simp [HistoryEvent.ownerOf]⟩
        obtain ⟨j', hj'lt, hj'eq⟩ := List.mem_iff_getElem.mp hmemF
        obtain ⟨e, he1, hc, hcl, how, hr⟩ :=
          hex1.covers_completed j' c cl ow res (by simp [List.getElem?_eq_getElem hj'lt, hj'eq])
        exact ⟨e, (mem_mergeSeq_iff hComp seq1 seq2 e).mpr (Or.inl he1), hc, hcl, how, hr⟩
      · simp only [HistoryEvent.ownerOf] at how2; subst how2
        have hmemF : HistoryEvent.respond c cl ow res ∈ filterOwner ow h :=
          List.mem_filter.mpr ⟨List.mem_of_getElem? hj, by simp [HistoryEvent.ownerOf]⟩
        obtain ⟨j', hj'lt, hj'eq⟩ := List.mem_iff_getElem.mp hmemF
        obtain ⟨e, he2, hc, hcl, how, hr⟩ :=
          hex2.covers_completed j' c cl ow res (by simp [List.getElem?_eq_getElem hj'lt, hj'eq])
        exact ⟨e, (mem_mergeSeq_iff hComp seq1 seq2 e).mpr (Or.inr he2), hc, hcl, how, hr⟩
    · intro c hc
      obtain ⟨k, ep, ow, comm, hk, hmemC⟩ := mem_committedPendingIds_iff_idx.mp hc
      rcases hpart _ (List.mem_of_getElem? hk) with how1 | how2
      · simp only [HistoryEvent.ownerOf] at how1; subst how1
        have hcomm1 := committedPendingIds_filterOwner_mem k ep comm hk hmemC
        obtain ⟨e, he1, hec⟩ := hex1.covers_committed_pending c hcomm1
        exact ⟨e, (mem_mergeSeq_iff hComp seq1 seq2 e).mpr (Or.inl he1), hec⟩
      · simp only [HistoryEvent.ownerOf] at how2; subst how2
        have hcomm2 := committedPendingIds_filterOwner_mem k ep comm hk hmemC
        obtain ⟨e, he2, hec⟩ := hex2.covers_committed_pending c hcomm2
        exact ⟨e, (mem_mergeSeq_iff hComp seq1 seq2 e).mpr (Or.inr he2), hec⟩
  · dsimp only [seqG]
    rw [filter_mergeSeq_left hComp ow1 ow2 hne seq1 seq2 hSeq1Owner hSeq2Owner,
        filter_mergeSeq_right hComp ow1 ow2 hne seq1 seq2 hSeq1Owner hSeq2Owner]
    exact ⟨hsp1, hsp2⟩

/-! ============================================================================
    5. Legal History Projection under `RefinementJudgment` & Progress under Fairness
    ============================================================================ -/

/-- Step-by-step legal history execution relation for a `LayerSystem` under
    environment assumption `A` and legal domain guard `domGuard`, covering
    visible calls, internal silent steps, and durable crash/recovery cuts. -/
inductive LegalHistoryStep
    {u : CostUnit} {Cost S I O E Eff F D Ack Out Env : Type}
    (profile : ContractProfile)
    (sys : LayerSystem u Cost S I O E Eff F D Ack Out)
    (A : EnvAssumption Env Eff I)
    (env : Env)
    (domGuard : S → I → Prop) :
    S → List Eff → History I (Outcome O E) → S → List Eff → Prop where
  | nil {s : S} {eh : List Eff} :
      sys.contract.inv s →
      LegalHistoryStep profile sys A env domGuard s eh [] s eh
  | call {s s' sFinal : S} {eh effs ehFinal : List Eff} {hRest : History I (Outcome O E)}
      {cid : CallId} {cl : ClientId} {ow : OwnerId} {i : I} {out : Outcome O E} :
      sys.contract.inv s →
      A.pred env eh i →
      domGuard s i →
      sys.contract.step s i s' out effs →
      LegalHistoryStep profile sys A env domGuard s' (eh ++ effs) hRest sFinal ehFinal →
      LegalHistoryStep profile sys A env domGuard s eh
        (.invoke cid cl ow i :: .respond cid cl ow out :: hRest) sFinal ehFinal
  | silent {s s' sFinal : S} {eh ehFinal : List Eff} {h : History I (Outcome O E)} :
      sys.contract.inv s →
      sys.silent s s' →
      LegalHistoryStep profile sys A env domGuard s' eh h sFinal ehFinal →
      LegalHistoryStep profile sys A env domGuard s eh h sFinal ehFinal
  | crashRecover {s sFinal : S} {d : D} {eh ehFinal : List Eff}
      {hRest : History I (Outcome O E)} {ep : Nat} {ow : OwnerId} :
      profile.hasDurability = true →
      sys.contract.inv s →
      sys.durable.crashCut s d →
      LegalHistoryStep profile sys A env domGuard (sys.durable.recover d) eh hRest sFinal ehFinal →
      LegalHistoryStep profile sys A env domGuard s eh
        (.crashCut ep ow [] :: .recover ep ow [] :: hRest) sFinal ehFinal

/-- Legal projection preservation under `RefinementJudgment`:
    every legal concrete history `hC` of `impl` (including calls, bounded silent
    steps, and durable crash/recovery cuts) projects via `projectHistory π hC`
    to a legal abstract history of `spec` with projected effect trace
    `π.projectEffs ehFinal` and related end states `R scFinal saFinal`. -/
theorem legalHistory_refinement_preserves
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile}
    {R : Sc → Sa → Prop}
    {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {A_abs : EnvAssumption Env EffA I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b : CostBridge impl.costAlg spec.costAlg}
    (hj : RefinementJudgment profile R π A impl spec b)
    (hspecInv : InvPreserved spec.contract)
    (hdomCompat : ∀ sc sa i, R sc sa → impl.contract.inv sc → spec.contract.inv sa →
      impl.contract.dom sc i → spec.contract.dom sa i)
    (hdisch : ∀ env eh i, A.pred env eh i → A_abs.pred env (π.projectEffs eh) i)
    {env : Env} {sc scFinal : Sc} {sa : Sa} {eh ehFinal : List EffC}
    {hC : History I (Outcome OC EC)}
    (hR : R sc sa) (hsInv : spec.contract.inv sa)
    (hleg : LegalHistoryStep profile impl A env impl.contract.dom sc eh hC scFinal ehFinal) :
    ∃ saFinal,
      R scFinal saFinal ∧
      LegalHistoryStep profile spec A_abs env spec.contract.dom
        sa (π.projectEffs eh) (projectHistory π hC) saFinal (π.projectEffs ehFinal) := by
  induction hleg generalizing sa with
  | nil _ =>
    exact ⟨sa, hR, LegalHistoryStep.nil hsInv⟩
  | @call sc sc' scFinal eh effs ehFinal hRest cid cl ow i outC hcInv hA hdomC hstep _ ih =>
    have hdomA : spec.contract.dom sa i := hdomCompat sc sa i hR hcInv hsInv hdomC
    obtain ⟨sa', hstepA, hR'⟩ :=
      hj.step_sim rfl rfl env eh sc sa i sc' outC effs hA hR hcInv hsInv hdomA hstep
    have hsInv' : spec.contract.inv sa' :=
      hspecInv.2 sa i sa' (π.mapOutcome outC) (π.projectEffs effs) hsInv hdomA hstepA
    obtain ⟨saFinal, hRFin, hlegA⟩ := ih hR' hsInv'
    rw [ObsMap.projectEffs_append] at hlegA
    exact ⟨saFinal, hRFin,
      LegalHistoryStep.call hsInv (hdisch env eh i hA) hdomA hstepA hlegA⟩
  | @silent sc sc' scFinal eh ehFinal h hcInv hsil _ ih =>
    cases hhw : profile.hasHiddenWork with
    | false =>
      exact False.elim (hj.stutter_discipline hhw sc sc' hcInv hsil)
    | true =>
      obtain ⟨α, lt, Rrank, _, hiff, hsilLaw⟩ := (hj.stutter_law hhw).exists_rank
      obtain ⟨r, hr⟩ := (hiff sc sa).mp hR
      rcases hsilLaw r sc sa sc' hr hcInv hsInv hsil with
        ⟨r', _, hr'⟩ | ⟨sa', r', hsilA, hr'⟩
      · exact ih ((hiff sc' sa).mpr ⟨r', hr'⟩) hsInv
      · have hsInv' : spec.contract.inv sa' := spec.silent_inv sa sa' hsInv hsilA
        obtain ⟨saFinal, hRFin, hlegA⟩ := ih ((hiff sc' sa').mpr ⟨r', hr'⟩) hsInv'
        exact ⟨saFinal, hRFin, LegalHistoryStep.silent hsInv hsilA hlegA⟩
  | @crashRecover sc scFinal dC eh ehFinal hRest ep ow hdur hcInv hcut _ ih =>
    obtain ⟨dA, hcutA, _, hsInv', hR', _, _, _, _⟩ :=
      (hj.recovery_law hdur).recover_sim sc sa dC hR hcInv hsInv hcut
    obtain ⟨saFinal, hRFin, hlegA⟩ := ih hR' hsInv'
    exact ⟨saFinal, hRFin, LegalHistoryStep.crashRecover hdur hsInv hcutA hlegA⟩

/-- Scheduler step action distinguishing internal work, visible dispatch, and stalling. -/
inductive SchedAction where
  | internalStep
  | dispatchCall
  | stall
  deriving DecidableEq, BEq, Repr

/-- Explicit fairness & environment assumption for progress (NEVER hidden inside safety!).
    Requires BOTH:
    1. Scheduler weak fairness: internal work and visible call dispatch are each offered
       infinitely often (the scheduler does not permanently stall a pending call).
    2. Admissible legal call environment: `A.pred` and abstract `spec.contract.dom` hold. -/
structure FairnessAssumption (Env Eff S I : Type)
    (A : EnvAssumption Env Eff I) (domA : S → I → Prop) where
  sched         : Nat → SchedAction
  fair_internal : ∀ t, ∃ t', t ≤ t' ∧ sched t' = .internalStep
  fair_dispatch : ∀ t, ∃ t', t ≤ t' ∧ sched t' = .dispatchCall
  env           : Env
  eh            : List Eff
  sa            : S
  input         : I
  env_ok        : A.pred env eh input
  dom_ok        : domA sa input

/-- Liveness predicate: from concrete state `sc` with pending call `(cid, cl, ow, i)`,
    for EVERY `sched`-driven concrete trace `f : Nat → Sc` starting at `sc` (taking
    an `impl.silent` transition whenever `sched t = .internalStep` and one is enabled,
    and stuttering in place otherwise), there exist finite schedule times `tQ ≤ tResp`
    such that `f tQ` is quiescent and `sched` dispatches the call at `tResp`, producing
    a correlated response matching `spec` via `π`. -/
def EventualResponse
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    (R : Sc → Sa → Prop)
    (π : ObsMap OC EC EffC OA EA EffA)
    (impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out)
    (spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out)
    (sched : Nat → SchedAction)
    (sc : Sc) (sa : Sa) (i : I) : Prop :=
  ∀ (f : Nat → Sc),
    f 0 = sc →
    (∀ t,
      (sched t = .internalStep ∧ impl.silent (f t) (f (t + 1))) ∨
      ((sched t ≠ .internalStep ∨ ∀ s', ¬ impl.silent (f t) s') ∧ f (t + 1) = f t)) →
    ∃ (tQ tResp : Nat) (scNext : Sc) (saNext : Sa) (outC : Outcome OC EC) (effsC : List EffC),
      tQ ≤ tResp ∧
      sched tResp = .dispatchCall ∧
      impl.contract.inv (f tQ) ∧
      R (f tQ) sa ∧
      (∀ sc'', ¬ impl.silent (f tQ) sc'') ∧
      impl.contract.step (f tQ) i scNext outC effsC ∧
      spec.contract.step sa i saNext (π.mapOutcome outC) (π.projectEffs effsC) ∧
      R scNext saNext

/-- Progress theorem under explicit `FairnessAssumption`:
    combining `RefinementJudgment` (`WFStutter` / `stutter_discipline`), `TotalOnDomain`,
    and explicit `FairnessAssumption` (`fair_internal` + `fair_dispatch`) proves
    `EventualResponse` universally over all `fair.sched`-driven concrete traces. -/
theorem progress_under_fairness
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out Env : Type}
    {profile : ContractProfile}
    {R : Sc → Sa → Prop}
    {π : ObsMap OC EC EffC OA EA EffA}
    {A : EnvAssumption Env EffC I}
    {impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out}
    {spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out}
    {b : CostBridge impl.costAlg spec.costAlg}
    (hj : RefinementJudgment profile R π A impl spec b)
    (hnoSpec : ∀ sa sa', ¬ spec.silent sa sa')
    (htot : TotalOnDomain impl.contract)
    (fair : FairnessAssumption Env EffC Sa I A spec.contract.dom)
    {sc : Sc} (hR : R sc fair.sa)
    (hcInv : impl.contract.inv sc) (hsInv : spec.contract.inv fair.sa) :
    EventualResponse R π impl spec fair.sched sc fair.sa fair.input := by
  intro f hf0 htrace
  have hquiesc : ∃ tQ,
      impl.contract.inv (f tQ) ∧ R (f tQ) fair.sa ∧ ∀ sc'', ¬ impl.silent (f tQ) sc'' := by
    cases hhw : profile.hasHiddenWork with
    | false =>
      refine ⟨0, hf0 ▸ hcInv, hf0 ▸ hR, ?_⟩
      intro sc''
      exact hj.stutter_discipline hhw (f 0) sc'' (hf0 ▸ hcInv)
    | true =>
      obtain ⟨α, lt, Rrank, wf, hiff, hsil⟩ := (hj.stutter_law hhw).exists_rank
      obtain ⟨r0, hr0⟩ := (hiff (f 0) fair.sa).mp (hf0 ▸ hR)
      have hfirst : ∀ d u, fair.sched (u + d) = .internalStep →
          ∃ t', u ≤ t' ∧ fair.sched t' = .internalStep ∧
            ∀ m, u ≤ m → m < t' → fair.sched m ≠ .internalStep := by
        intro d
        induction d with
        | zero =>
          intro u hu
          exact ⟨u, Nat.le_refl u, by simpa using hu, fun m h1 h2 => by omega⟩
        | succ d' ih =>
          intro u hu
          by_cases hnow : fair.sched u = .internalStep
          · exact ⟨u, Nat.le_refl u, hnow, fun m h1 h2 => by omega⟩
          · have hu' : fair.sched ((u + 1) + d') = .internalStep := by
              have hidx : (u + 1) + d' = u + (d' + 1) := by omega
              rw [hidx]; exact hu
            obtain ⟨t', hle', hst', hmin'⟩ := ih (u + 1) hu'
            refine ⟨t', by omega, hst', fun m hm1 hm2 => ?_⟩
            rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
            · exact hnow
            · exact hmin' m hlt hm2
      suffices ∀ (r : α) (t : Nat), Rrank r (f t) fair.sa → impl.contract.inv (f t) →
          ∃ tQ, impl.contract.inv (f tQ) ∧ R (f tQ) fair.sa ∧
            ∀ sc'', ¬ impl.silent (f tQ) sc'' by
        exact this r0 0 hr0 (hf0 ▸ hcInv)
      intro r
      refine wf.induction
        (C := fun x => ∀ t, Rrank x (f t) fair.sa → impl.contract.inv (f t) →
          ∃ tQ, impl.contract.inv (f tQ) ∧ R (f tQ) fair.sa ∧
            ∀ sc'', ¬ impl.silent (f tQ) sc'') r ?_
      intro x ih t hrx hinvt
      obtain ⟨tMax, hleMax, hschedMax⟩ := fair.fair_internal t
      have hschedSum : fair.sched (t + (tMax - t)) = .internalStep := by
        have hidx : t + (tMax - t) = tMax := by omega
        rwa [hidx]
      obtain ⟨t', hle', hst', hmin'⟩ := hfirst (tMax - t) t hschedSum
      have hstay : ∀ k, t + k ≤ t' → f (t + k) = f t := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k' ihk =>
          intro hle
          have heqk : f (t + k') = f t := ihk (by omega)
          have hne : fair.sched (t + k') ≠ .internalStep := hmin' (t + k') (by omega) (by omega)
          rcases htrace (t + k') with ⟨hact, _⟩ | ⟨_, hhold⟩
          · exact False.elim (hne hact)
          · exact hhold.trans heqk
      have hft' : f t' = f t := by
        have h := hstay (t' - t) (by omega)
        have hidx : t + (t' - t) = t' := by omega
        rwa [hidx] at h
      have hr' : Rrank x (f t') fair.sa := hft'.symm ▸ hrx
      have hinvt' : impl.contract.inv (f t') := hft'.symm ▸ hinvt
      rcases htrace t' with ⟨_, hsilStep⟩ | ⟨hcond, _⟩
      · rcases hsil x (f t') fair.sa (f (t' + 1)) hr' hinvt' hsInv hsilStep with
          ⟨r', hlt, hRr'⟩ | ⟨sa', _, hsilA, _⟩
        · exact ih r' hlt (t' + 1) hRr' (impl.silent_inv (f t') (f (t' + 1)) hinvt' hsilStep)
        · exact False.elim (hnoSpec fair.sa sa' hsilA)
      · rcases hcond with hne | hdone
        · exact False.elim (hne hst')
        · exact ⟨t', hinvt', (hiff (f t') fair.sa).mpr ⟨x, hr'⟩, hdone⟩
  obtain ⟨tQ, hqInv, hqR, hqDone⟩ := hquiesc
  have hdomC : impl.contract.dom (f tQ) fair.input :=
    hj.dom_preserve rfl fair.env fair.eh (f tQ) fair.sa fair.input
      fair.env_ok hqR hqInv hsInv fair.dom_ok
  obtain ⟨scNext, outC, effsC, hstepC⟩ := htot (f tQ) fair.input hqInv hdomC
  obtain ⟨saNext, hstepA, hRNext⟩ :=
    hj.step_sim rfl rfl fair.env fair.eh (f tQ) fair.sa fair.input scNext outC effsC
      fair.env_ok hqR hqInv hsInv fair.dom_ok hstepC
  obtain ⟨tResp, hleResp, hdisp⟩ := fair.fair_dispatch tQ
  exact ⟨tQ, tResp, scNext, saNext, outC, effsC, hleResp, hdisp, hqInv, hqR, hqDone,
    hstepC, hstepA, hRNext⟩

/-- Safety-vs-Liveness separation theorem:
    even when `RefinementJudgment` and `TotalOnDomain` hold unconditionally, an unfair
    always-stalling scheduler (`fun _ => .stall`) preserves every safety invariant yet
    strictly refutes `EventualResponse` — proving fairness is never hidden in safety. -/
theorem safety_does_not_imply_liveness
    {uC uA : CostUnit} {CostC CostA Sc Sa I OC EC EffC OA EA EffA F DC DA Ack Out : Type}
    (R : Sc → Sa → Prop)
    (π : ObsMap OC EC EffC OA EA EffA)
    (impl : LayerSystem uC CostC Sc I OC EC EffC F DC Ack Out)
    (spec : LayerSystem uA CostA Sa I OA EA EffA F DA Ack Out)
    (sc : Sc) (sa : Sa) (i : I) :
    ¬ EventualResponse R π impl spec (fun _ => .stall) sc sa i := by
  intro hev
  obtain ⟨_, _, _, _, _, _, _, hdisp, _⟩ :=
    hev (fun _ => sc) rfl (fun _ => Or.inr ⟨Or.inl (fun h => by cases h), rfl⟩)
  cases hdisp

/-! ============================================================================
    6. Disjoint-Owner Product Contract & Disjoint Effect Channels
    ============================================================================ -/

/-- Effect-channel disjointness between two owner effect projections:
    no concrete effect event is visible on both channels simultaneously. -/
def DisjointEffectChannels {Eff E1 E2 : Type}
    (proj1 : Eff → Option E1) (proj2 : Eff → Option E2) : Prop :=
  ∀ e, ¬ ((proj1 e).isSome ∧ (proj2 e).isSome)

/-- Disjoint-owner product contract on product state `S1 × S2` with tagged inputs
    `Sum I1 I2`, tagged outcomes, and disjoint effect channels `Sum Eff1 Eff2`. -/
def DisjointOwnerProduct {S1 S2 I1 I2 O1 O2 E1 E2 Eff1 Eff2 : Type}
    (c1 : TransitionContract S1 I1 O1 E1 Eff1)
    (c2 : TransitionContract S2 I2 O2 E2 Eff2) :
    TransitionContract (S1 × S2) (Sum I1 I2) (Sum O1 O2) (Sum E1 E2) (Sum Eff1 Eff2) where
  init   := fun s => c1.init s.1 ∧ c2.init s.2
  dom    := fun s i => match i with | .inl i1 => c1.dom s.1 i1 | .inr i2 => c2.dom s.2 i2
  accept := fun s i => match i with | .inl i1 => c1.accept s.1 i1 | .inr i2 => c2.accept s.2 i2
  inv    := fun s => c1.inv s.1 ∧ c2.inv s.2
  step   := fun s i s' out effs =>
    match i with
    | .inl i1 =>
      s'.2 = s.2 ∧
      ∃ o1 e1s,
        out = (match o1 with | .ok v => .ok (.inl v) | .reject e => .reject (.inl e)) ∧
        effs = e1s.map Sum.inl ∧
        c1.step s.1 i1 s'.1 o1 e1s
    | .inr i2 =>
      s'.1 = s.1 ∧
      ∃ o2 e2s,
        out = (match o2 with | .ok v => .ok (.inr v) | .reject e => .reject (.inr e)) ∧
        effs = e2s.map Sum.inr ∧
        c2.step s.2 i2 s'.2 o2 e2s

/-- Stateful sequential execution witness of a `SeqHistory` against a `TransitionContract`. -/
inductive SeqExecFrom {S I O E Eff : Type} (c : TransitionContract S I O E Eff) :
    S → SeqHistory I (Outcome O E) → S → Prop where
  | nil {s : S} : c.inv s → SeqExecFrom c s [] s
  | cons {s s' sFin : S} {call : SeqCall I (Outcome O E)}
      {rest : SeqHistory I (Outcome O E)} (effs : List Eff) :
      c.inv s → c.dom s call.op → c.step s call.op s' call.res effs →
      SeqExecFrom c s' rest sFin →
      SeqExecFrom c s (call :: rest) sFin

/-- Lift owner-1 calls into the tagged product call type. -/
def liftSeqCallLeft {I1 I2 O1 O2 E1 E2 : Type}
    (c : SeqCall I1 (Outcome O1 E1)) :
    SeqCall (Sum I1 I2) (Outcome (Sum O1 O2) (Sum E1 E2)) where
  callId := c.callId
  client := c.client
  owner  := c.owner
  op     := .inl c.op
  res    := match c.res with | .ok v => .ok (.inl v) | .reject e => .reject (.inl e)

/-- Lift owner-2 calls into the tagged product call type. -/
def liftSeqCallRight {I1 I2 O1 O2 E1 E2 : Type}
    (c : SeqCall I2 (Outcome O2 E2)) :
    SeqCall (Sum I1 I2) (Outcome (Sum O1 O2) (Sum E1 E2)) where
  callId := c.callId
  client := c.client
  owner  := c.owner
  op     := .inr c.op
  res    := match c.res with | .ok v => .ok (.inr v) | .reject e => .reject (.inr e)

/-- `DisjointOwnerProduct` structurally satisfies `DisjointEffectChannels` on
    `Sum.inl` / `Sum.inr` effect projections. -/
theorem disjointOwnerProduct_channels_disjoint {Eff1 Eff2 : Type} :
    DisjointEffectChannels
      (fun e : Sum Eff1 Eff2 => match e with | .inl x => some x | .inr _ => none)
      (fun e : Sum Eff1 Eff2 => match e with | .inl _ => none | .inr y => some y) := by
  intro e ⟨h1, h2⟩
  cases e <;> simp at h1 h2

/-- Frame independence of `DisjointOwnerProduct`: owner 1 steps preserve owner 2's
    state and emit zero owner 2 effects, and symmetrically for owner 2. -/
theorem disjointOwnerProduct_frame_independent {S1 S2 I1 I2 O1 O2 E1 E2 Eff1 Eff2 : Type}
    (c1 : TransitionContract S1 I1 O1 E1 Eff1)
    (c2 : TransitionContract S2 I2 O2 E2 Eff2) :
    (∀ s i1 s' out effs,
      (DisjointOwnerProduct c1 c2).step s (.inl i1) s' out effs →
      s'.2 = s.2 ∧ effs.filterMap (fun e => match e with | .inr y => some y | .inl _ => none) = []) ∧
    (∀ s i2 s' out effs,
      (DisjointOwnerProduct c1 c2).step s (.inr i2) s' out effs →
      s'.1 = s.1 ∧ effs.filterMap (fun e => match e with | .inl x => some x | .inr _ => none) = []) := by
  constructor
  · intro s i1 s' out effs ⟨hs2, _, e1s, _, heffs, _⟩
    refine ⟨hs2, ?_⟩
    subst heffs
    induction e1s with
    | nil => rfl
    | cons x xs _ => simp
  · intro s i2 s' out effs ⟨hs1, _, e2s, _, heffs, _⟩
    refine ⟨hs1, ?_⟩
    subst heffs
    induction e2s with
    | nil => rfl
    | cons y ys _ => simp

/-- Stateful interleaving theorem: ANY interleaving `seq` whose `ow1`-projection
    equals `seq1.map liftSeqCallLeft` (legal for stateful `c1`) and whose `ow2`-projection
    equals `seq2.map liftSeqCallRight` (legal for stateful `c2`) is a legal stateful
    execution of `DisjointOwnerProduct c1 c2` without interference! -/
theorem disjoint_product_exec_interleave
    {S1 S2 I1 I2 O1 O2 E1 E2 Eff1 Eff2 : Type}
    {c1 : TransitionContract S1 I1 O1 E1 Eff1}
    {c2 : TransitionContract S2 I2 O2 E2 Eff2}
    {ow1 ow2 : OwnerId} (hne : ow1 ≠ ow2) :
    ∀ (seq : SeqHistory (Sum I1 I2) (Outcome (Sum O1 O2) (Sum E1 E2)))
      {seq1 : SeqHistory I1 (Outcome O1 E1)} {seq2 : SeqHistory I2 (Outcome O2 E2)}
      {s1_0 s1Fin : S1} {s2_0 s2Fin : S2},
      (∀ e ∈ seq, e.owner = ow1 ∨ e.owner = ow2) →
      seq.filter (fun e => e.owner == ow1) = seq1.map liftSeqCallLeft →
      seq.filter (fun e => e.owner == ow2) = seq2.map liftSeqCallRight →
      SeqExecFrom c1 s1_0 seq1 s1Fin →
      SeqExecFrom c2 s2_0 seq2 s2Fin →
      SeqExecFrom (DisjointOwnerProduct c1 c2) (s1_0, s2_0) seq (s1Fin, s2Fin)
  | [], seq1, seq2, s1_0, s1Fin, s2_0, s2Fin, _, hf1, hf2, he1, he2 => by
    cases seq1 with
    | cons _ _ => simp at hf1
    | nil =>
      cases seq2 with
      | cons _ _ => simp at hf2
      | nil =>
        cases he1 with
        | nil hi1 =>
          cases he2 with
          | nil hi2 => exact SeqExecFrom.nil ⟨hi1, hi2⟩
  | call :: rest, seq1, seq2, s1_0, s1Fin, s2_0, s2Fin, hpart, hf1, hf2, he1, he2 => by
    rcases hpart call (List.Mem.head _) with how1 | how2
    · have hne2 : (call.owner == ow2) = false := by rw [how1]; exact beq_false_of_ne hne
      simp only [List.filter_cons, how1, beq_self_eq_true, ↓reduceIte] at hf1
      simp only [List.filter_cons, hne2, Bool.false_eq_true, ↓reduceIte] at hf2
      cases seq1 with
      | nil => simp at hf1
      | cons c1call r1 =>
        simp only [List.map_cons, List.cons.injEq] at hf1
        rcases hf1 with ⟨hcallEq, hr1Eq⟩
        cases he1 with
        | @cons _ s1' _ _ _ eff1 hi1 hdom1 hstep1 he1' =>
          have hi2 : c2.inv s2_0 := by
            cases he2 with
            | nil h => exact h
            | cons _ h _ _ _ => exact h
          have htail := disjoint_product_exec_interleave hne rest
            (fun e he => hpart e (List.Mem.tail _ he)) hr1Eq hf2 he1' he2
          refine SeqExecFrom.cons (eff1.map Sum.inl) ⟨hi1, hi2⟩ ?_ ?_ htail
          · rw [hcallEq]; exact hdom1
          · rw [hcallEq]
            exact ⟨rfl, c1call.res, eff1, rfl, rfl, hstep1⟩
    · have hne1 : (call.owner == ow1) = false := by rw [how2]; exact beq_false_of_ne (Ne.symm hne)
      simp only [List.filter_cons, hne1, Bool.false_eq_true, ↓reduceIte] at hf1
      simp only [List.filter_cons, how2, beq_self_eq_true, ↓reduceIte] at hf2
      cases seq2 with
      | nil => simp at hf2
      | cons c2call r2 =>
        simp only [List.map_cons, List.cons.injEq] at hf2
        rcases hf2 with ⟨hcallEq, hr2Eq⟩
        cases he2 with
        | @cons _ s2' _ _ _ eff2 hi2 hdom2 hstep2 he2' =>
          have hi1 : c1.inv s1_0 := by
            cases he1 with
            | nil h => exact h
            | cons _ h _ _ _ => exact h
          have htail := disjoint_product_exec_interleave hne rest
            (fun e he => hpart e (List.Mem.tail _ he)) hf1 hr2Eq he1 he2'
          refine SeqExecFrom.cons (eff2.map Sum.inr) ⟨hi1, hi2⟩ ?_ ?_ htail
          · rw [hcallEq]; exact hdom2
          · rw [hcallEq]
            exact ⟨rfl, c2call.res, eff2, rfl, rfl, hstep2⟩

/-- Flagship Stateful Disjoint-Owner Locality Theorem:
    composing two concurrent stateful owners `c1` (`ow1`) and `c2` (`ow2`, `ow1 ≠ ow2`)
    with disjoint state and effect frames (`DisjointOwnerProduct c1 c2`) preserves
    linearizable histories without interference! -/
theorem disjoint_product_preserves_linearizable
    {S1 S2 I1 I2 O1 O2 E1 E2 Eff1 Eff2 : Type}
    {c1 : TransitionContract S1 I1 O1 E1 Eff1}
    {c2 : TransitionContract S2 I2 O2 E2 Eff2}
    {ow1 ow2 : OwnerId} (hne : ow1 ≠ ow2)
    {s1_0 : S1} {s2_0 : S2}
    {h : History (Sum I1 I2) (Outcome (Sum O1 O2) (Sum E1 E2))}
    (hw : WellFormedHistory h)
    (hpart : ∀ ev ∈ h, ev.ownerOf = ow1 ∨ ev.ownerOf = ow2)
    (hlin1 : HistoryLinearizable
      (fun seq => ∃ seq1 s1Fin, seq = seq1.map liftSeqCallLeft ∧ SeqExecFrom c1 s1_0 seq1 s1Fin)
      (filterOwner ow1 h))
    (hlin2 : HistoryLinearizable
      (fun seq => ∃ seq2 s2Fin, seq = seq2.map liftSeqCallRight ∧ SeqExecFrom c2 s2_0 seq2 s2Fin)
      (filterOwner ow2 h)) :
    HistoryLinearizable
      (fun seq => ∃ sFin, SeqExecFrom (DisjointOwnerProduct c1 c2) (s1_0, s2_0) seq sFin) h := by
  obtain ⟨hw', hComp, seq, hex, ⟨⟨seq1, s1Fin, hseq1, hexec1⟩, ⟨seq2, s2Fin, hseq2, hexec2⟩⟩⟩ :=
    disjoint_owner_locality hne hw hpart hlin1 hlin2
  have hpartSeq : ∀ e ∈ seq, e.owner = ow1 ∨ e.owner = ow2 := by
    intro e hem
    obtain ⟨i, _, _, hi, _⟩ := hex.seq_sound e hem
    obtain ⟨suf, hEq, hSuf⟩ := hex.extends_h
    have hiH : i < h.length := by
      rcases Nat.lt_or_ge i h.length with hlt | hge
      · exact hlt
      · rw [hEq, List.getElem?_append_right hge] at hi
        obtain ⟨_, _, _, _, hcontra⟩ := hSuf _ (List.mem_of_getElem? hi)
        cases hcontra
    rw [hEq, List.getElem?_append_left hiH] at hi
    simpa [HistoryEvent.ownerOf] using hpart _ (List.mem_of_getElem? hi)
  exact ⟨hw', hComp, seq, hex, (s1Fin, s2Fin),
    disjoint_product_exec_interleave hne seq hpartSeq hseq1 hseq2 hexec1 hexec2⟩

end WrelaCore.Refinement
