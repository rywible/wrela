/-
  FamilyIRSpecLib: Target-independent broad program family in unmodified `WrelaIR`.

  Design invariants:
  - ZERO target ISA imports (must NOT import `WrelaCore.Isa.Rv64` or `WrelaTargets.Isa.Wasm`).
  - Imports ONLY target-independent `WrelaCore.*` and `WrelaIR`.
  - Expresses seven distinct program families directly in unmodified `WrelaIR`:
      1. `stableFilterIR`        : stable order-preserving word filter
      2. `canonicalUtf8IR`       : RFC 3629 canonical UTF-8 byte-sequence validator
      3. `treeFoldIR`            : bounded structural tree fold over canonical preorder encodings
      4. `keyedRunningSumIR`     : keyed DBSP-style running sum over bounded keyed deltas
      5. `finiteDistFairBitsIR`  : exact realizable dyadic distribution over 3 fair entropy bits
      6. `seqCounterIR`          : explicitly sequential bounded counter (NOT a concurrency proof)
      7. `secretAuctionIR`       : sealed-bid secret auction with branchless bid updates and
                                   an explicit declassifying release policy (`DeclassifyingNI`)
  - Includes target-independent negative checked refutations (`¬ ...`) for overlong/surrogate/
    out-of-range UTF-8, pre-close auction disclosure, secret-dependent branch observations,
    wrong probability weights with identical support, unrealizable uniform thirds on fair bits,
    and approximation bound violations (`ApproxSpec`).
  - Zero `sorry`, zero custom axioms, zero `native_decide` / `bv_decide` / `unsafe` /
    `partial` / `implemented_by` / `Float`.
-/
import WrelaCore.Semantics
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.BoundedValues
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Core.TracesAndDist
import WrelaIR

set_option genCtorIdx false

namespace FamilyIRSpecLib

open WrelaCore.Semantics
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.TracesAndDist
open WrelaIR

/-! ============================================================================
    0. Shared Target-Independent Evaluation & BitVec Helpers
    ============================================================================ -/

@[simp] private theorem ir_slots_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).slots = st.slots := by cases b <;> rfl
@[simp] private theorem ir_inMem_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).inMem = st.inMem := by cases b <;> rfl
@[simp] private theorem ir_effects_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).effects = st.effects := by cases b <;> rfl
@[simp] private theorem ir_outMem_writeBuf_scratch (st : IRState) (k : Nat) (v : U64) :
    (st.writeBuf .scratchBuf k v).outMem = st.outMem := rfl
@[simp] private theorem ir_scratchMem_writeBuf_out (st : IRState) (k : Nat) (v : U64) :
    (st.writeBuf .outBuf k v).scratchMem = st.scratchMem := rfl
@[simp] private theorem ir_outMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).outMem = st.outMem := rfl
@[simp] private theorem ir_inMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).inMem = st.inMem := rfl
@[simp] private theorem ir_scratchMem_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).scratchMem = st.scratchMem := rfl
@[simp] private theorem ir_effects_setSlot (st : IRState) (s : Slot) (v : U64) :
    (st.setSlot s v).effects = st.effects := rfl
@[simp] private theorem ir_slots_pushEffect (st : IRState) (e : EffectRecord) :
    (st.pushEffect e).slots = st.slots := rfl
@[simp] private theorem ir_outMem_pushEffect (st : IRState) (e : EffectRecord) :
    (st.pushEffect e).outMem = st.outMem := rfl
@[simp] private theorem ir_inMem_pushEffect (st : IRState) (e : EffectRecord) :
    (st.pushEffect e).inMem = st.inMem := rfl
@[simp] private theorem ir_effects_pushEffect (st : IRState) (e : EffectRecord) :
    (st.pushEffect e).effects = st.effects ++ [e] := rfl

@[simp] private theorem evalIRStmt_nop (m : IRMode) (st : IRState) :
    evalIRStmt m .nop st = .cont st := rfl
@[simp] private theorem evalIRStmt_seq (m : IRMode) (s1 s2 : IRStmt) (st : IRState) :
    evalIRStmt m (.seq s1 s2) st =
      match evalIRStmt m s1 st with
      | .cont st1 => evalIRStmt m s2 st1
      | .halted r => .halted r
      | .fault    => .fault := rfl
@[simp] private theorem evalIRStmt_assignConst (m : IRMode) (dst : Slot) (v : U64) (st : IRState) :
    evalIRStmt m (.assignConst dst v) st = .cont (st.setSlot dst v) := rfl
@[simp] private theorem evalIRStmt_assignMov (m : IRMode) (dst src : Slot) (st : IRState) :
    evalIRStmt m (.assignMov dst src) st = .cont (st.setSlot dst (st.slots src)) := rfl
@[simp] private theorem evalIRStmt_select (m : IRMode) (dst c t f : Slot) (st : IRState) :
    evalIRStmt m (.select dst c t f) st =
      .cont (st.setSlot dst (if st.slots c != 0#64 then st.slots t else st.slots f)) := rfl
@[simp] private theorem evalIRStmt_add (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .add l r) st = .cont (st.setSlot dst (st.slots l + st.slots r)) := rfl
@[simp] private theorem evalIRStmt_sub (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .sub l r) st = .cont (st.setSlot dst (st.slots l - st.slots r)) := rfl
@[simp] private theorem evalIRStmt_mul (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .mul l r) st = .cont (st.setSlot dst (st.slots l * st.slots r)) := rfl
@[simp] private theorem evalIRStmt_bitAnd (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .bitAnd l r) st = .cont (st.setSlot dst (st.slots l &&& st.slots r)) := rfl
@[simp] private theorem evalIRStmt_bitOr (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .bitOr l r) st = .cont (st.setSlot dst (st.slots l ||| st.slots r)) := rfl
@[simp] private theorem evalIRStmt_shl (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .shl l r) st =
      .cont (st.setSlot dst (st.slots l <<< ((st.slots r).toNat % 64))) := rfl
@[simp] private theorem evalIRStmt_shr (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .shr l r) st =
      .cont (st.setSlot dst (BitVec.ushiftRight (st.slots l) ((st.slots r).toNat % 64))) := rfl
@[simp] private theorem evalIRStmt_eq (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .eq l r) st =
      .cont (st.setSlot dst (if st.slots l == st.slots r then 1#64 else 0#64)) := rfl
@[simp] private theorem evalIRStmt_ne (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .ne l r) st =
      .cont (st.setSlot dst (if st.slots l != st.slots r then 1#64 else 0#64)) := rfl
@[simp] private theorem evalIRStmt_ult (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .ult l r) st =
      .cont (st.setSlot dst (if BitVec.ult (st.slots l) (st.slots r) then 1#64 else 0#64)) := rfl
@[simp] private theorem evalIRStmt_ule (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .ule l r) st =
      .cont (st.setSlot dst (if !BitVec.ult (st.slots r) (st.slots l) then 1#64 else 0#64)) := rfl
@[simp] private theorem evalIRStmt_ugt (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .ugt l r) st =
      .cont (st.setSlot dst (if BitVec.ult (st.slots r) (st.slots l) then 1#64 else 0#64)) := rfl
@[simp] private theorem evalIRStmt_uge (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .uge l r) st =
      .cont (st.setSlot dst (if !BitVec.ult (st.slots l) (st.slots r) then 1#64 else 0#64)) := rfl
@[simp] private theorem evalIRStmt_returnOk (m : IRMode) (v : Slot) (st : IRState) :
    evalIRStmt m (.returnOk v) st = .halted { status := 1#64, reply := st.slots v, state := st } := by
  cases m <;> rfl
@[simp] private theorem evalIRStmt_returnReject_machine (e : Slot) (st : IRState) :
    evalIRStmt .machine (.returnReject e) st =
      .halted { status := 0#64, reply := st.slots e, state := st } := rfl
@[simp] private theorem evalIRStmt_whileLoop (m : IRMode) (b : Nat) (c : Slot) (body : IRStmt) (st : IRState) :
    evalIRStmt m (.whileLoop b c body) st = evalWhileFuel (evalIRStmt m body) b c st := rfl

private theorem evalIRStmt_loadWord_ok (m : IRMode) (dst : Slot) (buf : IRMemBuf) (idx : Slot)
    (st : IRState) (hk : (st.slots idx).toNat < MAX_ARRAY_LEN) :
    evalIRStmt m (.loadWord dst buf idx) st =
      .cont (st.setSlot dst (st.readBuf buf (st.slots idx).toNat)) := by
  unfold evalIRStmt; simp [hk]

private theorem evalIRStmt_storeWord_ok (m : IRMode) (buf : IRWriteBuf) (idx val : Slot)
    (st : IRState) (hk : (st.slots idx).toNat < MAX_ARRAY_LEN) :
    evalIRStmt m (.storeWord buf idx val) st =
      .cont (st.writeBuf buf (st.slots idx).toNat (st.slots val)) := by
  unfold evalIRStmt; simp [hk]

private theorem evalIRStmt_ifThenElse_true (m : IRMode) (cond : Slot) (t e : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = true) :
    evalIRStmt m (.ifThenElse cond t e) st = evalIRStmt m t st := by
  simp only [evalIRStmt, hc, ↓reduceIte]

private theorem evalIRStmt_ifThenElse_false (m : IRMode) (cond : Slot) (t e : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = false) :
    evalIRStmt m (.ifThenElse cond t e) st = evalIRStmt m e st := by
  simp only [evalIRStmt, hc, Bool.false_eq_true, ↓reduceIte]

private theorem evalWhile_false (m : IRMode) (fuel : Nat) (cond : Slot) (body : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = false) :
    evalWhileFuel (evalIRStmt m body) fuel cond st = .cont st := by
  cases fuel <;> simp only [evalWhileFuel, hc, Bool.false_eq_true, ↓reduceIte]

private theorem evalWhile_true_succ (m : IRMode) (fuel : Nat) (cond : Slot) (body : IRStmt) (st : IRState)
    (hc : (st.slots cond != 0#64) = true) :
    evalWhileFuel (evalIRStmt m body) (fuel + 1) cond st =
      match evalIRStmt m body st with
      | .cont st1 => evalWhileFuel (evalIRStmt m body) fuel cond st1
      | .halted r => .halted r
      | .fault    => .fault := by
  simp only [evalWhileFuel, hc, ↓reduceIte]
  rfl

private theorem bv64_toNat_ofNat_lt {k : Nat} (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bv64_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_ofNat_lt ha, bv64_toNat_ofNat_lt (by omega),
      bv64_toNat_ofNat_lt (by omega)]
  have : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ult_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult
  rw [bv64_toNat_ofNat_lt ha, bv64_toNat_ofNat_lt hb]

private theorem bv64_ult_iff (a b : U64) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  unfold BitVec.ult; simp

private theorem bv64_ult_false_iff (a b : U64) : BitVec.ult a b = false ↔ b.toNat ≤ a.toNat := by
  unfold BitVec.ult; simp

private theorem bv64_shl1_ofNat {k : Nat} (hk : k < 2 ^ 63) :
    BitVec.ofNat 64 k <<< ((1#64 : U64).toNat % 64) = BitVec.ofNat 64 (2 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : 1 % 2 ^ 64 % 64 = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    xs.getD k d = xs[k]'hk := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

private theorem list_getD_append_right {α : Type} (xs ys : List α) (d : α) {k : Nat}
    (h : xs.length ≤ k) : (xs ++ ys).getD k d = ys.getD (k - xs.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem list_take_succ_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero => simp
      | succ k =>
          simp only [List.length_cons] at hi
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
          rw [ih (by omega)]

private theorem list_drop_eq_cons {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.drop i = xs[i]'hi :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x rest ih =>
      cases i with
      | zero => simp
      | succ k =>
          simp only [List.length_cons] at hi
          simp only [List.drop_succ_cons, List.getElem_cons_succ]
          exact ih (by omega)

private theorem readIROutWords_getD (st : IRState) (count k : Nat) (hk : k < count) :
    (readIROutWords st count).getD k 0#64 = st.outMem k := by
  have hlen : k < (readIROutWords st count).length := by simp [readIROutWords, hk]
  rw [list_getD_eq_getElem _ _ hlen]
  simp [readIROutWords]

/-- Canonical IR-level observed runner emitting `List IRObsEvent` for a machine `IRProg`. -/
noncomputable def familyIrObservedRun {I E : Type}
    (prog : IRProg)
    (encodeIn : I → U64 × U64 × U64 × U64)
    (decodeOut : U64 → U64 → Outcome U64 E) :
    ObservedRun (List U64) I U64 E EffectRecord (List IRObsEvent) :=
  fun st inp =>
    let (cmd, a0, a1, a2) := encodeIn inp
    match evalIRProgObs prog (IRInput.ofMachine st cmd a0 a1 a2) with
    | some (res, irObs) =>
        some (res.outWords, decodeOut res.status res.reply, res.effects, irObs.events)
    | none => none

/-! ============================================================================
    1. Program #1: `stableFilterIR` — Stable Order-Preserving Filter
    ============================================================================ -/

def FILTER_MAX_LEN : Nat := 32

/-- Mathematical specification of stable threshold filtering (`w >=u threshold`). -/
def filterSpec (threshold : U64) (xs : List U64) : List U64 :=
  xs.filter (fun w => !BitVec.ult w threshold)

/-- `WrelaIR` program implementing stable order-preserving filtering (`w >=u arg1`). -/
noncomputable def stableFilterIR : IRProg where
  name       := "stable_filter"
  mode       := .pure
  outWords   := FILTER_MAX_LEN
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 0#64
    , .assignConst 7 1#64
    , .assignBinOp 8 .ult 5 0
    , .whileLoop FILTER_MAX_LEN 8
        (.seqList
          [ .loadWord 9 .inBuf 5
          , .assignBinOp 10 .uge 9 1
          , .ifThenElse 10
              (.seqList [ .storeWord .outBuf 6 9, .assignBinOp 6 .add 6 7 ])
              .nop
          , .assignBinOp 5 .add 5 7
          , .assignBinOp 8 .ult 5 0
          ])
    , .returnOk 6
    ]

theorem stableFilterIR_wf : stableFilterIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

theorem filterSpec_sublist (threshold : U64) (xs : List U64) :
    (filterSpec threshold xs).Sublist xs :=
  List.filter_sublist

theorem filterSpec_mem_iff (threshold : U64) (xs : List U64) (w : U64) :
    w ∈ filterSpec threshold xs ↔ w ∈ xs ∧ threshold.toNat ≤ w.toNat := by
  simp [filterSpec, List.mem_filter, bv64_ult_false_iff]

theorem filterSpec_empty (threshold : U64) : filterSpec threshold [] = [] := rfl

theorem filterSpec_all_keep (xs : List U64) : filterSpec 0#64 xs = xs := by
  unfold filterSpec
  have h : ∀ w : U64, (!BitVec.ult w 0#64) = true := fun w => by
    have : BitVec.ult w 0#64 = false := (bv64_ult_false_iff w 0#64).mpr (Nat.zero_le _)
    simp [this]
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [h x, ih]

theorem filterSpec_all_drop (threshold : U64) (xs : List U64)
    (hdrop : ∀ w ∈ xs, w.toNat < threshold.toNat) :
    filterSpec threshold xs = [] := by
  unfold filterSpec
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      have hx : (!BitVec.ult x threshold) = false := by
        have hlt : BitVec.ult x threshold = true :=
          (bv64_ult_iff x threshold).mpr (hdrop x (List.Mem.head _))
        simp [hlt]
      simp [hx, ih (fun w hw => hdrop w (List.Mem.tail _ hw))]

private noncomputable def stableFilterBody : IRStmt :=
  .seqList
    [ .loadWord 9 .inBuf 5
    , .assignBinOp 10 .uge 9 1
    , .ifThenElse 10
        (.seqList [ .storeWord .outBuf 6 9, .assignBinOp 6 .add 6 7 ])
        .nop
    , .assignBinOp 5 .add 5 7
    , .assignBinOp 8 .ult 5 0
    ]

private theorem stableFilter_loop_spec (xs : List U64) (threshold : U64)
    (hlen : xs.length ≤ FILTER_MAX_LEN) :
    ∀ (fuel i : Nat) (st : IRState),
      xs.length - i ≤ fuel →
      i ≤ xs.length →
      st.slots 0 = BitVec.ofNat 64 xs.length →
      st.slots 1 = threshold →
      st.slots 5 = BitVec.ofNat 64 i →
      st.slots 6 = BitVec.ofNat 64 (filterSpec threshold (xs.take i)).length →
      st.slots 7 = 1#64 →
      st.slots 8 = (if i < xs.length then 1#64 else 0#64) →
      (∀ k, k < xs.length → st.inMem k = xs.getD k 0#64) →
      (∀ k, k < (filterSpec threshold (xs.take i)).length →
        st.outMem k = (filterSpec threshold (xs.take i)).getD k 0#64) →
      (∀ k, (filterSpec threshold (xs.take i)).length ≤ k → st.outMem k = 0#64) →
      st.effects = [] →
      ∃ st',
        evalWhileFuel (evalIRStmt .pure stableFilterBody) fuel 8 st = .cont st' ∧
        st'.slots 6 = BitVec.ofNat 64 (filterSpec threshold xs).length ∧
        (∀ k, k < (filterSpec threshold xs).length →
          st'.outMem k = (filterSpec threshold xs).getD k 0#64) ∧
        (∀ k, (filterSpec threshold xs).length ≤ k → st'.outMem k = 0#64) ∧
        st'.effects = []
  | 0, i, st, hfuel, hle, _, _, _, hs6, _, hs8, _, houtK, houtZ, heff => by
      have hiEq : i = xs.length := by omega
      subst hiEq
      rw [List.take_length] at hs6 houtK houtZ
      exact ⟨st, evalWhile_false .pure 0 8 _ st (by simp [hs8]), hs6, houtK, houtZ, heff⟩
  | fuel + 1, i, st, hfuel, hle, hs0, hs1, hs5, hs6, hs7, hs8, hin, houtK, houtZ, heff => by
      by_cases hlt : i < xs.length
      · have hcond : (st.slots 8 != 0#64) = true := by simp [hs8, hlt]
        rw [evalWhile_true_succ .pure fuel 8 _ st hcond]
        have hi_nat : (BitVec.ofNat 64 i).toNat = i :=
          bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega)
        let w : U64 := xs[i]'hlt
        have hinI : st.inMem i = w := by rw [hin i hlt, list_getD_eq_getElem xs 0#64 hlt]
        have hprevLenLe : (filterSpec threshold (xs.take i)).length ≤ i := by
          have h1 : (filterSpec threshold (xs.take i)).length ≤ (xs.take i).length :=
            List.length_filter_le _ _
          have h2 : (xs.take i).length = i := by simp [List.length_take, Nat.min_eq_left hle]
          omega
        have hp_nat : (BitVec.ofNat 64 (filterSpec threshold (xs.take i)).length).toNat =
            (filterSpec threshold (xs.take i)).length :=
          bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega)
        have htakeSucc : xs.take (i + 1) = xs.take i ++ [w] := list_take_succ_eq xs hlt
        have hfiltSucc : filterSpec threshold (xs.take (i + 1)) =
            filterSpec threshold (xs.take i) ++ (if !BitVec.ult w threshold then [w] else []) := by
          simp only [filterSpec, htakeSucc, List.filter_append, List.filter_cons, List.filter_nil]
        have hultNext : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 xs.length) =
            decide (i + 1 < xs.length) :=
          bv64_ult_ofNat (i + 1) xs.length
            (by unfold FILTER_MAX_LEN at hlen; omega) (by unfold FILTER_MAX_LEN at hlen; omega)
        cases hkeep : (!BitVec.ult w threshold) with
        | true =>
            have hbody : evalIRStmt .pure stableFilterBody st =
                .cont ((((((st.setSlot 9 w).setSlot 10 1#64).writeBuf .outBuf
                  (filterSpec threshold (xs.take i)).length w).setSlot
                  6 (BitVec.ofNat 64 ((filterSpec threshold (xs.take i)).length + 1))).setSlot
                  5 (BitVec.ofNat 64 (i + 1))).setSlot
                  8 (if i + 1 < xs.length then 1#64 else 0#64)) := by
              simp only [stableFilterBody, IRStmt.seqList, evalIRStmt_seq]
              rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs5, hi_nat]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)]
              simp only [IRState.readBuf, hs5, hi_nat, hinI, evalIRStmt_uge, IRState.setSlot_same,
                IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), hs1, hkeep, ↓reduceIte]
              rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
              simp only [evalIRStmt_seq]
              rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs6, hp_nat]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)]
              simp [hs6, hp_nat, hs7, hs5, hs0, bv64_ofNat_add, hultNext]
            rw [hbody]; dsimp only
            apply stableFilter_loop_spec xs threshold hlen fuel (i + 1) _ (by omega) (by omega)
            · simp [hs0]
            · simp [hs1]
            · simp
            · simp [hfiltSucc, hkeep]
            · simp [hs7]
            · simp
            · intro k hk; simpa using hin k hk
            · intro k hk
              simp only [hfiltSucc, hkeep, ↓reduceIte, List.length_append, List.length_singleton] at hk ⊢
              simp only [ir_outMem_setSlot, IRState.writeBuf]
              by_cases hkp : k = (filterSpec threshold (xs.take i)).length
              · subst hkp
                simp only [↓reduceIte]
                rw [list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
                simp
              · simp only [hkp, ↓reduceIte]
                have hklt : k < (filterSpec threshold (xs.take i)).length := by omega
                rw [houtK k hklt, list_getD_eq_getElem _ 0#64 hklt,
                    list_getD_eq_getElem _ 0#64 (by simp; omega),
                    List.getElem_append_left hklt]
            · intro k hk
              simp only [hfiltSucc, hkeep, ↓reduceIte, List.length_append, List.length_singleton] at hk
              simp only [ir_outMem_setSlot, IRState.writeBuf, show k ≠ (filterSpec threshold (xs.take i)).length by omega, ↓reduceIte]
              exact houtZ k (by omega)
            · simpa using heff
        | false =>
            have hbody : evalIRStmt .pure stableFilterBody st =
                .cont ((((st.setSlot 9 w).setSlot 10 0#64).setSlot
                  5 (BitVec.ofNat 64 (i + 1))).setSlot
                  8 (if i + 1 < xs.length then 1#64 else 0#64)) := by
              simp only [stableFilterBody, IRStmt.seqList, evalIRStmt_seq]
              rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs5, hi_nat]; unfold FILTER_MAX_LEN MAX_ARRAY_LEN at *; omega)]
              simp only [IRState.readBuf, hs5, hi_nat, hinI, evalIRStmt_uge, IRState.setSlot_same,
                IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), hs1, hkeep, Bool.false_eq_true, ↓reduceIte]
              rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
              simp [hs5, hs7, hs0, bv64_ofNat_add, hultNext]
            rw [hbody]; dsimp only
            apply stableFilter_loop_spec xs threshold hlen fuel (i + 1) _ (by omega) (by omega)
            · simp [hs0]
            · simp [hs1]
            · simp
            · simp [hfiltSucc, hkeep, hs6]
            · simp [hs7]
            · simp
            · intro k hk; simpa using hin k hk
            · intro k hk; simp only [hfiltSucc, hkeep, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hk ⊢
              exact houtK k hk
            · intro k hk; simp only [hfiltSucc, hkeep, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hk
              exact houtZ k hk
            · simpa using heff
      · have hiEq : i = xs.length := by omega
        subst hiEq
        rw [List.take_length] at hs6 houtK houtZ
        exact ⟨st, evalWhile_false .pure (fuel + 1) 8 _ st (by simp [hs8]), hs6, houtK, houtZ, heff⟩

/-- **Target-Independent Theorem #1 (`stableFilterIR_correct`)**. -/
theorem stableFilterIR_correct (xs : List U64) (threshold : U64)
    (hlen : xs.length ≤ FILTER_MAX_LEN) :
    ∃ res : IRResult,
      evalIRProg stableFilterIR (IRInput.ofPureArray xs threshold) = some res ∧
      res.status = 1#64 ∧
      res.reply = BitVec.ofNat 64 (filterSpec threshold xs).length ∧
      res.outWords.take (filterSpec threshold xs).length = filterSpec threshold xs ∧
      (∀ k, (filterSpec threshold xs).length ≤ k → k < FILTER_MAX_LEN →
        res.outWords.getD k 0#64 = 0#64) ∧
      res.effects = [] := by
  have hult0 : BitVec.ult 0#64 (BitVec.ofNat 64 xs.length) = decide (0 < xs.length) :=
    bv64_ult_ofNat 0 xs.length (by decide) (by unfold FILTER_MAX_LEN at hlen; omega)
  unfold evalIRProg
  have hinit0 : (initIRState (IRInput.ofPureArray xs threshold)).slots 0 = BitVec.ofNat 64 xs.length := rfl
  simp only [stableFilterIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst,
    evalIRStmt_ult, evalIRStmt_whileLoop, IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 6),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 5),
    hinit0, hult0, decide_eq_true_eq]
  let sInit : IRState :=
    ((((initIRState (IRInput.ofPureArray xs threshold)).setSlot 5 0#64).setSlot 6 0#64).setSlot
      7 1#64).setSlot 8 (if 0 < xs.length then 1#64 else 0#64)
  obtain ⟨st', hwhile, hs6, houtK, houtZ, heff⟩ :=
    stableFilter_loop_spec xs threshold hlen FILTER_MAX_LEN 0 sInit
      (by omega) (Nat.zero_le _)
      (by simp [sInit, initIRState, IRInput.ofPureArray])
      (by simp [sInit, initIRState, IRInput.ofPureArray])
      (by simp [sInit]) (by simp [sInit, filterSpec]) (by simp [sInit]) (by simp [sInit])
      (fun _ _ => rfl) (fun _ hk => by simp [filterSpec] at hk) (fun _ _ => rfl) rfl
  dsimp only [stableFilterBody, IRStmt.seqList] at hwhile
  rw [show ((((initIRState (IRInput.ofPureArray xs threshold)).setSlot 5 0#64).setSlot 6 0#64).setSlot
      7 1#64).setSlot 8 (if 0 < xs.length then 1#64 else 0#64) = sInit from rfl, hwhile]; dsimp only
  simp only [evalIRStmt_returnOk]
  have hflen : (filterSpec threshold xs).length ≤ FILTER_MAX_LEN :=
    Nat.le_trans (List.length_filter_le _ _) hlen
  refine ⟨_, rfl, rfl, hs6, ?_, ?_, heff⟩
  · apply List.ext_getElem
    · simp [readIROutWords, hflen]
    · intro k hk1 hk2
      simp only [List.getElem_take, readIROutWords, List.getElem_map, List.getElem_range]
      rw [houtK k hk2, list_getD_eq_getElem _ _ hk2]
  · intro k hge hlt
    rw [readIROutWords_getD st' FILTER_MAX_LEN k hlt]
    exact houtZ k hge

/-! ============================================================================
    2. Program #2: `canonicalUtf8IR` — RFC 3629 Canonical UTF-8 Validator
    ============================================================================ -/

def UTF8_MAX_LEN : Nat := 64

def isUtf8Cont (b : U64) : Bool :=
  !BitVec.ult b 0x80#64 && !BitVec.ult 0xBF#64 b

/-- Exact RFC 3629 canonical UTF-8 validity over byte-valued `U64` words. -/
noncomputable def validUtf8 : List U64 → Bool
  | [] => true
  | b0 :: rest =>
      if BitVec.ult b0 0x80#64 then
        validUtf8 rest
      else if !BitVec.ult b0 0xC2#64 && !BitVec.ult 0xDF#64 b0 then
        match rest with
        | b1 :: tail => isUtf8Cont b1 && validUtf8 tail
        | [] => false
      else if !BitVec.ult b0 0xE0#64 && !BitVec.ult 0xEF#64 b0 then
        match rest with
        | b1 :: b2 :: tail =>
            let lo := if b0 == 0xE0#64 then 0xA0#64 else 0x80#64
            let hi := if b0 == 0xED#64 then 0x9F#64 else 0xBF#64
            (!BitVec.ult b1 lo) && (!BitVec.ult hi b1) && isUtf8Cont b2 && validUtf8 tail
        | _ => false
      else if !BitVec.ult b0 0xF0#64 && !BitVec.ult 0xF4#64 b0 then
        match rest with
        | b1 :: b2 :: b3 :: tail =>
            let lo := if b0 == 0xF0#64 then 0x90#64 else 0x80#64
            let hi := if b0 == 0xF4#64 then 0x8F#64 else 0xBF#64
            (!BitVec.ult b1 lo) && (!BitVec.ult hi b1) && isUtf8Cont b2 && isUtf8Cont b3 && validUtf8 tail
        | _ => false
      else
        false

private noncomputable def irCheckRangeSlots (dst bSlot loSlot hiSlot tmpSlot : Slot) : IRStmt :=
  .seqList
    [ .assignBinOp dst .uge bSlot loSlot
    , .assignBinOp tmpSlot .ule bSlot hiSlot
    , .assignBinOp dst .bitAnd dst tmpSlot
    ]

private noncomputable def irCheckRangeConst (dst bSlot tmp1 tmp2 : Slot) (loVal hiVal : U64) : IRStmt :=
  .seqList
    [ .assignConst tmp1 loVal
    , .assignBinOp dst .uge bSlot tmp1
    , .assignConst tmp1 hiVal
    , .assignBinOp tmp2 .ule bSlot tmp1
    , .assignBinOp dst .bitAnd dst tmp2
    ]

private noncomputable def utf8Step2Body : IRStmt :=
  .seqList
    [ .assignBinOp 9 .add 5 2
    , .assignBinOp 10 .ult 9 0
    , .ifThenElse 10 .nop (.returnOk 1)
    , .loadWord 8 .inBuf 9
    , irCheckRangeSlots 10 8 3 4 11
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignConst 15 2#64
    , .assignBinOp 5 .add 5 15
    ]

private noncomputable def utf8Step3Body : IRStmt :=
  .seqList
    [ .assignConst 15 2#64
    , .assignBinOp 9 .add 5 15
    , .assignBinOp 10 .ult 9 0
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignBinOp 9 .add 5 2
    , .loadWord 8 .inBuf 9
    , .assignBinOp 9 .add 5 15
    , .loadWord 9 .inBuf 9
    , .assignMov 13 3
    , .assignConst 11 0xE0#64
    , .assignBinOp 12 .eq 7 11
    , .assignConst 11 0xA0#64
    , .select 13 12 11 13
    , .assignMov 14 4
    , .assignConst 11 0xED#64
    , .assignBinOp 12 .eq 7 11
    , .assignConst 11 0x9F#64
    , .select 14 12 11 14
    , irCheckRangeSlots 10 8 13 14 11
    , .ifThenElse 10 .nop (.returnOk 1)
    , irCheckRangeSlots 10 9 3 4 11
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignConst 15 3#64
    , .assignBinOp 5 .add 5 15
    ]

private noncomputable def utf8Step4Body : IRStmt :=
  .seqList
    [ .assignConst 15 3#64
    , .assignBinOp 9 .add 5 15
    , .assignBinOp 10 .ult 9 0
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignBinOp 9 .add 5 2
    , .loadWord 8 .inBuf 9
    , .assignMov 13 3
    , .assignConst 11 0xF0#64
    , .assignBinOp 12 .eq 7 11
    , .assignConst 11 0x90#64
    , .select 13 12 11 13
    , .assignMov 14 4
    , .assignConst 11 0xF4#64
    , .assignBinOp 12 .eq 7 11
    , .assignConst 11 0x8F#64
    , .select 14 12 11 14
    , irCheckRangeSlots 10 8 13 14 11
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignConst 15 2#64
    , .assignBinOp 9 .add 5 15
    , .loadWord 8 .inBuf 9
    , irCheckRangeSlots 10 8 3 4 11
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignConst 15 3#64
    , .assignBinOp 9 .add 5 15
    , .loadWord 8 .inBuf 9
    , irCheckRangeSlots 10 8 3 4 11
    , .ifThenElse 10 .nop (.returnOk 1)
    , .assignConst 15 4#64
    , .assignBinOp 5 .add 5 15
    ]

private noncomputable def utf8LoopBody : IRStmt :=
  .seqList
    [ .loadWord 7 .inBuf 5
    , .assignBinOp 10 .ult 7 3
    , .ifThenElse 10
        (.assignBinOp 5 .add 5 2)
        (.seqList
          [ irCheckRangeConst 10 7 11 12 0xC2#64 0xDF#64
          , .ifThenElse 10
              utf8Step2Body
              (.seqList
                [ irCheckRangeConst 10 7 11 12 0xE0#64 0xEF#64
                , .ifThenElse 10
                    utf8Step3Body
                    (.seqList
                      [ irCheckRangeConst 10 7 11 12 0xF0#64 0xF4#64
                      , .ifThenElse 10 utf8Step4Body (.returnOk 1)
                      ])
                ])
          ])
    , .assignBinOp 6 .ult 5 0
    ]

/-- `WrelaIR` program implementing full RFC 3629 canonical UTF-8 validation. -/
noncomputable def canonicalUtf8IR : IRProg where
  name       := "canonical_utf8"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .assignConst 1 0#64
    , .assignConst 2 1#64
    , .assignConst 3 0x80#64
    , .assignConst 4 0xBF#64
    , .assignConst 5 0#64
    , .assignBinOp 6 .ult 5 0
    , .whileLoop UTF8_MAX_LEN 6 utf8LoopBody
    , .returnOk 2
    ]

theorem canonicalUtf8IR_wf : canonicalUtf8IR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

private theorem bv_and_01 (a b : Bool) :
    ((if a then (1#64 : U64) else 0#64) &&& (if b then 1#64 else 0#64)) =
      if (a && b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> rfl

private theorem eval_irCheckRangeSlots (dst bSlot loSlot hiSlot tmpSlot : Slot) (st : IRState)
    (h1 : bSlot ≠ dst) (h2 : hiSlot ≠ dst) (h3 : dst ≠ tmpSlot) :
    evalIRStmt .pure (irCheckRangeSlots dst bSlot loSlot hiSlot tmpSlot) st =
      .cont (((st.setSlot dst (if !BitVec.ult (st.slots bSlot) (st.slots loSlot) then 1#64 else 0#64)).setSlot
        tmpSlot (if !BitVec.ult (st.slots hiSlot) (st.slots bSlot) then 1#64 else 0#64)).setSlot
        dst (if (!BitVec.ult (st.slots bSlot) (st.slots loSlot) && !BitVec.ult (st.slots hiSlot) (st.slots bSlot))
             then 1#64 else 0#64)) := by
  simp only [irCheckRangeSlots, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_uge, evalIRStmt_ule,
    evalIRStmt_bitAnd, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ h1,
    IRState.setSlot_ne _ _ _ _ h2, IRState.setSlot_ne _ _ _ _ h3]
  cases BitVec.ult (st.slots bSlot) (st.slots loSlot) <;>
  cases BitVec.ult (st.slots hiSlot) (st.slots bSlot) <;> rfl

private theorem eval_irCheckRangeConst (dst bSlot tmp1 tmp2 : Slot) (loVal hiVal : U64) (st : IRState)
    (h1 : bSlot ≠ tmp1) (h2 : bSlot ≠ dst) (h3 : dst ≠ tmp1) (h4 : dst ≠ tmp2) :
    evalIRStmt .pure (irCheckRangeConst dst bSlot tmp1 tmp2 loVal hiVal) st =
      .cont (((((st.setSlot tmp1 loVal).setSlot dst
        (if !BitVec.ult (st.slots bSlot) loVal then 1#64 else 0#64)).setSlot
        tmp1 hiVal).setSlot tmp2
        (if !BitVec.ult hiVal (st.slots bSlot) then 1#64 else 0#64)).setSlot
        dst (if (!BitVec.ult (st.slots bSlot) loVal && !BitVec.ult hiVal (st.slots bSlot))
             then 1#64 else 0#64)) := by
  simp only [irCheckRangeConst, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst,
    evalIRStmt_uge, evalIRStmt_ule, evalIRStmt_bitAnd, IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ h1, IRState.setSlot_ne _ _ _ _ h2,
    IRState.setSlot_ne _ _ _ _ h3, IRState.setSlot_ne _ _ _ _ h4]
  cases BitVec.ult (st.slots bSlot) loVal <;>
  cases BitVec.ult hiVal (st.slots bSlot) <;> rfl

/-- Clean invariant predicate for `canonicalUtf8IR`'s preserved constant slots `0..4`. -/
private def Utf8BaseInv (bs : List U64) (st : IRState) : Prop :=
  st.slots 0 = BitVec.ofNat 64 bs.length ∧
  st.slots 1 = 0#64 ∧ st.slots 2 = 1#64 ∧
  st.slots 3 = 0x80#64 ∧ st.slots 4 = 0xBF#64 ∧
  (∀ k, k < bs.length → st.inMem k = bs.getD k 0#64) ∧
  st.effects = []

private theorem utf8BaseInv_setSlot {bs : List U64} {st : IRState} (h : Utf8BaseInv bs st)
    {s : Slot} (hs : 5 ≤ s) (v : U64) : Utf8BaseInv bs (st.setSlot s v) := by
  obtain ⟨h0, h1, h2, h3, h4, hin, heff⟩ := h
  unfold Slot at hs
  refine ⟨?_, ?_, ?_, ?_, ?_, hin, heff⟩
  · rw [IRState.setSlot_ne _ _ _ _ (by unfold Slot; omega)]; exact h0
  · rw [IRState.setSlot_ne _ _ _ _ (by unfold Slot; omega)]; exact h1
  · rw [IRState.setSlot_ne _ _ _ _ (by unfold Slot; omega)]; exact h2
  · rw [IRState.setSlot_ne _ _ _ _ (by unfold Slot; omega)]; exact h3
  · rw [IRState.setSlot_ne _ _ _ _ (by unfold Slot; omega)]; exact h4

private theorem utf8Step2_spec (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN) (i : Nat)
    (st : IRState) (hbase : Utf8BaseInv bs st) (hs5 : st.slots 5 = BitVec.ofNat 64 i)
    (hlt : i < bs.length) :
    match bs.drop (i + 1) with
    | b1 :: _ =>
        if isUtf8Cont b1 then
          ∃ st', evalIRStmt .pure utf8Step2Body st = .cont st' ∧
            Utf8BaseInv bs st' ∧ st'.slots 5 = BitVec.ofNat 64 (i + 2)
        else
          ∃ st', evalIRStmt .pure utf8Step2Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧
            st'.effects = []
    | [] =>
        ∃ st', evalIRStmt .pure utf8Step2Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧
          st'.effects = [] := by
  obtain ⟨h0, h1, h2, h3, h4, hin, heff⟩ := hbase
  have hult1 : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 bs.length) = decide (i + 1 < bs.length) :=
    bv64_ult_ofNat (i + 1) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
  by_cases hlt1 : i + 1 < bs.length
  · rw [list_drop_eq_cons bs hlt1]; dsimp only
    let b1 := bs[i + 1]'hlt1
    have hi1_nat : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 :=
      bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
    have hin1 : st.inMem (i + 1) = b1 := by rw [hin (i + 1) hlt1, list_getD_eq_getElem bs 0#64 hlt1]
    have hstep1 : evalIRStmt .pure utf8Step2Body st =
        match evalIRStmt .pure (.seqList [ .ifThenElse 10 .nop (.returnOk 1), .assignConst 15 2#64, .assignBinOp 5 .add 5 15 ])
          ((((((st.setSlot 9 (BitVec.ofNat 64 (i + 1))).setSlot 10 1#64).setSlot 8 b1).setSlot
            10 (if !BitVec.ult b1 0x80#64 then 1#64 else 0#64)).setSlot
            11 (if !BitVec.ult 0xBF#64 b1 then 1#64 else 0#64)).setSlot
            10 (if isUtf8Cont b1 then 1#64 else 0#64)) with
        | r => r := by
      simp only [utf8Step2Body, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_add, evalIRStmt_ult,
        hs5, h2, h0, bv64_ofNat_add, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9), hult1, hlt1, decide_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_nop]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi1_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
      simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 10),
        IRState.setSlot_same, hi1_nat, hin1]
      rw [eval_irCheckRangeSlots 10 8 3 4 11 _ (by decide) (by decide) (by decide)]
      simp only [IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9), h3, h4, isUtf8Cont]
      rfl
    cases hc1 : isUtf8Cont b1 with
    | true =>
        simp only [↓reduceIte, hstep1, hc1, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
        simp only [evalIRStmt_nop, evalIRStmt_assignConst, evalIRStmt_add, IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), hs5, bv64_ofNat_add]
        exact ⟨_, rfl, utf8BaseInv_setSlot (utf8BaseInv_setSlot (utf8BaseInv_setSlot (utf8BaseInv_setSlot
          (utf8BaseInv_setSlot (utf8BaseInv_setSlot (utf8BaseInv_setSlot (utf8BaseInv_setSlot
            ⟨h0, h1, h2, h3, h4, hin, heff⟩ (by decide) _) (by decide) _) (by decide) _) (by decide) _)
          (by decide) _) (by decide) _) (by decide) _) (by decide) _, by simp⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hstep1, hc1, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
        simp [h1, heff]
  · rw [List.drop_of_length_le (by omega)]; dsimp only
    refine ⟨(st.setSlot 9 (BitVec.ofNat 64 (i + 1))).setSlot 10 0#64, ?_, by simp [heff]⟩
    simp only [utf8Step2Body, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_add, evalIRStmt_ult,
      hs5, h2, h0, bv64_ofNat_add, IRState.setSlot_same,
      IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9), hult1, hlt1, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
    simp [h1]

private theorem utf8Step3_spec (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN) (i : Nat)
    (b0 : U64) (st : IRState) (hbase : Utf8BaseInv bs st)
    (hs5 : st.slots 5 = BitVec.ofNat 64 i) (hs7 : st.slots 7 = b0) (hlt : i < bs.length) :
    match bs.drop (i + 1) with
    | b1 :: b2 :: _ =>
        let lo := if b0 == 0xE0#64 then 0xA0#64 else 0x80#64
        let hi := if b0 == 0xED#64 then 0x9F#64 else 0xBF#64
        if (!BitVec.ult b1 lo) && (!BitVec.ult hi b1) && isUtf8Cont b2 then
          ∃ st', evalIRStmt .pure utf8Step3Body st = .cont st' ∧
            Utf8BaseInv bs st' ∧ st'.slots 5 = BitVec.ofNat 64 (i + 3)
        else
          ∃ st', evalIRStmt .pure utf8Step3Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧
            st'.effects = []
    | _ =>
        ∃ st', evalIRStmt .pure utf8Step3Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧
          st'.effects = [] := by
  obtain ⟨h0, h1, h2, h3, h4, hin, heff⟩ := hbase
  have hult2 : BitVec.ult (BitVec.ofNat 64 (i + 2)) (BitVec.ofNat 64 bs.length) = decide (i + 2 < bs.length) :=
    bv64_ult_ofNat (i + 2) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
  by_cases hlt2 : i + 2 < bs.length
  · rw [list_drop_eq_cons bs (by omega), list_drop_eq_cons bs hlt2]; dsimp only
    let b1 := bs[i + 1]'(by omega)
    let b2 := bs[i + 2]'hlt2
    have hi1_nat : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
    have hi2_nat : (BitVec.ofNat 64 (i + 2)).toNat = i + 2 := bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
    have hin1 : st.inMem (i + 1) = b1 := by rw [hin (i + 1) (by omega), list_getD_eq_getElem bs 0#64 (by omega)]
    have hin2 : st.inMem (i + 2) = b2 := by rw [hin (i + 2) hlt2, list_getD_eq_getElem bs 0#64 hlt2]
    let lo := if b0 == 0xE0#64 then 0xA0#64 else 0x80#64
    let hi := if b0 == 0xED#64 then 0x9F#64 else 0xBF#64
    have hselLo : (if (if b0 == 0xE0#64 then 1#64 else 0#64) != 0#64 then 0xA0#64 else 0x80#64) = lo := by
      cases h : (b0 == 0xE0#64) <;> simp [lo, h]
    have hselHi : (if (if b0 == 0xED#64 then 1#64 else 0#64) != 0#64 then 0x9F#64 else 0xBF#64) = hi := by
      cases h : (b0 == 0xED#64) <;> simp [hi, h]
    have hmid : ∃ stM,
        evalIRStmt .pure utf8Step3Body st =
          evalIRStmt .pure (.seqList
            [ .ifThenElse 10 .nop (.returnOk 1)
            , irCheckRangeSlots 10 9 3 4 11
            , .ifThenElse 10 .nop (.returnOk 1)
            , .assignConst 15 3#64
            , .assignBinOp 5 .add 5 15 ]) stM ∧
        Utf8BaseInv bs stM ∧ stM.slots 5 = BitVec.ofNat 64 i ∧ stM.slots 9 = b2 ∧
        stM.slots 10 = (if (!BitVec.ult b1 lo && !BitVec.ult hi b1) then 1#64 else 0#64) := by
      simp only [utf8Step3Body, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_add,
        evalIRStmt_ult, hs5, h0, bv64_ofNat_add, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 15), hult2, hlt2, decide_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_nop, IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 15), hs5, h2, bv64_ofNat_add]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi1_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
      simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, hi1_nat, hin1,
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (15 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (15 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (15 : Slot) ≠ 10),
        hs5, bv64_ofNat_add]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi2_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
      simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, hi2_nat, hin2, evalIRStmt_assignMov,
        evalIRStmt_eq, evalIRStmt_select]
      rw [eval_irCheckRangeSlots 10 8 13 14 11 _ (by decide) (by decide) (by decide)]
      refine ⟨_, rfl, ?_, by simp [hs5], by simp, ?_⟩
      · repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact ⟨h0, h1, h2, h3, h4, hin, heff⟩)
      · simp only [IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 13),
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 14),
          IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (12 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (14 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (14 : Slot) ≠ 12),
          h3, h4, hs7, hselLo, hselHi]
    obtain ⟨stM, hstM, hbaseM, hm5, hm9, hm10⟩ := hmid
    rw [hstM]
    cases hb1 : (!BitVec.ult b1 lo && !BitVec.ult hi b1) with
    | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp [hm10, hb1])]
        simp [hbaseM.2.1, hbaseM.2.2.2.2.2.2]
    | true =>
        simp only [Bool.true_and, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp [hm10, hb1])]
        simp only [evalIRStmt_nop]
        rw [eval_irCheckRangeSlots 10 9 3 4 11 _ (by decide) (by decide) (by decide)]
        cases hb2 : isUtf8Cont b2 with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp [hm9, hbaseM.2.2.2.1, hbaseM.2.2.2.2.1, show (!BitVec.ult b2 0x80#64 && !BitVec.ult 0xBF#64 b2) = false from hb2])]
            simp [hbaseM.2.1, hbaseM.2.2.2.2.2.2]
        | true =>
            simp only [↓reduceIte]
            rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp [hm9, hbaseM.2.2.2.1, hbaseM.2.2.2.2.1, show (!BitVec.ult b2 0x80#64 && !BitVec.ult 0xBF#64 b2) = true from hb2])]
            simp only [evalIRStmt_nop, evalIRStmt_assignConst, evalIRStmt_add, IRState.setSlot_same,
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11), hm5, bv64_ofNat_add]
            refine ⟨_, rfl, ?_, by simp⟩
            repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact hbaseM)
  · have hstepShort : ∃ st', evalIRStmt .pure utf8Step3Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧ st'.effects = [] := by
      refine ⟨((st.setSlot 15 2#64).setSlot 9 (BitVec.ofNat 64 (i + 2))).setSlot 10 0#64, ?_, by simp [heff]⟩
      simp only [utf8Step3Body, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_add,
        evalIRStmt_ult, hs5, h0, bv64_ofNat_add, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 15), hult2, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
      simp [h1]
    have hlenD : (bs.drop (i + 1)).length ≤ 1 := by simp; omega
    cases hd : bs.drop (i + 1) with
    | nil => exact hstepShort
    | cons _ t =>
        cases t with
        | nil => exact hstepShort
        | cons _ _ => rw [hd] at hlenD; simp at hlenD

private theorem utf8Step4_spec (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN) (i : Nat)
    (b0 : U64) (st : IRState) (hbase : Utf8BaseInv bs st)
    (hs5 : st.slots 5 = BitVec.ofNat 64 i) (hs7 : st.slots 7 = b0) (hlt : i < bs.length) :
    match bs.drop (i + 1) with
    | b1 :: b2 :: b3 :: _ =>
        let lo := if b0 == 0xF0#64 then 0x90#64 else 0x80#64
        let hi := if b0 == 0xF4#64 then 0x8F#64 else 0xBF#64
        if (!BitVec.ult b1 lo) && (!BitVec.ult hi b1) && isUtf8Cont b2 && isUtf8Cont b3 then
          ∃ st', evalIRStmt .pure utf8Step4Body st = .cont st' ∧
            Utf8BaseInv bs st' ∧ st'.slots 5 = BitVec.ofNat 64 (i + 4)
        else
          ∃ st', evalIRStmt .pure utf8Step4Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧
            st'.effects = []
    | _ =>
        ∃ st', evalIRStmt .pure utf8Step4Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧
          st'.effects = [] := by
  obtain ⟨h0, h1, h2, h3, h4, hin, heff⟩ := hbase
  have hult3 : BitVec.ult (BitVec.ofNat 64 (i + 3)) (BitVec.ofNat 64 bs.length) = decide (i + 3 < bs.length) :=
    bv64_ult_ofNat (i + 3) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
  by_cases hlt3 : i + 3 < bs.length
  · rw [list_drop_eq_cons bs (by omega), list_drop_eq_cons bs (by omega), list_drop_eq_cons bs hlt3]; dsimp only
    let b1 := bs[i + 1]'(by omega)
    let b2 := bs[i + 2]'(by omega)
    let b3 := bs[i + 3]'hlt3
    have hi1_nat : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
    have hi2_nat : (BitVec.ofNat 64 (i + 2)).toNat = i + 2 := bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
    have hi3_nat : (BitVec.ofNat 64 (i + 3)).toNat = i + 3 := bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
    have hin1 : st.inMem (i + 1) = b1 := by rw [hin (i + 1) (by omega), list_getD_eq_getElem bs 0#64 (by omega)]
    have hin2 : st.inMem (i + 2) = b2 := by rw [hin (i + 2) (by omega), list_getD_eq_getElem bs 0#64 (by omega)]
    have hin3 : st.inMem (i + 3) = b3 := by rw [hin (i + 3) hlt3, list_getD_eq_getElem bs 0#64 hlt3]
    let lo := if b0 == 0xF0#64 then 0x90#64 else 0x80#64
    let hi := if b0 == 0xF4#64 then 0x8F#64 else 0xBF#64
    have hselLo : (if (if b0 == 0xF0#64 then 1#64 else 0#64) != 0#64 then 0x90#64 else 0x80#64) = lo := by
      cases h : (b0 == 0xF0#64) <;> simp [lo, h]
    have hselHi : (if (if b0 == 0xF4#64 then 1#64 else 0#64) != 0#64 then 0x8F#64 else 0xBF#64) = hi := by
      cases h : (b0 == 0xF4#64) <;> simp [hi, h]
    have hmid : ∃ stM,
        evalIRStmt .pure utf8Step4Body st =
          evalIRStmt .pure (.seqList
            [ .ifThenElse 10 .nop (.returnOk 1)
            , .assignConst 15 2#64, .assignBinOp 9 .add 5 15, .loadWord 8 .inBuf 9
            , irCheckRangeSlots 10 8 3 4 11, .ifThenElse 10 .nop (.returnOk 1)
            , .assignConst 15 3#64, .assignBinOp 9 .add 5 15, .loadWord 8 .inBuf 9
            , irCheckRangeSlots 10 8 3 4 11, .ifThenElse 10 .nop (.returnOk 1)
            , .assignConst 15 4#64, .assignBinOp 5 .add 5 15 ]) stM ∧
        Utf8BaseInv bs stM ∧ stM.slots 5 = BitVec.ofNat 64 i ∧
        stM.slots 10 = (if (!BitVec.ult b1 lo && !BitVec.ult hi b1) then 1#64 else 0#64) := by
      simp only [utf8Step4Body, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_add,
        evalIRStmt_ult, hs5, h0, bv64_ofNat_add, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 15), hult3, hlt3, decide_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_nop, IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 15), hs5, h2, bv64_ofNat_add]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi1_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
      simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, hi1_nat, hin1, evalIRStmt_assignMov,
        evalIRStmt_eq, evalIRStmt_select]
      rw [eval_irCheckRangeSlots 10 8 13 14 11 _ (by decide) (by decide) (by decide)]
      refine ⟨_, rfl, ?_, by simp [hs5], ?_⟩
      · repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact ⟨h0, h1, h2, h3, h4, hin, heff⟩)
      · simp only [IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 13),
          IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (12 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (14 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (14 : Slot) ≠ 12),
          h3, h4, hs7, hselLo, hselHi]
    obtain ⟨stM, hstM, hbaseM, hm5, hm10⟩ := hmid
    rw [hstM]
    cases hb1 : (!BitVec.ult b1 lo && !BitVec.ult hi b1) with
    | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp [hm10, hb1])]
        simp [hbaseM.2.1, hbaseM.2.2.2.2.2.2]
    | true =>
        simp only [Bool.true_and, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp [hm10, hb1])]
        simp only [evalIRStmt_nop, evalIRStmt_assignConst, evalIRStmt_add, IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15), hm5, bv64_ofNat_add]
        rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi2_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
        have hin2M : stM.inMem (i + 2) = b2 := by rw [hbaseM.2.2.2.2.2.1 (i + 2) (by omega), list_getD_eq_getElem bs 0#64 (by omega)]
        simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, hi2_nat, hin2M]
        rw [eval_irCheckRangeSlots 10 8 3 4 11 _ (by decide) (by decide) (by decide)]
        cases hb2 : isUtf8Cont b2 with
        | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by
              simp only [IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
                IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 15),
                IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
                IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 15), hbaseM.2.2.2.1, hbaseM.2.2.2.2.1,
                show (!BitVec.ult b2 0x80#64 && !BitVec.ult 0xBF#64 b2) = false from hb2]; rfl)]
            simp [hbaseM.2.1, hbaseM.2.2.2.2.2.2]
        | true =>
            simp only [Bool.true_and]
            rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by
              simp only [IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
                IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 15),
                IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
                IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 15), hbaseM.2.2.2.1, hbaseM.2.2.2.2.1,
                show (!BitVec.ult b2 0x80#64 && !BitVec.ult 0xBF#64 b2) = true from hb2]; rfl)]
            simp only [evalIRStmt_nop, IRState.setSlot_same,
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11),
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
              IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), hm5, bv64_ofNat_add]
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hi3_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
            have hin3M : stM.inMem (i + 3) = b3 := by rw [hbaseM.2.2.2.2.2.1 (i + 3) hlt3, list_getD_eq_getElem bs 0#64 hlt3]
            simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, hi3_nat, hin3M]
            rw [eval_irCheckRangeSlots 10 8 3 4 11 _ (by decide) (by decide) (by decide)]
            cases hb3 : isUtf8Cont b3 with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by
                  simp only [IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
                    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 15),
                    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 11),
                    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
                    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 10),
                    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 11), hbaseM.2.2.2.1, hbaseM.2.2.2.2.1,
                    show (!BitVec.ult b3 0x80#64 && !BitVec.ult 0xBF#64 b3) = false from hb3]; rfl)]
                simp [hbaseM.2.1, hbaseM.2.2.2.2.2.2]
            | true =>
                simp only [↓reduceIte]
                rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by
                  simp only [IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 8),
                    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 15),
                    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 11),
                    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
                    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 10),
                    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 11), hbaseM.2.2.2.1, hbaseM.2.2.2.2.1,
                    show (!BitVec.ult b3 0x80#64 && !BitVec.ult 0xBF#64 b3) = true from hb3]; rfl)]
                simp only [evalIRStmt_nop, IRState.setSlot_same,
                  IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
                  IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
                  IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11),
                  IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
                  IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), hm5, bv64_ofNat_add]
                refine ⟨_, rfl, ?_, by simp⟩
                repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact hbaseM)
  · have hstepShort : ∃ st', evalIRStmt .pure utf8Step4Body st = .halted { status := 1#64, reply := 0#64, state := st' } ∧ st'.effects = [] := by
      refine ⟨((st.setSlot 15 3#64).setSlot 9 (BitVec.ofNat 64 (i + 3))).setSlot 10 0#64, ?_, by simp [heff]⟩
      simp only [utf8Step4Body, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_add,
        evalIRStmt_ult, hs5, h0, bv64_ofNat_add, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 15), hult3, hlt3, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
      simp [h1]
    have hlenD : (bs.drop (i + 1)).length ≤ 2 := by simp; omega
    cases hd : bs.drop (i + 1) with
    | nil => exact hstepShort
    | cons _ t1 =>
        cases t1 with
        | nil => exact hstepShort
        | cons _ t2 =>
            cases t2 with
            | nil => exact hstepShort
            | cons _ _ => rw [hd] at hlenD; simp at hlenD

private theorem canonicalUtf8_loop_spec (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN) :
    ∀ (fuel i : Nat) (st : IRState),
      bs.length - i ≤ fuel → i ≤ bs.length →
      Utf8BaseInv bs st →
      st.slots 5 = BitVec.ofNat 64 i →
      st.slots 6 = (if i < bs.length then 1#64 else 0#64) →
      if validUtf8 (bs.drop i) then
        ∃ st', evalWhileFuel (evalIRStmt .pure utf8LoopBody) fuel 6 st = .cont st' ∧
          st'.slots 2 = 1#64 ∧ st'.effects = []
      else
        ∃ st', evalWhileFuel (evalIRStmt .pure utf8LoopBody) fuel 6 st =
          .halted { status := 1#64, reply := 0#64, state := st' } ∧ st'.effects = []
  | 0, i, st, hfuel, hle, hbase, _, hs6 => by
      have hi : i = bs.length := by omega
      subst hi; simp only [List.drop_length, validUtf8, ↓reduceIte]
      exact ⟨st, evalWhile_false .pure 0 6 _ st (by simp [hs6]), hbase.2.2.1, hbase.2.2.2.2.2.2⟩
  | fuel + 1, i, st, hfuel, hle, hbase, hs5, hs6 => by
      by_cases hlt : i < bs.length
      · have hcond : (st.slots 6 != 0#64) = true := by simp [hs6, hlt]
        rw [evalWhile_true_succ .pure fuel 6 _ st hcond]
        have hi_nat : (BitVec.ofNat 64 i).toNat = i := bv64_toNat_ofNat_lt (by unfold UTF8_MAX_LEN at hlen; omega)
        let b0 := bs[i]'hlt
        have hin0 : st.inMem i = b0 := by rw [hbase.2.2.2.2.2.1 i hlt, list_getD_eq_getElem bs 0#64 hlt]
        rw [list_drop_eq_cons bs hlt]; unfold validUtf8
        cases h1b : BitVec.ult b0 0x80#64 with
        | true =>
            simp only [↓reduceIte]
            have hultN : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 bs.length) = decide (i + 1 < bs.length) :=
              bv64_ult_ofNat (i + 1) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
            have hbody : evalIRStmt .pure utf8LoopBody st =
                .cont ((((st.setSlot 7 b0).setSlot 10 1#64).setSlot 5 (BitVec.ofNat 64 (i + 1))).setSlot
                  6 (if i + 1 < bs.length then 1#64 else 0#64)) := by
              simp only [utf8LoopBody, IRStmt.seqList, evalIRStmt_seq]
              rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs5, hi_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
              simp only [IRState.readBuf, hs5, hi_nat, hin0, evalIRStmt_ult, IRState.setSlot_same,
                IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 7), hbase.2.2.2.1, h1b, ↓reduceIte]
              rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
              simp [hs5, hbase.2.2.1, hbase.1, bv64_ofNat_add, hultN]
            rw [hbody]; dsimp only
            apply canonicalUtf8_loop_spec bs hlen fuel (i + 1) _ (by omega) (by omega)
            · repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact hbase)
            · simp
            · simp
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hpre : evalIRStmt .pure utf8LoopBody st =
                match evalIRStmt .pure
                  (.seqList
                    [ irCheckRangeConst 10 7 11 12 0xC2#64 0xDF#64
                    , .ifThenElse 10 utf8Step2Body
                        (.seqList
                          [ irCheckRangeConst 10 7 11 12 0xE0#64 0xEF#64
                          , .ifThenElse 10 utf8Step3Body
                              (.seqList
                                [ irCheckRangeConst 10 7 11 12 0xF0#64 0xF4#64
                                , .ifThenElse 10 utf8Step4Body (.returnOk 1)
                                ])
                          ])
                    ]) ((st.setSlot 7 b0).setSlot 10 0#64) with
                | .cont st1 => .cont (st1.setSlot 6 (if BitVec.ult (st1.slots 5) (st1.slots 0) then 1#64 else 0#64))
                | .halted r => .halted r
                | .fault    => .fault := by
              simp only [utf8LoopBody, IRStmt.seqList, evalIRStmt_seq]
              rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs5, hi_nat]; unfold UTF8_MAX_LEN MAX_ARRAY_LEN at *; omega)]
              simp only [IRState.readBuf, hs5, hi_nat, hin0, evalIRStmt_ult, IRState.setSlot_same,
                IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 7), hbase.2.2.2.1, h1b, Bool.false_eq_true, ↓reduceIte]
              rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
              simp only [evalIRStmt_seq]
            rw [hpre]
            let st0 := (st.setSlot 7 b0).setSlot 10 0#64
            have hbase0 : Utf8BaseInv bs st0 := utf8BaseInv_setSlot (utf8BaseInv_setSlot hbase (by decide) _) (by decide) _
            simp only [IRStmt.seqList, evalIRStmt_seq]
            rw [eval_irCheckRangeConst 10 7 11 12 0xC2#64 0xDF#64 st0 (by decide) (by decide) (by decide) (by decide)]
            have hs70 : st0.slots 7 = b0 := by simp [st0]
            rw [hs70]
            cases h2b : (!BitVec.ult b0 0xC2#64 && !BitVec.ult 0xDF#64 b0) with
            | true =>
                simp only [↓reduceIte]
                rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
                let st2 := ((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                  11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 1#64
                have h2 := utf8Step2_spec bs hlen i st2
                  (by repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact hbase0))
                  (by simp [st2, st0, hs5]) hlt
                rw [show ((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                  11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 1#64 = st2 from rfl]
                cases hd1 : bs.drop (i + 1) with
                | nil =>
                    rw [hd1] at h2; obtain ⟨st', hr, he⟩ := h2; rw [hr]; exact ⟨st', rfl, he⟩
                | cons b1 tail =>
                    rw [hd1] at h2; dsimp only at h2 ⊢
                    by_cases hc1 : isUtf8Cont b1 = true
                    · simp only [hc1, ↓reduceIte, Bool.true_and] at h2 ⊢
                      obtain ⟨st', hr, hbase', hs5'⟩ := h2
                      rw [hr]; dsimp only
                      have hlt1 : i + 1 < bs.length := by
                        have : (bs.drop (i + 1)).length > 0 := by rw [hd1]; simp
                        simp at this; omega
                      have htailEq : tail = bs.drop (i + 2) := by
                        have hcons := list_drop_eq_cons bs hlt1
                        rw [hd1] at hcons; exact (List.cons.inj hcons).2
                      rw [htailEq]
                      have hult2 : BitVec.ult (BitVec.ofNat 64 (i + 2)) (BitVec.ofNat 64 bs.length) = decide (i + 2 < bs.length) :=
                        bv64_ult_ofNat (i + 2) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
                      exact canonicalUtf8_loop_spec bs hlen fuel (i + 2) _ (by omega) (by omega)
                        (utf8BaseInv_setSlot hbase' (by decide) _) (by simp [hs5'])
                        (by simp [hs5', hbase'.1, hult2])
                    · have hc1f : isUtf8Cont b1 = false := Bool.eq_false_iff.mpr hc1
                      simp only [hc1f, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h2 ⊢
                      obtain ⟨st', hr, he⟩ := h2; rw [hr]; exact ⟨st', rfl, he⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
                simp only [evalIRStmt_seq]
                rw [eval_irCheckRangeConst 10 7 11 12 0xE0#64 0xEF#64 _ (by decide) (by decide) (by decide) (by decide)]
                have hs71 : (((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                    11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).slots 7 = b0 := by
                  simp [st0]
                rw [hs71]
                cases h3b : (!BitVec.ult b0 0xE0#64 && !BitVec.ult 0xEF#64 b0) with
                | true =>
                    simp only [↓reduceIte]
                    rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
                    let st3 := (((((((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                      11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                      11 0xE0#64).setSlot 10 (if !BitVec.ult b0 0xE0#64 then 1#64 else 0#64)).setSlot
                      11 0xEF#64).setSlot 12 (if !BitVec.ult 0xEF#64 b0 then 1#64 else 0#64)).setSlot 10 1#64
                    have h3 := utf8Step3_spec bs hlen i b0 st3
                      (by repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact hbase0))
                      (by simp [st3, st0, hs5]) (by simp [st3, st0]) hlt
                    rw [show (((((((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                      11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                      11 0xE0#64).setSlot 10 (if !BitVec.ult b0 0xE0#64 then 1#64 else 0#64)).setSlot
                      11 0xEF#64).setSlot 12 (if !BitVec.ult 0xEF#64 b0 then 1#64 else 0#64)).setSlot 10 1#64 = st3 from rfl]
                    cases hd1 : bs.drop (i + 1) with
                    | nil => rw [hd1] at h3; obtain ⟨st', hr, he⟩ := h3; rw [hr]; exact ⟨st', rfl, he⟩
                    | cons b1 t1 =>
                        cases t1 with
                        | nil => rw [hd1] at h3; obtain ⟨st', hr, he⟩ := h3; rw [hr]; exact ⟨st', rfl, he⟩
                        | cons b2 tail =>
                            rw [hd1] at h3; dsimp only at h3 ⊢
                            by_cases hok3 : (!BitVec.ult b1 (if b0 == 0xE0#64 then 0xA0#64 else 0x80#64) &&
                                             !BitVec.ult (if b0 == 0xED#64 then 0x9F#64 else 0xBF#64) b1 && isUtf8Cont b2) = true
                            · have hok3' : (!BitVec.ult b1 (if bs[i] == 0xE0#64 then 0xA0#64 else 0x80#64) &&
                                            !BitVec.ult (if bs[i] == 0xED#64 then 0x9F#64 else 0xBF#64) b1 && isUtf8Cont b2) = true := hok3
                              simp only [hok3, ↓reduceIte] at h3
                              simp only [hok3', Bool.true_and]
                              obtain ⟨st', hr, hbase', hs5'⟩ := h3
                              rw [hr]; dsimp only
                              have hlt2 : i + 2 < bs.length := by
                                have : (bs.drop (i + 1)).length ≥ 2 := by rw [hd1]; simp
                                simp at this; omega
                              have htailEq : tail = bs.drop (i + 3) := by
                                have hc1 := list_drop_eq_cons bs (by omega : i + 1 < bs.length)
                                have hc2 := list_drop_eq_cons bs hlt2
                                rw [hc2] at hc1; rw [hd1] at hc1
                                exact (List.cons.inj (List.cons.inj hc1).2).2
                              rw [htailEq]
                              have hult3 : BitVec.ult (BitVec.ofNat 64 (i + 3)) (BitVec.ofNat 64 bs.length) = decide (i + 3 < bs.length) :=
                                bv64_ult_ofNat (i + 3) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
                              exact canonicalUtf8_loop_spec bs hlen fuel (i + 3) _ (by omega) (by omega)
                                (utf8BaseInv_setSlot hbase' (by decide) _) (by simp [hs5'])
                                (by simp [hs5', hbase'.1, hult3])
                            · have hok3f : (!BitVec.ult b1 (if b0 == 0xE0#64 then 0xA0#64 else 0x80#64) &&
                                            !BitVec.ult (if b0 == 0xED#64 then 0x9F#64 else 0xBF#64) b1 && isUtf8Cont b2) = false :=
                                Bool.eq_false_iff.mpr hok3
                              have hok3f' : (!BitVec.ult b1 (if bs[i] == 0xE0#64 then 0xA0#64 else 0x80#64) &&
                                             !BitVec.ult (if bs[i] == 0xED#64 then 0x9F#64 else 0xBF#64) b1 && isUtf8Cont b2) = false := hok3f
                              simp only [hok3f, Bool.false_eq_true, ↓reduceIte] at h3
                              simp only [hok3f', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                              obtain ⟨st', hr, he⟩ := h3; rw [hr]; exact ⟨st', rfl, he⟩
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
                    simp only [evalIRStmt_seq]
                    rw [eval_irCheckRangeConst 10 7 11 12 0xF0#64 0xF4#64 _ (by decide) (by decide) (by decide) (by decide)]
                    have hs72 : ((((((((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                        11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                        11 0xE0#64).setSlot 10 (if !BitVec.ult b0 0xE0#64 then 1#64 else 0#64)).setSlot
                        11 0xEF#64).setSlot 12 (if !BitVec.ult 0xEF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).slots 7 = b0 := by
                      simp [st0]
                    rw [hs72]
                    cases h4b : (!BitVec.ult b0 0xF0#64 && !BitVec.ult 0xF4#64 b0) with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
                        simp [st0, hbase.2.1, hbase.2.2.2.2.2.2]
                    | true =>
                        simp only [↓reduceIte]
                        rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
                        let st4 := ((((((((((((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                          11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                          11 0xE0#64).setSlot 10 (if !BitVec.ult b0 0xE0#64 then 1#64 else 0#64)).setSlot
                          11 0xEF#64).setSlot 12 (if !BitVec.ult 0xEF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                          11 0xF0#64).setSlot 10 (if !BitVec.ult b0 0xF0#64 then 1#64 else 0#64)).setSlot
                          11 0xF4#64).setSlot 12 (if !BitVec.ult 0xF4#64 b0 then 1#64 else 0#64)).setSlot 10 1#64
                        have h4 := utf8Step4_spec bs hlen i b0 st4
                          (by repeat (first | apply utf8BaseInv_setSlot _ (by decide) _ | exact hbase0))
                          (by simp [st4, st0, hs5]) (by simp [st4, st0]) hlt
                        rw [show ((((((((((((((st0.setSlot 11 0xC2#64).setSlot 10 (if !BitVec.ult b0 0xC2#64 then 1#64 else 0#64)).setSlot
                          11 0xDF#64).setSlot 12 (if !BitVec.ult 0xDF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                          11 0xE0#64).setSlot 10 (if !BitVec.ult b0 0xE0#64 then 1#64 else 0#64)).setSlot
                          11 0xEF#64).setSlot 12 (if !BitVec.ult 0xEF#64 b0 then 1#64 else 0#64)).setSlot 10 0#64).setSlot
                          11 0xF0#64).setSlot 10 (if !BitVec.ult b0 0xF0#64 then 1#64 else 0#64)).setSlot
                          11 0xF4#64).setSlot 12 (if !BitVec.ult 0xF4#64 b0 then 1#64 else 0#64)).setSlot 10 1#64 = st4 from rfl]
                        cases hd1 : bs.drop (i + 1) with
                        | nil => rw [hd1] at h4; obtain ⟨st', hr, he⟩ := h4; rw [hr]; exact ⟨st', rfl, he⟩
                        | cons b1 t1 =>
                            cases t1 with
                            | nil => rw [hd1] at h4; obtain ⟨st', hr, he⟩ := h4; rw [hr]; exact ⟨st', rfl, he⟩
                            | cons b2 t2 =>
                                cases t2 with
                                | nil => rw [hd1] at h4; obtain ⟨st', hr, he⟩ := h4; rw [hr]; exact ⟨st', rfl, he⟩
                                | cons b3 tail =>
                                    rw [hd1] at h4; dsimp only at h4 ⊢
                                    by_cases hok4 : (!BitVec.ult b1 (if b0 == 0xF0#64 then 0x90#64 else 0x80#64) &&
                                                     !BitVec.ult (if b0 == 0xF4#64 then 0x8F#64 else 0xBF#64) b1 &&
                                                     isUtf8Cont b2 && isUtf8Cont b3) = true
                                    · have hok4' : (!BitVec.ult b1 (if bs[i] == 0xF0#64 then 0x90#64 else 0x80#64) &&
                                                    !BitVec.ult (if bs[i] == 0xF4#64 then 0x8F#64 else 0xBF#64) b1 &&
                                                    isUtf8Cont b2 && isUtf8Cont b3) = true := hok4
                                      simp only [hok4, ↓reduceIte] at h4
                                      simp only [hok4', Bool.true_and]
                                      obtain ⟨st', hr, hbase', hs5'⟩ := h4
                                      rw [hr]; dsimp only
                                      have hlt3 : i + 3 < bs.length := by
                                        have : (bs.drop (i + 1)).length ≥ 3 := by rw [hd1]; simp
                                        simp at this; omega
                                      have htailEq : tail = bs.drop (i + 4) := by
                                        have hc1 := list_drop_eq_cons bs (by omega : i + 1 < bs.length)
                                        have hc2 := list_drop_eq_cons bs (by omega : i + 2 < bs.length)
                                        have hc3 := list_drop_eq_cons bs hlt3
                                        rw [hc3] at hc2; rw [hc2] at hc1; rw [hd1] at hc1
                                        exact (List.cons.inj (List.cons.inj (List.cons.inj hc1).2).2).2
                                      rw [htailEq]
                                      have hult4 : BitVec.ult (BitVec.ofNat 64 (i + 4)) (BitVec.ofNat 64 bs.length) = decide (i + 4 < bs.length) :=
                                        bv64_ult_ofNat (i + 4) bs.length (by unfold UTF8_MAX_LEN at hlen; omega) (by unfold UTF8_MAX_LEN at hlen; omega)
                                      exact canonicalUtf8_loop_spec bs hlen fuel (i + 4) _ (by omega) (by omega)
                                        (utf8BaseInv_setSlot hbase' (by decide) _) (by simp [hs5'])
                                        (by simp [hs5', hbase'.1, hult4])
                                    · have hok4f : (!BitVec.ult b1 (if b0 == 0xF0#64 then 0x90#64 else 0x80#64) &&
                                                    !BitVec.ult (if b0 == 0xF4#64 then 0x8F#64 else 0xBF#64) b1 &&
                                                    isUtf8Cont b2 && isUtf8Cont b3) = false :=
                                        Bool.eq_false_iff.mpr hok4
                                      have hok4f' : (!BitVec.ult b1 (if bs[i] == 0xF0#64 then 0x90#64 else 0x80#64) &&
                                                     !BitVec.ult (if bs[i] == 0xF4#64 then 0x8F#64 else 0xBF#64) b1 &&
                                                     isUtf8Cont b2 && isUtf8Cont b3) = false := hok4f
                                      simp only [hok4f, Bool.false_eq_true, ↓reduceIte] at h4
                                      simp only [hok4f', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                                      obtain ⟨st', hr, he⟩ := h4; rw [hr]; exact ⟨st', rfl, he⟩
      · have hi : i = bs.length := by omega
        subst hi; simp only [List.drop_length, validUtf8, ↓reduceIte]
        exact ⟨st, evalWhile_false .pure (fuel + 1) 6 _ st (by simp [hs6]), hbase.2.2.1, hbase.2.2.2.2.2.2⟩

/-- **Target-Independent Theorem #2 (`canonicalUtf8IR_correct`)**. -/
theorem canonicalUtf8IR_correct (bs : List U64) (hlen : bs.length ≤ UTF8_MAX_LEN) :
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray bs) =
      some { status := 1#64
             reply := if validUtf8 bs then 1#64 else 0#64
             outWords := []
             effects := [] } := by
  have hult0 : BitVec.ult 0#64 (BitVec.ofNat 64 bs.length) = decide (0 < bs.length) :=
    bv64_ult_ofNat 0 bs.length (by decide) (by unfold UTF8_MAX_LEN at hlen; omega)
  unfold evalIRProg
  have hinit0 : (initIRState (IRInput.ofPureArray bs)).slots 0 = BitVec.ofNat 64 bs.length := rfl
  simp only [canonicalUtf8IR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst,
    evalIRStmt_ult, evalIRStmt_whileLoop, IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 3),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 2),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 1),
    hinit0, hult0, decide_eq_true_eq]
  let sInit : IRState :=
    ((((((initIRState (IRInput.ofPureArray bs)).setSlot 1 0#64).setSlot 2 1#64).setSlot
      3 0x80#64).setSlot 4 0xBF#64).setSlot 5 0#64).setSlot 6 (if 0 < bs.length then 1#64 else 0#64)
  have hloop := canonicalUtf8_loop_spec bs hlen UTF8_MAX_LEN 0 sInit (by omega) (Nat.zero_le _)
    ⟨by simp [sInit, initIRState, IRInput.ofPureArray], by simp [sInit], by simp [sInit],
     by simp [sInit], by simp [sInit], fun _ _ => rfl, rfl⟩
    (by simp [sInit]) (by simp [sInit])
  simp only [List.drop_zero] at hloop
  rw [show ((((((initIRState (IRInput.ofPureArray bs)).setSlot 1 0#64).setSlot 2 1#64).setSlot
      3 0x80#64).setSlot 4 0xBF#64).setSlot 5 0#64).setSlot 6 (if 0 < bs.length then 1#64 else 0#64) = sInit from rfl]
  cases hv : validUtf8 bs with
  | true =>
      simp only [hv, ↓reduceIte] at hloop ⊢
      obtain ⟨st', hw, hs2, heff⟩ := hloop
      rw [hw]; simp [hs2, heff, readIROutWords]
  | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hloop ⊢
      obtain ⟨st', hw, heff⟩ := hloop
      rw [hw]; simp [heff, readIROutWords]

/-! ============================================================================
    3. Program #3: `treeFoldIR` — Bounded Structural Tree Fold
    ============================================================================ -/

def TREE_MAX_NODES : Nat := 32
def TREE_MAX_DEPTH : Nat := 32

/-- Mathematical structural catamorphism over `RawTree U64`. -/
def rawTreeFold : RawTree U64 → U64 :=
  RawTree.fold (fun a => a) (fun a rs => rs.foldl (fun acc r => acc * 3#64 + r + 1#64) a)

def encodeTreeTokWords : TreeTok U64 → List U64
  | .leafTok a       => [0#64, a]
  | .nodeTok a arity => [BitVec.ofNat 64 arity, a]

def encodeTreeToksWords (toks : List (TreeTok U64)) : List U64 :=
  (toks.map encodeTreeTokWords).flatten

def encodeRawTreeWords (t : RawTree U64) : List U64 :=
  encodeTreeToksWords t.encodePreorder

def encodeBoundedTreeWords (t : BoundedTree U64 TREE_MAX_NODES TREE_MAX_DEPTH) : List U64 :=
  encodeTreeToksWords t.encodeTree

theorem encodeTreeToksWords_length (toks : List (TreeTok U64)) :
    (encodeTreeToksWords toks).length = 2 * toks.length := by
  induction toks with
  | nil => rfl
  | cons tok rest ih =>
      cases tok <;> simp [encodeTreeToksWords, encodeTreeTokWords] at ih ⊢ <;> omega

private noncomputable def treeFoldInnerBody : IRStmt :=
  .seqList
    [ .assignBinOp 6 .sub 6 2
    , .loadWord 13 .scratchBuf 6
    , .assignBinOp 10 .mul 10 3
    , .assignBinOp 10 .add 10 13
    , .assignBinOp 10 .add 10 2
    , .assignBinOp 11 .add 11 2
    , .assignBinOp 12 .ult 11 9
    ]

private noncomputable def treeFoldOuterBody : IRStmt :=
  .seqList
    [ .assignBinOp 5 .sub 5 2
    , .assignBinOp 8 .shl 5 2
    , .loadWord 9 .inBuf 8
    , .assignBinOp 8 .add 8 2
    , .loadWord 10 .inBuf 8
    , .assignBinOp 14 .ult 6 9
    , .ifThenElse 14 (.returnReject 4) .nop
    , .assignConst 11 0#64
    , .assignBinOp 12 .ult 11 9
    , .whileLoop TREE_MAX_NODES 12 treeFoldInnerBody
    , .storeWord .scratchBuf 6 10
    , .assignBinOp 6 .add 6 2
    , .assignBinOp 7 .ugt 5 1
    ]

/-- `WrelaIR` program implementing a right-to-left stack-based structural tree fold over
    canonical preorder `[arity, val]` word streams. -/
noncomputable def treeFoldIR : IRProg where
  name       := "tree_fold"
  mode       := .machine
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .assignConst 1 0#64
    , .assignConst 2 1#64
    , .assignConst 3 3#64
    , .assignConst 4 1#64
    , .assignBinOp 14 .eq 0 1
    , .ifThenElse 14 (.returnReject 4) .nop
    , .assignBinOp 14 .bitAnd 0 2
    , .ifThenElse 14 (.returnReject 4) .nop
    , .assignConst 14 (BitVec.ofNat 64 (2 * TREE_MAX_NODES))
    , .assignBinOp 14 .ugt 0 14
    , .ifThenElse 14 (.returnReject 4) .nop
    , .assignBinOp 5 .shr 0 2
    , .assignConst 6 0#64
    , .assignConst 4 2#64
    , .assignBinOp 7 .ugt 5 1
    , .whileLoop TREE_MAX_NODES 7 treeFoldOuterBody
    , .assignBinOp 14 .ne 6 2
    , .ifThenElse 14 (.returnReject 4) .nop
    , .loadWord 10 .scratchBuf 1
    , .returnOk 10
    ]

theorem treeFoldIR_wf : treeFoldIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

private def ScratchStack (mem : Nat → U64) (stk : List U64) : Prop :=
  ∀ k, k < stk.length → mem (stk.length - 1 - k) = stk.getD k 0#64

private theorem scratchStack_push (mem : Nat → U64) (stk : List U64) (v : U64)
    (h : ScratchStack mem stk) :
    ScratchStack (fun idx => if idx = stk.length then v else mem idx) (v :: stk) := by
  intro k hk
  cases k with
  | zero => simp
  | succ j =>
      simp only [List.length_cons] at hk ⊢
      have hj : j < stk.length := by omega
      have hsub : stk.length + 1 - 1 - (j + 1) = stk.length - 1 - j := by omega
      rw [hsub]; simp only [show stk.length - 1 - j ≠ stk.length by omega, ↓reduceIte, List.getD_cons_succ]
      exact h j hj

private theorem scratchStack_pop (mem : Nat → U64) (v : U64) (stk : List U64)
    (h : ScratchStack mem (v :: stk)) :
    mem stk.length = v ∧ ScratchStack mem stk := by
  constructor
  · simpa using h 0 (by simp)
  · intro k hk
    have h1 := h (k + 1) (by simp; omega)
    have hsub : (v :: stk).length - 1 - (k + 1) = stk.length - 1 - k := by simp; omega
    rw [hsub] at h1; simpa using h1

private theorem treeFold_inner_spec :
    ∀ (fuel : Nat) (popped rest : List U64) (j : Nat) (acc : U64) (st : IRState),
      popped.length ≤ fuel →
      j + popped.length ≤ TREE_MAX_NODES →
      popped.length + rest.length ≤ TREE_MAX_NODES →
      st.slots 2 = 1#64 → st.slots 3 = 3#64 →
      st.slots 6 = BitVec.ofNat 64 (popped.length + rest.length) →
      st.slots 9 = BitVec.ofNat 64 (j + popped.length) →
      st.slots 10 = acc →
      st.slots 11 = BitVec.ofNat 64 j →
      st.slots 12 = (if j < j + popped.length then 1#64 else 0#64) →
      ScratchStack st.scratchMem (popped ++ rest) →
      ∃ st',
        evalWhileFuel (evalIRStmt .machine treeFoldInnerBody) fuel 12 st = .cont st' ∧
        st'.slots 0 = st.slots 0 ∧ st'.slots 1 = st.slots 1 ∧
        st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧
        st'.slots 4 = st.slots 4 ∧ st'.slots 5 = st.slots 5 ∧
        st'.slots 6 = BitVec.ofNat 64 rest.length ∧
        st'.slots 10 = popped.foldl (fun a r => a * 3#64 + r + 1#64) acc ∧
        st'.inMem = st.inMem ∧ st'.scratchMem = st.scratchMem ∧ st'.effects = st.effects
  | 0, popped, rest, j, acc, st, hfuel, _, _, hs2, hs3, hs6, _, hs10, _, hs12, _ => by
      cases popped with
      | nil =>
          simp only [List.length_nil, Nat.zero_add, Nat.add_zero, List.foldl_nil] at hs6 hs12 ⊢
          exact ⟨st, evalWhile_false .machine 0 12 _ st (by simp [hs12]),
            rfl, rfl, hs2, hs3, rfl, rfl, hs6, hs10, rfl, rfl, rfl⟩
      | cons _ _ => simp at hfuel
  | fuel + 1, popped, rest, j, acc, st, hfuel, harity, hsp, hs2, hs3, hs6, hs9, hs10, hs11, hs12, hstk => by
      cases popped with
      | nil =>
          simp only [List.length_nil, Nat.zero_add, Nat.add_zero, List.foldl_nil] at hs6 hs12 ⊢
          exact ⟨st, evalWhile_false .machine (fuel + 1) 12 _ st (by simp [hs12]),
            rfl, rfl, hs2, hs3, rfl, rfl, hs6, hs10, rfl, rfl, rfl⟩
      | cons r tail =>
          simp only [List.length_cons, List.cons_append] at hfuel harity hsp hs6 hs9 hs12 hstk
          have hlt : j < j + (tail.length + 1) := by omega
          rw [evalWhile_true_succ .machine fuel 12 _ st (by simp [hs12, hlt])]
          obtain ⟨htop, hstkTail⟩ := scratchStack_pop st.scratchMem r (tail ++ rest) hstk
          rw [List.length_append] at htop
          have hsub6 : BitVec.ofNat 64 (tail.length + 1 + rest.length) - 1#64 =
              BitVec.ofNat 64 (tail.length + rest.length) := by
            simpa [show tail.length + 1 + rest.length - 1 = tail.length + rest.length by omega] using
              bv64_ofNat_sub (a := tail.length + 1 + rest.length) (b := 1)
                (by omega) (by unfold TREE_MAX_NODES at hsp; omega)
          have hsp_nat : (BitVec.ofNat 64 (tail.length + rest.length)).toNat = tail.length + rest.length :=
            bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hsp; omega)
          have hultNext : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 (j + (tail.length + 1))) =
              decide (j + 1 < j + (tail.length + 1)) :=
            bv64_ult_ofNat (j + 1) (j + (tail.length + 1))
              (by unfold TREE_MAX_NODES at harity; omega) (by unfold TREE_MAX_NODES at harity; omega)
          let stNext : IRState :=
            ((((((st.setSlot 6 (BitVec.ofNat 64 (tail.length + rest.length))).setSlot
              13 r).setSlot 10 (acc * 3#64)).setSlot 10 (acc * 3#64 + r)).setSlot
              10 (acc * 3#64 + r + 1#64)).setSlot 11 (BitVec.ofNat 64 (j + 1))).setSlot
              12 (if j + 1 < j + (tail.length + 1) then 1#64 else 0#64)
          have hstepBody : evalIRStmt .machine treeFoldInnerBody st = .cont stNext := by
            simp only [treeFoldInnerBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_sub, hs6, hs2, hsub6]
            rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [hsp_nat]; unfold TREE_MAX_NODES MAX_ARRAY_LEN at *; omega)]
            simp [stNext, IRState.readBuf, hsp_nat, htop, hs10, hs3, hs2, hs11, hs9, bv64_ofNat_add, hultNext]
          rw [hstepBody]; dsimp only
          obtain ⟨st', hw, h0, h1, h2, h3, h4, h5, h6, h10, hin, hsc, heff⟩ :=
            treeFold_inner_spec fuel tail rest (j + 1) (acc * 3#64 + r + 1#64) stNext
              (by omega) (by omega) (by omega)
              (by simp [stNext, hs2]) (by simp [stNext, hs3]) (by simp [stNext])
              (by simp [stNext, hs9, show j + 1 + tail.length = j + (tail.length + 1) by omega])
              (by simp [stNext]) (by simp [stNext])
              (by simp [stNext, show j + 1 + tail.length = j + (tail.length + 1) by omega])
              hstkTail
          exact ⟨st', hw, by simpa [stNext] using h0, by simpa [stNext] using h1, h2, h3,
            by simpa [stNext] using h4, by simpa [stNext] using h5, h6, by simpa [List.foldl_cons] using h10,
            hin, hsc, heff⟩

private noncomputable def evalOuterSteps : Nat → IRState → IRStepResult
  | 0, st => .cont st
  | n + 1, st =>
      match evalIRStmt .machine treeFoldOuterBody st with
      | .cont st1 => evalOuterSteps n st1
      | .halted r => .halted r
      | .fault    => .fault

private theorem evalOuterSteps_add (a b : Nat) (st : IRState) :
    evalOuterSteps (a + b) st =
      match evalOuterSteps a st with
      | .cont st1 => evalOuterSteps b st1
      | .halted r => .halted r
      | .fault    => .fault := by
  induction a generalizing st with
  | zero => simp [evalOuterSteps]
  | succ k ih =>
      rw [Nat.succ_add]; simp only [evalOuterSteps]
      cases evalIRStmt .machine treeFoldOuterBody st with
      | cont st1 => exact ih st1
      | halted r => rfl
      | fault    => rfl

private theorem evalWhile_of_outerSteps :
    ∀ (n fuel : Nat) (st st' : IRState),
      n ≤ fuel →
      (∀ k, k < n → ∀ s, evalOuterSteps k st = .cont s → (s.slots 7 != 0#64) = true) →
      evalOuterSteps n st = .cont st' →
      (st'.slots 7 != 0#64) = false →
      evalWhileFuel (evalIRStmt .machine treeFoldOuterBody) fuel 7 st = .cont st'
  | 0, fuel, st, st', _, _, hst, hc => by
      simp only [evalOuterSteps, IRStepResult.cont.injEq] at hst; subst hst
      exact evalWhile_false .machine fuel 7 _ st hc
  | n + 1, fuel, st, st', hle, hpos, hst, hc => by
      cases fuel with
      | zero => omega
      | succ f =>
          rw [evalWhile_true_succ .machine f 7 _ st (hpos 0 (Nat.succ_pos _) st rfl)]
          unfold evalOuterSteps at hst
          cases hb : evalIRStmt .machine treeFoldOuterBody st with
          | fault => rw [hb] at hst; cases hst
          | halted r => rw [hb] at hst; cases hst
          | cont st1 =>
              rw [hb] at hst; dsimp only at hst ⊢
              apply evalWhile_of_outerSteps n f st1 st' (by omega)
              · intro k hk s hs; apply hpos (k + 1) (by omega) s; unfold evalOuterSteps; rw [hb]; exact hs
              · exact hst
              · exact hc

private def MemHasToks (mem : Nat → U64) (base : Nat) (toks : List (TreeTok U64)) : Prop :=
  ∀ k (hk : k < toks.length),
    mem (2 * (base + k)) = (match toks[k]'hk with | .leafTok _ => 0#64 | .nodeTok _ arity => BitVec.ofNat 64 arity) ∧
    mem (2 * (base + k) + 1) = (match toks[k]'hk with | .leafTok a => a | .nodeTok a _ => a)

private theorem memHasToks_cons_head {mem : Nat → U64} {base : Nat} {tok : TreeTok U64}
    {rest : List (TreeTok U64)} (h : MemHasToks mem base (tok :: rest)) :
    match tok with
    | .leafTok a       => mem (2 * base) = 0#64 ∧ mem (2 * base + 1) = a
    | .nodeTok a arity => mem (2 * base) = BitVec.ofNat 64 arity ∧ mem (2 * base + 1) = a := by
  have h0 := h 0 (Nat.succ_pos _)
  cases tok <;> simpa using h0

private theorem memHasToks_cons_tail {mem : Nat → U64} {base : Nat} {tok : TreeTok U64}
    {rest : List (TreeTok U64)} (h : MemHasToks mem base (tok :: rest)) :
    MemHasToks mem (base + 1) rest := by
  intro k hk
  have h1 := h (k + 1) (by simp; omega)
  simp only [List.getElem_cons_succ, show base + (k + 1) = base + 1 + k by omega] at h1
  exact h1

private theorem memHasToks_append_left {mem : Nat → U64} {base : Nat}
    {a b : List (TreeTok U64)} (h : MemHasToks mem base (a ++ b)) : MemHasToks mem base a := by
  intro k hk
  have h1 := h k (by simp; omega)
  simp only [List.getElem_append_left hk] at h1
  exact h1

private theorem memHasToks_append_right {mem : Nat → U64} {base : Nat}
    {a b : List (TreeTok U64)} (h : MemHasToks mem base (a ++ b)) : MemHasToks mem (base + a.length) b := by
  intro k hk
  have h1 := h (a.length + k) (by simp; omega)
  simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ← Nat.add_assoc] at h1
  exact h1

private theorem memHasToks_of_encode (toks : List (TreeTok U64)) :
    MemHasToks (fun idx => (encodeTreeToksWords toks).getD idx 0#64) 0 toks := by
  suffices ∀ (xs : List (TreeTok U64)) (pref : List U64), pref.length % 2 = 0 →
      MemHasToks (fun idx => (pref ++ encodeTreeToksWords xs).getD idx 0#64) (pref.length / 2) xs by
    simpa using this toks [] rfl
  intro xs
  induction xs with
  | nil => intro pref _ k hk; cases hk
  | cons tok rest ih =>
      intro pref hmod k hk
      cases k with
      | zero =>
          cases tok with
          | leafTok a =>
              simp only [encodeTreeToksWords, List.map_cons, encodeTreeTokWords, List.flatten_cons,
                Nat.add_zero, show 2 * (pref.length / 2) = pref.length by omega]
              exact ⟨by rw [list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]; simp,
                     by rw [list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]; simp [show pref.length + 1 - pref.length = 1 by omega]⟩
          | nodeTok a arity =>
              simp only [encodeTreeToksWords, List.map_cons, encodeTreeTokWords, List.flatten_cons,
                Nat.add_zero, show 2 * (pref.length / 2) = pref.length by omega]
              exact ⟨by rw [list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]; simp,
                     by rw [list_getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]; simp [show pref.length + 1 - pref.length = 1 by omega]⟩
      | succ j =>
          have hj : j < rest.length := by simp at hk; omega
          have hstep := ih (pref ++ encodeTreeTokWords tok) (by cases tok <;> simp [encodeTreeTokWords] <;> omega) j hj
          have hdiv : (pref.length + (encodeTreeTokWords tok).length) / 2 = pref.length / 2 + 1 := by
            cases tok <;> simp [encodeTreeTokWords] <;> omega
          have happ : pref ++ encodeTreeToksWords (tok :: rest) =
              (pref ++ encodeTreeTokWords tok) ++ encodeTreeToksWords rest := by
            simp [encodeTreeToksWords, List.append_assoc]
          rw [happ]
          simpa [hdiv, show pref.length / 2 + (j + 1) = pref.length / 2 + 1 + j by omega] using hstep

private theorem treeFold_outer_one_step (st : IRState) (base : Nat)
    (arity : Nat) (val : U64) (popped rest : List U64)
    (hbase : base < TREE_MAX_NODES) (harity : arity = popped.length)
    (hsp : popped.length + rest.length < TREE_MAX_NODES)
    (hs1 : st.slots 1 = 0#64) (hs2 : st.slots 2 = 1#64)
    (hs3 : st.slots 3 = 3#64) (hs4 : st.slots 4 = 2#64)
    (hs5 : st.slots 5 = BitVec.ofNat 64 (base + 1))
    (hs6 : st.slots 6 = BitVec.ofNat 64 (popped.length + rest.length))
    (hinA : st.inMem (2 * base) = BitVec.ofNat 64 arity)
    (hinV : st.inMem (2 * base + 1) = val)
    (hstk : ScratchStack st.scratchMem (popped ++ rest)) :
    let resVal := popped.foldl (fun a r => a * 3#64 + r + 1#64) val
    ∃ st',
      evalIRStmt .machine treeFoldOuterBody st = .cont st' ∧
      st'.slots 0 = st.slots 0 ∧ st'.slots 1 = 0#64 ∧
      st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧ st'.slots 4 = 2#64 ∧
      st'.slots 5 = BitVec.ofNat 64 base ∧
      st'.slots 6 = BitVec.ofNat 64 (rest.length + 1) ∧
      st'.slots 7 = (if 0 < base then 1#64 else 0#64) ∧
      st'.inMem = st.inMem ∧
      ScratchStack st'.scratchMem (resVal :: rest) ∧
      st'.effects = st.effects := by
  subst harity; dsimp only
  have hsub5 : BitVec.ofNat 64 (base + 1) - 1#64 = BitVec.ofNat 64 base := by
    simpa using bv64_ofNat_sub (a := base + 1) (b := 1) (by omega) (by unfold TREE_MAX_NODES at hbase; omega)
  have hshl5 : BitVec.ofNat 64 base <<< ((1#64 : U64).toNat % 64) = BitVec.ofNat 64 (2 * base) :=
    bv64_shl1_ofNat (by unfold TREE_MAX_NODES at hbase; omega)
  have h2b_nat : (BitVec.ofNat 64 (2 * base)).toNat = 2 * base := bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hbase; omega)
  have h2b1_nat : (BitVec.ofNat 64 (2 * base + 1)).toNat = 2 * base + 1 := bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hbase; omega)
  have hultSp : BitVec.ult (BitVec.ofNat 64 (popped.length + rest.length)) (BitVec.ofNat 64 popped.length) = false := by
    rw [bv64_ult_ofNat _ _ (by unfold TREE_MAX_NODES at hsp; omega) (by unfold TREE_MAX_NODES at hsp; omega)]
    exact decide_eq_false (by omega)
  have hult0A : BitVec.ult 0#64 (BitVec.ofNat 64 popped.length) = decide (0 < popped.length) :=
    bv64_ult_ofNat 0 popped.length (by decide) (by unfold TREE_MAX_NODES at hsp; omega)
  have hspR_nat : (BitVec.ofNat 64 rest.length).toNat = rest.length := bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hsp; omega)
  have hugtBase : BitVec.ult 0#64 (BitVec.ofNat 64 base) = decide (0 < base) :=
    bv64_ult_ofNat 0 base (by decide) (by unfold TREE_MAX_NODES at hbase; omega)
  simp only [treeFoldOuterBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_sub, evalIRStmt_shl,
    hs5, hs2, hsub5, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 5), hshl5]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [h2b_nat]; unfold TREE_MAX_NODES MAX_ARRAY_LEN at *; omega)]
  simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, h2b_nat, hinA, evalIRStmt_add,
    IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 9),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 5),
    hs2, bv64_ofNat_add]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [h2b1_nat]; unfold TREE_MAX_NODES MAX_ARRAY_LEN at *; omega)]
  simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, h2b1_nat, hinV, evalIRStmt_ult,
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 8),
    hs6, hultSp, Bool.false_eq_true, ↓reduceIte]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop, evalIRStmt_assignConst, evalIRStmt_whileLoop,
    IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 11),
    IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 10),
    IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 8), hult0A, decide_eq_true_eq]
  let stInner : IRState :=
    ((((((((st.setSlot 5 (BitVec.ofNat 64 base)).setSlot 8 (BitVec.ofNat 64 (2 * base))).setSlot
      9 (BitVec.ofNat 64 popped.length)).setSlot 8 (BitVec.ofNat 64 (2 * base + 1))).setSlot
      10 val).setSlot 14 0#64).setSlot 11 0#64).setSlot 12 (if 0 < popped.length then 1#64 else 0#64))
  obtain ⟨stMid, hinner, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm10, hmin, hmsc, hmeff⟩ :=
    treeFold_inner_spec TREE_MAX_NODES popped rest 0 val stInner
      (by omega) (by omega) (by omega)
      (by simp [stInner, hs2]) (by simp [stInner, hs3]) (by simp [stInner, hs6]) (by simp [stInner])
      (by simp [stInner]) (by simp [stInner]) (by simp [stInner]) hstk
  rw [show ((((((((st.setSlot 5 (BitVec.ofNat 64 base)).setSlot 8 (BitVec.ofNat 64 (2 * base))).setSlot
      9 (BitVec.ofNat 64 popped.length)).setSlot 8 (BitVec.ofNat 64 (2 * base + 1))).setSlot
      10 val).setSlot 14 0#64).setSlot 11 0#64).setSlot 12 (if 0 < popped.length then 1#64 else 0#64)) = stInner from rfl, hinner]; dsimp only
  rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by rw [hm6, hspR_nat]; unfold TREE_MAX_NODES MAX_ARRAY_LEN at *; omega)]
  simp only [hm6, hspR_nat, hm10, evalIRStmt_ugt, ir_slots_writeBuf,
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6), hm2, hm5, hm1, bv64_ofNat_add]
  refine ⟨_, rfl, by simpa [stInner] using hm0, by simp [hm1, stInner, hs1], by simp [hm2], by simp [hm3],
    by simp [hm4, stInner, hs4], by simp [hm5, stInner], by simp,
    by simp [stInner, hs1, hugtBase], by simpa [stInner] using hmin, ?_, by simpa [stInner] using hmeff⟩
  simp only [ir_scratchMem_setSlot, IRState.writeBuf]
  rw [hmsc]
  exact scratchStack_push st.scratchMem rest _ (fun k hk => by
    have h1 := hstk (popped.length + k) (by simp; omega)
    have hsub : (popped ++ rest).length - 1 - (popped.length + k) = rest.length - 1 - k := by simp; omega
    rw [hsub] at h1
    rw [h1, list_getD_eq_getElem (popped ++ rest) 0#64 (by simp; omega),
        List.getElem_append_right (Nat.le_add_right _ _), list_getD_eq_getElem rest 0#64 hk]
    simp)

private theorem treeFold_structural_spec :
    (∀ (t : RawTree U64) (base : Nat) (stk : List U64) (st : IRState),
      base + t.nodeCount ≤ TREE_MAX_NODES →
      stk.length + t.nodeCount ≤ TREE_MAX_NODES →
      MemHasToks st.inMem base t.encodePreorder →
      ScratchStack st.scratchMem stk →
      st.slots 1 = 0#64 → st.slots 2 = 1#64 → st.slots 3 = 3#64 → st.slots 4 = 2#64 →
      st.slots 5 = BitVec.ofNat 64 (base + t.nodeCount) →
      st.slots 6 = BitVec.ofNat 64 stk.length →
      st.slots 7 = 1#64 →
      (∀ k, k < t.nodeCount → ∀ s, evalOuterSteps k st = .cont s → (s.slots 7 != 0#64) = true) ∧
      ∃ st',
        evalOuterSteps t.nodeCount st = .cont st' ∧
        st'.slots 1 = 0#64 ∧ st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧ st'.slots 4 = 2#64 ∧
        st'.slots 5 = BitVec.ofNat 64 base ∧
        st'.slots 6 = BitVec.ofNat 64 (stk.length + 1) ∧
        st'.slots 7 = (if 0 < base then 1#64 else 0#64) ∧
        st'.inMem = st.inMem ∧
        ScratchStack st'.scratchMem (rawTreeFold t :: stk) ∧
        st'.effects = st.effects) ∧
    (∀ (ts : List (RawTree U64)) (base : Nat) (stk : List U64) (st : IRState),
      base + RawTree.forestNodeCount ts ≤ TREE_MAX_NODES →
      stk.length + RawTree.forestNodeCount ts ≤ TREE_MAX_NODES →
      MemHasToks st.inMem base (RawTree.encodeForest ts) →
      ScratchStack st.scratchMem stk →
      st.slots 1 = 0#64 → st.slots 2 = 1#64 → st.slots 3 = 3#64 → st.slots 4 = 2#64 →
      st.slots 5 = BitVec.ofNat 64 (base + RawTree.forestNodeCount ts) →
      st.slots 6 = BitVec.ofNat 64 stk.length →
      st.slots 7 = (if 0 < base + RawTree.forestNodeCount ts then 1#64 else 0#64) →
      (∀ k, k < RawTree.forestNodeCount ts → ∀ s, evalOuterSteps k st = .cont s → (s.slots 7 != 0#64) = true) ∧
      ∃ st',
        evalOuterSteps (RawTree.forestNodeCount ts) st = .cont st' ∧
        st'.slots 1 = 0#64 ∧ st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧ st'.slots 4 = 2#64 ∧
        st'.slots 5 = BitVec.ofNat 64 base ∧
        st'.slots 6 = BitVec.ofNat 64 (ts.length + stk.length) ∧
        st'.slots 7 = (if 0 < base then 1#64 else 0#64) ∧
        st'.inMem = st.inMem ∧
        ScratchStack st'.scratchMem (ts.map rawTreeFold ++ stk) ∧
        st'.effects = st.effects) := by
  have hforestLenLe : ∀ ts : List (RawTree U64), ts.length ≤ RawTree.forestNodeCount ts := by
    intro ts; induction ts with
    | nil => simp [RawTree.forestNodeCount]
    | cons c rest ihc => simp only [List.length_cons, RawTree.forestNodeCount]; have := RawTree.nodeCount_pos c; omega
  have hfoldEq : ∀ cs : List (RawTree U64),
      RawTree.foldForest (fun a => a) (fun a rs => rs.foldl (fun acc r => acc * 3#64 + r + 1#64) a) cs =
      cs.map rawTreeFold := by
    intro cs; induction cs with
    | nil => rfl
    | cons c rest ihf => simp [RawTree.foldForest, rawTreeFold, ihf]
  suffices h : ∀ (n : Nat),
      (∀ (t : RawTree U64) (base : Nat) (stk : List U64) (st : IRState),
        t.nodeCount ≤ n →
        base + t.nodeCount ≤ TREE_MAX_NODES → stk.length + t.nodeCount ≤ TREE_MAX_NODES →
        MemHasToks st.inMem base t.encodePreorder → ScratchStack st.scratchMem stk →
        st.slots 1 = 0#64 → st.slots 2 = 1#64 → st.slots 3 = 3#64 → st.slots 4 = 2#64 →
        st.slots 5 = BitVec.ofNat 64 (base + t.nodeCount) →
        st.slots 6 = BitVec.ofNat 64 stk.length → st.slots 7 = 1#64 →
        (∀ k, k < t.nodeCount → ∀ s, evalOuterSteps k st = .cont s → (s.slots 7 != 0#64) = true) ∧
        ∃ st', evalOuterSteps t.nodeCount st = .cont st' ∧
          st'.slots 1 = 0#64 ∧ st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧ st'.slots 4 = 2#64 ∧
          st'.slots 5 = BitVec.ofNat 64 base ∧ st'.slots 6 = BitVec.ofNat 64 (stk.length + 1) ∧
          st'.slots 7 = (if 0 < base then 1#64 else 0#64) ∧ st'.inMem = st.inMem ∧
          ScratchStack st'.scratchMem (rawTreeFold t :: stk) ∧ st'.effects = st.effects) ∧
      (∀ (ts : List (RawTree U64)) (base : Nat) (stk : List U64) (st : IRState),
        RawTree.forestNodeCount ts ≤ n →
        base + RawTree.forestNodeCount ts ≤ TREE_MAX_NODES →
        stk.length + RawTree.forestNodeCount ts ≤ TREE_MAX_NODES →
        MemHasToks st.inMem base (RawTree.encodeForest ts) → ScratchStack st.scratchMem stk →
        st.slots 1 = 0#64 → st.slots 2 = 1#64 → st.slots 3 = 3#64 → st.slots 4 = 2#64 →
        st.slots 5 = BitVec.ofNat 64 (base + RawTree.forestNodeCount ts) →
        st.slots 6 = BitVec.ofNat 64 stk.length →
        st.slots 7 = (if 0 < base + RawTree.forestNodeCount ts then 1#64 else 0#64) →
        (∀ k, k < RawTree.forestNodeCount ts → ∀ s, evalOuterSteps k st = .cont s → (s.slots 7 != 0#64) = true) ∧
        ∃ st', evalOuterSteps (RawTree.forestNodeCount ts) st = .cont st' ∧
          st'.slots 1 = 0#64 ∧ st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧ st'.slots 4 = 2#64 ∧
          st'.slots 5 = BitVec.ofNat 64 base ∧ st'.slots 6 = BitVec.ofNat 64 (ts.length + stk.length) ∧
          st'.slots 7 = (if 0 < base then 1#64 else 0#64) ∧ st'.inMem = st.inMem ∧
          ScratchStack st'.scratchMem (ts.map rawTreeFold ++ stk) ∧ st'.effects = st.effects) by
    exact ⟨fun t b stk st h1 h2 h3 h4 s1 s2 s3 s4 s5 s6 s7 =>
             (h t.nodeCount).1 t b stk st (Nat.le_refl _) h1 h2 h3 h4 s1 s2 s3 s4 s5 s6 s7,
           fun ts b stk st h1 h2 h3 h4 s1 s2 s3 s4 s5 s6 s7 =>
             (h (RawTree.forestNodeCount ts)).2 ts b stk st (Nat.le_refl _) h1 h2 h3 h4 s1 s2 s3 s4 s5 s6 s7⟩
  intro n
  induction n with
  | zero =>
      constructor
      · intro t _ _ _ h0; have := RawTree.nodeCount_pos t; omega
      · intro ts base stk st h0 _ _ _ hstk s1 s2 s3 s4 s5 s6 s7
        cases ts with
        | nil =>
            simp only [RawTree.forestNodeCount, Nat.add_zero, List.length_nil, Nat.zero_add,
              List.map_nil, List.nil_append, evalOuterSteps] at s5 s7 ⊢
            exact ⟨fun _ hk => by omega, st, rfl, s1, s2, s3, s4, s5, s6, s7, rfl, hstk, rfl⟩
        | cons t _ => simp only [RawTree.forestNodeCount] at h0; have := RawTree.nodeCount_pos t; omega
  | succ m ih =>
      have htreeSucc : ∀ (t : RawTree U64) (base : Nat) (stk : List U64) (st : IRState),
          t.nodeCount ≤ m + 1 →
          base + t.nodeCount ≤ TREE_MAX_NODES → stk.length + t.nodeCount ≤ TREE_MAX_NODES →
          MemHasToks st.inMem base t.encodePreorder → ScratchStack st.scratchMem stk →
          st.slots 1 = 0#64 → st.slots 2 = 1#64 → st.slots 3 = 3#64 → st.slots 4 = 2#64 →
          st.slots 5 = BitVec.ofNat 64 (base + t.nodeCount) →
          st.slots 6 = BitVec.ofNat 64 stk.length → st.slots 7 = 1#64 →
          (∀ k, k < t.nodeCount → ∀ s, evalOuterSteps k st = .cont s → (s.slots 7 != 0#64) = true) ∧
          ∃ st', evalOuterSteps t.nodeCount st = .cont st' ∧
            st'.slots 1 = 0#64 ∧ st'.slots 2 = 1#64 ∧ st'.slots 3 = 3#64 ∧ st'.slots 4 = 2#64 ∧
            st'.slots 5 = BitVec.ofNat 64 base ∧ st'.slots 6 = BitVec.ofNat 64 (stk.length + 1) ∧
            st'.slots 7 = (if 0 < base then 1#64 else 0#64) ∧ st'.inMem = st.inMem ∧
            ScratchStack st'.scratchMem (rawTreeFold t :: stk) ∧ st'.effects = st.effects := by
        intro t base stk st hmn hbase hsp htoks hstk s1 s2 s3 s4 s5 s6 s7
        cases t with
        | leaf a =>
            simp only [RawTree.nodeCount] at hmn hbase hsp s5 ⊢
            obtain ⟨hinA, hinV⟩ := memHasToks_cons_head htoks
            obtain ⟨st', hstep, _, s1', s2', s3', s4', s5', s6', s7', hin', hstk', heff'⟩ :=
              treeFold_outer_one_step st base 0 a [] stk (by omega) rfl (by simp; omega)
                s1 s2 s3 s4 s5 (by simpa using s6) hinA hinV (by simpa using hstk)
            refine ⟨fun k hk s hs => ?_, st', ?_, s1', s2', s3', s4', s5', s6', s7', hin', ?_, heff'⟩
            · have hk0 : k = 0 := by omega
              subst hk0; simp only [evalOuterSteps, IRStepResult.cont.injEq] at hs; subst hs; simp [s7]
            · unfold evalOuterSteps; rw [hstep]; rfl
            · simpa [rawTreeFold, RawTree.fold] using hstk'
        | node a cs =>
            simp only [RawTree.nodeCount, RawTree.encodePreorder] at hmn hbase hsp htoks s5 ⊢
            have hcsL := hforestLenLe cs
            obtain ⟨hinA, hinV⟩ := memHasToks_cons_head htoks
            obtain ⟨hcsPos, stMid, hcsSteps, m1, m2, m3, m4, m5, m6, m7, mIn, mStk, mEff⟩ :=
              ih.2 cs (base + 1) stk st (by omega) (by omega) (by omega) (memHasToks_cons_tail htoks) hstk
                s1 s2 s3 s4 (by simpa [Nat.add_assoc, Nat.add_comm] using s5) s6
                (by simp [show 0 < base + 1 + RawTree.forestNodeCount cs by omega, s7])
            have hm7One : stMid.slots 7 = 1#64 := by simpa [show 0 < base + 1 by omega] using m7
            obtain ⟨st', hstep, _, s1', s2', s3', s4', s5', s6', s7', hin', hstk', heff'⟩ :=
              treeFold_outer_one_step stMid base cs.length a (cs.map rawTreeFold) stk
                (by omega) (by simp) (by simp; omega) m1 m2 m3 m4 m5 (by simpa using m6)
                (by rw [mIn]; exact hinA) (by rw [mIn]; exact hinV) mStk
            refine ⟨fun k hk s hs => ?_, st', ?_, s1', s2', s3', s4', s5', s6', s7',
              by rw [hin', mIn], ?_, by rw [heff', mEff]⟩
            · by_cases hkc : k < RawTree.forestNodeCount cs
              · exact hcsPos k hkc s hs
              · have hkEq : k = RawTree.forestNodeCount cs := by omega
                subst hkEq; rw [hcsSteps] at hs; injection hs with hse; subst hse; simp [hm7One]
            · rw [Nat.add_comm 1, evalOuterSteps_add, hcsSteps]; dsimp only; unfold evalOuterSteps; rw [hstep]; rfl
            · simpa [rawTreeFold, RawTree.fold, hfoldEq cs] using hstk'
      refine ⟨htreeSucc, ?_⟩
      intro ts base stk st hmn hbase hsp htoks hstk s1 s2 s3 s4 s5 s6 s7
      cases ts with
      | nil =>
          simp only [RawTree.forestNodeCount, Nat.add_zero, List.length_nil, Nat.zero_add,
            List.map_nil, List.nil_append, evalOuterSteps] at s5 s7 ⊢
          exact ⟨fun _ hk => by omega, st, rfl, s1, s2, s3, s4, s5, s6, s7, rfl, hstk, rfl⟩
      | cons t rest =>
          simp only [RawTree.forestNodeCount, RawTree.encodeForest] at hmn hbase hsp htoks s5 s7 ⊢
          have hposT := RawTree.nodeCount_pos t
          have hrLen := hforestLenLe rest
          have htoksT := memHasToks_append_left htoks
          have htoksR := memHasToks_append_right htoks
          rw [RawTree.encodePreorder_length] at htoksR
          have hs7One : st.slots 7 = 1#64 := by
            simpa [show 0 < base + (t.nodeCount + RawTree.forestNodeCount rest) by omega] using s7
          obtain ⟨hrPos, stMid, hrSteps, m1, m2, m3, m4, m5, m6, m7, mIn, mStk, mEff⟩ :=
            ih.2 rest (base + t.nodeCount) stk st (by omega) (by omega) (by omega)
              htoksR hstk s1 s2 s3 s4 (by simpa [Nat.add_assoc] using s5) s6
              (by simp [show 0 < base + t.nodeCount + RawTree.forestNodeCount rest by omega, hs7One])
          have hm7One : stMid.slots 7 = 1#64 := by simpa [show 0 < base + t.nodeCount by omega] using m7
          obtain ⟨htPos, stF, htSteps, f1, f2, f3, f4, f5, f6, f7, fIn, fStk, fEff⟩ :=
            htreeSucc t base (rest.map rawTreeFold ++ stk) stMid (by omega) (by omega) (by simp; omega)
              (by rw [mIn]; exact htoksT) mStk m1 m2 m3 m4 m5
              (by simpa [List.length_append, List.length_map] using m6) hm7One
          refine ⟨fun k hk s hs => ?_, stF, ?_, f1, f2, f3, f4, f5, ?_, f7,
            by rw [fIn, mIn], by simpa using fStk, by rw [fEff, mEff]⟩
          · by_cases hkr : k < RawTree.forestNodeCount rest
            · exact hrPos k hkr s hs
            · have hkSplit : k = RawTree.forestNodeCount rest + (k - RawTree.forestNodeCount rest) := by omega
              rw [hkSplit, evalOuterSteps_add, hrSteps] at hs
              exact htPos (k - RawTree.forestNodeCount rest) (by omega) s hs
          · rw [Nat.add_comm t.nodeCount, evalOuterSteps_add, hrSteps]; exact htSteps
          · rw [f6]; exact congrArg (BitVec.ofNat 64) (by simp [List.length_append, List.length_map]; omega)

/-- **Target-Independent Theorem #3 (`treeFoldIR_correct`)**. -/
theorem treeFoldIR_correct (t : BoundedTree U64 TREE_MAX_NODES TREE_MAX_DEPTH) :
    evalIRProg treeFoldIR (IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64) =
      some { status := 1#64, reply := rawTreeFold t.tree, outWords := [], effects := [] } := by
  have hncPos : 1 ≤ t.tree.nodeCount := RawTree.nodeCount_pos t.tree
  have hncLe : t.tree.nodeCount ≤ TREE_MAX_NODES := t.nodesOk
  have hlen : (encodeBoundedTreeWords t).length = 2 * t.tree.nodeCount := by
    unfold encodeBoundedTreeWords BoundedTree.encodeTree
    rw [encodeTreeToksWords_length, RawTree.encodePreorder_length]
  have hn_ne0 : (BitVec.ofNat 64 (2 * t.tree.nodeCount) == 0#64) = false := by
    apply beq_false_of_ne; intro h
    have hnat := congrArg BitVec.toNat h
    rw [bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hncLe; omega)] at hnat
    have h0 : (0#64 : U64).toNat = 0 := rfl; rw [h0] at hnat; omega
  have hn_even : (BitVec.ofNat 64 (2 * t.tree.nodeCount) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hncLe; omega)]
    have h1 : (1#64 : U64).toNat = 1 := rfl
    have h0 : (0#64 : U64).toNat = 0 := rfl
    rw [h1, h0, Nat.and_one_is_mod]; omega
  have hn_le : BitVec.ult (BitVec.ofNat 64 (2 * TREE_MAX_NODES)) (BitVec.ofNat 64 (2 * t.tree.nodeCount)) = false := by
    rw [bv64_ult_ofNat _ _ (by decide) (by unfold TREE_MAX_NODES at hncLe; omega)]
    exact decide_eq_false (by omega)
  have hshr : BitVec.ushiftRight (BitVec.ofNat 64 (2 * t.tree.nodeCount)) ((1#64 : U64).toNat % 64) =
      BitVec.ofNat 64 t.tree.nodeCount := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : U64).toNat % 64 = 1 := rfl
    rw [h1]
    change ((BitVec.ofNat 64 (2 * t.tree.nodeCount)) >>> 1).toNat = (BitVec.ofNat 64 t.tree.nodeCount).toNat
    rw [BitVec.toNat_ushiftRight, bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hncLe; omega),
        bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hncLe; omega), Nat.shiftRight_eq_div_pow]
    omega
  have hugt0 : BitVec.ult 0#64 (BitVec.ofNat 64 t.tree.nodeCount) = true := by
    rw [bv64_ult_ofNat 0 _ (by decide) (by unfold TREE_MAX_NODES at hncLe; omega)]
    exact decide_eq_true (by omega)
  unfold evalIRProg
  have hinit0 : (initIRState (IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64)).slots 0 =
      BitVec.ofNat 64 (2 * t.tree.nodeCount) := by simp [initIRState, IRInput.ofMachine, hlen]
  simp only [treeFoldIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_eq,
    IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 3),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 2),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 1),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 3),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 2),
    hinit0, hn_ne0, Bool.false_eq_true, ↓reduceIte]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop, evalIRStmt_bitAnd, IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 4), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 3),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 2), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 1),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 3), IRState.setSlot_same, hinit0, hn_even]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop, evalIRStmt_ugt, IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 3), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 2),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 1), hinit0, hn_le,
    Bool.false_eq_true, ↓reduceIte]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop, evalIRStmt_shr, evalIRStmt_whileLoop,
    IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 4), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 3),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 2), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 1),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 3), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 4),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 3),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 2),
    hinit0, hshr, hugt0, ↓reduceIte]
  let sInit : IRState :=
    ((((((((((((initIRState (IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64)).setSlot
      1 0#64).setSlot 2 1#64).setSlot 3 3#64).setSlot 4 1#64).setSlot 14 0#64).setSlot
      14 0#64).setSlot 14 (BitVec.ofNat 64 (2 * TREE_MAX_NODES))).setSlot 14 0#64).setSlot
      5 (BitVec.ofNat 64 t.tree.nodeCount)).setSlot 6 0#64).setSlot 4 2#64).setSlot 7 1#64
  have htoks0 : MemHasToks (fun k => (encodeBoundedTreeWords t).getD k 0#64) 0 t.tree.encodePreorder :=
    memHasToks_of_encode t.tree.encodePreorder
  obtain ⟨hpos, stF, hsteps, f1, f2, _, _, _, f6, f7, _, fStk, fEff⟩ :=
    treeFold_structural_spec.1 t.tree 0 [] sInit (by omega) (by simp; omega)
      (by simpa [sInit, initIRState, IRInput.ofMachine] using htoks0)
      (fun k hk => by cases hk)
      (by simp [sInit]) (by simp [sInit]) (by simp [sInit]) (by simp [sInit])
      (by simp [sInit]) (by simp [sInit]) (by simp [sInit])
  have hwhile := evalWhile_of_outerSteps t.tree.nodeCount TREE_MAX_NODES sInit stF hncLe hpos hsteps (by simp [f7])
  rw [show ((((((((((((initIRState (IRInput.ofMachine (encodeBoundedTreeWords t) 0#64 0#64 0#64 0#64)).setSlot
      1 0#64).setSlot 2 1#64).setSlot 3 3#64).setSlot 4 1#64).setSlot 14 0#64).setSlot
      14 0#64).setSlot 14 (BitVec.ofNat 64 (2 * TREE_MAX_NODES))).setSlot 14 0#64).setSlot
      5 (BitVec.ofNat 64 t.tree.nodeCount)).setSlot 6 0#64).setSlot 4 2#64).setSlot 7 1#64 = sInit from rfl, hwhile]; dsimp only
  simp only [evalIRStmt_ne, f6, f2]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop]
  rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [f1]; decide)]
  have hroot : stF.scratchMem 0 = rawTreeFold t.tree := by simpa using fStk 0 (by simp)
  simp [IRState.readBuf, f1, fEff, sInit, initIRState, readIROutWords, hroot]

theorem treeFoldIR_rejects_malformed :
    (evalIRProg treeFoldIR (IRInput.ofMachine [] 0#64 0#64 0#64 0#64) =
      some { status := 0#64, reply := 1#64, outWords := [], effects := [] }) ∧
    (evalIRProg treeFoldIR (IRInput.ofMachine [0#64] 0#64 0#64 0#64 0#64) =
      some { status := 0#64, reply := 1#64, outWords := [], effects := [] }) ∧
    (evalIRProg treeFoldIR (IRInput.ofMachine [2#64, 10#64, 0#64, 5#64] 0#64 0#64 0#64 0#64) =
      some { status := 0#64, reply := 2#64, outWords := [], effects := [] }) ∧
    (evalIRProg treeFoldIR (IRInput.ofMachine [0#64, 5#64, 0#64, 6#64] 0#64 0#64 0#64 0#64) =
      some { status := 0#64, reply := 2#64, outWords := [], effects := [] }) := by
  decide

def HasWellFoundedDepth {n : Nat} (parent : Fin n → Option (Fin n)) : Prop :=
  ∃ depth : Fin n → Nat, ∀ i p, parent i = some p → depth p < depth i

theorem cyclic_parent_array_rejected :
    let cyclicParent : Fin 2 → Option (Fin 2) :=
      fun i => if i.val = 0 then some ⟨1, by decide⟩ else some ⟨0, by decide⟩
    ¬ HasWellFoundedDepth cyclicParent := by
  intro cyclicParent
  rintro ⟨d, hd⟩
  have h0 : d ⟨1, by decide⟩ < d ⟨0, by decide⟩ := hd ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
  have h1 : d ⟨0, by decide⟩ < d ⟨1, by decide⟩ := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  omega

/-! ============================================================================
    4. Program #4: `keyedRunningSumIR` — Keyed DBSP-Style Running Sum
    ============================================================================ -/

def DBSP_KEYS : Nat := 8
def DBSP_BATCH_MAX : Nat := 16

def u64AddGroup : DbspGroup U64 where
  zero      := 0#64
  add       := (· + ·)
  neg       := (- ·)
  add_assoc := BitVec.add_assoc
  add_comm  := BitVec.add_comm
  zero_add  := BitVec.zero_add
  add_neg   := fun a => by
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    by_cases h0 : a.toNat = 0
    · simp [h0]
    · have hmod : (2 ^ 64 - a.toNat) % 2 ^ 64 = 2 ^ 64 - a.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hsum : a.toNat + (2 ^ 64 - a.toNat) = 2 ^ 64 := by omega
      rw [hsum]

def encodeDeltaBatch (b : KeyedDelta U64) : List U64 :=
  b.flatMap (fun kd => [kd.1, kd.2])

theorem encodeDeltaBatch_length (b : KeyedDelta U64) :
    (encodeDeltaBatch b).length = 2 * b.length := by
  induction b with
  | nil => rfl
  | cons kd rest ih =>
      rcases kd with ⟨k, d⟩
      simp only [encodeDeltaBatch, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

theorem encodeDeltaBatch_key_val (b : KeyedDelta U64) :
    ∀ j (hj : j < b.length),
      (encodeDeltaBatch b).getD (2 * j) 0#64 = (b[j]'hj).1 ∧
      (encodeDeltaBatch b).getD (2 * j + 1) 0#64 = (b[j]'hj).2 := by
  induction b with
  | nil => intro j hj; cases hj
  | cons kd rest ih =>
      rcases kd with ⟨k, d⟩
      intro j hj
      cases j with
      | zero => simp [encodeDeltaBatch]
      | succ j' =>
          have hj' : j' < rest.length := by simp at hj; omega
          simpa [encodeDeltaBatch, show 2 * (j' + 1) = 2 * j' + 2 by omega,
                 show 2 * (j' + 1) + 1 = 2 * j' + 3 by omega] using ih j' hj'

def ValidKeyedBatch (b : KeyedDelta U64) : Prop :=
  b.length ≤ DBSP_BATCH_MAX ∧ ∀ p ∈ b, p.1.toNat < DBSP_KEYS

def mkKeyedSumInput (st : List U64) (b : KeyedDelta U64) : IRInput :=
  IRInput.ofMachine (st ++ encodeDeltaBatch b) (BitVec.ofNat 64 b.length) 0#64 0#64 0#64

def keyedStateOfList (st : List U64) : KeyedState U64 :=
  fun k => if k.toNat < DBSP_KEYS then st.getD k.toNat 0#64 else 0#64

def listOfKeyedState (ks : KeyedState U64) : List U64 :=
  (List.range DBSP_KEYS).map (fun k => ks (BitVec.ofNat 64 k))

def sumU64List (xs : List U64) : U64 :=
  xs.foldr (· + ·) 0#64

private noncomputable def keyedCopyBody : IRStmt :=
  .seqList [ .loadWord 9 .inBuf 5, .storeWord .outBuf 5 9, .assignBinOp 5 .add 5 6, .assignBinOp 8 .ult 5 7 ]

private noncomputable def keyedValBody : IRStmt :=
  .seqList
    [ .assignBinOp 9 .shl 5 6, .assignBinOp 9 .add 9 7, .loadWord 11 .inBuf 9
    , .assignBinOp 10 .uge 11 7, .ifThenElse 10 (.returnReject 14) .nop
    , .assignBinOp 5 .add 5 6, .assignBinOp 8 .ult 5 1 ]

private noncomputable def keyedApplyBody : IRStmt :=
  .seqList
    [ .assignBinOp 9 .shl 5 6, .assignBinOp 9 .add 9 7, .loadWord 11 .inBuf 9
    , .assignBinOp 9 .add 9 6, .loadWord 12 .inBuf 9, .loadWord 13 .outBuf 11
    , .assignBinOp 13 .add 13 12, .storeWord .outBuf 11 13
    , .assignBinOp 5 .add 5 6, .assignBinOp 8 .ult 5 1 ]

private noncomputable def keyedTotalBody : IRStmt :=
  .seqList [ .loadWord 9 .outBuf 5, .assignBinOp 15 .add 15 9, .assignBinOp 5 .add 5 6, .assignBinOp 8 .ult 5 7 ]

/-- `WrelaIR` program implementing a keyed DBSP-style running sum over 8 keys (`0..7`). -/
noncomputable def keyedRunningSumIR : IRProg where
  name       := "keyed_running_sum"
  mode       := .machine
  outWords   := DBSP_KEYS
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .assignConst 7 (BitVec.ofNat 64 DBSP_KEYS)
    , .assignBinOp 8 .ult 5 7
    , .whileLoop DBSP_KEYS 8 keyedCopyBody
    , .assignConst 9 (BitVec.ofNat 64 DBSP_BATCH_MAX)
    , .assignBinOp 10 .ugt 1 9
    , .ifThenElse 10 (.returnReject 6) .nop
    , .assignBinOp 9 .shl 1 6
    , .assignBinOp 9 .add 9 7
    , .assignBinOp 10 .ne 0 9
    , .ifThenElse 10 (.returnReject 6) .nop
    , .assignConst 5 0#64
    , .assignBinOp 8 .ult 5 1
    , .assignConst 14 2#64
    , .whileLoop DBSP_BATCH_MAX 8 keyedValBody
    , .assignConst 5 0#64
    , .assignBinOp 8 .ult 5 1
    , .whileLoop DBSP_BATCH_MAX 8 keyedApplyBody
    , .assignConst 15 0#64
    , .assignConst 5 0#64
    , .assignBinOp 8 .ult 5 7
    , .whileLoop DBSP_KEYS 8 keyedTotalBody
    , .returnOk 15
    ]

theorem keyedRunningSumIR_wf : keyedRunningSumIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

private theorem keyedSum_copy_loop (st0 : List U64) (b : KeyedDelta U64) (hlen : st0.length = DBSP_KEYS) :
    ∀ (rem i : Nat) (ir : IRState),
      i + rem = DBSP_KEYS →
      ir.slots 0 = BitVec.ofNat 64 (8 + 2 * b.length) →
      ir.slots 1 = BitVec.ofNat 64 b.length →
      ir.slots 5 = BitVec.ofNat 64 i → ir.slots 6 = 1#64 → ir.slots 7 = 8#64 →
      ir.slots 8 = (if i < DBSP_KEYS then 1#64 else 0#64) →
      ir.inMem = (fun k => (st0 ++ encodeDeltaBatch b).getD k 0#64) →
      (∀ k, k < i → ir.outMem k = st0.getD k 0#64) → ir.effects = [] →
      ∃ ir',
        evalWhileFuel (evalIRStmt .machine keyedCopyBody) rem 8 ir = .cont ir' ∧
        ir'.slots 0 = ir.slots 0 ∧ ir'.slots 1 = ir.slots 1 ∧
        ir'.slots 6 = 1#64 ∧ ir'.slots 7 = 8#64 ∧ ir'.inMem = ir.inMem ∧
        (∀ k, k < DBSP_KEYS → ir'.outMem k = st0.getD k 0#64) ∧ ir'.effects = []
  | 0, i, ir, hsum, _, _, _, hs6, hs7, hs8, _, hout, heff => by
      have hi : i = DBSP_KEYS := by omega
      subst hi; exact ⟨ir, evalWhile_false .machine 0 8 _ ir (by simp [hs8]), rfl, rfl, hs6, hs7, rfl, hout, heff⟩
  | rem + 1, i, ir, hsum, hs0, hs1, hs5, hs6, hs7, hs8, hin, hout, heff => by
      have hlt : i < DBSP_KEYS := by omega
      rw [evalWhile_true_succ .machine rem 8 _ ir (by simp [hs8, hlt])]
      have hi_nat : (BitVec.ofNat 64 i).toNat = i := bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hlt; omega)
      have hinI : ir.inMem i = st0.getD i 0#64 := by
        rw [hin]; dsimp only
        rw [list_getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
            list_getD_eq_getElem _ _ (by omega)]
      have hultN : BitVec.ult (BitVec.ofNat 64 (i + 1)) 8#64 = decide (i + 1 < DBSP_KEYS) :=
        bv64_ult_ofNat (i + 1) 8 (by unfold DBSP_KEYS at hlt; omega) (by decide)
      let irNext : IRState :=
        (((ir.setSlot 9 (st0.getD i 0#64)).writeBuf .outBuf i (st0.getD i 0#64)).setSlot
          5 (BitVec.ofNat 64 (i + 1))).setSlot 8 (if i + 1 < DBSP_KEYS then 1#64 else 0#64)
      have hstep : evalIRStmt .machine keyedCopyBody ir = .cont irNext := by
        simp only [keyedCopyBody, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs5, hi_nat]; unfold DBSP_KEYS MAX_ARRAY_LEN at *; omega)]
        simp only [IRState.readBuf, hs5, hi_nat, hinI]
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp [hs5, hi_nat]; unfold DBSP_KEYS MAX_ARRAY_LEN at *; omega)]
        simp [irNext, hs5, hi_nat, hs6, hs7, bv64_ofNat_add, hultN]
      rw [hstep]; dsimp only
      obtain ⟨ir', hw, h0, h1, h6, h7, hmem, ho, he⟩ :=
        keyedSum_copy_loop st0 b hlen rem (i + 1) irNext (by omega)
          (by simp [irNext, hs0]) (by simp [irNext, hs1]) (by simp [irNext])
          (by simp [irNext, hs6]) (by simp [irNext, hs7]) (by simp [irNext])
          (by simpa [irNext] using hin)
          (fun k hk => by
            simp only [irNext, ir_outMem_setSlot, IRState.writeBuf]
            by_cases hki : k = i
            · subst hki; simp
            · simp only [hki, ↓reduceIte]; exact hout k (by omega))
          (by simpa [irNext] using heff)
      exact ⟨ir', hw, by simpa [irNext, hs0] using h0, by simpa [irNext, hs1] using h1,
        h6, h7, by simpa [irNext, hin] using hmem, ho, he⟩

private theorem keyedSum_validate_loop (st0 : List U64) (b : KeyedDelta U64)
    (hlen : st0.length = DBSP_KEYS) (hval : ValidKeyedBatch b) :
    ∀ (fuel j : Nat) (ir : IRState),
      b.length - j ≤ fuel → j ≤ b.length →
      ir.slots 1 = BitVec.ofNat 64 b.length → ir.slots 5 = BitVec.ofNat 64 j →
      ir.slots 6 = 1#64 → ir.slots 7 = 8#64 →
      ir.slots 8 = (if j < b.length then 1#64 else 0#64) →
      ir.inMem = (fun k => (st0 ++ encodeDeltaBatch b).getD k 0#64) →
      ∃ ir',
        evalWhileFuel (evalIRStmt .machine keyedValBody) fuel 8 ir = .cont ir' ∧
        ir'.slots 1 = ir.slots 1 ∧ ir'.slots 6 = 1#64 ∧ ir'.slots 7 = 8#64 ∧
        ir'.inMem = ir.inMem ∧ ir'.outMem = ir.outMem ∧ ir'.effects = ir.effects
  | 0, j, ir, hfuel, hle, _, _, hs6, hs7, hs8, _ => by
      have hj : j = b.length := by omega
      subst hj; exact ⟨ir, evalWhile_false .machine 0 8 _ ir (by simp [hs8]), rfl, hs6, hs7, rfl, rfl, rfl⟩
  | fuel + 1, j, ir, hfuel, hle, hs1, hs5, hs6, hs7, hs8, hin => by
      by_cases hlt : j < b.length
      · rw [evalWhile_true_succ .machine fuel 8 _ ir (by simp [hs8, hlt])]
        have hbl : b.length ≤ DBSP_BATCH_MAX := hval.1
        have hshl := bv64_shl1_ofNat (k := j) (by unfold DBSP_BATCH_MAX at hbl; omega)
        have haddr_nat : (BitVec.ofNat 64 (2 * j + 8)).toNat = 2 * j + 8 :=
          bv64_toNat_ofNat_lt (by unfold DBSP_BATCH_MAX at hbl; omega)
        have hkv := encodeDeltaBatch_key_val b j hlt
        have hinK : ir.inMem (2 * j + 8) = (b[j]'hlt).1 := by
          rw [hin]; dsimp only
          rw [list_getD_append_right _ _ _ (by unfold DBSP_KEYS at hlen; omega),
              show 2 * j + 8 - st0.length = 2 * j by unfold DBSP_KEYS at hlen; omega]
          exact hkv.1
        have hkLt8 : (b[j]'hlt).1.toNat < 8 := hval.2 (b[j]'hlt) (List.getElem_mem hlt)
        have hugeF : (!BitVec.ult (b[j]'hlt).1 8#64) = false := by
          have : BitVec.ult (b[j]'hlt).1 8#64 = true := (bv64_ult_iff _ _).mpr hkLt8
          simp [this]
        have hultN : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 b.length) = decide (j + 1 < b.length) :=
          bv64_ult_ofNat (j + 1) b.length (by unfold DBSP_BATCH_MAX at hbl; omega) (by unfold DBSP_BATCH_MAX at hbl; omega)
        let irNext : IRState :=
          (((((ir.setSlot 9 (BitVec.ofNat 64 (2 * j))).setSlot 9 (BitVec.ofNat 64 (2 * j + 8))).setSlot
            11 (b[j]'hlt).1).setSlot 10 0#64).setSlot 5 (BitVec.ofNat 64 (j + 1))).setSlot
            8 (if j + 1 < b.length then 1#64 else 0#64)
        have hstep : evalIRStmt .machine keyedValBody ir = .cont irNext := by
          simp only [keyedValBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_shl, evalIRStmt_add,
            hs5, hs6, hshl, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9), hs7, bv64_ofNat_add]
          rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [haddr_nat]; unfold DBSP_BATCH_MAX MAX_ARRAY_LEN at *; omega)]
          simp only [IRState.readBuf, IRState.setSlot_same, ir_inMem_setSlot, haddr_nat, hinK, evalIRStmt_uge,
            IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
            hs7, hugeF, Bool.false_eq_true, ↓reduceIte]
          rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
          simp [irNext, hs5, hs6, hs1, bv64_ofNat_add, hultN]
        rw [hstep]; dsimp only
        obtain ⟨ir', hw, h1, h6, h7, hm, ho, he⟩ :=
          keyedSum_validate_loop st0 b hlen hval fuel (j + 1) irNext (by omega) (by omega)
            (by simp [irNext, hs1]) (by simp [irNext]) (by simp [irNext, hs6]) (by simp [irNext, hs7]) (by simp [irNext]) hin
        exact ⟨ir', hw, by simpa [irNext, hs1] using h1, h6, h7, hm, ho, he⟩
      · have hj : j = b.length := by omega
        subst hj; exact ⟨ir, evalWhile_false .machine (fuel + 1) 8 _ ir (by simp [hs8]), rfl, hs6, hs7, rfl, rfl, rfl⟩

private theorem keyedSum_apply_loop (st0 : List U64) (b : KeyedDelta U64)
    (hlen : st0.length = DBSP_KEYS) (hval : ValidKeyedBatch b) :
    ∀ (fuel j : Nat) (ir : IRState) (ks : KeyedState U64),
      b.length - j ≤ fuel → j ≤ b.length →
      ir.slots 1 = BitVec.ofNat 64 b.length → ir.slots 5 = BitVec.ofNat 64 j →
      ir.slots 6 = 1#64 → ir.slots 7 = 8#64 →
      ir.slots 8 = (if j < b.length then 1#64 else 0#64) →
      ir.inMem = (fun k => (st0 ++ encodeDeltaBatch b).getD k 0#64) →
      (∀ k, k < DBSP_KEYS → ir.outMem k = ks (BitVec.ofNat 64 k)) → ir.effects = [] →
      ∃ ir',
        evalWhileFuel (evalIRStmt .machine keyedApplyBody) fuel 8 ir = .cont ir' ∧
        ir'.slots 6 = 1#64 ∧ ir'.slots 7 = 8#64 ∧
        (∀ k, k < DBSP_KEYS →
          ir'.outMem k = dbspKeyedApplyDelta u64AddGroup ks (b.drop j) (BitVec.ofNat 64 k)) ∧
        ir'.effects = []
  | 0, j, ir, ks, hfuel, hle, _, _, hs6, hs7, hs8, _, hout, heff => by
      have hj : j = b.length := by omega
      subst hj
      exact ⟨ir, evalWhile_false .machine 0 8 _ ir (by simp [hs8]), hs6, hs7,
        fun k hk => by simp [List.drop_length, dbspKeyedApplyDelta, hout k hk], heff⟩
  | fuel + 1, j, ir, ks, hfuel, hle, hs1, hs5, hs6, hs7, hs8, hin, hout, heff => by
      by_cases hlt : j < b.length
      · rw [evalWhile_true_succ .machine fuel 8 _ ir (by simp [hs8, hlt])]
        have hbl : b.length ≤ DBSP_BATCH_MAX := hval.1
        have hshl := bv64_shl1_ofNat (k := j) (by unfold DBSP_BATCH_MAX at hbl; omega)
        have haddr0_nat : (BitVec.ofNat 64 (2 * j + 8)).toNat = 2 * j + 8 := bv64_toNat_ofNat_lt (by unfold DBSP_BATCH_MAX at hbl; omega)
        have haddr1_nat : (BitVec.ofNat 64 (2 * j + 8 + 1)).toNat = 2 * j + 8 + 1 := bv64_toNat_ofNat_lt (by unfold DBSP_BATCH_MAX at hbl; omega)
        have hkv := encodeDeltaBatch_key_val b j hlt
        let key := (b[j]'hlt).1
        let dlt := (b[j]'hlt).2
        have hkLt8 : key.toNat < DBSP_KEYS := hval.2 (b[j]'hlt) (List.getElem_mem hlt)
        have hinK : ir.inMem (2 * j + 8) = key := by
          rw [hin]; dsimp only
          rw [list_getD_append_right _ _ _ (by unfold DBSP_KEYS at hlen; omega),
              show 2 * j + 8 - st0.length = 2 * j by unfold DBSP_KEYS at hlen; omega]
          exact hkv.1
        have hinD : ir.inMem (2 * j + 8 + 1) = dlt := by
          rw [hin]; dsimp only
          rw [list_getD_append_right _ _ _ (by unfold DBSP_KEYS at hlen; omega),
              show 2 * j + 8 + 1 - st0.length = 2 * j + 1 by unfold DBSP_KEYS at hlen; omega]
          exact hkv.2
        have hkeyBv : BitVec.ofNat 64 key.toNat = key := BitVec.eq_of_toNat_eq (by simp)
        have houtKey : ir.outMem key.toNat = ks key := by rw [hout key.toNat hkLt8, hkeyBv]
        have hultN : BitVec.ult (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 b.length) = decide (j + 1 < b.length) :=
          bv64_ult_ofNat (j + 1) b.length (by unfold DBSP_BATCH_MAX at hbl; omega) (by unfold DBSP_BATCH_MAX at hbl; omega)
        let irNext : IRState :=
          (((((((((ir.setSlot 9 (BitVec.ofNat 64 (2 * j))).setSlot 9 (BitVec.ofNat 64 (2 * j + 8))).setSlot
            11 key).setSlot 9 (BitVec.ofNat 64 (2 * j + 8 + 1))).setSlot 12 dlt).setSlot
            13 (ks key)).setSlot 13 (ks key + dlt)).writeBuf .outBuf key.toNat (ks key + dlt)).setSlot
            5 (BitVec.ofNat 64 (j + 1))).setSlot 8 (if j + 1 < b.length then 1#64 else 0#64)
        have hstep : evalIRStmt .machine keyedApplyBody ir = .cont irNext := by
          simp only [keyedApplyBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_shl, evalIRStmt_add,
            hs5, hs6, hshl, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9), hs7, bv64_ofNat_add]
          rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [haddr0_nat]; unfold DBSP_BATCH_MAX MAX_ARRAY_LEN at *; omega)]
          simp only [IRState.readBuf, IRState.setSlot_same, ir_inMem_setSlot, haddr0_nat, hinK,
            IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
            IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9), hs6, bv64_ofNat_add]
          rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp [haddr1_nat]; unfold DBSP_BATCH_MAX MAX_ARRAY_LEN at *; omega)]
          simp only [IRState.readBuf, IRState.setSlot_same, ir_inMem_setSlot, haddr1_nat, hinD]
          rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; unfold DBSP_KEYS MAX_ARRAY_LEN at *; omega)]
          simp only [IRState.readBuf, IRState.setSlot_same,
            IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 12),
            IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 9), ir_outMem_setSlot, houtKey]
          rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; unfold DBSP_KEYS MAX_ARRAY_LEN at *; omega)]
          simp [irNext, hs5, hs6, hs1, bv64_ofNat_add, hultN]
        rw [hstep]; dsimp only
        let ksNext := keyedStateUpdate u64AddGroup ks (b[j]'hlt)
        have hdropJ : b.drop j = (b[j]'hlt) :: b.drop (j + 1) := list_drop_eq_cons b hlt
        obtain ⟨ir', hw, h6, h7, ho, he⟩ :=
          keyedSum_apply_loop st0 b hlen hval fuel (j + 1) irNext ksNext (by omega) (by omega)
            (by simp [irNext, hs1]) (by simp [irNext]) (by simp [irNext, hs6]) (by simp [irNext, hs7]) (by simp [irNext])
            (by simpa [irNext] using hin)
            (fun k hk => by
              simp only [irNext, ir_outMem_setSlot, IRState.writeBuf, ksNext, keyedStateUpdate, u64AddGroup]
              have hkNat : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hk; omega)
              by_cases hkeq : k = key.toNat
              · subst hkeq; simp [hkeyBv, key, dlt]
              · have hneBv : (key == BitVec.ofNat 64 k) = false := by
                  apply beq_false_of_ne; intro h; apply hkeq; rw [← hkNat, ← h]
                simp only [hkeq, ↓reduceIte]
                change ir.outMem k = if (key == BitVec.ofNat 64 k) = true then ks (BitVec.ofNat 64 k) + dlt else ks (BitVec.ofNat 64 k)
                rw [hneBv]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hout k hk)
            (by simpa [irNext] using heff)
        refine ⟨ir', hw, h6, h7, fun k hk => ?_, he⟩
        rw [hdropJ, dbspKeyedApplyDelta, List.foldl_cons]; exact ho k hk
      · have hj : j = b.length := by omega
        subst hj
        exact ⟨ir, evalWhile_false .machine (fuel + 1) 8 _ ir (by simp [hs8]), hs6, hs7,
          fun k hk => by simp [List.drop_length, dbspKeyedApplyDelta, hout k hk], heff⟩

private theorem keyedSum_total_loop (ks : KeyedState U64) :
    ∀ (rem i : Nat) (acc : U64) (ir : IRState),
      i + rem = DBSP_KEYS →
      ir.slots 5 = BitVec.ofNat 64 i → ir.slots 6 = 1#64 → ir.slots 7 = 8#64 →
      ir.slots 8 = (if i < DBSP_KEYS then 1#64 else 0#64) → ir.slots 15 = acc →
      (∀ k, k < DBSP_KEYS → ir.outMem k = ks (BitVec.ofNat 64 k)) → ir.effects = [] →
      ∃ ir',
        evalWhileFuel (evalIRStmt .machine keyedTotalBody) rem 8 ir = .cont ir' ∧
        ir'.slots 15 = acc + sumU64List ((listOfKeyedState ks).drop i) ∧
        ir'.outMem = ir.outMem ∧ ir'.effects = []
  | 0, i, acc, ir, hsum, _, _, _, hs8, hs15, _, heff => by
      have hi : i = DBSP_KEYS := by omega
      subst hi
      refine ⟨ir, evalWhile_false .machine 0 8 _ ir (by simp [hs8]), ?_, rfl, heff⟩
      have hdrop : (listOfKeyedState ks).drop DBSP_KEYS = [] := List.drop_of_length_le (by simp [listOfKeyedState])
      rw [hdrop]; simp [sumU64List, hs15]
  | rem + 1, i, acc, ir, hsum, hs5, hs6, hs7, hs8, hs15, hout, heff => by
      have hlt : i < DBSP_KEYS := by omega
      rw [evalWhile_true_succ .machine rem 8 _ ir (by simp [hs8, hlt])]
      have hi_nat : (BitVec.ofNat 64 i).toNat = i := bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hlt; omega)
      have hultN : BitVec.ult (BitVec.ofNat 64 (i + 1)) 8#64 = decide (i + 1 < DBSP_KEYS) :=
        bv64_ult_ofNat (i + 1) 8 (by unfold DBSP_KEYS at hlt; omega) (by decide)
      let irNext : IRState :=
        (((ir.setSlot 9 (ks (BitVec.ofNat 64 i))).setSlot 15 (acc + ks (BitVec.ofNat 64 i))).setSlot
          5 (BitVec.ofNat 64 (i + 1))).setSlot 8 (if i + 1 < DBSP_KEYS then 1#64 else 0#64)
      have hstep : evalIRStmt .machine keyedTotalBody ir = .cont irNext := by
        simp only [keyedTotalBody, IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by rw [hs5, hi_nat]; unfold DBSP_KEYS MAX_ARRAY_LEN at *; omega)]
        simp [irNext, IRState.readBuf, hs5, hi_nat, hout i hlt, hs15, hs6, hs7, bv64_ofNat_add, hultN]
      rw [hstep]; dsimp only
      obtain ⟨ir', hw, h15, ho, he⟩ :=
        keyedSum_total_loop ks rem (i + 1) (acc + ks (BitVec.ofNat 64 i)) irNext (by omega)
          (by simp [irNext]) (by simp [irNext, hs6]) (by simp [irNext, hs7]) (by simp [irNext]) (by simp [irNext])
          hout heff
      have hdropI : (listOfKeyedState ks).drop i = ks (BitVec.ofNat 64 i) :: (listOfKeyedState ks).drop (i + 1) := by
        rw [list_drop_eq_cons (listOfKeyedState ks) (by simp [listOfKeyedState, hlt])]; simp [listOfKeyedState]
      refine ⟨ir', hw, ?_, ho, he⟩
      rw [hdropI, sumU64List, List.foldr_cons, ← BitVec.add_assoc]; exact h15

/-- **Target-Independent Theorem #4a (`keyedRunningSumIR_step_spec`)**. -/
theorem keyedRunningSumIR_step_spec (st : List U64) (hlen : st.length = DBSP_KEYS)
    (b : KeyedDelta U64) (hval : ValidKeyedBatch b) :
    let ksNext := dbspKeyedApplyDelta u64AddGroup (keyedStateOfList st) b
    evalIRProg keyedRunningSumIR (mkKeyedSumInput st b) =
      some { status := 1#64
             reply := sumU64List (listOfKeyedState ksNext)
             outWords := listOfKeyedState ksNext
             effects := [] } := by
  dsimp only
  have hbl : b.length ≤ DBSP_BATCH_MAX := hval.1
  have htotLen : (st ++ encodeDeltaBatch b).length = 8 + 2 * b.length := by
    simp [encodeDeltaBatch_length, hlen, DBSP_KEYS]
  have hshlB := bv64_shl1_ofNat (k := b.length) (by unfold DBSP_BATCH_MAX at hbl; omega)
  have hugtB : BitVec.ult (BitVec.ofNat 64 DBSP_BATCH_MAX) (BitVec.ofNat 64 b.length) = false := by
    rw [bv64_ult_ofNat _ _ (by decide) (by unfold DBSP_BATCH_MAX at hbl; omega)]
    exact decide_eq_false (by omega)
  have hult0B : BitVec.ult 0#64 (BitVec.ofNat 64 b.length) = decide (0 < b.length) :=
    bv64_ult_ofNat 0 b.length (by decide) (by unfold DBSP_BATCH_MAX at hbl; omega)
  unfold evalIRProg
  simp only [keyedRunningSumIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst,
    evalIRStmt_ult, evalIRStmt_whileLoop]
  let ir0 : IRState :=
    ((((initIRState (mkKeyedSumInput st b)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 (BitVec.ofNat 64 DBSP_KEYS)).setSlot
      8 (if BitVec.ult ((((initIRState (mkKeyedSumInput st b)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 (BitVec.ofNat 64 DBSP_KEYS) |>.slots 5)
                        ((((initIRState (mkKeyedSumInput st b)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 (BitVec.ofNat 64 DBSP_KEYS) |>.slots 7)
         then 1#64 else 0#64)
  obtain ⟨ir1, hw1, h10, h11, h16, h17, h1in, h1out, h1eff⟩ :=
    keyedSum_copy_loop st b hlen DBSP_KEYS 0 ir0 rfl
      (by simp [ir0, initIRState, mkKeyedSumInput, IRInput.ofMachine, htotLen])
      (by simp [ir0, initIRState, mkKeyedSumInput, IRInput.ofMachine])
      (by simp [ir0]) (by simp [ir0]) (by simp [ir0, DBSP_KEYS]) (by simp [ir0, DBSP_KEYS])
      rfl (fun _ hk => by omega) rfl
  rw [show ((((initIRState (mkKeyedSumInput st b)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 (BitVec.ofNat 64 DBSP_KEYS)).setSlot
      8 (if BitVec.ult ((((initIRState (mkKeyedSumInput st b)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 (BitVec.ofNat 64 DBSP_KEYS) |>.slots 5)
                        ((((initIRState (mkKeyedSumInput st b)).setSlot 5 0#64).setSlot 6 1#64).setSlot 7 (BitVec.ofNat 64 DBSP_KEYS) |>.slots 7)
         then 1#64 else 0#64) = ir0 from rfl, hw1]; dsimp only
  have hir0_0 : ir0.slots 0 = BitVec.ofNat 64 (8 + 2 * b.length) := by
    simp [ir0, initIRState, mkKeyedSumInput, IRInput.ofMachine, htotLen]
  have hir0_1 : ir0.slots 1 = BitVec.ofNat 64 b.length := by
    simp [ir0, initIRState, mkKeyedSumInput, IRInput.ofMachine]
  rw [hir0_0] at h10; rw [hir0_1] at h11
  simp only [evalIRStmt_ugt, IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), h11, hugtB, Bool.false_eq_true, ↓reduceIte]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop, evalIRStmt_shl, evalIRStmt_add, evalIRStmt_ne,
    IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 9),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 10), h10, h11, h16, h17, hshlB, bv64_ofNat_add,
    Nat.add_comm (2 * b.length) 8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
  simp only [evalIRStmt_nop, IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9),
    h11, hult0B, decide_eq_true_eq]
  let ir1p : IRState :=
    ((((((((ir1.setSlot 9 (BitVec.ofNat 64 DBSP_BATCH_MAX)).setSlot 10 0#64).setSlot
      9 (BitVec.ofNat 64 (2 * b.length))).setSlot 9 (BitVec.ofNat 64 (8 + 2 * b.length))).setSlot
      10 0#64).setSlot 5 0#64).setSlot 8 (if 0 < b.length then 1#64 else 0#64)).setSlot 14 2#64)
  obtain ⟨ir2, hw2, h21, h26, h27, h2in, h2out, h2eff⟩ :=
    keyedSum_validate_loop st b hlen hval DBSP_BATCH_MAX 0 ir1p (by omega) (Nat.zero_le _)
      (by simp [ir1p, h11])
      (by simp [ir1p]) (by simp [ir1p, h16]) (by simp [ir1p, h17]) (by simp [ir1p]) h1in
  rw [show ((((((((ir1.setSlot 9 (BitVec.ofNat 64 DBSP_BATCH_MAX)).setSlot 10 0#64).setSlot
      9 (BitVec.ofNat 64 (2 * b.length))).setSlot 9 (BitVec.ofNat 64 (8 + 2 * b.length))).setSlot
      10 0#64).setSlot 5 0#64).setSlot 8 (if 0 < b.length then 1#64 else 0#64)).setSlot 14 2#64) = ir1p from rfl, hw2]; dsimp only
  have h21' : ir2.slots 1 = BitVec.ofNat 64 b.length := by simpa [ir1p, h11] using h21
  have h2in' : ir2.inMem = (fun k => (st ++ encodeDeltaBatch b).getD k 0#64) := by
    rw [h2in]; exact h1in
  simp only [h21', hult0B, decide_eq_true_eq]
  let ir2p : IRState := (ir2.setSlot 5 0#64).setSlot 8 (if 0 < b.length then 1#64 else 0#64)
  obtain ⟨ir3, hw3, h36, h37, h3out, h3eff⟩ :=
    keyedSum_apply_loop st b hlen hval DBSP_BATCH_MAX 0 ir2p (keyedStateOfList st) (by omega) (Nat.zero_le _)
      (by simp [ir2p, h21'])
      (by simp [ir2p]) (by simp [ir2p, h26]) (by simp [ir2p, h27]) (by simp [ir2p]) h2in'
      (fun k hk => by
        have hkN : (BitVec.ofNat 64 k).toNat = k := bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hk; omega)
        rw [show ir2p.outMem k = ir2.outMem k from rfl, h2out, show ir1p.outMem k = ir1.outMem k from rfl, h1out k hk]
        simp [keyedStateOfList, hkN, hk])
      (by rw [show ir2p.effects = ir2.effects from rfl, h2eff]; exact h1eff)
  simp only [List.drop_zero] at h3out
  rw [show (ir2.setSlot 5 0#64).setSlot 8 (if 0 < b.length then 1#64 else 0#64) = ir2p from rfl, hw3]; dsimp only
  simp only [IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 15), h37]
  let ir3p : IRState := ((ir3.setSlot 15 0#64).setSlot 5 0#64).setSlot 8 (if BitVec.ult 0#64 8#64 then 1#64 else 0#64)
  obtain ⟨ir4, hw4, h415, h4out, h4eff⟩ :=
    keyedSum_total_loop (dbspKeyedApplyDelta u64AddGroup (keyedStateOfList st) b) DBSP_KEYS 0 0#64 ir3p rfl
      (by simp [ir3p]) (by simp [ir3p, h36]) (by simp [ir3p, h37]) (by simp [ir3p, DBSP_KEYS]) (by simp [ir3p]) h3out h3eff
  simp only [List.drop_zero, BitVec.zero_add] at h415
  rw [show ((ir3.setSlot 15 0#64).setSlot 5 0#64).setSlot 8 (if BitVec.ult 0#64 8#64 then 1#64 else 0#64) = ir3p from rfl, hw4]; dsimp only
  simp only [evalIRStmt_returnOk, h415, h4eff]
  congr 1
  simp only [IRResult.mk.injEq, true_and, and_true]
  unfold readIROutWords listOfKeyedState
  apply List.ext_getElem (by simp)
  intro k hk1 _
  simp only [List.getElem_map, List.getElem_range]
  rw [h4out]; exact h3out k (by simpa using hk1)

noncomputable def runKeyedRunningSumIR : List U64 → List (KeyedDelta U64) → Option (List U64)
  | st, []      => some st
  | st, b :: bs =>
      match evalIRProg keyedRunningSumIR (mkKeyedSumInput st b) with
      | some res => if res.status == 1#64 then runKeyedRunningSumIR res.outWords bs else none
      | none     => none

/-- **Target-Independent Theorem #4b (`keyedRunningSum_incremental_equiv_closed_form`)**:
    Proves EXACT equivalence between closed-form full recomputation
    (`dbspKeyedBatchRecompute u64AddGroup batches`) and incremental state maintenance
    by `keyedRunningSumIR` over EVERY stream of valid keyed delta batches! -/
theorem keyedRunningSum_incremental_equiv_closed_form
    (batches : List (KeyedDelta U64))
    (hvalid : ∀ b ∈ batches, ValidKeyedBatch b) :
    ∃ stFinal : List U64,
      runKeyedRunningSumIR (List.replicate DBSP_KEYS 0#64) batches = some stFinal ∧
      stFinal.length = DBSP_KEYS ∧
      ∀ k : Fin DBSP_KEYS,
        stFinal.getD k.val 0#64 =
          dbspKeyedBatchRecompute u64AddGroup batches (BitVec.ofNat 64 k.val) := by
  suffices h : ∀ (bs : List (KeyedDelta U64)) (ks : KeyedState U64),
      (∀ b ∈ bs, ValidKeyedBatch b) →
      ∃ stFinal : List U64,
        runKeyedRunningSumIR (listOfKeyedState ks) bs = some stFinal ∧
        stFinal.length = DBSP_KEYS ∧
        ∀ k : Fin DBSP_KEYS,
          stFinal.getD k.val 0#64 =
            dbspKeyedRunIncremental u64AddGroup ks bs (BitVec.ofNat 64 k.val) by
    have hinit : listOfKeyedState (KeyedState.empty u64AddGroup) = List.replicate DBSP_KEYS 0#64 := by
      decide
    obtain ⟨stFinal, hrun, hlen, hmatch⟩ := h batches (KeyedState.empty u64AddGroup) hvalid
    rw [hinit] at hrun
    refine ⟨stFinal, hrun, hlen, fun k => ?_⟩
    rw [hmatch k, (dbsp_group_incremental_eq u64AddGroup batches).1 (BitVec.ofNat 64 k.val)]
  intro bs
  induction bs with
  | nil =>
      intro ks _
      refine ⟨listOfKeyedState ks, rfl, by simp [listOfKeyedState], fun k => ?_⟩
      simp [listOfKeyedState, dbspKeyedRunIncremental]
  | cons b rest ih =>
      intro ks hall
      have hbVal : ValidKeyedBatch b := hall b (List.Mem.head _)
      have hrestVal : ∀ b' ∈ rest, ValidKeyedBatch b' := fun b' hb' => hall b' (List.Mem.tail _ hb')
      have hstep := keyedRunningSumIR_step_spec (listOfKeyedState ks) (by simp [listOfKeyedState]) b hbVal
      have hksEq : ∀ k : Fin DBSP_KEYS,
          dbspKeyedApplyDelta u64AddGroup (keyedStateOfList (listOfKeyedState ks)) b (BitVec.ofNat 64 k.val) =
          dbspKeyedApplyDelta u64AddGroup ks b (BitVec.ofNat 64 k.val) := by
        have hagree : ∀ (d : KeyedDelta U64) (s1 s2 : KeyedState U64),
            (∀ k : Fin DBSP_KEYS, s1 (BitVec.ofNat 64 k.val) = s2 (BitVec.ofNat 64 k.val)) →
            ∀ k : Fin DBSP_KEYS,
              dbspKeyedApplyDelta u64AddGroup s1 d (BitVec.ofNat 64 k.val) =
              dbspKeyedApplyDelta u64AddGroup s2 d (BitVec.ofNat 64 k.val) := by
          intro d
          induction d with
          | nil => intro s1 s2 hag k; exact hag k
          | cons kv tl ihtl =>
              intro s1 s2 hag k
              apply ihtl (keyedStateUpdate u64AddGroup s1 kv) (keyedStateUpdate u64AddGroup s2 kv)
              intro j; unfold keyedStateUpdate; rw [hag j]
        apply hagree b (keyedStateOfList (listOfKeyedState ks)) ks
        intro j
        have hjNat : (BitVec.ofNat 64 j.val).toNat = j.val :=
          bv64_toNat_ofNat_lt (by have := j.isLt; unfold DBSP_KEYS at this; omega)
        simp only [keyedStateOfList, hjNat, j.isLt, ↓reduceIte, listOfKeyedState]
        rw [list_getD_eq_getElem _ _ (by simp [j.isLt])]; simp
      have hlistEq :
          listOfKeyedState (dbspKeyedApplyDelta u64AddGroup (keyedStateOfList (listOfKeyedState ks)) b) =
          listOfKeyedState (dbspKeyedApplyDelta u64AddGroup ks b) := by
        unfold listOfKeyedState
        apply List.ext_getElem (by simp)
        intro idx h1 _
        simp only [List.getElem_map, List.getElem_range]
        exact hksEq ⟨idx, by simpa using h1⟩
      obtain ⟨stFinal, hrunRest, hlenF, hmatchF⟩ := ih (dbspKeyedApplyDelta u64AddGroup ks b) hrestVal
      refine ⟨stFinal, ?_, hlenF, hmatchF⟩
      unfold runKeyedRunningSumIR
      rw [hstep]; dsimp only; rw [hlistEq]; exact hrunRest

theorem keyedRunningSumIR_rejects_oob_key :
    let st := [10#64, 20#64, 30#64, 40#64, 50#64, 60#64, 70#64, 80#64]
    evalIRProg keyedRunningSumIR (mkKeyedSumInput st [(2#64, 5#64), (8#64, 99#64)]) =
      some { status := 0#64, reply := 2#64, outWords := st, effects := [] } := by
  decide

/-! ============================================================================
    5. Program #5: `finiteDistFairBitsIR` — Realizable Finite Distribution
    ============================================================================ -/

def ratHalf : CanonRat := CanonRat.normalize 1 2 (by decide)
def ratThreeEighths : CanonRat := CanonRat.normalize 3 8 (by decide)
def ratOneEighth : CanonRat := CanonRat.normalize 1 8 (by decide)

def targetDyadicEntries : List (Fin 3 × CanonRat) :=
  [ (⟨0, by decide⟩, ratHalf)
  , (⟨1, by decide⟩, ratThreeEighths)
  , (⟨2, by decide⟩, ratOneEighth) ]

theorem targetDyadicEntries_normalized : NormalizedDist targetDyadicEntries := by
  refine ⟨by decide, ?_, by decide⟩
  intro p hp
  simp only [targetDyadicEntries, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

def targetDyadicDist : FinDist (Fin 3) where
  entries := targetDyadicEntries.map (fun p => (p.1, canonRatToNNRat p.2))
  sumOne  := by decide

def bitsOfBV3 (bv : BitVec 3) : List U64 :=
  [ if bv.getLsbD 0 then 1#64 else 0#64
  , if bv.getLsbD 1 then 1#64 else 0#64
  , if bv.getLsbD 2 then 1#64 else 0#64 ]

def finiteDistEval (bv : BitVec 3) : Fin 3 :=
  let n := bv.toNat
  if n < 4 then ⟨0, by decide⟩
  else if n < 7 then ⟨1, by decide⟩
  else ⟨2, by decide⟩

noncomputable def finiteDistFairBitsIR : IRProg where
  name       := "finite_dist_fair_bits"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64, .assignConst 7 2#64
    , .loadWord 8 .inBuf 5, .assignBinOp 8 .bitAnd 8 6
    , .loadWord 9 .inBuf 6, .assignBinOp 9 .bitAnd 9 6, .assignBinOp 9 .shl 9 6
    , .loadWord 10 .inBuf 7, .assignBinOp 10 .bitAnd 10 6, .assignBinOp 10 .shl 10 7
    , .assignBinOp 11 .bitOr 8 9, .assignBinOp 11 .bitOr 11 10
    , .assignConst 12 4#64, .assignBinOp 13 .uge 11 12
    , .assignConst 14 7#64, .assignBinOp 15 .eq 11 14
    , .assignBinOp 13 .add 13 15
    , .returnOk 13
    ]

theorem finiteDistFairBitsIR_wf : finiteDistFairBitsIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- **Target-Independent Theorem #5a (`finiteDistFairBitsIR_correct`)**. -/
theorem finiteDistFairBitsIR_correct (bv : BitVec 3) :
    evalIRProg finiteDistFairBitsIR (IRInput.ofPureArray (bitsOfBV3 bv)) =
      some { status := 1#64
             reply := BitVec.ofNat 64 (finiteDistEval bv).val
             outWords := []
             effects := [] } := by
  revert bv; decide

/-- **Target-Independent Theorem #5b (`finiteDistFairBitsIR_realizes_dist`)**:
    Exact pushforward measure equality over ALL `2^3 = 8` fair bitstrings. -/
theorem finiteDistFairBitsIR_realizes_dist :
    RealizesDist (fairBitDist 3) finiteDistEval targetDyadicDist := by
  intro ev
  have hfn : ∀ b0 b1 b2 : Bool,
      ev ⟨0, by decide⟩ = b0 → ev ⟨1, by decide⟩ = b1 → ev ⟨2, by decide⟩ = b2 →
      ev = (fun x : Fin 3 => match x.val with | 0 => b0 | 1 => b1 | _ => b2) := by
    intro b0 b1 b2 e0 e1 e2; funext x; rcases x with ⟨v, hv⟩
    match v with | 0 => exact e0 | 1 => exact e1 | 2 => exact e2
  cases e0 : ev ⟨0, by decide⟩ <;> cases e1 : ev ⟨1, by decide⟩ <;> cases e2 : ev ⟨2, by decide⟩ <;>
    (rw [hfn _ _ _ e0 e1 e2]; decide)

theorem finiteDistFairBitsIR_safe_and_realized :
    SafeAndDistRealized (fun (_ : BitVec 3) (out : Fin 3) => out.val < 3)
      (fairBitDist 3) finiteDistEval targetDyadicDist where
  universalSafety := fun bv => (finiteDistEval bv).isLt
  distRealized    := finiteDistFairBitsIR_realizes_dist

/-! ============================================================================
    6. Program #6: `seqCounterIR` — Explicitly Sequential Bounded Counter
       NOTE: Explicitly sequential single-writer contract; NOT a concurrency proof!
    ============================================================================ -/

def SEQ_COUNTER_CAP : Nat := 1000000

structure SeqCounterState where
  count    : U64
  maxBound : U64
  deriving DecidableEq, BEq, Repr

inductive SeqCounterInput where
  | inc (delta : U64)
  | read

def SeqCounterInput.ctorIdx : SeqCounterInput → Nat
  | .inc _ => 0
  | .read  => 1

deriving instance DecidableEq, BEq, Repr for SeqCounterInput

inductive SeqCounterErr where
  | boundExceeded

def SeqCounterErr.ctorIdx : SeqCounterErr → Nat
  | .boundExceeded => 0

deriving instance DecidableEq, BEq, Repr for SeqCounterErr

def SeqCounterInput.toCmdArgs : SeqCounterInput → U64 × U64 × U64 × U64
  | .inc d => (0#64, d, 0#64, 0#64)
  | .read  => (1#64, 0#64, 0#64, 0#64)

def decodeSeqCounterOutcome (status reply : U64) : Outcome U64 SeqCounterErr :=
  if status == 1#64 then .ok reply else .reject .boundExceeded

/-- Abstract transition contract for the explicitly sequential bounded counter.
    NOTE: Explicitly sequential single-writer transitions ONLY — NOT a concurrency proof. -/
def seqCounterAbstractContract (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    TransitionContract SeqCounterState SeqCounterInput U64 SeqCounterErr EffectRecord where
  init   := fun s => s = { count := 0#64, maxBound := cap0 }
  inv    := fun s => s.count.toNat ≤ s.maxBound.toNat ∧ s.maxBound.toNat ≤ SEQ_COUNTER_CAP
  dom    := fun _ _ => True
  accept := fun s i =>
    match i with
    | .inc d => s.count.toNat + d.toNat ≤ s.maxBound.toNat
    | .read  => True
  step   := fun s i s' out effs =>
    let _ := hcap
    match i with
    | .inc d =>
        (s.count.toNat + d.toNat ≤ s.maxBound.toNat ∧
          s' = { count := s.count + d, maxBound := s.maxBound } ∧
          out = .ok (s.count + d) ∧ effs = []) ∨
        (¬ (s.count.toNat + d.toNat ≤ s.maxBound.toNat) ∧
          s' = s ∧ out = .reject .boundExceeded ∧ effs = [])
    | .read =>
        s' = s ∧ out = .ok s.count ∧ effs = []

theorem seqCounterAbstractContract_wellFormed (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    WellFormedContract (seqCounterAbstractContract cap0 hcap) := by
  have hinv : InvPreserved (seqCounterAbstractContract cap0 hcap) := by
    constructor
    · intro s hs; subst hs; exact ⟨Nat.zero_le _, hcap⟩
    · intro s i s' out effs hi _ hstep
      cases i with
      | read => obtain ⟨rfl, _, _⟩ := hstep; exact hi
      | inc d =>
          rcases hstep with ⟨hle, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
          · refine ⟨?_, hi.2⟩
            have hadd : (s.count + d).toNat = s.count.toNat + d.toNat := by
              have h1 := hi.1; have h2 := hi.2
              rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold SEQ_COUNTER_CAP at *; omega)]
            dsimp only; omega
          · exact hi
  have hacc : AcceptIffLaw (seqCounterAbstractContract cap0 hcap) := by
    intro s i s' out effs _ _ hstep
    cases i with
    | read => obtain ⟨_, rfl, _⟩ := hstep; exact ⟨fun _ => trivial, fun _ => rfl⟩
    | inc d =>
        rcases hstep with ⟨hle, _, rfl, _⟩ | ⟨hnle, _, rfl, _⟩
        · exact ⟨fun _ => hle, fun _ => rfl⟩
        · exact ⟨fun h => (by cases h), fun h => absurd h hnle⟩
  have htot : TotalOnDomain (seqCounterAbstractContract cap0 hcap) := by
    intro s i _ _
    cases i with
    | read => exact ⟨s, .ok s.count, [], rfl, rfl, rfl⟩
    | inc d =>
        by_cases hle : s.count.toNat + d.toNat ≤ s.maxBound.toNat
        · exact ⟨{ count := s.count + d, maxBound := s.maxBound }, .ok (s.count + d), [], Or.inl ⟨hle, rfl, rfl, rfl⟩⟩
        · exact ⟨s, .reject .boundExceeded, [], Or.inr ⟨hle, rfl, rfl, rfl⟩⟩
  have hrej : RejectPreservesLaw (seqCounterAbstractContract cap0 hcap) := by
    intro s i s' e effs _ _ hstep
    cases i with
    | read => obtain ⟨_, h, _⟩ := hstep; cases h
    | inc d =>
        rcases hstep with ⟨_, _, h, _⟩ | ⟨_, hs', _, he⟩
        · cases h
        · exact ⟨hs', he⟩
  exact ⟨hinv, hacc, htot, hrej,
    nonVacuous_of_laws hinv htot hacc
      ⟨{ count := 0#64, maxBound := cap0 }, rfl⟩
      ⟨{ count := 0#64, maxBound := cap0 }, .read,
        ⟨{ count := 0#64, maxBound := cap0 }, rfl, ReachableFrom.refl _⟩, trivial, trivial⟩⟩

theorem seqCounterAbstractContract_monotone (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    Nondecreasing (fun s => (s.count.toNat : Int)) (seqCounterAbstractContract cap0 hcap) := by
  intro s i s' out effs hi _ hstep
  cases i with
  | read => obtain ⟨rfl, _, _⟩ := hstep; exact Int.le_refl _
  | inc d =>
      rcases hstep with ⟨hle, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
      · have hadd : (s.count + d).toNat = s.count.toNat + d.toNat := by
          have h1 := hi.1; have h2 := hi.2
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by unfold SEQ_COUNTER_CAP at *; omega)]
        dsimp only; omega
      · exact Int.le_refl _

theorem seqCounterAbstractContract_frameClosed (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    FrameClosed (seqCounterAbstractContract cap0 hcap) (fun s => s.maxBound) := by
  intro s i s' out effs _ _ hstep
  cases i with
  | read => obtain ⟨rfl, _, _⟩ := hstep; rfl
  | inc d => rcases hstep with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> rfl

noncomputable def seqCounterIR : IRProg where
  name       := "seq_counter"
  mode       := .machine
  outWords   := 2
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64
    , .loadWord 7 .inBuf 5, .loadWord 8 .inBuf 6
    , .storeWord .outBuf 5 7, .storeWord .outBuf 6 8
    , .assignBinOp 9 .eq 1 5
    , .ifThenElse 9
        (.seqList
          [ .assignBinOp 10 .sub 8 7
          , .assignBinOp 11 .ule 2 10
          , .ifThenElse 11
              (.seqList [ .assignBinOp 7 .add 7 2, .storeWord .outBuf 5 7, .returnOk 7 ])
              (.returnReject 6)
          ])
        (.seqList
          [ .assignBinOp 9 .eq 1 6
          , .ifThenElse 9 (.returnOk 7) (.seqList [ .assignConst 12 2#64, .returnReject 12 ])
          ])
    ]

theorem seqCounterIR_wf : seqCounterIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

def R_seqCounter (sc : List U64) (sa : SeqCounterState) : Prop :=
  sc = [sa.count, sa.maxBound]

/-- **Target-Independent Theorem #6a (`seqCounterIR_eval_spec`)**. -/
theorem seqCounterIR_eval_spec (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP)
    (s : SeqCounterState) (hi : s.count.toNat ≤ s.maxBound.toNat ∧ s.maxBound.toNat ≤ SEQ_COUNTER_CAP)
    (inp : SeqCounterInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res : IRResult,
      evalIRProg seqCounterIR (IRInput.ofMachine [s.count, s.maxBound] cmd a0 a1 a2) = some res ∧
      ∃ s' : SeqCounterState,
        res.outWords = [s'.count, s'.maxBound] ∧
        (seqCounterAbstractContract cap0 hcap).step s inp s'
          (decodeSeqCounterOutcome res.status res.reply) res.effects := by
  cases inp with
  | read =>
      dsimp only [SeqCounterInput.toCmdArgs]
      unfold evalIRProg
      simp only [seqCounterIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      simp only [evalIRStmt_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
        initIRState, IRInput.ofMachine]
      rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq, evalIRStmt_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7)]
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_returnOk]
      refine ⟨_, rfl, s, ?_, rfl, rfl, rfl⟩
      simp [readIROutWords, IRState.writeBuf, IRState.readBuf, List.range_succ]
  | inc d =>
      dsimp only [SeqCounterInput.toCmdArgs]
      have hroomNat : (s.maxBound - s.count).toNat = s.maxBound.toNat - s.count.toNat := by
        rw [BitVec.toNat_sub]
        have h1 := hi.1; have h2 := hi.2; have hlt := s.maxBound.isLt
        have : 2 ^ 64 - s.count.toNat + s.maxBound.toNat = 2 ^ 64 + (s.maxBound.toNat - s.count.toNat) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hule : (!BitVec.ult (s.maxBound - s.count) d) = decide (s.count.toNat + d.toNat ≤ s.maxBound.toNat) := by
        unfold BitVec.ult; rw [hroomNat]
        by_cases h : s.count.toNat + d.toNat ≤ s.maxBound.toNat
        · simp [show ¬ (s.maxBound.toNat - s.count.toNat < d.toNat) by omega, h]
        · simp [show s.maxBound.toNat - s.count.toNat < d.toNat by omega, h]
      unfold evalIRProg
      simp only [seqCounterIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      rw [evalIRStmt_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
      simp only [evalIRStmt_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
        initIRState, IRInput.ofMachine]
      rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmt_seq, evalIRStmt_sub, evalIRStmt_ule, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 5),
        IRState.readBuf, ir_inMem_setSlot, show (0#64 : U64).toNat = 0 from rfl,
        show (1#64 : U64).toNat = 1 from rfl, List.getD_cons_zero, List.getD_cons_succ, hule]
      by_cases hle : s.count.toNat + d.toNat ≤ s.maxBound.toNat
      · simp only [hle, decide_true, ↓reduceIte]
        rw [evalIRStmt_ifThenElse_true _ _ _ _ _ (by simp)]
        simp only [evalIRStmt_seq, evalIRStmt_add]
        rw [evalIRStmt_storeWord_ok _ _ _ _ _ (by simp; decide)]
        simp only [evalIRStmt_returnOk]
        refine ⟨_, rfl, { count := s.count + d, maxBound := s.maxBound }, ?_, Or.inl ⟨hle, rfl, rfl, rfl⟩⟩
        simp [readIROutWords, IRState.writeBuf, List.range_succ]
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [evalIRStmt_ifThenElse_false _ _ _ _ _ (by simp)]
        simp only [evalIRStmt_returnReject_machine]
        refine ⟨_, rfl, s, ?_, Or.inr ⟨hle, rfl, rfl, rfl⟩⟩
        simp [readIROutWords, IRState.writeBuf, List.range_succ]

def seqCounterIRContract (cap0 : U64) :
    TransitionContract (List U64) SeqCounterInput U64 SeqCounterErr EffectRecord where
  init   := fun st => st = [0#64, cap0]
  inv    := fun st => ∃ s : SeqCounterState,
              st = [s.count, s.maxBound] ∧
              s.count.toNat ≤ s.maxBound.toNat ∧ s.maxBound.toNat ≤ SEQ_COUNTER_CAP
  dom    := fun _ _ => True
  accept := fun st inp =>
    match inp with
    | .inc d => (st.getD 0 0#64).toNat + d.toNat ≤ (st.getD 1 0#64).toNat
    | .read  => True
  step   := fun st inp st' out effs =>
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    ∃ res : IRResult,
      evalIRProg seqCounterIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      st' = res.outWords ∧
      out = decodeSeqCounterOutcome res.status res.reply ∧
      effs = res.effects

/-- **Target-Independent Theorem #6b (`seqCounterIR_refines_abs`)**. -/
theorem seqCounterIR_refines_abs (cap0 : U64) (hcap : cap0.toNat ≤ SEQ_COUNTER_CAP) :
    TotalRefines R_seqCounter (seqCounterIRContract cap0) (seqCounterAbstractContract cap0 hcap) := by
  have hinvC : InvPreserved (seqCounterIRContract cap0) := by
    constructor
    · intro st hs; subst hs; exact ⟨{ count := 0#64, maxBound := cap0 }, rfl, Nat.zero_le _, hcap⟩
    · intro st inp st' out effs hinv _ hstep
      rcases hinv with ⟨s, rfl, hsInv⟩
      rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
      have hspec := seqCounterIR_eval_spec cap0 hcap s hsInv inp
      dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
      obtain ⟨res1, hev1, s', hout1, hstepA⟩ := hspec
      unfold seqCounterIRContract at hstep; dsimp only at hstep; rw [hargs] at hstep; dsimp only at hstep
      obtain ⟨res2, hev2, rfl, _, _⟩ := hstep
      have hreq : res2 = res1 := Option.some.inj (hev2.symm.trans hev1)
      subst hreq
      exact ⟨s', hout1, (seqCounterAbstractContract_wellFormed cap0 hcap).1.2 s inp s' _ _ hsInv trivial hstepA⟩
  have haccC : AcceptIffLaw (seqCounterIRContract cap0) := by
    intro st inp st' out effs hinv _ hstep
    rcases hinv with ⟨s, rfl, hsInv⟩
    rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
    have hspec := seqCounterIR_eval_spec cap0 hcap s hsInv inp
    dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
    obtain ⟨res1, hev1, s', _, hstepA⟩ := hspec
    unfold seqCounterIRContract at hstep; dsimp only at hstep; rw [hargs] at hstep; dsimp only at hstep
    obtain ⟨res2, hev2, _, rfl, _⟩ := hstep
    have hreq : res2 = res1 := Option.some.inj (hev2.symm.trans hev1)
    subst hreq
    have ha := (seqCounterAbstractContract_wellFormed cap0 hcap).2.1 s inp s' _ _ hsInv trivial hstepA
    cases inp <;> simpa [seqCounterIRContract, seqCounterAbstractContract] using ha
  have htotC : TotalOnDomain (seqCounterIRContract cap0) := by
    intro st inp hinv _
    rcases hinv with ⟨s, rfl, hsInv⟩
    rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
    have hspec := seqCounterIR_eval_spec cap0 hcap s hsInv inp
    dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
    obtain ⟨res, hev, _, _, _⟩ := hspec
    exact ⟨res.outWords, decodeSeqCounterOutcome res.status res.reply, res.effects,
      by unfold seqCounterIRContract; dsimp only; rw [hargs]; exact ⟨res, hev, rfl, rfl, rfl⟩⟩
  have hrejC : RejectPreservesLaw (seqCounterIRContract cap0) := by
    intro st inp st' e effs hinv _ hstep
    rcases hinv with ⟨s, rfl, hsInv⟩
    rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
    have hspec := seqCounterIR_eval_spec cap0 hcap s hsInv inp
    dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
    obtain ⟨res1, hev1, s', hout1, hstepA⟩ := hspec
    unfold seqCounterIRContract at hstep; dsimp only at hstep; rw [hargs] at hstep; dsimp only at hstep
    obtain ⟨res2, hev2, rfl, hout2, rfl⟩ := hstep
    have hreq : res2 = res1 := Option.some.inj (hev2.symm.trans hev1)
    subst hreq; rw [← hout2] at hstepA
    obtain ⟨rfl, heff⟩ := (seqCounterAbstractContract_wellFormed cap0 hcap).2.2.2.1 s inp s' e _ hsInv trivial hstepA
    exact ⟨hout1, heff⟩
  refine ⟨⟨hinvC, haccC, htotC, hrejC,
    nonVacuous_of_laws hinvC htotC haccC
      ⟨[0#64, cap0], rfl⟩
      ⟨[0#64, cap0], .read, ⟨[0#64, cap0], rfl, ReachableFrom.refl _⟩, trivial, trivial⟩⟩, ?_⟩
  exact
    { init_sim := fun sc h => ⟨{ count := 0#64, maxBound := cap0 }, rfl, h⟩
      dom_preserve := fun _ _ _ _ _ _ _ => trivial
      accept_preserve := fun sc sa inp hr _ _ _ => by
        subst hr; cases inp <;> simp [seqCounterIRContract, seqCounterAbstractContract]
      step_sim := fun sc sa inp sc' out effs hr _ hsInv _ hstep => by
        subst hr
        rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
        have hspec := seqCounterIR_eval_spec cap0 hcap sa hsInv inp
        dsimp only at hspec; rw [hargs] at hspec; dsimp only at hspec
        obtain ⟨res1, hev1, sa', hout1, hstepA⟩ := hspec
        unfold seqCounterIRContract at hstep; dsimp only at hstep; rw [hargs] at hstep; dsimp only at hstep
        obtain ⟨res2, hev2, rfl, rfl, rfl⟩ := hstep
        have hreq : res2 = res1 := Option.some.inj (hev2.symm.trans hev1)
        subst hreq; exact ⟨sa', hstepA, hout1⟩ }

/-! ============================================================================
    7. Program #7: `secretAuctionIR` — Sealed-Bid Auction with `DeclassifyingNI`
    ============================================================================ -/

def AUCTION_MAX_BIDS : Nat := 64

inductive AuctionInput where
  | openAuction
  | submitBid (bidder amount : U64)
  | closeAuction
  | revealWinner

def AuctionInput.ctorIdx : AuctionInput → Nat
  | .openAuction   => 0
  | .submitBid _ _ => 1
  | .closeAuction  => 2
  | .revealWinner  => 3

deriving instance DecidableEq, BEq, Repr for AuctionInput

inductive AuctionPubInput where
  | openAuction
  | submitBid
  | closeAuction
  | revealWinner

def AuctionPubInput.ctorIdx : AuctionPubInput → Nat
  | .openAuction  => 0
  | .submitBid    => 1
  | .closeAuction => 2
  | .revealWinner => 3

deriving instance DecidableEq, BEq, Repr for AuctionPubInput

def AuctionInput.pub : AuctionInput → AuctionPubInput
  | .openAuction   => .openAuction
  | .submitBid _ _ => .submitBid
  | .closeAuction  => .closeAuction
  | .revealWinner  => .revealWinner

def AuctionInput.toCmdArgs : AuctionInput → U64 × U64 × U64 × U64
  | .openAuction           => (0#64, 0#64, 0#64, 0#64)
  | .submitBid bidder amt  => (1#64, bidder, amt, 0#64)
  | .closeAuction          => (2#64, 0#64, 0#64, 0#64)
  | .revealWinner          => (3#64, 0#64, 0#64, 0#64)

inductive AuctionErr where
  | invalidTransition

def AuctionErr.ctorIdx : AuctionErr → Nat
  | .invalidTransition => 0

deriving instance DecidableEq, BEq, Repr for AuctionErr

def decodeAuctionOutcome (status reply : U64) : Outcome U64 AuctionErr :=
  if status == 1#64 then .ok reply else .reject .invalidTransition

def AuctionStateInv (st : List U64) : Prop :=
  st.length = 5 ∧ (st.getD 0 0#64).toNat ≤ 2 ∧ (st.getD 1 0#64).toNat ≤ AUCTION_MAX_BIDS

def auctionInitState : List U64 := [0#64, 0#64, 0#64, 0#64, 0#64]

def auctionAccept (st : List U64) (inp : AuctionInput) : Prop :=
  match inp with
  | .openAuction   => st.getD 0 0#64 = 0#64
  | .submitBid _ _ => st.getD 0 0#64 = 1#64 ∧ (st.getD 1 0#64).toNat < AUCTION_MAX_BIDS
  | .closeAuction  => st.getD 0 0#64 = 1#64
  | .revealWinner  => st.getD 0 0#64 = 2#64 ∧ 0 < (st.getD 1 0#64).toNat

def auctionPublicView :
    PublicView (List U64) AuctionInput U64 AuctionErr EffectRecord
      (U64 × U64) AuctionPubInput (Outcome U64 AuctionErr) EffectRecord where
  pubState := fun st => (st.getD 0 0#64, st.getD 1 0#64)
  pubIn    := AuctionInput.pub
  pubOut   := id
  pubEff   := id

def auctionReleasePolicy :
    ReleasePolicy (List U64) AuctionInput U64 AuctionErr (U64 × U64) where
  name       := "auction_winner_after_close"
  authorized := fun st inp out =>
    st.getD 0 0#64 = 2#64 ∧ 0 < (st.getD 1 0#64).toNat ∧ inp = .revealWinner ∧ out.isOk = true
  release    := fun st inp _ =>
    if st.getD 0 0#64 == 2#64 && decide (0 < (st.getD 1 0#64).toNat) && (inp == .revealWinner) then
      some (st.getD 2 0#64, st.getD 3 0#64)
    else
      none
  auth_requires_ok := fun _ _ _ h => h.2.2.2

def auctionSpecStep (st : List U64) (inp : AuctionInput) :
    List U64 × Outcome U64 AuctionErr × List EffectRecord :=
  let phase     := st.getD 0 0#64
  let bidCount  := st.getD 1 0#64
  let winBidder := st.getD 2 0#64
  let winBid    := st.getD 3 0#64
  let loserBid  := st.getD 4 0#64
  match inp with
  | .openAuction =>
      if phase == 0#64 then ([1#64, 0#64, 0#64, 0#64, 0#64], .ok 0#64, [])
      else ([phase, bidCount, winBidder, winBid, loserBid], .reject .invalidTransition, [])
  | .submitBid bidder amount =>
      if phase == 1#64 && BitVec.ult bidCount (BitVec.ofNat 64 AUCTION_MAX_BIDS) then
        let isHigher     := BitVec.ult winBid amount
        let newWinBidder := if isHigher then bidder else winBidder
        let newWinBid    := if isHigher then amount else winBid
        let newLoserBid  := if isHigher then winBid else amount
        let newCount     := bidCount + 1#64
        ([1#64, newCount, newWinBidder, newWinBid, newLoserBid], .ok newCount, [])
      else ([phase, bidCount, winBidder, winBid, loserBid], .reject .invalidTransition, [])
  | .closeAuction =>
      if phase == 1#64 then ([2#64, bidCount, winBidder, winBid, loserBid], .ok bidCount, [])
      else ([phase, bidCount, winBidder, winBid, loserBid], .reject .invalidTransition, [])
  | .revealWinner =>
      if phase == 2#64 && BitVec.ult 0#64 bidCount then
        ([2#64, bidCount, winBidder, winBid, loserBid], .ok winBidder,
          [{ tag := 1#64, arg0 := winBidder, arg1 := winBid, arg2 := bidCount }])
      else ([phase, bidCount, winBidder, winBid, loserBid], .reject .invalidTransition, [])

def auctionAbstractContract :
    TransitionContract (List U64) AuctionInput U64 AuctionErr EffectRecord where
  init   := fun st => st = auctionInitState
  inv    := AuctionStateInv
  dom    := fun _ _ => True
  accept := auctionAccept
  step   := fun st inp st' out effs => (st', out, effs) = auctionSpecStep st inp

private noncomputable def auctionDispatchBody : IRStmt :=
  .seqList
    [ .assignBinOp 15 .eq 1 5
    , .ifThenElse 15
        (.seqList
          [ .assignBinOp 15 .eq 10 5
          , .ifThenElse 15
              (.seqList
                [ .storeWord .outBuf 5 6, .storeWord .outBuf 6 5, .storeWord .outBuf 7 5
                , .storeWord .outBuf 8 5, .storeWord .outBuf 9 5, .returnOk 5 ])
              (.returnReject 6)
          ])
        (.seqList
          [ .assignBinOp 15 .eq 1 6
          , .ifThenElse 15
              (.seqList
                [ .assignBinOp 15 .eq 10 6
                , .ifThenElse 15
                    (.seqList
                      [ .assignConst 15 (BitVec.ofNat 64 AUCTION_MAX_BIDS)
                      , .assignBinOp 15 .ult 11 15
                      , .ifThenElse 15
                          (.seqList
                            [ .assignBinOp 15 .ult 13 3
                            , .select 14 15 13 3
                            , .select 13 15 3 13
                            , .select 12 15 2 12
                            , .assignBinOp 11 .add 11 6
                            , .storeWord .outBuf 5 6, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12
                            , .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
                            , .returnOk 11 ])
                          (.returnReject 6)
                      ])
                    (.returnReject 6)
                ])
              (.seqList
                [ .assignBinOp 15 .eq 1 7
                , .ifThenElse 15
                    (.seqList
                      [ .assignBinOp 15 .eq 10 6
                      , .ifThenElse 15
                          (.seqList [ .storeWord .outBuf 5 7, .returnOk 11 ])
                          (.returnReject 6)
                      ])
                    (.seqList
                      [ .assignBinOp 15 .eq 1 8
                      , .ifThenElse 15
                          (.seqList
                            [ .assignBinOp 15 .eq 10 7
                            , .ifThenElse 15
                                (.seqList
                                  [ .assignBinOp 15 .ugt 11 5
                                  , .ifThenElse 15
                                      (.seqList [ .emitEffect 6 12 13 11, .returnOk 12 ])
                                      (.returnReject 6)
                                  ])
                                (.returnReject 6)
                            ])
                          (.returnReject 7)
                      ])
                ])
          ])
    ]

/-- `WrelaIR` program implementing the sealed-bid secret auction (`outWords = 5, maxEffects = 1`). -/
noncomputable def secretAuctionIR : IRProg where
  name       := "secret_auction"
  mode       := .machine
  outWords   := 5
  maxEffects := 1
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64, .assignConst 7 2#64, .assignConst 8 3#64, .assignConst 9 4#64
    , .loadWord 10 .inBuf 5, .loadWord 11 .inBuf 6, .loadWord 12 .inBuf 7, .loadWord 13 .inBuf 8, .loadWord 14 .inBuf 9
    , .storeWord .outBuf 5 10, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12, .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
    , auctionDispatchBody
    ]

theorem secretAuctionIR_wf : secretAuctionIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

def auctionExpectedObs (st : List U64) (inp : AuctionInput) : List IRObsEvent :=
  let pre : List IRObsEvent :=
    [ .memLoad .inBuf 0, .memLoad .inBuf 1, .memLoad .inBuf 2, .memLoad .inBuf 3, .memLoad .inBuf 4
    , .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4 ]
  let phase := st.getD 0 0#64
  let bidCount := st.getD 1 0#64
  let winBidder := st.getD 2 0#64
  let winBid := st.getD 3 0#64
  match inp with
  | .openAuction =>
      if phase == 0#64 then
        pre ++ [.branch true, .branch true,
          .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]
      else pre ++ [.branch true, .branch false]
  | .submitBid _ _ =>
      if phase == 1#64 then
        if BitVec.ult bidCount (BitVec.ofNat 64 AUCTION_MAX_BIDS) then
          pre ++ [.branch false, .branch true, .branch true, .branch true,
            .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]
        else pre ++ [.branch false, .branch true, .branch true, .branch false]
      else pre ++ [.branch false, .branch true, .branch false]
  | .closeAuction =>
      if phase == 1#64 then pre ++ [.branch false, .branch false, .branch true, .branch true, .memStore .outBuf 0]
      else pre ++ [.branch false, .branch false, .branch true, .branch false]
  | .revealWinner =>
      if phase == 2#64 then
        if BitVec.ult 0#64 bidCount then
          pre ++ [.branch false, .branch false, .branch false, .branch true, .branch true, .branch true,
            .effect { tag := 1#64, arg0 := winBidder, arg1 := winBid, arg2 := bidCount }]
        else pre ++ [.branch false, .branch false, .branch false, .branch true, .branch true, .branch false]
      else pre ++ [.branch false, .branch false, .branch false, .branch true, .branch false]

@[simp] private theorem evalIRStmtObs_seq (m : IRMode) (s1 s2 : IRStmt) (st : IRState) :
    evalIRStmtObs m (.seq s1 s2) st =
      match evalIRStmtObs m s1 st with
      | .cont st1 o1 =>
          match evalIRStmtObs m s2 st1 with
          | .cont st2 o2 => .cont st2 (o1.append o2)
          | .halted r o2 => .halted r (o1.append o2)
          | .fault       => .fault
      | .halted r o1 => .halted r o1
      | .fault       => .fault := rfl
@[simp] private theorem evalIRStmtObs_assignConst (m : IRMode) (dst : Slot) (v : U64) (st : IRState) :
    evalIRStmtObs m (.assignConst dst v) st = .cont (st.setSlot dst v) { events := [], cost := { alu := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_select (m : IRMode) (dst c t f : Slot) (st : IRState) :
    evalIRStmtObs m (.select dst c t f) st =
      .cont (st.setSlot dst (if st.slots c != 0#64 then st.slots t else st.slots f))
        { events := [], cost := { alu := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_add (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmtObs m (.assignBinOp dst .add l r) st =
      .cont (st.setSlot dst (st.slots l + st.slots r)) { events := [], cost := { alu := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_eq (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmtObs m (.assignBinOp dst .eq l r) st =
      .cont (st.setSlot dst (if st.slots l == st.slots r then 1#64 else 0#64)) { events := [], cost := { alu := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_ult (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmtObs m (.assignBinOp dst .ult l r) st =
      .cont (st.setSlot dst (if BitVec.ult (st.slots l) (st.slots r) then 1#64 else 0#64)) { events := [], cost := { alu := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_ugt (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmtObs m (.assignBinOp dst .ugt l r) st =
      .cont (st.setSlot dst (if BitVec.ult (st.slots r) (st.slots l) then 1#64 else 0#64)) { events := [], cost := { alu := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_returnOk_machine (v : Slot) (st : IRState) :
    evalIRStmtObs .machine (.returnOk v) st =
      .halted { status := 1#64, reply := st.slots v, state := st } { events := [], cost := { branch := 1 } } := rfl
@[simp] private theorem evalIRStmtObs_returnReject_machine (e : Slot) (st : IRState) :
    evalIRStmtObs .machine (.returnReject e) st =
      .halted { status := 0#64, reply := st.slots e, state := st } { events := [], cost := { branch := 1 } } := rfl

private theorem evalIRStmtObs_loadWord_ok (m : IRMode) (dst : Slot) (buf : IRMemBuf) (idx : Slot)
    (st : IRState) (hk : (st.slots idx).toNat < MAX_ARRAY_LEN) :
    evalIRStmtObs m (.loadWord dst buf idx) st =
      .cont (st.setSlot dst (st.readBuf buf (st.slots idx).toNat))
        { events := [.memLoad buf (st.slots idx).toNat], cost := { mem := 1 } } := by
  unfold evalIRStmtObs; simp [hk]

private theorem evalIRStmtObs_storeWord_ok (m : IRMode) (buf : IRWriteBuf) (idx val : Slot)
    (st : IRState) (hk : (st.slots idx).toNat < MAX_ARRAY_LEN) :
    evalIRStmtObs m (.storeWord buf idx val) st =
      .cont (st.writeBuf buf (st.slots idx).toNat (st.slots val))
        { events := [.memStore buf (st.slots idx).toNat], cost := { mem := 1 } } := by
  unfold evalIRStmtObs; simp [hk]

private theorem evalIRStmtObs_emitEffect_ok (m : IRMode) (tag a0 a1 a2 : Slot) (st : IRState)
    (he : st.effects.length < MAX_EFFECTS) :
    let eff : EffectRecord := { tag := st.slots tag, arg0 := st.slots a0, arg1 := st.slots a1, arg2 := st.slots a2 }
    evalIRStmtObs m (.emitEffect tag a0 a1 a2) st =
      .cont (st.pushEffect eff) { events := [.effect eff], cost := { mem := 4, alu := 1 } } := by
  unfold evalIRStmtObs; simp [he]

private theorem evalIRStmtObs_ifThenElse_true (m : IRMode) (c : Slot) (t e : IRStmt) (st : IRState)
    (hc : (st.slots c != 0#64) = true) :
    evalIRStmtObs m (.ifThenElse c t e) st =
      match evalIRStmtObs m t st with
      | .cont st1 o1 => .cont st1 (({ events := [.branch true], cost := { branch := 1 } } : IRObs).append o1)
      | .halted r o1 => .halted r (({ events := [.branch true], cost := { branch := 1 } } : IRObs).append o1)
      | .fault       => .fault := by
  rw [evalIRStmtObs]; simp [hc]; rfl

private theorem evalIRStmtObs_ifThenElse_false (m : IRMode) (c : Slot) (t e : IRStmt) (st : IRState)
    (hc : (st.slots c != 0#64) = false) :
    evalIRStmtObs m (.ifThenElse c t e) st =
      match evalIRStmtObs m e st with
      | .cont st1 o1 => .cont st1 (({ events := [.branch false], cost := { branch := 1 } } : IRObs).append o1)
      | .halted r o1 => .halted r (({ events := [.branch false], cost := { branch := 1 } } : IRObs).append o1)
      | .fault       => .fault := by
  have heq : st.slots c = 0#64 := by simpa [bne] using hc
  rw [evalIRStmtObs]; simp [heq]; rfl

private theorem irCost_add_def (a b : IRCost) :
    a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := rfl

private theorem auction_eval_prefix (st : List U64) (cmd a0 a1 a2 : U64) :
    let s0 := initIRState (IRInput.ofMachine st cmd a0 a1 a2)
    let stPre : IRState :=
      ((((((((((((((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 2#64).setSlot 8 3#64).setSlot 9 4#64).setSlot
        10 (st.getD 0 0#64)).setSlot 11 (st.getD 1 0#64)).setSlot 12 (st.getD 2 0#64)).setSlot
        13 (st.getD 3 0#64)).setSlot 14 (st.getD 4 0#64)).writeBuf
        .outBuf 0 (st.getD 0 0#64)).writeBuf .outBuf 1 (st.getD 1 0#64)).writeBuf
        .outBuf 2 (st.getD 2 0#64)).writeBuf .outBuf 3 (st.getD 3 0#64)).writeBuf
        .outBuf 4 (st.getD 4 0#64)
    let preObs : IRObs :=
      { events := [.memLoad .inBuf 0, .memLoad .inBuf 1, .memLoad .inBuf 2, .memLoad .inBuf 3, .memLoad .inBuf 4,
                   .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]
        cost := { alu := 5, mem := 10 } }
    evalIRStmtObs .machine secretAuctionIR.body s0 =
      match evalIRStmtObs .machine auctionDispatchBody stPre with
      | .cont st1 o1 => .cont st1 (preObs.append o1)
      | .halted r o1 => .halted r (preObs.append o1)
      | .fault       => .fault := by
  simp only [secretAuctionIR, IRStmt.seqList, evalIRStmtObs_seq, evalIRStmtObs_assignConst]
  rw [evalIRStmtObs_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_loadWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
  have h0m : (initIRState (IRInput.ofMachine st cmd a0 a1 a2)).inMem 0 = st.getD 0 0#64 := rfl
  have h1m : (initIRState (IRInput.ofMachine st cmd a0 a1 a2)).inMem 1 = st.getD 1 0#64 := rfl
  have h2m : (initIRState (IRInput.ofMachine st cmd a0 a1 a2)).inMem 2 = st.getD 2 0#64 := rfl
  have h3m : (initIRState (IRInput.ofMachine st cmd a0 a1 a2)).inMem 3 = st.getD 3 0#64 := rfl
  have h4m : (initIRState (IRInput.ofMachine st cmd a0 a1 a2)).inMem 4 = st.getD 4 0#64 := rfl
  simp only [IRState.readBuf, ir_inMem_setSlot, ir_slots_writeBuf, IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9),
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11),
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 10),
    IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 11),
    IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 11),
    IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (12 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (12 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 14),
    show (0#64 : U64).toNat = 0 from rfl, show (1#64 : U64).toNat = 1 from rfl,
    show (2#64 : U64).toNat = 2 from rfl, show (3#64 : U64).toNat = 3 from rfl,
    show (4#64 : U64).toNat = 4 from rfl, h0m, h1m, h2m, h3m, h4m]
  cases evalIRStmtObs .machine auctionDispatchBody _ with
  | fault => rfl
  | cont st1 o1 =>
      rcases o1 with ⟨evs, ⟨a, m, br, dv⟩⟩
      simp only [IRObs.append, irCost_add_def, List.cons_append, List.nil_append]
      congr 1; simp only [IRObs.mk.injEq, IRCost.mk.injEq, true_and]; omega
  | halted r o1 =>
      rcases o1 with ⟨evs, ⟨a, m, br, dv⟩⟩
      simp only [IRObs.append, irCost_add_def, List.cons_append, List.nil_append]
      congr 1; simp only [IRObs.mk.injEq, IRCost.mk.injEq, true_and]; omega

/-- Exact observed evaluation theorem for `secretAuctionIR`. -/
theorem secretAuctionIR_evalObs_spec (st : List U64) (inp : AuctionInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let (st', out, effs) := auctionSpecStep st inp
    ∃ res irObs,
      evalIRProgObs secretAuctionIR (IRInput.ofMachine st cmd a0 a1 a2) = some (res, irObs) ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs ∧
      irObs.events = auctionExpectedObs st inp := by
  cases inp with
  | openAuction =>
      dsimp only [AuctionInput.toCmdArgs, auctionSpecStep]
      unfold evalIRProgObs; dsimp only
      rw [show secretAuctionIR.mode = .machine from rfl, auction_eval_prefix]
      simp only [auctionDispatchBody, IRStmt.seqList, evalIRStmtObs_seq, evalIRStmtObs_eq,
        ir_slots_writeBuf, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
        initIRState, IRInput.ofMachine]
      rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6)]
      cases hp0 : (st.getD 0 0#64 == 0#64) with
      | true =>
          simp only [↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_seq]
          rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
          rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
          rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
          rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
          rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
          simp only [evalIRStmtObs_returnOk_machine]
          refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
          · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
          · simp [decodeAuctionOutcome]
          · simp
          · simp only [IRObs.append, auctionExpectedObs, hp0, ↓reduceIte, List.cons_append, List.nil_append]; simp
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_returnReject_machine]
          refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
          · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
          · simp [decodeAuctionOutcome]
          · simp
          · simp only [IRObs.append, auctionExpectedObs, hp0, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
  | submitBid bidder amount =>
      dsimp only [AuctionInput.toCmdArgs, auctionSpecStep]
      unfold evalIRProgObs; dsimp only
      rw [show secretAuctionIR.mode = .machine from rfl, auction_eval_prefix]
      simp only [auctionDispatchBody, IRStmt.seqList, evalIRStmtObs_seq, evalIRStmtObs_eq,
        ir_slots_writeBuf, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
        initIRState, IRInput.ofMachine]
      rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7)]
      rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7)]
      cases hp1 : (st.getD 0 0#64 == 1#64) with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_returnReject_machine]
          refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
          · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
          · simp [decodeAuctionOutcome]
          · simp
          · simp only [IRObs.append, auctionExpectedObs, hp1, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      | true =>
          simp only [Bool.true_and, ↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_seq, evalIRStmtObs_assignConst, evalIRStmtObs_ult, ir_slots_writeBuf,
            IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 15),
            IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 13),
            IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 12)]
          cases hbc : BitVec.ult (st.getD 1 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
              simp only [evalIRStmtObs_returnReject_machine]
              refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
              · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
              · simp [decodeAuctionOutcome]
              · simp
              · simp only [IRObs.append, auctionExpectedObs, hp1, hbc, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          | true =>
              simp only [↓reduceIte]
              rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
              simp only [evalIRStmtObs_seq, evalIRStmtObs_ult, evalIRStmtObs_select, evalIRStmtObs_add]
              rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
              rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
              rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
              rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
              rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
              simp only [evalIRStmtObs_returnOk_machine]
              have hsel : ∀ (x y : U64),
                  (if (if BitVec.ult (st.getD 3 0#64) amount = true then 1#64 else 0#64) != 0#64 then x else y) =
                  (if BitVec.ult (st.getD 3 0#64) amount = true then x else y) := by
                intro x y; cases BitVec.ult (st.getD 3 0#64) amount <;> rfl
              refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
              · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
              · simp [decodeAuctionOutcome]
              · simp
              · simp only [IRObs.append, auctionExpectedObs, hp1, hbc, ↓reduceIte, List.cons_append, List.nil_append]; simp
  | closeAuction =>
      dsimp only [AuctionInput.toCmdArgs, auctionSpecStep]
      unfold evalIRProgObs; dsimp only
      rw [show secretAuctionIR.mode = .machine from rfl, auction_eval_prefix]
      simp only [auctionDispatchBody, IRStmt.seqList, evalIRStmtObs_seq, evalIRStmtObs_eq,
        ir_slots_writeBuf, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
        initIRState, IRInput.ofMachine]
      rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7)]
      rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8)]
      rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7)]
      cases hp1 : (st.getD 0 0#64 == 1#64) with
      | true =>
          simp only [↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_seq]
          rw [evalIRStmtObs_storeWord_ok _ _ _ _ _ (by simp; decide)]; dsimp only
          simp only [evalIRStmtObs_returnOk_machine]
          refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
          · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
          · simp [decodeAuctionOutcome]
          · simp
          · simp only [IRObs.append, auctionExpectedObs, hp1, ↓reduceIte, List.cons_append, List.nil_append]; simp
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_returnReject_machine]
          refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
          · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
          · simp [decodeAuctionOutcome]
          · simp
          · simp only [IRObs.append, auctionExpectedObs, hp1, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
  | revealWinner =>
      dsimp only [AuctionInput.toCmdArgs, auctionSpecStep]
      unfold evalIRProgObs; dsimp only
      rw [show secretAuctionIR.mode = .machine from rfl, auction_eval_prefix]
      simp only [auctionDispatchBody, IRStmt.seqList, evalIRStmtObs_seq, evalIRStmtObs_eq,
        ir_slots_writeBuf, IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
        initIRState, IRInput.ofMachine]
      rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 8), IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7)]
      rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8)]
      rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 8),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 6),
        IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 5), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 9)]
      rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
      simp only [evalIRStmtObs_seq, evalIRStmtObs_eq, ir_slots_writeBuf, IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10), IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8)]
      cases hp2 : (st.getD 0 0#64 == 2#64) with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_returnReject_machine]
          refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
          · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
          · simp [decodeAuctionOutcome]
          · simp
          · simp only [IRObs.append, auctionExpectedObs, hp2, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      | true =>
          simp only [Bool.true_and, ↓reduceIte]
          rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
          simp only [evalIRStmtObs_seq, evalIRStmtObs_ugt, ir_slots_writeBuf, IRState.setSlot_same,
            IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 14),
            IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 12),
            IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 15), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 14),
            IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 13), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 12),
            IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
            IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
            IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 7), IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6)]
          cases hbc0 : BitVec.ult 0#64 (st.getD 1 0#64) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [evalIRStmtObs_ifThenElse_false _ _ _ _ _ (by simp)]
              simp only [evalIRStmtObs_returnReject_machine]
              refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
              · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]
              · simp [decodeAuctionOutcome]
              · simp
              · simp only [IRObs.append, auctionExpectedObs, hp2, hbc0, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          | true =>
              simp only [↓reduceIte]
              rw [evalIRStmtObs_ifThenElse_true _ _ _ _ _ (by simp)]
              simp only [evalIRStmtObs_seq]
              rw [evalIRStmtObs_emitEffect_ok _ _ _ _ _ _ (by simp; decide)]; dsimp only
              simp only [evalIRStmtObs_returnOk_machine]
              have hp2eq : st.getD 0 0#64 = 2#64 := beq_iff_eq.mp hp2
              refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
              · simp [readIROutWords, IRState.writeBuf, secretAuctionIR, List.range_succ]; simpa using hp2eq
              · simp [decodeAuctionOutcome]
              · simp
              · simp only [IRObs.append, auctionExpectedObs, hp2, hbc0, ↓reduceIte, List.cons_append, List.nil_append]; simp

theorem secretAuctionIR_eval_spec (st : List U64) (inp : AuctionInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let (st', out, effs) := auctionSpecStep st inp
    ∃ res : IRResult,
      evalIRProg secretAuctionIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs := by
  rcases hargs : inp.toCmdArgs with ⟨cmd, a0, a1, a2⟩
  rcases hsp : auctionSpecStep st inp with ⟨st', out, effs⟩
  dsimp only
  have hobs := secretAuctionIR_evalObs_spec st inp
  dsimp only at hobs; rw [hargs, hsp] at hobs; dsimp only at hobs
  obtain ⟨res, irObs, hevObs, hout, hdec, heff, _⟩ := hobs
  have her := eraseIRObs_prog secretAuctionIR (IRInput.ofMachine st cmd a0 a1 a2)
  rw [hevObs] at her
  exact ⟨res, her.symm, hout, hdec, heff⟩

/-- **Target-Independent Theorem #7 (`secretAuctionIR_declassifying_ni`)**:
    Termination-sensitive two-run `DeclassifyingNI` over `IRObsEvent` traces. -/
theorem secretAuctionIR_declassifying_ni :
    DeclassifyingNI auctionAbstractContract
      (familyIrObservedRun secretAuctionIR AuctionInput.toCmdArgs decodeAuctionOutcome)
      auctionPublicView auctionReleasePolicy := by
  intro s1 s2 i1 i2 _ _ _ _ hpubS hpubI
  have hpEq : s1.getD 0 0#64 = s2.getD 0 0#64 := (Prod.mk.inj hpubS).1
  have hbcEq : s1.getD 1 0#64 = s2.getD 1 0#64 := (Prod.mk.inj hpubS).2
  rcases hargs1 : i1.toCmdArgs with ⟨c1, a10, a11, a12⟩
  rcases hargs2 : i2.toCmdArgs with ⟨c2, a20, a21, a22⟩
  rcases hsp1 : auctionSpecStep s1 i1 with ⟨s1', o1, e1⟩
  rcases hsp2 : auctionSpecStep s2 i2 with ⟨s2', o2, e2⟩
  have hobs1 := secretAuctionIR_evalObs_spec s1 i1
  have hobs2 := secretAuctionIR_evalObs_spec s2 i2
  dsimp only at hobs1 hobs2
  rw [hargs1, hsp1] at hobs1; rw [hargs2, hsp2] at hobs2
  dsimp only at hobs1 hobs2
  obtain ⟨r1, irO1, hev1, ho1, hd1, he1, hob1⟩ := hobs1
  obtain ⟨r2, irO2, hev2, ho2, hd2, he2, hob2⟩ := hobs2
  have hrun1 : familyIrObservedRun secretAuctionIR AuctionInput.toCmdArgs decodeAuctionOutcome s1 i1 =
      some (s1', o1, e1, auctionExpectedObs s1 i1) := by
    unfold familyIrObservedRun; dsimp only; rw [hargs1]; dsimp only; rw [hev1]; dsimp only; rw [ho1, hd1, he1, hob1]
  have hrun2 : familyIrObservedRun secretAuctionIR AuctionInput.toCmdArgs decodeAuctionOutcome s2 i2 =
      some (s2', o2, e2, auctionExpectedObs s2 i2) := by
    unfold familyIrObservedRun; dsimp only; rw [hargs2]; dsimp only; rw [hev2]; dsimp only; rw [ho2, hd2, he2, hob2]
  constructor
  · rw [hrun1, hrun2]; exact Iff.rfl
  · intro st1' out1 eff1 obs1 st2' out2 eff2 obs2 hr1 hr2
    rw [hrun1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hr1
    rw [hrun2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hr2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr2
    cases i1 <;> cases i2 <;> simp [auctionPublicView, AuctionInput.pub] at hpubI
    · unfold auctionSpecStep at hsp1 hsp2; dsimp only at hsp1 hsp2; rw [← hpEq] at hsp2
      cases hp0 : (s1.getD 0 0#64 == 0#64) <;>
        (simp only [hp0, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hsp1 hsp2
         obtain ⟨rfl, rfl, rfl⟩ := hsp1; obtain ⟨rfl, rfl, rfl⟩ := hsp2
         refine ⟨rfl, by simp [auctionReleasePolicy], fun _ => ⟨?_, rfl, rfl, ?_⟩⟩
         · simp only [auctionPublicView, List.getD_cons_zero, List.getD_cons_succ, hpEq, hbcEq]
         · simp only [auctionExpectedObs, hpEq])
    · unfold auctionSpecStep at hsp1 hsp2; dsimp only at hsp1 hsp2; rw [← hpEq, ← hbcEq] at hsp2
      cases hcond : (s1.getD 0 0#64 == 1#64 && BitVec.ult (s1.getD 1 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS)) <;>
        (simp only [hcond, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hsp1 hsp2
         obtain ⟨rfl, rfl, rfl⟩ := hsp1; obtain ⟨rfl, rfl, rfl⟩ := hsp2
         refine ⟨rfl, by simp [auctionReleasePolicy], fun _ => ⟨?_, rfl, rfl, ?_⟩⟩
         · simp only [auctionPublicView, List.getD_cons_zero, List.getD_cons_succ, hpEq, hbcEq]
         · simp only [auctionExpectedObs, hpEq, hbcEq])
    · unfold auctionSpecStep at hsp1 hsp2; dsimp only at hsp1 hsp2; rw [← hpEq, ← hbcEq] at hsp2
      cases hp1 : (s1.getD 0 0#64 == 1#64) <;>
        (simp only [hp1, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hsp1 hsp2
         obtain ⟨rfl, rfl, rfl⟩ := hsp1; obtain ⟨rfl, rfl, rfl⟩ := hsp2
         refine ⟨rfl, by simp [auctionReleasePolicy], fun _ => ⟨?_, rfl, rfl, ?_⟩⟩
         · simp only [auctionPublicView, List.getD_cons_zero, List.getD_cons_succ, hpEq, hbcEq]
         · simp only [auctionExpectedObs, hpEq])
    · unfold auctionSpecStep at hsp1 hsp2; dsimp only at hsp1 hsp2; rw [← hpEq, ← hbcEq] at hsp2
      cases hp2 : (s1.getD 0 0#64 == 2#64) with
      | false =>
          simp only [hp2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp1 hsp2
          obtain ⟨rfl, rfl, rfl⟩ := hsp1; obtain ⟨rfl, rfl, rfl⟩ := hsp2
          refine ⟨rfl, by simp [auctionReleasePolicy], fun _ => ⟨?_, rfl, rfl, ?_⟩⟩
          · simp only [auctionPublicView, List.getD_cons_zero, List.getD_cons_succ, hpEq, hbcEq]
          · simp only [auctionExpectedObs, ← hpEq, hp2, Bool.false_eq_true, ↓reduceIte]
      | true =>
          cases hbc0 : BitVec.ult 0#64 (s1.getD 1 0#64) with
          | false =>
              simp only [hp2, hbc0, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp1 hsp2
              obtain ⟨rfl, rfl, rfl⟩ := hsp1; obtain ⟨rfl, rfl, rfl⟩ := hsp2
              refine ⟨rfl, by simp [auctionReleasePolicy], fun _ => ⟨?_, rfl, rfl, ?_⟩⟩
              · simp only [auctionPublicView, List.getD_cons_zero, List.getD_cons_succ, hpEq, hbcEq]
              · simp only [auctionExpectedObs, ← hpEq, ← hbcEq, hp2, hbc0, Bool.false_eq_true, ↓reduceIte]
          | true =>
              simp only [hp2, hbc0, Bool.and_true, ↓reduceIte, Prod.mk.injEq] at hsp1 hsp2
              obtain ⟨rfl, rfl, rfl⟩ := hsp1; obtain ⟨rfl, rfl, rfl⟩ := hsp2
              have hp2eq : s1.getD 0 0#64 = 2#64 := beq_iff_eq.mp hp2
              have hbcPos : 0 < (s1.getD 1 0#64).toNat := (bv64_ult_iff 0#64 _).mp hbc0
              have hauth1 : auctionReleasePolicy.authorized s1 .revealWinner (.ok (s1.getD 2 0#64)) :=
                ⟨hp2eq, hbcPos, rfl, rfl⟩
              have hauth2 : auctionReleasePolicy.authorized s2 .revealWinner (.ok (s2.getD 2 0#64)) :=
                ⟨hpEq ▸ hp2eq, hbcEq ▸ hbcPos, rfl, rfl⟩
              refine ⟨rfl, ⟨fun _ => hauth2, fun _ => hauth1⟩, ?_⟩
              rintro ⟨r, hr1p, hr2p⟩
              have hrel1 : r = some (s1.getD 2 0#64, s1.getD 3 0#64) := by
                rcases hr1p with ⟨_, hr⟩ | ⟨hna, _⟩
                · rw [auctionReleasePolicy] at hr; dsimp only at hr
                  have hc1 : (s1.getD 0 0#64 = 2#64 ∧ 0 < (s1.getD 1 0#64).toNat) ∧ (AuctionInput.revealWinner == AuctionInput.revealWinner) = true :=
                    ⟨⟨hp2eq, hbcPos⟩, rfl⟩
                  simp only [hc1] at hr; exact hr
                · exact absurd hauth1 hna
              have hrel2 : r = some (s2.getD 2 0#64, s2.getD 3 0#64) := by
                rcases hr2p with ⟨_, hr⟩ | ⟨hna, _⟩
                · rw [auctionReleasePolicy] at hr; dsimp only at hr
                  have hc2 : (s2.getD 0 0#64 = 2#64 ∧ 0 < (s2.getD 1 0#64).toNat) ∧ (AuctionInput.revealWinner == AuctionInput.revealWinner) = true :=
                    ⟨⟨hpEq ▸ hp2eq, hbcEq ▸ hbcPos⟩, rfl⟩
                  simp only [hc2] at hr; exact hr
                · exact absurd hauth2 hna
              have hpairEq : (s1.getD 2 0#64, s1.getD 3 0#64) = (s2.getD 2 0#64, s2.getD 3 0#64) :=
                Option.some.inj (hrel1.symm.trans hrel2)
              have hwbEq : s1.getD 2 0#64 = s2.getD 2 0#64 := (Prod.mk.inj hpairEq).1
              have hwaEq : s1.getD 3 0#64 = s2.getD 3 0#64 := (Prod.mk.inj hpairEq).2
              exact ⟨by simp only [auctionPublicView, List.getD_cons_zero, List.getD_cons_succ, hbcEq],
                     by simp only [auctionPublicView, hwbEq],
                     by simp only [auctionPublicView, hwbEq, hwaEq, hbcEq],
                     by simp only [auctionExpectedObs, ← hpEq, ← hbcEq, hwbEq, hwaEq]⟩

/-! ============================================================================
    8. Mandatory Target-Independent Negative Refutations (`¬ ...`)
    ============================================================================ -/

/-- **Negative Refutation #1 (`neg_utf8_overlong_rejected`)**. -/
theorem neg_utf8_overlong_rejected :
    let overlong2 : List U64 := [0xC0#64, 0xAF#64]
    let overlong3 : List U64 := [0xE0#64, 0x80#64, 0xAF#64]
    let overlong4 : List U64 := [0xF0#64, 0x80#64, 0x80#64, 0xAF#64]
    validUtf8 overlong2 = false ∧ validUtf8 overlong3 = false ∧ validUtf8 overlong4 = false ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray overlong2) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray overlong3) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray overlong4) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } := by
  decide

/-- **Negative Refutation #2 (`neg_utf8_surrogate_rejected`)**. -/
theorem neg_utf8_surrogate_rejected :
    let surLo : List U64 := [0xED#64, 0xA0#64, 0x80#64]
    let surHi : List U64 := [0xED#64, 0xBF#64, 0xBF#64]
    validUtf8 surLo = false ∧ validUtf8 surHi = false ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray surLo) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray surHi) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } := by
  decide

/-- **Negative Refutation #3 (`neg_utf8_out_of_range_rejected`)**. -/
theorem neg_utf8_out_of_range_rejected :
    let oor1 : List U64 := [0xF4#64, 0x90#64, 0x80#64, 0x80#64]
    let oor2 : List U64 := [0xF5#64, 0x80#64, 0x80#64, 0x80#64]
    validUtf8 oor1 = false ∧ validUtf8 oor2 = false ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray oor1) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } ∧
    evalIRProg canonicalUtf8IR (IRInput.ofPureArray oor2) =
      some { status := 1#64, reply := 0#64, outWords := [], effects := [] } := by
  decide

/-- Buggy auction IR leaking secret `winBid` during `submit_bid` before `close`. -/
noncomputable def buggyAuctionLeakBeforeCloseIR : IRProg where
  name       := "buggy_auction_leak_before_close"
  mode       := .machine
  outWords   := 5
  maxEffects := 1
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64, .assignConst 7 2#64, .assignConst 8 3#64, .assignConst 9 4#64
    , .loadWord 10 .inBuf 5, .loadWord 11 .inBuf 6, .loadWord 12 .inBuf 7, .loadWord 13 .inBuf 8, .loadWord 14 .inBuf 9
    , .storeWord .outBuf 5 10, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12, .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
    , .assignBinOp 15 .eq 1 6
    , .ifThenElse 15
        (.seqList
          [ .assignBinOp 15 .ult 13 3
          , .select 14 15 13 3, .select 13 15 3 13, .select 12 15 2 12
          , .assignBinOp 11 .add 11 6
          , .storeWord .outBuf 5 6, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12, .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
          , .returnOk 13 ])
        (.returnReject 6)
    ]

theorem buggyAuctionLeakBeforeCloseIR_wf : buggyAuctionLeakBeforeCloseIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- **Negative Refutation #4 (`neg_auction_disclosure_before_close`)**. -/
theorem neg_auction_disclosure_before_close :
    ¬ DeclassifyingNI auctionAbstractContract
        (familyIrObservedRun buggyAuctionLeakBeforeCloseIR AuctionInput.toCmdArgs decodeAuctionOutcome)
        auctionPublicView auctionReleasePolicy := by
  intro hni
  let s1 : List U64 := [1#64, 1#64, 10#64, 100#64, 0#64]
  let s2 : List U64 := [1#64, 1#64, 10#64, 500#64, 0#64]
  let i1 : AuctionInput := .submitBid 20#64 50#64
  let i2 : AuctionInput := .submitBid 20#64 50#64
  have hpair := hni s1 s2 i1 i2 ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ trivial trivial rfl rfl
  have hr1 : familyIrObservedRun buggyAuctionLeakBeforeCloseIR AuctionInput.toCmdArgs decodeAuctionOutcome s1 i1 =
      some ([1#64, 2#64, 10#64, 100#64, 50#64], .ok 100#64, [],
        [.memLoad .inBuf 0, .memLoad .inBuf 1, .memLoad .inBuf 2, .memLoad .inBuf 3, .memLoad .inBuf 4,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4,
         .branch true,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]) := by
    decide
  have hr2 : familyIrObservedRun buggyAuctionLeakBeforeCloseIR AuctionInput.toCmdArgs decodeAuctionOutcome s2 i2 =
      some ([1#64, 2#64, 10#64, 500#64, 50#64], .ok 500#64, [],
        [.memLoad .inBuf 0, .memLoad .inBuf 1, .memLoad .inBuf 2, .memLoad .inBuf 3, .memLoad .inBuf 4,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4,
         .branch true,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]) := by
    decide
  have heffEq : auctionReleasePolicy.EffectiveEq s1 i1 (.ok 100#64) s2 i2 (.ok 500#64) :=
    ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy
      (fun h => by dsimp only [auctionReleasePolicy, i1] at h; cases h.2.2.1)
      (fun h => by dsimp only [auctionReleasePolicy, i2] at h; cases h.2.2.1)
  have houtEq := ((hpair.2 _ _ _ _ _ _ _ _ hr1 hr2).2.2 heffEq).2.1
  simp [auctionPublicView] at houtEq

/-- Buggy auction IR branching on secret `winBid <u amount` during `submit_bid`. -/
noncomputable def buggyAuctionBranchBidIR : IRProg where
  name       := "buggy_auction_branch_bid"
  mode       := .machine
  outWords   := 5
  maxEffects := 1
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64, .assignConst 7 2#64, .assignConst 8 3#64, .assignConst 9 4#64
    , .loadWord 10 .inBuf 5, .loadWord 11 .inBuf 6, .loadWord 12 .inBuf 7, .loadWord 13 .inBuf 8, .loadWord 14 .inBuf 9
    , .storeWord .outBuf 5 10, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12, .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
    , .assignBinOp 15 .eq 1 6
    , .ifThenElse 15
        (.seqList
          [ .assignBinOp 15 .ult 13 3
          , .ifThenElse 15
              (.seqList [ .assignMov 14 13, .assignMov 13 3, .assignMov 12 2 ])
              (.assignMov 14 3)
          , .assignBinOp 11 .add 11 6
          , .storeWord .outBuf 5 6, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12, .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
          , .returnOk 11 ])
        (.returnReject 6)
    ]

theorem buggyAuctionBranchBidIR_wf : buggyAuctionBranchBidIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

/-- **Negative Refutation #5 (`neg_auction_secret_dependent_observation`)**. -/
theorem neg_auction_secret_dependent_observation :
    ¬ DeclassifyingNI auctionAbstractContract
        (familyIrObservedRun buggyAuctionBranchBidIR AuctionInput.toCmdArgs decodeAuctionOutcome)
        auctionPublicView auctionReleasePolicy := by
  intro hni
  let s1 : List U64 := [1#64, 1#64, 10#64, 100#64, 0#64]
  let s2 : List U64 := [1#64, 1#64, 10#64, 100#64, 0#64]
  let i1 : AuctionInput := .submitBid 20#64 200#64
  let i2 : AuctionInput := .submitBid 20#64 50#64
  have hpair := hni s1 s2 i1 i2 ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩ trivial trivial rfl rfl
  have hr1 : familyIrObservedRun buggyAuctionBranchBidIR AuctionInput.toCmdArgs decodeAuctionOutcome s1 i1 =
      some ([1#64, 2#64, 20#64, 200#64, 100#64], .ok 2#64, [],
        [.memLoad .inBuf 0, .memLoad .inBuf 1, .memLoad .inBuf 2, .memLoad .inBuf 3, .memLoad .inBuf 4,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4,
         .branch true, .branch true,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]) := by
    decide
  have hr2 : familyIrObservedRun buggyAuctionBranchBidIR AuctionInput.toCmdArgs decodeAuctionOutcome s2 i2 =
      some ([1#64, 2#64, 10#64, 100#64, 50#64], .ok 2#64, [],
        [.memLoad .inBuf 0, .memLoad .inBuf 1, .memLoad .inBuf 2, .memLoad .inBuf 3, .memLoad .inBuf 4,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4,
         .branch true, .branch false,
         .memStore .outBuf 0, .memStore .outBuf 1, .memStore .outBuf 2, .memStore .outBuf 3, .memStore .outBuf 4]) := by
    decide
  have heffEq : auctionReleasePolicy.EffectiveEq s1 i1 (.ok 2#64) s2 i2 (.ok 2#64) :=
    ReleasePolicy.effectiveEq_of_unauth auctionReleasePolicy
      (fun h => by dsimp only [auctionReleasePolicy, i1] at h; cases h.2.2.1)
      (fun h => by dsimp only [auctionReleasePolicy, i2] at h; cases h.2.2.1)
  have hobsEq := ((hpair.2 _ _ _ _ _ _ _ _ hr1 hr2).2.2 heffEq).2.2.2
  cases hobsEq

def wrongWeightsEval (bv : BitVec 3) : Fin 3 :=
  let n := bv.toNat
  if n < 2 then ⟨0, by decide⟩
  else if n < 6 then ⟨1, by decide⟩
  else ⟨2, by decide⟩

/-- **Negative Refutation #6 (`neg_dist_wrong_probability_weights`)**. -/
theorem neg_dist_wrong_probability_weights :
    (∀ y : Fin 3, ∃ bv : BitVec 3, wrongWeightsEval bv = y) ∧
    ¬ RealizesDist (fairBitDist 3) wrongWeightsEval targetDyadicDist := by
  constructor
  · intro y; rcases y with ⟨v, hv⟩
    match v with
    | 0 => exact ⟨0#3, rfl⟩
    | 1 => exact ⟨2#3, rfl⟩
    | 2 => exact ⟨6#3, rfl⟩
  · intro hreal
    exact absurd (hreal (fun x : Fin 3 => x == ⟨0, by decide⟩)) (by decide)

/-- **Negative Refutation #7 (`neg_dist_uniform_thirds_unrealizable`)**. -/
theorem neg_dist_uniform_thirds_unrealizable (k : Nat) (f : BitVec k → Fin 3) :
    ¬ RealizesFairBitUniform3 k f :=
  uniform_thirds_impossible_on_fair_bits k f

def concreteApproxSpec : ApproxSpec Nat where
  domain     := [4, 5, 7]
  feasible   := fun x => x ∈ ([4, 5, 7] : List Nat)
  cost       := CanonRat.ofNat
  ratio      := CanonRat.normalize 3 2 (by decide)
  ratioGeOne := by decide
  nonEmpty   := ⟨4, by decide, by decide⟩
  nonNeg     := fun x _ _ => by unfold CanonRat.le CanonRat.zero CanonRat.ofNat CanonRat.ofInt; simp

/-- **Negative Refutation #8 (`neg_approx_bound_violation`)**. -/
theorem neg_approx_bound_violation :
    concreteApproxSpec.Satisfies 5 ∧ ¬ concreteApproxSpec.Satisfies 7 := by
  constructor
  · refine ⟨by simp [concreteApproxSpec], by simp [concreteApproxSpec], 4,
      by simp [concreteApproxSpec], by simp [concreteApproxSpec], ?_, by decide⟩
    intro y hy _
    simp only [concreteApproxSpec, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  · rintro ⟨_, _, opt, hoptDom, _, hoptMin, hbound⟩
    simp only [concreteApproxSpec, List.mem_cons, List.not_mem_nil, or_false] at hoptDom
    rcases hoptDom with rfl | rfl | rfl
    · exact absurd hbound (by decide)
    · exact absurd (hoptMin 4 (by simp [concreteApproxSpec]) (by simp [concreteApproxSpec])) (by decide)
    · exact absurd (hoptMin 4 (by simp [concreteApproxSpec]) (by simp [concreteApproxSpec])) (by decide)

end FamilyIRSpecLib
