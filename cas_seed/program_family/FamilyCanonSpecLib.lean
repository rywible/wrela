/-
  FamilyCanonSpecLib: Target-independent canonical-ABI program definitions,
  correctness proofs, incremental/closed-form equivalence, declassifying
  noninterference, and `WrelaCore.Core.Canonical` semantic bridge lemmas for
  all seven broad-family programs.

  Design invariants:
  - ZERO target ISA imports (must NOT import `WrelaCore.Isa.Rv64`,
    `WrelaTargets.Isa.Wasm`, `WrelaTargets.Isa.WasmTarget`, `WrelaIRToRv64`,
    or `WrelaIRToWasm`).
  - Installed into `.cas/heads/prooflib` and reused identically by BOTH the
    `rv64im` AND `wasm_int` 6-kernel admission proofs across all 7 families!
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide`, zero `bv_decide`, zero `unsafe`, zero `partial`,
    zero `implemented_by`, zero IEEE-754 floats.
-/
import WrelaCore.Semantics
import WrelaCore.Core.Canonical
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement
import WrelaCore.Core.BoundedValues
import WrelaCore.Core.DataAndStreams
import WrelaCore.Core.TracesAndDist
import WrelaIR
import FamilyIRSpecLib

set_option genCtorIdx false
set_option linter.unusedSimpArgs false

namespace FamilyCanonSpecLib

open WrelaCore.Semantics
open WrelaCore.Core.Canonical
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.TracesAndDist
open WrelaIR
open FamilyIRSpecLib

/-! ============================================================================
    0. Shared Target-Independent Canonical Evaluator & BitVec Helpers
    ============================================================================ -/

theorem eval_binOp_step (f : Nat) (o c n : CanonEnv) (op : CanonBinOp)
    (e1 e2 : CanonExpr) (v1 v2 : CanonVal)
    (h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 = some v1)
    (h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 = some v2) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.binOp op e1 e2) = evalBinOp op v1 v2 := by
  simp only [WrelaCore.Core.Canonical.evalExpr, h1, h2]

theorem eval_ifE_step (f : Nat) (o c n : CanonEnv) (cond t e : CanonExpr) (b : Bool)
    (hc : WrelaCore.Core.Canonical.evalExpr f o c n cond = some (.bool b)) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.ifE cond t e) =
      if b then WrelaCore.Core.Canonical.evalExpr f o c n t else WrelaCore.Core.Canonical.evalExpr f o c n e := by
  cases b <;> simp [WrelaCore.Core.Canonical.evalExpr, hc]

theorem eval_letE_step (f : Nat) (o c n : CanonEnv) (vnm : String)
    (val body : CanonExpr) (v : CanonVal)
    (hv : WrelaCore.Core.Canonical.evalExpr f o c n val = some v) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.letE vnm val body) =
      WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm v) n body := by
  simp only [WrelaCore.Core.Canonical.evalExpr, hv]

theorem eval_len_var (f : Nat) (o c n : CanonEnv) (vnm : String) (vals : List CanonVal)
    (h : envLookup c vnm = some (.seq vals)) :
    WrelaCore.Core.Canonical.evalExpr (f + 2) o c n (.call "len" [.var vnm]) = some (.u64 vals.length) := by
  simp [WrelaCore.Core.Canonical.evalExpr, List.mapM, List.mapM.loop, h, evalBuiltinCall]

theorem eval_index_step (f : Nat) (o c n : CanonEnv) (e1 e2 : CanonExpr)
    (vals : List CanonVal) (idx : Nat)
    (h1 : WrelaCore.Core.Canonical.evalExpr f o c n e1 = some (.seq vals))
    (h2 : WrelaCore.Core.Canonical.evalExpr f o c n e2 = some (.u64 idx)) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.index e1 e2) = vals[idx]? := by
  simp only [WrelaCore.Core.Canonical.evalExpr, h1, h2]

theorem eval_u64Lit (f : Nat) (o c n : CanonEnv) (v : Nat) (hv : v < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.u64Lit v) = some (.u64 v) := by
  simp [WrelaCore.Core.Canonical.evalExpr, u64InRange, hv]

theorem foldlM_forall_eq (f : Nat) (o c n : CanonEnv) (vnm : String) (body : CanonExpr)
    (P : Nat → Bool) :
    ∀ (xs : List Nat) (acc : Bool),
      (∀ k ∈ xs, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 k)) n body = some (.bool (P k))) →
      xs.foldlM (fun a i =>
        if !a then some false
        else match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
          | some (.bool b) => some b
          | _ => none) acc = some (acc && xs.all P) := by
  intro xs
  induction xs with
  | nil => intro acc _; simp
  | cons x rest ih =>
    intro acc hBody
    cases acc with
    | false =>
      have hfalse : ∀ ys : List Nat,
          ys.foldlM (fun a i =>
            if !a then some false
            else match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
              | some (.bool b) => some b
              | _ => none) false = some false := by
        intro ys
        induction ys with
        | nil => rfl
        | cons _ tl iht => simpa [List.foldlM_cons] using iht
      simpa using hfalse (x :: rest)
    | true =>
      have hx := hBody x (List.Mem.head _)
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx,
        Option.bind_eq_bind, Option.bind_some, Bool.true_and, List.all_cons]
      exact ih (P x) (fun k hk => hBody k (List.Mem.tail _ hk))

theorem eval_quant_forall_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (lo hi : Nat) (P : Nat → Bool)
    (hlo : WrelaCore.Core.Canonical.evalExpr f o c n loE = some (.u64 lo))
    (hhi : WrelaCore.Core.Canonical.evalExpr f o c n hiE = some (.u64 hi))
    (hle : lo ≤ hi) (hcap : hi - lo ≤ CANON_MAX_LIST_LEN)
    (hBody : ∀ k < hi - lo, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 (lo + k))) n body = some (.bool (P (lo + k)))) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.quant .forallQ vnm loE hiE body) =
      some (.bool (((List.range (hi - lo)).map (fun k => lo + k)).all P)) := by
  unfold WrelaCore.Core.Canonical.evalExpr
  dsimp only
  rw [hlo, hhi]
  have hcond : (decide (hi < lo) || decide (hi - lo > CANON_MAX_LIST_LEN)) = false := by
    have h1 : ¬ (hi < lo) := by omega
    have h2 : ¬ (hi - lo > CANON_MAX_LIST_LEN) := by omega
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  suffices hF : ∀ (ks : List Nat) (acc : Bool),
      (∀ k ∈ ks, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 k)) n body = some (.bool (P k))) →
      ks.foldlM (fun acc i =>
        if !acc then some false
        else match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
          | some (.bool b) => some b
          | _ => none) acc = some (acc && ks.all P) by
    have hres := hF ((List.range (hi - lo)).map (fun k => lo + k)) true
      (fun k hk => by
        rw [List.mem_map] at hk
        rcases hk with ⟨j, hj, rfl⟩
        exact hBody j (List.mem_range.mp hj))
    exact (congrArg (Option.map CanonVal.bool) hres).trans (by simp)
  intro ks
  induction ks with
  | nil => intro acc _; simp
  | cons x rest ih =>
    intro acc hB
    cases acc with
    | false =>
      simp only [List.foldlM_cons, Bool.not_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      simpa using ih false (fun k hk => hB k (List.Mem.tail _ hk))
    | true =>
      have hx := hB x (List.Mem.head _)
      simp only [List.foldlM_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx,
        Option.bind_eq_bind, Option.bind_some, List.all_cons, Bool.true_and]
      exact ih (P x) (fun k hk => hB k (List.Mem.tail _ hk))

theorem eval_quant_count_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (lo hi : Nat) (P : Nat → Bool)
    (hlo : WrelaCore.Core.Canonical.evalExpr f o c n loE = some (.u64 lo))
    (hhi : WrelaCore.Core.Canonical.evalExpr f o c n hiE = some (.u64 hi))
    (hle : lo ≤ hi) (hcap : hi - lo ≤ CANON_MAX_LIST_LEN)
    (hBody : ∀ k < hi - lo, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 (lo + k))) n body = some (.bool (P (lo + k)))) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.quant .countQ vnm loE hiE body) =
      some (.u64 (((List.range (hi - lo)).map (fun k => lo + k)).countP P)) := by
  unfold WrelaCore.Core.Canonical.evalExpr
  dsimp only
  rw [hlo, hhi]
  have hcond : (decide (hi < lo) || decide (hi - lo > CANON_MAX_LIST_LEN)) = false := by
    have h1 : ¬ (hi < lo) := by omega
    have h2 : ¬ (hi - lo > CANON_MAX_LIST_LEN) := by omega
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  suffices hF : ∀ (ks : List Nat) (acc : Nat),
      (∀ k ∈ ks, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 k)) n body = some (.bool (P k))) →
      ks.foldlM (fun acc i =>
        match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
        | some (.bool true) => some (acc + 1)
        | some (.bool false) => some acc
        | _ => none) acc = some (acc + ks.countP P) by
    have hres := hF ((List.range (hi - lo)).map (fun k => lo + k)) 0
      (fun k hk => by
        rw [List.mem_map] at hk
        rcases hk with ⟨j, hj, rfl⟩
        exact hBody j (List.mem_range.mp hj))
    exact (congrArg (Option.map CanonVal.u64) hres).trans (by simp)
  intro ks
  induction ks with
  | nil => intro acc _; simp
  | cons x rest ih =>
    intro acc hB
    have hx := hB x (List.Mem.head _)
    simp only [List.foldlM_cons, hx, List.countP_cons]
    cases hpx : P x with
    | false =>
      simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      exact ih acc (fun k hk => hB k (List.Mem.tail _ hk))
    | true =>
      simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
      rw [ih (acc + 1) (fun k hk => hB k (List.Mem.tail _ hk))]
      congr 1; omega

theorem eval_quant_sum_eq (f : Nat) (o c n : CanonEnv) (vnm : String)
    (loE hiE body : CanonExpr) (lo hi : Nat) (V : Nat → Nat)
    (hlo : WrelaCore.Core.Canonical.evalExpr f o c n loE = some (.u64 lo))
    (hhi : WrelaCore.Core.Canonical.evalExpr f o c n hiE = some (.u64 hi))
    (hle : lo ≤ hi) (hcap : hi - lo ≤ CANON_MAX_LIST_LEN)
    (hbound : (((List.range (hi - lo)).map (fun k => lo + k)).map V).sum < 2 ^ 64)
    (hBody : ∀ k < hi - lo, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 (lo + k))) n body = some (.u64 (V (lo + k)))) :
    WrelaCore.Core.Canonical.evalExpr (f + 1) o c n (.quant .sumQ vnm loE hiE body) =
      some (.u64 ((((List.range (hi - lo)).map (fun k => lo + k)).map V).sum)) := by
  unfold WrelaCore.Core.Canonical.evalExpr
  dsimp only
  rw [hlo, hhi]
  have hcond : (decide (hi < lo) || decide (hi - lo > CANON_MAX_LIST_LEN)) = false := by
    have h1 : ¬ (hi < lo) := by omega
    have h2 : ¬ (hi - lo > CANON_MAX_LIST_LEN) := by omega
    simp [h1, h2]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  suffices hF : ∀ (ks : List Nat) (acc : Nat),
      acc + (ks.map V).sum < 2 ^ 64 →
      (∀ k ∈ ks, WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 k)) n body = some (.u64 (V k))) →
      ks.foldlM (fun acc i =>
        match WrelaCore.Core.Canonical.evalExpr f o (envBind c vnm (.u64 i)) n body with
        | some (.u64 v) => if u64InRange (acc + v) then some (acc + v) else none
        | _ => none) acc = some (acc + (ks.map V).sum) by
    have hres := hF ((List.range (hi - lo)).map (fun k => lo + k)) 0 (by simpa using hbound)
      (fun k hk => by
        rw [List.mem_map] at hk
        rcases hk with ⟨j, hj, rfl⟩
        exact hBody j (List.mem_range.mp hj))
    exact (congrArg (Option.map CanonVal.u64) hres).trans (by simp)
  intro ks
  induction ks with
  | nil => intro acc _ _; simp
  | cons x rest ih =>
    intro acc hb hB
    have hx := hB x (List.Mem.head _)
    simp only [List.map_cons, List.sum_cons] at hb ⊢
    have hrg : u64InRange (acc + V x) = true := by unfold u64InRange; simp; omega
    simp only [List.foldlM_cons, hx, hrg, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    rw [ih (acc + V x) (by omega) (fun k hk => hB k (List.Mem.tail _ hk))]
    congr 1; omega

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private theorem readIROutWords_getD (st : IRState) (count k : Nat) (hk : k < count) :
    (readIROutWords st count).getD k 0#64 = st.outMem k := by
  have hlen : k < (readIROutWords st count).length := by simp [readIROutWords, hk]
  rw [list_getD_eq_getElem _ _ hlen]
  simp [readIROutWords]

@[simp] private theorem ir_slots_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).slots = st.slots := by cases b <;> rfl
@[simp] private theorem ir_inMem_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).inMem = st.inMem := by cases b <;> rfl
@[simp] private theorem ir_effects_writeBuf (st : IRState) (b : IRWriteBuf) (k : Nat) (v : U64) :
    (st.writeBuf b k v).effects = st.effects := by cases b <;> rfl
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
@[simp] private theorem evalIRStmt_select (m : IRMode) (dst c t f : Slot) (st : IRState) :
    evalIRStmt m (.select dst c t f) st =
      .cont (st.setSlot dst (if st.slots c != 0#64 then st.slots t else st.slots f)) := rfl
@[simp] private theorem evalIRStmt_add (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .add l r) st = .cont (st.setSlot dst (st.slots l + st.slots r)) := rfl
@[simp] private theorem evalIRStmt_sub (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .sub l r) st = .cont (st.setSlot dst (st.slots l - st.slots r)) := rfl
@[simp] private theorem evalIRStmt_bitAnd (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .bitAnd l r) st = .cont (st.setSlot dst (st.slots l &&& st.slots r)) := rfl
@[simp] private theorem evalIRStmt_shl (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .shl l r) st =
      .cont (st.setSlot dst (st.slots l <<< ((st.slots r).toNat % 64))) := rfl
@[simp] private theorem evalIRStmt_shr (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .shr l r) st =
      .cont (st.setSlot dst (BitVec.ushiftRight (st.slots l) ((st.slots r).toNat % 64))) := rfl
@[simp] private theorem evalIRStmt_eq (m : IRMode) (dst l r : Slot) (st : IRState) :
    evalIRStmt m (.assignBinOp dst .eq l r) st =
      .cont (st.setSlot dst (if st.slots l == st.slots r then 1#64 else 0#64)) := rfl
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
  simp only [evalWhileFuel, hc, ↓reduceIte]; rfl

/-! ============================================================================
    1. Canonical Family #1: `stable_filter`
    ============================================================================ -/

def stableFilterCanonBehavior : CanonBehavior :=
  .pure
    { name := "stable_filter"
      params := [{ name := "frame", ty := .seq .u64 1 33 }]
      retTy := .u64
      dom := .boolLit true
      accept := .boolLit true
      ensure := .binOp .and
        (.binOp .eq (.var "result")
          (.quant .countQ "i" (.u64Lit 1) (.call "len" [.var "frame"])
            (.binOp .ge (.index (.var "frame") (.var "i")) (.index (.var "frame") (.u64Lit 0)))))
        (.binOp .lt (.var "result") (.call "len" [.var "frame"]))
      tie := .unique }

private noncomputable def stableFilterCanonBody : IRStmt :=
  .seqList
    [ .loadWord 9 .inBuf 5
    , .assignBinOp 10 .uge 9 11
    , .ifThenElse 10
        (.seqList [ .storeWord .outBuf 6 9, .assignBinOp 6 .add 6 7 ])
        .nop
    , .assignBinOp 5 .add 5 7
    , .assignBinOp 8 .ult 5 0
    ]

/-- Canonical pure `Seq<U64>[1..33]` stable filter IR program (`frame[0] = threshold`,
    `frame[1..n-1] = items`). Writes kept items in exact relative order into `outBuf`
    and returns the exact kept count `k`. -/
noncomputable def stableFilterCanonIR : IRProg where
  name       := "stable_filter"
  mode       := .pure
  outWords   := FILTER_MAX_LEN
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 0#64
    , .assignConst 7 1#64
    , .loadWord 11 .inBuf 5
    , .assignConst 5 1#64
    , .assignBinOp 8 .ult 5 0
    , .whileLoop FILTER_MAX_LEN 8 stableFilterCanonBody
    , .returnOk 6
    ]

theorem stableFilterCanonIR_wf : stableFilterCanonIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

private theorem filterSpec_take_succ (threshold : U64) (xs : List U64) (i : Nat) (hi : i < xs.length) :
    filterSpec threshold (xs.take (i + 1)) =
      if !BitVec.ult (xs.getD i 0#64) threshold
      then filterSpec threshold (xs.take i) ++ [xs.getD i 0#64]
      else filterSpec threshold (xs.take i) := by
  have htake : xs.take (i + 1) = xs.take i ++ [xs[i]] := List.take_succ_eq_append_getElem hi
  rw [htake, list_getD_eq_getElem xs 0#64 hi]
  unfold filterSpec
  rw [List.filter_append]
  by_cases h : (!BitVec.ult xs[i] threshold) = true
  · simp [h]
  · simp [h]

private theorem stableFilterCanon_loop_spec (threshold : U64) (xs : List U64)
    (hlen : xs.length ≤ FILTER_MAX_LEN) :
    ∀ (fuel i : Nat) (st : IRState),
      xs.length - i ≤ fuel →
      i ≤ xs.length →
      st.slots 0 = BitVec.ofNat 64 (xs.length + 1) →
      st.slots 11 = threshold →
      st.slots 5 = BitVec.ofNat 64 (i + 1) →
      st.slots 6 = BitVec.ofNat 64 (filterSpec threshold (xs.take i)).length →
      st.slots 7 = 1#64 →
      st.slots 8 = (if i < xs.length then 1#64 else 0#64) →
      (∀ k, k < xs.length → st.inMem (k + 1) = xs.getD k 0#64) →
      (∀ k, k < (filterSpec threshold (xs.take i)).length →
        st.outMem k = (filterSpec threshold (xs.take i)).getD k 0#64) →
      (∀ k, (filterSpec threshold (xs.take i)).length ≤ k → st.outMem k = 0#64) →
      st.effects = [] →
      ∃ st',
        evalWhileFuel (evalIRStmt .pure stableFilterCanonBody) fuel 8 st = .cont st' ∧
        st'.slots 6 = BitVec.ofNat 64 (filterSpec threshold xs).length ∧
        (∀ k, k < (filterSpec threshold xs).length →
          st'.outMem k = (filterSpec threshold xs).getD k 0#64) ∧
        (∀ k, (filterSpec threshold xs).length ≤ k → st'.outMem k = 0#64) ∧
        st'.effects = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro i st hrem hle _ _ _ hs6 _ hs8 _ houtK houtZ heff
    have hi : i = xs.length := by omega
    subst hi
    have htake : xs.take xs.length = xs := List.take_length
    rw [htake] at hs6 houtK houtZ
    have hc : (st.slots 8 != 0#64) = false := by simp [hs8]
    exact ⟨st, evalWhile_false .pure 0 8 stableFilterCanonBody st hc, hs6, houtK, houtZ, heff⟩
  | succ fuel ih =>
    intro i st hrem hle hs0 hs11 hs5 hs6 hs7 hs8 hin houtK houtZ heff
    by_cases hlt : i < xs.length
    · have hc : (st.slots 8 != 0#64) = true := by simp [hs8, hlt]
      rw [evalWhile_true_succ .pure fuel 8 stableFilterCanonBody st hc]
      have h5Nat : (st.slots 5).toNat = i + 1 := by
        rw [hs5]; exact bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega)
      have h5Lt : (st.slots 5).toNat < MAX_ARRAY_LEN := by
        rw [h5Nat]; unfold FILTER_MAX_LEN at hlen; unfold MAX_ARRAY_LEN; omega
      have hLoad : evalIRStmt .pure (.loadWord 9 .inBuf 5) st =
          .cont (st.setSlot 9 (xs.getD i 0#64)) := by
        rw [evalIRStmt_loadWord_ok .pure 9 .inBuf 5 st h5Lt]
        simp only [IRState.readBuf, h5Nat, hin i hlt]
      let x := xs.getD i 0#64
      let keep := !BitVec.ult x threshold
      let pref := filterSpec threshold (xs.take i)
      have hprefLe : pref.length ≤ i := by
        unfold pref filterSpec
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)
      let st1 := (st.setSlot 9 x).setSlot 10 (if keep then 1#64 else 0#64)
      have hst1_10 : st1.slots 10 = (if keep then 1#64 else 0#64) := rfl
      have hst1_6 : st1.slots 6 = BitVec.ofNat 64 pref.length := by simp [st1, hs6, pref]
      have hst1_7 : st1.slots 7 = 1#64 := by simp [st1, hs7]
      have hst1_9 : st1.slots 9 = x := by simp [st1]
      have hst1_5 : st1.slots 5 = BitVec.ofNat 64 (i + 1) := by simp [st1, hs5]
      have hst1_0 : st1.slots 0 = BitVec.ofNat 64 (xs.length + 1) := by simp [st1, hs0]
      have hst1_11 : st1.slots 11 = threshold := by simp [st1, hs11]
      have hPre : evalIRStmt .pure stableFilterCanonBody st =
          match evalIRStmt .pure
            (.ifThenElse 10 (.seqList [.storeWord .outBuf 6 9, .assignBinOp 6 .add 6 7]) .nop) st1 with
          | .cont st2 => evalIRStmt .pure (.seq (.assignBinOp 5 .add 5 7) (.assignBinOp 8 .ult 5 0)) st2
          | .halted r => .halted r
          | .fault    => .fault := by
        simp only [stableFilterCanonBody, IRStmt.seqList, evalIRStmt_seq, hLoad, evalIRStmt_uge,
          IRState.setSlot_same, IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 9), hs11]
        rfl
      rw [hPre]
      have hNext5 : BitVec.ofNat 64 (i + 1) + 1#64 = BitVec.ofNat 64 (i + 1 + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega),
            bv64_toNat_ofNat_lt (by decide), bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega),
            Nat.mod_eq_of_lt (by unfold FILTER_MAX_LEN at hlen; omega)]
      have hUltNext : BitVec.ult (BitVec.ofNat 64 (i + 1 + 1)) (BitVec.ofNat 64 (xs.length + 1)) =
          decide (i + 1 < xs.length) := by
        unfold BitVec.ult
        rw [bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega),
            bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega)]
        simp only [decide_eq_decide]; omega
      by_cases hkeep : keep = true
      · have hIfT : (st1.slots 10 != 0#64) = true := by simp [hst1_10, hkeep]
        have h6Nat : (st1.slots 6).toNat = pref.length := by
          rw [hst1_6]; exact bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega)
        have h6Lt : (st1.slots 6).toNat < MAX_ARRAY_LEN := by
          rw [h6Nat]; unfold FILTER_MAX_LEN at hlen; unfold MAX_ARRAY_LEN; omega
        have hStore : evalIRStmt .pure (.storeWord .outBuf 6 9) st1 =
            .cont (st1.writeBuf .outBuf pref.length x) := by
          rw [evalIRStmt_storeWord_ok .pure .outBuf 6 9 st1 h6Lt, h6Nat, hst1_9]
        rw [evalIRStmt_ifThenElse_true .pure 10 _ _ st1 hIfT]
        simp only [IRStmt.seqList, evalIRStmt_seq, hStore, evalIRStmt_add, ir_slots_writeBuf,
          hst1_6, hst1_7]
        have hNext6 : BitVec.ofNat 64 pref.length + 1#64 = BitVec.ofNat 64 (pref.length + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega),
              bv64_toNat_ofNat_lt (by decide), bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega),
              Nat.mod_eq_of_lt (by unfold FILTER_MAX_LEN at hlen; omega)]
        let st2 := ((st1.writeBuf .outBuf pref.length x).setSlot 6 (BitVec.ofNat 64 (pref.length + 1)))
        let st3 := (st2.setSlot 5 (BitVec.ofNat 64 (i + 1 + 1))).setSlot 8 (if i + 1 < xs.length then 1#64 else 0#64)
        rw [hNext6]
        rw [show ((st1.writeBuf .outBuf pref.length x).setSlot 6 (BitVec.ofNat 64 (pref.length + 1))) = st2 from rfl]
        simp only [evalIRStmt_ult,
          show st2.slots 5 + st2.slots 7 = BitVec.ofNat 64 (i + 1 + 1) from by
            simp only [st2, IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
              IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 6),
              ir_slots_writeBuf, hst1_5, hst1_7, hNext5],
          IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 5),
          show st2.slots 0 = BitVec.ofNat 64 (xs.length + 1) from by
            simp only [st2, IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 6),
              ir_slots_writeBuf, hst1_0],
          hUltNext]
        rw [show (st2.setSlot 5 (BitVec.ofNat 64 (i + 1 + 1))).setSlot 8
            (if decide (i + 1 < xs.length) = true then 1#64 else 0#64) = st3 from by
            simp [st3, decide_eq_true_eq]]
        have hTakeSucc : filterSpec threshold (xs.take (i + 1)) = pref ++ [x] := by
          rw [filterSpec_take_succ threshold xs i hlt]
          have hultF : BitVec.ult (xs.getD i 0#64) threshold = false := by
            cases h : BitVec.ult x threshold
            · rfl
            · simp [keep, h] at hkeep
          rw [hultF]; rfl
        have hOutK' : ∀ k, k < (filterSpec threshold (xs.take (i + 1))).length →
            st3.outMem k = (filterSpec threshold (xs.take (i + 1))).getD k 0#64 := by
          intro k hk
          rw [hTakeSucc] at hk ⊢
          simp only [List.length_append, List.length_singleton] at hk
          have houtEq : st3.outMem k = (if k = pref.length then x else st.outMem k) := by
            simp [st3, st2, st1, IRState.writeBuf]
          rw [houtEq]
          by_cases hkeq : k = pref.length
          · subst hkeq
            simp only [↓reduceIte, List.getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          · have hklt : k < pref.length := by omega
            simp only [hkeq, ↓reduceIte, List.getD, List.getElem?_append_left hklt]
            exact houtK k hklt
        have hOutZ' : ∀ k, (filterSpec threshold (xs.take (i + 1))).length ≤ k → st3.outMem k = 0#64 := by
          intro k hk
          rw [hTakeSucc] at hk
          simp only [List.length_append, List.length_singleton] at hk
          have hne : k ≠ pref.length := by omega
          simp only [st3, st2, st1, ir_outMem_setSlot, IRState.writeBuf, hne, ↓reduceIte]
          exact houtZ k (show pref.length ≤ k by omega)
        exact ih (i + 1) st3 (by omega) (by omega)
          (by simp [st3, st2, hst1_0])
          (by simp [st3, st2, hst1_11])
          (by simp [st3])
          (by rw [hTakeSucc]; simp [st3, st2])
          (by simp [st3, st2, hst1_7])
          (by simp [st3])
          (fun k hk => by simp [st3, st2, st1, hin k hk])
          hOutK' hOutZ' (by simp [st3, st2, st1, heff])
      · have hIfF : (st1.slots 10 != 0#64) = false := by simp [hst1_10, hkeep]
        rw [evalIRStmt_ifThenElse_false .pure 10 _ _ st1 hIfF, evalIRStmt_nop]
        let st3 := (st1.setSlot 5 (BitVec.ofNat 64 (i + 1 + 1))).setSlot 8 (if i + 1 < xs.length then 1#64 else 0#64)
        simp only [evalIRStmt_seq, evalIRStmt_add, evalIRStmt_ult,
          IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 5),
          IRState.setSlot_same, hst1_5, hst1_7, hst1_0, hNext5, hUltNext]
        rw [show (st1.setSlot 5 (BitVec.ofNat 64 (i + 1 + 1))).setSlot 8
            (if decide (i + 1 < xs.length) = true then 1#64 else 0#64) = st3 from by
            simp [st3, decide_eq_true_eq]]
        have hTakeSucc : filterSpec threshold (xs.take (i + 1)) = pref := by
          rw [filterSpec_take_succ threshold xs i hlt]
          have hultT : BitVec.ult (xs.getD i 0#64) threshold = true := by
            cases h : BitVec.ult x threshold
            · exact absurd (by simp [keep, h]) hkeep
            · rfl
          rw [hultT]; rfl
        exact ih (i + 1) st3 (by omega) (by omega)
          (by simp [st3, hst1_0])
          (by simp [st3, hst1_11])
          (by simp [st3])
          (by rw [hTakeSucc]; simp [st3, hst1_6])
          (by simp [st3, hst1_7])
          (by simp [st3])
          (fun k hk => by simp [st3, st1, hin k hk])
          (fun k hk => by rw [hTakeSucc] at hk ⊢; simpa [st3, st1, pref] using houtK k hk)
          (fun k hk => by rw [hTakeSucc] at hk; simp [st3, st1, houtZ k hk])
          (by simp [st3, st1, heff])
    · have hi : i = xs.length := by omega
      subst hi
      have htake : xs.take xs.length = xs := List.take_length
      rw [htake] at hs6 houtK houtZ
      have hc : (st.slots 8 != 0#64) = false := by simp [hs8]
      exact ⟨st, evalWhile_false .pure (fuel + 1) 8 stableFilterCanonBody st hc, hs6, houtK, houtZ, heff⟩

/-- **Target-Independent Canonical Theorem #1 (`stableFilterCanonIR_correct`)**. -/
theorem stableFilterCanonIR_correct (threshold : U64) (xs : List U64)
    (hlen : xs.length ≤ FILTER_MAX_LEN) :
    ∃ res,
      evalIRProg stableFilterCanonIR (IRInput.ofPureArray (threshold :: xs)) = some res ∧
      res.status = 1#64 ∧
      res.reply = BitVec.ofNat 64 (filterSpec threshold xs).length ∧
      res.outWords.take (filterSpec threshold xs).length = filterSpec threshold xs ∧
      (filterSpec threshold xs).length ≤ xs.length ∧
      res.effects = [] := by
  have h0lt : (0#64 : U64).toNat < MAX_ARRAY_LEN := by decide
  have hult0 : BitVec.ult 1#64 (BitVec.ofNat 64 (xs.length + 1)) = decide (0 < xs.length) := by
    unfold BitVec.ult
    rw [show (1#64 : U64).toNat = 1 from rfl,
        bv64_toNat_ofNat_lt (by unfold FILTER_MAX_LEN at hlen; omega)]
    simp only [decide_eq_decide]; omega
  unfold evalIRProg
  have hinit0 : (initIRState (IRInput.ofPureArray (threshold :: xs))).slots 0 =
      BitVec.ofNat 64 (xs.length + 1) := by simp [initIRState, IRInput.ofPureArray]
  simp only [stableFilterCanonIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
  have hLoad0 : evalIRStmt .pure (.loadWord 11 .inBuf 5)
      ((((initIRState (IRInput.ofPureArray (threshold :: xs))).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 1#64) =
      .cont (((((initIRState (IRInput.ofPureArray (threshold :: xs))).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 1#64).setSlot 11 threshold) := by
    rw [evalIRStmt_loadWord_ok .pure 11 .inBuf 5 _ (by simp; exact h0lt)]
    simp [IRState.readBuf, initIRState, IRInput.ofPureArray, List.getD_cons_zero]
  rw [hLoad0]; dsimp only
  simp only [evalIRStmt_assignConst, evalIRStmt_ult, evalIRStmt_whileLoop,
    IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 11),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 6),
    hinit0, hult0, decide_eq_true_eq]
  let sInit : IRState :=
    (((((((initIRState (IRInput.ofPureArray (threshold :: xs))).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 1#64).setSlot
      11 threshold).setSlot 5 1#64).setSlot 8 (if 0 < xs.length then 1#64 else 0#64))
  obtain ⟨st', hwhile, hs6, houtK, _, heff⟩ :=
    stableFilterCanon_loop_spec threshold xs hlen FILTER_MAX_LEN 0 sInit
      (by omega) (Nat.zero_le _)
      (by simp [sInit, hinit0])
      (by simp [sInit])
      (by simp [sInit])
      (by simp [sInit, filterSpec])
      (by simp [sInit])
      (by simp [sInit])
      (fun k hk => by simp [sInit, initIRState, IRInput.ofPureArray, List.getD, List.getElem?_cons_succ])
      (fun _ hk => by simp [filterSpec] at hk)
      (fun _ _ => rfl) rfl
  rw [show ((((((initIRState (IRInput.ofPureArray (threshold :: xs))).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 1#64).setSlot
      11 threshold).setSlot 5 1#64).setSlot 8 (if 0 < xs.length then 1#64 else 0#64) = sInit from rfl, hwhile]
  dsimp only
  simp only [evalIRStmt_returnOk]
  have hflen : (filterSpec threshold xs).length ≤ xs.length := List.length_filter_le _ _
  refine ⟨_, rfl, rfl, hs6, ?_, hflen, heff⟩
  apply List.ext_getElem
  · simp [readIROutWords]; omega
  · intro k hk1 hk2
    simp only [List.getElem_take, readIROutWords, List.getElem_map, List.getElem_range]
    rw [houtK k hk2, list_getD_eq_getElem _ _ hk2]

private theorem countP_range_filterSpec (threshold : U64) (xs : List U64) :
    ((List.range xs.length).map (fun k => 1 + k)).countP
      (fun idx => decide ((xs.getD (idx - 1) 0#64).toNat ≥ threshold.toNat)) =
    (filterSpec threshold xs).length := by
  have haux : ∀ (ys : List U64) (offset : Nat),
      ((List.range ys.length).map (fun k => offset + k)).countP
        (fun idx => decide ((ys.getD (idx - offset) 0#64).toNat ≥ threshold.toNat)) =
      (filterSpec threshold ys).length := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y rest ih =>
      intro offset
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.countP_cons,
        List.map_map, Nat.add_zero, Nat.sub_self, List.getD_cons_zero]
      have hfn : ((fun k => offset + k) ∘ Nat.succ) = (fun k => (offset + 1) + k) := by
        funext k; simp; omega
      rw [hfn]
      have hsub : ∀ k ∈ (List.range rest.length).map (fun j => (offset + 1) + j),
          (y :: rest).getD (k - offset) 0#64 = rest.getD (k - (offset + 1)) 0#64 := by
        intro k hk
        rw [List.mem_map] at hk; rcases hk with ⟨j, _, rfl⟩
        have heq : (offset + 1) + j - offset = j + 1 := by omega
        have heq2 : (offset + 1) + j - (offset + 1) = j := by omega
        rw [heq, heq2, List.getD_cons_succ]
      have hcpEq : ((List.range rest.length).map (fun k => (offset + 1) + k)).countP
          (fun idx => decide (((y :: rest).getD (idx - offset) 0#64).toNat ≥ threshold.toNat)) =
        ((List.range rest.length).map (fun k => (offset + 1) + k)).countP
          (fun idx => decide ((rest.getD (idx - (offset + 1)) 0#64).toNat ≥ threshold.toNat)) := by
        have hgen : ∀ ls : List Nat,
            (∀ k ∈ ls, (y :: rest).getD (k - offset) 0#64 = rest.getD (k - (offset + 1)) 0#64) →
            ls.countP (fun idx => decide (((y :: rest).getD (idx - offset) 0#64).toNat ≥ threshold.toNat)) =
            ls.countP (fun idx => decide ((rest.getD (idx - (offset + 1)) 0#64).toNat ≥ threshold.toNat)) := by
          intro ls
          induction ls with
          | nil => intro _; rfl
          | cons a tl iht =>
            intro ha
            simp only [List.countP_cons, ha a (List.Mem.head _),
              iht (fun k hk => ha k (List.Mem.tail _ hk))]
        exact hgen _ hsub
      rw [hcpEq, ih (offset + 1)]
      unfold filterSpec
      simp only [List.filter_cons, BitVec.ult]
      by_cases hge : y.toNat ≥ threshold.toNat
      · have hnotlt : ¬ (y.toNat < threshold.toNat) := by omega
        simp [hge, hnotlt]
      · have hlt : y.toNat < threshold.toNat := by omega
        simp [hge, hlt]
  simpa using haux xs 1

theorem eval_stable_filter_canon_ensure (threshold : U64) (xs : List U64)
    (hlen : xs.length ≤ 32) :
    let frame := threshold :: xs
    let k := (filterSpec threshold xs).length
    let env := envBind [("frame", .seq (frame.map wordToCanonVal))] "result" (.u64 k)
    evalProp [] env []
      (match stableFilterCanonBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  intro frame k env
  let vals := frame.map wordToCanonVal
  have hValsLen : vals.length = xs.length + 1 := by simp [vals, frame]
  have hFLen : (filterSpec threshold xs).length ≤ xs.length := List.length_filter_le _ _
  have hLenE : ∀ f, WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.call "len" [.var "frame"]) = some (.u64 (xs.length + 1)) := by
    intro f; rw [eval_len_var f [] env [] "frame" vals rfl, hValsLen]
  have hCnt : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.quant .countQ "i" (.u64Lit 1) (.call "len" [.var "frame"])
        (.binOp .ge (.index (.var "frame") (.var "i")) (.index (.var "frame") (.u64Lit 0)))) =
      some (.u64 k) := by
    rw [eval_quant_count_eq 253 [] env [] "i" _ _ _ 1 (xs.length + 1)
      (fun idx => decide ((xs.getD (idx - 1) 0#64).toNat ≥ threshold.toNat))
      rfl (hLenE 251) (by omega) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro j hj
        have hjLt : j < xs.length := by omega
        let envI := envBind env "i" (.u64 (1 + j))
        have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] envI [] (.index (.var "frame") (.var "i")) =
            some (.u64 (xs.getD j 0#64).toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "frame") (.var "i") vals (1 + j) rfl rfl]
          have hget : vals[1 + j]? = some (.u64 (xs.getD j 0#64).toNat) := by
            simp only [vals, frame, Nat.add_comm 1 j, List.getElem?_map, List.getElem?_cons_succ,
              List.getElem?_eq_getElem hjLt, Option.map_some, wordToCanonVal,
              list_getD_eq_getElem xs 0#64 hjLt]
          exact hget
        have hIdx0 : WrelaCore.Core.Canonical.evalExpr 252 [] envI [] (.index (.var "frame") (.u64Lit 0)) =
            some (.u64 threshold.toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "frame") (.u64Lit 0) vals 0 rfl rfl]
          rfl
        rw [eval_binOp_step 252 [] envI [] .ge _ _ _ _ hIdx1 hIdx0]
        simp [evalBinOp])]
    have hsub : xs.length + 1 - 1 = xs.length := by omega
    rw [hsub, countP_range_filterSpec]
  have hEq : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .eq (.var "result")
        (.quant .countQ "i" (.u64Lit 1) (.call "len" [.var "frame"])
          (.binOp .ge (.index (.var "frame") (.var "i")) (.index (.var "frame") (.u64Lit 0))))) =
      some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .eq (.var "result") _ (.u64 k) (.u64 k) rfl hCnt]
    simp [evalBinOp, evalValEq]
  have hLt : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .lt (.var "result") (.call "len" [.var "frame"])) = some (.bool true) := by
    rw [eval_binOp_step 254 [] env [] .lt (.var "result") _ (.u64 k) (.u64 (xs.length + 1)) rfl (hLenE 252)]
    simp [evalBinOp, k]; omega
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  dsimp only [stableFilterCanonBehavior]
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hEq hLt]; rfl

theorem stableFilterCanon_nonVacuous : NonVacuous stableFilterCanonBehavior := by
  refine ⟨⟨[], rfl⟩,
    ⟨[], ("stable_filter", [.seq [.u64 10, .u64 5, .u64 15]]), [], .u64 1, [],
      ⟨[], rfl, ReachableFrom.refl []⟩,
      ⟨rfl, [("frame", .seq [.u64 10, .u64 5, .u64 15])], rfl, rfl⟩,
      ⟨rfl, [("frame", .seq [.u64 10, .u64 5, .u64 15])], rfl, rfl⟩,
      ⟨rfl, rfl, rfl, [("frame", .seq [.u64 10, .u64 5, .u64 15])], rfl, rfl,
        eval_stable_filter_canon_ensure 10#64 [5#64, 15#64] (by decide)⟩⟩,
    ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ============================================================================
    2. Canonical Family #2: `canonical_utf8` (reuses `canonicalUtf8IR` directly!)
    ============================================================================ -/

def utf8LocalCanonExpr : CanonExpr :=
  .quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "data"])
    (.letE "b" (.index (.var "data") (.var "i"))
      (.ifE (.binOp .le (.var "b") (.u64Lit 127)) (.boolLit true)
        (.ifE (.binOp .le (.var "b") (.u64Lit 191))
          (.ifE (.binOp .ge (.var "i") (.u64Lit 1))
            (.letE "p1" (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit 1)))
              (.ifE (.binOp .and (.binOp .ge (.var "p1") (.u64Lit 194)) (.binOp .le (.var "p1") (.u64Lit 244)))
                (.boolLit true)
                (.ifE (.binOp .and (.binOp .and (.binOp .ge (.var "p1") (.u64Lit 128)) (.binOp .le (.var "p1") (.u64Lit 191)))
                          (.binOp .ge (.var "i") (.u64Lit 2)))
                  (.letE "p2" (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit 2)))
                    (.ifE (.binOp .and (.binOp .ge (.var "p2") (.u64Lit 224)) (.binOp .le (.var "p2") (.u64Lit 244)))
                      (.boolLit true)
                      (.ifE (.binOp .and (.binOp .and (.binOp .ge (.var "p2") (.u64Lit 128)) (.binOp .le (.var "p2") (.u64Lit 191)))
                                (.binOp .ge (.var "i") (.u64Lit 3)))
                        (.letE "p3" (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit 3)))
                          (.binOp .and (.binOp .ge (.var "p3") (.u64Lit 240)) (.binOp .le (.var "p3") (.u64Lit 244))))
                        (.boolLit false))))
                  (.boolLit false))))
            (.boolLit false))
          (.ifE (.binOp .le (.var "b") (.u64Lit 193)) (.boolLit false)
            (.ifE (.binOp .le (.var "b") (.u64Lit 223))
              (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1)) (.call "len" [.var "data"]))
                (.letE "b1" (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 1)))
                  (.binOp .and (.binOp .and (.binOp .ge (.var "b1") (.u64Lit 128)) (.binOp .le (.var "b1") (.u64Lit 191)))
                    (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit 2)) (.call "len" [.var "data"]))
                      (.binOp .or (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 2))) (.u64Lit 128))
                        (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 2))) (.u64Lit 191)))
                      (.boolLit true))))
                (.boolLit false))
              (.ifE (.binOp .le (.var "b") (.u64Lit 239))
                (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit 2)) (.call "len" [.var "data"]))
                  (.letE "b1" (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 1)))
                    (.letE "b2" (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 2)))
                      (.binOp .and (.binOp .and (.binOp .ge (.var "b1") (.u64Lit 128)) (.binOp .le (.var "b1") (.u64Lit 191)))
                        (.binOp .and (.binOp .and (.binOp .ge (.var "b2") (.u64Lit 128)) (.binOp .le (.var "b2") (.u64Lit 191)))
                          (.binOp .and (.ifE (.binOp .eq (.var "b") (.u64Lit 224)) (.binOp .ge (.var "b1") (.u64Lit 160)) (.boolLit true))
                            (.binOp .and (.ifE (.binOp .eq (.var "b") (.u64Lit 237)) (.binOp .le (.var "b1") (.u64Lit 159)) (.boolLit true))
                              (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit 3)) (.call "len" [.var "data"]))
                                (.binOp .or (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 3))) (.u64Lit 128))
                                  (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 3))) (.u64Lit 191)))
                                (.boolLit true))))))))
                  (.boolLit false))
                (.ifE (.binOp .le (.var "b") (.u64Lit 244))
                  (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit 3)) (.call "len" [.var "data"]))
                    (.letE "b1" (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 1)))
                      (.letE "b2" (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 2)))
                        (.letE "b3" (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 3)))
                          (.binOp .and (.binOp .and (.binOp .ge (.var "b1") (.u64Lit 128)) (.binOp .le (.var "b1") (.u64Lit 191)))
                            (.binOp .and (.binOp .and (.binOp .ge (.var "b2") (.u64Lit 128)) (.binOp .le (.var "b2") (.u64Lit 191)))
                              (.binOp .and (.binOp .and (.binOp .ge (.var "b3") (.u64Lit 128)) (.binOp .le (.var "b3") (.u64Lit 191)))
                                (.binOp .and (.ifE (.binOp .eq (.var "b") (.u64Lit 240)) (.binOp .ge (.var "b1") (.u64Lit 144)) (.boolLit true))
                                  (.binOp .and (.ifE (.binOp .eq (.var "b") (.u64Lit 244)) (.binOp .le (.var "b1") (.u64Lit 143)) (.boolLit true))
                                    (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit 4)) (.call "len" [.var "data"]))
                                      (.binOp .or (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 4))) (.u64Lit 128))
                                        (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit 4))) (.u64Lit 191)))
                                      (.boolLit true))))))))))
                    (.boolLit false))
                  (.boolLit false))))))))

def canonicalUtf8CanonBehavior : CanonBehavior :=
  .pure
    { name := "canonical_utf8"
      params := [{ name := "data", ty := .seq .u8 0 64 }]
      retTy := .u64
      dom := .quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "data"])
        (.binOp .le (.index (.var "data") (.var "i")) (.u64Lit 255))
      accept := .boolLit true
      ensure := .binOp .eq (.var "result") (.ifE utf8LocalCanonExpr (.u64Lit 1) (.u64Lit 0))
      tie := .unique }

private def getByteNat (xs : List U64) (i : Nat) : Nat :=
  match xs[i]? with | some w => w.toNat | none => 0

private def utf8LocalValid (xs : List U64) (i : Nat) : Bool :=
  let b := getByteNat xs i
  if b ≤ 127 then true
  else if b ≤ 191 then
    if i ≥ 1 then
      let p1 := getByteNat xs (i - 1)
      if 194 ≤ p1 ∧ p1 ≤ 244 then true
      else if (128 ≤ p1 ∧ p1 ≤ 191) ∧ i ≥ 2 then
        let p2 := getByteNat xs (i - 2)
        if 224 ≤ p2 ∧ p2 ≤ 244 then true
        else if (128 ≤ p2 ∧ p2 ≤ 191) ∧ i ≥ 3 then
          let p3 := getByteNat xs (i - 3)
          decide (240 ≤ p3 ∧ p3 ≤ 244)
        else false
      else false
    else false
  else if b ≤ 193 then false
  else if b ≤ 223 then
    if i + 1 < xs.length then
      let b1 := getByteNat xs (i + 1)
      decide (128 ≤ b1 ∧ b1 ≤ 191) &&
        (if i + 2 < xs.length then decide (getByteNat xs (i + 2) < 128 ∨ getByteNat xs (i + 2) > 191) else true)
    else false
  else if b ≤ 239 then
    if i + 2 < xs.length then
      let b1 := getByteNat xs (i + 1)
      let b2 := getByteNat xs (i + 2)
      decide (128 ≤ b1 ∧ b1 ≤ 191) && decide (128 ≤ b2 ∧ b2 ≤ 191) &&
        (if b = 224 then decide (b1 ≥ 160) else true) &&
        (if b = 237 then decide (b1 ≤ 159) else true) &&
        (if i + 3 < xs.length then decide (getByteNat xs (i + 3) < 128 ∨ getByteNat xs (i + 3) > 191) else true)
    else false
  else if b ≤ 244 then
    if i + 3 < xs.length then
      let b1 := getByteNat xs (i + 1)
      let b2 := getByteNat xs (i + 2)
      let b3 := getByteNat xs (i + 3)
      decide (128 ≤ b1 ∧ b1 ≤ 191) && decide (128 ≤ b2 ∧ b2 ≤ 191) && decide (128 ≤ b3 ∧ b3 ≤ 191) &&
        (if b = 240 then decide (b1 ≥ 144) else true) &&
        (if b = 244 then decide (b1 ≤ 143) else true) &&
        (if i + 4 < xs.length then decide (getByteNat xs (i + 4) < 128 ∨ getByteNat xs (i + 4) > 191) else true)
    else false
  else false

private noncomputable def utf8ScanAux (xs : List U64) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if i ≥ xs.length then true
    else
      let b0 := getByteNat xs i
      if b0 ≤ 127 then utf8ScanAux xs rem (i + 1)
      else if b0 ≤ 193 then false
      else if b0 ≤ 223 then
        if i + 1 < xs.length ∧ 128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191 then
          utf8ScanAux xs (rem - 1) (i + 2)
        else false
      else if b0 ≤ 239 then
        if i + 2 < xs.length ∧
           128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191 ∧
           128 ≤ getByteNat xs (i + 2) ∧ getByteNat xs (i + 2) ≤ 191 ∧
           (b0 = 224 → getByteNat xs (i + 1) ≥ 160) ∧
           (b0 = 237 → getByteNat xs (i + 1) ≤ 159) then
          utf8ScanAux xs (rem - 2) (i + 3)
        else false
      else if b0 ≤ 244 then
        if i + 3 < xs.length ∧
           128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191 ∧
           128 ≤ getByteNat xs (i + 2) ∧ getByteNat xs (i + 2) ≤ 191 ∧
           128 ≤ getByteNat xs (i + 3) ∧ getByteNat xs (i + 3) ≤ 191 ∧
           (b0 = 240 → getByteNat xs (i + 1) ≥ 144) ∧
           (b0 = 244 → getByteNat xs (i + 1) ≤ 143) then
          utf8ScanAux xs (rem - 3) (i + 4)
        else false
      else false

private theorem utf8ScanAux_eq_validUtf8_drop (xs : List U64) :
    ∀ rem i, i + rem = xs.length → utf8ScanAux xs rem i = validUtf8 (xs.drop i) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hsum
    cases rem with
    | zero =>
      have hi : i = xs.length := by omega
      subst hi; simp [utf8ScanAux, validUtf8]
    | succ rem' =>
      have hi : i < xs.length := by omega
      have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hgb : getByteNat xs i = xs[i].toNat := by simp [getByteNat, List.getElem?_eq_getElem hi]
      unfold utf8ScanAux
      rw [hdrop]
      unfold validUtf8
      have hng : ¬ (i ≥ xs.length) := by omega
      simp only [hng, ↓reduceIte, hgb]
      by_cases h1 : xs[i].toNat ≤ 127
      · have hlt : BitVec.ult xs[i] 0x80#64 = true := by
          unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega
        simp only [h1, hlt, ↓reduceIte]
        exact ih rem' (by omega) (i + 1) (by omega)
      · have hnotlt : BitVec.ult xs[i] 0x80#64 = false := by
          unfold BitVec.ult; simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
        simp only [h1, hnotlt, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : xs[i].toNat ≤ 193
        · have h2a : (!BitVec.ult xs[i] 0xC2#64 && !BitVec.ult 0xDF#64 xs[i]) = false := by
            unfold BitVec.ult; simp only [BitVec.toNat_ofNat]; by_cases h : xs[i].toNat < 194 <;> simp <;> omega
          have h3a : (!BitVec.ult xs[i] 0xE0#64 && !BitVec.ult 0xEF#64 xs[i]) = false := by
            unfold BitVec.ult; simp only [BitVec.toNat_ofNat]; simp; omega
          have h4a : (!BitVec.ult xs[i] 0xF0#64 && !BitVec.ult 0xF4#64 xs[i]) = false := by
            unfold BitVec.ult; simp only [BitVec.toNat_ofNat]; simp; omega
          simp [h2, h2a, h3a, h4a]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : xs[i].toNat ≤ 223
          · have h2a : (!BitVec.ult xs[i] 0xC2#64 && !BitVec.ult 0xDF#64 xs[i]) = true := by
              unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not]; omega
            simp only [h3, h2a, ↓reduceIte]
            by_cases hi1 : i + 1 < xs.length
            · have hdrop1 : xs.drop (i + 1) = xs[i + 1] :: xs.drop (i + 2) := List.drop_eq_getElem_cons hi1
              have hgb1 : getByteNat xs (i + 1) = xs[i + 1].toNat := by
                simp [getByteNat, List.getElem?_eq_getElem hi1]
              rw [hdrop1, hgb1]; dsimp only
              have hcont : isUtf8Cont xs[i + 1] = decide (128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191) := by
                unfold isUtf8Cont BitVec.ult; simp only [BitVec.toNat_ofNat]
                by_cases h : 128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191
                · have ha : ¬ (xs[i + 1].toNat < 128) := by omega
                  have hb : ¬ (191 < xs[i + 1].toNat) := by omega
                  simp [h, ha, hb]
                · by_cases ha : xs[i + 1].toNat < 128
                  · simp [h, ha]
                  · have hb : 191 < xs[i + 1].toNat := by omega
                    simp [h, ha, hb]
              rw [hcont]
              by_cases hc1 : 128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191
              · simp only [hi1, hc1, and_self, ↓reduceIte, decide_true, Bool.true_and]
                exact ih (rem' - 1) (by omega) (i + 2) (by omega)
              · simp [hi1, hc1]
            · have hdrop1 : xs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
              simp [hi1, hdrop1]
          · have h2a : (!BitVec.ult xs[i] 0xC2#64 && !BitVec.ult 0xDF#64 xs[i]) = false := by
              unfold BitVec.ult; simp only [BitVec.toNat_ofNat]; simp; omega
            simp only [h3, h2a, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : xs[i].toNat ≤ 239
            · have h3a : (!BitVec.ult xs[i] 0xE0#64 && !BitVec.ult 0xEF#64 xs[i]) = true := by
                have hE0 : (0xE0#64 : U64).toNat = 224 := rfl
                have hEF : (0xEF#64 : U64).toNat = 239 := rfl
                unfold BitVec.ult; rw [hE0, hEF]
                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
              simp only [h4, h3a, ↓reduceIte]
              by_cases hi2 : i + 2 < xs.length
              · have hdrop1 : xs.drop (i + 1) = xs[i + 1] :: xs[i + 2] :: xs.drop (i + 3) := by
                  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi2]
                have h1lt : i + 1 < xs.length := by omega
                have hgb1 : getByteNat xs (i + 1) = xs[i + 1].toNat := by
                  simp [getByteNat, List.getElem?_eq_getElem h1lt]
                have hgb2 : getByteNat xs (i + 2) = xs[i + 2].toNat := by
                  simp [getByteNat, List.getElem?_eq_getElem hi2]
                rw [hdrop1, hgb1, hgb2]; dsimp only
                have hbe224 : (xs[i] == 0xE0#64) = decide (xs[i].toNat = 224) := by
                  by_cases h : xs[i].toNat = 224
                  · have heq : xs[i] = 0xE0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
                    simp [h, heq]
                  · have hne : xs[i] ≠ 0xE0#64 := fun he => h (by rw [he]; rfl)
                    simp [h, beq_false_of_ne hne]
                have hbe237 : (xs[i] == 0xED#64) = decide (xs[i].toNat = 237) := by
                  by_cases h : xs[i].toNat = 237
                  · have heq : xs[i] = 0xED#64 := BitVec.eq_of_toNat_eq (by simpa using h)
                    simp [h, heq]
                  · have hne : xs[i] ≠ 0xED#64 := fun he => h (by rw [he]; rfl)
                    simp [h, beq_false_of_ne hne]
                have hcondEq :
                    ((!BitVec.ult xs[i + 1] (if xs[i] == 0xE0#64 then 0xA0#64 else 0x80#64)) &&
                     (!BitVec.ult (if xs[i] == 0xED#64 then 0x9F#64 else 0xBF#64) xs[i + 1]) &&
                     isUtf8Cont xs[i + 2]) =
                    decide (128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191 ∧
                            128 ≤ xs[i + 2].toNat ∧ xs[i + 2].toNat ≤ 191 ∧
                            (xs[i].toNat = 224 → xs[i + 1].toNat ≥ 160) ∧
                            (xs[i].toNat = 237 → xs[i + 1].toNat ≤ 159)) := by
                  rw [hbe224, hbe237]
                  unfold isUtf8Cont BitVec.ult
                  have hA0 : (0xA0#64 : U64).toNat = 160 := rfl
                  have h80 : (0x80#64 : U64).toNat = 128 := rfl
                  have h9F : (0x9F#64 : U64).toNat = 159 := rfl
                  have hBF : (0xBF#64 : U64).toNat = 191 := rfl
                  by_cases h224 : xs[i].toNat = 224 <;> by_cases h237 : xs[i].toNat = 237
                  · omega
                  · simp only [h224, h237, decide_true, decide_false, ↓reduceIte, hA0, h80, h9F, hBF]
                    apply Bool.eq_iff_iff.mpr; simp; omega
                  · simp only [h224, h237, decide_true, decide_false, ↓reduceIte, hA0, h80, h9F, hBF]
                    apply Bool.eq_iff_iff.mpr; simp; omega
                  · simp only [h224, h237, decide_false, ↓reduceIte, hA0, h80, h9F, hBF]
                    apply Bool.eq_iff_iff.mpr; simp; omega
                rw [hcondEq]
                by_cases hok : 128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191 ∧
                    128 ≤ xs[i + 2].toNat ∧ xs[i + 2].toNat ≤ 191 ∧
                    (xs[i].toNat = 224 → xs[i + 1].toNat ≥ 160) ∧
                    (xs[i].toNat = 237 → xs[i + 1].toNat ≤ 159)
                · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi2, hok⟩), decide_eq_true hok, Bool.true_and]
                  exact ih (rem' - 2) (by omega) (i + 3) (by omega)
                · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hok h.2)), decide_eq_false hok, Bool.false_and]
              · have hshort : (xs.drop (i + 1)).length < 2 := by simp; omega
                cases hdt : xs.drop (i + 1) with
                | nil => simp [hi2]
                | cons a tl =>
                  cases tl with
                  | nil => simp [hi2]
                  | cons b tl2 => rw [hdt] at hshort; simp at hshort; omega
            · have h3a : (!BitVec.ult xs[i] 0xE0#64 && !BitVec.ult 0xEF#64 xs[i]) = false := by
                have hE0 : (0xE0#64 : U64).toNat = 224 := rfl
                have hEF : (0xEF#64 : U64).toNat = 239 := rfl
                unfold BitVec.ult; rw [hE0, hEF]; simp; omega
              simp only [h4, h3a, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : xs[i].toNat ≤ 244
              · have h4a : (!BitVec.ult xs[i] 0xF0#64 && !BitVec.ult 0xF4#64 xs[i]) = true := by
                  have hF0 : (0xF0#64 : U64).toNat = 240 := rfl
                  have hF4 : (0xF4#64 : U64).toNat = 244 := rfl
                  unfold BitVec.ult; rw [hF0, hF4]
                  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; omega
                simp only [h5, h4a, ↓reduceIte]
                by_cases hi3 : i + 3 < xs.length
                · have hdrop1 : xs.drop (i + 1) = xs[i + 1] :: xs[i + 2] :: xs[i + 3] :: xs.drop (i + 4) := by
                    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
                        List.drop_eq_getElem_cons hi3]
                  have h1lt : i + 1 < xs.length := by omega
                  have h2lt : i + 2 < xs.length := by omega
                  have hgb1 : getByteNat xs (i + 1) = xs[i + 1].toNat := by
                    simp [getByteNat, List.getElem?_eq_getElem h1lt]
                  have hgb2 : getByteNat xs (i + 2) = xs[i + 2].toNat := by
                    simp [getByteNat, List.getElem?_eq_getElem h2lt]
                  have hgb3 : getByteNat xs (i + 3) = xs[i + 3].toNat := by
                    simp [getByteNat, List.getElem?_eq_getElem hi3]
                  rw [hdrop1, hgb1, hgb2, hgb3]; dsimp only
                  have hbe240 : (xs[i] == 0xF0#64) = decide (xs[i].toNat = 240) := by
                    by_cases h : xs[i].toNat = 240
                    · have heq : xs[i] = 0xF0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
                      simp [h, heq]
                    · have hne : xs[i] ≠ 0xF0#64 := fun he => h (by rw [he]; rfl)
                      simp [h, beq_false_of_ne hne]
                  have hbe244 : (xs[i] == 0xF4#64) = decide (xs[i].toNat = 244) := by
                    by_cases h : xs[i].toNat = 244
                    · have heq : xs[i] = 0xF4#64 := BitVec.eq_of_toNat_eq (by simpa using h)
                      simp [h, heq]
                    · have hne : xs[i] ≠ 0xF4#64 := fun he => h (by rw [he]; rfl)
                      simp [h, beq_false_of_ne hne]
                  have hcondEq :
                      ((!BitVec.ult xs[i + 1] (if xs[i] == 0xF0#64 then 0x90#64 else 0x80#64)) &&
                       (!BitVec.ult (if xs[i] == 0xF4#64 then 0x8F#64 else 0xBF#64) xs[i + 1]) &&
                       isUtf8Cont xs[i + 2] && isUtf8Cont xs[i + 3]) =
                      decide (128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191 ∧
                              128 ≤ xs[i + 2].toNat ∧ xs[i + 2].toNat ≤ 191 ∧
                              128 ≤ xs[i + 3].toNat ∧ xs[i + 3].toNat ≤ 191 ∧
                              (xs[i].toNat = 240 → xs[i + 1].toNat ≥ 144) ∧
                              (xs[i].toNat = 244 → xs[i + 1].toNat ≤ 143)) := by
                    rw [hbe240, hbe244]
                    unfold isUtf8Cont BitVec.ult
                    have h90 : (0x90#64 : U64).toNat = 144 := rfl
                    have h80 : (0x80#64 : U64).toNat = 128 := rfl
                    have h8F : (0x8F#64 : U64).toNat = 143 := rfl
                    have hBF : (0xBF#64 : U64).toNat = 191 := rfl
                    by_cases h240 : xs[i].toNat = 240 <;> by_cases h244 : xs[i].toNat = 244
                    · omega
                    · simp only [h240, h244, decide_true, decide_false, ↓reduceIte, h90, h80, h8F, hBF]
                      apply Bool.eq_iff_iff.mpr; simp; omega
                    · simp only [h240, h244, decide_true, decide_false, ↓reduceIte, h90, h80, h8F, hBF]
                      apply Bool.eq_iff_iff.mpr; simp; omega
                    · simp only [h240, h244, decide_false, ↓reduceIte, h90, h80, h8F, hBF]
                      apply Bool.eq_iff_iff.mpr; simp; omega
                  rw [hcondEq]
                  by_cases hok : 128 ≤ xs[i + 1].toNat ∧ xs[i + 1].toNat ≤ 191 ∧
                      128 ≤ xs[i + 2].toNat ∧ xs[i + 2].toNat ≤ 191 ∧
                      128 ≤ xs[i + 3].toNat ∧ xs[i + 3].toNat ≤ 191 ∧
                      (xs[i].toNat = 240 → xs[i + 1].toNat ≥ 144) ∧
                      (xs[i].toNat = 244 → xs[i + 1].toNat ≤ 143)
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi3, hok⟩), decide_eq_true hok, Bool.true_and]
                    exact ih (rem' - 3) (by omega) (i + 4) (by omega)
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hok h.2)), decide_eq_false hok, Bool.false_and]
                · have hshort : (xs.drop (i + 1)).length < 3 := by simp; omega
                  cases hdt : xs.drop (i + 1) with
                  | nil => simp [hi3]
                  | cons a tl =>
                    cases tl with
                    | nil => simp [hi3]
                    | cons b tl2 =>
                      cases tl2 with
                      | nil => simp [hi3]
                      | cons c tl3 => rw [hdt] at hshort; simp at hshort; omega
              · have h4a : (!BitVec.ult xs[i] 0xF0#64 && !BitVec.ult 0xF4#64 xs[i]) = false := by
                  have hF0 : (0xF0#64 : U64).toNat = 240 := rfl
                  have hF4 : (0xF4#64 : U64).toNat = 244 := rfl
                  unfold BitVec.ult; rw [hF0, hF4]; simp; omega
                simp [h5, h4a]

private theorem utf8ScanAux_first_not_cont (xs : List U64) (rem i : Nat)
    (hsum : i + rem = xs.length) (hi : i < xs.length) (h : utf8ScanAux xs rem i = true) :
    getByteNat xs i < 128 ∨ getByteNat xs i > 191 := by
  cases rem with
  | zero => omega
  | succ rem' =>
    unfold utf8ScanAux at h
    have hng : ¬ (i ≥ xs.length) := by omega
    simp only [hng, ↓reduceIte] at h
    by_cases h1 : getByteNat xs i ≤ 127
    · left; omega
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : getByteNat xs i ≤ 193
      · simp [h2] at h
      · right; omega

private theorem utf8ScanAux_sound (xs : List U64) :
    ∀ rem i, i + rem = xs.length → utf8ScanAux xs rem i = true →
      ∀ j, i ≤ j → j < xs.length → utf8LocalValid xs j = true := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hsum hscan
    cases rem with
    | zero => intro j hj1 hj2; omega
    | succ rem' =>
      have hi : i < xs.length := by omega
      unfold utf8ScanAux at hscan
      have hng : ¬ (i ≥ xs.length) := by omega
      simp only [hng, ↓reduceIte] at hscan
      by_cases h1 : getByteNat xs i ≤ 127
      · simp only [h1, ↓reduceIte] at hscan
        have hloc := ih rem' (by omega) (i + 1) (by omega) hscan
        intro j hj1 hj2
        by_cases hjeq : j = i
        · subst hjeq; unfold utf8LocalValid; simp [h1]
        · exact hloc j (by omega) hj2
      · simp only [h1, ↓reduceIte] at hscan
        by_cases h2 : getByteNat xs i ≤ 193
        · simp [h2] at hscan
        · simp only [h2, ↓reduceIte] at hscan
          by_cases h3 : getByteNat xs i ≤ 223
          · simp only [h3, ↓reduceIte] at hscan
            split at hscan
            · rename_i hcond
              rcases hcond with ⟨hlt1, h1lo, h1hi⟩
              have hloc := ih (rem' - 1) (by omega) (i + 2) (by omega) hscan
              intro j hj1 hj2
              by_cases h0 : j = i
              · subst h0; unfold utf8LocalValid
                have hn2 : ¬ (getByteNat xs j ≤ 191) := by omega
                simp only [h1, hn2, h2, h3, hlt1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨⟨h1lo, h1hi⟩, ?_⟩
                split
                · rename_i hlt2
                  exact decide_eq_true (utf8ScanAux_first_not_cont xs (rem' - 1) (j + 2) (by omega) hlt2 hscan)
                · rfl
              · by_cases h01 : j = i + 1
                · subst h01; unfold utf8LocalValid
                  have hn1 : ¬ (getByteNat xs (i + 1) ≤ 127) := by omega
                  have hsub1 : i + 1 - 1 = i := by omega
                  simp only [hn1, h1hi, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte]
                  have hp1 : 194 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244 := by omega
                  simp [hp1]
                · exact hloc j (by omega) hj2
            · cases hscan
          · simp only [h3, ↓reduceIte] at hscan
            by_cases h4 : getByteNat xs i ≤ 239
            · simp only [h4, ↓reduceIte] at hscan
              split at hscan
              · rename_i hcond
                rcases hcond with ⟨hlt2, h1lo, h1hi, h2lo, h2hi, hov, hsur⟩
                have hloc := ih (rem' - 2) (by omega) (i + 3) (by omega) hscan
                intro j hj1 hj2
                by_cases h0 : j = i
                · subst h0; unfold utf8LocalValid
                  have hn2 : ¬ (getByteNat xs j ≤ 191) := by omega
                  simp only [h1, hn2, h2, h3, h4, hlt2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, ?_⟩, ?_⟩, ?_⟩
                  · split; · rename_i heq; exact decide_eq_true (hov heq)
                    · rfl
                  · split; · rename_i heq; exact decide_eq_true (hsur heq)
                    · rfl
                  · split
                    · rename_i hlt3
                      exact decide_eq_true (utf8ScanAux_first_not_cont xs (rem' - 2) (j + 3) (by omega) hlt3 hscan)
                    · rfl
                · by_cases h01 : j = i + 1
                  · subst h01; unfold utf8LocalValid
                    have hn1 : ¬ (getByteNat xs (i + 1) ≤ 127) := by omega
                    have hsub1 : i + 1 - 1 = i := by omega
                    simp only [hn1, h1hi, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte]
                    have hp1 : 194 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244 := by omega
                    simp [hp1]
                  · by_cases h02 : j = i + 2
                    · subst h02; unfold utf8LocalValid
                      have hn1 : ¬ (getByteNat xs (i + 2) ≤ 127) := by omega
                      have hsub1 : i + 2 - 1 = i + 1 := by omega
                      have hsub2 : i + 2 - 2 = i := by omega
                      simp only [hn1, h2hi, show i + 2 ≥ 1 by omega, hsub1, ↓reduceIte]
                      have hnp1 : ¬ (194 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 244) := by omega
                      have hcp1 : (128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191) ∧ i + 2 ≥ 2 := by omega
                      have hp2 : 224 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244 := by omega
                      simp [hnp1, hcp1, hsub2, hp2]
                    · exact hloc j (by omega) hj2
              · cases hscan
            · simp only [h4, ↓reduceIte] at hscan
              by_cases h5 : getByteNat xs i ≤ 244
              · simp only [h5, ↓reduceIte] at hscan
                split at hscan
                · rename_i hcond
                  rcases hcond with ⟨hlt3, h1lo, h1hi, h2lo, h2hi, h3lo, h3hi, hov, hmax⟩
                  have hloc := ih (rem' - 3) (by omega) (i + 4) (by omega) hscan
                  intro j hj1 hj2
                  by_cases h0 : j = i
                  · subst h0; unfold utf8LocalValid
                    have hn2 : ¬ (getByteNat xs j ≤ 191) := by omega
                    simp only [h1, hn2, h2, h3, h4, h5, hlt3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, ⟨h3lo, h3hi⟩⟩, ?_⟩, ?_⟩, ?_⟩
                    · split; · rename_i heq; exact decide_eq_true (hov heq)
                      · rfl
                    · split; · rename_i heq; exact decide_eq_true (hmax heq)
                      · rfl
                    · split
                      · rename_i hlt4
                        exact decide_eq_true (utf8ScanAux_first_not_cont xs (rem' - 3) (j + 4) (by omega) hlt4 hscan)
                      · rfl
                  · by_cases h01 : j = i + 1
                    · subst h01; unfold utf8LocalValid
                      have hn1 : ¬ (getByteNat xs (i + 1) ≤ 127) := by omega
                      have hsub1 : i + 1 - 1 = i := by omega
                      simp only [hn1, h1hi, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte]
                      have hp1 : 194 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244 := by omega
                      simp [hp1]
                    · by_cases h02 : j = i + 2
                      · subst h02; unfold utf8LocalValid
                        have hn1 : ¬ (getByteNat xs (i + 2) ≤ 127) := by omega
                        have hsub1 : i + 2 - 1 = i + 1 := by omega
                        have hsub2 : i + 2 - 2 = i := by omega
                        simp only [hn1, h2hi, show i + 2 ≥ 1 by omega, hsub1, ↓reduceIte]
                        have hnp1 : ¬ (194 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 244) := by omega
                        have hcp1 : (128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191) ∧ i + 2 ≥ 2 := by omega
                        have hp2 : 224 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244 := by omega
                        simp [hnp1, hcp1, hsub2, hp2]
                      · by_cases h03 : j = i + 3
                        · subst h03; unfold utf8LocalValid
                          have hn1 : ¬ (getByteNat xs (i + 3) ≤ 127) := by omega
                          have hsub1 : i + 3 - 1 = i + 2 := by omega
                          have hsub2 : i + 3 - 2 = i + 1 := by omega
                          have hsub3 : i + 3 - 3 = i := by omega
                          simp only [hn1, h3hi, show i + 3 ≥ 1 by omega, hsub1, ↓reduceIte]
                          have hnp1 : ¬ (194 ≤ getByteNat xs (i + 2) ∧ getByteNat xs (i + 2) ≤ 244) := by omega
                          have hcp1 : (128 ≤ getByteNat xs (i + 2) ∧ getByteNat xs (i + 2) ≤ 191) ∧ i + 3 ≥ 2 := by omega
                          have hnp2 : ¬ (224 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 244) := by omega
                          have hcp2 : (128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191) ∧ i + 3 ≥ 3 := by omega
                          have hp3 : 240 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244 := by omega
                          simp [hnp1, hcp1, hsub2, hnp2, hcp2, hsub3, hp3]
                        · exact hloc j (by omega) hj2
                · cases hscan
              · simp [h5] at hscan

private theorem utf8ScanAux_complete (xs : List U64)
    (hAll : ∀ j < xs.length, utf8LocalValid xs j = true) :
    ∀ rem i, i + rem = xs.length →
      (i < xs.length → getByteNat xs i < 128 ∨ getByteNat xs i > 191) →
      utf8ScanAux xs rem i = true := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i hsum hnotCont
    cases rem with
    | zero => simp [utf8ScanAux]
    | succ rem' =>
      have hi : i < xs.length := by omega
      have hloc := hAll i hi
      have hnc := hnotCont hi
      unfold utf8ScanAux
      have hng : ¬ (i ≥ xs.length) := by omega
      simp only [hng, ↓reduceIte]
      by_cases h1 : getByteNat xs i ≤ 127
      · simp only [h1, ↓reduceIte]
        apply ih rem' (by omega) (i + 1) (by omega)
        intro hlt
        by_cases hmid : 128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191
        · exfalso
          have hloc1 := hAll (i + 1) hlt
          unfold utf8LocalValid at hloc1
          have hn1 : ¬ (getByteNat xs (i + 1) ≤ 127) := by omega
          have hle1 : getByteNat xs (i + 1) ≤ 191 := by omega
          have hsub1 : i + 1 - 1 = i := by omega
          simp only [hn1, hle1, show i + 1 ≥ 1 by omega, hsub1, ↓reduceIte] at hloc1
          have hnp1 : ¬ (194 ≤ getByteNat xs i ∧ getByteNat xs i ≤ 244) := by omega
          simp only [hnp1, ↓reduceIte] at hloc1
          split at hloc1
          · rename_i hc; omega
          · cases hloc1
        · omega
      · simp only [h1, ↓reduceIte]
        unfold utf8LocalValid at hloc
        have hn2 : ¬ (getByteNat xs i ≤ 191) := by omega
        simp only [h1, hn2, ↓reduceIte] at hloc
        by_cases h2 : getByteNat xs i ≤ 193
        · simp [h2] at hloc
        · simp only [h2, ↓reduceIte] at hloc ⊢
          by_cases h3 : getByteNat xs i ≤ 223
          · simp only [h3, ↓reduceIte] at hloc ⊢
            split at hloc
            · rename_i hlt1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
              rcases hloc with ⟨⟨h1lo, h1hi⟩, h2nc⟩
              have hcond : i + 1 < xs.length ∧ 128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191 :=
                ⟨hlt1, h1lo, h1hi⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
              apply ih (rem' - 1) (by omega) (i + 2) (by omega)
              intro hlt2; simp only [hlt2, ↓reduceIte, decide_eq_true_eq] at h2nc; exact h2nc
            · cases hloc
          · simp only [h3, ↓reduceIte] at hloc ⊢
            by_cases h4 : getByteNat xs i ≤ 239
            · simp only [h4, ↓reduceIte] at hloc ⊢
              split at hloc
              · rename_i hlt2
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
                rcases hloc with ⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, hov⟩, hsur⟩, h3nc⟩
                have hov' : getByteNat xs i = 224 → getByteNat xs (i + 1) ≥ 160 := by
                  intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hov; exact hov
                have hsur' : getByteNat xs i = 237 → getByteNat xs (i + 1) ≤ 159 := by
                  intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hsur; exact hsur
                have hcond : i + 2 < xs.length ∧
                    128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191 ∧
                    128 ≤ getByteNat xs (i + 2) ∧ getByteNat xs (i + 2) ≤ 191 ∧
                    (getByteNat xs i = 224 → getByteNat xs (i + 1) ≥ 160) ∧
                    (getByteNat xs i = 237 → getByteNat xs (i + 1) ≤ 159) :=
                  ⟨hlt2, h1lo, h1hi, h2lo, h2hi, hov', hsur'⟩
                rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
                apply ih (rem' - 2) (by omega) (i + 3) (by omega)
                intro hlt3; simp only [hlt3, ↓reduceIte, decide_eq_true_eq] at h3nc; exact h3nc
              · cases hloc
            · simp only [h4, ↓reduceIte] at hloc ⊢
              by_cases h5 : getByteNat xs i ≤ 244
              · simp only [h5, ↓reduceIte] at hloc ⊢
                split at hloc
                · rename_i hlt3
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
                  rcases hloc with ⟨⟨⟨⟨⟨⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩, ⟨h3lo, h3hi⟩⟩, hov⟩, hmax⟩, h4nc⟩
                  have hov' : getByteNat xs i = 240 → getByteNat xs (i + 1) ≥ 144 := by
                    intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hov; exact hov
                  have hmax' : getByteNat xs i = 244 → getByteNat xs (i + 1) ≤ 143 := by
                    intro heq; simp only [heq, ↓reduceIte, decide_eq_true_eq] at hmax; exact hmax
                  have hcond : i + 3 < xs.length ∧
                      128 ≤ getByteNat xs (i + 1) ∧ getByteNat xs (i + 1) ≤ 191 ∧
                      128 ≤ getByteNat xs (i + 2) ∧ getByteNat xs (i + 2) ≤ 191 ∧
                      128 ≤ getByteNat xs (i + 3) ∧ getByteNat xs (i + 3) ≤ 191 ∧
                      (getByteNat xs i = 240 → getByteNat xs (i + 1) ≥ 144) ∧
                      (getByteNat xs i = 244 → getByteNat xs (i + 1) ≤ 143) :=
                    ⟨hlt3, h1lo, h1hi, h2lo, h2hi, h3lo, h3hi, hov', hmax'⟩
                  rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
                  apply ih (rem' - 3) (by omega) (i + 4) (by omega)
                  intro hlt4; simp only [hlt4, ↓reduceIte, decide_eq_true_eq] at h4nc; exact h4nc
                · cases hloc
              · simp [h5] at hloc

theorem validUtf8_eq_all_localValid (xs : List U64) :
    validUtf8 xs = ((List.range xs.length).map (fun k => 0 + k)).all (utf8LocalValid xs) := by
  have hscan : validUtf8 xs = utf8ScanAux xs xs.length 0 := by
    have := utf8ScanAux_eq_validUtf8_drop xs xs.length 0 (by omega)
    simpa using this.symm
  rw [hscan]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h j hj
    rw [List.mem_map] at hj; rcases hj with ⟨k, hk, rfl⟩
    simpa using utf8ScanAux_sound xs xs.length 0 (by omega) h k (Nat.zero_le _) (List.mem_range.mp hk)
  · intro hAll
    have hAll' : ∀ j < xs.length, utf8LocalValid xs j = true := fun j hj =>
      hAll j (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by omega⟩)
    apply utf8ScanAux_complete xs hAll' xs.length 0 (by omega)
    intro h0
    by_cases hmid : 128 ≤ getByteNat xs 0 ∧ getByteNat xs 0 ≤ 191
    · exfalso
      have hloc0 := hAll' 0 h0
      unfold utf8LocalValid at hloc0
      have hn1 : ¬ (getByteNat xs 0 ≤ 127) := by omega
      have hle1 : getByteNat xs 0 ≤ 191 := by omega
      simp [hn1, hle1] at hloc0
    · omega

private theorem eval_data_at_add (f : Nat) (xs : List U64) (env : CanonEnv) (k d : Nat)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal)))
    (hI : envLookup env "i" = some (.u64 k))
    (hlt : k + d < xs.length) (hLen : xs.length ≤ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 3) [] env [] (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) =
      some (.u64 (getByteNat xs (k + d))) := by
  have hdR : u64InRange d = true := by unfold u64InRange; simp; omega
  have hkdR : u64InRange (k + d) = true := by unfold u64InRange; simp; omega
  have hadd : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .add (.var "i") (.u64Lit d)) = some (.u64 (k + d)) := by
    rw [eval_binOp_step (f + 1) [] env [] .add (.var "i") (.u64Lit d) (.u64 k) (.u64 d)
      (by simp [WrelaCore.Core.Canonical.evalExpr, hI]) (by simp [WrelaCore.Core.Canonical.evalExpr, hdR])]
    simp [evalBinOp, hkdR]
  rw [eval_index_step (f + 2) [] env [] (.var "data") _ (xs.map wordToCanonVal) (k + d)
    (by simp [WrelaCore.Core.Canonical.evalExpr, hData]) hadd]
  simp [getByteNat, List.getElem?_eq_getElem hlt, wordToCanonVal]

private theorem eval_data_at_sub (f : Nat) (xs : List U64) (env : CanonEnv) (k d : Nat)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal)))
    (hI : envLookup env "i" = some (.u64 k))
    (hge : k ≥ d) (hk : k < xs.length) (hd : d < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 3) [] env [] (.index (.var "data") (.binOp .sub (.var "i") (.u64Lit d))) =
      some (.u64 (getByteNat xs (k - d))) := by
  have hsub : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .sub (.var "i") (.u64Lit d)) = some (.u64 (k - d)) := by
    rw [eval_binOp_step (f + 1) [] env [] .sub (.var "i") (.u64Lit d) (.u64 k) (.u64 d)
      (by simp [WrelaCore.Core.Canonical.evalExpr, hI]) (eval_u64Lit f [] env [] d hd)]
    simp [evalBinOp, hge]
  rw [eval_index_step (f + 2) [] env [] (.var "data") _ (xs.map wordToCanonVal) (k - d)
    (by simp [WrelaCore.Core.Canonical.evalExpr, hData]) hsub]
  simp [getByteNat, List.getElem?_eq_getElem (show k - d < xs.length by omega), wordToCanonVal]

private theorem eval_in_range (f : Nat) (env : CanonEnv) (vnm : String) (v lo hi : Nat)
    (hV : envLookup env vnm = some (.u64 v)) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) :
    WrelaCore.Core.Canonical.evalExpr (f + 3) [] env []
      (.binOp .and (.binOp .ge (.var vnm) (.u64Lit lo)) (.binOp .le (.var vnm) (.u64Lit hi))) =
      some (.bool (decide (lo ≤ v ∧ v ≤ hi))) := by
  have h1 : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .ge (.var vnm) (.u64Lit lo)) = some (.bool (decide (lo ≤ v))) := by
    rw [eval_binOp_step (f + 1) [] env [] .ge (.var vnm) (.u64Lit lo) (.u64 v) (.u64 lo)
      (by simp [WrelaCore.Core.Canonical.evalExpr, hV]) (eval_u64Lit f [] env [] lo hlo)]
    simp [evalBinOp, ge_iff_le]
  have h2 : WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.binOp .le (.var vnm) (.u64Lit hi)) = some (.bool (decide (v ≤ hi))) := by
    rw [eval_binOp_step (f + 1) [] env [] .le (.var vnm) (.u64Lit hi) (.u64 v) (.u64 hi)
      (by simp [WrelaCore.Core.Canonical.evalExpr, hV]) (eval_u64Lit f [] env [] hi hhi)]
    simp [evalBinOp]
  rw [eval_binOp_step (f + 2) [] env [] .and _ _ _ _ h1 h2]
  simp [evalBinOp]

private theorem eval_next_non_cont (f : Nat) (xs : List U64) (env : CanonEnv) (k d : Nat)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal)))
    (hI : envLookup env "i" = some (.u64 k))
    (hLen : xs.length ≤ 64) (hd : d ≤ 4) (hk : k < xs.length) :
    WrelaCore.Core.Canonical.evalExpr (f + 6) [] env []
      (.ifE (.binOp .lt (.binOp .add (.var "i") (.u64Lit d)) (.call "len" [.var "data"]))
        (.binOp .or (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 128))
                    (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 191)))
        (.boolLit true)) =
      some (.bool (if k + d < xs.length then decide (getByteNat xs (k + d) < 128 ∨ getByteNat xs (k + d) > 191) else true)) := by
  have hdR : u64InRange d = true := by unfold u64InRange; simp; omega
  have hkdR : u64InRange (k + d) = true := by unfold u64InRange; simp; omega
  have hAdd : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env [] (.binOp .add (.var "i") (.u64Lit d)) = some (.u64 (k + d)) := by
    rw [eval_binOp_step (f + 3) [] env [] .add (.var "i") (.u64Lit d) (.u64 k) (.u64 d)
      (by simp [WrelaCore.Core.Canonical.evalExpr, hI]) (by simp [WrelaCore.Core.Canonical.evalExpr, hdR])]
    simp [evalBinOp, hkdR]
  have hLenE : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var (f + 2) [] env [] "data" (xs.map wordToCanonVal) hData]; simp
  have hCond : WrelaCore.Core.Canonical.evalExpr (f + 5) [] env []
      (.binOp .lt (.binOp .add (.var "i") (.u64Lit d)) (.call "len" [.var "data"])) =
      some (.bool (decide (k + d < xs.length))) := by
    rw [eval_binOp_step (f + 4) [] env [] .lt _ _ _ _ hAdd hLenE]; rfl
  rw [eval_ifE_step (f + 5) [] env [] _ _ _ _ hCond]
  by_cases hlt : k + d < xs.length
  · simp only [hlt, decide_true, ↓reduceIte]
    have hIdx := eval_data_at_add f xs env k d hData hI hlt hLen
    have hL : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env []
        (.binOp .lt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 128)) =
        some (.bool (decide (getByteNat xs (k + d) < 128))) := by
      rw [eval_binOp_step (f + 3) [] env [] .lt _ _ _ _ hIdx (eval_u64Lit (f + 2) [] env [] 128 (by decide))]; rfl
    have hR : WrelaCore.Core.Canonical.evalExpr (f + 4) [] env []
        (.binOp .gt (.index (.var "data") (.binOp .add (.var "i") (.u64Lit d))) (.u64Lit 191)) =
        some (.bool (decide (getByteNat xs (k + d) > 191))) := by
      rw [eval_binOp_step (f + 3) [] env [] .gt _ _ _ _ hIdx (eval_u64Lit (f + 2) [] env [] 191 (by decide))]; rfl
    rw [eval_binOp_step (f + 4) [] env [] .or _ _ _ _ hL hR]
    simp [evalBinOp]
  · simp [hlt]; rfl

theorem eval_utf8_local_expr (xs : List U64) (hLen : xs.length ≤ 64) (env : CanonEnv)
    (hData : envLookup env "data" = some (.seq (xs.map wordToCanonVal))) :
    WrelaCore.Core.Canonical.evalExpr 254 [] env [] utf8LocalCanonExpr = some (.bool (validUtf8 xs)) := by
  rw [validUtf8_eq_all_localValid]
  unfold utf8LocalCanonExpr
  let vals := xs.map wordToCanonVal
  have hLen253 : WrelaCore.Core.Canonical.evalExpr 253 [] env [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
    rw [eval_len_var 251 [] env [] "data" vals hData]; simp [vals]
  rw [show xs.length = xs.length - 0 from (Nat.sub_zero _).symm]
  exact eval_quant_forall_eq 253 [] env [] "i" (.u64Lit 0) (.call "len" [.var "data"]) _ 0 xs.length (utf8LocalValid xs)
    rfl hLen253 (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
    (by
      intro k hk
      have hk' : k < xs.length := by omega
      simp only [Nat.zero_add]
      let envI : CanonEnv := envBind env "i" (.u64 k)
      have hDataI : envLookup envI "data" = some (.seq vals) := by simp [envI, envBind, envLookup, hData, vals]
      have hbIdx : WrelaCore.Core.Canonical.evalExpr 252 [] envI [] (.index (.var "data") (.var "i")) = some (.u64 (getByteNat xs k)) := by
        rw [eval_index_step 251 [] envI [] (.var "data") (.var "i") vals k (by simp [WrelaCore.Core.Canonical.evalExpr, hDataI]) rfl,
            List.getElem?_eq_getElem (by simp [vals]; exact hk')]
        simp [vals, wordToCanonVal, getByteNat, List.getElem?_eq_getElem hk']
      rw [eval_letE_step 252 [] envI [] "b" _ _ _ hbIdx]
      let envB : CanonEnv := envBind envI "b" (.u64 (getByteNat xs k))
      have hDataB : envLookup envB "data" = some (.seq vals) := by simp [envB, envBind, envLookup, hDataI]
      have hIB : envLookup envB "i" = some (.u64 k) := rfl
      have hBB : envLookup envB "b" = some (.u64 (getByteNat xs k)) := rfl
      unfold utf8LocalValid
      have hc1 : WrelaCore.Core.Canonical.evalExpr 251 [] envB [] (.binOp .le (.var "b") (.u64Lit 127)) =
          some (.bool (decide (getByteNat xs k ≤ 127))) := by
        rw [eval_binOp_step 250 [] envB [] .le (.var "b") (.u64Lit 127) (.u64 (getByteNat xs k)) (.u64 127) (by simp [WrelaCore.Core.Canonical.evalExpr, hBB]) rfl]; rfl
      rw [eval_ifE_step 251 [] envB [] _ _ _ _ hc1]
      by_cases h1 : getByteNat xs k ≤ 127
      · simp [h1]; rfl
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hc2 : WrelaCore.Core.Canonical.evalExpr 250 [] envB [] (.binOp .le (.var "b") (.u64Lit 191)) =
            some (.bool (decide (getByteNat xs k ≤ 191))) := by
          rw [eval_binOp_step 249 [] envB [] .le (.var "b") (.u64Lit 191) (.u64 (getByteNat xs k)) (.u64 191) (by simp [WrelaCore.Core.Canonical.evalExpr, hBB]) rfl]; rfl
        rw [eval_ifE_step 250 [] envB [] _ _ _ _ hc2]
        by_cases h2 : getByteNat xs k ≤ 191
        · simp only [h2, decide_true, ↓reduceIte]
          have hge1 : WrelaCore.Core.Canonical.evalExpr 249 [] envB [] (.binOp .ge (.var "i") (.u64Lit 1)) =
              some (.bool (decide (k ≥ 1))) := by
            rw [eval_binOp_step 248 [] envB [] .ge (.var "i") (.u64Lit 1) (.u64 k) (.u64 1) (by simp [WrelaCore.Core.Canonical.evalExpr, hIB]) rfl]; rfl
          rw [eval_ifE_step 249 [] envB [] _ _ _ _ hge1]
          by_cases hk1 : k ≥ 1
          · simp only [hk1, decide_true, ↓reduceIte]
            have hp1e := eval_data_at_sub 245 xs envB k 1 hDataB hIB hk1 hk (by decide)
            rw [eval_letE_step 248 [] envB [] "p1" _ _ _ hp1e]
            let envP1 := envBind envB "p1" (.u64 (getByteNat xs (k - 1)))
            have hDataP1 : envLookup envP1 "data" = some (.seq vals) := by simp [envP1, envBind, envLookup, hDataB]
            have hrp1 := eval_in_range 244 envP1 "p1" (getByteNat xs (k - 1)) 194 244 rfl (by decide) (by decide)
            rw [eval_ifE_step 247 [] envP1 [] _ _ _ _ hrp1]
            by_cases hp1ok : 194 ≤ getByteNat xs (k - 1) ∧ getByteNat xs (k - 1) ≤ 244
            · simp [hp1ok]; rfl
            · simp only [hp1ok, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hcp1 : WrelaCore.Core.Canonical.evalExpr 246 [] envP1 []
                  (.binOp .and (.binOp .and (.binOp .ge (.var "p1") (.u64Lit 128)) (.binOp .le (.var "p1") (.u64Lit 191)))
                    (.binOp .ge (.var "i") (.u64Lit 2))) =
                  some (.bool (decide ((128 ≤ getByteNat xs (k - 1) ∧ getByteNat xs (k - 1) ≤ 191) ∧ k ≥ 2))) := by
                have hA := eval_in_range 242 envP1 "p1" (getByteNat xs (k - 1)) 128 191 rfl (by decide) (by decide)
                have hB : WrelaCore.Core.Canonical.evalExpr 245 [] envP1 [] (.binOp .ge (.var "i") (.u64Lit 2)) = some (.bool (decide (k ≥ 2))) := by
                  rw [eval_binOp_step 244 [] envP1 [] .ge (.var "i") (.u64Lit 2) (.u64 k) (.u64 2) rfl rfl]; rfl
                rw [eval_binOp_step 245 [] envP1 [] .and _ _ _ _ hA hB]; simp [evalBinOp]
              rw [eval_ifE_step 246 [] envP1 [] _ _ _ _ hcp1]
              by_cases hcont1 : (128 ≤ getByteNat xs (k - 1) ∧ getByteNat xs (k - 1) ≤ 191) ∧ k ≥ 2
              · simp only [hcont1, decide_true, ↓reduceIte]
                have hp2e := eval_data_at_sub 242 xs envP1 k 2 hDataP1 rfl hcont1.2 hk (by decide)
                rw [eval_letE_step 245 [] envP1 [] "p2" _ _ _ hp2e]
                let envP2 := envBind envP1 "p2" (.u64 (getByteNat xs (k - 2)))
                have hDataP2 : envLookup envP2 "data" = some (.seq vals) := by simp [envP2, envBind, envLookup, hDataP1]
                have hrp2 := eval_in_range 241 envP2 "p2" (getByteNat xs (k - 2)) 224 244 rfl (by decide) (by decide)
                rw [eval_ifE_step 244 [] envP2 [] _ _ _ _ hrp2]
                by_cases hp2ok : 224 ≤ getByteNat xs (k - 2) ∧ getByteNat xs (k - 2) ≤ 244
                · simp [hp2ok]; rfl
                · simp only [hp2ok, decide_false, Bool.false_eq_true, ↓reduceIte]
                  have hcp2 : WrelaCore.Core.Canonical.evalExpr 243 [] envP2 []
                      (.binOp .and (.binOp .and (.binOp .ge (.var "p2") (.u64Lit 128)) (.binOp .le (.var "p2") (.u64Lit 191)))
                        (.binOp .ge (.var "i") (.u64Lit 3))) =
                      some (.bool (decide ((128 ≤ getByteNat xs (k - 2) ∧ getByteNat xs (k - 2) ≤ 191) ∧ k ≥ 3))) := by
                    have hA := eval_in_range 239 envP2 "p2" (getByteNat xs (k - 2)) 128 191 rfl (by decide) (by decide)
                    have hB : WrelaCore.Core.Canonical.evalExpr 242 [] envP2 [] (.binOp .ge (.var "i") (.u64Lit 3)) = some (.bool (decide (k ≥ 3))) := by
                      rw [eval_binOp_step 241 [] envP2 [] .ge (.var "i") (.u64Lit 3) (.u64 k) (.u64 3) rfl rfl]; rfl
                    rw [eval_binOp_step 242 [] envP2 [] .and _ _ _ _ hA hB]; simp [evalBinOp]
                  rw [eval_ifE_step 243 [] envP2 [] _ _ _ _ hcp2]
                  by_cases hcont2 : (128 ≤ getByteNat xs (k - 2) ∧ getByteNat xs (k - 2) ≤ 191) ∧ k ≥ 3
                  · simp only [hcont2, decide_true, ↓reduceIte]
                    have hp3e := eval_data_at_sub 239 xs envP2 k 3 hDataP2 rfl hcont2.2 hk (by decide)
                    rw [eval_letE_step 242 [] envP2 [] "p3" _ _ _ hp3e]
                    exact eval_in_range 239 (envBind envP2 "p3" (.u64 (getByteNat xs (k - 3))))
                      "p3" (getByteNat xs (k - 3)) 240 244 rfl (by decide) (by decide)
                  · simp [hcont2]; rfl
              · simp [hcont1]; rfl
          · simp [hk1]; rfl
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hc3 : WrelaCore.Core.Canonical.evalExpr 249 [] envB [] (.binOp .le (.var "b") (.u64Lit 193)) =
              some (.bool (decide (getByteNat xs k ≤ 193))) := by
            rw [eval_binOp_step 248 [] envB [] .le (.var "b") (.u64Lit 193) (.u64 (getByteNat xs k)) (.u64 193) (by simp [WrelaCore.Core.Canonical.evalExpr, hBB]) rfl]; rfl
          rw [eval_ifE_step 249 [] envB [] _ _ _ _ hc3]
          by_cases h3 : getByteNat xs k ≤ 193
          · simp [h3]; rfl
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hc4 : WrelaCore.Core.Canonical.evalExpr 248 [] envB [] (.binOp .le (.var "b") (.u64Lit 223)) =
                some (.bool (decide (getByteNat xs k ≤ 223))) := by
              rw [eval_binOp_step 247 [] envB [] .le (.var "b") (.u64Lit 223) (.u64 (getByteNat xs k)) (.u64 223) (by simp [WrelaCore.Core.Canonical.evalExpr, hBB]) rfl]; rfl
            rw [eval_ifE_step 248 [] envB [] _ _ _ _ hc4]
            by_cases h4 : getByteNat xs k ≤ 223
            · simp only [h4, decide_true, ↓reduceIte]
              have hlt1E : WrelaCore.Core.Canonical.evalExpr 247 [] envB []
                  (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1)) (.call "len" [.var "data"])) =
                  some (.bool (decide (k + 1 < xs.length))) := by
                have ha : WrelaCore.Core.Canonical.evalExpr 246 [] envB [] (.binOp .add (.var "i") (.u64Lit 1)) = some (.u64 (k + 1)) := by
                  rw [eval_binOp_step 245 [] envB [] .add (.var "i") (.u64Lit 1) (.u64 k) (.u64 1) (by simp [WrelaCore.Core.Canonical.evalExpr, hIB]) rfl]
                  have hrg : u64InRange (k + 1) = true := by unfold u64InRange; simp; omega
                  simp [evalBinOp, hrg]
                have hl : WrelaCore.Core.Canonical.evalExpr 246 [] envB [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
                  rw [eval_len_var 244 [] envB [] "data" vals hDataB]; simp [vals]
                rw [eval_binOp_step 246 [] envB [] .lt _ _ _ _ ha hl]; rfl
              rw [eval_ifE_step 247 [] envB [] _ _ _ _ hlt1E]
              by_cases hlt1 : k + 1 < xs.length
              · simp only [hlt1, decide_true, ↓reduceIte]
                have hb1e := eval_data_at_add 243 xs envB k 1 hDataB hIB hlt1 hLen
                rw [eval_letE_step 246 [] envB [] "b1" _ _ _ hb1e]
                let env1 := envBind envB "b1" (.u64 (getByteNat xs (k + 1)))
                have hData1 : envLookup env1 "data" = some (.seq vals) := by simp [env1, envBind, envLookup, hDataB]
                have hA := eval_in_range 242 env1 "b1" (getByteNat xs (k + 1)) 128 191 rfl (by decide) (by decide)
                have hB := eval_next_non_cont 239 xs env1 k 2 hData1 rfl hLen (by omega) hk
                rw [eval_binOp_step 245 [] env1 [] .and _ _ _ _ hA hB]; rfl
              · simp [hlt1]; rfl
            · simp only [h4, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hc5 : WrelaCore.Core.Canonical.evalExpr 247 [] envB [] (.binOp .le (.var "b") (.u64Lit 239)) =
                  some (.bool (decide (getByteNat xs k ≤ 239))) := by
                rw [eval_binOp_step 246 [] envB [] .le (.var "b") (.u64Lit 239) (.u64 (getByteNat xs k)) (.u64 239) (by simp [WrelaCore.Core.Canonical.evalExpr, hBB]) rfl]; rfl
              rw [eval_ifE_step 247 [] envB [] _ _ _ _ hc5]
              by_cases h5 : getByteNat xs k ≤ 239
              · simp only [h5, decide_true, ↓reduceIte]
                have hlt2E : WrelaCore.Core.Canonical.evalExpr 246 [] envB []
                    (.binOp .lt (.binOp .add (.var "i") (.u64Lit 2)) (.call "len" [.var "data"])) =
                    some (.bool (decide (k + 2 < xs.length))) := by
                  have ha : WrelaCore.Core.Canonical.evalExpr 245 [] envB [] (.binOp .add (.var "i") (.u64Lit 2)) = some (.u64 (k + 2)) := by
                    rw [eval_binOp_step 244 [] envB [] .add (.var "i") (.u64Lit 2) (.u64 k) (.u64 2) (by simp [WrelaCore.Core.Canonical.evalExpr, hIB]) rfl]
                    have hrg : u64InRange (k + 2) = true := by unfold u64InRange; simp; omega
                    simp [evalBinOp, hrg]
                  have hl : WrelaCore.Core.Canonical.evalExpr 245 [] envB [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
                    rw [eval_len_var 243 [] envB [] "data" vals hDataB]; simp [vals]
                  rw [eval_binOp_step 245 [] envB [] .lt _ _ _ _ ha hl]; rfl
                rw [eval_ifE_step 246 [] envB [] _ _ _ _ hlt2E]
                by_cases hlt2 : k + 2 < xs.length
                · simp only [hlt2, decide_true, ↓reduceIte]
                  have hb1e := eval_data_at_add 242 xs envB k 1 hDataB hIB (by omega) hLen
                  rw [eval_letE_step 245 [] envB [] "b1" _ _ _ hb1e]
                  let env1 := envBind envB "b1" (.u64 (getByteNat xs (k + 1)))
                  have hData1 : envLookup env1 "data" = some (.seq vals) := by simp [env1, envBind, envLookup, hDataB]
                  have hb2e := eval_data_at_add 241 xs env1 k 2 hData1 rfl hlt2 hLen
                  rw [eval_letE_step 244 [] env1 [] "b2" _ _ _ hb2e]
                  let env2 := envBind env1 "b2" (.u64 (getByteNat xs (k + 2)))
                  have hData2 : envLookup env2 "data" = some (.seq vals) := by simp [env2, envBind, envLookup, hData1]
                  have hC1 := eval_in_range 240 env2 "b1" (getByteNat xs (k + 1)) 128 191 rfl (by decide) (by decide)
                  have hC2 := eval_in_range 239 env2 "b2" (getByteNat xs (k + 2)) 128 191 rfl (by decide) (by decide)
                  have hOv : WrelaCore.Core.Canonical.evalExpr 241 [] env2 []
                      (.ifE (.binOp .eq (.var "b") (.u64Lit 224)) (.binOp .ge (.var "b1") (.u64Lit 160)) (.boolLit true)) =
                      some (.bool (if getByteNat xs k = 224 then decide (getByteNat xs (k + 1) ≥ 160) else true)) := by
                    have heq : WrelaCore.Core.Canonical.evalExpr 240 [] env2 [] (.binOp .eq (.var "b") (.u64Lit 224)) =
                        some (.bool (getByteNat xs k == 224)) := by
                      rw [eval_binOp_step 239 [] env2 [] .eq (.var "b") (.u64Lit 224) _ (.u64 224) rfl rfl]; rfl
                    rw [eval_ifE_step 240 [] env2 [] _ _ _ _ heq]
                    by_cases h224 : getByteNat xs k = 224
                    · simp only [h224, beq_self_eq_true, ↓reduceIte]
                      rw [eval_binOp_step 239 [] env2 [] .ge (.var "b1") (.u64Lit 160) _ (.u64 160) rfl rfl]; rfl
                    · have hbf : (getByteNat xs k == 224) = false := beq_false_of_ne h224
                      simp [h224, hbf]; rfl
                  have hSur : WrelaCore.Core.Canonical.evalExpr 240 [] env2 []
                      (.ifE (.binOp .eq (.var "b") (.u64Lit 237)) (.binOp .le (.var "b1") (.u64Lit 159)) (.boolLit true)) =
                      some (.bool (if getByteNat xs k = 237 then decide (getByteNat xs (k + 1) ≤ 159) else true)) := by
                    have heq : WrelaCore.Core.Canonical.evalExpr 239 [] env2 [] (.binOp .eq (.var "b") (.u64Lit 237)) =
                        some (.bool (getByteNat xs k == 237)) := by
                      rw [eval_binOp_step 238 [] env2 [] .eq (.var "b") (.u64Lit 237) _ (.u64 237) rfl rfl]; rfl
                    rw [eval_ifE_step 239 [] env2 [] _ _ _ _ heq]
                    by_cases h237 : getByteNat xs k = 237
                    · simp only [h237, beq_self_eq_true, ↓reduceIte]
                      rw [eval_binOp_step 238 [] env2 [] .le (.var "b1") (.u64Lit 159) _ (.u64 159) rfl rfl]; rfl
                    · have hbf : (getByteNat xs k == 237) = false := beq_false_of_ne h237
                      simp [h237, hbf]; rfl
                  have hNxt := eval_next_non_cont 234 xs env2 k 3 hData2 rfl hLen (by omega) hk
                  have hR1 := eval_binOp_step 240 [] env2 [] .and _ _ _ _ hSur hNxt
                  have hR2 := eval_binOp_step 241 [] env2 [] .and _ _ _ _ hOv hR1
                  have hR3 := eval_binOp_step 242 [] env2 [] .and _ _ _ _ hC2 hR2
                  rw [eval_binOp_step 243 [] env2 [] .and _ _ _ _ hC1 hR3]
                  simp [evalBinOp, Bool.and_assoc]
                · simp [hlt2]; rfl
              · simp only [h5, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hc6 : WrelaCore.Core.Canonical.evalExpr 246 [] envB [] (.binOp .le (.var "b") (.u64Lit 244)) =
                    some (.bool (decide (getByteNat xs k ≤ 244))) := by
                  rw [eval_binOp_step 245 [] envB [] .le (.var "b") (.u64Lit 244) (.u64 (getByteNat xs k)) (.u64 244) (by simp [WrelaCore.Core.Canonical.evalExpr, hBB]) rfl]; rfl
                rw [eval_ifE_step 246 [] envB [] _ _ _ _ hc6]
                by_cases h6 : getByteNat xs k ≤ 244
                · simp only [h6, decide_true, ↓reduceIte]
                  have hlt3E : WrelaCore.Core.Canonical.evalExpr 245 [] envB []
                      (.binOp .lt (.binOp .add (.var "i") (.u64Lit 3)) (.call "len" [.var "data"])) =
                      some (.bool (decide (k + 3 < xs.length))) := by
                    have ha : WrelaCore.Core.Canonical.evalExpr 244 [] envB [] (.binOp .add (.var "i") (.u64Lit 3)) = some (.u64 (k + 3)) := by
                      rw [eval_binOp_step 243 [] envB [] .add (.var "i") (.u64Lit 3) (.u64 k) (.u64 3) (by simp [WrelaCore.Core.Canonical.evalExpr, hIB]) rfl]
                      have hrg : u64InRange (k + 3) = true := by unfold u64InRange; simp; omega
                      simp [evalBinOp, hrg]
                    have hl : WrelaCore.Core.Canonical.evalExpr 244 [] envB [] (.call "len" [.var "data"]) = some (.u64 xs.length) := by
                      rw [eval_len_var 242 [] envB [] "data" vals hDataB]; simp [vals]
                    rw [eval_binOp_step 244 [] envB [] .lt _ _ _ _ ha hl]; rfl
                  rw [eval_ifE_step 245 [] envB [] _ _ _ _ hlt3E]
                  by_cases hlt3 : k + 3 < xs.length
                  · simp only [hlt3, decide_true, ↓reduceIte]
                    have hb1e := eval_data_at_add 241 xs envB k 1 hDataB hIB (by omega) hLen
                    rw [eval_letE_step 244 [] envB [] "b1" _ _ _ hb1e]
                    let env1 := envBind envB "b1" (.u64 (getByteNat xs (k + 1)))
                    have hData1 : envLookup env1 "data" = some (.seq vals) := by simp [env1, envBind, envLookup, hDataB]
                    have hb2e := eval_data_at_add 240 xs env1 k 2 hData1 rfl (by omega) hLen
                    rw [eval_letE_step 243 [] env1 [] "b2" _ _ _ hb2e]
                    let env2 := envBind env1 "b2" (.u64 (getByteNat xs (k + 2)))
                    have hData2 : envLookup env2 "data" = some (.seq vals) := by simp [env2, envBind, envLookup, hData1]
                    have hb3e := eval_data_at_add 239 xs env2 k 3 hData2 rfl hlt3 hLen
                    rw [eval_letE_step 242 [] env2 [] "b3" _ _ _ hb3e]
                    let env3 := envBind env2 "b3" (.u64 (getByteNat xs (k + 3)))
                    have hData3 : envLookup env3 "data" = some (.seq vals) := by simp [env3, envBind, envLookup, hData2]
                    have hC1 := eval_in_range 238 env3 "b1" (getByteNat xs (k + 1)) 128 191 rfl (by decide) (by decide)
                    have hC2 := eval_in_range 237 env3 "b2" (getByteNat xs (k + 2)) 128 191 rfl (by decide) (by decide)
                    have hC3 := eval_in_range 236 env3 "b3" (getByteNat xs (k + 3)) 128 191 rfl (by decide) (by decide)
                    have hOv : WrelaCore.Core.Canonical.evalExpr 238 [] env3 []
                        (.ifE (.binOp .eq (.var "b") (.u64Lit 240)) (.binOp .ge (.var "b1") (.u64Lit 144)) (.boolLit true)) =
                        some (.bool (if getByteNat xs k = 240 then decide (getByteNat xs (k + 1) ≥ 144) else true)) := by
                      have heq : WrelaCore.Core.Canonical.evalExpr 237 [] env3 [] (.binOp .eq (.var "b") (.u64Lit 240)) =
                          some (.bool (getByteNat xs k == 240)) := by
                        rw [eval_binOp_step 236 [] env3 [] .eq (.var "b") (.u64Lit 240) _ (.u64 240) rfl rfl]; rfl
                      rw [eval_ifE_step 237 [] env3 [] _ _ _ _ heq]
                      by_cases h240 : getByteNat xs k = 240
                      · simp only [h240, beq_self_eq_true, ↓reduceIte]
                        rw [eval_binOp_step 236 [] env3 [] .ge (.var "b1") (.u64Lit 144) _ (.u64 144) rfl rfl]; rfl
                      · have hbf : (getByteNat xs k == 240) = false := beq_false_of_ne h240
                        simp [h240, hbf]; rfl
                    have hMax : WrelaCore.Core.Canonical.evalExpr 237 [] env3 []
                        (.ifE (.binOp .eq (.var "b") (.u64Lit 244)) (.binOp .le (.var "b1") (.u64Lit 143)) (.boolLit true)) =
                        some (.bool (if getByteNat xs k = 244 then decide (getByteNat xs (k + 1) ≤ 143) else true)) := by
                      have heq : WrelaCore.Core.Canonical.evalExpr 236 [] env3 [] (.binOp .eq (.var "b") (.u64Lit 244)) =
                          some (.bool (getByteNat xs k == 244)) := by
                        rw [eval_binOp_step 235 [] env3 [] .eq (.var "b") (.u64Lit 244) _ (.u64 244) rfl rfl]; rfl
                      rw [eval_ifE_step 236 [] env3 [] _ _ _ _ heq]
                      by_cases h244 : getByteNat xs k = 244
                      · simp only [h244, beq_self_eq_true, ↓reduceIte]
                        rw [eval_binOp_step 235 [] env3 [] .le (.var "b1") (.u64Lit 143) _ (.u64 143) rfl rfl]; rfl
                      · have hbf : (getByteNat xs k == 244) = false := beq_false_of_ne h244
                        simp [h244, hbf]; rfl
                    have hNxt := eval_next_non_cont 231 xs env3 k 4 hData3 rfl hLen (by omega) hk
                    have hR1 := eval_binOp_step 237 [] env3 [] .and _ _ _ _ hMax hNxt
                    have hR2 := eval_binOp_step 238 [] env3 [] .and _ _ _ _ hOv hR1
                    have hR3 := eval_binOp_step 239 [] env3 [] .and _ _ _ _ hC3 hR2
                    have hR4 := eval_binOp_step 240 [] env3 [] .and _ _ _ _ hC2 hR3
                    rw [eval_binOp_step 241 [] env3 [] .and _ _ _ _ hC1 hR4]
                    simp [evalBinOp, Bool.and_assoc]
                  · simp [hlt3]; rfl
                · simp [h6]; rfl)

theorem eval_canonical_utf8_ensure (xs : List U64) (hLen : xs.length ≤ 64) :
    let resNat := if validUtf8 xs then 1 else 0
    let env := envBind [("data", .seq (xs.map wordToCanonVal))] "result" (.u64 resNat)
    evalProp [] env []
      (match canonicalUtf8CanonBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  intro resNat env
  have hLoc : WrelaCore.Core.Canonical.evalExpr 254 [] env [] utf8LocalCanonExpr = some (.bool (validUtf8 xs)) :=
    eval_utf8_local_expr xs hLen env rfl
  have hIf : WrelaCore.Core.Canonical.evalExpr 255 [] env [] (.ifE utf8LocalCanonExpr (.u64Lit 1) (.u64Lit 0)) = some (.u64 resNat) := by
    rw [eval_ifE_step 254 [] env [] _ _ _ _ hLoc]
    cases hv : validUtf8 xs <;> simp [resNat, hv, WrelaCore.Core.Canonical.evalExpr, u64InRange]
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  dsimp only [canonicalUtf8CanonBehavior]
  rw [eval_binOp_step 255 [] env [] .eq (.var "result") _ (.u64 resNat) (.u64 resNat) rfl hIf]
  simp [evalBinOp, evalValEq]

theorem canonicalUtf8Canon_nonVacuous : NonVacuous canonicalUtf8CanonBehavior := by
  refine ⟨⟨[], rfl⟩,
    ⟨[], ("canonical_utf8", [.seq [.u64 65]]), [], .u64 1, [],
      ⟨[], rfl, ReachableFrom.refl []⟩,
      ⟨rfl, [("data", .seq [.u64 65])], rfl, rfl⟩,
      ⟨rfl, [("data", .seq [.u64 65])], rfl, rfl⟩,
      ⟨rfl, rfl, rfl, [("data", .seq [.u64 65])], rfl, rfl,
        eval_canonical_utf8_ensure [65#64] (by decide)⟩⟩,
    ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ============================================================================
    3. Canonical Family #3: `tree_fold`
    ============================================================================ -/

def treeFoldCanonBehavior : CanonBehavior :=
  .pure
    { name := "tree_fold"
      params := [{ name := "enc", ty := .seq .u64 2 64 }]
      retTy := .u64
      dom := .binOp .and
        (.binOp .eq (.binOp .mod (.call "len" [.var "enc"]) (.u64Lit 2)) (.u64Lit 0))
        (.quant .forallQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
          (.binOp .and
            (.binOp .le (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i"))) (.u64Lit 32))
            (.binOp .le (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1))) (.u64Lit 1000000))))
      accept := .boolLit true
      ensure := .binOp .eq (.var "result")
        (.ifE
          (.binOp .and
            (.binOp .eq
              (.binOp .add (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
                (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i")))) (.u64Lit 1))
              (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2)))
            (.quant .forallQ "k" (.u64Lit 1) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
              (.binOp .ge (.quant .sumQ "j" (.u64Lit 0) (.var "k")
                (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "j")))) (.var "k"))))
          (.binOp .add (.u64Lit 1)
            (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
              (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1)))))
          (.u64Lit 0))
      tie := .unique }

def treeAritySum (enc : List U64) (m : Nat) : Nat :=
  ((List.range m).map (fun j => (enc.getD (2 * j) 0#64).toNat)).sum

def treeValSum (enc : List U64) (m : Nat) : Nat :=
  ((List.range m).map (fun j => (enc.getD (2 * j + 1) 0#64).toNat)).sum

def treePrefixesOk (enc : List U64) (m : Nat) : Bool :=
  ((List.range (m - 1)).map (fun k => 1 + k)).all (fun k => decide (treeAritySum enc k ≥ k))

def treeValidPreorder (enc : List U64) : Bool :=
  let n := enc.length / 2
  decide (treeAritySum enc n + 1 = n) && treePrefixesOk enc n

private noncomputable def treeFoldCanonBody : IRStmt :=
  .seqList
    [ .assignBinOp 9 .shl 4 2
    , .loadWord 10 .inBuf 9
    , .assignBinOp 9 .add 9 2
    , .loadWord 11 .inBuf 9
    , .assignBinOp 5 .add 5 10
    , .assignBinOp 6 .add 6 11
    , .assignBinOp 4 .add 4 2
    , .assignBinOp 8 .ult 4 3
    , .assignBinOp 12 .uge 5 4
    , .assignBinOp 13 .bitAnd 7 12
    , .select 7 8 13 7
    ]

/-- Canonical pure `Seq<U64>[2..64]` branchless Łukasiewicz preorder tree validator and
    structural fold sum (`1 + sum vals` iff valid balanced preorder tree, `0` otherwise). -/
noncomputable def treeFoldCanonIR : IRProg where
  name       := "tree_fold"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .assignConst 1 0#64
    , .assignConst 2 1#64
    , .assignBinOp 3 .shr 0 2
    , .assignConst 4 0#64
    , .assignConst 5 0#64
    , .assignConst 6 0#64
    , .assignConst 7 1#64
    , .assignBinOp 8 .ult 4 3
    , .whileLoop TREE_MAX_NODES 8 treeFoldCanonBody
    , .assignBinOp 12 .add 5 2
    , .assignBinOp 13 .eq 12 3
    , .assignBinOp 7 .bitAnd 7 13
    , .assignBinOp 14 .add 6 2
    , .select 15 7 14 1
    , .returnOk 15
    ]

theorem treeFoldCanonIR_wf : treeFoldCanonIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

private theorem treeAritySum_succ (enc : List U64) (m : Nat) :
    treeAritySum enc (m + 1) = treeAritySum enc m + (enc.getD (2 * m) 0#64).toNat := by
  unfold treeAritySum; rw [List.range_succ, List.map_append, List.sum_append]; simp

private theorem treeValSum_succ (enc : List U64) (m : Nat) :
    treeValSum enc (m + 1) = treeValSum enc m + (enc.getD (2 * m + 1) 0#64).toNat := by
  unfold treeValSum; rw [List.range_succ, List.map_append, List.sum_append]; simp

private theorem treeAritySum_bound (enc : List U64) (n : Nat)
    (hAr : ∀ i < n, (enc.getD (2 * i) 0#64).toNat ≤ 32) :
    ∀ m ≤ n, treeAritySum enc m ≤ 32 * m := by
  intro m hm
  induction m with
  | zero => simp [treeAritySum]
  | succ m' ih =>
    rw [treeAritySum_succ]
    have h1 := ih (by omega)
    have h2 := hAr m' (by omega)
    omega

private theorem treeValSum_bound (enc : List U64) (n : Nat)
    (hVal : ∀ i < n, (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000) :
    ∀ m ≤ n, treeValSum enc m ≤ 1000000 * m := by
  intro m hm
  induction m with
  | zero => simp [treeValSum]
  | succ m' ih =>
    rw [treeValSum_succ]
    have h1 := ih (by omega)
    have h2 := hVal m' (by omega)
    omega

private theorem treePrefixesOk_succ (enc : List U64) (m : Nat) (hm : 1 ≤ m) :
    treePrefixesOk enc (m + 1) = (treePrefixesOk enc m && decide (treeAritySum enc m ≥ m)) := by
  unfold treePrefixesOk
  have hsub1 : m + 1 - 1 = (m - 1) + 1 := by omega
  rw [hsub1, List.range_succ, List.map_append, List.all_append]
  simp [show 1 + (m - 1) = m by omega]

private theorem treeFoldCanon_loop_spec (enc : List U64) (n : Nat)
    (hlen : enc.length = 2 * n) (hnLo : 1 ≤ n) (hnHi : n ≤ TREE_MAX_NODES)
    (hAr : ∀ i < n, (enc.getD (2 * i) 0#64).toNat ≤ 32)
    (hVal : ∀ i < n, (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000) :
    ∀ (fuel i : Nat) (st : IRState),
      n - i ≤ fuel →
      i ≤ n →
      st.slots 1 = 0#64 →
      st.slots 2 = 1#64 →
      st.slots 3 = BitVec.ofNat 64 n →
      st.slots 4 = BitVec.ofNat 64 i →
      st.slots 5 = BitVec.ofNat 64 (treeAritySum enc i) →
      st.slots 6 = BitVec.ofNat 64 (treeValSum enc i) →
      st.slots 7 = (if (if i < n then treePrefixesOk enc (i + 1) else treePrefixesOk enc n) then 1#64 else 0#64) →
      st.slots 8 = (if i < n then 1#64 else 0#64) →
      (∀ k, k < enc.length → st.inMem k = enc.getD k 0#64) →
      st.effects = [] →
      ∃ st',
        evalWhileFuel (evalIRStmt .pure treeFoldCanonBody) fuel 8 st = .cont st' ∧
        st'.slots 1 = 0#64 ∧
        st'.slots 2 = 1#64 ∧
        st'.slots 3 = BitVec.ofNat 64 n ∧
        st'.slots 5 = BitVec.ofNat 64 (treeAritySum enc n) ∧
        st'.slots 6 = BitVec.ofNat 64 (treeValSum enc n) ∧
        st'.slots 7 = (if treePrefixesOk enc n then 1#64 else 0#64) ∧
        st'.effects = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro i st hrem hle hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 _ heff
    have hi : i = n := by omega
    subst hi
    have hc : (st.slots 8 != 0#64) = false := by simp [hs8]
    exact ⟨st, evalWhile_false .pure 0 8 treeFoldCanonBody st hc, hs1, hs2, hs3, hs5, hs6, by simpa using hs7, heff⟩
  | succ fuel ih =>
    intro i st hrem hle hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hin heff
    by_cases hlt : i < n
    · have hc : (st.slots 8 != 0#64) = true := by simp [hs8, hlt]
      rw [evalWhile_true_succ .pure fuel 8 treeFoldCanonBody st hc]
      have hArB := treeAritySum_bound enc n hAr i (by omega)
      have hArB1 := treeAritySum_bound enc n hAr (i + 1) (by omega)
      have hValB := treeValSum_bound enc n hVal i (by omega)
      have hValB1 := treeValSum_bound enc n hVal (i + 1) (by omega)
      have hshl : BitVec.ofNat 64 i <<< ((1#64 : U64).toNat % 64) = BitVec.ofNat 64 (2 * i) := by
        apply BitVec.eq_of_toNat_eq
        rw [show ((1#64 : U64).toNat % 64) = 1 from by decide]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        unfold TREE_MAX_NODES at hnHi; omega
      have h2iNat : (BitVec.ofNat 64 (2 * i)).toNat = 2 * i :=
        bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega)
      have h2i1Eq : BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold TREE_MAX_NODES at hnHi; omega
      have h2i1Nat : (BitVec.ofNat 64 (2 * i + 1)).toNat = 2 * i + 1 :=
        bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega)
      have h2iLt : 2 * i < MAX_ARRAY_LEN := by unfold TREE_MAX_NODES at hnHi; unfold MAX_ARRAY_LEN; omega
      have h2i1Lt : 2 * i + 1 < MAX_ARRAY_LEN := by unfold TREE_MAX_NODES at hnHi; unfold MAX_ARRAY_LEN; omega
      have hArSumAdd : BitVec.ofNat 64 (treeAritySum enc i) + enc.getD (2 * i) 0#64 =
          BitVec.ofNat 64 (treeAritySum enc (i + 1)) := by
        rw [treeAritySum_succ]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega),
            bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; have := hAr i hlt; omega)]
        rw [Nat.mod_eq_of_lt (by unfold TREE_MAX_NODES at hnHi; have := hAr i hlt; omega)]
      have hValSumAdd : BitVec.ofNat 64 (treeValSum enc i) + enc.getD (2 * i + 1) 0#64 =
          BitVec.ofNat 64 (treeValSum enc (i + 1)) := by
        rw [treeValSum_succ]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega),
            bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; have := hVal i hlt; omega)]
        rw [Nat.mod_eq_of_lt (by unfold TREE_MAX_NODES at hnHi; have := hVal i hlt; omega)]
      have hNext4 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold TREE_MAX_NODES at hnHi; omega
      have hUltN : BitVec.ult (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 n) = decide (i + 1 < n) := by
        unfold BitVec.ult
        rw [bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega),
            bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega)]
      have hUge : (!BitVec.ult (BitVec.ofNat 64 (treeAritySum enc (i + 1))) (BitVec.ofNat 64 (i + 1))) =
          decide (treeAritySum enc (i + 1) ≥ i + 1) := by
        unfold BitVec.ult
        rw [bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega),
            bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega)]
        by_cases h : treeAritySum enc (i + 1) ≥ i + 1
        · have hnot : ¬ (treeAritySum enc (i + 1) < i + 1) := by omega
          simp [h, hnot]
        · have hlt' : treeAritySum enc (i + 1) < i + 1 := by omega
          simp [h, hlt']
      have hAnd01 : ∀ (a b : Bool),
          ((if a then (1#64 : U64) else 0#64) &&& (if b then 1#64 else 0#64)) =
            if (a && b) then 1#64 else 0#64 := fun a b => by cases a <;> cases b <;> rfl
      have hStep : ∃ st1, evalIRStmt .pure treeFoldCanonBody st = .cont st1 ∧
          st1.slots 1 = 0#64 ∧ st1.slots 2 = 1#64 ∧ st1.slots 3 = BitVec.ofNat 64 n ∧
          st1.slots 4 = BitVec.ofNat 64 (i + 1) ∧
          st1.slots 5 = BitVec.ofNat 64 (treeAritySum enc (i + 1)) ∧
          st1.slots 6 = BitVec.ofNat 64 (treeValSum enc (i + 1)) ∧
          st1.slots 7 = (if (if i + 1 < n then treePrefixesOk enc (i + 1 + 1) else treePrefixesOk enc n) then 1#64 else 0#64) ∧
          st1.slots 8 = (if i + 1 < n then 1#64 else 0#64) ∧
          (∀ k, k < enc.length → st1.inMem k = enc.getD k 0#64) ∧
          st1.effects = [] := by
        simp only [treeFoldCanonBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_shl, hs4, hs2, hshl]
        have hL1 : evalIRStmt .pure (.loadWord 10 .inBuf 9) (st.setSlot 9 (BitVec.ofNat 64 (2 * i))) =
            .cont ((st.setSlot 9 (BitVec.ofNat 64 (2 * i))).setSlot 10 (enc.getD (2 * i) 0#64)) := by
          rw [evalIRStmt_loadWord_ok .pure 10 .inBuf 9 _ (by simp [h2iNat, h2iLt])]
          simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, h2iNat, hin (2 * i) (by omega)]
        rw [hL1]; dsimp only
        simp only [evalIRStmt_add, IRState.setSlot_ne _ _ _ _ (by decide : (9 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 9),
          IRState.setSlot_same, hs2, h2i1Eq]
        have hL2 : evalIRStmt .pure (.loadWord 11 .inBuf 9)
            (((st.setSlot 9 (BitVec.ofNat 64 (2 * i))).setSlot 10 (enc.getD (2 * i) 0#64)).setSlot 9 (BitVec.ofNat 64 (2 * i + 1))) =
            .cont ((((st.setSlot 9 (BitVec.ofNat 64 (2 * i))).setSlot 10 (enc.getD (2 * i) 0#64)).setSlot 9 (BitVec.ofNat 64 (2 * i + 1))).setSlot 11 (enc.getD (2 * i + 1) 0#64)) := by
          rw [evalIRStmt_loadWord_ok .pure 11 .inBuf 9 _ (by simp [h2i1Nat, h2i1Lt])]
          simp only [IRState.readBuf, ir_inMem_setSlot, IRState.setSlot_same, h2i1Nat, hin (2 * i + 1) (by omega)]
        rw [hL2]; dsimp only
        simp only [evalIRStmt_add, evalIRStmt_ult, evalIRStmt_uge, evalIRStmt_bitAnd, evalIRStmt_select,
          IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 5),
          IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (11 : Slot) ≠ 5),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 6),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 5),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 6),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 5),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 4),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 6),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 5),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 4),
          IRState.setSlot_ne _ _ _ _ (by decide : (5 : Slot) ≠ 6),
          IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 4),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 6),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 5),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 9),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 13),
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
          hs5, hs6, hs4, hs2, hs3, hs7, hlt, ↓reduceIte,
          hArSumAdd, hValSumAdd, hNext4, hUltN, hUge, hAnd01]
        refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => by simp [hin k hk], by simp [heff]⟩
        · simp [hs1]
        · simp [hs2]
        · simp [hs3]
        · simp
        · simp
        · simp
        · simp only [IRState.setSlot_same]
          by_cases hlt1 : i + 1 < n
          · simp only [hlt1, decide_true, ↓reduceIte, bne_self_eq_false]
            rw [treePrefixesOk_succ enc (i + 1) (by omega)]
            rfl
          · have heqN : i + 1 = n := by omega
            simp [hlt1, heqN]
        · simp only [IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 7),
            IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 13),
            IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 12),
            IRState.setSlot_same]
          by_cases hlt1 : i + 1 < n <;> simp [hlt1]
      obtain ⟨st1, hbody, h1, h2, h3, h4, h5, h6, h7, h8, hin1, heff1⟩ := hStep
      rw [hbody]
      exact ih (i + 1) st1 (by omega) (by omega) h1 h2 h3 h4 h5 h6 h7 h8 hin1 heff1
    · have hi : i = n := by omega
      subst hi
      have hc : (st.slots 8 != 0#64) = false := by simp [hs8]
      exact ⟨st, evalWhile_false .pure (fuel + 1) 8 treeFoldCanonBody st hc, hs1, hs2, hs3, hs5, hs6, by simpa using hs7, heff⟩

/-- **Target-Independent Canonical Theorem #3 (`treeFoldCanonIR_correct`)**. -/
theorem treeFoldCanonIR_correct (enc : List U64) (n : Nat)
    (hlen : enc.length = 2 * n) (hnLo : 1 ≤ n) (hnHi : n ≤ TREE_MAX_NODES)
    (hAr : ∀ i < n, (enc.getD (2 * i) 0#64).toNat ≤ 32)
    (hVal : ∀ i < n, (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000) :
    ∃ res,
      evalIRProg treeFoldCanonIR (IRInput.ofPureArray enc) = some res ∧
      res.status = 1#64 ∧
      res.reply = (if treeValidPreorder enc then BitVec.ofNat 64 (1 + treeValSum enc n) else 0#64) ∧
      res.effects = [] := by
  have hshr : BitVec.ushiftRight (BitVec.ofNat 64 enc.length) ((1#64 : U64).toNat % 64) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [show ((1#64 : U64).toNat % 64) = 1 from by decide]
    change ((BitVec.ofNat 64 enc.length) >>> 1).toNat = (BitVec.ofNat 64 n).toNat
    rw [BitVec.toNat_ushiftRight, bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega),
        bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega), Nat.shiftRight_eq_div_pow]
    omega
  have hult0 : BitVec.ult 0#64 (BitVec.ofNat 64 n) = decide (0 < n) := by
    unfold BitVec.ult
    rw [show (0#64 : U64).toNat = 0 from rfl, bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega)]
  have h0ltN : 0 < n := by omega
  unfold evalIRProg
  let s0 := initIRState (IRInput.ofPureArray enc)
  have hs0_0 : s0.slots 0 = BitVec.ofNat 64 enc.length := rfl
  simp only [treeFoldCanonIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst,
    evalIRStmt_shr, evalIRStmt_ult, evalIRStmt_whileLoop,
    IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 2),
    IRState.setSlot_ne _ _ _ _ (by decide : (0 : Slot) ≠ 1),
    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 6),
    IRState.setSlot_ne _ _ _ _ (by decide : (4 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 6),
    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 5),
    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 4),
    show initIRState (IRInput.ofPureArray enc) = s0 from rfl, hs0_0, hshr, hult0, h0ltN, decide_true, ↓reduceIte]
  let sInit : IRState :=
    ((((((((s0.setSlot 1 0#64).setSlot 2 1#64).setSlot
      3 (BitVec.ofNat 64 n)).setSlot 4 0#64).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 1#64).setSlot 8 1#64)
  have hpref1 : treePrefixesOk enc 1 = true := rfl
  obtain ⟨st', hwhile, hs1, hs2, hs3, hs5, hs6, hs7, heff⟩ :=
    treeFoldCanon_loop_spec enc n hlen hnLo hnHi hAr hVal TREE_MAX_NODES 0 sInit
      (by omega) (Nat.zero_le _)
      (by simp [sInit]) (by simp [sInit]) (by simp [sInit])
      (by simp [sInit]) (by simp [sInit, treeAritySum]) (by simp [sInit, treeValSum])
      (by simp [sInit, h0ltN, hpref1]) (by simp [sInit, h0ltN])
      (fun k hk => by simp [sInit, s0, initIRState, IRInput.ofPureArray]) rfl
  rw [show ((((((((s0.setSlot 1 0#64).setSlot 2 1#64).setSlot
      3 (BitVec.ofNat 64 n)).setSlot 4 0#64).setSlot 5 0#64).setSlot 6 0#64).setSlot 7 1#64).setSlot 8 1#64) = sInit from rfl, hwhile]
  dsimp only
  have hArB := treeAritySum_bound enc n hAr n (Nat.le_refl _)
  have hValB := treeValSum_bound enc n hVal n (Nat.le_refl _)
  have hAddAr : BitVec.ofNat 64 (treeAritySum enc n) + 1#64 = BitVec.ofNat 64 (treeAritySum enc n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold TREE_MAX_NODES at hnHi; omega
  have hEqN : (BitVec.ofNat 64 (treeAritySum enc n + 1) == BitVec.ofNat 64 n) =
      decide (treeAritySum enc n + 1 = n) := by
    by_cases h : treeAritySum enc n + 1 = n
    · simp [h]
    · have hne : BitVec.ofNat 64 (treeAritySum enc n + 1) ≠ BitVec.ofNat 64 n := by
        intro heq
        have ht := congrArg BitVec.toNat heq
        rw [bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega),
            bv64_toNat_ofNat_lt (by unfold TREE_MAX_NODES at hnHi; omega)] at ht
        exact h ht
      simp [h, beq_false_of_ne hne]
  have hAddVal : BitVec.ofNat 64 (treeValSum enc n) + 1#64 = BitVec.ofNat 64 (1 + treeValSum enc n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold TREE_MAX_NODES at hnHi; omega
  have hAnd01 : ∀ (a b : Bool),
      ((if a then (1#64 : U64) else 0#64) &&& (if b then 1#64 else 0#64)) =
        if (a && b) then 1#64 else 0#64 := fun a b => by cases a <;> cases b <;> rfl
  simp only [evalIRStmt_add, evalIRStmt_eq, evalIRStmt_bitAnd, evalIRStmt_select, evalIRStmt_returnOk,
    IRState.setSlot_same,
    IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 12),
    IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 14),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 7),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 13),
    IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 12),
    hs1, hs2, hs3, hs5, hs6, hs7, hAddAr, hEqN, hAddVal, hAnd01]
  refine ⟨_, rfl, rfl, ?_, heff⟩
  have hvalid : treeValidPreorder enc = (treePrefixesOk enc n && decide (treeAritySum enc n + 1 = n)) := by
    unfold treeValidPreorder
    rw [show enc.length / 2 = n by omega, Bool.and_comm]
  rw [hvalid]
  cases h : (treePrefixesOk enc n && decide (treeAritySum enc n + 1 = n)) <;> simp

theorem extract_tree_fold_dom (enc : List U64) (hLo : 2 ≤ enc.length) (hHi : enc.length ≤ 64)
    (hDom : evalProp [] [("enc", .seq (enc.map wordToCanonVal))] []
      (match treeFoldCanonBehavior with | .pure p => p.dom | _ => .boolLit false)) :
    ∃ n, enc.length = 2 * n ∧ 1 ≤ n ∧ n ≤ TREE_MAX_NODES ∧
      (∀ i < n, (enc.getD (2 * i) 0#64).toNat ≤ 32) ∧
      (∀ i < n, (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000) := by
  unfold evalProp at hDom
  rw [show CANON_EVAL_FUEL = 256 from rfl] at hDom
  dsimp only [treeFoldCanonBehavior] at hDom
  let vals := enc.map wordToCanonVal
  let env : CanonEnv := [("enc", .seq vals)]
  have hLenE : ∀ f, WrelaCore.Core.Canonical.evalExpr (f + 2) [] env [] (.call "len" [.var "enc"]) = some (.u64 enc.length) := by
    intro f; rw [eval_len_var f [] env [] "enc" vals rfl]; simp [vals]
  have hMod : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.binOp .eq (.binOp .mod (.call "len" [.var "enc"]) (.u64Lit 2)) (.u64Lit 0)) =
      some (.bool (enc.length % 2 == 0)) := by
    have hm : WrelaCore.Core.Canonical.evalExpr 254 [] env [] (.binOp .mod (.call "len" [.var "enc"]) (.u64Lit 2)) =
        some (.u64 (enc.length % 2)) := by
      rw [eval_binOp_step 253 [] env [] .mod _ _ _ _ (hLenE 251) rfl]; rfl
    rw [eval_binOp_step 254 [] env [] .eq _ _ _ _ hm rfl]; rfl
  have hDiv : WrelaCore.Core.Canonical.evalExpr 254 [] env [] (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2)) =
      some (.u64 (enc.length / 2)) := by
    rw [eval_binOp_step 253 [] env [] .div _ _ _ _ (hLenE 251) rfl]; rfl
  have hQ : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.quant .forallQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
        (.binOp .and
          (.binOp .le (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i"))) (.u64Lit 32))
          (.binOp .le (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1))) (.u64Lit 1000000)))) =
      some (.bool (((List.range (enc.length / 2)).map (fun k => 0 + k)).all
        (fun i => decide ((enc.getD (2 * i) 0#64).toNat ≤ 32 ∧ (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000)))) := by
    have hq := eval_quant_forall_eq 254 [] env [] "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2)) _ 0 (enc.length / 2)
      (fun i => decide ((enc.getD (2 * i) 0#64).toNat ≤ 32 ∧ (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000))
      rfl hDiv (Nat.zero_le _) (by unfold CANON_MAX_LIST_LEN; omega)
      (by
        intro k hk
        simp only [Nat.zero_add]
        let envI := envBind env "i" (.u64 k)
        have h2kR : u64InRange (2 * k) = true := by unfold u64InRange; simp; omega
        have h2k1R : u64InRange (2 * k + 1) = true := by unfold u64InRange; simp; omega
        have hMul : ∀ f, WrelaCore.Core.Canonical.evalExpr (f + 2) [] envI [] (.binOp .mul (.u64Lit 2) (.var "i")) = some (.u64 (2 * k)) := by
          intro f; rw [eval_binOp_step (f + 1) [] envI [] .mul (.u64Lit 2) (.var "i") (.u64 2) (.u64 k) rfl rfl]
          simp [evalBinOp, h2kR]
        have hAdd : WrelaCore.Core.Canonical.evalExpr 251 [] envI [] (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1)) =
            some (.u64 (2 * k + 1)) := by
          rw [eval_binOp_step 250 [] envI [] .add _ _ _ _ (hMul 248) rfl]
          simp [evalBinOp, h2k1R]
        have hIdx0 : WrelaCore.Core.Canonical.evalExpr 252 [] envI [] (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i"))) =
            some (.u64 (enc.getD (2 * k) 0#64).toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "enc") _ vals (2 * k) rfl (hMul 249)]
          simp [vals, List.getElem?_eq_getElem (show 2 * k < enc.length by omega), wordToCanonVal,
            list_getD_eq_getElem enc 0#64 (show 2 * k < enc.length by omega)]
        have hIdx1 : WrelaCore.Core.Canonical.evalExpr 252 [] envI [] (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1))) =
            some (.u64 (enc.getD (2 * k + 1) 0#64).toNat) := by
          rw [eval_index_step 251 [] envI [] (.var "enc") _ vals (2 * k + 1) rfl hAdd]
          simp [vals, List.getElem?_eq_getElem (show 2 * k + 1 < enc.length by omega), wordToCanonVal,
            list_getD_eq_getElem enc 0#64 (show 2 * k + 1 < enc.length by omega)]
        have hL : WrelaCore.Core.Canonical.evalExpr 253 [] envI []
            (.binOp .le (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i"))) (.u64Lit 32)) =
            some (.bool (decide ((enc.getD (2 * k) 0#64).toNat ≤ 32))) := by
          rw [eval_binOp_step 252 [] envI [] .le _ _ _ _ hIdx0 rfl]; rfl
        have hR : WrelaCore.Core.Canonical.evalExpr 253 [] envI []
            (.binOp .le (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1))) (.u64Lit 1000000)) =
            some (.bool (decide ((enc.getD (2 * k + 1) 0#64).toNat ≤ 1000000))) := by
          rw [eval_binOp_step 252 [] envI [] .le _ _ _ _ hIdx1 (eval_u64Lit 251 [] envI [] 1000000 (by decide))]; rfl
        rw [eval_binOp_step 253 [] envI [] .and _ _ _ _ hL hR]; simp [evalBinOp])
    simpa using hq
  rw [eval_binOp_step 255 [] env [] .and _ _ _ _ hMod hQ] at hDom
  simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hDom
  refine ⟨enc.length / 2, by omega, by omega, by unfold TREE_MAX_NODES; omega, ?_, ?_⟩
  · intro i hi
    exact (hDom.2 i (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by omega⟩)).1
  · intro i hi
    exact (hDom.2 i (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by omega⟩)).2

theorem eval_tree_fold_canon_ensure (enc : List U64) (n : Nat)
    (hlen : enc.length = 2 * n) (hnLo : 1 ≤ n) (hnHi : n ≤ TREE_MAX_NODES)
    (hAr : ∀ i < n, (enc.getD (2 * i) 0#64).toNat ≤ 32)
    (hVal : ∀ i < n, (enc.getD (2 * i + 1) 0#64).toNat ≤ 1000000) :
    let resNat := if treeValidPreorder enc then 1 + treeValSum enc n else 0
    let env := envBind [("enc", .seq (enc.map wordToCanonVal))] "result" (.u64 resNat)
    evalProp [] env []
      (match treeFoldCanonBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  intro resNat env
  let vals := enc.map wordToCanonVal
  have hLenE : ∀ f (e : CanonEnv), envLookup e "enc" = some (.seq vals) →
      WrelaCore.Core.Canonical.evalExpr (f + 2) [] e [] (.call "len" [.var "enc"]) = some (.u64 enc.length) := by
    intro f e he; rw [eval_len_var f [] e [] "enc" vals he]; simp [vals]
  have hDivE : ∀ f (e : CanonEnv), envLookup e "enc" = some (.seq vals) →
      WrelaCore.Core.Canonical.evalExpr (f + 3) [] e [] (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2)) = some (.u64 n) := by
    intro f e he
    rw [eval_binOp_step (f + 2) [] e [] .div _ _ _ _ (hLenE f e he) rfl]
    simp only [evalBinOp, hlen, show (2 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    congr 2; omega
  have hSumAr : ∀ f (e : CanonEnv) (m : Nat), m ≤ n → envLookup e "enc" = some (.seq vals) →
      ∀ hiE, WrelaCore.Core.Canonical.evalExpr (f + 3) [] e [] hiE = some (.u64 m) →
      WrelaCore.Core.Canonical.evalExpr (f + 4) [] e []
        (.quant .sumQ "j" (.u64Lit 0) hiE (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "j")))) =
        some (.u64 (treeAritySum enc m)) := by
    intro f e m hm he hiE hhi
    have hArB := treeAritySum_bound enc n hAr m hm
    have hmap : (((List.range (m - 0)).map (fun k => 0 + k)).map (fun j => (enc.getD (2 * j) 0#64).toNat)).sum =
        treeAritySum enc m := by
      unfold treeAritySum; simp [Nat.zero_add]
    rw [← hmap]
    exact eval_quant_sum_eq (f + 3) [] e [] "j" (.u64Lit 0) hiE _ 0 m
      (fun j => (enc.getD (2 * j) 0#64).toNat) rfl hhi (Nat.zero_le _)
      (by unfold CANON_MAX_LIST_LEN; unfold TREE_MAX_NODES at hnHi; omega)
      (by rw [hmap]; unfold TREE_MAX_NODES at hnHi; omega)
      (by
        intro k hk
        simp only [Nat.zero_add]
        let eJ := envBind e "j" (.u64 k)
        have heJ : envLookup eJ "enc" = some (.seq vals) := by simp [eJ, envBind, envLookup, he]
        have h2kR : u64InRange (2 * k) = true := by unfold u64InRange; simp; unfold TREE_MAX_NODES at hnHi; omega
        have hMul : WrelaCore.Core.Canonical.evalExpr (f + 2) [] eJ [] (.binOp .mul (.u64Lit 2) (.var "j")) = some (.u64 (2 * k)) := by
          rw [eval_binOp_step (f + 1) [] eJ [] .mul (.u64Lit 2) (.var "j") (.u64 2) (.u64 k) rfl rfl]
          simp [evalBinOp, h2kR]
        rw [eval_index_step (f + 2) [] eJ [] (.var "enc") _ vals (2 * k) (by simp [WrelaCore.Core.Canonical.evalExpr, heJ]) hMul]
        simp [vals, List.getElem?_eq_getElem (show 2 * k < enc.length by omega), wordToCanonVal,
          list_getD_eq_getElem enc 0#64 (show 2 * k < enc.length by omega)])
  have hSumArI : WrelaCore.Core.Canonical.evalExpr 251 [] env []
      (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
        (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i")))) =
      some (.u64 (treeAritySum enc n)) := by
    have hArB := treeAritySum_bound enc n hAr n (Nat.le_refl _)
    have hmap : (((List.range (n - 0)).map (fun k => 0 + k)).map (fun j => (enc.getD (2 * j) 0#64).toNat)).sum =
        treeAritySum enc n := by unfold treeAritySum; simp [Nat.zero_add]
    rw [← hmap]
    exact eval_quant_sum_eq 250 [] env [] "i" (.u64Lit 0) _ _ 0 n
      (fun j => (enc.getD (2 * j) 0#64).toNat) rfl (hDivE 247 env rfl) (Nat.zero_le _)
      (by unfold CANON_MAX_LIST_LEN; unfold TREE_MAX_NODES at hnHi; omega)
      (by rw [hmap]; unfold TREE_MAX_NODES at hnHi; omega)
      (by
        intro k hk; simp only [Nat.zero_add]
        let eI := envBind env "i" (.u64 k)
        have h2kR : u64InRange (2 * k) = true := by unfold u64InRange; simp; unfold TREE_MAX_NODES at hnHi; omega
        have hMul : WrelaCore.Core.Canonical.evalExpr 249 [] eI [] (.binOp .mul (.u64Lit 2) (.var "i")) = some (.u64 (2 * k)) := by
          rw [eval_binOp_step 248 [] eI [] .mul (.u64Lit 2) (.var "i") (.u64 2) (.u64 k) rfl rfl]
          simp [evalBinOp, h2kR]
        rw [eval_index_step 249 [] eI [] (.var "enc") _ vals (2 * k) rfl hMul]
        simp [vals, List.getElem?_eq_getElem (show 2 * k < enc.length by omega), wordToCanonVal,
          list_getD_eq_getElem enc 0#64 (show 2 * k < enc.length by omega)])
  have hArB := treeAritySum_bound enc n hAr n (Nat.le_refl _)
  have hBal : WrelaCore.Core.Canonical.evalExpr 253 [] env []
      (.binOp .eq
        (.binOp .add (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
          (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i")))) (.u64Lit 1))
        (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))) =
      some (.bool (decide (treeAritySum enc n + 1 = n))) := by
    have hadd : WrelaCore.Core.Canonical.evalExpr 252 [] env []
        (.binOp .add (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
          (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i")))) (.u64Lit 1)) =
        some (.u64 (treeAritySum enc n + 1)) := by
      rw [eval_binOp_step 251 [] env [] .add _ _ _ _ hSumArI rfl]
      have hrg : u64InRange (treeAritySum enc n + 1) = true := by
        unfold u64InRange; simp; unfold TREE_MAX_NODES at hnHi; omega
      simp [evalBinOp, hrg]
    rw [eval_binOp_step 252 [] env [] .eq _ _ _ _ hadd (hDivE 249 env rfl)]
    simp only [evalBinOp, evalValEq]
    by_cases heq : treeAritySum enc n + 1 = n
    · simp [heq]
    · simp [heq, beq_false_of_ne heq]
  have hPref : WrelaCore.Core.Canonical.evalExpr 253 [] env []
      (.quant .forallQ "k" (.u64Lit 1) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
        (.binOp .ge (.quant .sumQ "j" (.u64Lit 0) (.var "k")
          (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "j")))) (.var "k"))) =
      some (.bool (treePrefixesOk enc n)) := by
    unfold treePrefixesOk
    exact eval_quant_forall_eq 252 [] env [] "k" (.u64Lit 1) _ _ 1 n
      (fun k => decide (treeAritySum enc k ≥ k)) rfl (hDivE 249 env rfl) hnLo
      (by unfold CANON_MAX_LIST_LEN; unfold TREE_MAX_NODES at hnHi; omega)
      (by
        intro d hd
        let k := 1 + d
        let eK := envBind env "k" (.u64 k)
        have hSumK := hSumAr 247 eK k (by omega) rfl (.var "k") rfl
        rw [eval_binOp_step 251 [] eK [] .ge _ _ _ _ hSumK rfl]; rfl)
  have hCond : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.binOp .and
        (.binOp .eq
          (.binOp .add (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
            (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i")))) (.u64Lit 1))
          (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2)))
        (.quant .forallQ "k" (.u64Lit 1) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
          (.binOp .ge (.quant .sumQ "j" (.u64Lit 0) (.var "k")
            (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "j")))) (.var "k")))) =
      some (.bool (treeValidPreorder enc)) := by
    rw [eval_binOp_step 253 [] env [] .and _ _ _ _ hBal hPref]
    unfold treeValidPreorder; rw [show enc.length / 2 = n by omega]; rfl
  have hSumVal : WrelaCore.Core.Canonical.evalExpr 253 [] env []
      (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
        (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1)))) =
      some (.u64 (treeValSum enc n)) := by
    have hValB := treeValSum_bound enc n hVal n (Nat.le_refl _)
    have hmap : (((List.range (n - 0)).map (fun k => 0 + k)).map (fun j => (enc.getD (2 * j + 1) 0#64).toNat)).sum =
        treeValSum enc n := by unfold treeValSum; simp [Nat.zero_add]
    rw [← hmap]
    exact eval_quant_sum_eq 252 [] env [] "i" (.u64Lit 0) _ _ 0 n
      (fun j => (enc.getD (2 * j + 1) 0#64).toNat) rfl (hDivE 249 env rfl) (Nat.zero_le _)
      (by unfold CANON_MAX_LIST_LEN; unfold TREE_MAX_NODES at hnHi; omega)
      (by rw [hmap]; unfold TREE_MAX_NODES at hnHi; omega)
      (by
        intro k hk; simp only [Nat.zero_add]
        let eI := envBind env "i" (.u64 k)
        have h2kR : u64InRange (2 * k) = true := by unfold u64InRange; simp; unfold TREE_MAX_NODES at hnHi; omega
        have h2k1R : u64InRange (2 * k + 1) = true := by unfold u64InRange; simp; unfold TREE_MAX_NODES at hnHi; omega
        have hMul : WrelaCore.Core.Canonical.evalExpr 250 [] eI [] (.binOp .mul (.u64Lit 2) (.var "i")) = some (.u64 (2 * k)) := by
          rw [eval_binOp_step 249 [] eI [] .mul (.u64Lit 2) (.var "i") (.u64 2) (.u64 k) rfl rfl]
          simp [evalBinOp, h2kR]
        have hAdd : WrelaCore.Core.Canonical.evalExpr 251 [] eI [] (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1)) =
            some (.u64 (2 * k + 1)) := by
          rw [eval_binOp_step 250 [] eI [] .add _ _ _ _ hMul rfl]; simp [evalBinOp, h2k1R]
        rw [eval_index_step 251 [] eI [] (.var "enc") _ vals (2 * k + 1) rfl hAdd]
        simp [vals, List.getElem?_eq_getElem (show 2 * k + 1 < enc.length by omega), wordToCanonVal,
          list_getD_eq_getElem enc 0#64 (show 2 * k + 1 < enc.length by omega)])
  have hValB := treeValSum_bound enc n hVal n (Nat.le_refl _)
  have hThen : WrelaCore.Core.Canonical.evalExpr 254 [] env []
      (.binOp .add (.u64Lit 1)
        (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
          (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1))))) =
      some (.u64 (1 + treeValSum enc n)) := by
    rw [eval_binOp_step 253 [] env [] .add (.u64Lit 1) _ (.u64 1) (.u64 (treeValSum enc n)) rfl hSumVal]
    have hrg : u64InRange (1 + treeValSum enc n) = true := by
      unfold u64InRange; simp; unfold TREE_MAX_NODES at hnHi; omega
    simp [evalBinOp, hrg]
  unfold evalProp
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  dsimp only [treeFoldCanonBehavior]
  have hIf : WrelaCore.Core.Canonical.evalExpr 255 [] env []
      (.ifE
        (.binOp .and
          (.binOp .eq
            (.binOp .add (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
              (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "i")))) (.u64Lit 1))
            (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2)))
          (.quant .forallQ "k" (.u64Lit 1) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
            (.binOp .ge (.quant .sumQ "j" (.u64Lit 0) (.var "k")
              (.index (.var "enc") (.binOp .mul (.u64Lit 2) (.var "j")))) (.var "k"))))
        (.binOp .add (.u64Lit 1)
          (.quant .sumQ "i" (.u64Lit 0) (.binOp .div (.call "len" [.var "enc"]) (.u64Lit 2))
            (.index (.var "enc") (.binOp .add (.binOp .mul (.u64Lit 2) (.var "i")) (.u64Lit 1)))))
        (.u64Lit 0)) = some (.u64 resNat) := by
    rw [eval_ifE_step 254 [] env [] _ _ _ _ hCond]
    cases hv : treeValidPreorder enc
    · simp [resNat, hv, WrelaCore.Core.Canonical.evalExpr, u64InRange]
    · simpa [resNat, hv] using hThen
  rw [eval_binOp_step 255 [] env [] .eq (.var "result") _ (.u64 resNat) (.u64 resNat) rfl hIf]
  simp [evalBinOp, evalValEq]

theorem treeFoldCanon_nonVacuous : NonVacuous treeFoldCanonBehavior := by
  refine ⟨⟨[], rfl⟩,
    ⟨[], ("tree_fold", [.seq [.u64 0, .u64 42]]), [], .u64 43, [],
      ⟨[], rfl, ReachableFrom.refl []⟩,
      ⟨rfl, [("enc", .seq [.u64 0, .u64 42])], rfl, rfl⟩,
      ⟨rfl, [("enc", .seq [.u64 0, .u64 42])], rfl, rfl⟩,
      ⟨rfl, rfl, rfl, [("enc", .seq [.u64 0, .u64 42])], rfl, rfl, rfl⟩⟩,
    ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ============================================================================
    4. Canonical Family #4: `keyed_running_sum`
    ============================================================================ -/

def KEYED_SUM_CAP : Nat := 1000000000000
def KEYED_DELTA_CAP : Nat := 1000000000

private def keyedLookupExpr (prefixFn : String → CanonExpr) (keyVar : String) : CanonExpr :=
  .ifE (.binOp .eq (.var keyVar) (.u64Lit 0)) (prefixFn "sum0")
    (.ifE (.binOp .eq (.var keyVar) (.u64Lit 1)) (prefixFn "sum1")
      (.ifE (.binOp .eq (.var keyVar) (.u64Lit 2)) (prefixFn "sum2")
        (.ifE (.binOp .eq (.var keyVar) (.u64Lit 3)) (prefixFn "sum3")
          (.ifE (.binOp .eq (.var keyVar) (.u64Lit 4)) (prefixFn "sum4")
            (.ifE (.binOp .eq (.var keyVar) (.u64Lit 5)) (prefixFn "sum5")
              (.ifE (.binOp .eq (.var keyVar) (.u64Lit 6)) (prefixFn "sum6")
                (prefixFn "sum7")))))))

private def keyedAcceptCapExpr : CanonExpr :=
  .ifE (.binOp .eq (.var "key") (.u64Lit 0)) (.binOp .le (.binOp .add (.var "sum0") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
    (.ifE (.binOp .eq (.var "key") (.u64Lit 1)) (.binOp .le (.binOp .add (.var "sum1") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
      (.ifE (.binOp .eq (.var "key") (.u64Lit 2)) (.binOp .le (.binOp .add (.var "sum2") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
        (.ifE (.binOp .eq (.var "key") (.u64Lit 3)) (.binOp .le (.binOp .add (.var "sum3") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
          (.ifE (.binOp .eq (.var "key") (.u64Lit 4)) (.binOp .le (.binOp .add (.var "sum4") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
            (.ifE (.binOp .eq (.var "key") (.u64Lit 5)) (.binOp .le (.binOp .add (.var "sum5") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
              (.ifE (.binOp .eq (.var "key") (.u64Lit 6)) (.binOp .le (.binOp .add (.var "sum6") (.var "delta")) (.u64Lit KEYED_SUM_CAP))
                (.binOp .le (.binOp .add (.var "sum7") (.var "delta")) (.u64Lit KEYED_SUM_CAP))))))))

def keyedApplyHandler : CanonHandler :=
  { name := "apply_delta"
    params := [{ name := "key", ty := .u64 }, { name := "delta", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .binOp .le (.var "delta") (.u64Lit KEYED_DELTA_CAP)
    accept := .binOp .and (.binOp .lt (.var "key") (.u64Lit 8)) keyedAcceptCapExpr
    changes := ["sum0", "sum1", "sum2", "sum3", "sum4", "sum5", "sum6", "sum7"]
    emits := []
    ensure := .binOp .and
      (.binOp .eq (.var "result") (keyedLookupExpr CanonExpr.next "key"))
      (.binOp .and (.binOp .eq (.next "sum0") (.binOp .add (.old "sum0") (.ifE (.binOp .eq (.var "key") (.u64Lit 0)) (.var "delta") (.u64Lit 0))))
        (.binOp .and (.binOp .eq (.next "sum1") (.binOp .add (.old "sum1") (.ifE (.binOp .eq (.var "key") (.u64Lit 1)) (.var "delta") (.u64Lit 0))))
          (.binOp .and (.binOp .eq (.next "sum2") (.binOp .add (.old "sum2") (.ifE (.binOp .eq (.var "key") (.u64Lit 2)) (.var "delta") (.u64Lit 0))))
            (.binOp .and (.binOp .eq (.next "sum3") (.binOp .add (.old "sum3") (.ifE (.binOp .eq (.var "key") (.u64Lit 3)) (.var "delta") (.u64Lit 0))))
              (.binOp .and (.binOp .eq (.next "sum4") (.binOp .add (.old "sum4") (.ifE (.binOp .eq (.var "key") (.u64Lit 4)) (.var "delta") (.u64Lit 0))))
                (.binOp .and (.binOp .eq (.next "sum5") (.binOp .add (.old "sum5") (.ifE (.binOp .eq (.var "key") (.u64Lit 5)) (.var "delta") (.u64Lit 0))))
                  (.binOp .and (.binOp .eq (.next "sum6") (.binOp .add (.old "sum6") (.ifE (.binOp .eq (.var "key") (.u64Lit 6)) (.var "delta") (.u64Lit 0))))
                    (.binOp .eq (.next "sum7") (.binOp .add (.old "sum7") (.ifE (.binOp .eq (.var "key") (.u64Lit 7)) (.var "delta") (.u64Lit 0))))))))))) }

def keyedQueryHandler : CanonHandler :=
  { name := "query"
    params := [{ name := "key", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .lt (.var "key") (.u64Lit 8)
    changes := []
    emits := []
    ensure := .binOp .eq (.var "result") (keyedLookupExpr CanonExpr.old "key") }

def keyedInvExpr : CanonExpr :=
  .binOp .and (.binOp .le (.var "sum0") (.u64Lit KEYED_SUM_CAP))
    (.binOp .and (.binOp .le (.var "sum1") (.u64Lit KEYED_SUM_CAP))
      (.binOp .and (.binOp .le (.var "sum2") (.u64Lit KEYED_SUM_CAP))
        (.binOp .and (.binOp .le (.var "sum3") (.u64Lit KEYED_SUM_CAP))
          (.binOp .and (.binOp .le (.var "sum4") (.u64Lit KEYED_SUM_CAP))
            (.binOp .and (.binOp .le (.var "sum5") (.u64Lit KEYED_SUM_CAP))
              (.binOp .and (.binOp .le (.var "sum6") (.u64Lit KEYED_SUM_CAP))
                (.binOp .le (.var "sum7") (.u64Lit KEYED_SUM_CAP))))))))

def keyedRunningSumCanonBehavior : CanonBehavior :=
  .transition
    { name := "keyed_running_sum"
      states :=
        [ { durability := .durable, name := "sum0", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum1", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum2", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum3", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum4", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum5", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum6", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "sum7", ty := .u64, initExpr := .u64Lit 0 } ]
      handlers := [keyedApplyHandler, keyedQueryHandler]
      invariants := [keyedInvExpr]
      conserves := []
      releases := [] }

private noncomputable def keyedCanonCopyBody : IRStmt :=
  .seqList
    [ .loadWord 10 .inBuf 8
    , .storeWord .outBuf 8 10
    , .assignBinOp 8 .add 8 6
    , .assignBinOp 9 .ult 8 7
    ]

/-- Canonical 8-key stateful running-sum IR program (`cmd 0 = apply_delta(key, delta)`,
    `cmd 1 = query(key)`). -/
noncomputable def keyedRunningSumCanonIR : IRProg where
  name       := "keyed_running_sum"
  mode       := .machine
  outWords   := DBSP_KEYS
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 1#64
    , .assignConst 7 8#64
    , .assignConst 8 0#64
    , .assignBinOp 9 .ult 8 7
    , .whileLoop DBSP_KEYS 9 keyedCanonCopyBody
    , .assignBinOp 11 .eq 1 5
    , .ifThenElse 11
        (.seqList
          [ .assignBinOp 12 .ult 2 7
          , .ifThenElse 12
              (.seqList
                [ .loadWord 10 .inBuf 2
                , .assignBinOp 13 .add 10 3
                , .assignBinOp 14 .uge 13 10
                , .assignConst 15 (BitVec.ofNat 64 KEYED_SUM_CAP)
                , .assignBinOp 12 .ule 13 15
                , .assignBinOp 14 .bitAnd 14 12
                , .ifThenElse 14
                    (.seqList [ .storeWord .outBuf 2 13, .returnOk 13 ])
                    (.returnReject 6)
                ])
              (.returnReject 6)
          ])
        (.seqList
          [ .assignBinOp 11 .eq 1 6
          , .ifThenElse 11
              (.seqList
                [ .assignBinOp 12 .ult 2 7
                , .ifThenElse 12
                    (.seqList [ .loadWord 10 .inBuf 2, .returnOk 10 ])
                    (.returnReject 6)
                ])
              (.seqList [ .assignConst 12 2#64, .returnReject 12 ])
          ])
    ]

theorem keyedRunningSumCanonIR_wf : keyedRunningSumCanonIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

private theorem keyedCanon_copy_loop (st0 : List U64) :
    ∀ (fuel i : Nat) (st : IRState),
      DBSP_KEYS - i ≤ fuel →
      i ≤ DBSP_KEYS →
      st.slots 1 = st.slots 1 →
      st.slots 5 = 0#64 → st.slots 6 = 1#64 → st.slots 7 = 8#64 →
      st.slots 8 = BitVec.ofNat 64 i →
      st.slots 9 = (if i < DBSP_KEYS then 1#64 else 0#64) →
      (∀ k, k < DBSP_KEYS → st.inMem k = st0.getD k 0#64) →
      (∀ k, k < i → st.outMem k = st0.getD k 0#64) →
      st.effects = [] →
      ∃ st',
        evalWhileFuel (evalIRStmt .machine keyedCanonCopyBody) fuel 9 st = .cont st' ∧
        st'.slots 1 = st.slots 1 ∧ st'.slots 2 = st.slots 2 ∧ st'.slots 3 = st.slots 3 ∧
        st'.slots 5 = 0#64 ∧ st'.slots 6 = 1#64 ∧ st'.slots 7 = 8#64 ∧
        (∀ k, k < DBSP_KEYS → st'.inMem k = st0.getD k 0#64) ∧
        (∀ k, k < DBSP_KEYS → st'.outMem k = st0.getD k 0#64) ∧
        st'.effects = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro i st hrem hle _ hs5 hs6 hs7 _ hs9 hin hout heff
    have hi : i = DBSP_KEYS := by omega
    subst hi
    exact ⟨st, evalWhile_false .machine 0 9 keyedCanonCopyBody st (by simp [hs9]),
      rfl, rfl, rfl, hs5, hs6, hs7, hin, hout, heff⟩
  | succ fuel ih =>
    intro i st hrem hle _ hs5 hs6 hs7 hs8 hs9 hin hout heff
    by_cases hlt : i < DBSP_KEYS
    · rw [evalWhile_true_succ .machine fuel 9 keyedCanonCopyBody st (by simp [hs9, hlt])]
      have h8Nat : (st.slots 8).toNat = i := by
        rw [hs8]; exact bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hlt; omega)
      have h8Lt : (st.slots 8).toNat < MAX_ARRAY_LEN := by
        rw [h8Nat]; unfold DBSP_KEYS at hlt; unfold MAX_ARRAY_LEN; omega
      have hLoad : evalIRStmt .machine (.loadWord 10 .inBuf 8) st =
          .cont (st.setSlot 10 (st0.getD i 0#64)) := by
        rw [evalIRStmt_loadWord_ok .machine 10 .inBuf 8 st h8Lt]
        simp only [IRState.readBuf, h8Nat, hin i hlt]
      have hStore : evalIRStmt .machine (.storeWord .outBuf 8 10) (st.setSlot 10 (st0.getD i 0#64)) =
          .cont ((st.setSlot 10 (st0.getD i 0#64)).writeBuf .outBuf i (st0.getD i 0#64)) := by
        rw [evalIRStmt_storeWord_ok .machine .outBuf 8 10 _ (by simp [h8Lt])]
        simp [h8Nat]
      have hAdd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold DBSP_KEYS at hlt; omega
      have hUlt : BitVec.ult (BitVec.ofNat 64 (i + 1)) 8#64 = decide (i + 1 < DBSP_KEYS) := by
        unfold BitVec.ult; rw [bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hlt; omega)]; rfl
      let stNext := ((((st.setSlot 10 (st0.getD i 0#64)).writeBuf .outBuf i (st0.getD i 0#64)).setSlot
            8 (BitVec.ofNat 64 (i + 1))).setSlot 9 (if i + 1 < DBSP_KEYS then 1#64 else 0#64))
      have hBody : evalIRStmt .machine keyedCanonCopyBody st = .cont stNext := by
        simp only [keyedCanonCopyBody, IRStmt.seqList, evalIRStmt_seq, hLoad, hStore, evalIRStmt_add,
          evalIRStmt_ult, ir_slots_writeBuf, IRState.setSlot_same,
          IRState.setSlot_ne _ _ _ _ (by decide : (8 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 8),
          IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 10),
          hs8, hs6, hs7, hAdd, hUlt, stNext]
        by_cases h1 : i + 1 < DBSP_KEYS <;> simp [h1]
      rw [hBody]
      obtain ⟨st', hw, h1, h2, h3, h5, h6, h7, hin', hout', heff'⟩ :=
        ih (i + 1) stNext (by omega) (by omega) rfl
          (by simp [stNext, IRState.setSlot, IRState.writeBuf, hs5])
          (by simp [stNext, IRState.setSlot, IRState.writeBuf, hs6])
          (by simp [stNext, IRState.setSlot, IRState.writeBuf, hs7])
          (by simp [stNext, IRState.setSlot])
          (by simp [stNext, IRState.setSlot])
          (fun k hk => by simp [stNext, IRState.setSlot, IRState.writeBuf, hin k hk])
          (fun k hk => by
            simp only [stNext, ir_outMem_setSlot, IRState.writeBuf]
            by_cases hkeq : k = i
            · subst hkeq; simp
            · simp [hkeq, hout k (by omega)])
          (by simp [stNext, IRState.setSlot, IRState.writeBuf, heff])
      exact ⟨st', hw,
        by simpa [stNext, IRState.setSlot, IRState.writeBuf] using h1,
        by simpa [stNext, IRState.setSlot, IRState.writeBuf] using h2,
        by simpa [stNext, IRState.setSlot, IRState.writeBuf] using h3,
        h5, h6, h7, hin', hout', heff'⟩
    · have hi : i = DBSP_KEYS := by omega
      subst hi
      exact ⟨st, evalWhile_false .machine (fuel + 1) 9 keyedCanonCopyBody st (by simp [hs9]),
        rfl, rfl, rfl, hs5, hs6, hs7, hin, hout, heff⟩

/-- **Target-Independent Canonical Theorem #4a (`keyedRunningSumCanonIR_step_spec`)**. -/
theorem keyedRunningSumCanonIR_step_spec (st : List U64) (hlen : st.length = DBSP_KEYS)
    (cmd a0 a1 a2 : U64) :
    ∃ res,
      evalIRProg keyedRunningSumCanonIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      res.outWords.length = DBSP_KEYS ∧
      res.effects = [] ∧
      (cmd = 0#64 →
        if a0.toNat < DBSP_KEYS ∧
           (st.getD a0.toNat 0#64).toNat + a1.toNat < 2 ^ 64 ∧
           (st.getD a0.toNat 0#64).toNat + a1.toNat ≤ KEYED_SUM_CAP then
          res.status = 1#64 ∧
          res.reply = st.getD a0.toNat 0#64 + a1 ∧
          ∀ k, k < DBSP_KEYS →
            res.outWords.getD k 0#64 =
              if k = a0.toNat then st.getD k 0#64 + a1 else st.getD k 0#64
        else
          res.status = 0#64 ∧ res.outWords = st) ∧
      (cmd = 1#64 →
        if a0.toNat < DBSP_KEYS then
          res.status = 1#64 ∧ res.reply = st.getD a0.toNat 0#64 ∧ res.outWords = st
        else
          res.status = 0#64 ∧ res.outWords = st) := by
  unfold evalIRProg
  simp only [keyedRunningSumCanonIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst,
    evalIRStmt_ult, evalIRStmt_whileLoop]
  let s0 := initIRState (IRInput.ofMachine st cmd a0 a1 a2)
  let sInit := (((((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 8#64).setSlot 8 0#64).setSlot 9 1#64)
  obtain ⟨st1, hwhile, hs1, hs2, hs3, hs5, hs6, hs7, hin1, hout1, heff1⟩ :=
    keyedCanon_copy_loop st DBSP_KEYS 0 sInit (by decide) (Nat.zero_le _) rfl
      (by simp [sInit]) (by simp [sInit]) (by simp [sInit]) (by simp [sInit]) (by simp [sInit, DBSP_KEYS])
      (fun k hk => by simp [sInit, s0, initIRState, IRInput.ofMachine])
      (fun _ hk => by omega) rfl
  have hs1' : st1.slots 1 = cmd := by simpa [sInit, s0, initIRState, IRInput.ofMachine] using hs1
  have hs2' : st1.slots 2 = a0 := by simpa [sInit, s0, initIRState, IRInput.ofMachine] using hs2
  have hs3' : st1.slots 3 = a1 := by simpa [sInit, s0, initIRState, IRInput.ofMachine] using hs3
  have houtEqSt : readIROutWords st1 DBSP_KEYS = st := by
    apply List.ext_getElem
    · simp [readIROutWords, hlen]
    · intro k hk1 hk2
      simp only [readIROutWords, List.getElem_map, List.getElem_range]
      rw [hout1 k (by omega), list_getD_eq_getElem st 0#64 hk2]
  have hInitEq : (((((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 8#64).setSlot 8 0#64).setSlot 9
      (if BitVec.ult (((((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 8#64).setSlot 8 0#64).slots 8)
          (((((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 8#64).setSlot 8 0#64).slots 7) then 1#64 else 0#64)) = sInit := by
    simp [sInit]
  rw [show initIRState (IRInput.ofMachine st cmd a0 a1 a2) = s0 from rfl, hInitEq, hwhile]
  dsimp only
  simp only [evalIRStmt_eq, hs1', hs5]
  by_cases hc0 : cmd = 0#64
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [evalIRStmt_ifThenElse_true .machine 11 _ _ _ (by simp)]
    simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_ult,
      IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 11),
      IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11), hs2', hs7]
    have hlt8 : BitVec.ult a0 8#64 = decide (a0.toNat < DBSP_KEYS) := by
      unfold BitVec.ult DBSP_KEYS; simp
    rw [hlt8]
    by_cases hk : a0.toNat < DBSP_KEYS
    · simp only [hk, decide_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_true .machine 12 _ _ _ (by simp)]
      have hkArr : a0.toNat < MAX_ARRAY_LEN := by unfold DBSP_KEYS at hk; unfold MAX_ARRAY_LEN; omega
      have hLoad : evalIRStmt .machine (.loadWord 10 .inBuf 2)
          ((st1.setSlot 11 1#64).setSlot 12 1#64) =
          .cont (((st1.setSlot 11 1#64).setSlot 12 1#64).setSlot 10 (st.getD a0.toNat 0#64)) := by
        rw [evalIRStmt_loadWord_ok .machine 10 .inBuf 2 _ (by simp [hs2', hkArr])]
        simp only [IRState.readBuf, ir_inMem_setSlot,
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 11), hs2', hin1 a0.toNat hk]
      simp only [IRStmt.seqList, evalIRStmt_seq, hLoad, evalIRStmt_add, evalIRStmt_uge,
        evalIRStmt_assignConst, evalIRStmt_ule, evalIRStmt_bitAnd,
        IRState.setSlot_same,
        IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 10),
        IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (3 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (10 : Slot) ≠ 13),
        IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 15),
        IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 14),
        IRState.setSlot_ne _ _ _ _ (by decide : (14 : Slot) ≠ 12),
        IRState.setSlot_ne _ _ _ _ (by decide : (14 : Slot) ≠ 15),
        hs3']
      let oldV := st.getD a0.toNat 0#64
      let newV := oldV + a1
      have hNoWrap : (!BitVec.ult newV oldV) = decide (oldV.toNat + a1.toNat < 2 ^ 64) := by
        unfold BitVec.ult newV
        rw [BitVec.toNat_add]
        have ho := oldV.isLt; have ha := a1.isLt
        by_cases hw : oldV.toNat + a1.toNat < 2 ^ 64
        · rw [Nat.mod_eq_of_lt hw]
          have hnot : ¬ (oldV.toNat + a1.toNat < oldV.toNat) := by omega
          simp [hw, hnot]
        · have hmod : (oldV.toNat + a1.toNat) % 2 ^ 64 = oldV.toNat + a1.toNat - 2 ^ 64 := by
            have := Nat.mod_eq_sub_mod (show 2 ^ 64 ≤ oldV.toNat + a1.toNat by omega)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hltw : oldV.toNat + a1.toNat - 2 ^ 64 < oldV.toNat := by omega
          simp [hw, hltw]
      have hCapEq : (!BitVec.ult (BitVec.ofNat 64 KEYED_SUM_CAP) newV) = decide (newV.toNat ≤ KEYED_SUM_CAP) := by
        unfold BitVec.ult
        rw [bv64_toNat_ofNat_lt (by decide)]
        by_cases hc : newV.toNat ≤ KEYED_SUM_CAP
        · have hnot : ¬ (KEYED_SUM_CAP < newV.toNat) := by omega
          simp [hc, hnot]
        · have hltc : KEYED_SUM_CAP < newV.toNat := by omega
          simp [hc, hltc]
      have hAnd01 : ∀ (a b : Bool),
          ((if a then (1#64 : U64) else 0#64) &&& (if b then 1#64 else 0#64)) =
            if (a && b) then 1#64 else 0#64 := fun a b => by cases a <;> cases b <;> rfl
      rw [show st.getD a0.toNat 0#64 = oldV from rfl, show oldV + a1 = newV from rfl,
          hNoWrap, hCapEq, hAnd01]
      by_cases hOk : oldV.toNat + a1.toNat < 2 ^ 64 ∧ oldV.toNat + a1.toNat ≤ KEYED_SUM_CAP
      · have hNewNat : newV.toNat = oldV.toNat + a1.toNat := by
          unfold newV; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hOk.1]
        have hBoth : (decide (oldV.toNat + a1.toNat < 2 ^ 64) && decide (newV.toNat ≤ KEYED_SUM_CAP)) = true := by
          rw [hNewNat]; simp [hOk]
        rw [hBoth]
        rw [evalIRStmt_ifThenElse_true .machine 14 _ _ _ (by simp)]
        simp only [IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_storeWord_ok .machine .outBuf 2 13 _ (by simp [hs2', hkArr])]; dsimp only
        simp only [evalIRStmt_returnOk, ir_slots_writeBuf,
          IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 14),
          IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (13 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 14),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 15),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 13),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 10),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 11),
          IRState.setSlot_same, hs2']
        refine ⟨_, rfl, by simp [readIROutWords], by simp [heff1], fun _ => ?_, fun h => absurd h (by decide)⟩
        simp only [hOk.1, hOk.2, true_and, and_self, ↓reduceIte]
        intro k hkl
        rw [readIROutWords_getD _ DBSP_KEYS k hkl]
        simp only [IRState.writeBuf, ir_outMem_setSlot]
        by_cases hkeq : k = a0.toNat
        · subst hkeq; simp [newV, oldV]
        · simp [hkeq, hout1 k hkl]
      · have hBoth : (decide (oldV.toNat + a1.toNat < 2 ^ 64) && decide (newV.toNat ≤ KEYED_SUM_CAP)) = false := by
          by_cases hw : oldV.toNat + a1.toNat < 2 ^ 64
          · have hNewNat : newV.toNat = oldV.toNat + a1.toNat := by
              unfold newV; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hw]
            have hnc : ¬ (oldV.toNat + a1.toNat ≤ KEYED_SUM_CAP) := fun hc => hOk ⟨hw, hc⟩
            rw [hNewNat]; simp [hw, hnc]
          · simp [hw]
        rw [hBoth]
        rw [evalIRStmt_ifThenElse_false .machine 14 _ _ _ (by simp)]
        simp only [evalIRStmt_returnReject_machine]
        refine ⟨_, rfl, by simp [readIROutWords], by simp [heff1], fun _ => ?_, fun h => absurd h (by decide)⟩
        have hNot : ¬ (True ∧ oldV.toNat + a1.toNat < 2 ^ 64 ∧ oldV.toNat + a1.toNat ≤ KEYED_SUM_CAP) := by
          intro h; exact hOk ⟨h.2.1, h.2.2⟩
        simp only [hNot, ↓reduceIte]
        exact ⟨trivial, by simpa [readIROutWords] using houtEqSt⟩
    · simp only [hk, decide_false, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_false .machine 12 _ _ _ (by simp)]
      simp only [evalIRStmt_returnReject_machine]
      refine ⟨_, rfl, by simp [readIROutWords], by simp [heff1], fun _ => ?_, fun h => absurd h (by decide)⟩
      simp only [false_and, ↓reduceIte]
      exact ⟨trivial, by simpa [readIROutWords] using houtEqSt⟩
  · have hbe0 : (cmd == 0#64) = false := beq_false_of_ne hc0
    rw [hbe0]
    rw [evalIRStmt_ifThenElse_false .machine 11 _ _ _ (by simp)]
    simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq,
      IRState.setSlot_ne _ _ _ _ (by decide : (1 : Slot) ≠ 11),
      IRState.setSlot_ne _ _ _ _ (by decide : (6 : Slot) ≠ 11), hs1', hs6]
    by_cases hc1 : cmd = 1#64
    · subst hc1
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [evalIRStmt_ifThenElse_true .machine 11 _ _ _ (by simp)]
      simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_ult,
        IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 11),
        IRState.setSlot_ne _ _ _ _ (by decide : (7 : Slot) ≠ 11), hs2', hs7]
      have hlt8 : BitVec.ult a0 8#64 = decide (a0.toNat < DBSP_KEYS) := by
        unfold BitVec.ult DBSP_KEYS; simp
      rw [hlt8]
      by_cases hk : a0.toNat < DBSP_KEYS
      · simp only [hk, decide_true, ↓reduceIte]
        rw [evalIRStmt_ifThenElse_true .machine 12 _ _ _ (by simp)]
        have hkArr : a0.toNat < MAX_ARRAY_LEN := by unfold DBSP_KEYS at hk; unfold MAX_ARRAY_LEN; omega
        simp only [IRStmt.seqList, evalIRStmt_seq]
        rw [evalIRStmt_loadWord_ok .machine 10 .inBuf 2 _ (by simp [hs2', hkArr])]; dsimp only
        simp only [evalIRStmt_returnOk, IRState.readBuf, ir_inMem_setSlot,
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 12),
          IRState.setSlot_ne _ _ _ _ (by decide : (2 : Slot) ≠ 11),
          IRState.setSlot_same, hs2', hin1 a0.toNat hk]
        refine ⟨_, rfl, by simp [readIROutWords], by simp [heff1], fun h => absurd h (by decide), fun _ => ?_⟩
        exact ⟨rfl, rfl, by simpa [readIROutWords] using houtEqSt⟩
      · simp only [hk, decide_false, ↓reduceIte]
        rw [evalIRStmt_ifThenElse_false .machine 12 _ _ _ (by simp)]
        simp only [evalIRStmt_returnReject_machine]
        refine ⟨_, rfl, by simp [readIROutWords], by simp [heff1], fun h => absurd h (by decide), fun _ => ?_⟩
        exact ⟨rfl, by simpa [readIROutWords] using houtEqSt⟩
    · have hbe1 : (cmd == 1#64) = false := beq_false_of_ne hc1
      rw [hbe1]
      rw [evalIRStmt_ifThenElse_false .machine 11 _ _ _ (by simp)]
      simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_returnReject_machine]
      exact ⟨_, rfl, by simp [readIROutWords], by simp [heff1], fun h => absurd h hc0, fun h => absurd h hc1⟩

/-- Closed-form keyed summation of a list of `(key, delta)` updates over an 8-key state. -/
def applyKeyedPairsSpec (st : List U64) (deltas : List (Nat × U64)) : List U64 :=
  (List.range DBSP_KEYS).map fun k =>
    deltas.foldl (fun acc d => if d.1 == k then acc + d.2 else acc) (st.getD k 0#64)

/-- Incremental multi-step execution of `keyedRunningSumCanonIR` over a list of `(key, delta)` pairs. -/
noncomputable def runKeyedRunningSumCanonIR : List U64 → List (Nat × U64) → Option (List U64)
  | st, [] => some st
  | st, d :: rest =>
      match evalIRProg keyedRunningSumCanonIR (IRInput.ofMachine st 0#64 (BitVec.ofNat 64 d.1) d.2 0#64) with
      | some res => if res.status == 1#64 then runKeyedRunningSumCanonIR res.outWords rest else none
      | none     => none

/-- **Target-Independent Equivalence Theorem (`keyedRunningSumCanon_incremental_equiv_closed_form`)**:
    Iterating `keyedRunningSumCanonIR` incrementally over ANY list of `(key, delta)` pairs
    (including duplicate keys, empty lists, and tie cases) produces the EXACT SAME 8-word state
    as closed-form keyed batch summation `applyKeyedPairsSpec`! -/
theorem keyedRunningSumCanon_incremental_equiv_closed_form
    (st : List U64) (hlen : st.length = DBSP_KEYS)
    (deltas : List (Nat × U64))
    (hValid : ∀ d ∈ deltas, d.1 < DBSP_KEYS)
    (hBound : ∀ k, k < DBSP_KEYS →
      (st.getD k 0#64).toNat + ((deltas.filter (fun d => d.1 == k)).map (fun d => d.2.toNat)).sum ≤ KEYED_SUM_CAP) :
    runKeyedRunningSumCanonIR st deltas = some (applyKeyedPairsSpec st deltas) := by
  induction deltas generalizing st with
  | nil =>
    simp only [runKeyedRunningSumCanonIR, applyKeyedPairsSpec, List.foldl_nil]
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      exact (list_getD_eq_getElem st 0#64 (by omega)).symm
  | cons d rest ih =>
    have hdKey : d.1 < DBSP_KEYS := hValid d (List.Mem.head _)
    have hdKeyNat : (BitVec.ofNat 64 d.1).toNat = d.1 :=
      bv64_toNat_ofNat_lt (by unfold DBSP_KEYS at hdKey; omega)
    have hSumK := hBound d.1 hdKey
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at hSumK
    have hCapD : (st.getD d.1 0#64).toNat + d.2.toNat ≤ KEYED_SUM_CAP := by omega
    have hLt64 : (st.getD d.1 0#64).toNat + d.2.toNat < 2 ^ 64 := by unfold KEYED_SUM_CAP at hCapD; omega
    obtain ⟨res, heval, hlenR, _, hcmd0, _⟩ :=
      keyedRunningSumCanonIR_step_spec st hlen 0#64 (BitVec.ofNat 64 d.1) d.2 0#64
    have hstep := hcmd0 rfl
    rw [hdKeyNat] at hstep
    simp only [hdKey, hLt64, hCapD, and_self, ↓reduceIte] at hstep
    rcases hstep with ⟨hst1, _, houtK⟩
    unfold runKeyedRunningSumCanonIR
    rw [heval]; dsimp only; rw [hst1]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hBound' : ∀ k, k < DBSP_KEYS →
        (res.outWords.getD k 0#64).toNat + ((rest.filter (fun x => x.1 == k)).map (fun x => x.2.toNat)).sum ≤ KEYED_SUM_CAP := by
      intro k hk
      rw [houtK k hk]
      have hBk := hBound k hk
      simp only [List.filter_cons] at hBk
      by_cases hkeq : k = d.1
      · subst hkeq
        simp only [↓reduceIte, beq_self_eq_true, List.map_cons, List.sum_cons] at hBk ⊢
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hLt64]; omega
      · have hbf : (d.1 == k) = false := beq_false_of_ne (Ne.symm hkeq)
        simp only [hkeq, hbf, Bool.false_eq_true, ↓reduceIte] at hBk ⊢
        exact hBk
    rw [ih res.outWords hlenR (fun x hx => hValid x (List.Mem.tail _ hx)) hBound']
    congr 1
    apply List.ext_getElem
    · simp [applyKeyedPairsSpec]
    · intro k hk1 hk2
      simp only [applyKeyedPairsSpec, List.getElem_map, List.getElem_range]
      have hk : k < DBSP_KEYS := by simp [applyKeyedPairsSpec] at hk1; exact hk1
      rw [houtK k hk]
      by_cases hkeq : k = d.1
      · subst hkeq
        simp only [↓reduceIte, List.foldl_cons, beq_self_eq_true]
      · have hbf : (d.1 == k) = false := beq_false_of_ne (Ne.symm hkeq)
        simp only [hkeq, ↓reduceIte, List.foldl_cons, hbf, Bool.false_eq_true]

theorem keyedRunningSumCanon_nonVacuous : NonVacuous keyedRunningSumCanonBehavior := by
  let s0 : CanonEnv := [("sum0", .u64 0), ("sum1", .u64 0), ("sum2", .u64 0), ("sum3", .u64 0),
                        ("sum4", .u64 0), ("sum5", .u64 0), ("sum6", .u64 0), ("sum7", .u64 0)]
  let s1 : CanonEnv := [("sum0", .u64 42), ("sum1", .u64 0), ("sum2", .u64 0), ("sum3", .u64 0),
                        ("sum4", .u64 0), ("sum5", .u64 0), ("sum6", .u64 0), ("sum7", .u64 0)]
  have hInit : (toTransitionContract keyedRunningSumCanonBehavior).init s0 := by
    refine ⟨rfl, fun sf hsf => ?_⟩
    simp [keyedRunningSumCanonBehavior] at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract keyedRunningSumCanonBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDomOk : (toTransitionContract keyedRunningSumCanonBehavior).dom s0 ("apply_delta", [.u64 0, .u64 42]) :=
    ⟨keyedApplyHandler, by simp [keyedRunningSumCanonBehavior], rfl, [("key", .u64 0), ("delta", .u64 42)], rfl, rfl⟩
  have hAccOk : (toTransitionContract keyedRunningSumCanonBehavior).accept s0 ("apply_delta", [.u64 0, .u64 42]) :=
    ⟨keyedApplyHandler, by simp [keyedRunningSumCanonBehavior], rfl, [("key", .u64 0), ("delta", .u64 42)], rfl, rfl⟩
  have hStepOk : (toTransitionContract keyedRunningSumCanonBehavior).step s0 ("apply_delta", [.u64 0, .u64 42])
      s1 (.ok (.u64 42)) [] :=
    ⟨keyedApplyHandler, by simp [keyedRunningSumCanonBehavior], rfl, [("key", .u64 0), ("delta", .u64 42)], rfl,
      fun f hf hnc => by simp [keyedApplyHandler] at hf hnc; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
      rfl, rfl, rfl, fun _ h => by simp [keyedRunningSumCanonBehavior] at h⟩
  have hDomRej : (toTransitionContract keyedRunningSumCanonBehavior).dom s0 ("query", [.u64 9]) :=
    ⟨keyedQueryHandler, by simp [keyedRunningSumCanonBehavior], rfl, [("key", .u64 9)], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract keyedRunningSumCanonBehavior).accept s0 ("query", [.u64 9]) := by
    rintro ⟨h', hh', hnm, pEnv, hp, hEv⟩
    simp [keyedRunningSumCanonBehavior] at hh'
    rcases hh' with rfl | rfl
    · simp [keyedApplyHandler] at hnm
    · have hpEq : pEnv = [("key", .u64 9)] := by simp [keyedQueryHandler, bindParams] at hp; exact hp.symm
      subst hpEq; cases hEv
  have hStepRej : (toTransitionContract keyedRunningSumCanonBehavior).step s0 ("query", [.u64 9])
      s0 (.reject (.u64 1)) [] :=
    ⟨keyedQueryHandler, by simp [keyedRunningSumCanonBehavior], rfl, [("key", .u64 9)], rfl,
      fun _ _ _ => rfl,
      fun hE => hNotAccRej ⟨keyedQueryHandler, by simp [keyedRunningSumCanonBehavior], rfl, [("key", .u64 9)], rfl, hE⟩,
      rfl, rfl⟩
  exact ⟨⟨s0, hInit⟩,
    ⟨s0, ("apply_delta", [.u64 0, .u64 42]), s1, .u64 42, [], hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨s0, ("query", [.u64 9]), s0, .u64 1, [], hReach0, hDomRej, hNotAccRej, hStepRej⟩⟩

/-! ============================================================================
    5. Canonical Family #5: `finite_dist_fair_bits` (reuses `finiteDistFairBitsIR` directly!)
    ============================================================================ -/

def finiteDistCanonBehavior : CanonBehavior :=
  .pure
    { name := "finite_dist_fair_bits"
      params := [{ name := "bits", ty := .seq .u64 3 3 }]
      retTy := .u64
      dom := .quant .forallQ "i" (.u64Lit 0) (.call "len" [.var "bits"])
        (.binOp .le (.index (.var "bits") (.var "i")) (.u64Lit 1))
      accept := .boolLit true
      ensure := .letE "idx"
        (.binOp .add
          (.binOp .add (.index (.var "bits") (.u64Lit 0)) (.binOp .mul (.u64Lit 2) (.index (.var "bits") (.u64Lit 1))))
          (.binOp .mul (.u64Lit 4) (.index (.var "bits") (.u64Lit 2))))
        (.binOp .and
          (.binOp .le (.var "result") (.u64Lit 2))
          (.binOp .eq (.var "result")
            (.ifE (.binOp .lt (.var "idx") (.u64Lit 4)) (.u64Lit 0)
              (.ifE (.binOp .eq (.var "idx") (.u64Lit 7)) (.u64Lit 2) (.u64Lit 1)))))
      tie := .unique }

theorem extract_finite_dist_dom (b0 b1 b2 : U64)
    (hDom : evalProp [] [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] []
      (match finiteDistCanonBehavior with | .pure p => p.dom | _ => .boolLit false)) :
    b0.toNat ≤ 1 ∧ b1.toNat ≤ 1 ∧ b2.toNat ≤ 1 := by
  unfold evalProp at hDom
  rw [show CANON_EVAL_FUEL = 256 from rfl] at hDom
  dsimp only [finiteDistCanonBehavior] at hDom
  let vals := [b0, b1, b2].map wordToCanonVal
  let env : CanonEnv := [("bits", .seq vals)]
  have hLen : WrelaCore.Core.Canonical.evalExpr 255 [] env [] (.call "len" [.var "bits"]) = some (.u64 3) := by
    rw [eval_len_var 253 [] env [] "bits" vals rfl]; rfl
  rw [eval_quant_forall_eq 255 [] env [] "i" (.u64Lit 0) _ _ 0 3
    (fun k => decide (([b0, b1, b2].getD k 0#64).toNat ≤ 1))
    rfl hLen (by decide) (by decide)
    (by
      intro k hk
      simp only [Nat.zero_add]
      let eI := envBind env "i" (.u64 k)
      have hIdx : WrelaCore.Core.Canonical.evalExpr 254 [] eI [] (.index (.var "bits") (.var "i")) =
          some (.u64 (([b0, b1, b2].getD k 0#64).toNat)) := by
        rw [eval_index_step 253 [] eI [] (.var "bits") (.var "i") vals k rfl rfl]
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
      rw [eval_binOp_step 254 [] eI [] .le _ _ _ _ hIdx rfl]; rfl)] at hDom
  simp only [Option.some.injEq, CanonVal.bool.injEq, List.all_eq_true, decide_eq_true_eq] at hDom
  exact ⟨hDom 0 (by decide), hDom 1 (by decide), hDom 2 (by decide)⟩

theorem bits3_eq_bitsOfBV3 (b0 b1 b2 : U64) (h0 : b0.toNat ≤ 1) (h1 : b1.toNat ≤ 1) (h2 : b2.toNat ≤ 1) :
    let idx := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
    [b0, b1, b2] = bitsOfBV3 (BitVec.ofNat 3 idx) ∧
    (finiteDistEval (BitVec.ofNat 3 idx)).val = (if idx < 4 then 0 else if idx = 7 then 2 else 1) := by
  have hb0 : b0 = 0#64 ∨ b0 = 1#64 := by
    rcases (show b0.toNat = 0 ∨ b0.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hb1 : b1 = 0#64 ∨ b1 = 1#64 := by
    rcases (show b1.toNat = 0 ∨ b1.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hb2 : b2 = 0#64 ∨ b2 = 1#64 := by
    rcases (show b2.toNat = 0 ∨ b2.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> decide

theorem eval_finite_dist_canon_ensure (b0 b1 b2 : U64)
    (h0 : b0.toNat ≤ 1) (h1 : b1.toNat ≤ 1) (h2 : b2.toNat ≤ 1) :
    let idx := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
    let r := if idx < 4 then 0 else if idx = 7 then 2 else 1
    let env := envBind [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] "result" (.u64 r)
    evalProp [] env []
      (match finiteDistCanonBehavior with | .pure p => p.ensure | _ => .boolLit false) := by
  have hb0 : b0 = 0#64 ∨ b0 = 1#64 := by
    rcases (show b0.toNat = 0 ∨ b0.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hb1 : b1 = 0#64 ∨ b1 = 1#64 := by
    rcases (show b1.toNat = 0 ∨ b1.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hb2 : b2 = 0#64 ∨ b2 = 1#64 := by
    rcases (show b2.toNat = 0 ∨ b2.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> rfl

theorem finiteDistCanon_nonVacuous : NonVacuous finiteDistCanonBehavior := by
  refine ⟨⟨[], rfl⟩,
    ⟨[], ("finite_dist_fair_bits", [.seq [.u64 1, .u64 1, .u64 1]]), [], .u64 2, [],
      ⟨[], rfl, ReachableFrom.refl []⟩,
      ⟨rfl, [("bits", .seq [.u64 1, .u64 1, .u64 1])], rfl, rfl⟩,
      ⟨rfl, [("bits", .seq [.u64 1, .u64 1, .u64 1])], rfl, rfl⟩,
      ⟨rfl, rfl, rfl, [("bits", .seq [.u64 1, .u64 1, .u64 1])], rfl, rfl, rfl⟩⟩,
    ?_⟩
  rintro ⟨_, _, _, hdom, hna⟩
  rcases hdom with ⟨hnm, pEnv, hp, _⟩
  exact False.elim (hna ⟨hnm, pEnv, hp, rfl⟩)

/-! ============================================================================
    6. Canonical Family #6: `seq_counter` (reuses `seqCounterIR` directly!)
       NOTE: Explicitly sequential single-writer machine — NOT a concurrency proof!
    ============================================================================ -/

def seqCounterIncHandler : CanonHandler :=
  { name := "inc"
    params := [{ name := "delta", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .le (.var "delta") (.binOp .sub (.var "max_bound") (.var "count"))
    changes := ["count"]
    emits := []
    ensure := .binOp .and
      (.binOp .eq (.var "result") (.next "count"))
      (.binOp .eq (.next "count") (.binOp .add (.old "count") (.var "delta"))) }

def seqCounterReadHandler : CanonHandler :=
  { name := "read"
    params := []
    okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .boolLit true
    changes := []
    emits := []
    ensure := .binOp .eq (.var "result") (.old "count") }

def seqCounterCanonBehavior : CanonBehavior :=
  .transition
    { name := "seq_counter"
      states :=
        [ { durability := .durable, name := "count", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "max_bound", ty := .u64, initExpr := .u64Lit 10000 } ]
      handlers := [seqCounterIncHandler, seqCounterReadHandler]
      invariants := [.binOp .and (.binOp .le (.var "count") (.var "max_bound")) (.binOp .le (.var "max_bound") (.u64Lit 1000000))]
      conserves := [.var "max_bound"]
      releases := [] }

theorem seqCounter_inv_iff (c m : U64) :
    (toTransitionContract seqCounterCanonBehavior).inv [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)] ↔
    (c.toNat ≤ m.toNat ∧ m.toNat ≤ 1000000) := by
  constructor
  · intro h
    have h1 := h (.binOp .and (.binOp .le (.var "count") (.var "max_bound")) (.binOp .le (.var "max_bound") (.u64Lit 1000000)))
      (by simp [seqCounterCanonBehavior])
    unfold evalProp at h1
    rw [show CANON_EVAL_FUEL = 256 from rfl] at h1
    have hL : WrelaCore.Core.Canonical.evalExpr 255 [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)] [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        (.binOp .le (.var "count") (.var "max_bound")) = some (.bool (decide (c.toNat ≤ m.toNat))) := rfl
    have hR : WrelaCore.Core.Canonical.evalExpr 255 [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)] [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        (.binOp .le (.var "max_bound") (.u64Lit 1000000)) = some (.bool (decide (m.toNat ≤ 1000000))) := rfl
    rw [eval_binOp_step 255 _ _ _ .and _ _ _ _ hL hR] at h1
    simp only [evalBinOp, Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1
  · rintro ⟨h1, h2⟩ invE hmem
    simp only [seqCounterCanonBehavior, List.mem_singleton] at hmem; subst hmem
    unfold evalProp; rw [show CANON_EVAL_FUEL = 256 from rfl]
    have hL : WrelaCore.Core.Canonical.evalExpr 255 [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)] [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        (.binOp .le (.var "count") (.var "max_bound")) = some (.bool true) := by
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, h1]
    have hR : WrelaCore.Core.Canonical.evalExpr 255 [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)] [("count", .u64 c.toNat), ("max_bound", .u64 m.toNat)]
        (.binOp .le (.var "max_bound") (.u64Lit 1000000)) = some (.bool true) := by
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, u64InRange, evalBinOp, h2]
    rw [eval_binOp_step 255 _ _ _ .and _ _ _ _ hL hR]; rfl

theorem seqCounterCanon_nonVacuous : NonVacuous seqCounterCanonBehavior := by
  let s0 : CanonEnv := [("count", .u64 0), ("max_bound", .u64 10000)]
  let s1 : CanonEnv := [("count", .u64 5), ("max_bound", .u64 10000)]
  have hInit : (toTransitionContract seqCounterCanonBehavior).init s0 := by
    refine ⟨rfl, fun sf hsf => ?_⟩
    simp [seqCounterCanonBehavior] at hsf
    rcases hsf with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract seqCounterCanonBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDomOk : (toTransitionContract seqCounterCanonBehavior).dom s0 ("inc", [.u64 5]) :=
    ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 5)], rfl, rfl⟩
  have hAccOk : (toTransitionContract seqCounterCanonBehavior).accept s0 ("inc", [.u64 5]) :=
    ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 5)], rfl, rfl⟩
  have hStepOk : (toTransitionContract seqCounterCanonBehavior).step s0 ("inc", [.u64 5])
      s1 (.ok (.u64 5)) [] :=
    ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 5)], rfl,
      fun f hf hnc => by
        simp [seqCounterCanonBehavior, seqCounterIncHandler] at hf hnc
        rcases hf with rfl | rfl
        · simp at hnc
        · rfl,
      rfl, rfl, rfl,
      fun ce hce => by simp [seqCounterCanonBehavior] at hce; subst hce; exact ⟨.u64 10000, rfl, rfl⟩⟩
  have hDomRej : (toTransitionContract seqCounterCanonBehavior).dom s0 ("inc", [.u64 10001]) :=
    ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 10001)], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract seqCounterCanonBehavior).accept s0 ("inc", [.u64 10001]) := by
    rintro ⟨h', hh', hnm, pEnv, hp, hEv⟩
    simp [seqCounterCanonBehavior] at hh'
    rcases hh' with rfl | rfl
    · have hpEq : pEnv = [("delta", .u64 10001)] := by simp [seqCounterIncHandler, bindParams] at hp; exact hp.symm
      subst hpEq; cases hEv
    · simp [seqCounterReadHandler] at hnm
  have hStepRej : (toTransitionContract seqCounterCanonBehavior).step s0 ("inc", [.u64 10001])
      s0 (.reject (.u64 1)) [] :=
    ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 10001)], rfl,
      fun _ _ _ => rfl,
      fun hE => hNotAccRej ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 10001)], rfl, hE⟩,
      rfl, rfl⟩
  exact ⟨⟨s0, hInit⟩,
    ⟨s0, ("inc", [.u64 5]), s1, .u64 5, [], hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨s0, ("inc", [.u64 10001]), s0, .u64 1, [], hReach0, hDomRej, hNotAccRej, hStepRej⟩⟩

/-! ============================================================================
    7. Canonical Family #7: `secret_auction` (with explicit declassifying release policy!)
    ============================================================================ -/

def auctionOpenHandler : CanonHandler :=
  { name := "open", params := [], okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .eq (.var "phase") (.u64Lit 0)
    changes := ["phase", "bid_count", "win_bidder", "win_bid", "loser_bid"]
    emits := []
    ensure := .binOp .and (.binOp .eq (.var "result") (.u64Lit 0))
      (.binOp .and (.binOp .eq (.next "phase") (.u64Lit 1))
        (.binOp .and (.binOp .eq (.next "bid_count") (.u64Lit 0))
          (.binOp .and (.binOp .eq (.next "win_bidder") (.u64Lit 0))
            (.binOp .and (.binOp .eq (.next "win_bid") (.u64Lit 0))
              (.binOp .eq (.next "loser_bid") (.u64Lit 0)))))) }

def auctionSubmitHandler : CanonHandler :=
  { name := "submit_bid"
    params := [{ name := "bidder", ty := .u64 }, { name := "amount", ty := .u64 }]
    okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .and (.binOp .eq (.var "phase") (.u64Lit 1)) (.binOp .lt (.var "bid_count") (.u64Lit 64))
    changes := ["bid_count", "win_bidder", "win_bid", "loser_bid"]
    emits := []
    ensure := .binOp .and (.binOp .eq (.var "result") (.next "bid_count"))
      (.binOp .and (.binOp .eq (.next "bid_count") (.binOp .add (.old "bid_count") (.u64Lit 1)))
        (.binOp .and (.binOp .eq (.next "win_bidder") (.ifE (.binOp .lt (.old "win_bid") (.var "amount")) (.var "bidder") (.old "win_bidder")))
          (.binOp .and (.binOp .eq (.next "win_bid") (.ifE (.binOp .lt (.old "win_bid") (.var "amount")) (.var "amount") (.old "win_bid")))
            (.binOp .eq (.next "loser_bid") (.ifE (.binOp .lt (.old "win_bid") (.var "amount")) (.old "win_bid") (.var "amount")))))) }

def auctionCloseHandler : CanonHandler :=
  { name := "close", params := [], okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .eq (.var "phase") (.u64Lit 1)
    changes := ["phase"]
    emits := []
    ensure := .binOp .and (.binOp .eq (.var "result") (.old "bid_count"))
      (.binOp .eq (.next "phase") (.u64Lit 2)) }

def auctionRevealHandler : CanonHandler :=
  { name := "reveal_winner", params := [], okTy := .u64, errTy := .u64
    dom := .boolLit true
    accept := .binOp .and (.binOp .eq (.var "phase") (.u64Lit 2)) (.binOp .gt (.var "bid_count") (.u64Lit 0))
    changes := []
    emits := [{ name := "winner_revealed", args := [.old "win_bidder", .old "win_bid", .old "bid_count"] }]
    ensure := .binOp .eq (.var "result") (.old "win_bidder") }

def secretAuctionCanonBehavior : CanonBehavior :=
  .transition
    { name := "secret_auction"
      states :=
        [ { durability := .durable, name := "phase", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .durable, name := "bid_count", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .secret, name := "win_bidder", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .secret, name := "win_bid", ty := .u64, initExpr := .u64Lit 0 }
        , { durability := .secret, name := "loser_bid", ty := .u64, initExpr := .u64Lit 0 } ]
      handlers := [auctionOpenHandler, auctionSubmitHandler, auctionCloseHandler, auctionRevealHandler]
      invariants := [.binOp .and (.binOp .le (.var "phase") (.u64Lit 2)) (.binOp .le (.var "bid_count") (.u64Lit 64))]
      conserves := []
      releases :=
        [ { name := "winner_on_reveal", handler := "reveal_winner"
            whenE := .binOp .and (.binOp .eq (.old "phase") (.u64Lit 2)) (.binOp .gt (.old "bid_count") (.u64Lit 0))
            revealE := .old "win_bidder" }
        , { name := "price_on_reveal", handler := "reveal_winner"
            whenE := .binOp .and (.binOp .eq (.old "phase") (.u64Lit 2)) (.binOp .gt (.old "bid_count") (.u64Lit 0))
            revealE := .old "win_bid" } ] }

private noncomputable def auctionCanonDispatchBody : IRStmt :=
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
                                      (.seqList [ .emitEffect 5 12 13 11, .returnOk 12 ])
                                      (.returnReject 6)
                                  ])
                                (.returnReject 6)
                            ])
                          (.returnReject 7)
                      ])
                ])
          ])
    ]

/-- Canonical sealed-bid secret auction IR program (`outWords = 5, maxEffects = 1`).
    Identical to `secretAuctionIR` with canonical effect tag `0#64` matching
    `emits[0] = winner_revealed(win_bidder, win_bid, bid_count)`. -/
noncomputable def secretAuctionCanonIR : IRProg where
  name       := "secret_auction"
  mode       := .machine
  outWords   := 5
  maxEffects := 1
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64, .assignConst 7 2#64, .assignConst 8 3#64, .assignConst 9 4#64
    , .loadWord 10 .inBuf 5, .loadWord 11 .inBuf 6, .loadWord 12 .inBuf 7, .loadWord 13 .inBuf 8, .loadWord 14 .inBuf 9
    , .storeWord .outBuf 5 10, .storeWord .outBuf 6 11, .storeWord .outBuf 7 12, .storeWord .outBuf 8 13, .storeWord .outBuf 9 14
    , auctionCanonDispatchBody
    ]

theorem secretAuctionCanonIR_wf : secretAuctionCanonIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

def auctionCanonSpecStep (st : List U64) (inp : AuctionInput) :
    List U64 × Outcome U64 AuctionErr × List EffectRecord :=
  let (st', out, effs) := auctionSpecStep st inp
  (st', out, effs.map (fun e => { e with tag := 0#64 }))

def auctionCanonExpectedObs (st : List U64) (inp : AuctionInput) : List IRObsEvent :=
  (auctionExpectedObs st inp).map fun ev =>
    match ev with
    | .effect e => .effect { e with tag := 0#64 }
    | other => other

private theorem evalIRStmt_emitEffect_ok (m : IRMode) (tag a0 a1 a2 : Slot) (st : IRState)
    (he : st.effects.length < MAX_EFFECTS) :
    let eff : EffectRecord := { tag := st.slots tag, arg0 := st.slots a0, arg1 := st.slots a1, arg2 := st.slots a2 }
    evalIRStmt m (.emitEffect tag a0 a1 a2) st = .cont (st.pushEffect eff) := by
  unfold evalIRStmt; simp [he]

private theorem auctionCanon_eval_prefix (st : List U64) (cmd a0 a1 a2 : U64) :
    let s0 := initIRState (IRInput.ofMachine st cmd a0 a1 a2)
    let stPre : IRState :=
      ((((((((((((((s0.setSlot 5 0#64).setSlot 6 1#64).setSlot 7 2#64).setSlot 8 3#64).setSlot 9 4#64).setSlot
        10 (st.getD 0 0#64)).setSlot 11 (st.getD 1 0#64)).setSlot 12 (st.getD 2 0#64)).setSlot
        13 (st.getD 3 0#64)).setSlot 14 (st.getD 4 0#64)).writeBuf
        .outBuf 0 (st.getD 0 0#64)).writeBuf .outBuf 1 (st.getD 1 0#64)).writeBuf
        .outBuf 2 (st.getD 2 0#64)).writeBuf .outBuf 3 (st.getD 3 0#64)).writeBuf .outBuf 4 (st.getD 4 0#64)
    evalIRStmt .machine secretAuctionCanonIR.body s0 = evalIRStmt .machine auctionCanonDispatchBody stPre := by
  intro s0 stPre
  simp only [secretAuctionCanonIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
  rw [evalIRStmt_loadWord_ok .machine 10 .inBuf 5 _ (by simp [IRState.setSlot]; decide)]; dsimp only
  rw [evalIRStmt_loadWord_ok .machine 11 .inBuf 6 _ (by simp [IRState.setSlot]; decide)]; dsimp only
  rw [evalIRStmt_loadWord_ok .machine 12 .inBuf 7 _ (by simp [IRState.setSlot]; decide)]; dsimp only
  rw [evalIRStmt_loadWord_ok .machine 13 .inBuf 8 _ (by simp [IRState.setSlot]; decide)]; dsimp only
  rw [evalIRStmt_loadWord_ok .machine 14 .inBuf 9 _ (by simp [IRState.setSlot]; decide)]; dsimp only
  rw [evalIRStmt_storeWord_ok .machine .outBuf 5 10 _ (by simp [IRState.setSlot]; decide)]; dsimp only
  rw [evalIRStmt_storeWord_ok .machine .outBuf 6 11 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
  rw [evalIRStmt_storeWord_ok .machine .outBuf 7 12 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
  rw [evalIRStmt_storeWord_ok .machine .outBuf 8 13 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
  rw [evalIRStmt_storeWord_ok .machine .outBuf 9 14 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
  rfl

private theorem secretAuctionCanonIR_eval_open (st : List U64) :
    let (cmd, a0, a1, a2) := AuctionInput.openAuction.toCmdArgs
    let (st', out, effs) := auctionCanonSpecStep st .openAuction
    ∃ res : IRResult,
      evalIRProg secretAuctionCanonIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [AuctionInput.toCmdArgs, auctionCanonSpecStep, auctionSpecStep]
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 0#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq]
    rw [evalIRStmt_storeWord_ok .machine .outBuf 5 6 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    rw [evalIRStmt_storeWord_ok .machine .outBuf 6 5 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    rw [evalIRStmt_storeWord_ok .machine .outBuf 7 5 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    rw [evalIRStmt_storeWord_ok .machine .outBuf 8 5 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    rw [evalIRStmt_storeWord_ok .machine .outBuf 9 5 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    simp only [evalIRStmt_returnOk]
    refine ⟨_, rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · simp [hOutW, readIROutWords, hRng5, hp, IRState.writeBuf, IRState.setSlot]
    · simp [hp, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
    · simp [hp, IRState.setSlot, IRState.writeBuf, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 0#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp only [evalIRStmt_returnReject_machine]
    refine ⟨_, rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · simp [hOutW, readIROutWords, hRng5, hp, hbf, IRState.writeBuf, IRState.setSlot]
    · simp [hp, hbf, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
    · simp [hp, hbf, IRState.setSlot, IRState.writeBuf, initIRState]

private theorem secretAuctionCanonIR_eval_submit (st : List U64) (bidder amount : U64) :
    let (cmd, a0, a1, a2) := (AuctionInput.submitBid bidder amount).toCmdArgs
    let (st', out, effs) := auctionCanonSpecStep st (.submitBid bidder amount)
    ∃ res : IRResult,
      evalIRProg secretAuctionCanonIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [AuctionInput.toCmdArgs, auctionCanonSpecStep, auctionSpecStep]
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 1#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_ult]
    by_cases hc : BitVec.ult (st[1]?.getD 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS) = true
    · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hc])]
      simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_ult, evalIRStmt_select, evalIRStmt_add]
      rw [evalIRStmt_storeWord_ok .machine .outBuf 5 6 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok .machine .outBuf 6 11 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok .machine .outBuf 7 12 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok .machine .outBuf 8 13 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
      rw [evalIRStmt_storeWord_ok .machine .outBuf 9 14 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
      simp only [evalIRStmt_returnOk]
      refine ⟨_, rfl, Or.inl rfl, ?_, ?_, ?_⟩
      · cases hcmp : BitVec.ult (st[3]?.getD 0#64) amount <;>
          simp [hOutW, readIROutWords, hRng5, hp, hc, hcmp, IRState.writeBuf, IRState.setSlot, initIRState, IRInput.ofMachine]
      · simp [hp, hc, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
      · simp [hp, hc, IRState.setSlot, IRState.writeBuf, initIRState]
    · have hcf : BitVec.ult (st[1]?.getD 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS) = false := by
        cases h : BitVec.ult (st[1]?.getD 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS)
        · rfl
        · exact absurd h hc
      rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hcf])]
      simp only [evalIRStmt_returnReject_machine]
      refine ⟨_, rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · simp [hOutW, readIROutWords, hRng5, hp, hcf, IRState.writeBuf, IRState.setSlot]
      · simp [hp, hcf, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
      · simp [hp, hcf, IRState.setSlot, IRState.writeBuf, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 1#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp only [evalIRStmt_returnReject_machine]
    refine ⟨_, rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · simp [hOutW, readIROutWords, hRng5, hp, hbf, IRState.writeBuf, IRState.setSlot]
    · simp [hp, hbf, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
    · simp [hp, hbf, IRState.setSlot, IRState.writeBuf, initIRState]

private theorem secretAuctionCanonIR_eval_close (st : List U64) :
    let (cmd, a0, a1, a2) := AuctionInput.closeAuction.toCmdArgs
    let (st', out, effs) := auctionCanonSpecStep st .closeAuction
    ∃ res : IRResult,
      evalIRProg secretAuctionCanonIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [AuctionInput.toCmdArgs, auctionCanonSpecStep, auctionSpecStep]
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 1#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq]
    rw [evalIRStmt_storeWord_ok .machine .outBuf 5 7 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    simp only [evalIRStmt_returnOk]
    refine ⟨_, rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · simp [hOutW, readIROutWords, hRng5, hp, IRState.writeBuf, IRState.setSlot]
    · simp [hp, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
    · simp [hp, IRState.setSlot, IRState.writeBuf, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 1#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp only [evalIRStmt_returnReject_machine]
    refine ⟨_, rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · simp [hOutW, readIROutWords, hRng5, hp, hbf, IRState.writeBuf, IRState.setSlot]
    · simp [hp, hbf, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
    · simp [hp, hbf, IRState.setSlot, IRState.writeBuf, initIRState]

private theorem secretAuctionCanonIR_eval_reveal (st : List U64) :
    let (cmd, a0, a1, a2) := AuctionInput.revealWinner.toCmdArgs
    let (st', out, effs) := auctionCanonSpecStep st .revealWinner
    ∃ res : IRResult,
      evalIRProg secretAuctionCanonIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  simp only [AuctionInput.toCmdArgs, auctionCanonSpecStep, auctionSpecStep]
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 2#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_ugt]
    by_cases hb : BitVec.ult 0#64 (st[1]?.getD 0#64) = true
    · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hb])]
      simp only [IRStmt.seqList, evalIRStmt_seq]
      rw [evalIRStmt_emitEffect_ok .machine 5 12 13 11 _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState]; decide)]; dsimp only
      simp only [evalIRStmt_returnOk]
      refine ⟨_, rfl, Or.inl rfl, ?_, ?_, ?_⟩
      · simp [hOutW, readIROutWords, hRng5, hp, hb, IRState.writeBuf, IRState.setSlot, IRState.pushEffect]
      · simp [hp, hb, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf, IRState.pushEffect]
      · simp [hp, hb, ir_effects_pushEffect, IRState.setSlot, IRState.writeBuf, initIRState]
    · have hbf : BitVec.ult 0#64 (st[1]?.getD 0#64) = false := by
        cases h : BitVec.ult 0#64 (st[1]?.getD 0#64)
        · rfl
        · exact absurd h hb
      rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
      simp only [evalIRStmt_returnReject_machine]
      refine ⟨_, rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · simp [hOutW, readIROutWords, hRng5, hp, hbf, IRState.writeBuf, IRState.setSlot]
      · simp [hp, hbf, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
      · simp [hp, hbf, IRState.setSlot, IRState.writeBuf, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 2#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp only [evalIRStmt_returnReject_machine]
    refine ⟨_, rfl, Or.inr rfl, ?_, ?_, ?_⟩
    · simp [hOutW, readIROutWords, hRng5, hp, hbf, IRState.writeBuf, IRState.setSlot]
    · simp [hp, hbf, decodeAuctionOutcome, IRState.setSlot, IRState.writeBuf]
    · simp [hp, hbf, IRState.setSlot, IRState.writeBuf, initIRState]

/-- **Target-Independent Canonical Theorem #7a (`secretAuctionCanonIR_eval_spec`)**. -/
theorem secretAuctionCanonIR_eval_spec (st : List U64) (inp : AuctionInput) :
    let (cmd, a0, a1, a2) := inp.toCmdArgs
    let (st', out, effs) := auctionCanonSpecStep st inp
    ∃ res : IRResult,
      evalIRProg secretAuctionCanonIR (IRInput.ofMachine st cmd a0 a1 a2) = some res ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      res.outWords = st' ∧
      decodeAuctionOutcome res.status res.reply = out ∧
      res.effects = effs := by
  cases inp with
  | openAuction => exact secretAuctionCanonIR_eval_open st
  | submitBid bidder amount => exact secretAuctionCanonIR_eval_submit st bidder amount
  | closeAuction => exact secretAuctionCanonIR_eval_close st
  | revealWinner => exact secretAuctionCanonIR_eval_reveal st

theorem secretAuctionCanon_nonVacuous : NonVacuous secretAuctionCanonBehavior := by
  let s0 : CanonEnv := [("phase", .u64 0), ("bid_count", .u64 0), ("win_bidder", .u64 0),
                        ("win_bid", .u64 0), ("loser_bid", .u64 0)]
  let s1 : CanonEnv := [("phase", .u64 1), ("bid_count", .u64 0), ("win_bidder", .u64 0),
                        ("win_bid", .u64 0), ("loser_bid", .u64 0)]
  have hInit : (toTransitionContract secretAuctionCanonBehavior).init s0 := by
    refine ⟨rfl, fun sf hsf => ?_⟩
    simp [secretAuctionCanonBehavior] at hsf
    rcases hsf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hReach0 : Reachable (toTransitionContract secretAuctionCanonBehavior) s0 :=
    ⟨s0, hInit, ReachableFrom.refl s0⟩
  have hDomOk : (toTransitionContract secretAuctionCanonBehavior).dom s0 ("open", []) :=
    ⟨auctionOpenHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, rfl⟩
  have hAccOk : (toTransitionContract secretAuctionCanonBehavior).accept s0 ("open", []) :=
    ⟨auctionOpenHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, rfl⟩
  have hStepOk : (toTransitionContract secretAuctionCanonBehavior).step s0 ("open", [])
      s1 (.ok (.u64 0)) [] :=
    ⟨auctionOpenHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl,
      fun f hf hnc => by
        simp [secretAuctionCanonBehavior, auctionOpenHandler] at hf hnc
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
      rfl, rfl, rfl, fun _ h => by simp [secretAuctionCanonBehavior] at h⟩
  have hDomRej : (toTransitionContract secretAuctionCanonBehavior).dom s0 ("close", []) :=
    ⟨auctionCloseHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, rfl⟩
  have hNotAccRej : ¬ (toTransitionContract secretAuctionCanonBehavior).accept s0 ("close", []) := by
    rintro ⟨h', hh', hnm, pEnv, hp, hEv⟩
    simp [secretAuctionCanonBehavior] at hh'
    rcases hh' with rfl | rfl | rfl | rfl
    · simp [auctionOpenHandler] at hnm
    · simp [auctionSubmitHandler] at hnm
    · have hpEq : pEnv = [] := by simp [auctionCloseHandler, bindParams] at hp; exact hp
      subst hpEq; cases hEv
    · simp [auctionRevealHandler] at hnm
  have hStepRej : (toTransitionContract secretAuctionCanonBehavior).step s0 ("close", [])
      s0 (.reject (.u64 1)) [] :=
    ⟨auctionCloseHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl,
      fun _ _ _ => rfl,
      fun hE => hNotAccRej ⟨auctionCloseHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, hE⟩,
      rfl, rfl⟩
  exact ⟨⟨s0, hInit⟩,
    ⟨s0, ("open", []), s1, .u64 0, [], hReach0, hDomOk, hAccOk, hStepOk⟩,
    fun _ => ⟨s0, ("close", []), s0, .u64 1, [], hReach0, hDomRej, hNotAccRej, hStepRej⟩⟩

/-! ============================================================================
    8. Negative Security & Semantic Gate Buggy IR Programs (Compiled Live to Both Targets!)
    ============================================================================ -/

/-- Negative Gate #3 (Wrong Probability Weights, Same Support `{0,1,2}`):
    Shifts threshold from `idx >= 4` to `idx >= 3`, realizing `{0: 3/8, 1: 4/8, 2: 1/8}`
    instead of the declared `{0: 4/8, 1: 3/8, 2: 1/8}`! -/
noncomputable def buggyDistWrongWeightsIR : IRProg where
  name       := "buggy_dist_wrong_weights"
  mode       := .pure
  outWords   := 0
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64, .assignConst 6 1#64, .assignConst 7 2#64
    , .loadWord 8 .inBuf 5, .assignBinOp 8 .bitAnd 8 6
    , .loadWord 9 .inBuf 6, .assignBinOp 9 .bitAnd 9 6, .assignBinOp 9 .shl 9 6
    , .loadWord 10 .inBuf 7, .assignBinOp 10 .bitAnd 10 6, .assignBinOp 10 .shl 10 7
    , .assignBinOp 11 .bitOr 8 9, .assignBinOp 11 .bitOr 11 10
    , .assignConst 12 3#64, .assignBinOp 13 .uge 11 12
    , .assignConst 14 7#64, .assignBinOp 15 .eq 11 14
    , .assignBinOp 13 .add 13 15
    , .returnOk 13
    ]

theorem buggyDistWrongWeightsIR_wf : buggyDistWrongWeightsIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

theorem neg_buggyDistWrongWeights_disagrees_on_3 :
    ∃ resGood resBad,
      evalIRProg finiteDistFairBitsIR (IRInput.ofPureArray [1#64, 1#64, 0#64]) = some resGood ∧
      evalIRProg buggyDistWrongWeightsIR (IRInput.ofPureArray [1#64, 1#64, 0#64]) = some resBad ∧
      resGood.reply = 0#64 ∧ resBad.reply = 1#64 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Negative Gate #4 (Approximation Bound Violation):
    Returns `kept + 2` instead of `kept`, violating exact/approximation output bounds on `stable_filter`. -/
noncomputable def buggyApproxViolationIR : IRProg where
  name       := "buggy_approx_violation"
  mode       := .pure
  outWords   := FILTER_MAX_LEN
  maxEffects := 0
  body := .seqList
    [ .assignConst 5 0#64
    , .assignConst 6 2#64
    , .assignConst 7 1#64
    , .loadWord 11 .inBuf 5
    , .assignConst 5 1#64
    , .assignBinOp 8 .ult 5 0
    , .whileLoop FILTER_MAX_LEN 8 stableFilterCanonBody
    , .returnOk 6
    ]

theorem buggyApproxViolationIR_wf : buggyApproxViolationIR.wf :=
  ⟨IRStmt.wfSlots_of_bool (by decide), by decide, by decide⟩

theorem neg_buggyApproxViolation_exceeds_bound :
    ∃ resGood resBad,
      evalIRProg stableFilterCanonIR (IRInput.ofPureArray [10#64, 5#64, 15#64]) = some resGood ∧
      evalIRProg buggyApproxViolationIR (IRInput.ofPureArray [10#64, 5#64, 15#64]) = some resBad ∧
      resGood.reply = 1#64 ∧ resBad.reply = 3#64 ∧
      ¬ (resBad.reply.toNat - resGood.reply.toNat ≤ 1) := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, by decide⟩

/-! ============================================================================
    9. Shared Target-Independent Machine Transition Contract Bridge Theorems
       (Reused identically by BOTH `rv64im` AND `wasm_int` 6-kernel proofs!)
    ============================================================================ -/

private theorem bv64_add_toNat_lt (a b : U64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat_le (a b : U64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  have heq : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem list_len8_cases (st : List U64) (h : st.length = 8) :
    ∃ s0 s1 s2 s3 s4 s5 s6 s7, st = [s0, s1, s2, s3, s4, s5, s6, s7] := by
  rcases st with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  cases rest with
  | nil => exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩
  | cons _ _ => simp at h

private theorem list_len2_cases (st : List U64) (h : st.length = 2) :
    ∃ s0 s1, st = [s0, s1] := by
  rcases st with _ | ⟨s0, _ | ⟨s1, rest⟩⟩ <;> simp at h
  cases rest with
  | nil => exact ⟨s0, s1, rfl⟩
  | cons _ _ => simp at h

private theorem list_len5_cases (st : List U64) (h : st.length = 5) :
    ∃ s0 s1 s2 s3 s4, st = [s0, s1, s2, s3, s4] := by
  rcases st with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, rest⟩⟩⟩⟩⟩ <;> simp at h
  cases rest with
  | nil => exact ⟨s0, s1, s2, s3, s4, rfl⟩
  | cons _ _ => simp at h

private def mkKeyedEnv (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) : CanonEnv :=
  [("sum0", .u64 s0), ("sum1", .u64 s1), ("sum2", .u64 s2), ("sum3", .u64 s3),
   ("sum4", .u64 s4), ("sum5", .u64 s5), ("sum6", .u64 s6), ("sum7", .u64 s7)]

theorem keyedInv_iff (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) :
    (toTransitionContract keyedRunningSumCanonBehavior).inv (mkKeyedEnv s0 s1 s2 s3 s4 s5 s6 s7) ↔
    (s0 ≤ KEYED_SUM_CAP ∧ s1 ≤ KEYED_SUM_CAP ∧ s2 ≤ KEYED_SUM_CAP ∧ s3 ≤ KEYED_SUM_CAP ∧
     s4 ≤ KEYED_SUM_CAP ∧ s5 ≤ KEYED_SUM_CAP ∧ s6 ≤ KEYED_SUM_CAP ∧ s7 ≤ KEYED_SUM_CAP) := by
  let env := mkKeyedEnv s0 s1 s2 s3 s4 s5 s6 s7
  have hCapR : u64InRange KEYED_SUM_CAP = true := by decide
  have hEv : WrelaCore.Core.Canonical.evalExpr 256 env env env keyedInvExpr =
      some (.bool (decide (s0 ≤ KEYED_SUM_CAP) && decide (s1 ≤ KEYED_SUM_CAP) &&
                   decide (s2 ≤ KEYED_SUM_CAP) && decide (s3 ≤ KEYED_SUM_CAP) &&
                   decide (s4 ≤ KEYED_SUM_CAP) && decide (s5 ≤ KEYED_SUM_CAP) &&
                   decide (s6 ≤ KEYED_SUM_CAP) && decide (s7 ≤ KEYED_SUM_CAP))) := by
    simp [env, mkKeyedEnv, keyedInvExpr, WrelaCore.Core.Canonical.evalExpr, envLookup,
          evalBinOp, hCapR, Bool.and_assoc]
  constructor
  · intro h
    have hi := h keyedInvExpr (by simp [keyedRunningSumCanonBehavior])
    unfold evalProp at hi
    rw [show CANON_EVAL_FUEL = 256 from rfl, hEv] at hi
    simp only [Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨hi.1.1.1.1.1.1.1, hi.1.1.1.1.1.1.2, hi.1.1.1.1.1.2, hi.1.1.1.1.2,
           hi.1.1.1.2, hi.1.1.2, hi.1.2, hi.2⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ invE hmem
    simp only [keyedRunningSumCanonBehavior, List.mem_singleton] at hmem; subst hmem
    unfold evalProp; rw [show CANON_EVAL_FUEL = 256 from rfl, hEv]
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem keyedApply_dom_iff (s0 s1 s2 s3 s4 s5 s6 s7 : U64) (key delta : U64) :
    let sEnv := mkKeyedEnv s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat
    (toTransitionContract keyedRunningSumCanonBehavior).dom sEnv ("apply_delta", [.u64 key.toNat, .u64 delta.toNat]) ↔
    delta.toNat ≤ KEYED_DELTA_CAP := by
  intro sEnv
  have hCapR : u64InRange KEYED_DELTA_CAP = true := by decide
  constructor
  · rintro ⟨h', hh', hnm, pEnv, hp, hEv⟩
    simp only [keyedRunningSumCanonBehavior, List.mem_cons, List.not_mem_nil, or_false] at hh'
    rcases hh' with rfl | rfl
    · have hpEq : pEnv = [("key", .u64 key.toNat), ("delta", .u64 delta.toNat)] := by
        simp [keyedApplyHandler, bindParams] at hp; exact hp.symm
      subst hpEq
      unfold evalProp keyedApplyHandler at hEv
      rw [show CANON_EVAL_FUEL = 256 from rfl] at hEv
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, hCapR] at hEv
      exact hEv
    · simp [keyedQueryHandler] at hnm
  · intro hle
    refine ⟨keyedApplyHandler, by simp [keyedRunningSumCanonBehavior], rfl,
      [("key", .u64 key.toNat), ("delta", .u64 delta.toNat)], rfl, ?_⟩
    unfold evalProp keyedApplyHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
    simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, hCapR, hle]

private theorem keyedApply_accept_iff (s0 s1 s2 s3 s4 s5 s6 s7 : U64)
    (hInv : s0.toNat ≤ KEYED_SUM_CAP ∧ s1.toNat ≤ KEYED_SUM_CAP ∧ s2.toNat ≤ KEYED_SUM_CAP ∧
            s3.toNat ≤ KEYED_SUM_CAP ∧ s4.toNat ≤ KEYED_SUM_CAP ∧ s5.toNat ≤ KEYED_SUM_CAP ∧
            s6.toNat ≤ KEYED_SUM_CAP ∧ s7.toNat ≤ KEYED_SUM_CAP)
    (key delta : U64) (hDom : delta.toNat ≤ KEYED_DELTA_CAP) :
    let st := [s0, s1, s2, s3, s4, s5, s6, s7]
    let sEnv := mkKeyedEnv s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat
    let pEnv : CanonEnv := [("key", .u64 key.toNat), ("delta", .u64 delta.toNat)]
    evalProp sEnv (pEnv ++ sEnv) sEnv keyedApplyHandler.accept ↔
    (key.toNat < DBSP_KEYS ∧ (st.getD key.toNat 0#64).toNat + delta.toNat ≤ KEYED_SUM_CAP) := by
  intro st sEnv pEnv
  have hCapR : u64InRange KEYED_SUM_CAP = true := by decide
  have h8R : u64InRange 8 = true := by decide
  have h0R : u64InRange 0 = true := by decide
  have h1R : u64InRange 1 = true := by decide
  have h2R : u64InRange 2 = true := by decide
  have h3R : u64InRange 3 = true := by decide
  have h4R : u64InRange 4 = true := by decide
  have h5R : u64InRange 5 = true := by decide
  have h6R : u64InRange 6 = true := by decide
  have hR0 : u64InRange (s0.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR1 : u64InRange (s1.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR2 : u64InRange (s2.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR3 : u64InRange (s3.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR4 : u64InRange (s4.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR5 : u64InRange (s5.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR6 : u64InRange (s6.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  have hR7 : u64InRange (s7.toNat + delta.toNat) = true := by
    unfold u64InRange; simp; unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega
  unfold evalProp keyedApplyHandler keyedAcceptCapExpr
  rw [show CANON_EVAL_FUEL = 256 from rfl]
  by_cases hk : key.toNat < 8
  · rcases (show key.toNat = 0 ∨ key.toNat = 1 ∨ key.toNat = 2 ∨ key.toNat = 3 ∨
                 key.toNat = 4 ∨ key.toNat = 5 ∨ key.toNat = 6 ∨ key.toNat = 7 by omega) with
      h | h | h | h | h | h | h | h <;>
    simp [sEnv, pEnv, st, mkKeyedEnv, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq,
          h0R, h1R, h2R, h3R, h4R, h5R, h6R, hCapR, h8R, hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, DBSP_KEYS, h]
  · have hne0 : (key.toNat == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (key.toNat == 1) = false := beq_false_of_ne (by omega)
    have hne2 : (key.toNat == 2) = false := beq_false_of_ne (by omega)
    have hne3 : (key.toNat == 3) = false := beq_false_of_ne (by omega)
    have hne4 : (key.toNat == 4) = false := beq_false_of_ne (by omega)
    have hne5 : (key.toNat == 5) = false := beq_false_of_ne (by omega)
    have hne6 : (key.toNat == 6) = false := beq_false_of_ne (by omega)
    simp [sEnv, pEnv, st, mkKeyedEnv, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq,
          h0R, h1R, h2R, h3R, h4R, h5R, h6R, hCapR, h8R, hR7, DBSP_KEYS, hk, hne0, hne1, hne2, hne3, hne4, hne5, hne6]

private theorem eval_keyed_slot_upd (s_old s_new key delta k : Nat)
    (hkLt : k < 8) (hAddLt : s_old + delta < 2 ^ 64)
    (hNew : s_new = s_old + if key = k then delta else 0)
    (name : String) (oldE curE nextE : CanonEnv)
    (hOld : envLookup oldE name = some (.u64 s_old))
    (hNext : envLookup nextE name = some (.u64 s_new))
    (hKey : envLookup curE "key" = some (.u64 key))
    (hDel : envLookup curE "delta" = some (.u64 delta))
    (fuel : Nat) :
    WrelaCore.Core.Canonical.evalExpr (fuel + 5) oldE curE nextE
      (.binOp .eq (.next name)
        (.binOp .add (.old name) (.ifE (.binOp .eq (.var "key") (.u64Lit k)) (.var "delta") (.u64Lit 0)))) =
    some (.bool true) := by
  have hkR : u64InRange k = true := by unfold u64InRange; simp; omega
  have h0R : u64InRange 0 = true := by decide
  simp only [WrelaCore.Core.Canonical.evalExpr, hOld, hNext, hKey, hDel, hkR, h0R]
  by_cases hkeq : key = k
  · have hAddR : u64InRange (s_old + delta) = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, evalValEq, hkeq, hAddR, hNew]
  · have hBeq : (key == k) = false := beq_false_of_ne hkeq
    have hOldR : u64InRange s_old = true := by unfold u64InRange; simp; omega
    simp [evalBinOp, evalValEq, hBeq, hkeq, hOldR, hNew]

/-- **Shared Target-Independent Transition Refinement #4 (`keyedRunningSumCanon_ir_refines_contract`)**. -/
theorem keyedRunningSumCanon_ir_refines_contract (stWords : List U64) (hStLen : stWords.length = 8)
    (hIdx : Nat) (hh : hIdx < 2) (a0 a1 a2 : U64)
    (hInv : (toTransitionContract keyedRunningSumCanonBehavior).inv
      (wordsToStateEnv (match keyedRunningSumCanonBehavior with | .transition t => t.states | _ => []) stWords))
    (hDom :
      let t := match keyedRunningSumCanonBehavior with | .transition t => t | _ => ⟨"", [], [], [], [], []⟩
      let h := if hIdx = 0 then keyedApplyHandler else keyedQueryHandler
      let argVals := ([a0, a1, a2].take h.params.length).map wordToCanonVal
      (toTransitionContract keyedRunningSumCanonBehavior).dom
        (wordsToStateEnv t.states stWords) (h.name, argVals)) :
    let t := match keyedRunningSumCanonBehavior with | .transition t => t | _ => ⟨"", [], [], [], [], []⟩
    let h := if hIdx = 0 then keyedApplyHandler else keyedQueryHandler
    let sEnv := wordsToStateEnv t.states stWords
    let argVals := ([a0, a1, a2].take h.params.length).map wordToCanonVal
    ∃ res : IRResult,
      evalIRProg keyedRunningSumCanonIR (IRInput.ofMachine stWords (BitVec.ofNat 64 hIdx) a0 a1 a2) = some res ∧
      res.outWords.length = 8 ∧
      res.effects = [] ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      (res.status = 1#64 →
        let nextEnv := wordsToStateEnv t.states res.outWords
        (toTransitionContract keyedRunningSumCanonBehavior).inv nextEnv ∧
        (toTransitionContract keyedRunningSumCanonBehavior).step sEnv (h.name, argVals) nextEnv (.ok (wordToCanonVal res.reply)) []) ∧
      (res.status = 0#64 →
        res.outWords = stWords ∧
        ∀ errW : U64,
          (toTransitionContract keyedRunningSumCanonBehavior).step sEnv (h.name, argVals) sEnv (.reject (wordToCanonVal errW)) []) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hStEq⟩ := list_len8_cases stWords hStLen
  subst hStEq
  have hInvNat := (keyedInv_iff s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat).mp hInv
  rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl
  · -- Handler 0: apply_delta(key, delta)
    have hDelLe : a1.toNat ≤ KEYED_DELTA_CAP :=
      (keyedApply_dom_iff s0 s1 s2 s3 s4 s5 s6 s7 a0 a1).mp hDom
    obtain ⟨res, heval, hOutLen, hEff, hCmd0, _⟩ :=
      keyedRunningSumCanonIR_step_spec [s0, s1, s2, s3, s4, s5, s6, s7] rfl 0#64 a0 a1 a2
    have hC0 := hCmd0 rfl
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hOutEq⟩ := list_len8_cases res.outWords hOutLen
    by_cases hOk : a0.toNat < DBSP_KEYS ∧
        ([s0, s1, s2, s3, s4, s5, s6, s7].getD a0.toNat 0#64).toNat + a1.toNat < 2 ^ 64 ∧
        ([s0, s1, s2, s3, s4, s5, s6, s7].getD a0.toNat 0#64).toNat + a1.toNat ≤ KEYED_SUM_CAP
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hOk)] at hC0
      rcases hC0 with ⟨hSt1, hRep, hEach⟩
      refine ⟨res, heval, hOutLen, hEff, Or.inl hSt1, fun _ => ?_, fun h0 => absurd (hSt1.symm.trans h0) (by decide)⟩
      rw [hOutEq] at hEach ⊢
      have hUpdNat : ∀ k, k < 8 →
          ([v0, v1, v2, v3, v4, v5, v6, v7].getD k 0#64).toNat =
          ([s0, s1, s2, s3, s4, s5, s6, s7].getD k 0#64).toNat + if a0.toNat = k then a1.toNat else 0 := by
        intro k hk
        have he := hEach k hk
        by_cases hkeq : k = a0.toNat
        · subst hkeq; simp only [↓reduceIte] at he ⊢
          rw [he, bv64_add_toNat_lt _ _ hOk.2.1]
        · have hne : a0.toNat ≠ k := Ne.symm hkeq
          simp only [hkeq, hne, ↓reduceIte, Nat.add_zero] at he ⊢
          exact congrArg BitVec.toNat he
      have hV0 := hUpdNat 0 (by decide); have hV1 := hUpdNat 1 (by decide)
      have hV2 := hUpdNat 2 (by decide); have hV3 := hUpdNat 3 (by decide)
      have hV4 := hUpdNat 4 (by decide); have hV5 := hUpdNat 5 (by decide)
      have hV6 := hUpdNat 6 (by decide); have hV7 := hUpdNat 7 (by decide)
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hV0 hV1 hV2 hV3 hV4 hV5 hV6 hV7
      have hNewInv : v0.toNat ≤ KEYED_SUM_CAP ∧ v1.toNat ≤ KEYED_SUM_CAP ∧ v2.toNat ≤ KEYED_SUM_CAP ∧
          v3.toNat ≤ KEYED_SUM_CAP ∧ v4.toNat ≤ KEYED_SUM_CAP ∧ v5.toNat ≤ KEYED_SUM_CAP ∧
          v6.toNat ≤ KEYED_SUM_CAP ∧ v7.toNat ≤ KEYED_SUM_CAP := by
        have hk8 : a0.toNat < 8 := hOk.1
        have hCapA := hOk.2.2
        rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 ∨
                     a0.toNat = 4 ∨ a0.toNat = 5 ∨ a0.toNat = 6 ∨ a0.toNat = 7 by omega) with
          ha | ha | ha | ha | ha | ha | ha | ha <;>
        (rw [ha] at hCapA hV0 hV1 hV2 hV3 hV4 hV5 hV6 hV7;
         simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hCapA;
         simp at hV0 hV1 hV2 hV3 hV4 hV5 hV6 hV7; omega)
      refine ⟨(keyedInv_iff v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat).mpr hNewInv, ?_⟩
      refine ⟨keyedApplyHandler, by simp [keyedRunningSumCanonBehavior], rfl,
        [("key", .u64 a0.toNat), ("delta", .u64 a1.toNat)], rfl,
        fun f hf hnc => by
          simp [keyedRunningSumCanonBehavior, keyedApplyHandler] at hf hnc
          rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
        (keyedApply_accept_iff s0 s1 s2 s3 s4 s5 s6 s7 hInvNat a0 a1 hDelLe).mpr ⟨hOk.1, hOk.2.2⟩,
        rfl, ?_, fun _ hce => by simp [keyedRunningSumCanonBehavior] at hce⟩
      -- ensure
      unfold evalProp keyedApplyHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
      let oldE := mkKeyedEnv s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat
      let nextE := mkKeyedEnv v0.toNat v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat
      let curE := envBind ([("key", .u64 a0.toNat), ("delta", .u64 a1.toNat)] ++ oldE) "result" (.u64 res.reply.toNat)
      have hVAt : [v0, v1, v2, v3, v4, v5, v6, v7].getD a0.toNat 0#64 =
          [s0, s1, s2, s3, s4, s5, s6, s7].getD a0.toNat 0#64 + a1 := by
        have := hEach a0.toNat hOk.1; simpa using this
      have hRepNat : res.reply.toNat = ([v0, v1, v2, v3, v4, v5, v6, v7].getD a0.toNat 0#64).toNat := by
        rw [hRep, ← hVAt]
      have hResEq : WrelaCore.Core.Canonical.evalExpr 255 oldE curE nextE
          (.binOp .eq (.var "result") (keyedLookupExpr CanonExpr.next "key")) = some (.bool true) := by
        have hk8 : a0.toNat < 8 := hOk.1
        rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 ∨
                     a0.toNat = 4 ∨ a0.toNat = 5 ∨ a0.toNat = 6 ∨ a0.toNat = 7 by omega) with
          ha | ha | ha | ha | ha | ha | ha | ha <;>
        (rw [ha] at hRepNat; simp [curE, oldE, nextE, mkKeyedEnv, keyedLookupExpr,
          WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq, u64InRange, ha, hRepNat])
      have hu0 := eval_keyed_slot_upd s0.toNat v0.toNat a0.toNat a1.toNat 0 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV0 "sum0" oldE curE nextE rfl rfl rfl rfl 249
      have hu1 := eval_keyed_slot_upd s1.toNat v1.toNat a0.toNat a1.toNat 1 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV1 "sum1" oldE curE nextE rfl rfl rfl rfl 248
      have hu2 := eval_keyed_slot_upd s2.toNat v2.toNat a0.toNat a1.toNat 2 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV2 "sum2" oldE curE nextE rfl rfl rfl rfl 247
      have hu3 := eval_keyed_slot_upd s3.toNat v3.toNat a0.toNat a1.toNat 3 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV3 "sum3" oldE curE nextE rfl rfl rfl rfl 246
      have hu4 := eval_keyed_slot_upd s4.toNat v4.toNat a0.toNat a1.toNat 4 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV4 "sum4" oldE curE nextE rfl rfl rfl rfl 245
      have hu5 := eval_keyed_slot_upd s5.toNat v5.toNat a0.toNat a1.toNat 5 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV5 "sum5" oldE curE nextE rfl rfl rfl rfl 244
      have hu6 := eval_keyed_slot_upd s6.toNat v6.toNat a0.toNat a1.toNat 6 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV6 "sum6" oldE curE nextE rfl rfl rfl rfl 243
      have hu7 := eval_keyed_slot_upd s7.toNat v7.toNat a0.toNat a1.toNat 7 (by decide) (by unfold KEYED_SUM_CAP KEYED_DELTA_CAP at *; omega) hV7 "sum7" oldE curE nextE rfl rfl rfl rfl 243
      have hAnd : ∀ (f : Nat) (e1 e2 : CanonExpr),
          WrelaCore.Core.Canonical.evalExpr f oldE curE nextE e1 = some (.bool true) →
          WrelaCore.Core.Canonical.evalExpr f oldE curE nextE e2 = some (.bool true) →
          WrelaCore.Core.Canonical.evalExpr (f + 1) oldE curE nextE (.binOp .and e1 e2) = some (.bool true) := by
        intro f e1 e2 h1 h2; simp only [WrelaCore.Core.Canonical.evalExpr, h1, h2, evalBinOp]; rfl
      exact hAnd 255 _ _ hResEq
        (hAnd 254 _ _ hu0 (hAnd 253 _ _ hu1 (hAnd 252 _ _ hu2
          (hAnd 251 _ _ hu3 (hAnd 250 _ _ hu4 (hAnd 249 _ _ hu5 (hAnd 248 _ _ hu6 hu7)))))))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hOk)] at hC0
      rcases hC0 with ⟨hSt0, hSame⟩
      refine ⟨res, heval, hOutLen, hEff, Or.inr hSt0, fun h1 => absurd (hSt0.symm.trans h1) (by decide),
        fun _ => ⟨hSame, fun errW => ?_⟩⟩
      refine ⟨keyedApplyHandler, by simp [keyedRunningSumCanonBehavior], rfl,
        [("key", .u64 a0.toNat), ("delta", .u64 a1.toNat)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      have ⟨hk, hle⟩ := (keyedApply_accept_iff s0 s1 s2 s3 s4 s5 s6 s7 hInvNat a0 a1 hDelLe).mp hAcc
      exact hOk ⟨hk, by unfold KEYED_SUM_CAP at hle; omega, hle⟩
  · -- Handler 1: query(key)
    obtain ⟨res, heval, hOutLen, hEff, _, hCmd1⟩ :=
      keyedRunningSumCanonIR_step_spec [s0, s1, s2, s3, s4, s5, s6, s7] rfl 1#64 a0 a1 a2
    have hC1 := hCmd1 rfl
    by_cases hk : a0.toNat < DBSP_KEYS
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hC1
      rcases hC1 with ⟨hSt1, hRep, hSame⟩
      refine ⟨res, heval, hOutLen, hEff, Or.inl hSt1, fun _ => ?_, fun h0 => absurd (hSt1.symm.trans h0) (by decide)⟩
      rw [hSame]
      refine ⟨hInv, keyedQueryHandler, by simp [keyedRunningSumCanonBehavior], rfl,
        [("key", .u64 a0.toNat)], rfl, fun _ _ _ => rfl, ?_, rfl, ?_, fun _ hce => by simp [keyedRunningSumCanonBehavior] at hce⟩
      · unfold evalProp keyedQueryHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
        have hk8 : a0.toNat < 8 := hk
        simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange, hk8]
      · unfold evalProp keyedQueryHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
        have hk8 : a0.toNat < 8 := hk
        rcases (show a0.toNat = 0 ∨ a0.toNat = 1 ∨ a0.toNat = 2 ∨ a0.toNat = 3 ∨
                     a0.toNat = 4 ∨ a0.toNat = 5 ∨ a0.toNat = 6 ∨ a0.toNat = 7 by omega) with
          ha | ha | ha | ha | ha | ha | ha | ha <;>
        (rw [ha] at hRep; simp [keyedLookupExpr, WrelaCore.Core.Canonical.evalExpr, envBind, envLookup,
          evalBinOp, evalValEq, u64InRange, wordsToStateEnv, keyedRunningSumCanonBehavior, wordToCanonVal, ha, hRep])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at hC1
      rcases hC1 with ⟨hSt0, hSame⟩
      refine ⟨res, heval, hOutLen, hEff, Or.inr hSt0, fun h1 => absurd (hSt0.symm.trans h1) (by decide),
        fun _ => ⟨hSame, fun errW => ?_⟩⟩
      refine ⟨keyedQueryHandler, by simp [keyedRunningSumCanonBehavior], rfl,
        [("key", .u64 a0.toNat)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      unfold evalProp keyedQueryHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange] at hAcc
      exact hk hAcc

/-- **Shared Target-Independent Transition Refinement #6 (`seqCounterCanon_ir_refines_contract`)**.
    NOTE: Explicitly sequential single-writer transitions ONLY — NOT a concurrency proof. -/
theorem seqCounterCanon_ir_refines_contract (stWords : List U64) (hStLen : stWords.length = 2)
    (hIdx : Nat) (hh : hIdx < 2) (a0 a1 a2 : U64)
    (hInv : (toTransitionContract seqCounterCanonBehavior).inv
      (wordsToStateEnv (match seqCounterCanonBehavior with | .transition t => t.states | _ => []) stWords)) :
    let t := match seqCounterCanonBehavior with | .transition t => t | _ => ⟨"", [], [], [], [], []⟩
    let h := if hIdx = 0 then seqCounterIncHandler else seqCounterReadHandler
    let sEnv := wordsToStateEnv t.states stWords
    let argVals := ([a0, a1, a2].take h.params.length).map wordToCanonVal
    ∃ res : IRResult,
      evalIRProg seqCounterIR (IRInput.ofMachine stWords (BitVec.ofNat 64 hIdx) a0 a1 a2) = some res ∧
      res.outWords.length = 2 ∧
      res.effects = [] ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      (res.status = 1#64 →
        let nextEnv := wordsToStateEnv t.states res.outWords
        (toTransitionContract seqCounterCanonBehavior).inv nextEnv ∧
        (toTransitionContract seqCounterCanonBehavior).step sEnv (h.name, argVals) nextEnv (.ok (wordToCanonVal res.reply)) []) ∧
      (res.status = 0#64 →
        res.outWords = stWords ∧
        ∀ errW : U64,
          (toTransitionContract seqCounterCanonBehavior).step sEnv (h.name, argVals) sEnv (.reject (wordToCanonVal errW)) []) := by
  obtain ⟨c, m, hStEq⟩ := list_len2_cases stWords hStLen
  subst hStEq
  have hInvNat : c.toNat ≤ m.toNat ∧ m.toNat ≤ 1000000 := (seqCounter_inv_iff c m).mp hInv
  have hSubNat : (m - c).toNat = m.toNat - c.toNat := bv64_sub_toNat_le m c hInvNat.1
  have hPre :
      ∀ (cmd x0 x1 x2 : U64),
        evalIRProg seqCounterIR (IRInput.ofMachine [c, m] cmd x0 x1 x2) =
        if cmd = 0#64 then
          if a0_ok : x0.toNat ≤ m.toNat - c.toNat then
            some { status := 1#64, reply := c + x0, outWords := [c + x0, m], effects := [] }
          else
            some { status := 0#64, reply := 1#64, outWords := [c, m], effects := [] }
        else if cmd = 1#64 then
          some { status := 1#64, reply := c, outWords := [c, m], effects := [] }
        else
          some { status := 0#64, reply := 2#64, outWords := [c, m], effects := [] } := by
    intro cmd x0 x1 x2
    have hRng2 : List.range 2 = [0, 1] := rfl
    unfold evalIRProg; dsimp only
    simp only [seqCounterIR, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst]
    rw [evalIRStmt_loadWord_ok .machine 7 .inBuf 5 _ (by simp [IRState.setSlot]; decide)]; dsimp only
    rw [evalIRStmt_loadWord_ok .machine 8 .inBuf 6 _ (by simp [IRState.setSlot]; decide)]; dsimp only
    rw [evalIRStmt_storeWord_ok .machine .outBuf 5 7 _ (by simp [IRState.setSlot]; decide)]; dsimp only
    rw [evalIRStmt_storeWord_ok .machine .outBuf 6 8 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
    simp only [evalIRStmt_eq]
    by_cases hc0 : cmd = 0#64
    · subst hc0
      rw [evalIRStmt_ifThenElse_true .machine 9 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
      simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_sub, evalIRStmt_ule]
      have hUleEq : (!BitVec.ult (m - c) x0) = decide (x0.toNat ≤ m.toNat - c.toNat) := by
        unfold BitVec.ult; rw [hSubNat]
        by_cases hle : x0.toNat ≤ m.toNat - c.toNat
        · have hnot : ¬ (m.toNat - c.toNat < x0.toNat) := by omega
          simp [hle, hnot]
        · have hlt : m.toNat - c.toNat < x0.toNat := by omega
          simp [hle, hlt]
      by_cases hle : x0.toNat ≤ m.toNat - c.toNat
      · rw [evalIRStmt_ifThenElse_true .machine 11 _ _ _ (by
            simp [IRState.setSlot, IRState.writeBuf, IRState.readBuf, initIRState, IRInput.ofMachine, hUleEq, hle])]
        simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_add]
        rw [evalIRStmt_storeWord_ok .machine .outBuf 5 7 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only
        simp [evalIRStmt_returnOk, readIROutWords, hRng2, IRState.writeBuf, IRState.setSlot, IRState.readBuf, initIRState, IRInput.ofMachine, hle]
      · rw [evalIRStmt_ifThenElse_false .machine 11 _ _ _ (by
            simp [IRState.setSlot, IRState.writeBuf, IRState.readBuf, initIRState, IRInput.ofMachine, hUleEq, hle])]
        simp [evalIRStmt_returnReject_machine, readIROutWords, hRng2, IRState.writeBuf, IRState.setSlot, IRState.readBuf, initIRState, IRInput.ofMachine, hle]
    · have hbf0 : (cmd == 0#64) = false := beq_false_of_ne hc0
      rw [evalIRStmt_ifThenElse_false .machine 9 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine, hbf0])]
      simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
      by_cases hc1 : cmd = 1#64
      · subst hc1
        rw [evalIRStmt_ifThenElse_true .machine 9 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
        simp [evalIRStmt_returnOk, readIROutWords, hRng2, IRState.writeBuf, IRState.setSlot, IRState.readBuf, initIRState, IRInput.ofMachine]
      · have hbf1 : (cmd == 1#64) = false := beq_false_of_ne hc1
        rw [evalIRStmt_ifThenElse_false .machine 9 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine, hbf1])]
        simp [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_returnReject_machine,
              readIROutWords, hRng2, IRState.writeBuf, IRState.setSlot, IRState.readBuf, initIRState, IRInput.ofMachine, hc0, hc1]
  rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl
  · -- Handler 0: inc(delta)
    have hev := hPre 0#64 a0 a1 a2
    simp only [↓reduceIte] at hev
    by_cases hle : a0.toNat ≤ m.toNat - c.toNat
    · simp only [hle, ↓reduceDIte] at hev
      have hAddNat : (c + a0).toNat = c.toNat + a0.toNat := bv64_add_toNat_lt c a0 (by omega)
      refine ⟨_, hev, rfl, rfl, Or.inl rfl, fun _ => ?_, fun h0 => by simp at h0⟩
      refine ⟨(seqCounter_inv_iff (c + a0) m).mpr ⟨by omega, hInvNat.2⟩,
        seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 a0.toNat)], rfl,
        fun f hf hnc => by
          simp [seqCounterCanonBehavior, seqCounterIncHandler] at hf hnc
          rcases hf with rfl | rfl
          · simp at hnc
          · rfl,
        ?_, rfl, ?_, fun ce hce => by
          simp only [seqCounterCanonBehavior, List.mem_singleton] at hce; subst hce
          exact ⟨.u64 m.toNat, rfl, rfl⟩⟩
      · unfold evalProp seqCounterIncHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
        have hSubOk : c.toNat ≤ m.toNat := hInvNat.1
        simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordsToStateEnv,
              seqCounterCanonBehavior, wordToCanonVal, hSubOk, hle]
      · unfold evalProp seqCounterIncHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
        have hAddR : u64InRange (c.toNat + a0.toNat) = true := by unfold u64InRange; simp; omega
        simp [WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq,
              wordsToStateEnv, seqCounterCanonBehavior, wordToCanonVal, hAddNat, hAddR]
    · simp only [hle, ↓reduceDIte] at hev
      refine ⟨_, hev, rfl, rfl, Or.inr rfl, fun h1 => by simp at h1, fun _ => ⟨rfl, fun errW => ?_⟩⟩
      refine ⟨seqCounterIncHandler, by simp [seqCounterCanonBehavior], rfl, [("delta", .u64 a0.toNat)], rfl,
        fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      unfold evalProp seqCounterIncHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
      have hSubOk : c.toNat ≤ m.toNat := hInvNat.1
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, wordsToStateEnv,
            seqCounterCanonBehavior, wordToCanonVal, hSubOk] at hAcc
      exact hle hAcc
  · -- Handler 1: read()
    have hev := hPre 1#64 a0 a1 a2
    simp only [show (1#64 : U64) ≠ 0#64 by decide, ↓reduceIte] at hev
    refine ⟨_, hev, rfl, rfl, Or.inl rfl, fun _ => ?_, fun h0 => by simp at h0⟩
    refine ⟨hInv, seqCounterReadHandler, by simp [seqCounterCanonBehavior], rfl, [], rfl,
      fun _ _ _ => rfl, rfl, rfl, ?_, fun ce hce => by
        simp only [seqCounterCanonBehavior, List.mem_singleton] at hce; subst hce
        exact ⟨.u64 m.toNat, rfl, rfl⟩⟩
    unfold evalProp seqCounterReadHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
    simp [WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq,
          wordsToStateEnv, seqCounterCanonBehavior, wordToCanonVal]

private theorem auctionInv_iff (p bc wb wv lb : U64) :
    (toTransitionContract secretAuctionCanonBehavior).inv
      [("phase", .u64 p.toNat), ("bid_count", .u64 bc.toNat), ("win_bidder", .u64 wb.toNat),
       ("win_bid", .u64 wv.toNat), ("loser_bid", .u64 lb.toNat)] ↔
    (p.toNat ≤ 2 ∧ bc.toNat ≤ 64) := by
  let env : CanonEnv := [("phase", .u64 p.toNat), ("bid_count", .u64 bc.toNat), ("win_bidder", .u64 wb.toNat),
                         ("win_bid", .u64 wv.toNat), ("loser_bid", .u64 lb.toNat)]
  have hEv : WrelaCore.Core.Canonical.evalExpr 256 env env env
      (.binOp .and (.binOp .le (.var "phase") (.u64Lit 2)) (.binOp .le (.var "bid_count") (.u64Lit 64))) =
      some (.bool (decide (p.toNat ≤ 2) && decide (bc.toNat ≤ 64))) := by
    simp [env, WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, u64InRange]
  constructor
  · intro h
    have hi := h (.binOp .and (.binOp .le (.var "phase") (.u64Lit 2)) (.binOp .le (.var "bid_count") (.u64Lit 64)))
      (by simp [secretAuctionCanonBehavior])
    unfold evalProp at hi; rw [show CANON_EVAL_FUEL = 256 from rfl, hEv] at hi
    simp only [Option.some.injEq, CanonVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi
  · rintro ⟨h1, h2⟩ invE hmem
    simp only [secretAuctionCanonBehavior, List.mem_singleton] at hmem; subst hmem
    unfold evalProp; rw [show CANON_EVAL_FUEL = 256 from rfl, hEv]
    simp [h1, h2]

private theorem auctionCanon_open_any (st : List U64) (a0 a1 a2 : U64) :
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 0#64 a0 a1 a2) =
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 0#64 0#64 0#64 0#64) := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 0#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq]
    repeat (rw [evalIRStmt_storeWord_ok .machine .outBuf _ _ _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only)
    simp [evalIRStmt_returnOk, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 0#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp [evalIRStmt_returnReject_machine, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]

private theorem auctionCanon_submit_any (st : List U64) (a0 a1 a2 : U64) :
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 1#64 a0 a1 a2) =
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 1#64 a0 a1 0#64) := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 1#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_assignConst, evalIRStmt_ult]
    by_cases hc : BitVec.ult (st[1]?.getD 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS) = true
    · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hc])]
      rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hc])]
      simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_ult, evalIRStmt_select, evalIRStmt_add]
      repeat (rw [evalIRStmt_storeWord_ok .machine .outBuf _ _ _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]; dsimp only)
      cases hcmp : BitVec.ult (st[3]?.getD 0#64) a1 <;>
        simp [evalIRStmt_returnOk, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState, IRInput.ofMachine, hcmp]
    · have hcf : BitVec.ult (st[1]?.getD 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS) = false := by
        cases h : BitVec.ult (st[1]?.getD 0#64) (BitVec.ofNat 64 AUCTION_MAX_BIDS)
        · rfl
        · exact absurd h hc
      rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hcf])]
      rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hcf])]
      simp [evalIRStmt_returnReject_machine, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 1#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp [evalIRStmt_returnReject_machine, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]

private theorem auctionCanon_close_any (st : List U64) (a0 a1 a2 : U64) :
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 2#64 a0 a1 a2) =
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 2#64 0#64 0#64 0#64) := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 1#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq]
    rw [evalIRStmt_storeWord_ok .machine .outBuf 5 7 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]
    rw [evalIRStmt_storeWord_ok .machine .outBuf 5 7 _ (by simp [IRState.setSlot, IRState.writeBuf]; decide)]
    simp [evalIRStmt_returnOk, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 1#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp [evalIRStmt_returnReject_machine, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]

private theorem auctionCanon_reveal_any (st : List U64) (a0 a1 a2 : U64) :
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 3#64 a0 a1 a2) =
    evalIRProg secretAuctionCanonIR (IRInput.ofMachine st 3#64 0#64 0#64 0#64) := by
  have hOutW : secretAuctionCanonIR.outWords = 5 := rfl
  have hRng5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold evalIRProg; dsimp only
  rw [show secretAuctionCanonIR.mode = .machine from rfl, auctionCanon_eval_prefix, auctionCanon_eval_prefix]
  simp only [auctionCanonDispatchBody, IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState, IRInput.ofMachine])]
  simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_eq]
  by_cases hp : st[0]?.getD 0#64 = 2#64
  · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hp])]
    simp only [IRStmt.seqList, evalIRStmt_seq, evalIRStmt_ugt]
    by_cases hb : BitVec.ult 0#64 (st[1]?.getD 0#64) = true
    · rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hb])]
      rw [evalIRStmt_ifThenElse_true .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hb])]
      simp only [IRStmt.seqList, evalIRStmt_seq]
      rw [evalIRStmt_emitEffect_ok .machine 5 12 13 11 _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState]; decide)]
      rw [evalIRStmt_emitEffect_ok .machine 5 12 13 11 _ (by simp [IRState.setSlot, IRState.writeBuf, initIRState]; decide)]
      simp [evalIRStmt_returnOk, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState, IRState.pushEffect]
    · have hbf : BitVec.ult 0#64 (st[1]?.getD 0#64) = false := by
        cases h : BitVec.ult 0#64 (st[1]?.getD 0#64)
        · rfl
        · exact absurd h hb
      rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
      rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
      simp [evalIRStmt_returnReject_machine, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]
  · have hbf : (st[0]?.getD 0#64 == 2#64) = false := beq_false_of_ne hp
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    rw [evalIRStmt_ifThenElse_false .machine 15 _ _ _ (by simp [IRState.setSlot, IRState.writeBuf, hbf])]
    simp [evalIRStmt_returnReject_machine, hOutW, readIROutWords, hRng5, IRState.writeBuf, IRState.setSlot, initIRState]

private def auctionHandlerAt : Nat → CanonHandler
  | 0 => auctionOpenHandler
  | 1 => auctionSubmitHandler
  | 2 => auctionCloseHandler
  | _ => auctionRevealHandler

/-- **Shared Target-Independent Transition Refinement #7 (`secretAuctionCanon_ir_refines_contract`)**. -/
theorem secretAuctionCanon_ir_refines_contract (stWords : List U64) (hStLen : stWords.length = 5)
    (hIdx : Nat) (hh : hIdx < 4) (a0 a1 a2 : U64)
    (hInv : (toTransitionContract secretAuctionCanonBehavior).inv
      (wordsToStateEnv (match secretAuctionCanonBehavior with | .transition t => t.states | _ => []) stWords)) :
    let t := match secretAuctionCanonBehavior with | .transition t => t | _ => ⟨"", [], [], [], [], []⟩
    let h := auctionHandlerAt hIdx
    let sEnv := wordsToStateEnv t.states stWords
    let argVals := ([a0, a1, a2].take h.params.length).map wordToCanonVal
    ∃ res : IRResult,
      evalIRProg secretAuctionCanonIR (IRInput.ofMachine stWords (BitVec.ofNat 64 hIdx) a0 a1 a2) = some res ∧
      res.outWords.length = 5 ∧
      res.effects.length ≤ 1 ∧
      (res.status = 1#64 ∨ res.status = 0#64) ∧
      (res.status = 1#64 →
        let nextEnv := wordsToStateEnv t.states res.outWords
        ∃ canonEffs : List (String × List CanonVal),
          (res.effects = [] ∧ canonEffs = [] ∨
           (hIdx = 3 ∧ res.effects = [{ tag := 0#64, arg0 := stWords.getD 2 0#64, arg1 := stWords.getD 3 0#64, arg2 := stWords.getD 1 0#64 }] ∧
            canonEffs = [("winner_revealed", [.u64 (stWords.getD 2 0#64).toNat, .u64 (stWords.getD 3 0#64).toNat, .u64 (stWords.getD 1 0#64).toNat])])) ∧
          (toTransitionContract secretAuctionCanonBehavior).inv nextEnv ∧
          (toTransitionContract secretAuctionCanonBehavior).step sEnv (h.name, argVals) nextEnv (.ok (wordToCanonVal res.reply)) canonEffs) ∧
      (res.status = 0#64 →
        res.outWords = stWords ∧ res.effects = [] ∧
        ∀ errW : U64,
          (toTransitionContract secretAuctionCanonBehavior).step sEnv (h.name, argVals) sEnv (.reject (wordToCanonVal errW)) []) := by
  obtain ⟨p, bc, wb, wv, lb, hStEq⟩ := list_len5_cases stWords hStLen
  subst hStEq
  have hInvNat : p.toNat ≤ 2 ∧ bc.toNat ≤ 64 := (auctionInv_iff p bc wb wv lb).mp hInv
  rcases (show hIdx = 0 ∨ hIdx = 1 ∨ hIdx = 2 ∨ hIdx = 3 by omega) with rfl | rfl | rfl | rfl
  · -- Handler 0: open()
    obtain ⟨res, hev, hBin, hOut, hDec, hEff⟩ := secretAuctionCanonIR_eval_spec [p, bc, wb, wv, lb] .openAuction
    have hev' : evalIRProg secretAuctionCanonIR (IRInput.ofMachine [p, bc, wb, wv, lb] 0#64 a0 a1 a2) = some res := by
      rw [auctionCanon_open_any]; exact hev
    by_cases hp : p = 0#64
    · subst hp
      change res.outWords = [1#64, 0#64, 0#64, 0#64, 0#64] at hOut
      change decodeAuctionOutcome res.status res.reply = Outcome.ok 0#64 at hDec
      change res.effects = [] at hEff
      have hSt1 : res.status = 1#64 ∧ res.reply = 0#64 := by
        unfold decodeAuctionOutcome at hDec
        by_cases hs : res.status = 1#64
        · simp [hs] at hDec; exact ⟨hs, hDec⟩
        · simp [hs] at hDec
      refine ⟨res, hev', by rw [hOut]; rfl, by rw [hEff]; decide, Or.inl hSt1.1, fun _ => ?_,
        fun h0 => absurd (hSt1.1.symm.trans h0) (by decide)⟩
      refine ⟨[], Or.inl ⟨hEff, rfl⟩, ?_, ?_⟩
      · rw [hOut]; exact (auctionInv_iff 1#64 0#64 0#64 0#64 0#64).mpr ⟨by decide, by decide⟩
      · rw [hOut, hSt1.2]
        refine ⟨auctionOpenHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl,
          fun f hf hnc => by
            simp [secretAuctionCanonBehavior, auctionOpenHandler] at hf hnc
            rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp at hnc,
          rfl, rfl, rfl, fun _ hce => by simp [secretAuctionCanonBehavior] at hce⟩
    · have hbf : (p == 0#64) = false := beq_false_of_ne hp
      let stepPair : List U64 × Outcome U64 AuctionErr × List EffectRecord :=
        if (p == 0#64) = true then ([1#64, 0#64, 0#64, 0#64, 0#64], Outcome.ok 0#64, [])
        else ([p, bc, wb, wv, lb], Outcome.reject AuctionErr.invalidTransition, [])
      have hOut' : res.outWords = stepPair.1 := hOut
      have hDec' : decodeAuctionOutcome res.status res.reply = stepPair.2.1 := hDec
      have hEff' : res.effects = stepPair.2.2.map (fun e => { tag := 0#64, arg0 := e.arg0, arg1 := e.arg1, arg2 := e.arg2 }) := hEff
      simp only [stepPair, hbf, Bool.false_eq_true, ↓reduceIte, List.map_nil] at hOut' hDec' hEff'
      have hSt0 : res.status = 0#64 := by
        rcases hBin with h1 | h0
        · unfold decodeAuctionOutcome at hDec'; simp [h1] at hDec'
        · exact h0
      refine ⟨res, hev', by rw [hOut']; rfl, by rw [hEff']; decide, Or.inr hSt0,
        fun h1 => absurd (hSt0.symm.trans h1) (by decide), fun _ => ⟨hOut', hEff', fun errW => ?_⟩⟩
      refine ⟨auctionOpenHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      unfold evalProp auctionOpenHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
            wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal] at hAcc
      exact hp (BitVec.eq_of_toNat_eq hAcc)
  · -- Handler 1: submit_bid(bidder, amount)
    obtain ⟨res, hev, hBin, hOut, hDec, hEff⟩ := secretAuctionCanonIR_eval_spec [p, bc, wb, wv, lb] (.submitBid a0 a1)
    have hev' : evalIRProg secretAuctionCanonIR (IRInput.ofMachine [p, bc, wb, wv, lb] 1#64 a0 a1 a2) = some res := by
      rw [auctionCanon_submit_any]; exact hev
    have hMaxEq : BitVec.ult bc (BitVec.ofNat 64 AUCTION_MAX_BIDS) = decide (bc.toNat < 64) := by
      unfold BitVec.ult AUCTION_MAX_BIDS; simp
    let isH := BitVec.ult wv a1
    let stepPair : List U64 × Outcome U64 AuctionErr × List EffectRecord :=
      if ((p == 1#64) && BitVec.ult bc (BitVec.ofNat 64 AUCTION_MAX_BIDS)) = true then
        ([1#64, bc + 1#64, if isH then a0 else wb, if isH then a1 else wv, if isH then wv else a1],
         Outcome.ok (bc + 1#64), [])
      else ([p, bc, wb, wv, lb], Outcome.reject AuctionErr.invalidTransition, [])
    have hOut0 : res.outWords = stepPair.1 := hOut
    have hDec0 : decodeAuctionOutcome res.status res.reply = stepPair.2.1 := hDec
    have hEff0 : res.effects = stepPair.2.2.map (fun e => { tag := 0#64, arg0 := e.arg0, arg1 := e.arg1, arg2 := e.arg2 }) := hEff
    by_cases hOk : p = 1#64 ∧ bc.toNat < 64
    · rcases hOk with ⟨rfl, hbc⟩
      have hCondT : ((1#64 == 1#64) && BitVec.ult bc (BitVec.ofNat 64 AUCTION_MAX_BIDS)) = true := by
        rw [hMaxEq]; simp [hbc]
      simp only [stepPair, hCondT, ↓reduceIte, List.map_nil] at hOut0 hDec0 hEff0
      have hSt1 : res.status = 1#64 ∧ res.reply = bc + 1#64 := by
        unfold decodeAuctionOutcome at hDec0
        by_cases hs : res.status = 1#64
        · simp [hs] at hDec0; exact ⟨hs, hDec0⟩
        · simp [hs] at hDec0
      have hBcAdd : (bc + 1#64).toNat = bc.toNat + 1 := bv64_add_toNat_lt bc 1#64 (by omega)
      refine ⟨res, hev', by rw [hOut0]; rfl, by rw [hEff0]; simp, Or.inl hSt1.1, fun _ => ?_,
        fun h0 => absurd (hSt1.1.symm.trans h0) (by decide)⟩
      refine ⟨[], Or.inl ⟨hEff0, rfl⟩, ?_, ?_⟩
      · rw [hOut0]
        exact (auctionInv_iff 1#64 (bc + 1#64) _ _ _).mpr ⟨by decide, by omega⟩
      · rw [hOut0, hSt1.2]
        refine ⟨auctionSubmitHandler, by simp [secretAuctionCanonBehavior], rfl,
          [("bidder", .u64 a0.toNat), ("amount", .u64 a1.toNat)], rfl,
          fun f hf hnc => by
            simp [secretAuctionCanonBehavior, auctionSubmitHandler] at hf hnc
            rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | (simp at hnc; done) | rfl,
          ?_, rfl, ?_, fun _ hce => by simp [secretAuctionCanonBehavior] at hce⟩
        · unfold evalProp auctionSubmitHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
          simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
                wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal, hbc]
        · unfold evalProp auctionSubmitHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
          have hAddLt : bc.toNat + 1 < 18446744073709551616 := by omega
          by_cases hlt : wv.toNat < a1.toNat
          · have hIsT : isH = true := by simp [isH, BitVec.ult, hlt]
            simp only [hIsT, ↓reduceIte]
            simp [WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq, u64InRange,
                  wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal, hBcAdd, hAddLt, gt_iff_lt, hlt]
          · have hIsF : isH = false := by simp [isH, BitVec.ult, hlt]
            simp only [hIsF, Bool.false_eq_true, ↓reduceIte]
            simp [WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq, u64InRange,
                  wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal, hBcAdd, hAddLt, gt_iff_lt, hlt]
    · have hCondF : ((p == 1#64) && BitVec.ult bc (BitVec.ofNat 64 AUCTION_MAX_BIDS)) = false := by
        rw [hMaxEq]
        by_cases hp : p = 1#64
        · subst hp; have hnb : ¬ (bc.toNat < 64) := fun hb => hOk ⟨rfl, hb⟩; simp [hnb]
        · simp [beq_false_of_ne hp]
      simp only [stepPair, hCondF, Bool.false_eq_true, ↓reduceIte, List.map_nil] at hOut0 hDec0 hEff0
      have hSt0 : res.status = 0#64 := by
        rcases hBin with h1 | h0
        · unfold decodeAuctionOutcome at hDec0; simp [h1] at hDec0
        · exact h0
      refine ⟨res, hev', by rw [hOut0]; rfl, by rw [hEff0]; decide, Or.inr hSt0,
        fun h1 => absurd (hSt0.symm.trans h1) (by decide), fun _ => ⟨hOut0, hEff0, fun errW => ?_⟩⟩
      refine ⟨auctionSubmitHandler, by simp [secretAuctionCanonBehavior], rfl,
        [("bidder", .u64 a0.toNat), ("amount", .u64 a1.toNat)], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      unfold evalProp auctionSubmitHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
            wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal] at hAcc
      exact hOk ⟨BitVec.eq_of_toNat_eq hAcc.1, hAcc.2⟩
  · -- Handler 2: close()
    obtain ⟨res, hev, hBin, hOut, hDec, hEff⟩ := secretAuctionCanonIR_eval_spec [p, bc, wb, wv, lb] .closeAuction
    have hev' : evalIRProg secretAuctionCanonIR (IRInput.ofMachine [p, bc, wb, wv, lb] 2#64 a0 a1 a2) = some res := by
      rw [auctionCanon_close_any]; exact hev
    let stepPair : List U64 × Outcome U64 AuctionErr × List EffectRecord :=
      if (p == 1#64) = true then ([2#64, bc, wb, wv, lb], Outcome.ok bc, [])
      else ([p, bc, wb, wv, lb], Outcome.reject AuctionErr.invalidTransition, [])
    have hOut0 : res.outWords = stepPair.1 := hOut
    have hDec0 : decodeAuctionOutcome res.status res.reply = stepPair.2.1 := hDec
    have hEff0 : res.effects = stepPair.2.2.map (fun e => { tag := 0#64, arg0 := e.arg0, arg1 := e.arg1, arg2 := e.arg2 }) := hEff
    by_cases hp : p = 1#64
    · subst hp
      simp only [stepPair, beq_self_eq_true, ↓reduceIte, List.map_nil] at hOut0 hDec0 hEff0
      have hSt1 : res.status = 1#64 ∧ res.reply = bc := by
        unfold decodeAuctionOutcome at hDec0
        by_cases hs : res.status = 1#64
        · simp [hs] at hDec0; exact ⟨hs, hDec0⟩
        · simp [hs] at hDec0
      refine ⟨res, hev', by rw [hOut0]; rfl, by rw [hEff0]; simp, Or.inl hSt1.1, fun _ => ?_,
        fun h0 => absurd (hSt1.1.symm.trans h0) (by decide)⟩
      refine ⟨[], Or.inl ⟨hEff0, rfl⟩, ?_, ?_⟩
      · rw [hOut0]; exact (auctionInv_iff 2#64 bc wb wv lb).mpr ⟨by decide, hInvNat.2⟩
      · rw [hOut0, hSt1.2]
        refine ⟨auctionCloseHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl,
          fun f hf hnc => by
            simp [secretAuctionCanonBehavior, auctionCloseHandler] at hf hnc
            rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | (simp at hnc; done) | rfl,
          rfl, rfl, ?_, fun _ hce => by simp [secretAuctionCanonBehavior] at hce⟩
        unfold evalProp auctionCloseHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
        simp [WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq, u64InRange,
              wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal]
    · have hbf : (p == 1#64) = false := beq_false_of_ne hp
      simp only [stepPair, hbf, Bool.false_eq_true, ↓reduceIte, List.map_nil] at hOut0 hDec0 hEff0
      have hSt0 : res.status = 0#64 := by
        rcases hBin with h1 | h0
        · unfold decodeAuctionOutcome at hDec0; simp [h1] at hDec0
        · exact h0
      refine ⟨res, hev', by rw [hOut0]; rfl, by rw [hEff0]; decide, Or.inr hSt0,
        fun h1 => absurd (hSt0.symm.trans h1) (by decide), fun _ => ⟨hOut0, hEff0, fun errW => ?_⟩⟩
      refine ⟨auctionCloseHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      unfold evalProp auctionCloseHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
            wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal] at hAcc
      exact hp (BitVec.eq_of_toNat_eq hAcc)
  · -- Handler 3: reveal_winner()
    obtain ⟨res, hev, hBin, hOut, hDec, hEff⟩ := secretAuctionCanonIR_eval_spec [p, bc, wb, wv, lb] .revealWinner
    have hev' : evalIRProg secretAuctionCanonIR (IRInput.ofMachine [p, bc, wb, wv, lb] 3#64 a0 a1 a2) = some res := by
      rw [auctionCanon_reveal_any]; exact hev
    have hGt0 : BitVec.ult 0#64 bc = decide (bc.toNat > 0) := by unfold BitVec.ult; simp
    let stepPair : List U64 × Outcome U64 AuctionErr × List EffectRecord :=
      if ((p == 2#64) && BitVec.ult 0#64 bc) = true then
        ([2#64, bc, wb, wv, lb], Outcome.ok wb, [{ tag := 1#64, arg0 := wb, arg1 := wv, arg2 := bc }])
      else ([p, bc, wb, wv, lb], Outcome.reject AuctionErr.invalidTransition, [])
    have hOut0 : res.outWords = stepPair.1 := hOut
    have hDec0 : decodeAuctionOutcome res.status res.reply = stepPair.2.1 := hDec
    have hEff0 : res.effects = stepPair.2.2.map (fun e => { tag := 0#64, arg0 := e.arg0, arg1 := e.arg1, arg2 := e.arg2 }) := hEff
    by_cases hOk : p = 2#64 ∧ bc.toNat > 0
    · rcases hOk with ⟨rfl, hbc⟩
      have hCondT : ((2#64 == 2#64) && BitVec.ult 0#64 bc) = true := by rw [hGt0]; simp [hbc]
      simp only [stepPair, hCondT, ↓reduceIte, List.map_cons, List.map_nil] at hOut0 hDec0 hEff0
      have hSt1 : res.status = 1#64 ∧ res.reply = wb := by
        unfold decodeAuctionOutcome at hDec0
        by_cases hs : res.status = 1#64
        · simp [hs] at hDec0; exact ⟨hs, hDec0⟩
        · simp [hs] at hDec0
      refine ⟨res, hev', by rw [hOut0]; rfl, by rw [hEff0]; simp, Or.inl hSt1.1, fun _ => ?_,
        fun h0 => absurd (hSt1.1.symm.trans h0) (by decide)⟩
      refine ⟨[("winner_revealed", [.u64 wb.toNat, .u64 wv.toNat, .u64 bc.toNat])],
        Or.inr ⟨rfl, hEff0, rfl⟩, ?_, ?_⟩
      · rw [hOut0]; exact hInv
      · rw [hOut0, hSt1.2]
        refine ⟨auctionRevealHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl,
          fun _ _ _ => rfl, ?_, rfl, ?_, fun _ hce => by simp [secretAuctionCanonBehavior] at hce⟩
        · unfold evalProp auctionRevealHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
          simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
                wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal, hbc]
        · unfold evalProp auctionRevealHandler; rw [show CANON_EVAL_FUEL = 256 from rfl]
          simp [WrelaCore.Core.Canonical.evalExpr, envBind, envLookup, evalBinOp, evalValEq, u64InRange,
                wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal]
    · have hCondF : ((p == 2#64) && BitVec.ult 0#64 bc) = false := by
        rw [hGt0]
        by_cases hp : p = 2#64
        · subst hp; have hnb : ¬ (bc.toNat > 0) := fun hb => hOk ⟨rfl, hb⟩; simp [hnb]
        · simp [beq_false_of_ne hp]
      simp only [stepPair, hCondF, Bool.false_eq_true, ↓reduceIte, List.map_nil] at hOut0 hDec0 hEff0
      have hSt0 : res.status = 0#64 := by
        rcases hBin with h1 | h0
        · unfold decodeAuctionOutcome at hDec0; simp [h1] at hDec0
        · exact h0
      refine ⟨res, hev', by rw [hOut0]; rfl, by rw [hEff0]; decide, Or.inr hSt0,
        fun h1 => absurd (hSt0.symm.trans h1) (by decide), fun _ => ⟨hOut0, hEff0, fun errW => ?_⟩⟩
      refine ⟨auctionRevealHandler, by simp [secretAuctionCanonBehavior], rfl, [], rfl, fun _ _ _ => rfl, ?_, rfl, rfl⟩
      intro hAcc
      unfold evalProp auctionRevealHandler at hAcc; rw [show CANON_EVAL_FUEL = 256 from rfl] at hAcc
      simp [WrelaCore.Core.Canonical.evalExpr, envLookup, evalBinOp, evalValEq, u64InRange,
            wordsToStateEnv, secretAuctionCanonBehavior, wordToCanonVal] at hAcc
      exact hOk ⟨BitVec.eq_of_toNat_eq hAcc.1, hAcc.2⟩

end FamilyCanonSpecLib
