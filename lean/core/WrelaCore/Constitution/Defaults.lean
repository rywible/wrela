/-
  WrelaCore.Constitution.Defaults: Ambient constitutional guarantees for Wrela v2
  matching `wrela/defaults.wrela`, backed by real semantic soundness theorems
  connecting `ConstitutionalDefaults` directly to `WrelaCore.Semantics` and
  `WrelaCore.Isa.Rv64` (division/mod-by-zero totality & RV64M parity, explicit
  two's-complement wrap semantics vs `no_silent_overflow` hardware-check guard
  equivalences, deterministic vs nondeterministic `TiePolicy` semantics, and
  universal atomic rollback / bounded-effect laws).
-/
import WrelaCore.Semantics
import WrelaCore.Isa.Rv64

namespace WrelaCore.Constitution

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64

/-- Ambient constitutional defaults matching `wrela/defaults.wrela`. -/
structure ConstitutionalDefaults where
  deterministicTotal      : Bool
  noSilentOverflow        : Bool
  atomicSnapshot          : Bool
  exactEffectOrder        : Bool
  verifiedReplacementOnly : Bool
  nonVacuousRequired      : Bool
  durableOnAck            : Bool
  bitExactViews           : Bool
  deriving DecidableEq, BEq, Repr

/-- Default v2 Wrela constitution (`wrela/defaults.wrela`): all guarantees active. -/
def wrelaDefaults : ConstitutionalDefaults :=
  { deterministicTotal      := true
    noSilentOverflow        := true
    atomicSnapshot          := true
    exactEffectOrder        := true
    verifiedReplacementOnly := true
    nonVacuousRequired      := true
    durableOnAck            := true
    bitExactViews           := true }

/-! ## Division / Modulo-by-Zero Totality & RV64M Parity -/

/-- Exact agreement between `WrelaCore.Semantics.evalArith .mod` and RV64M `rvRemu64`
    for ALL 64-bit unsigned operands, including `b = 0#64` where both return `a`. -/
theorem evalArith_mod_eq_rvRemu64 (a b : U64) :
    evalArith .mod a b = rvRemu64 a b := rfl

/-- Direct instruction-level bridge: RV64M `REMU` executes `WrelaCore.Semantics.evalArith .mod`
    bit-for-bit across all 64-bit inputs (including modulo by zero). -/
theorem execInstr_REMU_eq_evalArith_mod (s : MachineState) (rd rs1 rs2 : Reg) :
    execInstr s (.REMU rd rs1 rs2) =
      some ((s.setReg rd (evalArith .mod (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)) := rfl

/-- On every non-zero divisor `b ≠ 0#64`, `WrelaCore.Semantics.evalArith .div` agrees bit-for-bit
    with RV64M `rvDivu64`. -/
theorem evalArith_div_eq_rvDivu64_of_ne_zero (a b : U64) (hb : b ≠ 0#64) :
    evalArith .div a b = rvDivu64 a b := by
  have hbeq : (b == 0#64) = false := beq_false_of_ne hb
  simp [evalArith, rvDivu64, hbeq]

/-- Explicit divergence at divisor `0`: `WrelaCore.Semantics.evalArith .div a 0#64 = 0#64`
    (total language convention) whereas RV64M `rvDivu64 a 0#64 = 0xffffffffffffffff#64`,
    making explicit zero-divisor guards mandatory whenever compilers lower `/` to `DIVU`. -/
theorem evalArith_div_zero_vs_rvDivu64 (a : U64) :
    evalArith .div a 0#64 = 0#64 ∧
    rvDivu64 a 0#64 = 0xffffffffffffffff#64 ∧
    evalArith .div a 0#64 ≠ rvDivu64 a 0#64 := by
  refine ⟨rfl, rfl, ?_⟩
  change (0#64 : U64) ≠ 0xffffffffffffffff#64
  decide

/-! ## Explicit Two's-Complement Wrap Policy vs `no_silent_overflow` Guard Lemmas -/

/-- Exact no-overflow precondition for unsigned 64-bit addition (`a + b < 2^64`). -/
def addNoOverflow (a b : U64) : Prop :=
  a.toNat + b.toNat < 2 ^ 64

/-- Exact no-underflow precondition for unsigned 64-bit subtraction (`b ≤ a`). -/
def subNoUnderflow (a b : U64) : Prop :=
  b.toNat ≤ a.toNat

/-- Exact no-overflow precondition for unsigned 64-bit multiplication (`a * b < 2^64`). -/
def mulNoOverflow (a b : U64) : Prop :=
  a.toNat * b.toNat < 2 ^ 64

/-- Exact RV64M `MULHU` upper-64-bit product helper matching `Rv64.execInstr (.MULHU ...)`. -/
def rvMulhu64 (a b : Word) : Word :=
  (BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b).extractLsb' 64 64

theorem execInstr_MULHU_eq_rvMulhu64 (s : MachineState) (rd rs1 rs2 : Reg) :
    execInstr s (.MULHU rd rs1 rs2) =
      some ((s.setReg rd (rvMulhu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)) := rfl

/-- Explicit modular two's-complement wrap semantics of unchecked `evalArith .add` / `.mul`. -/
theorem evalArith_wrap_exact (a b : U64) :
    (evalArith .add a b).toNat = (a.toNat + b.toNat) % 2 ^ 64 ∧
    (evalArith .mul a b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := by
  exact ⟨BitVec.toNat_add a b, BitVec.toNat_mul a b⟩

/-- Exact `no_silent_overflow` guard equivalence for unsigned 64-bit addition:
    `evalArith .add a b` equals the true mathematical sum iff `addNoOverflow a b`. -/
theorem add_no_silent_overflow (a b : U64) :
    addNoOverflow a b ↔ (evalArith .add a b).toNat = a.toNat + b.toNat := by
  unfold addNoOverflow evalArith
  rw [BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro hlt; exact Nat.mod_eq_of_lt hlt
  · intro heq
    have hlt := Nat.mod_lt (a.toNat + b.toNat) (by decide : 0 < 2 ^ 64)
    omega

/-- Exact RV64I `SLTU` hardware overflow detector for unsigned addition:
    `a + b` wraps modulo `2^64` iff `(a + b) <ᵤ a`. -/
theorem add_overflow_iff_ult (a b : U64) :
    ¬ addNoOverflow a b ↔ BitVec.ult (evalArith .add a b) a = true := by
  unfold addNoOverflow evalArith
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro hge
    have hsub : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      have h1 : a.toNat + b.toNat = (a.toNat + b.toNat - 2 ^ 64) + 2 ^ 64 := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro hlt hno
    rw [Nat.mod_eq_of_lt hno] at hlt
    omega

/-- Exact `no_silent_overflow` guard equivalence for unsigned 64-bit subtraction:
    `evalArith .sub a b` equals the true mathematical difference iff `subNoUnderflow a b`. -/
theorem sub_no_silent_underflow (a b : U64) :
    subNoUnderflow a b ↔ (evalArith .sub a b).toNat = a.toNat - b.toNat := by
  unfold subNoUnderflow evalArith
  rw [BitVec.toNat_sub]
  have ha := a.isLt
  have hb := b.isLt
  constructor
  · intro hle
    have h1 : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
      have hsplit : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact h1
  · intro heq
    by_cases hle : b.toNat ≤ a.toNat
    · exact hle
    · have hmod : (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = 2 ^ 64 - b.toNat + a.toNat :=
        Nat.mod_eq_of_lt (by omega)
      omega

/-- Exact RV64I `SLTU` hardware borrow detector for unsigned subtraction:
    `a - b` underflows iff `a <ᵤ b`. -/
theorem sub_underflow_iff_ult (a b : U64) :
    ¬ subNoUnderflow a b ↔ BitVec.ult a b = true := by
  unfold subNoUnderflow
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  omega

/-- Exact `no_silent_overflow` guard equivalence for unsigned 64-bit multiplication:
    `evalArith .mul a b` equals the true mathematical product iff `mulNoOverflow a b`. -/
theorem mul_no_silent_overflow (a b : U64) :
    mulNoOverflow a b ↔ (evalArith .mul a b).toNat = a.toNat * b.toNat := by
  unfold mulNoOverflow evalArith
  rw [BitVec.toNat_mul]
  constructor
  · intro hlt; exact Nat.mod_eq_of_lt hlt
  · intro heq
    have hlt := Nat.mod_lt (a.toNat * b.toNat) (by decide : 0 < 2 ^ 64)
    omega

/-- Exact RV64M `MULHU` hardware overflow detector for unsigned multiplication:
    `a * b ≥ 2^64` iff `rvMulhu64 a b ≠ 0#64`. -/
theorem mul_overflow_iff_mulhu_ne_zero (a b : U64) :
    ¬ mulNoOverflow a b ↔ rvMulhu64 a b ≠ 0#64 := by
  unfold mulNoOverflow rvMulhu64
  have hprod_lt : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt
    have hb := b.isLt
    have hmul : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    simpa [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hmul
  have htoNat :
      ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b).extractLsb' 64 64).toNat =
      (a.toNat * b.toNat) / 2 ^ 64 := by
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.shiftRight_eq_div_pow]
    have ha : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))
    have hb : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
    rw [ha, hb, Nat.mod_eq_of_lt hprod_lt]
    apply Nat.mod_eq_of_lt
    exact Nat.div_lt_of_lt_mul (by simpa [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by decide] using hprod_lt)
  constructor
  · intro hge hz
    have h0 := congrArg BitVec.toNat hz
    rw [htoNat] at h0
    have hz0 : (0#64 : Word).toNat = 0 := rfl
    rw [hz0] at h0
    have hpos : 1 ≤ (a.toNat * b.toNat) / 2 ^ 64 := Nat.div_pos (Nat.not_lt.mp hge) (by decide)
    omega
  · intro hne hlt
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [htoNat]
    exact Nat.div_eq_of_lt hlt

/-! ## Deterministic vs Nondeterministic `TiePolicy` Soundness Theorems -/

/-- Whenever a pure specification chooses deterministic tie-breaking (`.smallest` or `.largest`),
    every admissible input has AT MOST ONE valid output word list! -/
theorem pure_tie_deterministic (d : PureSpecDef)
    (htie : d.tie = .smallest ∨ d.tie = .largest)
    (inp : PureInput) (o1 o2 : List U64)
    (h1 : denotePureValid d inp o1) (h2 : denotePureValid d inp o2) :
    o1 = o2 := by
  unfold denotePureValid at h1 h2
  rcases htie with hsm | hlg
  · rw [hsm] at h1 h2
    obtain ⟨hW1, hens1, hmin1⟩ := h1
    obtain ⟨hW2, hens2, hmin2⟩ := h2
    have hl1 : o1.length = 1 := hens1.1.trans hW1
    have hl2 : o2.length = 1 := hens2.1.trans hW2
    match o1, o2 with
    | [v1], [v2] =>
      have hv : v1 = v2 := by
        apply BitVec.eq_of_toNat_eq
        by_cases hlt1 : v1.toNat < v2.toNat
        · exact absurd hens1 (hmin2 v1 hlt1)
        · by_cases hlt2 : v2.toNat < v1.toNat
          · exact absurd hens2 (hmin1 v2 hlt2)
          · omega
      rw [hv]
    | [], _ | _ :: _ :: _, _ | _, [] | _, _ :: _ :: _ => simp at hl1 hl2
  · rw [hlg] at h1 h2
    obtain ⟨hW1, hens1, hmax1⟩ := h1
    obtain ⟨hW2, hens2, hmax2⟩ := h2
    have hl1 : o1.length = 1 := hens1.1.trans hW1
    have hl2 : o2.length = 1 := hens2.1.trans hW2
    match o1, o2 with
    | [v1], [v2] =>
      have hv : v1 = v2 := by
        apply BitVec.eq_of_toNat_eq
        by_cases hlt1 : v1.toNat < v2.toNat
        · exact absurd hens2 (hmax1 v2 hlt1)
        · by_cases hlt2 : v2.toNat < v1.toNat
          · exact absurd hens1 (hmax2 v1 hlt2)
          · omega
      rw [hv]
    | [], _ | _ :: _ :: _, _ | _, [] | _, _ :: _ :: _ => simp at hl1 hl2

/-- Concrete separation witness: `TiePolicy.any` genuinely allows nondeterministic
    multi-output specs (two distinct valid outputs `[0#64] ≠ [1#64]` on the same input),
    contrasting with `pure_tie_deterministic` for `.smallest`/`.largest`. -/
theorem pure_tie_any_nondeterministic :
    ∃ (d : PureSpecDef) (inp : PureInput) (o1 o2 : List U64),
      d.tie = .any ∧ pureDomain d inp ∧
      denotePureValid d inp o1 ∧ denotePureValid d inp o2 ∧ o1 ≠ o2 := by
  let d : PureSpecDef :=
    { arrayBounds := []
      scalarCount := 0
      outWords    := 1
      outIsArray  := false
      requires    := []
      ensures     := [.cmp .le (.outWord 0) (.lit 1#64)]
      tie         := .any
      budget      := { constVal := 8 } }
  let inp : PureInput := { arrays := [], scalars := [] }
  refine ⟨d, inp, [0#64], [1#64], rfl, ?_, ?_, ?_, by decide⟩
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi; cases hi
    · intro p hp; cases hp
  · refine ⟨rfl, fun p hp => ?_⟩
    simp only [d, List.mem_singleton] at hp; subst hp
    simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure]
  · refine ⟨rfl, fun p hp => ?_⟩
    simp only [d, List.mem_singleton] at hp; subst hp
    simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure]

/-- Deterministic machines (`machineIsDet d = true`) have strictly unique outputs
    (including exact reply, post-state, and ordered effect list). -/
theorem machine_det_unique (d : MachineSpecDef) (hdet : machineIsDet d = true)
    (st : List U64) (cmd a0 a1 a2 : U64) (o1 o2 : MachineOutput)
    (h1 : denoteMachineValid d st cmd a0 a1 a2 o1)
    (h2 : denoteMachineValid d st cmd a0 a1 a2 o2) :
    o1 = o2 :=
  ((denoteMachineValid_iff_det d st cmd a0 a1 a2 o1 hdet).mp h1).trans
    ((denoteMachineValid_iff_det d st cmd a0 a1 a2 o2 hdet).mp h2).symm

/-- Deterministic compositions (`composeIsDet d = true`) have strictly unique outputs
    (including exact reply, post-state, and ordered external effect list). -/
theorem compose_det_unique (d : ComposeSpecDef) (hdet : composeIsDet d = true)
    (st : List U64) (cmd a0 a1 a2 : U64) (o1 o2 : MachineOutput)
    (h1 : denoteComposeValid d st cmd a0 a1 a2 o1)
    (h2 : denoteComposeValid d st cmd a0 a1 a2 o2) :
    o1 = o2 :=
  ((denoteComposeValid_iff_det d st cmd a0 a1 a2 o1 hdet).mp h1).trans
    ((denoteComposeValid_iff_det d st cmd a0 a1 a2 o2 hdet).mp h2).symm

/-! ## Universal Constitutional Theorems Over Open-World Semantics -/

/-- Universal atomic snapshot & zero-effect guarantee for every open-world `machine`:
    whenever a valid transition does not accept (`out.status ≠ 0`), it MUST return
    canonical rejection (`status = 1`, `reply = 0`), leave `postState` bit-for-bit
    identical to `st`, and emit strictly `[]`. -/
theorem machine_reject_atomic_zero_effects (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = [] := by
  unfold denoteMachineValid at hstep
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    simp only [hlu] at hstep
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some h =>
    simp only [hlu] at hstep
    unfold denoteHandlerStep at hstep
    dsimp only at hstep
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, hst, _⟩ | ⟨_, hrej⟩
      · exact absurd hst hne
      · rw [hrej]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some pk =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, _, _, _, _, hst, _⟩ | ⟨_, hrej⟩
      · exact absurd hst hne
      · rw [hrej]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Universal bounded-effect guarantee for every open-world `machine`:
    every valid transition (accepting or rejecting) emits at most `d.maxEffects` records. -/
theorem machine_accept_effects_bounded (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out) :
    out.effects.length ≤ d.maxEffects := by
  unfold denoteMachineValid at hstep
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    simp only [hlu] at hstep
    rw [hstep]
    exact Nat.zero_le _
  | some h =>
    simp only [hlu] at hstep
    unfold denoteHandlerStep at hstep
    dsimp only at hstep
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hstep
      rcases hstep with ⟨⟨_, _, heffLen⟩, _, _, heffs, _⟩ | ⟨_, hrej⟩
      · rw [heffs, evalEmits_length]
        exact heffLen
      · rw [hrej]
        exact Nat.zero_le _
    | some pk =>
      rw [hpk] at hstep
      rcases hstep with ⟨_, heffLen, _, _, _, _, _, heffs, _⟩ | ⟨_, hrej⟩
      · rw [heffs, evalEmits_length]
        exact heffLen
      · rw [hrej]
        exact Nat.zero_le _

/-- Universal atomic snapshot & zero-effect guarantee for every open-world `compose`:
    whenever a valid composite transition does not accept (`out.status ≠ 0`) — including
    initial child rejection, routed child rejection, hop overflow, or effect-budget
    overflow — it MUST return canonical rejection (`status = 1`, `reply = 0`), roll back
    all child states atomically to `st`, and emit strictly `[]`. -/
theorem compose_reject_atomic_zero_effects (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = [] := by
  unfold denoteComposeValid at hstep
  cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    simp only [heh] at hstep
    rw [hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some eh =>
    simp only [heh] at hstep
    cases hc : d.children[eh.dstChild]? with
    | none =>
      simp only [hc] at hstep
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | some child =>
      simp only [hc] at hstep
      obtain ⟨initOut, _, hcont⟩ := hstep
      split at hcont
      · obtain ⟨qRes, _, hout⟩ := hcont
        cases qRes with
        | none =>
          rw [hout]
          exact ⟨rfl, rfl, rfl, rfl⟩
        | some pair =>
          rcases pair with ⟨finalSt, extEffs⟩
          dsimp only at hout
          split at hout
          · rw [hout] at hne
            exact absurd rfl hne
          · rw [hout]
            exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [hcont]
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- Universal bounded-effect guarantee for every open-world `compose`:
    every valid composite transition emits at most `d.maxEffects` external records. -/
theorem compose_accept_effects_bounded (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out) :
    out.effects.length ≤ d.maxEffects := by
  unfold denoteComposeValid at hstep
  cases heh : lookupExposedHandler d.exposedHandlers cmd.toNat with
  | none =>
    simp only [heh] at hstep
    rw [hstep]
    exact Nat.zero_le _
  | some eh =>
    simp only [heh] at hstep
    cases hc : d.children[eh.dstChild]? with
    | none =>
      simp only [hc] at hstep
      rw [hstep]
      exact Nat.zero_le _
    | some child =>
      simp only [hc] at hstep
      obtain ⟨initOut, _, hcont⟩ := hstep
      split at hcont
      · obtain ⟨qRes, _, hout⟩ := hcont
        cases qRes with
        | none =>
          rw [hout]
          exact Nat.zero_le _
        | some pair =>
          rcases pair with ⟨finalSt, extEffs⟩
          dsimp only at hout
          split at hout
          · next hlen =>
            rw [hout]
            exact hlen
          · rw [hout]
            exact Nat.zero_le _
      · rw [hcont]
        exact Nat.zero_le _

/-- Constitutional property: atomic rollback and zero effects on rejection for machine `d`. -/
def AtomicRollbackOnReject (d : MachineSpecDef) : Prop :=
  ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
    denoteMachineValid d st cmd a0 a1 a2 out →
    out.status ≠ 0#64 →
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = []

/-- Constitutional property: atomic rollback and zero effects on rejection for composition `d`. -/
def ComposeAtomicRollbackOnReject (d : ComposeSpecDef) : Prop :=
  ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
    denoteComposeValid d st cmd a0 a1 a2 out →
    out.status ≠ 0#64 →
    out.status = 1#64 ∧ out.reply = 0#64 ∧ out.postState = st ∧ out.effects = []

theorem machine_atomic_rollback (d : MachineSpecDef) : AtomicRollbackOnReject d :=
  fun st cmd a0 a1 a2 out hstep hne =>
    machine_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne

theorem compose_atomic_rollback (d : ComposeSpecDef) : ComposeAtomicRollbackOnReject d :=
  fun st cmd a0 a1 a2 out hstep hne =>
    compose_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne

/-- Universal inductive invariant preservation on rejection for every open-world `machine`:
    any valid rejecting transition (`out.status ≠ 0`) leaves `machineDomain d` preserved. -/
theorem machine_reject_preserves_domain (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hdom : machineDomain d st)
    (hstep : denoteMachineValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    machineDomain d out.postState := by
  have ⟨_, _, hpost, _⟩ := machine_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne
  rw [hpost]
  exact hdom

/-- Universal inductive invariant preservation on rejection for every open-world `compose`:
    any valid rejecting composite transition (`out.status ≠ 0`) leaves `composeDomain d` preserved. -/
theorem compose_reject_preserves_domain (d : ComposeSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hdom : composeDomain d st)
    (hstep : denoteComposeValid d st cmd a0 a1 a2 out)
    (hne : out.status ≠ 0#64) :
    composeDomain d out.postState := by
  have ⟨_, _, hpost, _⟩ := compose_reject_atomic_zero_effects d st cmd a0 a1 a2 out hstep hne
  rw [hpost]
  exact hdom

/-! ## Real Semantic Enforcement Predicate (`coreDefaultsEnforced`) -/

/-- Semantic soundness predicate binding `ConstitutionalDefaults` directly to
    `WrelaCore.Semantics` and `WrelaCore.Isa.Rv64` (replacing the former inert boolean conjunction):
    asserts BOTH that all six core constitutional flags are enabled AND that the
    corresponding semantic laws hold universally across `WrelaCore.Semantics` and `WrelaCore.Isa.Rv64`:
    1. `deterministicTotal`: exact `evalArith .mod = rvRemu64` (including `% 0 = a`), total
       `evalArith .div a 0 = 0`, and unique outputs for deterministic pure (`.smallest`/`.largest`),
       machine (`machineIsDet`), and compose (`composeIsDet`) specs (while documenting `.any`
       nondeterminism separately).
    2. `noSilentOverflow`: exact two's-complement guard iff characterizations (`add`/`sub`/`mul`
       match mathematical `Nat` results iff `addNoOverflow`/`subNoUnderflow`/`mulNoOverflow`,
       with exact hardware carry/borrow/`MULHU` detectors).
    3. `atomicSnapshot`: universal `AtomicRollbackOnReject` and `ComposeAtomicRollbackOnReject`.
    4. `exactEffectOrder`: universal bounded effects and deterministic effect-list uniqueness. -/
def coreDefaultsEnforced (d : ConstitutionalDefaults) : Prop :=
  (d.deterministicTotal = true ∧
   d.noSilentOverflow = true ∧
   d.atomicSnapshot = true ∧
   d.exactEffectOrder = true ∧
   d.verifiedReplacementOnly = true ∧
   d.nonVacuousRequired = true) ∧
  (d.deterministicTotal = true →
    (∀ a b : U64, evalArith .mod a b = rvRemu64 a b) ∧
    (∀ a : U64, evalArith .div a 0#64 = 0#64) ∧
    (∀ (p : PureSpecDef), (p.tie = .smallest ∨ p.tie = .largest) →
      ∀ inp o1 o2, denotePureValid p inp o1 → denotePureValid p inp o2 → o1 = o2) ∧
    (∀ (m : MachineSpecDef), machineIsDet m = true →
      ∀ st cmd a0 a1 a2 o1 o2,
        denoteMachineValid m st cmd a0 a1 a2 o1 →
        denoteMachineValid m st cmd a0 a1 a2 o2 → o1 = o2) ∧
    (∀ (c : ComposeSpecDef), composeIsDet c = true →
      ∀ st cmd a0 a1 a2 o1 o2,
        denoteComposeValid c st cmd a0 a1 a2 o1 →
        denoteComposeValid c st cmd a0 a1 a2 o2 → o1 = o2)) ∧
  (d.noSilentOverflow = true →
    ∀ a b : U64,
      (addNoOverflow a b ↔ (evalArith .add a b).toNat = a.toNat + b.toNat) ∧
      (¬ addNoOverflow a b ↔ BitVec.ult (evalArith .add a b) a = true) ∧
      (subNoUnderflow a b ↔ (evalArith .sub a b).toNat = a.toNat - b.toNat) ∧
      (¬ subNoUnderflow a b ↔ BitVec.ult a b = true) ∧
      (mulNoOverflow a b ↔ (evalArith .mul a b).toNat = a.toNat * b.toNat) ∧
      (¬ mulNoOverflow a b ↔ rvMulhu64 a b ≠ 0#64)) ∧
  (d.atomicSnapshot = true →
    (∀ m : MachineSpecDef, AtomicRollbackOnReject m) ∧
    (∀ c : ComposeSpecDef, ComposeAtomicRollbackOnReject c)) ∧
  (d.exactEffectOrder = true →
    (∀ (m : MachineSpecDef) st cmd a0 a1 a2 out,
      denoteMachineValid m st cmd a0 a1 a2 out → out.effects.length ≤ m.maxEffects) ∧
    (∀ (c : ComposeSpecDef) st cmd a0 a1 a2 out,
      denoteComposeValid c st cmd a0 a1 a2 out → out.effects.length ≤ c.maxEffects))

theorem wrelaDefaults_core_enforced : coreDefaultsEnforced wrelaDefaults :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
   fun _ =>
     ⟨evalArith_mod_eq_rvRemu64,
      evalArith_div_zero,
      fun p htie inp o1 o2 h1 h2 => pure_tie_deterministic p htie inp o1 o2 h1 h2,
      fun m hdet st cmd a0 a1 a2 o1 o2 h1 h2 => machine_det_unique m hdet st cmd a0 a1 a2 o1 o2 h1 h2,
      fun c hdet st cmd a0 a1 a2 o1 o2 h1 h2 => compose_det_unique c hdet st cmd a0 a1 a2 o1 o2 h1 h2⟩,
   fun _ a b =>
     ⟨add_no_silent_overflow a b,
      add_overflow_iff_ult a b,
      sub_no_silent_underflow a b,
      sub_underflow_iff_ult a b,
      mul_no_silent_overflow a b,
      mul_overflow_iff_mulhu_ne_zero a b⟩,
   fun _ => ⟨machine_atomic_rollback, compose_atomic_rollback⟩,
   fun _ => ⟨machine_accept_effects_bounded, compose_accept_effects_bounded⟩⟩

end WrelaCore.Constitution
