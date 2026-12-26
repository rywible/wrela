/-
  WrelaTargets.Isa.Rv64WeakMem: Relational RVWMO weak-memory semantics (`stepWithARel` /
  `stepWithARelN`) over unified `WrelaCore.Isa.Rv64`, capturing spurious `SC.D` failures
  with arbitrary nonzero status codes, explicit `(aq, rl, fencePred, fenceSucc)` memory-ordering
  trace events, and conservative `LR.D`/`SC.D` reservation invalidation per RISC-V A §8.3.

  Zero duplicated ISA encodings or decoders: all 89 RV64IM + Zbb + RVV + A/FENCE/Zkr
  encodings live strictly in `WrelaCore.Isa.Rv64`.

  Soundness discipline:
    - ZERO `sorry`, ZERO custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
      ZERO `native_decide` / `bv_decide`, ZERO floats.
-/

import WrelaCore.Isa.Rv64

namespace WrelaTargets.Isa.Rv64WeakMem

open WrelaCore.Isa.Rv64

/-- Architectural memory-ordering operation class for RV64A atomics and `FENCE`/`FENCE.TSO`. -/
inductive MemOrderKind where
  | lr_d
  | sc_d_ok
  | sc_d_fail
  | amoswap_d
  | amoadd_d
  | amoand_d
  | amoor_d
  | amoxor_d
  | amominu_d
  | amomaxu_d
  | fence
  | fence_tso
  deriving DecidableEq, BEq, Repr

/-- Explicit memory-ordering trace event emitted by `stepWithARel`, recording
    `(aq, rl, fencePred, fenceSucc)` per RISC-V RVWMO / Chapter 8 & §2.7. -/
structure MemOrderEvent where
  kind      : MemOrderKind
  addr      : Option Word := none
  aq        : Bool        := false
  rl        : Bool        := false
  fencePred : BitVec 4    := 0#4
  fenceSucc : BitVec 4    := 0#4
  deriving DecidableEq, BEq, Repr

/-- Memory-ordering event emitted by deterministic execution of `e : ExtInstr` from state `s`. -/
def extInstrMemOrderEvent (s : MachineState) : ExtInstr → Option MemOrderEvent
  | .lr_d _ rs1 aq rl =>
    some { kind := .lr_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .sc_d _ rs1 _ aq rl =>
    let addr := s.getReg rs1
    let kind := if s.lrReservation == some addr then MemOrderKind.sc_d_ok else MemOrderKind.sc_d_fail
    some { kind := kind, addr := some addr, aq := aq, rl := rl }
  | .amoswap_d _ rs1 _ aq rl =>
    some { kind := .amoswap_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .amoadd_d _ rs1 _ aq rl =>
    some { kind := .amoadd_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .amoand_d _ rs1 _ aq rl =>
    some { kind := .amoand_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .amoor_d _ rs1 _ aq rl =>
    some { kind := .amoor_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .amoxor_d _ rs1 _ aq rl =>
    some { kind := .amoxor_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .amominu_d _ rs1 _ aq rl =>
    some { kind := .amominu_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .amomaxu_d _ rs1 _ aq rl =>
    some { kind := .amomaxu_d, addr := some (s.getReg rs1), aq := aq, rl := rl }
  | .fence pred succ =>
    some { kind := .fence, fencePred := pred, fenceSucc := succ }
  | .fence_tso =>
    some { kind := .fence_tso, fencePred := 0x3#4, fenceSucc := 0x3#4 }
  | _ => none

/-- Relational single-step weak-memory semantics over unified `WrelaCore.Isa.Rv64.MachineState`:
    - Models conservative `lrReservation := none` invalidation on non-constrained instructions;
    - Models spurious `SC.D` failure with ANY nonzero `Word` (`failCode ≠ 0#64`), even when
      a matching reservation is held, so verified `LR.D`/`SC.D` loops must branch on `rd != 0`
      and handle retries rather than assuming deterministic `SC.D` success or `rd == 1`;
    - Explicitly records `(aq, rl, fencePred, fenceSucc)` memory-ordering events (`MemOrderEvent`). -/
inductive stepWithARel : MachineState → MachineState → Option MemOrderEvent → Prop where
  | base_step {s s1 : MachineState} {w : InstWord} {instr : Instr}
      (hfetch : s.code s.pc = some w)
      (hdec : WrelaCore.Isa.Rv64.decode w = some instr)
      (hexec : execInstr s instr = some s1) :
      stepWithARel s (s1.addCost (instrCost instr)) none
  | ext_step {s s1 : MachineState} {w : InstWord} {ext : ExtInstr}
      (hfetch : s.code s.pc = some w)
      (hbase : WrelaCore.Isa.Rv64.decode w = none)
      (hdec : decodeExt w = some ext)
      (hexec : execExt s ext = some s1) :
      stepWithARel s (s1.addCost (instrCostExt ext)) (extInstrMemOrderEvent s ext)
  | sc_d_spurious_or_nonzero_fail {s : MachineState} {w : InstWord}
      {rd rs1 rs2 : Reg} {aq rl : Bool}
      (failCode : Word)
      (hfetch : s.code s.pc = some w)
      (hbase : WrelaCore.Isa.Rv64.decode w = none)
      (hdec : decodeExt w = some (.sc_d rd rs1 rs2 aq rl))
      (haddr : isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 = true)
      (hnz : failCode ≠ 0#64) :
      stepWithARel s
        ((((s.setReg rd failCode).setPC (s.pc + 4#64)).clearLrReservation).addCost
          (instrCostExt (.sc_d rd rs1 rs2 aq rl)))
        (some { kind := .sc_d_fail, addr := some (s.getReg rs1), aq := aq, rl := rl })

/-- Multi-step relational execution collecting all emitted `MemOrderEvent`s in program order. -/
inductive stepWithARelN : Nat → MachineState → MachineState → List MemOrderEvent → Prop where
  | zero (s : MachineState) : stepWithARelN 0 s s []
  | succ {n : Nat} {s s1 s2 : MachineState} {ev : Option MemOrderEvent} {evs : List MemOrderEvent}
      (h1 : stepWithARel s s1 ev)
      (hrest : stepWithARelN n s1 s2 evs) :
      stepWithARelN (n + 1) s s2 (match ev with | some e => e :: evs | none => evs)

/-- Every deterministic `WrelaCore.Isa.Rv64.step` transition is a valid `stepWithARel` transition
    (refinement soundness: deterministic execution for the QEMU oracle is a concrete trace
    inside the relational weak-memory semantics). -/
theorem stepWithARel_of_step {s s' : MachineState} (h : WrelaCore.Isa.Rv64.step s = some s') :
    ∃ ev, stepWithARel s s' ev := by
  unfold WrelaCore.Isa.Rv64.step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : WrelaCore.Isa.Rv64.decode w with
    | some instr =>
      simp only [hd] at h
      cases he : execInstr s instr with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        exact ⟨none, stepWithARel.base_step hw hd he⟩
    | none =>
      simp only [hd] at h
      cases hx : decodeExt w with
      | none => simp [hx] at h
      | some ext =>
        simp only [hx] at h
        cases he : execExt s ext with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          exact ⟨extInstrMemOrderEvent s ext, stepWithARel.ext_step hw hd hx he⟩

/-- Even when `s.lrReservation = some addr` matches, `stepWithARel` permits `SC.D` to fail
    spuriously with ANY nonzero `Word` `failCode`, leaving memory unchanged, clearing
    `lrReservation := none`, and emitting a `MemOrderEvent` recording `(aq, rl)`. -/
theorem stepWithARel_sc_d_spurious_fail (s : MachineState) (rd rs1 rs2 : Reg) (aq rl : Bool)
    (failCode : Word) (hnz : failCode ≠ 0#64)
    (hfetch : s.code s.pc = some (encodeExt (.sc_d rd rs1 rs2 aq rl)))
    (haddr : isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 = true) :
    stepWithARel s
      ((((s.setReg rd failCode).setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 })
      (some { kind := .sc_d_fail, addr := some (s.getReg rs1), aq := aq, rl := rl }) :=
  stepWithARel.sc_d_spurious_or_nonzero_fail failCode hfetch
    (decode_encodeExt_none _) (decodeExt_encodeExt _) haddr hnz

/-- `FENCE pred, succ` in `stepWithARel` clears `lrReservation` and records exact
    `(fencePred := pred, fenceSucc := succ)`. -/
theorem stepWithARel_fence_records_order (s : MachineState) (pred succ : BitVec 4)
    (hfetch : s.code s.pc = some (encodeExt (.fence pred succ))) :
    stepWithARel s
      (((s.setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 })
      (some { kind := .fence, fencePred := pred, fenceSucc := succ }) :=
  stepWithARel.ext_step hfetch (decode_encodeExt_none _) (decodeExt_encodeExt _) rfl

/-- `FENCE.TSO` in `stepWithARel` clears `lrReservation` and records
    `(kind := .fence_tso, fencePred := 0x3#4, fenceSucc := 0x3#4)`. -/
theorem stepWithARel_fence_tso_records_order (s : MachineState)
    (hfetch : s.code s.pc = some (encodeExt .fence_tso)) :
    stepWithARel s
      (((s.setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 })
      (some { kind := .fence_tso, fencePred := 0x3#4, fenceSucc := 0x3#4 }) :=
  stepWithARel.ext_step hfetch (decode_encodeExt_none _) (decodeExt_encodeExt _) rfl

/-- Every `stepWithARel` transition adds exactly 1 to `cost.total`. -/
theorem stepWithARel_cost_total {s s' : MachineState} {ev : Option MemOrderEvent}
    (h : stepWithARel s s' ev) :
    s'.cost.total = s.cost.total + 1 := by
  cases h with
  | base_step _ _ he =>
    rw [MachineState.cost_addCost, CostVec.total_add, execInstr_cost he, instrCost_total]
  | ext_step _ _ _ he =>
    rw [MachineState.cost_addCost, CostVec.total_add, execExt_cost he, instrCostExt_total]
  | sc_d_spurious_or_nonzero_fail _ _ _ _ _ _ =>
    rw [MachineState.cost_addCost, CostVec.total_add]
    simp only [instrCostExt, CostVec.total, MachineState.clearLrReservation,
               MachineState.setPC, MachineState.setReg]
    split <;> simp

end WrelaTargets.Isa.Rv64WeakMem
