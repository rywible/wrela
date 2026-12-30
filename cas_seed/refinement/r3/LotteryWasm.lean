/-
  AuR3.Lottery.Wasm: Wasm linear-memory urn + handoff target witness for the
  exact finite two-draw lottery without replacement, reusing the EXACT SAME
  shared target-neutral proof terms from `LotteryShared` and
  `WrelaCore.Refinement.CoupledProb` (AU-R3).

  STRICT ZERO RV64 IMPORT PATH: imports ONLY `WrelaCore.Refinement.CoupledProb`
  and `LotteryShared`.
-/
import WrelaCore.Refinement.CoupledProb
import LotteryShared

namespace AuR3.Lottery.Wasm

open WrelaCore.Refinement
open AuR3.Lottery.Shared

/-- Wasm linear-memory stage-1 layout: 3 byte occupancy flags at offsets `[0..2]`
    plus `i32` draw-1 slot. -/
structure WasmUrnMem where
  byte0     : Nat
  byte1     : Nat
  byte2     : Nat
  draw1Slot : Ticket
  deriving DecidableEq, BEq, Repr

/-- Wasm linear-memory stage-2 remaining-ticket table after handoff. -/
structure WasmRemTable where
  tableSlots : List Ticket
  draw1Slot  : Ticket
  deriving DecidableEq, BEq, Repr

def wasmDec1 (m : WasmUrnMem) : BitmaskUrn where
  has0   := m.byte0 != 0
  has1   := m.byte1 != 0
  has2   := m.byte2 != 0
  drawn1 := m.draw1Slot

def wasmDec2 (tbl : WasmRemTable) : SortedListUrn where
  rem    := tbl.tableSlots
  drawn1 := tbl.draw1Slot

/-- Wasm stage-1 draw writing linear-memory occupancy bytes. -/
def wasmStage1 (t : Ticket) : WasmUrnMem :=
  if t == tk0 then { byte0 := 0, byte1 := 1, byte2 := 1, draw1Slot := tk0 }
  else if t == tk1 then { byte0 := 1, byte1 := 0, byte2 := 1, draw1Slot := tk1 }
  else { byte0 := 1, byte1 := 1, byte2 := 0, draw1Slot := tk2 }

/-- Wasm handoff transfer compacting occupancy bytes into the linear-memory table. -/
def wasmXfer (m : WasmUrnMem) : WasmRemTable where
  tableSlots := (xferBitmaskToSorted (wasmDec1 m)).rem
  draw1Slot  := m.draw1Slot

/-- Wasm stage-2 draw using `i32.select` over `tableSlots`. -/
def wasmStage2 (tbl : WasmRemTable) (coin : Bool) : Ticket :=
  match tbl.tableSlots with
  | [a, b] => if coin then b else a
  | _      => draw2Spec tbl.draw1Slot coin

private theorem wasmDec1_stage1 (t : Ticket) :
    wasmDec1 (wasmStage1 t) = bitmaskDraw1Fn t := by
  revert t
  exact ticket_cases _ (by decide) (by decide) (by decide)

private theorem wasmDec2_xfer (m : WasmUrnMem) :
    wasmDec2 (wasmXfer m) = xferBitmaskToSorted (wasmDec1 m) := rfl

private theorem wasmStage2_draw2 (t : Ticket) (coin : Bool) :
    wasmStage2 (wasmXfer (wasmStage1 t)) coin = draw2Spec t coin := by
  revert t
  refine ticket_cases _ ?_ ?_ ?_ <;> cases coin <;> decide

private theorem wasmStage2_comm (tbl : WasmRemTable) (coin : Bool)
    (_ : (wasmDec2 tbl).rem = remainingAfter (wasmDec2 tbl).drawn1) :
    wasmStage2 tbl coin = sortedDraw2Fn (wasmDec2 tbl) coin := rfl

def wasmExecJoint (p : Ticket × Bool) : WasmRemTable × Ticket :=
  let s2 := wasmXfer (wasmStage1 p.1)
  (s2, wasmStage2 s2 p.2)

def wasmProjOut (p : WasmRemTable × Ticket) : Ticket × Ticket :=
  ((wasmDec2 p.1).drawn1, p.2)

def wasmStage1Dist : FiniteDist WasmUrnMem :=
  stage1Entropy.inducedDist wasmStage1

def wasmStage2Kernel (s2 : WasmRemTable) : FiniteDist Ticket :=
  if (wasmDec2 s2).rem == remainingAfter (wasmDec2 s2).drawn1 then
    stage2Entropy.inducedDist (wasmStage2 s2)
  else
    specDraw2Kernel (wasmDec2 s2).drawn1

/-- Flagship Wasm Two-Draw Lottery Bundle (reuses the EXACT SAME
    `LotteryShared.lottery_target_dist_reuse` proof term as RV64, with ZERO RV64 imports!). -/
theorem lottery_wasm_bundle :
    SafeDistRefines
      (fun _ o => NoReplacementSafe (wasmProjOut o))
      NoReplacementSafe wasmProjOut
      jointEntropy wasmExecJoint jointEntropy specExecJoint ∧
    DistPushforwardRefines wasmProjOut
      (FiniteDist.bindJoint (wasmStage1Dist.pushforward wasmXfer) wasmStage2Kernel)
      specJoint ∧
    CouplingRefines (fun o a => wasmProjOut o = a)
      (jointEntropy.inducedDist wasmExecJoint) specJoint :=
  lottery_target_dist_reuse
    wasmDec1 wasmDec2 wasmStage1 wasmXfer wasmStage2
    wasmDec1_stage1 wasmDec2_xfer wasmStage2_draw2 wasmStage2_comm

theorem lottery_wasm_safe_dist_refines :
    SafeDistRefines
      (fun _ o => NoReplacementSafe (wasmProjOut o))
      NoReplacementSafe wasmProjOut
      jointEntropy wasmExecJoint jointEntropy specExecJoint :=
  lottery_wasm_bundle.1

theorem lottery_wasm_handoff_preserves_joint :
    DistPushforwardRefines wasmProjOut
      (FiniteDist.bindJoint (wasmStage1Dist.pushforward wasmXfer) wasmStage2Kernel)
      specJoint :=
  lottery_wasm_bundle.2.1

theorem lottery_wasm_coupling_refines :
    CouplingRefines (fun o a => wasmProjOut o = a)
      (jointEntropy.inducedDist wasmExecJoint) specJoint :=
  lottery_wasm_bundle.2.2

/-- Exact `1/6` probability on every distinct ordered pair under Wasm execution. -/
theorem lottery_wasm_joint_exact_sixths :
    ∀ t1 t2 : Ticket, t1 ≠ t2 →
      ((jointEntropy.inducedDist (fun p => let s2 := wasmXfer (wasmStage1 p.1); (s2, wasmStage2 s2 p.2))).pushforward
        (fun p => ((wasmDec2 p.1).drawn1, p.2))).massAt (t1, t2) * 6 =
      ((jointEntropy.inducedDist (fun p => let s2 := wasmXfer (wasmStage1 p.1); (s2, wasmStage2 s2 p.2))).pushforward
        (fun p => ((wasmDec2 p.1).drawn1, p.2))).totalWeight := by
  refine ticket_cases _ ?_ ?_ ?_ <;>
  · refine ticket_cases _ ?_ ?_ ?_ <;>
    · intro hne
      first | exact absurd rfl hne | decide

/-- Exact conditional remainder preservation (`1/2` on each remaining ticket after draw 1)
    across the Wasm `WasmUrnMem → WasmRemTable` handoff cut! -/
theorem lottery_wasm_cond_exact_halves (t1 : Ticket)
    (hposC : 0 < (FiniteDist.bindJoint (wasmStage1Dist.pushforward wasmXfer) wasmStage2Kernel).eventWeight
      (fun p => decide ((wasmDec2 p.1).drawn1 = t1)))
    (hposA : 0 < specJoint.eventWeight (fun p => decide (p.1 = t1))) :
    DistPushforwardRefines wasmProjOut
      ((FiniteDist.bindJoint (wasmStage1Dist.pushforward wasmXfer) wasmStage2Kernel).condDist
        (fun p => decide ((wasmDec2 p.1).drawn1 = t1)) hposC)
      (specJoint.condDist (fun p => decide (p.1 = t1)) hposA) ∧
    (∀ t2 : Ticket, t1 ≠ t2 →
      ((specJoint.condDist (fun p => decide (p.1 = t1)) hposA).pushforward Prod.snd).massAt t2 * 2 =
        ((specJoint.condDist (fun p => decide (p.1 = t1)) hposA).pushforward Prod.snd).totalWeight) :=
  ⟨DistPushforwardRefines.condDist_pushforward lottery_wasm_handoff_preserves_joint
      (fun p : Ticket × Ticket => decide (p.1 = t1)) hposC hposA,
   (specJoint_cond_exact_half t1 hposA).2⟩

end AuR3.Lottery.Wasm
