/-
  AuR3.Lottery.Rv64: RV64 bitmask-register urn + 3-register handoff target witness
  for the exact finite two-draw lottery without replacement, reusing shared
  target-neutral proof terms from `LotteryShared` and
  `WrelaCore.Refinement.CoupledProb` (AU-R3).
-/
import WrelaCore.Refinement.CoupledProb
import LotteryShared

namespace AuR3.Lottery.Rv64

open WrelaCore.Refinement
open AuR3.Lottery.Shared

/-- RV64 stage-1 register state: 3-bit occupancy bitmask packed in low 3 bits of
    `maskWord` (`bit0 = 1`, `bit1 = 2`, `bit2 = 4`) + draw-1 ticket in `draw1Reg`. -/
structure Rv64UrnState where
  maskWord : Nat
  draw1Reg : Ticket
  deriving DecidableEq, BEq, Repr

/-- RV64 stage-2 fixed 3-register remaining-ticket buffer after handoff. -/
structure Rv64RemBuf where
  slot0    : Ticket
  slot1    : Ticket
  slot2    : Ticket
  validLen : Nat
  draw1Reg : Ticket
  deriving DecidableEq, BEq, Repr

def rv64Dec1 (s : Rv64UrnState) : BitmaskUrn where
  has0   := (s.maskWord % 2) == 1
  has1   := ((s.maskWord / 2) % 2) == 1
  has2   := ((s.maskWord / 4) % 2) == 1
  drawn1 := s.draw1Reg

def rv64Dec2 (b : Rv64RemBuf) : SortedListUrn where
  rem    := match b.validLen with
            | 0 => []
            | 1 => [b.slot0]
            | 2 => [b.slot0, b.slot1]
            | _ => [b.slot0, b.slot1, b.slot2]
  drawn1 := b.draw1Reg

/-- RV64 stage-1 draw clearing drawn ticket's bit from `0b111 = 7`. -/
def rv64Stage1 (t : Ticket) : Rv64UrnState :=
  if t == tk0 then { maskWord := 6, draw1Reg := tk0 }
  else if t == tk1 then { maskWord := 5, draw1Reg := tk1 }
  else { maskWord := 3, draw1Reg := tk2 }

/-- RV64 handoff transfer converting 3-bit register mask to fixed 3-register buffer. -/
def rv64Xfer (s : Rv64UrnState) : Rv64RemBuf :=
  match (xferBitmaskToSorted (rv64Dec1 s)).rem with
  | []        => { slot0 := tk0, slot1 := tk0, slot2 := tk0, validLen := 0, draw1Reg := s.draw1Reg }
  | [a]       => { slot0 := a,   slot1 := tk0, slot2 := tk0, validLen := 1, draw1Reg := s.draw1Reg }
  | [a, b]    => { slot0 := a,   slot1 := b,   slot2 := tk0, validLen := 2, draw1Reg := s.draw1Reg }
  | a :: b :: c :: _ =>
                 { slot0 := a,   slot1 := b,   slot2 := c,   validLen := 3, draw1Reg := s.draw1Reg }

/-- RV64 stage-2 branchless register selection using fair bit `coin`. -/
def rv64Stage2 (b : Rv64RemBuf) (coin : Bool) : Ticket :=
  if b.validLen == 2 then (if coin then b.slot1 else b.slot0)
  else draw2Spec b.draw1Reg coin

private theorem rv64Dec1_stage1 (t : Ticket) :
    rv64Dec1 (rv64Stage1 t) = bitmaskDraw1Fn t := by
  revert t
  exact ticket_cases _ (by decide) (by decide) (by decide)

private theorem rv64Dec2_xfer (s : Rv64UrnState) :
    rv64Dec2 (rv64Xfer s) = xferBitmaskToSorted (rv64Dec1 s) := by
  unfold rv64Xfer rv64Dec2 xferBitmaskToSorted rv64Dec1
  cases ((s.maskWord % 2) == 1) <;>
  cases (((s.maskWord / 2) % 2) == 1) <;>
  cases (((s.maskWord / 4) % 2) == 1) <;> rfl

private theorem rv64Stage2_draw2 (t : Ticket) (coin : Bool) :
    rv64Stage2 (rv64Xfer (rv64Stage1 t)) coin = draw2Spec t coin := by
  revert t
  refine ticket_cases _ ?_ ?_ ?_ <;> cases coin <;> decide

private theorem rv64Stage2_comm (b : Rv64RemBuf) (coin : Bool)
    (_ : (rv64Dec2 b).rem = remainingAfter (rv64Dec2 b).drawn1) :
    rv64Stage2 b coin = sortedDraw2Fn (rv64Dec2 b) coin := by
  unfold rv64Stage2 sortedDraw2Fn rv64Dec2
  cases b.validLen with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ k => rfl

def rv64ExecJoint (p : Ticket × Bool) : Rv64RemBuf × Ticket :=
  let s2 := rv64Xfer (rv64Stage1 p.1)
  (s2, rv64Stage2 s2 p.2)

def rv64ProjOut (p : Rv64RemBuf × Ticket) : Ticket × Ticket :=
  ((rv64Dec2 p.1).drawn1, p.2)

def rv64Stage1Dist : FiniteDist Rv64UrnState :=
  stage1Entropy.inducedDist rv64Stage1

def rv64Stage2Kernel (s2 : Rv64RemBuf) : FiniteDist Ticket :=
  if (rv64Dec2 s2).rem == remainingAfter (rv64Dec2 s2).drawn1 then
    stage2Entropy.inducedDist (rv64Stage2 s2)
  else
    specDraw2Kernel (rv64Dec2 s2).drawn1

/-- Flagship RV64 Two-Draw Lottery Bundle (reuses `LotteryShared.lottery_target_dist_reuse`,
    `WrelaCore.Refinement.DistPushforwardRefines.cond_handoff_change_repr`,
    `CouplingRefines.comp`, and `SafeDistRefines`). -/
theorem lottery_rv64_bundle :
    SafeDistRefines
      (fun _ o => NoReplacementSafe (rv64ProjOut o))
      NoReplacementSafe rv64ProjOut
      jointEntropy rv64ExecJoint jointEntropy specExecJoint ∧
    DistPushforwardRefines rv64ProjOut
      (FiniteDist.bindJoint (rv64Stage1Dist.pushforward rv64Xfer) rv64Stage2Kernel)
      specJoint ∧
    CouplingRefines (fun o a => rv64ProjOut o = a)
      (jointEntropy.inducedDist rv64ExecJoint) specJoint :=
  lottery_target_dist_reuse
    rv64Dec1 rv64Dec2 rv64Stage1 rv64Xfer rv64Stage2
    rv64Dec1_stage1 rv64Dec2_xfer rv64Stage2_draw2 rv64Stage2_comm

theorem lottery_rv64_safe_dist_refines :
    SafeDistRefines
      (fun _ o => NoReplacementSafe (rv64ProjOut o))
      NoReplacementSafe rv64ProjOut
      jointEntropy rv64ExecJoint jointEntropy specExecJoint :=
  lottery_rv64_bundle.1

theorem lottery_rv64_handoff_preserves_joint :
    DistPushforwardRefines rv64ProjOut
      (FiniteDist.bindJoint (rv64Stage1Dist.pushforward rv64Xfer) rv64Stage2Kernel)
      specJoint :=
  lottery_rv64_bundle.2.1

theorem lottery_rv64_coupling_refines :
    CouplingRefines (fun o a => rv64ProjOut o = a)
      (jointEntropy.inducedDist rv64ExecJoint) specJoint :=
  lottery_rv64_bundle.2.2

/-- Exact `1/6` probability on every distinct ordered pair under RV64 execution. -/
theorem lottery_rv64_joint_exact_sixths :
    ∀ t1 t2 : Ticket, t1 ≠ t2 →
      ((jointEntropy.inducedDist (fun p => let s2 := rv64Xfer (rv64Stage1 p.1); (s2, rv64Stage2 s2 p.2))).pushforward
        (fun p => ((rv64Dec2 p.1).drawn1, p.2))).massAt (t1, t2) * 6 =
      ((jointEntropy.inducedDist (fun p => let s2 := rv64Xfer (rv64Stage1 p.1); (s2, rv64Stage2 s2 p.2))).pushforward
        (fun p => ((rv64Dec2 p.1).drawn1, p.2))).totalWeight := by
  refine ticket_cases _ ?_ ?_ ?_ <;>
  · refine ticket_cases _ ?_ ?_ ?_ <;>
    · intro hne
      first | exact absurd rfl hne | decide

/-- Exact conditional remainder preservation (`1/2` on each remaining ticket after draw 1)
    across the RV64 `Rv64UrnState → Rv64RemBuf` handoff cut! -/
theorem lottery_rv64_cond_exact_halves (t1 : Ticket)
    (hposC : 0 < (FiniteDist.bindJoint (rv64Stage1Dist.pushforward rv64Xfer) rv64Stage2Kernel).eventWeight
      (fun p => decide ((rv64Dec2 p.1).drawn1 = t1)))
    (hposA : 0 < specJoint.eventWeight (fun p => decide (p.1 = t1))) :
    DistPushforwardRefines rv64ProjOut
      ((FiniteDist.bindJoint (rv64Stage1Dist.pushforward rv64Xfer) rv64Stage2Kernel).condDist
        (fun p => decide ((rv64Dec2 p.1).drawn1 = t1)) hposC)
      (specJoint.condDist (fun p => decide (p.1 = t1)) hposA) ∧
    (∀ t2 : Ticket, t1 ≠ t2 →
      ((specJoint.condDist (fun p => decide (p.1 = t1)) hposA).pushforward Prod.snd).massAt t2 * 2 =
        ((specJoint.condDist (fun p => decide (p.1 = t1)) hposA).pushforward Prod.snd).totalWeight) :=
  ⟨DistPushforwardRefines.condDist_pushforward lottery_rv64_handoff_preserves_joint
      (fun p : Ticket × Ticket => decide (p.1 = t1)) hposC hposA,
   (specJoint_cond_exact_half t1 hposA).2⟩

end AuR3.Lottery.Rv64
