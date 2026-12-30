/-
  AuR3.Auction.Rv64: RV64IM-Zkt observation instantiation of the sealed-bid
  auction witness reusing shared target-neutral proof terms from `AuctionShared`
  and `WrelaCore.Refinement.CoupledProb` (AU-R3).
-/
import WrelaCore.Refinement.CoupledProb
import AuctionShared

namespace AuR3.Auction.Rv64

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open AuR3.Auction.Shared

/-- RV64 4-axis architectural timing model `(alu, mem, branch, muldiv)`. -/
structure Rv64Cost4 where
  alu    : Nat
  mem    : Nat
  branch : Nat
  muldiv : Nat
  deriving DecidableEq, BEq, Repr

/-- RV64 sealed-bid auction resident frame: public `hdrPhaseWord` in public state
    region + secret bids `(secBid0Word, secBid1Word)` in isolated `SECRET_STATE_BASE`. -/
structure Rv64AuctionFrame where
  hdrPhaseWord : Nat
  secBid0Word  : Nat
  secBid1Word  : Nat
  deriving DecidableEq, BEq, Repr

def rv64Decode (f : Rv64AuctionFrame) : AlgAuctionState where
  phaseFlag  := f.hdrPhaseWord
  secretBids := (f.secBid0Word, f.secBid1Word)

def rv64Step (f : Rv64AuctionFrame) (cmd : AuctionCmd) :
    Rv64AuctionFrame × Outcome AuctionOut AuctionErr × List AuctionEff :=
  if f.hdrPhaseWord == 0 then
    match cmd with
    | .submitBid false amt =>
      ({ f with secBid0Word := amt }, .ok (.bidAccepted false), [.bidRecorded false])
    | .submitBid true amt =>
      ({ f with secBid1Word := amt }, .ok (.bidAccepted true), [.bidRecorded true])
    | .closeAuction =>
      -- Branchless Zkt comparison (`SLTU` + mask)
      let w := winnerOf f.secBid0Word f.secBid1Word
      ({ f with hdrPhaseWord := 1 }, .ok (.winner w), [.winnerPublished w])
    | .queryStatus =>
      (f, .ok .statusOpen, [])
  else
    match cmd with
    | .queryStatus =>
      let w := winnerOf f.secBid0Word f.secBid1Word
      (f, .ok (.winner w), [])
    | _ =>
      (f, .reject .auctionAlreadyClosed, [])

/-- Constant-time RV64IM-Zkt multi-channel observation schedule:
    fixed 4-axis `Rv64Cost4`, fixed 8-byte word response frame, Zkt-clean branchless
    selection tag, and WAL recovery boundary tag. -/
def rv64ObsSchedule : TargetObsSchedule Rv64Cost4 Nat String String where
  timingOf := fun ph pc =>
    match ph, pc with
    | .bidding, .submitBid _  => { alu := 4, mem := 2, branch := 1, muldiv := 0 }
    | .bidding, .closeAuction => { alu := 7, mem := 3, branch := 1, muldiv := 0 }
    | .bidding, .queryStatus  => { alu := 3, mem := 1, branch := 1, muldiv := 0 }
    | .closed,  .queryStatus  => { alu := 6, mem := 2, branch := 1, muldiv := 0 }
    | .closed,  _             => { alu := 2, mem := 1, branch := 1, muldiv := 0 }
  varLenOf    := fun _ _ => 8
  selectionOf := fun _ _ => "rv64_zkt_branchless_sltu"
  recoveryOf  := fun ph _ => match ph with | .bidding => "rv64_wal_open" | .closed => "rv64_wal_closed"

def auctionRv64System :=
  mkTargetAuctionSystem
    (fun f => f.hdrPhaseWord = 0 ∧ f.secBid0Word = 0 ∧ f.secBid1Word = 0)
    (fun f => f.hdrPhaseWord ≤ 1)
    rv64Decode rv64Step rv64ObsSchedule

private theorem rv64Step_commutes (f : Rv64AuctionFrame) (cmd : AuctionCmd) :
    let rT := rv64Step f cmd
    let rA := algStepFn (rv64Decode f) cmd
    rv64Decode rT.1 = rA.1 ∧ rT.2.1 = rA.2.1 ∧ rT.2.2 = rA.2.2 := by
  by_cases hp : f.hdrPhaseWord == 0
  · cases cmd with
    | submitBid b a => cases b <;> simp [rv64Step, algStepFn, rv64Decode, hp]
    | closeAuction  => simp [rv64Step, algStepFn, rv64Decode, hp]
    | queryStatus   => simp [rv64Step, algStepFn, rv64Decode, hp]
  · have hpf : (f.hdrPhaseWord == 0) = false := Bool.eq_false_iff.mpr hp
    cases cmd with
    | submitBid _ _ => simp [rv64Step, algStepFn, rv64Decode, hpf]
    | closeAuction  => simp [rv64Step, algStepFn, rv64Decode, hpf]
    | queryStatus   => simp [rv64Step, algStepFn, rv64Decode, hpf]

/-- Flagship RV64 Auction Theorem (directly reuses `AuctionShared.auction_target_pairedRun_reuse`
    and `WrelaCore.Refinement.PairedRunRefines.{comp, change_repr, preserves_ni}`). -/
theorem auction_rv64_bundle :
    PairedRunRefines
      (relCompInv algContract.inv (fun sc sm => rv64Decode sc = sm) (fun sm sa => algToSpec sm = sa))
      ((ObsMap.id AuctionOut AuctionErr AuctionEff).comp (ObsMap.id AuctionOut AuctionErr AuctionEff))
      (id ∘ id)
      auctionRv64System auctionSpec ∧
    PairedRunNI auctionRv64System :=
  auction_target_pairedRun_reuse
    (fun f => f.hdrPhaseWord = 0 ∧ f.secBid0Word = 0 ∧ f.secBid1Word = 0)
    (fun f => f.hdrPhaseWord ≤ 1)
    rv64Decode rv64Step rv64ObsSchedule
    (fun _ ⟨h0, h1, h2⟩ => ⟨h0, Prod.ext h1 h2⟩)
    (fun _ hinv => hinv)
    rv64Step_commutes

theorem auction_rv64_refines_spec :
    PairedRunRefines
      (relCompInv algContract.inv (fun sc sm => rv64Decode sc = sm) (fun sm sa => algToSpec sm = sa))
      ((ObsMap.id AuctionOut AuctionErr AuctionEff).comp (ObsMap.id AuctionOut AuctionErr AuctionEff))
      (id ∘ id)
      auctionRv64System auctionSpec :=
  auction_rv64_bundle.1

theorem auction_rv64_ni : PairedRunNI auctionRv64System :=
  auction_rv64_bundle.2

end AuR3.Auction.Rv64
