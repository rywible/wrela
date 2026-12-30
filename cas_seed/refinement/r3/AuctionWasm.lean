/-
  AuR3.Auction.Wasm: Wasm private-ABI observation instantiation of the sealed-bid
  auction witness reusing the EXACT SAME shared target-neutral proof terms from
  `AuctionShared` and `WrelaCore.Refinement.CoupledProb` (AU-R3).

  STRICT ZERO RV64 IMPORT PATH: imports ONLY `WrelaCore.Refinement.CoupledProb`
  and `AuctionShared`.
-/
import WrelaCore.Refinement.CoupledProb
import AuctionShared

namespace AuR3.Auction.Wasm

open WrelaCore.Core.RelationalContract
open WrelaCore.Refinement
open AuR3.Auction.Shared

/-- Wasm 5-axis fuel/resource timing model `(ops, memReads, memWrites, branches, calls)`. -/
structure WasmCost5 where
  ops       : Nat
  memReads  : Nat
  memWrites : Nat
  branches  : Nat
  calls     : Nat
  deriving DecidableEq, BEq, Repr

/-- Wasm private-ABI linear-memory layout for the sealed-bid auction:
    `hdrPhaseByte` in public state region + `(secSlot0, secSlot1)` in isolated `secretRegion`. -/
structure WasmAuctionMem where
  hdrPhaseByte : Nat
  secSlot0     : Nat
  secSlot1     : Nat
  deriving DecidableEq, BEq, Repr

def wasmDecode (m : WasmAuctionMem) : AlgAuctionState where
  phaseFlag  := m.hdrPhaseByte
  secretBids := (m.secSlot0, m.secSlot1)

def wasmStep (m : WasmAuctionMem) (cmd : AuctionCmd) :
    WasmAuctionMem × Outcome AuctionOut AuctionErr × List AuctionEff :=
  if m.hdrPhaseByte == 0 then
    match cmd with
    | .submitBid false amt =>
      ({ m with secSlot0 := amt }, .ok (.bidAccepted false), [.bidRecorded false])
    | .submitBid true amt =>
      ({ m with secSlot1 := amt }, .ok (.bidAccepted true), [.bidRecorded true])
    | .closeAuction =>
      -- Branchless Wasm `i64.lt_u` + `select`
      let w := winnerOf m.secSlot0 m.secSlot1
      ({ m with hdrPhaseByte := 1 }, .ok (.winner w), [.winnerPublished w])
    | .queryStatus =>
      (m, .ok .statusOpen, [])
  else
    match cmd with
    | .queryStatus =>
      let w := winnerOf m.secSlot0 m.secSlot1
      (m, .ok (.winner w), [])
    | _ =>
      (m, .reject .auctionAlreadyClosed, [])

/-- Constant-time Wasm private-ABI multi-channel observation schedule:
    fixed 5-axis `WasmCost5`, fixed 20-byte private-ABI response header length,
    branchless `wasm_select_i64` selection tag, and linear-memory page snapshot recovery tag. -/
def wasmObsSchedule : TargetObsSchedule WasmCost5 Nat String String where
  timingOf := fun ph pc =>
    match ph, pc with
    | .bidding, .submitBid _  => { ops := 9,  memReads := 2, memWrites := 2, branches := 1, calls := 1 }
    | .bidding, .closeAuction => { ops := 14, memReads := 3, memWrites := 2, branches := 1, calls := 1 }
    | .bidding, .queryStatus  => { ops := 6,  memReads := 1, memWrites := 1, branches := 1, calls := 1 }
    | .closed,  .queryStatus  => { ops := 11, memReads := 3, memWrites := 1, branches := 1, calls := 1 }
    | .closed,  _             => { ops := 5,  memReads := 1, memWrites := 1, branches := 1, calls := 1 }
  varLenOf    := fun _ _ => 20
  selectionOf := fun _ _ => "wasm_branchless_i64_lt_u_select"
  recoveryOf  := fun ph _ => match ph with | .bidding => "wasm_page_snap_open" | .closed => "wasm_page_snap_closed"

def auctionWasmSystem :=
  mkTargetAuctionSystem
    (fun m => m.hdrPhaseByte = 0 ∧ m.secSlot0 = 0 ∧ m.secSlot1 = 0)
    (fun m => m.hdrPhaseByte ≤ 1)
    wasmDecode wasmStep wasmObsSchedule

private theorem wasmStep_commutes (m : WasmAuctionMem) (cmd : AuctionCmd) :
    let rT := wasmStep m cmd
    let rA := algStepFn (wasmDecode m) cmd
    wasmDecode rT.1 = rA.1 ∧ rT.2.1 = rA.2.1 ∧ rT.2.2 = rA.2.2 := by
  by_cases hp : m.hdrPhaseByte == 0
  · cases cmd with
    | submitBid b a => cases b <;> simp [wasmStep, algStepFn, wasmDecode, hp]
    | closeAuction  => simp [wasmStep, algStepFn, wasmDecode, hp]
    | queryStatus   => simp [wasmStep, algStepFn, wasmDecode, hp]
  · have hpf : (m.hdrPhaseByte == 0) = false := Bool.eq_false_iff.mpr hp
    cases cmd with
    | submitBid _ _ => simp [wasmStep, algStepFn, wasmDecode, hpf]
    | closeAuction  => simp [wasmStep, algStepFn, wasmDecode, hpf]
    | queryStatus   => simp [wasmStep, algStepFn, wasmDecode, hpf]

/-- Flagship Wasm Auction Theorem (directly reuses the EXACT SAME
    `AuctionShared.auction_target_pairedRun_reuse` proof term as RV64, with ZERO RV64 imports!). -/
theorem auction_wasm_bundle :
    PairedRunRefines
      (relCompInv algContract.inv (fun sc sm => wasmDecode sc = sm) (fun sm sa => algToSpec sm = sa))
      ((ObsMap.id AuctionOut AuctionErr AuctionEff).comp (ObsMap.id AuctionOut AuctionErr AuctionEff))
      (id ∘ id)
      auctionWasmSystem auctionSpec ∧
    PairedRunNI auctionWasmSystem :=
  auction_target_pairedRun_reuse
    (fun m => m.hdrPhaseByte = 0 ∧ m.secSlot0 = 0 ∧ m.secSlot1 = 0)
    (fun m => m.hdrPhaseByte ≤ 1)
    wasmDecode wasmStep wasmObsSchedule
    (fun _ ⟨h0, h1, h2⟩ => ⟨h0, Prod.ext h1 h2⟩)
    (fun _ hinv => hinv)
    wasmStep_commutes

theorem auction_wasm_refines_spec :
    PairedRunRefines
      (relCompInv algContract.inv (fun sc sm => wasmDecode sc = sm) (fun sm sa => algToSpec sm = sa))
      ((ObsMap.id AuctionOut AuctionErr AuctionEff).comp (ObsMap.id AuctionOut AuctionErr AuctionEff))
      (id ∘ id)
      auctionWasmSystem auctionSpec :=
  auction_wasm_bundle.1

theorem auction_wasm_ni : PairedRunNI auctionWasmSystem :=
  auction_wasm_bundle.2

end AuR3.Auction.Wasm
