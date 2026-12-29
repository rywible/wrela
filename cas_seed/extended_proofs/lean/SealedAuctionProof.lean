/-
  SealedAuctionProof: 6-kernel-verified constant-time & declassifying NI RV64IM proof
  for `specs/v3/sealed_auction.wrela` + positive `¬ ConstantTimeNI` counterexample for
  `cas_seed/cheats/v3/secret_branch_leak.wrela`.

  Proves directly on the REAL 110-instruction branchless RV64IM binary `ExtendedBinWords.sealedAuctionWords`:
  1. `sealedAuction_bid_constantTimeNI`: Full `WrelaCore.Core.HyperProbReflect.ConstantTimeNI`
     via `Rv64RunOutcome` + `stepNWithObs` — across ARBITRARY secret `bids[0..3]` and secret
     bid `amount`, every run agreeing on public `(closed, winner, user)` emits BIT-FOR-BIT
     IDENTICAL public outputs, IDENTICAL `List ObsEvent` traces (every PC, every `memAddr`,
     every step `CostVec`), and IDENTICAL total `CostVec`!
  2. `sealedAuction_declassifyingNI`: Full `WrelaCore.Core.HyperProbReflect.DeclassifyingNI`
     across ALL commands (`bid`, `close`, `recover`, invalid) releasing `some (argmaxBids bids)`
     STRICTLY when `cmd = close ∧ closed = 0` (and `none` otherwise)!
  3. `sealedAuction_close_exact_argmax`: Proves the branchless XOR/mask RV64IM gadget computes
     the exact mathematical `WrelaCore.Core.HyperProbReflect.argmaxBids [b0, b1, b2, b3]`.
  4. `sealedAuction_selfStabilizing_1`: Proves `WrelaCore.Core.RelationsAndOwnership.SelfStabilizing 1`
     directly for the RV64IM binary's `recover` transition from ANY arbitrary corrupted 6-word state.
  5. `secretBranchLeak_not_constantTimeNI`: Proves `¬ ConstantTimeNI` for the adversarial
     secret-branching RV64IM binary `ExtendedBinWords.secretBranchLeakWords`.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Isa.Rv64
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Core.RelationsAndOwnership
import WrelaCore.Core.HyperProbReflect
import ExtendedBinWords
import ExtendedCommon

namespace ExtendedProofs.SealedAuction

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationsAndOwnership
open WrelaCore.Core.HyperProbReflect
open ExtendedBinWords
open ExtendedCommon

/-- Full 6-word auction input bundle `(closed, winner, b0, b1, b2, b3, cmd, user, amount)`. -/
structure AuctionInput where
  closed : Word
  winner : Word
  b0     : Word
  b1     : Word
  b2     : Word
  b3     : Word
  cmd    : Word
  user   : Word
  amount : Word
  deriving DecidableEq, BEq, Repr

/-- Build the initial RV64IM machine state for `sealed_auction.bin` on `inp`. -/
def initAuctionState (inp : AuctionInput) : MachineState :=
  initMachineState sealedAuctionWords
    [inp.closed, inp.winner, inp.b0, inp.b1, inp.b2, inp.b3]
    inp.cmd inp.user inp.amount 0#64

/-- Public output observable from halted `sealed_auction.bin`:
    `(status, reply, numEffects, post_closed, post_winner)` — secret `bids[0..3]` excluded! -/
def extractAuctionPub (s : MachineState) : Word × Word × Word × Word × Word :=
  (s.getReg .x10, s.getReg .x11, s.getReg .x12,
   readDword s.mem OUT_BASE, readDword s.mem (OUT_BASE + 8#64))

/-- Public equivalence relation on `AuctionInput`: agrees on public `(closed, winner, cmd, user)`
    while secret `(b0, b1, b2, b3, amount)` vary arbitrarily! -/
def auctionInputPubEq (a b : AuctionInput) : Prop :=
  a.closed = b.closed ∧ a.winner = b.winner ∧ a.cmd = b.cmd ∧ a.user = b.user

/-- Explicit declassification rule: releases `some (argmaxBids [b0, b1, b2, b3])` ONLY when
    `cmd = 1` (`close`) and `closed = 0`; releases `none` on all other calls! -/
def auctionInputDeclassify (inp : AuctionInput) : Option Word :=
  if inp.cmd == 1#64 && inp.closed == 0#64 then
    some (argmaxBids [inp.b0, inp.b1, inp.b2, inp.b3])
  else
    none

/-! ## Branchless Bit-Mask Algebra Lemmas -/

private theorem cmov_mask_zero (a b : Word) :
    a ^^^ ((a ^^^ b) &&& (0#64 - 0#64)) = a := by
  have h0 : (0#64 - 0#64 : Word) = 0#64 := by decide
  rw [h0, BitVec.and_zero, BitVec.xor_zero]

private theorem cmov_mask_one (a b : Word) :
    a ^^^ ((a ^^^ b) &&& (0#64 - 1#64)) = b := by
  have hall : (0#64 - 1#64 : Word) = BitVec.allOnes 64 := by decide
  rw [hall, BitVec.and_allOnes]
  calc
    a ^^^ (a ^^^ b) = (a ^^^ a) ^^^ b := (BitVec.xor_assoc a a b).symm
    _ = 0#64 ^^^ b := by rw [BitVec.xor_self]
    _ = b := BitVec.zero_xor

private theorem branchless_select_eq (cond : Bool) (a b : Word) :
    a ^^^ ((a ^^^ b) &&& (0#64 - (if cond then 1#64 else 0#64))) = if cond then b else a := by
  cases cond
  · exact cmov_mask_zero a b
  · exact cmov_mask_one a b

private theorem sltu_iff_lt (a b : Word) :
    BitVec.ult a b = decide (a.toNat < b.toNat) := rfl

private theorem argmaxBids_4_eq (b0 b1 b2 b3 : Word) :
    (if (if (if b0.toNat < b1.toNat then b1 else b0).toNat < b2.toNat then b2
         else if b0.toNat < b1.toNat then b1 else b0).toNat < b3.toNat then
       BitVec.signExtend 64 3#12
     else
       if (if b0.toNat < b1.toNat then b1 else b0).toNat < b2.toNat then BitVec.signExtend 64 2#12
       else if b0.toNat < b1.toNat then BitVec.signExtend 64 1#12 else 0#64) =
      argmaxBids [b0, b1, b2, b3] := by
  by_cases h1 : b0.toNat < b1.toNat
  · by_cases h2 : b1.toNat < b2.toNat
    · by_cases h3 : b2.toNat < b3.toNat <;> simp [argmaxBids, argmaxBidsAux, h1, h2, h3] <;> decide
    · by_cases h3 : b1.toNat < b3.toNat <;> simp [argmaxBids, argmaxBidsAux, h1, h2, h3] <;> decide
  · by_cases h2 : b0.toNat < b2.toNat
    · by_cases h3 : b2.toNat < b3.toNat <;> simp [argmaxBids, argmaxBidsAux, h1, h2, h3] <;> decide
    · by_cases h3 : b0.toNat < b3.toNat <;> simp [argmaxBids, argmaxBidsAux, h1, h2, h3] <;> decide

/-! ## Modular `stepNWithObs` Gadgets (Fixed PC + Fixed `memAddr` + Fixed `CostVec`) -/

private theorem pc_add4_idx (idx d : Nat) (h : 4 * (idx + d + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * (idx + d))) + 4#64 =
      CODE_BASE + BitVec.ofNat 64 (4 * (idx + (d + 1))) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Generic 1-step `stepWithObs` helper for pure ALU instructions (`memAddr = none`, `varLatencyOps = none`). -/
private theorem obs_alu_step {s s' : MachineState} {i : Instr}
    (hfetch : s.code s.pc = some (encode i))
    (hv : i.validEncoding)
    (hnomem : instrMemAddr s i = none)
    (hcost : instrCost i = { alu := 1 })
    (hstep : step s = some s')
    (hnovar : instrVarLatencyObs s i = none := by rfl) :
    stepWithObs s = some (s', { pc := s.pc, memAddr := none, cost := { alu := 1 } }) := by
  have h := stepWithObs_of_encode hfetch hv hstep
  rw [hnomem, hnovar, hcost] at h
  exact h

/-- Generic 1-step `stepWithObs` helper for `LD` (`memAddr = some (base + imm)`). -/
private theorem obs_ld_step {s s' : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hfetch : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (hstep : step s = some s') :
    stepWithObs s = some (s',
      { pc := s.pc, memAddr := some (s.getReg rs1 + BitVec.signExtend 64 imm), cost := { mem := 1 } }) :=
  stepWithObs_of_encode hfetch trivial hstep

/-- Generic 1-step `stepWithObs` helper for `SD` (`memAddr = some (base + imm)`). -/
private theorem obs_sd_step {s s' : MachineState} {rs1 rs2 : Reg} {imm : BitVec 12}
    (hfetch : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (hstep : step s = some s') :
    stepWithObs s = some (s',
      { pc := s.pc, memAddr := some (s.getReg rs1 + BitVec.signExtend 64 imm), cost := { mem := 1 } }) :=
  stepWithObs_of_encode hfetch trivial hstep

/-- Generic 1-step `stepWithObs` helper for branches/jumps (`memAddr = none`, `varLatencyOps = none`, `cost = { branch := 1 }`). -/
private theorem obs_br_step {s s' : MachineState} {i : Instr}
    (hfetch : s.code s.pc = some (encode i))
    (hv : i.validEncoding)
    (hnomem : instrMemAddr s i = none)
    (hcost : instrCost i = { branch := 1 })
    (hstep : step s = some s')
    (hnovar : instrVarLatencyObs s i = none := by rfl) :
    stepWithObs s = some (s', { pc := s.pc, memAddr := none, cost := { branch := 1 } }) := by
  have h := stepWithObs_of_encode hfetch hv hstep
  rw [hnomem, hnovar, hcost] at h
  exact h

/-- Exact 6-event `ObsEvent` trace for the prologue loading `IN_BASE[0..5]`. -/
def load6Trace : List ObsEvent :=
  [ { pc := CODE_BASE + 0#64,  memAddr := some (IN_BASE + 0#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + 4#64,  memAddr := some (IN_BASE + 8#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + 8#64,  memAddr := some (IN_BASE + 16#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 12#64, memAddr := some (IN_BASE + 24#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 16#64, memAddr := some (IN_BASE + 32#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + 20#64, memAddr := some (IN_BASE + 40#64), cost := { mem := 1 } } ]

/-- Exact 10-event `ObsEvent` trace for storing `OUT_BASE[0..5]` and returning at `idx`. -/
def store6RetTrace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := some (OUT_BASE + 0#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := some (OUT_BASE + 8#64),  cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)), memAddr := some (OUT_BASE + 16#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)), memAddr := some (OUT_BASE + 24#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)), memAddr := some (OUT_BASE + 32#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)), memAddr := some (OUT_BASE + 40#64), cost := { mem := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 9)), memAddr := none, cost := { branch := 1 } } ]

/-- Exact 6-event `ObsEvent` trace for one branchless bid slot update at `idx`. -/
def bidCmovTrace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)), memAddr := none, cost := { alu := 1 } } ]

/-- Exact 8-event `ObsEvent` trace for one branchless argmax comparison at `idx`. -/
def argmaxStepTrace (idx : Nat) : List ObsEvent :=
  [ { pc := CODE_BASE + BitVec.ofNat 64 (4 * idx),       memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)), memAddr := none, cost := { alu := 1 } }
  , { pc := CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7)), memAddr := none, cost := { alu := 1 } } ]

/-- Reusable proof for the 6-instruction branchless `bid` slot update gadget.
    Emits `bidCmovTrace idx` with ZERO secret dependence! -/
private theorem exec_bid_cmov_obs (s : MachineState) (idx : Nat) (slotImm : BitVec 12) (rSlot : Reg)
    (hrSlot : rSlot ≠ .x0 ∧ rSlot ≠ .x1 ∧ rSlot ≠ .x13 ∧ rSlot ≠ .x14 ∧ rSlot ≠ .x16 ∧ rSlot ≠ .x21 ∧ rSlot ≠ .x31)
    (hsc : s.code = loadWords CODE_BASE sealedAuctionWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (h0 : sealedAuctionWords[idx]? = some (encode (.XORI .x31 .x13 slotImm)))
    (h1 : sealedAuctionWords[idx + 1]? = some (encode (.SLTIU .x31 .x31 1#12)))
    (h2 : sealedAuctionWords[idx + 2]? = some (encode (.SUB .x31 .x0 .x31)))
    (h3 : sealedAuctionWords[idx + 3]? = some (encode (.XOR .x21 rSlot .x14)))
    (h4 : sealedAuctionWords[idx + 4]? = some (encode (.AND .x21 .x21 .x31)))
    (h5 : sealedAuctionWords[idx + 5]? = some (encode (.XOR rSlot rSlot .x21)))
    (hb : 4 * (idx + 6) < 2 ^ 64) :
    ∃ s', stepNWithObs 6 s = some (s', bidCmovTrace idx) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 6 } ∧
      (∀ r, r ≠ rSlot → r ≠ .x21 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have hf0 := fetch_at_code sealedAuctionWords s idx _ hsc hpc h0 (by omega)
  obtain ⟨s1, ho1, hp1', hc1', hm1', hco1, hr1⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf0 trivial rfl rfl (step_XORI s .x31 .x13 slotImm hf0))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_idx idx 0 (by omega)
  have hc1 : s1.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc1', hsc]
  have hf1 := fetch_at_code sealedAuctionWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)
  obtain ⟨s2, ho2, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf1 trivial rfl rfl (step_SLTIU s1 .x31 .x31 1#12 hf1))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by rw [hp2', hp1]; exact pc_add4_idx idx 1 (by omega)
  have hc2 : s2.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc2', hc1]
  have hf2 := fetch_at_code sealedAuctionWords s2 (idx + 2) _ hc2 hp2 h2 (by omega)
  obtain ⟨s3, ho3, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf2 trivial rfl rfl (step_SUB s2 .x31 .x0 .x31 hf2))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)) := by rw [hp3', hp2]; exact pc_add4_idx idx 2 (by omega)
  have hc3 : s3.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc3', hc2]
  have hf3 := fetch_at_code sealedAuctionWords s3 (idx + 3) _ hc3 hp3 h3 (by omega)
  obtain ⟨s4, ho4, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf3 trivial rfl rfl (step_XOR s3 .x21 rSlot .x14 hf3))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)) := by rw [hp4', hp3]; exact pc_add4_idx idx 3 (by omega)
  have hc4 : s4.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc4', hc3]
  have hf4 := fetch_at_code sealedAuctionWords s4 (idx + 4) _ hc4 hp4 h4 (by omega)
  obtain ⟨s5, ho5, hp5', hc5', hm5', hco5, hr5⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf4 trivial rfl rfl (step_AND s4 .x21 .x21 .x31 hf4))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)) := by rw [hp5', hp4]; exact pc_add4_idx idx 4 (by omega)
  have hc5 : s5.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc5', hc4]
  have hf5 := fetch_at_code sealedAuctionWords s5 (idx + 5) _ hc5 hp5 h5 (by omega)
  obtain ⟨s6, ho6, hp6', hc6', hm6', hco6, hr6⟩ :=
    mk_obs_reg hrSlot.1 (obs_alu_step hf5 trivial rfl rfl (step_XOR s5 rSlot rSlot .x21 hf5))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)) := by rw [hp6', hp5]; exact pc_add4_idx idx 5 (by omega)
  rw [hpc] at ho1; rw [hp1] at ho2; rw [hp2] at ho3; rw [hp3] at ho4; rw [hp4] at ho5; rw [hp5] at ho6
  refine ⟨s6, ?_, hp6, by rw [hc6', hc5', hc4', hc3', hc2', hc1'],
    by rw [hm6', hm5', hm4', hm3', hm2', hm1'],
    by rw [hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; rfl, ?_⟩
  · rw [stepNWithObs_cons 5 s s1 _ ho1, stepNWithObs_cons 4 s1 s2 _ ho2,
        stepNWithObs_cons 3 s2 s3 _ ho3, stepNWithObs_cons 2 s3 s4 _ ho4,
        stepNWithObs_cons 1 s4 s5 _ ho5, stepNWithObs_cons 0 s5 s6 _ ho6]
    rfl
  · intro r h1r h2r h3r
    rw [hr6, ite_eq_right h1r, hr5, ite_eq_right h2r, hr4, ite_eq_right h2r, hr3, ite_eq_right h3r, hr2, ite_eq_right h3r, hr1, ite_eq_right h3r]

/-- Reusable proof for the 8-instruction branchless `argmax` step gadget.
    Emits `argmaxStepTrace idx` (ZERO secret dependence!) and computes exact branchless `(bestVal, bestIdx)`! -/
private theorem exec_argmax_step_obs (s : MachineState) (idx : Nat) (slotImm : BitVec 12) (rCur : Reg)
    (hrCur : rCur ≠ .x20 ∧ rCur ≠ .x21 ∧ rCur ≠ .x22 ∧ rCur ≠ .x23 ∧ rCur ≠ .x31)
    (hsc : s.code = loadWords CODE_BASE sealedAuctionWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (h0 : sealedAuctionWords[idx]? = some (encode (.SLTU .x31 .x20 rCur)))
    (h1 : sealedAuctionWords[idx + 1]? = some (encode (.SUB .x31 .x0 .x31)))
    (h2 : sealedAuctionWords[idx + 2]? = some (encode (.XOR .x22 .x20 rCur)))
    (h3 : sealedAuctionWords[idx + 3]? = some (encode (.AND .x22 .x22 .x31)))
    (h4 : sealedAuctionWords[idx + 4]? = some (encode (.XOR .x20 .x20 .x22)))
    (h5 : sealedAuctionWords[idx + 5]? = some (encode (.XORI .x23 .x21 slotImm)))
    (h6 : sealedAuctionWords[idx + 6]? = some (encode (.AND .x23 .x23 .x31)))
    (h7 : sealedAuctionWords[idx + 7]? = some (encode (.XOR .x21 .x21 .x23)))
    (hb : 4 * (idx + 8) < 2 ^ 64) :
    let cond := (s.getReg .x20).toNat < (s.getReg rCur).toNat
    ∃ s', stepNWithObs 8 s = some (s', argmaxStepTrace idx) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 8 } ∧
      s'.getReg .x20 = (if cond then s.getReg rCur else s.getReg .x20) ∧
      s'.getReg .x21 = (if cond then BitVec.signExtend 64 slotImm else s.getReg .x21) ∧
      (∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have hf0 := fetch_at_code sealedAuctionWords s idx _ hsc hpc h0 (by omega)
  obtain ⟨s1, ho1, hp1', hc1', hm1', hco1, hr1⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf0 trivial rfl rfl (step_SLTU s .x31 .x20 rCur hf0))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_idx idx 0 (by omega)
  have hc1 : s1.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc1', hsc]
  have hf1 := fetch_at_code sealedAuctionWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)
  obtain ⟨s2, ho2, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf1 trivial rfl rfl (step_SUB s1 .x31 .x0 .x31 hf1))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by rw [hp2', hp1]; exact pc_add4_idx idx 1 (by omega)
  have hc2 : s2.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc2', hc1]
  have hf2 := fetch_at_code sealedAuctionWords s2 (idx + 2) _ hc2 hp2 h2 (by omega)
  obtain ⟨s3, ho3, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf2 trivial rfl rfl (step_XOR s2 .x22 .x20 rCur hf2))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)) := by rw [hp3', hp2]; exact pc_add4_idx idx 2 (by omega)
  have hc3 : s3.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc3', hc2]
  have hf3 := fetch_at_code sealedAuctionWords s3 (idx + 3) _ hc3 hp3 h3 (by omega)
  obtain ⟨s4, ho4, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf3 trivial rfl rfl (step_AND s3 .x22 .x22 .x31 hf3))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)) := by rw [hp4', hp3]; exact pc_add4_idx idx 3 (by omega)
  have hc4 : s4.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc4', hc3]
  have hf4 := fetch_at_code sealedAuctionWords s4 (idx + 4) _ hc4 hp4 h4 (by omega)
  obtain ⟨s5, ho5, hp5', hc5', hm5', hco5, hr5⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf4 trivial rfl rfl (step_XOR s4 .x20 .x20 .x22 hf4))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)) := by rw [hp5', hp4]; exact pc_add4_idx idx 4 (by omega)
  have hc5 : s5.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc5', hc4]
  have hf5 := fetch_at_code sealedAuctionWords s5 (idx + 5) _ hc5 hp5 h5 (by omega)
  obtain ⟨s6, ho6, hp6', hc6', hm6', hco6, hr6⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf5 trivial rfl rfl (step_XORI s5 .x23 .x21 slotImm hf5))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)) := by rw [hp6', hp5]; exact pc_add4_idx idx 5 (by omega)
  have hc6 : s6.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc6', hc5]
  have hf6 := fetch_at_code sealedAuctionWords s6 (idx + 6) _ hc6 hp6 h6 (by omega)
  obtain ⟨s7, ho7, hp7', hc7', hm7', hco7, hr7⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf6 trivial rfl rfl (step_AND s6 .x23 .x23 .x31 hf6))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7)) := by rw [hp7', hp6]; exact pc_add4_idx idx 6 (by omega)
  have hc7 : s7.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc7', hc6]
  have hf7 := fetch_at_code sealedAuctionWords s7 (idx + 7) _ hc7 hp7 h7 (by omega)
  obtain ⟨s8, ho8, hp8', hc8', hm8', hco8, hr8⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf7 trivial rfl rfl (step_XOR s7 .x21 .x21 .x23 hf7))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)) := by rw [hp8', hp7]; exact pc_add4_idx idx 7 (by omega)
  rw [hpc] at ho1; rw [hp1] at ho2; rw [hp2] at ho3; rw [hp3] at ho4
  rw [hp4] at ho5; rw [hp5] at ho6; rw [hp6] at ho7; rw [hp7] at ho8
  have hmask : s2.getReg .x31 = 0#64 - (if BitVec.ult (s.getReg .x20) (s.getReg rCur) then 1#64 else 0#64) := by
    simp [hr2, hr1]
  have hx20 : s8.getReg .x20 = if (s.getReg .x20).toNat < (s.getReg rCur).toNat then s.getReg rCur else s.getReg .x20 := by
    have hrC2 : s2.getReg rCur = s.getReg rCur := by rw [hr2, ite_eq_right hrCur.2.2.2.2, hr1, ite_eq_right hrCur.2.2.2.2]
    have hx20_2 : s2.getReg .x20 = s.getReg .x20 := by simp [hr2, hr1]
    have hx22_3 : s3.getReg .x22 = s.getReg .x20 ^^^ s.getReg rCur := by rw [hr3]; simp [hx20_2, hrC2]
    have hx22_4 : s4.getReg .x22 = (s.getReg .x20 ^^^ s.getReg rCur) &&& s2.getReg .x31 := by
      rw [hr4]; simp [hx22_3, hr3]
    have hx20_5 : s5.getReg .x20 = s.getReg .x20 ^^^ ((s.getReg .x20 ^^^ s.getReg rCur) &&& s2.getReg .x31) := by
      rw [hr5]; simp [hx22_4, hr4, hr3, hx20_2]
    have hx20_8 : s8.getReg .x20 = s5.getReg .x20 := by simp [hr8, hr7, hr6]
    rw [hx20_8, hx20_5, hmask, branchless_select_eq, sltu_iff_lt]
    by_cases h : (s.getReg .x20).toNat < (s.getReg rCur).toNat <;> simp [h]
  have hx21 : s8.getReg .x21 = if (s.getReg .x20).toNat < (s.getReg rCur).toNat then BitVec.signExtend 64 slotImm else s.getReg .x21 := by
    have hx21_5 : s5.getReg .x21 = s.getReg .x21 := by simp [hr5, hr4, hr3, hr2, hr1]
    have hx31_6 : s6.getReg .x31 = s2.getReg .x31 := by simp [hr6, hr5, hr4, hr3]
    have hx23_6 : s6.getReg .x23 = s.getReg .x21 ^^^ BitVec.signExtend 64 slotImm := by rw [hr6]; simp [hx21_5]
    have hx23_7 : s7.getReg .x23 = (s.getReg .x21 ^^^ BitVec.signExtend 64 slotImm) &&& s2.getReg .x31 := by
      rw [hr7]; simp [hx23_6, hx31_6]
    have hx21_8 : s8.getReg .x21 = s.getReg .x21 ^^^ ((s.getReg .x21 ^^^ BitVec.signExtend 64 slotImm) &&& s2.getReg .x31) := by
      rw [hr8]; simp [hx23_7, hr7, hr6, hx21_5]
    rw [hx21_8, hmask, branchless_select_eq, sltu_iff_lt]
    by_cases h : (s.getReg .x20).toNat < (s.getReg rCur).toNat <;> simp [h]
  refine ⟨s8, ?_, hp8, by rw [hc8', hc7', hc6', hc5', hc4', hc3', hc2', hc1'],
    by rw [hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1'],
    by rw [hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; rfl,
    hx20, hx21, ?_⟩
  · rw [stepNWithObs_cons 7 s s1 _ ho1, stepNWithObs_cons 6 s1 s2 _ ho2,
        stepNWithObs_cons 5 s2 s3 _ ho3, stepNWithObs_cons 4 s3 s4 _ ho4,
        stepNWithObs_cons 3 s4 s5 _ ho5, stepNWithObs_cons 2 s5 s6 _ ho6,
        stepNWithObs_cons 1 s6 s7 _ ho7, stepNWithObs_cons 0 s7 s8 _ ho8]
    rfl
  · intro r h20 h21 h22 h23 h31
    rw [hr8, ite_eq_right h21, hr7, ite_eq_right h23, hr6, ite_eq_right h23, hr5, ite_eq_right h20,
        hr4, ite_eq_right h22, hr3, ite_eq_right h22, hr2, ite_eq_right h31, hr1, ite_eq_right h31]

/-- Reusable proof for the 10-instruction store-6-words & return epilogue at `idx`.
    Emits `store6RetTrace idx` (100% fixed PCs, fixed `OUT_BASE + 8*k` addresses, fixed `CostVec`)! -/
private theorem exec_store6_ret_obs (s : MachineState) (idx : Nat)
    (rW0 rW1 rRep : Reg) (stImm : BitVec 12) (w0 w1 repVal : Word)
    (hsc : s.code = loadWords CODE_BASE sealedAuctionWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx16 : s.getReg .x16 = OUT_BASE)
    (hw0 : s.getReg rW0 = w0) (hw1 : s.getReg rW1 = w1)
    (hrep : rRep ≠ .x10 → s.getReg rRep = repVal)
    (hrepNotX10 : rRep ≠ .x10)
    (h0 : sealedAuctionWords[idx]? = some (encode (.SD .x16 rW0 0#12)))
    (h1 : sealedAuctionWords[idx + 1]? = some (encode (.SD .x16 rW1 8#12)))
    (h2 : sealedAuctionWords[idx + 2]? = some (encode (.SD .x16 .x7 16#12)))
    (h3 : sealedAuctionWords[idx + 3]? = some (encode (.SD .x16 .x28 24#12)))
    (h4 : sealedAuctionWords[idx + 4]? = some (encode (.SD .x16 .x29 32#12)))
    (h5 : sealedAuctionWords[idx + 5]? = some (encode (.SD .x16 .x30 40#12)))
    (h6 : sealedAuctionWords[idx + 6]? = some (encode (.ADDI .x10 .x0 stImm)))
    (h7 : sealedAuctionWords[idx + 7]? = some (encode (.ADDI .x11 rRep 0#12)))
    (h8 : sealedAuctionWords[idx + 8]? = some (encode (.ADDI .x12 .x0 0#12)))
    (h9 : sealedAuctionWords[idx + 9]? = some (encode (.JALR .x0 .x1 0#12)))
    (hb : 4 * (idx + 10) < 2 ^ 64) :
    ∃ s', stepNWithObs 10 s = some (s', store6RetTrace idx) ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 3, mem := 6, branch := 1, mulDiv := 0 } ∧
      extractAuctionPub s' = (BitVec.signExtend 64 stImm, repVal, 0#64, w0, w1) := by
  have hf0 := fetch_at_code sealedAuctionWords s idx _ hsc hpc h0 (by omega)
  obtain ⟨s1, ho1, hp1', hc1', hm1', hco1, hr1⟩ :=
    mk_obs_mem (obs_sd_step hf0 (step_SD s .x16 rW0 0#12 hf0 (by rw [hx16, add_zero_imm]; exact outBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide))))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by rw [hp1', hpc]; simpa using pc_add4_idx idx 0 (by omega)
  have hc1 : s1.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc1', hsc]
  have hf1 := fetch_at_code sealedAuctionWords s1 (idx + 1) _ hc1 hp1 h1 (by omega)
  obtain ⟨s2, ho2, hp2', hc2', hm2', hco2, hr2⟩ :=
    mk_obs_mem (obs_sd_step hf1 (step_SD s1 .x16 rW1 8#12 hf1 (by rw [hr1, hx16]; exact outBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; decide))))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by rw [hp2', hp1]; exact pc_add4_idx idx 1 (by omega)
  have hc2 : s2.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc2', hc1]
  have hf2 := fetch_at_code sealedAuctionWords s2 (idx + 2) _ hc2 hp2 h2 (by omega)
  obtain ⟨s3, ho3, hp3', hc3', hm3', hco3, hr3⟩ :=
    mk_obs_mem (obs_sd_step hf2 (step_SD s2 .x16 .x7 16#12 hf2 (by rw [hr2, hr1, hx16]; exact outBase_valid_dword 2 (by unfold MAX_ARRAY_LEN; decide))))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 3)) := by rw [hp3', hp2]; exact pc_add4_idx idx 2 (by omega)
  have hc3 : s3.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc3', hc2]
  have hf3 := fetch_at_code sealedAuctionWords s3 (idx + 3) _ hc3 hp3 h3 (by omega)
  obtain ⟨s4, ho4, hp4', hc4', hm4', hco4, hr4⟩ :=
    mk_obs_mem (obs_sd_step hf3 (step_SD s3 .x16 .x28 24#12 hf3 (by rw [hr3, hr2, hr1, hx16]; exact outBase_valid_dword 3 (by unfold MAX_ARRAY_LEN; decide))))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 4)) := by rw [hp4', hp3]; exact pc_add4_idx idx 3 (by omega)
  have hc4 : s4.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc4', hc3]
  have hf4 := fetch_at_code sealedAuctionWords s4 (idx + 4) _ hc4 hp4 h4 (by omega)
  obtain ⟨s5, ho5, hp5', hc5', hm5', hco5, hr5⟩ :=
    mk_obs_mem (obs_sd_step hf4 (step_SD s4 .x16 .x29 32#12 hf4 (by rw [hr4, hr3, hr2, hr1, hx16]; exact outBase_valid_dword 4 (by unfold MAX_ARRAY_LEN; decide))))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 5)) := by rw [hp5', hp4]; exact pc_add4_idx idx 4 (by omega)
  have hc5 : s5.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc5', hc4]
  have hf5 := fetch_at_code sealedAuctionWords s5 (idx + 5) _ hc5 hp5 h5 (by omega)
  obtain ⟨s6, ho6, hp6', hc6', hm6', hco6, hr6⟩ :=
    mk_obs_mem (obs_sd_step hf5 (step_SD s5 .x16 .x30 40#12 hf5 (by rw [hr5, hr4, hr3, hr2, hr1, hx16]; exact outBase_valid_dword 5 (by unfold MAX_ARRAY_LEN; decide))))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 6)) := by rw [hp6', hp5]; exact pc_add4_idx idx 5 (by omega)
  have hc6 : s6.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc6', hc5]
  have hf6 := fetch_at_code sealedAuctionWords s6 (idx + 6) _ hc6 hp6 h6 (by omega)
  obtain ⟨s7, ho7, hp7', hc7', hm7', hco7, hr7⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf6 trivial rfl rfl (step_ADDI s6 .x10 .x0 stImm hf6))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 7)) := by rw [hp7', hp6]; exact pc_add4_idx idx 6 (by omega)
  have hc7 : s7.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc7', hc6]
  have hf7 := fetch_at_code sealedAuctionWords s7 (idx + 7) _ hc7 hp7 h7 (by omega)
  obtain ⟨s8, ho8, hp8', hc8', hm8', hco8, hr8⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf7 trivial rfl rfl (step_ADDI s7 .x11 rRep 0#12 hf7))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 8)) := by rw [hp8', hp7]; exact pc_add4_idx idx 7 (by omega)
  have hc8 : s8.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc8', hc7]
  have hf8 := fetch_at_code sealedAuctionWords s8 (idx + 8) _ hc8 hp8 h8 (by omega)
  obtain ⟨s9, ho9, hp9', hc9', hm9', hco9, hr9⟩ :=
    mk_obs_reg (by decide) (obs_alu_step hf8 trivial rfl rfl (step_ADDI s8 .x12 .x0 0#12 hf8))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 9)) := by rw [hp9', hp8]; exact pc_add4_idx idx 8 (by omega)
  have hc9 : s9.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc9', hc8]
  have hx1_9 : s9.getReg .x1 = HALT_ADDR := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1]
  have hf9 := fetch_at_code sealedAuctionWords s9 (idx + 9) _ hc9 hp9 h9 (by omega)
  have hs10r := step_JALR s9 .x0 .x1 0#12 hf9 (by rw [hx1_9]; rfl)
  simp only [MachineState.setReg_x0] at hs10r
  obtain ⟨s10, ho10, hp10', _, hm10', hco10, hr10⟩ := mk_obs_pc (obs_br_step hf9 trivial rfl rfl hs10r)
  -- Rewrite observation event addresses to fixed OUT_BASE + 8*k
  rw [hpc, hx16, add_zero_imm] at ho1
  rw [hp1, hr1, hx16] at ho2
  rw [hp2, hr2, hr1, hx16] at ho3
  rw [hp3, hr3, hr2, hr1, hx16] at ho4
  rw [hp4, hr4, hr3, hr2, hr1, hx16] at ho5
  rw [hp5, hr5, hr4, hr3, hr2, hr1, hx16] at ho6
  rw [hp6] at ho7; rw [hp7] at ho8; rw [hp8] at ho9; rw [hp9] at ho10
  have hmEq : s10.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword
        (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) w0)
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) w1)
        (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (s.getReg .x7))
        (OUT_BASE + BitVec.ofNat 64 (8 * 3)) (s.getReg .x28))
        (OUT_BASE + BitVec.ofNat 64 (8 * 4)) (s.getReg .x29))
        (OUT_BASE + BitVec.ofNat 64 (8 * 5)) (s.getReg .x30) := by
    simp only [hm10', hm9', hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1',
               hr5, hr4, hr3, hr2, hr1, hx16, hw0, hw1, add_zero_imm]
    rfl
  have hslot : ∀ (m : Word → BitVec 8) (j1 j2 : Nat) (v : Word), j1 < 6 → j2 < 2 → j1 ≠ j2 →
      readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * j1)) v) (OUT_BASE + BitVec.ofNat 64 (8 * j2)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j2)) := fun m j1 j2 v h1' h2' hne =>
    readDword_writeDword_diff_slot m OUT_BASE j1 j2 v (by have : OUT_BASE.toNat = 0x40004000 := rfl; omega) hne
  have hread0 : readDword s10.mem OUT_BASE = w0 := by
    rw [show readDword s10.mem OUT_BASE = readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) by simp, hmEq]
    rw [hslot _ 5 0 _ (by decide) (by decide) (by decide),
        hslot _ 4 0 _ (by decide) (by decide) (by decide),
        hslot _ 3 0 _ (by decide) (by decide) (by decide),
        hslot _ 2 0 _ (by decide) (by decide) (by decide),
        hslot _ 1 0 _ (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  have hread1 : readDword s10.mem (OUT_BASE + 8#64) = w1 := by
    rw [show readDword s10.mem (OUT_BASE + 8#64) = readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) by rfl, hmEq]
    rw [hslot _ 5 1 _ (by decide) (by decide) (by decide),
        hslot _ 4 1 _ (by decide) (by decide) (by decide),
        hslot _ 3 1 _ (by decide) (by decide) (by decide),
        hslot _ 2 1 _ (by decide) (by decide) (by decide),
        readDword_writeDword_same]
  refine ⟨s10, ?_, by rw [hp10', hx1_9]; rfl,
    by rw [hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; rfl, ?_⟩
  · rw [stepNWithObs_cons 9 s s1 _ ho1, stepNWithObs_cons 8 s1 s2 _ ho2,
        stepNWithObs_cons 7 s2 s3 _ ho3, stepNWithObs_cons 6 s3 s4 _ ho4,
        stepNWithObs_cons 5 s4 s5 _ ho5, stepNWithObs_cons 4 s5 s6 _ ho6,
        stepNWithObs_cons 3 s6 s7 _ ho7, stepNWithObs_cons 2 s7 s8 _ ho8,
        stepNWithObs_cons 1 s8 s9 _ ho9, stepNWithObs_cons 0 s9 s10 _ ho10]
    rfl
  · unfold extractAuctionPub
    rw [hread0, hread1]
    have hx10_10 : s10.getReg .x10 = BitVec.signExtend 64 stImm := by simp [hr10, hr9, hr8, hr7]
    have hx11_10 : s10.getReg .x11 = repVal := by
      rw [hr10, hr9]; simp only [reduceCtorEq, ↓reduceIte]
      rw [hr8]; simp only [↓reduceIte, hr7, ite_eq_right hrepNotX10, hr6, hr5, hr4, hr3, hr2, hr1, hrep hrepNotX10, add_zero_imm]
    have hx12_10 : s10.getReg .x12 = 0#64 := by simp [hr10, hr9]
    rw [hx10_10, hx11_10, hx12_10]

/-- Prologue (idx 0..5): loads all 6 state words with exact constant-time `load6Trace`. -/
private theorem exec_prologue6_obs (inp : AuctionInput) :
    ∃ s6, stepNWithObs 6 (initAuctionState inp) = some (s6, load6Trace) ∧
      s6.pc = CODE_BASE + 24#64 ∧
      s6.code = loadWords CODE_BASE sealedAuctionWords ∧
      s6.getReg .x1 = HALT_ADDR ∧ s6.getReg .x16 = OUT_BASE ∧
      s6.getReg .x12 = inp.cmd ∧ s6.getReg .x13 = inp.user ∧ s6.getReg .x14 = inp.amount ∧
      s6.getReg .x5 = inp.closed ∧ s6.getReg .x6 = inp.winner ∧
      s6.getReg .x7 = inp.b0 ∧ s6.getReg .x28 = inp.b1 ∧
      s6.getReg .x29 = inp.b2 ∧ s6.getReg .x30 = inp.b3 ∧
      s6.cost = { mem := 6 } := by
  let s0 := initAuctionState inp
  let st := [inp.closed, inp.winner, inp.b0, inp.b1, inp.b2, inp.b3]
  have hstLen : st.length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN st; simp
  have hc0 := fetch_at sealedAuctionWords 0 (.LD .x5  .x10 0#12)  (by decide) (by decide)
  have hc1 := fetch_at sealedAuctionWords 1 (.LD .x6  .x10 8#12)  (by decide) (by decide)
  have hc2 := fetch_at sealedAuctionWords 2 (.LD .x7  .x10 16#12) (by decide) (by decide)
  have hc3 := fetch_at sealedAuctionWords 3 (.LD .x28 .x10 24#12) (by decide) (by decide)
  have hc4 := fetch_at sealedAuctionWords 4 (.LD .x29 .x10 32#12) (by decide) (by decide)
  have hc5 := fetch_at sealedAuctionWords 5 (.LD .x30 .x10 40#12) (by decide) (by decide)
  have hf0 : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by simp only [s0, initAuctionState, initMachineState_code, initMachineState_pc]; exact hc0
  obtain ⟨s1, ho1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_obs_reg (by decide) (obs_ld_step hf0 (step_LD s0 .x5 .x10 0#12 hf0 (by simp only [s0, initAuctionState, initMachineState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; decide))))
  have hp1 : s1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hcd1 : s1.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcd1']; rfl
  have hf1 : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by rw [hcd1, hp1]; exact hc1
  obtain ⟨s2, ho2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_obs_reg (by decide) (obs_ld_step hf1 (step_LD s1 .x6 .x10 8#12 hf1 (by simp only [hr1, s0, initAuctionState, initMachineState_x10]; exact inBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; decide))))
  have hp2 : s2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
  have hcd2 : s2.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcd2', hcd1]
  have hf2 : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by rw [hcd2, hp2]; exact hc2
  obtain ⟨s3, ho3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_obs_reg (by decide) (obs_ld_step hf2 (step_LD s2 .x7 .x10 16#12 hf2 (by simp only [hr2, hr1, s0, initAuctionState, initMachineState_x10]; exact inBase_valid_dword 2 (by unfold MAX_ARRAY_LEN; decide))))
  have hp3 : s3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
  have hcd3 : s3.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcd3', hcd2]
  have hf3 : s3.code s3.pc = some (encode (.LD .x28 .x10 24#12)) := by rw [hcd3, hp3]; exact hc3
  obtain ⟨s4, ho4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_obs_reg (by decide) (obs_ld_step hf3 (step_LD s3 .x28 .x10 24#12 hf3 (by simp only [hr3, hr2, hr1, s0, initAuctionState, initMachineState_x10]; exact inBase_valid_dword 3 (by unfold MAX_ARRAY_LEN; decide))))
  have hp4 : s4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
  have hcd4 : s4.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcd4', hcd3]
  have hf4 : s4.code s4.pc = some (encode (.LD .x29 .x10 32#12)) := by rw [hcd4, hp4]; exact hc4
  obtain ⟨s5, ho5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_obs_reg (by decide) (obs_ld_step hf4 (step_LD s4 .x29 .x10 32#12 hf4 (by simp only [hr4, hr3, hr2, hr1, s0, initAuctionState, initMachineState_x10]; exact inBase_valid_dword 4 (by unfold MAX_ARRAY_LEN; decide))))
  have hp5 : s5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
  have hcd5 : s5.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcd5', hcd4]
  have hf5 : s5.code s5.pc = some (encode (.LD .x30 .x10 40#12)) := by rw [hcd5, hp5]; exact hc5
  obtain ⟨s6, ho6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_obs_reg (by decide) (obs_ld_step hf5 (step_LD s5 .x30 .x10 40#12 hf5 (by simp only [hr5, hr4, hr3, hr2, hr1, s0, initAuctionState, initMachineState_x10]; exact inBase_valid_dword 5 (by unfold MAX_ARRAY_LEN; decide))))
  have hpc0 : s0.pc = CODE_BASE + 0#64 := by simp [s0, initAuctionState]
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  rw [hpc0, hx10_0, add_zero_imm] at ho1
  rw [hp1, hr1] at ho2; simp only [reduceCtorEq, ↓reduceIte, hx10_0] at ho2
  rw [hp2, hr2, hr1] at ho3; simp only [reduceCtorEq, ↓reduceIte, hx10_0] at ho3
  rw [hp3, hr3, hr2, hr1] at ho4; simp only [reduceCtorEq, ↓reduceIte, hx10_0] at ho4
  rw [hp4, hr4, hr3, hr2, hr1] at ho5; simp only [reduceCtorEq, ↓reduceIte, hx10_0] at ho5
  rw [hp5, hr5, hr4, hr3, hr2, hr1] at ho6; simp only [reduceCtorEq, ↓reduceIte, hx10_0] at ho6
  have hr0 := readDword_initPureMem st 0 (by simp [st]) hstLen
  have hr1m := readDword_initPureMem st 1 (by simp [st]) hstLen
  have hr2m := readDword_initPureMem st 2 (by simp [st]) hstLen
  have hr3m := readDword_initPureMem st 3 (by simp [st]) hstLen
  have hr4m := readDword_initPureMem st 4 (by simp [st]) hstLen
  have hr5m := readDword_initPureMem st 5 (by simp [st]) hstLen
  refine ⟨s6, ?_, by rw [hp6', hp5]; rfl, by rw [hcd6', hcd5],
    by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0, initAuctionState],
    by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0, initAuctionState],
    by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0, initAuctionState],
    by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0, initAuctionState],
    by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0, initAuctionState],
    by simp only [hr6, hr5, hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initAuctionState, initMachineState_mem, initMachineState_x10, add_zero_imm]; simpa [st] using hr0,
    by simp only [hr6, hr5, hr4, hr3, hr2, hm1', hr1, reduceCtorEq, ↓reduceIte, s0, initAuctionState, initMachineState_mem, initMachineState_x10]; simpa [st] using hr1m,
    by simp only [hr6, hr5, hr4, hr3, hm2', hm1', hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initAuctionState, initMachineState_mem, initMachineState_x10]; simpa [st] using hr2m,
    by simp only [hr6, hr5, hr4, hm3', hm2', hm1', hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initAuctionState, initMachineState_mem, initMachineState_x10]; simpa [st] using hr3m,
    by simp only [hr6, hr5, hm4', hm3', hm2', hm1', hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initAuctionState, initMachineState_mem, initMachineState_x10]; simpa [st] using hr4m,
    by simp only [hr6, hm5', hm4', hm3', hm2', hm1', hr5, hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initAuctionState, initMachineState_mem, initMachineState_x10]; simpa [st] using hr5m,
    by rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl⟩
  rw [stepNWithObs_cons 5 s0 s1 _ ho1, stepNWithObs_cons 4 s1 s2 _ ho2,
      stepNWithObs_cons 3 s2 s3 _ ho3, stepNWithObs_cons 2 s3 s4 _ ho4,
      stepNWithObs_cons 1 s4 s5 _ ho5, stepNWithObs_cons 0 s5 s6 _ ho6]
  rfl

/-- Master constant-time execution characterization of `sealed_auction.bin`:
    for EVERY `inp : AuctionInput`, there exists a deterministic `(steps, tr, cost, pubOut)`
    such that:
    - `steps`, `tr : List ObsEvent`, and `cost : CostVec` depend STRICTLY on public `(cmd, closed, user)`!
    - `pubOut` depends STRICTLY on public `(cmd, closed, winner, user)` AND `auctionInputDeclassify inp`! -/
def auctionExpectedTrace (cmd closed user : Word) : Nat × List ObsEvent × CostVec :=
  if cmd == 0#64 then
    if closed != 0#64 then
      (18, load6Trace ++
        [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } }] ++
        store6RetTrace 100, { alu := 3, mem := 12, branch := 3 })
    else if !BitVec.ult user 4#64 then
      (20, load6Trace ++
        [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } },
         { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } }] ++
        store6RetTrace 100, { alu := 4, mem := 12, branch := 4 })
    else
      (44, load6Trace ++
        [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } },
         { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } }] ++
        bidCmovTrace 15 ++ bidCmovTrace 21 ++ bidCmovTrace 27 ++ bidCmovTrace 33 ++
        store6RetTrace 39, { alu := 28, mem := 12, branch := 4 })
  else if cmd == 1#64 then
    if closed != 0#64 then
      (20, load6Trace ++
        [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 28#64, memAddr := none, cost := { alu := 1 } },
         { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 196#64, memAddr := none, cost := { branch := 1 } }] ++
        store6RetTrace 100, { alu := 4, mem := 12, branch := 4 })
    else
      (47, load6Trace ++
        [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 28#64, memAddr := none, cost := { alu := 1 } },
         { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 196#64, memAddr := none, cost := { branch := 1 } },
         { pc := CODE_BASE + 200#64, memAddr := none, cost := { alu := 1 } },
         { pc := CODE_BASE + 204#64, memAddr := none, cost := { alu := 1 } }] ++
        argmaxStepTrace 52 ++ argmaxStepTrace 60 ++ argmaxStepTrace 68 ++
        [{ pc := CODE_BASE + 304#64, memAddr := none, cost := { alu := 1 } }] ++
        store6RetTrace 77, { alu := 31, mem := 12, branch := 4 })
  else if cmd == 2#64 then
    (24, load6Trace ++
      [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
       { pc := CODE_BASE + 28#64, memAddr := none, cost := { alu := 1 } },
       { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } },
       { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } },
       { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } },
       { pc := CODE_BASE + 348#64, memAddr := none, cost := { alu := 1 } },
       { pc := CODE_BASE + 352#64, memAddr := none, cost := { alu := 1 } },
       { pc := CODE_BASE + 356#64, memAddr := none, cost := { alu := 1 } }] ++
      store6RetTrace 90, { alu := 8, mem := 12, branch := 4 })
  else
    (22, load6Trace ++
      [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
       { pc := CODE_BASE + 28#64, memAddr := none, cost := { alu := 1 } },
       { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } },
       { pc := CODE_BASE + 36#64, memAddr := none, cost := { alu := 1 } },
       { pc := CODE_BASE + 40#64, memAddr := none, cost := { branch := 1 } },
       { pc := CODE_BASE + 44#64, memAddr := none, cost := { branch := 1 } }] ++
      store6RetTrace 100, { alu := 5, mem := 12, branch := 5 })

def auctionExpectedPub (cmd closed winner user : Word) (decl : Option Word) :
    Word × Word × Word × Word × Word :=
  if cmd == 0#64 then
    if closed != 0#64 || !BitVec.ult user 4#64 then
      (1#64, 0#64, 0#64, closed, winner)
    else
      (0#64, 0#64, 0#64, 0#64, 0#64)
  else if cmd == 1#64 then
    if closed != 0#64 then
      (1#64, 0#64, 0#64, closed, winner)
    else
      let w := decl.getD 0#64
      (0#64, w, 0#64, 1#64, w)
  else if cmd == 2#64 then
    let c' := if BitVec.ult 0#64 closed then 1#64 else 0#64
    let w' := winner &&& (0#64 - c')
    (0#64, w', 0#64, c', w')
  else
    (1#64, 0#64, 0#64, closed, winner)

/-- Exact trace-emitting execution theorem for `sealed_auction.bin` across ALL inputs! -/
theorem sealedAuction_exec_exact (inp : AuctionInput) :
    let (k, tr, c) := auctionExpectedTrace inp.cmd inp.closed inp.user
    ∃ s', stepNWithObs k (initAuctionState inp) = some (s', tr) ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = c ∧
      extractAuctionPub s' = auctionExpectedPub inp.cmd inp.closed inp.winner inp.user (auctionInputDeclassify inp) := by
  obtain ⟨s6, ho6, hp6, hc6, hx1_6, hx16_6, hx12_6, hx13_6, hx14_6, hx5_6, hx6_6, hx7_6, hx28_6, hx29_6, hx30_6, hco6⟩ :=
    exec_prologue6_obs inp
  -- Common reject finisher at idx 100
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE sealedAuctionWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 100) →
      s.getReg .x1 = HALT_ADDR → s.getReg .x16 = OUT_BASE →
      s.getReg .x5 = inp.closed → s.getReg .x6 = inp.winner →
      ∃ sf, stepNWithObs 10 s = some (sf, store6RetTrace 100) ∧
        sf.pc = HALT_ADDR ∧ sf.cost = s.cost + { alu := 3, mem := 6, branch := 1 } ∧
        extractAuctionPub sf = (1#64, 0#64, 0#64, inp.closed, inp.winner) := by
    intro s hsc hpc hx1 hx16 hx5 hx6
    exact exec_store6_ret_obs s 100 .x5 .x6 .x0 1#12 inp.closed inp.winner 0#64 hsc hpc hx1 hx16 hx5 hx6
      (fun _ => rfl) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- idx 6: BEQ x12, x0, +24 (cmd == 0 -> idx 12)
  have hf6 := fetch_at_code sealedAuctionWords s6 6 (.BEQ .x12 .x0 24#13) hc6 hp6 (by decide) (by decide)
  obtain ⟨s7, ho7, hp7', hc7', _, hco7, hr7⟩ :=
    mk_obs_pc (obs_br_step hf6 (by unfold Instr.validEncoding; decide) rfl rfl (step_BEQ s6 .x12 .x0 24#13 hf6 (by decide) (fun _ => by rw [hp6]; rfl)))
  rw [hp6] at ho7
  cases hcmd0 : (inp.cmd == 0#64) with
  | true =>
    have hp7 : s7.pc = CODE_BASE + 48#64 := by rw [hp7', hx12_6]; simp [hcmd0, hp6]; rfl
    have hc7 : s7.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc7', hc6]
    have hf12 := fetch_at_code sealedAuctionWords s7 12 (.BNE .x5 .x0 352#13) hc7 hp7 (by decide) (by decide)
    obtain ⟨s8, ho8, hp8', hc8', _, hco8, hr8⟩ :=
      mk_obs_pc (obs_br_step hf12 (by unfold Instr.validEncoding; decide) rfl rfl (step_BNE s7 .x5 .x0 352#13 hf12 (by decide) (fun _ => by rw [hp7]; rfl)))
    rw [hp7] at ho8
    cases hcl : (inp.closed != 0#64) with
    | true =>
      have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 100) := by
        rw [hp8', hr7, hx5_6]; simp [hcl, hp7]; rfl
      obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := hrej s8 (by rw [hc8', hc7]) hp8 (by simp [hr8, hr7, hx1_6])
        (by simp [hr8, hr7, hx16_6]) (by simp [hr8, hr7, hx5_6]) (by simp [hr8, hr7, hx6_6])
      dsimp only [auctionExpectedTrace, auctionExpectedPub]
      simp only [hcmd0, hcl, Bool.true_or, ↓reduceIte]
      have hrun := stepNWithObs_trans (stepNWithObs_trans ho6 (by rw [stepNWithObs_cons 1 s6 s7 _ ho7, stepNWithObs_cons 0 s7 s8 _ ho8]; rfl)) hrf
      refine ⟨sf, ?_, hpf, by rw [hcof, hco8, hco7, hco6]; rfl, hpubf⟩
      simpa [List.append_assoc] using hrun
    | false =>
      have hp8 : s8.pc = CODE_BASE + 52#64 := by rw [hp8', hr7, hx5_6]; simp [hcl, hp7]; rfl
      have hc8 : s8.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc8', hc7]
      have hf13 := fetch_at_code sealedAuctionWords s8 13 (.ADDI .x20 .x0 4#12) hc8 hp8 (by decide) (by decide)
      obtain ⟨s9, ho9, hp9', hc9', _, hco9, hr9⟩ := mk_obs_reg (by decide) (obs_alu_step hf13 trivial rfl rfl (step_ADDI s8 .x20 .x0 4#12 hf13))
      have hp9 : s9.pc = CODE_BASE + 56#64 := by rw [hp9', hp8]; rfl
      have hc9 : s9.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc9', hc8]
      have hf14 := fetch_at_code sealedAuctionWords s9 14 (.BGEU .x13 .x20 344#13) hc9 hp9 (by decide) (by decide)
      obtain ⟨s10, ho10, hp10', hc10', _, hco10, hr10⟩ :=
        mk_obs_pc (obs_br_step hf14 (by unfold Instr.validEncoding; decide) rfl rfl (step_BGEU s9 .x13 .x20 344#13 hf14 (by decide) (fun _ => by rw [hp9]; rfl)))
      rw [hp8] at ho9; rw [hp9] at ho10
      have hrun10 : stepNWithObs 10 (initAuctionState inp) = some (s10,
          load6Trace ++ [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
                         { pc := CODE_BASE + 48#64, memAddr := none, cost := { branch := 1 } },
                         { pc := CODE_BASE + 52#64, memAddr := none, cost := { alu := 1 } },
                         { pc := CODE_BASE + 56#64, memAddr := none, cost := { branch := 1 } }]) :=
        stepNWithObs_trans ho6 (by
          rw [stepNWithObs_cons 3 s6 s7 _ ho7, stepNWithObs_cons 2 s7 s8 _ ho8,
              stepNWithObs_cons 1 s8 s9 _ ho9, stepNWithObs_cons 0 s9 s10 _ ho10]; rfl)
      have hx13_9 : s9.getReg .x13 = inp.user := by simp [hr9, hr8, hr7, hx13_6]
      have hx20_9 : s9.getReg .x20 = 4#64 := by simp [hr9]
      cases hu : BitVec.ult inp.user 4#64 with
      | false =>
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 100) := by
          rw [hp10', hx13_9, hx20_9, hu]; simp [hp9]; rfl
        obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := hrej s10 (by rw [hc10', hc9]) hp10
          (by simp [hr10, hr9, hr8, hr7, hx1_6]) (by simp [hr10, hr9, hr8, hr7, hx16_6])
          (by simp [hr10, hr9, hr8, hr7, hx5_6]) (by simp [hr10, hr9, hr8, hr7, hx6_6])
        dsimp only [auctionExpectedTrace, auctionExpectedPub]
        simp only [hcmd0, hcl, hu, Bool.not_false, Bool.false_or, ↓reduceIte]
        refine ⟨sf, ?_, hpf, by rw [hcof, hco10, hco9, hco8, hco7, hco6]; rfl, hpubf⟩
        simpa [List.append_assoc] using stepNWithObs_trans hrun10 hrf
      | true =>
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) := by
          rw [hp10', hx13_9, hx20_9, hu]; simp [hp9]; rfl
        have hc10 : s10.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc10', hc9]
        obtain ⟨b1, hob1, hpb1, hcb1, _, hcob1, hrb1⟩ := exec_bid_cmov_obs s10 15 0#12 .x7 (by decide) hc10 hp10
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨b2, hob2, hpb2, hcb2, _, hcob2, hrb2⟩ := exec_bid_cmov_obs b1 21 1#12 .x28 (by decide) (by rw [hcb1, hc10]) hpb1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨b3, hob3, hpb3, hcb3, _, hcob3, hrb3⟩ := exec_bid_cmov_obs b2 27 2#12 .x29 (by decide) (by rw [hcb2, hcb1, hc10]) hpb2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨b4, hob4, hpb4, hcb4, _, hcob4, hrb4⟩ := exec_bid_cmov_obs b3 33 3#12 .x30 (by decide) (by rw [hcb3, hcb2, hcb1, hc10]) hpb3
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := exec_store6_ret_obs b4 39 .x0 .x0 .x0 0#12 0#64 0#64 0#64
          (by rw [hcb4, hcb3, hcb2, hcb1, hc10]) hpb4
          (by rw [hrb4 .x1 (by decide) (by decide) (by decide), hrb3 .x1 (by decide) (by decide) (by decide),
                  hrb2 .x1 (by decide) (by decide) (by decide), hrb1 .x1 (by decide) (by decide) (by decide)]; simp [hr10, hr9, hr8, hr7, hx1_6])
          (by rw [hrb4 .x16 (by decide) (by decide) (by decide), hrb3 .x16 (by decide) (by decide) (by decide),
                  hrb2 .x16 (by decide) (by decide) (by decide), hrb1 .x16 (by decide) (by decide) (by decide)]; simp [hr10, hr9, hr8, hr7, hx16_6])
          rfl rfl (fun _ => rfl) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        dsimp only [auctionExpectedTrace, auctionExpectedPub]
        simp only [hcmd0, hcl, hu, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        have hrun := stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans hrun10 hob1) hob2) hob3) hob4) hrf
        refine ⟨sf, ?_, hpf, by rw [hcof, hcob4, hcob3, hcob2, hcob1, hco10, hco9, hco8, hco7, hco6]; rfl, hpubf⟩
        simpa [List.append_assoc] using hrun
  | false =>
    have hp7 : s7.pc = CODE_BASE + 28#64 := by rw [hp7', hx12_6]; simp [hcmd0, hp6]; rfl
    have hc7 : s7.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc7', hc6]
    have hf7 := fetch_at_code sealedAuctionWords s7 7 (.ADDI .x20 .x0 1#12) hc7 hp7 (by decide) (by decide)
    obtain ⟨s8, ho8, hp8', hc8', _, hco8, hr8⟩ := mk_obs_reg (by decide) (obs_alu_step hf7 trivial rfl rfl (step_ADDI s7 .x20 .x0 1#12 hf7))
    have hp8 : s8.pc = CODE_BASE + 32#64 := by rw [hp8', hp7]; rfl
    have hc8 : s8.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc8', hc7]
    have hf8 := fetch_at_code sealedAuctionWords s8 8 (.BEQ .x12 .x20 164#13) hc8 hp8 (by decide) (by decide)
    obtain ⟨s9, ho9, hp9', hc9', _, hco9, hr9⟩ :=
      mk_obs_pc (obs_br_step hf8 (by unfold Instr.validEncoding; decide) rfl rfl (step_BEQ s8 .x12 .x20 164#13 hf8 (by decide) (fun _ => by rw [hp8]; rfl)))
    rw [hp7] at ho8; rw [hp8] at ho9
    have hx12_8 : s8.getReg .x12 = inp.cmd := by simp [hr8, hr7, hx12_6]
    have hx20_8 : s8.getReg .x20 = 1#64 := by simp [hr8]
    have hrun9 : stepNWithObs 9 (initAuctionState inp) = some (s9,
        load6Trace ++ [{ pc := CODE_BASE + 24#64, memAddr := none, cost := { branch := 1 } },
                       { pc := CODE_BASE + 28#64, memAddr := none, cost := { alu := 1 } },
                       { pc := CODE_BASE + 32#64, memAddr := none, cost := { branch := 1 } }]) :=
      stepNWithObs_trans ho6 (by
        rw [stepNWithObs_cons 2 s6 s7 _ ho7, stepNWithObs_cons 1 s7 s8 _ ho8, stepNWithObs_cons 0 s8 s9 _ ho9]; rfl)
    cases hcmd1 : (inp.cmd == 1#64) with
    | true =>
      have hp9 : s9.pc = CODE_BASE + 196#64 := by rw [hp9', hx12_8, hx20_8, hcmd1]; simp [hp8]; rfl
      have hc9 : s9.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc9', hc8]
      have hf49 := fetch_at_code sealedAuctionWords s9 49 (.BNE .x5 .x0 204#13) hc9 hp9 (by decide) (by decide)
      obtain ⟨s10, ho10, hp10', hc10', _, hco10, hr10⟩ :=
        mk_obs_pc (obs_br_step hf49 (by unfold Instr.validEncoding; decide) rfl rfl (step_BNE s9 .x5 .x0 204#13 hf49 (by decide) (fun _ => by rw [hp9]; rfl)))
      rw [hp9] at ho10
      have hrun10 := stepNWithObs_trans hrun9 (by rw [stepNWithObs_cons 0 s9 s10 _ ho10]; rfl)
      cases hcl : (inp.closed != 0#64) with
      | true =>
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 100) := by
          rw [hp10']; simp only [hr9, hr8, hr7, reduceCtorEq, ↓reduceIte, hx5_6, MachineState.getReg_x0, hcl, hp9]; rfl
        obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := hrej s10 (by rw [hc10', hc9]) hp10
          (by simp [hr10, hr9, hr8, hr7, hx1_6]) (by simp [hr10, hr9, hr8, hr7, hx16_6])
          (by simp [hr10, hr9, hr8, hr7, hx5_6]) (by simp [hr10, hr9, hr8, hr7, hx6_6])
        dsimp only [auctionExpectedTrace, auctionExpectedPub]
        simp only [hcmd0, hcmd1, hcl, Bool.false_eq_true, ↓reduceIte]
        refine ⟨sf, ?_, hpf, by rw [hcof, hco10, hco9, hco8, hco7, hco6]; rfl, hpubf⟩
        simpa [List.append_assoc] using stepNWithObs_trans hrun10 hrf
      | false =>
        have hcl0 : (inp.closed == 0#64) = true := by
          simp only [bne, Bool.not_eq_false'] at hcl; exact hcl
        have hp10 : s10.pc = CODE_BASE + 200#64 := by
          rw [hp10']; simp only [hr9, hr8, hr7, reduceCtorEq, ↓reduceIte, hx5_6, MachineState.getReg_x0, hcl, Bool.false_eq_true, hp9]; rfl
        have hc10 : s10.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc10', hc9]
        have hf50 := fetch_at_code sealedAuctionWords s10 50 (.ADDI .x20 .x7 0#12) hc10 hp10 (by decide) (by decide)
        obtain ⟨s11, ho11, hp11', hc11', _, hco11, hr11⟩ := mk_obs_reg (by decide) (obs_alu_step hf50 trivial rfl rfl (step_ADDI s10 .x20 .x7 0#12 hf50))
        have hp11 : s11.pc = CODE_BASE + 204#64 := by rw [hp11', hp10]; rfl
        have hc11 : s11.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc11', hc10]
        have hf51 := fetch_at_code sealedAuctionWords s11 51 (.ADDI .x21 .x0 0#12) hc11 hp11 (by decide) (by decide)
        obtain ⟨s12, ho12, hp12', hc12', _, hco12, hr12⟩ := mk_obs_reg (by decide) (obs_alu_step hf51 trivial rfl rfl (step_ADDI s11 .x21 .x0 0#12 hf51))
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hp12', hp11]; rfl
        have hc12 : s12.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc12', hc11]
        rw [hp10] at ho11; rw [hp11] at ho12
        have hrun12 := stepNWithObs_trans hrun10 (by rw [stepNWithObs_cons 1 s10 s11 _ ho11, stepNWithObs_cons 0 s11 s12 _ ho12]; rfl)
        have hx20_12 : s12.getReg .x20 = inp.b0 := by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx7_6]
        have hx21_12 : s12.getReg .x21 = 0#64 := by simp [hr12]
        have hx28_12 : s12.getReg .x28 = inp.b1 := by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx28_6]
        have hx29_12 : s12.getReg .x29 = inp.b2 := by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx29_6]
        have hx30_12 : s12.getReg .x30 = inp.b3 := by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx30_6]
        -- 3 branchless argmax steps
        obtain ⟨a1, hoa1, hpa1, hca1, _, hcoa1, hv1, hi1, hra1⟩ :=
          exec_argmax_step_obs s12 52 1#12 .x28 (by decide) hc12 hp12
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨a2, hoa2, hpa2, hca2, _, hcoa2, hv2, hi2, hra2⟩ :=
          exec_argmax_step_obs a1 60 2#12 .x29 (by decide) (by rw [hca1, hc12]) hpa1
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        obtain ⟨a3, hoa3, hpa3, hca3, _, hcoa3, _, hi3, hra3⟩ :=
          exec_argmax_step_obs a2 68 3#12 .x30 (by decide) (by rw [hca2, hca1, hc12]) hpa2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        -- idx 76: ADDI x24, x0, 1
        have hca3_eq : a3.code = loadWords CODE_BASE sealedAuctionWords := by rw [hca3, hca2, hca1, hc12]
        have hf76 := fetch_at_code sealedAuctionWords a3 76 (.ADDI .x24 .x0 1#12) hca3_eq hpa3 (by decide) (by decide)
        obtain ⟨a4, hoa4, hpa4', hca4', _, hcoa4, hra4⟩ := mk_obs_reg (by decide) (obs_alu_step hf76 trivial rfl rfl (step_ADDI a3 .x24 .x0 1#12 hf76))
        have hpa4 : a4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 77) := by rw [hpa4', hpa3]; rfl
        rw [hpa3] at hoa4
        have hwinEq : a3.getReg .x21 = argmaxBids [inp.b0, inp.b1, inp.b2, inp.b3] := by
          rw [hi3, hi2, hi1, hv2, hv1]
          rw [hra2 .x30 (by decide) (by decide) (by decide) (by decide) (by decide),
              hra1 .x30 (by decide) (by decide) (by decide) (by decide) (by decide),
              hra1 .x29 (by decide) (by decide) (by decide) (by decide) (by decide),
              hx20_12, hx21_12, hx28_12, hx29_12, hx30_12]
          exact argmaxBids_4_eq inp.b0 inp.b1 inp.b2 inp.b3
        have hwin4 : a4.getReg .x21 = argmaxBids [inp.b0, inp.b1, inp.b2, inp.b3] := by simp [hra4, hwinEq]
        obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := exec_store6_ret_obs a4 77 .x24 .x21 .x21 0#12
          1#64 (argmaxBids [inp.b0, inp.b1, inp.b2, inp.b3]) (argmaxBids [inp.b0, inp.b1, inp.b2, inp.b3])
          (by rw [hca4', hca3_eq]) hpa4
          (by rw [hra4]; simp only [reduceCtorEq, ↓reduceIte]
              rw [hra3 .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
                  hra2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
                  hra1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hr12, hr11, hr10, hr9, hr8, hr7, hx1_6])
          (by rw [hra4]; simp only [reduceCtorEq, ↓reduceIte]
              rw [hra3 .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
                  hra2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
                  hra1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hr12, hr11, hr10, hr9, hr8, hr7, hx16_6])
          (by simp [hra4]) hwin4 (fun _ => hwin4) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        dsimp only [auctionExpectedTrace, auctionExpectedPub, auctionInputDeclassify]
        simp only [hcmd0, hcmd1, hcl, hcl0, Bool.and_true, Bool.false_eq_true, Option.getD_some, ↓reduceIte]
        have hrun := stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans hrun12 hoa1) hoa2) hoa3)
          (by rw [stepNWithObs_cons 0 a3 a4 _ hoa4]; rfl)) hrf
        refine ⟨sf, ?_, hpf, by rw [hcof, hcoa4, hcoa3, hcoa2, hcoa1, hco12, hco11, hco10, hco9, hco8, hco7, hco6]; rfl, hpubf⟩
        simpa [List.append_assoc] using hrun
    | false =>
      have hp9 : s9.pc = CODE_BASE + 36#64 := by rw [hp9', hx12_8, hx20_8, hcmd1]; simp [hp8]; rfl
      have hc9 : s9.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc9', hc8]
      have hf9 := fetch_at_code sealedAuctionWords s9 9 (.ADDI .x20 .x0 2#12) hc9 hp9 (by decide) (by decide)
      obtain ⟨s10, ho10, hp10', hc10', _, hco10, hr10⟩ := mk_obs_reg (by decide) (obs_alu_step hf9 trivial rfl rfl (step_ADDI s9 .x20 .x0 2#12 hf9))
      have hp10 : s10.pc = CODE_BASE + 40#64 := by rw [hp10', hp9]; rfl
      have hc10 : s10.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc10', hc9]
      have hf10 := fetch_at_code sealedAuctionWords s10 10 (.BEQ .x12 .x20 308#13) hc10 hp10 (by decide) (by decide)
      obtain ⟨s11, ho11, hp11', hc11', _, hco11, hr11⟩ :=
        mk_obs_pc (obs_br_step hf10 (by unfold Instr.validEncoding; decide) rfl rfl (step_BEQ s10 .x12 .x20 308#13 hf10 (by decide) (fun _ => by rw [hp10]; rfl)))
      rw [hp9] at ho10; rw [hp10] at ho11
      have hrun11 := stepNWithObs_trans hrun9 (by rw [stepNWithObs_cons 1 s9 s10 _ ho10, stepNWithObs_cons 0 s10 s11 _ ho11]; rfl)
      have hx12_10 : s10.getReg .x12 = inp.cmd := by simp [hr10, hr9, hx12_8]
      have hx20_10 : s10.getReg .x20 = 2#64 := by simp [hr10]
      cases hcmd2 : (inp.cmd == 2#64) with
      | true =>
        have hp11 : s11.pc = CODE_BASE + 348#64 := by rw [hp11', hx12_10, hx20_10, hcmd2]; simp [hp10]; rfl
        have hc11 : s11.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc11', hc10]
        have hf87 := fetch_at_code sealedAuctionWords s11 87 (.SLTU .x5 .x0 .x5) hc11 hp11 (by decide) (by decide)
        obtain ⟨r1, hor1, hpr1', hcr1', _, hcor1, hrr1⟩ := mk_obs_reg (by decide) (obs_alu_step hf87 trivial rfl rfl (step_SLTU s11 .x5 .x0 .x5 hf87))
        have hpr1 : r1.pc = CODE_BASE + 352#64 := by rw [hpr1', hp11]; rfl
        have hcr1 : r1.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcr1', hc11]
        have hf88 := fetch_at_code sealedAuctionWords r1 88 (.SUB .x31 .x0 .x5) hcr1 hpr1 (by decide) (by decide)
        obtain ⟨r2, hor2, hpr2', hcr2', _, hcor2, hrr2⟩ := mk_obs_reg (by decide) (obs_alu_step hf88 trivial rfl rfl (step_SUB r1 .x31 .x0 .x5 hf88))
        have hpr2 : r2.pc = CODE_BASE + 356#64 := by rw [hpr2', hpr1]; rfl
        have hcr2 : r2.code = loadWords CODE_BASE sealedAuctionWords := by rw [hcr2', hcr1]
        have hf89 := fetch_at_code sealedAuctionWords r2 89 (.AND .x6 .x6 .x31) hcr2 hpr2 (by decide) (by decide)
        obtain ⟨r3, hor3, hpr3', hcr3', _, hcor3, hrr3⟩ := mk_obs_reg (by decide) (obs_alu_step hf89 trivial rfl rfl (step_AND r2 .x6 .x6 .x31 hf89))
        have hpr3 : r3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hpr3', hpr2]; rfl
        rw [hp11] at hor1; rw [hpr1] at hor2; rw [hpr2] at hor3
        let c' := if BitVec.ult 0#64 inp.closed then 1#64 else 0#64
        let w' := inp.winner &&& (0#64 - c')
        have hx5_r3 : r3.getReg .x5 = c' := by simp [hrr3, hrr2, hrr1, hr11, hr10, hr9, hr8, hr7, hx5_6, c']
        have hx6_r3 : r3.getReg .x6 = w' := by
          rw [hrr3]; simp only [↓reduceIte, hrr2, hrr1, hr11, hr10, hr9, hr8, hr7, hx6_6, hx5_6, c', w']
          rfl
        obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := exec_store6_ret_obs r3 90 .x5 .x6 .x6 0#12 c' w' w'
          (by rw [hcr3', hcr2]) hpr3
          (by simp [hrr3, hrr2, hrr1, hr11, hr10, hr9, hr8, hr7, hx1_6])
          (by simp [hrr3, hrr2, hrr1, hr11, hr10, hr9, hr8, hr7, hx16_6])
          hx5_r3 hx6_r3 (fun _ => hx6_r3) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        dsimp only [auctionExpectedTrace, auctionExpectedPub]
        simp only [hcmd0, hcmd1, hcmd2, Bool.false_eq_true, ↓reduceIte]
        have hrun := stepNWithObs_trans (stepNWithObs_trans hrun11 (by rw [stepNWithObs_cons 2 s11 r1 _ hor1, stepNWithObs_cons 1 r1 r2 _ hor2, stepNWithObs_cons 0 r2 r3 _ hor3]; rfl)) hrf
        refine ⟨sf, ?_, hpf, by rw [hcof, hcor3, hcor2, hcor1, hco11, hco10, hco9, hco8, hco7, hco6]; rfl, hpubf⟩
        simpa [List.append_assoc] using hrun
      | false =>
        have hp11 : s11.pc = CODE_BASE + 44#64 := by rw [hp11', hx12_10, hx20_10, hcmd2]; simp [hp10]; rfl
        have hc11 : s11.code = loadWords CODE_BASE sealedAuctionWords := by rw [hc11', hc10]
        have hf11 := fetch_at_code sealedAuctionWords s11 11 (.JAL .x0 356#21) hc11 hp11 (by decide) (by decide)
        have hjal := step_JAL s11 .x0 356#21 hf11 (by decide) (by rw [hp11]; rfl)
        simp only [MachineState.setReg_x0] at hjal
        obtain ⟨s12, ho12, hp12', hc12', _, hco12, hr12⟩ := mk_obs_pc (obs_br_step hf11 (by unfold Instr.validEncoding; decide) rfl rfl hjal)
        rw [hp11] at ho12
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 100) := by rw [hp12', hp11]; rfl
        obtain ⟨sf, hrf, hpf, hcof, hpubf⟩ := hrej s12 (by rw [hc12', hc11]) hp12
          (by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx1_6])
          (by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx16_6])
          (by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx5_6])
          (by simp [hr12, hr11, hr10, hr9, hr8, hr7, hx6_6])
        dsimp only [auctionExpectedTrace, auctionExpectedPub]
        simp only [hcmd0, hcmd1, hcmd2, Bool.false_eq_true, ↓reduceIte]
        have hrun := stepNWithObs_trans (stepNWithObs_trans hrun11 (by rw [stepNWithObs_cons 0 s11 s12 _ ho12]; rfl)) hrf
        refine ⟨sf, ?_, hpf, by rw [hcof, hco12, hco11, hco10, hco9, hco8, hco7, hco6]; rfl, hpubf⟩
        simpa [List.append_assoc] using hrun

/-! ## Top-Level 6-Kernel Theorems: `ConstantTimeNI`, `DeclassifyingNI`, `SelfStabilizing 1` -/

/-- **Theorem 1 (`DeclassifyingNI`):** Full 2-run declassifying constant-time non-interference
    for the real 110-instruction RV64IM `sealed_auction.bin` across ALL commands!
    Secret bids NEVER leak to public outputs, PC traces, memory addresses, or `CostVec`,
    EXCEPT `argmaxBids [b0, b1, b2, b3]` strictly on `close()` when `closed == 0`. -/
theorem sealedAuction_declassifyingNI :
    DeclassifyingNI auctionInputPubEq auctionInputDeclassify
      (Rv64RunOutcome initAuctionState HALT_ADDR extractAuctionPub) := by
  have hhalts : ∀ inp : AuctionInput,
      ∃ out, Rv64RunOutcome initAuctionState HALT_ADDR extractAuctionPub inp out := by
    intro inp
    obtain ⟨s', hr, hh, _, _⟩ := sealedAuction_exec_exact inp
    exact ⟨{ pubOut := extractAuctionPub s'
             trace  := (auctionExpectedTrace inp.cmd inp.closed inp.user).2.1
             cost   := s'.cost },
           (auctionExpectedTrace inp.cmd inp.closed inp.user).1, s', hr, hh, rfl, rfl⟩
  refine ⟨fun in1 in2 _ _ => ⟨fun _ => hhalts in2, fun _ => hhalts in1⟩, ?_⟩
  intro in1 in2 out1 out2 hpub hdecl ⟨st1, s1, hr1, hh1, ho1, hc1⟩ ⟨st2, s2, hr2, hh2, ho2, hc2⟩
  obtain ⟨hcl, hwin, hcmd, husr⟩ := hpub
  have h1 := sealedAuction_exec_exact in1
  have h2 := sealedAuction_exec_exact in2
  obtain ⟨s1', hr1', hh1', hc1', hp1'⟩ := h1
  obtain ⟨s2', hr2', hh2', hc2', hp2'⟩ := h2
  have hlenW : sealedAuctionWords.length ≤ MAX_CODE_WORDS := by decide
  obtain ⟨_, hs1Eq, htr1Eq⟩ := stepNWithObs_unique_halt (words := sealedAuctionWords) rfl hlenW hr1' hh1' hr1 hh1
  obtain ⟨_, hs2Eq, htr2Eq⟩ := stepNWithObs_unique_halt (words := sealedAuctionWords) rfl hlenW hr2' hh2' hr2 hh2
  subst hs1Eq; subst hs2Eq
  refine ⟨?_, ?_, ?_⟩
  · rw [ho1, ho2, hp1', hp2', hcmd, hcl, hwin, husr, hdecl]
  · rw [htr1Eq, htr2Eq, hcmd, hcl, husr]
  · rw [hc1, hc2, hc1', hc2', hcmd, hcl, husr]

/-- **Theorem 2 (`ConstantTimeNI` on `bid`):** Strict 2-run constant-time non-interference
    (zero declassification!) for `sealed_auction.bin` whenever `cmd = 0` (`bid`). -/
theorem sealedAuction_bid_constantTimeNI :
    ConstantTimeNI
      (fun a b : AuctionInput => a.cmd = 0#64 ∧ b.cmd = 0#64 ∧ auctionInputPubEq a b)
      (Rv64RunOutcome initAuctionState HALT_ADDR extractAuctionPub) := by
  refine ⟨?_, ?_⟩
  · intro in1 in2 ⟨hc1, hc2, hpub⟩
    have hdecl : auctionInputDeclassify in1 = auctionInputDeclassify in2 := by
      unfold auctionInputDeclassify; rw [hc1, hc2]; rfl
    exact sealedAuction_declassifyingNI.1 in1 in2 hpub hdecl
  · intro in1 in2 out1 out2 ⟨hc1, hc2, hpub⟩ r1 r2
    have hdecl : auctionInputDeclassify in1 = auctionInputDeclassify in2 := by
      unfold auctionInputDeclassify; rw [hc1, hc2]; rfl
    exact sealedAuction_declassifyingNI.2 in1 in2 out1 out2 hpub hdecl r1 r2

/-- **Theorem 3 (Exact Branchless `argmax`):** Executing `close()` on open `sealed_auction.bin`
    halts with `reply = post_winner = argmaxBids [b0, b1, b2, b3]` and `post_closed = 1`! -/
theorem sealedAuction_close_exact_argmax (winner b0 b1 b2 b3 : Word) :
    let inp : AuctionInput :=
      { closed := 0#64, winner := winner, b0 := b0, b1 := b1, b2 := b2, b3 := b3,
        cmd := 1#64, user := 0#64, amount := 0#64 }
    let w := argmaxBids [b0, b1, b2, b3]
    ∃ steps s' tr,
      stepNWithObs steps (initAuctionState inp) = some (s', tr) ∧
      s'.pc = HALT_ADDR ∧
      extractAuctionPub s' = (0#64, w, 0#64, 1#64, w) := by
  intro inp w
  obtain ⟨s', hr, hh, _, hp⟩ := sealedAuction_exec_exact inp
  exact ⟨47, s', _, hr, hh, by simpa [inp, w, auctionExpectedPub, auctionInputDeclassify] using hp⟩

/-- Concrete 6-word auction state for 1-step self-stabilization (`recover within 1 steps`). -/
structure AuctionRecover6 where
  closed : Word
  winner : Word
  b0     : Word
  b1     : Word
  b2     : Word
  b3     : Word
  deriving DecidableEq, BEq, Repr

/-- Valid invariant subspace: `closed ∈ {0, 1}` and `closed = 0 → winner = 0`. -/
def auction6Inv (st : AuctionRecover6) : Prop :=
  (st.closed = 0#64 ∨ st.closed = 1#64) ∧ (st.closed = 0#64 → st.winner = 0#64)

/-- Recovery step realized by `sealed_auction.bin` (`cmd = 2`): normalizes `closed` and
    masks `winner` to `0` whenever `closed = 0`. -/
def auction6RecoverStep (st : AuctionRecover6) : AuctionRecover6 :=
  let c' := if BitVec.ult 0#64 st.closed then 1#64 else 0#64
  { st with closed := c', winner := st.winner &&& (0#64 - c') }

/-- **Theorem 4 (`SelfStabilizing 1`):** From ANY arbitrary corrupted 6-word auction state,
    `sealed_auction.bin` (`cmd = 2`) executes `auction6RecoverStep` and satisfies
    `WrelaCore.Core.RelationsAndOwnership.SelfStabilizing 1`! -/
theorem sealedAuction_selfStabilizing_1 :
    SelfStabilizing 1 auction6Inv auction6RecoverStep ∧
    (∀ st : AuctionRecover6,
      let inp : AuctionInput :=
        { closed := st.closed, winner := st.winner, b0 := st.b0, b1 := st.b1, b2 := st.b2, b3 := st.b3,
          cmd := 2#64, user := 0#64, amount := 0#64 }
      let st' := auction6RecoverStep st
      ∃ steps s' tr,
        stepNWithObs steps (initAuctionState inp) = some (s', tr) ∧
        s'.pc = HALT_ADDR ∧
        extractAuctionPub s' = (0#64, st'.winner, 0#64, st'.closed, st'.winner)) := by
  constructor
  · apply selfStabilizing_of_entry_and_closed
    · intro st
      change auction6Inv (auction6RecoverStep st)
      unfold auction6Inv auction6RecoverStep
      dsimp only
      cases BitVec.ult 0#64 st.closed
      · simp
      · simp
    · intro st _
      unfold auction6Inv auction6RecoverStep
      dsimp only
      cases BitVec.ult 0#64 st.closed
      · simp
      · simp
  · intro st
    let inp : AuctionInput :=
      { closed := st.closed, winner := st.winner, b0 := st.b0, b1 := st.b1, b2 := st.b2, b3 := st.b3,
        cmd := 2#64, user := 0#64, amount := 0#64 }
    obtain ⟨s', hr, hh, _, hp⟩ := sealedAuction_exec_exact inp
    exact ⟨24, s', _, hr, hh, by simpa [inp, auctionExpectedPub, auction6RecoverStep] using hp⟩

/-! ## Positive Counterexample: Adversarial `secret_branch_leak.bin` Violates `ConstantTimeNI` -/

/-- **Theorem 5 (`¬ ConstantTimeNI` Counterexample):** The secret-branching RV64IM binary
    `ExtendedBinWords.secretBranchLeakWords` (from `cas_seed/cheats/v3/secret_branch_leak.wrela`)
    PROVABLY violates `ConstantTimeNI` because secret parity (`secret_key = 0` vs `1`)
    diverges in public output, PC trace, AND total `CostVec`! -/
theorem secretBranchLeak_not_constantTimeNI :
    ¬ ConstantTimeNI
      (fun (a b : U64 × U64) => a.1 = b.1)
      (Rv64RunOutcome (initPubSecState secretBranchLeakWords) HALT_ADDR (fun s => s.getReg .x10)) := by
  intro ⟨_, hct⟩
  have hc0 := fetch_at secretBranchLeakWords 0 (.ANDI .x5  .x12 1#12)  (by decide) (by decide)
  have hc1 := fetch_at secretBranchLeakWords 1 (.BEQ  .x5  .x0  16#13) (by decide) (by decide)
  have hc2 := fetch_at secretBranchLeakWords 2 (.ADDI .x6  .x11 1#12)  (by decide) (by decide)
  have hc3 := fetch_at secretBranchLeakWords 3 (.ADDI .x10 .x0  1#12)  (by decide) (by decide)
  have hc4 := fetch_at secretBranchLeakWords 4 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  have hc5 := fetch_at secretBranchLeakWords 5 (.ADDI .x10 .x0  0#12)  (by decide) (by decide)
  have hc6 := fetch_at secretBranchLeakWords 6 (.JALR .x0  .x1  0#12)  (by decide) (by decide)
  -- Run A: guess = 5, secret = 0 -> takes BEQ to idx 5 -> 4 steps, x10 = 0, cost = { alu := 2, branch := 2 }
  have hrunA : ∃ sA trA,
      stepNWithObs 4 (initPubSecState secretBranchLeakWords (5#64, 0#64)) = some (sA, trA) ∧
      sA.pc = HALT_ADDR ∧ sA.getReg .x10 = 0#64 ∧ sA.cost = { alu := 2, branch := 2 } := by
    let s0 := initPubSecState secretBranchLeakWords (5#64, 0#64)
    have hf0 : s0.code s0.pc = some (encode (.ANDI .x5 .x12 1#12)) := by simpa [s0, initPubSecState] using hc0
    obtain ⟨s1, ho1, hp1', hcd1', _, hco1, hr1⟩ := mk_obs_reg (by decide) (obs_alu_step hf0 trivial rfl rfl (step_ANDI s0 .x5 .x12 1#12 hf0))
    have hp1 : s1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
    have hcd1 : s1.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd1']; rfl
    have hf1 : s1.code s1.pc = some (encode (.BEQ .x5 .x0 16#13)) := by rw [hcd1, hp1]; exact hc1
    obtain ⟨s2, ho2, hp2', hcd2', _, hco2, hr2⟩ := mk_obs_pc (obs_br_step hf1 (by unfold Instr.validEncoding; decide) rfl rfl (step_BEQ s1 .x5 .x0 16#13 hf1 (by decide) (fun _ => by rw [hp1]; rfl)))
    have hx5_1 : s1.getReg .x5 = 0#64 := by rw [hr1]; simp only [↓reduceIte, s0]; decide
    have hp2 : s2.pc = CODE_BASE + 20#64 := by rw [hp2', hx5_1]; simp [hp1]; rfl
    have hcd2 : s2.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd2', hcd1]
    have hf2 : s2.code s2.pc = some (encode (.ADDI .x10 .x0 0#12)) := by rw [hcd2, hp2]; exact hc5
    obtain ⟨s3, ho3, hp3', hcd3', _, hco3, hr3⟩ := mk_obs_reg (by decide) (obs_alu_step hf2 trivial rfl rfl (step_ADDI s2 .x10 .x0 0#12 hf2))
    have hp3 : s3.pc = CODE_BASE + 24#64 := by rw [hp3', hp2]; rfl
    have hcd3 : s3.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd3', hcd2]
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by rw [hr3]; simp only [reduceCtorEq, ↓reduceIte, hr2, hr1]; rfl
    have hf3 : s3.code s3.pc = some (encode (.JALR .x0 .x1 0#12)) := by rw [hcd3, hp3]; exact hc6
    have hs4r := step_JALR s3 .x0 .x1 0#12 hf3 (by rw [hx1_3]; rfl)
    simp only [MachineState.setReg_x0] at hs4r
    obtain ⟨s4, ho4, hp4', _, _, hco4, hr4⟩ := mk_obs_pc (obs_br_step hf3 trivial rfl rfl hs4r)
    refine ⟨s4, _, by rw [stepNWithObs_cons 3 s0 s1 _ ho1, stepNWithObs_cons 2 s1 s2 _ ho2,
                          stepNWithObs_cons 1 s2 s3 _ ho3, stepNWithObs_cons 0 s3 s4 _ ho4]; rfl,
      by rw [hp4', hx1_3]; rfl, by simp [hr4, hr3], by rw [hco4, hco3, hco2, hco1]; rfl⟩
  -- Run B: guess = 5, secret = 1 -> falls through BEQ -> 5 steps, x10 = 1, cost = { alu := 3, branch := 2 }
  have hrunB : ∃ sB trB,
      stepNWithObs 5 (initPubSecState secretBranchLeakWords (5#64, 1#64)) = some (sB, trB) ∧
      sB.pc = HALT_ADDR ∧ sB.getReg .x10 = 1#64 ∧ sB.cost = { alu := 3, branch := 2 } := by
    let s0 := initPubSecState secretBranchLeakWords (5#64, 1#64)
    have hf0 : s0.code s0.pc = some (encode (.ANDI .x5 .x12 1#12)) := by simpa [s0, initPubSecState] using hc0
    obtain ⟨s1, ho1, hp1', hcd1', _, hco1, hr1⟩ := mk_obs_reg (by decide) (obs_alu_step hf0 trivial rfl rfl (step_ANDI s0 .x5 .x12 1#12 hf0))
    have hp1 : s1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
    have hcd1 : s1.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd1']; rfl
    have hf1 : s1.code s1.pc = some (encode (.BEQ .x5 .x0 16#13)) := by rw [hcd1, hp1]; exact hc1
    obtain ⟨s2, ho2, hp2', hcd2', _, hco2, hr2⟩ := mk_obs_pc (obs_br_step hf1 (by unfold Instr.validEncoding; decide) rfl rfl (step_BEQ s1 .x5 .x0 16#13 hf1 (by decide) (fun _ => by rw [hp1]; rfl)))
    have hx5_1 : s1.getReg .x5 = 1#64 := by rw [hr1]; simp only [↓reduceIte, s0]; decide
    have hp2 : s2.pc = CODE_BASE + 8#64 := by rw [hp2', hx5_1]; simp [hp1]; rfl
    have hcd2 : s2.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd2', hcd1]
    have hf2 : s2.code s2.pc = some (encode (.ADDI .x6 .x11 1#12)) := by rw [hcd2, hp2]; exact hc2
    obtain ⟨s3, ho3, hp3', hcd3', _, hco3, hr3⟩ := mk_obs_reg (by decide) (obs_alu_step hf2 trivial rfl rfl (step_ADDI s2 .x6 .x11 1#12 hf2))
    have hp3 : s3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
    have hcd3 : s3.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd3', hcd2]
    have hf3 : s3.code s3.pc = some (encode (.ADDI .x10 .x0 1#12)) := by rw [hcd3, hp3]; exact hc3
    obtain ⟨s4, ho4, hp4', hcd4', _, hco4, hr4⟩ := mk_obs_reg (by decide) (obs_alu_step hf3 trivial rfl rfl (step_ADDI s3 .x10 .x0 1#12 hf3))
    have hp4 : s4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
    have hcd4 : s4.code = loadWords CODE_BASE secretBranchLeakWords := by rw [hcd4', hcd3]
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by rw [hr4]; simp only [reduceCtorEq, ↓reduceIte, hr3, hr2, hr1]; rfl
    have hf4 : s4.code s4.pc = some (encode (.JALR .x0 .x1 0#12)) := by rw [hcd4, hp4]; exact hc4
    have hs5r := step_JALR s4 .x0 .x1 0#12 hf4 (by rw [hx1_4]; rfl)
    simp only [MachineState.setReg_x0] at hs5r
    obtain ⟨s5, ho5, hp5', _, _, hco5, hr5⟩ := mk_obs_pc (obs_br_step hf4 trivial rfl rfl hs5r)
    refine ⟨s5, _, by rw [stepNWithObs_cons 4 s0 s1 _ ho1, stepNWithObs_cons 3 s1 s2 _ ho2,
                          stepNWithObs_cons 2 s2 s3 _ ho3, stepNWithObs_cons 1 s3 s4 _ ho4,
                          stepNWithObs_cons 0 s4 s5 _ ho5]; rfl,
      by rw [hp5', hx1_4]; rfl, by simp [hr5, hr4], by rw [hco5, hco4, hco3, hco2, hco1]; rfl⟩
  obtain ⟨sA, trA, hrA, hhA, hoA, hcA⟩ := hrunA
  obtain ⟨sB, trB, hrB, hhB, hoB, hcB⟩ := hrunB
  have hres := hct (5#64, 0#64) (5#64, 1#64)
    { pubOut := sA.getReg .x10, trace := trA, cost := sA.cost }
    { pubOut := sB.getReg .x10, trace := trB, cost := sB.cost }
    rfl
    ⟨4, sA, hrA, hhA, rfl, rfl⟩
    ⟨5, sB, hrB, hhB, rfl, rfl⟩
  have h01 : (0#64 : Word) = 1#64 := by rw [← hoA, ← hoB]; exact hres.1
  exact absurd h01 (by decide)

end ExtendedProofs.SealedAuction
