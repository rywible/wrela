/-
  Wrela.Isa.Simt: Audited, zero-dependency SRAM-resident SIMT GPU warp execution model
  (WarpSize = 32) with per-lane RV64 register files, 32-bank shared SRAM conflict
  accounting, barrier synchronization, XOR lane shuffle, bit-exact 32-bit instruction
  encoding/decoding, monotone 4-axis SimtCostVec tracking, and a proved SIMT warp
  tree-reduction equivalence theorem modulo 2^64.
-/
import Wrela.Isa.Rv64

namespace Wrela.Isa.Simt

open Wrela.Isa.Rv64

/-! ## Warp Geometry, Predication, and Per-Lane Register Files -/

/-- Architectural GPU warp width (32 lockstep SIMT lanes). -/
def WarpSize : Nat := 32

/-- Shared SRAM bank count matching warp width (32 independent banks). -/
def SramBanks : Nat := 32

/-- Shared SRAM capacity in 64-bit words (4096 words = 32 KiB SRAM-resident scratchpad). -/
def SramWords : Nat := 4096

/-- Lane index within a 32-lane warp (`0 .. 31`). -/
abbrev LaneId := Fin WarpSize

/-- 32-bit active-lane predicate mask (`bit l = 1` iff lane `l` is active). -/
abbrev PredMask := BitVec 32

/-- All-active 32-lane predicate mask (`0xffffffff`). -/
def allLanesMask : PredMask := 0xffffffff#32

/-- Check whether lane `l` is active under predicate mask `mask`. -/
def laneActive (mask : PredMask) (l : LaneId) : Bool :=
  mask.getLsbD l.val

@[simp]
theorem laneActive_allLanesMask (l : LaneId) : laneActive allLanesMask l = true := by
  have hlt : l.val < 32 := l.isLt
  unfold laneActive allLanesMask
  generalize l.val = k at hlt ⊢
  match k with
  | 0  => rfl | 1  => rfl | 2  => rfl | 3  => rfl
  | 4  => rfl | 5  => rfl | 6  => rfl | 7  => rfl
  | 8  => rfl | 9  => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
  | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl
  | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | _ + 32 => omega

/-- Build a `PredMask` from a boolean predicate over `LaneId`. -/
def buildMaskAux (p : LaneId → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    buildMaskAux p k +
      if h : k < WarpSize then
        if p ⟨k, h⟩ then 2 ^ k else 0
      else 0

/-- Construct a 32-bit `PredMask` from a per-lane predicate. -/
def buildMask (p : LaneId → Bool) : PredMask :=
  BitVec.ofNat 32 (buildMaskAux p WarpSize)

/-- Per-lane 64-bit architectural register file (`x0` hardwired to 0). -/
abbrev RegFile := Reg → Word

/-- Zero-initialized register file. -/
def RegFile.zero : RegFile := fun _ => 0#64

/-- Read register `r` from a lane's `RegFile` (`x0` always returns `0#64`). -/
def RegFile.get (rf : RegFile) (r : Reg) : Word :=
  if r = .x0 then 0#64 else rf r

/-- Write register `r` in a lane's `RegFile` (writes to `x0` are ignored). -/
def RegFile.set (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  if r = .x0 then rf
  else fun r' => if r' = r then v else rf r'

@[simp] theorem RegFile.get_x0 (rf : RegFile) : rf.get .x0 = 0#64 := rfl
@[simp] theorem RegFile.set_x0 (rf : RegFile) (v : Word) : rf.set .x0 v = rf := rfl

@[simp]
theorem RegFile.get_set_same (rf : RegFile) (r : Reg) (v : Word) (hr : r ≠ .x0) :
    (rf.set r v).get r = v := by
  simp [RegFile.set, RegFile.get, hr]

@[simp]
theorem RegFile.get_set_ne (rf : RegFile) (r r' : Reg) (v : Word) (hne : r' ≠ r) :
    (rf.set r v).get r' = rf.get r' := by
  unfold RegFile.set RegFile.get
  by_cases hr : r = .x0
  · simp [hr]
  · simp [hr, hne]

/-! ## Shared SRAM Bank Map & Strict Bank-Conflict Accounting -/

/-- Word-addressed shared SRAM map (`0 .. SramWords - 1`). -/
abbrev SharedSram := Nat → Word

/-- Zero-initialized shared SRAM. -/
def SharedSram.zero : SharedSram := fun _ => 0#64

/-- Bank index for a 64-bit word offset in 32-bank shared SRAM. -/
def sramBank (wordAddr : Nat) : Nat :=
  wordAddr % SramBanks

/-- Bounds check for a shared SRAM word address. -/
def isValidSramAddr (wordAddr : Nat) : Bool :=
  wordAddr < SramWords

/-- Check whether every active lane accesses a valid in-bounds SRAM word address. -/
def allActiveValidSramAux (mask : PredMask) (addrs : LaneId → Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    allActiveValidSramAux mask addrs k &&
      if h : k < WarpSize then
        if laneActive mask ⟨k, h⟩ then isValidSramAddr (addrs ⟨k, h⟩) else true
      else true

/-- Bounds validity across all active lanes in a warp. -/
def allActiveValidSram (mask : PredMask) (addrs : LaneId → Nat) : Bool :=
  allActiveValidSramAux mask addrs WarpSize

/-- Count how many active lanes in `[0, k)` target shared SRAM bank `bank`. -/
def bankCountAux (mask : PredMask) (addrs : LaneId → Nat) (bank : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    bankCountAux mask addrs bank k +
      if h : k < WarpSize then
        if laneActive mask ⟨k, h⟩ && sramBank (addrs ⟨k, h⟩) == bank then 1 else 0
      else 0

/-- Total number of active lanes targeting shared SRAM bank `bank`. -/
def bankCount (mask : PredMask) (addrs : LaneId → Nat) (bank : Nat) : Nat :=
  bankCountAux mask addrs bank WarpSize

/-- Maximum active-lane load across banks `[0, b)`. -/
def maxBankCountAux (mask : PredMask) (addrs : LaneId → Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => Nat.max (maxBankCountAux mask addrs b) (bankCount mask addrs b)

/-- Worst-case bank load across all 32 shared SRAM banks (serialization depth). -/
def maxBankCount (mask : PredMask) (addrs : LaneId → Nat) : Nat :=
  maxBankCountAux mask addrs SramBanks

/-- Exact SRAM cycle count for a warp memory transaction: `1` cycle when conflict-free
    (or masked-off), and `maxBankCount` cycles when bank conflicts serialize accesses. -/
def sramCycles (mask : PredMask) (addrs : LaneId → Nat) : Nat :=
  Nat.max 1 (maxBankCount mask addrs)

/-- Bank conflict penalty cycles above the conflict-free 1-cycle baseline. -/
def bankConflictPenalty (mask : PredMask) (addrs : LaneId → Nat) : Nat :=
  sramCycles mask addrs - 1

/-- Strict conflict-free predicate: every SRAM bank is accessed by at most one active lane. -/
def isConflictFree (mask : PredMask) (addrs : LaneId → Nat) : Prop :=
  ∀ bank : Nat, bank < SramBanks → bankCount mask addrs bank ≤ 1

/-- Bounded bank-conflict predicate: every SRAM bank is accessed by at most `bound` active lanes. -/
def hasBoundedBankConflicts (bound : Nat) (mask : PredMask) (addrs : LaneId → Nat) : Prop :=
  ∀ bank : Nat, bank < SramBanks → bankCount mask addrs bank ≤ bound

private theorem bankCountAux_le (mask : PredMask) (addrs : LaneId → Nat) (bank : Nat) :
    ∀ k : Nat, bankCountAux mask addrs bank k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold bankCountAux
    have ih := bankCountAux_le mask addrs bank k
    split
    · split <;> omega
    · omega

/-- Every SRAM bank is accessed by at most `WarpSize` (32) active lanes. -/
theorem bankCount_le_warpSize (mask : PredMask) (addrs : LaneId → Nat) (bank : Nat) :
    bankCount mask addrs bank ≤ WarpSize :=
  bankCountAux_le mask addrs bank WarpSize

private theorem maxBankCountAux_le (mask : PredMask) (addrs : LaneId → Nat) (bound : Nat)
    (h : ∀ b, b < SramBanks → bankCount mask addrs b ≤ bound) :
    ∀ k : Nat, k ≤ SramBanks → maxBankCountAux mask addrs k ≤ bound
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    unfold maxBankCountAux
    exact Nat.max_le.mpr ⟨maxBankCountAux_le mask addrs bound h k (by omega), h k (by omega)⟩

/-- Bank conflict serialization depth is strictly bounded by `WarpSize = 32`. -/
theorem maxBankCount_le_warpSize (mask : PredMask) (addrs : LaneId → Nat) :
    maxBankCount mask addrs ≤ WarpSize :=
  maxBankCountAux_le mask addrs WarpSize (fun b _ => bankCount_le_warpSize mask addrs b)
    SramBanks (Nat.le_refl _)

/-- Every warp SRAM access requires between `1` and `WarpSize` (32) cycles. -/
theorem sramCycles_bounds (mask : PredMask) (addrs : LaneId → Nat) :
    1 ≤ sramCycles mask addrs ∧ sramCycles mask addrs ≤ WarpSize := by
  have hle := maxBankCount_le_warpSize mask addrs
  unfold sramCycles
  exact ⟨Nat.le_max_left 1 _, Nat.max_le.mpr ⟨by decide, hle⟩⟩

/-- If an access satisfies `hasBoundedBankConflicts bound` with `1 ≤ bound`, then
    `sramCycles ≤ bound`. -/
theorem sramCycles_le_of_bounded {bound : Nat} (hb : 1 ≤ bound)
    {mask : PredMask} {addrs : LaneId → Nat}
    (hconf : hasBoundedBankConflicts bound mask addrs) :
    sramCycles mask addrs ≤ bound := by
  have hmax := maxBankCountAux_le mask addrs bound hconf SramBanks (Nat.le_refl _)
  unfold sramCycles maxBankCount
  exact Nat.max_le.mpr ⟨hb, hmax⟩

/-- Conflict-free accesses take strictly `1` SRAM cycle with `0` conflict penalty. -/
theorem sramCycles_eq_one_of_conflictFree {mask : PredMask} {addrs : LaneId → Nat}
    (hcf : isConflictFree mask addrs) :
    sramCycles mask addrs = 1 ∧ bankConflictPenalty mask addrs = 0 := by
  have hle := sramCycles_le_of_bounded (Nat.le_refl 1) hcf
  have hge := (sramCycles_bounds mask addrs).1
  unfold bankConflictPenalty
  omega

private theorem bankCountAux_eq_zero (mask : PredMask) (addrs : LaneId → Nat) (bank : Nat) :
    ∀ k : Nat, (∀ i (hi : i < WarpSize), i < k → sramBank (addrs ⟨i, hi⟩) ≠ bank) →
      bankCountAux mask addrs bank k = 0
  | 0, _ => rfl
  | k + 1, hall => by
    unfold bankCountAux
    have hprev := bankCountAux_eq_zero mask addrs bank k (fun i hi hik => hall i hi (by omega))
    rw [hprev]
    split
    · next hk =>
      have hne : sramBank (addrs ⟨k, hk⟩) ≠ bank := hall k hk (Nat.lt_succ_self k)
      have hbeq : (sramBank (addrs ⟨k, hk⟩) == bank) = false := by
        cases h : (sramBank (addrs ⟨k, hk⟩) == bank)
        · rfl
        · exact absurd (eq_of_beq h) hne
      simp [hbeq]
    · rfl

private theorem bankCountAux_le_one_of_injective (mask : PredMask) (addrs : LaneId → Nat)
    (bank : Nat)
    (hinj : ∀ i j (hi : i < WarpSize) (hj : j < WarpSize),
      sramBank (addrs ⟨i, hi⟩) = bank → sramBank (addrs ⟨j, hj⟩) = bank → i = j) :
    ∀ k : Nat, bankCountAux mask addrs bank k ≤ 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
    unfold bankCountAux
    split
    · next hk =>
      by_cases hb : sramBank (addrs ⟨k, hk⟩) = bank
      · have hzero : bankCountAux mask addrs bank k = 0 := by
          apply bankCountAux_eq_zero
          intro i hi hik heq
          have hEq := hinj i k hi hk heq hb
          omega
        rw [hzero]
        split <;> omega
      · have hbeq : (sramBank (addrs ⟨k, hk⟩) == bank) = false := by
          cases h : (sramBank (addrs ⟨k, hk⟩) == bank)
          · rfl
          · exact absurd (eq_of_beq h) hb
        simp only [hbeq, Bool.and_false]
        exact bankCountAux_le_one_of_injective mask addrs bank hinj k
    · rw [Nat.add_zero]
      exact bankCountAux_le_one_of_injective mask addrs bank hinj k

/-- Any bank-injective lane address map is strictly conflict-free under any active mask. -/
theorem isConflictFree_of_bank_injective (mask : PredMask) (addrs : LaneId → Nat)
    (hinj : ∀ l1 l2 : LaneId, sramBank (addrs l1) = sramBank (addrs l2) → l1 = l2) :
    isConflictFree mask addrs := by
  intro bank _
  apply bankCountAux_le_one_of_injective
  intro i j hi hj h1 h2
  have heq := hinj ⟨i, hi⟩ ⟨j, hj⟩ (h1.trans h2.symm)
  exact congrArg Fin.val heq

/-- Unit-stride shared SRAM access `addrs l = base + l.val` is strictly conflict-free
    (`1` SRAM cycle, `0` bank conflict penalty) for every base address and active mask. -/
theorem unitStride_isConflictFree (mask : PredMask) (base : Nat) :
    isConflictFree mask (fun l => base + l.val) := by
  apply isConflictFree_of_bank_injective
  intro l1 l2 hbank
  unfold sramBank SramBanks at hbank
  have h1 : l1.val < 32 := l1.isLt
  have h2 : l2.val < 32 := l2.isLt
  apply Fin.ext
  omega

/-- Unit-stride shared SRAM access executes in strictly `1` cycle with `0` conflict penalty. -/
theorem unitStride_sramCycles (mask : PredMask) (base : Nat) :
    sramCycles mask (fun l => base + l.val) = 1 ∧
    bankConflictPenalty mask (fun l => base + l.val) = 0 :=
  sramCycles_eq_one_of_conflictFree (unitStride_isConflictFree mask base)

/-- Write active lane values to shared SRAM deterministically in ascending lane order (`0 .. 31`). -/
def writeSramLanesAux (sram : SharedSram) (mask : PredMask)
    (addrs : LaneId → Nat) (vals : LaneId → Word) : Nat → SharedSram
  | 0 => sram
  | k + 1 =>
    let prev := writeSramLanesAux sram mask addrs vals k
    if h : k < WarpSize then
      let l : LaneId := ⟨k, h⟩
      if laneActive mask l then
        fun a => if a = addrs l then vals l else prev a
      else prev
    else prev

def writeSramLanes (sram : SharedSram) (mask : PredMask)
    (addrs : LaneId → Nat) (vals : LaneId → Word) : SharedSram :=
  writeSramLanesAux sram mask addrs vals WarpSize

/-! ## Four-Axis Monotone SIMT Resource Cost Vector -/

/-- Four-axis SIMT warp resource vector counting warp ALU/shuffle cycles, SRAM cycles
    (including bank conflicts), barrier synchronization cycles, and divergence cycles. -/
structure SimtCostVec where
  alu        : Nat := 0
  sram       : Nat := 0
  sync       : Nat := 0
  divergence : Nat := 0
  deriving DecidableEq, BEq, Repr

def SimtCostVec.zero : SimtCostVec := {}

def SimtCostVec.add (a b : SimtCostVec) : SimtCostVec :=
  { alu        := a.alu + b.alu
    sram       := a.sram + b.sram
    sync       := a.sync + b.sync
    divergence := a.divergence + b.divergence }

def SimtCostVec.total (c : SimtCostVec) : Nat :=
  c.alu + c.sram + c.sync + c.divergence

def SimtCostVec.le (a b : SimtCostVec) : Prop :=
  a.alu ≤ b.alu ∧ a.sram ≤ b.sram ∧ a.sync ≤ b.sync ∧ a.divergence ≤ b.divergence

instance : HAdd SimtCostVec SimtCostVec SimtCostVec := ⟨SimtCostVec.add⟩
instance : LE SimtCostVec := ⟨SimtCostVec.le⟩

@[simp] theorem SimtCostVec.add_alu (a b : SimtCostVec) : (a + b).alu = a.alu + b.alu := rfl
@[simp] theorem SimtCostVec.add_sram (a b : SimtCostVec) : (a + b).sram = a.sram + b.sram := rfl
@[simp] theorem SimtCostVec.add_sync (a b : SimtCostVec) : (a + b).sync = a.sync + b.sync := rfl
@[simp] theorem SimtCostVec.add_divergence (a b : SimtCostVec) :
    (a + b).divergence = a.divergence + b.divergence := rfl

theorem SimtCostVec.le_refl (a : SimtCostVec) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem SimtCostVec.le_trans {a b c : SimtCostVec} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2 hbc.2.2.2⟩

theorem SimtCostVec.le_add_right (a b : SimtCostVec) : a.le (a + b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

@[simp]
theorem SimtCostVec.add_zero (a : SimtCostVec) : a + SimtCostVec.zero = a := by
  cases a
  change SimtCostVec.mk (_ + 0) (_ + 0) (_ + 0) (_ + 0) = _
  simp

@[simp]
theorem SimtCostVec.zero_add (a : SimtCostVec) : SimtCostVec.zero + a = a := by
  cases a
  change SimtCostVec.mk (0 + _) (0 + _) (0 + _) (0 + _) = _
  simp

theorem SimtCostVec.total_add (a b : SimtCostVec) : (a + b).total = a.total + b.total := by
  simp only [SimtCostVec.total, SimtCostVec.add_alu, SimtCostVec.add_sram,
    SimtCostVec.add_sync, SimtCostVec.add_divergence]
  omega

/-- Divergence penalty charged when a warp executes under a partially disabled active mask. -/
def divergencePenalty (mask : PredMask) : Nat :=
  if mask == allLanesMask then 0 else 1

@[simp]
theorem divergencePenalty_allLanes : divergencePenalty allLanesMask = 0 := rfl

/-! ## Warp Lane Shuffle (`shflXor`) -/

/-- Butterfly XOR partner lane: lane `l` exchanges data with lane `l ⊕ laneMask`. -/
def xorLane (l : LaneId) (laneMask : BitVec 5) : LaneId :=
  let idx := BitVec.ofNat 5 l.val ^^^ laneMask
  ⟨idx.toNat, idx.isLt⟩

/-- `xorLane` is an exact involution on the 32 warp lanes. -/
theorem xorLane_involutive (l : LaneId) (laneMask : BitVec 5) :
    xorLane (xorLane l laneMask) laneMask = l := by
  apply Fin.ext
  simp only [xorLane, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.xor_assoc,
    BitVec.xor_self, BitVec.xor_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt l.isLt

/-- Pure lockstep XOR lane shuffle: lane `l` reads register `src` from partner lane
    `xorLane l laneMask` (yielding `0#64` if the partner lane is masked off). -/
def shflXor (lanes : LaneId → RegFile) (mask : PredMask) (src : Reg)
    (laneMask : BitVec 5) (l : LaneId) : Word :=
  let partner := xorLane l laneMask
  if laneActive mask partner then (lanes partner).get src else 0#64

@[simp]
theorem shflXor_allLanes (lanes : LaneId → RegFile) (src : Reg)
    (laneMask : BitVec 5) (l : LaneId) :
    shflXor lanes allLanesMask src laneMask l = (lanes (xorLane l laneMask)).get src := by
  simp [shflXor, laneActive_allLanesMask]

/-! ## Exact SIMT Instruction Set & Bit-Exact 32-Bit Encoding/Decoding -/

/-- Complete SRAM-resident SIMT warp instruction set. -/
inductive SimtInstr where
  -- Per-lane 64-bit integer ALU
  | SADD        (rd rs1 rs2 : Reg)
  | SSUB        (rd rs1 rs2 : Reg)
  | SMUL        (rd rs1 rs2 : Reg)
  | SAND        (rd rs1 rs2 : Reg)
  | SOR         (rd rs1 rs2 : Reg)
  | SXOR        (rd rs1 rs2 : Reg)
  | SADDI       (rd rs1 : Reg) (imm : BitVec 12)
  | SLANEID     (rd : Reg)
  -- Shared SRAM load/store with bank-conflict accounting
  | SLD_SRAM    (rd rsBase : Reg) (imm : BitVec 12)
  | SST_SRAM    (rsBase rsVal : Reg) (imm : BitVec 12)
  -- Warp collective shuffle & barrier synchronization
  | SHFL_XOR    (rd rs1 : Reg) (laneMask : BitVec 5)
  | BAR_SYNC    (barId : BitVec 5)
  -- Predication / divergence mask stack
  | SET_MASK_LT (rs1 rs2 : Reg)
  | POP_MASK
  -- Warp completion
  | SHALT
  deriving DecidableEq, BEq, Repr

/-- Pack 5 uniform non-overlapping bitfields `[op:5][f1:5][f2:5][f3:5][imm:12]` into a 32-bit word. -/
def packSimt (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) : InstWord :=
  BitVec.ofNat 32
    (op.toNat +
     f1.toNat * 32 +
     f2.toNat * 1024 +
     f3.toNat * 32768 +
     imm.toNat * 1048576)

/-- Encode a `SimtInstr` into its canonical 32-bit machine instruction word. -/
def encodeSimt : SimtInstr → InstWord
  | .SADD rd rs1 rs2        => packSimt 0#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .SSUB rd rs1 rs2        => packSimt 1#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .SMUL rd rs1 rs2        => packSimt 2#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .SAND rd rs1 rs2        => packSimt 3#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .SOR  rd rs1 rs2        => packSimt 4#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .SXOR rd rs1 rs2        => packSimt 5#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .SADDI rd rs1 imm       => packSimt 6#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) 0#5 imm
  | .SLANEID rd             => packSimt 7#5  (Reg.toBitVec5 rd) 0#5 0#5 0#12
  | .SLD_SRAM rd rsBase imm => packSimt 8#5  (Reg.toBitVec5 rd) (Reg.toBitVec5 rsBase) 0#5 imm
  | .SST_SRAM rsBase rsVal imm => packSimt 9#5 0#5 (Reg.toBitVec5 rsBase) (Reg.toBitVec5 rsVal) imm
  | .SHFL_XOR rd rs1 lmask  => packSimt 10#5 (Reg.toBitVec5 rd) (Reg.toBitVec5 rs1) lmask 0#12
  | .BAR_SYNC barId         => packSimt 11#5 0#5 0#5 barId 0#12
  | .SET_MASK_LT rs1 rs2    => packSimt 12#5 0#5 (Reg.toBitVec5 rs1) (Reg.toBitVec5 rs2) 0#12
  | .POP_MASK               => packSimt 13#5 0#5 0#5 0#5 0#12
  | .SHALT                  => packSimt 14#5 0#5 0#5 0#5 0#12

/-- Decode a raw 32-bit machine word into a `SimtInstr`, or `none` if reserved/illegal. -/
def decodeSimt (w : InstWord) : Option SimtInstr :=
  let op  := (w.extractLsb' 0 5).toNat
  let f1  := w.extractLsb' 5 5
  let f2  := w.extractLsb' 10 5
  let f3  := w.extractLsb' 15 5
  let imm := w.extractLsb' 20 12
  match op with
  | 0  => if imm == 0#12 then some (.SADD (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 1  => if imm == 0#12 then some (.SSUB (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 2  => if imm == 0#12 then some (.SMUL (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 3  => if imm == 0#12 then some (.SAND (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 4  => if imm == 0#12 then some (.SOR  (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 5  => if imm == 0#12 then some (.SXOR (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 6  => if f3 == 0#5 then some (.SADDI (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) imm) else none
  | 7  => if f2 == 0#5 && f3 == 0#5 && imm == 0#12 then some (.SLANEID (Reg.ofBitVec5 f1)) else none
  | 8  => if f3 == 0#5 then some (.SLD_SRAM (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) imm) else none
  | 9  => if f1 == 0#5 then some (.SST_SRAM (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3) imm) else none
  | 10 => if imm == 0#12 then some (.SHFL_XOR (Reg.ofBitVec5 f1) (Reg.ofBitVec5 f2) f3) else none
  | 11 => if f1 == 0#5 && f2 == 0#5 && imm == 0#12 then some (.BAR_SYNC f3) else none
  | 12 => if f1 == 0#5 && imm == 0#12 then some (.SET_MASK_LT (Reg.ofBitVec5 f2) (Reg.ofBitVec5 f3)) else none
  | 13 => if f1 == 0#5 && f2 == 0#5 && f3 == 0#5 && imm == 0#12 then some .POP_MASK else none
  | 14 => if f1 == 0#5 && f2 == 0#5 && f3 == 0#5 && imm == 0#12 then some .SHALT else none
  | _  => none

private theorem simt_extract_pack (x lo mid hi s m : Nat)
    (hx : x < 2 ^ 32)
    (heq : x = lo + (mid + hi * 2 ^ m) * 2 ^ s)
    (hlo : lo < 2 ^ s) (hmid : mid < 2 ^ m) :
    ((BitVec.ofNat 32 x).extractLsb' s m).toNat = mid := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hx, heq,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]

private theorem extract_packSimt (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) :
    let w := packSimt op f1 f2 f3 imm
    w.extractLsb' 0 5 = op ∧
    w.extractLsb' 5 5 = f1 ∧
    w.extractLsb' 10 5 = f2 ∧
    w.extractLsb' 15 5 = f3 ∧
    w.extractLsb' 20 12 = imm := by
  have ho := op.isLt
  have h1 := f1.isLt
  have h2 := f2.isLt
  have h3 := f3.isLt
  have hi := imm.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact simt_extract_pack _ 0 op.toNat
      (f1.toNat + f2.toNat * 32 + f3.toNat * 1024 + imm.toNat * 32768)
      0 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact simt_extract_pack _ op.toNat f1.toNat
      (f2.toNat + f3.toNat * 32 + imm.toNat * 1024)
      5 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact simt_extract_pack _ (op.toNat + f1.toNat * 32) f2.toNat
      (f3.toNat + imm.toNat * 32)
      10 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact simt_extract_pack _ (op.toNat + f1.toNat * 32 + f2.toNat * 1024) f3.toNat
      imm.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact simt_extract_pack _
      (op.toNat + f1.toNat * 32 + f2.toNat * 1024 + f3.toNat * 32768)
      imm.toNat 0
      20 12 (by omega) (by omega) (by omega) (by omega)

private theorem packSimt_extract0 (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) :
    (packSimt op f1 f2 f3 imm).extractLsb' 0 5 = op :=
  (extract_packSimt op f1 f2 f3 imm).1

private theorem packSimt_extract1 (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) :
    (packSimt op f1 f2 f3 imm).extractLsb' 5 5 = f1 :=
  (extract_packSimt op f1 f2 f3 imm).2.1

private theorem packSimt_extract2 (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) :
    (packSimt op f1 f2 f3 imm).extractLsb' 10 5 = f2 :=
  (extract_packSimt op f1 f2 f3 imm).2.2.1

private theorem packSimt_extract3 (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) :
    (packSimt op f1 f2 f3 imm).extractLsb' 15 5 = f3 :=
  (extract_packSimt op f1 f2 f3 imm).2.2.2.1

private theorem packSimt_extract4 (op f1 f2 f3 : BitVec 5) (imm : BitVec 12) :
    (packSimt op f1 f2 f3 imm).extractLsb' 20 12 = imm :=
  (extract_packSimt op f1 f2 f3 imm).2.2.2.2

/-- Exact encode/decode round-trip theorem for every `SimtInstr` (zero side conditions). -/
theorem decodeSimt_encodeSimt (i : SimtInstr) : decodeSimt (encodeSimt i) = some i := by
  cases i <;>
    simp [encodeSimt, decodeSimt, packSimt_extract0, packSimt_extract1,
      packSimt_extract2, packSimt_extract3, packSimt_extract4, Reg.ofBitVec5_toBitVec5]

private theorem simt_split_step (n a b : Nat) :
    n / a % b + (n / (a * b)) * b = n / a := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod (n / a) b

private theorem simt_div_mod_lt (n a b : Nat) (h : n < a * b) :
    n / a % b = n / a :=
  Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h)

private theorem packSimt_reassemble (w : InstWord) :
    packSimt (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 5)
      (w.extractLsb' 15 5) (w.extractLsb' 20 12) = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [packSimt, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw : w.toNat < 2 ^ 32 := w.isLt
  let n := w.toNat
  have s4 : n / 2 ^ 20 % 2 ^ 12 = n / 2 ^ 20 := simt_div_mod_lt n (2 ^ 20) (2 ^ 12) (by omega)
  have s3 : n / 2 ^ 15 % 2 ^ 5 + n / (2 ^ 15 * 2 ^ 5) * 2 ^ 5 = n / 2 ^ 15 :=
    simt_split_step n (2 ^ 15) (2 ^ 5)
  have s2 : n / 2 ^ 10 % 2 ^ 5 + n / (2 ^ 10 * 2 ^ 5) * 2 ^ 5 = n / 2 ^ 10 :=
    simt_split_step n (2 ^ 10) (2 ^ 5)
  have s1 : n / 2 ^ 5 % 2 ^ 5 + n / (2 ^ 5 * 2 ^ 5) * 2 ^ 5 = n / 2 ^ 5 :=
    simt_split_step n (2 ^ 5) (2 ^ 5)
  have s0 : n / 1 % 2 ^ 5 + n / 2 ^ 5 * 2 ^ 5 = n := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n (2 ^ 5)
  have hsum :
      n / 1 % 2 ^ 5 +
      n / 2 ^ 5 % 2 ^ 5 * 32 +
      n / 2 ^ 10 % 2 ^ 5 * 1024 +
      n / 2 ^ 15 % 2 ^ 5 * 32768 +
      n / 2 ^ 20 % 2 ^ 12 * 1048576 = n := by
    rw [s4]
    calc
      n / 1 % 2 ^ 5 + n / 2 ^ 5 % 2 ^ 5 * 32 + n / 2 ^ 10 % 2 ^ 5 * 1024 +
          n / 2 ^ 15 % 2 ^ 5 * 32768 + n / 2 ^ 20 * 1048576
        = n / 1 % 2 ^ 5 + n / 2 ^ 5 % 2 ^ 5 * 32 + n / 2 ^ 10 % 2 ^ 5 * 1024 +
          (n / 2 ^ 15 % 2 ^ 5 + n / (2 ^ 15 * 2 ^ 5) * 2 ^ 5) * 32768 := by omega
      _ = n / 1 % 2 ^ 5 + n / 2 ^ 5 % 2 ^ 5 * 32 +
          (n / 2 ^ 10 % 2 ^ 5 + n / (2 ^ 10 * 2 ^ 5) * 2 ^ 5) * 1024 := by
          rw [s3]; omega
      _ = n / 1 % 2 ^ 5 +
          (n / 2 ^ 5 % 2 ^ 5 + n / (2 ^ 5 * 2 ^ 5) * 2 ^ 5) * 32 := by
          rw [s2]; omega
      _ = n := by
          rw [s1]; exact s0
  change (n / 1 % 2 ^ 5 + n / 2 ^ 5 % 2 ^ 5 * 32 + n / 2 ^ 10 % 2 ^ 5 * 1024 +
      n / 2 ^ 15 % 2 ^ 5 * 32768 + n / 2 ^ 20 % 2 ^ 12 * 1048576) % 2 ^ 32 = n
  rw [hsum, Nat.mod_eq_of_lt hw]

/-- Canonical decode/encode round-trip theorem: every legal 32-bit word re-encodes bit-identically. -/
theorem encodeSimt_decodeSimt (w : InstWord) (i : SimtInstr) (h : decodeSimt w = some i) :
    encodeSimt i = w := by
  have hre := packSimt_reassemble w
  unfold decodeSimt at h
  dsimp only at h
  have hop_lt : (w.extractLsb' 0 5).toNat < 32 := (w.extractLsb' 0 5).isLt
  generalize hop : w.extractLsb' 0 5 = op at h hre hop_lt
  generalize hf1 : w.extractLsb' 5 5 = f1 at h hre
  generalize hf2 : w.extractLsb' 10 5 = f2 at h hre
  generalize hf3 : w.extractLsb' 15 5 = f3 at h hre
  generalize himm : w.extractLsb' 20 12 = imm at h hre
  have hop_eq : ∀ k : Nat, op.toNat = k → op = BitVec.ofNat 5 k := by
    intro k hk; apply BitVec.eq_of_toNat_eq; rw [hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases hnat : op.toNat with
  | zero =>
    simp only [hnat] at h
    split at h
    · next himm0 =>
      cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
      rw [← hre, hop_eq 0 hnat, eq_of_beq himm0]
    · cases h
  | succ n =>
    match n with
    | 0 =>
      simp only [hnat] at h
      split at h
      · next himm0 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 1 hnat, eq_of_beq himm0]
      · cases h
    | 1 =>
      simp only [hnat] at h
      split at h
      · next himm0 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 2 hnat, eq_of_beq himm0]
      · cases h
    | 2 =>
      simp only [hnat] at h
      split at h
      · next himm0 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 3 hnat, eq_of_beq himm0]
      · cases h
    | 3 =>
      simp only [hnat] at h
      split at h
      · next himm0 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 4 hnat, eq_of_beq himm0]
      · cases h
    | 4 =>
      simp only [hnat] at h
      split at h
      · next himm0 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 5 hnat, eq_of_beq himm0]
      · cases h
    | 5 =>
      simp only [hnat] at h
      split at h
      · next hf30 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 6 hnat, eq_of_beq hf30]
      · cases h
    | 6 =>
      simp only [hnat] at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 7 hnat, hcond.1.1, hcond.1.2, hcond.2]
      · cases h
    | 7 =>
      simp only [hnat] at h
      split at h
      · next hf30 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 8 hnat, eq_of_beq hf30]
      · cases h
    | 8 =>
      simp only [hnat] at h
      split at h
      · next hf10 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 9 hnat, eq_of_beq hf10]
      · cases h
    | 9 =>
      simp only [hnat] at h
      split at h
      · next himm0 =>
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 10 hnat, eq_of_beq himm0]
      · cases h
    | 10 =>
      simp only [hnat] at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases h; simp only [encodeSimt]
        rw [← hre, hop_eq 11 hnat, hcond.1.1, hcond.1.2, hcond.2]
      · cases h
    | 11 =>
      simp only [hnat] at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases h; simp only [encodeSimt, Reg.toBitVec5_ofBitVec5]
        rw [← hre, hop_eq 12 hnat, hcond.1, hcond.2]
      · cases h
    | 12 =>
      simp only [hnat] at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases h; simp only [encodeSimt]
        rw [← hre, hop_eq 13 hnat, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2]
      · cases h
    | 13 =>
      simp only [hnat] at h
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        cases h; simp only [encodeSimt]
        rw [← hre, hop_eq 14 hnat, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2]
      · cases h
    | _ + 14 =>
      simp only [hnat] at h; cases h

/-! ## Deterministic Lockstep Warp State & Execution Semantics -/

/-- Complete architectural state of a 32-lane SRAM-resident SIMT warp. -/
structure WarpState where
  lanes        : LaneId → RegFile
  activeMask   : PredMask
  maskStack    : List PredMask
  sram         : SharedSram
  code         : Word → Option InstWord
  pc           : Word
  barrierEpoch : Nat
  halted       : Bool
  cost         : SimtCostVec

/-- Update register `rd` across all active lanes simultaneously. -/
def WarpState.writeActiveReg (s : WarpState) (rd : Reg) (f : LaneId → Word) : WarpState :=
  { s with
    lanes := fun l =>
      if laneActive s.activeMask l then (s.lanes l).set rd (f l) else s.lanes l }

/-- Barrier synchronization primitive: forbids barriers inside divergent mask frames,
    advances `barrierEpoch` by 1, advances `pc` by 4, and charges 1 sync cycle. -/
def barSync (s : WarpState) (_barId : BitVec 5) : Option (WarpState × SimtCostVec) :=
  if s.maskStack.isEmpty then
    some ({ s with pc := s.pc + 4#64, barrierEpoch := s.barrierEpoch + 1 }, { sync := 1 })
  else
    none

/-- Execute one decoded `SimtInstr` in lockstep across the 32 warp lanes, returning the
    post-state and its exact `SimtCostVec` increment (or `none` on SRAM bounds / barrier fault). -/
def execSimtInstr (s : WarpState) (i : SimtInstr) : Option (WarpState × SimtCostVec) :=
  let pc4 := s.pc + 4#64
  let divC := divergencePenalty s.activeMask
  match i with
  | .SADD rd rs1 rs2 =>
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 + (s.lanes l).get rs2)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SSUB rd rs1 rs2 =>
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 - (s.lanes l).get rs2)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SMUL rd rs1 rs2 =>
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 * (s.lanes l).get rs2)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SAND rd rs1 rs2 =>
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 &&& (s.lanes l).get rs2)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SOR rd rs1 rs2 =>
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 ||| (s.lanes l).get rs2)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SXOR rd rs1 rs2 =>
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 ^^^ (s.lanes l).get rs2)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SADDI rd rs1 imm =>
    let imm64 := BitVec.signExtend 64 imm
    let s' := s.writeActiveReg rd (fun l => (s.lanes l).get rs1 + imm64)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SLANEID rd =>
    let s' := s.writeActiveReg rd (fun l => BitVec.ofNat 64 l.val)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .SLD_SRAM rd rsBase imm =>
    let imm64 := BitVec.signExtend 64 imm
    let addrs : LaneId → Nat := fun l => ((s.lanes l).get rsBase + imm64).toNat
    if allActiveValidSram s.activeMask addrs then
      let s' := s.writeActiveReg rd (fun l => s.sram (addrs l))
      some ({ s' with pc := pc4 }, { sram := sramCycles s.activeMask addrs, divergence := divC })
    else
      none
  | .SST_SRAM rsBase rsVal imm =>
    let imm64 := BitVec.signExtend 64 imm
    let addrs : LaneId → Nat := fun l => ((s.lanes l).get rsBase + imm64).toNat
    if allActiveValidSram s.activeMask addrs then
      let sram' := writeSramLanes s.sram s.activeMask addrs (fun l => (s.lanes l).get rsVal)
      some ({ s with sram := sram', pc := pc4 },
            { sram := sramCycles s.activeMask addrs, divergence := divC })
    else
      none
  | .SHFL_XOR rd rs1 laneMask =>
    let s' := s.writeActiveReg rd (shflXor s.lanes s.activeMask rs1 laneMask)
    some ({ s' with pc := pc4 }, { alu := 1, divergence := divC })
  | .BAR_SYNC barId =>
    barSync s barId
  | .SET_MASK_LT rs1 rs2 =>
    let newMask := buildMask (fun l =>
      laneActive s.activeMask l && BitVec.ult ((s.lanes l).get rs1) ((s.lanes l).get rs2))
    let extraDiv := if newMask == s.activeMask then 0 else 1
    some ({ s with activeMask := newMask, maskStack := s.activeMask :: s.maskStack, pc := pc4 },
          { alu := 1, divergence := extraDiv })
  | .POP_MASK =>
    match s.maskStack with
    | [] => none
    | prev :: rest =>
      some ({ s with activeMask := prev, maskStack := rest, pc := pc4 }, { divergence := 1 })
  | .SHALT =>
    some ({ s with halted := true, pc := pc4 }, { sync := 1 })

/-- Single deterministic lockstep warp step: fetch 32-bit word at `s.pc`, decode,
    execute across active lanes, and accumulate `SimtCostVec`. -/
def stepWarp (s : WarpState) : Option WarpState :=
  if s.halted then none
  else
    match s.code s.pc with
    | none => none
    | some word =>
      match decodeSimt word with
      | none => none
      | some instr =>
        match execSimtInstr s instr with
        | none => none
        | some (s', dc) => some { s' with cost := s'.cost + dc }

/-- Execute exactly `n` lockstep warp steps. -/
def stepWarpN : Nat → WarpState → Option WarpState
  | 0, s => some s
  | n + 1, s =>
    match stepWarp s with
    | none => none
    | some s' => stepWarpN n s'

/-! ## Step Algebra & Monotonicity Lemmas -/

@[simp]
theorem stepWarpN_zero (s : WarpState) : stepWarpN 0 s = some s := rfl

theorem stepWarpN_one (s : WarpState) : stepWarpN 1 s = stepWarp s := by
  unfold stepWarpN
  cases stepWarp s <;> rfl

theorem stepWarpN_add (m n : Nat) (s : WarpState) :
    stepWarpN (m + n) s = (stepWarpN m s).bind (stepWarpN n) := by
  induction m generalizing s with
  | zero => simp [stepWarpN]
  | succ m ih =>
    rw [Nat.succ_add]
    unfold stepWarpN
    cases h : stepWarp s with
    | none => rfl
    | some s1 => exact ih s1

theorem stepWarpN_trans {m n : Nat} {s s1 s2 : WarpState}
    (h1 : stepWarpN m s = some s1) (h2 : stepWarpN n s1 = some s2) :
    stepWarpN (m + n) s = some s2 := by
  rw [stepWarpN_add, h1]
  exact h2

theorem execSimtInstr_cost {s s' : WarpState} {i : SimtInstr} {dc : SimtCostVec}
    (h : execSimtInstr s i = some (s', dc)) :
    s'.cost = s.cost := by
  cases i <;> simp only [execSimtInstr, barSync, WarpState.writeActiveReg] at h
  all_goals
    first
    | (cases h; rfl)
    | (split at h
       · first | (cases h; rfl) | cases h
       · first | (cases h; rfl) | cases h)

theorem execSimtInstr_code {s s' : WarpState} {i : SimtInstr} {dc : SimtCostVec}
    (h : execSimtInstr s i = some (s', dc)) :
    s'.code = s.code := by
  cases i <;> simp only [execSimtInstr, barSync, WarpState.writeActiveReg] at h
  all_goals
    first
    | (cases h; rfl)
    | (split at h
       · first | (cases h; rfl) | cases h
       · first | (cases h; rfl) | cases h)

theorem stepWarp_cost_le {s s' : WarpState} (h : stepWarp s = some s') :
    s.cost.le s'.cost := by
  unfold stepWarp at h
  split at h
  · cases h
  · cases hc : s.code s.pc with
    | none => simp [hc] at h
    | some w =>
      simp only [hc] at h
      cases hd : decodeSimt w with
      | none => simp [hd] at h
      | some i =>
        simp only [hd] at h
        cases he : execSimtInstr s i with
        | none => simp [he] at h
        | some res =>
          rcases res with ⟨s1, dc⟩
          simp only [he, Option.some.injEq] at h
          subst h
          rw [execSimtInstr_cost he]
          exact SimtCostVec.le_add_right s.cost dc

/-- `SimtCostVec` is component-wise monotone along every multi-step warp execution. -/
theorem stepWarpN_cost_le {n : Nat} {s s' : WarpState} (h : stepWarpN n s = some s') :
    s.cost.le s'.cost := by
  induction n generalizing s with
  | zero =>
    simp only [stepWarpN_zero, Option.some.injEq] at h
    subst h
    exact SimtCostVec.le_refl _
  | succ n ih =>
    unfold stepWarpN at h
    cases hs : stepWarp s with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      exact SimtCostVec.le_trans (stepWarp_cost_le hs) (ih h)

theorem stepWarp_encode (s : WarpState) (i : SimtInstr)
    (hnh : s.halted = false)
    (hfetch : s.code s.pc = some (encodeSimt i)) :
    stepWarp s = (execSimtInstr s i).map (fun p => { p.1 with cost := p.1.cost + p.2 }) := by
  unfold stepWarp
  rw [hnh]
  simp only [Bool.false_eq_true, ↓reduceIte, hfetch, decodeSimt_encodeSimt]
  cases execSimtInstr s i <;> rfl

/-! ## SIMT Warp Tree-Reduction Equivalence Theorem (Exact Sum Modulo 2^64) -/

/-- Reference sequential sum of `len` lanes starting at `base` modulo `2^64`. -/
def laneSumSlice (vals : LaneId → Word) : Nat → Nat → Word
  | 0, _ => 0#64
  | n + 1, base =>
    (if h : base < WarpSize then vals ⟨base, h⟩ else 0#64) + laneSumSlice vals n (base + 1)

/-- Exact reference sum of all 32 warp lane values modulo `2^64`. -/
def warpLaneSum (vals : LaneId → Word) : Word :=
  laneSumSlice vals WarpSize 0

/-- Binary tree sum over a `2^k`-lane power-of-two subcube starting at `base`. -/
def treeSum (vals : LaneId → Word) : Nat → Nat → Word
  | 0, base => if h : base < WarpSize then vals ⟨base, h⟩ else 0#64
  | k + 1, base => treeSum vals k base + treeSum vals k (base + 2 ^ k)

private theorem laneSumSlice_add (vals : LaneId → Word) (a b base : Nat) :
    laneSumSlice vals (a + b) base =
      laneSumSlice vals a base + laneSumSlice vals b (base + a) := by
  induction a generalizing base with
  | zero =>
    simp [laneSumSlice]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [laneSumSlice]
    rw [ih (base + 1), BitVec.add_assoc]
    have hidx : base + 1 + a = base + (a + 1) := by omega
    rw [hidx]

/-- A depth-`k` binary tree sum equals the exact linear `laneSumSlice` over `2^k` lanes. -/
theorem treeSum_eq_laneSumSlice (vals : LaneId → Word) :
    ∀ (k base : Nat), treeSum vals k base = laneSumSlice vals (2 ^ k) base
  | 0, base => by
    simp [treeSum, laneSumSlice]
  | k + 1, base => by
    simp only [treeSum]
    rw [treeSum_eq_laneSumSlice vals k base, treeSum_eq_laneSumSlice vals k (base + 2 ^ k)]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [hpow, laneSumSlice_add]

/-- The depth-5 binary tree sum equals `warpLaneSum` across all 32 warp lanes. -/
theorem treeSum5_eq_warpLaneSum (vals : LaneId → Word) :
    treeSum vals 5 0 = warpLaneSum vals :=
  treeSum_eq_laneSumSlice vals 5 0

/-- One butterfly XOR-reduce stage: `SHFL_XOR x11 x10 delta; SADD x10 x10 x11`. -/
def butterflyStageProg (delta : BitVec 5) : List SimtInstr :=
  [ .SHFL_XOR .x11 .x10 delta
  , .SADD .x10 .x10 .x11 ]

/-- Canonical 11-instruction SIMT warp butterfly tree-reduction kernel (5 XOR-shuffle
    stages with strides `1, 2, 4, 8, 16` followed by `BAR_SYNC 0`). -/
def warpReduceInstrs : List SimtInstr :=
  butterflyStageProg 1#5 ++
  butterflyStageProg 2#5 ++
  butterflyStageProg 4#5 ++
  butterflyStageProg 8#5 ++
  butterflyStageProg 16#5 ++
  [.BAR_SYNC 0#5]

/-- Encoded 32-bit machine words of the warp tree-reduction kernel. -/
def warpReduceWords : List InstWord :=
  warpReduceInstrs.map encodeSimt

/-- Pure mathematical butterfly fold of one XOR-reduction stage at stride `delta`. -/
def butterflyStepVal (f : LaneId → Word) (delta : BitVec 5) : LaneId → Word :=
  fun l => f l + f (xorLane l delta)

private theorem xorLane_pow2_val (k : Nat) (hk : k < 5) (l : LaneId) :
    (xorLane l (BitVec.ofNat 5 (2 ^ k))).val =
      if (l.val / 2 ^ k) % 2 = 0 then l.val + 2 ^ k else l.val - 2 ^ k := by
  rcases l with ⟨n, hlt⟩
  have hlt32 : n < 32 := hlt
  change (BitVec.ofNat 5 n ^^^ BitVec.ofNat 5 (2 ^ k)).toNat =
    if (n / 2 ^ k) % 2 = 0 then n + 2 ^ k else n - 2 ^ k
  match k with
  | 0 =>
    match n with
    | 0  => decide | 1  => decide | 2  => decide | 3  => decide
    | 4  => decide | 5  => decide | 6  => decide | 7  => decide
    | 8  => decide | 9  => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | 16 => decide | 17 => decide | 18 => decide | 19 => decide
    | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide
    | 28 => decide | 29 => decide | 30 => decide | 31 => decide
    | _ + 32 => omega
  | 1 =>
    match n with
    | 0  => decide | 1  => decide | 2  => decide | 3  => decide
    | 4  => decide | 5  => decide | 6  => decide | 7  => decide
    | 8  => decide | 9  => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | 16 => decide | 17 => decide | 18 => decide | 19 => decide
    | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide
    | 28 => decide | 29 => decide | 30 => decide | 31 => decide
    | _ + 32 => omega
  | 2 =>
    match n with
    | 0  => decide | 1  => decide | 2  => decide | 3  => decide
    | 4  => decide | 5  => decide | 6  => decide | 7  => decide
    | 8  => decide | 9  => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | 16 => decide | 17 => decide | 18 => decide | 19 => decide
    | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide
    | 28 => decide | 29 => decide | 30 => decide | 31 => decide
    | _ + 32 => omega
  | 3 =>
    match n with
    | 0  => decide | 1  => decide | 2  => decide | 3  => decide
    | 4  => decide | 5  => decide | 6  => decide | 7  => decide
    | 8  => decide | 9  => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | 16 => decide | 17 => decide | 18 => decide | 19 => decide
    | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide
    | 28 => decide | 29 => decide | 30 => decide | 31 => decide
    | _ + 32 => omega
  | 4 =>
    match n with
    | 0  => decide | 1  => decide | 2  => decide | 3  => decide
    | 4  => decide | 5  => decide | 6  => decide | 7  => decide
    | 8  => decide | 9  => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | 16 => decide | 17 => decide | 18 => decide | 19 => decide
    | 20 => decide | 21 => decide | 22 => decide | 23 => decide
    | 24 => decide | 25 => decide | 26 => decide | 27 => decide
    | 28 => decide | 29 => decide | 30 => decide | 31 => decide
    | _ + 32 => omega
  | _ + 5 => omega

private theorem blockBase_xor_step (k : Nat) (hk : k < 5) (l : LaneId) :
    let d := 2 ^ k
    let p := xorLane l (BitVec.ofNat 5 d)
    ((l.val / d) * d = (l.val / (2 * d)) * (2 * d) ∧
     (p.val / d) * d = (l.val / (2 * d)) * (2 * d) + d) ∨
    ((l.val / d) * d = (l.val / (2 * d)) * (2 * d) + d ∧
     (p.val / d) * d = (l.val / (2 * d)) * (2 * d)) := by
  dsimp only
  have hp := xorLane_pow2_val k hk l
  have hlt : l.val < 32 := l.isLt
  match k with
  | 0 =>
    rw [hp]
    split
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | 1 =>
    rw [hp]
    split
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | 2 =>
    rw [hp]
    split
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | 3 =>
    rw [hp]
    split
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | 4 =>
    rw [hp]
    split
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | _ + 5 => omega

/-- Inductive butterfly invariant: applying XOR stride `2^k` lifts a depth-`k` subcube
    `treeSum` on every lane to the exact depth-`(k+1)` subcube `treeSum` on every lane. -/
theorem butterflyStepVal_treeSum (vals : LaneId → Word) (k : Nat) (hk : k < 5) :
    ∀ l : LaneId,
      butterflyStepVal (fun j => treeSum vals k ((j.val / 2 ^ k) * 2 ^ k)) (BitVec.ofNat 5 (2 ^ k)) l =
        treeSum vals (k + 1) ((l.val / 2 ^ (k + 1)) * 2 ^ (k + 1)) := by
  intro l
  unfold butterflyStepVal
  dsimp only
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by omega
  rw [hpow]
  rcases blockBase_xor_step k hk l with ⟨hl, hp⟩ | ⟨hl, hp⟩
  · rw [hl, hp]
    rfl
  · rw [hl, hp, BitVec.add_comm]
    rfl

private theorem treeSum0_eq (vals : LaneId → Word) (l : LaneId) :
    treeSum vals 0 ((l.val / 2 ^ 0) * 2 ^ 0) = vals l := by
  simp [treeSum, l.isLt]

private theorem step_butterflyStage (s : WarpState) (delta : BitVec 5)
    (hnh : s.halted = false)
    (hmask : s.activeMask = allLanesMask)
    (hc0 : s.code s.pc = some (encodeSimt (.SHFL_XOR .x11 .x10 delta)))
    (hc1 : s.code (s.pc + 4#64) = some (encodeSimt (.SADD .x10 .x10 .x11))) :
    ∃ s',
      stepWarpN 2 s = some s' ∧
      s'.halted = false ∧
      s'.activeMask = allLanesMask ∧
      s'.maskStack = s.maskStack ∧
      s'.sram = s.sram ∧
      s'.code = s.code ∧
      s'.pc = s.pc + 8#64 ∧
      s'.barrierEpoch = s.barrierEpoch ∧
      s'.cost = s.cost + { alu := 2 } ∧
      (∀ l : LaneId, (s'.lanes l).get .x10 =
        butterflyStepVal (fun j => (s.lanes j).get .x10) delta l) := by
  let s1 : WarpState :=
      { (s.writeActiveReg .x11 (shflXor s.lanes s.activeMask .x10 delta)) with
        pc := s.pc + 4#64
        cost := s.cost + { alu := 1, divergence := 0 } }
  have hs1 : stepWarp s = some s1 := by
    rw [stepWarp_encode s (.SHFL_XOR .x11 .x10 delta) hnh hc0]
    simp [execSimtInstr, hmask, WarpState.writeActiveReg, s1]
  have hs1_nh : s1.halted = false := hnh
  have hs1_mask : s1.activeMask = allLanesMask := hmask
  have hs1_code : s1.code s1.pc = some (encodeSimt (.SADD .x10 .x10 .x11)) := hc1
  let s2 : WarpState :=
      { (s1.writeActiveReg .x10 (fun l => (s1.lanes l).get .x10 + (s1.lanes l).get .x11)) with
        pc := s1.pc + 4#64
        cost := s1.cost + { alu := 1, divergence := 0 } }
  have hs2 : stepWarp s1 = some s2 := by
    rw [stepWarp_encode s1 (.SADD .x10 .x10 .x11) hs1_nh hs1_code]
    simp [execSimtInstr, hs1_mask, WarpState.writeActiveReg, s2]
  refine ⟨s2, ?_, hs1_nh, hs1_mask, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [stepWarpN, hs1, hs2]
  · change s.pc + 4#64 + 4#64 = s.pc + 8#64
    rw [BitVec.add_assoc]; rfl
  · change s.cost + { alu := 1, divergence := 0 } + { alu := 1, divergence := 0 } =
      s.cost + { alu := 2 }
    cases s.cost
    simp only [HAdd.hAdd, SimtCostVec.add]
  · intro l
    have hne : (Reg.x10 : Reg) ≠ .x11 := by decide
    have hx10 : (Reg.x10 : Reg) ≠ .x0 := by decide
    have hx11 : (Reg.x11 : Reg) ≠ .x0 := by decide
    simp only [s2, WarpState.writeActiveReg, hs1_mask, laneActive_allLanesMask, ↓reduceIte,
      RegFile.get_set_same _ .x10 _ hx10]
    simp only [s1, WarpState.writeActiveReg, hmask, laneActive_allLanesMask, ↓reduceIte,
      RegFile.get_set_ne _ .x11 .x10 _ hne,
      RegFile.get_set_same _ .x11 _ hx11,
      shflXor_allLanes, butterflyStepVal]

/-- Helper to create a clean initial warp state running `warpReduceWords` from `base`
    with arbitrary per-lane input words `vals` loaded in `x10`. -/
def initWarpReduceState (base : Word) (vals : LaneId → Word) : WarpState :=
  { lanes        := fun l => RegFile.zero.set .x10 (vals l)
    activeMask   := allLanesMask
    maskStack    := []
    sram         := SharedSram.zero
    code         := loadWords base warpReduceWords
    pc           := base
    barrierEpoch := 0
    halted       := false
    cost         := SimtCostVec.zero }

private theorem code_warpReduce_at (base : Word) (k : Nat) (hk : k < 11) :
    loadWords base warpReduceWords (base + BitVec.ofNat 64 (4 * k)) =
      some (encodeSimt (warpReduceInstrs[k]'(by
        have hlen : warpReduceInstrs.length = 11 := rfl
        omega))) := by
  have hlen : warpReduceInstrs.length = 11 := rfl
  rw [loadWords_at base warpReduceWords k (by omega)]
  unfold warpReduceWords
  rw [List.getElem?_eq_getElem (by simp [hlen]; omega)]
  simp

/-- **SIMT Warp Reduction Equivalence Theorem:**
    Executing the encoded 11-instruction `warpReduceWords` binary (`5` butterfly
    `SHFL_XOR` + `SADD` stages followed by `BAR_SYNC 0`) in lockstep for `11` steps
    from ANY initial 32-lane input vector `vals : LaneId → Word` succeeds deterministically,
    places the **exact lane sum modulo `2^64`** (`warpLaneSum vals`) into register `x10`
    of EVERY lane `l : Fin 32`, advances `barrierEpoch` by `1`, and incurs exact cost
    `{ alu := 10, sram := 0, sync := 1, divergence := 0 }`. -/
theorem simt_warp_reduction_equiv (base : Word) (vals : LaneId → Word) :
    ∃ sFinal : WarpState,
      stepWarpN 11 (initWarpReduceState base vals) = some sFinal ∧
      (∀ l : LaneId, (sFinal.lanes l).get .x10 = warpLaneSum vals) ∧
      sFinal.barrierEpoch = 1 ∧
      sFinal.cost = { alu := 10, sram := 0, sync := 1, divergence := 0 } := by
  let s0 := initWarpReduceState base vals
  have hc : ∀ k : Nat, (hk : k < 11) →
      s0.code (base + BitVec.ofNat 64 (4 * k)) =
        some (encodeSimt (warpReduceInstrs[k]'(by
          have : warpReduceInstrs.length = 11 := rfl; omega))) :=
    fun k hk => code_warpReduce_at base k hk
  have hpc0 : base = base + BitVec.ofNat 64 (4 * 0) := by simp
  have hadd : ∀ a b : Nat, base + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      base + BitVec.ofNat 64 (a + b) := by
    intro a b
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  -- Stage 0: delta = 1#5 (steps 0..1)
  have hc0 : s0.code s0.pc = some (encodeSimt (.SHFL_XOR .x11 .x10 1#5)) := by
    change s0.code base = _; rw [hpc0]; exact hc 0 (by omega)
  have hc1 : s0.code (s0.pc + 4#64) = some (encodeSimt (.SADD .x10 .x10 .x11)) := by
    exact hc 1 (by omega)
  obtain ⟨s1, hs1, hnh1, hm1, hms1, _, hcd1, hpc1, hbe1, hcost1, hv1⟩ :=
    step_butterflyStage s0 1#5 rfl rfl hc0 hc1
  -- Stage 1: delta = 2#5 (steps 2..3)
  have hpc1' : s1.pc = base + 8#64 := hpc1
  have hc2 : s1.code s1.pc = some (encodeSimt (.SHFL_XOR .x11 .x10 2#5)) := by
    rw [hcd1, hpc1']; exact hc 2 (by omega)
  have hc3 : s1.code (s1.pc + 4#64) = some (encodeSimt (.SADD .x10 .x10 .x11)) := by
    rw [hcd1, hpc1', hadd 8 4]; exact hc 3 (by omega)
  obtain ⟨s2, hs2, hnh2, hm2, hms2, _, hcd2, hpc2, hbe2, hcost2, hv2⟩ :=
    step_butterflyStage s1 2#5 hnh1 hm1 hc2 hc3
  -- Stage 2: delta = 4#5 (steps 4..5)
  have hpc2' : s2.pc = base + 16#64 := by rw [hpc2, hpc1', hadd 8 8]
  have hc4 : s2.code s2.pc = some (encodeSimt (.SHFL_XOR .x11 .x10 4#5)) := by
    rw [hcd2, hcd1, hpc2']; exact hc 4 (by omega)
  have hc5 : s2.code (s2.pc + 4#64) = some (encodeSimt (.SADD .x10 .x10 .x11)) := by
    rw [hcd2, hcd1, hpc2', hadd 16 4]; exact hc 5 (by omega)
  obtain ⟨s3, hs3, hnh3, hm3, hms3, _, hcd3, hpc3, hbe3, hcost3, hv3⟩ :=
    step_butterflyStage s2 4#5 hnh2 hm2 hc4 hc5
  -- Stage 3: delta = 8#5 (steps 6..7)
  have hpc3' : s3.pc = base + 24#64 := by rw [hpc3, hpc2', hadd 16 8]
  have hc6 : s3.code s3.pc = some (encodeSimt (.SHFL_XOR .x11 .x10 8#5)) := by
    rw [hcd3, hcd2, hcd1, hpc3']; exact hc 6 (by omega)
  have hc7 : s3.code (s3.pc + 4#64) = some (encodeSimt (.SADD .x10 .x10 .x11)) := by
    rw [hcd3, hcd2, hcd1, hpc3', hadd 24 4]; exact hc 7 (by omega)
  obtain ⟨s4, hs4, hnh4, hm4, hms4, _, hcd4, hpc4, hbe4, hcost4, hv4⟩ :=
    step_butterflyStage s3 8#5 hnh3 hm3 hc6 hc7
  -- Stage 4: delta = 16#5 (steps 8..9)
  have hpc4' : s4.pc = base + 32#64 := by rw [hpc4, hpc3', hadd 24 8]
  have hc8 : s4.code s4.pc = some (encodeSimt (.SHFL_XOR .x11 .x10 16#5)) := by
    rw [hcd4, hcd3, hcd2, hcd1, hpc4']; exact hc 8 (by omega)
  have hc9 : s4.code (s4.pc + 4#64) = some (encodeSimt (.SADD .x10 .x10 .x11)) := by
    rw [hcd4, hcd3, hcd2, hcd1, hpc4', hadd 32 4]; exact hc 9 (by omega)
  obtain ⟨s5, hs5, hnh5, hm5, hms5, _, hcd5, hpc5, hbe5, hcost5, hv5⟩ :=
    step_butterflyStage s4 16#5 hnh4 hm4 hc8 hc9
  -- Final BAR_SYNC 0#5 (step 10)
  have hpc5' : s5.pc = base + 40#64 := by rw [hpc5, hpc4', hadd 32 8]
  have hc10 : s5.code s5.pc = some (encodeSimt (.BAR_SYNC 0#5)) := by
    rw [hcd5, hcd4, hcd3, hcd2, hcd1, hpc5']; exact hc 10 (by omega)
  have hms5' : s5.maskStack = [] := by rw [hms5, hms4, hms3, hms2, hms1]; rfl
  have hbar : stepWarp s5 = some
      { s5 with pc := s5.pc + 4#64, barrierEpoch := s5.barrierEpoch + 1,
                cost := s5.cost + { sync := 1 } } := by
    rw [stepWarp_encode s5 (.BAR_SYNC 0#5) hnh5 hc10]
    simp [execSimtInstr, barSync, hms5']
  -- Combine all 11 steps
  have hstep10 : stepWarpN 10 s0 = some s5 :=
    stepWarpN_trans (stepWarpN_trans (stepWarpN_trans (stepWarpN_trans hs1 hs2) hs3) hs4) hs5
  have hstep11 : stepWarpN 11 s0 = some
      { s5 with pc := s5.pc + 4#64, barrierEpoch := s5.barrierEpoch + 1,
                cost := s5.cost + { sync := 1 } } := by
    exact stepWarpN_trans hstep10 (by rw [stepWarpN_one]; exact hbar)
  -- Track treeSum invariant across stages 0..5
  have h0_val : ∀ l : LaneId, (s0.lanes l).get .x10 = treeSum vals 0 ((l.val / 2 ^ 0) * 2 ^ 0) := by
    intro l
    rw [treeSum0_eq]
    have hx10 : (Reg.x10 : Reg) ≠ .x0 := by decide
    simp [s0, initWarpReduceState, RegFile.get_set_same _ .x10 _ hx10]
  have h1_val : ∀ l : LaneId, (s1.lanes l).get .x10 = treeSum vals 1 ((l.val / 2 ^ 1) * 2 ^ 1) := by
    intro l
    rw [hv1 l]
    have hfun : (fun j => (s0.lanes j).get .x10) =
        (fun j => treeSum vals 0 ((j.val / 2 ^ 0) * 2 ^ 0)) := funext h0_val
    rw [hfun]
    exact butterflyStepVal_treeSum vals 0 (by omega) l
  have h2_val : ∀ l : LaneId, (s2.lanes l).get .x10 = treeSum vals 2 ((l.val / 2 ^ 2) * 2 ^ 2) := by
    intro l
    rw [hv2 l]
    have hfun : (fun j => (s1.lanes j).get .x10) =
        (fun j => treeSum vals 1 ((j.val / 2 ^ 1) * 2 ^ 1)) := funext h1_val
    rw [hfun]
    exact butterflyStepVal_treeSum vals 1 (by omega) l
  have h3_val : ∀ l : LaneId, (s3.lanes l).get .x10 = treeSum vals 3 ((l.val / 2 ^ 3) * 2 ^ 3) := by
    intro l
    rw [hv3 l]
    have hfun : (fun j => (s2.lanes j).get .x10) =
        (fun j => treeSum vals 2 ((j.val / 2 ^ 2) * 2 ^ 2)) := funext h2_val
    rw [hfun]
    exact butterflyStepVal_treeSum vals 2 (by omega) l
  have h4_val : ∀ l : LaneId, (s4.lanes l).get .x10 = treeSum vals 4 ((l.val / 2 ^ 4) * 2 ^ 4) := by
    intro l
    rw [hv4 l]
    have hfun : (fun j => (s3.lanes j).get .x10) =
        (fun j => treeSum vals 3 ((j.val / 2 ^ 3) * 2 ^ 3)) := funext h3_val
    rw [hfun]
    exact butterflyStepVal_treeSum vals 3 (by omega) l
  have h5_val : ∀ l : LaneId, (s5.lanes l).get .x10 = warpLaneSum vals := by
    intro l
    rw [hv5 l]
    have hfun : (fun j => (s4.lanes j).get .x10) =
        (fun j => treeSum vals 4 ((j.val / 2 ^ 4) * 2 ^ 4)) := funext h4_val
    rw [hfun, butterflyStepVal_treeSum vals 4 (by omega) l]
    have hdiv : l.val / 2 ^ 5 = 0 := Nat.div_eq_of_lt l.isLt
    rw [hdiv, Nat.zero_mul, treeSum5_eq_warpLaneSum]
  refine ⟨_, hstep11, h5_val, ?_, ?_⟩
  · dsimp only
    rw [hbe5, hbe4, hbe3, hbe2, hbe1]; rfl
  · dsimp only
    rw [hcost5, hcost4, hcost3, hcost2, hcost1]
    rfl

end Wrela.Isa.Simt
