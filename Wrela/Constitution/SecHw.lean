/-
  Wrela.Constitution.SecHw: v4 Hardware Security & Persistence Contracts.
  1. Speculative execution leakage model (`SpecDirective`, `SpecLeakageEvent`,
     `specStepN`) over real RV64IM (`Wrela.Isa.Rv64`) machine words, proving
     both speculative non-interference for branchless/masked Speculative Load
     Hardening (`speculative_noninterference_slh`) and a concrete RV64 Spectre v1
     transient out-of-bounds leak witness (`spectre_v1_leak_witness`).
  2. Instruction-level `persist_barrier` crash-consistency model
     (`VolatileCache`, `PersistentNvm`, `PersistOp`), proving write-ahead-log
     crash atomicity from every arbitrary `powerCut` point
     (`persist_barrier_wal_atomic`) plus a concrete torn-write witness when
     `persistBarrier` is omitted (`wal_no_barrier_torn_write_witness`).
  3. Remote attestation `attest(nonce)` model (`AttestQuote`), proving exact
     kernel & binary hash binding (`attest_binds_kernel_and_binary`) plus
     rejection of stale nonces and tampered binaries.

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/
import Wrela.Isa.Rv64
import Wrela.Semantics

namespace Wrela.Constitution.SecHw

open Wrela.Isa.Rv64
open Wrela.Semantics

/-! ## Section 1: Speculative Execution Leakage Model (Spectre v1 & SLH) -/

/-- Adversarial microarchitectural speculation directive driving the CPU
    front-end and branch predictor. -/
inductive SpecDirective where
  | stepNormal
  | speculateBranch (target : U64) (depth : Nat)
  | rollback
  deriving DecidableEq, BEq, Repr

/-- Microarchitectural side-channel observation emitted during architectural or
    transient execution (instruction fetch PC and data-cache load/store address). -/
inductive SpecLeakageEvent where
  | pcObs      (pc : U64)
  | memAddrObs (addr : U64)
  deriving DecidableEq, BEq, Repr

/-- Sequence of microarchitectural side-channel observations (persists across
    speculative squashes/rollbacks). -/
abbrev SpecLeakageTrace := List SpecLeakageEvent

/-- Active speculative execution window checkpoint saving the true architectural
    successor state and remaining transient speculation depth. -/
structure SpecCheckpoint where
  savedArch : MachineState
  remaining : Nat

/-- Speculative RV64IM processor state pairing current (possibly transient)
    architectural state, active speculation checkpoints, and irreversible
    microarchitectural leakage trace. -/
structure SpecState where
  arch        : MachineState
  checkpoints : List SpecCheckpoint
  trace       : SpecLeakageTrace

/-- Lift a clean architectural RV64IM state into a `SpecState`. -/
def SpecState.ofArch (s : MachineState) : SpecState :=
  { arch := s, checkpoints := [], trace := [] }

/-- True iff an RV64IM instruction is a conditional branch susceptible to
    Spectre-v1 PHT misprediction. -/
def isCondBranch : Instr → Bool
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU .. => true
  | _ => false

/-- Effective byte address accessed by any RV64IM load or store instruction. -/
def instrMemAddr (s : MachineState) (i : Instr) : Option U64 :=
  match i with
  | .LB  _ rs1 imm | .LBU _ rs1 imm
  | .LH  _ rs1 imm | .LHU _ rs1 imm
  | .LW  _ rs1 imm | .LWU _ rs1 imm
  | .LD  _ rs1 imm
  | .SB  rs1 _ imm | .SH  rs1 _ imm
  | .SW  rs1 _ imm | .SD  rs1 _ imm =>
    some (s.getReg rs1 + BitVec.signExtend 64 imm)
  | _ => none

/-- Microarchitectural leakage emitted by fetching and executing instruction `i`
    at state `s`: always observes PC, and observes effective address on memory ops. -/
def instrLeakage (s : MachineState) (i : Instr) : SpecLeakageTrace :=
  match instrMemAddr s i with
  | none      => [.pcObs s.pc]
  | some addr => [.pcObs s.pc, .memAddrObs addr]

/-- Execute one normal (possibly transient) instruction step, automatically
    rolling back if the innermost speculative window budget reached zero. -/
def specStepNormal (st : SpecState) : Option SpecState :=
  match st.checkpoints with
  | cp :: rest =>
    if cp.remaining == 0 then
      some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
    else
      match st.arch.code st.arch.pc with
      | none => none
      | some w =>
        match decode w with
        | none => none
        | some i =>
          match step st.arch with
          | none => none
          | some s' =>
            let cp' := { cp with remaining := cp.remaining - 1 }
            some { arch := s'
                   checkpoints := cp' :: rest
                   trace := st.trace ++ instrLeakage st.arch i }
  | [] =>
    match st.arch.code st.arch.pc with
    | none => none
    | some w =>
      match decode w with
      | none => none
      | some i =>
        match step st.arch with
        | none => none
        | some s' =>
          some { arch := s'
                 checkpoints := []
                 trace := st.trace ++ instrLeakage st.arch i }

/-- Single speculative RV64IM step controlled by an adversarial `SpecDirective`.
    - `.stepNormal`: executes the instruction at `pc` (or squashes an exhausted
      speculation window back to its saved true successor).
    - `.speculateBranch target depth`: if the instruction at `pc` is a
      conditional branch and `target` is 4-byte aligned, saves the true
      architectural post-branch state in a checkpoint and transiently redirects
      `pc := target` for up to `depth` steps, recording `.pcObs st.arch.pc`; if
      the instruction is NOT a conditional branch, executes normally (no branch
      exists to mispredict).
    - `.rollback`: squashes the innermost speculative window back to its true
      architectural state while preserving all accumulated `trace` leakage. -/
def specStep (st : SpecState) (dir : SpecDirective) : Option SpecState :=
  match dir with
  | .stepNormal => specStepNormal st
  | .rollback =>
    match st.checkpoints with
    | []         => some st
    | cp :: rest => some { arch := cp.savedArch, checkpoints := rest, trace := st.trace }
  | .speculateBranch target depth =>
    match st.arch.code st.arch.pc with
    | none => none
    | some w =>
      match decode w with
      | none => none
      | some i =>
        if isCondBranch i then
          if isAlignedPC target then
            match step st.arch with
            | none => none
            | some trueNext =>
              let cp : SpecCheckpoint := { savedArch := trueNext, remaining := depth }
              some { arch := st.arch.setPC target
                     checkpoints := cp :: st.checkpoints
                     trace := st.trace ++ [.pcObs st.arch.pc] }
          else none
        else
          specStepNormal st

/-- Multi-step speculative execution relation over an adversarial directive stream. -/
def specStepN : List SpecDirective → SpecState → Option SpecState
  | [], st => some st
  | d :: ds, st =>
    match specStep st d with
    | none     => none
    | some st' => specStepN ds st'

@[simp]
theorem specStepN_nil (st : SpecState) : specStepN [] st = some st := rfl

@[simp]
theorem specStepN_cons (d : SpecDirective) (ds : List SpecDirective) (st : SpecState) :
    specStepN (d :: ds) st = (specStep st d).bind (specStepN ds) := by
  unfold specStepN
  cases specStep st d <;> rfl

/-- Public-slice predicate for an array of `len` 64-bit words starting at `IN_BASE`. -/
def inPublicArray (len : Nat) (a : Word) : Bool :=
  decide (IN_BASE.toNat ≤ a.toNat ∧ a.toNat < IN_BASE.toNat + 8 * len)

/-- Two initial memories agree on all public bytes in `[IN_BASE, IN_BASE + 8 * len)`,
    while allowing arbitrary differences on all secret out-of-bounds addresses. -/
def PubMemAgrees (len : Nat) (m1 m2 : Word → BitVec 8) : Prop :=
  ∀ a : Word, inPublicArray len a = true → m1 a = m2 a

/-! ### Speculative-Load-Hardened (SLH) Branchless Bounds-Checked Lookup (RV64IM) -/

/-- Branchless, masked Speculative-Load-Hardened (SLH) RV64IM array lookup:
    - `x10` = public base `IN_BASE`
    - `x11` = public array length `len` (`1 ≤ len ≤ 2048`)
    - `x12` = public index `idx` (may be out of bounds)
    - `x1`  = return address `HALT_ADDR`
    - `x13..x31` and all memory outside `[IN_BASE, IN_BASE + 8 * len)` may hold
      arbitrary secrets.

    Uses `SLTU` + `SUB` + `AND` to mask any out-of-bounds index down to `0`
    before computing the load address (zero conditional branches!), then masks
    the loaded word back to `0` when out of bounds. -/
def slhRoutineInstrs : List Instr :=
  [ .SLTU .x5  .x12 .x11       -- +0:  x5 := if idx < len then 1 else 0
  , .SUB  .x6  .x0  .x5        -- +4:  x6 := if idx < len then 0xffff...ffff else 0 (SLH mask)
  , .AND  .x5  .x12 .x6        -- +8:  x5 := idx & mask (in-bounds safe index!)
  , .SLLI .x5  .x5  3#6        -- +12: x5 := safeIdx * 8
  , .ADD  .x5  .x10 .x5        -- +16: x5 := IN_BASE + safeIdx * 8
  , .LD   .x7  .x5  0#12       -- +20: x7 := mem[IN_BASE + safeIdx * 8] (strictly public!)
  , .AND  .x10 .x7  .x6        -- +24: x10 := val & mask (A[idx] or 0)
  , .JALR .x0  .x1  0#12       -- +28: return to HALT_ADDR
  ]

/-- Encoded raw 32-bit RV64IM machine words of the SLH hardened routine. -/
def slhRoutineWords : List InstWord :=
  slhRoutineInstrs.map encode

/-- Build an initial RV64IM state for `slhRoutineWords` with public inputs
    `(len, idx)` and arbitrary secret registers `secretRegs` and memory `mem`. -/
def initSlhState (len idx : U64) (secretRegs : Reg → Word) (mem : Word → BitVec 8) :
    MachineState :=
  { regs := fun r =>
      match r with
      | .x1  => HALT_ADDR
      | .x10 => IN_BASE
      | .x11 => len
      | .x12 => idx
      | _    => secretRegs r
    mem  := mem
    code := loadWords CODE_BASE slhRoutineWords
    pc   := CODE_BASE
    cost := CostVec.zero }

private theorem slh_code_at (k : Nat) (hk : k < 8) :
    loadWords CODE_BASE slhRoutineWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
      some (encode slhRoutineInstrs[k]) := by
  simpa [slhRoutineWords] using
    loadWords_map_encode CODE_BASE slhRoutineInstrs k hk (by omega)

private theorem slh_code_halt :
    loadWords CODE_BASE slhRoutineWords HALT_ADDR = none := by
  have hsub : (HALT_ADDR - CODE_BASE).toNat = 4096 := by decide
  simp [loadWords, hsub, slhRoutineWords, slhRoutineInstrs]

private theorem slh_safe_idx_bound (len idx : U64)
    (hlenPos : 1 ≤ len.toNat) (hlenMax : len.toNat ≤ 2048) :
    let cond : U64 := if BitVec.ult idx len then 1#64 else 0#64
    let mask : U64 := 0#64 - cond
    let safeIdx : U64 := idx &&& mask
    safeIdx.toNat < len.toNat ∧
    isValidAlignedAddr (IN_BASE + (safeIdx <<< 3)) 8 = true ∧
    ∀ j : Nat, j < 8 → inPublicArray len.toNat (IN_BASE + (safeIdx <<< 3) + BitVec.ofNat 64 j) = true := by
  by_cases hlt : BitVec.ult idx len = true
  · have hidxLt : idx.toNat < len.toNat := by
      simpa [BitVec.ult_iff_toNat_lt] using hlt
    have hmask : (0#64 : U64) - 1#64 = BitVec.allOnes 64 := by decide
    have hsafe : idx &&& BitVec.allOnes 64 = idx := BitVec.and_allOnes
    have hshift : (idx <<< 3).toNat = 8 * idx.toNat := by
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have : idx.toNat * 2 ^ 3 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this]
      omega
    have haddrNat : (IN_BASE + (idx <<< 3)).toNat = IN_BASE.toNat + 8 * idx.toNat := by
      rw [BitVec.toNat_add, hshift]
      have hbase : IN_BASE.toNat = 0x40000000 := rfl
      omega
    simp only [hlt, ↓reduceIte, hmask, hsafe]
    refine ⟨hidxLt, ?_, ?_⟩
    · rw [isValidAlignedAddr_eq_true, haddrNat]
      have hrb : RAM_BASE.toNat = 0x40000000 := rfl
      have hre : RAM_END.toNat = 0x40010000 := rfl
      have hib : IN_BASE.toNat = 0x40000000 := rfl
      omega
    · intro j hj
      unfold inPublicArray
      rw [decide_eq_true_eq, BitVec.toNat_add, haddrNat, BitVec.toNat_ofNat]
      have hib : IN_BASE.toNat = 0x40000000 := rfl
      have hjmod : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [hjmod]
      have hnoWrap : (IN_BASE.toNat + 8 * idx.toNat + j) % 2 ^ 64 =
          IN_BASE.toNat + 8 * idx.toNat + j := Nat.mod_eq_of_lt (by omega)
      rw [hnoWrap]
      omega
  · have hltF : BitVec.ult idx len = false := Bool.eq_false_iff.mpr hlt
    have hmask : (0#64 : U64) - 0#64 = 0#64 := by decide
    have hsafe : idx &&& 0#64 = 0#64 := by simp
    have hsh : ((0#64 : U64) <<< 3) = 0#64 := by decide
    have hadd0 : IN_BASE + 0#64 = IN_BASE := by simp
    have hzeroNat : (0#64 : U64).toNat = 0 := rfl
    simp only [hltF, Bool.false_eq_true, ↓reduceIte, hmask, hsafe, hsh, hadd0]
    refine ⟨by omega, ?_, ?_⟩
    · rw [isValidAlignedAddr_eq_true]
      have hrb : RAM_BASE.toNat = 0x40000000 := rfl
      have hre : RAM_END.toNat = 0x40010000 := rfl
      have hib : IN_BASE.toNat = 0x40000000 := rfl
      omega
    · intro j hj
      unfold inPublicArray
      rw [decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hib : IN_BASE.toNat = 0x40000000 := rfl
      have hjmod : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [hjmod]
      have hnoWrap : (IN_BASE.toNat + j) % 2 ^ 64 = IN_BASE.toNat + j :=
        Nat.mod_eq_of_lt (by omega)
      rw [hnoWrap]
      omega

private theorem readDword_pubMemAgrees {len : Nat} {m1 m2 : Word → BitVec 8} {addr : Word}
    (hpub : PubMemAgrees len m1 m2)
    (hin : ∀ j : Nat, j < 8 → inPublicArray len (addr + BitVec.ofNat 64 j) = true) :
    readDword m1 addr = readDword m2 addr := by
  have h0 : m1 addr = m2 addr := by
    have := hpub _ (hin 0 (by omega))
    simpa using this
  have h1 : m1 (addr + 1#64) = m2 (addr + 1#64) := hpub _ (hin 1 (by omega))
  have h2 : m1 (addr + 2#64) = m2 (addr + 2#64) := hpub _ (hin 2 (by omega))
  have h3 : m1 (addr + 3#64) = m2 (addr + 3#64) := hpub _ (hin 3 (by omega))
  have h4 : m1 (addr + 4#64) = m2 (addr + 4#64) := hpub _ (hin 4 (by omega))
  have h5 : m1 (addr + 5#64) = m2 (addr + 5#64) := hpub _ (hin 5 (by omega))
  have h6 : m1 (addr + 6#64) = m2 (addr + 6#64) := hpub _ (hin 6 (by omega))
  have h7 : m1 (addr + 7#64) = m2 (addr + 7#64) := hpub _ (hin 7 (by omega))
  unfold readDword
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Program-counter-indexed lockstep bisimulation invariant for `slhRoutineWords`. -/
private def SlhBisim (len idx : U64) (st1 st2 : SpecState) : Prop :=
  st1.checkpoints = [] ∧
  st2.checkpoints = [] ∧
  st1.trace = st2.trace ∧
  st1.arch.code = loadWords CODE_BASE slhRoutineWords ∧
  st2.arch.code = loadWords CODE_BASE slhRoutineWords ∧
  PubMemAgrees len.toNat st1.arch.mem st2.arch.mem ∧
  st1.arch.getReg .x1 = HALT_ADDR ∧ st2.arch.getReg .x1 = HALT_ADDR ∧
  st1.arch.getReg .x11 = len ∧ st2.arch.getReg .x11 = len ∧
  st1.arch.getReg .x12 = idx ∧ st2.arch.getReg .x12 = idx ∧
  let cond : U64 := if BitVec.ult idx len then 1#64 else 0#64
  let mask : U64 := 0#64 - cond
  let safeIdx : U64 := idx &&& mask
  let addr : U64 := IN_BASE + (safeIdx <<< 3)
  ( (st1.arch.pc = CODE_BASE ∧ st2.arch.pc = CODE_BASE ∧
     st1.arch.getReg .x10 = IN_BASE ∧ st2.arch.getReg .x10 = IN_BASE)
  ∨ (st1.arch.pc = CODE_BASE + 4#64 ∧ st2.arch.pc = CODE_BASE + 4#64 ∧
     st1.arch.getReg .x10 = IN_BASE ∧ st2.arch.getReg .x10 = IN_BASE ∧
     st1.arch.getReg .x5 = cond ∧ st2.arch.getReg .x5 = cond)
  ∨ (st1.arch.pc = CODE_BASE + 8#64 ∧ st2.arch.pc = CODE_BASE + 8#64 ∧
     st1.arch.getReg .x10 = IN_BASE ∧ st2.arch.getReg .x10 = IN_BASE ∧
     st1.arch.getReg .x6 = mask ∧ st2.arch.getReg .x6 = mask)
  ∨ (st1.arch.pc = CODE_BASE + 12#64 ∧ st2.arch.pc = CODE_BASE + 12#64 ∧
     st1.arch.getReg .x10 = IN_BASE ∧ st2.arch.getReg .x10 = IN_BASE ∧
     st1.arch.getReg .x6 = mask ∧ st2.arch.getReg .x6 = mask ∧
     st1.arch.getReg .x5 = safeIdx ∧ st2.arch.getReg .x5 = safeIdx)
  ∨ (st1.arch.pc = CODE_BASE + 16#64 ∧ st2.arch.pc = CODE_BASE + 16#64 ∧
     st1.arch.getReg .x10 = IN_BASE ∧ st2.arch.getReg .x10 = IN_BASE ∧
     st1.arch.getReg .x6 = mask ∧ st2.arch.getReg .x6 = mask ∧
     st1.arch.getReg .x5 = (safeIdx <<< 3) ∧ st2.arch.getReg .x5 = (safeIdx <<< 3))
  ∨ (st1.arch.pc = CODE_BASE + 20#64 ∧ st2.arch.pc = CODE_BASE + 20#64 ∧
     st1.arch.getReg .x6 = mask ∧ st2.arch.getReg .x6 = mask ∧
     st1.arch.getReg .x5 = addr ∧ st2.arch.getReg .x5 = addr)
  ∨ (st1.arch.pc = CODE_BASE + 24#64 ∧ st2.arch.pc = CODE_BASE + 24#64 ∧
     st1.arch.getReg .x6 = mask ∧ st2.arch.getReg .x6 = mask ∧
     st1.arch.getReg .x7 = readDword st1.arch.mem addr ∧
     st2.arch.getReg .x7 = readDword st1.arch.mem addr)
  ∨ (st1.arch.pc = CODE_BASE + 28#64 ∧ st2.arch.pc = CODE_BASE + 28#64 ∧
     st1.arch.getReg .x10 = (readDword st1.arch.mem addr &&& mask) ∧
     st2.arch.getReg .x10 = (readDword st1.arch.mem addr &&& mask))
  ∨ (st1.arch.pc = HALT_ADDR ∧ st2.arch.pc = HALT_ADDR ∧
     st1.arch.getReg .x10 = (readDword st1.arch.mem addr &&& mask) ∧
     st2.arch.getReg .x10 = (readDword st1.arch.mem addr &&& mask)) )

private theorem slh_step_nonbranch (st : SpecState) (k : Nat) (hk : k < 8)
    (hcp : st.checkpoints = [])
    (hcode : st.arch.code = loadWords CODE_BASE slhRoutineWords)
    (hpc : st.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (d : SpecDirective) (hd : d ≠ .rollback) :
    specStep st d =
      match step st.arch with
      | none => none
      | some s' =>
        some { arch := s'
               checkpoints := []
               trace := st.trace ++ instrLeakage st.arch slhRoutineInstrs[k] } := by
  have hfetch : st.arch.code st.arch.pc = some (encode slhRoutineInstrs[k]) := by
    rw [hcode, hpc]; exact slh_code_at k hk
  have hv : slhRoutineInstrs[k].validEncoding := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact trivial
    | k + 8 => omega
  have hdec : decode (encode slhRoutineInstrs[k]) = some slhRoutineInstrs[k] :=
    decode_encode _ hv
  have hnb : isCondBranch slhRoutineInstrs[k] = false := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | k + 8 => omega
  cases d with
  | rollback => exact absurd rfl hd
  | stepNormal =>
    simp [specStep, specStepNormal, hcp, hfetch, hdec]
  | speculateBranch target depth =>
    simp [specStep, specStepNormal, hcp, hfetch, hdec, hnb]

private theorem slh_bisim_step {len idx : U64}
    (hlenPos : 1 ≤ len.toNat) (hlenMax : len.toNat ≤ 2048)
    {st1 st2 : SpecState} (hb : SlhBisim len idx st1 st2) (d : SpecDirective) :
    (specStep st1 d = none ∧ specStep st2 d = none) ∨
    (∃ st1' st2', specStep st1 d = some st1' ∧ specStep st2 d = some st2' ∧
      SlhBisim len idx st1' st2') := by
  rcases hb with ⟨hcp1, hcp2, htr, hcode1, hcode2, hpub, hx1_1, hx1_2,
    hx11_1, hx11_2, hx12_1, hx12_2, hcases⟩
  by_cases hrb : d = .rollback
  · subst hrb
    refine Or.inr ⟨st1, st2, ?_, ?_,
      ⟨hcp1, hcp2, htr, hcode1, hcode2, hpub, hx1_1, hx1_2,
       hx11_1, hx11_2, hx12_1, hx12_2, hcases⟩⟩
    · simp [specStep, hcp1]
    · simp [specStep, hcp2]
  · have hbound := slh_safe_idx_bound len idx hlenPos hlenMax
    dsimp only at hbound hcases
    rcases hbound with ⟨_, haddrValid, haddrPub⟩
    rcases hcases with c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8
    · -- PC = CODE_BASE + 0: SLTU x5, x12, x11
      rcases c0 with ⟨hpc1, hpc2, hx10_1, hx10_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by simpa using hpc2
      rw [slh_step_nonbranch st1 0 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 0 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.SLTU .x5 .x12 .x11)) := by
        rw [hcode1, hpc1']; exact slh_code_at 0 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.SLTU .x5 .x12 .x11)) := by
        rw [hcode2, hpc2']; exact slh_code_at 0 (by omega)
      rw [step_SLTU st1.arch .x5 .x12 .x11 hf1, step_SLTU st2.arch .x5 .x12 .x11 hf2]
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inl ⟨by simp [hpc1], by simp [hpc2], by simp [hx10_1], by simp [hx10_2],
          by simp [hx12_1, hx11_1], by simp [hx12_2, hx11_2]⟩)
    · -- PC = CODE_BASE + 4: SUB x6, x0, x5
      rcases c1 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx5_1, hx5_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by simpa using hpc2
      rw [slh_step_nonbranch st1 1 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 1 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.SUB .x6 .x0 .x5)) := by
        rw [hcode1, hpc1']; exact slh_code_at 1 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.SUB .x6 .x0 .x5)) := by
        rw [hcode2, hpc2']; exact slh_code_at 1 (by omega)
      rw [step_SUB st1.arch .x6 .x0 .x5 hf1, step_SUB st2.arch .x6 .x0 .x5 hf2]
      have h44 : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h44], by simp [hpc2, h44],
          by simp [hx10_1], by simp [hx10_2], by simp [hx5_1], by simp [hx5_2]⟩))
    · -- PC = CODE_BASE + 8: AND x5, x12, x6
      rcases c2 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by simpa using hpc2
      rw [slh_step_nonbranch st1 2 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 2 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.AND .x5 .x12 .x6)) := by
        rw [hcode1, hpc1']; exact slh_code_at 2 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.AND .x5 .x12 .x6)) := by
        rw [hcode2, hpc2']; exact slh_code_at 2 (by omega)
      rw [step_AND st1.arch .x5 .x12 .x6 hf1, step_AND st2.arch .x5 .x12 .x6 hf2]
      have h84 : CODE_BASE + 8#64 + 4#64 = CODE_BASE + 12#64 := by decide
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h84], by simp [hpc2, h84],
          by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2],
          by simp [hx12_1, hx6_1], by simp [hx12_2, hx6_2]⟩)))
    · -- PC = CODE_BASE + 12: SLLI x5, x5, 3
      rcases c3 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2, hx5_1, hx5_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by simpa using hpc2
      rw [slh_step_nonbranch st1 3 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 3 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.SLLI .x5 .x5 3#6)) := by
        rw [hcode1, hpc1']; exact slh_code_at 3 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.SLLI .x5 .x5 3#6)) := by
        rw [hcode2, hpc2']; exact slh_code_at 3 (by omega)
      rw [step_SLLI st1.arch .x5 .x5 3#6 hf1, step_SLLI st2.arch .x5 .x5 3#6 hf2]
      have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h124], by simp [hpc2, h124],
          by simp [hx10_1], by simp [hx10_2], by simp [hx6_1], by simp [hx6_2],
          by simp [hx5_1], by simp [hx5_2]⟩))))
    · -- PC = CODE_BASE + 16: ADD x5, x10, x5
      rcases c4 with ⟨hpc1, hpc2, hx10_1, hx10_2, hx6_1, hx6_2, hx5_1, hx5_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by simpa using hpc2
      rw [slh_step_nonbranch st1 4 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 4 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.ADD .x5 .x10 .x5)) := by
        rw [hcode1, hpc1']; exact slh_code_at 4 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.ADD .x5 .x10 .x5)) := by
        rw [hcode2, hpc2']; exact slh_code_at 4 (by omega)
      rw [step_ADD st1.arch .x5 .x10 .x5 hf1, step_ADD st2.arch .x5 .x10 .x5 hf2]
      have h164 : CODE_BASE + 16#64 + 4#64 = CODE_BASE + 20#64 := by decide
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h164], by simp [hpc2, h164],
          by simp [hx6_1], by simp [hx6_2], by simp [hx10_1, hx5_1], by simp [hx10_2, hx5_2]⟩)))))
    · -- PC = CODE_BASE + 20: LD x7, 0(x5) (strictly in-bounds public memory!)
      rcases c5 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx5_1, hx5_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by simpa using hpc2
      rw [slh_step_nonbranch st1 5 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 5 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.LD .x7 .x5 0#12)) := by
        rw [hcode1, hpc1']; exact slh_code_at 5 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.LD .x7 .x5 0#12)) := by
        rw [hcode2, hpc2']; exact slh_code_at 5 (by omega)
      have hsext0 : BitVec.signExtend 64 (0#12) = 0#64 := by decide
      have hv1 : isValidAlignedAddr (st1.arch.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        simpa [hx5_1, hsext0] using haddrValid
      have hv2 : isValidAlignedAddr (st2.arch.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        simpa [hx5_2, hsext0] using haddrValid
      rw [step_LD st1.arch .x7 .x5 0#12 hf1 hv1, step_LD st2.arch .x7 .x5 0#12 hf2 hv2]
      have h204 : CODE_BASE + 20#64 + 4#64 = CODE_BASE + 24#64 := by decide
      have hreadEq : readDword st2.arch.mem (IN_BASE + ((idx &&& (0#64 - if BitVec.ult idx len then 1#64 else 0#64)) <<< 3)) =
          readDword st1.arch.mem (IN_BASE + ((idx &&& (0#64 - if BitVec.ult idx len then 1#64 else 0#64)) <<< 3)) :=
        (readDword_pubMemAgrees hpub haddrPub).symm
      have hreadEqNeg : readDword st2.arch.mem (IN_BASE + ((idx &&& -(if BitVec.ult idx len then 1#64 else 0#64)) <<< 3)) =
          readDword st1.arch.mem (IN_BASE + ((idx &&& -(if BitVec.ult idx len then 1#64 else 0#64)) <<< 3)) := by
        simpa [BitVec.zero_sub] using hreadEq
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2, hx5_1, hx5_2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h204],
          by simp [hpc2, h204], by simp [hx6_1], by simp [hx6_2],
          by simp [hx5_1, hsext0], by simp [hx5_2, hsext0, hreadEqNeg]⟩))))))
    · -- PC = CODE_BASE + 24: AND x10, x7, x6
      rcases c6 with ⟨hpc1, hpc2, hx6_1, hx6_2, hx7_1, hx7_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by simpa using hpc2
      rw [slh_step_nonbranch st1 6 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 6 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.AND .x10 .x7 .x6)) := by
        rw [hcode1, hpc1']; exact slh_code_at 6 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.AND .x10 .x7 .x6)) := by
        rw [hcode2, hpc2']; exact slh_code_at 6 (by omega)
      rw [step_AND st1.arch .x10 .x7 .x6 hf1, step_AND st2.arch .x10 .x7 .x6 hf2]
      have h244 : CODE_BASE + 24#64 + 4#64 = CODE_BASE + 28#64 := by decide
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [hpc1, h244],
          by simp [hpc2, h244], by simp [hx7_1, hx6_1], by simp [hx7_2, hx6_2]⟩)))))))
    · -- PC = CODE_BASE + 28: JALR x0, x1, 0
      rcases c7 with ⟨hpc1, hpc2, hx10_1, hx10_2⟩
      have hpc1' : st1.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by simpa using hpc1
      have hpc2' : st2.arch.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by simpa using hpc2
      rw [slh_step_nonbranch st1 7 (by omega) hcp1 hcode1 hpc1' d hrb,
          slh_step_nonbranch st2 7 (by omega) hcp2 hcode2 hpc2' d hrb]
      have hf1 : st1.arch.code st1.arch.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hcode1, hpc1']; exact slh_code_at 7 (by omega)
      have hf2 : st2.arch.code st2.arch.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hcode2, hpc2']; exact slh_code_at 7 (by omega)
      have hjalrTgt : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
        decide
      have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
      have hal : isAlignedPC HALT_ADDR = true := by decide
      have ha1 : isAlignedPC ((st1.arch.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hx1_1, hjalrTgt]; exact hal
      have ha2 : isAlignedPC ((st2.arch.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hx1_2, hjalrTgt]; exact hal
      rw [step_JALR st1.arch .x0 .x1 0#12 hf1 ha1, step_JALR st2.arch .x0 .x1 0#12 hf2 ha2]
      refine Or.inr ⟨_, _, rfl, rfl, ⟨rfl, rfl, ?_, ?_, ?_, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [htr, instrLeakage, instrMemAddr, slhRoutineInstrs, hpc1, hpc2]
      · simp [hcode1]
      · simp [hcode2]
      · simp [hx1_1]
      · simp [hx1_2]
      · simp [hx11_1]
      · simp [hx11_2]
      · simp [hx12_1]
      · simp [hx12_2]
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hx1_1, hHaltAnd],
          by simp [hx1_2, hHaltAnd], by simp [hx10_1], by simp [hx10_2]⟩)))))))
    · -- PC = HALT_ADDR: both halt (`code HALT_ADDR = none`)
      rcases c8 with ⟨hpc1, hpc2, _, _⟩
      have hnone1 : st1.arch.code st1.arch.pc = none := by rw [hcode1, hpc1]; exact slh_code_halt
      have hnone2 : st2.arch.code st2.arch.pc = none := by rw [hcode2, hpc2]; exact slh_code_halt
      cases d with
      | rollback => exact absurd rfl hrb
      | stepNormal =>
        exact Or.inl ⟨by simp [specStep, specStepNormal, hcp1, hnone1],
                      by simp [specStep, specStepNormal, hcp2, hnone2]⟩
      | speculateBranch target depth =>
        exact Or.inl ⟨by simp [specStep, hnone1], by simp [specStep, hnone2]⟩

private theorem slh_bisim_stepN {len idx : U64}
    (hlenPos : 1 ≤ len.toNat) (hlenMax : len.toNat ≤ 2048)
    (dirs : List SpecDirective) {st1 st2 : SpecState} (hb : SlhBisim len idx st1 st2) :
    (specStepN dirs st1 = none ∧ specStepN dirs st2 = none) ∨
    (∃ st1' st2', specStepN dirs st1 = some st1' ∧ specStepN dirs st2 = some st2' ∧
      SlhBisim len idx st1' st2') := by
  induction dirs generalizing st1 st2 with
  | nil => exact Or.inr ⟨st1, st2, rfl, rfl, hb⟩
  | cons d ds ih =>
    rcases slh_bisim_step hlenPos hlenMax hb d with ⟨hn1, hn2⟩ | ⟨s1', s2', hs1, hs2, hb'⟩
    · exact Or.inl ⟨by simp [specStepN, hn1], by simp [specStepN, hn2]⟩
    · simp only [specStepN, hs1, hs2]
      exact ih hb'

/-- **Speculative Non-Interference for Branchless / Masked SLH
    (`speculative_noninterference_slh`)**:
    For ANY public array length `1 ≤ len ≤ 2048`, ANY public index `idx` (in-bounds
    or out-of-bounds), ANY two secret register files `secRegs1`, `secRegs2`, ANY
    two memories `mem1`, `mem2` agreeing on public `[IN_BASE, IN_BASE + 8 * len)`
    while differing arbitrarily on all secret out-of-bounds memory, and ANY
    adversarial sequence `dirs : List SpecDirective` (including arbitrary
    `speculateBranch` misprediction attempts and `rollback`s):
    1. Both executions lockstep (either both halt/fail together or both succeed
       and produce bit-for-bit **identical `SpecLeakageTrace`**).
    2. For any 8 non-rollback directives (even if every directive is an
       adversarial `speculateBranch`), BOTH executions succeed, reach `HALT_ADDR`,
       return the identical masked bounds-checked value in `x10`, and emit
       identical `SpecLeakageTrace`. -/
theorem speculative_noninterference_slh
    (len idx : U64) (hlenPos : 1 ≤ len.toNat) (hlenMax : len.toNat ≤ 2048)
    (secRegs1 secRegs2 : Reg → Word) (mem1 mem2 : Word → BitVec 8)
    (hpub : PubMemAgrees len.toNat mem1 mem2)
    (dirs : List SpecDirective) :
    (specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = none ∧
     specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = none) ∨
    (∃ t1 t2 : SpecState,
      specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = some t1 ∧
      specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = some t2 ∧
      t1.trace = t2.trace) := by
  have hinit : SlhBisim len idx
      (SpecState.ofArch (initSlhState len idx secRegs1 mem1))
      (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, hpub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  rcases slh_bisim_stepN hlenPos hlenMax dirs hinit with hnone | ⟨t1, t2, hs1, hs2, hb'⟩
  · exact Or.inl hnone
  · exact Or.inr ⟨t1, t2, hs1, hs2, hb'.2.2.1⟩

/-- Non-vacuity companion to `speculative_noninterference_slh`: executing 8
    adversarial `speculateBranch` directives on `slhRoutineWords` ALWAYS succeeds,
    reaches `HALT_ADDR`, and leaks identically across all secrets. -/
theorem slh_adversarial_run_succeeds
    (len idx : U64) (hlenPos : 1 ≤ len.toNat) (hlenMax : len.toNat ≤ 2048)
    (secRegs1 secRegs2 : Reg → Word) (mem1 mem2 : Word → BitVec 8)
    (hpub : PubMemAgrees len.toNat mem1 mem2)
    (advTgt : U64) (advDepth : Nat) :
    let dirs := List.replicate 8 (SpecDirective.speculateBranch advTgt advDepth)
    ∃ t1 t2 : SpecState,
      specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs1 mem1)) = some t1 ∧
      specStepN dirs (SpecState.ofArch (initSlhState len idx secRegs2 mem2)) = some t2 ∧
      t1.arch.pc = HALT_ADDR ∧ t2.arch.pc = HALT_ADDR ∧
      t1.arch.getReg .x10 = t2.arch.getReg .x10 ∧
      t1.trace = t2.trace := by
  have hbound := slh_safe_idx_bound len idx hlenPos hlenMax
  dsimp only at hbound
  rcases hbound with ⟨_, haddrValid, haddrPub⟩
  have hsext0 : BitVec.signExtend 64 (0#12) = 0#64 := by decide
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have hal : isAlignedPC HALT_ADDR = true := by decide
  let dir := SpecDirective.speculateBranch advTgt advDepth
  have hd : dir ≠ .rollback := by dsimp [dir]; intro h; cases h
  let cond : U64 := if BitVec.ult idx len then 1#64 else 0#64
  let mask : U64 := 0#64 - cond
  let safeIdx : U64 := idx &&& mask
  let addr : U64 := IN_BASE + (safeIdx <<< 3)
  have hstep1 : ∀ (sec : Reg → Word) (m : Word → BitVec 8),
      ∃ t : SpecState,
        specStepN (List.replicate 8 dir)
          (SpecState.ofArch (initSlhState len idx sec m)) = some t ∧
        t.arch.pc = HALT_ADDR ∧
        t.arch.getReg .x10 = (readDword m addr &&& mask) ∧
        t.trace =
          [ .pcObs CODE_BASE
          , .pcObs (CODE_BASE + 4#64)
          , .pcObs (CODE_BASE + 8#64)
          , .pcObs (CODE_BASE + 12#64)
          , .pcObs (CODE_BASE + 16#64)
          , .pcObs (CODE_BASE + 20#64)
          , .memAddrObs addr
          , .pcObs (CODE_BASE + 24#64)
          , .pcObs (CODE_BASE + 28#64) ] := by
    intro sec m
    let a0 := initSlhState len idx sec m
    have ha0_x1  : a0.getReg .x1  = HALT_ADDR := rfl
    have ha0_x10 : a0.getReg .x10 = IN_BASE   := rfl
    have ha0_x11 : a0.getReg .x11 = len       := rfl
    have ha0_x12 : a0.getReg .x12 = idx       := rfl
    have ha0_pc  : a0.pc          = CODE_BASE := rfl
    have ha0_cd  : a0.code        = loadWords CODE_BASE slhRoutineWords := rfl
    have ha0_mem : a0.mem         = m         := rfl
    have h44  : CODE_BASE + 4#64  + 4#64 = CODE_BASE + 8#64  := by decide
    have h84  : CODE_BASE + 8#64  + 4#64 = CODE_BASE + 12#64 := by decide
    have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
    have h164 : CODE_BASE + 16#64 + 4#64 = CODE_BASE + 20#64 := by decide
    have h204 : CODE_BASE + 20#64 + 4#64 = CODE_BASE + 24#64 := by decide
    have h244 : CODE_BASE + 24#64 + 4#64 = CODE_BASE + 28#64 := by decide
    have hcodeAt : ∀ (st : MachineState) (k : Nat) (hk : k < 8),
        st.code = loadWords CODE_BASE slhRoutineWords →
        st.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
        st.code st.pc = some (encode slhRoutineInstrs[k]) := fun st k hk hc hp => by
      rw [hc, hp]; exact slh_code_at k hk
    -- Chain all 8 steps via existential abstraction so the kernel never unfolds nested states!
    obtain ⟨a1, hs1, ha1_cd, ha1_pc, ha1_mem, ha1_x1, ha1_x5, ha1_x10, ha1_x12⟩ :
        ∃ a1 : MachineState,
          specStep (SpecState.ofArch a0) dir =
            some { arch := a1, checkpoints := [], trace := [.pcObs CODE_BASE] } ∧
          a1.code = loadWords CODE_BASE slhRoutineWords ∧
          a1.pc = CODE_BASE + 4#64 ∧
          a1.mem = m ∧
          a1.getReg .x1 = HALT_ADDR ∧
          a1.getReg .x5 = cond ∧
          a1.getReg .x10 = IN_BASE ∧
          a1.getReg .x12 = idx := by
      refine ⟨((a0.setReg .x5 cond).setPC (CODE_BASE + 4#64)).addCost { alu := 1 }, ?_,
        by simp [ha0_cd], by simp, by simp [ha0_mem], by simp [ha0_x1], by simp, by simp [ha0_x10], by simp [ha0_x12]⟩
      rw [slh_step_nonbranch (SpecState.ofArch a0) 0 (by omega) rfl ha0_cd (by simp [SpecState.ofArch, ha0_pc]) dir hd]
      dsimp only [SpecState.ofArch]
      have hf := hcodeAt a0 0 (by omega) ha0_cd (by simp [ha0_pc])
      dsimp only [slhRoutineInstrs, List.getElem_cons_zero] at hf
      rw [step_SLTU a0 .x5 .x12 .x11 hf]
      simp [cond, ha0_x11, ha0_x12, ha0_pc, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a2, hs2, ha2_cd, ha2_pc, ha2_mem, ha2_x1, ha2_x6, ha2_x10, ha2_x12⟩ :
        ∃ a2 : MachineState,
          specStep { arch := a1, checkpoints := [], trace := [.pcObs CODE_BASE] } dir =
            some { arch := a2, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)] } ∧
          a2.code = loadWords CODE_BASE slhRoutineWords ∧
          a2.pc = CODE_BASE + 8#64 ∧
          a2.mem = m ∧
          a2.getReg .x1 = HALT_ADDR ∧
          a2.getReg .x6 = mask ∧
          a2.getReg .x10 = IN_BASE ∧
          a2.getReg .x12 = idx := by
      refine ⟨((a1.setReg .x6 mask).setPC (CODE_BASE + 8#64)).addCost { alu := 1 }, ?_,
        by simp [ha1_cd], by simp, by simp [ha1_mem], by simp [ha1_x1], by simp, by simp [ha1_x10], by simp [ha1_x12]⟩
      rw [slh_step_nonbranch _ 1 (by omega) rfl ha1_cd ha1_pc dir hd]
      have hf := hcodeAt a1 1 (by omega) ha1_cd ha1_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      rw [step_SUB a1 .x6 .x0 .x5 hf]
      simp [mask, ha1_pc, h44, ha1_x5, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a3, hs3, ha3_cd, ha3_pc, ha3_mem, ha3_x1, ha3_x5, ha3_x6, ha3_x10⟩ :
        ∃ a3 : MachineState,
          specStep { arch := a2, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)] } dir =
            some { arch := a3, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)] } ∧
          a3.code = loadWords CODE_BASE slhRoutineWords ∧
          a3.pc = CODE_BASE + 12#64 ∧
          a3.mem = m ∧
          a3.getReg .x1 = HALT_ADDR ∧
          a3.getReg .x5 = safeIdx ∧
          a3.getReg .x6 = mask ∧
          a3.getReg .x10 = IN_BASE := by
      refine ⟨((a2.setReg .x5 safeIdx).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }, ?_,
        by simp [ha2_cd], by simp, by simp [ha2_mem], by simp [ha2_x1], by simp, by simp [ha2_x6], by simp [ha2_x10]⟩
      rw [slh_step_nonbranch _ 2 (by omega) rfl ha2_cd ha2_pc dir hd]
      have hf := hcodeAt a2 2 (by omega) ha2_cd ha2_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      rw [step_AND a2 .x5 .x12 .x6 hf]
      simp [safeIdx, ha2_pc, h84, ha2_x12, ha2_x6, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a4, hs4, ha4_cd, ha4_pc, ha4_mem, ha4_x1, ha4_x5, ha4_x6, ha4_x10⟩ :
        ∃ a4 : MachineState,
          specStep { arch := a3, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)] } dir =
            some { arch := a4, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64)] } ∧
          a4.code = loadWords CODE_BASE slhRoutineWords ∧
          a4.pc = CODE_BASE + 16#64 ∧
          a4.mem = m ∧
          a4.getReg .x1 = HALT_ADDR ∧
          a4.getReg .x5 = (safeIdx <<< 3) ∧
          a4.getReg .x6 = mask ∧
          a4.getReg .x10 = IN_BASE := by
      refine ⟨((a3.setReg .x5 (safeIdx <<< 3)).setPC (CODE_BASE + 16#64)).addCost { alu := 1 }, ?_,
        by simp [ha3_cd], by simp, by simp [ha3_mem], by simp [ha3_x1], by simp, by simp [ha3_x6], by simp [ha3_x10]⟩
      rw [slh_step_nonbranch _ 3 (by omega) rfl ha3_cd ha3_pc dir hd]
      have hf := hcodeAt a3 3 (by omega) ha3_cd ha3_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      rw [step_SLLI a3 .x5 .x5 3#6 hf]
      simp [ha3_pc, h124, ha3_x5, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a5, hs5, ha5_cd, ha5_pc, ha5_mem, ha5_x1, ha5_x5, ha5_x6⟩ :
        ∃ a5 : MachineState,
          specStep { arch := a4, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64)] } dir =
            some { arch := a5, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64)] } ∧
          a5.code = loadWords CODE_BASE slhRoutineWords ∧
          a5.pc = CODE_BASE + 20#64 ∧
          a5.mem = m ∧
          a5.getReg .x1 = HALT_ADDR ∧
          a5.getReg .x5 = addr ∧
          a5.getReg .x6 = mask := by
      refine ⟨((a4.setReg .x5 addr).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }, ?_,
        by simp [ha4_cd], by simp, by simp [ha4_mem], by simp [ha4_x1], by simp, by simp [ha4_x6]⟩
      rw [slh_step_nonbranch _ 4 (by omega) rfl ha4_cd ha4_pc dir hd]
      have hf := hcodeAt a4 4 (by omega) ha4_cd ha4_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      rw [step_ADD a4 .x5 .x10 .x5 hf]
      simp [addr, ha4_pc, h164, ha4_x10, ha4_x5, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a6, hs6, ha6_cd, ha6_pc, ha6_x1, ha6_x6, ha6_x7⟩ :
        ∃ a6 : MachineState,
          specStep { arch := a5, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64)] } dir =
            some { arch := a6, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .memAddrObs addr] } ∧
          a6.code = loadWords CODE_BASE slhRoutineWords ∧
          a6.pc = CODE_BASE + 24#64 ∧
          a6.getReg .x1 = HALT_ADDR ∧
          a6.getReg .x6 = mask ∧
          a6.getReg .x7 = readDword m addr := by
      refine ⟨((a5.setReg .x7 (readDword m addr)).setPC (CODE_BASE + 24#64)).addCost { mem := 1 }, ?_,
        by simp [ha5_cd], by simp, by simp [ha5_x1], by simp [ha5_x6], by simp⟩
      rw [slh_step_nonbranch _ 5 (by omega) rfl ha5_cd ha5_pc dir hd]
      have hf := hcodeAt a5 5 (by omega) ha5_cd ha5_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      have hv : isValidAlignedAddr (a5.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [ha5_x5, hsext0, BitVec.add_zero]; exact haddrValid
      rw [step_LD a5 .x7 .x5 0#12 hf hv]
      simp [ha5_pc, h204, ha5_x5, hsext0, ha5_mem, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a7, hs7, ha7_cd, ha7_pc, ha7_x1, ha7_x10⟩ :
        ∃ a7 : MachineState,
          specStep { arch := a6, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .memAddrObs addr] } dir =
            some { arch := a7, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .memAddrObs addr, .pcObs (CODE_BASE + 24#64)] } ∧
          a7.code = loadWords CODE_BASE slhRoutineWords ∧
          a7.pc = CODE_BASE + 28#64 ∧
          a7.getReg .x1 = HALT_ADDR ∧
          a7.getReg .x10 = (readDword m addr &&& mask) := by
      refine ⟨((a6.setReg .x10 (readDword m addr &&& mask)).setPC (CODE_BASE + 28#64)).addCost { alu := 1 }, ?_,
        by simp [ha6_cd], by simp, by simp [ha6_x1], by simp⟩
      rw [slh_step_nonbranch _ 6 (by omega) rfl ha6_cd ha6_pc dir hd]
      have hf := hcodeAt a6 6 (by omega) ha6_cd ha6_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      rw [step_AND a6 .x10 .x7 .x6 hf]
      simp [ha6_pc, h244, ha6_x7, ha6_x6, instrLeakage, instrMemAddr, slhRoutineInstrs]
    obtain ⟨a8, hs8, ha8_pc, ha8_x10⟩ :
        ∃ a8 : MachineState,
          specStep { arch := a7, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .memAddrObs addr, .pcObs (CODE_BASE + 24#64)] } dir =
            some { arch := a8, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .memAddrObs addr, .pcObs (CODE_BASE + 24#64), .pcObs (CODE_BASE + 28#64)] } ∧
          a8.pc = HALT_ADDR ∧
          a8.getReg .x10 = (readDword m addr &&& mask) := by
      refine ⟨((a7.setReg .x0 (CODE_BASE + 28#64 + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }, ?_,
        by simp, by simp [ha7_x10]⟩
      rw [slh_step_nonbranch _ 7 (by omega) rfl ha7_cd ha7_pc dir hd]
      have hf := hcodeAt a7 7 (by omega) ha7_cd ha7_pc
      dsimp only [slhRoutineInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      have ha : isAlignedPC ((a7.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [ha7_x1, hsext0, BitVec.add_zero, hHaltAnd]; exact hal
      rw [step_JALR a7 .x0 .x1 0#12 hf ha]
      simp [ha7_pc, ha7_x1, hsext0, hHaltAnd, instrLeakage, instrMemAddr, slhRoutineInstrs]
    refine ⟨{ arch := a8, checkpoints := [], trace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64), .pcObs (CODE_BASE + 12#64), .pcObs (CODE_BASE + 16#64), .pcObs (CODE_BASE + 20#64), .memAddrObs addr, .pcObs (CODE_BASE + 24#64), .pcObs (CODE_BASE + 28#64)] }, ?_, ha8_pc, ha8_x10, rfl⟩
    change specStepN (List.replicate 8 dir) (SpecState.ofArch a0) = some _
    simp only [List.replicate_succ, List.replicate_zero, specStepN, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  obtain ⟨t1, ht1, hpc1, hret1, htr1⟩ := hstep1 secRegs1 mem1
  obtain ⟨t2, ht2, hpc2, hret2, htr2⟩ := hstep1 secRegs2 mem2
  have hreadEq : readDword mem1 addr = readDword mem2 addr :=
    readDword_pubMemAgrees hpub haddrPub
  refine ⟨t1, t2, ht1, ht2, hpc1, hpc2, ?_, ?_⟩
  · rw [hret1, hret2, hreadEq]
  · rw [htr1, htr2]

/-! ### Unhardened Spectre v1 Victim & Speculative Leak Witness -/

/-- Unhardened Spectre-v1 bounds-check victim routine (RV64IM):
    branches past the lookup if `idx ≥ len`, then performs a dependent probe
    load `mem[OUT_BASE + mem[IN_BASE + idx * 8] * 8]`. Architecturally safe
    when `idx ≥ len`, but leaks out-of-bounds secrets under branch misprediction! -/
def spectreV1VictimInstrs : List Instr :=
  [ .BGEU .x12 .x11 28#13      -- +0:  if idx ≥ len, branch to +28 (JALR)
  , .SLLI .x5  .x12 3#6        -- +4:  x5 := idx * 8
  , .ADD  .x5  .x10 .x5        -- +8:  x5 := IN_BASE + idx * 8 (OOB under speculation!)
  , .LD   .x6  .x5  0#12       -- +12: x6 := mem[IN_BASE + idx * 8] (secret word!)
  , .SLLI .x6  .x6  3#6        -- +16: x6 := secret * 8
  , .ADD  .x7  .x16 .x6        -- +20: x7 := OUT_BASE + secret * 8
  , .LD   .x8  .x7  0#12       -- +24: probe load -> memAddrObs (OUT_BASE + secret * 8)!
  , .JALR .x0  .x1  0#12       -- +28: return to HALT_ADDR
  ]

def spectreV1VictimWords : List InstWord :=
  spectreV1VictimInstrs.map encode

/-- Initial RV64IM state for `spectreV1VictimWords` with `len = 1`, out-of-bounds
    index `idx = 2`, public word `0` at `IN_BASE`, and secret word `secret` at
    out-of-bounds address `IN_BASE + 16`. -/
def initSpectreVictim (secret : U64) : MachineState :=
  { regs := fun r =>
      match r with
      | .x1  => HALT_ADDR
      | .x10 => IN_BASE
      | .x11 => 1#64
      | .x12 => 2#64
      | .x16 => OUT_BASE
      | _    => 0#64
    mem  := writeDword (fun _ => 0#8) (IN_BASE + 16#64) secret
    code := loadWords CODE_BASE spectreV1VictimWords
    pc   := CODE_BASE
    cost := CostVec.zero }

/-- Adversarial Spectre-v1 directive sequence: mispredict `BGEU` as not-taken
    (speculate into `CODE_BASE + 4` for 6 instructions), execute the transient
    out-of-bounds secret load and dependent probe load, roll back, and return. -/
def spectreV1AttackDirs : List SpecDirective :=
  [ .speculateBranch (CODE_BASE + 4#64) 6
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .stepNormal
  , .rollback
  , .stepNormal
  ]

private theorem spectre_code_at (k : Nat) (hk : k < 8) :
    loadWords CODE_BASE spectreV1VictimWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
      some (encode spectreV1VictimInstrs[k]) := by
  simpa [spectreV1VictimWords] using
    loadWords_map_encode CODE_BASE spectreV1VictimInstrs k hk (by omega)

/-- **Spectre v1 Speculative Leak Witness (`spectre_v1_leak_witness`)**:
    Two runs of the unhardened bounds-checked victim agree on ALL public memory
    (`[IN_BASE, IN_BASE + 8)`) and differ ONLY in the out-of-bounds secret word
    at `IN_BASE + 16` (`1#64` vs `2#64`):
    1. Under normal (non-speculative) execution, both runs halt identically with
       identical architectural trace (zero architectural leak!).
    2. Under `spectreV1AttackDirs` (mispredicting `BGEU`), both runs succeed and
       roll back to `HALT_ADDR`, YET their microarchitectural `SpecLeakageTrace`s
       strictly differ (`t1.trace ≠ t2.trace`), directly leaking the secret via
       `.memAddrObs (OUT_BASE + 8#64)` vs `.memAddrObs (OUT_BASE + 16#64)`! -/
theorem spectre_v1_leak_witness :
    let s1 := SpecState.ofArch (initSpectreVictim 1#64)
    let s2 := SpecState.ofArch (initSpectreVictim 2#64)
    PubMemAgrees 1 s1.arch.mem s2.arch.mem ∧
    (∃ n1 n2,
      specStepN [.stepNormal, .stepNormal] s1 = some n1 ∧
      specStepN [.stepNormal, .stepNormal] s2 = some n2 ∧
      n1.arch.pc = HALT_ADDR ∧ n2.arch.pc = HALT_ADDR ∧
      n1.trace = n2.trace) ∧
    (∃ t1 t2,
      specStepN spectreV1AttackDirs s1 = some t1 ∧
      specStepN spectreV1AttackDirs s2 = some t2 ∧
      t1.arch.pc = HALT_ADDR ∧ t2.arch.pc = HALT_ADDR ∧
      SpecLeakageEvent.memAddrObs (OUT_BASE + 8#64) ∈ t1.trace ∧
      SpecLeakageEvent.memAddrObs (OUT_BASE + 16#64) ∈ t2.trace ∧
      t1.trace ≠ t2.trace) := by
  have hpub : PubMemAgrees 1
      (initSpectreVictim 1#64).mem (initSpectreVictim 2#64).mem := by
    intro a ha
    unfold inPublicArray at ha
    rw [decide_eq_true_eq] at ha
    have hdisj : a.toNat < (IN_BASE + 16#64).toNat := by
      have hib : IN_BASE.toNat = 0x40000000 := rfl
      have h16 : (IN_BASE + 16#64).toNat = 0x40000010 := by decide
      omega
    have hne : ∀ k : Nat, k < 8 → a ≠ (IN_BASE + 16#64) + BitVec.ofNat 64 k := by
      intro k hk heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      have h16 : (IN_BASE + 16#64).toNat = 0x40000010 := by decide
      omega
    have h0 : a ≠ IN_BASE + 16#64 := fun h => by
      have := congrArg BitVec.toNat h; omega
    have h1 := hne 1 (by omega)
    have h2 := hne 2 (by omega)
    have h3 := hne 3 (by omega)
    have h4 := hne 4 (by omega)
    have h5 := hne 5 (by omega)
    have h6 := hne 6 (by omega)
    have h7 := hne 7 (by omega)
    simp [initSpectreVictim, writeDword, writeByte, h0, h1, h2, h3, h4, h5, h6, h7]
  -- Helper lemmas for concrete instruction fetches and decodes
  have hdec0 : decode (encode (.BGEU .x12 .x11 28#13)) = some (.BGEU .x12 .x11 28#13) :=
    decode_encode (.BGEU .x12 .x11 28#13) (show (28#13 : BitVec 13).toNat % 2 = 0 by decide)
  have hdec1 : decode (encode (.SLLI .x5 .x12 3#6)) = some (.SLLI .x5 .x12 3#6) :=
    decode_encode _ trivial
  have hdec2 : decode (encode (.ADD .x5 .x10 .x5)) = some (.ADD .x5 .x10 .x5) :=
    decode_encode _ trivial
  have hdec3 : decode (encode (.LD .x6 .x5 0#12)) = some (.LD .x6 .x5 0#12) :=
    decode_encode _ trivial
  have hdec4 : decode (encode (.SLLI .x6 .x6 3#6)) = some (.SLLI .x6 .x6 3#6) :=
    decode_encode _ trivial
  have hdec5 : decode (encode (.ADD .x7 .x16 .x6)) = some (.ADD .x7 .x16 .x6) :=
    decode_encode _ trivial
  have hdec6 : decode (encode (.LD .x8 .x7 0#12)) = some (.LD .x8 .x7 0#12) :=
    decode_encode _ trivial
  have hdec7 : decode (encode (.JALR .x0 .x1 0#12)) = some (.JALR .x0 .x1 0#12) :=
    decode_encode _ trivial
  have hpc28 : CODE_BASE + BitVec.signExtend 64 28#13 = CODE_BASE + 28#64 := by decide
  have hal28 : isAlignedPC (CODE_BASE + BitVec.signExtend 64 28#13) = true := by decide
  have hal4  : isAlignedPC (CODE_BASE + 4#64) = true := by decide
  have hHaltAnd : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
  have halH  : isAlignedPC HALT_ADDR = true := by decide
  have hsext0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
  have hultF : BitVec.ult (2#64 : U64) 1#64 = false := by decide
  have h2sh3 : (2#64 : U64) <<< 3 = 16#64 := by decide
  have h44 : CODE_BASE + 4#64 + 4#64 = CODE_BASE + 8#64 := by decide
  have h84 : CODE_BASE + 8#64 + 4#64 = CODE_BASE + 12#64 := by decide
  have h124 : CODE_BASE + 12#64 + 4#64 = CODE_BASE + 16#64 := by decide
  have h164 : CODE_BASE + 16#64 + 4#64 = CODE_BASE + 20#64 := by decide
  have h204 : CODE_BASE + 20#64 + 4#64 = CODE_BASE + 24#64 := by decide
  have hvaOob : isValidAlignedAddr (IN_BASE + 16#64) 8 = true := by decide
  have hcodeAt : ∀ (st : MachineState) (k : Nat) (hk : k < 8),
      st.code = loadWords CODE_BASE spectreV1VictimWords →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * k) →
      st.code st.pc = some (encode spectreV1VictimInstrs[k]) := fun st k hk hc hp => by
    rw [hc, hp]; exact spectre_code_at k hk
  -- Normal execution helper
  have hnorm : ∀ sec : U64,
      ∃ n : SpecState,
        specStepN [.stepNormal, .stepNormal] (SpecState.ofArch (initSpectreVictim sec)) = some n ∧
        n.arch.pc = HALT_ADDR ∧
        n.trace = [.pcObs CODE_BASE, .pcObs (CODE_BASE + 28#64)] := by
    intro sec
    have hf0 : (initSpectreVictim sec).code (initSpectreVictim sec).pc =
        some (encode (.BGEU .x12 .x11 28#13)) :=
      hcodeAt (initSpectreVictim sec) 0 (by omega) rfl (by simp [initSpectreVictim])
    simp only [specStepN_cons, specStep, specStepNormal, SpecState.ofArch]
    rw [hf0]; dsimp only
    rw [hdec0]; dsimp only
    rw [step_BGEU (initSpectreVictim sec) .x12 .x11 28#13 hf0 (by decide) (fun _ => hal28)]
    dsimp only [Option.bind]
    have hpcStep : ((initSpectreVictim sec).setPC
        (if !BitVec.ult ((initSpectreVictim sec).getReg .x12) ((initSpectreVictim sec).getReg .x11)
         then (initSpectreVictim sec).pc + BitVec.signExtend 64 28#13
         else (initSpectreVictim sec).pc + 4#64)).addCost { branch := 1 } =
        ((initSpectreVictim sec).setPC (CODE_BASE + 28#64)).addCost { branch := 1 } := by
      simp [initSpectreVictim, MachineState.getReg, hultF]
    rw [hpcStep, specStepN_cons]
    dsimp only [specStep, specStepNormal]
    have hf7 : (((initSpectreVictim sec).setPC (CODE_BASE + 28#64)).addCost { branch := 1 }).code
        (((initSpectreVictim sec).setPC (CODE_BASE + 28#64)).addCost { branch := 1 }).pc =
        some (encode (.JALR .x0 .x1 0#12)) :=
      hcodeAt _ 7 (by omega) rfl rfl
    rw [hf7]; dsimp only
    rw [hdec7]; dsimp only
    rw [step_JALR _ .x0 .x1 0#12 hf7 (by simp [initSpectreVictim, MachineState.getReg, hHaltAnd, halH])]
    dsimp only [Option.bind, specStepN]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [initSpectreVictim, MachineState.getReg, hHaltAnd]
    · simp [initSpectreVictim, instrLeakage, instrMemAddr]
  -- Speculative execution helper parameterized by `sec` with `isValidAlignedAddr (OUT_BASE + (sec <<< 3)) 8 = true`
  have hspec : ∀ sec : U64,
      isValidAlignedAddr (OUT_BASE + (sec <<< 3)) 8 = true →
      ∃ t : SpecState,
        specStepN spectreV1AttackDirs (SpecState.ofArch (initSpectreVictim sec)) = some t ∧
        t.arch.pc = HALT_ADDR ∧
        SpecLeakageEvent.memAddrObs (OUT_BASE + (sec <<< 3)) ∈ t.trace ∧
        t.trace =
          [ .pcObs CODE_BASE
          , .pcObs (CODE_BASE + 4#64)
          , .pcObs (CODE_BASE + 8#64)
          , .pcObs (CODE_BASE + 12#64)
          , .memAddrObs (IN_BASE + 16#64)
          , .pcObs (CODE_BASE + 16#64)
          , .pcObs (CODE_BASE + 20#64)
          , .pcObs (CODE_BASE + 24#64)
          , .memAddrObs (OUT_BASE + (sec <<< 3))
          , .pcObs (CODE_BASE + 28#64) ] := by
    intro sec hvaProbe
    let v0 := initSpectreVictim sec
    have hv0_x1  : v0.getReg .x1  = HALT_ADDR := rfl
    have hv0_x10 : v0.getReg .x10 = IN_BASE   := rfl
    have hv0_x11 : v0.getReg .x11 = 1#64      := rfl
    have hv0_x12 : v0.getReg .x12 = 2#64      := rfl
    have hv0_x16 : v0.getReg .x16 = OUT_BASE  := rfl
    have hv0_pc  : v0.pc          = CODE_BASE := rfl
    have hv0_cd  : v0.code        = loadWords CODE_BASE spectreV1VictimWords := rfl
    have hv0_mem : v0.mem         = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec := rfl
    -- Helper for one transient step when remaining > 0
    have htrans : ∀ (arch saved : MachineState) (rem : Nat) (tr : SpecLeakageTrace)
        (k : Nat) (hk : k < 8) (s' : MachineState),
        rem ≠ 0 →
        arch.code arch.pc = some (encode spectreV1VictimInstrs[k]) →
        decode (encode spectreV1VictimInstrs[k]) = some spectreV1VictimInstrs[k] →
        step arch = some s' →
        specStep { arch := arch, checkpoints := [{ savedArch := saved, remaining := rem }], trace := tr }
          .stepNormal =
        some { arch := s'
               checkpoints := [{ savedArch := saved, remaining := rem - 1 }]
               trace := tr ++ instrLeakage arch spectreV1VictimInstrs[k] } := by
      intro arch saved rem tr k hk s' hne hf hd hs
      have hbeq : (rem == 0) = false := beq_false_of_ne hne
      simp [specStep, specStepNormal, hbeq, hf, hd, hs]
    let tr0 : SpecLeakageTrace := [.pcObs CODE_BASE]
    let tr1 : SpecLeakageTrace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64)]
    let tr2 : SpecLeakageTrace := [.pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)]
    let tr3 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64) ]
    let tr4 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64), .pcObs (CODE_BASE + 16#64) ]
    let tr5 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64), .pcObs (CODE_BASE + 16#64)
      , .pcObs (CODE_BASE + 20#64) ]
    let tr6 : SpecLeakageTrace :=
      [ .pcObs CODE_BASE, .pcObs (CODE_BASE + 4#64), .pcObs (CODE_BASE + 8#64)
      , .pcObs (CODE_BASE + 12#64), .memAddrObs (IN_BASE + 16#64), .pcObs (CODE_BASE + 16#64)
      , .pcObs (CODE_BASE + 20#64), .pcObs (CODE_BASE + 24#64), .memAddrObs (OUT_BASE + (sec <<< 3)) ]
    obtain ⟨savedArch, a0, hstep0, hsav_cd, hsav_pc, hsav_x1, ha0_cd, ha0_pc, ha0_mem, ha0_x10, ha0_x12, ha0_x16⟩ :
        ∃ savedArch a0 : MachineState,
          specStep (SpecState.ofArch v0) (.speculateBranch (CODE_BASE + 4#64) 6) =
            some { arch := a0, checkpoints := [{ savedArch := savedArch, remaining := 6 }], trace := tr0 } ∧
          savedArch.code = loadWords CODE_BASE spectreV1VictimWords ∧
          savedArch.pc = CODE_BASE + 28#64 ∧
          savedArch.getReg .x1 = HALT_ADDR ∧
          a0.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a0.pc = CODE_BASE + 4#64 ∧
          a0.mem = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec ∧
          a0.getReg .x10 = IN_BASE ∧
          a0.getReg .x12 = 2#64 ∧
          a0.getReg .x16 = OUT_BASE := by
      refine ⟨(v0.setPC (CODE_BASE + 28#64)).addCost { branch := 1 }, v0.setPC (CODE_BASE + 4#64), ?_,
        by simp [hv0_cd], by simp, by simp [hv0_x1], by simp [hv0_cd], by simp, by simp [hv0_mem],
        by simp [hv0_x10], by simp [hv0_x12], by simp [hv0_x16]⟩
      have hf0 := hcodeAt v0 0 (by omega) hv0_cd (by simp [hv0_pc])
      dsimp only [spectreV1VictimInstrs, List.getElem_cons_zero] at hf0
      simp only [specStep, SpecState.ofArch, hf0, hdec0, isCondBranch, ↓reduceIte, hal4]
      rw [step_BGEU v0 .x12 .x11 28#13 hf0 (by decide) (fun _ => by simpa [hv0_pc] using hal28)]
      simp [tr0, hv0_x12, hv0_x11, hv0_pc, hultF]
    obtain ⟨a1, hstep1, ha1_cd, ha1_pc, ha1_mem, ha1_x5, ha1_x10, ha1_x16⟩ :
        ∃ a1 : MachineState,
          specStep { arch := a0, checkpoints := [{ savedArch := savedArch, remaining := 6 }], trace := tr0 } .stepNormal =
            some { arch := a1, checkpoints := [{ savedArch := savedArch, remaining := 5 }], trace := tr1 } ∧
          a1.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a1.pc = CODE_BASE + 8#64 ∧
          a1.mem = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec ∧
          a1.getReg .x5 = 16#64 ∧
          a1.getReg .x10 = IN_BASE ∧
          a1.getReg .x16 = OUT_BASE := by
      refine ⟨((a0.setReg .x5 16#64).setPC (CODE_BASE + 8#64)).addCost { alu := 1 }, ?_,
        by simp [ha0_cd], by simp, by simp [ha0_mem], by simp, by simp [ha0_x10], by simp [ha0_x16]⟩
      have hf := hcodeAt a0 1 (by omega) ha0_cd ha0_pc
      have hs : step a0 = some (((a0.setReg .x5 16#64).setPC (CODE_BASE + 8#64)).addCost { alu := 1 }) := by
        rw [step_SLLI a0 .x5 .x12 3#6 hf]
        simp [ha0_pc, h44, ha0_x12, h2sh3]
      have h := htrans a0 savedArch 6 tr0 1 (by omega) _ (by omega) hf hdec1 hs
      simp only [ha0_pc, instrLeakage, instrMemAddr, spectreV1VictimInstrs, List.getElem_cons_succ,
        List.getElem_cons_zero] at h
      exact h
    obtain ⟨a2, hstep2, ha2_cd, ha2_pc, ha2_mem, ha2_x5, ha2_x16⟩ :
        ∃ a2 : MachineState,
          specStep { arch := a1, checkpoints := [{ savedArch := savedArch, remaining := 5 }], trace := tr1 } .stepNormal =
            some { arch := a2, checkpoints := [{ savedArch := savedArch, remaining := 4 }], trace := tr2 } ∧
          a2.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a2.pc = CODE_BASE + 12#64 ∧
          a2.mem = writeDword (fun _ => 0#8) (IN_BASE + 16#64) sec ∧
          a2.getReg .x5 = IN_BASE + 16#64 ∧
          a2.getReg .x16 = OUT_BASE := by
      refine ⟨((a1.setReg .x5 (IN_BASE + 16#64)).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }, ?_,
        by simp [ha1_cd], by simp, by simp [ha1_mem], by simp, by simp [ha1_x16]⟩
      have hf := hcodeAt a1 2 (by omega) ha1_cd ha1_pc
      have hs : step a1 = some (((a1.setReg .x5 (IN_BASE + 16#64)).setPC (CODE_BASE + 12#64)).addCost { alu := 1 }) := by
        rw [step_ADD a1 .x5 .x10 .x5 hf]
        simp [ha1_pc, h84, ha1_x10, ha1_x5]
      have h := htrans a1 savedArch 5 tr1 2 (by omega) _ (by omega) hf hdec2 hs
      simp only [ha1_pc, instrLeakage, instrMemAddr, spectreV1VictimInstrs, List.getElem_cons_succ,
        List.getElem_cons_zero] at h
      exact h
    obtain ⟨a3, hstep3, ha3_cd, ha3_pc, ha3_x6, ha3_x16⟩ :
        ∃ a3 : MachineState,
          specStep { arch := a2, checkpoints := [{ savedArch := savedArch, remaining := 4 }], trace := tr2 } .stepNormal =
            some { arch := a3, checkpoints := [{ savedArch := savedArch, remaining := 3 }], trace := tr3 } ∧
          a3.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a3.pc = CODE_BASE + 16#64 ∧
          a3.getReg .x6 = sec ∧
          a3.getReg .x16 = OUT_BASE := by
      refine ⟨((a2.setReg .x6 sec).setPC (CODE_BASE + 16#64)).addCost { mem := 1 }, ?_,
        by simp [ha2_cd], by simp, by simp, by simp [ha2_x16]⟩
      have hf := hcodeAt a2 3 (by omega) ha2_cd ha2_pc
      have hv : isValidAlignedAddr (a2.getReg .x5 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [ha2_x5, hsext0, BitVec.add_zero]; exact hvaOob
      have hs : step a2 = some (((a2.setReg .x6 sec).setPC (CODE_BASE + 16#64)).addCost { mem := 1 }) := by
        rw [step_LD a2 .x6 .x5 0#12 hf hv]
        simp [ha2_pc, h124, ha2_x5, hsext0, ha2_mem, readDword_writeDword_same]
      have h := htrans a2 savedArch 4 tr2 3 (by omega) _ (by omega) hf hdec3 hs
      simp only [ha2_pc, ha2_x5, hsext0, BitVec.add_zero, instrLeakage, instrMemAddr,
        spectreV1VictimInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    obtain ⟨a4, hstep4, ha4_cd, ha4_pc, ha4_x6, ha4_x16⟩ :
        ∃ a4 : MachineState,
          specStep { arch := a3, checkpoints := [{ savedArch := savedArch, remaining := 3 }], trace := tr3 } .stepNormal =
            some { arch := a4, checkpoints := [{ savedArch := savedArch, remaining := 2 }], trace := tr4 } ∧
          a4.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a4.pc = CODE_BASE + 20#64 ∧
          a4.getReg .x6 = (sec <<< 3) ∧
          a4.getReg .x16 = OUT_BASE := by
      refine ⟨((a3.setReg .x6 (sec <<< 3)).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }, ?_,
        by simp [ha3_cd], by simp, by simp, by simp [ha3_x16]⟩
      have hf := hcodeAt a3 4 (by omega) ha3_cd ha3_pc
      have hs : step a3 = some (((a3.setReg .x6 (sec <<< 3)).setPC (CODE_BASE + 20#64)).addCost { alu := 1 }) := by
        rw [step_SLLI a3 .x6 .x6 3#6 hf]
        simp [ha3_pc, h164, ha3_x6]
      have h := htrans a3 savedArch 3 tr3 4 (by omega) _ (by omega) hf hdec4 hs
      simp only [ha3_pc, instrLeakage, instrMemAddr, spectreV1VictimInstrs, List.getElem_cons_succ,
        List.getElem_cons_zero] at h
      exact h
    obtain ⟨a5, hstep5, ha5_cd, ha5_pc, ha5_x7⟩ :
        ∃ a5 : MachineState,
          specStep { arch := a4, checkpoints := [{ savedArch := savedArch, remaining := 2 }], trace := tr4 } .stepNormal =
            some { arch := a5, checkpoints := [{ savedArch := savedArch, remaining := 1 }], trace := tr5 } ∧
          a5.code = loadWords CODE_BASE spectreV1VictimWords ∧
          a5.pc = CODE_BASE + 24#64 ∧
          a5.getReg .x7 = OUT_BASE + (sec <<< 3) := by
      refine ⟨((a4.setReg .x7 (OUT_BASE + (sec <<< 3))).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }, ?_,
        by simp [ha4_cd], by simp, by simp⟩
      have hf := hcodeAt a4 5 (by omega) ha4_cd ha4_pc
      have hs : step a4 = some (((a4.setReg .x7 (OUT_BASE + (sec <<< 3))).setPC (CODE_BASE + 24#64)).addCost { alu := 1 }) := by
        rw [step_ADD a4 .x7 .x16 .x6 hf]
        simp [ha4_pc, h204, ha4_x16, ha4_x6]
      have h := htrans a4 savedArch 2 tr4 5 (by omega) _ (by omega) hf hdec5 hs
      simp only [ha4_pc, instrLeakage, instrMemAddr, spectreV1VictimInstrs, List.getElem_cons_succ,
        List.getElem_cons_zero] at h
      exact h
    obtain ⟨a6, hstep6⟩ :
        ∃ a6 : MachineState,
          specStep { arch := a5, checkpoints := [{ savedArch := savedArch, remaining := 1 }], trace := tr5 } .stepNormal =
            some { arch := a6, checkpoints := [{ savedArch := savedArch, remaining := 0 }], trace := tr6 } := by
      refine ⟨((a5.setReg .x8 (readDword a5.mem (OUT_BASE + (sec <<< 3)))).setPC (CODE_BASE + 24#64 + 4#64)).addCost { mem := 1 }, ?_⟩
      have hf := hcodeAt a5 6 (by omega) ha5_cd ha5_pc
      have hv : isValidAlignedAddr (a5.getReg .x7 + BitVec.signExtend 64 0#12) 8 = true := by
        rw [ha5_x7, hsext0, BitVec.add_zero]; exact hvaProbe
      have hs : step a5 = some (((a5.setReg .x8 (readDword a5.mem (OUT_BASE + (sec <<< 3)))).setPC (CODE_BASE + 24#64 + 4#64)).addCost { mem := 1 }) := by
        rw [step_LD a5 .x8 .x7 0#12 hf hv]
        simp [ha5_pc, ha5_x7, hsext0]
      have h := htrans a5 savedArch 1 tr5 6 (by omega) _ (by omega) hf hdec6 hs
      simp only [ha5_pc, ha5_x7, hsext0, BitVec.add_zero, instrLeakage, instrMemAddr,
        spectreV1VictimInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at h
      exact h
    have hstep7 : specStep { arch := a6, checkpoints := [{ savedArch := savedArch, remaining := 0 }], trace := tr6 } .rollback =
        some { arch := savedArch, checkpoints := [], trace := tr6 } := rfl
    obtain ⟨aFinal, hstep8, haFin_pc⟩ :
        ∃ aFinal : MachineState,
          specStep { arch := savedArch, checkpoints := [], trace := tr6 } .stepNormal =
            some { arch := aFinal, checkpoints := [], trace := tr6 ++ [.pcObs (CODE_BASE + 28#64)] } ∧
          aFinal.pc = HALT_ADDR := by
      refine ⟨((savedArch.setReg .x0 (CODE_BASE + 28#64 + 4#64)).setPC HALT_ADDR).addCost { branch := 1 }, ?_, by simp⟩
      have hf := hcodeAt savedArch 7 (by omega) hsav_cd hsav_pc
      dsimp only [spectreV1VictimInstrs, List.getElem_cons_succ, List.getElem_cons_zero] at hf
      have ha : isAlignedPC ((savedArch.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hsav_x1, hsext0, BitVec.add_zero, hHaltAnd]; exact halH
      simp only [specStep, specStepNormal, hf, hdec7]
      rw [step_JALR savedArch .x0 .x1 0#12 hf ha]
      simp [hsav_pc, hsav_x1, hsext0, hHaltAnd, instrLeakage, instrMemAddr]
    refine ⟨{ arch := aFinal, checkpoints := [], trace := tr6 ++ [.pcObs (CODE_BASE + 28#64)] }, ?_, haFin_pc, by simp [tr6], rfl⟩
    change specStepN spectreV1AttackDirs (SpecState.ofArch v0) = some _
    simp only [spectreV1AttackDirs, specStepN, hstep0, hstep1, hstep2, hstep3, hstep4, hstep5, hstep6, hstep7, hstep8]
  obtain ⟨n1, hn1, hnpc1, hntr1⟩ := hnorm 1#64
  obtain ⟨n2, hn2, hnpc2, hntr2⟩ := hnorm 2#64
  have h1sh3 : (1#64 : U64) <<< 3 = 8#64 := by decide
  have hvaP1 : isValidAlignedAddr (OUT_BASE + ((1#64 : U64) <<< 3)) 8 = true := by decide
  have hvaP2 : isValidAlignedAddr (OUT_BASE + ((2#64 : U64) <<< 3)) 8 = true := by decide
  obtain ⟨t1, ht1, htpc1, hmem1, htr1⟩ := hspec 1#64 hvaP1
  obtain ⟨t2, ht2, htpc2, hmem2, htr2⟩ := hspec 2#64 hvaP2
  rw [h1sh3] at hmem1 htr1
  rw [h2sh3] at hmem2 htr2
  refine ⟨hpub, ⟨n1, n2, hn1, hn2, hnpc1, hnpc2, hntr1.trans hntr2.symm⟩,
    ⟨t1, t2, ht1, ht2, htpc1, htpc2, hmem1, hmem2, ?_⟩⟩
  rw [htr1, htr2]
  intro hEq
  have h8eq16 : (OUT_BASE + 8#64) = (OUT_BASE + 16#64) := by
    injection hEq with _ h1
    injection h1 with _ h2
    injection h2 with _ h3
    injection h3 with _ h4
    injection h4 with _ h5
    injection h5 with _ h6
    injection h6 with _ h7
    injection h7 with _ h8
    injection h8 with hobs _
    injection hobs
  exact absurd h8eq16 (by decide)

/-! ## Section 2: Instruction-Level `persist_barrier` Crash-Consistency Model -/

/-- Persistent non-volatile memory (NVM / PMEM) surviving sudden power cuts. -/
abbrev PersistentNvm := Word → U64

/-- Volatile CPU cache + write-pending queue sitting above `PersistentNvm`.
    - `view`: latest architectural word value visible to CPU loads/stores.
    - `flushed`: addresses explicitly queued via `flushLine` since the last
      `persistBarrier` (guaranteed to drain to `nvm` upon `persistBarrier`,
      and eligible to drain in ANY order before then). -/
structure VolatileCache where
  view    : Word → U64
  flushed : List Word

/-- Instruction-level persistency operations. -/
inductive PersistOp where
  | store          (addr : Word) (val : U64)
  | flushLine      (addr : Word)
  | persistBarrier
  | powerCut
  deriving DecidableEq, BEq, Repr

/-- Combined volatile-cache + persistent-NVM machine state. -/
structure PersistState where
  cache : VolatileCache
  nvm   : PersistentNvm

/-- Construct a clean post-boot `PersistState` whose cache matches `nvm`. -/
def PersistState.clean (nvm : PersistentNvm) : PersistState :=
  { cache := { view := nvm, flushed := [] }, nvm := nvm }

/-- Update a single word slot in a word-addressed memory map. -/
def writeSlot (m : Word → U64) (addr : Word) (val : U64) : Word → U64 :=
  fun a => if a = addr then val else m a

@[simp]
theorem writeSlot_same (m : Word → U64) (a : Word) (v : U64) :
    writeSlot m a v a = v := by
  simp [writeSlot]

@[simp]
theorem writeSlot_ne (m : Word → U64) {a b : Word} (v : U64) (hne : b ≠ a) :
    writeSlot m a v b = m b := by
  simp [writeSlot, hne]

/-- Drain all addresses in `flushed` from `cache.view` into `nvm`. -/
def drainFlushed (nvm : PersistentNvm) (view : Word → U64) : List Word → PersistentNvm
  | []       => nvm
  | a :: as  => writeSlot (drainFlushed nvm view as) a (view a)

theorem drainFlushed_mem (nvm : PersistentNvm) (view : Word → U64)
    (addrs : List Word) {a : Word} (hin : a ∈ addrs) :
    drainFlushed nvm view addrs a = view a := by
  induction addrs with
  | nil => cases hin
  | cons x xs ih =>
    simp only [drainFlushed]
    by_cases hax : a = x
    · subst hax; simp
    · rw [writeSlot_ne _ _ hax]
      rcases List.mem_cons.mp hin with rfl | hrest
      · exact absurd rfl hax
      · exact ih hrest

theorem drainFlushed_not_mem (nvm : PersistentNvm) (view : Word → U64)
    (addrs : List Word) {a : Word} (hnot : a ∉ addrs) :
    drainFlushed nvm view addrs a = nvm a := by
  induction addrs with
  | nil => rfl
  | cons x xs ih =>
    simp only [drainFlushed]
    have hax : a ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
    rw [writeSlot_ne _ _ hax]
    exact ih (fun h => hnot (List.mem_cons_of_mem _ h))

/-- Nondeterministic hardware transition relation for `PersistOp`:
    - `store addr val`: writes only to `cache.view` (volatile!).
    - `flushLine addr`: enqueues `addr` in `cache.flushed` (still volatile until
      ordered by `persistBarrier`!).
    - `persistBarrier`: durably drains every address in `cache.flushed` into
      `nvm`, clearing `cache.flushed`.
    - `powerCut`: hardware may persist ANY arbitrary subset `evicted : Word → Bool`
      of volatile cache lines in ANY out-of-order subset before power dies, then
      wipes `VolatileCache` and reloads cleanly from the surviving `nvm'`. -/
inductive PersistStep : PersistState → PersistOp → PersistState → Prop
  | store (st : PersistState) (addr : Word) (val : U64) :
      PersistStep st (.store addr val)
        { st with cache := { st.cache with view := writeSlot st.cache.view addr val } }

  | flushLine (st : PersistState) (addr : Word) :
      PersistStep st (.flushLine addr)
        { st with cache := { st.cache with flushed := addr :: st.cache.flushed } }

  | persistBarrier (st : PersistState) :
      PersistStep st .persistBarrier
        { cache := { st.cache with flushed := [] }
          nvm   := drainFlushed st.nvm st.cache.view st.cache.flushed }

  | powerCut (st : PersistState) (evicted : Word → Bool) :
      PersistStep st .powerCut
        (PersistState.clean (fun a => if evicted a then st.cache.view a else st.nvm a))

/-- Multi-step execution relation for a list of `PersistOp` instructions. -/
inductive PersistSteps : PersistState → List PersistOp → PersistState → Prop
  | nil  (st : PersistState) : PersistSteps st [] st
  | cons {s0 s1 s2 : PersistState} {op : PersistOp} {ops : List PersistOp}
      (h1 : PersistStep s0 op s1) (h2 : PersistSteps s1 ops s2) :
      PersistSteps s0 (op :: ops) s2

/-- WAL atomic recovery consistency predicate: after any crash, EITHER the
    commit marker is absent (clean rollback to pre-transaction state), OR the
    commit marker is present AND the full payload is durably persisted in NVM! -/
def WalAtomicConsistent (nvm : PersistentNvm)
    (payloadAddr commitAddr : Word) (newPayload commitMagic : U64) : Prop :=
  nvm commitAddr ≠ commitMagic ∨
  (nvm commitAddr = commitMagic ∧ nvm payloadAddr = newPayload)

/-- Standard write-ahead-log protocol with `flushLine` + `persistBarrier`
    strictly ordering the payload before the commit marker. -/
def walBarrierProtocol (payloadAddr commitAddr : Word) (newPayload commitMagic : U64) :
    List PersistOp :=
  [ .store payloadAddr newPayload
  , .flushLine payloadAddr
  , .persistBarrier
  , .store commitAddr commitMagic
  , .flushLine commitAddr
  , .persistBarrier
  ]

/-- **Write-Ahead-Log Crash Atomicity under `persist_barrier`
    (`persist_barrier_wal_atomic`)**:
    Starting from ANY clean NVM state where `commitAddr` does not yet hold
    `commitMagic` (with `payloadAddr ≠ commitAddr`), executing ANY prefix
    `ops = (walBarrierProtocol ...).take k` (`0 ≤ k ≤ 6`) followed by an
    arbitrary nondeterministic `powerCut` (evicting ANY arbitrary subset of
    volatile cache lines!) ALWAYS recovers to a `WalAtomicConsistent` NVM state
    with ZERO torn writes! -/
theorem persist_barrier_wal_atomic
    (initNvm : PersistentNvm) (payloadAddr commitAddr : Word)
    (newPayload commitMagic : U64)
    (hdisj : payloadAddr ≠ commitAddr)
    (hinitUncommitted : initNvm commitAddr ≠ commitMagic)
    (k : Nat) (stPre stCrash : PersistState)
    (hrun : PersistSteps (PersistState.clean initNvm)
      ((walBarrierProtocol payloadAddr commitAddr newPayload commitMagic).take k) stPre)
    (hcut : PersistStep stPre .powerCut stCrash) :
    WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic := by
  have hcutUnpack : ∃ evicted : Word → Bool,
      stCrash.nvm = fun a => if evicted a then stPre.cache.view a else stPre.nvm a := by
    cases hcut with
    | powerCut ev => exact ⟨ev, rfl⟩
  rcases hcutUnpack with ⟨evicted, hcrashNvm⟩
  -- Helper: either `stPre.cache.view commitAddr ≠ commitMagic ∧ stPre.nvm commitAddr ≠ commitMagic`
  -- (so no eviction can set commitMagic), OR `stPre.nvm payloadAddr = newPayload ∧ stPre.cache.view payloadAddr = newPayload`
  -- (so payload is already durable regardless of eviction!).
  suffices hinv :
      (stPre.cache.view commitAddr ≠ commitMagic ∧ stPre.nvm commitAddr ≠ commitMagic) ∨
      (stPre.nvm payloadAddr = newPayload ∧ stPre.cache.view payloadAddr = newPayload) by
    rw [hcrashNvm]
    rcases hinv with ⟨hcNe, hnNe⟩ | ⟨hnPay, hcPay⟩
    · left
      dsimp only
      cases evicted commitAddr <;> simp [hcNe, hnNe]
    · by_cases hcm : (if evicted commitAddr = true then stPre.cache.view commitAddr else stPre.nvm commitAddr) = commitMagic
      · right
        refine ⟨hcm, ?_⟩
        dsimp only
        cases evicted payloadAddr <;> simp [hnPay, hcPay]
      · left; exact hcm
  -- Analyze the exact prefix length `k` (0, 1, 2, 3, 4, 5, ≥ 6)
  have hneSym : commitAddr ≠ payloadAddr := Ne.symm hdisj
  match k with
  | 0 =>
    simp only [List.take_zero] at hrun
    cases hrun
    exact Or.inl ⟨hinitUncommitted, hinitUncommitted⟩
  | 1 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    cases hrun with | cons h1 hr1 =>
    cases h1; cases hr1
    exact Or.inl ⟨by simp [PersistState.clean, hneSym, hinitUncommitted], hinitUncommitted⟩
  | 2 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    cases hrun with | cons h1 hr1 =>
    cases h1; cases hr1 with | cons h2 hr2 =>
    cases h2; cases hr2
    exact Or.inl ⟨by simp [PersistState.clean, hneSym, hinitUncommitted], hinitUncommitted⟩
  | 3 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    cases hrun with | cons h1 hr1 =>
    cases h1; cases hr1 with | cons h2 hr2 =>
    cases h2; cases hr2 with | cons h3 hr3 =>
    cases h3; cases hr3
    right
    simp [PersistState.clean, drainFlushed]
  | 4 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    cases hrun with | cons h1 hr1 =>
    cases h1; cases hr1 with | cons h2 hr2 =>
    cases h2; cases hr2 with | cons h3 hr3 =>
    cases h3; cases hr3 with | cons h4 hr4 =>
    cases h4; cases hr4
    right
    simp [PersistState.clean, drainFlushed, hdisj]
  | 5 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_zero] at hrun
    cases hrun with | cons h1 hr1 =>
    cases h1; cases hr1 with | cons h2 hr2 =>
    cases h2; cases hr2 with | cons h3 hr3 =>
    cases h3; cases hr3 with | cons h4 hr4 =>
    cases h4; cases hr4 with | cons h5 hr5 =>
    cases h5; cases hr5
    right
    simp [PersistState.clean, drainFlushed, hdisj]
  | k + 6 =>
    simp only [walBarrierProtocol, List.take_succ_cons, List.take_nil] at hrun
    cases hrun with | cons h1 hr1 =>
    cases h1; cases hr1 with | cons h2 hr2 =>
    cases h2; cases hr2 with | cons h3 hr3 =>
    cases h3; cases hr3 with | cons h4 hr4 =>
    cases h4; cases hr4 with | cons h5 hr5 =>
    cases h5; cases hr5 with | cons h6 hr6 =>
    cases h6; cases hr6
    right
    simp [PersistState.clean, drainFlushed, hdisj]

/-- Buggy WAL protocol omitting `persistBarrier` between payload and commit. -/
def walNoBarrierProtocol (payloadAddr commitAddr : Word) (newPayload commitMagic : U64) :
    List PersistOp :=
  [ .store payloadAddr newPayload
  , .flushLine payloadAddr
  , .store commitAddr commitMagic
  , .flushLine commitAddr
  ]

/-- **Torn-Write Counterexample Witness (`wal_no_barrier_torn_write_witness`)**:
    Omitting `persistBarrier` admits an execution where `powerCut` persists the
    commit marker while dropping the payload, strictly violating
    `WalAtomicConsistent`! -/
theorem wal_no_barrier_torn_write_witness :
    let payloadAddr : Word := 0x40000000#64
    let commitAddr  : Word := 0x40000040#64
    let newPayload  : U64  := 0xdeadbeef#64
    let commitMagic : U64  := 0xc0ffee01#64
    let initNvm     : PersistentNvm := fun _ => 0#64
    ∃ stPre stCrash : PersistState,
      PersistSteps (PersistState.clean initNvm)
        (walNoBarrierProtocol payloadAddr commitAddr newPayload commitMagic) stPre ∧
      PersistStep stPre .powerCut stCrash ∧
      stCrash.nvm commitAddr = commitMagic ∧
      stCrash.nvm payloadAddr = 0#64 ∧
      ¬ WalAtomicConsistent stCrash.nvm payloadAddr commitAddr newPayload commitMagic := by
  let payloadAddr : Word := 0x40000000#64
  let commitAddr  : Word := 0x40000040#64
  let newPayload  : U64  := 0xdeadbeef#64
  let commitMagic : U64  := 0xc0ffee01#64
  let initNvm     : PersistentNvm := fun _ => 0#64
  let s0 := PersistState.clean initNvm
  let s1 : PersistState := { s0 with cache := { s0.cache with view := writeSlot s0.cache.view payloadAddr newPayload } }
  let s2 : PersistState := { s1 with cache := { s1.cache with flushed := payloadAddr :: s1.cache.flushed } }
  let s3 : PersistState := { s2 with cache := { s2.cache with view := writeSlot s2.cache.view commitAddr commitMagic } }
  let s4 : PersistState := { s3 with cache := { s3.cache with flushed := commitAddr :: s3.cache.flushed } }
  have h0 : PersistStep s0 (.store payloadAddr newPayload) s1 :=
    PersistStep.store s0 payloadAddr newPayload
  have h1 : PersistStep s1 (.flushLine payloadAddr) s2 :=
    PersistStep.flushLine s1 payloadAddr
  have h2 : PersistStep s2 (.store commitAddr commitMagic) s3 :=
    PersistStep.store s2 commitAddr commitMagic
  have h3 : PersistStep s3 (.flushLine commitAddr) s4 :=
    PersistStep.flushLine s3 commitAddr
  have hsteps : PersistSteps s0
      (walNoBarrierProtocol payloadAddr commitAddr newPayload commitMagic) s4 :=
    .cons h0 (.cons h1 (.cons h2 (.cons h3 (.nil s4))))
  -- Hardware evicts ONLY `commitAddr` before power fails, dropping `payloadAddr`!
  let evicted : Word → Bool := fun a => a == commitAddr
  let sCrash := PersistState.clean (fun a => if evicted a then s4.cache.view a else s4.nvm a)
  have hcut : PersistStep s4 .powerCut sCrash := PersistStep.powerCut s4 evicted
  refine ⟨s4, sCrash, hsteps, hcut, ?_, ?_, ?_⟩
  · simp [sCrash, s4, s3, s2, s1, s0, evicted, PersistState.clean, commitAddr, commitMagic]
  · simp [sCrash, s4, s3, s2, s1, s0, evicted, initNvm, PersistState.clean, payloadAddr, commitAddr]
  · intro hcon
    rcases hcon with hnc | ⟨_, hpay⟩
    · exact hnc (by simp [sCrash, s4, s3, s2, s1, s0, evicted, PersistState.clean, commitAddr, commitMagic])
    · simp [sCrash, s4, s3, s2, s1, s0, evicted, initNvm, PersistState.clean, payloadAddr, commitAddr, newPayload] at hpay

/-! ## Section 3: Remote Attestation `attest(nonce)` Model -/

/-- Cryptographic remote attestation quote binding hardware-measured `kernelId`,
    verified `binHash`, and verifier-supplied freshness `nonce`. -/
structure AttestQuote where
  kernelId  : Nat
  binHash   : Nat
  nonce     : Nat
  signature : Nat
  deriving DecidableEq, BEq, Repr

/-- Hardware TEE / TPM measured-boot state holding immutable boot PCRs and the
    unexportable device attestation signing key. -/
structure TeeState where
  measuredKernelId : Nat
  measuredBinHash  : Nat
  hwSecretKey      : Nat
  deriving DecidableEq, BEq, Repr

/-- Abstract cryptographic attestation signature scheme. -/
structure AttestScheme where
  keyPub : Nat → Nat
  sign   : Nat → Nat → Nat → Nat → Nat
  verify : Nat → Nat → Nat → Nat → Nat → Bool

/-- Correctness of honest quote signing under `AttestScheme`. -/
def AttestScheme.correct (scheme : AttestScheme) : Prop :=
  ∀ sk k b n, scheme.verify (scheme.keyPub sk) k b n (scheme.sign sk k b n) = true

/-- Unforgeability of hardware-bound attestation quotes for `tee`: any quote
    whose signature passes verification under `tee`'s public attestation key MUST
    carry the exact boot-measured `(tee.measuredKernelId, tee.measuredBinHash)`. -/
def UnforgeableQuote (scheme : AttestScheme) (tee : TeeState) : Prop :=
  ∀ q : AttestQuote,
    scheme.verify (scheme.keyPub tee.hwSecretKey) q.kernelId q.binHash q.nonce q.signature = true →
    q.kernelId = tee.measuredKernelId ∧ q.binHash = tee.measuredBinHash

/-- Hardware `attest(nonce)` instruction: signs the immutable measured PCRs
    `(measuredKernelId, measuredBinHash)` together with the verifier's `nonce`. -/
def attest (scheme : AttestScheme) (tee : TeeState) (nonce : Nat) : AttestQuote :=
  { kernelId  := tee.measuredKernelId
    binHash   := tee.measuredBinHash
    nonce     := nonce
    signature := scheme.sign tee.hwSecretKey tee.measuredKernelId tee.measuredBinHash nonce }

/-- Verifier-side attestation check enforcing signature validity, exact nonce
    matching, anti-replay freshness (`nonce ∉ seenNonces`), and exact expected
    `kernelId` and `binHash`. -/
def verifyAttestation (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) : Bool :=
  scheme.verify pubKey q.kernelId q.binHash q.nonce q.signature &&
  (q.nonce == expectedNonce) &&
  !(seenNonces.contains q.nonce) &&
  (q.kernelId == expectedKernel) &&
  (q.binHash == expectedBin)

/-- **Remote Attestation Binding Theorem (`attest_binds_kernel_and_binary`)**:
    Under unforgeable quote verification for a hardware TEE `tee`, any quote `q`
    accepted by `verifyAttestation` for fresh `expectedNonce` guarantees:
    1. Exact binding to `tee`'s measured `kernelId` (`q.kernelId = tee.measuredKernelId = expectedKernel`),
    2. Exact binding to `tee`'s verified `binHash` (`q.binHash = tee.measuredBinHash = expectedBin`),
    3. Exact freshness (`q.nonce = expectedNonce` and `q.nonce ∉ seenNonces`). -/
theorem attest_binds_kernel_and_binary
    (scheme : AttestScheme) (tee : TeeState)
    (hunforge : UnforgeableQuote scheme tee)
    (expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote)
    (hver : verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      expectedKernel expectedBin expectedNonce seenNonces q = true) :
    q.kernelId = tee.measuredKernelId ∧
    q.binHash = tee.measuredBinHash ∧
    tee.measuredKernelId = expectedKernel ∧
    tee.measuredBinHash = expectedBin ∧
    q.nonce = expectedNonce ∧
    q.nonce ∉ seenNonces := by
  unfold verifyAttestation at hver
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨⟨hsig, hnonce⟩, hfresh⟩, hkern⟩, hbin⟩
  have ⟨hmk, hmb⟩ := hunforge q hsig
  refine ⟨hmk, hmb, hmk.symm.trans hkern, hmb.symm.trans hbin, hnonce, ?_⟩
  intro hmem
  have hc := List.contains_iff_mem.mpr hmem
  rw [hc] at hfresh
  cases hfresh

/-- Honest attestation completeness: a genuine `attest(freshNonce)` quote from
    `tee` passes verification whenever `freshNonce ∉ seenNonces`. -/
theorem attest_honest_succeeds
    (scheme : AttestScheme) (hcorr : scheme.correct) (tee : TeeState)
    (freshNonce : Nat) (seenNonces : List Nat) (hfresh : freshNonce ∉ seenNonces) :
    verifyAttestation scheme (scheme.keyPub tee.hwSecretKey)
      tee.measuredKernelId tee.measuredBinHash freshNonce seenNonces
      (attest scheme tee freshNonce) = true := by
  unfold verifyAttestation attest
  simp [hcorr tee.hwSecretKey tee.measuredKernelId tee.measuredBinHash freshNonce, hfresh]

/-- Anti-replay rejection: any quote carrying a previously seen (stale) nonce is
    unconditionally rejected. -/
theorem attest_rejects_stale_nonce
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) (hstale : q.nonce ∈ seenNonces) :
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = false := by
  unfold verifyAttestation
  simp [hstale]

/-- Tampered-binary rejection: any quote whose `binHash` differs from the
    verified `expectedBin` is unconditionally rejected. -/
theorem attest_rejects_tampered_binary
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) (htampered : q.binHash ≠ expectedBin) :
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = false := by
  unfold verifyAttestation
  have hbf : (q.binHash == expectedBin) = false := beq_false_of_ne htampered
  simp [hbf]

/-- Tampered-kernel rejection: any quote whose `kernelId` differs from
    `expectedKernel` is unconditionally rejected. -/
theorem attest_rejects_tampered_kernel
    (scheme : AttestScheme) (pubKey expectedKernel expectedBin expectedNonce : Nat)
    (seenNonces : List Nat) (q : AttestQuote) (htampered : q.kernelId ≠ expectedKernel) :
    verifyAttestation scheme pubKey expectedKernel expectedBin expectedNonce seenNonces q = false := by
  unfold verifyAttestation
  have hbf : (q.kernelId == expectedKernel) = false := beq_false_of_ne htampered
  simp [hbf]

end Wrela.Constitution.SecHw
