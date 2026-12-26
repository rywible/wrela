/-
  WrelaTargets.Isa.CheriRv64: Exact CHERI-RISC-V tagged capability ISA semantics
  extending WrelaCore.Isa.Rv64 with 32-bit custom instruction encoding/decoding,
  monotonic capability derivation, tag-clearing data stores, and proved
  multi-step compartment isolation.
-/

import WrelaCore.Isa.Rv64

namespace WrelaTargets.Isa.CheriRv64

open WrelaCore.Isa.Rv64

/-! ## CHERI Capability Permissions & Tagged Capability Model -/

/-- Architectural CHERI-RISC-V capability permission bitmask.
    Note: `«seal»` and `«unseal»` use French-quote escaping because `seal`/`unseal` are
    Lean 4 keywords; their kernel field names are exact `CapPerms.seal` and `CapPerms.unseal`.
    `«unseal»` is a strictly separate architectural permission bit from `«seal»`. -/
structure CapPerms where
  read     : Bool := false
  write    : Bool := false
  exec     : Bool := false
  loadCap  : Bool := false
  storeCap : Bool := false
  «seal»   : Bool := false
  «unseal» : Bool := false
  deriving DecidableEq, BEq, Repr

/-- Empty permission set (no authority). -/
def CapPerms.empty : CapPerms := {}

/-- Full permission set (all architectural permissions enabled). -/
def CapPerms.all : CapPerms :=
  { read := true, write := true, exec := true,
    loadCap := true, storeCap := true, «seal» := true, «unseal» := true }

/-- Bitwise intersection of two capability permission masks. -/
def CapPerms.and (p q : CapPerms) : CapPerms :=
  { read     := p.read && q.read
    write    := p.write && q.write
    exec     := p.exec && q.exec
    loadCap  := p.loadCap && q.loadCap
    storeCap := p.storeCap && q.storeCap
    «seal»   := p.«seal» && q.«seal»
    «unseal» := p.«unseal» && q.«unseal» }

/-- Decode the low 7 bits of a natural integer mask into `CapPerms`. -/
def CapPerms.ofNat (m : Nat) : CapPerms :=
  { read     := (m % 2 == 1)
    write    := ((m / 2) % 2 == 1)
    exec     := ((m / 4) % 2 == 1)
    loadCap  := ((m / 8) % 2 == 1)
    storeCap := ((m / 16) % 2 == 1)
    «seal»   := ((m / 32) % 2 == 1)
    «unseal» := ((m / 64) % 2 == 1) }

/-- Permission subset ordering (`p ⊆ q`): every permission granted by `p` is also granted by `q`. -/
def CapPerms.sub (p q : CapPerms) : Prop :=
  (p.read = true → q.read = true) ∧
  (p.write = true → q.write = true) ∧
  (p.exec = true → q.exec = true) ∧
  (p.loadCap = true → q.loadCap = true) ∧
  (p.storeCap = true → q.storeCap = true) ∧
  (p.«seal» = true → q.«seal» = true) ∧
  (p.«unseal» = true → q.«unseal» = true)

instance : HasSubset CapPerms := ⟨CapPerms.sub⟩

theorem CapPerms.sub_refl (p : CapPerms) : p ⊆ p :=
  ⟨id, id, id, id, id, id, id⟩

theorem CapPerms.sub_trans {p q r : CapPerms} (hpq : p ⊆ q) (hqr : q ⊆ r) : p ⊆ r :=
  ⟨fun h => hqr.1 (hpq.1 h),
   fun h => hqr.2.1 (hpq.2.1 h),
   fun h => hqr.2.2.1 (hpq.2.2.1 h),
   fun h => hqr.2.2.2.1 (hpq.2.2.2.1 h),
   fun h => hqr.2.2.2.2.1 (hpq.2.2.2.2.1 h),
   fun h => hqr.2.2.2.2.2.1 (hpq.2.2.2.2.2.1 h),
   fun h => hqr.2.2.2.2.2.2 (hpq.2.2.2.2.2.2 h)⟩

theorem CapPerms.and_sub_left (p q : CapPerms) : p.and q ⊆ p :=
  ⟨fun h => ((Bool.and_eq_true _ _).mp h).1,
   fun h => ((Bool.and_eq_true _ _).mp h).1,
   fun h => ((Bool.and_eq_true _ _).mp h).1,
   fun h => ((Bool.and_eq_true _ _).mp h).1,
   fun h => ((Bool.and_eq_true _ _).mp h).1,
   fun h => ((Bool.and_eq_true _ _).mp h).1,
   fun h => ((Bool.and_eq_true _ _).mp h).1⟩

theorem CapPerms.and_sub_right (p q : CapPerms) : p.and q ⊆ q :=
  ⟨fun h => ((Bool.and_eq_true _ _).mp h).2,
   fun h => ((Bool.and_eq_true _ _).mp h).2,
   fun h => ((Bool.and_eq_true _ _).mp h).2,
   fun h => ((Bool.and_eq_true _ _).mp h).2,
   fun h => ((Bool.and_eq_true _ _).mp h).2,
   fun h => ((Bool.and_eq_true _ _).mp h).2,
   fun h => ((Bool.and_eq_true _ _).mp h).2⟩

theorem CapPerms.empty_sub (p : CapPerms) : CapPerms.empty ⊆ p :=
  ⟨fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h,
   fun h => Bool.noConfusion h⟩

/-- Exact CHERI-RISC-V tagged capability descriptor with object-type (`otype`) sealing. -/
structure Capability where
  tag    : Bool := false
  base   : Nat  := 0
  length : Nat  := 0
  addr   : Nat  := 0
  perms  : CapPerms := {}
  otype  : Option Nat := none
  deriving DecidableEq, BEq, Repr

/-- Architectural null capability (hardwired to `c0` / `x0`): untagged, empty bounds, no permissions. -/
def Capability.null : Capability := {}

/-- Upper bound (exclusive) of a capability's authorized address range `[base, base + length)`. -/
def Capability.top (c : Capability) : Nat := c.base + c.length

/-- Architectural 64-bit address-space well-formedness: `base + length ≤ 2^64`. -/
def Capability.wellFormed (c : Capability) : Prop :=
  c.base + c.length ≤ 2 ^ 64

/-- Boolean predicate indicating whether capability `c` is sealed with some `otype`. -/
def Capability.isSealed (c : Capability) : Bool :=
  c.otype.isSome

/-- Advance a capability's cursor address modulo `2^64` (preserving bounds, tag, perms, otype). -/
def Capability.advanceAddr (c : Capability) (delta : Nat) : Capability :=
  { c with addr := (c.addr + delta) % (2 ^ 64) }

/-- 64-bit wrapping effective address with sign-extended 12-bit signed immediate. -/
def cheriEffAddr (baseAddr : Nat) (imm : BitVec 12) : Nat :=
  (BitVec.ofNat 64 baseAddr + BitVec.signExtend 64 imm).toNat

/-- Align any byte address down to its containing 16-byte capability granule (`ea &&& ~15`). -/
def capGranuleBase (ea : Nat) : Nat :=
  (ea / 16) * 16

theorem capGranuleBase_le (ea : Nat) : capGranuleBase ea ≤ ea := by
  unfold capGranuleBase; omega

theorem capGranuleBase_mod_16 (ea : Nat) : capGranuleBase ea % 16 = 0 := by
  unfold capGranuleBase; omega

theorem capGranuleBase_of_mod_16 {ea : Nat} (h : ea % 16 = 0) : capGranuleBase ea = ea := by
  unfold capGranuleBase; omega

theorem capGranuleBase_of_upper_half {ea : Nat} (h : ea % 16 = 8) :
    capGranuleBase ea = ea - 8 := by
  unfold capGranuleBase; omega

/-- Exact equivalence between `capGranuleBase ea` and 64-bit bitmasking `ea &&& ~~~15#64`. -/
theorem capGranuleBase_eq_bitvec_and (ea : Nat) (hlt : ea < 2 ^ 64) :
    capGranuleBase ea = (BitVec.ofNat 64 ea &&& ~~~(15#64)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_and, Nat.testBit_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hmask : (~~~(15#64)).toNat = 2 ^ 64 - 16 := by decide
  rw [hmask]
  unfold capGranuleBase
  have h16 : (ea / 16) * 16 = (ea >>> 4) <<< 4 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [h16, Nat.testBit_shiftLeft]
  by_cases hi4 : i < 4
  · have hge : ¬ (4 ≤ i) := by omega
    have hlt4 : (2 ^ 64 - 16).testBit i = false := by
      match i with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | _ + 4 => omega
    simp [hge, hlt4]
  · have hge4 : 4 ≤ i := by omega
    simp only [hge4, decide_true, Bool.true_and, Nat.testBit_shiftRight,
      Nat.add_sub_cancel' hge4]
    by_cases hi64 : i < 64
    · have hbit : (2 ^ 64 - 16).testBit i = true := by
        have hdecomp : 2 ^ 64 - 16 = (2 ^ 60 - 1) <<< 4 := by decide
        rw [hdecomp, Nat.testBit_shiftLeft]
        simp only [hge4, decide_true, Bool.true_and]
        have hlt60 : i - 4 < 60 := by omega
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hlt60
      rw [hbit, Bool.and_true]
    · have hge64 : 64 ≤ i := by omega
      have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge64
      have hzero : ea.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)
      rw [hzero, Bool.false_and]

/-- Propositional bounds check: `[a, a + size) ⊆ [c.base, c.base + c.length)`
    and architectural 64-bit well-formedness `c.base + c.length ≤ 2^64`. -/
def Capability.inBoundsProp (c : Capability) (a size : Nat) : Prop :=
  c.base ≤ a ∧ a + size ≤ c.base + c.length ∧ c.base + c.length ≤ 2 ^ 64

/-- Computable bounds check for `[a, a + size) ⊆ [c.base, c.base + c.length)` and `wellFormed`. -/
def Capability.inBounds (c : Capability) (a size : Nat) : Bool :=
  decide (c.base ≤ a) && decide (a + size ≤ c.base + c.length) &&
  decide (c.base + c.length ≤ 2 ^ 64)

theorem Capability.inBounds_eq_true (c : Capability) (a size : Nat) :
    c.inBounds a size = true ↔ c.inBoundsProp a size := by
  simp [Capability.inBounds, Capability.inBoundsProp, Bool.and_eq_true, and_assoc]

/-- Construct an untagged integer-carrying capability (e.g. result of `cload`). -/
def Capability.ofInt (v : Nat) : Capability :=
  { Capability.null with addr := v }

@[simp] theorem Capability.null_tag : Capability.null.tag = false := rfl
@[simp] theorem Capability.null_otype : Capability.null.otype = none := rfl
@[simp] theorem Capability.ofInt_tag (v : Nat) : (Capability.ofInt v).tag = false := rfl
@[simp] theorem Capability.ofInt_otype (v : Nat) : (Capability.ofInt v).otype = none := rfl

/-! ## CHERI-RISC-V Instruction Set & 32-Bit Custom Encoding -/

/-- Dedicated CHERI-RISC-V major opcode (`custom-2` = `0x5b`, disjoint from all RV64IM opcodes). -/
def CHERI_OPCODE : BitVec 7 := 0x5b#7

/-- CHERI-RISC-V capability instruction subset (17 architectural instructions, Turing-complete
    with `cjalr`, `cbeq`, integer ALU `cadd`/`csub`/`cslt`/`caddi`, and `cgetddc`/`csetddc`). -/
inductive CheriInstr where
  | csetbounds (rd rs1 rs2 : Reg)
  | candperm   (rd rs1 rs2 : Reg)
  | cseal      (rd rs1 rs2 : Reg)
  | cunseal    (rd rs1 rs2 : Reg)
  | cincoffset (rd rs1 rs2 : Reg)
  | cload      (rd rs1 : Reg) (imm : BitVec 12)
  | cstore     (rs1 rs2 : Reg) (imm : BitVec 12)
  | cloadcap   (rd rs1 : Reg) (imm : BitVec 12)
  | cstorecap  (rs1 rs2 : Reg) (imm : BitVec 12)
  | cclear     (rd : Reg)
  | cjalr      (rd rs1 : Reg)
  | cbeq       (rs1 rs2 : Reg) (imm : BitVec 12)
  | cadd       (rd rs1 rs2 : Reg)
  | csub       (rd rs1 rs2 : Reg)
  | cslt       (rd rs1 rs2 : Reg)
  | caddi      (rd rs1 : Reg) (imm : BitVec 12)
  | cgetddc    (rd : Reg)
  | csetddc    (rs1 : Reg)
  deriving DecidableEq, BEq, Repr

/-- Hardware resource cost vector for CHERI instructions (1 unit on the appropriate axis). -/
def cheriInstrCost : CheriInstr → CostVec
  | .csetbounds .. | .candperm .. | .cseal .. | .cunseal ..
  | .cincoffset .. | .cclear .. | .cadd .. | .csub ..
  | .cslt .. | .caddi .. | .cgetddc .. | .csetddc .. => { alu := 1 }
  | .cload .. | .cstore .. | .cloadcap .. | .cstorecap .. => { mem := 1 }
  | .cjalr .. | .cbeq .. => { branch := 1 }

@[simp]
theorem cheriInstrCost_total (i : CheriInstr) : (cheriInstrCost i).total = 1 := by
  cases i <;> rfl

/-- Bit-exact 32-bit custom encoding for `CheriInstr` under major opcode `0x5b`. -/
def encodeCheri : CheriInstr → InstWord
  | .csetbounds rd rs1 rs2  => encR 0x08#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .candperm   rd rs1 rs2  => encR 0x0d#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .cseal      rd rs1 rs2  => encR 0x0b#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .cunseal    rd rs1 rs2  => encR 0x0c#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .cincoffset rd rs1 rs2  => encR 0x11#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .cadd       rd rs1 rs2  => encR 0x12#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .csub       rd rs1 rs2  => encR 0x13#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .cslt       rd rs1 rs2  => encR 0x14#7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  | .cload      rd rs1 imm  => encI imm rs1 0x1#3 rd CHERI_OPCODE
  | .cloadcap   rd rs1 imm  => encI imm rs1 0x2#3 rd CHERI_OPCODE
  | .cstore     rs1 rs2 imm => encS imm rs2 rs1 0x3#3 CHERI_OPCODE
  | .cstorecap  rs1 rs2 imm => encS imm rs2 rs1 0x4#3 CHERI_OPCODE
  | .cclear     rd          => encR 0x7f#7 .x0 .x0 0x5#3 rd CHERI_OPCODE
  | .cjalr      rd rs1      => encR 0x7e#7 .x0 rs1 0x5#3 rd CHERI_OPCODE
  | .cgetddc    rd          => encR 0x7d#7 .x0 .x0 0x5#3 rd CHERI_OPCODE
  | .csetddc    rs1         => encR 0x7c#7 .x0 rs1 0x5#3 .x0 CHERI_OPCODE
  | .cbeq       rs1 rs2 imm => encS imm rs2 rs1 0x6#3 CHERI_OPCODE
  | .caddi      rd rs1 imm  => encI imm rs1 0x7#3 rd CHERI_OPCODE

private def decodeCheriF3_0 (f7 : Nat) (rd rs1 rs2 : Reg) : Option CheriInstr :=
  if f7 == 0x08 then some (.csetbounds rd rs1 rs2)
  else if f7 == 0x0d then some (.candperm rd rs1 rs2)
  else if f7 == 0x0b then some (.cseal rd rs1 rs2)
  else if f7 == 0x0c then some (.cunseal rd rs1 rs2)
  else if f7 == 0x11 then some (.cincoffset rd rs1 rs2)
  else if f7 == 0x12 then some (.cadd rd rs1 rs2)
  else if f7 == 0x13 then some (.csub rd rs1 rs2)
  else if f7 == 0x14 then some (.cslt rd rs1 rs2)
  else none

/-- Bit-exact 32-bit decoder for `CheriInstr` (zero ignored or reserved bit holes). -/
def decodeCheri (w : InstWord) : Option CheriInstr :=
  let op := (w.extractLsb' 0 7).toNat
  if op == 0x5b then
    let f3 := (w.extractLsb' 12 3).toNat
    if f3 == 0x0 then
      decodeCheriF3_0 (w.extractLsb' 25 7).toNat
        (Reg.ofBitVec5 (w.extractLsb' 7 5))
        (Reg.ofBitVec5 (w.extractLsb' 15 5))
        (Reg.ofBitVec5 (w.extractLsb' 20 5))
    else if f3 == 0x1 then
      some (.cload (Reg.ofBitVec5 (w.extractLsb' 7 5))
                   (Reg.ofBitVec5 (w.extractLsb' 15 5))
                   (w.extractLsb' 20 12))
    else if f3 == 0x2 then
      some (.cloadcap (Reg.ofBitVec5 (w.extractLsb' 7 5))
                      (Reg.ofBitVec5 (w.extractLsb' 15 5))
                      (w.extractLsb' 20 12))
    else if f3 == 0x3 then
      some (.cstore (Reg.ofBitVec5 (w.extractLsb' 15 5))
                    (Reg.ofBitVec5 (w.extractLsb' 20 5))
                    (decodeImmS w))
    else if f3 == 0x4 then
      some (.cstorecap (Reg.ofBitVec5 (w.extractLsb' 15 5))
                       (Reg.ofBitVec5 (w.extractLsb' 20 5))
                       (decodeImmS w))
    else if f3 == 0x5 then
      let f7 := (w.extractLsb' 25 7).toNat
      let rs1 := (w.extractLsb' 15 5).toNat
      let rs2 := (w.extractLsb' 20 5).toNat
      let rd  := (w.extractLsb' 7 5).toNat
      if f7 == 0x7f && rs1 == 0x00 && rs2 == 0x00 then
        some (.cclear (Reg.ofBitVec5 (w.extractLsb' 7 5)))
      else if f7 == 0x7e && rs2 == 0x00 then
        some (.cjalr (Reg.ofBitVec5 (w.extractLsb' 7 5))
                     (Reg.ofBitVec5 (w.extractLsb' 15 5)))
      else if f7 == 0x7d && rs1 == 0x00 && rs2 == 0x00 then
        some (.cgetddc (Reg.ofBitVec5 (w.extractLsb' 7 5)))
      else if f7 == 0x7c && rd == 0x00 && rs2 == 0x00 then
        some (.csetddc (Reg.ofBitVec5 (w.extractLsb' 15 5)))
      else none
    else if f3 == 0x6 then
      some (.cbeq (Reg.ofBitVec5 (w.extractLsb' 15 5))
                  (Reg.ofBitVec5 (w.extractLsb' 20 5))
                  (decodeImmS w))
    else if f3 == 0x7 then
      some (.caddi (Reg.ofBitVec5 (w.extractLsb' 7 5))
                   (Reg.ofBitVec5 (w.extractLsb' 15 5))
                   (w.extractLsb' 20 12))
    else none
  else none

/-! ## Bit-Exact Encode/Decode Round-Trip Proofs -/

private theorem bv_extract_pack {w : Nat} (x lo mid hi s m : Nat)
    (hx : x < 2 ^ w)
    (heq : x = lo + (mid + hi * 2 ^ m) * 2 ^ s)
    (hlo : lo < 2 ^ s) (hmid : mid < 2 ^ m) :
    ((BitVec.ofNat w x).extractLsb' s m).toNat = mid := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hx, heq,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]

private theorem cheri_nat_split_step (n a b : Nat) :
    n / a % b + (n / (a * b)) * b = n / a := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod (n / a) b

private theorem cheri_nat_div_mod_lt (n a b : Nat) (h : n < a * b) :
    n / a % b = n / a := by
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul h

private theorem cheri_extract_encR (funct7 : BitVec 7) (rs2 rs1 : Reg) (funct3 : BitVec 3)
    (rd : Reg) (opcode : BitVec 7) :
    let w := encR funct7 rs2 rs1 funct3 rd opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    w.extractLsb' 25 7 = funct7 := by
  have h1 := opcode.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := funct3.isLt
  have h4 := (Reg.toBitVec5 rs1).isLt
  have h5 := (Reg.toBitVec5 rs2).isLt
  have h6 := funct7.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + funct3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 + funct7.toNat * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 +
       (Reg.toBitVec5 rs2).toNat * 256 + funct7.toNat * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 + funct7.toNat * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat
      ((Reg.toBitVec5 rs2).toNat + funct7.toNat * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat funct7.toNat
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      funct7.toNat 0
      25 7 (by omega) (by omega) (by omega) (by omega)

private theorem cheri_extract_encI (imm : BitVec 12) (rs1 : Reg) (funct3 : BitVec 3)
    (rd : Reg) (opcode : BitVec 7) :
    let w := encI imm rs1 funct3 rd opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 12 = imm := by
  have h1 := opcode.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := funct3.isLt
  have h4 := (Reg.toBitVec5 rs1).isLt
  have h5 := imm.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + funct3.toNat * 32 +
       (Reg.toBitVec5 rs1).toNat * 256 + imm.toNat * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 + imm.toNat * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + imm.toNat * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat imm.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      imm.toNat 0
      20 12 (by omega) (by omega) (by omega) (by omega)

private theorem cheri_extract_encS (imm : BitVec 12) (rs2 rs1 : Reg) (funct3 : BitVec 3)
    (opcode : BitVec 7) :
    let w := encS imm rs2 rs1 funct3 opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    decodeImmS w = imm := by
  have h1 := opcode.isLt
  have h2 := funct3.isLt
  have h3 := (Reg.toBitVec5 rs1).isLt
  have h4 := (Reg.toBitVec5 rs2).isLt
  have h5 := imm.isLt
  have hlo := (imm.extractLsb' 0 5).isLt
  have hhi := (imm.extractLsb' 5 7).isLt
  have ew7 : ((encS imm rs2 rs1 funct3 opcode).extractLsb' 7 5).toNat = (imm.extractLsb' 0 5).toNat :=
    bv_extract_pack _ opcode.toNat (imm.extractLsb' 0 5).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 +
       (Reg.toBitVec5 rs2).toNat * 256 + (imm.extractLsb' 5 7).toNat * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  have ew25 : ((encS imm rs2 rs1 funct3 opcode).extractLsb' 25 7).toNat = (imm.extractLsb' 5 7).toNat :=
    bv_extract_pack _
      (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      (imm.extractLsb' 5 7).toNat 0
      25 7 (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ 0 opcode.toNat
      ((imm.extractLsb' 0 5).toNat + funct3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 + (imm.extractLsb' 5 7).toNat * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 + (imm.extractLsb' 5 7).toNat * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat ((Reg.toBitVec5 rs2).toNat + (imm.extractLsb' 5 7).toNat * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat (imm.extractLsb' 5 7).toNat
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    unfold decodeImmS
    rw [BitVec.toNat_ofNat, ew7, ew25]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_one, cheri_nat_div_mod_lt imm.toNat 32 128 (by omega)]
    have hsplit : imm.toNat % 32 + (imm.toNat / 32) * 32 = imm.toNat := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
    rw [hsplit, Nat.mod_eq_of_lt (by omega)]

private theorem cheri_nat_reassemble_R (n : Nat) (h : n < 2 ^ 32) :
    (n / 1 % 128 +
     n / 128 % 32 * 128 +
     n / 4096 % 8 * 4096 +
     n / 32768 % 32 * 32768 +
     n / 1048576 % 32 * 1048576 +
     n / 33554432 % 128 * 33554432) % 2 ^ 32 = n := by
  have s5 := cheri_nat_div_mod_lt n 33554432 128 (by omega)
  have s4 := cheri_nat_split_step n 1048576 32
  have s3 := cheri_nat_split_step n 32768 32
  have s2 := cheri_nat_split_step n 4096 8
  have s1 := cheri_nat_split_step n 128 32
  have s0 : n / 1 % 128 + n / 128 * 128 = n := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n 128
  have hsum :
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
      n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
      n / 33554432 % 128 * 33554432 = n := by
    rw [s5]
    calc
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          n / 33554432 * 33554432
        = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 +
          (n / 1048576 % 32 + n / (1048576 * 32) * 32) * 1048576 := by omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          (n / 32768 % 32 + n / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 +
          (n / 4096 % 8 + n / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = n / 1 % 128 + (n / 128 % 32 + n / (128 * 32) * 32) * 128 := by rw [s2]; omega
      _ = n := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt h]

private theorem cheri_reconstruct_encR (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hf7 : (w.extractLsb' 25 7).toNat = f7.toNat) :
    encR f7 (Reg.ofBitVec5 (w.extractLsb' 20 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encR
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      Reg.toBitVec5_ofBitVec5, ← hop, ← hf3, ← hf7]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact cheri_nat_reassemble_R w.toNat w.isLt

private theorem cheri_reconstruct_encR_clear (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hrs2 : (w.extractLsb' 20 5).toNat = 0)
    (hf7 : (w.extractLsb' 25 7).toNat = f7.toNat) :
    encR f7 .x0 .x0 f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  have h1 : Reg.ofBitVec5 (w.extractLsb' 15 5) = .x0 := by
    unfold Reg.ofBitVec5; rw [hrs1]; rfl
  have h2 : Reg.ofBitVec5 (w.extractLsb' 20 5) = .x0 := by
    unfold Reg.ofBitVec5; rw [hrs2]; rfl
  have hrec := cheri_reconstruct_encR w f7 f3 op hop hf3 hf7
  rwa [h1, h2] at hrec

private theorem cheri_reconstruct_encI (w : InstWord) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat) :
    encI (w.extractLsb' 20 12) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encI
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5, ← hop, ← hf3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s4 := cheri_nat_div_mod_lt w.toNat 1048576 4096 (by omega)
  have s3 := cheri_nat_split_step w.toNat 32768 32
  have s2 := cheri_nat_split_step w.toNat 4096 8
  have s1 := cheri_nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 4096 * 1048576 = w.toNat := by
    rw [s4]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 * 1048576
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem cheri_reconstruct_encS (w : InstWord) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat) :
    encS (decodeImmS w) (Reg.ofBitVec5 (w.extractLsb' 20 5))
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) f3 op = w := by
  have hlo := (w.extractLsb' 7 5).isLt
  have hhi := (w.extractLsb' 25 7).isLt
  have h05 : ((decodeImmS w).extractLsb' 0 5).toNat = (w.extractLsb' 7 5).toNat :=
    bv_extract_pack _ 0 (w.extractLsb' 7 5).toNat (w.extractLsb' 25 7).toNat
      0 5 (by omega) (by omega) (by omega) (by omega)
  have h57 : ((decodeImmS w).extractLsb' 5 7).toNat = (w.extractLsb' 25 7).toNat :=
    bv_extract_pack _ (w.extractLsb' 7 5).toNat (w.extractLsb' 25 7).toNat 0
      5 7 (by omega) (by omega) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  unfold encS
  dsimp only
  rw [BitVec.toNat_ofNat, h05, h57, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      ← hop, ← hf3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact cheri_nat_reassemble_R w.toNat w.isLt

private theorem cheri_reconstruct_encR_rs2zero (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hrs2 : (w.extractLsb' 20 5).toNat = 0)
    (hf7 : (w.extractLsb' 25 7).toNat = f7.toNat) :
    encR f7 .x0 (Reg.ofBitVec5 (w.extractLsb' 15 5)) f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  have h2 : Reg.ofBitVec5 (w.extractLsb' 20 5) = .x0 := by
    unfold Reg.ofBitVec5; rw [hrs2]; rfl
  have hrec := cheri_reconstruct_encR w f7 f3 op hop hf3 hf7
  rwa [h2] at hrec

private theorem cheri_reconstruct_encR_setddc (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hrd : (w.extractLsb' 7 5).toNat = 0)
    (hrs2 : (w.extractLsb' 20 5).toNat = 0)
    (hf7 : (w.extractLsb' 25 7).toNat = f7.toNat) :
    encR f7 .x0 (Reg.ofBitVec5 (w.extractLsb' 15 5)) f3 .x0 op = w := by
  have h0 : Reg.ofBitVec5 (w.extractLsb' 7 5) = .x0 := by
    unfold Reg.ofBitVec5; rw [hrd]; rfl
  have h2 : Reg.ofBitVec5 (w.extractLsb' 20 5) = .x0 := by
    unfold Reg.ofBitVec5; rw [hrs2]; rfl
  have hrec := cheri_reconstruct_encR w f7 f3 op hop hf3 hf7
  rwa [h0, h2] at hrec

private theorem decodeCheri_encR_f3_0 (f7 : BitVec 7) (rs2 rs1 rd : Reg) :
    decodeCheri (encR f7 rs2 rs1 0x0#3 rd CHERI_OPCODE) =
      decodeCheriF3_0 f7.toNat rd rs1 rs2 := by
  have h := cheri_extract_encR f7 rs2 rs1 0x0#3 rd CHERI_OPCODE
  unfold decodeCheri
  dsimp only
  rw [h.1, h.2.2.1, h.2.2.2.2.2, h.2.1, h.2.2.2.1, h.2.2.2.2.1,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
  rfl

/-- Round-trip theorem: decoding any encoded `CheriInstr` recovers the exact instruction. -/
theorem decodeCheri_encodeCheri (i : CheriInstr) : decodeCheri (encodeCheri i) = some i := by
  cases i with
  | csetbounds rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | candperm rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | cseal rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | cunseal rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | cincoffset rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | cadd rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | csub rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | cslt rd rs1 rs2 =>
    rw [encodeCheri, decodeCheri_encR_f3_0]; rfl
  | cload rd rs1 imm =>
    have h := cheri_extract_encI imm rs1 0x1#3 rd CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | cloadcap rd rs1 imm =>
    have h := cheri_extract_encI imm rs1 0x2#3 rd CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | cstore rs1 rs2 imm =>
    have h := cheri_extract_encS imm rs2 rs1 0x3#3 CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | cstorecap rs1 rs2 imm =>
    have h := cheri_extract_encS imm rs2 rs1 0x4#3 CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | cclear rd =>
    have h := cheri_extract_encR 0x7f#7 .x0 .x0 0x5#3 rd CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.1, Reg.ofBitVec5_toBitVec5]
    rfl
  | cjalr rd rs1 =>
    have h := cheri_extract_encR 0x7e#7 .x0 rs1 0x5#3 rd CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1, h.2.1, h.2.2.2.1,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | cgetddc rd =>
    have h := cheri_extract_encR 0x7d#7 .x0 .x0 0x5#3 rd CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.1, Reg.ofBitVec5_toBitVec5]
    rfl
  | csetddc rs1 =>
    have h := cheri_extract_encR 0x7c#7 .x0 rs1 0x5#3 .x0 CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.2.2.2.2, h.2.1, h.2.2.2.2.1, h.2.2.2.1, Reg.ofBitVec5_toBitVec5 rs1]
    rfl
  | cbeq rs1 rs2 imm =>
    have h := cheri_extract_encS imm rs2 rs1 0x6#3 CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl
  | caddi rd rs1 imm =>
    have h := cheri_extract_encI imm rs1 0x7#3 rd CHERI_OPCODE
    unfold encodeCheri decodeCheri
    dsimp only
    rw [h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]
    rfl

private theorem cheri_of_ite_nat {a b : Nat} {t e : Option CheriInstr} {w : InstWord}
    {i : CheriInstr}
    (ht : a = b → t = some i → encodeCheri i = w)
    (he : e = some i → encodeCheri i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodeCheri i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

/-- Converse round-trip theorem: every 32-bit word accepted by `decodeCheri` re-encodes
    bit-for-bit identically, proving zero ignored or reserved bit holes. -/
theorem encodeCheri_decodeCheri {w : InstWord} {i : CheriInstr}
    (h : decodeCheri w = some i) : encodeCheri i = w := by
  revert h
  unfold decodeCheri
  dsimp only
  apply cheri_of_ite_nat (fun hop => by
    apply cheri_of_ite_nat (fun hf3 => by
      unfold decodeCheriF3_0
      repeat (first
        | apply cheri_of_ite_nat (fun hf7 h => by
            cases h
            exact cheri_reconstruct_encR w _ 0x0#3 CHERI_OPCODE hop hf3 hf7)
        | (intro h; cases h)))
    apply cheri_of_ite_nat (fun hf3 h => by
      cases h; exact cheri_reconstruct_encI w 0x1#3 CHERI_OPCODE hop hf3)
    apply cheri_of_ite_nat (fun hf3 h => by
      cases h; exact cheri_reconstruct_encI w 0x2#3 CHERI_OPCODE hop hf3)
    apply cheri_of_ite_nat (fun hf3 h => by
      cases h; exact cheri_reconstruct_encS w 0x3#3 CHERI_OPCODE hop hf3)
    apply cheri_of_ite_nat (fun hf3 h => by
      cases h; exact cheri_reconstruct_encS w 0x4#3 CHERI_OPCODE hop hf3)
    apply cheri_of_ite_nat (fun hf3 h => by
      cases hc1 : ((w.extractLsb' 25 7).toNat == 0x7f &&
                   (w.extractLsb' 15 5).toNat == 0x00 &&
                   (w.extractLsb' 20 5).toNat == 0x00) with
      | true =>
        simp only [hc1, ↓reduceIte] at h; cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc1
        exact cheri_reconstruct_encR_clear w 0x7f#7 0x5#3 CHERI_OPCODE
          hop hf3 hc1.1.2 hc1.2 hc1.1.1
      | false =>
        simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
        cases hc2 : ((w.extractLsb' 25 7).toNat == 0x7e &&
                     (w.extractLsb' 20 5).toNat == 0x00) with
        | true =>
          simp only [hc2, ↓reduceIte] at h; cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
          exact cheri_reconstruct_encR_rs2zero w 0x7e#7 0x5#3 CHERI_OPCODE
            hop hf3 hc2.2 hc2.1
        | false =>
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
          cases hc3 : ((w.extractLsb' 25 7).toNat == 0x7d &&
                       (w.extractLsb' 15 5).toNat == 0x00 &&
                       (w.extractLsb' 20 5).toNat == 0x00) with
          | true =>
            simp only [hc3, ↓reduceIte] at h; cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc3
            exact cheri_reconstruct_encR_clear w 0x7d#7 0x5#3 CHERI_OPCODE
              hop hf3 hc3.1.2 hc3.2 hc3.1.1
          | false =>
            simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h
            cases hc4 : ((w.extractLsb' 25 7).toNat == 0x7c &&
                         (w.extractLsb' 7 5).toNat == 0x00 &&
                         (w.extractLsb' 20 5).toNat == 0x00) with
            | true =>
              simp only [hc4, ↓reduceIte] at h; cases h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc4
              exact cheri_reconstruct_encR_setddc w 0x7c#7 0x5#3 CHERI_OPCODE
                hop hf3 hc4.1.2 hc4.2 hc4.1.1
            | false =>
              simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h
              cases h)
    apply cheri_of_ite_nat (fun hf3 h => by
      cases h; exact cheri_reconstruct_encS w 0x6#3 CHERI_OPCODE hop hf3)
    apply cheri_of_ite_nat (fun hf3 h => by
      cases h; exact cheri_reconstruct_encI w 0x7#3 CHERI_OPCODE hop hf3)
    intro h; cases h)
  intro h; cases h

/-- CHERI custom opcode `0x5b` is strictly disjoint from all standard RV64IM opcodes. -/
theorem rv64_decode_encodeCheri_none (i : CheriInstr) :
    WrelaCore.Isa.Rv64.decode (encodeCheri i) = none := by
  have hop : ((encodeCheri i).extractLsb' 0 7).toNat = 0x5b := by
    cases i with
    | csetbounds rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x08#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | candperm rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x0d#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | cseal rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x0b#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | cunseal rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x0c#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | cincoffset rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x11#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | cadd rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x12#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | csub rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x13#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | cslt rd rs1 rs2 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x14#7 rs2 rs1 0x0#3 rd CHERI_OPCODE).1]; rfl
    | cload rd rs1 imm =>
      unfold encodeCheri; rw [(cheri_extract_encI imm rs1 0x1#3 rd CHERI_OPCODE).1]; rfl
    | cloadcap rd rs1 imm =>
      unfold encodeCheri; rw [(cheri_extract_encI imm rs1 0x2#3 rd CHERI_OPCODE).1]; rfl
    | cstore rs1 rs2 imm =>
      unfold encodeCheri; rw [(cheri_extract_encS imm rs2 rs1 0x3#3 CHERI_OPCODE).1]; rfl
    | cstorecap rs1 rs2 imm =>
      unfold encodeCheri; rw [(cheri_extract_encS imm rs2 rs1 0x4#3 CHERI_OPCODE).1]; rfl
    | cclear rd =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x7f#7 .x0 .x0 0x5#3 rd CHERI_OPCODE).1]; rfl
    | cjalr rd rs1 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x7e#7 .x0 rs1 0x5#3 rd CHERI_OPCODE).1]; rfl
    | cgetddc rd =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x7d#7 .x0 .x0 0x5#3 rd CHERI_OPCODE).1]; rfl
    | csetddc rs1 =>
      unfold encodeCheri; rw [(cheri_extract_encR 0x7c#7 .x0 rs1 0x5#3 .x0 CHERI_OPCODE).1]; rfl
    | cbeq rs1 rs2 imm =>
      unfold encodeCheri; rw [(cheri_extract_encS imm rs2 rs1 0x6#3 CHERI_OPCODE).1]; rfl
    | caddi rd rs1 imm =>
      unfold encodeCheri; rw [(cheri_extract_encI imm rs1 0x7#3 rd CHERI_OPCODE).1]; rfl
  unfold WrelaCore.Isa.Rv64.decode
  dsimp only
  rw [hop]
  rfl

/-! ## 16-Byte Granule Tagged Capability Memory & Architectural CHERI State -/

/-- One 8-byte aligned memory word cell. Capability metadata and tags live at
    16-byte aligned granule base addresses (`capGranuleBase a = a &&& ~15`). -/
structure MemCell where
  data : Word := 0#64
  cap  : Capability := Capability.null
  deriving DecidableEq, BEq, Repr

/-- Tagged CHERI memory mapping 8-byte aligned byte addresses to tagged cells. -/
abbrev CheriMem := Nat → MemCell

/-- Metadata upper 64-bit word stored in the high 8 bytes of a 16-byte capability granule. -/
def capMetaWord (c : Capability) : Word :=
  BitVec.ofNat 64 c.length

/-- Write 64-bit integer data to 8-byte aligned address `ea`, unconditionally clearing
    the capability tag of the containing 16-byte capability granule (`capGranuleBase ea`)
    whether `ea` targets the lower half (`ea % 16 = 0`) or upper half (`ea % 16 = 8`). -/
def writeDataCell (m : CheriMem) (ea : Nat) (v : Word) : CheriMem :=
  let g := capGranuleBase ea
  fun a =>
    { data := if a = ea then v else (m a).data
      cap  := if a = g then { (m a).cap with tag := false } else (m a).cap }

/-- Write a 16-byte capability value to 16-byte aligned granule `[ea, ea + 16)`,
    storing address + tagged capability at `ea` and metadata at `ea + 8`. -/
def writeCapCell (m : CheriMem) (ea : Nat) (c : Capability) : CheriMem :=
  fun a =>
    if a = ea then
      { data := BitVec.ofNat 64 c.addr, cap := c }
    else if a = ea + 8 then
      { data := capMetaWord c, cap := { (m (ea + 8)).cap with tag := false } }
    else
      m a

@[simp]
theorem writeDataCell_granule_cap_tag (m : CheriMem) (ea : Nat) (v : Word) :
    (writeDataCell m ea v (capGranuleBase ea)).cap.tag = false := by
  simp [writeDataCell]

@[simp]
theorem writeDataCell_data_same (m : CheriMem) (ea : Nat) (v : Word) :
    (writeDataCell m ea v ea).data = v := by
  simp [writeDataCell]

theorem writeDataCell_ne (m : CheriMem) (ea a : Nat) (v : Word)
    (hne : a ≠ ea) (hng : a ≠ capGranuleBase ea) :
    writeDataCell m ea v a = m a := by
  simp [writeDataCell, hne, hng]

@[simp]
theorem writeCapCell_same (m : CheriMem) (ea : Nat) (c : Capability) :
    writeCapCell m ea c ea = { data := BitVec.ofNat 64 c.addr, cap := c } := by
  simp [writeCapCell]

theorem writeCapCell_hi (m : CheriMem) (ea : Nat) (c : Capability) :
    writeCapCell m ea c (ea + 8) =
      { data := capMetaWord c, cap := { (m (ea + 8)).cap with tag := false } } := by
  simp [writeCapCell]

theorem writeCapCell_ne (m : CheriMem) (ea a : Nat) (c : Capability)
    (hne1 : a ≠ ea) (hne2 : a ≠ ea + 8) :
    writeCapCell m ea c a = m a := by
  simp [writeCapCell, hne1, hne2]

/-- Complete deterministic CHERI-RISC-V architectural machine state with Program Counter
    Capability (`pcc`) enforcing code-fetch bounds, tag, unsealed status, and `exec` permission,
    and Default Data Capability (`ddc`). -/
structure CheriState where
  regs : Reg → Capability
  mem  : CheriMem
  code : Word → Option InstWord
  pcc  : Capability
  ddc  : Capability := Capability.null
  cost : CostVec

/-- Read a capability register (`x0` / `c0` is hardwired to `Capability.null`). -/
def CheriState.getCap (s : CheriState) (r : Reg) : Capability :=
  if r = .x0 then Capability.null else s.regs r

/-- Write a capability register (writes to `x0` / `c0` are ignored). -/
def CheriState.setCap (s : CheriState) (r : Reg) (c : Capability) : CheriState :=
  if r = .x0 then s
  else { s with regs := fun r' => if r' = r then c else s.regs r' }

/-- Update Program Counter Capability (`pcc`). -/
def CheriState.setPCC (s : CheriState) (pcc' : Capability) : CheriState :=
  { s with pcc := pcc' }

/-- Update Default Data Capability (`ddc`). -/
def CheriState.setDDC (s : CheriState) (ddc' : Capability) : CheriState :=
  { s with ddc := ddc' }

/-- Update tagged memory. -/
def CheriState.setMem (s : CheriState) (m' : CheriMem) : CheriState :=
  { s with mem := m' }

/-- Accumulate instruction resource cost. -/
def CheriState.addCost (s : CheriState) (c : CostVec) : CheriState :=
  { s with cost := s.cost + c }

@[simp] theorem CheriState.getCap_x0 (s : CheriState) : s.getCap .x0 = Capability.null := rfl
@[simp] theorem CheriState.setCap_x0 (s : CheriState) (c : Capability) : s.setCap .x0 c = s := rfl

@[simp]
theorem CheriState.getCap_setCap_same (s : CheriState) (r : Reg) (c : Capability) (hr : r ≠ .x0) :
    (s.setCap r c).getCap r = c := by
  simp [CheriState.setCap, CheriState.getCap, hr]

@[simp]
theorem CheriState.getCap_setCap_ne (s : CheriState) (r r' : Reg) (c : Capability) (hne : r' ≠ r) :
    (s.setCap r c).getCap r' = s.getCap r' := by
  unfold CheriState.setCap CheriState.getCap
  by_cases hr : r = .x0
  · simp [hr]
  · simp [hr, hne]

@[simp] theorem CheriState.mem_setCap (s : CheriState) (r : Reg) (c : Capability) :
    (s.setCap r c).mem = s.mem := by
  unfold CheriState.setCap; split <;> rfl

@[simp] theorem CheriState.pcc_setCap (s : CheriState) (r : Reg) (c : Capability) :
    (s.setCap r c).pcc = s.pcc := by
  unfold CheriState.setCap; split <;> rfl

@[simp] theorem CheriState.ddc_setCap (s : CheriState) (r : Reg) (c : Capability) :
    (s.setCap r c).ddc = s.ddc := by
  unfold CheriState.setCap; split <;> rfl

@[simp] theorem CheriState.cost_setCap (s : CheriState) (r : Reg) (c : Capability) :
    (s.setCap r c).cost = s.cost := by
  unfold CheriState.setCap; split <;> rfl

@[simp] theorem CheriState.code_setCap (s : CheriState) (r : Reg) (c : Capability) :
    (s.setCap r c).code = s.code := by
  unfold CheriState.setCap; split <;> rfl

@[simp] theorem CheriState.getCap_setPCC (s : CheriState) (p : Capability) (r : Reg) :
    (s.setPCC p).getCap r = s.getCap r := rfl
@[simp] theorem CheriState.pcc_setPCC (s : CheriState) (p : Capability) : (s.setPCC p).pcc = p := rfl
@[simp] theorem CheriState.ddc_setPCC (s : CheriState) (p : Capability) : (s.setPCC p).ddc = s.ddc := rfl
@[simp] theorem CheriState.mem_setPCC (s : CheriState) (p : Capability) : (s.setPCC p).mem = s.mem := rfl
@[simp] theorem CheriState.cost_setPCC (s : CheriState) (p : Capability) : (s.setPCC p).cost = s.cost := rfl
@[simp] theorem CheriState.code_setPCC (s : CheriState) (p : Capability) : (s.setPCC p).code = s.code := rfl

@[simp] theorem CheriState.getCap_setDDC (s : CheriState) (d : Capability) (r : Reg) :
    (s.setDDC d).getCap r = s.getCap r := rfl
@[simp] theorem CheriState.pcc_setDDC (s : CheriState) (d : Capability) : (s.setDDC d).pcc = s.pcc := rfl
@[simp] theorem CheriState.ddc_setDDC (s : CheriState) (d : Capability) : (s.setDDC d).ddc = d := rfl
@[simp] theorem CheriState.mem_setDDC (s : CheriState) (d : Capability) : (s.setDDC d).mem = s.mem := rfl
@[simp] theorem CheriState.cost_setDDC (s : CheriState) (d : Capability) : (s.setDDC d).cost = s.cost := rfl
@[simp] theorem CheriState.code_setDDC (s : CheriState) (d : Capability) : (s.setDDC d).code = s.code := rfl

@[simp] theorem CheriState.getCap_addCost (s : CheriState) (c : CostVec) (r : Reg) :
    (s.addCost c).getCap r = s.getCap r := rfl
@[simp] theorem CheriState.pcc_addCost (s : CheriState) (c : CostVec) : (s.addCost c).pcc = s.pcc := rfl
@[simp] theorem CheriState.ddc_addCost (s : CheriState) (c : CostVec) : (s.addCost c).ddc = s.ddc := rfl
@[simp] theorem CheriState.mem_addCost (s : CheriState) (c : CostVec) : (s.addCost c).mem = s.mem := rfl
@[simp] theorem CheriState.cost_addCost (s : CheriState) (c : CostVec) : (s.addCost c).cost = s.cost + c := rfl
@[simp] theorem CheriState.code_addCost (s : CheriState) (c : CostVec) : (s.addCost c).code = s.code := rfl

@[simp] theorem CheriState.getCap_setMem (s : CheriState) (m : CheriMem) (r : Reg) :
    (s.setMem m).getCap r = s.getCap r := rfl
@[simp] theorem CheriState.pcc_setMem (s : CheriState) (m : CheriMem) : (s.setMem m).pcc = s.pcc := rfl
@[simp] theorem CheriState.ddc_setMem (s : CheriState) (m : CheriMem) : (s.setMem m).ddc = s.ddc := rfl
@[simp] theorem CheriState.mem_setMem (s : CheriState) (m : CheriMem) : (s.setMem m).mem = m := rfl
@[simp] theorem CheriState.cost_setMem (s : CheriState) (m : CheriMem) : (s.setMem m).cost = s.cost := rfl
@[simp] theorem CheriState.code_setMem (s : CheriState) (m : CheriMem) : (s.setMem m).code = s.code := rfl

/-! ## Deterministic CHERI Execution (`stepCheri`, `fetchStepCheri`, `execCheri`) -/

/-- Execute one CHERI-RISC-V instruction deterministically.
    Returns `none` on any architectural capability violation: untagged dereference,
    sealed capability misuse, cross-otype unseal, missing `seal`/`unseal`/`read`/`write`/
    `storeCap` permission, out-of-bounds or non-well-formed (`base + length > 2^64`) access,
    or 8-byte data / 16-byte capability granule misalignment. -/
def stepCheri (s : CheriState) (i : CheriInstr) : Option CheriState :=
  let pcc4 := s.pcc.advanceAddr 4
  match i with
  | .csetbounds rd rs1 rs2 =>
    let cs1 := s.getCap rs1
    let reqLen := (s.getCap rs2).addr
    if cs1.tag && cs1.otype.isNone && cs1.inBounds cs1.addr reqLen then
      let cd : Capability := { cs1 with base := cs1.addr, length := reqLen }
      some (((s.setCap rd cd).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .candperm rd rs1 rs2 =>
    let cs1 := s.getCap rs1
    let mask := CapPerms.ofNat (s.getCap rs2).addr
    if cs1.otype.isNone then
      let cd : Capability := { cs1 with perms := cs1.perms.and mask }
      some (((s.setCap rd cd).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cseal rd rs1 rs2 =>
    let cs1 := s.getCap rs1
    let cs2 := s.getCap rs2
    if cs1.tag && cs1.otype.isNone && cs2.tag && cs2.otype.isNone &&
       cs2.perms.«seal» && cs2.inBounds cs2.addr 1 then
      let cd : Capability := { cs1 with otype := some cs2.addr }
      some (((s.setCap rd cd).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cunseal rd rs1 rs2 =>
    let cs1 := s.getCap rs1
    let cs2 := s.getCap rs2
    if cs1.tag && (cs1.otype == some cs2.addr) && cs2.tag && cs2.otype.isNone &&
       cs2.perms.«unseal» && cs2.inBounds cs2.addr 1 then
      let cd : Capability := { cs1 with otype := none }
      some (((s.setCap rd cd).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cincoffset rd rs1 rs2 =>
    let cs1 := s.getCap rs1
    let delta := (s.getCap rs2).addr
    if cs1.otype.isNone then
      let cd : Capability := { cs1 with addr := (cs1.addr + delta) % (2 ^ 64) }
      some (((s.setCap rd cd).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cload rd rs1 imm =>
    let c := s.getCap rs1
    let ea := cheriEffAddr c.addr imm
    if c.tag && c.otype.isNone && c.perms.read && c.inBounds ea 8 && (ea % 8 == 0) then
      let v := (s.mem ea).data
      some (((s.setCap rd (Capability.ofInt v.toNat)).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cstore rs1 rs2 imm =>
    let c := s.getCap rs1
    let ea := cheriEffAddr c.addr imm
    let v := BitVec.ofNat 64 (s.getCap rs2).addr
    if c.tag && c.otype.isNone && c.perms.write && c.inBounds ea 8 && (ea % 8 == 0) then
      some (((s.setMem (writeDataCell s.mem ea v)).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cloadcap rd rs1 imm =>
    let c := s.getCap rs1
    let ea := cheriEffAddr c.addr imm
    if c.tag && c.otype.isNone && c.perms.read && c.inBounds ea 16 && (ea % 16 == 0) then
      let raw := (s.mem ea).cap
      let loaded : Capability := { raw with tag := raw.tag && c.perms.loadCap }
      some (((s.setCap rd loaded).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cstorecap rs1 rs2 imm =>
    let c := s.getCap rs1
    let ea := cheriEffAddr c.addr imm
    let val := s.getCap rs2
    if c.tag && c.otype.isNone && c.perms.write &&
       (!val.tag || c.perms.storeCap) &&
       c.inBounds ea 16 && (ea % 16 == 0) then
      some (((s.setMem (writeCapCell s.mem ea val)).setPCC pcc4).addCost (cheriInstrCost i))
    else none
  | .cclear rd =>
    some (((s.setCap rd Capability.null).setPCC pcc4).addCost (cheriInstrCost i))
  | .cjalr rd rs1 =>
    let target := s.getCap rs1
    if target.tag && target.otype.isNone && target.perms.exec && target.inBounds target.addr 4 then
      some (((s.setCap rd pcc4).setPCC target).addCost (cheriInstrCost i))
    else none
  | .cbeq rs1 rs2 imm =>
    let pccNext :=
      if (s.getCap rs1).addr == (s.getCap rs2).addr then
        { s.pcc with addr := cheriEffAddr s.pcc.addr imm }
      else
        pcc4
    some ((s.setPCC pccNext).addCost (cheriInstrCost i))
  | .cadd rd rs1 rs2 =>
    let v := ((s.getCap rs1).addr + (s.getCap rs2).addr) % (2 ^ 64)
    some (((s.setCap rd (Capability.ofInt v)).setPCC pcc4).addCost (cheriInstrCost i))
  | .csub rd rs1 rs2 =>
    let v := (BitVec.ofNat 64 (s.getCap rs1).addr - BitVec.ofNat 64 (s.getCap rs2).addr).toNat
    some (((s.setCap rd (Capability.ofInt v)).setPCC pcc4).addCost (cheriInstrCost i))
  | .cslt rd rs1 rs2 =>
    let v := if (s.getCap rs1).addr < (s.getCap rs2).addr then 1 else 0
    some (((s.setCap rd (Capability.ofInt v)).setPCC pcc4).addCost (cheriInstrCost i))
  | .caddi rd rs1 imm =>
    let v := cheriEffAddr (s.getCap rs1).addr imm
    some (((s.setCap rd (Capability.ofInt v)).setPCC pcc4).addCost (cheriInstrCost i))
  | .cgetddc rd =>
    some (((s.setCap rd s.ddc).setPCC pcc4).addCost (cheriInstrCost i))
  | .csetddc rs1 =>
    some (((s.setDDC (s.getCap rs1)).setPCC pcc4).addCost (cheriInstrCost i))

/-- Fetch, decode, and execute one encoded CHERI instruction under `s.pcc`,
    strictly checking `pcc.tag`, unsealed `pcc.otype = none`, `pcc.perms.exec`,
    and 4-byte fetch bounds `pcc.inBounds pcc.addr 4`. -/
def fetchStepCheri (s : CheriState) : Option CheriState :=
  if s.pcc.tag && s.pcc.otype.isNone && s.pcc.perms.exec && s.pcc.inBounds s.pcc.addr 4 then
    match (s.code (BitVec.ofNat 64 s.pcc.addr)).bind decodeCheri with
    | some i => stepCheri s i
    | none   => none
  else
    none

/-- Execute `n` real `fetchStepCheri` fetch-decode-execute steps driven by `s.pcc`. -/
def fetchStepCheriN : Nat → CheriState → Option CheriState
  | 0,     s => some s
  | n + 1, s =>
    match fetchStepCheri s with
    | some s' => fetchStepCheriN n s'
    | none    => none

/-- Execute a finite sequence of CHERI instructions, stopping immediately on the first fault. -/
def execCheri : CheriState → List CheriInstr → Option CheriState
  | s, []      => some s
  | s, i :: is =>
    match stepCheri s i with
    | some s' => execCheri s' is
    | none    => none

/-! ## Core CHERI Security Proofs -/

/-- Writing 64-bit integer data with `cstore` to either 8-byte half of a 16-byte capability
    granule strictly clears the capability tag at the aligned granule base `capGranuleBase ea`. -/
theorem cstore_clears_cap_tag (s s' : CheriState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (hstep : stepCheri s (.cstore rs1 rs2 imm) = some s') :
    (s'.mem (capGranuleBase (cheriEffAddr (s.getCap rs1).addr imm))).cap.tag = false := by
  unfold stepCheri at hstep
  dsimp only at hstep
  split at hstep
  · injection hstep with hs'
    subst hs'
    simp [writeDataCell]
  · cases hstep

/-- Explicit upper-half granule tag clearing: an 8-byte `cstore` targeting the upper half
    (`ea % 16 = 8`) strictly clears the capability tag stored at `ea - 8`. -/
theorem cstore_upper_half_clears_cap_tag (s s' : CheriState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (hstep : stepCheri s (.cstore rs1 rs2 imm) = some s')
    (hupper : cheriEffAddr (s.getCap rs1).addr imm % 16 = 8) :
    (s'.mem (cheriEffAddr (s.getCap rs1).addr imm - 8)).cap.tag = false := by
  have hclear := cstore_clears_cap_tag s s' rs1 rs2 imm hstep
  rwa [capGranuleBase_of_upper_half hupper] at hclear

/-- **Cross-OType Unseal Rejection Theorem (`cheri_cross_otype_unseal_rejected`):**
    Attempting to unseal a capability sealed with `otype = some ot` using an unsealing
    authority whose cursor address `cs2.addr ≠ ot` ALWAYS strictly faults (`none`). -/
theorem cheri_cross_otype_unseal_rejected (s : CheriState) (rd rs1 rs2 : Reg)
    (ot : Nat)
    (hsealed : (s.getCap rs1).otype = some ot)
    (hne : ot ≠ (s.getCap rs2).addr) :
    stepCheri s (.cunseal rd rs1 rs2) = none := by
  unfold stepCheri; dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hmatch : (s.getCap rs1).otype = some (s.getCap rs2).addr := hcond.1.1.1.1.2
    rw [hsealed] at hmatch
    injection hmatch with heq
    exact absurd heq hne
  · rfl

/-- Separate `«unseal»` permission enforcement: an authority lacking `perms.«unseal»`
    (even if it has `perms.«seal»`) can NEVER unseal any capability. -/
theorem cheri_seal_perm_cannot_unseal (s : CheriState) (rd rs1 rs2 : Reg)
    (hno : (s.getCap rs2).perms.«unseal» = false) :
    stepCheri s (.cunseal rd rs1 rs2) = none := by
  unfold stepCheri; dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    have hunseal : (s.getCap rs2).perms.«unseal» = true := hcond.1.2
    rw [hno] at hunseal
    exact Bool.noConfusion hunseal
  · rfl

/-- **Non-Executable / Invalid PCC Fetch Fault Theorem (`cheri_nonexec_pcc_faults`):**
    Instruction fetch via `fetchStepCheri` ALWAYS strictly faults (`none`) if `s.pcc` is
    untagged, sealed (`otype.isSome`), lacks `perms.exec`, or fails the 4-byte fetch bounds /
    64-bit address-space well-formedness check (`¬ pcc.inBoundsProp pcc.addr 4`). -/
theorem cheri_nonexec_pcc_faults (s : CheriState)
    (hbad : s.pcc.tag = false ∨ s.pcc.otype.isSome = true ∨
            s.pcc.perms.exec = false ∨ ¬ s.pcc.inBoundsProp s.pcc.addr 4) :
    fetchStepCheri s = none := by
  unfold fetchStepCheri
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, Capability.inBounds_eq_true] at hcond
    rcases hcond with ⟨⟨⟨htag, hnone⟩, hexec⟩, hbounds⟩
    rcases hbad with hnt | hsealed | hnoexec | hoob
    · rw [hnt] at htag; exact Bool.noConfusion htag
    · cases hot : s.pcc.otype with
      | none => rw [hot] at hsealed; simp at hsealed
      | some _ => rw [hot] at hnone; simp at hnone
    · rw [hnoexec] at hexec; exact Bool.noConfusion hexec
    · exact absurd hbounds hoob
  · rfl

/-- **CHERI Monotonicity & Sealing/Unsealing Authority Theorem:**
    Every valid `csetbounds`, `candperm`, `cincoffset`, `cseal`, or `cunseal` step enforces
    strict monotonicity of tags, bounds, permissions, and explicit `otype` authority:
    1. A valid capability tag can never be forged (`dst.tag = true → src.tag = true`).
    2. Derived bounds lie within source bounds (`src.base ≤ dst.base`,
       `dst.base + dst.length ≤ src.base + src.length`) and permissions are a subset
       (`dst.perms ⊆ src.perms`).
    3. `cseal` requires a tagged, unsealed `cs2` with `perms.«seal»` and `cs2.inBoundsProp cs2.addr 1`,
       sealing `dst` strictly to `otype = some cs2.addr` (while `src` was unsealed).
    4. `cunseal` requires a tagged, unsealed `cs2` with `perms.unseal` and `cs2.inBoundsProp cs2.addr 1`
       whose address matches `src.otype = some cs2.addr`, producing unsealed `dst.otype = none`. -/
theorem cheri_monotonicity (s s' : CheriState) (i : CheriInstr)
    (hstep : stepCheri s i = some s') :
    match i with
    | .csetbounds rd rs1 _ | .candperm rd rs1 _ | .cincoffset rd rs1 _ =>
      let src := s.getCap rs1
      let dst := s'.getCap rd
      (dst.tag = true →
        src.tag = true ∧
        src.base ≤ dst.base ∧
        dst.base + dst.length ≤ src.base + src.length ∧
        dst.perms ⊆ src.perms) ∧
      (rd ≠ .x0 →
        src.base ≤ dst.base ∧
        dst.base + dst.length ≤ src.base + src.length ∧
        dst.perms ⊆ src.perms)
    | .cseal rd rs1 rs2 =>
      let src := s.getCap rs1
      let auth := s.getCap rs2
      let dst := s'.getCap rd
      src.otype = none ∧
      auth.tag = true ∧ auth.otype = none ∧
      auth.perms.«seal» = true ∧ auth.inBoundsProp auth.addr 1 ∧
      (dst.tag = true →
        src.tag = true ∧
        src.base ≤ dst.base ∧
        dst.base + dst.length ≤ src.base + src.length ∧
        dst.perms ⊆ src.perms) ∧
      (rd ≠ .x0 →
        src.base ≤ dst.base ∧
        dst.base + dst.length ≤ src.base + src.length ∧
        dst.perms ⊆ src.perms ∧
        dst.otype = some auth.addr)
    | .cunseal rd rs1 rs2 =>
      let src := s.getCap rs1
      let auth := s.getCap rs2
      let dst := s'.getCap rd
      src.otype = some auth.addr ∧
      auth.tag = true ∧ auth.otype = none ∧
      auth.perms.«unseal» = true ∧ auth.inBoundsProp auth.addr 1 ∧
      (dst.tag = true →
        src.tag = true ∧
        src.base ≤ dst.base ∧
        dst.base + dst.length ≤ src.base + src.length ∧
        dst.perms ⊆ src.perms) ∧
      (rd ≠ .x0 →
        src.base ≤ dst.base ∧
        dst.base + dst.length ≤ src.base + src.length ∧
        dst.perms ⊆ src.perms ∧
        dst.otype = none)
    | _ => True := by
  cases i with
  | csetbounds rd rs1 rs2 =>
    unfold stepCheri at hstep
    dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'
      subst hs'
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp] at hcond
      rcases hcond with ⟨⟨htag, _⟩, hbase, htop, _⟩
      dsimp only
      by_cases hrd : rd = .x0
      · subst hrd
        simp only [CheriState.getCap_x0, Capability.null_tag]
        exact ⟨fun h => Bool.noConfusion h, fun hne => absurd rfl hne⟩
      · simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
          CheriState.getCap_setCap_same _ _ _ hrd]
        refine ⟨fun _ => ⟨htag, hbase, htop, CapPerms.sub_refl _⟩,
                fun _ => ⟨hbase, htop, CapPerms.sub_refl _⟩⟩
    · cases hstep
  | candperm rd rs1 rs2 =>
    unfold stepCheri at hstep
    dsimp only at hstep
    split at hstep
    · injection hstep with hs'
      subst hs'
      dsimp only
      by_cases hrd : rd = .x0
      · subst hrd
        simp only [CheriState.getCap_x0, Capability.null_tag]
        exact ⟨fun h => Bool.noConfusion h, fun hne => absurd rfl hne⟩
      · simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
          CheriState.getCap_setCap_same _ _ _ hrd]
        refine ⟨fun htag => ⟨htag, Nat.le_refl _, Nat.le_refl _, CapPerms.and_sub_left _ _⟩,
                fun _ => ⟨Nat.le_refl _, Nat.le_refl _, CapPerms.and_sub_left _ _⟩⟩
    · cases hstep
  | cincoffset rd rs1 rs2 =>
    unfold stepCheri at hstep
    dsimp only at hstep
    split at hstep
    · injection hstep with hs'
      subst hs'
      dsimp only
      by_cases hrd : rd = .x0
      · subst hrd
        simp only [CheriState.getCap_x0, Capability.null_tag]
        exact ⟨fun h => Bool.noConfusion h, fun hne => absurd rfl hne⟩
      · simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
          CheriState.getCap_setCap_same _ _ _ hrd]
        refine ⟨fun htag => ⟨htag, Nat.le_refl _, Nat.le_refl _, CapPerms.sub_refl _⟩,
                fun _ => ⟨Nat.le_refl _, Nat.le_refl _, CapPerms.sub_refl _⟩⟩
    · cases hstep
  | cseal rd rs1 rs2 =>
    unfold stepCheri at hstep
    dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'
      subst hs'
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Capability.inBounds_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨htag1, hnone1⟩, htag2⟩, hnone2⟩, hseal2⟩, hbounds2⟩
      dsimp only
      refine ⟨hnone1, htag2, hnone2, hseal2, hbounds2, ?_, ?_⟩
      · by_cases hrd : rd = .x0
        · subst hrd; simp only [CheriState.getCap_x0, Capability.null_tag]
          intro h; exact Bool.noConfusion h
        · simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
            CheriState.getCap_setCap_same _ _ _ hrd]
          intro _; exact ⟨htag1, Nat.le_refl _, Nat.le_refl _, CapPerms.sub_refl _⟩
      · intro hrd
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
          CheriState.getCap_setCap_same _ _ _ hrd]
        exact ⟨Nat.le_refl _, Nat.le_refl _, CapPerms.sub_refl _, trivial⟩
    · cases hstep
  | cunseal rd rs1 rs2 =>
    unfold stepCheri at hstep
    dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'
      subst hs'
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq,
        Capability.inBounds_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨htag1, hotype1⟩, htag2⟩, hnone2⟩, hunseal2⟩, hbounds2⟩
      dsimp only
      refine ⟨hotype1, htag2, hnone2, hunseal2, hbounds2, ?_, ?_⟩
      · by_cases hrd : rd = .x0
        · subst hrd; simp only [CheriState.getCap_x0, Capability.null_tag]
          intro h; exact Bool.noConfusion h
        · simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
            CheriState.getCap_setCap_same _ _ _ hrd]
          intro _; exact ⟨htag1, Nat.le_refl _, Nat.le_refl _, CapPerms.sub_refl _⟩
      · intro hrd
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC,
          CheriState.getCap_setCap_same _ _ _ hrd]
        exact ⟨Nat.le_refl _, Nat.le_refl _, CapPerms.sub_refl _, trivial⟩
    · cases hstep
  | cload _ _ _ | cstore _ _ _ | cloadcap _ _ _ | cstorecap _ _ _ | cclear _
  | cjalr _ _ | cbeq _ _ _ | cadd _ _ _ | csub _ _ _ | cslt _ _ _
  | caddi _ _ _ | cgetddc _ | csetddc _ =>
    trivial

/-- **CHERI Forged-Tag, Out-of-Bounds, & Granule Alignment Rejection Theorem:**
    Attempting to dereference an untagged (`tag = false`), out-of-bounds / ill-formed
    (`¬ c.inBoundsProp ea width`), or misaligned capability via any memory instruction
    (`cload`/`cstore` width 8, `cloadcap`/`cstorecap` width 16 & 16-byte granule alignment)
    using sign-extended 64-bit wrapping effective address `ea = cheriEffAddr c.addr imm`
    strictly faults (`none`). -/
theorem cheri_forged_tag_rejected (s : CheriState) (i : CheriInstr) :
    match i with
    | .cload _ rs1 imm | .cstore rs1 _ imm =>
      let c := s.getCap rs1
      let ea := cheriEffAddr c.addr imm
      (c.tag = false ∨ ¬ c.inBoundsProp ea 8 ∨ ea % 8 ≠ 0) →
      stepCheri s i = none
    | .cloadcap _ rs1 imm | .cstorecap rs1 _ imm =>
      let c := s.getCap rs1
      let ea := cheriEffAddr c.addr imm
      (c.tag = false ∨ ¬ c.inBoundsProp ea 16 ∨ ea % 16 ≠ 0) →
      stepCheri s i = none
    | _ => True := by
  cases i with
  | cload rd rs1 imm =>
    intro hbad
    unfold stepCheri; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hb⟩, halign⟩
      rcases hbad with hnt | hoob | hmis
      · rw [hnt] at htag; exact Bool.noConfusion htag
      · exact absurd hb hoob
      · exact absurd halign hmis
    · rfl
  | cstore rs1 rs2 imm =>
    intro hbad
    unfold stepCheri; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hb⟩, halign⟩
      rcases hbad with hnt | hoob | hmis
      · rw [hnt] at htag; exact Bool.noConfusion htag
      · exact absurd hb hoob
      · exact absurd halign hmis
    · rfl
  | cloadcap rd rs1 imm =>
    intro hbad
    unfold stepCheri; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hb⟩, halign⟩
      rcases hbad with hnt | hoob | hmis
      · rw [hnt] at htag; exact Bool.noConfusion htag
      · exact absurd hb hoob
      · exact absurd halign hmis
    · rfl
  | cstorecap rs1 rs2 imm =>
    intro hbad
    unfold stepCheri; dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨htag, _⟩, _⟩, _⟩, hb⟩, halign⟩
      rcases hbad with hnt | hoob | hmis
      · rw [hnt] at htag; exact Bool.noConfusion htag
      · exact absurd hb hoob
      · exact absurd halign hmis
    · rfl
  | csetbounds _ _ _ | candperm _ _ _ | cseal _ _ _ | cunseal _ _ _
  | cincoffset _ _ _ | cclear _ | cjalr _ _ | cbeq _ _ _ | cadd _ _ _
  | csub _ _ _ | cslt _ _ _ | caddi _ _ _ | cgetddc _ | csetddc _ =>
    trivial

/-- Attempting to dereference any sealed capability (`otype.isSome = true`) strictly faults (`none`). -/
theorem cheri_sealed_deref_rejected (s : CheriState) (i : CheriInstr) :
    match i with
    | .cload _ rs1 _ | .cstore rs1 _ _ | .cloadcap _ rs1 _ | .cstorecap rs1 _ _ =>
      (s.getCap rs1).otype.isSome = true → stepCheri s i = none
    | _ => True := by
  cases i with
  | cload rd rs1 imm =>
    intro hseal; unfold stepCheri; dsimp only; split
    · rename_i hcond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨⟨⟨⟨_, hns⟩, _⟩, _⟩, _⟩
      rw [hns] at hseal; simp at hseal
    · rfl
  | cstore rs1 rs2 imm =>
    intro hseal; unfold stepCheri; dsimp only; split
    · rename_i hcond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨⟨⟨⟨_, hns⟩, _⟩, _⟩, _⟩
      rw [hns] at hseal; simp at hseal
    · rfl
  | cloadcap rd rs1 imm =>
    intro hseal; unfold stepCheri; dsimp only; split
    · rename_i hcond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨⟨⟨⟨_, hns⟩, _⟩, _⟩, _⟩
      rw [hns] at hseal; simp at hseal
    · rfl
  | cstorecap rs1 rs2 imm =>
    intro hseal; unfold stepCheri; dsimp only; split
    · rename_i hcond
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨_, hns⟩, _⟩, _⟩, _⟩, _⟩
      rw [hns] at hseal; simp at hseal
    · rfl
  | csetbounds _ _ _ | candperm _ _ _ | cseal _ _ _ | cunseal _ _ _
  | cincoffset _ _ _ | cclear _ | cjalr _ _ | cbeq _ _ _ | cadd _ _ _
  | csub _ _ _ | cslt _ _ _ | caddi _ _ _ | cgetddc _ | csetddc _ =>
    trivial

/-! ## Multi-Step Compartment Confinement & Isolation (16-Byte Granule Aligned) -/

/-- A capability `c` is confined to region `[base, base + len)`: if tagged, its entire
    authorized range `[c.base, c.base + c.length)` lies inside `[base, base + len)`
    and satisfies 64-bit address-space well-formedness (`c.base + c.length ≤ 2^64`). -/
def CapConfined (c : Capability) (base len : Nat) : Prop :=
  c.tag = true → base ≤ c.base ∧ c.base + c.length ≤ base + len ∧ c.base + c.length ≤ 2 ^ 64

/-- Two memory regions `[baseA, baseA + lenA)` and `[baseB, baseB + lenB)` are disjoint. -/
def RegionsDisjoint (baseA lenA baseB lenB : Nat) : Prop :=
  baseA + lenA ≤ baseB ∨ baseB + lenB ≤ baseA

/-- Full CHERI compartment confinement invariant for a 16-byte capability-granule aligned
    compartment `[base, base + len)`: every tagged capability in registers, `pcc`, `ddc`,
    and every tagged capability stored in 16-byte aligned granules within `[base, base + len)`
    is confined to `[base, base + len)`. -/
def CompartmentConfined (s : CheriState) (base len : Nat) : Prop :=
  base % 16 = 0 ∧ len % 16 = 0 ∧
  (∀ r : Reg, CapConfined (s.getCap r) base len) ∧
  CapConfined s.pcc base len ∧
  CapConfined s.ddc base len ∧
  (∀ a : Nat, a % 16 = 0 → base ≤ a → a + 16 ≤ base + len → CapConfined (s.mem a).cap base len)

/-- Two states agree on all compartment-local observables (registers, PCC, DDC, cost, code,
    and every 8-byte memory cell within `[base, base + len)`). -/
def CompartmentEq (s1 s2 : CheriState) (base len : Nat) : Prop :=
  (∀ r : Reg, s1.getCap r = s2.getCap r) ∧
  s1.pcc = s2.pcc ∧
  s1.ddc = s2.ddc ∧
  s1.cost = s2.cost ∧
  s1.code = s2.code ∧
  (∀ a : Nat, base ≤ a → a + 8 ≤ base + len → s1.mem a = s2.mem a)

private theorem capGranuleBase_in_aligned_region {base len ea : Nat}
    (hb16 : base % 16 = 0) (hl16 : len % 16 = 0)
    (hlo : base ≤ ea) (hhi : ea + 8 ≤ base + len) :
    base ≤ capGranuleBase ea ∧ capGranuleBase ea + 16 ≤ base + len := by
  unfold capGranuleBase
  omega

private theorem setCap_confined {s : CheriState} {base len : Nat} {rd : Reg} {c : Capability}
    (hregs : ∀ r : Reg, CapConfined (s.getCap r) base len)
    (hc : CapConfined c base len) :
    ∀ r : Reg, CapConfined ((s.setCap rd c).getCap r) base len := by
  intro r
  by_cases hrr : r = rd
  · subst hrr
    by_cases hrd : r = .x0
    · subst hrd
      intro htag; exact Bool.noConfusion htag
    · rw [CheriState.getCap_setCap_same _ _ _ hrd]
      exact hc
  · rw [CheriState.getCap_setCap_ne _ _ _ _ hrr]
    exact hregs r

private theorem capConfined_advanceAddr {c : Capability} {base len delta : Nat}
    (hc : CapConfined c base len) :
    CapConfined (c.advanceAddr delta) base len := hc

/-- Single-step preservation of `CompartmentConfined` AND write isolation outside `[base, base + len)`. -/
theorem compartment_step_safe {s s' : CheriState} {i : CheriInstr} {base len : Nat}
    (hconf : CompartmentConfined s base len)
    (hstep : stepCheri s i = some s') :
    CompartmentConfined s' base len ∧
    (∀ a : Nat, (a < base ∨ base + len < a + 8) → s'.mem a = s.mem a) := by
  rcases hconf with ⟨hb16, hl16, hregs, hpcc, hddc, hmem⟩
  cases i with
  | csetbounds rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'; subst hs'
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp] at hcond
      rcases hcond with ⟨⟨htag, _⟩, hbase, htop, hwf⟩
      have hsrc := hregs rs1 htag
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro _
        dsimp only
        exact ⟨by omega, by omega, by omega⟩
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | candperm rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro htag
        exact hregs rs1 htag
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cseal rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro htag
        exact hregs rs1 htag
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cunseal rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro htag
        exact hregs rs1 htag
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cincoffset rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro htag
        exact hregs rs1 htag
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cload rd rs1 imm =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro htag; exact Bool.noConfusion htag
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cstore rs1 rs2 imm =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'; subst hs'
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp] at hcond
      rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hbase, htop, _⟩, _⟩
      have hsrc := hregs rs1 htag
      have hgran := capGranuleBase_in_aligned_region (ea := cheriEffAddr (s.getCap rs1).addr imm)
        hb16 hl16 (by omega) (by omega)
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC, CheriState.getCap_setMem]
        exact hregs r
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setMem]
        by_cases hga : a = capGranuleBase (cheriEffAddr (s.getCap rs1).addr imm)
        · subst hga
          intro htag'
          rw [writeDataCell_granule_cap_tag] at htag'
          exact Bool.noConfusion htag'
        · unfold writeDataCell
          dsimp only
          simp only [hga, ↓reduceIte]
          exact hmem a ha16 ha1 ha2
      · intro a hout
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setMem]
        have hne1 : a ≠ cheriEffAddr (s.getCap rs1).addr imm := by omega
        have hne2 : a ≠ capGranuleBase (cheriEffAddr (s.getCap rs1).addr imm) := by omega
        exact writeDataCell_ne _ _ _ _ hne1 hne2
    · cases hstep
  | cloadcap rd rs1 imm =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'; subst hs'
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp,
        beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hbase, htop, _⟩, halign⟩
      have hsrc := hregs rs1 htag
      have hcell := hmem (cheriEffAddr (s.getCap rs1).addr imm) halign (by omega) (by omega)
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        apply setCap_confined hregs
        intro hloaded
        exact hcell ((Bool.and_eq_true _ _).mp hloaded).1
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cstorecap rs1 rs2 imm =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · rename_i hcond
      injection hstep with hs'; subst hs'
      simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp,
        beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨htag, _⟩, _⟩, _⟩, hbase, htop, _⟩, halign⟩
      have hsrc := hregs rs1 htag
      refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC, CheriState.getCap_setMem]
        exact hregs r
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setMem]
        by_cases hea : a = cheriEffAddr (s.getCap rs1).addr imm
        · subst hea
          rw [writeCapCell_same]
          exact hregs rs2
        · have hneHi : a ≠ cheriEffAddr (s.getCap rs1).addr imm + 8 := by omega
          rw [writeCapCell_ne _ _ _ _ hea hneHi]
          exact hmem a ha16 ha1 ha2
      · intro a hout
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setMem]
        have hne1 : a ≠ cheriEffAddr (s.getCap rs1).addr imm := by omega
        have hne2 : a ≠ cheriEffAddr (s.getCap rs1).addr imm + 8 := by omega
        exact writeCapCell_ne _ _ _ _ hne1 hne2
    · cases hstep
  | cclear rd =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
    · intro r
      simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
      apply setCap_confined hregs
      intro htag; exact Bool.noConfusion htag
    · intro a ha16 ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
      exact hmem a ha16 ha1 ha2
    · intro a _
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
  | cjalr rd rs1 =>
    unfold stepCheri at hstep; dsimp only at hstep
    split at hstep
    · injection hstep with hs'; subst hs'
      refine ⟨⟨hb16, hl16, ?_, hregs rs1, by simp [hddc], ?_⟩, ?_⟩
      · intro r
        simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
        exact setCap_confined hregs (capConfined_advanceAddr hpcc) r
      · intro a ha16 ha1 ha2
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
        exact hmem a ha16 ha1 ha2
      · intro a _
        simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    · cases hstep
  | cbeq rs1 rs2 imm =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    have hpcc' : CapConfined (if ((s.getCap rs1).addr == (s.getCap rs2).addr) = true
        then { s.pcc with addr := cheriEffAddr s.pcc.addr imm } else s.pcc.advanceAddr 4) base len := by
      split <;> exact hpcc
    refine ⟨⟨hb16, hl16, hregs, hpcc', hddc, hmem⟩, fun _ _ => rfl⟩
  | cadd rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
    · intro r; simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
      exact setCap_confined hregs (fun htag => Bool.noConfusion htag) r
    · intro a ha16 ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
      exact hmem a ha16 ha1 ha2
    · intro a _
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
  | csub rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
    · intro r; simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
      exact setCap_confined hregs (fun htag => Bool.noConfusion htag) r
    · intro a ha16 ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
      exact hmem a ha16 ha1 ha2
    · intro a _
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
  | cslt rd rs1 rs2 =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
    · intro r; simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
      exact setCap_confined hregs (fun htag => Bool.noConfusion htag) r
    · intro a ha16 ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
      exact hmem a ha16 ha1 ha2
    · intro a _
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
  | caddi rd rs1 imm =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
    · intro r; simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
      exact setCap_confined hregs (fun htag => Bool.noConfusion htag) r
    · intro a ha16 ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
      exact hmem a ha16 ha1 ha2
    · intro a _
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
  | cgetddc rd =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    refine ⟨⟨hb16, hl16, ?_, hpcc, by simp [hddc], ?_⟩, ?_⟩
    · intro r; simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
      exact setCap_confined hregs hddc r
    · intro a ha16 ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
      exact hmem a ha16 ha1 ha2
    · intro a _
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
  | csetddc rs1 =>
    unfold stepCheri at hstep; dsimp only at hstep
    injection hstep with hs'; subst hs'
    exact ⟨⟨hb16, hl16, hregs, hpcc, hregs rs1, hmem⟩, fun _ _ => rfl⟩

private theorem setCap_compartmentEq {s1 s2 : CheriState} {base len : Nat} {rd : Reg}
    {c : Capability} (heq : CompartmentEq s1 s2 base len) :
    ∀ r : Reg, (s1.setCap rd c).getCap r = (s2.setCap rd c).getCap r := by
  intro r
  by_cases hrr : r = rd
  · subst hrr
    by_cases hrd : r = .x0
    · subst hrd; rfl
    · rw [CheriState.getCap_setCap_same _ _ _ hrd, CheriState.getCap_setCap_same _ _ _ hrd]
  · rw [CheriState.getCap_setCap_ne _ _ _ _ hrr, CheriState.getCap_setCap_ne _ _ _ _ hrr]
    exact heq.1 r

private theorem compartmentEq_setCap_step {s1 s2 : CheriState} {base len : Nat}
    {rd : Reg} {c : Capability} {pcc' : Capability} {dc : CostVec}
    (heq : CompartmentEq s1 s2 base len) :
    CompartmentEq (((s1.setCap rd c).setPCC pcc').addCost dc)
                  (((s2.setCap rd c).setPCC pcc').addCost dc) base len := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC]
    exact setCap_compartmentEq heq r
  · simp only [CheriState.ddc_addCost, CheriState.ddc_setPCC, CheriState.ddc_setCap, heq.2.2.1]
  · simp only [CheriState.cost_addCost, CheriState.cost_setPCC, CheriState.cost_setCap, heq.2.2.2.1]
  · simp only [CheriState.code_addCost, CheriState.code_setPCC, CheriState.code_setCap, heq.2.2.2.2.1]
  · intro a ha1 ha2
    simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setCap]
    exact heq.2.2.2.2.2 a ha1 ha2

private theorem match_ite_option {P : CheriState → CheriState → Prop}
    (c : Bool) (a b : CheriState) (h : c = true → P a b) :
    match (if c = true then some a else none), (if c = true then some b else none) with
    | none, none => True
    | some s1', some s2' => P s1' s2'
    | _, _ => False := by
  cases hc : c with
  | false => trivial
  | true => exact h hc

/-- Single-step read non-interference: a compartment confined to `[base, base + len)`
    cannot observe any memory outside `[base, base + len)`. -/
theorem compartment_step_read_noninterference {s1 s2 : CheriState} {i : CheriInstr}
    {base len : Nat}
    (hconf : CompartmentConfined s1 base len)
    (heq : CompartmentEq s1 s2 base len) :
    match stepCheri s1 i, stepCheri s2 i with
    | none, none => True
    | some s1', some s2' => CompartmentEq s1' s2' base len
    | _, _ => False := by
  have hregsEq := heq.1
  have hpccEq := heq.2.1
  have hddcEq := heq.2.2.1
  have hcostEq := heq.2.2.2.1
  have hcodeEq := heq.2.2.2.2.1
  have hmemEq := heq.2.2.2.2.2
  cases i with
  | csetbounds rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact match_ite_option _ _ _ (fun _ => compartmentEq_setCap_step heq)
  | candperm rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact match_ite_option _ _ _ (fun _ => compartmentEq_setCap_step heq)
  | cseal rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact match_ite_option _ _ _ (fun _ => compartmentEq_setCap_step heq)
  | cunseal rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact match_ite_option _ _ _ (fun _ => compartmentEq_setCap_step heq)
  | cincoffset rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact match_ite_option _ _ _ (fun _ => compartmentEq_setCap_step heq)
  | cload rd rs1 imm =>
    unfold stepCheri; dsimp only
    rw [← hregsEq rs1, hpccEq]
    apply match_ite_option
    intro hcond
    simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp] at hcond
    rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hbase, htop, _⟩, _⟩
    have hsrc := hconf.2.2.1 rs1 htag
    have hcellEq : s1.mem (cheriEffAddr (s1.getCap rs1).addr imm) =
                   s2.mem (cheriEffAddr (s1.getCap rs1).addr imm) :=
      hmemEq (cheriEffAddr (s1.getCap rs1).addr imm) (by omega) (by omega)
    rw [hcellEq]
    exact compartmentEq_setCap_step heq
  | cstore rs1 rs2 imm =>
    unfold stepCheri; dsimp only
    rw [← hregsEq rs1, ← hregsEq rs2, hpccEq]
    apply match_ite_option
    intro _
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro r
      simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC, CheriState.getCap_setMem]
      exact hregsEq r
    · simp only [CheriState.ddc_addCost, CheriState.ddc_setPCC, CheriState.ddc_setMem, hddcEq]
    · simp only [CheriState.cost_addCost, CheriState.cost_setPCC, CheriState.cost_setMem, hcostEq]
    · simp only [CheriState.code_addCost, CheriState.code_setPCC, CheriState.code_setMem, hcodeEq]
    · intro a ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setMem]
      unfold writeDataCell; dsimp only
      rw [hmemEq a ha1 ha2]
  | cloadcap rd rs1 imm =>
    unfold stepCheri; dsimp only
    rw [← hregsEq rs1, hpccEq]
    apply match_ite_option
    intro hcond
    simp only [Bool.and_eq_true, Capability.inBounds_eq_true, Capability.inBoundsProp] at hcond
    rcases hcond with ⟨⟨⟨⟨htag, _⟩, _⟩, hbase, htop, _⟩, _⟩
    have hsrc := hconf.2.2.1 rs1 htag
    have hcellEq : s1.mem (cheriEffAddr (s1.getCap rs1).addr imm) =
                   s2.mem (cheriEffAddr (s1.getCap rs1).addr imm) :=
      hmemEq (cheriEffAddr (s1.getCap rs1).addr imm) (by omega) (by omega)
    rw [hcellEq]
    exact compartmentEq_setCap_step heq
  | cstorecap rs1 rs2 imm =>
    unfold stepCheri; dsimp only
    rw [← hregsEq rs1, ← hregsEq rs2, hpccEq]
    apply match_ite_option
    intro _
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro r
      simp only [CheriState.getCap_addCost, CheriState.getCap_setPCC, CheriState.getCap_setMem]
      exact hregsEq r
    · simp only [CheriState.ddc_addCost, CheriState.ddc_setPCC, CheriState.ddc_setMem, hddcEq]
    · simp only [CheriState.cost_addCost, CheriState.cost_setPCC, CheriState.cost_setMem, hcostEq]
    · simp only [CheriState.code_addCost, CheriState.code_setPCC, CheriState.code_setMem, hcodeEq]
    · intro a ha1 ha2
      simp only [CheriState.mem_addCost, CheriState.mem_setPCC, CheriState.mem_setMem]
      unfold writeCapCell
      by_cases hea : a = cheriEffAddr (s1.getCap rs1).addr imm
      · simp [hea]
      · by_cases hhi : a = cheriEffAddr (s1.getCap rs1).addr imm + 8
        · subst hhi
          simp only [hea, ↓reduceIte, hmemEq (cheriEffAddr (s1.getCap rs1).addr imm + 8) ha1 ha2]
        · simp only [hea, hhi, ↓reduceIte, hmemEq a ha1 ha2]
  | cclear rd =>
    unfold stepCheri; dsimp only
    rw [hpccEq]
    exact compartmentEq_setCap_step heq
  | cjalr rd rs1 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hpccEq]
    exact match_ite_option _ _ _ (fun _ => compartmentEq_setCap_step heq)
  | cbeq rs1 rs2 imm =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    refine ⟨hregsEq, rfl, hddcEq, by simp [hcostEq], hcodeEq, hmemEq⟩
  | cadd rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact compartmentEq_setCap_step heq
  | csub rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact compartmentEq_setCap_step heq
  | cslt rd rs1 rs2 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hregsEq rs2, hpccEq]
    exact compartmentEq_setCap_step heq
  | caddi rd rs1 imm =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hpccEq]
    exact compartmentEq_setCap_step heq
  | cgetddc rd =>
    unfold stepCheri; dsimp only
    rw [hddcEq, hpccEq]
    exact compartmentEq_setCap_step heq
  | csetddc rs1 =>
    unfold stepCheri; dsimp only
    rw [hregsEq rs1, hpccEq]
    refine ⟨hregsEq, rfl, rfl, by simp [hcostEq], hcodeEq, hmemEq⟩

/-- Multi-step write isolation: any program executed by a compartment confined to
    `[baseA, baseA + lenA)` preserves confinement and never mutates any cell outside
    `[baseA, baseA + lenA)`. -/
theorem cheri_compartment_write_isolation (prog : List CheriInstr)
    {s s' : CheriState} {baseA lenA : Nat}
    (hconf : CompartmentConfined s baseA lenA)
    (hexec : execCheri s prog = some s') :
    CompartmentConfined s' baseA lenA ∧
    (∀ a : Nat, (a < baseA ∨ baseA + lenA < a + 8) → s'.mem a = s.mem a) := by
  induction prog generalizing s with
  | nil =>
    unfold execCheri at hexec
    injection hexec with hs'; subst hs'
    exact ⟨hconf, fun _ _ => rfl⟩
  | cons i rest ih =>
    unfold execCheri at hexec
    cases hst : stepCheri s i with
    | none => rw [hst] at hexec; cases hexec
    | some smid =>
      rw [hst] at hexec
      have ⟨hconfMid, hmemMid⟩ := compartment_step_safe hconf hst
      have ⟨hconfEnd, hmemEnd⟩ := ih hconfMid hexec
      refine ⟨hconfEnd, fun a hout => (hmemEnd a hout).trans (hmemMid a hout)⟩

/-- Multi-step read non-interference: any program executed by a compartment confined to
    `[baseA, baseA + lenA)` produces identical fault behavior and compartment-local final
    state regardless of arbitrary changes to memory outside `[baseA, baseA + lenA)`. -/
theorem cheri_compartment_read_isolation (prog : List CheriInstr)
    {s1 s2 : CheriState} {baseA lenA : Nat}
    (hconf : CompartmentConfined s1 baseA lenA)
    (heq : CompartmentEq s1 s2 baseA lenA) :
    match execCheri s1 prog, execCheri s2 prog with
    | none, none => True
    | some s1', some s2' => CompartmentEq s1' s2' baseA lenA
    | _, _ => False := by
  induction prog generalizing s1 s2 with
  | nil =>
    exact heq
  | cons i rest ih =>
    unfold execCheri
    have hstep := compartment_step_read_noninterference (i := i) hconf heq
    cases hs1 : stepCheri s1 i with
    | none =>
      rw [hs1] at hstep
      cases hs2 : stepCheri s2 i with
      | none => trivial
      | some _ => rw [hs2] at hstep; exact False.elim hstep
    | some s1m =>
      rw [hs1] at hstep
      cases hs2 : stepCheri s2 i with
      | none => rw [hs2] at hstep; exact False.elim hstep
      | some s2m =>
        rw [hs2] at hstep
        have hconfM := (compartment_step_safe hconf hs1).1
        exact ih hconfM hstep

/-- **CHERI Compartment Isolation Theorem:**
    Given two disjoint compartment memory regions `[baseA, baseA + lenA)` and
    `[baseB, baseB + lenB)`, any execution by a compartment confined to `A`
    1. **Cannot mutate `B`'s memory:** every 8-byte cell inside `B` is bit-for-bit unchanged.
    2. **Cannot read `B`'s memory:** replacing `B`'s memory with any other contents yields
       the exact same termination/fault outcome and identical compartment-`A` observables. -/
theorem cheri_compartment_isolation (prog : List CheriInstr)
    {baseA lenA baseB lenB : Nat}
    (hdisj : RegionsDisjoint baseA lenA baseB lenB)
    {s1 s2 : CheriState}
    (hconfA : CompartmentConfined s1 baseA lenA)
    (heqA : CompartmentEq s1 s2 baseA lenA) :
    (∀ s1', execCheri s1 prog = some s1' →
      ∀ a : Nat, baseB ≤ a → a + 8 ≤ baseB + lenB → s1'.mem a = s1.mem a) ∧
    (match execCheri s1 prog, execCheri s2 prog with
     | none, none => True
     | some s1', some s2' => CompartmentEq s1' s2' baseA lenA
     | _, _ => False) := by
  refine ⟨?_, cheri_compartment_read_isolation prog hconfA heqA⟩
  intro s1' hexec a hb1 hb2
  have hwrite := (cheri_compartment_write_isolation prog hconfA hexec).2
  apply hwrite a
  rcases hdisj with hAB | hBA
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-! ## Real PCC-Fetched Multi-Step Compartment Isolation & Turing-Complete Loop Witness -/

/-- Single `fetchStepCheri` preserves `CompartmentConfined` and never writes outside `[base, base + len)`. -/
theorem fetchStepCheri_compartment_safe {s s' : CheriState} {base len : Nat}
    (hconf : CompartmentConfined s base len)
    (hstep : fetchStepCheri s = some s') :
    CompartmentConfined s' base len ∧
    (∀ a : Nat, (a < base ∨ base + len < a + 8) → s'.mem a = s.mem a) := by
  unfold fetchStepCheri at hstep
  split at hstep
  · cases hc : (s.code (BitVec.ofNat 64 s.pcc.addr)).bind decodeCheri with
    | none => rw [hc] at hstep; cases hstep
    | some i =>
      rw [hc] at hstep
      exact compartment_step_safe hconf hstep
  · cases hstep

/-- Single `fetchStepCheri` read non-interference under `CompartmentEq`. -/
theorem fetchStepCheri_read_noninterference {s1 s2 : CheriState} {base len : Nat}
    (hconf : CompartmentConfined s1 base len)
    (heq : CompartmentEq s1 s2 base len) :
    match fetchStepCheri s1, fetchStepCheri s2 with
    | none, none => True
    | some s1', some s2' => CompartmentEq s1' s2' base len
    | _, _ => False := by
  unfold fetchStepCheri
  rw [← heq.2.1, ← heq.2.2.2.2.1]
  by_cases hcond : (s1.pcc.tag && s1.pcc.otype.isNone && s1.pcc.perms.exec &&
      s1.pcc.inBounds s1.pcc.addr 4) = true
  · simp only [hcond, ↓reduceIte]
    cases (s1.code (BitVec.ofNat 64 s1.pcc.addr)).bind decodeCheri with
    | none => trivial
    | some i => exact compartment_step_read_noninterference hconf heq
  · simp only [hcond]
    trivial

/-- Multi-step `fetchStepCheriN` write isolation over REAL PCC-fetched CHERI machine words
    (including arbitrary loops, `cbeq` branches, `cjalr` jumps, and `ddc` transfers). -/
theorem cheri_fetch_write_isolation (steps : Nat)
    {s s' : CheriState} {baseA lenA : Nat}
    (hconf : CompartmentConfined s baseA lenA)
    (hexec : fetchStepCheriN steps s = some s') :
    CompartmentConfined s' baseA lenA ∧
    (∀ a : Nat, (a < baseA ∨ baseA + lenA < a + 8) → s'.mem a = s.mem a) := by
  induction steps generalizing s with
  | zero =>
    unfold fetchStepCheriN at hexec
    injection hexec with hs'; subst hs'
    exact ⟨hconf, fun _ _ => rfl⟩
  | succ k ih =>
    unfold fetchStepCheriN at hexec
    cases hs : fetchStepCheri s with
    | none => rw [hs] at hexec; cases hexec
    | some smid =>
      rw [hs] at hexec
      have ⟨hconfM, hmemM⟩ := fetchStepCheri_compartment_safe hconf hs
      have ⟨hconfE, hmemE⟩ := ih hconfM hexec
      exact ⟨hconfE, fun a hout => (hmemE a hout).trans (hmemM a hout)⟩

/-- Multi-step `fetchStepCheriN` read non-interference over REAL PCC-fetched CHERI code. -/
theorem cheri_fetch_read_isolation (steps : Nat)
    {s1 s2 : CheriState} {baseA lenA : Nat}
    (hconf : CompartmentConfined s1 baseA lenA)
    (heq : CompartmentEq s1 s2 baseA lenA) :
    match fetchStepCheriN steps s1, fetchStepCheriN steps s2 with
    | none, none => True
    | some s1', some s2' => CompartmentEq s1' s2' baseA lenA
    | _, _ => False := by
  induction steps generalizing s1 s2 with
  | zero => exact heq
  | succ k ih =>
    unfold fetchStepCheriN
    have hstep := fetchStepCheri_read_noninterference hconf heq
    cases hs1 : fetchStepCheri s1 with
    | none =>
      rw [hs1] at hstep
      cases hs2 : fetchStepCheri s2 with
      | none => trivial
      | some _ => rw [hs2] at hstep; exact False.elim hstep
    | some s1m =>
      rw [hs1] at hstep
      cases hs2 : fetchStepCheri s2 with
      | none => rw [hs2] at hstep; exact False.elim hstep
      | some s2m =>
        rw [hs2] at hstep
        have hconfM := (fetchStepCheri_compartment_safe hconf hs1).1
        exact ih hconfM hstep

/-- **Real PCC-Driven CHERI Compartment Isolation Theorem (`cheri_compartment_isolation_via_pcc`):**
    Closes the straight-line `execCheri` bypass by proving FULL read & write compartment
    isolation directly over **`fetchStepCheriN steps`** executing REAL 32-bit encoded CHERI
    instructions (with arbitrary `cbeq` loops, `cjalr` indirect capability jumps, and `ddc`
    reads/writes) fetched under `s.pcc`! -/
theorem cheri_compartment_isolation_via_pcc (steps : Nat)
    {baseA lenA baseB lenB : Nat}
    (hdisj : RegionsDisjoint baseA lenA baseB lenB)
    {s1 s2 : CheriState}
    (hconfA : CompartmentConfined s1 baseA lenA)
    (heqA : CompartmentEq s1 s2 baseA lenA) :
    (∀ s1', fetchStepCheriN steps s1 = some s1' →
      ∀ a : Nat, baseB ≤ a → a + 8 ≤ baseB + lenB → s1'.mem a = s1.mem a) ∧
    (match fetchStepCheriN steps s1, fetchStepCheriN steps s2 with
     | none, none => True
     | some s1', some s2' => CompartmentEq s1' s2' baseA lenA
     | _, _ => False) := by
  refine ⟨?_, cheri_fetch_read_isolation steps hconfA heqA⟩
  intro s1' hexec a hb1 hb2
  have hwrite := (cheri_fetch_write_isolation steps hconfA hexec).2
  apply hwrite a
  rcases hdisj with hAB | hBA
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- Concrete Turing-complete CHERI backward loop witness fetched via `fetchStepCheriN`:
    Computes `x10 := ∑_{i=1}^{N} i` using `cbeq`, `cadd`, `caddi`, and `cjalr` (jumping back
    to the loop-entry capability in `x12`)! -/
def cheriLoopWords : List InstWord :=
  [ encodeCheri (.cbeq  .x11 .x0 16#12)                    -- +0:  if cnt == 0 goto +16 (exit)
  , encodeCheri (.cadd  .x10 .x10 .x11)                    -- +4:  acc += cnt
  , encodeCheri (.caddi .x11 .x11 (BitVec.ofInt 12 (-1)))  -- +8:  cnt -= 1
  , encodeCheri (.cjalr .x13 .x12)                         -- +12: jump back to loop cap x12 (+0)
  , encodeCheri (.cgetddc .x14) ]                          -- +16: read DDC at exit

def cheriLoopCodeCap : Capability :=
  { tag    := true
    base   := 0x1000
    length := 32
    addr   := 0x1000
    perms  := { exec := true, read := true }
    otype  := none }

def initCheriLoopState (N : Nat) : CheriState :=
  { regs := fun r =>
      match r with
      | .x10 => Capability.ofInt 0
      | .x11 => Capability.ofInt N
      | .x12 => cheriLoopCodeCap
      | _    => Capability.null
    mem  := fun _ => {}
    code := loadWords (BitVec.ofNat 64 0x1000) cheriLoopWords
    pcc  := cheriLoopCodeCap
    ddc  := Capability.ofInt 42
    cost := CostVec.zero }

/-- Exact CHERI `fetchStepCheriN` loop execution witness (N = 3 -> sum = 6, `cjalr` return link
    recorded in `x13`, `cgetddc` reads `ddc.addr = 42` into `x14`)! -/
theorem cheri_fetch_loop_cjalr_ddc_verified :
    ∃ sFinal : CheriState,
      fetchStepCheriN 14 (initCheriLoopState 3) = some sFinal ∧
      (sFinal.getCap .x10).addr = 6 ∧
      (sFinal.getCap .x11).addr = 0 ∧
      (sFinal.getCap .x13).addr = 0x1010 ∧
      (sFinal.getCap .x14).addr = 42 := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> decide

end WrelaTargets.Isa.CheriRv64
