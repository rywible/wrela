/-
  Wrela.Isa.Rv64Priv: Audited, zero-dependency Privileged RISC-V (RV64) architecture
  model for QEMU `-machine virt` (M-mode, S-mode, U-mode), CSR file, trap/IRQ delivery,
  exact 32-bit privileged instruction encodings with bidirectional encode/decode
  round-trip proofs, and 3-level Sv39 page-table translation with page-table
  isolation and user/supervisor protection theorems.
-/

import Wrela.Isa.Rv64

namespace Wrela.Isa.Rv64Priv

open Wrela.Isa.Rv64

/-! ## Privilege Modes -/

/-- RISC-V architectural privilege modes (User, Supervisor, Machine). -/
inductive PrivMode where
  | U
  | S
  | M
  deriving DecidableEq, BEq, Repr

/-- Standard 2-bit RISC-V privilege encoding (`U = 00`, `S = 01`, `M = 11`). -/
def PrivMode.toBits : PrivMode → BitVec 2
  | .U => 0#2
  | .S => 1#2
  | .M => 3#2

/-- Decode a 2-bit privilege encoding (`10` is reserved and returns `none`). -/
def PrivMode.ofBits (b : BitVec 2) : Option PrivMode :=
  match b.toNat with
  | 0 => some .U
  | 1 => some .S
  | 3 => some .M
  | _ => none

/-- Privilege ordering rank (`U < S < M`). -/
def PrivMode.rank : PrivMode → Nat
  | .U => 0
  | .S => 1
  | .M => 3

@[simp]
theorem PrivMode.ofBits_toBits (m : PrivMode) : PrivMode.ofBits m.toBits = some m := by
  cases m <;> rfl

theorem PrivMode.toBits_ofBits {b : BitVec 2} {m : PrivMode}
    (h : PrivMode.ofBits b = some m) : m.toBits = b := by
  have hlt := b.isLt
  unfold PrivMode.ofBits at h
  cases hm : b.toNat with
  | zero =>
    rw [hm] at h; cases h
    apply BitVec.eq_of_toNat_eq; exact hm.symm
  | succ n =>
    cases n with
    | zero =>
      rw [hm] at h; cases h
      apply BitVec.eq_of_toNat_eq; exact hm.symm
    | succ n =>
      cases n with
      | zero => rw [hm] at h; cases h
      | succ n =>
        cases n with
        | zero =>
          rw [hm] at h; cases h
          apply BitVec.eq_of_toNat_eq; exact hm.symm
        | succ k => omega

/-! ## Control and Status Registers (CSRs) -/

/-- Standard RISC-V 12-bit CSR addresses for M-mode and S-mode. -/
def CSR_SSTATUS  : BitVec 12 := 0x100#12
def CSR_SIE      : BitVec 12 := 0x104#12
def CSR_STVEC    : BitVec 12 := 0x105#12
def CSR_SEPC     : BitVec 12 := 0x141#12
def CSR_SCAUSE   : BitVec 12 := 0x142#12
def CSR_STVAL    : BitVec 12 := 0x143#12
def CSR_SIP      : BitVec 12 := 0x144#12
def CSR_SATP     : BitVec 12 := 0x180#12
def CSR_MSTATUS  : BitVec 12 := 0x300#12
def CSR_MEDELEG  : BitVec 12 := 0x302#12
def CSR_MIDELEG  : BitVec 12 := 0x303#12
def CSR_MIE      : BitVec 12 := 0x304#12
def CSR_MTVEC    : BitVec 12 := 0x305#12
def CSR_MEPC     : BitVec 12 := 0x341#12
def CSR_MCAUSE   : BitVec 12 := 0x342#12
def CSR_MTVAL    : BitVec 12 := 0x343#12
def CSR_MIP      : BitVec 12 := 0x344#12
def CSR_PMPCFG0  : BitVec 12 := 0x3a0#12
def CSR_PMPADDR0 : BitVec 12 := 0x3b0#12

/-- Minimum privilege level encoded in CSR bits `[9:8]`. -/
def csrMinPrivRank (addr : BitVec 12) : Nat :=
  (addr.extractLsb' 8 2).toNat

/-- True iff CSR bits `[11:10] == 0b11` (architecturally read-only). -/
def csrIsReadOnly (addr : BitVec 12) : Bool :=
  (addr.extractLsb' 10 2) == 3#2

/-- Architectural CSR access permission check (privilege level + read-only bits). -/
def csrAccessAllowed (mode : PrivMode) (addr : BitVec 12) (isWrite : Bool) : Bool :=
  decide (csrMinPrivRank addr ≤ mode.rank) && !(isWrite && csrIsReadOnly addr)

/-- Architectural `sstatus` view mask over `mstatus` (RV64: SIE, SPIE, UBE, SPP, VS, FS, XS, SUM, MXR, UXL, SD).
    Excludes all M-mode-only fields (`MIE`, `MPIE`, `MPP`, `MPRV`, `TVM`, `TW`, `TSR`, `SXL`). -/
def SSTATUS_MASK : Word := 0x80000003000DE762#64

/-- Standard Supervisor interrupt bit mask (`SSIP/SSIE` bit 1, `STIP/STIE` bit 5, `SEIP/SEIE` bit 9). -/
def S_IRQ_MASK : Word := 0x0000000000000222#64

/-- Supervisor-writable `sip` mask (`SSIP`, bit 1; `STIP` and `SEIP` are read-only in `sip`). -/
def SIP_WRITE_MASK : Word := 0x0000000000000002#64

/-- Machine and Supervisor CSR register file.
    `sstatus`, `sie`, and `sip` are NOT stored as separate split-brain fields; they are
    architectural masked views over `mstatus`, `mie`, and `mip` respectively. -/
structure CsrFile where
  mstatus  : Word := 0#64
  mtvec    : Word := 0#64
  mepc     : Word := 0#64
  mcause   : Word := 0#64
  mtval    : Word := 0#64
  medeleg  : Word := 0#64
  mideleg  : Word := 0#64
  stvec    : Word := 0#64
  sepc     : Word := 0#64
  scause   : Word := 0#64
  stval    : Word := 0#64
  satp     : Word := 0#64
  mie      : Word := 0#64
  mip      : Word := 0#64
  pmpcfg0  : Word := 0#64
  pmpaddr0 : Word := 0#64
  deriving DecidableEq, BEq, Repr

/-- Architectural `sstatus` read view (`mstatus &&& SSTATUS_MASK`). -/
def CsrFile.sstatusView (c : CsrFile) : Word :=
  c.mstatus &&& SSTATUS_MASK

/-- Architectural `sstatus` write through masked update of `mstatus`. -/
def CsrFile.writeSstatus (c : CsrFile) (v : Word) : CsrFile :=
  { c with mstatus := (c.mstatus &&& (~~~SSTATUS_MASK)) ||| (v &&& SSTATUS_MASK) }

/-- Active Supervisor interrupt visibility mask (`mideleg &&& S_IRQ_MASK`). -/
def CsrFile.sieMask (c : CsrFile) : Word :=
  c.mideleg &&& S_IRQ_MASK

/-- Architectural `sie` read view (`mie &&& mideleg &&& S_IRQ_MASK`). -/
def CsrFile.sieView (c : CsrFile) : Word :=
  c.mie &&& c.sieMask

/-- Architectural `sie` write through delegated-masked update of `mie`. -/
def CsrFile.writeSie (c : CsrFile) (v : Word) : CsrFile :=
  let mask := c.sieMask
  { c with mie := (c.mie &&& (~~~mask)) ||| (v &&& mask) }

/-- Architectural `sip` read view (`mip &&& mideleg &&& S_IRQ_MASK`). -/
def CsrFile.sipView (c : CsrFile) : Word :=
  c.mip &&& c.sieMask

/-- Architectural `sip` write through delegated-SSIP-masked update of `mip`. -/
def CsrFile.writeSip (c : CsrFile) (v : Word) : CsrFile :=
  let wmask := c.sieMask &&& SIP_WRITE_MASK
  { c with mip := (c.mip &&& (~~~wmask)) ||| (v &&& wmask) }

/-- Read a modeled CSR by 12-bit address (`sstatus`/`sie`/`sip` read masked views of `mstatus`/`mie`/`mip`). -/
def CsrFile.read (c : CsrFile) (addr : BitVec 12) : Option Word :=
  if addr == CSR_MSTATUS then some c.mstatus
  else if addr == CSR_MTVEC then some c.mtvec
  else if addr == CSR_MEPC then some c.mepc
  else if addr == CSR_MCAUSE then some c.mcause
  else if addr == CSR_MTVAL then some c.mtval
  else if addr == CSR_MEDELEG then some c.medeleg
  else if addr == CSR_MIDELEG then some c.mideleg
  else if addr == CSR_SSTATUS then some c.sstatusView
  else if addr == CSR_STVEC then some c.stvec
  else if addr == CSR_SEPC then some c.sepc
  else if addr == CSR_SCAUSE then some c.scause
  else if addr == CSR_STVAL then some c.stval
  else if addr == CSR_SATP then some c.satp
  else if addr == CSR_MIE then some c.mie
  else if addr == CSR_MIP then some c.mip
  else if addr == CSR_SIE then some c.sieView
  else if addr == CSR_SIP then some c.sipView
  else if addr == CSR_PMPCFG0 then some c.pmpcfg0
  else if addr == CSR_PMPADDR0 then some c.pmpaddr0
  else none

/-- Write a modeled CSR by 12-bit address (`sstatus`/`sie`/`sip` write masked views into `mstatus`/`mie`/`mip`). -/
def CsrFile.write (c : CsrFile) (addr : BitVec 12) (v : Word) : Option CsrFile :=
  if addr == CSR_MSTATUS then some { c with mstatus := v }
  else if addr == CSR_MTVEC then some { c with mtvec := v }
  else if addr == CSR_MEPC then some { c with mepc := v }
  else if addr == CSR_MCAUSE then some { c with mcause := v }
  else if addr == CSR_MTVAL then some { c with mtval := v }
  else if addr == CSR_MEDELEG then some { c with medeleg := v }
  else if addr == CSR_MIDELEG then some { c with mideleg := v }
  else if addr == CSR_SSTATUS then some (c.writeSstatus v)
  else if addr == CSR_STVEC then some { c with stvec := v }
  else if addr == CSR_SEPC then some { c with sepc := v }
  else if addr == CSR_SCAUSE then some { c with scause := v }
  else if addr == CSR_STVAL then some { c with stval := v }
  else if addr == CSR_SATP then some { c with satp := v }
  else if addr == CSR_MIE then some { c with mie := v }
  else if addr == CSR_MIP then some { c with mip := v }
  else if addr == CSR_SIE then some (c.writeSie v)
  else if addr == CSR_SIP then some (c.writeSip v)
  else if addr == CSR_PMPCFG0 then some { c with pmpcfg0 := v }
  else if addr == CSR_PMPADDR0 then some { c with pmpaddr0 := v }
  else none

theorem csrAccess_user_denied_priv (addr : BitVec 12) (isWrite : Bool)
    (hpriv : 1 ≤ csrMinPrivRank addr) :
    csrAccessAllowed .U addr isWrite = false := by
  unfold csrAccessAllowed PrivMode.rank
  have hdec : decide (csrMinPrivRank addr ≤ 0) = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [hdec]; rfl

theorem csrAccess_user_denied_satp (isWrite : Bool) :
    csrAccessAllowed .U CSR_SATP isWrite = false :=
  csrAccess_user_denied_priv CSR_SATP isWrite (by decide)

theorem csrAccess_user_denied_mstatus (isWrite : Bool) :
    csrAccessAllowed .U CSR_MSTATUS isWrite = false :=
  csrAccess_user_denied_priv CSR_MSTATUS isWrite (by decide)

/-! ## Privileged Instructions & Bit-Exact 32-Bit Encodings -/

/-- Privileged RISC-V instructions (Zicsr, SYSTEM trap/return/TLB/wait, and FENCE). -/
inductive PrivInstr where
  | CSRRW      (rd rs1 : Reg) (csr : BitVec 12)
  | CSRRS      (rd rs1 : Reg) (csr : BitVec 12)
  | CSRRC      (rd rs1 : Reg) (csr : BitVec 12)
  | ECALL
  | EBREAK
  | MRET
  | SRET
  | SFENCE_VMA (rs1 rs2 : Reg)
  | WFI
  | FENCE      (fm pred succ : BitVec 4) (rs1 rd : Reg)
  deriving DecidableEq, BEq, Repr

/-- Pack the 12-bit FENCE immediate `(fm << 8) | (pred << 4) | succ`. -/
def packFenceImm (fm pred succ : BitVec 4) : BitVec 12 :=
  BitVec.ofNat 12 (succ.toNat + pred.toNat * 16 + fm.toNat * 256)

/-- Standard 32-bit machine encoding for privileged instructions. -/
def encodePriv : PrivInstr → InstWord
  | .CSRRW rd rs1 csr       => encI csr rs1 0x1#3 rd 0x73#7
  | .CSRRS rd rs1 csr       => encI csr rs1 0x2#3 rd 0x73#7
  | .CSRRC rd rs1 csr       => encI csr rs1 0x3#3 rd 0x73#7
  | .ECALL                  => 0x00000073#32
  | .EBREAK                 => 0x00100073#32
  | .MRET                   => 0x30200073#32
  | .SRET                   => 0x10200073#32
  | .SFENCE_VMA rs1 rs2     => encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7
  | .WFI                    => 0x10500073#32
  | .FENCE fm pred succ rs1 rd => encI (packFenceImm fm pred succ) rs1 0x0#3 rd 0x0f#7

/-- Decode a 32-bit machine word into a `PrivInstr`, or `none` if not a recognized
    privileged instruction. -/
def decodePriv (w : InstWord) : Option PrivInstr :=
  let op := (w.extractLsb' 0 7).toNat
  let f3 := (w.extractLsb' 12 3).toNat
  if op == 0x73 then
    if f3 == 0x1 then
      some (.CSRRW (Reg.ofBitVec5 (w.extractLsb' 7 5))
                   (Reg.ofBitVec5 (w.extractLsb' 15 5))
                   (w.extractLsb' 20 12))
    else if f3 == 0x2 then
      some (.CSRRS (Reg.ofBitVec5 (w.extractLsb' 7 5))
                   (Reg.ofBitVec5 (w.extractLsb' 15 5))
                   (w.extractLsb' 20 12))
    else if f3 == 0x3 then
      some (.CSRRC (Reg.ofBitVec5 (w.extractLsb' 7 5))
                   (Reg.ofBitVec5 (w.extractLsb' 15 5))
                   (w.extractLsb' 20 12))
    else if f3 == 0x0 then
      if w == 0x00000073#32 then some .ECALL
      else if w == 0x00100073#32 then some .EBREAK
      else if w == 0x30200073#32 then some .MRET
      else if w == 0x10200073#32 then some .SRET
      else if w == 0x10500073#32 then some .WFI
      else if (w.extractLsb' 25 7).toNat == 0x09 && (w.extractLsb' 7 5).toNat == 0x00 then
        some (.SFENCE_VMA (Reg.ofBitVec5 (w.extractLsb' 15 5))
                          (Reg.ofBitVec5 (w.extractLsb' 20 5)))
      else none
    else none
  else if op == 0x0f then
    if f3 == 0x0 then
      let imm := w.extractLsb' 20 12
      some (.FENCE (imm.extractLsb' 8 4) (imm.extractLsb' 4 4) (imm.extractLsb' 0 4)
                   (Reg.ofBitVec5 (w.extractLsb' 15 5))
                   (Reg.ofBitVec5 (w.extractLsb' 7 5)))
    else none
  else none

/-! ## Privileged Encode/Decode Round-Trip Proofs -/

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

private theorem nat_split_p (n a b : Nat) :
    n / a % b + (n / (a * b)) * b = n / a := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod (n / a) b

private theorem nat_div_mod_lt_p (n a b : Nat) (h : n < a * b) :
    n / a % b = n / a := by
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul h

private theorem priv_extract_encI (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3)
    (rd : Reg) (op : BitVec 7) :
    let w := encI imm rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 12 = imm := by
  have h1 := op.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := f3.isLt
  have h4 := (Reg.toBitVec5 rs1).isLt
  have h5 := imm.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ 0 op.toNat
      ((Reg.toBitVec5 rd).toNat + f3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 + imm.toNat * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ op.toNat (Reg.toBitVec5 rd).toNat
      (f3.toNat + (Reg.toBitVec5 rs1).toNat * 8 + imm.toNat * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (op.toNat + (Reg.toBitVec5 rd).toNat * 128) f3.toNat
      ((Reg.toBitVec5 rs1).toNat + imm.toNat * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (op.toNat + (Reg.toBitVec5 rd).toNat * 128 + f3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat imm.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (op.toNat + (Reg.toBitVec5 rd).toNat * 128 + f3.toNat * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      imm.toNat 0
      20 12 (by omega) (by omega) (by omega) (by omega)

private theorem priv_extract_encR (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3)
    (rd : Reg) (op : BitVec 7) :
    let w := encR f7 rs2 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    w.extractLsb' 25 7 = f7 := by
  have h1 := op.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := f3.isLt
  have h4 := (Reg.toBitVec5 rs1).isLt
  have h5 := (Reg.toBitVec5 rs2).isLt
  have h6 := f7.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ 0 op.toNat
      ((Reg.toBitVec5 rd).toNat + f3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 + f7.toNat * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ op.toNat (Reg.toBitVec5 rd).toNat
      (f3.toNat + (Reg.toBitVec5 rs1).toNat * 8 +
       (Reg.toBitVec5 rs2).toNat * 256 + f7.toNat * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (op.toNat + (Reg.toBitVec5 rd).toNat * 128) f3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 + f7.toNat * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (op.toNat + (Reg.toBitVec5 rd).toNat * 128 + f3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat ((Reg.toBitVec5 rs2).toNat + f7.toNat * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (op.toNat + (Reg.toBitVec5 rd).toNat * 128 + f3.toNat * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat f7.toNat
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _
      (op.toNat + (Reg.toBitVec5 rd).toNat * 128 + f3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      f7.toNat 0
      25 7 (by omega) (by omega) (by omega) (by omega)

private theorem extract_packFenceImm (fm pred succ : BitVec 4) :
    (packFenceImm fm pred succ).extractLsb' 0 4 = succ ∧
    (packFenceImm fm pred succ).extractLsb' 4 4 = pred ∧
    (packFenceImm fm pred succ).extractLsb' 8 4 = fm := by
  have h1 := succ.isLt; have h2 := pred.isLt; have h3 := fm.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ 0 succ.toNat (pred.toNat + fm.toNat * 16)
      0 4 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ succ.toNat pred.toNat fm.toNat
      4 4 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (succ.toNat + pred.toNat * 16) fm.toNat 0
      8 4 (by omega) (by omega) (by omega) (by omega)

private theorem reconstruct_packFenceImm (imm : BitVec 12) :
    packFenceImm (imm.extractLsb' 8 4) (imm.extractLsb' 4 4) (imm.extractLsb' 0 4) = imm := by
  apply BitVec.eq_of_toNat_eq
  unfold packFenceImm
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hi := imm.isLt
  have s2 := nat_div_mod_lt_p imm.toNat 256 16 (by omega)
  have s1 := nat_split_p imm.toNat 16 16
  have s0 : imm.toNat / 1 % 16 + imm.toNat / 16 * 16 = imm.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod imm.toNat 16
  have hsum : imm.toNat / 1 % 16 + imm.toNat / 16 % 16 * 16 + imm.toNat / 256 % 16 * 256 = imm.toNat := by
    rw [s2]
    calc
      imm.toNat / 1 % 16 + imm.toNat / 16 % 16 * 16 + imm.toNat / 256 * 256
        = imm.toNat / 1 % 16 + (imm.toNat / 16 % 16 + imm.toNat / (16 * 16) * 16) * 16 := by omega
      _ = imm.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hi]

private theorem priv_reconstruct_encI (w : InstWord) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat) :
    encI (w.extractLsb' 20 12) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encI
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5, ← hop, ← hf3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s4 := nat_div_mod_lt_p w.toNat 1048576 4096 (by omega)
  have s3 := nat_split_p w.toNat 32768 32
  have s2 := nat_split_p w.toNat 4096 8
  have s1 := nat_split_p w.toNat 128 32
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

private theorem priv_reconstruct_encR_x0 (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hrd : (w.extractLsb' 7 5).toNat = 0)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hf7 : (w.extractLsb' 25 7).toNat = f7.toNat) :
    encR f7 (Reg.ofBitVec5 (w.extractLsb' 20 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 .x0 op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encR
  have hx0 : (Reg.toBitVec5 .x0).toNat = (w.extractLsb' 7 5).toNat := by
    rw [hrd]; rfl
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      hx0, ← hop, ← hf3, ← hf7]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s5 := nat_div_mod_lt_p w.toNat 33554432 128 (by omega)
  have s4 := nat_split_p w.toNat 1048576 32
  have s3 := nat_split_p w.toNat 32768 32
  have s2 := nat_split_p w.toNat 4096 8
  have s1 := nat_split_p w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 32 * 1048576 +
      w.toNat / 33554432 % 128 * 33554432 = w.toNat := by
    rw [s5]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 32 * 1048576 +
          w.toNat / 33554432 * 33554432
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 32 + w.toNat / (1048576 * 32) * 32) * 1048576 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem sfence_ne_fixed (rs1 rs2 : Reg) (c : InstWord)
    (hc : (c.extractLsb' 25 7).toNat ≠ 0x09) :
    (encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7 == c) = false := by
  have he := (priv_extract_encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7).2.2.2.2.2
  cases hbeq : (encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7 == c) with
  | false => rfl
  | true =>
    have heq := beq_iff_eq.mp hbeq
    rw [heq] at he
    have : (c.extractLsb' 25 7).toNat = 0x09 := by rw [he]; rfl
    exact absurd this hc

/-- Forward round-trip theorem: decoding the 32-bit encoding of any privileged
    instruction recovers the exact instruction. -/
theorem decodePriv_encodePriv (i : PrivInstr) : decodePriv (encodePriv i) = some i := by
  cases i with
  | CSRRW rd rs1 csr =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI csr rs1 0x1#3 rd 0x73#7
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h7, h15, h20, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | CSRRS rd rs1 csr =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI csr rs1 0x2#3 rd 0x73#7
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h7, h15, h20, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | CSRRC rd rs1 csr =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI csr rs1 0x3#3 rd 0x73#7
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h7, h15, h20, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | ECALL => rfl
  | EBREAK => rfl
  | MRET => rfl
  | SRET => rfl
  | WFI => rfl
  | SFENCE_VMA rs1 rs2 =>
    have ⟨h0, h7, h12, h15, h20, h25⟩ := priv_extract_encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7
    have hne1 := sfence_ne_fixed rs1 rs2 0x00000073#32 (by decide)
    have hne2 := sfence_ne_fixed rs1 rs2 0x00100073#32 (by decide)
    have hne3 := sfence_ne_fixed rs1 rs2 0x30200073#32 (by decide)
    have hne4 := sfence_ne_fixed rs1 rs2 0x10200073#32 (by decide)
    have hne5 := sfence_ne_fixed rs1 rs2 0x10500073#32 (by decide)
    unfold encodePriv decodePriv; dsimp only
    simp only [h0, h12, hne1, hne2, hne3, hne4, hne5, h25, h7, h15, h20, Reg.ofBitVec5_toBitVec5]
    rfl
  | FENCE fm pred succ rs1 rd =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI (packFenceImm fm pred succ) rs1 0x0#3 rd 0x0f#7
    have ⟨hs, hp, hf⟩ := extract_packFenceImm fm pred succ
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h20, hf, hp, hs, h15, h7, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl

private theorem of_ite_priv_nat {a b : Nat} {t e : Option PrivInstr} {w : InstWord} {i : PrivInstr}
    (ht : a = b → t = some i → encodePriv i = w) (he : e = some i → encodePriv i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodePriv i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem of_ite_priv_bv {a b : InstWord} {t e : Option PrivInstr} {w : InstWord} {i : PrivInstr}
    (ht : a = b → t = some i → encodePriv i = w) (he : e = some i → encodePriv i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodePriv i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

/-- Converse round-trip theorem: every 32-bit machine word decoded by `decodePriv`
    re-encodes bit-for-bit identically (zero ignored/reserved bit holes). -/
theorem encodePriv_decodePriv {w : InstWord} {i : PrivInstr}
    (h : decodePriv w = some i) : encodePriv i = w := by
  revert h; unfold decodePriv; dsimp only
  apply of_ite_priv_nat (fun hop => by
    apply of_ite_priv_nat (fun hf3 h => by
      cases h; exact priv_reconstruct_encI w 0x1#3 0x73#7 hop hf3)
    apply of_ite_priv_nat (fun hf3 h => by
      cases h; exact priv_reconstruct_encI w 0x2#3 0x73#7 hop hf3)
    apply of_ite_priv_nat (fun hf3 h => by
      cases h; exact priv_reconstruct_encI w 0x3#3 0x73#7 hop hf3)
    apply of_ite_priv_nat (fun hf3 => by
      apply of_ite_priv_bv (fun hw h => by cases h; rw [hw]; rfl)
      apply of_ite_priv_bv (fun hw h => by cases h; rw [hw]; rfl)
      apply of_ite_priv_bv (fun hw h => by cases h; rw [hw]; rfl)
      apply of_ite_priv_bv (fun hw h => by cases h; rw [hw]; rfl)
      apply of_ite_priv_bv (fun hw h => by cases h; rw [hw]; rfl)
      intro h
      cases hc : ((w.extractLsb' 25 7).toNat == 0x09 && (w.extractLsb' 7 5).toNat == 0x00) with
      | false =>
        rw [hc] at h
        cases h
      | true =>
        simp only [hc, ↓reduceIte, Option.some.injEq] at h
        subst h
        have ⟨hf7b, hrdb⟩ := Bool.and_eq_true_iff.mp hc
        unfold encodePriv
        exact priv_reconstruct_encR_x0 w 0x09#7 0x0#3 0x73#7 hop
          (beq_iff_eq.mp hrdb) hf3 (beq_iff_eq.mp hf7b))
    intro h; cases h)
  apply of_ite_priv_nat (fun hop => by
    apply of_ite_priv_nat (fun hf3 h => by
      cases h
      dsimp only [encodePriv]
      rw [reconstruct_packFenceImm (w.extractLsb' 20 12)]
      exact priv_reconstruct_encI w 0x0#3 0x0f#7 hop hf3)
    intro h; cases h)
  intro h; cases h

/-- Privileged instruction opcodes (`0x73`, `0x0f`) are disjoint from base RV64IM `decode`. -/
theorem decode_encodePriv_none (i : PrivInstr) : Wrela.Isa.Rv64.decode (encodePriv i) = none := by
  have hop : (encodePriv i).extractLsb' 0 7 = 0x73#7 ∨ (encodePriv i).extractLsb' 0 7 = 0x0f#7 := by
    cases i with
    | CSRRW rd rs1 csr => exact Or.inl (priv_extract_encI csr rs1 0x1#3 rd 0x73#7).1
    | CSRRS rd rs1 csr => exact Or.inl (priv_extract_encI csr rs1 0x2#3 rd 0x73#7).1
    | CSRRC rd rs1 csr => exact Or.inl (priv_extract_encI csr rs1 0x3#3 rd 0x73#7).1
    | ECALL => exact Or.inl (by rfl)
    | EBREAK => exact Or.inl (by rfl)
    | MRET => exact Or.inl (by rfl)
    | SRET => exact Or.inl (by rfl)
    | WFI => exact Or.inl (by rfl)
    | SFENCE_VMA rs1 rs2 => exact Or.inl (priv_extract_encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7).1
    | FENCE fm pred succ rs1 rd =>
      exact Or.inr (priv_extract_encI (packFenceImm fm pred succ) rs1 0x0#3 rd 0x0f#7).1
  unfold Wrela.Isa.Rv64.decode
  dsimp only
  cases hop with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

/-! ## Trap / IRQ Delivery and Privileged Execution State -/

/-- Architectural trap cause (interrupt flag + 6-bit exception/IRQ code). -/
structure TrapCause where
  isInterrupt : Bool
  code        : BitVec 6
  deriving DecidableEq, BEq, Repr

def TRAP_INSTR_MISALIGNED : TrapCause := ⟨false, 0#6⟩
def TRAP_INSTR_ACCESS     : TrapCause := ⟨false, 1#6⟩
def TRAP_ILLEGAL_INSTR    : TrapCause := ⟨false, 2#6⟩
def TRAP_BREAKPOINT       : TrapCause := ⟨false, 3#6⟩
def TRAP_LOAD_MISALIGNED  : TrapCause := ⟨false, 4#6⟩
def TRAP_LOAD_ACCESS      : TrapCause := ⟨false, 5#6⟩
def TRAP_STORE_MISALIGNED : TrapCause := ⟨false, 6#6⟩
def TRAP_STORE_ACCESS     : TrapCause := ⟨false, 7#6⟩
def TRAP_ECALL_U          : TrapCause := ⟨false, 8#6⟩
def TRAP_ECALL_S          : TrapCause := ⟨false, 9#6⟩
def TRAP_ECALL_M          : TrapCause := ⟨false, 11#6⟩
def TRAP_INSTR_PAGE_FAULT : TrapCause := ⟨false, 12#6⟩
def TRAP_LOAD_PAGE_FAULT  : TrapCause := ⟨false, 13#6⟩
def TRAP_STORE_PAGE_FAULT : TrapCause := ⟨false, 15#6⟩

def IRQ_S_SOFT            : TrapCause := ⟨true, 1#6⟩
def IRQ_M_SOFT            : TrapCause := ⟨true, 3#6⟩
def IRQ_S_TIMER           : TrapCause := ⟨true, 5#6⟩
def IRQ_M_TIMER           : TrapCause := ⟨true, 7#6⟩
def IRQ_S_EXTERNAL        : TrapCause := ⟨true, 9#6⟩
def IRQ_M_EXTERNAL        : TrapCause := ⟨true, 11#6⟩

/-- Encode a `TrapCause` into the 64-bit `mcause`/`scause` CSR format. -/
def TrapCause.toWord (c : TrapCause) : Word :=
  let hi : Word := if c.isInterrupt then 0x8000000000000000#64 else 0#64
  hi ||| BitVec.zeroExtend 64 c.code

/-- Compute trap vector entry PC from `mtvec`/`stvec` (Direct mode 0 or Vectored mode 1). -/
def trapVectorTarget (tvec : Word) (c : TrapCause) : Word :=
  let base := tvec &&& 0xfffffffffffffffc#64
  let mode := tvec.extractLsb' 0 2
  if mode == 1#2 && c.isInterrupt then
    base + BitVec.ofNat 64 (4 * c.code.toNat)
  else
    base

/-- Helper: test bit `k` of a 64-bit word. -/
def testBit64 (w : Word) (k : Nat) : Bool :=
  w.getLsbD k

/-- Helper: set or clear bit `k` of a 64-bit word. -/
def setBit64 (w : Word) (k : Nat) (b : Bool) : Word :=
  let mask : Word := 1#64 <<< k
  if b then w ||| mask else w &&& (~~~mask)

/-- Full CSR access check enforcing `mstatus.TVM` (bit 20) trapping S-mode `satp` reads/writes. -/
def csrAccessAllowedWithMstatus (mode : PrivMode) (mstatus : Word) (addr : BitVec 12)
    (isWrite : Bool) : Bool :=
  csrAccessAllowed mode addr isWrite &&
  !(mode == .S && addr == CSR_SATP && testBit64 mstatus 20)

theorem testBit64_setBit64_false (w : Word) (k : Nat) (hk : k < 64) :
    testBit64 (setBit64 w k false) k = false := by
  unfold testBit64 setBit64
  simp [hk]

theorem writeSstatus_preserves_masked_out_bit (c : CsrFile) (v : Word) (k : Nat)
    (hk : k < 64) (hmask : testBit64 SSTATUS_MASK k = false) :
    testBit64 (c.writeSstatus v).mstatus k = testBit64 c.mstatus k := by
  unfold testBit64 at hmask ⊢
  unfold CsrFile.writeSstatus
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, hmask,
             decide_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false]

/-- Writing `CSR_SSTATUS` can never alter M-mode control bits (`MIE`, `MPIE`, `MPP`, `MPRV`, `TVM`, `TW`, `TSR`). -/
theorem writeSstatus_preserves_m_control_bits (c : CsrFile) (v : Word) :
    testBit64 (c.writeSstatus v).mstatus 3  = testBit64 c.mstatus 3  ∧
    testBit64 (c.writeSstatus v).mstatus 7  = testBit64 c.mstatus 7  ∧
    testBit64 (c.writeSstatus v).mstatus 11 = testBit64 c.mstatus 11 ∧
    testBit64 (c.writeSstatus v).mstatus 12 = testBit64 c.mstatus 12 ∧
    testBit64 (c.writeSstatus v).mstatus 17 = testBit64 c.mstatus 17 ∧
    testBit64 (c.writeSstatus v).mstatus 20 = testBit64 c.mstatus 20 ∧
    testBit64 (c.writeSstatus v).mstatus 21 = testBit64 c.mstatus 21 ∧
    testBit64 (c.writeSstatus v).mstatus 22 = testBit64 c.mstatus 22 :=
  ⟨writeSstatus_preserves_masked_out_bit c v 3  (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 7  (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 11 (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 12 (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 17 (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 20 (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 21 (by omega) (by decide),
   writeSstatus_preserves_masked_out_bit c v 22 (by omega) (by decide)⟩

theorem read_sstatus_eq_masked_mstatus (c : CsrFile) :
    c.read CSR_SSTATUS = some (c.mstatus &&& SSTATUS_MASK) := rfl

theorem read_sie_eq_masked_mie (c : CsrFile) :
    c.read CSR_SIE = some (c.mie &&& (c.mideleg &&& S_IRQ_MASK)) := rfl

theorem read_sip_eq_masked_mip (c : CsrFile) :
    c.read CSR_SIP = some (c.mip &&& (c.mideleg &&& S_IRQ_MASK)) := rfl

/-- Update `mstatus` on trap entry to M-mode (`MPIE := MIE`, `MIE := 0`, `MPP := prev`). -/
def mstatusOnMTrap (mstatus : Word) (prev : PrivMode) : Word :=
  let mie := testBit64 mstatus 3
  let s1 := setBit64 mstatus 7 mie
  let s2 := setBit64 s1 3 false
  let s3 := s2 &&& (~~~(3#64 <<< 11))
  s3 ||| (BitVec.zeroExtend 64 prev.toBits <<< 11)

/-- Update `mstatus` on `mret` (`MIE := MPIE`, `MPIE := 1`, `MPP := U`, and clear `MPRV`
    whenever returning to a privilege mode `< M`). -/
def mstatusOnMret (mstatus : Word) : Word :=
  let prevMpp := mstatus.extractLsb' 11 2
  let mpie := testBit64 mstatus 7
  let s1 := setBit64 mstatus 3 mpie
  let s2 := setBit64 s1 7 true
  let s3 := s2 &&& (~~~(3#64 <<< 11))
  if prevMpp != 3#2 then setBit64 s3 17 false else s3

/-- Update `mstatus` on trap entry to S-mode (`SPIE := SIE`, `SIE := 0`, `SPP := prev == S`). -/
def sstatusOnSTrap (mstatus : Word) (prev : PrivMode) : Word :=
  let sie := testBit64 mstatus 1
  let s1 := setBit64 mstatus 5 sie
  let s2 := setBit64 s1 1 false
  setBit64 s2 8 (prev == .S)

/-- Update `mstatus` on `sret` (`SIE := SPIE`, `SPIE := 1`, `SPP := 0`, and clear `MPRV`
    since `sret` always transitions to a privilege mode `< M`). -/
def sstatusOnSret (mstatus : Word) : Word :=
  let spie := testBit64 mstatus 5
  let s1 := setBit64 mstatus 1 spie
  let s2 := setBit64 s1 5 true
  let s3 := setBit64 s2 8 false
  setBit64 s3 17 false

theorem mstatusOnMret_clears_mprv_when_lt_M (mstatus : Word)
    (hlt : mstatus.extractLsb' 11 2 ≠ 3#2) :
    testBit64 (mstatusOnMret mstatus) 17 = false := by
  unfold mstatusOnMret
  have hne : (mstatus.extractLsb' 11 2 != 3#2) = true := bne_iff_ne.mpr hlt
  simp only [hne, ↓reduceIte]
  exact testBit64_setBit64_false _ 17 (by omega)

theorem sstatusOnSret_clears_mprv (mstatus : Word) :
    testBit64 (sstatusOnSret mstatus) 17 = false :=
  testBit64_setBit64_false _ 17 (by omega)

/-- Complete Privileged RV64 architectural state extending `MachineState`. -/
structure PrivState where
  base : MachineState
  priv : PrivMode
  csrs : CsrFile

/-- Determine whether a trap from `s.priv` is delegated to S-mode via `medeleg`/`mideleg`. -/
def isDelegatedToS (s : PrivState) (cause : TrapCause) : Bool :=
  if s.priv == .M then
    false
  else if cause.isInterrupt then
    testBit64 s.csrs.mideleg cause.code.toNat
  else
    testBit64 s.csrs.medeleg cause.code.toNat

/-- Deliver a synchronous exception or interrupt according to RISC-V M/S delegation rules. -/
def takeTrap (s : PrivState) (cause : TrapCause) (tval : Word) : PrivState :=
  if isDelegatedToS s cause then
    let mstatus' := sstatusOnSTrap s.csrs.mstatus s.priv
    let csrs' := { s.csrs with
      sepc    := s.base.pc
      scause  := cause.toWord
      stval   := tval
      mstatus := mstatus'
    }
    { base := s.base.setPC (trapVectorTarget s.csrs.stvec cause)
      priv := .S
      csrs := csrs' }
  else
    let mstatus' := mstatusOnMTrap s.csrs.mstatus s.priv
    let csrs' := { s.csrs with
      mepc    := s.base.pc
      mcause  := cause.toWord
      mtval   := tval
      mstatus := mstatus'
    }
    { base := s.base.setPC (trapVectorTarget s.csrs.mtvec cause)
      priv := .M
      csrs := csrs' }

/-- Execute `mret`: legal only in M-mode; restores privilege from `mstatus.MPP`, PC from `mepc`,
    and clears `mstatus.MPRV` whenever returning to `< M`. -/
def mret (s : PrivState) : Option PrivState :=
  if s.priv != .M then
    none
  else
    match PrivMode.ofBits (s.csrs.mstatus.extractLsb' 11 2) with
    | none => none
    | some nextPriv =>
      let csrs' := { s.csrs with mstatus := mstatusOnMret s.csrs.mstatus }
      some { base := s.base.setPC s.csrs.mepc
             priv := nextPriv
             csrs := csrs' }

/-- Execute `sret`: legal in M-mode or S-mode (when TSR=0); restores privilege from `mstatus.SPP`,
    PC from `sepc`, and clears `mstatus.MPRV`. -/
def sret (s : PrivState) : Option PrivState :=
  if s.priv == .U then
    none
  else if s.priv == .S && testBit64 s.csrs.mstatus 22 then
    none
  else
    let nextPriv : PrivMode := if testBit64 s.csrs.mstatus 8 then .S else .U
    let csrs' := { s.csrs with mstatus := sstatusOnSret s.csrs.mstatus }
    some { base := s.base.setPC s.csrs.sepc
           priv := nextPriv
           csrs := csrs' }

/-- Execute a single decoded privileged instruction (enforcing `TVM`, `TW`, `TSR`, and CSR privileges). -/
def execPrivInstr (s : PrivState) (i : PrivInstr) : Option PrivState :=
  let pc4 := s.base.pc + 4#64
  match i with
  | .CSRRW rd rs1 csr =>
    if !csrAccessAllowedWithMstatus s.priv s.csrs.mstatus csr true then none
    else
      match s.csrs.read csr with
      | none => none
      | some oldVal =>
        match s.csrs.write csr (s.base.getReg rs1) with
        | none => none
        | some csrs' =>
          some { s with base := (s.base.setReg rd oldVal).setPC pc4, csrs := csrs' }
  | .CSRRS rd rs1 csr =>
    let doWrite := rs1 != .x0
    if !csrAccessAllowedWithMstatus s.priv s.csrs.mstatus csr doWrite then none
    else
      match s.csrs.read csr with
      | none => none
      | some oldVal =>
        if doWrite then
          match s.csrs.write csr (oldVal ||| s.base.getReg rs1) with
          | none => none
          | some csrs' =>
            some { s with base := (s.base.setReg rd oldVal).setPC pc4, csrs := csrs' }
        else
          some { s with base := (s.base.setReg rd oldVal).setPC pc4 }
  | .CSRRC rd rs1 csr =>
    let doWrite := rs1 != .x0
    if !csrAccessAllowedWithMstatus s.priv s.csrs.mstatus csr doWrite then none
    else
      match s.csrs.read csr with
      | none => none
      | some oldVal =>
        if doWrite then
          match s.csrs.write csr (oldVal &&& (~~~(s.base.getReg rs1))) with
          | none => none
          | some csrs' =>
            some { s with base := (s.base.setReg rd oldVal).setPC pc4, csrs := csrs' }
        else
          some { s with base := (s.base.setReg rd oldVal).setPC pc4 }
  | .ECALL =>
    let cause := match s.priv with
      | .U => TRAP_ECALL_U
      | .S => TRAP_ECALL_S
      | .M => TRAP_ECALL_M
    some (takeTrap s cause 0#64)
  | .EBREAK =>
    some (takeTrap s TRAP_BREAKPOINT s.base.pc)
  | .MRET => mret s
  | .SRET => sret s
  | .SFENCE_VMA _ _ =>
    if s.priv == .U then none
    else if s.priv == .S && testBit64 s.csrs.mstatus 20 then none
    else some { s with base := s.base.setPC pc4 }
  | .WFI =>
    if s.priv == .U then none
    else if s.priv == .S && testBit64 s.csrs.mstatus 21 then none
    else some { s with base := s.base.setPC pc4 }
  | .FENCE _ _ _ _ _ =>
    some { s with base := s.base.setPC pc4 }

/-- Combined base RV64IM + Privileged instruction decode check: returns `true` iff `w`
    decodes cleanly under `Wrela.Isa.Rv64.decode` or `Wrela.Isa.Rv64Priv.decodePriv`. -/
def isValidRv64OrPrivWord (w : InstWord) : Bool :=
  (Wrela.Isa.Rv64.decode w).isSome || (decodePriv w).isSome

theorem isValidRv64OrPrivWord_iff (w : InstWord) :
    isValidRv64OrPrivWord w = true ↔
    (∃ i, Wrela.Isa.Rv64.decode w = some i) ∨ (∃ p, decodePriv w = some p) := by
  unfold isValidRv64OrPrivWord
  rw [Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · cases hd : Wrela.Isa.Rv64.decode w with
      | none => rw [hd] at h; cases h
      | some i => exact Or.inl ⟨i, rfl⟩
    · cases hp : decodePriv w with
      | none => rw [hp] at h; cases h
      | some p => exact Or.inr ⟨p, rfl⟩
  · rintro (⟨i, hi⟩ | ⟨p, hp⟩)
    · left; rw [hi]; rfl
    · right; rw [hp]; rfl

/-- When `mstatus.TVM = 1`, S-mode reads/writes of `satp` and `SFENCE.VMA` all trap (`none`). -/
theorem execPrivInstr_tvm_traps_satp_in_S (s : PrivState) (rd rs1 rs2 : Reg)
    (hS : s.priv = .S) (htvm : testBit64 s.csrs.mstatus 20 = true) :
    execPrivInstr s (.CSRRW rd rs1 CSR_SATP) = none ∧
    execPrivInstr s (.CSRRS rd rs1 CSR_SATP) = none ∧
    execPrivInstr s (.CSRRC rd rs1 CSR_SATP) = none ∧
    execPrivInstr s (.SFENCE_VMA rs1 rs2) = none := by
  have hSS : (PrivMode.S == PrivMode.S) = true := rfl
  have hSU : (PrivMode.S == PrivMode.U) = false := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [execPrivInstr, csrAccessAllowedWithMstatus, hS, htvm, hSS]
  · simp [execPrivInstr, csrAccessAllowedWithMstatus, hS, htvm, hSS]
  · simp [execPrivInstr, csrAccessAllowedWithMstatus, hS, htvm, hSS]
  · simp [execPrivInstr, hS, htvm, hSS, hSU]

/-- When `mstatus.TW = 1`, S-mode execution of `WFI` traps (`none`). -/
theorem execPrivInstr_tw_traps_wfi_in_S (s : PrivState)
    (hS : s.priv = .S) (htw : testBit64 s.csrs.mstatus 21 = true) :
    execPrivInstr s .WFI = none := by
  have hSS : (PrivMode.S == PrivMode.S) = true := rfl
  have hSU : (PrivMode.S == PrivMode.U) = false := rfl
  simp [execPrivInstr, hS, htw, hSS, hSU]

/-- Taking a trap never lowers the privilege level. -/
theorem takeTrap_never_lowers_priv (s : PrivState) (cause : TrapCause) (tval : Word) :
    s.priv.rank ≤ (takeTrap s cause tval).priv.rank := by
  unfold takeTrap
  cases hpriv : s.priv with
  | U =>
    cases isDelegatedToS s cause <;> simp [PrivMode.rank]
  | S =>
    cases isDelegatedToS s cause <;> simp [PrivMode.rank]
  | M =>
    have hnd : isDelegatedToS s cause = false := by
      unfold isDelegatedToS; rw [hpriv]; rfl
    rw [hnd]; simp [PrivMode.rank]

theorem mret_requires_M {s : PrivState} (h : s.priv ≠ .M) : mret s = none := by
  unfold mret
  cases hpriv : s.priv with
  | U => rfl
  | S => rfl
  | M => exact absurd hpriv h

theorem sret_denied_in_U {s : PrivState} (h : s.priv = .U) : sret s = none := by
  unfold sret; rw [h]; rfl

theorem mret_to_S_sets_priv_and_pc (s : PrivState)
    (hM : s.priv = .M)
    (hMPP : s.csrs.mstatus.extractLsb' 11 2 = 1#2) :
    ∃ s', mret s = some s' ∧ s'.priv = .S ∧ s'.base.pc = s.csrs.mepc ∧
          testBit64 s'.csrs.mstatus 17 = false := by
  unfold mret
  rw [hM, hMPP]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  exact mstatusOnMret_clears_mprv_when_lt_M s.csrs.mstatus (by rw [hMPP]; decide)

/-! ## Sv39 Three-Level Page-Table Translation -/

/-- Sv39 SATP mode value (`8`). -/
def SATP_MODE_BARE : BitVec 4 := 0#4
def SATP_MODE_SV39 : BitVec 4 := 8#4

/-- Extract `satp.MODE` (bits `[63:60]`). -/
def satpMode (satp : Word) : BitVec 4 := satp.extractLsb' 60 4

/-- Extract `satp.ASID` (bits `[59:44]`). -/
def satpAsid (satp : Word) : BitVec 16 := satp.extractLsb' 44 16

/-- Extract `satp.PPN` (bits `[43:0]`), the 4 KiB physical page number of the root table. -/
def satpRootPpn (satp : Word) : BitVec 44 := satp.extractLsb' 0 44

/-- Construct an Sv39 `satp` value from an ASID and root page-table PPN. -/
def mkSv39Satp (asid : BitVec 16) (rootPpn : BitVec 44) : Word :=
  BitVec.ofNat 64 (rootPpn.toNat + asid.toNat * 2 ^ 44 + 8 * 2 ^ 60)

/-- Extract the 12-bit page offset `va[11:0]`. -/
def vaPageOff (va : Word) : BitVec 12 := va.extractLsb' 0 12

/-- Extract level-0 VPN `va[20:12]`. -/
def vaVpn0 (va : Word) : BitVec 9 := va.extractLsb' 12 9

/-- Extract level-1 VPN `va[29:21]`. -/
def vaVpn1 (va : Word) : BitVec 9 := va.extractLsb' 21 9

/-- Extract level-2 VPN `va[38:30]`. -/
def vaVpn2 (va : Word) : BitVec 9 := va.extractLsb' 30 9

/-- Sv39 canonical virtual address check: bits `[63:39]` must equal bit `38`. -/
def isCanonicalSv39 (va : Word) : Bool :=
  BitVec.signExtend 64 (va.extractLsb' 0 39) == va

/-- Sv39 PTE flag bit extractors (`V, R, W, X, U, G, A, D`) and PPN fields. -/
def pteV    (pte : Word) : Bool := testBit64 pte 0
def pteR    (pte : Word) : Bool := testBit64 pte 1
def pteW    (pte : Word) : Bool := testBit64 pte 2
def pteX    (pte : Word) : Bool := testBit64 pte 3
def pteU    (pte : Word) : Bool := testBit64 pte 4
def pteG    (pte : Word) : Bool := testBit64 pte 5
def pteA    (pte : Word) : Bool := testBit64 pte 6
def pteD    (pte : Word) : Bool := testBit64 pte 7
def ptePpn  (pte : Word) : BitVec 44 := pte.extractLsb' 10 44
def ptePpn0 (pte : Word) : BitVec 9  := pte.extractLsb' 10 9
def ptePpn1 (pte : Word) : BitVec 9  := pte.extractLsb' 19 9
def ptePpn2 (pte : Word) : BitVec 26 := pte.extractLsb' 28 26

/-- Reserved bits `[63:54]` must be 0 in base Sv39. -/
def pteReservedZero (pte : Word) : Bool := pte.extractLsb' 54 10 == 0#10

/-- A PTE is well-formed iff `V = 1`, reserved bits are 0, and `(R = 0 ∧ W = 1)` does not hold. -/
def pteWellFormed (pte : Word) : Bool :=
  pteV pte && pteReservedZero pte && !(pteW pte && !pteR pte)

/-- A valid PTE is a leaf iff `R = 1` or `X = 1` (since `R = 0 ∧ W = 1` is invalid). -/
def pteIsLeaf (pte : Word) : Bool := pteR pte || pteX pte

/-- Non-leaf Sv39 PTEs must have reserved bits `D = 0`, `A = 0`, `U = 0`. -/
def pteNonLeafReservedZero (pte : Word) : Bool :=
  !(pteD pte || pteA pte || pteU pte)

/-- W^X policy predicate on a leaf PTE: no page may be simultaneously writable and executable. -/
def pteWxOk (pte : Word) : Bool :=
  !(pteW pte && pteX pte)

/-- Construct a well-formed base Sv39 64-bit PTE from its 44-bit PPN and permission bits. -/
def mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) : Word :=
  let flags : Nat :=
    (if v then 1 else 0) +
    (if r then 2 else 0) +
    (if w then 4 else 0) +
    (if x then 8 else 0) +
    (if u then 16 else 0) +
    (if g then 32 else 0) +
    (if a then 64 else 0) +
    (if d then 128 else 0)
  BitVec.ofNat 64 (flags + ppn.toNat * 1024)

/-- Memory access kind for Sv39 permission checks. -/
inductive AccessType where
  | Read
  | Write
  | Exec
  deriving DecidableEq, BEq, Repr

/-- Exact RISC-V Sv39 leaf PTE permission check (including `U`, `SUM`, `MXR`, `A`, `D`). -/
def ptePermOk (pte : Word) (mode : PrivMode) (acc : AccessType)
    (sum : Bool := false) (mxr : Bool := false) : Bool :=
  let adOk := pteA pte && (acc != .Write || pteD pte)
  let privOk := match mode with
    | .U => pteU pte
    | .S =>
      match acc with
      | .Exec => !pteU pte
      | .Read | .Write => !pteU pte || sum
    | .M => true
  let rwxOk := match acc with
    | .Read  => pteR pte || (mxr && pteX pte)
    | .Write => pteW pte
    | .Exec  => pteX pte
  adOk && privOk && rwxOk

/-- Assemble a 56-bit physical address (zero-extended to 64-bit `Word`) from a 44-bit PPN
    and a 12-bit byte offset: `(ppn << 12) | off`. -/
def paOfPpnOff (ppn : BitVec 44) (off : BitVec 12) : Word :=
  BitVec.ofNat 64 (off.toNat + ppn.toNat * 4096)

/-- Extract the 44-bit physical page number `pa[55:12]` of a physical address. -/
def paPpn (pa : Word) : BitVec 44 := pa.extractLsb' 12 44

/-- Effective 44-bit physical page number for a Level-2 (1 GiB) gigapage leaf. -/
def leafPpn2 (pte : Word) (va : Word) : BitVec 44 :=
  BitVec.ofNat 44 ((vaVpn0 va).toNat + (vaVpn1 va).toNat * 512 + (ptePpn2 pte).toNat * 262144)

/-- Effective 44-bit physical page number for a Level-1 (2 MiB) megapage leaf. -/
def leafPpn1 (pte : Word) (va : Word) : BitVec 44 :=
  BitVec.ofNat 44 ((vaVpn0 va).toNat + (ptePpn1 pte).toNat * 512 + (ptePpn2 pte).toNat * 262144)

/-- Compute the physical address of entry `vpn` inside the 4 KiB page table at `tablePpn`. -/
def pteAddr (tablePpn : BitVec 44) (vpn : BitVec 9) : Word :=
  paOfPpnOff tablePpn (BitVec.ofNat 12 (vpn.toNat * 8))

/-- Three-level Sv39 hardware page-table walk (`level 2 -> level 1 -> level 0`).
    Checks canonical VA, PTE validity/reserved/R-W invariants, non-leaf `D=A=U=0` rule,
    superpage PPN alignment, and privilege/RWX/A/D permissions. Returns `some pa` on success
    or `none` on page fault. -/
def sv39Walk (mem : Word → BitVec 8) (rootPpn : BitVec 44) (va : Word)
    (mode : PrivMode) (acc : AccessType) (sum : Bool := false) (mxr : Bool := false) :
    Option Word :=
  if !isCanonicalSv39 va then
    none
  else
    -- Level 2 (1 GiB entries)
    let pte2 := readDword mem (pteAddr rootPpn (vaVpn2 va))
    if !pteWellFormed pte2 then
      none
    else if pteIsLeaf pte2 then
      if ptePpn1 pte2 == 0#9 && ptePpn0 pte2 == 0#9 && ptePermOk pte2 mode acc sum mxr then
        some (paOfPpnOff (leafPpn2 pte2 va) (vaPageOff va))
      else
        none
    else if !pteNonLeafReservedZero pte2 then
      none
    else
      -- Level 1 (2 MiB entries)
      let pte1 := readDword mem (pteAddr (ptePpn pte2) (vaVpn1 va))
      if !pteWellFormed pte1 then
        none
      else if pteIsLeaf pte1 then
        if ptePpn0 pte1 == 0#9 && ptePermOk pte1 mode acc sum mxr then
          some (paOfPpnOff (leafPpn1 pte1 va) (vaPageOff va))
        else
          none
      else if !pteNonLeafReservedZero pte1 then
        none
      else
        -- Level 0 (4 KiB entries; non-leaf at level 0 is a page fault)
        let pte0 := readDword mem (pteAddr (ptePpn pte1) (vaVpn0 va))
        if !pteWellFormed pte0 || !pteIsLeaf pte0 then
          none
        else if ptePermOk pte0 mode acc sum mxr then
          some (paOfPpnOff (ptePpn pte0) (vaPageOff va))
        else
          none

/-- Extract `mstatus.MPRV` (bit 17), `SUM` (bit 18), `MXR` (bit 19), and `MPP` (`[12:11]`). -/
def mstatusMprv (mstatus : Word) : Bool := testBit64 mstatus 17
def mstatusSum  (mstatus : Word) : Bool := testBit64 mstatus 18
def mstatusMxr  (mstatus : Word) : Bool := testBit64 mstatus 19
def mstatusMpp  (mstatus : Word) : Option PrivMode :=
  PrivMode.ofBits (mstatus.extractLsb' 11 2)

/-- Effective privilege mode for memory translation accounting for `mstatus.MPRV` and `MPP`
    (affects M-mode loads/stores only; never instruction fetches). -/
def effectivePrivMode (mode : PrivMode) (acc : AccessType) (mstatus : Word) : Option PrivMode :=
  if mode == .M && acc != .Exec && mstatusMprv mstatus then
    mstatusMpp mstatus
  else
    some mode

/-- Top-level address translation respecting `mstatus` (`SUM`, `MXR`, `MPRV`, `MPP`) and `satp.MODE`. -/
def sv39Translate (mem : Word → BitVec 8) (satp : Word) (va : Word)
    (mode : PrivMode) (acc : AccessType) (mstatus : Word := 0#64) :
    Option Word :=
  match effectivePrivMode mode acc mstatus with
  | none => none
  | some effMode =>
    if effMode == .M || satpMode satp == SATP_MODE_BARE then
      some va
    else if satpMode satp == SATP_MODE_SV39 then
      sv39Walk mem (satpRootPpn satp) va effMode acc (mstatusSum mstatus) (mstatusMxr mstatus)
    else
      none

/-! ## Sv39 Helper Lemmas & Page-Table Isolation Theorems -/

@[simp]
theorem paPpn_paOfPpnOff (ppn : BitVec 44) (off : BitVec 12) :
    paPpn (paOfPpnOff ppn off) = ppn := by
  have h1 := off.isLt
  have h2 := ppn.isLt
  apply BitVec.eq_of_toNat_eq
  exact bv_extract_pack _ off.toNat ppn.toNat 0 12 44 (by omega) (by omega) (by omega) (by omega)

@[simp]
theorem paOff_paOfPpnOff (ppn : BitVec 44) (off : BitVec 12) :
    (paOfPpnOff ppn off).extractLsb' 0 12 = off := by
  have h1 := off.isLt
  have h2 := ppn.isLt
  apply BitVec.eq_of_toNat_eq
  exact bv_extract_pack _ 0 off.toNat ppn.toNat 0 12 (by omega) (by omega) (by omega) (by omega)

theorem satpMode_mkSv39Satp (asid : BitVec 16) (rootPpn : BitVec 44) :
    satpMode (mkSv39Satp asid rootPpn) = SATP_MODE_SV39 := by
  have h1 := rootPpn.isLt; have h2 := asid.isLt
  apply BitVec.eq_of_toNat_eq
  exact bv_extract_pack _ (rootPpn.toNat + asid.toNat * 2 ^ 44) 8 0
    60 4 (by omega) (by omega) (by omega) (by omega)

theorem satpRootPpn_mkSv39Satp (asid : BitVec 16) (rootPpn : BitVec 44) :
    satpRootPpn (mkSv39Satp asid rootPpn) = rootPpn := by
  have h1 := rootPpn.isLt; have h2 := asid.isLt
  apply BitVec.eq_of_toNat_eq
  exact bv_extract_pack _ 0 rootPpn.toNat (asid.toNat + 8 * 2 ^ 16)
    0 44 (by omega) (by omega) (by omega) (by omega)

private theorem mkSv39Pte_flags_lt (v r w x u g a d : Bool) :
    (if v then 1 else 0) + (if r then 2 else 0) + (if w then 4 else 0) +
    (if x then 8 else 0) + (if u then 16 else 0) + (if g then 32 else 0) +
    (if a then 64 else 0) + (if d then 128 else 0) < 1024 := by
  have hv : (if v then 1 else 0) ≤ 1 := by cases v <;> decide
  have hr : (if r then 2 else 0) ≤ 2 := by cases r <;> decide
  have hw : (if w then 4 else 0) ≤ 4 := by cases w <;> decide
  have hx : (if x then 8 else 0) ≤ 8 := by cases x <;> decide
  have hu : (if u then 16 else 0) ≤ 16 := by cases u <;> decide
  have hg : (if g then 32 else 0) ≤ 32 := by cases g <;> decide
  have ha : (if a then 64 else 0) ≤ 64 := by cases a <;> decide
  have hd : (if d then 128 else 0) ≤ 128 := by cases d <;> decide
  omega

theorem ptePpn_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    ptePpn (mkSv39Pte ppn v r w x u g a d) = ppn := by
  have hp := ppn.isLt
  have hf := mkSv39Pte_flags_lt v r w x u g a d
  let flags : Nat :=
    (if v then 1 else 0) + (if r then 2 else 0) + (if w then 4 else 0) +
    (if x then 8 else 0) + (if u then 16 else 0) + (if g then 32 else 0) +
    (if a then 64 else 0) + (if d then 128 else 0)
  apply BitVec.eq_of_toNat_eq
  unfold ptePpn mkSv39Pte; dsimp only
  exact bv_extract_pack _ flags ppn.toNat 0 10 44 (by omega) (by omega) (by omega) (by omega)

theorem pteReservedZero_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteReservedZero (mkSv39Pte ppn v r w x u g a d) = true := by
  have hp := ppn.isLt
  have hf := mkSv39Pte_flags_lt v r w x u g a d
  let flags : Nat :=
    (if v then 1 else 0) + (if r then 2 else 0) + (if w then 4 else 0) +
    (if x then 8 else 0) + (if u then 16 else 0) + (if g then 32 else 0) +
    (if a then 64 else 0) + (if d then 128 else 0)
  unfold pteReservedZero mkSv39Pte; dsimp only
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  exact bv_extract_pack _ (flags + ppn.toNat * 1024) 0 0 54 10 (by omega) (by omega) (by omega) (by omega)

private theorem testBit64_ofNat_lt (n k : Nat) (hk : k < 64) :
    testBit64 (BitVec.ofNat 64 n) k = decide (n / 2 ^ k % 2 = 1) := by
  unfold testBit64
  rw [BitVec.getLsbD_ofNat]
  simp only [hk, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases hmod : n / 2 ^ k % 2 with
  | zero => rfl
  | succ m =>
    have hlt : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm : m = 0 := by omega
    subst hm; rfl

private def boolBit (b : Bool) : Nat := if b then 1 else 0

private theorem boolBit_le_one (b : Bool) : boolBit b ≤ 1 := by
  cases b <;> decide

private theorem boolBit_false : boolBit false = 0 := rfl
private theorem boolBit_true  : boolBit true  = 1 := rfl

private theorem mkSv39Pte_eq_boolBits (ppn : BitVec 44) (v r w x u g a d : Bool) :
    mkSv39Pte ppn v r w x u g a d =
      BitVec.ofNat 64
        (boolBit v + boolBit r * 2 + boolBit w * 4 + boolBit x * 8 +
         boolBit u * 16 + boolBit g * 32 + boolBit a * 64 + boolBit d * 128 +
         ppn.toNat * 1024) := by
  unfold mkSv39Pte boolBit
  congr 1
  have h1 : (if r then 2 else 0) = (if r then 1 else 0) * 2 := by cases r <;> rfl
  have h2 : (if w then 4 else 0) = (if w then 1 else 0) * 4 := by cases w <;> rfl
  have h3 : (if x then 8 else 0) = (if x then 1 else 0) * 8 := by cases x <;> rfl
  have h4 : (if u then 16 else 0) = (if u then 1 else 0) * 16 := by cases u <;> rfl
  have h5 : (if g then 32 else 0) = (if g then 1 else 0) * 32 := by cases g <;> rfl
  have h6 : (if a then 64 else 0) = (if a then 1 else 0) * 64 := by cases a <;> rfl
  have h7 : (if d then 128 else 0) = (if d then 1 else 0) * 128 := by cases d <;> rfl
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem pte_flag_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) (k : Nat) (hk : k < 8) :
    testBit64 (mkSv39Pte ppn v r w x u g a d) k =
      decide ((boolBit v + boolBit r * 2 + boolBit w * 4 + boolBit x * 8 +
               boolBit u * 16 + boolBit g * 32 + boolBit a * 64 + boolBit d * 128 +
               ppn.toNat * 1024) / 2 ^ k % 2 = 1) := by
  rw [mkSv39Pte_eq_boolBits]
  exact testBit64_ofNat_lt _ k (by omega)

private theorem bool_decide_bit_eq (n : Nat) (b : Bool) (h : n % 2 = boolBit b) :
    decide (n % 2 = 1) = b := by
  rw [h]; cases b <;> rfl

@[simp] theorem pteV_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteV (mkSv39Pte ppn v r w x u g a d) = v := by
  unfold pteV; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 0 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 0 = 1 from rfl]
  have hv := boolBit_le_one v
  omega

@[simp] theorem pteR_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteR (mkSv39Pte ppn v r w x u g a d) = r := by
  unfold pteR; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 1 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 1 = 2 from rfl]
  have hv := boolBit_le_one v; have hr := boolBit_le_one r
  omega

@[simp] theorem pteW_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteW (mkSv39Pte ppn v r w x u g a d) = w := by
  unfold pteW; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 2 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 2 = 4 from rfl]
  have hv := boolBit_le_one v; have hr := boolBit_le_one r; have hw := boolBit_le_one w
  omega

@[simp] theorem pteX_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteX (mkSv39Pte ppn v r w x u g a d) = x := by
  unfold pteX; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 3 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 3 = 8 from rfl]
  have hv := boolBit_le_one v; have hr := boolBit_le_one r
  have hw := boolBit_le_one w; have hx := boolBit_le_one x
  omega

@[simp] theorem pteU_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteU (mkSv39Pte ppn v r w x u g a d) = u := by
  unfold pteU; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 4 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 4 = 16 from rfl]
  have hv := boolBit_le_one v; have hr := boolBit_le_one r
  have hw := boolBit_le_one w; have hx := boolBit_le_one x; have hu := boolBit_le_one u
  omega

@[simp] theorem pteA_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteA (mkSv39Pte ppn v r w x u g a d) = a := by
  unfold pteA; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 6 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 6 = 64 from rfl]
  have hv := boolBit_le_one v; have hr := boolBit_le_one r; have hw := boolBit_le_one w
  have hx := boolBit_le_one x; have hu := boolBit_le_one u; have hg := boolBit_le_one g
  have ha := boolBit_le_one a
  omega

@[simp] theorem pteD_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteD (mkSv39Pte ppn v r w x u g a d) = d := by
  unfold pteD; rw [pte_flag_mkSv39Pte _ _ _ _ _ _ _ _ _ 7 (by omega)]
  apply bool_decide_bit_eq
  rw [show (2 : Nat) ^ 7 = 128 from rfl]
  have hv := boolBit_le_one v; have hr := boolBit_le_one r; have hw := boolBit_le_one w
  have hx := boolBit_le_one x; have hu := boolBit_le_one u; have hg := boolBit_le_one g
  have ha := boolBit_le_one a; have hd := boolBit_le_one d
  omega

@[simp] theorem pteIsLeaf_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteIsLeaf (mkSv39Pte ppn v r w x u g a d) = (r || x) := by
  simp [pteIsLeaf]

@[simp] theorem pteWxOk_mkSv39Pte (ppn : BitVec 44) (v r w x u g a d : Bool) :
    pteWxOk (mkSv39Pte ppn v r w x u g a d) = !(w && x) := by
  simp [pteWxOk]

@[simp] theorem pteWellFormed_zero : pteWellFormed 0#64 = false := by decide

/-- Construct a byte-addressable physical memory image `Word → BitVec 8` from a 64-bit PTE
    table function `tbl : BitVec 44 → BitVec 9 → Word` (little-endian). -/
def mkPtMem (tbl : BitVec 44 → BitVec 9 → Word) : Word → BitVec 8 :=
  fun addr =>
    if addr.extractLsb' 56 8 == 0#8 then
      let pte := tbl (addr.extractLsb' 12 44) (addr.extractLsb' 3 9)
      pte.extractLsb' ((addr.extractLsb' 0 3).toNat * 8) 8
    else
      0#8

private theorem mkPtMem_pteByte (tbl : BitVec 44 → BitVec 9 → Word)
    (tablePpn : BitVec 44) (vpn : BitVec 9) (k : Nat) (hk : k < 8) :
    mkPtMem tbl (pteAddr tablePpn vpn + BitVec.ofNat 64 k) =
      (tbl tablePpn vpn).extractLsb' (k * 8) 8 := by
  have hp := tablePpn.isLt
  have hv := vpn.isLt
  have haddr : pteAddr tablePpn vpn + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k + vpn.toNat * 8 + tablePpn.toNat * 4096) := by
    apply BitVec.eq_of_toNat_eq
    unfold pteAddr paOfPpnOff
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : vpn.toNat * 8 < 4096 := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : vpn.toNat * 8 + tablePpn.toNat * 4096 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [haddr]
  unfold mkPtMem
  have h56 : ((BitVec.ofNat 64 (k + vpn.toNat * 8 + tablePpn.toNat * 4096)).extractLsb' 56 8) = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (k + vpn.toNat * 8 + tablePpn.toNat * 4096) 0 0 56 8
      (by omega) (by omega) (by omega) (by omega)
  have h12 : ((BitVec.ofNat 64 (k + vpn.toNat * 8 + tablePpn.toNat * 4096)).extractLsb' 12 44) = tablePpn := by
    apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ (k + vpn.toNat * 8) tablePpn.toNat 0 12 44
      (by omega) (by omega) (by omega) (by omega)
  have h3 : ((BitVec.ofNat 64 (k + vpn.toNat * 8 + tablePpn.toNat * 4096)).extractLsb' 3 9) = vpn := by
    apply BitVec.eq_of_toNat_eq
    exact bv_extract_pack _ k vpn.toNat tablePpn.toNat 3 9
      (by omega) (by omega) (by omega) (by omega)
  have h0 : ((BitVec.ofNat 64 (k + vpn.toNat * 8 + tablePpn.toNat * 4096)).extractLsb' 0 3).toNat = k := by
    exact bv_extract_pack _ 0 k (vpn.toNat + tablePpn.toNat * 512) 0 3
      (by omega) (by omega) (by omega) (by omega)
  simp only [h56, beq_self_eq_true, ↓reduceIte, h12, h3, h0]

private theorem nat_reassemble_u64_p (n : Nat) (h : n < 2 ^ 64) :
    (n / 1 % 2 ^ 8 +
     n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 +
     n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
     n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 +
     n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
     n / 2 ^ 40 % 2 ^ 8 * 2 ^ 40 +
     n / 2 ^ 48 % 2 ^ 8 * 2 ^ 48 +
     n / 2 ^ 56 % 2 ^ 8 * 2 ^ 56) % 2 ^ 64 = n := by
  have s7 := nat_div_mod_lt_p n (2 ^ 56) (2 ^ 8) (by omega)
  have s6 := nat_split_p n (2 ^ 48) (2 ^ 8)
  have s5 := nat_split_p n (2 ^ 40) (2 ^ 8)
  have s4 := nat_split_p n (2 ^ 32) (2 ^ 8)
  have s3 := nat_split_p n (2 ^ 24) (2 ^ 8)
  have s2 := nat_split_p n (2 ^ 16) (2 ^ 8)
  have s1 := nat_split_p n (2 ^ 8) (2 ^ 8)
  have s0 : n / 1 % 2 ^ 8 + n / 2 ^ 8 * 2 ^ 8 = n := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n (2 ^ 8)
  have hsum :
      n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
      n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 + n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
      n / 2 ^ 40 % 2 ^ 8 * 2 ^ 40 + n / 2 ^ 48 % 2 ^ 8 * 2 ^ 48 +
      n / 2 ^ 56 % 2 ^ 8 * 2 ^ 56 = n := by
    rw [s7]
    calc
      n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 + n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
          n / 2 ^ 40 % 2 ^ 8 * 2 ^ 40 + n / 2 ^ 48 % 2 ^ 8 * 2 ^ 48 +
          n / 2 ^ 56 * 2 ^ 56
        = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 + n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
          n / 2 ^ 40 % 2 ^ 8 * 2 ^ 40 +
          (n / 2 ^ 48 % 2 ^ 8 + n / (2 ^ 48 * 2 ^ 8) * 2 ^ 8) * 2 ^ 48 := by omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 + n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
          (n / 2 ^ 40 % 2 ^ 8 + n / (2 ^ 40 * 2 ^ 8) * 2 ^ 8) * 2 ^ 40 := by rw [s6]; omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 +
          (n / 2 ^ 32 % 2 ^ 8 + n / (2 ^ 32 * 2 ^ 8) * 2 ^ 8) * 2 ^ 32 := by rw [s5]; omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          (n / 2 ^ 24 % 2 ^ 8 + n / (2 ^ 24 * 2 ^ 8) * 2 ^ 8) * 2 ^ 24 := by rw [s4]; omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 +
          (n / 2 ^ 16 % 2 ^ 8 + n / (2 ^ 16 * 2 ^ 8) * 2 ^ 8) * 2 ^ 16 := by rw [s3]; omega
      _ = n / 1 % 2 ^ 8 +
          (n / 2 ^ 8 % 2 ^ 8 + n / (2 ^ 8 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 := by rw [s2]; omega
      _ = n := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt h]

/-- Reading any 8-byte PTE slot `(tablePpn, vpn)` from `mkPtMem tbl` returns `tbl tablePpn vpn`. -/
@[simp]
theorem readDword_mkPtMem (tbl : BitVec 44 → BitVec 9 → Word)
    (tablePpn : BitVec 44) (vpn : BitVec 9) :
    readDword (mkPtMem tbl) (pteAddr tablePpn vpn) = tbl tablePpn vpn := by
  have h0 : mkPtMem tbl (pteAddr tablePpn vpn) = (tbl tablePpn vpn).extractLsb' 0 8 := by
    have := mkPtMem_pteByte tbl tablePpn vpn 0 (by omega)
    simpa using this
  have h1 := mkPtMem_pteByte tbl tablePpn vpn 1 (by omega)
  have h2 := mkPtMem_pteByte tbl tablePpn vpn 2 (by omega)
  have h3 := mkPtMem_pteByte tbl tablePpn vpn 3 (by omega)
  have h4 := mkPtMem_pteByte tbl tablePpn vpn 4 (by omega)
  have h5 := mkPtMem_pteByte tbl tablePpn vpn 5 (by omega)
  have h6 := mkPtMem_pteByte tbl tablePpn vpn 6 (by omega)
  have h7 := mkPtMem_pteByte tbl tablePpn vpn 7 (by omega)
  apply BitVec.eq_of_toNat_eq
  unfold readDword
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_u64_p (tbl tablePpn vpn).toNat (tbl tablePpn vpn).isLt

/-- Inductive characterization of a resolved leaf PTE and effective 4 KiB PPN
    reachable from `rootPpn` in memory `mem` for virtual address `va`
    (enforcing non-leaf `D=A=U=0` at levels 2 and 1). -/
inductive Sv39Leaf (mem : Word → BitVec 8) (rootPpn : BitVec 44) (va : Word) :
    Word → BitVec 44 → Prop where
  | level2 (pte2 : Word)
      (hread2 : readDword mem (pteAddr rootPpn (vaVpn2 va)) = pte2)
      (hwf2 : pteWellFormed pte2 = true)
      (hleaf2 : pteIsLeaf pte2 = true)
      (halign1 : ptePpn1 pte2 = 0#9)
      (halign0 : ptePpn0 pte2 = 0#9) :
      Sv39Leaf mem rootPpn va pte2 (leafPpn2 pte2 va)
  | level1 (pte2 pte1 : Word)
      (hread2 : readDword mem (pteAddr rootPpn (vaVpn2 va)) = pte2)
      (hwf2 : pteWellFormed pte2 = true)
      (hptr2 : pteIsLeaf pte2 = false)
      (hnl2 : pteNonLeafReservedZero pte2 = true)
      (hread1 : readDword mem (pteAddr (ptePpn pte2) (vaVpn1 va)) = pte1)
      (hwf1 : pteWellFormed pte1 = true)
      (hleaf1 : pteIsLeaf pte1 = true)
      (halign0 : ptePpn0 pte1 = 0#9) :
      Sv39Leaf mem rootPpn va pte1 (leafPpn1 pte1 va)
  | level0 (pte2 pte1 pte0 : Word)
      (hread2 : readDword mem (pteAddr rootPpn (vaVpn2 va)) = pte2)
      (hwf2 : pteWellFormed pte2 = true)
      (hptr2 : pteIsLeaf pte2 = false)
      (hnl2 : pteNonLeafReservedZero pte2 = true)
      (hread1 : readDword mem (pteAddr (ptePpn pte2) (vaVpn1 va)) = pte1)
      (hwf1 : pteWellFormed pte1 = true)
      (hptr1 : pteIsLeaf pte1 = false)
      (hnl1 : pteNonLeafReservedZero pte1 = true)
      (hread0 : readDword mem (pteAddr (ptePpn pte1) (vaVpn0 va)) = pte0)
      (hwf0 : pteWellFormed pte0 = true)
      (hleaf0 : pteIsLeaf pte0 = true) :
      Sv39Leaf mem rootPpn va pte0 (ptePpn pte0)

/-- `Sv39Leaf` resolves a unique `(pte, effPpn)` for any fixed `(mem, rootPpn, va)`. -/
theorem Sv39Leaf.deterministic {mem : Word → BitVec 8} {rootPpn : BitVec 44} {va : Word}
    {pteA pteB : Word} {ppnA ppnB : BitVec 44}
    (hA : Sv39Leaf mem rootPpn va pteA ppnA)
    (hB : Sv39Leaf mem rootPpn va pteB ppnB) :
    pteA = pteB ∧ ppnA = ppnB := by
  match hA, hB with
  | .level2 p2 hr2 _ _ _ _, .level2 p2' hr2' _ _ _ _ =>
    have heq : p2 = p2' := hr2.symm.trans hr2'; subst heq; exact ⟨rfl, rfl⟩
  | .level2 p2 hr2 _ hl2 _ _, .level1 p2' _ hr2' _ hp2' _ _ _ _ _ =>
    have heq : p2 = p2' := hr2.symm.trans hr2'; rw [heq, hp2'] at hl2; cases hl2
  | .level2 p2 hr2 _ hl2 _ _, .level0 p2' _ _ hr2' _ hp2' _ _ _ _ _ _ _ _ =>
    have heq : p2 = p2' := hr2.symm.trans hr2'; rw [heq, hp2'] at hl2; cases hl2
  | .level1 p2 _ hr2 _ hp2 _ _ _ _ _, .level2 p2' hr2' _ hl2' _ _ =>
    have heq : p2 = p2' := hr2.symm.trans hr2'; rw [heq, hl2'] at hp2; cases hp2
  | .level1 p2 p1 hr2 _ _ _ hr1 _ _ _, .level1 p2' p1' hr2' _ _ _ hr1' _ _ _ =>
    have heq2 : p2 = p2' := hr2.symm.trans hr2'; subst heq2
    have heq1 : p1 = p1' := hr1.symm.trans hr1'; subst heq1; exact ⟨rfl, rfl⟩
  | .level1 p2 p1 hr2 _ _ _ hr1 _ hl1 _, .level0 p2' p1' _ hr2' _ _ _ hr1' _ hp1' _ _ _ _ =>
    have heq2 : p2 = p2' := hr2.symm.trans hr2'; subst heq2
    have heq1 : p1 = p1' := hr1.symm.trans hr1'; rw [heq1, hp1'] at hl1; cases hl1
  | .level0 p2 _ _ hr2 _ hp2 _ _ _ _ _ _ _ _, .level2 p2' hr2' _ hl2' _ _ =>
    have heq : p2 = p2' := hr2.symm.trans hr2'; rw [heq, hl2'] at hp2; cases hp2
  | .level0 p2 p1 _ hr2 _ _ _ hr1 _ hp1 _ _ _ _, .level1 p2' p1' hr2' _ _ _ hr1' _ hl1' _ =>
    have heq2 : p2 = p2' := hr2.symm.trans hr2'; subst heq2
    have heq1 : p1 = p1' := hr1.symm.trans hr1'; rw [heq1, hl1'] at hp1; cases hp1
  | .level0 p2 p1 p0 hr2 _ _ _ hr1 _ _ _ hr0 _ _, .level0 p2' p1' p0' hr2' _ _ _ hr1' _ _ _ hr0' _ _ =>
    have heq2 : p2 = p2' := hr2.symm.trans hr2'; subst heq2
    have heq1 : p1 = p1' := hr1.symm.trans hr1'; subst heq1
    have heq0 : p0 = p0' := hr0.symm.trans hr0'; subst heq0; exact ⟨rfl, rfl⟩

/-- Every successful `sv39Walk` resolves a reachable `Sv39Leaf` whose effective PPN equals
    `paPpn pa` and whose leaf PTE satisfies `ptePermOk`. -/
theorem sv39Walk_implies_leaf {mem : Word → BitVec 8} {va pa : Word}
    {root : BitVec 44} {mode : PrivMode} {acc : AccessType} {sum mxr : Bool}
    (h : sv39Walk mem root va mode acc sum mxr = some pa) :
    ∃ pte effPpn,
      Sv39Leaf mem root va pte effPpn ∧
      pa = paOfPpnOff effPpn (vaPageOff va) ∧
      paPpn pa = effPpn ∧
      ptePermOk pte mode acc sum mxr = true := by
  unfold sv39Walk at h
  cases hcan : isCanonicalSv39 va with
  | false => simp [hcan] at h
  | true =>
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    generalize hpte2 : readDword mem (pteAddr root (vaVpn2 va)) = pte2 at h
    cases hwf2 : pteWellFormed pte2 with
    | false => simp [hwf2] at h
    | true =>
      simp only [hwf2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hleaf2 : pteIsLeaf pte2 with
      | true =>
        simp only [hleaf2, ↓reduceIte] at h
        cases hc2 : (ptePpn1 pte2 == 0#9 && ptePpn0 pte2 == 0#9 && ptePermOk pte2 mode acc sum mxr) with
        | false => simp [hc2] at h
        | true =>
          simp only [hc2, ↓reduceIte, Option.some.injEq] at h
          have ⟨h12, hperm⟩ := Bool.and_eq_true_iff.mp hc2
          have ⟨ha1, ha0⟩ := Bool.and_eq_true_iff.mp h12
          refine ⟨pte2, leafPpn2 pte2 va,
            Sv39Leaf.level2 pte2 hpte2 hwf2 hleaf2 (beq_iff_eq.mp ha1) (beq_iff_eq.mp ha0),
            h.symm, by rw [← h, paPpn_paOfPpnOff], hperm⟩
      | false =>
        simp only [hleaf2, Bool.false_eq_true, ↓reduceIte] at h
        cases hnl2 : pteNonLeafReservedZero pte2 with
        | false => simp [hnl2] at h
        | true =>
          simp only [hnl2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          generalize hpte1 : readDword mem (pteAddr (ptePpn pte2) (vaVpn1 va)) = pte1 at h
          cases hwf1 : pteWellFormed pte1 with
          | false => simp [hwf1] at h
          | true =>
            simp only [hwf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hleaf1 : pteIsLeaf pte1 with
            | true =>
              simp only [hleaf1, ↓reduceIte] at h
              cases hc1 : (ptePpn0 pte1 == 0#9 && ptePermOk pte1 mode acc sum mxr) with
              | false => simp [hc1] at h
              | true =>
                simp only [hc1, ↓reduceIte, Option.some.injEq] at h
                have ⟨ha0, hperm⟩ := Bool.and_eq_true_iff.mp hc1
                refine ⟨pte1, leafPpn1 pte1 va,
                  Sv39Leaf.level1 pte2 pte1 hpte2 hwf2 hleaf2 hnl2 hpte1 hwf1 hleaf1 (beq_iff_eq.mp ha0),
                  h.symm, by rw [← h, paPpn_paOfPpnOff], hperm⟩
            | false =>
              simp only [hleaf1, Bool.false_eq_true, ↓reduceIte] at h
              cases hnl1 : pteNonLeafReservedZero pte1 with
              | false => simp [hnl1] at h
              | true =>
                simp only [hnl1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                generalize hpte0 : readDword mem (pteAddr (ptePpn pte1) (vaVpn0 va)) = pte0 at h
                cases hwf0 : pteWellFormed pte0 with
                | false => simp [hwf0] at h
                | true =>
                  cases hleaf0 : pteIsLeaf pte0 with
                  | false => simp [hwf0, hleaf0] at h
                  | true =>
                    simp only [hwf0, hleaf0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
                    cases hperm : ptePermOk pte0 mode acc sum mxr with
                    | false => simp [hperm] at h
                    | true =>
                      simp only [hperm, ↓reduceIte, Option.some.injEq] at h
                      refine ⟨pte0, ptePpn pte0,
                        Sv39Leaf.level0 pte2 pte1 pte0 hpte2 hwf2 hleaf2 hnl2 hpte1 hwf1 hleaf1 hnl1
                          hpte0 hwf0 hleaf0,
                        h.symm, by rw [← h, paPpn_paOfPpnOff], hperm⟩

/-- Non-leaf Sv39 PTEs with any of `D`, `A`, or `U` set are rejected by `sv39Walk`. -/
theorem sv39Walk_rejects_nonleaf_l2_dau (mem : Word → BitVec 8) (root : BitVec 44) (va : Word)
    (mode : PrivMode) (acc : AccessType) (sum mxr : Bool)
    (hptr : pteIsLeaf (readDword mem (pteAddr root (vaVpn2 va))) = false)
    (hdau : (pteD (readDword mem (pteAddr root (vaVpn2 va))) ||
             pteA (readDword mem (pteAddr root (vaVpn2 va))) ||
             pteU (readDword mem (pteAddr root (vaVpn2 va)))) = true) :
    sv39Walk mem root va mode acc sum mxr = none := by
  unfold sv39Walk
  cases isCanonicalSv39 va <;> simp [hptr, pteNonLeafReservedZero, hdau]

/-- W^X policy invariant: every reachable leaf PTE of `rootPpn` satisfies `!(W ∧ X)`. -/
def Sv39WxEnforced (mem : Word → BitVec 8) (rootPpn : BitVec 44) : Prop :=
  ∀ va pte effPpn, Sv39Leaf mem rootPpn va pte effPpn → pteWxOk pte = true

/-- W^X Isolation Theorem: under `Sv39WxEnforced`, NO virtual address can be simultaneously
    translated for `.Write` and `.Exec` under ANY privilege modes or `SUM`/`MXR` settings. -/
theorem sv39_wx_no_write_and_exec
    {mem : Word → BitVec 8} {rootPpn : BitVec 44}
    (hwx : Sv39WxEnforced mem rootPpn)
    {va paW paE : Word} {mW mE : PrivMode} {sW sE xW xE : Bool}
    (hW : sv39Walk mem rootPpn va mW .Write sW xW = some paW)
    (hE : sv39Walk mem rootPpn va mE .Exec  sE xE = some paE) :
    False := by
  obtain ⟨pteW_, ppnW, hleafW, _, _, hpermW⟩ := sv39Walk_implies_leaf hW
  obtain ⟨pteE_, ppnE, hleafE, _, _, hpermE⟩ := sv39Walk_implies_leaf hE
  have ⟨heq, _⟩ := hleafW.deterministic hleafE
  subst heq
  have hwxLeaf := hwx va pteW_ ppnW hleafW
  unfold ptePermOk at hpermW hpermE
  unfold pteWxOk at hwxLeaf
  cases hwb : pteW pteW_ <;> cases hxb : pteX pteW_ <;> simp_all

/-- When `mstatus.MPRV = 1` and `mstatus.MPP = S`, M-mode loads/stores translate through Sv39
    using S-mode privilege (`SUM`/`MXR` from `mstatus`), while M-mode instruction fetches
    bypass translation. -/
theorem sv39Translate_mprv_applies_to_data_not_exec
    (mem : Word → BitVec 8) (satp va mstatus : Word)
    (hsatp : satpMode satp = SATP_MODE_SV39)
    (hmprv : mstatusMprv mstatus = true)
    (hmpp : mstatusMpp mstatus = some .S) :
    sv39Translate mem satp va .M .Read mstatus =
      sv39Walk mem (satpRootPpn satp) va .S .Read (mstatusSum mstatus) (mstatusMxr mstatus) ∧
    sv39Translate mem satp va .M .Write mstatus =
      sv39Walk mem (satpRootPpn satp) va .S .Write (mstatusSum mstatus) (mstatusMxr mstatus) ∧
    sv39Translate mem satp va .M .Exec mstatus = some va := by
  have hne : (SATP_MODE_SV39 == SATP_MODE_BARE) = false := by decide
  have hMM : (PrivMode.M == PrivMode.M) = true := rfl
  have hSM : (PrivMode.S == PrivMode.M) = false := rfl
  have hRE : (AccessType.Read != AccessType.Exec) = true := rfl
  have hWE : (AccessType.Write != AccessType.Exec) = true := rfl
  have hEE : (AccessType.Exec != AccessType.Exec) = false := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold sv39Translate effectivePrivMode
    simp [hMM, hSM, hRE, hmprv, hmpp, hsatp, hne]
  · unfold sv39Translate effectivePrivMode
    simp [hMM, hSM, hWE, hmprv, hmpp, hsatp, hne]
  · unfold sv39Translate effectivePrivMode
    simp [hMM, hEE]

/-- Every reachable effective 4 KiB leaf PPN of `rootPpn` lies in the half-open PPN range `[lo, hi)`. -/
def Sv39LeavesInRange (mem : Word → BitVec 8) (rootPpn : BitVec 44) (lo hi : Nat) : Prop :=
  ∀ va pte effPpn, Sv39Leaf mem rootPpn va pte effPpn → lo ≤ effPpn.toNat ∧ effPpn.toNat < hi

/-- Page-Table Isolation Theorem: two Sv39 address spaces whose reachable leaf PPNs lie in
    disjoint physical frame ranges `[lo1, hi1)` and `[lo2, hi2)` cannot alias any physical
    4 KiB frame or any physical byte address. -/
theorem sv39_disjoint_mappings_isolated
    {mem : Word → BitVec 8}
    {root1 root2 : BitVec 44} {lo1 hi1 lo2 hi2 : Nat}
    (h1 : Sv39LeavesInRange mem root1 lo1 hi1)
    (h2 : Sv39LeavesInRange mem root2 lo2 hi2)
    (hdisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1)
    {va1 va2 pa1 pa2 : Word}
    {m1 m2 : PrivMode} {a1 a2 : AccessType} {s1 s2 x1 x2 : Bool}
    (hw1 : sv39Walk mem root1 va1 m1 a1 s1 x1 = some pa1)
    (hw2 : sv39Walk mem root2 va2 m2 a2 s2 x2 = some pa2) :
    paPpn pa1 ≠ paPpn pa2 ∧ pa1 ≠ pa2 := by
  obtain ⟨pte1, ppn1, hleaf1, _, hppn1, _⟩ := sv39Walk_implies_leaf hw1
  obtain ⟨pte2, ppn2, hleaf2, _, hppn2, _⟩ := sv39Walk_implies_leaf hw2
  have hr1 := h1 va1 pte1 ppn1 hleaf1
  have hr2 := h2 va2 pte2 ppn2 hleaf2
  have hnePpn : paPpn pa1 ≠ paPpn pa2 := by
    intro heq
    rw [hppn1, hppn2] at heq
    have hnat := congrArg BitVec.toNat heq
    omega
  refine ⟨hnePpn, ?_⟩
  intro hpa
  exact hnePpn (congrArg paPpn hpa)

/-- User-Mode Permission Isolation Lemma: `ptePermOk` always rejects U-mode access to any
    supervisor-only (`U = 0`) PTE, regardless of `acc`, `sum`, or `mxr`. -/
theorem ptePermOk_user_denied_when_U_false (pte : Word) (acc : AccessType) (sum mxr : Bool)
    (hU : pteU pte = false) :
    ptePermOk pte .U acc sum mxr = false := by
  unfold ptePermOk
  simp [hU]

/-- User-Mode Supervisor-Page Isolation Theorem: if every reachable leaf PTE for `va` in
    `rootPpn` is supervisor-only (`U = 0`), then User mode (`PrivMode.U`) can NEVER read,
    write, or execute `va`. -/
theorem sv39_user_cannot_access_supervisor_page
    {mem : Word → BitVec 8} {rootPpn : BitVec 44} {va : Word}
    (hSup : ∀ pte effPpn, Sv39Leaf mem rootPpn va pte effPpn → pteU pte = false)
    (acc : AccessType) (sum mxr : Bool) :
    sv39Walk mem rootPpn va .U acc sum mxr = none := by
  cases hw : sv39Walk mem rootPpn va .U acc sum mxr with
  | none => rfl
  | some pa =>
    obtain ⟨pte, effPpn, hleaf, _, _, hperm⟩ := sv39Walk_implies_leaf hw
    have hU := hSup pte effPpn hleaf
    have hfalse := ptePermOk_user_denied_when_U_false pte acc sum mxr hU
    rw [hfalse] at hperm
    cases hperm

/-- Address-space-wide User/Supervisor Isolation: if an Sv39 page table marks all frames
    in a supervisor PPN range `[supLo, supHi)` with `U = 0`, then User mode can never
    translate ANY virtual address into any physical frame inside `[supLo, supHi)`. -/
theorem sv39_user_cannot_translate_into_supervisor_frames
    {mem : Word → BitVec 8} {rootPpn : BitVec 44} {supLo supHi : Nat}
    (hSupFrames : ∀ va pte effPpn,
      Sv39Leaf mem rootPpn va pte effPpn →
      supLo ≤ effPpn.toNat → effPpn.toNat < supHi → pteU pte = false)
    {va pa : Word} (acc : AccessType) (sum mxr : Bool)
    (hw : sv39Walk mem rootPpn va .U acc sum mxr = some pa) :
    (paPpn pa).toNat < supLo ∨ supHi ≤ (paPpn pa).toNat := by
  obtain ⟨pte, effPpn, hleaf, _, hppn, hperm⟩ := sv39Walk_implies_leaf hw
  rw [hppn]
  by_cases hge : supLo ≤ effPpn.toNat
  · by_cases hlt : effPpn.toNat < supHi
    · have hU := hSupFrames va pte effPpn hleaf hge hlt
      have hfalse := ptePermOk_user_denied_when_U_false pte acc sum mxr hU
      rw [hfalse] at hperm
      cases hperm
    · exact Or.inr (Nat.le_of_not_lt hlt)
  · exact Or.inl (Nat.lt_of_not_ge hge)

end Wrela.Isa.Rv64Priv
