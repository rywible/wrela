/-
  WrelaTargets.Isa.Rv64Priv: Audited, zero-dependency Privileged RISC-V (RV64) architecture
  model for QEMU `-machine virt` (M-mode, S-mode, U-mode), CSR file, trap/IRQ delivery,
  exact 32-bit privileged instruction encodings with bidirectional encode/decode
  round-trip proofs, and 3-level Sv39 page-table translation with page-table
  isolation and user/supervisor protection theorems.
-/

import WrelaCore.Isa.Rv64
import WrelaTargets.Devices.Uart16550
import WrelaTargets.Devices.VirtioBlk

namespace WrelaTargets.Isa.Rv64Priv

open WrelaCore.Isa.Rv64
open WrelaTargets.Devices.Uart16550
open WrelaTargets.Devices.VirtioBlk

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
def CSR_SEED     : BitVec 12 := 0x015#12  -- Zkr entropy CSR (exclusively decoded by `Rv64.decodeExt`)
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

/-- Privileged RISC-V instructions (Zicsr and SYSTEM trap/return/TLB/wait).
    `FENCE`/`FENCE.TSO` (`op = 0x0f`) and Zkr `seed` (`CSR_SEED = 0x015`) are
    exclusively owned by `WrelaCore.Isa.Rv64.decodeExt`, ensuring a strict three-way
    partition across `Rv64.decode`, `Rv64.decodeExt`, and `Rv64Priv.decodePriv`. -/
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
  deriving DecidableEq, BEq, Repr

/-- Side condition for a `PrivInstr` to lie outside the Zkr `CSR_SEED` (`0x015`)
    slot owned exclusively by `Rv64.decodeExt`. -/
def PrivInstr.validEncoding : PrivInstr → Bool
  | .CSRRW _ _ csr => csr != CSR_SEED
  | .CSRRS _ _ csr => csr != CSR_SEED
  | .CSRRC _ _ csr => csr != CSR_SEED
  | _              => true

/-- Standard 32-bit machine encoding for privileged instructions (strictly opcode `0x73`). -/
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

/-- Decode a 32-bit machine word into a `PrivInstr`, or `none` if not a recognized
    privileged instruction. Explicitly excludes `CSR_SEED = 0x015` and `op = 0x0f`
    (`FENCE`/`FENCE.TSO`) so `decodePriv` is strictly disjoint from BOTH `Rv64.decode`
    AND `Rv64.decodeExt`. -/
def decodePriv (w : InstWord) : Option PrivInstr :=
  let op := (w.extractLsb' 0 7).toNat
  let f3 := (w.extractLsb' 12 3).toNat
  if op == 0x73 then
    if f3 == 0x1 then
      let csr := w.extractLsb' 20 12
      if csr == CSR_SEED then none
      else some (.CSRRW (Reg.ofBitVec5 (w.extractLsb' 7 5))
                        (Reg.ofBitVec5 (w.extractLsb' 15 5))
                        csr)
    else if f3 == 0x2 then
      let csr := w.extractLsb' 20 12
      if csr == CSR_SEED then none
      else some (.CSRRS (Reg.ofBitVec5 (w.extractLsb' 7 5))
                        (Reg.ofBitVec5 (w.extractLsb' 15 5))
                        csr)
    else if f3 == 0x3 then
      let csr := w.extractLsb' 20 12
      if csr == CSR_SEED then none
      else some (.CSRRC (Reg.ofBitVec5 (w.extractLsb' 7 5))
                        (Reg.ofBitVec5 (w.extractLsb' 15 5))
                        csr)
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

/-- Forward round-trip theorem: decoding the 32-bit encoding of any valid privileged
    instruction recovers the exact instruction. -/
theorem decodePriv_encodePriv (i : PrivInstr) (hv : i.validEncoding = true) :
    decodePriv (encodePriv i) = some i := by
  cases i with
  | CSRRW rd rs1 csr =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI csr rs1 0x1#3 rd 0x73#7
    have hne : (csr == CSR_SEED) = false := by
      simp [PrivInstr.validEncoding] at hv; exact beq_eq_false_iff_ne.mpr hv
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h20, hne, h7, h15, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | CSRRS rd rs1 csr =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI csr rs1 0x2#3 rd 0x73#7
    have hne : (csr == CSR_SEED) = false := by
      simp [PrivInstr.validEncoding] at hv; exact beq_eq_false_iff_ne.mpr hv
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h20, hne, h7, h15, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | CSRRC rd rs1 csr =>
    have ⟨h0, h7, h12, h15, h20⟩ := priv_extract_encI csr rs1 0x3#3 rd 0x73#7
    have hne : (csr == CSR_SEED) = false := by
      simp [PrivInstr.validEncoding] at hv; exact beq_eq_false_iff_ne.mpr hv
    unfold encodePriv decodePriv; dsimp only
    rw [h0, h12, h20, hne, h7, h15, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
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
      cases hc : (w.extractLsb' 20 12 == CSR_SEED) with
      | true => simp [hc] at h
      | false => simp [hc] at h; subst h; exact priv_reconstruct_encI w 0x1#3 0x73#7 hop hf3)
    apply of_ite_priv_nat (fun hf3 h => by
      cases hc : (w.extractLsb' 20 12 == CSR_SEED) with
      | true => simp [hc] at h
      | false => simp [hc] at h; subst h; exact priv_reconstruct_encI w 0x2#3 0x73#7 hop hf3)
    apply of_ite_priv_nat (fun hf3 h => by
      cases hc : (w.extractLsb' 20 12 == CSR_SEED) with
      | true => simp [hc] at h
      | false => simp [hc] at h; subst h; exact priv_reconstruct_encI w 0x3#3 0x73#7 hop hf3)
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
  intro h; cases h

/-- Privileged instruction opcode (`0x73`) is strictly disjoint from base RV64IM `decode`. -/
theorem decode_encodePriv_none (i : PrivInstr) : WrelaCore.Isa.Rv64.decode (encodePriv i) = none := by
  have hop : (encodePriv i).extractLsb' 0 7 = 0x73#7 := by
    cases i with
    | CSRRW rd rs1 csr => exact (priv_extract_encI csr rs1 0x1#3 rd 0x73#7).1
    | CSRRS rd rs1 csr => exact (priv_extract_encI csr rs1 0x2#3 rd 0x73#7).1
    | CSRRC rd rs1 csr => exact (priv_extract_encI csr rs1 0x3#3 rd 0x73#7).1
    | ECALL => rfl
    | EBREAK => rfl
    | MRET => rfl
    | SRET => rfl
    | WFI => rfl
    | SFENCE_VMA rs1 rs2 => exact (priv_extract_encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7).1
  unfold WrelaCore.Isa.Rv64.decode; dsimp only
  rw [hop]; rfl

/-- Privileged encodings (excluding `CSR_SEED = 0x015` and `op = 0x0f`) are strictly
    disjoint from `WrelaCore.Isa.Rv64.decodeExt` (closing the `CSR_SEED`/`FENCE` opcode collision!). -/
theorem decodeExt_encodePriv_none (i : PrivInstr) (hv : i.validEncoding = true) :
    WrelaCore.Isa.Rv64.decodeExt (encodePriv i) = none := by
  cases i with
  | CSRRW rd rs1 csr =>
    have ⟨h0, _, h12, _, h20⟩ := priv_extract_encI csr rs1 0x1#3 rd 0x73#7
    have hneNat : (csr.toNat == 0x015) = false := by
      simp [PrivInstr.validEncoding, bne, CSR_SEED] at hv
      rw [beq_eq_false_iff_ne]
      intro hnat
      exact hv (BitVec.eq_of_toNat_eq hnat)
    unfold encodePriv WrelaCore.Isa.Rv64.decodeExt; dsimp only
    rw [h0, h12, h20]
    cases ((encI csr rs1 0x1#3 rd 0x73#7).extractLsb' 15 5).toNat == 0 <;>
      simp [hneNat]
  | CSRRS rd rs1 csr =>
    have ⟨h0, _, h12, _, _⟩ := priv_extract_encI csr rs1 0x2#3 rd 0x73#7
    unfold encodePriv WrelaCore.Isa.Rv64.decodeExt; dsimp only; rw [h0, h12]; rfl
  | CSRRC rd rs1 csr =>
    have ⟨h0, _, h12, _, _⟩ := priv_extract_encI csr rs1 0x3#3 rd 0x73#7
    unfold encodePriv WrelaCore.Isa.Rv64.decodeExt; dsimp only; rw [h0, h12]; rfl
  | ECALL => rfl
  | EBREAK => rfl
  | MRET => rfl
  | SRET => rfl
  | WFI => rfl
  | SFENCE_VMA rs1 rs2 =>
    have ⟨h0, _, h12, _, _, _⟩ := priv_extract_encR 0x09#7 rs2 rs1 0x0#3 .x0 0x73#7
    unfold encodePriv WrelaCore.Isa.Rv64.decodeExt; dsimp only; rw [h0, h12]; rfl

/-- Unconditional partition theorem: no 32-bit word can decode under BOTH `decodePriv`
    and `Rv64.decode`. -/
theorem decodePriv_decode_disjoint (w : InstWord) :
    decodePriv w = none ∨ WrelaCore.Isa.Rv64.decode w = none := by
  cases hp : decodePriv w with
  | none => exact Or.inl rfl
  | some p =>
    right
    rw [← encodePriv_decodePriv hp]
    exact decode_encodePriv_none p

/-- Unconditional partition theorem: no 32-bit word can decode under BOTH `decodePriv`
    and `Rv64.decodeExt` (`CSR_SEED` and `FENCE`/`FENCE.TSO` are strictly separated!). -/
theorem decodePriv_decodeExt_disjoint (w : InstWord) :
    decodePriv w = none ∨ WrelaCore.Isa.Rv64.decodeExt w = none := by
  cases hp : decodePriv w with
  | none => exact Or.inl rfl
  | some p =>
    right
    have hv : p.validEncoding = true := by
      unfold decodePriv at hp; dsimp only at hp
      split at hp
      · split at hp
        · split at hp
          · cases hp
          · next hne =>
            cases hp
            simp only [PrivInstr.validEncoding, bne, Bool.not_eq_true']
            exact Bool.eq_false_iff.mpr hne
        · split at hp
          · split at hp
            · cases hp
            · next hne =>
              cases hp
              simp only [PrivInstr.validEncoding, bne, Bool.not_eq_true']
              exact Bool.eq_false_iff.mpr hne
          · split at hp
            · split at hp
              · cases hp
              · next hne =>
                cases hp
                simp only [PrivInstr.validEncoding, bne, Bool.not_eq_true']
                exact Bool.eq_false_iff.mpr hne
            · split at hp
              · split at hp
                · cases hp; rfl
                · split at hp
                  · cases hp; rfl
                  · split at hp
                    · cases hp; rfl
                    · split at hp
                      · cases hp; rfl
                      · split at hp
                        · cases hp; rfl
                        · split at hp
                          · cases hp; rfl
                          · cases hp
              · cases hp
      · cases hp
    rw [← encodePriv_decodePriv hp]
    exact decodeExt_encodePriv_none p hv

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

/-- Unified instruction sum across the three pairwise-disjoint RV64 decoders:
    base RV64IM (`Rv64.decode`), extensions (`Rv64.decodeExt`, including `FENCE`/`FENCE.TSO`/`seed`),
    and privileged SYSTEM/Zicsr (`Rv64Priv.decodePriv`). -/
inductive UnifiedInstr where
  | base (i : WrelaCore.Isa.Rv64.Instr)
  | ext  (e : WrelaCore.Isa.Rv64.ExtInstr)
  | priv (p : PrivInstr)
  deriving DecidableEq, BEq, Repr

/-- Unambiguous unified 32-bit instruction decoder. -/
def decodeUnified (w : InstWord) : Option UnifiedInstr :=
  match WrelaCore.Isa.Rv64.decode w with
  | some i => some (.base i)
  | none =>
    match WrelaCore.Isa.Rv64.decodeExt w with
    | some e => some (.ext e)
    | none =>
      match decodePriv w with
      | some p => some (.priv p)
      | none => none

/-- Combined base RV64IM + Extension (`FENCE`/Zbb/RVV/A/Zkr) + Privileged instruction decode check. -/
def isValidRv64OrPrivWord (w : InstWord) : Bool :=
  (decodeUnified w).isSome

theorem isValidRv64OrPrivWord_iff (w : InstWord) :
    isValidRv64OrPrivWord w = true ↔
    (∃ i, WrelaCore.Isa.Rv64.decode w = some i) ∨
    (∃ e, WrelaCore.Isa.Rv64.decodeExt w = some e) ∨
    (∃ p, decodePriv w = some p) := by
  unfold isValidRv64OrPrivWord decodeUnified
  cases hd : WrelaCore.Isa.Rv64.decode w with
  | some i => simp
  | none =>
    cases he : WrelaCore.Isa.Rv64.decodeExt w with
    | some e => simp
    | none =>
      cases hp : decodePriv w with
      | some p => simp
      | none => simp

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

/-! ## Physical Memory Protection (PMP: `pmpcfg0` / `pmpaddr0`) -/

/-- Extract the 8-bit configuration byte `pmp0cfg` (`pmpcfg0[7:0]`). -/
def pmp0Cfg (pmpcfg0 : Word) : BitVec 8 := pmpcfg0.extractLsb' 0 8

/-- Extract PMP entry 0 address-matching mode `A` (`pmp0cfg[4:3]`):
    `0 = OFF`, `1 = TOR`, `2 = NA4`, `3 = NAPOT`. -/
def pmp0Mode (pmpcfg0 : Word) : BitVec 2 := pmpcfg0.extractLsb' 3 2

def pmp0R (pmpcfg0 : Word) : Bool := testBit64 pmpcfg0 0
def pmp0W (pmpcfg0 : Word) : Bool := testBit64 pmpcfg0 1
def pmp0X (pmpcfg0 : Word) : Bool := testBit64 pmpcfg0 2
def pmp0L (pmpcfg0 : Word) : Bool := testBit64 pmpcfg0 7

/-- Count consecutive trailing 1-bits of a natural number up to `fuel` bits (used for NAPOT). -/
def trailingOnesAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 == 1 then 1 + trailingOnesAux fuel (n / 2) else 0

/-- True iff physical address `pa` matches PMP entry 0 (`pmpcfg0[7:0]`, `pmpaddr0`). -/
def pmp0Matches (pmpcfg0 pmpaddr0 pa : Word) : Bool :=
  match (pmp0Mode pmpcfg0).toNat with
  | 0 => false -- OFF
  | 1 => -- TOR: [0, pmpaddr0 << 2)
    decide (pa.toNat < pmpaddr0.toNat * 4)
  | 2 => -- NA4: [pmpaddr0 << 2, (pmpaddr0 << 2) + 4)
    let base := pmpaddr0.toNat * 4
    decide (base ≤ pa.toNat) && decide (pa.toNat < base + 4)
  | _ => -- NAPOT: naturally aligned power-of-two region of size 2^(k+3)
    let k := trailingOnesAux 54 pmpaddr0.toNat
    (pa.toNat / 2 ^ (k + 3)) == (pmpaddr0.toNat / 2 ^ (k + 1))

/-- Full RISC-V PMP access check for entry 0 (`pmpcfg0`/`pmpaddr0`):
    - If `pa` matches PMP entry 0:
      - Unlocked entry (`L = 0`) does not restrict M-mode;
      - Locked entry (`L = 1`) or S/U mode enforces exact `R`/`W`/`X` permission bits.
    - If `pa` does not match any PMP entry:
      - M-mode defaults to allow; S-mode and U-mode default to DENY. -/
def pmpCheck (mode : PrivMode) (pmpcfg0 pmpaddr0 pa : Word) (acc : AccessType) : Bool :=
  if pmp0Matches pmpcfg0 pmpaddr0 pa then
    if mode == .M && !pmp0L pmpcfg0 then
      true
    else
      match acc with
      | .Read  => pmp0R pmpcfg0
      | .Write => pmp0W pmpcfg0
      | .Exec  => pmp0X pmpcfg0
  else
    mode == .M

theorem pmpCheck_tor_allows_in_range (mode : PrivMode) (pmpaddr0 pa : Word) (acc : AccessType)
    (hlt : pa.toNat < pmpaddr0.toNat * 4) :
    pmpCheck mode 0x0f#64 pmpaddr0 pa acc = true := by
  have hm : pmp0Matches 0x0f#64 pmpaddr0 pa = true := by
    unfold pmp0Matches pmp0Mode
    have hmode : ((0x0f#64 : Word).extractLsb' 3 2).toNat = 1 := by decide
    rw [hmode]; exact decide_eq_true hlt
  unfold pmpCheck
  rw [hm]; simp only [↓reduceIte]
  cases mode <;> cases acc <;> decide

theorem pmpCheck_tor_denies_out_of_range (mode : PrivMode) (pmpcfg0 pmpaddr0 pa : Word)
    (acc : AccessType) (hNotM : mode ≠ .M)
    (hTor : pmp0Mode pmpcfg0 = 1#2)
    (hge : pmpaddr0.toNat * 4 ≤ pa.toNat) :
    pmpCheck mode pmpcfg0 pmpaddr0 pa acc = false := by
  have hm : pmp0Matches pmpcfg0 pmpaddr0 pa = false := by
    unfold pmp0Matches; rw [hTor]
    exact decide_eq_false (by omega)
  unfold pmpCheck; rw [hm]
  cases mode with
  | U => rfl
  | S => rfl
  | M => exact absurd rfl hNotM

theorem pmpCheck_off_denies_S_U (mode : PrivMode) (pmpaddr0 pa : Word) (acc : AccessType)
    (hNotM : mode ≠ .M) :
    pmpCheck mode 0#64 pmpaddr0 pa acc = false := by
  unfold pmpCheck pmp0Matches pmp0Mode
  cases mode with
  | U => rfl
  | S => rfl
  | M => exact absurd rfl hNotM

theorem pmpCheck_locked_enforces_M (pmpaddr0 pa : Word)
    (hlt : pa.toNat < pmpaddr0.toNat * 4) :
    -- Locked TOR entry (L=1, A=TOR, R=1, W=0, X=0 => 0x89) blocks M-mode Write/Exec!
    pmpCheck .M 0x89#64 pmpaddr0 pa .Read = true ∧
    pmpCheck .M 0x89#64 pmpaddr0 pa .Write = false ∧
    pmpCheck .M 0x89#64 pmpaddr0 pa .Exec = false := by
  have hm : pmp0Matches 0x89#64 pmpaddr0 pa = true := by
    unfold pmp0Matches pmp0Mode
    have hmode : ((0x89#64 : Word).extractLsb' 3 2).toNat = 1 := by decide
    rw [hmode]; exact decide_eq_true hlt
  unfold pmpCheck; rw [hm]
  refine ⟨by decide, by decide, by decide⟩

/-! ## Explicit Sv39 TLB Cache & `SFENCE.VMA` Invalidation -/

/-- Cached Sv39 4 KiB TLB entry binding `(vpn, asid)` to its resolved `(ppn, pte)`. -/
structure TlbEntry where
  vpn      : BitVec 27
  asid     : BitVec 16
  ppn      : BitVec 44
  pte      : Word
  isGlobal : Bool
  deriving DecidableEq, BEq, Repr

/-- Extract the full 27-bit Sv39 virtual page number `va[38:12]`. -/
def vaVpn27 (va : Word) : BitVec 27 := va.extractLsb' 12 27

/-- Lookup a matching entry in the explicit TLB cache. -/
def tlbLookup (tlb : List TlbEntry) (va : Word) (asid : BitVec 16) : Option TlbEntry :=
  let vpn := vaVpn27 va
  tlb.find? (fun e => e.vpn == vpn && (e.isGlobal || e.asid == asid))

/-- Insert a newly walked Sv39 leaf translation at the head of the bounded TLB (max 32 entries). -/
def tlbInsert (tlb : List TlbEntry) (entry : TlbEntry) : List TlbEntry :=
  (entry :: tlb.filter (fun e => !(e.vpn == entry.vpn && (e.isGlobal || e.asid == entry.asid)))).take 32

/-- Architectural `SFENCE.VMA rs1, rs2` TLB invalidation semantics (RISC-V Priv §4.2.1):
    - `rs1 = x0, rs2 = x0`: flush ALL TLB entries;
    - `rs1 = x0, rs2 ≠ x0`: flush all non-global entries matching `asid = rs2Val[15:0]`;
    - `rs1 ≠ x0, rs2 = x0`: flush all entries matching `vpn = vaVpn27 rs1Val`;
    - `rs1 ≠ x0, rs2 ≠ x0`: flush non-global entries matching BOTH `vpn` and `asid`. -/
def tlbFlush (tlb : List TlbEntry) (rs1Val rs2Val : Word) (rs1 rs2 : Reg) : List TlbEntry :=
  if rs1 == .x0 && rs2 == .x0 then
    []
  else if rs1 == .x0 then
    let asid := rs2Val.extractLsb' 0 16
    tlb.filter (fun e => e.isGlobal || e.asid != asid)
  else if rs2 == .x0 then
    let vpn := vaVpn27 rs1Val
    tlb.filter (fun e => e.vpn != vpn)
  else
    let vpn := vaVpn27 rs1Val
    let asid := rs2Val.extractLsb' 0 16
    tlb.filter (fun e => e.isGlobal || e.vpn != vpn || e.asid != asid)

@[simp]
theorem tlbFlush_all_empty (tlb : List TlbEntry) (v1 v2 : Word) :
    tlbFlush tlb v1 v2 .x0 .x0 = [] := rfl

theorem tlbFlush_vaddr_evicts (tlb : List TlbEntry) (va v2 : Word) (rs1 : Reg)
    (hne : rs1 ≠ .x0) (asid : BitVec 16) :
    tlbLookup (tlbFlush tlb va v2 rs1 .x0) va asid = none := by
  have h1 : (rs1 == .x0) = false := by
    cases rs1 <;> first | exact absurd rfl hne | rfl
  unfold tlbFlush tlbLookup
  simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [List.find?_eq_none]
  intro e he
  have hfilt := (List.mem_filter.mp he).2
  simp only [bne_iff_ne, ne_eq] at hfilt
  simp [hfilt]

/-- Fast 64-bit-word Sv39 page-table walk returning `(pa, leafPte, effPpn)` directly from
    a 64-bit aligned word reader `readDw` (proven identical to `sv39Walk` on `readDword mem`). -/
def sv39WalkDword (readDw : Word → Word) (rootPpn : BitVec 44) (va : Word)
    (mode : PrivMode) (acc : AccessType) (sum : Bool := false) (mxr : Bool := false) :
    Option (Word × Word × BitVec 44) :=
  if !isCanonicalSv39 va then
    none
  else
    let pte2 := readDw (pteAddr rootPpn (vaVpn2 va))
    if !pteWellFormed pte2 then
      none
    else if pteIsLeaf pte2 then
      if ptePpn1 pte2 == 0#9 && ptePpn0 pte2 == 0#9 && ptePermOk pte2 mode acc sum mxr then
        let eff := leafPpn2 pte2 va
        some (paOfPpnOff eff (vaPageOff va), pte2, eff)
      else none
    else if !pteNonLeafReservedZero pte2 then
      none
    else
      let pte1 := readDw (pteAddr (ptePpn pte2) (vaVpn1 va))
      if !pteWellFormed pte1 then
        none
      else if pteIsLeaf pte1 then
        if ptePpn0 pte1 == 0#9 && ptePermOk pte1 mode acc sum mxr then
          let eff := leafPpn1 pte1 va
          some (paOfPpnOff eff (vaPageOff va), pte1, eff)
        else none
      else if !pteNonLeafReservedZero pte1 then
        none
      else
        let pte0 := readDw (pteAddr (ptePpn pte1) (vaVpn0 va))
        if !pteWellFormed pte0 || !pteIsLeaf pte0 then
          none
        else if ptePermOk pte0 mode acc sum mxr then
          let eff := ptePpn pte0
          some (paOfPpnOff eff (vaPageOff va), pte0, eff)
        else none

/-- Equivalence theorem: `sv39WalkDword (readDword mem)` produces the EXACT same translated
    physical address (or `none` page fault) as `sv39Walk mem` on every input. -/
theorem sv39WalkDword_eq_sv39Walk (mem : Word → BitVec 8) (rootPpn : BitVec 44)
    (va : Word) (mode : PrivMode) (acc : AccessType) (sum mxr : Bool) :
    (sv39WalkDword (readDword mem) rootPpn va mode acc sum mxr).map Prod.fst =
      sv39Walk mem rootPpn va mode acc sum mxr := by
  unfold sv39WalkDword sv39Walk
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · split <;> rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · split <;> rfl
            · split
              · rfl
              · split
                · rfl
                · split <;> rfl

/-- Sv39 address translation with explicit TLB cache lookup and miss-refill. -/
def translateWithTlb (readDw : Word → Word) (tlb : List TlbEntry) (satp mstatus va : Word)
    (mode : PrivMode) (acc : AccessType) : Option (Word × List TlbEntry) :=
  match effectivePrivMode mode acc mstatus with
  | none => none
  | some effMode =>
    if effMode == .M || satpMode satp == SATP_MODE_BARE then
      some (va, tlb)
    else if satpMode satp == SATP_MODE_SV39 then
      if !isCanonicalSv39 va then
        none
      else
        let asid := satpAsid satp
        let sum := mstatusSum mstatus
        let mxr := mstatusMxr mstatus
        match tlbLookup tlb va asid with
        | some e =>
          if ptePermOk e.pte effMode acc sum mxr then
            some (paOfPpnOff e.ppn (vaPageOff va), tlb)
          else
            none
        | none =>
          match sv39WalkDword readDw (satpRootPpn satp) va effMode acc sum mxr with
          | none => none
          | some (pa, pte, effPpn) =>
            let entry : TlbEntry := {
              vpn      := vaVpn27 va
              asid     := asid
              ppn      := effPpn
              pte      := pte
              isGlobal := pteG pte
            }
            some (pa, tlbInsert tlb entry)
    else
      none

/-! ## Fast Functional Sparse Trie & Unified `PrivSystemState` -/

/-- LSB-indexed sparse binary trie for O(depth) kernel-reducible register and DRAM access
    with zero closure growth across thousands of execution steps. -/
inductive SparseTrie (α : Type) where
  | empty
  | leaf (v : α)
  | node (l r : SparseTrie α)
  deriving DecidableEq, BEq, Repr

/-- Read entry at `idx` in a `SparseTrie` of depth `d`. -/
def SparseTrie.get? {α : Type} : Nat → SparseTrie α → Nat → Option α
  | _, .empty, _ => none
  | 0, .leaf v, _ => some v
  | 0, .node _ _, _ => none
  | _ + 1, .leaf v, _ => some v
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then l.get? d (idx / 2) else r.get? d (idx / 2)

/-- Update entry at `idx` in a `SparseTrie` of depth `d`. -/
def SparseTrie.set {α : Type} : Nat → SparseTrie α → Nat → α → SparseTrie α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, idx, v =>
    if idx % 2 == 0 then .node (SparseTrie.set d .empty (idx / 2) v) .empty
    else .node .empty (SparseTrie.set d .empty (idx / 2) v)
  | d + 1, .leaf _, idx, v =>
    if idx % 2 == 0 then .node (SparseTrie.set d .empty (idx / 2) v) .empty
    else .node .empty (SparseTrie.set d .empty (idx / 2) v)
  | d + 1, .node l r, idx, v =>
    if idx % 2 == 0 then .node (l.set d (idx / 2) v) r
    else .node l (r.set d (idx / 2) v)

/-- Build a `SparseTrie` of depth `d` from `(index, value)` pairs. -/
def SparseTrie.ofPairs {α : Type} (d : Nat) (ps : List (Nat × α)) : SparseTrie α :=
  ps.foldl (fun t (k, v) => t.set d k v) .empty

/-- Build a `SparseTrie` of depth `d` from sequential elements starting at index `startIdx`. -/
def SparseTrie.ofListAt {α : Type} (d : Nat) (startIdx : Nat) (xs : List α) : SparseTrie α :=
  (xs.foldl (fun (acc : Nat × SparseTrie α) v => (acc.1 + 1, acc.2.set d acc.1 v)) (startIdx, .empty)).2

/-- Fast depth-5 register file (`x0` hardwired to `0#64`). -/
abbrev RegTree := SparseTrie Word

def RegTree.empty : RegTree := SparseTrie.empty

def RegTree.get (rt : RegTree) (r : Reg) : Word :=
  if r == .x0 then 0#64
  else (SparseTrie.get? 5 rt (Reg.toBitVec5 r).toNat).getD 0#64

def RegTree.set (rt : RegTree) (r : Reg) (v : Word) : RegTree :=
  if r == .x0 then rt
  else SparseTrie.set 5 rt (Reg.toBitVec5 r).toNat v

/-- DRAM window bounds `[0x8000_0000, 0x8002_0000)` (128 KiB = 16,384 64-bit dwords, depth 14). -/
def DRAM_WIN_BASE : Word := 0x80000000#64
def DRAM_WIN_END  : Word := 0x80020000#64

/-- True iff `pa` lies in the fast 128 KiB DRAM trie window `[0x8000_0000, 0x8002_0000)`. -/
def isDramWin (pa : Word) : Bool :=
  decide (0x80000000 ≤ pa.toNat) && decide (pa.toNat < 0x80020000)

/-- Fast hybrid DRAM backing store:
    - Mutable writes inside `[0x8000_0000, 0x8002_0000)` go into depth-14 `writes` trie,
    - Immutable ELF `.text`/`.rodata`/page-table dwords live in `roInit` trie + `baseDword` fallback,
    - Any physical address outside `[0x8000_0000, 0x8002_0000)` falls back to `extraMem`. -/
structure DramStore where
  writes    : SparseTrie Word := .empty
  roInit    : SparseTrie Word := .empty
  baseDword : Nat → Word := fun _ => 0#64
  extraMem  : Word → BitVec 8 := fun _ => 0#8

/-- Read aligned 64-bit dword `dwIdx` (`0..16383`) inside the DRAM window. -/
def DramStore.readDwordIdx (d : DramStore) (dwIdx : Nat) : Word :=
  match d.writes.get? 14 dwIdx with
  | some w => w
  | none =>
    match d.roInit.get? 14 dwIdx with
    | some w => w
    | none => d.baseDword dwIdx

/-- Read one byte from `DramStore` at physical address `pa`. -/
def DramStore.readByte (d : DramStore) (pa : Word) : BitVec 8 :=
  if isDramWin pa then
    let off := pa.toNat - 0x80000000
    (d.readDwordIdx (off / 8)).extractLsb' ((off % 8) * 8) 8
  else
    d.extraMem pa

/-- Write one byte into `DramStore` at physical address `pa`. -/
def DramStore.writeByte (d : DramStore) (pa : Word) (v : BitVec 8) : DramStore :=
  if isDramWin pa then
    let off := pa.toNat - 0x80000000
    let dwIdx := off / 8
    let shift := (off % 8) * 8
    let old := d.readDwordIdx dwIdx
    let mask := ~~~(0xFF#64 <<< shift)
    let nw := (old &&& mask) ||| (BitVec.zeroExtend 64 v <<< shift)
    { d with writes := d.writes.set 14 dwIdx nw }
  else
    { d with extraMem := WrelaCore.Isa.Rv64.writeByte d.extraMem pa v }

/-- Read a 16-bit little-endian halfword from `DramStore` at `pa`. -/
def DramStore.readHalf (d : DramStore) (pa : Word) : BitVec 16 :=
  if isDramWin pa && pa.toNat % 8 ≤ 6 then
    let off := pa.toNat - 0x80000000
    (d.readDwordIdx (off / 8)).extractLsb' ((off % 8) * 8) 16
  else
    let b0 := (d.readByte pa).toNat
    let b1 := (d.readByte (pa + 1#64)).toNat
    BitVec.ofNat 16 (b0 + b1 * 256)

/-- Write a 16-bit little-endian halfword into `DramStore` at `pa`. -/
def DramStore.writeHalf (d : DramStore) (pa : Word) (v : BitVec 16) : DramStore :=
  if isDramWin pa && pa.toNat % 8 ≤ 6 then
    let off := pa.toNat - 0x80000000
    let dwIdx := off / 8
    let shift := (off % 8) * 8
    let old := d.readDwordIdx dwIdx
    let mask := ~~~(0xFFFF#64 <<< shift)
    let nw := (old &&& mask) ||| (BitVec.zeroExtend 64 v <<< shift)
    { d with writes := d.writes.set 14 dwIdx nw }
  else
    let d1 := d.writeByte pa (v.extractLsb' 0 8)
    d1.writeByte (pa + 1#64) (v.extractLsb' 8 8)

/-- Read a 32-bit little-endian word from `DramStore` at `pa`. -/
def DramStore.readWord (d : DramStore) (pa : Word) : BitVec 32 :=
  if isDramWin pa && pa.toNat % 8 ≤ 4 then
    let off := pa.toNat - 0x80000000
    (d.readDwordIdx (off / 8)).extractLsb' ((off % 8) * 8) 32
  else
    let b0 := (d.readByte pa).toNat
    let b1 := (d.readByte (pa + 1#64)).toNat
    let b2 := (d.readByte (pa + 2#64)).toNat
    let b3 := (d.readByte (pa + 3#64)).toNat
    BitVec.ofNat 32 (b0 + b1 * 256 + b2 * 65536 + b3 * 16777216)

/-- Write a 32-bit little-endian word into `DramStore` at `pa`. -/
def DramStore.writeWord (d : DramStore) (pa : Word) (v : BitVec 32) : DramStore :=
  if isDramWin pa && pa.toNat % 8 ≤ 4 then
    let off := pa.toNat - 0x80000000
    let dwIdx := off / 8
    let shift := (off % 8) * 8
    let old := d.readDwordIdx dwIdx
    let mask := ~~~(0xFFFFFFFF#64 <<< shift)
    let nw := (old &&& mask) ||| (BitVec.zeroExtend 64 v <<< shift)
    { d with writes := d.writes.set 14 dwIdx nw }
  else
    let d1 := d.writeByte pa (v.extractLsb' 0 8)
    let d2 := d1.writeByte (pa + 1#64) (v.extractLsb' 8 8)
    let d3 := d2.writeByte (pa + 2#64) (v.extractLsb' 16 8)
    d3.writeByte (pa + 3#64) (v.extractLsb' 24 8)

/-- Read a 64-bit little-endian dword from `DramStore` at `pa`. -/
def DramStore.readDword (d : DramStore) (pa : Word) : Word :=
  if isDramWin pa && pa.toNat % 8 == 0 then
    d.readDwordIdx ((pa.toNat - 0x80000000) / 8)
  else
    let lo := d.readWord pa
    let hi := d.readWord (pa + 4#64)
    BitVec.zeroExtend 64 lo ||| (BitVec.zeroExtend 64 hi <<< 32)

/-- Write a 64-bit little-endian dword into `DramStore` at `pa`. -/
def DramStore.writeDword (d : DramStore) (pa : Word) (v : Word) : DramStore :=
  if isDramWin pa && pa.toNat % 8 == 0 then
    { d with writes := d.writes.set 14 ((pa.toNat - 0x80000000) / 8) v }
  else
    let d1 := d.writeWord pa (v.extractLsb' 0 32)
    d1.writeWord (pa + 4#64) (v.extractLsb' 32 32)

/-- Pack a list of 32-bit `InstWord`s into consecutive 64-bit little-endian dwords. -/
def packInstWordsToDwords : List InstWord → List Word
  | [] => []
  | [w0] => [BitVec.zeroExtend 64 w0]
  | w0 :: w1 :: rest =>
    (BitVec.zeroExtend 64 w0 ||| (BitVec.zeroExtend 64 w1 <<< 32)) :: packInstWordsToDwords rest

/-- `VirtioRamOps` instance connecting `VirtioMmioDevice` DMA directly to `DramStore`. -/
def dramVirtioOps : VirtioRamOps DramStore :=
  { readByte   := DramStore.readByte
    writeByte  := DramStore.writeByte
    readHalf   := DramStore.readHalf
    writeHalf  := DramStore.writeHalf
    readWord   := DramStore.readWord
    writeWord  := DramStore.writeWord
    readDword  := DramStore.readDword
    writeDword := DramStore.writeDword }

/-! ## Unified Privileged RV64 + MMIO System Execution (`stepPriv`) -/

/-- QEMU `virt` SiFive Test Finisher MMIO address and exit codes. -/
def SIFIVE_TEST_BASE        : Word := 0x00100000#64
def SIFIVE_FINISHER_PASS    : BitVec 32 := 0x5555#32
def SIFIVE_FINISHER_FAIL_LO : BitVec 32 := 0x3333#32

/-- Complete unified M/S/U-mode RV64IM + Privileged + Sv39/TLB + PMP + MMIO system state
    modeling QEMU `-machine virt` (`UART16550` at `0x1000_0000`, `VirtioBlk` at `0x1000_1000`,
    and SiFive Test Finisher at `0x0010_0000`). -/
structure PrivSystemState where
  regs      : RegTree := RegTree.empty
  pc        : Word := 0x80000000#64
  priv      : PrivMode := .M
  csrs      : CsrFile := {}
  tlb       : List TlbEntry := []
  dram      : DramStore := {}
  uart      : Uart16550State := {}
  virtio    : VirtioMmioDevice := {}
  halted    : Bool := false
  exitCode  : Option Nat := none
  trapCount : Nat := 0

def PrivSystemState.getReg (s : PrivSystemState) (r : Reg) : Word := s.regs.get r
def PrivSystemState.setReg (s : PrivSystemState) (r : Reg) (v : Word) : PrivSystemState :=
  { s with regs := s.regs.set r v }

/-- Trap delegation check on `PrivSystemState`. -/
def sysIsDelegatedToS (s : PrivSystemState) (cause : TrapCause) : Bool :=
  if s.priv == .M then false
  else if cause.isInterrupt then testBit64 s.csrs.mideleg cause.code.toNat
  else testBit64 s.csrs.medeleg cause.code.toNat

/-- Deliver a synchronous exception or interrupt on `PrivSystemState` to `mtvec` or `stvec`
    (updating `mepc`/`mcause`/`mtval` or `sepc`/`scause`/`stval`, `mstatus`, privilege mode,
    and `trapCount`). NEVER returns silent `none`. -/
def takeSystemTrap (s : PrivSystemState) (cause : TrapCause) (tval : Word) : PrivSystemState :=
  if sysIsDelegatedToS s cause then
    let csrs' := { s.csrs with
      sepc    := s.pc
      scause  := cause.toWord
      stval   := tval
      mstatus := sstatusOnSTrap s.csrs.mstatus s.priv }
    { s with
      pc        := trapVectorTarget s.csrs.stvec cause
      priv      := .S
      csrs      := csrs'
      trapCount := s.trapCount + 1 }
  else
    let csrs' := { s.csrs with
      mepc    := s.pc
      mcause  := cause.toWord
      mtval   := tval
      mstatus := mstatusOnMTrap s.csrs.mstatus s.priv }
    { s with
      pc        := trapVectorTarget s.csrs.mtvec cause
      priv      := .M
      csrs      := csrs'
      trapCount := s.trapCount + 1 }

/-- Physical load helper routing `UART16550`, `VirtioBlk`, and `DramStore` by physical address `pa`. -/
def sysPhysLoad (s : PrivSystemState) (pa : Word) (width : Nat) (signed : Bool) :
    Word × PrivSystemState :=
  match width with
  | 1 =>
    let (b, s') :=
      if isUartAddr pa then
        let (v, u') := uartMmioRead s.uart pa
        (v, { s with uart := u' })
      else
        (s.dram.readByte pa, s)
    let w := if signed then BitVec.signExtend 64 b else BitVec.zeroExtend 64 b
    (w, s')
  | 2 =>
    let h := s.dram.readHalf pa
    let w := if signed then BitVec.signExtend 64 h else BitVec.zeroExtend 64 h
    (w, s)
  | 4 =>
    let v32 :=
      if isVirtioMmioAddr pa then s.virtio.mmioRead32 pa
      else s.dram.readWord pa
    let w := if signed then BitVec.signExtend 64 v32 else BitVec.zeroExtend 64 v32
    (w, s)
  | _ =>
    (s.dram.readDword pa, s)

/-- Physical store helper routing SiFive Test Finisher, `UART16550`, `VirtioBlk`, and `DramStore`. -/
def sysPhysStore (s : PrivSystemState) (pa : Word) (width : Nat) (val : Word) :
    PrivSystemState :=
  match width with
  | 1 =>
    let b := val.extractLsb' 0 8
    if isUartAddr pa then
      { s with uart := uartMmioWrite s.uart pa b }
    else
      { s with dram := s.dram.writeByte pa b }
  | 2 =>
    let h := val.extractLsb' 0 16
    { s with dram := s.dram.writeHalf pa h }
  | 4 =>
    let v32 := val.extractLsb' 0 32
    if pa == SIFIVE_TEST_BASE then
      if v32 == SIFIVE_FINISHER_PASS then
        { s with halted := true, exitCode := some 0 }
      else if (v32 &&& 0xFFFF#32) == SIFIVE_FINISHER_FAIL_LO then
        { s with halted := true, exitCode := some (v32.toNat / 65536) }
      else
        { s with halted := true, exitCode := some v32.toNat }
    else if isVirtioMmioAddr pa then
      let (v', dram') := s.virtio.mmioWrite32 dramVirtioOps s.dram pa v32
      { s with virtio := v', dram := dram' }
    else
      { s with dram := s.dram.writeWord pa v32 }
  | _ =>
    { s with dram := s.dram.writeDword pa val }

/-- Execute a translated + PMP-checked load instruction on `PrivSystemState`, trapping on
    misalignment, Sv39 page fault, or PMP access fault. -/
def execSysLoad (s : PrivSystemState) (rd : Reg) (va : Word) (width : Nat) (signed : Bool) :
    PrivSystemState :=
  if width > 1 && va.toNat % width != 0 then
    takeSystemTrap s TRAP_LOAD_MISALIGNED va
  else
    match translateWithTlb s.dram.readDword s.tlb s.csrs.satp s.csrs.mstatus va s.priv .Read with
    | none => takeSystemTrap s TRAP_LOAD_PAGE_FAULT va
    | some (pa, tlb') =>
      let s1 := { s with tlb := tlb' }
      let effPriv := (effectivePrivMode s.priv .Read s.csrs.mstatus).getD s.priv
      if !pmpCheck effPriv s.csrs.pmpcfg0 s.csrs.pmpaddr0 pa .Read then
        takeSystemTrap s1 TRAP_LOAD_ACCESS va
      else
        let (v, s2) := sysPhysLoad s1 pa width signed
        { (s2.setReg rd v) with pc := s.pc + 4#64 }

/-- Execute a translated + PMP-checked store instruction on `PrivSystemState`, trapping on
    misalignment, Sv39 page fault, or PMP access fault. -/
def execSysStore (s : PrivSystemState) (va : Word) (width : Nat) (val : Word) :
    PrivSystemState :=
  if width > 1 && va.toNat % width != 0 then
    takeSystemTrap s TRAP_STORE_MISALIGNED va
  else
    match translateWithTlb s.dram.readDword s.tlb s.csrs.satp s.csrs.mstatus va s.priv .Write with
    | none => takeSystemTrap s TRAP_STORE_PAGE_FAULT va
    | some (pa, tlb') =>
      let s1 := { s with tlb := tlb' }
      let effPriv := (effectivePrivMode s.priv .Write s.csrs.mstatus).getD s.priv
      if !pmpCheck effPriv s.csrs.pmpcfg0 s.csrs.pmpaddr0 pa .Write then
        takeSystemTrap s1 TRAP_STORE_ACCESS va
      else
        let s2 := sysPhysStore s1 pa width val
        if s2.halted then s2 else { s2 with pc := s.pc + 4#64 }

/-- Execute one base RV64IM instruction on `PrivSystemState`. -/
def execBaseInstrSys (s : PrivSystemState) (i : WrelaCore.Isa.Rv64.Instr) : PrivSystemState :=
  let pc4 := s.pc + 4#64
  match i with
  | .ADD rd rs1 rs2 => { (s.setReg rd (s.getReg rs1 + s.getReg rs2)) with pc := pc4 }
  | .SUB rd rs1 rs2 => { (s.setReg rd (s.getReg rs1 - s.getReg rs2)) with pc := pc4 }
  | .SLL rd rs1 rs2 => { (s.setReg rd (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64))) with pc := pc4 }
  | .SLT rd rs1 rs2 =>
    let res := if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64
    { (s.setReg rd res) with pc := pc4 }
  | .SLTU rd rs1 rs2 =>
    let res := if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64
    { (s.setReg rd res) with pc := pc4 }
  | .XOR rd rs1 rs2 => { (s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)) with pc := pc4 }
  | .SRL rd rs1 rs2 =>
    { (s.setReg rd (BitVec.ushiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))) with pc := pc4 }
  | .SRA rd rs1 rs2 =>
    { (s.setReg rd (BitVec.sshiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))) with pc := pc4 }
  | .OR rd rs1 rs2  => { (s.setReg rd (s.getReg rs1 ||| s.getReg rs2)) with pc := pc4 }
  | .AND rd rs1 rs2 => { (s.setReg rd (s.getReg rs1 &&& s.getReg rs2)) with pc := pc4 }
  | .ADDI rd rs1 imm => { (s.setReg rd (s.getReg rs1 + BitVec.signExtend 64 imm)) with pc := pc4 }
  | .SLTI rd rs1 imm =>
    let res := if BitVec.slt (s.getReg rs1) (BitVec.signExtend 64 imm) then 1#64 else 0#64
    { (s.setReg rd res) with pc := pc4 }
  | .SLTIU rd rs1 imm =>
    let res := if BitVec.ult (s.getReg rs1) (BitVec.signExtend 64 imm) then 1#64 else 0#64
    { (s.setReg rd res) with pc := pc4 }
  | .XORI rd rs1 imm => { (s.setReg rd (s.getReg rs1 ^^^ BitVec.signExtend 64 imm)) with pc := pc4 }
  | .ORI rd rs1 imm  => { (s.setReg rd (s.getReg rs1 ||| BitVec.signExtend 64 imm)) with pc := pc4 }
  | .ANDI rd rs1 imm => { (s.setReg rd (s.getReg rs1 &&& BitVec.signExtend 64 imm)) with pc := pc4 }
  | .SLLI rd rs1 sh  => { (s.setReg rd (s.getReg rs1 <<< sh.toNat)) with pc := pc4 }
  | .SRLI rd rs1 sh  => { (s.setReg rd (BitVec.ushiftRight (s.getReg rs1) sh.toNat)) with pc := pc4 }
  | .SRAI rd rs1 sh  => { (s.setReg rd (BitVec.sshiftRight (s.getReg rs1) sh.toNat)) with pc := pc4 }
  | .ADDW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) + BitVec.setWidth 32 (s.getReg rs2))
    { (s.setReg rd res) with pc := pc4 }
  | .SUBW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) - BitVec.setWidth 32 (s.getReg rs2))
    { (s.setReg rd res) with pc := pc4 }
  | .SLLW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) <<< ((s.getReg rs2).toNat % 32))
    { (s.setReg rd res) with pc := pc4 }
  | .SRLW rd rs1 rs2 =>
    let res := sext32 (BitVec.ushiftRight (BitVec.setWidth 32 (s.getReg rs1)) ((s.getReg rs2).toNat % 32))
    { (s.setReg rd res) with pc := pc4 }
  | .SRAW rd rs1 rs2 =>
    let res := sext32 (BitVec.sshiftRight (BitVec.setWidth 32 (s.getReg rs1)) ((s.getReg rs2).toNat % 32))
    { (s.setReg rd res) with pc := pc4 }
  | .ADDIW rd rs1 imm =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) + BitVec.signExtend 32 imm)
    { (s.setReg rd res) with pc := pc4 }
  | .SLLIW rd rs1 sh =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) <<< sh.toNat)
    { (s.setReg rd res) with pc := pc4 }
  | .SRLIW rd rs1 sh =>
    let res := sext32 (BitVec.ushiftRight (BitVec.setWidth 32 (s.getReg rs1)) sh.toNat)
    { (s.setReg rd res) with pc := pc4 }
  | .SRAIW rd rs1 sh =>
    let res := sext32 (BitVec.sshiftRight (BitVec.setWidth 32 (s.getReg rs1)) sh.toNat)
    { (s.setReg rd res) with pc := pc4 }
  | .LUI rd imm   => { (s.setReg rd (immU64 imm)) with pc := pc4 }
  | .AUIPC rd imm => { (s.setReg rd (s.pc + immU64 imm)) with pc := pc4 }
  | .LB rd rs1 imm  => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 1 true
  | .LH rd rs1 imm  => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 2 true
  | .LW rd rs1 imm  => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 4 true
  | .LD rd rs1 imm  => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 8 false
  | .LBU rd rs1 imm => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 1 false
  | .LHU rd rs1 imm => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 2 false
  | .LWU rd rs1 imm => execSysLoad s rd (s.getReg rs1 + BitVec.signExtend 64 imm) 4 false
  | .SB rs1 rs2 imm => execSysStore s (s.getReg rs1 + BitVec.signExtend 64 imm) 1 (s.getReg rs2)
  | .SH rs1 rs2 imm => execSysStore s (s.getReg rs1 + BitVec.signExtend 64 imm) 2 (s.getReg rs2)
  | .SW rs1 rs2 imm => execSysStore s (s.getReg rs1 + BitVec.signExtend 64 imm) 4 (s.getReg rs2)
  | .SD rs1 rs2 imm => execSysStore s (s.getReg rs1 + BitVec.signExtend 64 imm) 8 (s.getReg rs2)
  | .BEQ rs1 rs2 imm =>
    let tgt := if s.getReg rs1 == s.getReg rs2 then s.pc + BitVec.signExtend 64 imm else pc4
    { s with pc := tgt }
  | .BNE rs1 rs2 imm =>
    let tgt := if s.getReg rs1 != s.getReg rs2 then s.pc + BitVec.signExtend 64 imm else pc4
    { s with pc := tgt }
  | .BLT rs1 rs2 imm =>
    let tgt := if BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else pc4
    { s with pc := tgt }
  | .BGE rs1 rs2 imm =>
    let tgt := if !BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else pc4
    { s with pc := tgt }
  | .BLTU rs1 rs2 imm =>
    let tgt := if BitVec.ult (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else pc4
    { s with pc := tgt }
  | .BGEU rs1 rs2 imm =>
    let tgt := if !BitVec.ult (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else pc4
    { s with pc := tgt }
  | .JAL rd imm =>
    { (s.setReg rd pc4) with pc := s.pc + BitVec.signExtend 64 imm }
  | .JALR rd rs1 imm =>
    let tgt := (s.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64
    { (s.setReg rd pc4) with pc := tgt }
  | .MUL rd rs1 rs2 => { (s.setReg rd (s.getReg rs1 * s.getReg rs2)) with pc := pc4 }
  | .MULH rd rs1 rs2 =>
    let p : Int := (s.getReg rs1).toInt * (s.getReg rs2).toInt
    { (s.setReg rd (BitVec.ofInt 64 (p >>> 64))) with pc := pc4 }
  | .MULHSU rd rs1 rs2 =>
    let p : Int := (s.getReg rs1).toInt * Int.ofNat (s.getReg rs2).toNat
    { (s.setReg rd (BitVec.ofInt 64 (p >>> 64))) with pc := pc4 }
  | .MULHU rd rs1 rs2 =>
    let p : Nat := (s.getReg rs1).toNat * (s.getReg rs2).toNat
    { (s.setReg rd (BitVec.ofNat 64 (p / 2 ^ 64))) with pc := pc4 }
  | .DIV rd rs1 rs2   => { (s.setReg rd (rvDiv64  (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .DIVU rd rs1 rs2  => { (s.setReg rd (rvDivu64 (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .REM rd rs1 rs2   => { (s.setReg rd (rvRem64  (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .REMU rd rs1 rs2  => { (s.setReg rd (rvRemu64 (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .MULW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) * BitVec.setWidth 32 (s.getReg rs2))
    { (s.setReg rd res) with pc := pc4 }
  | .DIVW rd rs1 rs2  => { (s.setReg rd (rvDiv32  (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .DIVUW rd rs1 rs2 => { (s.setReg rd (rvDivu32 (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .REMW rd rs1 rs2  => { (s.setReg rd (rvRem32  (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }
  | .REMUW rd rs1 rs2 => { (s.setReg rd (rvRemu32 (s.getReg rs1) (s.getReg rs2))) with pc := pc4 }

/-- Helper: write CSR respecting PMP entry 0 lock bit `L`. -/
def writeCsrWithPmpLock (c : CsrFile) (addr : BitVec 12) (v : Word) : Option CsrFile :=
  if (addr == CSR_PMPCFG0 || addr == CSR_PMPADDR0) && pmp0L c.pmpcfg0 then
    some c
  else
    c.write addr v

/-- Execute one privileged instruction on `PrivSystemState`, trapping via `takeSystemTrap`
    with `TRAP_ILLEGAL_INSTR` on any privilege, TVM/TW/TSR, or unknown-CSR violation (NEVER `none`). -/
def execPrivInstrSys (s : PrivSystemState) (rawWord : InstWord) (p : PrivInstr) : PrivSystemState :=
  let pc4 := s.pc + 4#64
  let tval := BitVec.zeroExtend 64 rawWord
  match p with
  | .CSRRW rd rs1 csr =>
    if !csrAccessAllowedWithMstatus s.priv s.csrs.mstatus csr true then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      match s.csrs.read csr with
      | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
      | some oldVal =>
        match writeCsrWithPmpLock s.csrs csr (s.getReg rs1) with
        | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
        | some csrs' => { (s.setReg rd oldVal) with pc := pc4, csrs := csrs' }
  | .CSRRS rd rs1 csr =>
    let doWrite := rs1 != .x0
    if !csrAccessAllowedWithMstatus s.priv s.csrs.mstatus csr doWrite then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      match s.csrs.read csr with
      | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
      | some oldVal =>
        if doWrite then
          match writeCsrWithPmpLock s.csrs csr (oldVal ||| s.getReg rs1) with
          | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
          | some csrs' => { (s.setReg rd oldVal) with pc := pc4, csrs := csrs' }
        else
          { (s.setReg rd oldVal) with pc := pc4 }
  | .CSRRC rd rs1 csr =>
    let doWrite := rs1 != .x0
    if !csrAccessAllowedWithMstatus s.priv s.csrs.mstatus csr doWrite then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      match s.csrs.read csr with
      | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
      | some oldVal =>
        if doWrite then
          match writeCsrWithPmpLock s.csrs csr (oldVal &&& (~~~(s.getReg rs1))) with
          | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
          | some csrs' => { (s.setReg rd oldVal) with pc := pc4, csrs := csrs' }
        else
          { (s.setReg rd oldVal) with pc := pc4 }
  | .ECALL =>
    let cause := match s.priv with
      | .U => TRAP_ECALL_U
      | .S => TRAP_ECALL_S
      | .M => TRAP_ECALL_M
    takeSystemTrap s cause 0#64
  | .EBREAK =>
    takeSystemTrap s TRAP_BREAKPOINT s.pc
  | .MRET =>
    if s.priv != .M then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      match PrivMode.ofBits (s.csrs.mstatus.extractLsb' 11 2) with
      | none => takeSystemTrap s TRAP_ILLEGAL_INSTR tval
      | some nextPriv =>
        let csrs' := { s.csrs with mstatus := mstatusOnMret s.csrs.mstatus }
        { s with pc := s.csrs.mepc, priv := nextPriv, csrs := csrs' }
  | .SRET =>
    if s.priv == .U || (s.priv == .S && testBit64 s.csrs.mstatus 22) then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      let nextPriv : PrivMode := if testBit64 s.csrs.mstatus 8 then .S else .U
      let csrs' := { s.csrs with mstatus := sstatusOnSret s.csrs.mstatus }
      { s with pc := s.csrs.sepc, priv := nextPriv, csrs := csrs' }
  | .SFENCE_VMA rs1 rs2 =>
    if s.priv == .U || (s.priv == .S && testBit64 s.csrs.mstatus 20) then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      { s with
        pc  := pc4
        tlb := tlbFlush s.tlb (s.getReg rs1) (s.getReg rs2) rs1 rs2 }
  | .WFI =>
    if s.priv == .U || (s.priv == .S && testBit64 s.csrs.mstatus 21) then
      takeSystemTrap s TRAP_ILLEGAL_INSTR tval
    else
      { s with pc := pc4 }

/-- **Unified Total Privileged RV64 Single-Step Function (`stepPriv`)**:
    Fetches at `s.pc` through Sv39 + explicit TLB + PMP (`pmpcfg0`/`pmpaddr0`), decodes via
    the pairwise-disjoint `decodeUnified` (`Rv64.decode` / `Rv64.decodeExt` / `decodePriv`),
    executes M/S/U instructions with full MMIO dispatch (`Uart16550` at `0x1000_0000`,
    `VirtioBlk` at `0x1000_1000`, SiFive Test Finisher at `0x0010_0000`), and traps cleanly
    to `mtvec`/`stvec` on ANY illegal instruction, page fault, misalignment, or PMP fault
    (NEVER returning silent `none`!). -/
def stepPriv (s : PrivSystemState) : PrivSystemState :=
  if s.halted then
    s
  else if s.pc.toNat % 4 != 0 then
    takeSystemTrap s TRAP_INSTR_MISALIGNED s.pc
  else
    match translateWithTlb s.dram.readDword s.tlb s.csrs.satp s.csrs.mstatus s.pc s.priv .Exec with
    | none => takeSystemTrap s TRAP_INSTR_PAGE_FAULT s.pc
    | some (paPc, tlb') =>
      let s1 := { s with tlb := tlb' }
      if !pmpCheck s.priv s.csrs.pmpcfg0 s.csrs.pmpaddr0 paPc .Exec then
        takeSystemTrap s1 TRAP_INSTR_ACCESS s.pc
      else
        let rawWord := s1.dram.readWord paPc
        match decodeUnified rawWord with
        | none =>
          takeSystemTrap s1 TRAP_ILLEGAL_INSTR (BitVec.zeroExtend 64 rawWord)
        | some (.base i) =>
          execBaseInstrSys s1 i
        | some (.ext e) =>
          match e with
          | .fence _ _ | .fence_tso => { s1 with pc := s.pc + 4#64 }
          | _ => takeSystemTrap s1 TRAP_ILLEGAL_INSTR (BitVec.zeroExtend 64 rawWord)
        | some (.priv p) =>
          execPrivInstrSys s1 rawWord p

/-- Multi-step privileged execution (`n` steps of `stepPriv`). -/
def stepPrivN : Nat → PrivSystemState → PrivSystemState
  | 0, s => s
  | n + 1, s => stepPrivN n (stepPriv s)

theorem stepPrivN_add (m n : Nat) (s : PrivSystemState) :
    stepPrivN (m + n) s = stepPrivN n (stepPrivN m s) := by
  induction m generalizing s with
  | zero => simp [stepPrivN]
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (stepPriv s)

theorem stepPriv_halted (s : PrivSystemState) (h : s.halted = true) :
    stepPriv s = s := by
  unfold stepPriv; simp [h]

theorem stepPrivN_halted (n : Nat) (s : PrivSystemState) (h : s.halted = true) :
    stepPrivN n s = s := by
  induction n with
  | zero => rfl
  | succ k ih => rw [stepPrivN, stepPriv_halted s h, ih]

/-! ## Unified `stepPriv` Soundness Theorems (Traps, PMP, TLB/`SFENCE.VMA`, MMIO) -/

/-- Illegal instruction trapping theorem: fetching an undecodable word (`0x00000000#32`)
    in `stepPriv` NEVER halts silently; it traps to `mtvec` with `TRAP_ILLEGAL_INSTR`! -/
theorem stepPriv_illegal_instr_traps :
    let s0 : PrivSystemState := {
      pc   := 0x80000000#64
      priv := .M
      csrs := { mtvec := 0x80000100#64 }
      dram := { writes := SparseTrie.empty.set 14 0 0x0000000000000000#64 }
    }
    let s1 := stepPriv s0
    s1.pc = 0x80000100#64 ∧
    s1.csrs.mcause = TRAP_ILLEGAL_INSTR.toWord ∧
    s1.csrs.mepc = 0x80000000#64 ∧
    s1.trapCount = 1 := by
  decide

/-- User-mode `MRET` trapping theorem: attempting `MRET` (`0x30200073#32`) in U-mode
    traps to M-mode `mtvec` with `TRAP_ILLEGAL_INSTR`. -/
theorem stepPriv_user_mret_traps :
    let s0 : PrivSystemState := {
      pc   := 0x80000000#64
      priv := .U
      csrs := { mtvec := 0x80000200#64, pmpcfg0 := 0x0f#64, pmpaddr0 := 0x003fffffffffffff#64 }
      dram := { writes := SparseTrie.empty.set 14 0 0x0000000030200073#64 }
    }
    let s1 := stepPriv s0
    s1.priv = .M ∧
    s1.pc = 0x80000200#64 ∧
    s1.csrs.mcause = TRAP_ILLEGAL_INSTR.toWord ∧
    s1.csrs.mepc = 0x80000000#64 ∧
    s1.trapCount = 1 := by
  decide

/-- PMP enforcement theorem: in S-mode with `pmpcfg0 = 0x0f` (TOR R|W|X) and
    `pmpaddr0 = 0x20000000` (top = `0x8000_0000`), fetching at `0x8000_0000` (at/above TOR)
    traps to M-mode `mtvec` with `TRAP_INSTR_ACCESS`! -/
theorem stepPriv_pmp_violation_traps :
    let s0 : PrivSystemState := {
      pc   := 0x80000000#64
      priv := .S
      csrs := { mtvec := 0x80000300#64, pmpcfg0 := 0x0f#64, pmpaddr0 := 0x20000000#64 }
      dram := { writes := SparseTrie.empty.set 14 0 0x0000000000000013#64 }
    }
    let s1 := stepPriv s0
    s1.priv = .M ∧
    s1.pc = 0x80000300#64 ∧
    s1.csrs.mcause = TRAP_INSTR_ACCESS.toWord ∧
    s1.csrs.mtval = 0x80000000#64 ∧
    s1.trapCount = 1 := by
  decide

/-- `SFENCE.VMA` invalidation theorem: executing `SFENCE.VMA x0, x0` (`0x12000073#32`)
    evicts a stale TLB entry that disagreed with an updated Sv39 page table so the
    subsequent `LD` immediately observes the new mapping! -/
theorem stepPriv_sfence_vma_invalidates_stale_tlb :
    let stalePte : Word := mkSv39Pte 0x80011#44 true true true false false false true true
    let freshPte : Word := mkSv39Pte 0x80012#44 true true true false false false true true
    let textPte  : Word := mkSv39Pte 0x80000#44 true true false true false false true false
    let l2Dram   : Word := mkSv39Pte 0x8000b#44 true false false false false false false false
    let l1Dram   : Word := mkSv39Pte 0x8000c#44 true false false false false false false false
    let l2Alias  : Word := mkSv39Pte 0x80009#44 true false false false false false false false
    let l1Alias  : Word := mkSv39Pte 0x8000a#44 true false false false false false false false
    -- Program at 0x80000000:
    --   [0] LD x10, 0(x5)      (0x0002b503) -> hits STALE TLB (maps 0xC0000000 -> 0x80011000 = 0xAAAA)
    --   [1] SFENCE.VMA x0, x0  (0x12000073) -> flushes ENTIRE TLB!
    --   [2] LD x11, 0(x5)      (0x0002b583) -> walks Sv39 PT for BOTH fetch & load (0xC0000000 -> 0x80012000 = 0xBBBB)
    let initWrites : SparseTrie Word :=
      SparseTrie.ofPairs 14
        [ (0,       0x120000730002b503#64) -- [0] LD x10, 0(x5); [1] SFENCE.VMA
        , (1,       0x000000130002b583#64) -- [2] LD x11, 0(x5); [3] NOP
        , (0x1002,  l2Dram)                -- L2[2] at 0x80008010 -> L1 at 0x8000B000
        , (0x1600,  l1Dram)                -- L1[0] at 0x8000B000 -> L0 at 0x8000C000
        , (0x1800,  textPte)               -- L0[0] at 0x8000C000 -> PPN 0x80000 (.text R|X)
        , (0x1003,  l2Alias)               -- L2[3] at 0x80008018 -> L1 at 0x80009000
        , (0x1200,  l1Alias)               -- L1[0] at 0x80009000 -> L0 at 0x8000A000
        , (0x1400,  freshPte)              -- L0[0] at 0x8000A000 -> PPN 0x80012 (fresh!)
        , (0x2200,  0x000000000000AAAA#64) -- Stale physical page 0x80011000
        , (0x2400,  0x000000000000BBBB#64) -- Fresh physical page 0x80012000
        ]
    let staleTlb : List TlbEntry :=
      [ { vpn := vaVpn27 0x80000000#64, asid := 0#16, ppn := 0x80000#44, pte := textPte,  isGlobal := true }
      , { vpn := vaVpn27 0xC0000000#64, asid := 0#16, ppn := 0x80011#44, pte := stalePte, isGlobal := false } ]
    let s0 : PrivSystemState := {
      regs := RegTree.empty.set .x5 0xC0000000#64
      pc   := 0x80000000#64
      priv := .S
      csrs := { satp     := mkSv39Satp 0#16 0x80008#44
                pmpcfg0  := 0x0f#64
                pmpaddr0 := 0x003fffffffffffff#64 }
      tlb  := staleTlb
      dram := { writes := initWrites }
    }
    let s1 := stepPrivN 1 s0
    let s2 := stepPrivN 2 s0
    let s3 := stepPrivN 3 s0
    s1.getReg .x10 = 0x000000000000AAAA#64 ∧
    s2.tlb = [] ∧
    s3.getReg .x11 = 0x000000000000BBBB#64 ∧
    s3.trapCount = 0 := by
  decide

/-- Real MMIO dispatch theorem: `SB` to `0x1000_0000` (`UART0_BASE`) transmits a byte onto
    `s.uart.uartTxTrace`, and `LWU` from `0x1000_1000` (`VIRTIO_MMIO_BASE`) reads `VIRTIO_MAGIC`! -/
theorem stepPriv_mmio_uart_and_virtio_dispatch :
    -- [0] SB x6, 0(x5)    (0x00628023) -> writes 0x41 ('A') to UART0_BASE (0x1000_0000)
    -- [1] LWU x10, 0(x7)  (0x0003e503) -> reads VirtIO MagicValue from 0x1000_1000
    let s0 : PrivSystemState := {
      regs := ((RegTree.empty.set .x5 UART0_BASE).set .x6 0x41#64).set .x7 VIRTIO_MMIO_BASE
      pc   := 0x80000000#64
      priv := .M
      dram := { writes := SparseTrie.empty.set 14 0 0x0003e50300628023#64 }
    }
    let s2 := stepPrivN 2 s0
    s2.uart.uartTxTrace = [0x41#8] ∧
    s2.getReg .x10 = BitVec.zeroExtend 64 VIRTIO_MAGIC ∧
    s2.trapCount = 0 := by
  decide

end WrelaTargets.Isa.Rv64Priv
