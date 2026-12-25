/-
  Wrela.Isa.Rv64: Audited, zero-dependency 64-bit RISC-V (RV64IM) ISA semantics
  over raw 32-bit machine words with monotone four-axis CostVec tracking and a
  proved encode/decode round-trip theorem.
-/

namespace Wrela.Isa.Rv64

/-- 64-bit architectural word (registers, addresses, doublewords). -/
abbrev Word := BitVec 64

/-- Raw 32-bit RISC-V machine instruction word. -/
abbrev InstWord := BitVec 32

/-! ## Architectural Registers -/

/-- The 32 integer architectural registers `x0`..`x31`. `x0` is hardwired to 0. -/
inductive Reg where
  | x0  | x1  | x2  | x3  | x4  | x5  | x6  | x7
  | x8  | x9  | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31
  deriving DecidableEq, BEq, Repr

/-- Encode a register as its 5-bit architectural index. -/
def Reg.toBitVec5 : Reg → BitVec 5
  | .x0  => 0#5  | .x1  => 1#5  | .x2  => 2#5  | .x3  => 3#5
  | .x4  => 4#5  | .x5  => 5#5  | .x6  => 6#5  | .x7  => 7#5
  | .x8  => 8#5  | .x9  => 9#5  | .x10 => 10#5 | .x11 => 11#5
  | .x12 => 12#5 | .x13 => 13#5 | .x14 => 14#5 | .x15 => 15#5
  | .x16 => 16#5 | .x17 => 17#5 | .x18 => 18#5 | .x19 => 19#5
  | .x20 => 20#5 | .x21 => 21#5 | .x22 => 22#5 | .x23 => 23#5
  | .x24 => 24#5 | .x25 => 25#5 | .x26 => 26#5 | .x27 => 27#5
  | .x28 => 28#5 | .x29 => 29#5 | .x30 => 30#5 | .x31 => 31#5

/-- Decode a 5-bit architectural index into a `Reg`. -/
def Reg.ofBitVec5 (b : BitVec 5) : Reg :=
  match b.toNat with
  | 0  => .x0  | 1  => .x1  | 2  => .x2  | 3  => .x3
  | 4  => .x4  | 5  => .x5  | 6  => .x6  | 7  => .x7
  | 8  => .x8  | 9  => .x9  | 10 => .x10 | 11 => .x11
  | 12 => .x12 | 13 => .x13 | 14 => .x14 | 15 => .x15
  | 16 => .x16 | 17 => .x17 | 18 => .x18 | 19 => .x19
  | 20 => .x20 | 21 => .x21 | 22 => .x22 | 23 => .x23
  | 24 => .x24 | 25 => .x25 | 26 => .x26 | 27 => .x27
  | 28 => .x28 | 29 => .x29 | 30 => .x30 | 31 => .x31
  | _  => .x0

@[simp]
theorem Reg.ofBitVec5_toBitVec5 (r : Reg) : Reg.ofBitVec5 (Reg.toBitVec5 r) = r := by
  cases r <;> rfl

@[simp]
theorem Reg.toBitVec5_ofBitVec5 (b : BitVec 5) : Reg.toBitVec5 (Reg.ofBitVec5 b) = b := by
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 32 := b.isLt
  unfold Reg.ofBitVec5
  generalize b.toNat = n at hlt ⊢
  match n with
  | 0  => rfl | 1  => rfl | 2  => rfl | 3  => rfl
  | 4  => rfl | 5  => rfl | 6  => rfl | 7  => rfl
  | 8  => rfl | 9  => rfl | 10 => rfl | 11 => rfl
  | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl
  | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl
  | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | n + 32 => omega

/-! ## Four-Axis Monotone Resource Vector -/

/-- Four-axis instruction resource cost vector. -/
structure CostVec where
  alu    : Nat := 0
  mem    : Nat := 0
  branch : Nat := 0
  mulDiv : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Zero cost vector. -/
def CostVec.zero : CostVec := {}

/-- Component-wise addition of cost vectors. -/
def CostVec.add (a b : CostVec) : CostVec :=
  { alu    := a.alu + b.alu
    mem    := a.mem + b.mem
    branch := a.branch + b.branch
    mulDiv := a.mulDiv + b.mulDiv }

/-- Total instruction count across all four axes. -/
def CostVec.total (c : CostVec) : Nat :=
  c.alu + c.mem + c.branch + c.mulDiv

/-- Component-wise partial order (`≤`) on cost vectors. -/
def CostVec.le (a b : CostVec) : Prop :=
  a.alu ≤ b.alu ∧ a.mem ≤ b.mem ∧ a.branch ≤ b.branch ∧ a.mulDiv ≤ b.mulDiv

instance : HAdd CostVec CostVec CostVec := ⟨CostVec.add⟩
instance : LE CostVec := ⟨CostVec.le⟩

@[simp] theorem CostVec.add_alu (a b : CostVec) : (a + b).alu = a.alu + b.alu := rfl
@[simp] theorem CostVec.add_mem (a b : CostVec) : (a + b).mem = a.mem + b.mem := rfl
@[simp] theorem CostVec.add_branch (a b : CostVec) : (a + b).branch = a.branch + b.branch := rfl
@[simp] theorem CostVec.add_mulDiv (a b : CostVec) : (a + b).mulDiv = a.mulDiv + b.mulDiv := rfl

theorem CostVec.le_refl (a : CostVec) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem CostVec.le_trans {a b c : CostVec} (hab : a.le b) (hbc : b.le c) : a.le c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2 hbc.2.2.2⟩

@[simp]
theorem CostVec.add_zero (a : CostVec) : a + CostVec.zero = a := by
  cases a
  change CostVec.mk (_ + 0) (_ + 0) (_ + 0) (_ + 0) = _
  simp

@[simp]
theorem CostVec.zero_add (a : CostVec) : CostVec.zero + a = a := by
  cases a
  change CostVec.mk (0 + _) (0 + _) (0 + _) (0 + _) = _
  simp

theorem CostVec.add_comm (a b : CostVec) : a + b = b + a := by
  cases a; cases b
  change CostVec.mk (_ + _) (_ + _) (_ + _) (_ + _) = CostVec.mk (_ + _) (_ + _) (_ + _) (_ + _)
  simp [Nat.add_comm]

theorem CostVec.add_assoc (a b c : CostVec) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change CostVec.mk (_ + _ + _) (_ + _ + _) (_ + _ + _) (_ + _ + _) =
    CostVec.mk (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _)) (_ + (_ + _))
  simp [Nat.add_assoc]

theorem CostVec.add_le_add {a b c d : CostVec} (hac : a.le c) (hbd : b.le d) :
    (a + b).le (c + d) :=
  ⟨Nat.add_le_add hac.1 hbd.1,
   Nat.add_le_add hac.2.1 hbd.2.1,
   Nat.add_le_add hac.2.2.1 hbd.2.2.1,
   Nat.add_le_add hac.2.2.2 hbd.2.2.2⟩

theorem CostVec.le_add_right (a b : CostVec) : a.le (a + b) :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

theorem CostVec.total_add (a b : CostVec) : (a + b).total = a.total + b.total := by
  simp only [CostVec.total, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
  omega

/-! ## RV64IM Instruction Set (62 Instructions) -/

/-- Complete RV64IM computational instruction set.
    For stores (`SB`, `SH`, `SW`, `SD`), `rs1` is the base address register and `rs2` is the source value register. -/
inductive Instr where
  -- RV64I R-type ALU (10)
  | ADD   (rd rs1 rs2 : Reg)
  | SUB   (rd rs1 rs2 : Reg)
  | SLL   (rd rs1 rs2 : Reg)
  | SLT   (rd rs1 rs2 : Reg)
  | SLTU  (rd rs1 rs2 : Reg)
  | XOR   (rd rs1 rs2 : Reg)
  | SRL   (rd rs1 rs2 : Reg)
  | SRA   (rd rs1 rs2 : Reg)
  | OR    (rd rs1 rs2 : Reg)
  | AND   (rd rs1 rs2 : Reg)
  -- RV64I I-type ALU (9)
  | ADDI  (rd rs1 : Reg) (imm : BitVec 12)
  | SLTI  (rd rs1 : Reg) (imm : BitVec 12)
  | SLTIU (rd rs1 : Reg) (imm : BitVec 12)
  | XORI  (rd rs1 : Reg) (imm : BitVec 12)
  | ORI   (rd rs1 : Reg) (imm : BitVec 12)
  | ANDI  (rd rs1 : Reg) (imm : BitVec 12)
  | SLLI  (rd rs1 : Reg) (shamt : BitVec 6)
  | SRLI  (rd rs1 : Reg) (shamt : BitVec 6)
  | SRAI  (rd rs1 : Reg) (shamt : BitVec 6)
  -- RV64I W-type 32-bit sign-extended ALU (9)
  | ADDW  (rd rs1 rs2 : Reg)
  | SUBW  (rd rs1 rs2 : Reg)
  | SLLW  (rd rs1 rs2 : Reg)
  | SRLW  (rd rs1 rs2 : Reg)
  | SRAW  (rd rs1 rs2 : Reg)
  | ADDIW (rd rs1 : Reg) (imm : BitVec 12)
  | SLLIW (rd rs1 : Reg) (shamt : BitVec 5)
  | SRLIW (rd rs1 : Reg) (shamt : BitVec 5)
  | SRAIW (rd rs1 : Reg) (shamt : BitVec 5)
  -- RV64I Upper immediates (2)
  | LUI   (rd : Reg) (imm : BitVec 20)
  | AUIPC (rd : Reg) (imm : BitVec 20)
  -- RV64I Loads (7)
  | LB    (rd rs1 : Reg) (imm : BitVec 12)
  | LH    (rd rs1 : Reg) (imm : BitVec 12)
  | LW    (rd rs1 : Reg) (imm : BitVec 12)
  | LD    (rd rs1 : Reg) (imm : BitVec 12)
  | LBU   (rd rs1 : Reg) (imm : BitVec 12)
  | LHU   (rd rs1 : Reg) (imm : BitVec 12)
  | LWU   (rd rs1 : Reg) (imm : BitVec 12)
  -- RV64I Stores (4)
  | SB    (rs1 rs2 : Reg) (imm : BitVec 12)
  | SH    (rs1 rs2 : Reg) (imm : BitVec 12)
  | SW    (rs1 rs2 : Reg) (imm : BitVec 12)
  | SD    (rs1 rs2 : Reg) (imm : BitVec 12)
  -- RV64I Branches (6)
  | BEQ   (rs1 rs2 : Reg) (imm : BitVec 13)
  | BNE   (rs1 rs2 : Reg) (imm : BitVec 13)
  | BLT   (rs1 rs2 : Reg) (imm : BitVec 13)
  | BGE   (rs1 rs2 : Reg) (imm : BitVec 13)
  | BLTU  (rs1 rs2 : Reg) (imm : BitVec 13)
  | BGEU  (rs1 rs2 : Reg) (imm : BitVec 13)
  -- RV64I Jumps (2)
  | JAL   (rd : Reg) (imm : BitVec 21)
  | JALR  (rd rs1 : Reg) (imm : BitVec 12)
  -- RV64M Multiply / Divide (13)
  | MUL    (rd rs1 rs2 : Reg)
  | MULH   (rd rs1 rs2 : Reg)
  | MULHSU (rd rs1 rs2 : Reg)
  | MULHU  (rd rs1 rs2 : Reg)
  | DIV    (rd rs1 rs2 : Reg)
  | DIVU   (rd rs1 rs2 : Reg)
  | REM    (rd rs1 rs2 : Reg)
  | REMU   (rd rs1 rs2 : Reg)
  | MULW   (rd rs1 rs2 : Reg)
  | DIVW   (rd rs1 rs2 : Reg)
  | DIVUW  (rd rs1 rs2 : Reg)
  | REMW   (rd rs1 rs2 : Reg)
  | REMUW  (rd rs1 rs2 : Reg)
  deriving DecidableEq, BEq, Repr

/-- Hardware cost classification: every instruction adds 1 to exactly one axis. -/
def instrCost : Instr → CostVec
  -- ALU (30)
  | .ADD .. | .SUB .. | .SLL .. | .SLT .. | .SLTU ..
  | .XOR .. | .SRL .. | .SRA .. | .OR .. | .AND ..
  | .ADDI .. | .SLTI .. | .SLTIU .. | .XORI .. | .ORI .. | .ANDI ..
  | .SLLI .. | .SRLI .. | .SRAI ..
  | .ADDW .. | .SUBW .. | .SLLW .. | .SRLW .. | .SRAW ..
  | .ADDIW .. | .SLLIW .. | .SRLIW .. | .SRAIW ..
  | .LUI .. | .AUIPC .. => { alu := 1 }
  -- Memory (11)
  | .LB .. | .LH .. | .LW .. | .LD .. | .LBU .. | .LHU .. | .LWU ..
  | .SB .. | .SH .. | .SW .. | .SD .. => { mem := 1 }
  -- Branch / Jump (8)
  | .BEQ .. | .BNE .. | .BLT .. | .BGE .. | .BLTU .. | .BGEU ..
  | .JAL .. | .JALR .. => { branch := 1 }
  -- Mul / Div (13)
  | .MUL .. | .MULH .. | .MULHSU .. | .MULHU ..
  | .DIV .. | .DIVU .. | .REM .. | .REMU ..
  | .MULW .. | .DIVW .. | .DIVUW .. | .REMW .. | .REMUW .. => { mulDiv := 1 }

@[simp]
theorem instrCost_total (i : Instr) : (instrCost i).total = 1 := by
  cases i <;> rfl

/-- Side condition required for an `Instr` to be exactly representable in a 32-bit
    RISC-V instruction word (even offsets for B-type and J-type). -/
def Instr.validEncoding : Instr → Prop
  | .BEQ  _ _ imm => imm.toNat % 2 = 0
  | .BNE  _ _ imm => imm.toNat % 2 = 0
  | .BLT  _ _ imm => imm.toNat % 2 = 0
  | .BGE  _ _ imm => imm.toNat % 2 = 0
  | .BLTU _ _ imm => imm.toNat % 2 = 0
  | .BGEU _ _ imm => imm.toNat % 2 = 0
  | .JAL  _   imm => imm.toNat % 2 = 0
  | _             => True

/-! ## Standard RV64IM Bit-Exact Encoding & Decoding -/

def encR (funct7 : BitVec 7) (rs2 rs1 : Reg) (funct3 : BitVec 3) (rd : Reg)
    (opcode : BitVec 7) : InstWord :=
  BitVec.ofNat 32
    (opcode.toNat +
     (Reg.toBitVec5 rd).toNat * 128 +
     funct3.toNat * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     (Reg.toBitVec5 rs2).toNat * 1048576 +
     funct7.toNat * 33554432)

def encI (imm : BitVec 12) (rs1 : Reg) (funct3 : BitVec 3) (rd : Reg)
    (opcode : BitVec 7) : InstWord :=
  BitVec.ofNat 32
    (opcode.toNat +
     (Reg.toBitVec5 rd).toNat * 128 +
     funct3.toNat * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     imm.toNat * 1048576)

def packShift6 (funct6 : BitVec 6) (shamt : BitVec 6) : BitVec 12 :=
  BitVec.ofNat 12 (shamt.toNat + funct6.toNat * 64)

def packShift5 (funct7 : BitVec 7) (shamt : BitVec 5) : BitVec 12 :=
  BitVec.ofNat 12 (shamt.toNat + funct7.toNat * 32)

def encIShift6 (funct6 : BitVec 6) (shamt : BitVec 6) (rs1 : Reg) (funct3 : BitVec 3)
    (rd : Reg) (opcode : BitVec 7) : InstWord :=
  encI (packShift6 funct6 shamt) rs1 funct3 rd opcode

def encIShift5 (funct7 : BitVec 7) (shamt : BitVec 5) (rs1 : Reg) (funct3 : BitVec 3)
    (rd : Reg) (opcode : BitVec 7) : InstWord :=
  encI (packShift5 funct7 shamt) rs1 funct3 rd opcode

def encS (imm : BitVec 12) (rs2 rs1 : Reg) (funct3 : BitVec 3) (opcode : BitVec 7) : InstWord :=
  let lo5 := imm.extractLsb' 0 5
  let hi7 := imm.extractLsb' 5 7
  BitVec.ofNat 32
    (opcode.toNat +
     lo5.toNat * 128 +
     funct3.toNat * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     (Reg.toBitVec5 rs2).toNat * 1048576 +
     hi7.toNat * 33554432)

def encB (imm : BitVec 13) (rs2 rs1 : Reg) (funct3 : BitVec 3) (opcode : BitVec 7) : InstWord :=
  let b11   := imm.extractLsb' 11 1
  let b4_1  := imm.extractLsb' 1 4
  let b10_5 := imm.extractLsb' 5 6
  let b12   := imm.extractLsb' 12 1
  BitVec.ofNat 32
    (opcode.toNat +
     b11.toNat * 128 +
     b4_1.toNat * 256 +
     funct3.toNat * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     (Reg.toBitVec5 rs2).toNat * 1048576 +
     b10_5.toNat * 33554432 +
     b12.toNat * 2147483648)

def encU (imm : BitVec 20) (rd : Reg) (opcode : BitVec 7) : InstWord :=
  BitVec.ofNat 32
    (opcode.toNat +
     (Reg.toBitVec5 rd).toNat * 128 +
     imm.toNat * 4096)

def encJ (imm : BitVec 21) (rd : Reg) (opcode : BitVec 7) : InstWord :=
  let b19_12 := imm.extractLsb' 12 8
  let b11    := imm.extractLsb' 11 1
  let b10_1  := imm.extractLsb' 1 10
  let b20    := imm.extractLsb' 20 1
  BitVec.ofNat 32
    (opcode.toNat +
     (Reg.toBitVec5 rd).toNat * 128 +
     b19_12.toNat * 4096 +
     b11.toNat * 1048576 +
     b10_1.toNat * 2097152 +
     b20.toNat * 2147483648)

/-- Encode an RV64IM instruction into its standard 32-bit machine word. -/
def encode : Instr → InstWord
  -- RV64I R-type ALU (opcode 0x33)
  | .ADD   rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x0#3 rd 0x33#7
  | .SUB   rd rs1 rs2 => encR 0x20#7 rs2 rs1 0x0#3 rd 0x33#7
  | .SLL   rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x1#3 rd 0x33#7
  | .SLT   rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x2#3 rd 0x33#7
  | .SLTU  rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x3#3 rd 0x33#7
  | .XOR   rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x4#3 rd 0x33#7
  | .SRL   rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x5#3 rd 0x33#7
  | .SRA   rd rs1 rs2 => encR 0x20#7 rs2 rs1 0x5#3 rd 0x33#7
  | .OR    rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x6#3 rd 0x33#7
  | .AND   rd rs1 rs2 => encR 0x00#7 rs2 rs1 0x7#3 rd 0x33#7
  -- RV64I I-type ALU (opcode 0x13)
  | .ADDI  rd rs1 imm   => encI imm rs1 0x0#3 rd 0x13#7
  | .SLTI  rd rs1 imm   => encI imm rs1 0x2#3 rd 0x13#7
  | .SLTIU rd rs1 imm   => encI imm rs1 0x3#3 rd 0x13#7
  | .XORI  rd rs1 imm   => encI imm rs1 0x4#3 rd 0x13#7
  | .ORI   rd rs1 imm   => encI imm rs1 0x6#3 rd 0x13#7
  | .ANDI  rd rs1 imm   => encI imm rs1 0x7#3 rd 0x13#7
  | .SLLI  rd rs1 shamt => encIShift6 0x00#6 shamt rs1 0x1#3 rd 0x13#7
  | .SRLI  rd rs1 shamt => encIShift6 0x00#6 shamt rs1 0x5#3 rd 0x13#7
  | .SRAI  rd rs1 shamt => encIShift6 0x10#6 shamt rs1 0x5#3 rd 0x13#7
  -- RV64I W-type (opcodes 0x3b, 0x1b)
  | .ADDW  rd rs1 rs2   => encR 0x00#7 rs2 rs1 0x0#3 rd 0x3b#7
  | .SUBW  rd rs1 rs2   => encR 0x20#7 rs2 rs1 0x0#3 rd 0x3b#7
  | .SLLW  rd rs1 rs2   => encR 0x00#7 rs2 rs1 0x1#3 rd 0x3b#7
  | .SRLW  rd rs1 rs2   => encR 0x00#7 rs2 rs1 0x5#3 rd 0x3b#7
  | .SRAW  rd rs1 rs2   => encR 0x20#7 rs2 rs1 0x5#3 rd 0x3b#7
  | .ADDIW rd rs1 imm   => encI imm rs1 0x0#3 rd 0x1b#7
  | .SLLIW rd rs1 shamt => encIShift5 0x00#7 shamt rs1 0x1#3 rd 0x1b#7
  | .SRLIW rd rs1 shamt => encIShift5 0x00#7 shamt rs1 0x5#3 rd 0x1b#7
  | .SRAIW rd rs1 shamt => encIShift5 0x20#7 shamt rs1 0x5#3 rd 0x1b#7
  -- RV64I Upper (opcodes 0x37, 0x17)
  | .LUI   rd imm => encU imm rd 0x37#7
  | .AUIPC rd imm => encU imm rd 0x17#7
  -- RV64I Loads (opcode 0x03)
  | .LB  rd rs1 imm => encI imm rs1 0x0#3 rd 0x03#7
  | .LH  rd rs1 imm => encI imm rs1 0x1#3 rd 0x03#7
  | .LW  rd rs1 imm => encI imm rs1 0x2#3 rd 0x03#7
  | .LD  rd rs1 imm => encI imm rs1 0x3#3 rd 0x03#7
  | .LBU rd rs1 imm => encI imm rs1 0x4#3 rd 0x03#7
  | .LHU rd rs1 imm => encI imm rs1 0x5#3 rd 0x03#7
  | .LWU rd rs1 imm => encI imm rs1 0x6#3 rd 0x03#7
  -- RV64I Stores (opcode 0x23)
  | .SB rs1 rs2 imm => encS imm rs2 rs1 0x0#3 0x23#7
  | .SH rs1 rs2 imm => encS imm rs2 rs1 0x1#3 0x23#7
  | .SW rs1 rs2 imm => encS imm rs2 rs1 0x2#3 0x23#7
  | .SD rs1 rs2 imm => encS imm rs2 rs1 0x3#3 0x23#7
  -- RV64I Branches (opcode 0x63)
  | .BEQ  rs1 rs2 imm => encB imm rs2 rs1 0x0#3 0x63#7
  | .BNE  rs1 rs2 imm => encB imm rs2 rs1 0x1#3 0x63#7
  | .BLT  rs1 rs2 imm => encB imm rs2 rs1 0x4#3 0x63#7
  | .BGE  rs1 rs2 imm => encB imm rs2 rs1 0x5#3 0x63#7
  | .BLTU rs1 rs2 imm => encB imm rs2 rs1 0x6#3 0x63#7
  | .BGEU rs1 rs2 imm => encB imm rs2 rs1 0x7#3 0x63#7
  -- RV64I Jumps (opcodes 0x6f, 0x67)
  | .JAL  rd imm     => encJ imm rd 0x6f#7
  | .JALR rd rs1 imm => encI imm rs1 0x0#3 rd 0x67#7
  -- RV64M Multiply / Divide (opcodes 0x33, 0x3b, funct7 0x01)
  | .MUL    rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x0#3 rd 0x33#7
  | .MULH   rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x1#3 rd 0x33#7
  | .MULHSU rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x2#3 rd 0x33#7
  | .MULHU  rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x3#3 rd 0x33#7
  | .DIV    rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x4#3 rd 0x33#7
  | .DIVU   rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x5#3 rd 0x33#7
  | .REM    rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x6#3 rd 0x33#7
  | .REMU   rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x7#3 rd 0x33#7
  | .MULW   rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x0#3 rd 0x3b#7
  | .DIVW   rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x4#3 rd 0x3b#7
  | .DIVUW  rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x5#3 rd 0x3b#7
  | .REMW   rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x6#3 rd 0x3b#7
  | .REMUW  rd rs1 rs2 => encR 0x01#7 rs2 rs1 0x7#3 rd 0x3b#7

def decodeImmS (w : InstWord) : BitVec 12 :=
  BitVec.ofNat 12 ((w.extractLsb' 7 5).toNat + (w.extractLsb' 25 7).toNat * 32)

def decodeImmB (w : InstWord) : BitVec 13 :=
  BitVec.ofNat 13
    ((w.extractLsb' 8 4).toNat * 2 +
     (w.extractLsb' 25 6).toNat * 32 +
     (w.extractLsb' 7 1).toNat * 2048 +
     (w.extractLsb' 31 1).toNat * 4096)

def decodeImmJ (w : InstWord) : BitVec 21 :=
  BitVec.ofNat 21
    ((w.extractLsb' 21 10).toNat * 2 +
     (w.extractLsb' 20 1).toNat * 2048 +
     (w.extractLsb' 12 8).toNat * 4096 +
     (w.extractLsb' 31 1).toNat * 1048576)

private def decodeOp33 (f7 f3 : Nat) (rd rs1 rs2 : Reg) : Option Instr :=
  if f7 == 0x00 then
    if f3 == 0x0 then some (.ADD  rd rs1 rs2)
    else if f3 == 0x1 then some (.SLL  rd rs1 rs2)
    else if f3 == 0x2 then some (.SLT  rd rs1 rs2)
    else if f3 == 0x3 then some (.SLTU rd rs1 rs2)
    else if f3 == 0x4 then some (.XOR  rd rs1 rs2)
    else if f3 == 0x5 then some (.SRL  rd rs1 rs2)
    else if f3 == 0x6 then some (.OR   rd rs1 rs2)
    else if f3 == 0x7 then some (.AND  rd rs1 rs2)
    else none
  else if f7 == 0x20 then
    if f3 == 0x0 then some (.SUB rd rs1 rs2)
    else if f3 == 0x5 then some (.SRA rd rs1 rs2)
    else none
  else if f7 == 0x01 then
    if f3 == 0x0 then some (.MUL    rd rs1 rs2)
    else if f3 == 0x1 then some (.MULH   rd rs1 rs2)
    else if f3 == 0x2 then some (.MULHSU rd rs1 rs2)
    else if f3 == 0x3 then some (.MULHU  rd rs1 rs2)
    else if f3 == 0x4 then some (.DIV    rd rs1 rs2)
    else if f3 == 0x5 then some (.DIVU   rd rs1 rs2)
    else if f3 == 0x6 then some (.REM    rd rs1 rs2)
    else if f3 == 0x7 then some (.REMU   rd rs1 rs2)
    else none
  else none

private def decodeOp13 (f3 : Nat) (rd rs1 : Reg) (imm : BitVec 12) : Option Instr :=
  if f3 == 0x0 then some (.ADDI  rd rs1 imm)
  else if f3 == 0x2 then some (.SLTI  rd rs1 imm)
  else if f3 == 0x3 then some (.SLTIU rd rs1 imm)
  else if f3 == 0x4 then some (.XORI  rd rs1 imm)
  else if f3 == 0x6 then some (.ORI   rd rs1 imm)
  else if f3 == 0x7 then some (.ANDI  rd rs1 imm)
  else if f3 == 0x1 then
    if (imm.extractLsb' 6 6).toNat == 0x00 then some (.SLLI rd rs1 (imm.extractLsb' 0 6)) else none
  else if f3 == 0x5 then
    if (imm.extractLsb' 6 6).toNat == 0x00 then some (.SRLI rd rs1 (imm.extractLsb' 0 6))
    else if (imm.extractLsb' 6 6).toNat == 0x10 then some (.SRAI rd rs1 (imm.extractLsb' 0 6))
    else none
  else none

private def decodeOp3b (f7 f3 : Nat) (rd rs1 rs2 : Reg) : Option Instr :=
  if f7 == 0x00 then
    if f3 == 0x0 then some (.ADDW rd rs1 rs2)
    else if f3 == 0x1 then some (.SLLW rd rs1 rs2)
    else if f3 == 0x5 then some (.SRLW rd rs1 rs2)
    else none
  else if f7 == 0x20 then
    if f3 == 0x0 then some (.SUBW rd rs1 rs2)
    else if f3 == 0x5 then some (.SRAW rd rs1 rs2)
    else none
  else if f7 == 0x01 then
    if f3 == 0x0 then some (.MULW  rd rs1 rs2)
    else if f3 == 0x4 then some (.DIVW  rd rs1 rs2)
    else if f3 == 0x5 then some (.DIVUW rd rs1 rs2)
    else if f3 == 0x6 then some (.REMW  rd rs1 rs2)
    else if f3 == 0x7 then some (.REMUW rd rs1 rs2)
    else none
  else none

private def decodeOp1b (f3 : Nat) (rd rs1 : Reg) (imm : BitVec 12) : Option Instr :=
  if f3 == 0x0 then some (.ADDIW rd rs1 imm)
  else if f3 == 0x1 then
    if (imm.extractLsb' 5 7).toNat == 0x00 then some (.SLLIW rd rs1 (imm.extractLsb' 0 5)) else none
  else if f3 == 0x5 then
    if (imm.extractLsb' 5 7).toNat == 0x00 then some (.SRLIW rd rs1 (imm.extractLsb' 0 5))
    else if (imm.extractLsb' 5 7).toNat == 0x20 then some (.SRAIW rd rs1 (imm.extractLsb' 0 5))
    else none
  else none

private def decodeOp03 (f3 : Nat) (rd rs1 : Reg) (imm : BitVec 12) : Option Instr :=
  if f3 == 0x0 then some (.LB  rd rs1 imm)
  else if f3 == 0x1 then some (.LH  rd rs1 imm)
  else if f3 == 0x2 then some (.LW  rd rs1 imm)
  else if f3 == 0x3 then some (.LD  rd rs1 imm)
  else if f3 == 0x4 then some (.LBU rd rs1 imm)
  else if f3 == 0x5 then some (.LHU rd rs1 imm)
  else if f3 == 0x6 then some (.LWU rd rs1 imm)
  else none

private def decodeOp23 (f3 : Nat) (rs1 rs2 : Reg) (imm : BitVec 12) : Option Instr :=
  if f3 == 0x0 then some (.SB rs1 rs2 imm)
  else if f3 == 0x1 then some (.SH rs1 rs2 imm)
  else if f3 == 0x2 then some (.SW rs1 rs2 imm)
  else if f3 == 0x3 then some (.SD rs1 rs2 imm)
  else none

private def decodeOp63 (f3 : Nat) (rs1 rs2 : Reg) (imm : BitVec 13) : Option Instr :=
  if f3 == 0x0 then some (.BEQ  rs1 rs2 imm)
  else if f3 == 0x1 then some (.BNE  rs1 rs2 imm)
  else if f3 == 0x4 then some (.BLT  rs1 rs2 imm)
  else if f3 == 0x5 then some (.BGE  rs1 rs2 imm)
  else if f3 == 0x6 then some (.BLTU rs1 rs2 imm)
  else if f3 == 0x7 then some (.BGEU rs1 rs2 imm)
  else none

/-- Decode a raw 32-bit machine word into an RV64IM instruction, or `none` if illegal. -/
def decode (w : InstWord) : Option Instr :=
  let op := (w.extractLsb' 0 7).toNat
  if op == 0x33 then
    decodeOp33 (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))
  else if op == 0x13 then
    decodeOp13 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5)) (w.extractLsb' 20 12)
  else if op == 0x3b then
    decodeOp3b (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))
  else if op == 0x1b then
    decodeOp1b (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5)) (w.extractLsb' 20 12)
  else if op == 0x37 then
    some (.LUI (Reg.ofBitVec5 (w.extractLsb' 7 5)) (w.extractLsb' 12 20))
  else if op == 0x17 then
    some (.AUIPC (Reg.ofBitVec5 (w.extractLsb' 7 5)) (w.extractLsb' 12 20))
  else if op == 0x03 then
    decodeOp03 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5)) (w.extractLsb' 20 12)
  else if op == 0x23 then
    decodeOp23 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5)) (decodeImmS w)
  else if op == 0x63 then
    decodeOp63 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5)) (decodeImmB w)
  else if op == 0x6f then
    some (.JAL (Reg.ofBitVec5 (w.extractLsb' 7 5)) (decodeImmJ w))
  else if op == 0x67 then
    if (w.extractLsb' 12 3).toNat == 0x0 then
      some (.JALR (Reg.ofBitVec5 (w.extractLsb' 7 5))
                  (Reg.ofBitVec5 (w.extractLsb' 15 5))
                  (w.extractLsb' 20 12))
    else none
  else none

/-! ## Encode/Decode Round-Trip Proofs -/

private theorem bitvec_extract_pack {w : Nat} (x lo mid hi s m : Nat)
    (hx : x < 2 ^ w)
    (heq : x = lo + (mid + hi * 2 ^ m) * 2 ^ s)
    (hlo : lo < 2 ^ s) (hmid : mid < 2 ^ m) :
    ((BitVec.ofNat w x).extractLsb' s m).toNat = mid := by
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hx, heq,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid]

private theorem nat_split_step (n a b : Nat) :
    n / a % b + (n / (a * b)) * b = n / a := by
  rw [← Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]
  exact Nat.div_add_mod (n / a) b

private theorem nat_div_mod_lt (n a b : Nat) (h : n < a * b) :
    n / a % b = n / a := by
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul h

private theorem extract_encR (funct7 : BitVec 7) (rs2 rs1 : Reg) (funct3 : BitVec 3)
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
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + funct3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 + funct7.toNat * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 +
       (Reg.toBitVec5 rs2).toNat * 256 + funct7.toNat * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 + funct7.toNat * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat
      ((Reg.toBitVec5 rs2).toNat + funct7.toNat * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat funct7.toNat
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      funct7.toNat 0
      25 7 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encI (imm : BitVec 12) (rs1 : Reg) (funct3 : BitVec 3)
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
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + funct3.toNat * 32 +
       (Reg.toBitVec5 rs1).toNat * 256 + imm.toNat * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 + imm.toNat * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + imm.toNat * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat imm.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      imm.toNat 0
      20 12 (by omega) (by omega) (by omega) (by omega)

private theorem packShift6_lo (f6 sh : BitVec 6) :
    (packShift6 f6 sh).extractLsb' 0 6 = sh := by
  have h1 := sh.isLt; have h2 := f6.isLt
  apply BitVec.eq_of_toNat_eq
  exact bitvec_extract_pack _ 0 sh.toNat f6.toNat 0 6 (by omega) (by omega) (by omega) (by omega)

private theorem packShift6_hi (f6 sh : BitVec 6) :
    (packShift6 f6 sh).extractLsb' 6 6 = f6 := by
  have h1 := sh.isLt; have h2 := f6.isLt
  apply BitVec.eq_of_toNat_eq
  exact bitvec_extract_pack _ sh.toNat f6.toNat 0 6 6 (by omega) (by omega) (by omega) (by omega)

private theorem packShift5_lo (f7 : BitVec 7) (sh : BitVec 5) :
    (packShift5 f7 sh).extractLsb' 0 5 = sh := by
  have h1 := sh.isLt; have h2 := f7.isLt
  apply BitVec.eq_of_toNat_eq
  exact bitvec_extract_pack _ 0 sh.toNat f7.toNat 0 5 (by omega) (by omega) (by omega) (by omega)

private theorem packShift5_hi (f7 : BitVec 7) (sh : BitVec 5) :
    (packShift5 f7 sh).extractLsb' 5 7 = f7 := by
  have h1 := sh.isLt; have h2 := f7.isLt
  apply BitVec.eq_of_toNat_eq
  exact bitvec_extract_pack _ sh.toNat f7.toNat 0 5 7 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encS (imm : BitVec 12) (rs2 rs1 : Reg) (funct3 : BitVec 3)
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
    bitvec_extract_pack _ opcode.toNat (imm.extractLsb' 0 5).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 +
       (Reg.toBitVec5 rs2).toNat * 256 + (imm.extractLsb' 5 7).toNat * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  have ew25 : ((encS imm rs2 rs1 funct3 opcode).extractLsb' 25 7).toNat = (imm.extractLsb' 5 7).toNat :=
    bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      (imm.extractLsb' 5 7).toNat 0
      25 7 (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((imm.extractLsb' 0 5).toNat + funct3.toNat * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 + (imm.extractLsb' 5 7).toNat * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128) funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 + (imm.extractLsb' 5 7).toNat * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128 + funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat ((Reg.toBitVec5 rs2).toNat + (imm.extractLsb' 5 7).toNat * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 0 5).toNat * 128 + funct3.toNat * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat (imm.extractLsb' 5 7).toNat
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    unfold decodeImmS
    rw [BitVec.toNat_ofNat, ew7, ew25]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_one, nat_div_mod_lt imm.toNat 32 128 (by omega)]
    have hsplit : imm.toNat % 32 + (imm.toNat / 32) * 32 = imm.toNat := by
      rw [Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod _ _
    rw [hsplit, Nat.mod_eq_of_lt (by omega)]

private theorem extract_encB (imm : BitVec 13) (rs2 rs1 : Reg) (funct3 : BitVec 3)
    (opcode : BitVec 7) (heven : imm.toNat % 2 = 0) :
    let w := encB imm rs2 rs1 funct3 opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    decodeImmB w = imm := by
  have h1 := opcode.isLt
  have h2 := funct3.isLt
  have h3 := (Reg.toBitVec5 rs1).isLt
  have h4 := (Reg.toBitVec5 rs2).isLt
  have h5 := imm.isLt
  have hb11 := (imm.extractLsb' 11 1).isLt
  have hb4_1 := (imm.extractLsb' 1 4).isLt
  have hb10_5 := (imm.extractLsb' 5 6).isLt
  have hb12 := (imm.extractLsb' 12 1).isLt
  have ew7 : ((encB imm rs2 rs1 funct3 opcode).extractLsb' 7 1).toNat = (imm.extractLsb' 11 1).toNat :=
    bitvec_extract_pack _ opcode.toNat (imm.extractLsb' 11 1).toNat
      ((imm.extractLsb' 1 4).toNat + funct3.toNat * 16 + (Reg.toBitVec5 rs1).toNat * 128 +
       (Reg.toBitVec5 rs2).toNat * 4096 + (imm.extractLsb' 5 6).toNat * 131072 +
       (imm.extractLsb' 12 1).toNat * 8388608)
      7 1 (by omega) (by omega) (by omega) (by omega)
  have ew8 : ((encB imm rs2 rs1 funct3 opcode).extractLsb' 8 4).toNat = (imm.extractLsb' 1 4).toNat :=
    bitvec_extract_pack _ (opcode.toNat + (imm.extractLsb' 11 1).toNat * 128)
      (imm.extractLsb' 1 4).toNat
      (funct3.toNat + (Reg.toBitVec5 rs1).toNat * 8 + (Reg.toBitVec5 rs2).toNat * 256 +
       (imm.extractLsb' 5 6).toNat * 8192 + (imm.extractLsb' 12 1).toNat * 524288)
      8 4 (by omega) (by omega) (by omega) (by omega)
  have ew25 : ((encB imm rs2 rs1 funct3 opcode).extractLsb' 25 6).toNat = (imm.extractLsb' 5 6).toNat :=
    bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 11 1).toNat * 128 + (imm.extractLsb' 1 4).toNat * 256 +
       funct3.toNat * 4096 + (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      (imm.extractLsb' 5 6).toNat (imm.extractLsb' 12 1).toNat
      25 6 (by omega) (by omega) (by omega) (by omega)
  have ew31 : ((encB imm rs2 rs1 funct3 opcode).extractLsb' 31 1).toNat = (imm.extractLsb' 12 1).toNat :=
    bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 11 1).toNat * 128 + (imm.extractLsb' 1 4).toNat * 256 +
       funct3.toNat * 4096 + (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576 +
       (imm.extractLsb' 5 6).toNat * 33554432)
      (imm.extractLsb' 12 1).toNat 0
      31 1 (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((imm.extractLsb' 11 1).toNat + (imm.extractLsb' 1 4).toNat * 2 + funct3.toNat * 32 +
       (Reg.toBitVec5 rs1).toNat * 256 + (Reg.toBitVec5 rs2).toNat * 8192 +
       (imm.extractLsb' 5 6).toNat * 262144 + (imm.extractLsb' 12 1).toNat * 16777216)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 11 1).toNat * 128 + (imm.extractLsb' 1 4).toNat * 256)
      funct3.toNat
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 +
       (imm.extractLsb' 5 6).toNat * 1024 + (imm.extractLsb' 12 1).toNat * 65536)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 11 1).toNat * 128 + (imm.extractLsb' 1 4).toNat * 256 +
       funct3.toNat * 4096)
      (Reg.toBitVec5 rs1).toNat
      ((Reg.toBitVec5 rs2).toNat + (imm.extractLsb' 5 6).toNat * 32 + (imm.extractLsb' 12 1).toNat * 2048)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + (imm.extractLsb' 11 1).toNat * 128 + (imm.extractLsb' 1 4).toNat * 256 +
       funct3.toNat * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat
      ((imm.extractLsb' 5 6).toNat + (imm.extractLsb' 12 1).toNat * 64)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    unfold decodeImmB
    rw [BitVec.toNat_ofNat, ew8, ew25, ew7, ew31]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have s4 := nat_div_mod_lt imm.toNat 4096 2 (by omega)
    have s3 := nat_split_step imm.toNat 2048 2
    have s2 := nat_split_step imm.toNat 32 64
    have s1 := nat_split_step imm.toNat 2 16
    have s0 : (imm.toNat / 2) * 2 = imm.toNat := by
      have := Nat.div_add_mod imm.toNat 2
      omega
    have hsum :
        imm.toNat / 2 % 16 * 2 +
        imm.toNat / 32 % 64 * 32 +
        imm.toNat / 2048 % 2 * 2048 +
        imm.toNat / 4096 % 2 * 4096 = imm.toNat := by
      rw [s4]
      calc
        imm.toNat / 2 % 16 * 2 + imm.toNat / 32 % 64 * 32 +
            imm.toNat / 2048 % 2 * 2048 + imm.toNat / 4096 * 4096
          = imm.toNat / 2 % 16 * 2 + imm.toNat / 32 % 64 * 32 +
            (imm.toNat / 2048 % 2 + imm.toNat / (2048 * 2) * 2) * 2048 := by omega
        _ = imm.toNat / 2 % 16 * 2 + (imm.toNat / 32 % 64 + imm.toNat / (32 * 64) * 64) * 32 := by
            rw [s3]; omega
        _ = (imm.toNat / 2 % 16 + imm.toNat / (2 * 16) * 16) * 2 := by
            rw [s2]; omega
        _ = imm.toNat := by
            rw [s1]; exact s0
    rw [hsum, Nat.mod_eq_of_lt (by omega)]

private theorem extract_encU (imm : BitVec 20) (rd : Reg) (opcode : BitVec 7) :
    let w := encU imm rd opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 20 = imm := by
  have h1 := opcode.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := imm.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + imm.toNat * 32)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat imm.toNat
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128) imm.toNat 0
      12 20 (by omega) (by omega) (by omega) (by omega)

private theorem extract_encJ (imm : BitVec 21) (rd : Reg) (opcode : BitVec 7)
    (heven : imm.toNat % 2 = 0) :
    let w := encJ imm rd opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    decodeImmJ w = imm := by
  have h1 := opcode.isLt
  have h2 := (Reg.toBitVec5 rd).isLt
  have h3 := imm.isLt
  have hb19_12 := (imm.extractLsb' 12 8).isLt
  have hb11 := (imm.extractLsb' 11 1).isLt
  have hb10_1 := (imm.extractLsb' 1 10).isLt
  have hb20 := (imm.extractLsb' 20 1).isLt
  have ew12 : ((encJ imm rd opcode).extractLsb' 12 8).toNat = (imm.extractLsb' 12 8).toNat :=
    bitvec_extract_pack _ (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128)
      (imm.extractLsb' 12 8).toNat
      ((imm.extractLsb' 11 1).toNat + (imm.extractLsb' 1 10).toNat * 2 +
       (imm.extractLsb' 20 1).toNat * 2048)
      12 8 (by omega) (by omega) (by omega) (by omega)
  have ew20 : ((encJ imm rd opcode).extractLsb' 20 1).toNat = (imm.extractLsb' 11 1).toNat :=
    bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + (imm.extractLsb' 12 8).toNat * 4096)
      (imm.extractLsb' 11 1).toNat
      ((imm.extractLsb' 1 10).toNat + (imm.extractLsb' 20 1).toNat * 1024)
      20 1 (by omega) (by omega) (by omega) (by omega)
  have ew21 : ((encJ imm rd opcode).extractLsb' 21 10).toNat = (imm.extractLsb' 1 10).toNat :=
    bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + (imm.extractLsb' 12 8).toNat * 4096 +
       (imm.extractLsb' 11 1).toNat * 1048576)
      (imm.extractLsb' 1 10).toNat (imm.extractLsb' 20 1).toNat
      21 10 (by omega) (by omega) (by omega) (by omega)
  have ew31 : ((encJ imm rd opcode).extractLsb' 31 1).toNat = (imm.extractLsb' 20 1).toNat :=
    bitvec_extract_pack _
      (opcode.toNat + (Reg.toBitVec5 rd).toNat * 128 + (imm.extractLsb' 12 8).toNat * 4096 +
       (imm.extractLsb' 11 1).toNat * 1048576 + (imm.extractLsb' 1 10).toNat * 2097152)
      (imm.extractLsb' 20 1).toNat 0
      31 1 (by omega) (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      ((Reg.toBitVec5 rd).toNat + (imm.extractLsb' 12 8).toNat * 32 +
       (imm.extractLsb' 11 1).toNat * 8192 + (imm.extractLsb' 1 10).toNat * 16384 +
       (imm.extractLsb' 20 1).toNat * 16777216)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat (Reg.toBitVec5 rd).toNat
      ((imm.extractLsb' 12 8).toNat + (imm.extractLsb' 11 1).toNat * 256 +
       (imm.extractLsb' 1 10).toNat * 512 + (imm.extractLsb' 20 1).toNat * 524288)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    unfold decodeImmJ
    rw [BitVec.toNat_ofNat, ew21, ew20, ew12, ew31]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have s4 := nat_div_mod_lt imm.toNat 1048576 2 (by omega)
    have s3 := nat_split_step imm.toNat 4096 256
    have s2 := nat_split_step imm.toNat 2048 2
    have s1 := nat_split_step imm.toNat 2 1024
    have s0 : (imm.toNat / 2) * 2 = imm.toNat := by
      have := Nat.div_add_mod imm.toNat 2
      omega
    have hsum :
        imm.toNat / 2 % 1024 * 2 +
        imm.toNat / 2048 % 2 * 2048 +
        imm.toNat / 4096 % 256 * 4096 +
        imm.toNat / 1048576 % 2 * 1048576 = imm.toNat := by
      rw [s4]
      calc
        imm.toNat / 2 % 1024 * 2 + imm.toNat / 2048 % 2 * 2048 +
            imm.toNat / 4096 % 256 * 4096 + imm.toNat / 1048576 * 1048576
          = imm.toNat / 2 % 1024 * 2 + imm.toNat / 2048 % 2 * 2048 +
            (imm.toNat / 4096 % 256 + imm.toNat / (4096 * 256) * 256) * 4096 := by omega
        _ = imm.toNat / 2 % 1024 * 2 +
            (imm.toNat / 2048 % 2 + imm.toNat / (2048 * 2) * 2) * 2048 := by
            rw [s3]; omega
        _ = (imm.toNat / 2 % 1024 + imm.toNat / (2 * 1024) * 1024) * 2 := by
            rw [s2]; omega
        _ = imm.toNat := by
            rw [s1]; exact s0
    rw [hsum, Nat.mod_eq_of_lt (by omega)]

private theorem extract_encR_0 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 0 7 = op := (extract_encR f7 rs2 rs1 f3 rd op).1
private theorem extract_encR_7 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 7 5 = Reg.toBitVec5 rd := (extract_encR f7 rs2 rs1 f3 rd op).2.1
private theorem extract_encR_12 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 12 3 = f3 := (extract_encR f7 rs2 rs1 f3 rd op).2.2.1
private theorem extract_encR_15 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 15 5 = Reg.toBitVec5 rs1 := (extract_encR f7 rs2 rs1 f3 rd op).2.2.2.1
private theorem extract_encR_20 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 20 5 = Reg.toBitVec5 rs2 := (extract_encR f7 rs2 rs1 f3 rd op).2.2.2.2.1
private theorem extract_encR_25 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 25 7 = f7 := (extract_encR f7 rs2 rs1 f3 rd op).2.2.2.2.2

private theorem extract_encI_0 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 0 7 = op := (extract_encI imm rs1 f3 rd op).1
private theorem extract_encI_7 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 7 5 = Reg.toBitVec5 rd := (extract_encI imm rs1 f3 rd op).2.1
private theorem extract_encI_12 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 12 3 = f3 := (extract_encI imm rs1 f3 rd op).2.2.1
private theorem extract_encI_15 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 15 5 = Reg.toBitVec5 rs1 := (extract_encI imm rs1 f3 rd op).2.2.2.1
private theorem extract_encI_20 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 20 12 = imm := (extract_encI imm rs1 f3 rd op).2.2.2.2

private theorem extract_encS_0 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 0 7 = op := (extract_encS imm rs2 rs1 f3 op).1
private theorem extract_encS_12 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 12 3 = f3 := (extract_encS imm rs2 rs1 f3 op).2.1
private theorem extract_encS_15 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 15 5 = Reg.toBitVec5 rs1 := (extract_encS imm rs2 rs1 f3 op).2.2.1
private theorem extract_encS_20 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 20 5 = Reg.toBitVec5 rs2 := (extract_encS imm rs2 rs1 f3 op).2.2.2.1
private theorem extract_encS_imm (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    decodeImmS (encS imm rs2 rs1 f3 op) = imm := (extract_encS imm rs2 rs1 f3 op).2.2.2.2

private theorem extract_encB_0 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    (encB imm rs2 rs1 f3 op).extractLsb' 0 7 = op := (extract_encB imm rs2 rs1 f3 op h).1
private theorem extract_encB_12 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    (encB imm rs2 rs1 f3 op).extractLsb' 12 3 = f3 := (extract_encB imm rs2 rs1 f3 op h).2.1
private theorem extract_encB_15 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    (encB imm rs2 rs1 f3 op).extractLsb' 15 5 = Reg.toBitVec5 rs1 := (extract_encB imm rs2 rs1 f3 op h).2.2.1
private theorem extract_encB_20 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    (encB imm rs2 rs1 f3 op).extractLsb' 20 5 = Reg.toBitVec5 rs2 := (extract_encB imm rs2 rs1 f3 op h).2.2.2.1
private theorem extract_encB_imm (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    decodeImmB (encB imm rs2 rs1 f3 op) = imm := (extract_encB imm rs2 rs1 f3 op h).2.2.2.2

private theorem extract_encU_0 (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encU imm rd op).extractLsb' 0 7 = op := (extract_encU imm rd op).1
private theorem extract_encU_7 (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encU imm rd op).extractLsb' 7 5 = Reg.toBitVec5 rd := (extract_encU imm rd op).2.1
private theorem extract_encU_12 (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encU imm rd op).extractLsb' 12 20 = imm := (extract_encU imm rd op).2.2

private theorem extract_encJ_0 (imm : BitVec 21) (rd : Reg) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    (encJ imm rd op).extractLsb' 0 7 = op := (extract_encJ imm rd op h).1
private theorem extract_encJ_7 (imm : BitVec 21) (rd : Reg) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    (encJ imm rd op).extractLsb' 7 5 = Reg.toBitVec5 rd := (extract_encJ imm rd op h).2.1
private theorem extract_encJ_imm (imm : BitVec 21) (rd : Reg) (op : BitVec 7) (h : imm.toNat % 2 = 0) :
    decodeImmJ (encJ imm rd op) = imm := (extract_encJ imm rd op h).2.2

private theorem decode_op33 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x33) :
    decode w = decodeOp33 (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (Reg.ofBitVec5 (w.extractLsb' 20 5)) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op13 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x13) :
    decode w = decodeOp13 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (w.extractLsb' 20 12) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op3b (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x3b) :
    decode w = decodeOp3b (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (Reg.ofBitVec5 (w.extractLsb' 20 5)) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op1b (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x1b) :
    decode w = decodeOp1b (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (w.extractLsb' 20 12) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op37 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x37) :
    decode w = some (.LUI (Reg.ofBitVec5 (w.extractLsb' 7 5)) (w.extractLsb' 12 20)) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op17 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x17) :
    decode w = some (.AUIPC (Reg.ofBitVec5 (w.extractLsb' 7 5)) (w.extractLsb' 12 20)) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op03 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x03) :
    decode w = decodeOp03 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (w.extractLsb' 20 12) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op23 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x23) :
    decode w = decodeOp23 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))
      (decodeImmS w) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op63 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x63) :
    decode w = decodeOp63 (w.extractLsb' 12 3).toNat
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))
      (decodeImmB w) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op6f (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x6f) :
    decode w = some (.JAL (Reg.ofBitVec5 (w.extractLsb' 7 5)) (decodeImmJ w)) := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_op67 (w : InstWord) (hop : (w.extractLsb' 0 7).toNat = 0x67) :
    decode w =
      if (w.extractLsb' 12 3).toNat == 0x0 then
        some (.JALR (Reg.ofBitVec5 (w.extractLsb' 7 5))
                    (Reg.ofBitVec5 (w.extractLsb' 15 5))
                    (w.extractLsb' 20 12))
      else none := by
  unfold decode; dsimp only; rw [hop]; rfl

private theorem decode_encR_33 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    decode (encR f7 rs2 rs1 f3 rd 0x33#7) = decodeOp33 f7.toNat f3.toNat rd rs1 rs2 := by
  rw [decode_op33 _ (by rw [extract_encR_0]; rfl)]
  rw [extract_encR_25, extract_encR_12, extract_encR_7, extract_encR_15, extract_encR_20,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

private theorem decode_encR_3b (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    decode (encR f7 rs2 rs1 f3 rd 0x3b#7) = decodeOp3b f7.toNat f3.toNat rd rs1 rs2 := by
  rw [decode_op3b _ (by rw [extract_encR_0]; rfl)]
  rw [extract_encR_25, extract_encR_12, extract_encR_7, extract_encR_15, extract_encR_20,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

private theorem decode_encI_13 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    decode (encI imm rs1 f3 rd 0x13#7) = decodeOp13 f3.toNat rd rs1 imm := by
  rw [decode_op13 _ (by rw [extract_encI_0]; rfl)]
  rw [extract_encI_12, extract_encI_7, extract_encI_15, extract_encI_20,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

private theorem decode_encI_1b (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    decode (encI imm rs1 f3 rd 0x1b#7) = decodeOp1b f3.toNat rd rs1 imm := by
  rw [decode_op1b _ (by rw [extract_encI_0]; rfl)]
  rw [extract_encI_12, extract_encI_7, extract_encI_15, extract_encI_20,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

private theorem decode_encI_03 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    decode (encI imm rs1 f3 rd 0x03#7) = decodeOp03 f3.toNat rd rs1 imm := by
  rw [decode_op03 _ (by rw [extract_encI_0]; rfl)]
  rw [extract_encI_12, extract_encI_7, extract_encI_15, extract_encI_20,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

private theorem decode_encS_23 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) :
    decode (encS imm rs2 rs1 f3 0x23#7) = decodeOp23 f3.toNat rs1 rs2 imm := by
  rw [decode_op23 _ (by rw [extract_encS_0]; rfl)]
  rw [extract_encS_12, extract_encS_15, extract_encS_20, extract_encS_imm,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

private theorem decode_encB_63 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3)
    (heven : imm.toNat % 2 = 0) :
    decode (encB imm rs2 rs1 f3 0x63#7) = decodeOp63 f3.toNat rs1 rs2 imm := by
  rw [decode_op63 _ (by rw [extract_encB_0 _ _ _ _ _ heven]; rfl)]
  rw [extract_encB_12 _ _ _ _ _ heven, extract_encB_15 _ _ _ _ _ heven,
      extract_encB_20 _ _ _ _ _ heven, extract_encB_imm _ _ _ _ _ heven,
      Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]

/-- Round-trip theorem: decoding the encoding of any validly encodable RV64IM
    instruction recovers the exact instruction. -/
theorem decode_encode (i : Instr) (hv : i.validEncoding) : decode (encode i) = some i := by
  cases i with
  | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
  | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
  | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _
  | DIV _ _ _ | DIVU _ _ _ | REM _ _ _ | REMU _ _ _ =>
    rw [encode, decode_encR_33]; rfl
  | ADDW _ _ _ | SUBW _ _ _ | SLLW _ _ _ | SRLW _ _ _ | SRAW _ _ _
  | MULW _ _ _ | DIVW _ _ _ | DIVUW _ _ _ | REMW _ _ _ | REMUW _ _ _ =>
    rw [encode, decode_encR_3b]; rfl
  | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _ =>
    rw [encode, decode_encI_13]; rfl
  | SLLI rd rs1 shamt =>
    rw [encode, encIShift6, decode_encI_13]
    unfold decodeOp13
    rw [packShift6_hi, packShift6_lo]; rfl
  | SRLI rd rs1 shamt =>
    rw [encode, encIShift6, decode_encI_13]
    unfold decodeOp13
    rw [packShift6_hi, packShift6_lo]; rfl
  | SRAI rd rs1 shamt =>
    rw [encode, encIShift6, decode_encI_13]
    unfold decodeOp13
    rw [packShift6_hi, packShift6_lo]; rfl
  | ADDIW _ _ _ =>
    rw [encode, decode_encI_1b]; rfl
  | SLLIW rd rs1 shamt =>
    rw [encode, encIShift5, decode_encI_1b]
    unfold decodeOp1b
    rw [packShift5_hi, packShift5_lo]; rfl
  | SRLIW rd rs1 shamt =>
    rw [encode, encIShift5, decode_encI_1b]
    unfold decodeOp1b
    rw [packShift5_hi, packShift5_lo]; rfl
  | SRAIW rd rs1 shamt =>
    rw [encode, encIShift5, decode_encI_1b]
    unfold decodeOp1b
    rw [packShift5_hi, packShift5_lo]; rfl
  | LUI rd imm =>
    rw [encode, decode_op37 _ (by rw [extract_encU_0]; rfl)]
    rw [extract_encU_7, extract_encU_12, Reg.ofBitVec5_toBitVec5]
  | AUIPC rd imm =>
    rw [encode, decode_op17 _ (by rw [extract_encU_0]; rfl)]
    rw [extract_encU_7, extract_encU_12, Reg.ofBitVec5_toBitVec5]
  | LB _ _ _ | LH _ _ _ | LW _ _ _ | LD _ _ _ | LBU _ _ _ | LHU _ _ _ | LWU _ _ _ =>
    rw [encode, decode_encI_03]; rfl
  | SB _ _ _ | SH _ _ _ | SW _ _ _ | SD _ _ _ =>
    rw [encode, decode_encS_23]; rfl
  | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _ =>
    rw [encode, decode_encB_63 _ _ _ _ hv]; rfl
  | JAL rd imm =>
    rw [encode, decode_op6f _ (by rw [extract_encJ_0 _ _ _ hv]; rfl)]
    rw [extract_encJ_7 _ _ _ hv, extract_encJ_imm _ _ _ hv, Reg.ofBitVec5_toBitVec5]
  | JALR rd rs1 imm =>
    rw [encode, decode_op67 _ (by rw [extract_encI_0]; rfl)]
    rw [extract_encI_12, extract_encI_7, extract_encI_15, extract_encI_20,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl

theorem decodeImmB_even (w : InstWord) : (decodeImmB w).toNat % 2 = 0 := by
  unfold decodeImmB
  rw [BitVec.toNat_ofNat]
  have hdvd : 2 ∣ 2 ^ 13 := ⟨2 ^ 12, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

theorem decodeImmJ_even (w : InstWord) : (decodeImmJ w).toNat % 2 = 0 := by
  unfold decodeImmJ
  rw [BitVec.toNat_ofNat]
  have hdvd : 2 ∣ 2 ^ 21 := ⟨2 ^ 20, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  omega

private theorem valid_of_ite {c : Bool} {a b : Option Instr} {i : Instr}
    (ha : a = some i → i.validEncoding) (hb : b = some i → i.validEncoding)
    (h : (if c = true then a else b) = some i) : i.validEncoding := by
  cases c
  · exact hb h
  · exact ha h

private theorem decodeOp33_valid {f7 f3 : Nat} {rd rs1 rs2 : Reg} {i : Instr}
    (h : decodeOp33 f7 f3 rd rs1 rs2 = some i) : i.validEncoding := by
  revert h; unfold decodeOp33
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact trivial))

private theorem decodeOp13_valid {f3 : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    {i : Instr} (h : decodeOp13 f3 rd rs1 imm = some i) : i.validEncoding := by
  revert h; unfold decodeOp13
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact trivial))

private theorem decodeOp3b_valid {f7 f3 : Nat} {rd rs1 rs2 : Reg} {i : Instr}
    (h : decodeOp3b f7 f3 rd rs1 rs2 = some i) : i.validEncoding := by
  revert h; unfold decodeOp3b
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact trivial))

private theorem decodeOp1b_valid {f3 : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    {i : Instr} (h : decodeOp1b f3 rd rs1 imm = some i) : i.validEncoding := by
  revert h; unfold decodeOp1b
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact trivial))

private theorem decodeOp03_valid {f3 : Nat} {rd rs1 : Reg} {imm : BitVec 12} {i : Instr}
    (h : decodeOp03 f3 rd rs1 imm = some i) : i.validEncoding := by
  revert h; unfold decodeOp03
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact trivial))

private theorem decodeOp23_valid {f3 : Nat} {rs1 rs2 : Reg} {imm : BitVec 12} {i : Instr}
    (h : decodeOp23 f3 rs1 rs2 imm = some i) : i.validEncoding := by
  revert h; unfold decodeOp23
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact trivial))

private theorem decodeOp63_valid {f3 : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (heven : imm.toNat % 2 = 0) {i : Instr}
    (h : decodeOp63 f3 rs1 rs2 imm = some i) : i.validEncoding := by
  revert h; unfold decodeOp63
  repeat (first | apply valid_of_ite | (intro h; cases h <;> exact heven))

/-- Every decoded instruction satisfies `validEncoding`. -/
theorem decode_validEncoding {w : InstWord} {i : Instr} (h : decode w = some i) :
    i.validEncoding := by
  revert h; unfold decode; dsimp only
  apply valid_of_ite (fun h => decodeOp33_valid h)
  apply valid_of_ite (fun h => decodeOp13_valid h)
  apply valid_of_ite (fun h => decodeOp3b_valid h)
  apply valid_of_ite (fun h => decodeOp1b_valid h)
  apply valid_of_ite (fun h => by cases h; exact trivial)
  apply valid_of_ite (fun h => by cases h; exact trivial)
  apply valid_of_ite (fun h => decodeOp03_valid h)
  apply valid_of_ite (fun h => decodeOp23_valid h)
  apply valid_of_ite (fun h => decodeOp63_valid (decodeImmB_even w) h)
  apply valid_of_ite (fun h => by cases h; exact decodeImmJ_even w)
  apply valid_of_ite
  · apply valid_of_ite (fun h => by cases h; exact trivial) (fun h => by cases h)
  · intro h; cases h

private theorem of_ite_nat {a b : Nat} {t e : Option Instr} {w : InstWord} {i : Instr}
    (ht : a = b → t = some i → encode i = w) (he : e = some i → encode i = w)
    (h : (if (a == b) = true then t else e) = some i) : encode i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem reconstruct_packShift6 (imm : BitVec 12) (f6 : BitVec 6)
    (hf6 : (imm.extractLsb' 6 6).toNat = f6.toNat) :
    packShift6 f6 (imm.extractLsb' 0 6) = imm := by
  apply BitVec.eq_of_toNat_eq
  unfold packShift6
  rw [BitVec.toNat_ofNat, ← hf6]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have himm := imm.isLt
  have s1 := nat_div_mod_lt imm.toNat 64 64 (by omega)
  have s0 : imm.toNat / 1 % 64 + imm.toNat / 64 * 64 = imm.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod imm.toNat 64
  rw [s1, s0, Nat.mod_eq_of_lt himm]

private theorem reconstruct_packShift5 (imm : BitVec 12) (f7 : BitVec 7)
    (hf7 : (imm.extractLsb' 5 7).toNat = f7.toNat) :
    packShift5 f7 (imm.extractLsb' 0 5) = imm := by
  apply BitVec.eq_of_toNat_eq
  unfold packShift5
  rw [BitVec.toNat_ofNat, ← hf7]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have himm := imm.isLt
  have s1 := nat_div_mod_lt imm.toNat 32 128 (by omega)
  have s0 : imm.toNat / 1 % 32 + imm.toNat / 32 * 32 = imm.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod imm.toNat 32
  rw [s1, s0, Nat.mod_eq_of_lt himm]

private theorem nat_reassemble_R (n : Nat) (h : n < 2 ^ 32) :
    (n / 1 % 128 +
     n / 128 % 32 * 128 +
     n / 4096 % 8 * 4096 +
     n / 32768 % 32 * 32768 +
     n / 1048576 % 32 * 1048576 +
     n / 33554432 % 128 * 33554432) % 2 ^ 32 = n := by
  have s5 := nat_div_mod_lt n 33554432 128 (by omega)
  have s4 := nat_split_step n 1048576 32
  have s3 := nat_split_step n 32768 32
  have s2 := nat_split_step n 4096 8
  have s1 := nat_split_step n 128 32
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

private theorem reconstruct_encR (w : InstWord) (f7 : BitVec 7) (f3 : BitVec 3) (op : BitVec 7)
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
  exact nat_reassemble_R w.toNat w.isLt

private theorem reconstruct_encI (w : InstWord) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat) :
    encI (w.extractLsb' 20 12) (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encI
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5, ← hop, ← hf3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s4 := nat_div_mod_lt w.toNat 1048576 4096 (by omega)
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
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

private theorem reconstruct_encU (w : InstWord) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat) :
    encU (w.extractLsb' 12 20) (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold encU
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, ← hop]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s2 := nat_div_mod_lt w.toNat 4096 1048576 (by omega)
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
      w.toNat / 4096 % 1048576 * 4096 = w.toNat := by
    rw [s2]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 * 4096
        = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_encS (w : InstWord) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat) :
    encS (decodeImmS w) (Reg.ofBitVec5 (w.extractLsb' 20 5))
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) f3 op = w := by
  have hlo := (w.extractLsb' 7 5).isLt
  have hhi := (w.extractLsb' 25 7).isLt
  have h05 : ((decodeImmS w).extractLsb' 0 5).toNat = (w.extractLsb' 7 5).toNat :=
    bitvec_extract_pack _ 0 (w.extractLsb' 7 5).toNat (w.extractLsb' 25 7).toNat
      0 5 (by omega) (by omega) (by omega) (by omega)
  have h57 : ((decodeImmS w).extractLsb' 5 7).toNat = (w.extractLsb' 25 7).toNat :=
    bitvec_extract_pack _ (w.extractLsb' 7 5).toNat (w.extractLsb' 25 7).toNat 0
      5 7 (by omega) (by omega) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  unfold encS
  dsimp only
  rw [BitVec.toNat_ofNat, h05, h57, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      ← hop, ← hf3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_R w.toNat w.isLt

private theorem reconstruct_encB (w : InstWord) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat) :
    encB (decodeImmB w) (Reg.ofBitVec5 (w.extractLsb' 20 5))
      (Reg.ofBitVec5 (w.extractLsb' 15 5)) f3 op = w := by
  have hw8 := (w.extractLsb' 8 4).isLt
  have hw25 := (w.extractLsb' 25 6).isLt
  have hw7 := (w.extractLsb' 7 1).isLt
  have hw31 := (w.extractLsb' 31 1).isLt
  have hb4_1 : ((decodeImmB w).extractLsb' 1 4).toNat = (w.extractLsb' 8 4).toNat :=
    bitvec_extract_pack _ 0 (w.extractLsb' 8 4).toNat
      ((w.extractLsb' 25 6).toNat + (w.extractLsb' 7 1).toNat * 64 +
       (w.extractLsb' 31 1).toNat * 128)
      1 4 (by omega) (by omega) (by omega) (by omega)
  have hb10_5 : ((decodeImmB w).extractLsb' 5 6).toNat = (w.extractLsb' 25 6).toNat :=
    bitvec_extract_pack _ ((w.extractLsb' 8 4).toNat * 2) (w.extractLsb' 25 6).toNat
      ((w.extractLsb' 7 1).toNat + (w.extractLsb' 31 1).toNat * 2)
      5 6 (by omega) (by omega) (by omega) (by omega)
  have hb11 : ((decodeImmB w).extractLsb' 11 1).toNat = (w.extractLsb' 7 1).toNat :=
    bitvec_extract_pack _
      ((w.extractLsb' 8 4).toNat * 2 + (w.extractLsb' 25 6).toNat * 32)
      (w.extractLsb' 7 1).toNat (w.extractLsb' 31 1).toNat
      11 1 (by omega) (by omega) (by omega) (by omega)
  have hb12 : ((decodeImmB w).extractLsb' 12 1).toNat = (w.extractLsb' 31 1).toNat :=
    bitvec_extract_pack _
      ((w.extractLsb' 8 4).toNat * 2 + (w.extractLsb' 25 6).toNat * 32 +
       (w.extractLsb' 7 1).toNat * 2048)
      (w.extractLsb' 31 1).toNat 0
      12 1 (by omega) (by omega) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  unfold encB
  dsimp only
  rw [BitVec.toNat_ofNat, hb11, hb4_1, hb10_5, hb12,
      Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5, ← hop, ← hf3]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s7 := nat_div_mod_lt w.toNat 2147483648 2 (by omega)
  have s6 := nat_split_step w.toNat 33554432 64
  have s5 := nat_split_step w.toNat 1048576 32
  have s4 := nat_split_step w.toNat 32768 32
  have s3 := nat_split_step w.toNat 4096 8
  have s2 := nat_split_step w.toNat 256 16
  have s1 := nat_split_step w.toNat 128 2
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 + w.toNat / 256 % 16 * 256 +
      w.toNat / 4096 % 8 * 4096 + w.toNat / 32768 % 32 * 32768 +
      w.toNat / 1048576 % 32 * 1048576 + w.toNat / 33554432 % 64 * 33554432 +
      w.toNat / 2147483648 % 2 * 2147483648 = w.toNat := by
    rw [s7]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 + w.toNat / 256 % 16 * 256 +
          w.toNat / 4096 % 8 * 4096 + w.toNat / 32768 % 32 * 32768 +
          w.toNat / 1048576 % 32 * 1048576 + w.toNat / 33554432 % 64 * 33554432 +
          w.toNat / 2147483648 * 2147483648
        = w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 + w.toNat / 256 % 16 * 256 +
          w.toNat / 4096 % 8 * 4096 + w.toNat / 32768 % 32 * 32768 +
          w.toNat / 1048576 % 32 * 1048576 +
          (w.toNat / 33554432 % 64 + w.toNat / (33554432 * 64) * 64) * 33554432 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 + w.toNat / 256 % 16 * 256 +
          w.toNat / 4096 % 8 * 4096 + w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 32 + w.toNat / (1048576 * 32) * 32) * 1048576 := by rw [s6]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 + w.toNat / 256 % 16 * 256 +
          w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s5]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 + w.toNat / 256 % 16 * 256 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 2 * 128 +
          (w.toNat / 256 % 16 + w.toNat / (256 * 16) * 16) * 256 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 2 + w.toNat / (128 * 2) * 2) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_encJ (w : InstWord) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat) :
    encJ (decodeImmJ w) (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  have hw21 := (w.extractLsb' 21 10).isLt
  have hw20 := (w.extractLsb' 20 1).isLt
  have hw12 := (w.extractLsb' 12 8).isLt
  have hw31 := (w.extractLsb' 31 1).isLt
  have hb10_1 : ((decodeImmJ w).extractLsb' 1 10).toNat = (w.extractLsb' 21 10).toNat :=
    bitvec_extract_pack _ 0 (w.extractLsb' 21 10).toNat
      ((w.extractLsb' 20 1).toNat + (w.extractLsb' 12 8).toNat * 2 +
       (w.extractLsb' 31 1).toNat * 512)
      1 10 (by omega) (by omega) (by omega) (by omega)
  have hb11 : ((decodeImmJ w).extractLsb' 11 1).toNat = (w.extractLsb' 20 1).toNat :=
    bitvec_extract_pack _ ((w.extractLsb' 21 10).toNat * 2) (w.extractLsb' 20 1).toNat
      ((w.extractLsb' 12 8).toNat + (w.extractLsb' 31 1).toNat * 256)
      11 1 (by omega) (by omega) (by omega) (by omega)
  have hb19_12 : ((decodeImmJ w).extractLsb' 12 8).toNat = (w.extractLsb' 12 8).toNat :=
    bitvec_extract_pack _
      ((w.extractLsb' 21 10).toNat * 2 + (w.extractLsb' 20 1).toNat * 2048)
      (w.extractLsb' 12 8).toNat (w.extractLsb' 31 1).toNat
      12 8 (by omega) (by omega) (by omega) (by omega)
  have hb20 : ((decodeImmJ w).extractLsb' 20 1).toNat = (w.extractLsb' 31 1).toNat :=
    bitvec_extract_pack _
      ((w.extractLsb' 21 10).toNat * 2 + (w.extractLsb' 20 1).toNat * 2048 +
       (w.extractLsb' 12 8).toNat * 4096)
      (w.extractLsb' 31 1).toNat 0
      20 1 (by omega) (by omega) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  unfold encJ
  dsimp only
  rw [BitVec.toNat_ofNat, hb19_12, hb11, hb10_1, hb20, Reg.toBitVec5_ofBitVec5, ← hop]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s5 := nat_div_mod_lt w.toNat 2147483648 2 (by omega)
  have s4 := nat_split_step w.toNat 2097152 1024
  have s3 := nat_split_step w.toNat 1048576 2
  have s2 := nat_split_step w.toNat 4096 256
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 256 * 4096 +
      w.toNat / 1048576 % 2 * 1048576 + w.toNat / 2097152 % 1024 * 2097152 +
      w.toNat / 2147483648 % 2 * 2147483648 = w.toNat := by
    rw [s5]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 256 * 4096 +
          w.toNat / 1048576 % 2 * 1048576 + w.toNat / 2097152 % 1024 * 2097152 +
          w.toNat / 2147483648 * 2147483648
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 256 * 4096 +
          w.toNat / 1048576 % 2 * 1048576 +
          (w.toNat / 2097152 % 1024 + w.toNat / (2097152 * 1024) * 1024) * 2097152 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 256 * 4096 +
          (w.toNat / 1048576 % 2 + w.toNat / (1048576 * 2) * 2) * 1048576 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 256 + w.toNat / (4096 * 256) * 256) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem encode_decodeOp33 {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x33)
    (h : decodeOp33 (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
          (Reg.ofBitVec5 (w.extractLsb' 20 5)) = some i) : encode i = w := by
  revert h; unfold decodeOp33
  apply of_ite_nat (fun hf7 => by
    repeat (first
      | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w _ _ 0x33#7 hop hf3 hf7)
      | (intro h; cases h)))
  apply of_ite_nat (fun hf7 => by
    repeat (first
      | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w _ _ 0x33#7 hop hf3 hf7)
      | (intro h; cases h)))
  apply of_ite_nat (fun hf7 => by
    repeat (first
      | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w _ _ 0x33#7 hop hf3 hf7)
      | (intro h; cases h)))
  intro h; cases h

private theorem encode_decodeOp13 {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x13)
    (h : decodeOp13 (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
          (w.extractLsb' 20 12) = some i) : encode i = w := by
  revert h; unfold decodeOp13
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x0#3 0x13#7 hop hf3)
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x2#3 0x13#7 hop hf3)
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x3#3 0x13#7 hop hf3)
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x4#3 0x13#7 hop hf3)
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x6#3 0x13#7 hop hf3)
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x7#3 0x13#7 hop hf3)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf6 h => by
      cases h; rw [encode, encIShift6, reconstruct_packShift6 _ 0x00#6 hf6]
      exact reconstruct_encI w 0x1#3 0x13#7 hop hf3)
    intro h; cases h)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf6 h => by
      cases h; rw [encode, encIShift6, reconstruct_packShift6 _ 0x00#6 hf6]
      exact reconstruct_encI w 0x5#3 0x13#7 hop hf3)
    apply of_ite_nat (fun hf6 h => by
      cases h; rw [encode, encIShift6, reconstruct_packShift6 _ 0x10#6 hf6]
      exact reconstruct_encI w 0x5#3 0x13#7 hop hf3)
    intro h; cases h)
  intro h; cases h

private theorem encode_decodeOp3b {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x3b)
    (h : decodeOp3b (w.extractLsb' 25 7).toNat (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
          (Reg.ofBitVec5 (w.extractLsb' 20 5)) = some i) : encode i = w := by
  revert h; unfold decodeOp3b
  apply of_ite_nat (fun hf7 => by
    repeat (first
      | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w _ _ 0x3b#7 hop hf3 hf7)
      | (intro h; cases h)))
  apply of_ite_nat (fun hf7 => by
    repeat (first
      | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w _ _ 0x3b#7 hop hf3 hf7)
      | (intro h; cases h)))
  apply of_ite_nat (fun hf7 => by
    repeat (first
      | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w _ _ 0x3b#7 hop hf3 hf7)
      | (intro h; cases h)))
  intro h; cases h

private theorem encode_decodeOp1b {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x1b)
    (h : decodeOp1b (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
          (w.extractLsb' 20 12) = some i) : encode i = w := by
  revert h; unfold decodeOp1b
  apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x0#3 0x1b#7 hop hf3)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf7 h => by
      cases h; rw [encode, encIShift5, reconstruct_packShift5 _ 0x00#7 hf7]
      exact reconstruct_encI w 0x1#3 0x1b#7 hop hf3)
    intro h; cases h)
  apply of_ite_nat (fun hf3 => by
    apply of_ite_nat (fun hf7 h => by
      cases h; rw [encode, encIShift5, reconstruct_packShift5 _ 0x00#7 hf7]
      exact reconstruct_encI w 0x5#3 0x1b#7 hop hf3)
    apply of_ite_nat (fun hf7 h => by
      cases h; rw [encode, encIShift5, reconstruct_packShift5 _ 0x20#7 hf7]
      exact reconstruct_encI w 0x5#3 0x1b#7 hop hf3)
    intro h; cases h)
  intro h; cases h

private theorem encode_decodeOp03 {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x03)
    (h : decodeOp03 (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 7 5)) (Reg.ofBitVec5 (w.extractLsb' 15 5))
          (w.extractLsb' 20 12) = some i) : encode i = w := by
  revert h; unfold decodeOp03
  repeat (first
    | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w _ 0x03#7 hop hf3)
    | (intro h; cases h))

private theorem encode_decodeOp23 {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x23)
    (h : decodeOp23 (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))
          (decodeImmS w) = some i) : encode i = w := by
  revert h; unfold decodeOp23
  repeat (first
    | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encS w _ 0x23#7 hop hf3)
    | (intro h; cases h))

private theorem encode_decodeOp63 {w : InstWord} {i : Instr}
    (hop : (w.extractLsb' 0 7).toNat = 0x63)
    (h : decodeOp63 (w.extractLsb' 12 3).toNat
          (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 20 5))
          (decodeImmB w) = some i) : encode i = w := by
  revert h; unfold decodeOp63
  repeat (first
    | apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encB w _ 0x63#7 hop hf3)
    | (intro h; cases h))

/-- Converse round-trip theorem: every 32-bit machine word accepted by `decode`
    re-encodes bit-for-bit identically, proving `decode` has zero reserved or
    ignored bit holes. -/
theorem encode_decode {w : InstWord} {i : Instr} (h : decode w = some i) : encode i = w := by
  revert h; unfold decode; dsimp only
  apply of_ite_nat (fun hop h => encode_decodeOp33 hop h)
  apply of_ite_nat (fun hop h => encode_decodeOp13 hop h)
  apply of_ite_nat (fun hop h => encode_decodeOp3b hop h)
  apply of_ite_nat (fun hop h => encode_decodeOp1b hop h)
  apply of_ite_nat (fun hop h => by cases h; exact reconstruct_encU w 0x37#7 hop)
  apply of_ite_nat (fun hop h => by cases h; exact reconstruct_encU w 0x17#7 hop)
  apply of_ite_nat (fun hop h => encode_decodeOp03 hop h)
  apply of_ite_nat (fun hop h => encode_decodeOp23 hop h)
  apply of_ite_nat (fun hop h => encode_decodeOp63 hop h)
  apply of_ite_nat (fun hop h => by cases h; exact reconstruct_encJ w 0x6f#7 hop)
  apply of_ite_nat (fun hop => by
    apply of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encI w 0x0#3 0x67#7 hop hf3)
    intro h; cases h)
  intro h; cases h

/-! ## Flat-Memory ABI Constants & Byte-Addressable Little-Endian Memory -/

def RAM_BASE     : Word := 0x40000000#64
def RAM_END      : Word := 0x40010000#64
def CODE_BASE    : Word := 0x80000000#64
def HALT_ADDR    : Word := 0x80001000#64
def IN_BASE      : Word := 0x40000000#64
def OUT_BASE     : Word := 0x40004000#64
def EFFECT_BASE  : Word := 0x40006000#64
def SCRATCH_BASE : Word := 0x40008000#64
def INIT_SP      : Word := 0x4000fff0#64

/-- Check RV64I `IALIGN=32` instruction address alignment (`pc % 4 == 0`). -/
def isAlignedPC (pc : Word) : Bool :=
  pc.toNat % 4 == 0

theorem isAlignedPC_eq_true (pc : Word) :
    isAlignedPC pc = true ↔ pc.toNat % 4 = 0 := by
  simp [isAlignedPC, beq_iff_eq]

/-- Check that `[addr, addr + size)` lies inside `[RAM_BASE, RAM_END)` and is naturally aligned. -/
def isValidAlignedAddr (addr : Word) (size : Nat) : Bool :=
  decide (RAM_BASE.toNat ≤ addr.toNat) &&
  decide (addr.toNat + size ≤ RAM_END.toNat) &&
  (addr.toNat % size == 0)

theorem isValidAlignedAddr_eq_true (addr : Word) (size : Nat) :
    isValidAlignedAddr addr size = true ↔
      RAM_BASE.toNat ≤ addr.toNat ∧
      addr.toNat + size ≤ RAM_END.toNat ∧
      addr.toNat % size = 0 := by
  simp [isValidAlignedAddr, Bool.and_eq_true, beq_iff_eq, and_assoc]

def readByte (m : Word → BitVec 8) (addr : Word) : BitVec 8 :=
  m addr

def readHalf (m : Word → BitVec 8) (addr : Word) : BitVec 16 :=
  BitVec.ofNat 16
    ((m addr).toNat +
     (m (addr + 1#64)).toNat * 256)

def readWord (m : Word → BitVec 8) (addr : Word) : BitVec 32 :=
  BitVec.ofNat 32
    ((m addr).toNat +
     (m (addr + 1#64)).toNat * 256 +
     (m (addr + 2#64)).toNat * 65536 +
     (m (addr + 3#64)).toNat * 16777216)

def readDword (m : Word → BitVec 8) (addr : Word) : Word :=
  BitVec.ofNat 64
    ((m addr).toNat +
     (m (addr + 1#64)).toNat * 2 ^ 8 +
     (m (addr + 2#64)).toNat * 2 ^ 16 +
     (m (addr + 3#64)).toNat * 2 ^ 24 +
     (m (addr + 4#64)).toNat * 2 ^ 32 +
     (m (addr + 5#64)).toNat * 2 ^ 40 +
     (m (addr + 6#64)).toNat * 2 ^ 48 +
     (m (addr + 7#64)).toNat * 2 ^ 56)

def writeByte (m : Word → BitVec 8) (addr : Word) (v : BitVec 8) : Word → BitVec 8 :=
  fun a => if a = addr then v else m a

def writeHalf (m : Word → BitVec 8) (addr : Word) (v : BitVec 16) : Word → BitVec 8 :=
  let m0 := writeByte m  addr          (v.extractLsb' 0 8)
  let m1 := writeByte m0 (addr + 1#64) (v.extractLsb' 8 8)
  m1

def writeWord (m : Word → BitVec 8) (addr : Word) (v : BitVec 32) : Word → BitVec 8 :=
  let m0 := writeByte m  addr          (v.extractLsb' 0 8)
  let m1 := writeByte m0 (addr + 1#64) (v.extractLsb' 8 8)
  let m2 := writeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  let m3 := writeByte m2 (addr + 3#64) (v.extractLsb' 24 8)
  m3

def writeDword (m : Word → BitVec 8) (addr : Word) (v : Word) : Word → BitVec 8 :=
  let m0 := writeByte m  addr          (v.extractLsb' 0 8)
  let m1 := writeByte m0 (addr + 1#64) (v.extractLsb' 8 8)
  let m2 := writeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  let m3 := writeByte m2 (addr + 3#64) (v.extractLsb' 24 8)
  let m4 := writeByte m3 (addr + 4#64) (v.extractLsb' 32 8)
  let m5 := writeByte m4 (addr + 5#64) (v.extractLsb' 40 8)
  let m6 := writeByte m5 (addr + 6#64) (v.extractLsb' 48 8)
  let m7 := writeByte m6 (addr + 7#64) (v.extractLsb' 56 8)
  m7

@[simp]
theorem writeByte_same (m : Word → BitVec 8) (a : Word) (v : BitVec 8) :
    writeByte m a v a = v := by
  simp [writeByte]

theorem writeByte_ne (m : Word → BitVec 8) (a b : Word) (v : BitVec 8) (h : b ≠ a) :
    writeByte m a v b = m b := by
  simp [writeByte, h]

private theorem add_offset_ne (a : Word) {i j : Nat}
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hne : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have ha := a.isLt
  omega

private theorem add_zero_ne_offset (a : Word) {j : Nat} (hj0 : 0 < j) (hj : j < 2 ^ 64) :
    a ≠ a + BitVec.ofNat 64 j := by
  intro h
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  have ha := a.isLt
  omega

private theorem nat_reassemble_u64 (n : Nat) (h : n < 2 ^ 64) :
    (n / 1 % 2 ^ 8 +
     n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 +
     n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
     n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 +
     n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
     n / 2 ^ 40 % 2 ^ 8 * 2 ^ 40 +
     n / 2 ^ 48 % 2 ^ 8 * 2 ^ 48 +
     n / 2 ^ 56 % 2 ^ 8 * 2 ^ 56) % 2 ^ 64 = n := by
  have s7 := nat_div_mod_lt n (2 ^ 56) (2 ^ 8) (by omega)
  have s6 := nat_split_step n (2 ^ 48) (2 ^ 8)
  have s5 := nat_split_step n (2 ^ 40) (2 ^ 8)
  have s4 := nat_split_step n (2 ^ 32) (2 ^ 8)
  have s3 := nat_split_step n (2 ^ 24) (2 ^ 8)
  have s2 := nat_split_step n (2 ^ 16) (2 ^ 8)
  have s1 := nat_split_step n (2 ^ 8) (2 ^ 8)
  have s0 : n / 1 % 2 ^ 8 + n / 2 ^ 8 * 2 ^ 8 = n := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n (2 ^ 8)
  have hsum :
      n / 1 % 2 ^ 8 +
      n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 +
      n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
      n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 +
      n / 2 ^ 32 % 2 ^ 8 * 2 ^ 32 +
      n / 2 ^ 40 % 2 ^ 8 * 2 ^ 40 +
      n / 2 ^ 48 % 2 ^ 8 * 2 ^ 48 +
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
          (n / 2 ^ 40 % 2 ^ 8 + n / (2 ^ 40 * 2 ^ 8) * 2 ^ 8) * 2 ^ 40 := by
          rw [s6]; omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          n / 2 ^ 24 % 2 ^ 8 * 2 ^ 24 +
          (n / 2 ^ 32 % 2 ^ 8 + n / (2 ^ 32 * 2 ^ 8) * 2 ^ 8) * 2 ^ 32 := by
          rw [s5]; omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 + n / 2 ^ 16 % 2 ^ 8 * 2 ^ 16 +
          (n / 2 ^ 24 % 2 ^ 8 + n / (2 ^ 24 * 2 ^ 8) * 2 ^ 8) * 2 ^ 24 := by
          rw [s4]; omega
      _ = n / 1 % 2 ^ 8 + n / 2 ^ 8 % 2 ^ 8 * 2 ^ 8 +
          (n / 2 ^ 16 % 2 ^ 8 + n / (2 ^ 16 * 2 ^ 8) * 2 ^ 8) * 2 ^ 16 := by
          rw [s3]; omega
      _ = n / 1 % 2 ^ 8 +
          (n / 2 ^ 8 % 2 ^ 8 + n / (2 ^ 8 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 := by
          rw [s2]; omega
      _ = n := by
          rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt h]

/-- Reading back a 64-bit little-endian doubleword immediately after writing it
    at the same address returns the exact written value. -/
@[simp]
theorem readDword_writeDword_same (m : Word → BitVec 8) (a v : Word) :
    readDword (writeDword m a v) a = v := by
  have h01 : a ≠ a + 1#64 := add_zero_ne_offset a (by omega) (by omega)
  have h02 : a ≠ a + 2#64 := add_zero_ne_offset a (by omega) (by omega)
  have h03 : a ≠ a + 3#64 := add_zero_ne_offset a (by omega) (by omega)
  have h04 : a ≠ a + 4#64 := add_zero_ne_offset a (by omega) (by omega)
  have h05 : a ≠ a + 5#64 := add_zero_ne_offset a (by omega) (by omega)
  have h06 : a ≠ a + 6#64 := add_zero_ne_offset a (by omega) (by omega)
  have h07 : a ≠ a + 7#64 := add_zero_ne_offset a (by omega) (by omega)
  have h12 : a + 1#64 ≠ a + 2#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h13 : a + 1#64 ≠ a + 3#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h14 : a + 1#64 ≠ a + 4#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h15 : a + 1#64 ≠ a + 5#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h16 : a + 1#64 ≠ a + 6#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h17 : a + 1#64 ≠ a + 7#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h23 : a + 2#64 ≠ a + 3#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h24 : a + 2#64 ≠ a + 4#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h25 : a + 2#64 ≠ a + 5#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h26 : a + 2#64 ≠ a + 6#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h27 : a + 2#64 ≠ a + 7#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h34 : a + 3#64 ≠ a + 4#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h35 : a + 3#64 ≠ a + 5#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h36 : a + 3#64 ≠ a + 6#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h37 : a + 3#64 ≠ a + 7#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h45 : a + 4#64 ≠ a + 5#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h46 : a + 4#64 ≠ a + 6#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h47 : a + 4#64 ≠ a + 7#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h56 : a + 5#64 ≠ a + 6#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h57 : a + 5#64 ≠ a + 7#64 := add_offset_ne a (by omega) (by omega) (by omega)
  have h67 : a + 6#64 ≠ a + 7#64 := add_offset_ne a (by omega) (by omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [readDword, writeDword, writeByte, h01, h02, h03, h04, h05, h06, h07,
    h12, h13, h14, h15, h16, h17, h23, h24, h25, h26, h27, h34, h35, h36, h37,
    h45, h46, h47, h56, h57, h67, ↓reduceIte, BitVec.extractLsb'_toNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_u64 v.toNat v.isLt

private theorem writeDword_byte_disjoint (m : Word → BitVec 8) (a c v : Word)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hdisj : c.toNat < a.toNat ∨ a.toNat + 8 ≤ c.toNat) :
    writeDword m a v c = m c := by
  have hne : ∀ k : Nat, k < 8 → c ≠ a + BitVec.ofNat 64 k := by
    intro k hk heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    omega
  have h0 : c ≠ a := by
    intro heq
    have hnat := congrArg BitVec.toNat heq
    omega
  have h1 : c ≠ a + 1#64 := hne 1 (by omega)
  have h2 : c ≠ a + 2#64 := hne 2 (by omega)
  have h3 : c ≠ a + 3#64 := hne 3 (by omega)
  have h4 : c ≠ a + 4#64 := hne 4 (by omega)
  have h5 : c ≠ a + 5#64 := hne 5 (by omega)
  have h6 : c ≠ a + 6#64 := hne 6 (by omega)
  have h7 : c ≠ a + 7#64 := hne 7 (by omega)
  simp only [writeDword, writeByte, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

/-- Writing a doubleword at `[a, a+8)` leaves any disjoint doubleword `[b, b+8)` unchanged. -/
theorem readDword_writeDword_disjoint (m : Word → BitVec 8) (a b v : Word)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hdisj : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readDword (writeDword m a v) b = readDword m b := by
  have hbyte : ∀ j : Nat, j < 8 → writeDword m a v (b + BitVec.ofNat 64 j) = m (b + BitVec.ofNat 64 j) := by
    intro j hj
    apply writeDword_byte_disjoint m a (b + BitVec.ofNat 64 j) v ha
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h0 : writeDword m a v b = m b :=
    writeDword_byte_disjoint m a b v ha (by omega)
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  simp only [readDword, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Initialize little-endian byte memory with a contiguous list of 64-bit words starting at `base`. -/
def initMemWords (base : Word) (xs : List Word) : Word → BitVec 8 :=
  fun addr =>
    let off := (addr - base).toNat
    match xs[off / 8]? with
    | some w => w.extractLsb' (8 * (off % 8)) 8
    | none => 0#8

private theorem sub_add_cancel_left (base offset : Word) :
    (base + offset) - base = offset := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hb := base.isLt
  have ho := offset.isLt
  omega

/-- Reading back word `k` from `initMemWords base xs` at `base + 8*k` yields `xs[k]`. -/
theorem readDword_initMemWords (base : Word) (xs : List Word) (k : Nat)
    (hk : k < xs.length) (hbound : 8 * xs.length ≤ 2 ^ 64) :
    readDword (initMemWords base xs) (base + BitVec.ofNat 64 (8 * k)) = xs[k] := by
  have hbyte : ∀ j : Nat, j < 8 →
      initMemWords base xs (base + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) =
        xs[k].extractLsb' (8 * j) 8 := by
    intro j hj
    have hsub : (base + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j - base).toNat = 8 * k + j := by
      have heq : base + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j - base =
          BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc, sub_add_cancel_left]
      rw [heq]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [initMemWords, hsub]
    have hdiv : (8 * k + j) / 8 = k := by omega
    have hmod : (8 * k + j) % 8 = j := by omega
    rw [hdiv, hmod, List.getElem?_eq_getElem hk]
  have h0 : initMemWords base xs (base + BitVec.ofNat 64 (8 * k)) = xs[k].extractLsb' 0 8 := by
    have hsub : (base + BitVec.ofNat 64 (8 * k) - base).toNat = 8 * k := by
      rw [sub_add_cancel_left]
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [initMemWords, hsub]
    have hdiv : (8 * k) / 8 = k := by omega
    have hmod : (8 * k) % 8 = 0 := by omega
    rw [hdiv, hmod, List.getElem?_eq_getElem hk]
  have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega)
  have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega)
  have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega)
  have h7 := hbyte 7 (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [readDword, h0, h1, h2, h3, h4, h5, h6, h7,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact nat_reassemble_u64 xs[k].toNat xs[k].isLt

/-! ## Code Memory Loader -/

/-- Load raw 32-bit machine words into read-only instruction memory starting at `base`. -/
def loadWords (base : Word) (words : List InstWord) : Word → Option InstWord :=
  fun addr =>
    let off := (addr - base).toNat
    if off % 4 == 0 then
      words[off / 4]?
    else
      none

/-- Fetching word `k` at `base + 4*k` from `loadWords base words` returns `words[k]?`. -/
theorem loadWords_at (base : Word) (words : List InstWord) (k : Nat)
    (hbound : 4 * k < 2 ^ 64) :
    loadWords base words (base + BitVec.ofNat 64 (4 * k)) = words[k]? := by
  have hsub : (base + BitVec.ofNat 64 (4 * k) - base).toNat = 4 * k := by
    rw [sub_add_cancel_left]
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [loadWords, hsub]
  have hmod : (4 * k) % 4 = 0 := by omega
  have hdiv : (4 * k) / 4 = k := by omega
  simp [hmod, hdiv]

theorem loadWords_map_encode (base : Word) (prog : List Instr) (k : Nat)
    (hk : k < prog.length) (hbound : 4 * k < 2 ^ 64) :
    loadWords base (prog.map encode) (base + BitVec.ofNat 64 (4 * k)) =
      some (encode prog[k]) := by
  rw [loadWords_at base (prog.map encode) k hbound]
  rw [List.getElem?_eq_getElem (by simp [hk])]
  simp

theorem loadWords_map_encode_decode (base : Word) (prog : List Instr) (k : Nat)
    (hk : k < prog.length) (hbound : 4 * k < 2 ^ 64)
    (hv : prog[k].validEncoding) :
    (loadWords base (prog.map encode) (base + BitVec.ofNat 64 (4 * k))).bind decode =
      some prog[k] := by
  rw [loadWords_map_encode base prog k hk hbound]
  simp [decode_encode prog[k] hv]

/-! ## Architectural Machine State -/

/-- Complete RV64IM machine state over raw 32-bit machine words. -/
structure MachineState where
  regs : Reg → Word
  mem  : Word → BitVec 8
  code : Word → Option InstWord
  pc   : Word
  cost : CostVec

/-- Read an architectural register (`x0` always reads as 0). -/
def MachineState.getReg (s : MachineState) (r : Reg) : Word :=
  if r = .x0 then 0#64 else s.regs r

/-- Write an architectural register (writes to `x0` are ignored). -/
def MachineState.setReg (s : MachineState) (r : Reg) (v : Word) : MachineState :=
  if r = .x0 then s
  else { s with regs := fun r' => if r' = r then v else s.regs r' }

/-- Update program counter. -/
def MachineState.setPC (s : MachineState) (pc' : Word) : MachineState :=
  { s with pc := pc' }

/-- Update byte memory. -/
def MachineState.setMem (s : MachineState) (m' : Word → BitVec 8) : MachineState :=
  { s with mem := m' }

/-- Accumulate instruction resource cost. -/
def MachineState.addCost (s : MachineState) (c : CostVec) : MachineState :=
  { s with cost := s.cost + c }

@[simp] theorem MachineState.getReg_x0 (s : MachineState) : s.getReg .x0 = 0#64 := rfl

@[simp] theorem MachineState.setReg_x0 (s : MachineState) (v : Word) : s.setReg .x0 v = s := rfl

@[simp]
theorem MachineState.getReg_setReg_same (s : MachineState) (r : Reg) (v : Word) (hr : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  simp [MachineState.setReg, MachineState.getReg, hr]

@[simp]
theorem MachineState.getReg_setReg_ne (s : MachineState) (r r' : Reg) (v : Word) (hne : r' ≠ r) :
    (s.setReg r v).getReg r' = s.getReg r' := by
  unfold MachineState.setReg MachineState.getReg
  by_cases hr : r = .x0
  · simp [hr]
  · simp [hr, hne]

@[simp]
theorem MachineState.pc_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).pc = s.pc := by
  unfold MachineState.setReg; split <;> rfl

@[simp]
theorem MachineState.mem_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by
  unfold MachineState.setReg; split <;> rfl

@[simp]
theorem MachineState.code_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).code = s.code := by
  unfold MachineState.setReg; split <;> rfl

@[simp]
theorem MachineState.cost_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).cost = s.cost := by
  unfold MachineState.setReg; split <;> rfl

@[simp] theorem MachineState.pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
@[simp] theorem MachineState.regs_setPC (s : MachineState) (p : Word) : (s.setPC p).regs = s.regs := rfl
@[simp] theorem MachineState.getReg_setPC (s : MachineState) (p : Word) (r : Reg) :
    (s.setPC p).getReg r = s.getReg r := rfl
@[simp] theorem MachineState.mem_setPC (s : MachineState) (p : Word) : (s.setPC p).mem = s.mem := rfl
@[simp] theorem MachineState.code_setPC (s : MachineState) (p : Word) : (s.setPC p).code = s.code := rfl
@[simp] theorem MachineState.cost_setPC (s : MachineState) (p : Word) : (s.setPC p).cost = s.cost := rfl

@[simp] theorem MachineState.pc_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).pc = s.pc := rfl
@[simp] theorem MachineState.regs_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).regs = s.regs := rfl
@[simp] theorem MachineState.getReg_setMem (s : MachineState) (m : Word → BitVec 8) (r : Reg) :
    (s.setMem m).getReg r = s.getReg r := rfl
@[simp] theorem MachineState.mem_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).mem = m := rfl
@[simp] theorem MachineState.code_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).code = s.code := rfl
@[simp] theorem MachineState.cost_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).cost = s.cost := rfl

@[simp] theorem MachineState.pc_addCost (s : MachineState) (c : CostVec) : (s.addCost c).pc = s.pc := rfl
@[simp] theorem MachineState.regs_addCost (s : MachineState) (c : CostVec) : (s.addCost c).regs = s.regs := rfl
@[simp] theorem MachineState.getReg_addCost (s : MachineState) (c : CostVec) (r : Reg) :
    (s.addCost c).getReg r = s.getReg r := rfl
@[simp] theorem MachineState.mem_addCost (s : MachineState) (c : CostVec) : (s.addCost c).mem = s.mem := rfl
@[simp] theorem MachineState.code_addCost (s : MachineState) (c : CostVec) : (s.addCost c).code = s.code := rfl
@[simp] theorem MachineState.cost_addCost (s : MachineState) (c : CostVec) : (s.addCost c).cost = s.cost + c := rfl

/-! ## RV64IM Execution Semantics -/

/-- Sign-extend a 32-bit word to 64 bits. -/
def sext32 (w : BitVec 32) : Word := BitVec.signExtend 64 w

/-- Build U-type 64-bit sign-extended upper immediate (`imm20 << 12`, sign-extended from bit 31). -/
def immU64 (imm : BitVec 20) : Word :=
  BitVec.signExtend 64 (BitVec.ofNat 32 (imm.toNat * 4096))

/-- RISC-V signed 64-bit division with exact spec edge cases (div-by-0 → -1, INT64_MIN / -1 → INT64_MIN). -/
def rvDiv64 (a b : Word) : Word :=
  if b == 0#64 then
    0xffffffffffffffff#64
  else if a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64 then
    0x8000000000000000#64
  else
    BitVec.ofInt 64 (Int.tdiv a.toInt b.toInt)

/-- RISC-V unsigned 64-bit division (div-by-0 → 2^64 - 1). -/
def rvDivu64 (a b : Word) : Word :=
  if b == 0#64 then
    0xffffffffffffffff#64
  else
    BitVec.ofNat 64 (a.toNat / b.toNat)

/-- RISC-V signed 64-bit remainder (div-by-0 → dividend, INT64_MIN / -1 → 0). -/
def rvRem64 (a b : Word) : Word :=
  if b == 0#64 then
    a
  else if a == 0x8000000000000000#64 && b == 0xffffffffffffffff#64 then
    0#64
  else
    BitVec.ofInt 64 (Int.tmod a.toInt b.toInt)

/-- RISC-V unsigned 64-bit remainder (div-by-0 → dividend). -/
def rvRemu64 (a b : Word) : Word :=
  if b == 0#64 then
    a
  else
    BitVec.ofNat 64 (a.toNat % b.toNat)

/-- RISC-V signed 32-bit division sign-extended to 64 bits (div-by-0 → -1, INT32_MIN / -1 → sext32(INT32_MIN)). -/
def rvDiv32 (a b : Word) : Word :=
  let w1 := BitVec.setWidth 32 a
  let w2 := BitVec.setWidth 32 b
  if w2 == 0#32 then
    0xffffffffffffffff#64
  else if w1 == 0x80000000#32 && w2 == 0xffffffff#32 then
    sext32 0x80000000#32
  else
    sext32 (BitVec.ofInt 32 (Int.tdiv w1.toInt w2.toInt))

/-- RISC-V unsigned 32-bit division sign-extended to 64 bits (div-by-0 → -1). -/
def rvDivu32 (a b : Word) : Word :=
  let w1 := BitVec.setWidth 32 a
  let w2 := BitVec.setWidth 32 b
  if w2 == 0#32 then
    0xffffffffffffffff#64
  else
    sext32 (BitVec.ofNat 32 (w1.toNat / w2.toNat))

/-- RISC-V signed 32-bit remainder sign-extended to 64 bits (div-by-0 → sext32(w1), INT32_MIN / -1 → 0). -/
def rvRem32 (a b : Word) : Word :=
  let w1 := BitVec.setWidth 32 a
  let w2 := BitVec.setWidth 32 b
  if w2 == 0#32 then
    sext32 w1
  else if w1 == 0x80000000#32 && w2 == 0xffffffff#32 then
    0#64
  else
    sext32 (BitVec.ofInt 32 (Int.tmod w1.toInt w2.toInt))

/-- RISC-V unsigned 32-bit remainder sign-extended to 64 bits (div-by-0 → sext32(w1)). -/
def rvRemu32 (a b : Word) : Word :=
  let w1 := BitVec.setWidth 32 a
  let w2 := BitVec.setWidth 32 b
  if w2 == 0#32 then
    sext32 w1
  else
    sext32 (BitVec.ofNat 32 (w1.toNat % w2.toNat))

/-- Execute a single decoded RV64IM instruction (without modifying `cost`). -/
def execInstr (s : MachineState) (i : Instr) : Option MachineState :=
  let pc4 := s.pc + 4#64
  match i with
  -- RV64I R-type ALU
  | .ADD rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC pc4)
  | .SUB rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC pc4)
  | .SLL rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64))).setPC pc4)
  | .SLT rd rs1 rs2 =>
    let res := if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64
    some ((s.setReg rd res).setPC pc4)
  | .SLTU rd rs1 rs2 =>
    let res := if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64
    some ((s.setReg rd res).setPC pc4)
  | .XOR rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)).setPC pc4)
  | .SRL rd rs1 rs2 =>
    some ((s.setReg rd (BitVec.ushiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))).setPC pc4)
  | .SRA rd rs1 rs2 =>
    some ((s.setReg rd (BitVec.sshiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))).setPC pc4)
  | .OR rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC pc4)
  | .AND rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 &&& s.getReg rs2)).setPC pc4)
  -- RV64I I-type ALU
  | .ADDI rd rs1 imm =>
    some ((s.setReg rd (s.getReg rs1 + BitVec.signExtend 64 imm)).setPC pc4)
  | .SLTI rd rs1 imm =>
    let res := if BitVec.slt (s.getReg rs1) (BitVec.signExtend 64 imm) then 1#64 else 0#64
    some ((s.setReg rd res).setPC pc4)
  | .SLTIU rd rs1 imm =>
    let res := if BitVec.ult (s.getReg rs1) (BitVec.signExtend 64 imm) then 1#64 else 0#64
    some ((s.setReg rd res).setPC pc4)
  | .XORI rd rs1 imm =>
    some ((s.setReg rd (s.getReg rs1 ^^^ BitVec.signExtend 64 imm)).setPC pc4)
  | .ORI rd rs1 imm =>
    some ((s.setReg rd (s.getReg rs1 ||| BitVec.signExtend 64 imm)).setPC pc4)
  | .ANDI rd rs1 imm =>
    some ((s.setReg rd (s.getReg rs1 &&& BitVec.signExtend 64 imm)).setPC pc4)
  | .SLLI rd rs1 shamt =>
    some ((s.setReg rd (s.getReg rs1 <<< shamt.toNat)).setPC pc4)
  | .SRLI rd rs1 shamt =>
    some ((s.setReg rd (BitVec.ushiftRight (s.getReg rs1) shamt.toNat)).setPC pc4)
  | .SRAI rd rs1 shamt =>
    some ((s.setReg rd (BitVec.sshiftRight (s.getReg rs1) shamt.toNat)).setPC pc4)
  -- RV64I W-type
  | .ADDW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) + BitVec.setWidth 32 (s.getReg rs2))
    some ((s.setReg rd res).setPC pc4)
  | .SUBW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) - BitVec.setWidth 32 (s.getReg rs2))
    some ((s.setReg rd res).setPC pc4)
  | .SLLW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) <<< ((s.getReg rs2).toNat % 32))
    some ((s.setReg rd res).setPC pc4)
  | .SRLW rd rs1 rs2 =>
    let res := sext32 (BitVec.ushiftRight (BitVec.setWidth 32 (s.getReg rs1)) ((s.getReg rs2).toNat % 32))
    some ((s.setReg rd res).setPC pc4)
  | .SRAW rd rs1 rs2 =>
    let res := sext32 (BitVec.sshiftRight (BitVec.setWidth 32 (s.getReg rs1)) ((s.getReg rs2).toNat % 32))
    some ((s.setReg rd res).setPC pc4)
  | .ADDIW rd rs1 imm =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) + BitVec.signExtend 32 imm)
    some ((s.setReg rd res).setPC pc4)
  | .SLLIW rd rs1 shamt =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) <<< shamt.toNat)
    some ((s.setReg rd res).setPC pc4)
  | .SRLIW rd rs1 shamt =>
    let res := sext32 (BitVec.ushiftRight (BitVec.setWidth 32 (s.getReg rs1)) shamt.toNat)
    some ((s.setReg rd res).setPC pc4)
  | .SRAIW rd rs1 shamt =>
    let res := sext32 (BitVec.sshiftRight (BitVec.setWidth 32 (s.getReg rs1)) shamt.toNat)
    some ((s.setReg rd res).setPC pc4)
  -- RV64I Upper
  | .LUI rd imm =>
    some ((s.setReg rd (immU64 imm)).setPC pc4)
  | .AUIPC rd imm =>
    some ((s.setReg rd (s.pc + immU64 imm)).setPC pc4)
  -- RV64I Loads
  | .LB rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 1 then
      some ((s.setReg rd (BitVec.signExtend 64 (readByte s.mem addr))).setPC pc4)
    else none
  | .LH rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 2 then
      some ((s.setReg rd (BitVec.signExtend 64 (readHalf s.mem addr))).setPC pc4)
    else none
  | .LW rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 4 then
      some ((s.setReg rd (BitVec.signExtend 64 (readWord s.mem addr))).setPC pc4)
    else none
  | .LD rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 8 then
      some ((s.setReg rd (readDword s.mem addr)).setPC pc4)
    else none
  | .LBU rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 1 then
      some ((s.setReg rd (BitVec.zeroExtend 64 (readByte s.mem addr))).setPC pc4)
    else none
  | .LHU rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 2 then
      some ((s.setReg rd (BitVec.zeroExtend 64 (readHalf s.mem addr))).setPC pc4)
    else none
  | .LWU rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 4 then
      some ((s.setReg rd (BitVec.zeroExtend 64 (readWord s.mem addr))).setPC pc4)
    else none
  -- RV64I Stores
  | .SB rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 1 then
      some ((s.setMem (writeByte s.mem addr (BitVec.setWidth 8 (s.getReg rs2)))).setPC pc4)
    else none
  | .SH rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 2 then
      some ((s.setMem (writeHalf s.mem addr (BitVec.setWidth 16 (s.getReg rs2)))).setPC pc4)
    else none
  | .SW rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 4 then
      some ((s.setMem (writeWord s.mem addr (BitVec.setWidth 32 (s.getReg rs2)))).setPC pc4)
    else none
  | .SD rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddr addr 8 then
      some ((s.setMem (writeDword s.mem addr (s.getReg rs2))).setPC pc4)
    else none
  -- RV64I Branches (IALIGN=32: fault only when taken and target is misaligned)
  | .BEQ rs1 rs2 imm =>
    if s.getReg rs1 == s.getReg rs2 then
      let target := s.pc + BitVec.signExtend 64 imm
      if isAlignedPC target then some (s.setPC target) else none
    else
      some (s.setPC pc4)
  | .BNE rs1 rs2 imm =>
    if s.getReg rs1 != s.getReg rs2 then
      let target := s.pc + BitVec.signExtend 64 imm
      if isAlignedPC target then some (s.setPC target) else none
    else
      some (s.setPC pc4)
  | .BLT rs1 rs2 imm =>
    if BitVec.slt (s.getReg rs1) (s.getReg rs2) then
      let target := s.pc + BitVec.signExtend 64 imm
      if isAlignedPC target then some (s.setPC target) else none
    else
      some (s.setPC pc4)
  | .BGE rs1 rs2 imm =>
    if !BitVec.slt (s.getReg rs1) (s.getReg rs2) then
      let target := s.pc + BitVec.signExtend 64 imm
      if isAlignedPC target then some (s.setPC target) else none
    else
      some (s.setPC pc4)
  | .BLTU rs1 rs2 imm =>
    if BitVec.ult (s.getReg rs1) (s.getReg rs2) then
      let target := s.pc + BitVec.signExtend 64 imm
      if isAlignedPC target then some (s.setPC target) else none
    else
      some (s.setPC pc4)
  | .BGEU rs1 rs2 imm =>
    if !BitVec.ult (s.getReg rs1) (s.getReg rs2) then
      let target := s.pc + BitVec.signExtend 64 imm
      if isAlignedPC target then some (s.setPC target) else none
    else
      some (s.setPC pc4)
  -- RV64I Jumps (IALIGN=32: target must be 4-byte aligned before rd/pc update)
  | .JAL rd imm =>
    let target := s.pc + BitVec.signExtend 64 imm
    if isAlignedPC target then some ((s.setReg rd pc4).setPC target) else none
  | .JALR rd rs1 imm =>
    let target := (s.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64
    if isAlignedPC target then some ((s.setReg rd pc4).setPC target) else none
  -- RV64M Multiply / Divide
  | .MUL rd rs1 rs2 =>
    some ((s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC pc4)
  | .MULH rd rs1 rs2 =>
    let p : BitVec 128 := BitVec.signExtend 128 (s.getReg rs1) * BitVec.signExtend 128 (s.getReg rs2)
    some ((s.setReg rd (p.extractLsb' 64 64)).setPC pc4)
  | .MULHSU rd rs1 rs2 =>
    let p : BitVec 128 := BitVec.signExtend 128 (s.getReg rs1) * BitVec.zeroExtend 128 (s.getReg rs2)
    some ((s.setReg rd (p.extractLsb' 64 64)).setPC pc4)
  | .MULHU rd rs1 rs2 =>
    let p : BitVec 128 := BitVec.zeroExtend 128 (s.getReg rs1) * BitVec.zeroExtend 128 (s.getReg rs2)
    some ((s.setReg rd (p.extractLsb' 64 64)).setPC pc4)
  | .DIV rd rs1 rs2 =>
    some ((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .DIVU rd rs1 rs2 =>
    some ((s.setReg rd (rvDivu64 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .REM rd rs1 rs2 =>
    some ((s.setReg rd (rvRem64 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .REMU rd rs1 rs2 =>
    some ((s.setReg rd (rvRemu64 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .MULW rd rs1 rs2 =>
    let res := sext32 (BitVec.setWidth 32 (s.getReg rs1) * BitVec.setWidth 32 (s.getReg rs2))
    some ((s.setReg rd res).setPC pc4)
  | .DIVW rd rs1 rs2 =>
    some ((s.setReg rd (rvDiv32 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .DIVUW rd rs1 rs2 =>
    some ((s.setReg rd (rvDivu32 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .REMW rd rs1 rs2 =>
    some ((s.setReg rd (rvRem32 (s.getReg rs1) (s.getReg rs2))).setPC pc4)
  | .REMUW rd rs1 rs2 =>
    some ((s.setReg rd (rvRemu32 (s.getReg rs1) (s.getReg rs2))).setPC pc4)

/-- Single architectural step: fetch raw 32-bit word at `s.pc`, decode, execute,
    and accumulate `instrCost` on `s.cost`. -/
def step (s : MachineState) : Option MachineState :=
  match s.code s.pc with
  | none => none
  | some word =>
    match decode word with
    | none => none
    | some instr =>
      match execInstr s instr with
      | none => none
      | some s' => some (s'.addCost (instrCost instr))

/-- Execute exactly `n` architectural steps. -/
def stepN : Nat → MachineState → Option MachineState
  | 0, s => some s
  | n + 1, s =>
    match step s with
    | none => none
    | some s' => stepN n s'

/-! ## Step & Multi-Step Algebra Lemmas -/

@[simp]
theorem stepN_zero (s : MachineState) : stepN 0 s = some s := rfl

theorem stepN_one (s : MachineState) : stepN 1 s = step s := by
  unfold stepN
  cases step s <;> rfl

theorem stepN_cons (n : Nat) (s s1 : MachineState) (h : step s = some s1) :
    stepN (n + 1) s = stepN n s1 := by
  simp [stepN, h]

theorem stepN_add (m n : Nat) (s : MachineState) :
    stepN (m + n) s = (stepN m s).bind (stepN n) := by
  induction m generalizing s with
  | zero =>
    simp [stepN]
  | succ m ih =>
    rw [Nat.succ_add]
    unfold stepN
    cases h : step s with
    | none => rfl
    | some s1 => exact ih s1

theorem stepN_trans {m n : Nat} {s s1 s2 : MachineState}
    (h1 : stepN m s = some s1) (h2 : stepN n s1 = some s2) :
    stepN (m + n) s = some s2 := by
  rw [stepN_add, h1]
  exact h2

theorem execInstr_cost {s s' : MachineState} {i : Instr} (h : execInstr s i = some s') :
    s'.cost = s.cost := by
  cases i <;> simp only [execInstr] at h
  all_goals
    first
    | (cases h; simp)
    | (split at h
       · first
         | (cases h; simp)
         | (split at h
            · cases h; simp
            · cases h)
       · first
         | (cases h; simp)
         | cases h)

theorem execInstr_code {s s' : MachineState} {i : Instr} (h : execInstr s i = some s') :
    s'.code = s.code := by
  cases i <;> simp only [execInstr] at h
  all_goals
    first
    | (cases h; simp)
    | (split at h
       · first
         | (cases h; simp)
         | (split at h
            · cases h; simp
            · cases h)
       · first
         | (cases h; simp)
         | cases h)

theorem step_cost {s s' : MachineState} (h : step s = some s') :
    ∃ i, s'.cost = s.cost + instrCost i := by
  unfold step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : decode w with
    | none => simp [hd] at h
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        exact ⟨i, by simp [execInstr_cost he]⟩

theorem step_code {s s' : MachineState} (h : step s = some s') : s'.code = s.code := by
  unfold step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : decode w with
    | none => simp [hd] at h
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [execInstr_code he]

theorem step_cost_total {s s' : MachineState} (h : step s = some s') :
    s'.cost.total = s.cost.total + 1 := by
  obtain ⟨i, hi⟩ := step_cost h
  rw [hi, CostVec.total_add, instrCost_total]

theorem step_cost_le {s s' : MachineState} (h : step s = some s') :
    s.cost.le s'.cost := by
  obtain ⟨i, hi⟩ := step_cost h
  rw [hi]
  exact CostVec.le_add_right s.cost (instrCost i)

/-- Executing `n` steps adds exactly `n` to the total instruction cost. -/
theorem stepN_cost_total {n : Nat} {s s' : MachineState} (h : stepN n s = some s') :
    s'.cost.total = s.cost.total + n := by
  induction n generalizing s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h
    subst h
    omega
  | succ n ih =>
    unfold stepN at h
    cases hs : step s with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      have h1 := step_cost_total hs
      have h2 := ih h
      omega

/-- Resource costs are monotone along any multi-step execution. -/
theorem stepN_cost_le {n : Nat} {s s' : MachineState} (h : stepN n s = some s') :
    s.cost.le s'.cost := by
  induction n generalizing s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h
    subst h
    exact CostVec.le_refl _
  | succ n ih =>
    unfold stepN at h
    cases hs : step s with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      exact CostVec.le_trans (step_cost_le hs) (ih h)

/-- Instruction memory is invariant across any multi-step execution. -/
theorem stepN_code {n : Nat} {s s' : MachineState} (h : stepN n s = some s') :
    s'.code = s.code := by
  induction n generalizing s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h
    subst h
    rfl
  | succ n ih =>
    unfold stepN at h
    cases hs : step s with
    | none => simp [hs] at h
    | some s1 =>
      simp only [hs] at h
      rw [ih h, step_code hs]

/-! ## Per-Instruction `step_*` Rewrite Lemmas -/

theorem step_decode (s : MachineState) (w : InstWord) (i : Instr)
    (hfetch : s.code s.pc = some w) (hdec : decode w = some i) :
    step s = (execInstr s i).map (fun s' => s'.addCost (instrCost i)) := by
  unfold step
  rw [hfetch]
  dsimp only
  rw [hdec]
  dsimp only
  cases execInstr s i <;> rfl

theorem step_encode (s : MachineState) (i : Instr)
    (hfetch : s.code s.pc = some (encode i)) (hv : i.validEncoding) :
    step s = (execInstr s i).map (fun s' => s'.addCost (instrCost i)) :=
  step_decode s (encode i) i hfetch (decode_encode i hv)

theorem step_ADD (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.ADD rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.ADD rd rs1 rs2) h trivial]; rfl

theorem step_SUB (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SUB rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SUB rd rs1 rs2) h trivial]; rfl

theorem step_SLL (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SLL rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 <<< ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SLL rd rs1 rs2) h trivial]; rfl

theorem step_SRL (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SRL rd rs1 rs2))) :
    step s = some (((s.setReg rd (BitVec.ushiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64))).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SRL rd rs1 rs2) h trivial]; rfl

theorem step_ADDI (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.ADDI rd rs1 imm))) :
    step s = some (((s.setReg rd (s.getReg rs1 + BitVec.signExtend 64 imm)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.ADDI rd rs1 imm) h trivial]; rfl

theorem step_SLTIU (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SLTIU rd rs1 imm))) :
    step s = some (((s.setReg rd (if BitVec.ult (s.getReg rs1) (BitVec.signExtend 64 imm) then 1#64 else 0#64)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SLTIU rd rs1 imm) h trivial]; rfl

theorem step_SLLI (s : MachineState) (rd rs1 : Reg) (shamt : BitVec 6)
    (h : s.code s.pc = some (encode (.SLLI rd rs1 shamt))) :
    step s = some (((s.setReg rd (s.getReg rs1 <<< shamt.toNat)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SLLI rd rs1 shamt) h trivial]; rfl

theorem step_SRLI (s : MachineState) (rd rs1 : Reg) (shamt : BitVec 6)
    (h : s.code s.pc = some (encode (.SRLI rd rs1 shamt))) :
    step s = some (((s.setReg rd (BitVec.ushiftRight (s.getReg rs1) shamt.toNat)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SRLI rd rs1 shamt) h trivial]; rfl

theorem step_SLT (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SLT rd rs1 rs2))) :
    step s = some (((s.setReg rd (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SLT rd rs1 rs2) h trivial]; rfl

theorem step_SLTU (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.SLTU rd rs1 rs2))) :
    step s = some (((s.setReg rd (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1#64 else 0#64)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.SLTU rd rs1 rs2) h trivial]; rfl

theorem step_XOR (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.XOR rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 ^^^ s.getReg rs2)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.XOR rd rs1 rs2) h trivial]; rfl

theorem step_OR (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.OR rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.OR rd rs1 rs2) h trivial]; rfl

theorem step_AND (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.AND rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 &&& s.getReg rs2)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.AND rd rs1 rs2) h trivial]; rfl

theorem step_ANDI (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.ANDI rd rs1 imm))) :
    step s = some (((s.setReg rd (s.getReg rs1 &&& BitVec.signExtend 64 imm)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.ANDI rd rs1 imm) h trivial]; rfl

theorem step_ORI (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.ORI rd rs1 imm))) :
    step s = some (((s.setReg rd (s.getReg rs1 ||| BitVec.signExtend 64 imm)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.ORI rd rs1 imm) h trivial]; rfl

theorem step_XORI (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.XORI rd rs1 imm))) :
    step s = some (((s.setReg rd (s.getReg rs1 ^^^ BitVec.signExtend 64 imm)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.XORI rd rs1 imm) h trivial]; rfl

theorem step_LUI (s : MachineState) (rd : Reg) (imm : BitVec 20)
    (h : s.code s.pc = some (encode (.LUI rd imm))) :
    step s = some (((s.setReg rd (immU64 imm)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.LUI rd imm) h trivial]; rfl

theorem step_AUIPC (s : MachineState) (rd : Reg) (imm : BitVec 20)
    (h : s.code s.pc = some (encode (.AUIPC rd imm))) :
    step s = some (((s.setReg rd (s.pc + immU64 imm)).setPC (s.pc + 4#64)).addCost { alu := 1 }) := by
  rw [step_encode s (.AUIPC rd imm) h trivial]; rfl

theorem step_LD (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    step s = some (((s.setReg rd (readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.LD rd rs1 imm) h trivial]
  simp [execInstr, instrCost, haddr]

theorem step_SD (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    step s = some (((s.setMem (writeDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.SD rs1 rs2 imm) h trivial]
  simp [execInstr, instrCost, haddr]

theorem step_BEQ (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.code s.pc = some (encode (.BEQ rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : (s.getReg rs1 == s.getReg rs2) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some ((s.setPC (if s.getReg rs1 == s.getReg rs2 then s.pc + BitVec.signExtend 64 imm else s.pc + 4#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.BEQ rs1 rs2 imm) h hv]
  simp only [execInstr, instrCost]
  split
  · next hcond => simp [halign hcond]
  · rfl

theorem step_BNE (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.code s.pc = some (encode (.BNE rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : (s.getReg rs1 != s.getReg rs2) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some ((s.setPC (if s.getReg rs1 != s.getReg rs2 then s.pc + BitVec.signExtend 64 imm else s.pc + 4#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.BNE rs1 rs2 imm) h hv]
  simp only [execInstr, instrCost]
  split
  · next hcond => simp [halign hcond]
  · rfl

theorem step_BLT (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.code s.pc = some (encode (.BLT rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some ((s.setPC (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else s.pc + 4#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.BLT rs1 rs2 imm) h hv]
  simp only [execInstr, instrCost]
  split
  · next hcond => simp [halign hcond]
  · rfl

theorem step_BGE (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.code s.pc = some (encode (.BGE rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : (!BitVec.slt (s.getReg rs1) (s.getReg rs2)) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some ((s.setPC (if !BitVec.slt (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else s.pc + 4#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.BGE rs1 rs2 imm) h hv]
  simp only [execInstr, instrCost]
  split
  · next hcond => simp [halign hcond]
  · rfl

theorem step_BLTU (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.code s.pc = some (encode (.BLTU rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some ((s.setPC (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else s.pc + 4#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.BLTU rs1 rs2 imm) h hv]
  simp only [execInstr, instrCost]
  split
  · next hcond => simp [halign hcond]
  · rfl

theorem step_BGEU (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (h : s.code s.pc = some (encode (.BGEU rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : (!BitVec.ult (s.getReg rs1) (s.getReg rs2)) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some ((s.setPC (if !BitVec.ult (s.getReg rs1) (s.getReg rs2) then s.pc + BitVec.signExtend 64 imm else s.pc + 4#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.BGEU rs1 rs2 imm) h hv]
  simp only [execInstr, instrCost]
  split
  · next hcond => simp [halign hcond]
  · rfl

theorem step_JAL (s : MachineState) (rd : Reg) (imm : BitVec 21)
    (h : s.code s.pc = some (encode (.JAL rd imm))) (hv : imm.toNat % 2 = 0)
    (halign : isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    step s = some (((s.setReg rd (s.pc + 4#64)).setPC (s.pc + BitVec.signExtend 64 imm)).addCost { branch := 1 }) := by
  rw [step_encode s (.JAL rd imm) h hv]
  simp [execInstr, instrCost, halign]

theorem step_JALR (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.JALR rd rs1 imm)))
    (halign : isAlignedPC ((s.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64) = true) :
    step s = some (((s.setReg rd (s.pc + 4#64)).setPC ((s.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64)).addCost { branch := 1 }) := by
  rw [step_encode s (.JALR rd rs1 imm) h trivial]
  simp [execInstr, instrCost, halign]

theorem step_MUL (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.MUL rd rs1 rs2))) :
    step s = some (((s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.MUL rd rs1 rs2) h trivial]; rfl

theorem step_DIVU (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.DIVU rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDivu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.DIVU rd rs1 rs2) h trivial]; rfl

theorem step_REMU (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.REMU rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvRemu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mulDiv := 1 }) := by
  rw [step_encode s (.REMU rd rs1 rs2) h trivial]; rfl

end Wrela.Isa.Rv64
