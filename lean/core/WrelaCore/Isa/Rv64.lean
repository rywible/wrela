/-
  WrelaCore.Isa.Rv64: Audited, zero-dependency 64-bit RISC-V (RV64IM) ISA semantics
  over raw 32-bit machine words with monotone four-axis CostVec tracking and a
  proved encode/decode round-trip theorem.
-/

namespace WrelaCore.Isa.Rv64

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

/-- Effective exclusive RAM upper bound, clamped below by `RAM_END` (`0x40010000`) so every
    v2 RAM address in `[RAM_BASE, RAM_END)` remains unconditionally valid for every
    `MachineState` while extended v3+ frames may raise `ramEnd` (e.g. to `0x40030000`). -/
def effectiveRamEnd (ramEnd : Word) : Nat :=
  max RAM_END.toNat ramEnd.toNat

@[simp]
theorem effectiveRamEnd_RAM_END : effectiveRamEnd RAM_END = RAM_END.toNat := by
  simp [effectiveRamEnd]

theorem ramEnd_le_effectiveRamEnd (ramEnd : Word) :
    RAM_END.toNat ≤ effectiveRamEnd ramEnd :=
  Nat.le_max_left _ _

theorem word_le_effectiveRamEnd (ramEnd : Word) :
    ramEnd.toNat ≤ effectiveRamEnd ramEnd :=
  Nat.le_max_right _ _

/-- Check that `[addr, addr + size)` lies inside `[RAM_BASE, effectiveRamEnd ramEnd)`
    and is naturally aligned (`addr % size == 0`). -/
def isValidAlignedAddrIn (ramEnd addr : Word) (size : Nat) : Bool :=
  decide (RAM_BASE.toNat ≤ addr.toNat) &&
  decide (addr.toNat + size ≤ effectiveRamEnd ramEnd) &&
  (addr.toNat % size == 0)

/-- Alias for `isValidAlignedAddrIn` covering all load/store byte sizes. -/
abbrev isValidAddrIn (ramEnd addr : Word) (size : Nat) : Bool :=
  isValidAlignedAddrIn ramEnd addr size

/-- Width-specialized address validators matching every RV64IM/V/A load & store width. -/
abbrev isValidByteAddrIn (ramEnd addr : Word) : Bool := isValidAlignedAddrIn ramEnd addr 1
abbrev isValidHalfAddrIn (ramEnd addr : Word) : Bool := isValidAlignedAddrIn ramEnd addr 2
abbrev isValidWordAddrIn (ramEnd addr : Word) : Bool := isValidAlignedAddrIn ramEnd addr 4
abbrev isValidDwordAddrIn (ramEnd addr : Word) : Bool := isValidAlignedAddrIn ramEnd addr 8

theorem isValidAlignedAddrIn_eq_true (ramEnd addr : Word) (size : Nat) :
    isValidAlignedAddrIn ramEnd addr size = true ↔
      RAM_BASE.toNat ≤ addr.toNat ∧
      addr.toNat + size ≤ effectiveRamEnd ramEnd ∧
      addr.toNat % size = 0 := by
  simp [isValidAlignedAddrIn, Bool.and_eq_true, beq_iff_eq, and_assoc]

@[simp]
theorem isValidAlignedAddrIn_RAM_END (addr : Word) (size : Nat) :
    isValidAlignedAddrIn RAM_END addr size = isValidAlignedAddr addr size := by
  simp [isValidAlignedAddrIn, isValidAlignedAddr, effectiveRamEnd]

theorem isValidAlignedAddrIn_mono {r1 r2 addr : Word} {size : Nat}
    (hle : effectiveRamEnd r1 ≤ effectiveRamEnd r2)
    (h : isValidAlignedAddrIn r1 addr size = true) :
    isValidAlignedAddrIn r2 addr size = true := by
  rw [isValidAlignedAddrIn_eq_true] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2.1 hle, h.2.2⟩

@[simp]
theorem isValidAlignedAddr_implies_in {ramEnd addr : Word} {size : Nat}
    (h : isValidAlignedAddr addr size = true) :
    isValidAlignedAddrIn ramEnd addr size = true := by
  rw [isValidAlignedAddr_eq_true] at h
  rw [isValidAlignedAddrIn_eq_true]
  exact ⟨h.1, Nat.le_trans h.2.1 (ramEnd_le_effectiveRamEnd ramEnd), h.2.2⟩

theorem isValidAlignedAddrIn_false_of_lt_ramBase {ramEnd addr : Word} {size : Nat}
    (hlt : addr.toNat < RAM_BASE.toNat) :
    isValidAlignedAddrIn ramEnd addr size = false := by
  unfold isValidAlignedAddrIn
  have hnot : ¬ (RAM_BASE.toNat ≤ addr.toNat) := by omega
  simp [hnot]

@[simp]
theorem isValidAlignedAddrIn_zero_false (ramEnd : Word) (size : Nat) :
    isValidAlignedAddrIn ramEnd 0#64 size = false :=
  isValidAlignedAddrIn_false_of_lt_ramBase (by decide)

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

/-- RISC-V Zkr `seed` CSR (`0x015`) operational state (`OPST`, bits `[31:30]`).
    Per RISC-V Cryptography Extensions Vol. I §4.2:
    - `bist` (`0b00`): Built-In Self-Test; bits `[15:0]` must be 0.
    - `wait` (`0b01`): Insufficient entropy; consumer must retry; bits `[15:0]` must be 0.
    - `es16` (`0b10`): 16 bits of conditioned entropy in bits `[15:0]`.
    - `dead` (`0b11`): Unrecoverable hardware error; consumer must abort; bits `[15:0]` must be 0. -/
inductive SeedOpst where
  | bist
  | wait
  | es16
  | dead
  deriving DecidableEq, BEq, Repr

/-- Encode `SeedOpst` into its 2-bit architectural `OPST` field (`bits [31:30]`). -/
def SeedOpst.toBitVec2 : SeedOpst → BitVec 2
  | .bist => 0#2
  | .wait => 1#2
  | .es16 => 2#2
  | .dead => 3#2

/-- Format a Zkr `seed` CSR (`0x015`) read result from operational state `opst` and raw
    entropy word `raw`. Per RISC-V Zkr §4.2, entropy bits `[15:0]` are populated ONLY when
    `opst = .es16`; for `bist`, `wait`, and `dead` bits `[15:0]` are zeroed.
    Upper bits `[63:32]` honor bit 32 of `raw`:
    - `raw.getLsbD 32 = false`: architectural RV64 Zkr spec zero-extension (`0x00000000`).
    - `raw.getLsbD 32 = true`: sign-extension of bit 31 (`0xffffffff` for `es16`/`dead`,
      `0x00000000` for `bist`/`wait`), matching Debian `qemu-riscv64` 8.2.2's exact 64-bit
      representation so universally quantified entropy proofs are sound on both QEMU 8.2.2
      and spec-compliant RV64 hardware! -/
def formatSeedWord (opst : SeedOpst) (raw : Word) : Word :=
  let lo32 : BitVec 32 :=
    match opst with
    | .bist => 0x00000000#32
    | .wait => 0x40000000#32
    | .es16 => 0x80000000#32 ||| BitVec.zeroExtend 32 (raw.extractLsb' 0 16)
    | .dead => 0xc0000000#32
  if raw.getLsbD 32 then BitVec.signExtend 64 lo32
  else BitVec.zeroExtend 64 lo32

/-- Complete RV64IM + Zbb + RVV 1.0 (`VLEN=128, SEW=64, LMUL=1`) + A/FENCE/Zkr
    machine state over raw 32-bit machine words.
    All extension fields carry defaults so base RV64IM `MachineState` literals remain valid.
    `seedOpstTape` defaults to `es16` for backward compatibility with deterministic oracle tests,
    while specs quantify over arbitrary `SeedOpst` tapes so verified Zkr consumers must inspect
    `bits [31:30] == 2#2` and handle `wait`/`bist`/`dead`. -/
structure MachineState where
  regs          : Reg → Word
  mem           : Word → BitVec 8
  code          : Word → Option InstWord
  pc            : Word
  cost          : CostVec
  vregs         : Nat → Word × Word := fun _ => (0#64, 0#64)
  vl            : Nat               := 0
  vtype         : BitVec 11         := 0#11
  vill          : Bool              := true
  lrReservation : Option Word       := none
  lrFresh       : Bool              := false
  entropyTape   : Nat → Word        := fun _ => 0#64
  seedOpstTape  : Nat → SeedOpst    := fun _ => .es16
  entropyIdx    : Nat               := 0
  ramEnd        : Word              := RAM_END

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

/-- Conservatively clear any active `LR.D`/`SC.D` reservation set (RISC-V A §8.3). -/
def MachineState.clearLrReservation (s : MachineState) : MachineState :=
  { s with lrReservation := none, lrFresh := false }

/-- Update byte memory (any store invalidates an active LR/SC reservation). -/
def MachineState.setMem (s : MachineState) (m' : Word → BitVec 8) : MachineState :=
  { s with mem := m', lrReservation := none, lrFresh := false }

/-- Accumulate instruction resource cost, conservatively invalidating any active
    `LR.D` reservation on non-constrained memory (`c.mem > 0`), control-flow
    (`c.branch > 0`), or multiply/divide (`c.mulDiv > 0`) instructions per RISC-V A §8.3.
    (All extension instructions other than `LR.D` also explicitly call `clearLrReservation`.)
    When `s.lrFresh = true` (transient pulse installed by `LR.D` in the current step),
    the new reservation is retained and `lrFresh` is unconditionally reset to `false`. -/
def MachineState.addCost (s : MachineState) (c : CostVec) : MachineState :=
  { s with
    cost := s.cost + c
    lrReservation :=
      if s.lrFresh then s.lrReservation
      else if c.mem > 0 || c.branch > 0 || c.mulDiv > 0 then none
      else s.lrReservation
    lrFresh := false }

/-- Read 128-bit vector register `idx` (`0..31`) as two 64-bit lanes `(lane0, lane1)`. -/
def MachineState.getVReg (s : MachineState) (idx : BitVec 5) : Word × Word :=
  s.vregs idx.toNat

/-- Write 128-bit vector register `idx` (`0..31`) as `(lane0, lane1)`. -/
def MachineState.setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) : MachineState :=
  { s with vregs := fun k => if k = idx.toNat then val else s.vregs k }

/-- Update RVV 1.0 vector configuration (`vtype`, `vl`, `vill`). -/
def MachineState.setVConfig (s : MachineState) (vtype : BitVec 11) (vl : Nat) (vill : Bool) :
    MachineState :=
  { s with vtype := vtype, vl := vl, vill := vill }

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

@[simp] theorem MachineState.vregs_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).vregs = s.vregs := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.vl_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).vl = s.vl := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.vtype_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).vtype = s.vtype := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.vill_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).vill = s.vill := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.lrReservation_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).lrReservation = s.lrReservation := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.entropyTape_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).entropyTape = s.entropyTape := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.seedOpstTape_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).seedOpstTape = s.seedOpstTape := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.entropyIdx_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).entropyIdx = s.entropyIdx := by unfold MachineState.setReg; split <;> rfl

@[simp] theorem MachineState.vregs_setPC (s : MachineState) (p : Word) : (s.setPC p).vregs = s.vregs := rfl
@[simp] theorem MachineState.vl_setPC (s : MachineState) (p : Word) : (s.setPC p).vl = s.vl := rfl
@[simp] theorem MachineState.vtype_setPC (s : MachineState) (p : Word) : (s.setPC p).vtype = s.vtype := rfl
@[simp] theorem MachineState.vill_setPC (s : MachineState) (p : Word) : (s.setPC p).vill = s.vill := rfl
@[simp] theorem MachineState.lrReservation_setPC (s : MachineState) (p : Word) : (s.setPC p).lrReservation = s.lrReservation := rfl
@[simp] theorem MachineState.entropyTape_setPC (s : MachineState) (p : Word) : (s.setPC p).entropyTape = s.entropyTape := rfl
@[simp] theorem MachineState.seedOpstTape_setPC (s : MachineState) (p : Word) : (s.setPC p).seedOpstTape = s.seedOpstTape := rfl
@[simp] theorem MachineState.entropyIdx_setPC (s : MachineState) (p : Word) : (s.setPC p).entropyIdx = s.entropyIdx := rfl

@[simp] theorem MachineState.vregs_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).vregs = s.vregs := rfl
@[simp] theorem MachineState.vl_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).vl = s.vl := rfl
@[simp] theorem MachineState.vtype_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).vtype = s.vtype := rfl
@[simp] theorem MachineState.vill_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).vill = s.vill := rfl
@[simp] theorem MachineState.lrReservation_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).lrReservation = none := rfl
@[simp] theorem MachineState.entropyTape_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).entropyTape = s.entropyTape := rfl
@[simp] theorem MachineState.seedOpstTape_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).seedOpstTape = s.seedOpstTape := rfl
@[simp] theorem MachineState.entropyIdx_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).entropyIdx = s.entropyIdx := rfl

@[simp] theorem MachineState.vregs_addCost (s : MachineState) (c : CostVec) : (s.addCost c).vregs = s.vregs := rfl
@[simp] theorem MachineState.vl_addCost (s : MachineState) (c : CostVec) : (s.addCost c).vl = s.vl := rfl
@[simp] theorem MachineState.vtype_addCost (s : MachineState) (c : CostVec) : (s.addCost c).vtype = s.vtype := rfl
@[simp] theorem MachineState.vill_addCost (s : MachineState) (c : CostVec) : (s.addCost c).vill = s.vill := rfl
@[simp] theorem MachineState.lrReservation_addCost (s : MachineState) (c : CostVec) :
    (s.addCost c).lrReservation =
      if s.lrFresh then s.lrReservation
      else if c.mem > 0 || c.branch > 0 || c.mulDiv > 0 then none
      else s.lrReservation := rfl
@[simp] theorem MachineState.lrFresh_addCost (s : MachineState) (c : CostVec) : (s.addCost c).lrFresh = false := rfl
@[simp] theorem MachineState.lrFresh_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).lrFresh = s.lrFresh := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.lrFresh_setPC (s : MachineState) (p : Word) : (s.setPC p).lrFresh = s.lrFresh := rfl
@[simp] theorem MachineState.lrFresh_setMem (s : MachineState) (m : Word → BitVec 8) : (s.setMem m).lrFresh = false := rfl
@[simp] theorem MachineState.lrFresh_clearLrReservation (s : MachineState) : s.clearLrReservation.lrFresh = false := rfl
theorem MachineState.lrReservation_addCost_none (s : MachineState) (c : CostVec)
    (h : s.lrReservation = none) :
    (s.addCost c).lrReservation = none := by
  simp [MachineState.addCost, h]
theorem MachineState.lrReservation_addCost_mem (s : MachineState) (c : CostVec)
    (hf : s.lrFresh = false) (hm : 0 < c.mem) :
    (s.addCost c).lrReservation = none := by
  simp [MachineState.addCost, hf, hm]
theorem MachineState.lrReservation_addCost_branch (s : MachineState) (c : CostVec)
    (hf : s.lrFresh = false) (hb : 0 < c.branch) :
    (s.addCost c).lrReservation = none := by
  simp [MachineState.addCost, hf, hb]
theorem MachineState.lrReservation_addCost_mulDiv (s : MachineState) (c : CostVec)
    (hf : s.lrFresh = false) (hd : 0 < c.mulDiv) :
    (s.addCost c).lrReservation = none := by
  simp [MachineState.addCost, hf, hd]
theorem MachineState.lrReservation_addCost_alu (s : MachineState) (k : Nat) :
    (s.addCost { alu := k }).lrReservation = s.lrReservation := by
  simp [MachineState.addCost]
@[simp] theorem MachineState.entropyTape_addCost (s : MachineState) (c : CostVec) : (s.addCost c).entropyTape = s.entropyTape := rfl
@[simp] theorem MachineState.seedOpstTape_addCost (s : MachineState) (c : CostVec) : (s.addCost c).seedOpstTape = s.seedOpstTape := rfl
@[simp] theorem MachineState.entropyIdx_addCost (s : MachineState) (c : CostVec) : (s.addCost c).entropyIdx = s.entropyIdx := rfl

@[simp] theorem MachineState.pc_clearLrReservation (s : MachineState) : s.clearLrReservation.pc = s.pc := rfl
@[simp] theorem MachineState.regs_clearLrReservation (s : MachineState) : s.clearLrReservation.regs = s.regs := rfl
@[simp] theorem MachineState.getReg_clearLrReservation (s : MachineState) (r : Reg) : s.clearLrReservation.getReg r = s.getReg r := rfl
@[simp] theorem MachineState.mem_clearLrReservation (s : MachineState) : s.clearLrReservation.mem = s.mem := rfl
@[simp] theorem MachineState.code_clearLrReservation (s : MachineState) : s.clearLrReservation.code = s.code := rfl
@[simp] theorem MachineState.cost_clearLrReservation (s : MachineState) : s.clearLrReservation.cost = s.cost := rfl
@[simp] theorem MachineState.vregs_clearLrReservation (s : MachineState) : s.clearLrReservation.vregs = s.vregs := rfl
@[simp] theorem MachineState.getVReg_clearLrReservation (s : MachineState) (idx : BitVec 5) : s.clearLrReservation.getVReg idx = s.getVReg idx := rfl
@[simp] theorem MachineState.vl_clearLrReservation (s : MachineState) : s.clearLrReservation.vl = s.vl := rfl
@[simp] theorem MachineState.vtype_clearLrReservation (s : MachineState) : s.clearLrReservation.vtype = s.vtype := rfl
@[simp] theorem MachineState.vill_clearLrReservation (s : MachineState) : s.clearLrReservation.vill = s.vill := rfl
@[simp] theorem MachineState.lrReservation_clearLrReservation (s : MachineState) : s.clearLrReservation.lrReservation = none := rfl
@[simp] theorem MachineState.entropyTape_clearLrReservation (s : MachineState) : s.clearLrReservation.entropyTape = s.entropyTape := rfl
@[simp] theorem MachineState.seedOpstTape_clearLrReservation (s : MachineState) : s.clearLrReservation.seedOpstTape = s.seedOpstTape := rfl
@[simp] theorem MachineState.entropyIdx_clearLrReservation (s : MachineState) : s.clearLrReservation.entropyIdx = s.entropyIdx := rfl

theorem MachineState.clearLrReservation_eq_self (s : MachineState)
    (h : s.lrReservation = none) (hf : s.lrFresh = false) :
    s.clearLrReservation = s := by
  cases s
  simp only [MachineState.clearLrReservation] at h hf ⊢
  subst h; subst hf
  rfl

@[simp] theorem MachineState.getVReg_setReg (s : MachineState) (r : Reg) (v : Word) (idx : BitVec 5) :
    (s.setReg r v).getVReg idx = s.getVReg idx := by simp [MachineState.getVReg]
@[simp] theorem MachineState.getVReg_setPC (s : MachineState) (p : Word) (idx : BitVec 5) :
    (s.setPC p).getVReg idx = s.getVReg idx := rfl
@[simp] theorem MachineState.getVReg_setMem (s : MachineState) (m : Word → BitVec 8) (idx : BitVec 5) :
    (s.setMem m).getVReg idx = s.getVReg idx := rfl
@[simp] theorem MachineState.getVReg_addCost (s : MachineState) (c : CostVec) (idx : BitVec 5) :
    (s.addCost c).getVReg idx = s.getVReg idx := rfl

@[simp] theorem MachineState.pc_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).pc = s.pc := rfl
@[simp] theorem MachineState.regs_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).regs = s.regs := rfl
@[simp] theorem MachineState.getReg_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) (r : Reg) :
    (s.setVReg idx val).getReg r = s.getReg r := rfl
@[simp] theorem MachineState.mem_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).mem = s.mem := rfl
@[simp] theorem MachineState.code_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).code = s.code := rfl
@[simp] theorem MachineState.cost_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).cost = s.cost := rfl
@[simp] theorem MachineState.vl_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).vl = s.vl := rfl
@[simp] theorem MachineState.vtype_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).vtype = s.vtype := rfl
@[simp] theorem MachineState.vill_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).vill = s.vill := rfl
@[simp] theorem MachineState.lrReservation_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).lrReservation = s.lrReservation := rfl
@[simp] theorem MachineState.getVReg_setVReg_same (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).getVReg idx = val := by simp [MachineState.setVReg, MachineState.getVReg]
@[simp] theorem MachineState.getVReg_setVReg_ne (s : MachineState) (idx idx' : BitVec 5) (val : Word × Word)
    (hne : idx' ≠ idx) :
    (s.setVReg idx val).getVReg idx' = s.getVReg idx' := by
  have hneNat : idx'.toNat ≠ idx.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  simp [MachineState.setVReg, MachineState.getVReg, hneNat]

@[simp] theorem MachineState.pc_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).pc = s.pc := rfl
@[simp] theorem MachineState.regs_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).regs = s.regs := rfl
@[simp] theorem MachineState.getReg_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) (r : Reg) :
    (s.setVConfig vt vl vill).getReg r = s.getReg r := rfl
@[simp] theorem MachineState.mem_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).mem = s.mem := rfl
@[simp] theorem MachineState.code_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).code = s.code := rfl
@[simp] theorem MachineState.cost_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).cost = s.cost := rfl
@[simp] theorem MachineState.vregs_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).vregs = s.vregs := rfl
@[simp] theorem MachineState.getVReg_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) (idx : BitVec 5) :
    (s.setVConfig vt vl vill).getVReg idx = s.getVReg idx := rfl
@[simp] theorem MachineState.vl_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).vl = vl := rfl
@[simp] theorem MachineState.vtype_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).vtype = vt := rfl
@[simp] theorem MachineState.vill_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).vill = vill := rfl
@[simp] theorem MachineState.lrReservation_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).lrReservation = s.lrReservation := rfl

@[simp] theorem MachineState.ramEnd_setReg (s : MachineState) (r : Reg) (v : Word) :
    (s.setReg r v).ramEnd = s.ramEnd := by unfold MachineState.setReg; split <;> rfl
@[simp] theorem MachineState.ramEnd_setPC (s : MachineState) (p : Word) :
    (s.setPC p).ramEnd = s.ramEnd := rfl
@[simp] theorem MachineState.ramEnd_setMem (s : MachineState) (m : Word → BitVec 8) :
    (s.setMem m).ramEnd = s.ramEnd := rfl
@[simp] theorem MachineState.ramEnd_addCost (s : MachineState) (c : CostVec) :
    (s.addCost c).ramEnd = s.ramEnd := rfl
@[simp] theorem MachineState.ramEnd_clearLrReservation (s : MachineState) :
    s.clearLrReservation.ramEnd = s.ramEnd := rfl
@[simp] theorem MachineState.ramEnd_setVReg (s : MachineState) (idx : BitVec 5) (val : Word × Word) :
    (s.setVReg idx val).ramEnd = s.ramEnd := rfl
@[simp] theorem MachineState.ramEnd_setVConfig (s : MachineState) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (s.setVConfig vt vl vill).ramEnd = s.ramEnd := rfl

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
  -- RV64I Loads (non-constrained per RISC-V A §8.3; reservation invalidated on `addCost { mem := 1 }` in `step`)
  | .LB rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 1 then
      some ((s.setReg rd (BitVec.signExtend 64 (readByte s.mem addr))).setPC pc4)
    else none
  | .LH rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 2 then
      some ((s.setReg rd (BitVec.signExtend 64 (readHalf s.mem addr))).setPC pc4)
    else none
  | .LW rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 4 then
      some ((s.setReg rd (BitVec.signExtend 64 (readWord s.mem addr))).setPC pc4)
    else none
  | .LD rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      some ((s.setReg rd (readDword s.mem addr)).setPC pc4)
    else none
  | .LBU rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 1 then
      some ((s.setReg rd (BitVec.zeroExtend 64 (readByte s.mem addr))).setPC pc4)
    else none
  | .LHU rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 2 then
      some ((s.setReg rd (BitVec.zeroExtend 64 (readHalf s.mem addr))).setPC pc4)
    else none
  | .LWU rd rs1 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 4 then
      some ((s.setReg rd (BitVec.zeroExtend 64 (readWord s.mem addr))).setPC pc4)
    else none
  -- RV64I Stores (setMem clears lrReservation)
  | .SB rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 1 then
      some ((s.setMem (writeByte s.mem addr (BitVec.setWidth 8 (s.getReg rs2)))).setPC pc4)
    else none
  | .SH rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 2 then
      some ((s.setMem (writeHalf s.mem addr (BitVec.setWidth 16 (s.getReg rs2)))).setPC pc4)
    else none
  | .SW rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 4 then
      some ((s.setMem (writeWord s.mem addr (BitVec.setWidth 32 (s.getReg rs2)))).setPC pc4)
    else none
  | .SD rs1 rs2 imm =>
    let addr := s.getReg rs1 + BitVec.signExtend 64 imm
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      some ((s.setMem (writeDword s.mem addr (s.getReg rs2))).setPC pc4)
    else none
  -- RV64I Branches (IALIGN=32: fault only when taken and target is misaligned;
  -- reservation invalidated on `addCost { branch := 1 }` in `step`)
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
  -- RV64I Jumps (IALIGN=32: target must be 4-byte aligned before rd/pc update;
  -- reservation invalidated on `addCost { branch := 1 }` in `step`)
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

/-! ## Unified ISA Extensions (Zbb + Integer RVV 1.0 + A/FENCE/FENCE.TSO/Zkr: 27 Ext + 62 Base = 89 Total Instructions) -/

/-- Unified RV64 extension instruction set (27 instructions; 62 base + 27 ext = 89 total)
    dispatched when base `Rv64.decode` returns `none`:
    - Zbb (5): `clz`, `ctz`, `cpop`, `minu`, `maxu`
    - RVV 1.0 integer subset (`VLEN=128, SEW=64, LMUL=1`, 10): `vsetvli`, `vle64`, `vse64`,
      `vadd_vv`, `vsub_vv`, `vmul_vv`, `vredsum_vs`, `vmv_x_s`, `vmv_v_x`, `vmv_v_i`
    - RV64A + FENCE / FENCE.TSO + Zkr (12): `lr_d`, `sc_d`, `amoswap_d`, `amoadd_d`, `amoand_d`,
      `amoor_d`, `amoxor_d`, `amominu_d`, `amomaxu_d`, `fence`, `fence_tso`, `seed` -/
inductive ExtInstr where
  -- Zbb (5)
  | clz        (rd rs1 : Reg)
  | ctz        (rd rs1 : Reg)
  | cpop       (rd rs1 : Reg)
  | minu       (rd rs1 rs2 : Reg)
  | maxu       (rd rs1 rs2 : Reg)
  -- RVV 1.0 integer subset (10)
  | vsetvli    (rd rs1 : Reg) (vtypei : BitVec 11)
  | vle64      (vd : BitVec 5) (rs1 : Reg) (vm : Bool)
  | vse64      (vs3 : BitVec 5) (rs1 : Reg) (vm : Bool)
  | vadd_vv    (vd vs2 vs1 : BitVec 5) (vm : Bool)
  | vsub_vv    (vd vs2 vs1 : BitVec 5) (vm : Bool)
  | vmul_vv    (vd vs2 vs1 : BitVec 5) (vm : Bool)
  | vredsum_vs (vd vs2 vs1 : BitVec 5) (vm : Bool)
  | vmv_x_s    (rd : Reg) (vs2 : BitVec 5)
  | vmv_v_x    (vd : BitVec 5) (rs1 : Reg)
  | vmv_v_i    (vd : BitVec 5) (simm5 : BitVec 5)
  -- RV64A + FENCE / FENCE.TSO + Zkr (12)
  | lr_d       (rd rs1 : Reg) (aq rl : Bool)
  | sc_d       (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoswap_d  (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoadd_d   (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoand_d   (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoor_d    (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amoxor_d   (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amominu_d  (rd rs1 rs2 : Reg) (aq rl : Bool)
  | amomaxu_d  (rd rs1 rs2 : Reg) (aq rl : Bool)
  | fence      (pred succ : BitVec 4)
  | fence_tso
  | seed       (rd : Reg)
  deriving DecidableEq, BEq, Repr

/-- Hardware cost classification for extension instructions (each adds 1 to one axis). -/
def instrCostExt : ExtInstr → CostVec
  -- Zbb (5): single-cycle ALU
  | .clz .. | .ctz .. | .cpop .. | .minu .. | .maxu .. => { alu := 1 }
  -- RVV 1.0 (10)
  | .vsetvli .. | .vadd_vv .. | .vsub_vv .. | .vredsum_vs ..
  | .vmv_x_s .. | .vmv_v_x .. | .vmv_v_i .. => { alu := 1 }
  | .vle64 .. | .vse64 .. => { mem := 1 }
  | .vmul_vv .. => { mulDiv := 1 }
  -- RV64A + FENCE / FENCE.TSO + Zkr (12)
  | .lr_d .. | .sc_d .. | .amoswap_d .. | .amoadd_d .. | .amoand_d ..
  | .amoor_d .. | .amoxor_d .. | .amominu_d .. | .amomaxu_d ..
  | .fence .. | .fence_tso => { mem := 1 }
  | .seed .. => { alu := 1 }

@[simp]
theorem instrCostExt_total (e : ExtInstr) : (instrCostExt e).total = 1 := by
  cases e <;> rfl

private theorem instrCostExt_exists_base (e : ExtInstr) :
    ∃ i : Instr, instrCostExt e = instrCost i := by
  cases e <;> first
    | exact ⟨.ADD .x0 .x0 .x0, rfl⟩
    | exact ⟨.LD .x0 .x0 0#12, rfl⟩
    | exact ⟨.MUL .x0 .x0 .x0, rfl⟩

/-- Encode an RVV 1.0 `vsetvli` instruction word. -/
def extEncVSetvli (vtypei : BitVec 11) (rs1 rd : Reg) : InstWord :=
  BitVec.ofNat 32
    (0x57 +
     (Reg.toBitVec5 rd).toNat * 128 +
     0x7 * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     vtypei.toNat * 1048576)

/-- Encode an RVV 1.0 unit-stride 64-bit load (`0x07`) or store (`0x27`). -/
def extEncVMem (vm : Bool) (rs1 : Reg) (vreg : BitVec 5) (opcode : BitVec 7) : InstWord :=
  BitVec.ofNat 32
    (opcode.toNat +
     vreg.toNat * 128 +
     0x7 * 4096 +
     (Reg.toBitVec5 rs1).toNat * 32768 +
     (if vm then 1 else 0) * 33554432)

/-- Encode an `OP-V` (`0x57`) vector arithmetic / reduction / move word. -/
def extEncOPV (funct6 : BitVec 6) (vm : Bool) (vs2Bits vs1Bits : BitVec 5)
    (funct3 : BitVec 3) (vdBits : BitVec 5) : InstWord :=
  BitVec.ofNat 32
    (0x57 +
     vdBits.toNat * 128 +
     funct3.toNat * 4096 +
     vs1Bits.toNat * 32768 +
     vs2Bits.toNat * 1048576 +
     (if vm then 1 else 0) * 33554432 +
     funct6.toNat * 67108864)

/-- Pack 5-bit AMO `funct5`, `aq`, and `rl` into `funct7`. -/
def extPackAmoF7 (f5 : BitVec 5) (aq rl : Bool) : BitVec 7 :=
  BitVec.ofNat 7 ((if rl then 1 else 0) + (if aq then 2 else 0) + f5.toNat * 4)

/-- Encode a 64-bit RV64A instruction (`opcode = 0x2f`, `funct3 = 3`). -/
def extEncAmo (f5 : BitVec 5) (aq rl : Bool) (rs2 rs1 rd : Reg) : InstWord :=
  encR (extPackAmoF7 f5 aq rl) rs2 rs1 0x3#3 rd 0x2f#7

/-- Encode `FENCE pred, succ`. -/
def extEncFence (pred succ : BitVec 4) : InstWord :=
  BitVec.ofNat 32 (0x0f + succ.toNat * 1048576 + pred.toNat * 16777216)

/-- Encode `FENCE.TSO` (`fm = 0b1000`, `pred = 0b0011`, `succ = 0b0011`, `0x8330000f`). -/
def extEncFenceTso : InstWord := 0x8330000f#32

/-- Encode Zkr `SEED` (`csrrw rd, 0x015, x0`). -/
def extEncSeed (rd : Reg) : InstWord :=
  encI 0x015#12 .x0 0x1#3 rd 0x73#7

/-- Bit-exact 32-bit encoder for all extension instructions. -/
def encodeExt : ExtInstr → InstWord
  -- Zbb (5)
  | .clz  rd rs1     => encI 0x600#12 rs1 0x1#3 rd 0x13#7
  | .ctz  rd rs1     => encI 0x601#12 rs1 0x1#3 rd 0x13#7
  | .cpop rd rs1     => encI 0x602#12 rs1 0x1#3 rd 0x13#7
  | .minu rd rs1 rs2 => encR 0x05#7 rs2 rs1 0x5#3 rd 0x33#7
  | .maxu rd rs1 rs2 => encR 0x05#7 rs2 rs1 0x7#3 rd 0x33#7
  -- RVV 1.0 (10)
  | .vsetvli    rd rs1 vtypei => extEncVSetvli vtypei rs1 rd
  | .vle64      vd rs1 vm     => extEncVMem vm rs1 vd 0x07#7
  | .vse64      vs3 rs1 vm    => extEncVMem vm rs1 vs3 0x27#7
  | .vadd_vv    vd vs2 vs1 vm => extEncOPV 0x00#6 vm vs2 vs1 0x0#3 vd
  | .vsub_vv    vd vs2 vs1 vm => extEncOPV 0x02#6 vm vs2 vs1 0x0#3 vd
  | .vmul_vv    vd vs2 vs1 vm => extEncOPV 0x25#6 vm vs2 vs1 0x2#3 vd
  | .vredsum_vs vd vs2 vs1 vm => extEncOPV 0x00#6 vm vs2 vs1 0x2#3 vd
  | .vmv_x_s    rd vs2        => extEncOPV 0x10#6 true vs2 0x00#5 0x2#3 (Reg.toBitVec5 rd)
  | .vmv_v_x    vd rs1        => extEncOPV 0x17#6 true 0x00#5 (Reg.toBitVec5 rs1) 0x4#3 vd
  | .vmv_v_i    vd simm5      => extEncOPV 0x17#6 true 0x00#5 simm5 0x3#3 vd
  -- RV64A + FENCE / FENCE.TSO + Zkr (12)
  | .lr_d      rd rs1     aq rl => extEncAmo 0x02#5 aq rl .x0 rs1 rd
  | .sc_d      rd rs1 rs2 aq rl => extEncAmo 0x03#5 aq rl rs2 rs1 rd
  | .amoswap_d rd rs1 rs2 aq rl => extEncAmo 0x01#5 aq rl rs2 rs1 rd
  | .amoadd_d  rd rs1 rs2 aq rl => extEncAmo 0x00#5 aq rl rs2 rs1 rd
  | .amoand_d  rd rs1 rs2 aq rl => extEncAmo 0x0c#5 aq rl rs2 rs1 rd
  | .amoor_d   rd rs1 rs2 aq rl => extEncAmo 0x08#5 aq rl rs2 rs1 rd
  | .amoxor_d  rd rs1 rs2 aq rl => extEncAmo 0x04#5 aq rl rs2 rs1 rd
  | .amominu_d rd rs1 rs2 aq rl => extEncAmo 0x18#5 aq rl rs2 rs1 rd
  | .amomaxu_d rd rs1 rs2 aq rl => extEncAmo 0x1c#5 aq rl rs2 rs1 rd
  | .fence     pred succ        => extEncFence pred succ
  | .fence_tso                  => extEncFenceTso
  | .seed      rd               => extEncSeed rd

private def decodeExtOp57 (w : InstWord) : Option ExtInstr :=
  let f3 := (w.extractLsb' 12 3).toNat
  let vdBits := w.extractLsb' 7 5
  let vs1Bits := w.extractLsb' 15 5
  let vs2Bits := w.extractLsb' 20 5
  let vmBit := (w.extractLsb' 25 1).toNat
  let f6 := (w.extractLsb' 26 6).toNat
  if f3 == 0x7 then
    if (w.extractLsb' 31 1).toNat == 0 then
      some (.vsetvli (Reg.ofBitVec5 vdBits) (Reg.ofBitVec5 vs1Bits) (w.extractLsb' 20 11))
    else none
  else if f3 == 0x0 then
    let vm := vmBit == 1
    if f6 == 0x00 then some (.vadd_vv vdBits vs2Bits vs1Bits vm)
    else if f6 == 0x02 then some (.vsub_vv vdBits vs2Bits vs1Bits vm)
    else none
  else if f3 == 0x2 then
    let vm := vmBit == 1
    if f6 == 0x25 then some (.vmul_vv vdBits vs2Bits vs1Bits vm)
    else if f6 == 0x00 then some (.vredsum_vs vdBits vs2Bits vs1Bits vm)
    else if f6 == 0x10 then
      if vmBit == 1 then
        if vs1Bits.toNat == 0 then some (.vmv_x_s (Reg.ofBitVec5 vdBits) vs2Bits) else none
      else none
    else none
  else if f3 == 0x4 then
    if f6 == 0x17 then
      if vmBit == 1 then
        if vs2Bits.toNat == 0 then some (.vmv_v_x vdBits (Reg.ofBitVec5 vs1Bits)) else none
      else none
    else none
  else if f3 == 0x3 then
    if f6 == 0x17 then
      if vmBit == 1 then
        if vs2Bits.toNat == 0 then some (.vmv_v_i vdBits vs1Bits) else none
      else none
    else none
  else none

private def decodeExtOp2f (w : InstWord) : Option ExtInstr :=
  if (w.extractLsb' 12 3).toNat == 0x3 then
    let rd := Reg.ofBitVec5 (w.extractLsb' 7 5)
    let rs1 := Reg.ofBitVec5 (w.extractLsb' 15 5)
    let rs2Bits := w.extractLsb' 20 5
    let rs2 := Reg.ofBitVec5 rs2Bits
    let rl := (w.extractLsb' 25 1).toNat == 1
    let aq := (w.extractLsb' 26 1).toNat == 1
    let f5 := (w.extractLsb' 27 5).toNat
    if f5 == 0x02 then
      if rs2Bits.toNat == 0 then some (.lr_d rd rs1 aq rl) else none
    else if f5 == 0x03 then some (.sc_d rd rs1 rs2 aq rl)
    else if f5 == 0x01 then some (.amoswap_d rd rs1 rs2 aq rl)
    else if f5 == 0x00 then some (.amoadd_d rd rs1 rs2 aq rl)
    else if f5 == 0x0c then some (.amoand_d rd rs1 rs2 aq rl)
    else if f5 == 0x08 then some (.amoor_d rd rs1 rs2 aq rl)
    else if f5 == 0x04 then some (.amoxor_d rd rs1 rs2 aq rl)
    else if f5 == 0x18 then some (.amominu_d rd rs1 rs2 aq rl)
    else if f5 == 0x1c then some (.amomaxu_d rd rs1 rs2 aq rl)
    else none
  else none

/-- Unified bit-exact decoder for Zbb (5) + RVV 1.0 (10) + A/FENCE/FENCE.TSO/Zkr (12)
    = 27 extension instructions (total 89 unified RV64 instructions), strictly disjoint from
    base `Rv64.decode`. -/
def decodeExt (w : InstWord) : Option ExtInstr :=
  let op := (w.extractLsb' 0 7).toNat
  if op == 0x13 then
    if (w.extractLsb' 12 3).toNat == 0x1 then
      let f12 := (w.extractLsb' 20 12).toNat
      let rd := Reg.ofBitVec5 (w.extractLsb' 7 5)
      let rs1 := Reg.ofBitVec5 (w.extractLsb' 15 5)
      if f12 == 0x600 then some (.clz rd rs1)
      else if f12 == 0x601 then some (.ctz rd rs1)
      else if f12 == 0x602 then some (.cpop rd rs1)
      else none
    else none
  else if op == 0x33 then
    if (w.extractLsb' 25 7).toNat == 0x05 then
      let f3 := (w.extractLsb' 12 3).toNat
      let rd := Reg.ofBitVec5 (w.extractLsb' 7 5)
      let rs1 := Reg.ofBitVec5 (w.extractLsb' 15 5)
      let rs2 := Reg.ofBitVec5 (w.extractLsb' 20 5)
      if f3 == 0x5 then some (.minu rd rs1 rs2)
      else if f3 == 0x7 then some (.maxu rd rs1 rs2)
      else none
    else none
  else if op == 0x57 then
    decodeExtOp57 w
  else if op == 0x07 then
    if (w.extractLsb' 12 3).toNat == 0x7 then
      if (w.extractLsb' 20 5).toNat == 0 then
        if (w.extractLsb' 26 6).toNat == 0 then
          some (.vle64 (w.extractLsb' 7 5) (Reg.ofBitVec5 (w.extractLsb' 15 5))
                       ((w.extractLsb' 25 1).toNat == 1))
        else none
      else none
    else none
  else if op == 0x27 then
    if (w.extractLsb' 12 3).toNat == 0x7 then
      if (w.extractLsb' 20 5).toNat == 0 then
        if (w.extractLsb' 26 6).toNat == 0 then
          some (.vse64 (w.extractLsb' 7 5) (Reg.ofBitVec5 (w.extractLsb' 15 5))
                       ((w.extractLsb' 25 1).toNat == 1))
        else none
      else none
    else none
  else if op == 0x2f then
    decodeExtOp2f w
  else if op == 0x0f then
    if (w.extractLsb' 7 5).toNat == 0 then
      if (w.extractLsb' 12 3).toNat == 0 then
        if (w.extractLsb' 15 5).toNat == 0 then
          let fm := (w.extractLsb' 28 4).toNat
          if fm == 0 then
            some (.fence (w.extractLsb' 24 4) (w.extractLsb' 20 4))
          else if fm == 0x8 then
            if (w.extractLsb' 24 4).toNat == 0x3 then
              if (w.extractLsb' 20 4).toNat == 0x3 then
                some .fence_tso
              else none
            else none
          else none
        else none
      else none
    else none
  else if op == 0x73 then
    if (w.extractLsb' 12 3).toNat == 0x1 then
      if (w.extractLsb' 15 5).toNat == 0 then
        if (w.extractLsb' 20 12).toNat == 0x015 then
          some (.seed (Reg.ofBitVec5 (w.extractLsb' 7 5)))
        else none
      else none
    else none
  else none

private theorem ext_bool_toNat_beq_one (b : Bool) : ((if b then 1 else 0) == 1) = b := by
  cases b <;> rfl

private theorem ext_packAmoF7_toNat (f5 : BitVec 5) (aq rl : Bool) :
    (extPackAmoF7 f5 aq rl).toNat = (if rl then 1 else 0) + (if aq then 2 else 0) + f5.toNat * 4 := by
  unfold extPackAmoF7
  rw [BitVec.toNat_ofNat]
  have hf5 := f5.isLt
  have hrl : (if rl then 1 else 0) < 2 := by cases rl <;> simp
  have haq : (if aq then 2 else 0) ≤ 2 := by cases aq <;> simp
  exact Nat.mod_eq_of_lt (by omega)

private theorem extract_extEncVSetvli (vtypei : BitVec 11) (rs1 rd : Reg) :
    let w := extEncVSetvli vtypei rs1 rd
    w.extractLsb' 0 7 = 0x57#7 ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = 0x7#3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 11 = vtypei ∧
    w.extractLsb' 31 1 = 0#1 := by
  have h1 := (Reg.toBitVec5 rd).isLt
  have h2 := (Reg.toBitVec5 rs1).isLt
  have h3 := vtypei.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x57
      ((Reg.toBitVec5 rd).toNat + 0x7 * 32 + (Reg.toBitVec5 rs1).toNat * 256 + vtypei.toNat * 8192)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x57 (Reg.toBitVec5 rd).toNat
      (0x7 + (Reg.toBitVec5 rs1).toNat * 8 + vtypei.toNat * 256)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + (Reg.toBitVec5 rd).toNat * 128) 0x7
      ((Reg.toBitVec5 rs1).toNat + vtypei.toNat * 32)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + (Reg.toBitVec5 rd).toNat * 128 + 0x7 * 4096)
      (Reg.toBitVec5 rs1).toNat vtypei.toNat
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + (Reg.toBitVec5 rd).toNat * 128 + 0x7 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      vtypei.toNat 0
      20 11 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + (Reg.toBitVec5 rd).toNat * 128 + 0x7 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + vtypei.toNat * 1048576)
      0 0
      31 1 (by omega) (by omega) (by omega) (by omega)

private theorem extract_extEncVMem (vm : Bool) (rs1 : Reg) (vreg : BitVec 5) (opcode : BitVec 7) :
    let w := extEncVMem vm rs1 vreg opcode
    w.extractLsb' 0 7 = opcode ∧
    w.extractLsb' 7 5 = vreg ∧
    w.extractLsb' 12 3 = 0x7#3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = 0#5 ∧
    (w.extractLsb' 25 1).toNat = (if vm then 1 else 0) ∧
    w.extractLsb' 26 6 = 0#6 := by
  have h1 := opcode.isLt
  have h2 := vreg.isLt
  have h3 := (Reg.toBitVec5 rs1).isLt
  have hvm : (if vm then 1 else 0) < 2 := by cases vm <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 opcode.toNat
      (vreg.toNat + 0x7 * 32 + (Reg.toBitVec5 rs1).toNat * 256 + (if vm then 1 else 0) * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ opcode.toNat vreg.toNat
      (0x7 + (Reg.toBitVec5 rs1).toNat * 8 + (if vm then 1 else 0) * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + vreg.toNat * 128) 0x7
      ((Reg.toBitVec5 rs1).toNat + (if vm then 1 else 0) * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (opcode.toNat + vreg.toNat * 128 + 0x7 * 4096)
      (Reg.toBitVec5 rs1).toNat ((if vm then 1 else 0) * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + vreg.toNat * 128 + 0x7 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      0 (if vm then 1 else 0)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (opcode.toNat + vreg.toNat * 128 + 0x7 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      (if vm then 1 else 0) 0
      25 1 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (opcode.toNat + vreg.toNat * 128 + 0x7 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (if vm then 1 else 0) * 33554432)
      0 0
      26 6 (by omega) (by omega) (by omega) (by omega)

private theorem extract_extEncOPV (funct6 : BitVec 6) (vm : Bool) (vs2Bits vs1Bits : BitVec 5)
    (funct3 : BitVec 3) (vdBits : BitVec 5) :
    let w := extEncOPV funct6 vm vs2Bits vs1Bits funct3 vdBits
    w.extractLsb' 0 7 = 0x57#7 ∧
    w.extractLsb' 7 5 = vdBits ∧
    w.extractLsb' 12 3 = funct3 ∧
    w.extractLsb' 15 5 = vs1Bits ∧
    w.extractLsb' 20 5 = vs2Bits ∧
    (w.extractLsb' 25 1).toNat = (if vm then 1 else 0) ∧
    w.extractLsb' 26 6 = funct6 := by
  have h1 := vdBits.isLt
  have h2 := funct3.isLt
  have h3 := vs1Bits.isLt
  have h4 := vs2Bits.isLt
  have h5 := funct6.isLt
  have hvm : (if vm then 1 else 0) < 2 := by cases vm <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x57
      (vdBits.toNat + funct3.toNat * 32 + vs1Bits.toNat * 256 + vs2Bits.toNat * 8192 +
       (if vm then 1 else 0) * 262144 + funct6.toNat * 524288)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x57 vdBits.toNat
      (funct3.toNat + vs1Bits.toNat * 8 + vs2Bits.toNat * 256 +
       (if vm then 1 else 0) * 8192 + funct6.toNat * 16384)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + vdBits.toNat * 128) funct3.toNat
      (vs1Bits.toNat + vs2Bits.toNat * 32 + (if vm then 1 else 0) * 1024 + funct6.toNat * 2048)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096) vs1Bits.toNat
      (vs2Bits.toNat + (if vm then 1 else 0) * 32 + funct6.toNat * 64)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096 + vs1Bits.toNat * 32768)
      vs2Bits.toNat ((if vm then 1 else 0) + funct6.toNat * 2)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096 + vs1Bits.toNat * 32768 +
       vs2Bits.toNat * 1048576)
      (if vm then 1 else 0) funct6.toNat
      25 1 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x57 + vdBits.toNat * 128 + funct3.toNat * 4096 + vs1Bits.toNat * 32768 +
       vs2Bits.toNat * 1048576 + (if vm then 1 else 0) * 33554432)
      funct6.toNat 0
      26 6 (by omega) (by omega) (by omega) (by omega)

private theorem extract_extEncAmo (f5 : BitVec 5) (aq rl : Bool) (rs2 rs1 rd : Reg) :
    let w := extEncAmo f5 aq rl rs2 rs1 rd
    w.extractLsb' 0 7 = 0x2f#7 ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = 0x3#3 ∧
    w.extractLsb' 15 5 = Reg.toBitVec5 rs1 ∧
    w.extractLsb' 20 5 = Reg.toBitVec5 rs2 ∧
    (w.extractLsb' 25 1).toNat = (if rl then 1 else 0) ∧
    (w.extractLsb' 26 1).toNat = (if aq then 1 else 0) ∧
    w.extractLsb' 27 5 = f5 := by
  have h1 := (Reg.toBitVec5 rd).isLt
  have h2 := (Reg.toBitVec5 rs1).isLt
  have h3 := (Reg.toBitVec5 rs2).isLt
  have h4 := f5.isLt
  have hrl : (if rl then 1 else 0) < 2 := by cases rl <;> simp
  have haq : (if aq then 1 else 0) < 2 := by cases aq <;> simp
  have haq2 : (if aq then 2 else 0) = (if aq then 1 else 0) * 2 := by cases aq <;> rfl
  have hf7 := ext_packAmoF7_toNat f5 aq rl
  rw [haq2] at hf7
  have hop2f : (0x2f#7 : BitVec 7).toNat = 0x2f := rfl
  have hf3_3 : (0x3#3 : BitVec 3).toNat = 0x3 := rfl
  unfold extEncAmo encR
  rw [hf7, hop2f, hf3_3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x2f
      ((Reg.toBitVec5 rd).toNat + 0x3 * 32 + (Reg.toBitVec5 rs1).toNat * 256 +
       (Reg.toBitVec5 rs2).toNat * 8192 +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 262144)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x2f (Reg.toBitVec5 rd).toNat
      (0x3 + (Reg.toBitVec5 rs1).toNat * 8 + (Reg.toBitVec5 rs2).toNat * 256 +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 8192)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x2f + (Reg.toBitVec5 rd).toNat * 128) 0x3
      ((Reg.toBitVec5 rs1).toNat + (Reg.toBitVec5 rs2).toNat * 32 +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 1024)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096)
      (Reg.toBitVec5 rs1).toNat
      ((Reg.toBitVec5 rs2).toNat +
       ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4) * 32)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 + (Reg.toBitVec5 rs1).toNat * 32768)
      (Reg.toBitVec5 rs2).toNat
      ((if rl then 1 else 0) + (if aq then 1 else 0) * 2 + f5.toNat * 4)
      20 5 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576)
      (if rl then 1 else 0)
      ((if aq then 1 else 0) + f5.toNat * 2)
      25 1 (by omega) (by omega) (by omega) (by omega)
  · exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576 +
       (if rl then 1 else 0) * 33554432)
      (if aq then 1 else 0) f5.toNat
      26 1 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _
      (0x2f + (Reg.toBitVec5 rd).toNat * 128 + 0x3 * 4096 +
       (Reg.toBitVec5 rs1).toNat * 32768 + (Reg.toBitVec5 rs2).toNat * 1048576 +
       (if rl then 1 else 0) * 33554432 + (if aq then 1 else 0) * 67108864)
      f5.toNat 0
      27 5 (by omega) (by omega) (by omega) (by omega)

private theorem extract_extEncFence (pred succ : BitVec 4) :
    let w := extEncFence pred succ
    w.extractLsb' 0 7 = 0x0f#7 ∧
    w.extractLsb' 7 5 = 0#5 ∧
    w.extractLsb' 12 3 = 0#3 ∧
    w.extractLsb' 15 5 = 0#5 ∧
    w.extractLsb' 20 4 = succ ∧
    w.extractLsb' 24 4 = pred ∧
    w.extractLsb' 28 4 = 0#4 := by
  have hp := pred.isLt
  have hs := succ.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0 0x0f (succ.toNat * 8192 + pred.toNat * 131072)
      0 7 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f 0 (succ.toNat * 256 + pred.toNat * 4096)
      7 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f 0 (succ.toNat * 32 + pred.toNat * 512)
      12 3 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f 0 (succ.toNat + pred.toNat * 16)
      15 5 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ 0x0f succ.toNat pred.toNat
      20 4 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x0f + succ.toNat * 1048576) pred.toNat 0
      24 4 (by omega) (by omega) (by omega) (by omega)
  · apply BitVec.eq_of_toNat_eq
    exact bitvec_extract_pack _ (0x0f + succ.toNat * 1048576 + pred.toNat * 16777216) 0 0
      28 4 (by omega) (by omega) (by omega) (by omega)

private theorem extract_extEncSeed (rd : Reg) :
    let w := extEncSeed rd
    w.extractLsb' 0 7 = 0x73#7 ∧
    w.extractLsb' 7 5 = Reg.toBitVec5 rd ∧
    w.extractLsb' 12 3 = 0x1#3 ∧
    w.extractLsb' 15 5 = 0#5 ∧
    w.extractLsb' 20 12 = 0x015#12 := by
  have h := extract_encI 0x015#12 .x0 0x1#3 rd 0x73#7
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Round-trip theorem: decoding the encoding of any `ExtInstr` recovers it verbatim. -/
theorem decodeExt_encodeExt (e : ExtInstr) : decodeExt (encodeExt e) = some e := by
  cases e with
  | clz rd rs1 =>
    have h := extract_encI 0x600#12 rs1 0x1#3 rd 0x13#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | ctz rd rs1 =>
    have h := extract_encI 0x601#12 rs1 0x1#3 rd 0x13#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | cpop rd rs1 =>
    have h := extract_encI 0x602#12 rs1 0x1#3 rd 0x13#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | minu rd rs1 rs2 =>
    have h := extract_encR 0x05#7 rs2 rs1 0x5#3 rd 0x33#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | maxu rd rs1 rs2 =>
    have h := extract_encR 0x05#7 rs2 rs1 0x7#3 rd 0x33#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | vsetvli rd rs1 vtypei =>
    have h := extract_extEncVSetvli vtypei rs1 rd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5]; rfl
  | vle64 vd rs1 vm =>
    have h := extract_extEncVMem vm rs1 vd 0x07#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, ext_bool_toNat_beq_one]; rfl
  | vse64 vs3 rs1 vm =>
    have h := extract_extEncVMem vm rs1 vs3 0x27#7
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, ext_bool_toNat_beq_one]; rfl
  | vadd_vv vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x00#6 vm vs2 vs1 0x0#3 vd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        ext_bool_toNat_beq_one]; rfl
  | vsub_vv vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x02#6 vm vs2 vs1 0x0#3 vd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        ext_bool_toNat_beq_one]; rfl
  | vmul_vv vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x25#6 vm vs2 vs1 0x2#3 vd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        ext_bool_toNat_beq_one]; rfl
  | vredsum_vs vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x00#6 vm vs2 vs1 0x2#3 vd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        ext_bool_toNat_beq_one]; rfl
  | vmv_x_s rd vs2 =>
    have h := extract_extEncOPV 0x10#6 true vs2 0x00#5 0x2#3 (Reg.toBitVec5 rd)
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5]; rfl
  | vmv_v_x vd rs1 =>
    have h := extract_extEncOPV 0x17#6 true 0x00#5 (Reg.toBitVec5 rs1) 0x4#3 vd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5]; rfl
  | vmv_v_i vd simm5 =>
    have h := extract_extEncOPV 0x17#6 true 0x00#5 simm5 0x3#3 vd
    unfold encodeExt decodeExt decodeExtOp57; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]; rfl
  | lr_d rd rs1 aq rl =>
    have h := extract_extEncAmo 0x02#5 aq rl .x0 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | sc_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x03#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amoswap_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x01#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amoadd_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x00#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amoand_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x0c#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amoor_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x08#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amoxor_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x04#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amominu_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x18#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | amomaxu_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x1c#5 aq rl rs2 rs1 rd
    unfold encodeExt decodeExt decodeExtOp2f; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
        Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5, Reg.ofBitVec5_toBitVec5,
        ext_bool_toNat_beq_one, ext_bool_toNat_beq_one]; rfl
  | fence pred succ =>
    have h := extract_extEncFence pred succ
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]; rfl
  | fence_tso =>
    rfl
  | seed rd =>
    have h := extract_extEncSeed rd
    unfold encodeExt decodeExt; dsimp only
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Reg.ofBitVec5_toBitVec5]; rfl

private theorem ext_of_ite_nat {a b : Nat} {t e : Option ExtInstr} {w : InstWord} {i : ExtInstr}
    (ht : a = b → t = some i → encodeExt i = w) (he : e = some i → encodeExt i = w)
    (h : (if (a == b) = true then t else e) = some i) : encodeExt i = w := by
  cases hc : (a == b) with
  | true =>
    simp only [hc, ↓reduceIte] at h
    exact ht (beq_iff_eq.mp hc) h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact he h

private theorem ext_bit1_nat_eq_ite {n : Nat} (hlt : n < 2) :
    (if (n == 1) = true then 1 else 0) = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem ext_bit1_nat_eq_ite2 {n : Nat} (hlt : n < 2) :
    (if (n == 1) = true then 2 else 0) = n * 2 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private theorem ext_nat_reassemble_OPV (n : Nat) (h : n < 2 ^ 32) :
    (n / 1 % 128 +
     n / 128 % 32 * 128 +
     n / 4096 % 8 * 4096 +
     n / 32768 % 32 * 32768 +
     n / 1048576 % 32 * 1048576 +
     n / 33554432 % 2 * 33554432 +
     n / 67108864 % 64 * 67108864) % 2 ^ 32 = n := by
  have s6 := nat_div_mod_lt n 67108864 64 (by omega)
  have s5 := nat_split_step n 33554432 2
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
      n / 33554432 % 2 * 33554432 + n / 67108864 % 64 * 67108864 = n := by
    rw [s6]
    calc
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          n / 33554432 % 2 * 33554432 + n / 67108864 * 67108864
        = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + n / (33554432 * 2) * 2) * 33554432 := by omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 +
          (n / 1048576 % 32 + n / (1048576 * 32) * 32) * 1048576 := by rw [s5]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          (n / 32768 % 32 + n / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 +
          (n / 4096 % 8 + n / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = n / 1 % 128 + (n / 128 % 32 + n / (128 * 32) * 32) * 128 := by rw [s2]; omega
      _ = n := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt h]

private theorem ext_nat_reassemble_Amo (n : Nat) (h : n < 2 ^ 32) :
    (n / 1 % 128 +
     n / 128 % 32 * 128 +
     n / 4096 % 8 * 4096 +
     n / 32768 % 32 * 32768 +
     n / 1048576 % 32 * 1048576 +
     (n / 33554432 % 2 + n / 67108864 % 2 * 2 + n / 134217728 % 32 * 4) * 33554432) % 2 ^ 32 = n := by
  have s7 := nat_div_mod_lt n 134217728 32 (by omega)
  have s6 := nat_split_step n 67108864 2
  have s5 := nat_split_step n 33554432 2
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
      (n / 33554432 % 2 + n / 67108864 % 2 * 2 + n / 134217728 % 32 * 4) * 33554432 = n := by
    rw [s7]
    calc
      n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + n / 67108864 % 2 * 2 + n / 134217728 * 4) * 33554432
        = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + (n / 67108864 % 2 + n / (67108864 * 2) * 2) * 2) * 33554432 := by omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 + n / 1048576 % 32 * 1048576 +
          (n / 33554432 % 2 + n / (33554432 * 2) * 2) * 33554432 := by rw [s6]
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          n / 32768 % 32 * 32768 +
          (n / 1048576 % 32 + n / (1048576 * 32) * 32) * 1048576 := by rw [s5]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 + n / 4096 % 8 * 4096 +
          (n / 32768 % 32 + n / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = n / 1 % 128 + n / 128 % 32 * 128 +
          (n / 4096 % 8 + n / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = n / 1 % 128 + (n / 128 % 32 + n / (128 * 32) * 32) * 128 := by rw [s2]; omega
      _ = n := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt h]

private theorem reconstruct_extEncI (w : InstWord) (imm : BitVec 12) (f3 : BitVec 3) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (himm : (w.extractLsb' 20 12).toNat = imm.toNat) :
    encI imm (Reg.ofBitVec5 (w.extractLsb' 15 5))
      f3 (Reg.ofBitVec5 (w.extractLsb' 7 5)) op = w := by
  have heq : imm = w.extractLsb' 20 12 := BitVec.eq_of_toNat_eq himm.symm
  rw [heq]
  exact reconstruct_encI w f3 op hop hf3

private theorem reconstruct_extEncVSetvli (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x57)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x7)
    (hb31 : (w.extractLsb' 31 1).toNat = 0) :
    extEncVSetvli (w.extractLsb' 20 11)
      (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (Reg.ofBitVec5 (w.extractLsb' 7 5)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold extEncVSetvli
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5]
  have hpad :
      0x57 + (w.extractLsb' 7 5).toNat * 128 + 0x7 * 4096 +
      (w.extractLsb' 15 5).toNat * 32768 + (w.extractLsb' 20 11).toNat * 1048576 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 11).toNat * 1048576 := by
    rw [hop, hf3]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at hb31 ⊢
  have hw := w.isLt
  have hlt31 : w.toNat < 2147483648 := by
    have hmod : w.toNat / 2147483648 % 2 = w.toNat / 2147483648 :=
      nat_div_mod_lt w.toNat 2147483648 2 (by omega)
    have hdiv0 : w.toNat / 2147483648 = 0 := by omega
    have := Nat.div_add_mod w.toNat 2147483648
    omega
  have s4 := nat_div_mod_lt w.toNat 1048576 2048 (by omega)
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 2048 * 1048576 = w.toNat := by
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

private theorem reconstruct_extEncVMem (w : InstWord) (op : BitVec 7)
    (hop : (w.extractLsb' 0 7).toNat = op.toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x7)
    (hlumop : (w.extractLsb' 20 5).toNat = 0)
    (hhi6 : (w.extractLsb' 26 6).toNat = 0) :
    extEncVMem ((w.extractLsb' 25 1).toNat == 1)
      (Reg.ofBitVec5 (w.extractLsb' 15 5))
      (w.extractLsb' 7 5) op = w := by
  apply BitVec.eq_of_toNat_eq
  unfold extEncVMem
  rw [BitVec.toNat_ofNat, Reg.toBitVec5_ofBitVec5,
      ext_bit1_nat_eq_ite (w.extractLsb' 25 1).isLt]
  have hzero :
      op.toNat + (w.extractLsb' 7 5).toNat * 128 +
      0x7 * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 25 1).toNat * 33554432 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 5).toNat * 1048576 + (w.extractLsb' 25 1).toNat * 33554432 +
      (w.extractLsb' 26 6).toNat * 67108864 := by
    rw [hop, hf3, hlumop, hhi6]; omega
  rw [hzero]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact ext_nat_reassemble_OPV w.toNat w.isLt

private theorem reconstruct_extEncOPV (w : InstWord) (f6 : BitVec 6) (vm : Bool)
    (vs2Bits vs1Bits : BitVec 5) (f3 : BitVec 3) (vdBits : BitVec 5)
    (hop : (w.extractLsb' 0 7).toNat = 0x57)
    (hvd : vdBits.toNat = (w.extractLsb' 7 5).toNat)
    (hf3 : (w.extractLsb' 12 3).toNat = f3.toNat)
    (hvs1 : vs1Bits.toNat = (w.extractLsb' 15 5).toNat)
    (hvs2 : vs2Bits.toNat = (w.extractLsb' 20 5).toNat)
    (hvm : (if vm then 1 else 0) = (w.extractLsb' 25 1).toNat)
    (hf6 : (w.extractLsb' 26 6).toNat = f6.toNat) :
    extEncOPV f6 vm vs2Bits vs1Bits f3 vdBits = w := by
  apply BitVec.eq_of_toNat_eq
  unfold extEncOPV
  rw [BitVec.toNat_ofNat]
  have hpad :
      0x57 + vdBits.toNat * 128 + f3.toNat * 4096 + vs1Bits.toNat * 32768 +
      vs2Bits.toNat * 1048576 + (if vm then 1 else 0) * 33554432 + f6.toNat * 67108864 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 5).toNat * 1048576 + (w.extractLsb' 25 1).toNat * 33554432 +
      (w.extractLsb' 26 6).toNat * 67108864 := by
    rw [hop, hvd, hf3, hvs1, hvs2, hvm, hf6]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact ext_nat_reassemble_OPV w.toNat w.isLt

private theorem reconstruct_extEncAmo (w : InstWord) (f5 : BitVec 5) (rs2 : Reg)
    (hop : (w.extractLsb' 0 7).toNat = 0x2f)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x3)
    (hrs2 : (Reg.toBitVec5 rs2).toNat = (w.extractLsb' 20 5).toNat)
    (hf5 : (w.extractLsb' 27 5).toNat = f5.toNat) :
    extEncAmo f5 ((w.extractLsb' 26 1).toNat == 1) ((w.extractLsb' 25 1).toNat == 1)
      rs2 (Reg.ofBitVec5 (w.extractLsb' 15 5)) (Reg.ofBitVec5 (w.extractLsb' 7 5)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold extEncAmo encR
  have hop2f : (0x2f#7 : BitVec 7).toNat = 0x2f := rfl
  have hf3_3 : (0x3#3 : BitVec 3).toNat = 0x3 := rfl
  rw [BitVec.toNat_ofNat, ext_packAmoF7_toNat, Reg.toBitVec5_ofBitVec5, Reg.toBitVec5_ofBitVec5,
      hrs2, hop2f, hf3_3,
      ext_bit1_nat_eq_ite (w.extractLsb' 25 1).isLt,
      ext_bit1_nat_eq_ite2 (w.extractLsb' 26 1).isLt]
  have hpad :
      0x2f + (w.extractLsb' 7 5).toNat * 128 + 0x3 * 4096 +
      (w.extractLsb' 15 5).toNat * 32768 + (w.extractLsb' 20 5).toNat * 1048576 +
      ((w.extractLsb' 25 1).toNat + (w.extractLsb' 26 1).toNat * 2 + f5.toNat * 4) * 33554432 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 5).toNat * 1048576 +
      ((w.extractLsb' 25 1).toNat + (w.extractLsb' 26 1).toNat * 2 +
       (w.extractLsb' 27 5).toNat * 4) * 33554432 := by
    rw [hop, hf3, hf5]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  exact ext_nat_reassemble_Amo w.toNat w.isLt

private theorem reconstruct_extEncFence (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x0f)
    (hrd : (w.extractLsb' 7 5).toNat = 0)
    (hf3 : (w.extractLsb' 12 3).toNat = 0)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hfm : (w.extractLsb' 28 4).toNat = 0) :
    extEncFence (w.extractLsb' 24 4) (w.extractLsb' 20 4) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold extEncFence
  rw [BitVec.toNat_ofNat]
  have hpad :
      0x0f + (w.extractLsb' 20 4).toNat * 1048576 + (w.extractLsb' 24 4).toNat * 16777216 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 4).toNat * 1048576 + (w.extractLsb' 24 4).toNat * 16777216 +
      (w.extractLsb' 28 4).toNat * 268435456 := by
    rw [hop, hrd, hf3, hrs1, hfm]; omega
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s6 := nat_div_mod_lt w.toNat 268435456 16 (by omega)
  have s5 := nat_split_step w.toNat 16777216 16
  have s4 := nat_split_step w.toNat 1048576 16
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
      w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 % 16 * 268435456 = w.toNat := by
    rw [s6]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 * 268435456
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          (w.toNat / 16777216 % 16 + w.toNat / (16777216 * 16) * 16) * 16777216 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 16 + w.toNat / (1048576 * 16) * 16) * 1048576 := by rw [s5]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_extEncFenceTso (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x0f)
    (hrd : (w.extractLsb' 7 5).toNat = 0)
    (hf3 : (w.extractLsb' 12 3).toNat = 0)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hpred : (w.extractLsb' 24 4).toNat = 0x3)
    (hsucc : (w.extractLsb' 20 4).toNat = 0x3)
    (hfm : (w.extractLsb' 28 4).toNat = 0x8) :
    extEncFenceTso = w := by
  apply BitVec.eq_of_toNat_eq
  have henc : extEncFenceTso.toNat =
      (0x0f + 0x3 * 1048576 + 0x3 * 16777216 + 0x8 * 268435456) % 2 ^ 32 := rfl
  rw [henc]
  have hpad :
      0x0f + 0x3 * 1048576 + 0x3 * 16777216 + 0x8 * 268435456 =
      (w.extractLsb' 0 7).toNat + (w.extractLsb' 7 5).toNat * 128 +
      (w.extractLsb' 12 3).toNat * 4096 + (w.extractLsb' 15 5).toNat * 32768 +
      (w.extractLsb' 20 4).toNat * 1048576 + (w.extractLsb' 24 4).toNat * 16777216 +
      (w.extractLsb' 28 4).toNat * 268435456 := by
    rw [hop, hrd, hf3, hrs1, hsucc, hpred, hfm]
  rw [hpad]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have s6 := nat_div_mod_lt w.toNat 268435456 16 (by omega)
  have s5 := nat_split_step w.toNat 16777216 16
  have s4 := nat_split_step w.toNat 1048576 16
  have s3 := nat_split_step w.toNat 32768 32
  have s2 := nat_split_step w.toNat 4096 8
  have s1 := nat_split_step w.toNat 128 32
  have s0 : w.toNat / 1 % 128 + w.toNat / 128 * 128 = w.toNat := by
    rw [Nat.div_one, Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod w.toNat 128
  have hsum :
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
      w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
      w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 % 16 * 268435456 = w.toNat := by
    rw [s6]
    calc
      w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          w.toNat / 16777216 % 16 * 16777216 + w.toNat / 268435456 * 268435456
        = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 + w.toNat / 1048576 % 16 * 1048576 +
          (w.toNat / 16777216 % 16 + w.toNat / (16777216 * 16) * 16) * 16777216 := by omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          w.toNat / 32768 % 32 * 32768 +
          (w.toNat / 1048576 % 16 + w.toNat / (1048576 * 16) * 16) * 1048576 := by rw [s5]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 + w.toNat / 4096 % 8 * 4096 +
          (w.toNat / 32768 % 32 + w.toNat / (32768 * 32) * 32) * 32768 := by rw [s4]; omega
      _ = w.toNat / 1 % 128 + w.toNat / 128 % 32 * 128 +
          (w.toNat / 4096 % 8 + w.toNat / (4096 * 8) * 8) * 4096 := by rw [s3]; omega
      _ = w.toNat / 1 % 128 + (w.toNat / 128 % 32 + w.toNat / (128 * 32) * 32) * 128 := by
          rw [s2]; omega
      _ = w.toNat := by rw [s1]; exact s0
  rw [hsum, Nat.mod_eq_of_lt hw]

private theorem reconstruct_extEncSeed (w : InstWord)
    (hop : (w.extractLsb' 0 7).toNat = 0x73)
    (hf3 : (w.extractLsb' 12 3).toNat = 0x1)
    (hrs1 : (w.extractLsb' 15 5).toNat = 0)
    (hcsr : (w.extractLsb' 20 12).toNat = 0x015) :
    extEncSeed (Reg.ofBitVec5 (w.extractLsb' 7 5)) = w := by
  have hrs1Eq : Reg.x0 = Reg.ofBitVec5 (w.extractLsb' 15 5) := by
    have hbv : (0#5 : BitVec 5) = w.extractLsb' 15 5 := BitVec.eq_of_toNat_eq hrs1.symm
    rw [← hbv]; rfl
  unfold extEncSeed
  rw [hrs1Eq]
  exact reconstruct_extEncI w 0x015#12 0x1#3 0x73#7 hop hf3 hcsr

private theorem encodeExt_decodeExtOp57 {w : InstWord} {e : ExtInstr}
    (hop : (w.extractLsb' 0 7).toNat = 0x57) (h : decodeExtOp57 w = some e) :
    encodeExt e = w := by
  revert h
  unfold decodeExtOp57; dsimp only
  apply ext_of_ite_nat (fun hf3 => by
    apply ext_of_ite_nat (fun hb31 h => by
      cases h; exact reconstruct_extEncVSetvli w hop hf3 hb31)
    intro h; cases h)
  apply ext_of_ite_nat (fun hf3 => by
    apply ext_of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_extEncOPV w 0x00#6 _ _ _ 0x0#3 _ hop rfl hf3 rfl rfl
        (ext_bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    apply ext_of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_extEncOPV w 0x02#6 _ _ _ 0x0#3 _ hop rfl hf3 rfl rfl
        (ext_bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    intro h; cases h)
  apply ext_of_ite_nat (fun hf3 => by
    apply ext_of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_extEncOPV w 0x25#6 _ _ _ 0x2#3 _ hop rfl hf3 rfl rfl
        (ext_bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    apply ext_of_ite_nat (fun hf6 h => by
      cases h
      exact reconstruct_extEncOPV w 0x00#6 _ _ _ 0x2#3 _ hop rfl hf3 rfl rfl
        (ext_bit1_nat_eq_ite (w.extractLsb' 25 1).isLt) hf6)
    apply ext_of_ite_nat (fun hf6 => by
      apply ext_of_ite_nat (fun hvm => by
        apply ext_of_ite_nat (fun hvs1 h => by
          cases h
          exact reconstruct_extEncOPV w 0x10#6 true _ 0x00#5 0x2#3 _ hop
            (by rw [Reg.toBitVec5_ofBitVec5]) hf3
            (by simpa using hvs1.symm) rfl (by simpa using hvm.symm) hf6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hf3 => by
    apply ext_of_ite_nat (fun hf6 => by
      apply ext_of_ite_nat (fun hvm => by
        apply ext_of_ite_nat (fun hvs2 h => by
          cases h
          exact reconstruct_extEncOPV w 0x17#6 true 0x00#5 _ 0x4#3 _ hop
            rfl hf3 (by rw [Reg.toBitVec5_ofBitVec5])
            (by simpa using hvs2.symm) (by simpa using hvm.symm) hf6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hf3 => by
    apply ext_of_ite_nat (fun hf6 => by
      apply ext_of_ite_nat (fun hvm => by
        apply ext_of_ite_nat (fun hvs2 h => by
          cases h
          exact reconstruct_extEncOPV w 0x17#6 true 0x00#5 _ 0x3#3 _ hop
            rfl hf3 rfl (by simpa using hvs2.symm) (by simpa using hvm.symm) hf6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  intro h; cases h

private theorem encodeExt_decodeExtOp2f {w : InstWord} {e : ExtInstr}
    (hop : (w.extractLsb' 0 7).toNat = 0x2f) (h : decodeExtOp2f w = some e) :
    encodeExt e = w := by
  revert h
  unfold decodeExtOp2f; dsimp only
  apply ext_of_ite_nat (fun hf3 => by
    apply ext_of_ite_nat (fun hf5 => by
      apply ext_of_ite_nat (fun hrs2 h => by
        cases h
        exact reconstruct_extEncAmo w 0x02#5 .x0 hop hf3 (by change 0 = _; exact hrs2.symm) hf5)
      intro h; cases h)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x03#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x01#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x00#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x0c#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x08#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x04#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x18#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    apply ext_of_ite_nat (fun hf5 h => by
      cases h; exact reconstruct_extEncAmo w 0x1c#5 _ hop hf3 (by rw [Reg.toBitVec5_ofBitVec5]) hf5)
    intro h; cases h)
  intro h; cases h

/-- Converse round-trip theorem for ALL 27 extension instructions: every 32-bit machine word
    accepted by `decodeExt` re-encodes bit-for-bit identically, proving `decodeExt` has zero
    reserved or ignored bit holes. -/
theorem encodeExt_decodeExt {w : InstWord} {e : ExtInstr} (h : decodeExt w = some e) :
    encodeExt e = w := by
  revert h
  unfold decodeExt; dsimp only
  apply ext_of_ite_nat (fun hop => by
    apply ext_of_ite_nat (fun hf3 => by
      apply ext_of_ite_nat (fun hf12 h => by cases h; exact reconstruct_extEncI w 0x600#12 0x1#3 0x13#7 hop hf3 hf12)
      apply ext_of_ite_nat (fun hf12 h => by cases h; exact reconstruct_extEncI w 0x601#12 0x1#3 0x13#7 hop hf3 hf12)
      apply ext_of_ite_nat (fun hf12 h => by cases h; exact reconstruct_extEncI w 0x602#12 0x1#3 0x13#7 hop hf3 hf12)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hop => by
    apply ext_of_ite_nat (fun hf7 => by
      apply ext_of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w 0x05#7 0x5#3 0x33#7 hop hf3 hf7)
      apply ext_of_ite_nat (fun hf3 h => by cases h; exact reconstruct_encR w 0x05#7 0x7#3 0x33#7 hop hf3 hf7)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hop h => encodeExt_decodeExtOp57 hop h)
  apply ext_of_ite_nat (fun hop => by
    apply ext_of_ite_nat (fun hf3 => by
      apply ext_of_ite_nat (fun hlumop => by
        apply ext_of_ite_nat (fun hhi6 h => by
          cases h; exact reconstruct_extEncVMem w 0x07#7 hop hf3 hlumop hhi6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hop => by
    apply ext_of_ite_nat (fun hf3 => by
      apply ext_of_ite_nat (fun hsumop => by
        apply ext_of_ite_nat (fun hhi6 h => by
          cases h; exact reconstruct_extEncVMem w 0x27#7 hop hf3 hsumop hhi6)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hop h => encodeExt_decodeExtOp2f hop h)
  apply ext_of_ite_nat (fun hop => by
    apply ext_of_ite_nat (fun hrd => by
      apply ext_of_ite_nat (fun hf3 => by
        apply ext_of_ite_nat (fun hrs1 => by
          apply ext_of_ite_nat (fun hfm h => by
            cases h; exact reconstruct_extEncFence w hop hrd hf3 hrs1 hfm)
          apply ext_of_ite_nat (fun hfm => by
            apply ext_of_ite_nat (fun hpred => by
              apply ext_of_ite_nat (fun hsucc h => by
                cases h; exact reconstruct_extEncFenceTso w hop hrd hf3 hrs1 hpred hsucc hfm)
              intro h; cases h)
            intro h; cases h)
          intro h; cases h)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  apply ext_of_ite_nat (fun hop => by
    apply ext_of_ite_nat (fun hf3 => by
      apply ext_of_ite_nat (fun hrs1 => by
        apply ext_of_ite_nat (fun hcsr h => by
          cases h; exact reconstruct_extEncSeed w hop hf3 hrs1 hcsr)
        intro h; cases h)
      intro h; cases h)
    intro h; cases h)
  intro h; cases h

/-- Strict disjointness: no encoded `ExtInstr` decodes as a base `Rv64.Instr`. -/
theorem decode_encodeExt_none (e : ExtInstr) : decode (encodeExt e) = none := by
  cases e with
  | clz rd rs1 =>
    have h := extract_encI 0x600#12 rs1 0x1#3 rd 0x13#7
    unfold encodeExt decode decodeOp13; dsimp only; rw [h.1, h.2.2.1, h.2.2.2.2]; rfl
  | ctz rd rs1 =>
    have h := extract_encI 0x601#12 rs1 0x1#3 rd 0x13#7
    unfold encodeExt decode decodeOp13; dsimp only; rw [h.1, h.2.2.1, h.2.2.2.2]; rfl
  | cpop rd rs1 =>
    have h := extract_encI 0x602#12 rs1 0x1#3 rd 0x13#7
    unfold encodeExt decode decodeOp13; dsimp only; rw [h.1, h.2.2.1, h.2.2.2.2]; rfl
  | minu rd rs1 rs2 =>
    have h := extract_encR 0x05#7 rs2 rs1 0x5#3 rd 0x33#7
    unfold encodeExt decode decodeOp33; dsimp only; rw [h.1, h.2.2.1, h.2.2.2.2.2]; rfl
  | maxu rd rs1 rs2 =>
    have h := extract_encR 0x05#7 rs2 rs1 0x7#3 rd 0x33#7
    unfold encodeExt decode decodeOp33; dsimp only; rw [h.1, h.2.2.1, h.2.2.2.2.2]; rfl
  | vsetvli rd rs1 vtypei =>
    have h := extract_extEncVSetvli vtypei rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vle64 vd rs1 vm =>
    have h := extract_extEncVMem vm rs1 vd 0x07#7
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vse64 vs3 rs1 vm =>
    have h := extract_extEncVMem vm rs1 vs3 0x27#7
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vadd_vv vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x00#6 vm vs2 vs1 0x0#3 vd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vsub_vv vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x02#6 vm vs2 vs1 0x0#3 vd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vmul_vv vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x25#6 vm vs2 vs1 0x2#3 vd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vredsum_vs vd vs2 vs1 vm =>
    have h := extract_extEncOPV 0x00#6 vm vs2 vs1 0x2#3 vd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vmv_x_s rd vs2 =>
    have h := extract_extEncOPV 0x10#6 true vs2 0x00#5 0x2#3 (Reg.toBitVec5 rd)
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vmv_v_x vd rs1 =>
    have h := extract_extEncOPV 0x17#6 true 0x00#5 (Reg.toBitVec5 rs1) 0x4#3 vd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | vmv_v_i vd simm5 =>
    have h := extract_extEncOPV 0x17#6 true 0x00#5 simm5 0x3#3 vd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | lr_d rd rs1 aq rl =>
    have h := extract_extEncAmo 0x02#5 aq rl .x0 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | sc_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x03#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amoswap_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x01#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amoadd_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x00#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amoand_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x0c#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amoor_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x08#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amoxor_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x04#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amominu_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x18#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | amomaxu_d rd rs1 rs2 aq rl =>
    have h := extract_extEncAmo 0x1c#5 aq rl rs2 rs1 rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | fence pred succ =>
    have h := extract_extEncFence pred succ
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl
  | fence_tso =>
    rfl
  | seed rd =>
    have h := extract_extEncSeed rd
    unfold encodeExt decode; dsimp only; rw [h.1]; rfl

/-! ### Pure Bit-Exact Extension Semantics -/

def extClzNatAux (w : Word) : Nat → Nat
  | 0     => 0
  | k + 1 => if w.getLsbD k then 0 else 1 + extClzNatAux w k

def extClzNat (w : Word) : Nat := extClzNatAux w 64
def extClz64 (w : Word) : Word := BitVec.ofNat 64 (extClzNat w)

def extCtzNatAux (w : Word) : Nat → Nat → Nat
  | _, 0     => 0
  | i, n + 1 => if w.getLsbD i then 0 else 1 + extCtzNatAux w (i + 1) n

def extCtzNat (w : Word) : Nat := extCtzNatAux w 0 64
def extCtz64 (w : Word) : Word := BitVec.ofNat 64 (extCtzNat w)

def extCpopNatAux (w : Word) : Nat → Nat
  | 0     => 0
  | k + 1 => extCpopNatAux w k + (if w.getLsbD k then 1 else 0)

def extCpopNat (w : Word) : Nat := extCpopNatAux w 64
def extCpop64 (w : Word) : Word := BitVec.ofNat 64 (extCpopNat w)

def extMinu64 (a b : Word) : Word := if BitVec.ult a b then a else b
def extMaxu64 (a b : Word) : Word := if BitVec.ult a b then b else a

/-- Supported `vtypei` configuration for `VLEN = 128, SEW = 64, LMUL = 1`:
    `vlmul = 0` (`m1`), `vsew = 3` (`e64`), any `vta ∈ {0, 1}` (`tu`/`ta`), any `vma ∈ {0, 1}`
    (`mu`/`ma`), and zero reserved bits `[10:8] = 0` — matching the exact 4 legal `e64,m1`
    encodings `0x018` (`tu,mu`), `0x058` (`ta,mu`), `0x098` (`tu,ma`), and `0x0d8` (`ta,ma`)
    in RVV 1.0 and `qemu-riscv64`! All reserved bits and unsupported SEW/LMUL encodings
    return `false` and set `vill := true`. (Under `ta`/`ma`, leaving inactive/tail lanes
    undisturbed is a valid RVV 1.0 §3.4.3 implementation matching `qemu-riscv64`.) -/
def extIsValidVTypeE64M1 (vtypei : BitVec 11) : Bool :=
  (vtypei.extractLsb' 0 3 == 0#3) &&
  (vtypei.extractLsb' 3 3 == 3#3) &&
  (vtypei.extractLsb' 8 3 == 0#3)

def extIsConfiguredE64M1 (s : MachineState) : Bool :=
  (!s.vill) && extIsValidVTypeE64M1 s.vtype && decide (s.vl ≤ 2)

def extLaneActive (s : MachineState) (vm : Bool) (idx : Nat) : Bool :=
  decide (idx < s.vl) && (vm || (s.vregs 0).1.getLsbD idx)

def extFormatSeedES16 (raw : Word) : Word :=
  formatSeedWord .es16 raw

/-- Execute a single decoded `ExtInstr` (without modifying `cost`).
    Every extension instruction other than `lr_d` conservatively clears `lrReservation`
    per RISC-V A §8.3 (only base RV64I integer computational ops preserve reservations). -/
def execExt (s : MachineState) (e : ExtInstr) : Option MachineState :=
  let pc4 := s.pc + 4#64
  match e with
  -- Zbb (5)
  | .clz rd rs1 =>
    some (((s.setReg rd (extClz64 (s.getReg rs1))).setPC pc4).clearLrReservation)
  | .ctz rd rs1 =>
    some (((s.setReg rd (extCtz64 (s.getReg rs1))).setPC pc4).clearLrReservation)
  | .cpop rd rs1 =>
    some (((s.setReg rd (extCpop64 (s.getReg rs1))).setPC pc4).clearLrReservation)
  | .minu rd rs1 rs2 =>
    some (((s.setReg rd (extMinu64 (s.getReg rs1) (s.getReg rs2))).setPC pc4).clearLrReservation)
  | .maxu rd rs1 rs2 =>
    some (((s.setReg rd (extMaxu64 (s.getReg rs1) (s.getReg rs2))).setPC pc4).clearLrReservation)
  -- RVV 1.0 (10)
  -- Per RVV 1.0 §6.1 & §3.4.3: unsupported `vtypei` (or `vsetvli x0, x0, vtypei`
  -- when `!extIsConfiguredE64M1`) does NOT trap — it advances PC, sets `vill := true`,
  -- `vtype := 0#11`, `vl := 0`, and writes `0#64` to `rd`.
  | .vsetvli rd rs1 vtypei =>
    if !extIsValidVTypeE64M1 vtypei then
      some ((((s.setReg rd 0#64).setVConfig 0#11 0 true).setPC pc4).clearLrReservation)
    else if rs1 ≠ .x0 then
      let newVl := min (s.getReg rs1).toNat 2
      some ((((s.setReg rd (BitVec.ofNat 64 newVl)).setVConfig vtypei newVl false).setPC pc4).clearLrReservation)
    else if rd ≠ .x0 then
      some ((((s.setReg rd 2#64).setVConfig vtypei 2 false).setPC pc4).clearLrReservation)
    else if extIsConfiguredE64M1 s then
      some ((((s.setReg rd (BitVec.ofNat 64 s.vl)).setVConfig vtypei s.vl false).setPC pc4).clearLrReservation)
    else
      some ((((s.setReg rd 0#64).setVConfig 0#11 0 true).setPC pc4).clearLrReservation)
  | .vle64 vd rs1 vm =>
    if !extIsConfiguredE64M1 s then none
    else if !vm && vd == 0#5 then none
    else
      let act0 := extLaneActive s vm 0
      let act1 := extLaneActive s vm 1
      let addr0 := s.getReg rs1
      let addr1 := addr0 + 8#64
      if (act0 && !isValidAlignedAddrIn s.ramEnd addr0 8) || (act1 && !isValidAlignedAddrIn s.ramEnd addr1 8) then
        none
      else
        let old := s.getVReg vd
        let l0 := if act0 then readDword s.mem addr0 else old.1
        let l1 := if act1 then readDword s.mem addr1 else old.2
        some (((s.setVReg vd (l0, l1)).setPC pc4).clearLrReservation)
  | .vse64 vs3 rs1 vm =>
    if !extIsConfiguredE64M1 s then none
    else
      let act0 := extLaneActive s vm 0
      let act1 := extLaneActive s vm 1
      let addr0 := s.getReg rs1
      let addr1 := addr0 + 8#64
      if (act0 && !isValidAlignedAddrIn s.ramEnd addr0 8) || (act1 && !isValidAlignedAddrIn s.ramEnd addr1 8) then
        none
      else
        let src := s.getVReg vs3
        let m1 := if act0 then writeDword s.mem addr0 src.1 else s.mem
        let m2 := if act1 then writeDword m1 addr1 src.2 else m1
        some ((s.setMem m2).setPC pc4)
  | .vadd_vv vd vs2 vs1 vm =>
    if !extIsConfiguredE64M1 s then none
    else if !vm && vd == 0#5 then none
    else
      let a := s.getVReg vs2
      let b := s.getVReg vs1
      let old := s.getVReg vd
      let l0 := if extLaneActive s vm 0 then a.1 + b.1 else old.1
      let l1 := if extLaneActive s vm 1 then a.2 + b.2 else old.2
      some (((s.setVReg vd (l0, l1)).setPC pc4).clearLrReservation)
  | .vsub_vv vd vs2 vs1 vm =>
    if !extIsConfiguredE64M1 s then none
    else if !vm && vd == 0#5 then none
    else
      let a := s.getVReg vs2
      let b := s.getVReg vs1
      let old := s.getVReg vd
      let l0 := if extLaneActive s vm 0 then a.1 - b.1 else old.1
      let l1 := if extLaneActive s vm 1 then a.2 - b.2 else old.2
      some (((s.setVReg vd (l0, l1)).setPC pc4).clearLrReservation)
  | .vmul_vv vd vs2 vs1 vm =>
    if !extIsConfiguredE64M1 s then none
    else if !vm && vd == 0#5 then none
    else
      let a := s.getVReg vs2
      let b := s.getVReg vs1
      let old := s.getVReg vd
      let l0 := if extLaneActive s vm 0 then a.1 * b.1 else old.1
      let l1 := if extLaneActive s vm 1 then a.2 * b.2 else old.2
      some (((s.setVReg vd (l0, l1)).setPC pc4).clearLrReservation)
  | .vredsum_vs vd vs2 vs1 vm =>
    if !extIsConfiguredE64M1 s then none
    else if s.vl == 0 then
      some ((s.setPC pc4).clearLrReservation)
    else
      let init := (s.getVReg vs1).1
      let src := s.getVReg vs2
      let old := s.getVReg vd
      let add0 := if extLaneActive s vm 0 then src.1 else 0#64
      let add1 := if extLaneActive s vm 1 then src.2 else 0#64
      some (((s.setVReg vd (init + add0 + add1, old.2)).setPC pc4).clearLrReservation)
  | .vmv_x_s rd vs2 =>
    if !extIsConfiguredE64M1 s then none
    else
      let val := (s.getVReg vs2).1
      some (((s.setReg rd val).setPC pc4).clearLrReservation)
  | .vmv_v_x vd rs1 =>
    if !extIsConfiguredE64M1 s then none
    else
      let val := s.getReg rs1
      let old := s.getVReg vd
      let l0 := if 0 < s.vl then val else old.1
      let l1 := if 1 < s.vl then val else old.2
      some (((s.setVReg vd (l0, l1)).setPC pc4).clearLrReservation)
  | .vmv_v_i vd simm5 =>
    if !extIsConfiguredE64M1 s then none
    else
      let val := BitVec.signExtend 64 simm5
      let old := s.getVReg vd
      let l0 := if 0 < s.vl then val else old.1
      let l1 := if 1 < s.vl then val else old.2
      some (((s.setVReg vd (l0, l1)).setPC pc4).clearLrReservation)
  -- RV64A + FENCE / FENCE.TSO + Zkr (12)
  | .lr_d rd rs1 _aq _rl =>
    let addr := s.getReg rs1
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let val := readDword s.mem addr
      some { (s.setReg rd val).setPC pc4 with lrReservation := some addr, lrFresh := true }
    else none
  | .sc_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      if s.lrReservation == some addr then
        let mem' := writeDword s.mem addr (s.getReg rs2)
        some (((s.setMem mem').setReg rd 0#64).setPC pc4)
      else
        some { (s.setReg rd 1#64).setPC pc4 with lrReservation := none, lrFresh := false }
    else none
  | .amoswap_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let mem' := writeDword s.mem addr src
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .amoadd_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let mem' := writeDword s.mem addr (old + src)
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .amoand_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let mem' := writeDword s.mem addr (old &&& src)
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .amoor_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let mem' := writeDword s.mem addr (old ||| src)
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .amoxor_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let mem' := writeDword s.mem addr (old ^^^ src)
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .amominu_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let nextVal := if BitVec.ult old src then old else src
      let mem' := writeDword s.mem addr nextVal
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .amomaxu_d rd rs1 rs2 _aq _rl =>
    let addr := s.getReg rs1
    let src := s.getReg rs2
    if isValidAlignedAddrIn s.ramEnd addr 8 then
      let old := readDword s.mem addr
      let nextVal := if BitVec.ult old src then src else old
      let mem' := writeDword s.mem addr nextVal
      some (((s.setMem mem').setReg rd old).setPC pc4)
    else none
  | .fence _pred _succ =>
    some ((s.setPC pc4).clearLrReservation)
  | .fence_tso =>
    some ((s.setPC pc4).clearLrReservation)
  | .seed rd =>
    -- Per RISC-V Zicsr §9.1: when `rd = x0`, CSR read side-effects are suppressed
    -- (`entropyIdx` MUST NOT increment); reservation is conservatively cleared per A §8.3.
    if rd == .x0 then
      some ((s.setPC pc4).clearLrReservation)
    else
      let val := formatSeedWord (s.seedOpstTape s.entropyIdx) (s.entropyTape s.entropyIdx)
      some { ((s.setReg rd val).setPC pc4).clearLrReservation with entropyIdx := s.entropyIdx + 1 }

/-- Single architectural step: fetch raw 32-bit word at `s.pc`, decode as base RV64IM
    or (when base `decode` returns `none`) as an extension instruction (`Zbb`, `RVV 1.0`,
    `A`/`FENCE`/`Zkr`), execute, and accumulate `CostVec` on `s.cost`. -/
def step (s : MachineState) : Option MachineState :=
  match s.code s.pc with
  | none => none
  | some word =>
    match decode word with
    | some instr =>
      match execInstr s instr with
      | none => none
      | some s' => some (s'.addCost (instrCost instr))
    | none =>
      match decodeExt word with
      | none => none
      | some ext =>
        match execExt s ext with
        | none => none
        | some s' => some (s'.addCost (instrCostExt ext))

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

theorem execExt_cost {s s' : MachineState} {e : ExtInstr} (h : execExt s e = some s') :
    s'.cost = s.cost := by
  cases e <;> simp only [execExt] at h
  all_goals
    repeat (any_goals split at h)
    all_goals
      cases h <;> simp

theorem execExt_code {s s' : MachineState} {e : ExtInstr} (h : execExt s e = some s') :
    s'.code = s.code := by
  cases e <;> simp only [execExt] at h
  all_goals
    repeat (any_goals split at h)
    all_goals
      cases h <;> simp

theorem execInstr_ramEnd {s s' : MachineState} {i : Instr} (h : execInstr s i = some s') :
    s'.ramEnd = s.ramEnd := by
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

theorem execExt_ramEnd {s s' : MachineState} {e : ExtInstr} (h : execExt s e = some s') :
    s'.ramEnd = s.ramEnd := by
  cases e <;> simp only [execExt] at h
  all_goals
    repeat (any_goals split at h)
    all_goals
      cases h <;> simp

theorem step_cost {s s' : MachineState} (h : step s = some s') :
    ∃ i, s'.cost = s.cost + instrCost i := by
  unfold step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        exact ⟨i, by simp [execInstr_cost he]⟩
    | none =>
      simp only [hd] at h
      cases hx : decodeExt w with
      | none => simp [hx] at h
      | some e =>
        simp only [hx] at h
        cases he : execExt s e with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          obtain ⟨i, hi⟩ := instrCostExt_exists_base e
          exact ⟨i, by rw [MachineState.cost_addCost, execExt_cost he, hi]⟩

theorem step_code {s s' : MachineState} (h : step s = some s') : s'.code = s.code := by
  unfold step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [execInstr_code he]
    | none =>
      simp only [hd] at h
      cases hx : decodeExt w with
      | none => simp [hx] at h
      | some e =>
        simp only [hx] at h
        cases he : execExt s e with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [execExt_code he]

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

theorem step_ramEnd {s s' : MachineState} (h : step s = some s') : s'.ramEnd = s.ramEnd := by
  unfold step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 =>
        simp only [he, Option.some.injEq] at h
        subst h
        simp [execInstr_ramEnd he]
    | none =>
      simp only [hd] at h
      cases hx : decodeExt w with
      | none => simp [hx] at h
      | some e =>
        simp only [hx] at h
        cases he : execExt s e with
        | none => simp [he] at h
        | some s1 =>
          simp only [he, Option.some.injEq] at h
          subst h
          simp [execExt_ramEnd he]

/-- Configured RAM upper bound `ramEnd` is invariant across any multi-step execution. -/
theorem stepN_ramEnd {n : Nat} {s s' : MachineState} (h : stepN n s = some s') :
    s'.ramEnd = s.ramEnd := by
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
      rw [ih h, step_ramEnd hs]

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

/-- Every architectural `step` unconditionally leaves `lrFresh = false`. -/
theorem step_lrFresh_false {s s' : MachineState} (h : step s = some s') :
    s'.lrFresh = false := by
  unfold step at h
  cases hw : s.code s.pc with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    cases hd : decode w with
    | some i =>
      simp only [hd] at h
      cases he : execInstr s i with
      | none => simp [he] at h
      | some s1 => simp only [he, Option.some.injEq] at h; subst h; rfl
    | none =>
      simp only [hd] at h
      cases hx : decodeExt w with
      | none => simp [hx] at h
      | some e =>
        simp only [hx] at h
        cases he : execExt s e with
        | none => simp [he] at h
        | some s1 => simp only [he, Option.some.injEq] at h; subst h; rfl

theorem step_LD_in (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (haddr : isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    step s = some (((s.setReg rd (readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.LD rd rs1 imm) h trivial]
  simp [execInstr, instrCost, haddr]

theorem step_SD_in (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (haddr : isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    step s = some (((s.setMem (writeDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mem := 1 }) := by
  rw [step_encode s (.SD rs1 rs2 imm) h trivial]
  simp [execInstr, instrCost, haddr]

theorem step_LD (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    step s = some (((s.setReg rd (readDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm))).setPC (s.pc + 4#64)).addCost { mem := 1 }) :=
  step_LD_in s rd rs1 imm h (isValidAlignedAddr_implies_in haddr)

theorem step_SD (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    step s = some (((s.setMem (writeDword s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost { mem := 1 }) :=
  step_SD_in s rs1 rs2 imm h (isValidAlignedAddr_implies_in haddr)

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

/-! ## Per-Instruction Extension `step_*` Rewrite Lemmas -/

theorem step_decodeExt (s : MachineState) (w : InstWord) (e : ExtInstr)
    (hfetch : s.code s.pc = some w) (hbase : decode w = none) (hdec : decodeExt w = some e) :
    step s = (execExt s e).map (fun s' => s'.addCost (instrCostExt e)) := by
  unfold step
  rw [hfetch]
  dsimp only
  rw [hbase]
  dsimp only
  rw [hdec]
  dsimp only
  cases execExt s e <;> rfl

theorem step_encodeExt (s : MachineState) (e : ExtInstr)
    (hfetch : s.code s.pc = some (encodeExt e)) :
    step s = (execExt s e).map (fun s' => s'.addCost (instrCostExt e)) :=
  step_decodeExt s (encodeExt e) e hfetch (decode_encodeExt_none e) (decodeExt_encodeExt e)

theorem step_CLZ (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeExt (.clz rd rs1))) :
    step s = some ((((s.setReg rd (extClz64 (s.getReg rs1))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.clz rd rs1) h]; rfl

theorem step_CTZ (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeExt (.ctz rd rs1))) :
    step s = some ((((s.setReg rd (extCtz64 (s.getReg rs1))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.ctz rd rs1) h]; rfl

theorem step_CPOP (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeExt (.cpop rd rs1))) :
    step s = some ((((s.setReg rd (extCpop64 (s.getReg rs1))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.cpop rd rs1) h]; rfl

theorem step_MINU (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encodeExt (.minu rd rs1 rs2))) :
    step s = some ((((s.setReg rd (extMinu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.minu rd rs1 rs2) h]; rfl

theorem step_MAXU (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encodeExt (.maxu rd rs1 rs2))) :
    step s = some ((((s.setReg rd (extMaxu64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.maxu rd rs1 rs2) h]; rfl

theorem step_VSETVLI_rs1 (s : MachineState) (rd rs1 : Reg) (vtypei : BitVec 11)
    (h : s.code s.pc = some (encodeExt (.vsetvli rd rs1 vtypei)))
    (hvt : extIsValidVTypeE64M1 vtypei = true) (hrs1 : rs1 ≠ .x0) :
    let newVl := min (s.getReg rs1).toNat 2
    step s = some (((((s.setReg rd (BitVec.ofNat 64 newVl)).setVConfig vtypei newVl false).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vsetvli rd rs1 vtypei) h]
  simp [execExt, instrCostExt, hvt, hrs1]

theorem step_VSETVLI_vlmax (s : MachineState) (rd : Reg) (vtypei : BitVec 11)
    (h : s.code s.pc = some (encodeExt (.vsetvli rd .x0 vtypei)))
    (hvt : extIsValidVTypeE64M1 vtypei = true) (hrd : rd ≠ .x0) :
    step s = some (((((s.setReg rd 2#64).setVConfig vtypei 2 false).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vsetvli rd .x0 vtypei) h]
  simp [execExt, instrCostExt, hvt, hrd]

theorem step_VSETVLI_invalid (s : MachineState) (rd rs1 : Reg) (vtypei : BitVec 11)
    (h : s.code s.pc = some (encodeExt (.vsetvli rd rs1 vtypei)))
    (hvt : extIsValidVTypeE64M1 vtypei = false) :
    step s = some (((((s.setReg rd 0#64).setVConfig 0#11 0 true).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vsetvli rd rs1 vtypei) h]
  simp [execExt, instrCostExt, hvt]

theorem step_VSETVLI_x0_x0_unconfigured (s : MachineState) (vtypei : BitVec 11)
    (h : s.code s.pc = some (encodeExt (.vsetvli .x0 .x0 vtypei)))
    (hcfg : extIsConfiguredE64M1 s = false) :
    step s = some (((((s.setReg .x0 0#64).setVConfig 0#11 0 true).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vsetvli .x0 .x0 vtypei) h]
  cases hvt : extIsValidVTypeE64M1 vtypei <;> simp [execExt, instrCostExt, hvt, hcfg]

theorem step_VLE64_unmasked_in (s : MachineState) (vd : BitVec 5) (rs1 : Reg)
    (h : s.code s.pc = some (encodeExt (.vle64 vd rs1 true)))
    (hcfg : extIsConfiguredE64M1 s = true)
    (ha0 : 0 < s.vl → isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 = true)
    (ha1 : 1 < s.vl → isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + 8#64) 8 = true) :
    let old := s.getVReg vd
    let l0 := if 0 < s.vl then readDword s.mem (s.getReg rs1) else old.1
    let l1 := if 1 < s.vl then readDword s.mem (s.getReg rs1 + 8#64) else old.2
    step s = some ((((s.setVReg vd (l0, l1)).setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 }) := by
  rw [step_encodeExt s (.vle64 vd rs1 true) h]
  have hbad0 : (extLaneActive s true 0 && !isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8) = false := by
    unfold extLaneActive
    by_cases h0 : 0 < s.vl
    · simp [h0, ha0 h0]
    · simp [h0]
  have hbad1 : (extLaneActive s true 1 && !isValidAlignedAddrIn s.ramEnd (s.getReg rs1 + 8#64) 8) = false := by
    unfold extLaneActive
    by_cases h1 : 1 < s.vl
    · simp [h1, ha1 h1]
    · simp [h1]
  simp only [execExt, instrCostExt, hcfg, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hbad0, hbad1, Bool.or_self, Option.map_some]
  simp [extLaneActive]

theorem step_VLE64_unmasked (s : MachineState) (vd : BitVec 5) (rs1 : Reg)
    (h : s.code s.pc = some (encodeExt (.vle64 vd rs1 true)))
    (hcfg : extIsConfiguredE64M1 s = true)
    (ha0 : 0 < s.vl → isValidAlignedAddr (s.getReg rs1) 8 = true)
    (ha1 : 1 < s.vl → isValidAlignedAddr (s.getReg rs1 + 8#64) 8 = true) :
    let old := s.getVReg vd
    let l0 := if 0 < s.vl then readDword s.mem (s.getReg rs1) else old.1
    let l1 := if 1 < s.vl then readDword s.mem (s.getReg rs1 + 8#64) else old.2
    step s = some ((((s.setVReg vd (l0, l1)).setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 }) :=
  step_VLE64_unmasked_in s vd rs1 h hcfg
    (fun h0 => isValidAlignedAddr_implies_in (ha0 h0))
    (fun h1 => isValidAlignedAddr_implies_in (ha1 h1))

theorem step_VADD_VV_unmasked (s : MachineState) (vd vs2 vs1 : BitVec 5)
    (h : s.code s.pc = some (encodeExt (.vadd_vv vd vs2 vs1 true)))
    (hcfg : extIsConfiguredE64M1 s = true) :
    let a := s.getVReg vs2
    let b := s.getVReg vs1
    let old := s.getVReg vd
    let l0 := if 0 < s.vl then a.1 + b.1 else old.1
    let l1 := if 1 < s.vl then a.2 + b.2 else old.2
    step s = some ((((s.setVReg vd (l0, l1)).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vadd_vv vd vs2 vs1 true) h]
  simp [execExt, instrCostExt, hcfg, extLaneActive]

theorem step_VMUL_VV_unmasked (s : MachineState) (vd vs2 vs1 : BitVec 5)
    (h : s.code s.pc = some (encodeExt (.vmul_vv vd vs2 vs1 true)))
    (hcfg : extIsConfiguredE64M1 s = true) :
    let a := s.getVReg vs2
    let b := s.getVReg vs1
    let old := s.getVReg vd
    let l0 := if 0 < s.vl then a.1 * b.1 else old.1
    let l1 := if 1 < s.vl then a.2 * b.2 else old.2
    step s = some ((((s.setVReg vd (l0, l1)).setPC (s.pc + 4#64)).clearLrReservation).addCost { mulDiv := 1 }) := by
  rw [step_encodeExt s (.vmul_vv vd vs2 vs1 true) h]
  simp [execExt, instrCostExt, hcfg, extLaneActive]

theorem step_VREDSUM_VS_unmasked (s : MachineState) (vd vs2 vs1 : BitVec 5)
    (h : s.code s.pc = some (encodeExt (.vredsum_vs vd vs2 vs1 true)))
    (hcfg : extIsConfiguredE64M1 s = true) (hvl : s.vl ≠ 0) :
    let init := (s.getVReg vs1).1
    let src := s.getVReg vs2
    let old := s.getVReg vd
    let add0 := if 0 < s.vl then src.1 else 0#64
    let add1 := if 1 < s.vl then src.2 else 0#64
    step s = some ((((s.setVReg vd (init + add0 + add1, old.2)).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vredsum_vs vd vs2 vs1 true) h]
  have hbeq : (s.vl == 0) = false := beq_false_of_ne hvl
  simp [execExt, instrCostExt, hcfg, hbeq, extLaneActive]

theorem step_VMV_X_S (s : MachineState) (rd : Reg) (vs2 : BitVec 5)
    (h : s.code s.pc = some (encodeExt (.vmv_x_s rd vs2)))
    (hcfg : extIsConfiguredE64M1 s = true) :
    step s = some ((((s.setReg rd (s.getVReg vs2).1).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vmv_x_s rd vs2) h]
  simp [execExt, instrCostExt, hcfg]

theorem step_VMV_V_I (s : MachineState) (vd simm5 : BitVec 5)
    (h : s.code s.pc = some (encodeExt (.vmv_v_i vd simm5)))
    (hcfg : extIsConfiguredE64M1 s = true) :
    let val := BitVec.signExtend 64 simm5
    let old := s.getVReg vd
    let l0 := if 0 < s.vl then val else old.1
    let l1 := if 1 < s.vl then val else old.2
    step s = some ((((s.setVReg vd (l0, l1)).setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.vmv_v_i vd simm5) h]
  simp [execExt, instrCostExt, hcfg]

theorem step_FENCE (s : MachineState) (pred succ : BitVec 4)
    (h : s.code s.pc = some (encodeExt (.fence pred succ))) :
    step s = some (((s.setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 }) := by
  rw [step_encodeExt s (.fence pred succ) h]; rfl

theorem step_FENCE_TSO (s : MachineState)
    (h : s.code s.pc = some (encodeExt .fence_tso)) :
    step s = some (((s.setPC (s.pc + 4#64)).clearLrReservation).addCost { mem := 1 }) := by
  rw [step_encodeExt s .fence_tso h]; rfl

theorem step_SEED_x0 (s : MachineState)
    (h : s.code s.pc = some (encodeExt (.seed .x0))) :
    step s = some (((s.setPC (s.pc + 4#64)).clearLrReservation).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.seed .x0) h]; rfl

theorem step_SEED_nonzero (s : MachineState) (rd : Reg) (hrd : rd ≠ .x0)
    (h : s.code s.pc = some (encodeExt (.seed rd))) :
    step s = some (({ ((s.setReg rd (formatSeedWord (s.seedOpstTape s.entropyIdx) (s.entropyTape s.entropyIdx))).setPC (s.pc + 4#64)).clearLrReservation with
      entropyIdx := s.entropyIdx + 1 }).addCost { alu := 1 }) := by
  rw [step_encodeExt s (.seed rd) h]
  have hne : (rd == .x0) = false := by cases rd <;> first | exact absurd rfl hrd | rfl
  simp [execExt, instrCostExt, hne]

/-! ## Conservative LR.D Reservation Invalidation Theorems on `Rv64.step` (Audit-B #4) -/

theorem step_LR_D_sets_lrReservation_in (s : MachineState) (rd rs1 : Reg) (aq rl : Bool)
    (h : s.code s.pc = some (encodeExt (.lr_d rd rs1 aq rl)))
    (haddr : isValidAlignedAddrIn s.ramEnd (s.getReg rs1) 8 = true) :
    ∃ s', step s = some s' ∧ s'.lrReservation = some (s.getReg rs1) ∧ s'.lrFresh = false := by
  rw [step_encodeExt s (.lr_d rd rs1 aq rl) h]
  simp only [execExt, instrCostExt, haddr, ↓reduceIte, Option.map_some]
  exact ⟨_, rfl, rfl, rfl⟩

theorem step_LR_D_sets_lrReservation (s : MachineState) (rd rs1 : Reg) (aq rl : Bool)
    (h : s.code s.pc = some (encodeExt (.lr_d rd rs1 aq rl)))
    (haddr : isValidAlignedAddr (s.getReg rs1) 8 = true) :
    ∃ s', step s = some s' ∧ s'.lrReservation = some (s.getReg rs1) ∧ s'.lrFresh = false :=
  step_LR_D_sets_lrReservation_in s rd rs1 aq rl h (isValidAlignedAddr_implies_in haddr)

theorem step_ADDI_preserves_lrReservation (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.ADDI rd rs1 imm))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = s.lrReservation ∧ s'.lrFresh = false := by
  rw [step_ADDI s rd rs1 imm h]
  exact ⟨_, rfl, by simp [MachineState.addCost], rfl⟩

theorem step_LD_clears_lrReservation (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.lrFresh = false)
    (h : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 8 = true) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_LD s rd rs1 imm h haddr]
  exact ⟨_, rfl, by simp [MachineState.addCost, hf], rfl⟩

theorem step_BEQ_clears_lrReservation (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 13)
    (hf : s.lrFresh = false)
    (h : s.code s.pc = some (encode (.BEQ rs1 rs2 imm))) (hv : imm.toNat % 2 = 0)
    (halign : (s.getReg rs1 == s.getReg rs2) = true →
      isAlignedPC (s.pc + BitVec.signExtend 64 imm) = true) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_BEQ s rs1 rs2 imm h hv halign]
  exact ⟨_, rfl, by simp [MachineState.addCost, hf], rfl⟩

theorem step_FENCE_clears_lrReservation (s : MachineState) (pred succ : BitVec 4)
    (h : s.code s.pc = some (encodeExt (.fence pred succ))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_FENCE s pred succ h]
  exact ⟨_, rfl, rfl, rfl⟩

theorem step_FENCE_TSO_clears_lrReservation (s : MachineState)
    (h : s.code s.pc = some (encodeExt .fence_tso)) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_FENCE_TSO s h]
  exact ⟨_, rfl, rfl, rfl⟩

theorem step_SEED_clears_lrReservation (s : MachineState) (rd : Reg)
    (h : s.code s.pc = some (encodeExt (.seed rd))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  by_cases hrd : rd = .x0
  · subst hrd; rw [step_SEED_x0 s h]; exact ⟨_, rfl, rfl, rfl⟩
  · rw [step_SEED_nonzero s rd hrd h]; exact ⟨_, rfl, rfl, rfl⟩

theorem step_MUL_clears_lrReservation (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.lrFresh = false)
    (h : s.code s.pc = some (encode (.MUL rd rs1 rs2))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_MUL s rd rs1 rs2 h]
  exact ⟨_, rfl, by simp [MachineState.addCost, hf], rfl⟩

theorem step_DIVU_clears_lrReservation (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.lrFresh = false)
    (h : s.code s.pc = some (encode (.DIVU rd rs1 rs2))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_DIVU s rd rs1 rs2 h]
  exact ⟨_, rfl, by simp [MachineState.addCost, hf], rfl⟩

theorem step_REMU_clears_lrReservation (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.lrFresh = false)
    (h : s.code s.pc = some (encode (.REMU rd rs1 rs2))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_REMU s rd rs1 rs2 h]
  exact ⟨_, rfl, by simp [MachineState.addCost, hf], rfl⟩

theorem step_CLZ_clears_lrReservation (s : MachineState) (rd rs1 : Reg)
    (h : s.code s.pc = some (encodeExt (.clz rd rs1))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_CLZ s rd rs1 h]
  exact ⟨_, rfl, rfl, rfl⟩

theorem step_VSETVLI_clears_lrReservation (s : MachineState) (rd rs1 : Reg) (vtypei : BitVec 11)
    (hvt : extIsValidVTypeE64M1 vtypei = true) (hrs1 : rs1 ≠ .x0)
    (h : s.code s.pc = some (encodeExt (.vsetvli rd rs1 vtypei))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_VSETVLI_rs1 s rd rs1 vtypei h hvt hrs1]
  exact ⟨_, rfl, rfl, rfl⟩

theorem step_VADD_VV_clears_lrReservation (s : MachineState) (vd vs2 vs1 : BitVec 5)
    (hcfg : extIsConfiguredE64M1 s = true)
    (h : s.code s.pc = some (encodeExt (.vadd_vv vd vs2 vs1 true))) :
    ∃ s', step s = some s' ∧ s'.lrReservation = none ∧ s'.lrFresh = false := by
  rw [step_VADD_VV_unmasked s vd vs2 vs1 h hcfg]
  exact ⟨_, rfl, rfl, rfl⟩

/-- Universal RISC-V A §8.3 invalidation lemma: EVERY extension instruction other than
    `lr_d` (all 5 Zbb, all 10 RVV, `sc_d`, all 7 `amo*`, `fence`, `fence_tso`, `seed`)
    conservatively clears `lrReservation := none`. -/
theorem execExt_non_lr_clears_lrReservation {s s' : MachineState} {e : ExtInstr}
    (hnotlr : ∀ rd rs1 aq rl, e ≠ .lr_d rd rs1 aq rl)
    (he : execExt s e = some s') :
    s'.lrReservation = none ∧ s'.lrFresh = false := by
  cases e with
  | lr_d rd rs1 aq rl => exact absurd rfl (hnotlr rd rs1 aq rl)
  | _ =>
    simp only [execExt] at he
    repeat (any_goals split at he)
    all_goals (try cases he)
    all_goals simp

/-- Universal RISC-V A §8.3 step-level invalidation for ALL non-base-ALU instructions:
    every base instruction with non-ALU cost (`mem > 0 ∨ branch > 0 ∨ mulDiv > 0`, including
    all loads, stores, branches, jumps, and all 13 RV64M `MUL`/`DIV`/`REM` ops) AND every
    extension instruction other than `lr_d` (all Zbb, RVV, `sc_d`, `amo*`, `fence`, `fence_tso`,
    `seed`) clears `lrReservation := none`. -/
theorem step_non_base_alu_clears_lrReservation {s s' : MachineState} {w : InstWord}
    (hf : s.lrFresh = false)
    (hfetch : s.code s.pc = some w)
    (hstep : step s = some s')
    (hnonAlu :
      (∀ i, decode w = some i →
        (instrCost i).mem > 0 ∨ (instrCost i).branch > 0 ∨ (instrCost i).mulDiv > 0) ∧
      (∀ rd rs1 aq rl, decodeExt w ≠ some (.lr_d rd rs1 aq rl))) :
    s'.lrReservation = none ∧ s'.lrFresh = false := by
  unfold step at hstep
  rw [hfetch] at hstep
  dsimp only at hstep
  cases hd : decode w with
  | some i =>
    rw [hd] at hstep
    dsimp only at hstep
    cases he : execInstr s i with
    | none => simp [he] at hstep
    | some s1 =>
      simp only [he, Option.some.injEq] at hstep
      subst hstep
      have hcost := hnonAlu.1 i hd
      have hlf : s1.lrFresh = false := by
        cases i <;> simp only [execInstr] at he
        all_goals
          first
          | (cases he; simp [hf])
          | (repeat (any_goals split at he)
             all_goals (try cases he)
             all_goals simp [hf])
      refine ⟨?_, rfl⟩
      rcases hcost with hm | hb | hmd
      · exact MachineState.lrReservation_addCost_mem s1 (instrCost i) hlf hm
      · exact MachineState.lrReservation_addCost_branch s1 (instrCost i) hlf hb
      · exact MachineState.lrReservation_addCost_mulDiv s1 (instrCost i) hlf hmd
  | none =>
    rw [hd] at hstep
    dsimp only at hstep
    cases hx : decodeExt w with
    | none => simp [hx] at hstep
    | some e =>
      rw [hx] at hstep
      dsimp only at hstep
      cases he : execExt s e with
      | none => simp [he] at hstep
      | some s1 =>
        simp only [he, Option.some.injEq] at hstep
        subst hstep
        have hnotlr : ∀ rd rs1 aq rl, e ≠ .lr_d rd rs1 aq rl := by
          intro rd rs1 aq rl heq
          subst heq
          exact hnonAlu.2 rd rs1 aq rl hx
        have ⟨hlr, _⟩ := execExt_non_lr_clears_lrReservation hnotlr he
        exact ⟨MachineState.lrReservation_addCost_none s1 (instrCostExt e) hlr, rfl⟩

/-! ## Zkr Entropy-Tape Independence Theorem (`stepN_independent_of_entropy`) -/

/-- True iff raw 32-bit machine word `w` decodes as a Zkr `seed` instruction (`ExtInstr.seed`). -/
def isSeedWord (w : InstWord) : Bool :=
  match decode w with
  | some _ => false
  | none =>
    match decodeExt w with
    | some (.seed _) => true
    | _ => false

/-- Code memory contains no Zkr `seed` instruction at any address. -/
def CodeNoSeed (code : Word → Option InstWord) : Prop :=
  ∀ a w, code a = some w → isSeedWord w = false

/-- A program loaded from a seed-free instruction word list satisfies `CodeNoSeed`. -/
theorem codeNoSeed_loadWords (base : Word) (words : List InstWord)
    (h : ∀ w ∈ words, isSeedWord w = false) :
    CodeNoSeed (loadWords base words) := by
  intro a w hfetch
  unfold loadWords at hfetch
  dsimp only at hfetch
  split at hfetch
  · exact h w (List.mem_of_getElem? hfetch)
  · cases hfetch

/-- Agreement of two `MachineState`s on every non-entropy architectural field
    (GPRs, memory, code, PC, cost, vector registers/config, LR/SC reservation, and `ramEnd`). -/
def SameNonEntropyState (s1 s2 : MachineState) : Prop :=
  s1.regs = s2.regs ∧
  s1.mem = s2.mem ∧
  s1.code = s2.code ∧
  s1.pc = s2.pc ∧
  s1.cost = s2.cost ∧
  s1.vregs = s2.vregs ∧
  s1.vl = s2.vl ∧
  s1.vtype = s2.vtype ∧
  s1.vill = s2.vill ∧
  s1.lrReservation = s2.lrReservation ∧
  s1.lrFresh = s2.lrFresh ∧
  s1.ramEnd = s2.ramEnd

private def withEntropy (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) : MachineState :=
  { s with entropyTape := e, seedOpstTape := o, entropyIdx := idx }

private theorem sameNonEntropy_eq_withEntropy {s1 s2 : MachineState} (h : SameNonEntropyState s1 s2) :
    s2 = withEntropy s1 s2.entropyTape s2.seedOpstTape s2.entropyIdx := by
  cases s1; cases s2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; subst h9; subst h10; subst h11; subst h12
  rfl

private theorem sameNonEntropy_withEntropy (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    SameNonEntropyState s (withEntropy s e o idx) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem withEntropy_getReg (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (r : Reg) :
    (withEntropy s e o idx).getReg r = s.getReg r := rfl

private theorem withEntropy_getVReg (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (v : BitVec 5) :
    (withEntropy s e o idx).getVReg v = s.getVReg v := rfl

private theorem withEntropy_setReg (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (r : Reg) (v : Word) :
    (withEntropy s e o idx).setReg r v = withEntropy (s.setReg r v) e o idx := by
  unfold withEntropy MachineState.setReg; split <;> rfl

private theorem withEntropy_setPC (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (p : Word) :
    (withEntropy s e o idx).setPC p = withEntropy (s.setPC p) e o idx := rfl

private theorem withEntropy_setMem (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (m : Word → BitVec 8) :
    (withEntropy s e o idx).setMem m = withEntropy (s.setMem m) e o idx := rfl

private theorem withEntropy_setVReg (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (v : BitVec 5) (val : Word × Word) :
    (withEntropy s e o idx).setVReg v val = withEntropy (s.setVReg v val) e o idx := rfl

private theorem withEntropy_setVConfig (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (vt : BitVec 11) (vl : Nat) (vill : Bool) :
    (withEntropy s e o idx).setVConfig vt vl vill = withEntropy (s.setVConfig vt vl vill) e o idx := rfl

private theorem withEntropy_clearLr (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).clearLrReservation = withEntropy s.clearLrReservation e o idx := rfl

private theorem withEntropy_mem (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).mem = s.mem := rfl

private theorem withEntropy_pc (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).pc = s.pc := rfl

private theorem withEntropy_code (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).code = s.code := rfl

private theorem withEntropy_vl (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).vl = s.vl := rfl

private theorem withEntropy_lrReservation (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).lrReservation = s.lrReservation := rfl

private theorem withEntropy_ramEnd (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    (withEntropy s e o idx).ramEnd = s.ramEnd := rfl

private theorem withEntropy_addCost (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (c : CostVec) :
    (withEntropy s e o idx).addCost c = withEntropy (s.addCost c) e o idx := rfl

private theorem withEntropy_extIsCfg (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) :
    extIsConfiguredE64M1 (withEntropy s e o idx) = extIsConfiguredE64M1 s := rfl

private theorem withEntropy_extLaneActive (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (vm : Bool) (k : Nat) :
    extLaneActive (withEntropy s e o idx) vm k = extLaneActive s vm k := rfl

private theorem execInstr_withEntropy (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat) (i : Instr) :
    execInstr (withEntropy s e o idx) i =
    (execInstr s i).map (fun t => withEntropy t e o idx) := by
  cases i <;>
    simp only [execInstr, withEntropy_getReg, withEntropy_mem, withEntropy_pc, withEntropy_ramEnd,
      withEntropy_setReg, withEntropy_setPC, withEntropy_setMem] <;>
    (try rfl)
  all_goals
    repeat (any_goals (split <;> simp_all))

private theorem option_map_ite {α β : Type} (c : Prop) [Decidable c] (f : α → β) (a b : Option α) :
    Option.map f (if c then a else b) = if c then Option.map f a else Option.map f b := by
  split <;> rfl

private theorem execExt_withEntropy_nonSeed (s : MachineState) (e : Nat → Word) (o : Nat → SeedOpst) (idx : Nat)
    (ext : ExtInstr) (hnotSeed : ∀ rd, ext ≠ .seed rd) :
    execExt (withEntropy s e o idx) ext =
    (execExt s ext).map (fun t => withEntropy t e o idx) := by
  cases ext with
  | seed rd => exact absurd rfl (hnotSeed rd)
  | _ =>
    simp only [execExt, withEntropy_getReg, withEntropy_getVReg, withEntropy_mem, withEntropy_pc,
      withEntropy_vl, withEntropy_lrReservation, withEntropy_ramEnd, withEntropy_setReg, withEntropy_setPC,
      withEntropy_setMem, withEntropy_setVReg, withEntropy_setVConfig, withEntropy_clearLr,
      withEntropy_extIsCfg, withEntropy_extLaneActive, option_map_ite, Option.map_some, Option.map_none]
    all_goals try rfl
    all_goals simp [withEntropy]

/-- Single-step entropy independence: for any seed-free code, `step` depends only on
    non-entropy architectural state and preserves `SameNonEntropyState`. -/
theorem step_independent_of_entropy {s1 s2 s1' : MachineState}
    (hnoSeed : CodeNoSeed s1.code)
    (h : SameNonEntropyState s1 s2)
    (hstep : step s1 = some s1') :
    ∃ s2', step s2 = some s2' ∧ SameNonEntropyState s1' s2' := by
  have hs2 : s2 = withEntropy s1 s2.entropyTape s2.seedOpstTape s2.entropyIdx :=
    sameNonEntropy_eq_withEntropy h
  rw [hs2]
  generalize s2.entropyTape = e
  generalize s2.seedOpstTape = o
  generalize s2.entropyIdx = idx
  unfold step at hstep ⊢
  rw [withEntropy_code, withEntropy_pc]
  cases hw : s1.code s1.pc with
  | none => simp [hw] at hstep
  | some w =>
    simp only [hw] at hstep ⊢
    cases hd : decode w with
    | some i =>
      simp only [hd] at hstep ⊢
      rw [execInstr_withEntropy]
      cases he : execInstr s1 i with
      | none => simp [he] at hstep
      | some t1 =>
        simp only [he, Option.map_some, Option.some.injEq] at hstep ⊢
        subst hstep
        rw [withEntropy_addCost]
        exact ⟨withEntropy (t1.addCost (instrCost i)) e o idx, rfl, sameNonEntropy_withEntropy _ e o idx⟩
    | none =>
      simp only [hd] at hstep ⊢
      cases hx : decodeExt w with
      | none => simp [hx] at hstep
      | some ext =>
        simp only [hx] at hstep ⊢
        have hnotSeed : ∀ rd, ext ≠ .seed rd := by
          intro rd heq
          subst heq
          have hns := hnoSeed s1.pc w hw
          simp [isSeedWord, hd, hx] at hns
        rw [execExt_withEntropy_nonSeed s1 e o idx ext hnotSeed]
        cases he : execExt s1 ext with
        | none => simp [he] at hstep
        | some t1 =>
          simp only [he, Option.map_some, Option.some.injEq] at hstep ⊢
          subst hstep
          rw [withEntropy_addCost]
          exact ⟨withEntropy (t1.addCost (instrCostExt ext)) e o idx, rfl, sameNonEntropy_withEntropy _ e o idx⟩

/-- Multi-step Zkr entropy independence: for any program containing no `ExtInstr.seed`
    instruction (`CodeNoSeed s.code`), `stepN` produces bit-identical `(regs, mem, pc, cost)`
    (and all other non-entropy state) for ALL `entropyTape` and ALL `seedOpstTape`! -/
theorem stepN_independent_of_entropy {n : Nat} {s s' : MachineState}
    (hnoSeed : CodeNoSeed s.code)
    (hrun : stepN n s = some s')
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    ∃ s2',
      stepN n { s with entropyTape := entropyTape, seedOpstTape := seedOpstTape } = some s2' ∧
      s2'.regs = s'.regs ∧
      s2'.mem = s'.mem ∧
      s2'.pc = s'.pc ∧
      s2'.cost = s'.cost ∧
      SameNonEntropyState s' s2' := by
  have hgen : ∀ (k : Nat) (s1 s2 s1' : MachineState),
      CodeNoSeed s1.code →
      SameNonEntropyState s1 s2 →
      stepN k s1 = some s1' →
      ∃ s2', stepN k s2 = some s2' ∧ SameNonEntropyState s1' s2' := by
    intro k
    induction k with
    | zero =>
      intro s1 s2 s1' _ hsame h0
      simp only [stepN_zero, Option.some.injEq] at h0
      subst h0
      exact ⟨s2, rfl, hsame⟩
    | succ m ih =>
      intro s1 s2 s1' hns hsame hstep
      unfold stepN at hstep
      cases hs1 : step s1 with
      | none => simp [hs1] at hstep
      | some t1 =>
        simp only [hs1] at hstep
        obtain ⟨t2, hs2, htsame⟩ := step_independent_of_entropy hns hsame hs1
        have hns1 : CodeNoSeed t1.code := by rw [step_code hs1]; exact hns
        obtain ⟨s2', hrest, hfin⟩ := ih t1 t2 s1' hns1 htsame hstep
        exact ⟨s2', by rw [stepN_cons m s2 t2 hs2]; exact hrest, hfin⟩
  have hinit : SameNonEntropyState s { s with entropyTape := entropyTape, seedOpstTape := seedOpstTape } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s2', hrun2, hsame⟩ := hgen n s _ s' hnoSeed hinit hrun
  exact ⟨s2', hrun2, hsame.1.symm, hsame.2.1.symm, hsame.2.2.2.1.symm, hsame.2.2.2.2.1.symm, hsame⟩

/-! ## CostVec Dominance for 2-Lane RVV `dot_product` Kernel -/

/-- One 2-element RVV 1.0 `dot_product` inner body (`vle64` a, `vle64` b, `vmul_vv`,
    `vadd_vv`) costs `{ alu := 1, mem := 2, branch := 0, mulDiv := 1 }` (`total = 4`). -/
def vecDotPairCost : CostVec :=
  instrCostExt (.vle64 1#5 .x10 true) +
  instrCostExt (.vle64 2#5 .x11 true) +
  instrCostExt (.vmul_vv 3#5 1#5 2#5 true) +
  instrCostExt (.vadd_vv 4#5 4#5 3#5 true)

/-- Two scalar RV64IM `dot_product` iterations (`LD` a, `LD` b, `MUL`, `ADD` × 2) cost
    `{ alu := 2, mem := 4, branch := 0, mulDiv := 2 }` (`total = 8`). -/
def scalarDotPairCost : CostVec :=
  instrCost (.LD .x5 .x10 0#12) +
  instrCost (.LD .x6 .x11 0#12) +
  instrCost (.MUL .x7 .x5 .x6) +
  instrCost (.ADD .x12 .x12 .x7) +
  instrCost (.LD .x5 .x10 8#12) +
  instrCost (.LD .x6 .x11 8#12) +
  instrCost (.MUL .x7 .x5 .x6) +
  instrCost (.ADD .x12 .x12 .x7)

/-- RVV 1.0 strictly dominates scalar RV64IM on every 2-element `dot_product` chunk:
    component-wise `≤` on all 4 axes and strictly half the total instruction count (`4 < 8`). -/
theorem vecDotPairCost_dominates_scalar :
    vecDotPairCost.le scalarDotPairCost ∧ vecDotPairCost.total < scalarDotPairCost.total := by
  refine ⟨?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · decide

/-- Memory read footprint `(baseAddr, byteCount)` of `i` at state `s`, if `i` is a load. -/
def instrReadFootprint (s : MachineState) (i : Instr) : Option (Word × Nat) :=
  match i with
  | .LB  _ rs1 imm | .LBU _ rs1 imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 1)
  | .LH  _ rs1 imm | .LHU _ rs1 imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 2)
  | .LW  _ rs1 imm | .LWU _ rs1 imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 4)
  | .LD  _ rs1 imm                  => some (s.getReg rs1 + BitVec.signExtend 64 imm, 8)
  | _ => none

/-- Memory write footprint `(baseAddr, byteCount)` of `i` at state `s`, if `i` is a store. -/
def instrWriteFootprint (s : MachineState) (i : Instr) : Option (Word × Nat) :=
  match i with
  | .SB rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 1)
  | .SH rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 2)
  | .SW rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 4)
  | .SD rs1 _ imm => some (s.getReg rs1 + BitVec.signExtend 64 imm, 8)
  | _ => none

end WrelaCore.Isa.Rv64
