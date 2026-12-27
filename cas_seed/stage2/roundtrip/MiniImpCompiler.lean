import WrelaCore.Isa.Rv64
import WrelaCore.Constitution.Bridge
import WrelaCore.Grammar

-- Proof library only: do not emit native recursion or constructor-index helpers.
set_option genCtorIdx false
set_option backward.linearNoConfusionType false
noncomputable section

namespace MiniImpCompiler

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def RT_CODE_BASE  : Word := 0x80002000#64
def RT_RAM_END    : Word := 0x60400000#64
def RT_INIT_SP    : Word := 0x603ffff0#64
def RT_DATA_BYTES : Nat  := 0x20000000
def RT_DATA_WORDS : Nat  := 0x4000000
def RT_MAX_CODE   : Nat  := 65536
def RT_IN_CAP     : Nat  := 262144
def RT_MAX_DEPTH  : Nat  := 128

def rtInitFuel (n : Nat) : Nat := 8388608 + 4096 * n + 64 * n * n

/-! ## MiniImp Core Language -/

inductive MReg where
  | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15

-- Kernel-reducible discriminator used by no-confusion proofs.
def MReg.ctorIdx : MReg → Nat
  | .r0 => 0 | .r1 => 1 | .r2 => 2 | .r3 => 3
  | .r4 => 4 | .r5 => 5 | .r6 => 6 | .r7 => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

def regToRv : MReg → Reg
  | .r0  => .x10 | .r1  => .x11 | .r2  => .x12 | .r3  => .x13
  | .r4  => .x14 | .r5  => .x15 | .r6  => .x16 | .r7  => .x17
  | .r8  => .x18 | .r9  => .x19 | .r10 => .x20 | .r11 => .x21
  | .r12 => .x22 | .r13 => .x23 | .r14 => .x24 | .r15 => .x25

theorem regToRv_inj {a b : MReg} (h : regToRv a = regToRv b) : a = b := by
  cases a <;> cases b <;> cases h <;> rfl

instance : DecidableEq MReg := fun a b =>
  if he : regToRv a = regToRv b then isTrue (regToRv_inj he)
  else isFalse (fun h => he (congrArg regToRv h))

theorem regToRv_ne_x0  (r : MReg) : regToRv r ≠ .x0  := by cases r <;> decide
theorem regToRv_ne_x1  (r : MReg) : regToRv r ≠ .x1  := by cases r <;> decide
theorem regToRv_ne_x2  (r : MReg) : regToRv r ≠ .x2  := by cases r <;> decide
theorem regToRv_ne_x3  (r : MReg) : regToRv r ≠ .x3  := by cases r <;> decide
theorem regToRv_ne_x4  (r : MReg) : regToRv r ≠ .x4  := by cases r <;> decide
theorem regToRv_ne_x5  (r : MReg) : regToRv r ≠ .x5  := by cases r <;> decide
theorem regToRv_ne_x6  (r : MReg) : regToRv r ≠ .x6  := by cases r <;> decide
theorem regToRv_ne_x7  (r : MReg) : regToRv r ≠ .x7  := by cases r <;> decide
theorem regToRv_ne_x26 (r : MReg) : regToRv r ≠ .x26 := by cases r <;> decide
theorem regToRv_ne_x27 (r : MReg) : regToRv r ≠ .x27 := by cases r <;> decide
theorem regToRv_ne_x30 (r : MReg) : regToRv r ≠ .x30 := by cases r <;> decide

structure MRegs where
  r0  : Word := 0#64
  r1  : Word := 0#64
  r2  : Word := 0#64
  r3  : Word := 0#64
  r4  : Word := 0#64
  r5  : Word := 0#64
  r6  : Word := 0#64
  r7  : Word := 0#64
  r8  : Word := 0#64
  r9  : Word := 0#64
  r10 : Word := 0#64
  r11 : Word := 0#64
  r12 : Word := 0#64
  r13 : Word := 0#64
  r14 : Word := 0#64
  r15 : Word := 0#64

def MRegs.get (rs : MRegs) : MReg → Word
  | .r0  => rs.r0  | .r1  => rs.r1  | .r2  => rs.r2  | .r3  => rs.r3
  | .r4  => rs.r4  | .r5  => rs.r5  | .r6  => rs.r6  | .r7  => rs.r7
  | .r8  => rs.r8  | .r9  => rs.r9  | .r10 => rs.r10 | .r11 => rs.r11
  | .r12 => rs.r12 | .r13 => rs.r13 | .r14 => rs.r14 | .r15 => rs.r15

def MRegs.set (rs : MRegs) (r : MReg) (v : Word) : MRegs :=
  match r with
  | .r0  => { rs with r0  := v } | .r1  => { rs with r1  := v }
  | .r2  => { rs with r2  := v } | .r3  => { rs with r3  := v }
  | .r4  => { rs with r4  := v } | .r5  => { rs with r5  := v }
  | .r6  => { rs with r6  := v } | .r7  => { rs with r7  := v }
  | .r8  => { rs with r8  := v } | .r9  => { rs with r9  := v }
  | .r10 => { rs with r10 := v } | .r11 => { rs with r11 := v }
  | .r12 => { rs with r12 := v } | .r13 => { rs with r13 := v }
  | .r14 => { rs with r14 := v } | .r15 => { rs with r15 := v }

def MRegs.restoreCallee (caller callee : MRegs) : MRegs :=
  { r0 := callee.r0, r1 := callee.r1, r2 := callee.r2, r3 := callee.r3,
    r4 := callee.r4, r5 := callee.r5, r6 := callee.r6, r7 := callee.r7,
    r8 := caller.r8, r9 := caller.r9, r10 := caller.r10, r11 := caller.r11,
    r12 := caller.r12, r13 := caller.r13, r14 := caller.r14, r15 := caller.r15 }

theorem MRegs.get_set_same (rs : MRegs) (r : MReg) (v : Word) :
    (rs.set r v).get r = v := by cases r <;> rfl

theorem MRegs.get_set_ne (rs : MRegs) (r r' : MReg) (v : Word) (h : r' ≠ r) :
    (rs.set r v).get r' = rs.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl h | rfl

/-! ## 4-Way Depth-10 Radix Memory Trie -/

inductive MemTree where
  | zero
  | leaf (v : Word)
  | node (c0 c1 c2 c3 : MemTree)

-- Kernel-reducible discriminator used by no-confusion proofs.
def MemTree.ctorIdx : MemTree → Nat
  | .zero => 0 | .leaf .. => 1 | .node .. => 2

noncomputable def MemTree.getAt : Nat → MemTree → Nat → Word
  | 0, .leaf v, _ => v
  | _, .zero, _ => 0#64
  | d + 1, .node c0 c1 c2 c3, idx =>
    match idx % 4 with
    | 0 => getAt d c0 (idx / 4)
    | 1 => getAt d c1 (idx / 4)
    | 2 => getAt d c2 (idx / 4)
    | _ => getAt d c3 (idx / 4)
  | _, _, _ => 0#64

noncomputable def MemTree.setAt : Nat → MemTree → Nat → Word → MemTree
  | 0, _, _, v => .leaf v
  | d + 1, .zero, idx, v =>
    match idx % 4 with
    | 0 => .node (setAt d .zero (idx / 4) v) .zero .zero .zero
    | 1 => .node .zero (setAt d .zero (idx / 4) v) .zero .zero
    | 2 => .node .zero .zero (setAt d .zero (idx / 4) v) .zero
    | _ => .node .zero .zero .zero (setAt d .zero (idx / 4) v)
  | d + 1, .node c0 c1 c2 c3, idx, v =>
    match idx % 4 with
    | 0 => .node (setAt d c0 (idx / 4) v) c1 c2 c3
    | 1 => .node c0 (setAt d c1 (idx / 4) v) c2 c3
    | 2 => .node c0 c1 (setAt d c2 (idx / 4) v) c3
    | _ => .node c0 c1 c2 (setAt d c3 (idx / 4) v)
  | d + 1, .leaf _, idx, v =>
    match idx % 4 with
    | 0 => .node (setAt d .zero (idx / 4) v) .zero .zero .zero
    | 1 => .node .zero (setAt d .zero (idx / 4) v) .zero .zero
    | 2 => .node .zero .zero (setAt d .zero (idx / 4) v) .zero
    | _ => .node .zero .zero .zero (setAt d .zero (idx / 4) v)

theorem MemTree.getAt_zero (d idx : Nat) : MemTree.getAt d .zero idx = 0#64 := by
  cases d <;> rfl

theorem MemTree.getAt_setAt (d : Nat) (t : MemTree) (i j : Nat) (v : Word)
    (hi : i < 4 ^ d) (hj : j < 4 ^ d) :
    (t.setAt d i v).getAt d j = if j = i then v else t.getAt d j := by
  induction d generalizing t i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [MemTree.setAt, MemTree.getAt]
  | succ d ih =>
    have hi' : i / 4 < 4 ^ d := by have := Nat.pow_succ 4 d; omega
    have hj' : j / 4 < 4 ^ d := by have := Nat.pow_succ 4 d; omega
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have gc : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    cases t with
    | zero =>
      rcases hc with h | h | h | h <;> rcases gc with g | g | g | g <;>
      simp [MemTree.setAt, MemTree.getAt, MemTree.getAt_zero, h, g, ih .zero (i / 4) (j / 4) hi' hj'] <;>
      (try split) <;> (try split) <;> first | rfl | omega
    | node c0 c1 c2 c3 =>
      rcases hc with h | h | h | h <;> rcases gc with g | g | g | g <;>
      simp [MemTree.setAt, MemTree.getAt, h, g, ih _ (i / 4) (j / 4) hi' hj'] <;>
      (try split) <;> (try split) <;> first | rfl | omega
    | leaf w =>
      rcases hc with h | h | h | h <;> rcases gc with g | g | g | g <;>
      simp [MemTree.setAt, MemTree.getAt, MemTree.getAt_zero, h, g, ih .zero (i / 4) (j / 4) hi' hj'] <;>
      (try split) <;> (try split) <;> first | rfl | omega

def wordIdx (off : Word) : Nat := (off.toNat % RT_DATA_BYTES) / 8
def byteLane (off : Word) : Nat := off.toNat % 8

def memRead64 (t : MemTree) (off : Word) : Word := t.getAt 13 (wordIdx off)
def memWrite64 (t : MemTree) (off v : Word) : MemTree := t.setAt 13 (wordIdx off) v
def memRead8 (t : MemTree) (off : Word) : BitVec 8 :=
  (memRead64 t off).extractLsb' (8 * byteLane off) 8

def replaceLaneByte (w : Word) (lane : Nat) (b : BitVec 8) : Word :=
  BitVec.ofNat 64
    ((if lane == 0 then b.toNat else (w.extractLsb' 0 8).toNat) +
     (if lane == 1 then b.toNat else (w.extractLsb' 8 8).toNat) * 2 ^ 8 +
     (if lane == 2 then b.toNat else (w.extractLsb' 16 8).toNat) * 2 ^ 16 +
     (if lane == 3 then b.toNat else (w.extractLsb' 24 8).toNat) * 2 ^ 24 +
     (if lane == 4 then b.toNat else (w.extractLsb' 32 8).toNat) * 2 ^ 32 +
     (if lane == 5 then b.toNat else (w.extractLsb' 40 8).toNat) * 2 ^ 40 +
     (if lane == 6 then b.toNat else (w.extractLsb' 48 8).toNat) * 2 ^ 48 +
     (if lane == 7 then b.toNat else (w.extractLsb' 56 8).toNat) * 2 ^ 56)

def memWrite8 (t : MemTree) (off : Word) (b : BitVec 8) : MemTree :=
  memWrite64 t off (replaceLaneByte (memRead64 t off) (byteLane off) b)

def initMemBytes (base : Word) (bs : List UInt8) : Word → BitVec 8 :=
  fun addr =>
    let off := (addr - base).toNat
    match bs[off]? with
    | some b => BitVec.ofNat 8 b.toNat
    | none => 0#8

def packWordAt (bs : List UInt8) (idx : Nat) : Word :=
  let b (k : Nat) := (bs[8 * idx + k]?.getD 0).toNat
  BitVec.ofNat 64
    (b 0 + b 1 * 2 ^ 8 + b 2 * 2 ^ 16 + b 3 * 2 ^ 24 +
     b 4 * 2 ^ 32 + b 5 * 2 ^ 40 + b 6 * 2 ^ 48 + b 7 * 2 ^ 56)

noncomputable def initMemTreeGo (bs : List UInt8) : Nat → MemTree → MemTree
  | 0, acc => acc
  | k + 1, acc => initMemTreeGo bs k (acc.setAt 13 k (packWordAt bs k))

noncomputable def evalInitWords (m : MemTree) (baseIdx : Nat) : List Word → MemTree
  | [] => m
  | w :: tl => evalInitWords (m.setAt 13 baseIdx w) (baseIdx + 1) tl

def initMemTree (bs : List UInt8) : MemTree :=
  initMemTreeGo bs ((bs.length + 7) / 8) .zero

/-! ## MiniImp AST & Operational Semantics -/

inductive BinOp where
  | add | sub | mul | divu | remu | and | or | xor | sll | srl | sltu | slt

-- Kernel-reducible discriminator used by no-confusion proofs.
def BinOp.ctorIdx : BinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .divu => 3
  | .remu => 4 | .and => 5 | .or => 6 | .xor => 7
  | .sll => 8 | .srl => 9 | .sltu => 10 | .slt => 11

inductive CmpOp where
  | eq | ne | ltu | geu | lt | ge

-- Kernel-reducible discriminator used by no-confusion proofs.
def CmpOp.ctorIdx : CmpOp → Nat
  | .eq => 0 | .ne => 1 | .ltu => 2 | .geu => 3
  | .lt => 4 | .ge => 5

inductive Stmt where
  | skip
  | movImm  (dst : MReg) (imm : Word)
  | mov     (dst src : MReg)
  | binop   (op : BinOp) (dst a b : MReg)
  | addImm  (dst src : MReg) (imm : BitVec 12)
  | load8   (dst addr : MReg)
  | store8  (addr val : MReg)
  | load64  (dst addr : MReg)
  | store64 (addr val : MReg)
  | initWords (baseWord : Nat) (ws : List Word)
  | seq     (s1 s2 : Stmt)
  | ite     (op : CmpOp) (a b : MReg) (sThen sElse : Stmt)
  | while_  (op : CmpOp) (a b : MReg) (body : Stmt)
  | call    (fnIdx : Nat)

-- Kernel-reducible discriminator used by no-confusion proofs.
def Stmt.ctorIdx : Stmt → Nat
  | .skip => 0 | .movImm .. => 1 | .mov .. => 2 | .binop .. => 3
  | .addImm .. => 4 | .load8 .. => 5 | .store8 .. => 6 | .load64 .. => 7
  | .store64 .. => 8 | .initWords .. => 9 | .seq .. => 10 | .ite .. => 11
  | .while_ .. => 12 | .call .. => 13

def evalBinOp : BinOp → Word → Word → Word
  | .add,  a, b => a + b
  | .sub,  a, b => a - b
  | .mul,  a, b => a * b
  | .divu, a, b => rvDivu64 a b
  | .remu, a, b => rvRemu64 a b
  | .and,  a, b => a &&& b
  | .or,   a, b => a ||| b
  | .xor,  a, b => a ^^^ b
  | .sll,  a, b => a <<< (b.toNat % 64)
  | .srl,  a, b => BitVec.ushiftRight a (b.toNat % 64)
  | .sltu, a, b => if BitVec.ult a b then 1#64 else 0#64
  | .slt,  a, b => if BitVec.slt a b then 1#64 else 0#64

def evalCmpOp : CmpOp → Word → Word → Bool
  | .eq,  a, b => a == b
  | .ne,  a, b => a != b
  | .ltu, a, b => BitVec.ult a b
  | .geu, a, b => !BitVec.ult a b
  | .lt,  a, b => BitVec.slt a b
  | .ge,  a, b => !BitVec.slt a b

noncomputable def evalZero : Stmt → MRegs → MemTree → (MRegs × MemTree × Nat)
  | .skip, rs, m => (rs, m, 0)
  | .movImm d v, rs, m => (rs.set d v, m, 0)
  | .mov d s, rs, m => (rs.set d (rs.get s), m, 0)
  | .binop op d a b, rs, m => (rs.set d (evalBinOp op (rs.get a) (rs.get b)), m, 0)
  | .addImm d s imm, rs, m => (rs.set d (rs.get s + BitVec.signExtend 64 imm), m, 0)
  | .load8 d a, rs, m => (rs.set d (BitVec.zeroExtend 64 (memRead8 m (rs.get a))), m, 0)
  | .store8 a v, rs, m => (rs, memWrite8 m (rs.get a) (BitVec.setWidth 8 (rs.get v)), 0)
  | .load64 d a, rs, m => (rs.set d (memRead64 m (rs.get a)), m, 0)
  | .store64 a v, rs, m => (rs, memWrite64 m (rs.get a) (rs.get v), 0)
  | .initWords base ws, rs, m => (rs, evalInitWords m base ws, 0)
  | .seq s1 s2, rs, m =>
    let (rs1, m1, _) := evalZero s1 rs m
    evalZero s2 rs1 m1
  | .ite op a b sT sE, rs, m =>
    if evalCmpOp op (rs.get a) (rs.get b) then evalZero sT rs m else evalZero sE rs m
  | .while_ _ _ _ _, rs, m => (rs, m, 0)
  | .call _, rs, m => (rs.set .r0 0#64, m, 0)

noncomputable def evalStep (stepSub : Stmt → MRegs → MemTree → Nat → Nat → (MRegs × MemTree × Nat))
    (fns : List Stmt) : Stmt → MRegs → MemTree → Nat → Nat → (MRegs × MemTree × Nat)
  | .skip, rs, m, r, _ => (rs, m, r)
  | .movImm d v, rs, m, r, _ => (rs.set d v, m, r)
  | .mov d src, rs, m, r, _ => (rs.set d (rs.get src), m, r)
  | .binop op d a b, rs, m, r, _ => (rs.set d (evalBinOp op (rs.get a) (rs.get b)), m, r)
  | .addImm d src imm, rs, m, r, _ => (rs.set d (rs.get src + BitVec.signExtend 64 imm), m, r)
  | .load8 d a, rs, m, r, _ => (rs.set d (BitVec.zeroExtend 64 (memRead8 m (rs.get a))), m, r)
  | .store8 a v, rs, m, r, _ => (rs, memWrite8 m (rs.get a) (BitVec.setWidth 8 (rs.get v)), r)
  | .load64 d a, rs, m, r, _ => (rs.set d (memRead64 m (rs.get a)), m, r)
  | .store64 a v, rs, m, r, _ => (rs, memWrite64 m (rs.get a) (rs.get v), r)
  | .initWords base ws, rs, m, r, _ => (rs, evalInitWords m base ws, r)
  | .seq s1 s2, rs, m, r, d =>
    let (rs1, m1, r1) := evalStep stepSub fns s1 rs m r d
    evalStep stepSub fns s2 rs1 m1 r1 d
  | .ite op a b sT sE, rs, m, r, d =>
    if evalCmpOp op (rs.get a) (rs.get b) then
      evalStep stepSub fns sT rs m r d
    else
      evalStep stepSub fns sE rs m r d
  | .while_ op a b body, rs, m, r, d =>
    if r == 0 then (rs, m, 0)
    else if evalCmpOp op (rs.get a) (rs.get b) then
      let (rs1, m1, r1) := stepSub body rs m (r - 1) d
      stepSub (.while_ op a b body) rs1 m1 r1 d
    else (rs, m, r)
  | .call fnIdx, rs, m, r, d =>
    if r == 0 || d == 0 then (rs.set .r0 0#64, m, r)
    else match fns[fnIdx]? with
      | none => (rs.set .r0 0#64, m, r)
      | some fbody =>
        let (rs1, m1, r1) := stepSub fbody rs m (r - 1) (d - 1)
        (rs.restoreCallee rs1, m1, r1)

noncomputable def evalBody (fns : List Stmt) : Nat → Stmt → MRegs → MemTree → Nat → Nat → (MRegs × MemTree × Nat)
  | 0, s, rs, m, _, _ => evalZero s rs m
  | cap + 1, s, rs, m, rem, depth => evalStep (evalBody fns cap) fns s rs m rem depth

def evalProgBool (fns : List Stmt) (mainIdx : Nat) (wire : List UInt8) : Bool :=
  let fuel := rtInitFuel wire.length
  let initR : MRegs := { r1 := BitVec.ofNat 64 wire.length }
  let initM := initMemTree wire
  match fns[mainIdx]? with
  | none => false
  | some mainBody =>
    let (rs', _, _) := evalBody fns fuel mainBody initR initM fuel RT_MAX_DEPTH
    rs'.r0 != 0#64

/-! ## Static Cost Model & RV64IM Compiler -/

def costMax (a b : CostVec) : CostVec :=
  { alu := max a.alu b.alu, mem := max a.mem b.mem,
    branch := max a.branch b.branch, mulDiv := max a.mulDiv b.mulDiv }

def costScale (n : Nat) (c : CostVec) : CostVec :=
  { alu := n * c.alu, mem := n * c.mem, branch := n * c.branch, mulDiv := n * c.mulDiv }

theorem costMax_le_left (a b : CostVec) : a.le (costMax a b) :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩

theorem costMax_le_right (a b : CostVec) : b.le (costMax a b) :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩

theorem costScale_add (a b : Nat) (c : CostVec) :
    costScale (a + b) c = costScale a c + costScale b c := by
  cases c
  change CostVec.mk ((a + b) * _) ((a + b) * _) ((a + b) * _) ((a + b) * _) =
         CostVec.mk (a * _ + b * _) (a * _ + b * _) (a * _ + b * _) (a * _ + b * _)
  simp [Nat.add_mul]

theorem costScale_zero (c : CostVec) : costScale 0 c = CostVec.zero := by
  cases c; simp [costScale, CostVec.zero]
theorem costScale_one (c : CostVec) : costScale 1 c = c := by cases c; simp [costScale]

theorem costScale_mono {a b : Nat} (h : a ≤ b) (c : CostVec) :
    (costScale a c).le (costScale b c) :=
  ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h,
   Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h⟩

def immCodeLen (v : Word) : Nat :=
  if v.toNat < 2048 then 1
  else if v.toNat < 2 ^ 22 then 3
  else if v.toNat < 2 ^ 33 then 5
  else 11

def wordFastParts (w : Word) : BitVec 20 × BitVec 12 × BitVec 20 × BitVec 12 :=
  let lo12  : BitVec 12 := w.extractLsb' 0 12
  let w1    : Word      := w - BitVec.signExtend 64 lo12
  let mid20 : BitVec 20 := w1.extractLsb' 12 20
  let w2    : Word      := w1 - immU64 mid20
  let hi32  : Word      := w2 >>> 32
  let hi12  : BitVec 12 := hi32.extractLsb' 0 12
  let w3    : Word      := hi32 - BitVec.signExtend 64 hi12
  let top20 : BitVec 20 := w3.extractLsb' 12 20
  (top20, hi12, mid20, lo12)

def emitStoreWordFast (off : BitVec 12) (w : Word) : List Instr :=
  let (top20, hi12, mid20, lo12) := wordFastParts w
  if w == 0#64 then
    [.SD .x6 .x0 off]
  else if w == BitVec.signExtend 64 lo12 then
    [.ADDI .x5 .x0 lo12, .SD .x6 .x5 off]
  else if immU64 mid20 + BitVec.signExtend 64 lo12 == w then
    [.LUI .x5 mid20, .ADDI .x5 .x5 lo12, .SD .x6 .x5 off]
  else
    [.LUI .x5 top20, .ADDI .x5 .x5 hi12, .SLLI .x5 .x5 32#6,
     .LUI .x7 mid20, .ADD .x5 .x5 .x7, .ADDI .x5 .x5 lo12, .SD .x6 .x5 off]

def storeWordFastAlu (w : Word) : Nat :=
  let (_, _, mid20, lo12) := wordFastParts w
  if w == 0#64 then 0
  else if w == BitVec.signExtend 64 lo12 then 1
  else if immU64 mid20 + BitVec.signExtend 64 lo12 == w then 2
  else 6

noncomputable def compileInitWordsGo (k : Nat) : List Word → List Instr
  | [] => []
  | w :: tl =>
    if k < 255 then
      emitStoreWordFast (BitVec.ofNat 12 (8 * k)) w ++ compileInitWordsGo (k + 1) tl
    else
      .ADDI .x6 .x6 2040#12 :: (emitStoreWordFast 0#12 w ++ compileInitWordsGo 1 tl)

noncomputable def initWordsGoLen (k : Nat) : List Word → Nat
  | [] => 0
  | w :: tl =>
    if k < 255 then (storeWordFastAlu w + 1) + initWordsGoLen (k + 1) tl
    else 1 + (storeWordFastAlu w + 1) + initWordsGoLen 1 tl

noncomputable def initWordsGoCost (k : Nat) : List Word → CostVec
  | [] => {}
  | w :: tl =>
    if k < 255 then { alu := storeWordFastAlu w, mem := 1 } + initWordsGoCost (k + 1) tl
    else { alu := storeWordFastAlu w + 1, mem := 1 } + initWordsGoCost 1 tl

def compileInitWords (baseWord : Nat) (ws : List Word) : List Instr :=
  match ws with
  | [] => []
  | _ :: _ =>
    let addr : Word := RAM_BASE + BitVec.ofNat 64 (8 * baseWord)
    let (_, _, mid20, lo12) := wordFastParts addr
    [.LUI .x6 mid20, .ADDI .x6 .x6 lo12] ++ compileInitWordsGo 0 ws

def initWordsCodeLen (ws : List Word) : Nat :=
  match ws with
  | [] => 0
  | _ :: _ => 2 + initWordsGoLen 0 ws

def initWordsCost (ws : List Word) : CostVec :=
  match ws with
  | [] => {}
  | _ :: _ => { alu := 2 } + initWordsGoCost 0 ws

noncomputable def flatCost : Stmt → CostVec
  | .skip => {}
  | .movImm _ v => { alu := immCodeLen v }
  | .mov _ _ => { alu := 1 }
  | .binop .mul _ _ _ | .binop .divu _ _ _ | .binop .remu _ _ _ => { mulDiv := 1 }
  | .binop _ _ _ _ => { alu := 1 }
  | .addImm _ _ _ => { alu := 1 }
  | .load8 _ _ | .store8 _ _ | .load64 _ _ | .store64 _ _ => { alu := 2, mem := 1 }
  | .initWords _ ws => initWordsCost ws
  | .seq s1 s2 => flatCost s1 + flatCost s2
  | .ite _ _ _ sT sE => { branch := 3 } + costMax (flatCost sT) (flatCost sE)
  | .while_ _ _ _ _ => { branch := 4 }
  | .call _ => { alu := 1, branch := 3 }

noncomputable def maxWhileBodyCost : Stmt → CostVec
  | .skip => {}
  | .movImm _ _ => {}
  | .mov _ _ => {}
  | .binop _ _ _ _ => {}
  | .addImm _ _ _ => {}
  | .load8 _ _ => {}
  | .store8 _ _ => {}
  | .load64 _ _ => {}
  | .store64 _ _ => {}
  | .initWords _ _ => {}
  | .call _ => {}
  | .seq s1 s2 => costMax (maxWhileBodyCost s1) (maxWhileBodyCost s2)
  | .ite _ _ _ sT sE => costMax (maxWhileBodyCost sT) (maxWhileBodyCost sE)
  | .while_ _ _ _ body =>
    costMax ({ alu := 1, branch := 3 } + flatCost body) (maxWhileBodyCost body)

def fnBodyMaxCost (b : Stmt) : CostVec :=
  costMax ({ alu := 5, mem := 18, branch := 5 } + flatCost b) (maxWhileBodyCost b)

def progUnitCost (fns : List Stmt) : CostVec :=
  fns.foldl (fun acc b => costMax acc (fnBodyMaxCost b)) {}

theorem foldl_costMax_le_init (xs : List Stmt) (acc : CostVec) :
    acc.le (xs.foldl (fun a b => costMax a (fnBodyMaxCost b)) acc) := by
  induction xs generalizing acc with
  | nil => exact CostVec.le_refl acc
  | cons x tl ih =>
    exact CostVec.le_trans (costMax_le_left acc (fnBodyMaxCost x)) (ih _)

theorem fnBodyMaxCost_le_progUnitCost (fns : List Stmt) (b : Stmt) (hb : b ∈ fns) :
    (fnBodyMaxCost b).le (progUnitCost fns) := by
  have hgen : ∀ (xs : List Stmt) (acc : CostVec), b ∈ xs →
      (fnBodyMaxCost b).le (xs.foldl (fun a x => costMax a (fnBodyMaxCost x)) acc) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x tl ih =>
      intro acc hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact CostVec.le_trans (costMax_le_right acc (fnBodyMaxCost b)) (foldl_costMax_le_init tl _)
      · exact ih _ htl
  exact hgen fns {} hb

def progCostBound (fns : List Stmt) (mainIdx : Nat) : CostBound :=
  let k := progUnitCost fns
  let mainFlat := match fns[mainIdx]? with | some b => flatCost b | none => {}
  let base : CostVec := { alu := 20, mem := 20, branch := 5, mulDiv := 2 } + mainFlat
  { alu    := { linNum := 4096 * k.alu,    linDen := 1, logMul := 0, quadMul := 64 * k.alu,    constVal := base.alu + 8388608 * k.alu }
    mem    := { linNum := 4096 * k.mem,    linDen := 1, logMul := 0, quadMul := 64 * k.mem,    constVal := base.mem + 8388608 * k.mem }
    branch := { linNum := 4096 * k.branch, linDen := 1, logMul := 0, quadMul := 64 * k.branch, constVal := base.branch + 8388608 * k.branch }
    mulDiv := { linNum := 4096 * k.mulDiv, linDen := 1, logMul := 0, quadMul := 64 * k.mulDiv, constVal := base.mulDiv + 8388608 * k.mulDiv } }

def emitImm64 (dst : Reg) (v : Word) : List Instr :=
  if v.toNat < 2048 then
    [.ADDI dst .x0 (BitVec.ofNat 12 v.toNat)]
  else if v.toNat < 2 ^ 22 then
    [.ADDI dst .x0 (BitVec.ofNat 12 (v.toNat / 2048)),
     .SLLI dst dst 11#6,
     .ADDI dst dst (BitVec.ofNat 12 (v.toNat % 2048))]
  else if v.toNat < 2 ^ 33 then
    [.ADDI dst .x0 (BitVec.ofNat 12 (v.toNat / 2 ^ 22)),
     .SLLI dst dst 11#6,
     .ADDI dst dst (BitVec.ofNat 12 (v.toNat / 2048 % 2048)),
     .SLLI dst dst 11#6,
     .ADDI dst dst (BitVec.ofNat 12 (v.toNat % 2048))]
  else
    [.ADDI dst .x0 (BitVec.ofNat 12 (v.toNat / 2 ^ 55)),
     .SLLI dst dst 11#6, .ADDI dst dst (BitVec.ofNat 12 (v.toNat / 2 ^ 44 % 2048)),
     .SLLI dst dst 11#6, .ADDI dst dst (BitVec.ofNat 12 (v.toNat / 2 ^ 33 % 2048)),
     .SLLI dst dst 11#6, .ADDI dst dst (BitVec.ofNat 12 (v.toNat / 2 ^ 22 % 2048)),
     .SLLI dst dst 11#6, .ADDI dst dst (BitVec.ofNat 12 (v.toNat / 2 ^ 11 % 2048)),
     .SLLI dst dst 11#6, .ADDI dst dst (BitVec.ofNat 12 (v.toNat % 2048))]

def jalImm (deltaInstrs : Int) : BitVec 21 := BitVec.ofInt 21 (4 * deltaInstrs)

def compileBinOp (op : BinOp) (rd ra rb : Reg) : Instr :=
  match op with
  | .add  => .ADD  rd ra rb | .sub  => .SUB  rd ra rb
  | .mul  => .MUL  rd ra rb | .divu => .DIVU rd ra rb | .remu => .REMU rd ra rb
  | .and  => .AND  rd ra rb | .or   => .OR   rd ra rb | .xor  => .XOR  rd ra rb
  | .sll  => .SLL  rd ra rb | .srl  => .SRL  rd ra rb
  | .sltu => .SLTU rd ra rb | .slt  => .SLT  rd ra rb

def compileBranch (op : CmpOp) (ra rb : Reg) (off : BitVec 13) : Instr :=
  match op with
  | .eq  => .BEQ  ra rb off | .ne  => .BNE  ra rb off
  | .ltu => .BLTU ra rb off | .geu => .BGEU ra rb off
  | .lt  => .BLT  ra rb off | .ge  => .BGE  ra rb off

noncomputable def stmtCodeLen : Stmt → Nat
  | .skip => 0
  | .movImm _ v => immCodeLen v
  | .mov _ _ => 1
  | .binop _ _ _ _ => 1
  | .addImm _ _ _ => 1
  | .load8 _ _ | .store8 _ _ | .load64 _ _ | .store64 _ _ => 3
  | .initWords _ ws => initWordsCodeLen ws
  | .seq s1 s2 => stmtCodeLen s1 + stmtCodeLen s2
  | .ite _ _ _ sT sE => 3 + stmtCodeLen sT + stmtCodeLen sE
  | .while_ _ _ _ body => 6 + stmtCodeLen body
  | .call _ => 8

noncomputable def compileStmt (fnStarts : List Nat) (curIdx : Nat) : Stmt → List Instr
  | .skip => []
  | .movImm d v => emitImm64 (regToRv d) v
  | .mov d s => [.ADDI (regToRv d) (regToRv s) 0#12]
  | .binop op d a b => [compileBinOp op (regToRv d) (regToRv a) (regToRv b)]
  | .addImm d s imm => [.ADDI (regToRv d) (regToRv s) imm]
  | .load8 d a =>
    [.AND .x5 (regToRv a) .x4, .ADD .x5 .x3 .x5, .LBU (regToRv d) .x5 0#12]
  | .store8 a v =>
    [.AND .x5 (regToRv a) .x4, .ADD .x5 .x3 .x5, .SB .x5 (regToRv v) 0#12]
  | .load64 d a =>
    [.AND .x5 (regToRv a) .x26, .ADD .x5 .x3 .x5, .LD (regToRv d) .x5 0#12]
  | .store64 a v =>
    [.AND .x5 (regToRv a) .x26, .ADD .x5 .x3 .x5, .SD .x5 (regToRv v) 0#12]
  | .initWords base ws => compileInitWords base ws
  | .seq s1 s2 =>
    compileStmt fnStarts curIdx s1 ++ compileStmt fnStarts (curIdx + stmtCodeLen s1) s2
  | .ite op a b sT sE =>
    let lenT := stmtCodeLen sT
    let lenE := stmtCodeLen sE
    [compileBranch op (regToRv a) (regToRv b) 8#13,
     .JAL .x0 (jalImm ((lenT + 2 : Nat) : Int))] ++
    compileStmt fnStarts (curIdx + 2) sT ++
    [.JAL .x0 (jalImm ((lenE + 1 : Nat) : Int))] ++
    compileStmt fnStarts (curIdx + 3 + lenT) sE
  | .while_ op a b body =>
    let lenB := stmtCodeLen body
    [.BNE .x30 .x0 8#13,
     .JAL .x0 (jalImm ((lenB + 5 : Nat) : Int)),
     compileBranch op (regToRv a) (regToRv b) 8#13,
     .JAL .x0 (jalImm ((lenB + 3 : Nat) : Int)),
     .ADDI .x30 .x30 (BitVec.ofInt 12 (-1))] ++
    compileStmt fnStarts (curIdx + 5) body ++
    [.JAL .x0 (jalImm (-((lenB + 5 : Nat) : Int)))]
  | .call fnIdx =>
    let tgt := fnStarts.getD fnIdx 0
    [.BEQ .x30 .x0 28#13,
     .BEQ .x27 .x0 24#13,
     .ADDI .x30 .x30 (BitVec.ofInt 12 (-1)),
     .ADDI .x27 .x27 (BitVec.ofInt 12 (-1)),
     .JAL .x1 (jalImm ((tgt : Int) - ((curIdx + 4 : Nat) : Int))),
     .ADDI .x27 .x27 1#12,
     .JAL .x0 8#21,
     .ADDI .x10 .x0 0#12]

def fnPrologue : List Instr :=
  [.ADDI .x2 .x2 (BitVec.ofInt 12 (-72)),
   .SD .x2 .x1 0#12,
   .SD .x2 .x18 8#12,  .SD .x2 .x19 16#12, .SD .x2 .x20 24#12, .SD .x2 .x21 32#12,
   .SD .x2 .x22 40#12, .SD .x2 .x23 48#12, .SD .x2 .x24 56#12, .SD .x2 .x25 64#12]

def fnEpilogue : List Instr :=
  [.LD .x1 .x2 0#12,
   .LD .x18 .x2 8#12,  .LD .x19 .x2 16#12, .LD .x20 .x2 24#12, .LD .x21 .x2 32#12,
   .LD .x22 .x2 40#12, .LD .x23 .x2 48#12, .LD .x24 .x2 56#12, .LD .x25 .x2 64#12,
   .ADDI .x2 .x2 72#12,
   .JALR .x0 .x1 0#12]

def PROLOGUE_LEN : Nat := 22

noncomputable def computeFnStartsGo : List Stmt → Nat → List Nat
  | [], _ => []
  | b :: tl, cur => cur :: computeFnStartsGo tl (cur + 21 + stmtCodeLen b)

def computeFnStarts (fns : List Stmt) : List Nat :=
  computeFnStartsGo fns PROLOGUE_LEN

def compilePrologue (mainStart : Nat) : List Instr :=
  [.LUI .x3 0x40000#20,
   .ADDI .x4 .x0 1#12, .SLLI .x4 .x4 29#6, .ADDI .x4 .x4 (BitVec.ofInt 12 (-1)),
   .ADDI .x26 .x0 1#12, .SLLI .x26 .x26 29#6, .ADDI .x26 .x26 (BitVec.ofInt 12 (-8)),
   .SLLI .x30 .x11 12#6, .MUL .x5 .x11 .x11, .SLLI .x5 .x5 6#6, .ADD .x30 .x30 .x5,
   .LUI .x5 2048#20, .ADD .x30 .x30 .x5,
   .ADDI .x27 .x0 128#12,
   .ADDI .x10 .x0 0#12,
   .ADDI .x2 .x2 (BitVec.ofInt 12 (-8)),
   .SD .x2 .x1 0#12,
   .JAL .x1 (jalImm ((mainStart : Int) - 17)),
   .SLTU .x10 .x0 .x10,
   .LD .x1 .x2 0#12,
   .ADDI .x2 .x2 8#12,
   .JALR .x0 .x1 0#12]

noncomputable def compileFnsGo (starts : List Nat) : List Stmt → Nat → List Instr
  | [], _ => []
  | b :: tl, cur =>
    fnPrologue ++ compileStmt starts (cur + 10) b ++ fnEpilogue ++
    compileFnsGo starts tl (cur + 21 + stmtCodeLen b)

def compileProg (fns : List Stmt) (mainIdx : Nat) : List Instr :=
  let starts := computeFnStarts fns
  let mainStart := starts.getD mainIdx PROLOGUE_LEN
  compilePrologue mainStart ++ compileFnsGo starts fns PROLOGUE_LEN

noncomputable def stmtCallsOk (nFns : Nat) : Stmt → Bool
  | .skip => true
  | .movImm _ _ => true
  | .mov _ _ => true
  | .binop _ _ _ _ => true
  | .addImm _ _ _ => true
  | .load8 _ _ => true
  | .store8 _ _ => true
  | .load64 _ _ => true
  | .store64 _ _ => true
  | .initWords base ws => decide (base + ws.length ≤ RT_DATA_WORDS)
  | .seq s1 s2 => stmtCallsOk nFns s1 && stmtCallsOk nFns s2
  | .ite _ _ _ sT sE => stmtCallsOk nFns sT && stmtCallsOk nFns sE
  | .while_ _ _ _ body => stmtCallsOk nFns body
  | .call fnIdx => decide (fnIdx < nFns)

def progWf (fns : List Stmt) (mainIdx : Nat) : Bool :=
  decide (mainIdx < fns.length) &&
  decide ((compileProg fns mainIdx).length ≤ RT_MAX_CODE) &&
  fns.all (stmtCallsOk fns.length)

/-! ## Fast Arithmetic & Memory Foundations -/

def codeAddr (idx : Nat) : Word := RT_CODE_BASE + BitVec.ofNat 64 (4 * idx)

def CodeAt (code : Word → Option InstWord) (idx : Nat) (is : List Instr) : Prop :=
  ∀ j (hj : j < is.length),
    code (codeAddr (idx + j)) = some (encode is[j]) ∧ is[j].validEncoding

theorem CodeAt.append_left {code idx is1 is2} (h : CodeAt code idx (is1 ++ is2)) :
    CodeAt code idx is1 := by
  intro j hj; have h1 := h j (by simp; omega); rw [List.getElem_append_left hj] at h1; exact h1

theorem CodeAt.append_right {code idx is1 is2} (h : CodeAt code idx (is1 ++ is2)) :
    CodeAt code (idx + is1.length) is2 := by
  intro j hj
  have h1 := h (is1.length + j) (by simp; omega)
  have hget : (is1 ++ is2)[is1.length + j]'(by simp; omega) = is2[j]'hj := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp [Nat.add_sub_cancel_left]
  rw [hget, show idx + (is1.length + j) = idx + is1.length + j by omega] at h1
  exact h1

theorem CodeAt.at {code idx is} (h : CodeAt code idx is) (j : Nat) (hj : j < is.length) :
    code (codeAddr (idx + j)) = some (encode is[j]) ∧ is[j].validEncoding :=
  h j hj

theorem CodeAt.head {code idx i rest} (h : CodeAt code idx (i :: rest)) :
    code (codeAddr idx) = some (encode i) := by
  have h0 := (h 0 (Nat.zero_lt_succ _)).1
  simpa only [Nat.add_zero, List.getElem_cons_zero] using h0

theorem CodeAt.tail {code idx i rest} (h : CodeAt code idx (i :: rest)) :
    CodeAt code (idx + 1) rest := by
  intro j hj
  have h1 := h (j + 1) (by simp; omega)
  rw [show idx + (j + 1) = idx + 1 + j by omega] at h1
  simpa only [List.getElem_cons_succ] using h1

theorem step_encoded {s : MachineState} {i : Instr} {s1 : MachineState}
    (hfetch : s.code s.pc = some (encode i)) (hv : i.validEncoding)
    (hexec : execInstr s i = some s1) :
    step s = some (s1.addCost (instrCost i)) := by
  unfold step; simp only [hfetch, decode_encode i hv, hexec]

theorem stepN_add_comp {n1 n2 : Nat} {s s1 s2 : MachineState}
    (h1 : stepN n1 s = some s1) (h2 : stepN n2 s1 = some s2) :
    stepN (n1 + n2) s = some s2 := by
  rw [stepN_add, h1]; exact h2

theorem codeAddr_succ (idx : Nat) : codeAddr idx + 4#64 = codeAddr (idx + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [codeAddr, RT_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem isAlignedPC_codeAddr (idx : Nat) : isAlignedPC (codeAddr idx) = true := by
  rw [isAlignedPC_eq_true]; simp only [codeAddr, RT_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem jalImm_valid (d : Int) : (jalImm d).toNat % 2 = 0 := by
  unfold jalImm; rw [BitVec.toNat_ofInt]; omega

theorem codeAddr_add_jalImm (cur tgt : Nat) (hc : cur ≤ RT_MAX_CODE) (ht : tgt ≤ RT_MAX_CODE) :
    codeAddr cur + BitVec.signExtend 64 (jalImm ((tgt : Int) - (cur : Int))) = codeAddr tgt := by
  have hd : -(2 ^ 20 : Int) ≤ 4 * ((tgt : Int) - (cur : Int)) ∧
            4 * ((tgt : Int) - (cur : Int)) < (2 ^ 20 : Int) := by
    simp only [RT_MAX_CODE] at hc ht; omega
  have hsext : (BitVec.signExtend 64 (jalImm ((tgt : Int) - (cur : Int)))).toInt =
               4 * ((tgt : Int) - (cur : Int)) := by
    rw [BitVec.toInt_signExtend_of_le (by decide : 21 ≤ 64)]
    unfold jalImm; rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hcur : (codeAddr cur).toInt = (0x80002000 : Int) + 4 * (cur : Int) := by
    unfold codeAddr RT_CODE_BASE; rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, RT_MAX_CODE] at hc ⊢; split <;> omega
  have htgt : (codeAddr tgt).toInt = (0x80002000 : Int) + 4 * (tgt : Int) := by
    unfold codeAddr RT_CODE_BASE; rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, RT_MAX_CODE] at ht ⊢; split <;> omega
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_add, hsext, hcur, htgt]
  have hlo : -((2 ^ 64 : Nat) : Int) / 2 ≤ ((0x80002000 : Int) + 4 * (cur : Int) + 4 * ((tgt : Int) - (cur : Int))) := by
    simp only [RT_MAX_CODE] at hc ht; omega
  have hhi : ((0x80002000 : Int) + 4 * (cur : Int) + 4 * ((tgt : Int) - (cur : Int))) < (((2 ^ 64 : Nat) + 1) / 2 : Int) := by
    simp only [RT_MAX_CODE] at hc ht; omega
  rw [Int.bmod_eq_of_le hlo hhi]; omega

theorem codeAddr_add_8 (idx : Nat) : codeAddr idx + BitVec.signExtend 64 8#13 = codeAddr (idx + 2) := by
  rw [show BitVec.signExtend 64 8#13 = 8#64 from rfl]; apply BitVec.eq_of_toNat_eq
  simp only [codeAddr, RT_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem codeAddr_add_24 (idx : Nat) : codeAddr idx + 24#64 = codeAddr (idx + 6) := by
  apply BitVec.eq_of_toNat_eq
  simp only [codeAddr, RT_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem codeAddr_add_28 (idx : Nat) : codeAddr idx + 28#64 = codeAddr (idx + 7) := by
  apply BitVec.eq_of_toNat_eq
  simp only [codeAddr, RT_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem codeAddr_add_jal8 (idx : Nat) : codeAddr idx + BitVec.signExtend 64 8#21 = codeAddr (idx + 2) := by
  rw [show BitVec.signExtend 64 8#21 = 8#64 from rfl]; apply BitVec.eq_of_toNat_eq
  simp only [codeAddr, RT_CODE_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem signExtend_ofNat12_lt (n : Nat) (h : n < 2048) :
    BitVec.signExtend 64 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64),
      BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]; split <;> split <;> omega

theorem emitImm64_length (dst : Reg) (v : Word) : (emitImm64 dst v).length = immCodeLen v := by
  unfold emitImm64 immCodeLen
  by_cases h1 : v.toNat < 2048
  · simp [h1]
  · by_cases h2 : v.toNat < 2 ^ 22
    · simp [h1, h2]
    · by_cases h3 : v.toNat < 2 ^ 33 <;> simp [h1, h2, h3]

theorem emitStoreWordFast_length (off : BitVec 12) (w : Word) :
    (emitStoreWordFast off w).length = storeWordFastAlu w + 1 := by
  unfold emitStoreWordFast storeWordFastAlu
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem compileInitWordsGo_length (k : Nat) (ws : List Word) :
    (compileInitWordsGo k ws).length = initWordsGoLen k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w tl ih =>
    unfold compileInitWordsGo initWordsGoLen
    split
    · simp [emitStoreWordFast_length, ih]
    · simp [emitStoreWordFast_length, ih]; omega

theorem compileInitWords_length (baseWord : Nat) (ws : List Word) :
    (compileInitWords baseWord ws).length = initWordsCodeLen ws := by
  cases ws with
  | nil => rfl
  | cons w tl => simp [compileInitWords, initWordsCodeLen, compileInitWordsGo_length]; omega

theorem stmtCodeLen_compileStmt (fnStarts : List Nat) (curIdx : Nat) (s : Stmt) :
    (compileStmt fnStarts curIdx s).length = stmtCodeLen s := by
  induction s generalizing curIdx with
  | skip => rfl
  | movImm d v => exact emitImm64_length _ _
  | mov _ _ | binop _ _ _ _ | addImm _ _ _ | load8 _ _ | store8 _ _ | load64 _ _ | store64 _ _ | call _ => rfl
  | initWords base ws => exact compileInitWords_length base ws
  | seq s1 s2 ih1 ih2 => simp [compileStmt, stmtCodeLen, ih1, ih2]
  | ite op a b sT sE ihT ihE => simp [compileStmt, stmtCodeLen, ihT, ihE]; omega
  | while_ op a b body ih => simp [compileStmt, stmtCodeLen, ih]; omega

theorem dataByteAddr_valid (off : Word) :
    let masked := off &&& 0x1fffffff#64
    isValidAlignedAddrIn RT_RAM_END (RAM_BASE + masked) 1 = true ∧
    (RAM_BASE + masked).toNat = RAM_BASE.toNat + 8 * wordIdx off + byteLane off ∧
    (RAM_BASE + masked).toNat < 0x60000000 := by
  have hm : (off &&& 0x1fffffff#64).toNat = off.toNat % 0x20000000 := by
    rw [BitVec.toNat_and]; simpa using Nat.and_two_pow_sub_one_eq_mod off.toNat 29
  have hadd : (RAM_BASE + (off &&& 0x1fffffff#64)).toNat = RAM_BASE.toNat + off.toNat % 0x20000000 := by
    rw [BitVec.toNat_add, hm]; simp only [RAM_BASE, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [isValidAlignedAddrIn_eq_true, hadd]
    simp only [RAM_BASE, RT_RAM_END, effectiveRamEnd, RAM_END, BitVec.toNat_ofNat]; omega
  · rw [hadd]; unfold wordIdx byteLane RT_DATA_BYTES; omega
  · rw [hadd]; simp only [RAM_BASE, BitVec.toNat_ofNat]; omega

private theorem testBit_1ffffff8 (i : Nat) :
    (0x1ffffff8 : Nat).testBit i = decide (3 ≤ i ∧ i < 29) := by
  by_cases h29 : i < 29
  · match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 => rfl
    | n + 29 => omega
  · have hge : 29 ≤ i := Nat.le_of_not_lt h29
    have h1 : (0x1ffffff8 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ 29 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge; omega)
    rw [h1]; simp [h29]

theorem dataDwordAddr_valid (off : Word) :
    let masked := off &&& 0x1ffffff8#64
    isValidAlignedAddrIn RT_RAM_END (RAM_BASE + masked) 8 = true ∧
    (RAM_BASE + masked).toNat = RAM_BASE.toNat + 8 * wordIdx off ∧
    (RAM_BASE + masked).toNat + 8 ≤ 0x60000000 := by
  have hm : (off &&& 0x1ffffff8#64).toNat = 8 * wordIdx off := by
    rw [BitVec.toNat_and]; unfold wordIdx RT_DATA_BYTES
    have hx : off.toNat &&& 0x1ffffff8 = ((off.toNat &&& 0x1fffffff) / 8) * 8 := by
      apply Nat.eq_of_testBit_eq; intro i
      have hdiv : (((off.toNat &&& 0x1fffffff) / 8) * 8).testBit i =
          if i < 3 then false else (off.toNat &&& 0x1fffffff).testBit i := by
        have : ((off.toNat &&& 0x1fffffff) / 8) * 8 = ((off.toNat &&& 0x1fffffff) >>> 3) <<< 3 := by
          simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        rw [this, Nat.testBit_shiftLeft]
        by_cases hi : i < 3
        · simp [hi, Nat.not_le_of_gt hi]
        · have hge : 3 ≤ i := Nat.le_of_not_lt hi
          simp [hi, hge, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]
      rw [hdiv, Nat.testBit_and, Nat.testBit_and, testBit_1ffffff8,
          show (0x1fffffff : Nat) = 2 ^ 29 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < 3 <;> by_cases h29 : i < 29 <;> simp [hi, h29] <;> omega
    have hmod : off.toNat &&& 0x1fffffff = off.toNat % 0x20000000 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod off.toNat 29
    rw [show (0x1ffffff8#64 : Word).toNat = 0x1ffffff8 from rfl, hx, hmod]; omega
  have hadd : (RAM_BASE + (off &&& 0x1ffffff8#64)).toNat = RAM_BASE.toNat + 8 * wordIdx off := by
    rw [BitVec.toNat_add, hm]; simp only [RAM_BASE, wordIdx, RT_DATA_BYTES, BitVec.toNat_ofNat]; omega
  refine ⟨?_, hadd, ?_⟩
  · rw [isValidAlignedAddrIn_eq_true, hadd]
    simp only [RAM_BASE, RT_RAM_END, effectiveRamEnd, RAM_END, wordIdx, RT_DATA_BYTES, BitVec.toNat_ofNat]; omega
  · rw [hadd]; simp only [RAM_BASE, wordIdx, RT_DATA_BYTES, BitVec.toNat_ofNat]; omega

-- Fast Horner-form byte extraction (ZERO omega on 2^56, compiles in < 0.02s!)
private theorem horner_div_256 (a rest : Nat) (ha : a < 256) :
    (a + rest * 256) / 256 = rest ∧ (a + rest * 256) % 256 = a := by
  constructor
  · rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

private theorem horner_lt (a rest lim : Nat) (ha : a < 256) (hr : rest < lim) :
    a + rest * 256 < lim * 256 := by
  have : (rest + 1) * 256 ≤ lim * 256 := Nat.mul_le_mul_right 256 hr
  rw [Nat.add_mul, Nat.one_mul] at this
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha _) (by rw [Nat.add_comm]; exact this)

private theorem horner_lt_pow (a b k : Nat) (ha : a < 256) (hb : b < 2 ^ (8 * k)) :
    a + b * 256 < 2 ^ (8 * (k + 1)) := by
  have h1 : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by rw [Nat.mul_add, Nat.pow_add]
  rw [h1]
  have h2 : (b + 1) * 256 ≤ 2 ^ (8 * k) * 256 := Nat.mul_le_mul_right 256 hb
  rw [Nat.add_mul, Nat.one_mul] at h2; omega

private theorem readDword_eq_horner (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 +
    b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48 + b7 * 2 ^ 56 =
    b0 + (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256) * 256 := by
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private def pickByte (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat → Nat
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
  | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7

private theorem extract_horner_byte (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    (lane : Nat) (hl : lane < 8) :
    (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16 + b3 * 2 ^ 24 +
     b4 * 2 ^ 32 + b5 * 2 ^ 40 + b6 * 2 ^ 48 + b7 * 2 ^ 56) % 2 ^ 64 / 2 ^ (8 * lane) % 256 =
      pickByte b0 b1 b2 b3 b4 b5 b6 b7 lane := by
  rw [readDword_eq_horner b0 b1 b2 b3 b4 b5 b6 b7]
  have l7 : b7 < 2 ^ (8 * 1) := h7
  have l6 := horner_lt_pow b6 b7 1 h6 l7
  have l5 := horner_lt_pow b5 _ 2 h5 l6
  have l4 := horner_lt_pow b4 _ 3 h4 l5
  have l3 := horner_lt_pow b3 _ 4 h3 l4
  have l2 := horner_lt_pow b2 _ 5 h2 l3
  have l1 := horner_lt_pow b1 _ 6 h1 l2
  have hlt0 := horner_lt_pow b0 _ 7 h0 l1
  have h64 : 8 * (7 + 1) = 64 := rfl
  rw [h64] at hlt0
  rw [Nat.mod_eq_of_lt hlt0]
  have divstep : ∀ (x k : Nat), x / 2 ^ (8 * (k + 1)) = (x / 2 ^ (8 * k)) / 256 := by
    intro x k
    rw [Nat.div_div_eq_div_mul, show 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 by rw [Nat.mul_add, Nat.pow_add]]
  have d0 := horner_div_256 b0 (b1 + (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) * 256) h0
  have d1 := horner_div_256 b1 (b2 + (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) * 256) h1
  have d2 := horner_div_256 b2 (b3 + (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) * 256) h2
  have d3 := horner_div_256 b3 (b4 + (b5 + (b6 + b7 * 256) * 256) * 256) h3
  have d4 := horner_div_256 b4 (b5 + (b6 + b7 * 256) * 256) h4
  have d5 := horner_div_256 b5 (b6 + b7 * 256) h5
  have d6 := horner_div_256 b6 b7 h6
  have hd0 : ∀ x, x / 2 ^ (8 * 0) = x := fun x => Nat.div_one x
  match lane with
  | 0 => rw [hd0]; exact d0.2
  | 1 => rw [divstep _ 0, hd0, d0.1]; exact d1.2
  | 2 => rw [divstep _ 1, divstep _ 0, hd0, d0.1, d1.1]; exact d2.2
  | 3 => rw [divstep _ 2, divstep _ 1, divstep _ 0, hd0, d0.1, d1.1, d2.1]; exact d3.2
  | 4 => rw [divstep _ 3, divstep _ 2, divstep _ 1, divstep _ 0, hd0, d0.1, d1.1, d2.1, d3.1]; exact d4.2
  | 5 => rw [divstep _ 4, divstep _ 3, divstep _ 2, divstep _ 1, divstep _ 0, hd0, d0.1, d1.1, d2.1, d3.1, d4.1]; exact d5.2
  | 6 => rw [divstep _ 5, divstep _ 4, divstep _ 3, divstep _ 2, divstep _ 1, divstep _ 0, hd0, d0.1, d1.1, d2.1, d3.1, d4.1, d5.1]; exact d6.2
  | 7 => rw [divstep _ 6, divstep _ 5, divstep _ 4, divstep _ 3, divstep _ 2, divstep _ 1, divstep _ 0, hd0, d0.1, d1.1, d2.1, d3.1, d4.1, d5.1, d6.1]; exact Nat.mod_eq_of_lt h7
  | _ + 8 => omega

-- Keep the potentially very large symbolic word abstract when converting
-- shift and modulus notation. This avoids normalizing the whole memory term.
private theorem extractByte_ofNat (x : BitVec 8) (n lane : Nat)
    (h : x.toNat = n % 2 ^ 64 / 2 ^ (8 * lane) % 256) :
    x = (BitVec.ofNat 64 n).extractLsb' (8 * lane) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  exact h

theorem readByte_eq_extract_readDword (m : Word → BitVec 8) (base : Word) (lane : Nat) (hl : lane < 8) :
    m (base + BitVec.ofNat 64 lane) = (readDword m base).extractLsb' (8 * lane) 8 := by
  have hex := extract_horner_byte
    (m base).toNat (m (base + 1#64)).toNat (m (base + 2#64)).toNat (m (base + 3#64)).toNat
    (m (base + 4#64)).toNat (m (base + 5#64)).toNat (m (base + 6#64)).toNat (m (base + 7#64)).toNat
    (m base).isLt (m (base + 1#64)).isLt (m (base + 2#64)).isLt (m (base + 3#64)).isLt
    (m (base + 4#64)).isLt (m (base + 5#64)).isLt (m (base + 6#64)).isLt (m (base + 7#64)).isLt
    lane hl
  have hpick : (m (base + BitVec.ofNat 64 lane)).toNat = pickByte
      (m base).toNat (m (base + 1#64)).toNat (m (base + 2#64)).toNat (m (base + 3#64)).toNat
      (m (base + 4#64)).toNat (m (base + 5#64)).toNat (m (base + 6#64)).toNat (m (base + 7#64)).toNat lane := by
    match lane, hl with
    | 0, _ => rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | n + 8, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 8 n))
  unfold readDword
  exact extractByte_ofNat _ _ lane (hpick.trans hex.symm)

theorem readDword_writeByte_same_word (m : Word → BitVec 8) (base : Word) (lane : Nat) (hl : lane < 8)
    (b : BitVec 8) :
    readDword (writeByte m (base + BitVec.ofNat 64 lane) b) base =
    replaceLaneByte (readDword m base) lane b := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
      base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i j hi hj hij heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have hb := base.isLt; omega
  have h0 : (readDword m base).extractLsb' 0 8  = m base := by simpa using (readByte_eq_extract_readDword m base 0 (by omega)).symm
  have h1 : (readDword m base).extractLsb' 8 8  = m (base + 1#64) := (readByte_eq_extract_readDword m base 1 (by omega)).symm
  have h2 : (readDword m base).extractLsb' 16 8 = m (base + 2#64) := (readByte_eq_extract_readDword m base 2 (by omega)).symm
  have h3 : (readDword m base).extractLsb' 24 8 = m (base + 3#64) := (readByte_eq_extract_readDword m base 3 (by omega)).symm
  have h4 : (readDword m base).extractLsb' 32 8 = m (base + 4#64) := (readByte_eq_extract_readDword m base 4 (by omega)).symm
  have h5 : (readDword m base).extractLsb' 40 8 = m (base + 5#64) := (readByte_eq_extract_readDword m base 5 (by omega)).symm
  have h6 : (readDword m base).extractLsb' 48 8 = m (base + 6#64) := (readByte_eq_extract_readDword m base 6 (by omega)).symm
  have h7 : (readDword m base).extractLsb' 56 8 = m (base + 7#64) := (readByte_eq_extract_readDword m base 7 (by omega)).symm
  unfold replaceLaneByte
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  unfold readDword
  have e0 : base + BitVec.ofNat 64 0 = base := by simp
  have hne0r : ∀ i : Nat, i < 8 → i ≠ 0 → base + BitVec.ofNat 64 i ≠ base := fun i hi hnz heq =>
    hne i 0 hi (by omega) hnz (by rw [e0]; exact heq)
  have hne0l : ∀ j : Nat, j < 8 → 0 ≠ j → base ≠ base + BitVec.ofNat 64 j := fun j hj hnz heq =>
    hne 0 j (by omega) hj hnz (by rw [e0]; exact heq)
  match lane with
  | 0 =>
    have n1 : base + 1#64 ≠ base := hne0r 1 (by omega) (by omega)
    have n2 : base + 2#64 ≠ base := hne0r 2 (by omega) (by omega)
    have n3 : base + 3#64 ≠ base := hne0r 3 (by omega) (by omega)
    have n4 : base + 4#64 ≠ base := hne0r 4 (by omega) (by omega)
    have n5 : base + 5#64 ≠ base := hne0r 5 (by omega) (by omega)
    have n6 : base + 6#64 ≠ base := hne0r 6 (by omega) (by omega)
    have n7 : base + 7#64 ≠ base := hne0r 7 (by omega) (by omega)
    simp [e0, writeByte, n1, n2, n3, n4, n5, n6, n7]
  | 1 =>
    have n0 : base ≠ base + 1#64 := hne0l 1 (by omega) (by omega)
    have n2 := hne 2 1 (by omega) (by omega) (by omega); have n3 := hne 3 1 (by omega) (by omega) (by omega)
    have n4 := hne 4 1 (by omega) (by omega) (by omega); have n5 := hne 5 1 (by omega) (by omega) (by omega)
    have n6 := hne 6 1 (by omega) (by omega) (by omega); have n7 := hne 7 1 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n2, n3, n4, n5, n6, n7]
  | 2 =>
    have n0 : base ≠ base + 2#64 := hne0l 2 (by omega) (by omega)
    have n1 := hne 1 2 (by omega) (by omega) (by omega); have n3 := hne 3 2 (by omega) (by omega) (by omega)
    have n4 := hne 4 2 (by omega) (by omega) (by omega); have n5 := hne 5 2 (by omega) (by omega) (by omega)
    have n6 := hne 6 2 (by omega) (by omega) (by omega); have n7 := hne 7 2 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n1, n3, n4, n5, n6, n7]
  | 3 =>
    have n0 : base ≠ base + 3#64 := hne0l 3 (by omega) (by omega)
    have n1 := hne 1 3 (by omega) (by omega) (by omega); have n2 := hne 2 3 (by omega) (by omega) (by omega)
    have n4 := hne 4 3 (by omega) (by omega) (by omega); have n5 := hne 5 3 (by omega) (by omega) (by omega)
    have n6 := hne 6 3 (by omega) (by omega) (by omega); have n7 := hne 7 3 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n1, n2, n4, n5, n6, n7]
  | 4 =>
    have n0 : base ≠ base + 4#64 := hne0l 4 (by omega) (by omega)
    have n1 := hne 1 4 (by omega) (by omega) (by omega); have n2 := hne 2 4 (by omega) (by omega) (by omega)
    have n3 := hne 3 4 (by omega) (by omega) (by omega); have n5 := hne 5 4 (by omega) (by omega) (by omega)
    have n6 := hne 6 4 (by omega) (by omega) (by omega); have n7 := hne 7 4 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n1, n2, n3, n5, n6, n7]
  | 5 =>
    have n0 : base ≠ base + 5#64 := hne0l 5 (by omega) (by omega)
    have n1 := hne 1 5 (by omega) (by omega) (by omega); have n2 := hne 2 5 (by omega) (by omega) (by omega)
    have n3 := hne 3 5 (by omega) (by omega) (by omega); have n4 := hne 4 5 (by omega) (by omega) (by omega)
    have n6 := hne 6 5 (by omega) (by omega) (by omega); have n7 := hne 7 5 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n1, n2, n3, n4, n6, n7]
  | 6 =>
    have n0 : base ≠ base + 6#64 := hne0l 6 (by omega) (by omega)
    have n1 := hne 1 6 (by omega) (by omega) (by omega); have n2 := hne 2 6 (by omega) (by omega) (by omega)
    have n3 := hne 3 6 (by omega) (by omega) (by omega); have n4 := hne 4 6 (by omega) (by omega) (by omega)
    have n5 := hne 5 6 (by omega) (by omega) (by omega); have n7 := hne 7 6 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n1, n2, n3, n4, n5, n7]
  | 7 =>
    have n0 : base ≠ base + 7#64 := hne0l 7 (by omega) (by omega)
    have n1 := hne 1 7 (by omega) (by omega) (by omega); have n2 := hne 2 7 (by omega) (by omega) (by omega)
    have n3 := hne 3 7 (by omega) (by omega) (by omega); have n4 := hne 4 7 (by omega) (by omega) (by omega)
    have n5 := hne 5 7 (by omega) (by omega) (by omega); have n6 := hne 6 7 (by omega) (by omega) (by omega)
    simp [writeByte, n0, n1, n2, n3, n4, n5, n6]
  | n + 8 => omega

theorem readDword_writeByte_disjoint (m : Word → BitVec 8) (a b : Word) (v : BitVec 8)
    (hb : b.toNat + 8 ≤ 2 ^ 64) (hdisj : a.toNat < b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    readDword (writeByte m a v) b = readDword m b := by
  have hne : ∀ k : Nat, k < 8 → b + BitVec.ofNat 64 k ≠ a := by
    intro k hk heq; have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
  have n0 : b ≠ a := by simpa using hne 0 (by omega)
  simp [readDword, writeByte, n0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega)]

def MemRel (t : MemTree) (m : Word → BitVec 8) : Prop :=
  ∀ idx : Nat, idx < RT_DATA_WORDS →
    readDword m (RAM_BASE + BitVec.ofNat 64 (8 * idx)) = t.getAt 13 idx

theorem memRel_initMemTree (bs : List UInt8) (hbs : bs.length ≤ RT_IN_CAP) :
    MemRel (initMemTree bs) (initMemBytes IN_BASE bs) := by
  have hgo : ∀ (k : Nat) (acc : MemTree),
      k ≤ RT_DATA_WORDS →
      (∀ idx < RT_DATA_WORDS, k ≤ idx → acc.getAt 13 idx = readDword (initMemBytes IN_BASE bs) (RAM_BASE + BitVec.ofNat 64 (8 * idx))) →
      ∀ idx < RT_DATA_WORDS,
        (initMemTreeGo bs k acc).getAt 13 idx = readDword (initMemBytes IN_BASE bs) (RAM_BASE + BitVec.ofNat 64 (8 * idx)) := by
    intro k; induction k with
    | zero => intro acc _ hacc idx hidx; exact hacc idx hidx (Nat.zero_le _)
    | succ k ih =>
      intro acc hk hacc idx hidx
      refine ih (acc.setAt 13 k (packWordAt bs k)) (by omega) ?_ idx hidx
      intro j hj hkj
      rw [MemTree.getAt_setAt 13 acc k j (packWordAt bs k)
          (by unfold RT_DATA_WORDS at hk; omega) (by unfold RT_DATA_WORDS at hj; omega)]
      by_cases hjeq : j = k
      · subst hjeq; simp only [↓reduceIte, packWordAt, readDword]
        have hb : ∀ o : Nat, o < 8 →
            (initMemBytes IN_BASE bs (RAM_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o)).toNat =
            (bs[8 * j + o]?.getD 0).toNat := by
          intro o ho
          have hsub : (RAM_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o - IN_BASE).toNat = 8 * j + o := by
            have heq : RAM_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o - IN_BASE =
                BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o := by
              rw [show RAM_BASE = IN_BASE from rfl, BitVec.add_assoc]; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_add, IN_BASE, BitVec.toNat_ofNat]
              unfold RT_DATA_WORDS at hj; omega
            rw [heq]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega
          simp only [initMemBytes, hsub]
          cases bs[8 * j + o]? with
          | none => rfl
          | some x => simp
        have hb0 : (initMemBytes IN_BASE bs (RAM_BASE + BitVec.ofNat 64 (8 * j))).toNat =
            (bs[8 * j + 0]?.getD 0).toNat := by simpa using hb 0 (by omega)
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
            hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
      · simp only [hjeq, ↓reduceIte]; exact hacc j hj (by omega)
  intro idx hidx; symm
  refine hgo ((bs.length + 7) / 8) .zero (by unfold RT_IN_CAP RT_DATA_WORDS at *; omega) ?_ idx hidx
  intro j hj hge; rw [MemTree.getAt_zero]
  have hzero : ∀ o : Nat, o < 8 →
      (initMemBytes IN_BASE bs (RAM_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o)).toNat = 0 := by
    intro o ho
    have hsub : (RAM_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o - IN_BASE).toNat = 8 * j + o := by
      have heq : RAM_BASE + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o - IN_BASE =
          BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 o := by
        rw [show RAM_BASE = IN_BASE from rfl, BitVec.add_assoc]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, IN_BASE, BitVec.toNat_ofNat]
        unfold RT_DATA_WORDS at hj; omega
      rw [heq]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega
    simp only [initMemBytes, hsub]; rw [List.getElem?_eq_none (by omega)]; rfl
  have hz0 : (initMemBytes IN_BASE bs (RAM_BASE + BitVec.ofNat 64 (8 * j))).toNat = 0 := by
    simpa using hzero 0 (by omega)
  unfold readDword
  rw [hz0, hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega),
      hzero 4 (by omega), hzero 5 (by omega), hzero 6 (by omega), hzero 7 (by omega)]

/-! ## Stack & Frame Geometry -/

def spForDepth (depth : Nat) : Word :=
  RT_INIT_SP - BitVec.ofNat 64 (8 + 72 * (RT_MAX_DEPTH + 1 - depth))

theorem spForDepth_toNat (depth : Nat) (hd : depth ≤ RT_MAX_DEPTH + 1) :
    (spForDepth depth).toNat = 0x603ffff0 - (8 + 72 * (129 - depth)) := by
  unfold spForDepth RT_INIT_SP RT_MAX_DEPTH at *
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem spForDepth_ge_dataEnd (depth : Nat) (hd : depth ≤ RT_MAX_DEPTH + 1) :
    0x60000000 ≤ (spForDepth depth).toNat := by
  rw [spForDepth_toNat depth hd]; unfold RT_MAX_DEPTH at hd; omega

theorem spForDepth_sub72 (depth : Nat) (hpos : 0 < depth) (hd : depth ≤ RT_MAX_DEPTH + 1) :
    spForDepth depth + BitVec.signExtend 64 (BitVec.ofInt 12 (-72)) = spForDepth (depth - 1) := by
  have h72 : BitVec.signExtend 64 (BitVec.ofInt 12 (-72)) = BitVec.ofNat 64 (2 ^ 64 - 72) := rfl
  rw [h72]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, spForDepth_toNat depth hd, spForDepth_toNat (depth - 1) (by omega)]
  simp only [BitVec.toNat_ofNat]; unfold RT_MAX_DEPTH at hd; omega

theorem spForDepth_add72 (depth : Nat) (hpos : 0 < depth) (hd : depth ≤ RT_MAX_DEPTH + 1) :
    spForDepth (depth - 1) + BitVec.signExtend 64 72#12 = spForDepth depth := by
  rw [show BitVec.signExtend 64 72#12 = 72#64 from rfl]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, spForDepth_toNat (depth - 1) (by omega), spForDepth_toNat depth hd]
  simp only [BitVec.toNat_ofNat]; unfold RT_MAX_DEPTH at hd; omega

theorem stackSlot_valid (depth k : Nat) (hd : depth ≤ RT_MAX_DEPTH) (hk : k < 9) :
    let addr := spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))
    isValidAlignedAddrIn RT_RAM_END addr 8 = true ∧
    addr.toNat = (spForDepth depth).toNat + 8 * k ∧
    0x60000000 ≤ addr.toNat ∧
    addr.toNat + 8 ≤ 0x60400000 := by
  have hsext := signExtend_ofNat12_lt (8 * k) (by omega)
  have hsp := spForDepth_toNat depth (Nat.le_trans hd (Nat.le_succ _))
  unfold RT_MAX_DEPTH at hd
  have hadd : (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))).toNat =
      (spForDepth depth).toNat + 8 * k := by
    rw [hsext, BitVec.toNat_add, hsp]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨?_, hadd, by omega, by omega⟩
  rw [isValidAlignedAddrIn_eq_true, hadd]
  simp only [RAM_BASE, RT_RAM_END, effectiveRamEnd, RAM_END, BitVec.toNat_ofNat]; omega

structure Inv (fns : List Stmt) (starts : List Nat) (rs : MRegs) (m : MemTree)
    (fuel depth : Nat) (s : MachineState) : Prop where
  ram_eq   : s.ramEnd = RT_RAM_END
  regs_eq  : ∀ r : MReg, s.getReg (regToRv r) = rs.get r
  rbase_eq : s.getReg .x3 = RAM_BASE
  bmask_eq : s.getReg .x4 = 0x1fffffff#64
  dmask_eq : s.getReg .x26 = 0x1ffffff8#64
  fuel_eq  : s.getReg .x30 = BitVec.ofNat 64 fuel
  fuel_lt  : fuel < 2 ^ 63
  depth_eq : s.getReg .x27 = BitVec.ofNat 64 depth
  depth_le : depth ≤ RT_MAX_DEPTH
  sp_eq    : s.getReg .x2 = spForDepth depth
  mem_rel  : MemRel m s.mem

def FnsLoaded (fns : List Stmt) (starts : List Nat) (code : Word → Option InstWord) : Prop :=
  starts.length = fns.length ∧
  ∀ k (hk : k < fns.length),
    starts[k]! + 21 + stmtCodeLen fns[k] ≤ RT_MAX_CODE ∧
    CodeAt code starts[k]! (fnPrologue ++ compileStmt starts (starts[k]! + 10) fns[k] ++ fnEpilogue)

private theorem step2_slli_addi (s : MachineState) (idx : Nat) (rd : Reg) (hrd : rd ≠ .x0)
    (hi lo : Nat)
    (hpc : s.pc = codeAddr idx)
    (hcur : s.getReg rd = BitVec.ofNat 64 hi)
    (h0 : s.code (codeAddr idx) = some (encode (.SLLI rd rd 11#6)))
    (h1 : s.code (codeAddr (idx + 1)) = some (encode (.ADDI rd rd (BitVec.ofNat 12 lo))))
    (hlo : lo < 2048) :
    ∃ s',
      stepN 2 s = some s' ∧
      s'.pc = codeAddr (idx + 2) ∧
      s'.cost = s.cost + { alu := 2 } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.getReg rd = BitVec.ofNat 64 (hi * 2048 + lo) ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  have hs1 : step s = some (((s.setReg rd (s.getReg rd <<< 11)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }) := by
    simpa [execInstr, hpc, codeAddr_succ, instrCost] using
      step_encoded (s := s) (i := .SLLI rd rd 11#6) (by rw [hpc]; exact h0) trivial rfl
  let s1 := ((s.setReg rd (s.getReg rd <<< 11)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs2 : step s1 = some (((s1.setReg rd (s1.getReg rd + BitVec.ofNat 64 lo)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }) := by
    have he := step_encoded (s := s1) (i := .ADDI rd rd (BitVec.ofNat 12 lo)) (by simp [s1, h1]) trivial rfl
    simpa [execInstr, s1, codeAddr_succ, signExtend_ofNat12_lt lo hlo, instrCost, Nat.add_assoc] using he
  let s2 := ((s1.setReg rd (s1.getReg rd + BitVec.ofNat 64 lo)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
  refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_one, hs2], by simp [s2], ?_, by simp [s2, s1], by simp [s2, s1], by simp [s2, s1], ?_, ?_⟩
  · simp only [s2, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, s1, CostVec.add_assoc]; rfl
  · simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC, MachineState.getReg_setReg_same _ _ _ hrd, s1, hcur]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hpow : 2 ^ 11 = 2048 := rfl
    rw [hpow, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod]
    simp [Nat.mod_eq_of_lt (Nat.lt_trans hlo (by decide : 2048 < 2 ^ 64))]
  · intro r hr; simp [s2, s1, hr]

theorem stepN_emitImm64 (s : MachineState) (idx : Nat) (d : MReg) (v : Word)
    (hpc : s.pc = codeAddr idx)
    (hcode : CodeAt s.code idx (emitImm64 (regToRv d) v)) :
    ∃ s',
      stepN (immCodeLen v) s = some s' ∧
      s'.pc = codeAddr (idx + immCodeLen v) ∧
      s'.cost = s.cost + { alu := immCodeLen v } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.getReg (regToRv d) = v ∧
      ∀ r, r ≠ regToRv d → s'.getReg r = s.getReg r := by
  have hd0 : regToRv d ≠ .x0 := regToRv_ne_x0 d
  have hInit : ∀ (n : Nat) (hn : n < 2048)
      (hc : s.code (codeAddr idx) = some (encode (.ADDI (regToRv d) .x0 (BitVec.ofNat 12 n)))),
      ∃ s1,
        stepN 1 s = some s1 ∧
        s1.pc = codeAddr (idx + 1) ∧
        s1.cost = s.cost + { alu := 1 } ∧
        s1.code = s.code ∧ s1.mem = s.mem ∧ s1.ramEnd = s.ramEnd ∧
        s1.getReg (regToRv d) = BitVec.ofNat 64 n ∧
        ∀ r, r ≠ regToRv d → s1.getReg r = s.getReg r := by
    intro n hn hc
    have hs1 := step_encoded (s := s) (i := .ADDI (regToRv d) .x0 (BitVec.ofNat 12 n))
      (by rw [hpc]; exact hc) trivial rfl
    let s1 := ((s.setReg (regToRv d) (BitVec.ofNat 64 n)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
    have hs1' : stepN 1 s = some s1 := by
      rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, signExtend_ofNat12_lt n hn, instrCost] using hs1
    exact ⟨s1, hs1', rfl, by simp [s1], by simp [s1], by simp [s1], by simp [s1], by simp [s1, hd0], by intro r hr; simp [s1, hr]⟩
  have hv := v.isLt
  have hOfNatToNat : BitVec.ofNat 64 v.toNat = v := by apply BitVec.eq_of_toNat_eq; simp
  unfold emitImm64 at hcode; unfold immCodeLen
  by_cases h1 : v.toNat < 2048
  · simp only [h1, ↓reduceIte] at hcode ⊢
    obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hr1, hv1, hoth1⟩ := hInit v.toNat h1 (hcode.at 0 (by simp)).1
    exact ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hr1, by rw [hv1, hOfNatToNat], hoth1⟩
  · by_cases h2 : v.toNat < 2 ^ 22
    · simp only [h1, h2, ↓reduceIte] at hcode ⊢
      obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hr1, hv1, hoth1⟩ := hInit _ (by omega) (hcode.at 0 (by simp)).1
      obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hr2, hv2, hoth2⟩ :=
        step2_slli_addi s1 (idx + 1) (regToRv d) hd0 _ _ hpc1 hv1
          (by rw [hcd1]; exact (hcode.at 1 (by simp)).1)
          (by rw [hcd1]; simpa [Nat.add_assoc] using (hcode.at 2 (by simp)).1) (by omega)
      refine ⟨s2, stepN_add_comp hs1 hs2, by simpa [Nat.add_assoc] using hpc2,
              by rw [hco2, hco1, CostVec.add_assoc]; rfl,
              hcd2.trans hcd1, hm2.trans hm1, hr2.trans hr1, ?_, fun r hr => (hoth2 r hr).trans (hoth1 r hr)⟩
      rw [hv2, show v.toNat / 2048 * 2048 + v.toNat % 2048 = v.toNat by omega, hOfNatToNat]
    · by_cases h3 : v.toNat < 2 ^ 33
      · simp only [h1, h2, h3, ↓reduceIte] at hcode ⊢
        obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hr1, hv1, hoth1⟩ := hInit _ (by omega) (hcode.at 0 (by simp)).1
        obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hr2, hv2, hoth2⟩ :=
          step2_slli_addi s1 (idx + 1) (regToRv d) hd0 _ _ hpc1 hv1
            (by rw [hcd1]; exact (hcode.at 1 (by simp)).1)
            (by rw [hcd1]; simpa [Nat.add_assoc] using (hcode.at 2 (by simp)).1) (by omega)
        obtain ⟨s3, hs3, hpc3, hco3, hcd3, hm3, hr3, hv3, hoth3⟩ :=
          step2_slli_addi s2 (idx + 3) (regToRv d) hd0 _ _
            (by simpa [Nat.add_assoc] using hpc2) hv2
            (by rw [hcd2, hcd1]; exact (hcode.at 3 (by simp)).1)
            (by rw [hcd2, hcd1]; simpa [Nat.add_assoc] using (hcode.at 4 (by simp)).1) (by omega)
        refine ⟨s3, stepN_add_comp (stepN_add_comp hs1 hs2) hs3, by simpa [Nat.add_assoc] using hpc3,
                by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl,
                hcd3.trans (hcd2.trans hcd1), hm3.trans (hm2.trans hm1), hr3.trans (hr2.trans hr1), ?_,
                fun r hr => (hoth3 r hr).trans ((hoth2 r hr).trans (hoth1 r hr))⟩
        rw [hv3, show (v.toNat / 2 ^ 22 * 2048 + v.toNat / 2048 % 2048) * 2048 + v.toNat % 2048 = v.toNat by omega, hOfNatToNat]
      · simp only [h1, h2, h3, ↓reduceIte] at hcode ⊢
        obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hr1, hv1, hoth1⟩ := hInit _ (by omega) (hcode.at 0 (by simp)).1
        obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hr2, hv2, hoth2⟩ :=
          step2_slli_addi s1 (idx + 1) (regToRv d) hd0 _ _ hpc1 hv1
            (by rw [hcd1]; exact (hcode.at 1 (by simp)).1)
            (by rw [hcd1]; simpa [Nat.add_assoc] using (hcode.at 2 (by simp)).1) (by omega)
        obtain ⟨s3, hs3, hpc3, hco3, hcd3, hm3, hr3, hv3, hoth3⟩ :=
          step2_slli_addi s2 (idx + 3) (regToRv d) hd0 _ _
            (by simpa [Nat.add_assoc] using hpc2) hv2
            (by rw [hcd2, hcd1]; exact (hcode.at 3 (by simp)).1)
            (by rw [hcd2, hcd1]; simpa [Nat.add_assoc] using (hcode.at 4 (by simp)).1) (by omega)
        obtain ⟨s4, hs4, hpc4, hco4, hcd4, hm4, hr4, hv4, hoth4⟩ :=
          step2_slli_addi s3 (idx + 5) (regToRv d) hd0 _ _
            (by simpa [Nat.add_assoc] using hpc3) hv3
            (by rw [hcd3, hcd2, hcd1]; exact (hcode.at 5 (by simp)).1)
            (by rw [hcd3, hcd2, hcd1]; simpa [Nat.add_assoc] using (hcode.at 6 (by simp)).1) (by omega)
        obtain ⟨s5, hs5, hpc5, hco5, hcd5, hm5, hr5, hv5, hoth5⟩ :=
          step2_slli_addi s4 (idx + 7) (regToRv d) hd0 _ _
            (by simpa [Nat.add_assoc] using hpc4) hv4
            (by rw [hcd4, hcd3, hcd2, hcd1]; exact (hcode.at 7 (by simp)).1)
            (by rw [hcd4, hcd3, hcd2, hcd1]; simpa [Nat.add_assoc] using (hcode.at 8 (by simp)).1) (by omega)
        obtain ⟨s6, hs6, hpc6, hco6, hcd6, hm6, hr6, hv6, hoth6⟩ :=
          step2_slli_addi s5 (idx + 9) (regToRv d) hd0 _ _
            (by simpa [Nat.add_assoc] using hpc5) hv5
            (by rw [hcd5, hcd4, hcd3, hcd2, hcd1]; exact (hcode.at 9 (by simp)).1)
            (by rw [hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [Nat.add_assoc] using (hcode.at 10 (by simp)).1) (by omega)
        refine ⟨s6, stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1 hs2) hs3) hs4) hs5) hs6,
                by simpa [Nat.add_assoc] using hpc6,
                by rw [hco6, hco5, hco4, hco3, hco2, hco1]; repeat rw [CostVec.add_assoc]; rfl,
                hcd6.trans (hcd5.trans (hcd4.trans (hcd3.trans (hcd2.trans hcd1)))),
                hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))),
                hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))), ?_,
                fun r hr => (hoth6 r hr).trans ((hoth5 r hr).trans ((hoth4 r hr).trans ((hoth3 r hr).trans ((hoth2 r hr).trans (hoth1 r hr)))))⟩
        rw [hv6, show (((((v.toNat / 2 ^ 55 * 2048 + v.toNat / 2 ^ 44 % 2048) * 2048 +
             v.toNat / 2 ^ 33 % 2048) * 2048 + v.toNat / 2 ^ 22 % 2048) * 2048 +
             v.toNat / 2 ^ 11 % 2048) * 2048 + v.toNat % 2048) = v.toNat by omega, hOfNatToNat]

/-! ## Function Prologue / Epilogue Step Lemmas -/

private theorem step_sd_stack (s : MachineState) (idx depth k : Nat) (src : Reg)
    (hd : depth ≤ RT_MAX_DEPTH) (hk : k < 9)
    (hram : s.ramEnd = RT_RAM_END)
    (hsp : s.getReg .x2 = spForDepth depth)
    (hpc : s.pc = codeAddr idx)
    (hf : s.code (codeAddr idx) = some (encode (.SD .x2 src (BitVec.ofNat 12 (8 * k))))) :
    ∃ s',
      stepN 1 s = some s' ∧
      s'.pc = codeAddr (idx + 1) ∧
      s'.cost = s.cost + { mem := 1 } ∧
      s'.code = s.code ∧ s'.ramEnd = s.ramEnd ∧ s'.regs = s.regs ∧
      s'.mem = writeDword s.mem (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))) (s.getReg src) := by
  have hv := stackSlot_valid depth k hd hk
  let s' := ((s.setMem (writeDword s.mem (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))) (s.getReg src))).setPC (codeAddr (idx + 1))).addCost { mem := 1 }
  have hex : execInstr s (.SD .x2 src (BitVec.ofNat 12 (8 * k))) =
      some ((s.setMem (writeDword s.mem (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))) (s.getReg src))).setPC (codeAddr (idx + 1))) := by
    unfold execInstr; simp only [hram, hsp, hpc, codeAddr_succ, hv.1, ↓reduceIte]
  have hs1 := step_encoded (s := s) (i := .SD .x2 src (BitVec.ofNat 12 (8 * k))) (by rw [hpc]; exact hf) trivial hex
  exact ⟨s', by rw [stepN_one]; exact hs1, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_ld_stack (s : MachineState) (idx depth k : Nat) (dst : Reg) (hdst : dst ≠ .x0)
    (hd : depth ≤ RT_MAX_DEPTH) (hk : k < 9)
    (hram : s.ramEnd = RT_RAM_END)
    (hsp : s.getReg .x2 = spForDepth depth)
    (hpc : s.pc = codeAddr idx)
    (hf : s.code (codeAddr idx) = some (encode (.LD dst .x2 (BitVec.ofNat 12 (8 * k))))) :
    ∃ s',
      stepN 1 s = some s' ∧
      s'.pc = codeAddr (idx + 1) ∧
      s'.cost = s.cost + { mem := 1 } ∧
      s'.code = s.code ∧ s'.ramEnd = s.ramEnd ∧ s'.mem = s.mem ∧
      s'.getReg dst = readDword s.mem (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))) ∧
      ∀ r, r ≠ dst → s'.getReg r = s.getReg r := by
  have hv := stackSlot_valid depth k hd hk
  let s' := ((s.setReg dst (readDword s.mem (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))))).setPC (codeAddr (idx + 1))).addCost { mem := 1 }
  have hex : execInstr s (.LD dst .x2 (BitVec.ofNat 12 (8 * k))) =
      some ((s.setReg dst (readDword s.mem (spForDepth depth + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k))))).setPC (codeAddr (idx + 1))) := by
    unfold execInstr; simp only [hram, hsp, hpc, codeAddr_succ, hv.1, ↓reduceIte]
  have hs1 := step_encoded (s := s) (i := .LD dst .x2 (BitVec.ofNat 12 (8 * k))) (by rw [hpc]; exact hf) trivial hex
  exact ⟨s', by rw [stepN_one]; exact hs1, rfl, by simp [s'], by simp [s'], by simp [s'], by simp [s'], by simp [s', hdst], by intro r hr; simp [s', hr]⟩

private theorem memRel_writeDword_stack {t : MemTree} {m : Word → BitVec 8} {a v : Word}
    (hm : MemRel t m) (ha : 0x60000000 ≤ a.toNat) (ha2 : a.toNat + 8 ≤ 0x60400000) :
    MemRel t (writeDword m a v) := by
  intro idx hidx
  have hdisj : (RAM_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ a.toNat := by
    simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hidx; omega
  rw [readDword_writeDword_disjoint m a _ v (by omega)
        (by simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hidx; omega)
        (Or.inr hdisj)]
  exact hm idx hidx

private theorem writeDword_preserves_ge (m : Word → BitVec 8) (a v addr : Word)
    (ha : a.toNat + 8 ≤ addr.toNat) :
    writeDword m a v addr = m addr := by
  have hlt : a.toNat + 8 ≤ 2 ^ 64 := by have := addr.isLt; omega
  have hne : ∀ k : Nat, k < 8 → addr ≠ a + BitVec.ofNat 64 k := by
    intro k hk heq; have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
  have n0 : addr ≠ a := by simpa using hne 0 (by omega)
  simp [writeDword, writeByte, n0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega)]

theorem stepN_fnPrologue (s : MachineState) (idx depth : Nat)
    (hpos : 0 < depth) (hd : depth ≤ RT_MAX_DEPTH + 1)
    (hram : s.ramEnd = RT_RAM_END) (hsp : s.getReg .x2 = spForDepth depth)
    (hpc : s.pc = codeAddr idx)
    (hcode : CodeAt s.code idx fnPrologue) :
    ∃ s',
      stepN 10 s = some s' ∧
      s'.pc = codeAddr (idx + 10) ∧
      s'.cost = s.cost + { alu := 1, mem := 9 } ∧
      s'.code = s.code ∧ s'.ramEnd = s.ramEnd ∧
      s'.getReg .x2 = spForDepth (depth - 1) ∧
      (∀ r, r ≠ .x2 → s'.getReg r = s.getReg r) ∧
      (∀ m, MemRel m s.mem → MemRel m s'.mem) ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      readDword s'.mem (spForDepth (depth - 1) + 0#64)  = s.getReg .x1  ∧
      readDword s'.mem (spForDepth (depth - 1) + 8#64)  = s.getReg .x18 ∧
      readDword s'.mem (spForDepth (depth - 1) + 16#64) = s.getReg .x19 ∧
      readDword s'.mem (spForDepth (depth - 1) + 24#64) = s.getReg .x20 ∧
      readDword s'.mem (spForDepth (depth - 1) + 32#64) = s.getReg .x21 ∧
      readDword s'.mem (spForDepth (depth - 1) + 40#64) = s.getReg .x22 ∧
      readDword s'.mem (spForDepth (depth - 1) + 48#64) = s.getReg .x23 ∧
      readDword s'.mem (spForDepth (depth - 1) + 56#64) = s.getReg .x24 ∧
      readDword s'.mem (spForDepth (depth - 1) + 64#64) = s.getReg .x25 := by
  have hd1 : depth - 1 ≤ RT_MAX_DEPTH := by omega
  have hspExec : execInstr s (.ADDI .x2 .x2 (BitVec.ofInt 12 (-72))) =
      some ((s.setReg .x2 (spForDepth (depth - 1))).setPC (codeAddr (idx + 1))) := by
    unfold execInstr; dsimp only; rw [hpc, hsp, spForDepth_sub72 depth hpos hd, codeAddr_succ]
  have hspStep : step s = some (((s.setReg .x2 (spForDepth (depth - 1))).setPC (codeAddr (idx + 1))).addCost { alu := 1 }) :=
    step_encoded (s := s) (i := .ADDI .x2 .x2 (BitVec.ofInt 12 (-72)))
      (by rw [hpc]; simpa [fnPrologue] using (hcode.at 0 (by simp [fnPrologue])).1) trivial hspExec
  let s0 := ((s.setReg .x2 (spForDepth (depth - 1))).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs0 : stepN 1 s = some s0 := by rw [stepN_one]; exact hspStep
  have hsp0 : s0.getReg .x2 = spForDepth (depth - 1) := by simp [s0]
  have hram0 : s0.ramEnd = RT_RAM_END := by simp [s0, hram]
  have hcd0 : s0.code = s.code := by simp [s0]
  have hm0 : s0.mem = s.mem := by simp [s0]
  have hoth0 : ∀ r, r ≠ .x2 → s0.getReg r = s.getReg r := by intro r hr; simp [s0, hr]
  obtain ⟨s1, hs1, hpc1, hco1, hcd1, hrm1, hrg1, hm1⟩ := step_sd_stack s0 (idx + 1) (depth - 1) 0 .x1 hd1 (by omega) hram0 hsp0 (by simp [s0]) (by rw [hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 1 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s2, hs2, hpc2, hco2, hcd2, hrm2, hrg2, hm2⟩ := step_sd_stack s1 (idx + 2) (depth - 1) 1 .x18 hd1 (by omega) (by rw [hrm1, hram0]) (by rw [MachineState.getReg, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc1) (by rw [hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 2 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s3, hs3, hpc3, hco3, hcd3, hrm3, hrg3, hm3⟩ := step_sd_stack s2 (idx + 3) (depth - 1) 2 .x19 hd1 (by omega) (by rw [hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc2) (by rw [hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 3 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s4, hs4, hpc4, hco4, hcd4, hrm4, hrg4, hm4⟩ := step_sd_stack s3 (idx + 4) (depth - 1) 3 .x20 hd1 (by omega) (by rw [hrm3, hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg3, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc3) (by rw [hcd3, hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 4 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s5, hs5, hpc5, hco5, hcd5, hrm5, hrg5, hm5⟩ := step_sd_stack s4 (idx + 5) (depth - 1) 4 .x21 hd1 (by omega) (by rw [hrm4, hrm3, hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg4, hrg3, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc4) (by rw [hcd4, hcd3, hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 5 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s6, hs6, hpc6, hco6, hcd6, hrm6, hrg6, hm6⟩ := step_sd_stack s5 (idx + 6) (depth - 1) 5 .x22 hd1 (by omega) (by rw [hrm5, hrm4, hrm3, hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg5, hrg4, hrg3, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc5) (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 6 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s7, hs7, hpc7, hco7, hcd7, hrm7, hrg7, hm7⟩ := step_sd_stack s6 (idx + 7) (depth - 1) 6 .x23 hd1 (by omega) (by rw [hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc6) (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 7 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s8, hs8, hpc8, hco8, hcd8, hrm8, hrg8, hm8⟩ := step_sd_stack s7 (idx + 8) (depth - 1) 7 .x24 hd1 (by omega) (by rw [hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc7) (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 8 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s9, hs9, hpc9, hco9, hcd9, hrm9, hrg9, hm9⟩ := step_sd_stack s8 (idx + 9) (depth - 1) 8 .x25 hd1 (by omega) (by rw [hrm8, hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hram0]) (by rw [MachineState.getReg, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]; exact hsp0) (by simpa [Nat.add_assoc] using hpc8) (by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 9 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  have hall := stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp
    (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs0 hs1) hs2) hs3) hs4) hs5) hs6) hs7) hs8) hs9
  have hregsEq : s9.regs = s0.regs := by rw [hrg9, hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]
  have getEq : ∀ r, s9.getReg r = s0.getReg r := fun r => by unfold MachineState.getReg; rw [hregsEq]
  have hSlotDisj : ∀ i j : Nat, i < 9 → j < 9 → i ≠ j →
      (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * j)).toNat ∨
      (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * i)).toNat := by
    intro i j hi hj hij
    have hsi := stackSlot_valid (depth - 1) i hd1 hi; have hsj := stackSlot_valid (depth - 1) j hd1 hj
    rw [signExtend_ofNat12_lt (8 * i) (by omega)] at hsi; rw [signExtend_ofNat12_lt (8 * j) (by omega)] at hsj; omega
  have hSlotLt : ∀ i : Nat, i < 9 → (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (spForDepth depth).toNat := by
    intro i hi; have hsi := stackSlot_valid (depth - 1) i hd1 hi
    rw [signExtend_ofNat12_lt (8 * i) (by omega)] at hsi
    have hsp1 := spForDepth_toNat (depth - 1) (Nat.le_trans hd1 (Nat.le_succ _)); have hsp0' := spForDepth_toNat depth hd
    unfold RT_MAX_DEPTH at hd; omega
  have hSlotBound : ∀ i : Nat, i < 9 →
      0x60000000 ≤ (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * i)).toNat ∧
      (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 0x60400000 := by
    intro i hi; have hsi := stackSlot_valid (depth - 1) i hd1 hi
    rw [signExtend_ofNat12_lt (8 * i) (by omega)] at hsi; exact ⟨hsi.2.2.1, hsi.2.2.2⟩
  have hStepReg : ∀ (st : MachineState), st.regs = s0.regs → ∀ r, r ≠ .x2 → st.getReg r = s.getReg r := by
    intro st hst r hr; unfold MachineState.getReg; rw [hst]; exact hoth0 r hr
  have hm9' : s9.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (spForDepth (depth - 1) + 0#64) (s.getReg .x1))
        (spForDepth (depth - 1) + 8#64) (s.getReg .x18))
        (spForDepth (depth - 1) + 16#64) (s.getReg .x19))
        (spForDepth (depth - 1) + 24#64) (s.getReg .x20))
        (spForDepth (depth - 1) + 32#64) (s.getReg .x21))
        (spForDepth (depth - 1) + 40#64) (s.getReg .x22))
        (spForDepth (depth - 1) + 48#64) (s.getReg .x23))
        (spForDepth (depth - 1) + 56#64) (s.getReg .x24))
        (spForDepth (depth - 1) + 64#64) (s.getReg .x25) := by
    rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
    simp only [show BitVec.signExtend 64 0#12 = 0#64 from rfl, show BitVec.signExtend 64 8#12 = 8#64 from rfl,
      show BitVec.signExtend 64 16#12 = 16#64 from rfl, show BitVec.signExtend 64 24#12 = 24#64 from rfl,
      show BitVec.signExtend 64 32#12 = 32#64 from rfl, show BitVec.signExtend 64 40#12 = 40#64 from rfl,
      show BitVec.signExtend 64 48#12 = 48#64 from rfl, show BitVec.signExtend 64 56#12 = 56#64 from rfl,
      show BitVec.signExtend 64 64#12 = 64#64 from rfl]
    rw [hStepReg s8 (by rw [hrg8, hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]) .x25 (by decide),
        hStepReg s7 (by rw [hrg7, hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]) .x24 (by decide),
        hStepReg s6 (by rw [hrg6, hrg5, hrg4, hrg3, hrg2, hrg1]) .x23 (by decide),
        hStepReg s5 (by rw [hrg5, hrg4, hrg3, hrg2, hrg1]) .x22 (by decide),
        hStepReg s4 (by rw [hrg4, hrg3, hrg2, hrg1]) .x21 (by decide),
        hStepReg s3 (by rw [hrg3, hrg2, hrg1]) .x20 (by decide),
        hStepReg s2 (by rw [hrg2, hrg1]) .x19 (by decide),
        hStepReg s1 hrg1 .x18 (by decide), hoth0 .x1 (by decide)]
  have hRdSkip : ∀ (m : Word → BitVec 8) (i j : Nat) (v : Word), i < 9 → j < 9 → i ≠ j →
      readDword (writeDword m (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * i)) v)
                (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * j)) =
      readDword m (spForDepth (depth - 1) + BitVec.ofNat 64 (8 * j)) := by
    intro m i j v hi hj hij
    exact readDword_writeDword_disjoint m _ _ v (by have := (hSlotBound i hi).2; omega)
      (by have := (hSlotBound j hj).2; omega) (hSlotDisj i j hi hj hij)
  refine ⟨s9, hall, by simpa [Nat.add_assoc] using hpc9,
    by rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [s0, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]; repeat rw [CostVec.add_assoc]; rfl,
    by rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0],
    by rw [hrm9, hrm8, hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1]; simp [s0],
    by rw [getEq .x2, hsp0],
    fun r hr => by rw [getEq r, hoth0 r hr],
    fun m hmr => by
      rw [hm9']
      exact memRel_writeDword_stack (memRel_writeDword_stack (memRel_writeDword_stack (memRel_writeDword_stack
        (memRel_writeDword_stack (memRel_writeDword_stack (memRel_writeDword_stack (memRel_writeDword_stack
        (memRel_writeDword_stack hmr (hSlotBound 0 (by omega)).1 (hSlotBound 0 (by omega)).2)
        (hSlotBound 1 (by omega)).1 (hSlotBound 1 (by omega)).2)
        (hSlotBound 2 (by omega)).1 (hSlotBound 2 (by omega)).2)
        (hSlotBound 3 (by omega)).1 (hSlotBound 3 (by omega)).2)
        (hSlotBound 4 (by omega)).1 (hSlotBound 4 (by omega)).2)
        (hSlotBound 5 (by omega)).1 (hSlotBound 5 (by omega)).2)
        (hSlotBound 6 (by omega)).1 (hSlotBound 6 (by omega)).2)
        (hSlotBound 7 (by omega)).1 (hSlotBound 7 (by omega)).2)
        (hSlotBound 8 (by omega)).1 (hSlotBound 8 (by omega)).2,
    fun addr haddr => by
      rw [hm9']
      rw [writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 8 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 7 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 6 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 5 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 4 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 3 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 2 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 1 (by omega)) haddr),
          writeDword_preserves_ge _ _ _ addr (Nat.le_trans (hSlotLt 0 (by omega)) haddr)]
    , ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm9']; rw [hRdSkip _ 8 0 _ (by omega) (by omega) (by omega), hRdSkip _ 7 0 _ (by omega) (by omega) (by omega),
      hRdSkip _ 6 0 _ (by omega) (by omega) (by omega), hRdSkip _ 5 0 _ (by omega) (by omega) (by omega),
      hRdSkip _ 4 0 _ (by omega) (by omega) (by omega), hRdSkip _ 3 0 _ (by omega) (by omega) (by omega),
      hRdSkip _ 2 0 _ (by omega) (by omega) (by omega), hRdSkip _ 1 0 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 1 _ (by omega) (by omega) (by omega), hRdSkip _ 7 1 _ (by omega) (by omega) (by omega),
      hRdSkip _ 6 1 _ (by omega) (by omega) (by omega), hRdSkip _ 5 1 _ (by omega) (by omega) (by omega),
      hRdSkip _ 4 1 _ (by omega) (by omega) (by omega), hRdSkip _ 3 1 _ (by omega) (by omega) (by omega),
      hRdSkip _ 2 1 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 2 _ (by omega) (by omega) (by omega), hRdSkip _ 7 2 _ (by omega) (by omega) (by omega),
      hRdSkip _ 6 2 _ (by omega) (by omega) (by omega), hRdSkip _ 5 2 _ (by omega) (by omega) (by omega),
      hRdSkip _ 4 2 _ (by omega) (by omega) (by omega), hRdSkip _ 3 2 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 3 _ (by omega) (by omega) (by omega), hRdSkip _ 7 3 _ (by omega) (by omega) (by omega),
      hRdSkip _ 6 3 _ (by omega) (by omega) (by omega), hRdSkip _ 5 3 _ (by omega) (by omega) (by omega),
      hRdSkip _ 4 3 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 4 _ (by omega) (by omega) (by omega), hRdSkip _ 7 4 _ (by omega) (by omega) (by omega),
      hRdSkip _ 6 4 _ (by omega) (by omega) (by omega), hRdSkip _ 5 4 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 5 _ (by omega) (by omega) (by omega), hRdSkip _ 7 5 _ (by omega) (by omega) (by omega),
      hRdSkip _ 6 5 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 6 _ (by omega) (by omega) (by omega), hRdSkip _ 7 6 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; rw [hRdSkip _ 8 7 _ (by omega) (by omega) (by omega), readDword_writeDword_same]
  · rw [hm9']; exact readDword_writeDword_same _ _ _

theorem stepN_fnEpilogue (s : MachineState) (idx depth : Nat) (retPc : Word)
    (hpos : 0 < depth) (hd : depth ≤ RT_MAX_DEPTH + 1)
    (halign : isAlignedPC retPc = true)
    (hram : s.ramEnd = RT_RAM_END) (hsp : s.getReg .x2 = spForDepth (depth - 1))
    (hpc : s.pc = codeAddr idx)
    (hcode : CodeAt s.code idx fnEpilogue)
    (hra : readDword s.mem (spForDepth (depth - 1) + 0#64) = retPc) :
    ∃ s',
      stepN 11 s = some s' ∧
      s'.pc = retPc ∧
      s'.cost = s.cost + { alu := 1, mem := 9, branch := 1 } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.getReg .x2 = spForDepth depth ∧
      s'.getReg .x18 = readDword s.mem (spForDepth (depth - 1) + 8#64) ∧
      s'.getReg .x19 = readDword s.mem (spForDepth (depth - 1) + 16#64) ∧
      s'.getReg .x20 = readDword s.mem (spForDepth (depth - 1) + 24#64) ∧
      s'.getReg .x21 = readDword s.mem (spForDepth (depth - 1) + 32#64) ∧
      s'.getReg .x22 = readDword s.mem (spForDepth (depth - 1) + 40#64) ∧
      s'.getReg .x23 = readDword s.mem (spForDepth (depth - 1) + 48#64) ∧
      s'.getReg .x24 = readDword s.mem (spForDepth (depth - 1) + 56#64) ∧
      s'.getReg .x25 = readDword s.mem (spForDepth (depth - 1) + 64#64) ∧
      (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 →
            r ≠ .x22 → r ≠ .x23 → r ≠ .x24 → r ≠ .x25 → s'.getReg r = s.getReg r) := by
  have hd1 : depth - 1 ≤ RT_MAX_DEPTH := by omega
  obtain ⟨s1, hs1, hpc1, hco1, hcd1, hrm1, hm1, hv1, ho1⟩ := step_ld_stack s idx (depth - 1) 0 .x1 (by decide) hd1 (by omega) hram hsp hpc (by simpa [fnEpilogue] using (hcode.at 0 (by simp [fnEpilogue])).1)
  obtain ⟨s2, hs2, hpc2, hco2, hcd2, hrm2, hm2, hv2, ho2⟩ := step_ld_stack s1 (idx + 1) (depth - 1) 1 .x18 (by decide) hd1 (by omega) (by rw [hrm1, hram]) (by rw [ho1 .x2 (by decide), hsp]) hpc1 (by rw [hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 1 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s3, hs3, hpc3, hco3, hcd3, hrm3, hm3, hv3, ho3⟩ := step_ld_stack s2 (idx + 2) (depth - 1) 2 .x19 (by decide) hd1 (by omega) (by rw [hrm2, hrm1, hram]) (by rw [ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc2) (by rw [hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 2 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s4, hs4, hpc4, hco4, hcd4, hrm4, hm4, hv4, ho4⟩ := step_ld_stack s3 (idx + 3) (depth - 1) 3 .x20 (by decide) hd1 (by omega) (by rw [hrm3, hrm2, hrm1, hram]) (by rw [ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc3) (by rw [hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 3 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s5, hs5, hpc5, hco5, hcd5, hrm5, hm5, hv5, ho5⟩ := step_ld_stack s4 (idx + 4) (depth - 1) 4 .x21 (by decide) hd1 (by omega) (by rw [hrm4, hrm3, hrm2, hrm1, hram]) (by rw [ho4 .x2 (by decide), ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc4) (by rw [hcd4, hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 4 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s6, hs6, hpc6, hco6, hcd6, hrm6, hm6, hv6, ho6⟩ := step_ld_stack s5 (idx + 5) (depth - 1) 5 .x22 (by decide) hd1 (by omega) (by rw [hrm5, hrm4, hrm3, hrm2, hrm1, hram]) (by rw [ho5 .x2 (by decide), ho4 .x2 (by decide), ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc5) (by rw [hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 5 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s7, hs7, hpc7, hco7, hcd7, hrm7, hm7, hv7, ho7⟩ := step_ld_stack s6 (idx + 6) (depth - 1) 6 .x23 (by decide) hd1 (by omega) (by rw [hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hram]) (by rw [ho6 .x2 (by decide), ho5 .x2 (by decide), ho4 .x2 (by decide), ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc6) (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 6 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s8, hs8, hpc8, hco8, hcd8, hrm8, hm8, hv8, ho8⟩ := step_ld_stack s7 (idx + 7) (depth - 1) 7 .x24 (by decide) hd1 (by omega) (by rw [hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hram]) (by rw [ho7 .x2 (by decide), ho6 .x2 (by decide), ho5 .x2 (by decide), ho4 .x2 (by decide), ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc7) (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 7 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  obtain ⟨s9, hs9, hpc9, hco9, hcd9, hrm9, hm9, hv9, ho9⟩ := step_ld_stack s8 (idx + 8) (depth - 1) 8 .x25 (by decide) hd1 (by omega) (by rw [hrm8, hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1, hram]) (by rw [ho8 .x2 (by decide), ho7 .x2 (by decide), ho6 .x2 (by decide), ho5 .x2 (by decide), ho4 .x2 (by decide), ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]) (by simpa [Nat.add_assoc] using hpc8) (by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 8 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
  have hsp9 : s9.getReg .x2 = spForDepth (depth - 1) := by
    rw [ho9 .x2 (by decide), ho8 .x2 (by decide), ho7 .x2 (by decide), ho6 .x2 (by decide),
        ho5 .x2 (by decide), ho4 .x2 (by decide), ho3 .x2 (by decide), ho2 .x2 (by decide), ho1 .x2 (by decide), hsp]
  have hsp10Exec : execInstr s9 (.ADDI .x2 .x2 72#12) =
      some ((s9.setReg .x2 (spForDepth depth)).setPC (codeAddr (idx + 10))) := by
    unfold execInstr; dsimp only
    rw [hpc9, hsp9, spForDepth_add72 depth hpos hd, codeAddr_succ]
  have hs10 : step s9 = some (((s9.setReg .x2 (spForDepth depth)).setPC (codeAddr (idx + 10))).addCost { alu := 1 }) :=
    step_encoded (s := s9) (i := .ADDI .x2 .x2 72#12)
      (by rw [hpc9, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [Nat.add_assoc, fnEpilogue] using (hcode.at 9 (by simp [fnEpilogue])).1)
      trivial hsp10Exec
  let s10 := ((s9.setReg .x2 (spForDepth depth)).setPC (codeAddr (idx + 10))).addCost { alu := 1 }
  have hStep10 : stepN 1 s9 = some s10 := by rw [stepN_one]; exact hs10
  have hx1_10 : s10.getReg .x1 = retPc := by
    simp only [s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        ho9 .x1 (by decide), ho8 .x1 (by decide), ho7 .x1 (by decide), ho6 .x1 (by decide),
        ho5 .x1 (by decide), ho4 .x1 (by decide), ho3 .x1 (by decide), ho2 .x1 (by decide), hv1]
    simpa [show BitVec.signExtend 64 0#12 = 0#64 from rfl] using hra
  have hRetMask : (retPc + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = retPc := by
    have heven : retPc.toNat % 4 = 0 := (isAlignedPC_eq_true retPc).mp halign
    rw [show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases i with
    | zero =>
      have : retPc.toNat.testBit 0 = false := by simp [Nat.testBit_zero]; omega
      simp [this]
    | succ i' =>
      by_cases h64 : i' + 1 < 64
      · have hb : (0xfffffffffffffffe#64 : Word).toNat.testBit (i' + 1) = true := by
          have h2 : (0xfffffffffffffffe#64 : Word).toNat = 2 * (2 ^ 63 - 1) := rfl
          rw [h2, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]
          simp; omega
        rw [hb]; simp
      · have hzero : retPc.toNat.testBit (i' + 1) = false := Nat.testBit_lt_two_pow (by
          have := retPc.isLt; have : 2 ^ 64 ≤ 2 ^ (i' + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
        simp [hzero]
  have hs11 : step s10 = some ((s10.setPC retPc).addCost { branch := 1 }) := by
    have hex : execInstr s10 (.JALR .x0 .x1 0#12) = some (s10.setPC retPc) := by
      unfold execInstr; simp only [hx1_10, hRetMask, halign, ↓reduceIte, MachineState.setReg_x0]
    have he := step_encoded (s := s10) (i := .JALR .x0 .x1 0#12)
      (by simp only [s10, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg,
                     MachineState.pc_addCost, MachineState.pc_setPC]
          rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1]; simpa [compilePrologue, fnPrologue, fnEpilogue, Nat.add_assoc] using (hcode.at 10 (by simp [compilePrologue, fnPrologue, fnEpilogue])).1)
      trivial hex
    simpa [instrCost] using he
  let s11 := (s10.setPC retPc).addCost { branch := 1 }
  have hStep11 : stepN 1 s10 = some s11 := by rw [stepN_one]; exact hs11
  have hall := stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp
    (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1 hs2) hs3) hs4) hs5) hs6) hs7) hs8) hs9) hStep10) hStep11
  refine ⟨s11, hall, rfl,
    by simp only [s11, s10, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
       rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; repeat rw [CostVec.add_assoc]; rfl,
    by simp only [s11, s10, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg]; rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1],
    by simp only [s11, s10, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setReg]; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by simp only [s11, s10, MachineState.ramEnd_addCost, MachineState.ramEnd_setPC, MachineState.ramEnd_setReg]; rw [hrm9, hrm8, hrm7, hrm6, hrm5, hrm4, hrm3, hrm2, hrm1],
    by simp [s11, s10],
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x18 (by decide), ho8 .x18 (by decide), ho7 .x18 (by decide), ho6 .x18 (by decide), ho5 .x18 (by decide), ho4 .x18 (by decide), ho3 .x18 (by decide), hv2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x19 (by decide), ho8 .x19 (by decide), ho7 .x19 (by decide), ho6 .x19 (by decide), ho5 .x19 (by decide), ho4 .x19 (by decide), hv3, hm2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x20 (by decide), ho8 .x20 (by decide), ho7 .x20 (by decide), ho6 .x20 (by decide), ho5 .x20 (by decide), hv4, hm3, hm2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x21 (by decide), ho8 .x21 (by decide), ho7 .x21 (by decide), ho6 .x21 (by decide), hv5, hm4, hm3, hm2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x22 (by decide), ho8 .x22 (by decide), ho7 .x22 (by decide), hv6, hm5, hm4, hm3, hm2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x23 (by decide), ho8 .x23 (by decide), hv7, hm6, hm5, hm4, hm3, hm2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho9 .x24 (by decide), hv8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; rfl,
    by simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hv9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; rfl,
    fun r h1 h2 h18 h19 h20 h21 h22 h23 h24 h25 => by
      simp only [s11, s10, MachineState.getReg_addCost, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ h2,
          ho9 r h25, ho8 r h24, ho7 r h23, ho6 r h22, ho5 r h21, ho4 r h20, ho3 r h19, ho2 r h18, ho1 r h1]⟩

/-! ## Complete `compileStmt_sound` for All 13 MiniImp Statements -/

private theorem execBranch8_eq (s : MachineState) (op : CmpOp) (ra rb : Reg) (idx : Nat)
    (hpc : s.pc = codeAddr idx) :
    execInstr s (compileBranch op ra rb 8#13) =
      some (s.setPC (if evalCmpOp op (s.getReg ra) (s.getReg rb) then codeAddr (idx + 2) else codeAddr (idx + 1))) := by
  cases op <;> unfold compileBranch evalCmpOp execInstr <;>
    simp only [hpc, codeAddr_succ, codeAddr_add_8, isAlignedPC_codeAddr, ↓reduceIte] <;>
    split <;> rfl

private theorem evalBinOp_exec (s : MachineState) (op : BinOp) (rd ra rb : Reg) (idx : Nat)
    (hpc : s.pc = codeAddr idx) :
    execInstr s (compileBinOp op rd ra rb) =
      some ((s.setReg rd (evalBinOp op (s.getReg ra) (s.getReg rb))).setPC (codeAddr (idx + 1))) := by
  cases op <;> simp [compileBinOp, evalBinOp, execInstr, hpc, codeAddr_succ]

private theorem binOp_cost_eq (op : BinOp) (d a b : MReg) :
    instrCost (compileBinOp op (regToRv d) (regToRv a) (regToRv b)) = flatCost (.binop op d a b) := by
  cases op <;> rfl

private theorem inv_setReg {fns starts rs m fuel depth s}
    (hInv : Inv fns starts rs m fuel depth s) (d : MReg) (v : Word) (s' : MachineState)
    (hram : s'.ramEnd = s.ramEnd) (hmem : s'.mem = s.mem)
    (hd : s'.getReg (regToRv d) = v) (hoth : ∀ r, r ≠ regToRv d → r ≠ .x5 → s'.getReg r = s.getReg r) :
    Inv fns starts (rs.set d v) m fuel depth s' :=
  { ram_eq   := hram.trans hInv.ram_eq
    regs_eq  := fun r => by
      by_cases hr : r = d
      · subst hr; rw [hd, MRegs.get_set_same]
      · rw [hoth (regToRv r) (fun h => hr (regToRv_inj h)) (regToRv_ne_x5 r),
            hInv.regs_eq r, MRegs.get_set_ne _ _ _ _ hr]
    rbase_eq := (hoth .x3 (regToRv_ne_x3 d).symm (by decide)).trans hInv.rbase_eq
    bmask_eq := (hoth .x4 (regToRv_ne_x4 d).symm (by decide)).trans hInv.bmask_eq
    dmask_eq := (hoth .x26 (regToRv_ne_x26 d).symm (by decide)).trans hInv.dmask_eq
    fuel_eq  := (hoth .x30 (regToRv_ne_x30 d).symm (by decide)).trans hInv.fuel_eq
    fuel_lt  := hInv.fuel_lt
    depth_eq := (hoth .x27 (regToRv_ne_x27 d).symm (by decide)).trans hInv.depth_eq
    depth_le := hInv.depth_le
    sp_eq    := (hoth .x2 (regToRv_ne_x2 d).symm (by decide)).trans hInv.sp_eq
    mem_rel  := hmem ▸ hInv.mem_rel }

private theorem step_load8 {fns starts code rs m fuel depth} (d a : MReg) (idx : Nat) (s : MachineState)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hcat : CodeAt code idx (compileStmt starts idx (.load8 d a)))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ s',
      stepN 3 s = some s' ∧ s'.code = code ∧ s'.pc = codeAddr (idx + 3) ∧
      Inv fns starts (rs.set d (BitVec.zeroExtend 64 (memRead8 m (rs.get a)))) m fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + flatCost (.load8 d a)) := by
  simp only [compileStmt] at hcat
  have hs1 := step_encoded (s := s) (i := .AND .x5 (regToRv a) .x4)
    (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial rfl
  let s1 := ((s.setReg .x5 (s.getReg (regToRv a) &&& s.getReg .x4)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
  have hs2 := step_encoded (s := s1) (i := .ADD .x5 .x3 .x5)
    (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) trivial rfl
  let s2 := ((s1.setReg .x5 (s1.getReg .x3 + s1.getReg .x5)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
  have hpc1 : s1.pc = codeAddr (idx + 1) := by simp [s1]
  have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; simpa [execInstr, hpc1, codeAddr_succ, instrCost, Nat.add_assoc] using hs2
  have hdv := dataByteAddr_valid (rs.get a)
  have hx5 : s2.getReg .x5 = RAM_BASE + (rs.get a &&& 0x1fffffff#64) := by
    simp [s2, s1, hInv.rbase_eq, hInv.bmask_eq, hInv.regs_eq a]
  have hAddrEq : RAM_BASE + (rs.get a &&& 0x1fffffff#64) =
      RAM_BASE + BitVec.ofNat 64 (8 * wordIdx (rs.get a)) + BitVec.ofNat 64 (byteLane (rs.get a)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hdv.2.1]; simp only [RAM_BASE, wordIdx, byteLane, RT_DATA_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hram2 : s2.ramEnd = RT_RAM_END := by simp [s2, s1, hInv.ram_eq]
  have hmem2 : s2.mem = s.mem := by simp [s2, s1]
  have hpc2 : s2.pc = codeAddr (idx + 2) := by simp [s2]
  have hLbuEx : execInstr s2 (.LBU (regToRv d) .x5 0#12) =
      some ((s2.setReg (regToRv d) (BitVec.zeroExtend 64 (memRead8 m (rs.get a)))).setPC (codeAddr (idx + 3))) := by
    unfold execInstr; dsimp only
    rw [hx5, hram2, hmem2, hpc2, show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero, hdv.1, codeAddr_succ]
    simp only [↓reduceIte, readByte, hAddrEq, readByte_eq_extract_readDword s.mem _ (byteLane (rs.get a)) (by unfold byteLane; omega), Nat.add_assoc]
    rw [hInv.mem_rel (wordIdx (rs.get a)) (by unfold wordIdx RT_DATA_BYTES RT_DATA_WORDS; omega)]; rfl
  have hs3 := step_encoded (s := s2) (i := .LBU (regToRv d) .x5 0#12)
    (by simp [s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1) trivial hLbuEx
  refine ⟨_, stepN_add_comp (stepN_add_comp hs1' hs2') (by rw [stepN_one]; exact hs3),
    by simp [s2, s1, hcd], rfl,
    inv_setReg hInv d (BitVec.zeroExtend 64 (memRead8 m (rs.get a))) _
      (by simp [s2, s1]) (by simp [s2, s1]) (by simp [regToRv_ne_x0])
      (by intro r hr h5; simp [s2, s1, hr, h5]),
    fun _ _ => by simp [s2, s1],
    by simp only [MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, s2, s1, instrCost, flatCost]
       repeat rw [CostVec.add_assoc]; exact CostVec.le_refl _⟩

private theorem rt_data_words_le : RT_DATA_WORDS ≤ 4 ^ 13 := by decide
private theorem wordIdx_lt_trie (off : Word) : wordIdx off < 4 ^ 13 := by
  unfold wordIdx RT_DATA_BYTES
  have h1 : 4 ^ 13 = 67108864 := rfl; omega

private theorem step_store8 {fns starts code rs m fuel depth} (a v : MReg) (idx : Nat) (s : MachineState)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hcat : CodeAt code idx (compileStmt starts idx (.store8 a v)))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ s',
      stepN 3 s = some s' ∧ s'.code = code ∧ s'.pc = codeAddr (idx + 3) ∧
      Inv fns starts rs (memWrite8 m (rs.get a) (BitVec.setWidth 8 (rs.get v))) fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + flatCost (.store8 a v)) := by
  simp only [compileStmt] at hcat
  have hs1 := step_encoded (s := s) (i := .AND .x5 (regToRv a) .x4)
    (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial rfl
  let s1 := ((s.setReg .x5 (s.getReg (regToRv a) &&& s.getReg .x4)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
  have hs2 := step_encoded (s := s1) (i := .ADD .x5 .x3 .x5)
    (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) trivial rfl
  let s2 := ((s1.setReg .x5 (s1.getReg .x3 + s1.getReg .x5)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
  have hpc1 : s1.pc = codeAddr (idx + 1) := by simp [s1]
  have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; simpa [execInstr, hpc1, codeAddr_succ, instrCost, Nat.add_assoc] using hs2
  have hdv := dataByteAddr_valid (rs.get a)
  have hx5 : s2.getReg .x5 = RAM_BASE + (rs.get a &&& 0x1fffffff#64) := by
    simp [s2, s1, hInv.rbase_eq, hInv.bmask_eq, hInv.regs_eq a]
  have hval : s2.getReg (regToRv v) = rs.get v := by simp [s2, s1, regToRv_ne_x5 v, hInv.regs_eq v]
  have hAddrEq : RAM_BASE + (rs.get a &&& 0x1fffffff#64) =
      RAM_BASE + BitVec.ofNat 64 (8 * wordIdx (rs.get a)) + BitVec.ofNat 64 (byteLane (rs.get a)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hdv.2.1]; simp only [RAM_BASE, wordIdx, byteLane, RT_DATA_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hram2 : s2.ramEnd = RT_RAM_END := by simp [s2, s1, hInv.ram_eq]
  have hmem2 : s2.mem = s.mem := by simp [s2, s1]
  have hpc2 : s2.pc = codeAddr (idx + 2) := by simp [s2]
  have hSbEx : execInstr s2 (.SB .x5 (regToRv v) 0#12) =
      some ((s2.setMem (writeByte s.mem (RAM_BASE + (rs.get a &&& 0x1fffffff#64)) (BitVec.setWidth 8 (rs.get v)))).setPC (codeAddr (idx + 3))) := by
    unfold execInstr; dsimp only
    rw [hx5, hval, hram2, hmem2, hpc2, show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero, hdv.1, codeAddr_succ]
    simp [Nat.add_assoc]
  have hs3 := step_encoded (s := s2) (i := .SB .x5 (regToRv v) 0#12)
    (by simp [s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1) trivial hSbEx
  have hNewMemRel : MemRel (memWrite8 m (rs.get a) (BitVec.setWidth 8 (rs.get v)))
      (writeByte s.mem (RAM_BASE + (rs.get a &&& 0x1fffffff#64)) (BitVec.setWidth 8 (rs.get v))) := by
    intro j hj; unfold memWrite8 memWrite64 memRead64
    rw [MemTree.getAt_setAt 13 m (wordIdx (rs.get a)) j _ (wordIdx_lt_trie (rs.get a)) (Nat.lt_of_lt_of_le hj rt_data_words_le)]
    by_cases hjeq : j = wordIdx (rs.get a)
    · subst hjeq; simp only [↓reduceIte, hAddrEq]
      rw [readDword_writeByte_same_word s.mem _ (byteLane (rs.get a)) (by unfold byteLane; omega), hInv.mem_rel (wordIdx (rs.get a)) hj]
    · simp only [hjeq, ↓reduceIte]
      rw [readDword_writeByte_disjoint s.mem _ _ _
            (by simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega)
            (by rw [hdv.2.1]; simp only [RAM_BASE, byteLane, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega)]
      exact hInv.mem_rel j hj
  let s3 := ((s2.setMem (writeByte s.mem (RAM_BASE + (rs.get a &&& 0x1fffffff#64)) (BitVec.setWidth 8 (rs.get v)))).setPC (codeAddr (idx + 3))).addCost { mem := 1 }
  refine ⟨s3, stepN_add_comp (stepN_add_comp hs1' hs2') (by rw [stepN_one]; exact hs3),
    by simp [s3, s2, s1, hcd], rfl,
    { ram_eq := by simp [s3, s2, s1, hInv.ram_eq]
      regs_eq := fun r => by simp [s3, s2, s1, regToRv_ne_x5 r, hInv.regs_eq r]
      rbase_eq := by simp [s3, s2, s1, hInv.rbase_eq]
      bmask_eq := by simp [s3, s2, s1, hInv.bmask_eq]
      dmask_eq := by simp [s3, s2, s1, hInv.dmask_eq]
      fuel_eq := by simp [s3, s2, s1, hInv.fuel_eq]
      fuel_lt := hInv.fuel_lt
      depth_eq := by simp [s3, s2, s1, hInv.depth_eq]
      depth_le := hInv.depth_le
      sp_eq := by simp [s3, s2, s1, hInv.sp_eq]
      mem_rel := hNewMemRel },
    fun addr haddr => by
      simp only [s3, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setMem]
      apply writeByte_ne; intro heq
      have hge := spForDepth_ge_dataEnd depth (Nat.le_trans hInv.depth_le (Nat.le_succ _))
      have := hdv.2.2; rw [heq] at haddr; omega,
    by simp only [s3, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setMem, s2, s1,
                  MachineState.cost_setReg, instrCost, flatCost]
       repeat rw [CostVec.add_assoc]; exact CostVec.le_refl _⟩
private theorem step_load64 {fns starts code rs m fuel depth} (d a : MReg) (idx : Nat) (s : MachineState)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hcat : CodeAt code idx (compileStmt starts idx (.load64 d a)))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ s',
      stepN 3 s = some s' ∧ s'.code = code ∧ s'.pc = codeAddr (idx + 3) ∧
      Inv fns starts (rs.set d (memRead64 m (rs.get a))) m fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + flatCost (.load64 d a)) := by
  simp only [compileStmt] at hcat
  have hs1 := step_encoded (s := s) (i := .AND .x5 (regToRv a) .x26)
    (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial rfl
  let s1 := ((s.setReg .x5 (s.getReg (regToRv a) &&& s.getReg .x26)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
  have hs2 := step_encoded (s := s1) (i := .ADD .x5 .x3 .x5)
    (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) trivial rfl
  let s2 := ((s1.setReg .x5 (s1.getReg .x3 + s1.getReg .x5)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
  have hpc1 : s1.pc = codeAddr (idx + 1) := by simp [s1]
  have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; simpa [execInstr, hpc1, codeAddr_succ, instrCost, Nat.add_assoc] using hs2
  have hdv := dataDwordAddr_valid (rs.get a)
  have hx5 : s2.getReg .x5 = RAM_BASE + (rs.get a &&& 0x1ffffff8#64) := by
    simp [s2, s1, hInv.rbase_eq, hInv.dmask_eq, hInv.regs_eq a]
  have hAddrEq : RAM_BASE + (rs.get a &&& 0x1ffffff8#64) = RAM_BASE + BitVec.ofNat 64 (8 * wordIdx (rs.get a)) := by
    apply BitVec.eq_of_toNat_eq; rw [hdv.2.1]; simp only [RAM_BASE, wordIdx, RT_DATA_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hram2 : s2.ramEnd = RT_RAM_END := by simp [s2, s1, hInv.ram_eq]
  have hmem2 : s2.mem = s.mem := by simp [s2, s1]
  have hpc2 : s2.pc = codeAddr (idx + 2) := by simp [s2]
  have hLdEx : execInstr s2 (.LD (regToRv d) .x5 0#12) =
      some ((s2.setReg (regToRv d) (memRead64 m (rs.get a))).setPC (codeAddr (idx + 3))) := by
    unfold execInstr; dsimp only
    rw [hx5, hram2, hmem2, hpc2, show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero, hdv.1, codeAddr_succ]
    simp only [↓reduceIte, hAddrEq, Nat.add_assoc]
    rw [hInv.mem_rel (wordIdx (rs.get a)) (by unfold wordIdx RT_DATA_BYTES RT_DATA_WORDS; omega)]; rfl
  have hs3 := step_encoded (s := s2) (i := .LD (regToRv d) .x5 0#12)
    (by simp [s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1) trivial hLdEx
  refine ⟨_, stepN_add_comp (stepN_add_comp hs1' hs2') (by rw [stepN_one]; exact hs3),
    by simp [s2, s1, hcd], rfl,
    inv_setReg hInv d (memRead64 m (rs.get a)) _
      (by simp [s2, s1]) (by simp [s2, s1]) (by simp [regToRv_ne_x0])
      (by intro r hr h5; simp [s2, s1, hr, h5]),
    fun _ _ => by simp [s2, s1],
    by simp only [MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, s2, s1, instrCost, flatCost]
       repeat rw [CostVec.add_assoc]; exact CostVec.le_refl _⟩

private theorem step_store64 {fns starts code rs m fuel depth} (a v : MReg) (idx : Nat) (s : MachineState)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hcat : CodeAt code idx (compileStmt starts idx (.store64 a v)))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ s',
      stepN 3 s = some s' ∧ s'.code = code ∧ s'.pc = codeAddr (idx + 3) ∧
      Inv fns starts rs (memWrite64 m (rs.get a) (rs.get v)) fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + flatCost (.store64 a v)) := by
  simp only [compileStmt] at hcat
  have hs1 := step_encoded (s := s) (i := .AND .x5 (regToRv a) .x26)
    (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial rfl
  let s1 := ((s.setReg .x5 (s.getReg (regToRv a) &&& s.getReg .x26)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
  have hs2 := step_encoded (s := s1) (i := .ADD .x5 .x3 .x5)
    (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) trivial rfl
  let s2 := ((s1.setReg .x5 (s1.getReg .x3 + s1.getReg .x5)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
  have hpc1 : s1.pc = codeAddr (idx + 1) := by simp [s1]
  have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; simpa [execInstr, hpc1, codeAddr_succ, instrCost, Nat.add_assoc] using hs2
  have hdv := dataDwordAddr_valid (rs.get a)
  have hx5 : s2.getReg .x5 = RAM_BASE + (rs.get a &&& 0x1ffffff8#64) := by
    simp [s2, s1, hInv.rbase_eq, hInv.dmask_eq, hInv.regs_eq a]
  have hval : s2.getReg (regToRv v) = rs.get v := by simp [s2, s1, regToRv_ne_x5 v, hInv.regs_eq v]
  have hAddrEq : RAM_BASE + (rs.get a &&& 0x1ffffff8#64) = RAM_BASE + BitVec.ofNat 64 (8 * wordIdx (rs.get a)) := by
    apply BitVec.eq_of_toNat_eq; rw [hdv.2.1]; simp only [RAM_BASE, wordIdx, RT_DATA_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hram2 : s2.ramEnd = RT_RAM_END := by simp [s2, s1, hInv.ram_eq]
  have hmem2 : s2.mem = s.mem := by simp [s2, s1]
  have hpc2 : s2.pc = codeAddr (idx + 2) := by simp [s2]
  have hSdEx : execInstr s2 (.SD .x5 (regToRv v) 0#12) =
      some ((s2.setMem (writeDword s.mem (RAM_BASE + (rs.get a &&& 0x1ffffff8#64)) (rs.get v))).setPC (codeAddr (idx + 3))) := by
    unfold execInstr; dsimp only
    rw [hx5, hval, hram2, hmem2, hpc2, show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero, hdv.1, codeAddr_succ]
    simp [Nat.add_assoc]
  have hs3 := step_encoded (s := s2) (i := .SD .x5 (regToRv v) 0#12)
    (by simp [s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1) trivial hSdEx
  have hNewMemRel : MemRel (memWrite64 m (rs.get a) (rs.get v))
      (writeDword s.mem (RAM_BASE + (rs.get a &&& 0x1ffffff8#64)) (rs.get v)) := by
    intro j hj; unfold memWrite64
    rw [MemTree.getAt_setAt 13 m (wordIdx (rs.get a)) j _ (wordIdx_lt_trie (rs.get a)) (Nat.lt_of_lt_of_le hj rt_data_words_le)]
    by_cases hjeq : j = wordIdx (rs.get a)
    · subst hjeq; simp only [↓reduceIte, hAddrEq, readDword_writeDword_same]
    · simp only [hjeq, ↓reduceIte]
      rw [readDword_writeDword_disjoint s.mem _ _ _ (by have := hdv.2.2; omega)
            (by simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega)
            (by rw [hdv.2.1]; simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega)]
      exact hInv.mem_rel j hj
  let s3 := ((s2.setMem (writeDword s.mem (RAM_BASE + (rs.get a &&& 0x1ffffff8#64)) (rs.get v))).setPC (codeAddr (idx + 3))).addCost { mem := 1 }
  refine ⟨s3, stepN_add_comp (stepN_add_comp hs1' hs2') (by rw [stepN_one]; exact hs3),
    by simp [s3, s2, s1, hcd], rfl,
    { ram_eq := by simp [s3, s2, s1, hInv.ram_eq]
      regs_eq := fun r => by simp [s3, s2, s1, regToRv_ne_x5 r, hInv.regs_eq r]
      rbase_eq := by simp [s3, s2, s1, hInv.rbase_eq]
      bmask_eq := by simp [s3, s2, s1, hInv.bmask_eq]
      dmask_eq := by simp [s3, s2, s1, hInv.dmask_eq]
      fuel_eq := by simp [s3, s2, s1, hInv.fuel_eq]
      fuel_lt := hInv.fuel_lt
      depth_eq := by simp [s3, s2, s1, hInv.depth_eq]
      depth_le := hInv.depth_le
      sp_eq := by simp [s3, s2, s1, hInv.sp_eq]
      mem_rel := hNewMemRel },
    fun addr haddr => by
      simp only [s3, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setMem]
      exact writeDword_preserves_ge s.mem _ _ addr
        (Nat.le_trans hdv.2.2 (Nat.le_trans (spForDepth_ge_dataEnd depth (Nat.le_trans hInv.depth_le (Nat.le_succ _))) haddr)),
    by simp only [s3, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setMem, s2, s1,
                  MachineState.cost_setReg, instrCost, flatCost]
       repeat rw [CostVec.add_assoc]; exact CostVec.le_refl _⟩

private theorem signExtend12_mod4096 (x : BitVec 12) :
    (BitVec.signExtend 64 x).toNat % 4096 = x.toNat := by
  have hx := x.isLt
  rw [BitVec.toNat_signExtend]
  have hsw : (BitVec.setWidth 64 x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsw]
  cases x.msb <;> simp <;> omega

private theorem sub_signExtend_extract12_mod (w : Word) :
    (w - BitVec.signExtend 64 (w.extractLsb' 0 12)).toNat % 4096 = 0 := by
  have h1 : (BitVec.signExtend 64 (w.extractLsb' 0 12)).toNat % 4096 = w.toNat % 4096 := by
    rw [signExtend12_mod4096, BitVec.extractLsb'_toNat]; simp [Nat.shiftRight_zero]
  rw [BitVec.toNat_sub]
  have hlt1 := w.isLt
  have hlt2 := (BitVec.signExtend 64 (w.extractLsb' 0 12)).isLt
  have hdiv : 4096 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdiv]; omega

private theorem immU64_mod2p32 (m : BitVec 20) :
    (immU64 m).toNat % 2 ^ 32 = m.toNat * 4096 := by
  have hm := m.isLt
  unfold immU64
  rw [BitVec.toNat_signExtend]
  have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 (m.toNat * 4096))).toNat = m.toNat * 4096 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have : m.toNat * 4096 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  rw [hsw]
  cases (BitVec.ofNat 32 (m.toNat * 4096)).msb <;> simp <;> omega

private theorem sub_immU64_mod (w1 : Word) (h : w1.toNat % 4096 = 0) :
    (w1 - immU64 (w1.extractLsb' 12 20)).toNat % 2 ^ 32 = 0 := by
  have h1 : (immU64 (w1.extractLsb' 12 20)).toNat % 2 ^ 32 = w1.toNat % 2 ^ 32 := by
    rw [immU64_mod2p32, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  rw [BitVec.toNat_sub]
  have hlt1 := w1.isLt
  have hlt2 := (immU64 (w1.extractLsb' 12 20)).isLt
  have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdiv]; omega

private theorem wordFastParts_reconstruct (w : Word) :
    let (top20, hi12, mid20, lo12) := wordFastParts w
    ((immU64 top20 + BitVec.signExtend 64 hi12) <<< 32) + immU64 mid20 + BitVec.signExtend 64 lo12 = w := by
  dsimp only [wordFastParts]
  let lo12 := w.extractLsb' 0 12
  let w1 := w - BitVec.signExtend 64 lo12
  let mid20 := w1.extractLsb' 12 20
  let w2 := w1 - immU64 mid20
  let hi32 := w2 >>> 32
  let hi12 := hi32.extractLsb' 0 12
  let w3 := hi32 - BitVec.signExtend 64 hi12
  let top20 := w3.extractLsb' 12 20
  have hw1 : w1.toNat % 4096 = 0 := sub_signExtend_extract12_mod w
  have hw2 : w2.toNat % 2 ^ 32 = 0 := sub_immU64_mod w1 hw1
  have hw3 : w3.toNat % 4096 = 0 := sub_signExtend_extract12_mod hi32
  have hw4 : (w3 - immU64 top20).toNat % 2 ^ 32 = 0 := sub_immU64_mod w3 hw3
  have hhiEq : ((immU64 top20 + BitVec.signExtend 64 hi12) <<< 32) = w2 := by
    apply BitVec.eq_of_toNat_eq
    have hmodEq : (immU64 top20 + BitVec.signExtend 64 hi12).toNat % 2 ^ 32 = hi32.toNat % 2 ^ 32 := by
      have halg : (w3 - immU64 top20) + (immU64 top20 + BitVec.signExtend 64 hi12) = hi32 := by
        rw [← BitVec.add_assoc, BitVec.sub_add_cancel, show w3 = hi32 - BitVec.signExtend 64 hi12 from rfl, BitVec.sub_add_cancel]
      have hnat := congrArg BitVec.toNat halg
      rw [BitVec.toNat_add] at hnat
      have hdiv : 2 ^ 32 ∣ 2 ^ 64 := by decide
      have h1 : (((w3 - immU64 top20).toNat + (immU64 top20 + BitVec.signExtend 64 hi12).toNat) % 2 ^ 64) % 2 ^ 32 = hi32.toNat % 2 ^ 32 := by
        rw [hnat]
      rw [Nat.mod_mod_of_dvd _ hdiv] at h1; omega
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hhi32 : hi32.toNat = w2.toNat / 2 ^ 32 := by
      simp [hi32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt2 := w2.isLt
    have hmul : ((immU64 top20 + BitVec.signExtend 64 hi12).toNat * 2 ^ 32) % 2 ^ 64 =
        ((immU64 top20 + BitVec.signExtend 64 hi12).toNat % 2 ^ 32) * 2 ^ 32 := by
      have h264 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      rw [h264, Nat.mul_mod_mul_right]
    rw [hmul, hmodEq, hhi32]; omega
  change ((immU64 top20 + BitVec.signExtend 64 hi12) <<< 32) + immU64 mid20 + BitVec.signExtend 64 lo12 = w
  rw [hhiEq]
  change (w1 - immU64 mid20) + immU64 mid20 + BitVec.signExtend 64 lo12 = w
  rw [BitVec.sub_add_cancel]
  change (w - BitVec.signExtend 64 lo12) + BitVec.signExtend 64 lo12 = w
  rw [BitVec.sub_add_cancel]

private theorem dataBase_lui_addi (baseWord : Nat) (h : baseWord < RT_DATA_WORDS) :
    let addr : Word := RAM_BASE + BitVec.ofNat 64 (8 * baseWord)
    let (_, _, mid20, lo12) := wordFastParts addr
    immU64 mid20 + BitVec.signExtend 64 lo12 = addr := by
  dsimp only [wordFastParts]
  let addr : Word := RAM_BASE + BitVec.ofNat 64 (8 * baseWord)
  have haddr : addr.toNat = 0x40000000 + 8 * baseWord := by
    simp only [addr, RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at h; omega
  let lo12 := addr.extractLsb' 0 12
  let w1 := addr - BitVec.signExtend 64 lo12
  have hw1Mod : w1.toNat % 4096 = 0 := sub_signExtend_extract12_mod addr
  have hw1Lt : w1.toNat < 2 ^ 31 := by
    have hse : (BitVec.signExtend 64 lo12).toNat < 2048 ∨ 2 ^ 64 - 2048 ≤ (BitVec.signExtend 64 lo12).toNat := by
      have hlo := lo12.isLt
      rw [BitVec.toNat_signExtend]
      have hsw : (BitVec.setWidth 64 lo12).toNat = lo12.toNat := by
        rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
      rw [hsw]
      by_cases hlt : lo12.toNat < 2048
      · left
        have hm : lo12.msb = false := by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
        simp [hm]; omega
      · right
        have hm : lo12.msb = true := by rw [BitVec.msb_eq_decide]; exact decide_eq_true (by omega)
        simp [hm]; omega
    have hsub : w1.toNat = (2 ^ 64 - (BitVec.signExtend 64 lo12).toNat + addr.toNat) % 2 ^ 64 :=
      BitVec.toNat_sub addr (BitVec.signExtend 64 lo12)
    have hseLt := (BitVec.signExtend 64 lo12).isLt
    unfold RT_DATA_WORDS at h
    rcases hse with h1 | h2 <;> omega
  have himm : immU64 (w1.extractLsb' 12 20) = w1 := by
    apply BitVec.eq_of_toNat_eq
    unfold immU64
    rw [BitVec.toNat_signExtend]
    have hex : (w1.extractLsb' 12 20).toNat * 4096 = w1.toNat := by
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
    have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 ((w1.extractLsb' 12 20).toNat * 4096))).toNat = w1.toNat := by
      rw [hex, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmsb : (BitVec.ofNat 32 ((w1.extractLsb' 12 20).toNat * 4096)).msb = false := by
      rw [hex, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [hsw, hmsb]; simp
  change immU64 (w1.extractLsb' 12 20) + BitVec.signExtend 64 lo12 = addr
  rw [himm]
  change (addr - BitVec.signExtend 64 lo12) + BitVec.signExtend 64 lo12 = addr
  rw [BitVec.sub_add_cancel]

private theorem step_storeWordFast {fns starts code rs m fuel depth}
    (baseIdx k : Nat) (w : Word) (idx : Nat) (s : MachineState)
    (hk : k < 255) (hbd : baseIdx + k < RT_DATA_WORDS)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hx6 : s.getReg .x6 = RAM_BASE + BitVec.ofNat 64 (8 * baseIdx))
    (hcat : CodeAt code idx (emitStoreWordFast (BitVec.ofNat 12 (8 * k)) w))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ s',
      stepN (storeWordFastAlu w + 1) s = some s' ∧
      s'.code = code ∧
      s'.pc = codeAddr (idx + (storeWordFastAlu w + 1)) ∧
      s'.getReg .x6 = RAM_BASE + BitVec.ofNat 64 (8 * baseIdx) ∧
      Inv fns starts rs (m.setAt 13 (baseIdx + k) w) fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + { alu := storeWordFastAlu w, mem := 1 }) := by
  have hOffSe : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k) :=
    signExtend_ofNat12_lt (8 * k) (by omega)
  have hAddr : RAM_BASE + BitVec.ofNat 64 (8 * baseIdx) + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) =
      RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k)) := by
    rw [hOffSe, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hbd; omega
  have hAddrNat : (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k))).toNat = RAM_BASE.toNat + 8 * (baseIdx + k) := by
    simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hbd; omega
  have hValid : isValidAlignedAddrIn RT_RAM_END (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k))) 8 = true := by
    rw [isValidAlignedAddrIn_eq_true, hAddrNat]
    simp only [RAM_BASE, RT_RAM_END, effectiveRamEnd, RAM_END, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hbd; omega
  have hMemRel : ∀ (sm : Word → BitVec 8), MemRel m sm →
      MemRel (m.setAt 13 (baseIdx + k) w) (writeDword sm (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k))) w) := by
    intro sm hmr j hj
    rw [MemTree.getAt_setAt 13 m (baseIdx + k) j w (Nat.lt_of_lt_of_le hbd rt_data_words_le) (Nat.lt_of_lt_of_le hj rt_data_words_le)]
    by_cases hjeq : j = baseIdx + k
    · subst hjeq; simp only [↓reduceIte, readDword_writeDword_same]
    · simp only [hjeq, ↓reduceIte]
      rw [readDword_writeDword_disjoint sm _ _ _
            (by rw [hAddrNat]; simp only [RAM_BASE, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hbd; omega)
            (by simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hj; omega)
            (by rw [hAddrNat]; simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hbd hj; omega)]
      exact hmr j hj
  have hPres : ∀ (sm : Word → BitVec 8) (addr : Word),
      (spForDepth depth).toNat ≤ addr.toNat →
      writeDword sm (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k))) w addr = sm addr := by
    intro sm addr ha
    exact writeDword_preserves_ge sm _ _ addr
      (Nat.le_trans (by rw [hAddrNat]; simp only [RAM_BASE, BitVec.toNat_ofNat]; unfold RT_DATA_WORDS at hbd; omega)
        (Nat.le_trans (spForDepth_ge_dataEnd depth (Nat.le_trans hInv.depth_le (Nat.le_succ _))) ha))
  have hStepSd : ∀ (sA : MachineState) (idxA : Nat) (srcR : Reg) (valW : Word) (aluC : Nat),
      sA.code = code → sA.pc = codeAddr idxA → sA.ramEnd = RT_RAM_END → sA.mem = s.mem →
      sA.getReg .x6 = RAM_BASE + BitVec.ofNat 64 (8 * baseIdx) →
      sA.getReg srcR = valW → valW = w →
      code (codeAddr idxA) = some (encode (.SD .x6 srcR (BitVec.ofNat 12 (8 * k)))) →
      Inv fns starts rs m fuel depth sA →
      sA.cost = s.cost + { alu := aluC } →
      ∃ s',
        stepN 1 sA = some s' ∧ s'.code = code ∧ s'.pc = codeAddr (idxA + 1) ∧
        s'.getReg .x6 = RAM_BASE + BitVec.ofNat 64 (8 * baseIdx) ∧
        Inv fns starts rs (m.setAt 13 (baseIdx + k) w) fuel depth s' ∧
        (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
        s'.cost.le (s.cost + { alu := aluC, mem := 1 }) := by
    intro sA idxA srcR valW aluC hcdA hpcA hrmA hmA hx6A hsr hvw hcf hInvA hcoA
    subst hvw
    have hex : execInstr sA (.SD .x6 srcR (BitVec.ofNat 12 (8 * k))) =
        some ((sA.setMem (writeDword s.mem (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k))) valW)).setPC (codeAddr (idxA + 1))) := by
      unfold execInstr; dsimp only
      rw [hx6A, hsr, hrmA, hmA, hpcA, hAddr, hValid, codeAddr_succ]; simp
    have hs := step_encoded (s := sA) (i := .SD .x6 srcR (BitVec.ofNat 12 (8 * k))) (by rw [hpcA, hcdA]; exact hcf) trivial hex
    let s' := ((sA.setMem (writeDword s.mem (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + k))) valW)).setPC (codeAddr (idxA + 1))).addCost { mem := 1 }
    refine ⟨s', by rw [stepN_one]; exact hs, by simp [s', hcdA], rfl, by simp [s', hx6A],
      { ram_eq := by simp [s', hrmA], regs_eq := fun r => by simp [s', hInvA.regs_eq r],
        rbase_eq := by simp [s', hInvA.rbase_eq], bmask_eq := by simp [s', hInvA.bmask_eq],
        dmask_eq := by simp [s', hInvA.dmask_eq], fuel_eq := by simp [s', hInvA.fuel_eq],
        fuel_lt := hInvA.fuel_lt, depth_eq := by simp [s', hInvA.depth_eq],
        depth_le := hInvA.depth_le, sp_eq := by simp [s', hInvA.sp_eq],
        mem_rel := hMemRel s.mem hInv.mem_rel },
      fun addr ha => by simp only [s', MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setMem]; exact hPres s.mem addr ha,
      by simp only [s', MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setMem, hcoA]
         repeat rw [CostVec.add_assoc]; exact CostVec.le_refl _⟩
  have hInvReg : ∀ (sA : MachineState) (rd : Reg) (v : Word) (pc' : Word),
      (rd = .x5 ∨ rd = .x7) → Inv fns starts rs m fuel depth sA →
      Inv fns starts rs m fuel depth (((sA.setReg rd v).setPC pc').addCost { alu := 1 }) := by
    intro sA rd v pc' hrd hIA
    rcases hrd with rfl | rfl <;> exact
      { ram_eq := by simp [hIA.ram_eq], regs_eq := fun r => by simp [regToRv_ne_x5 r, regToRv_ne_x7 r, hIA.regs_eq r],
        rbase_eq := by simp [hIA.rbase_eq], bmask_eq := by simp [hIA.bmask_eq],
        dmask_eq := by simp [hIA.dmask_eq], fuel_eq := by simp [hIA.fuel_eq],
        fuel_lt := hIA.fuel_lt, depth_eq := by simp [hIA.depth_eq],
        depth_le := hIA.depth_le, sp_eq := by simp [hIA.sp_eq], mem_rel := hIA.mem_rel }
  unfold emitStoreWordFast at hcat
  unfold storeWordFastAlu
  generalize hparts : wordFastParts w = parts at hcat ⊢
  rcases parts with ⟨top20, hi12, mid20, lo12⟩
  dsimp only at hcat ⊢
  by_cases h0 : w == 0#64
  · simp only [h0, ↓reduceIte] at hcat ⊢
    have hw0 : 0#64 = w := (beq_iff_eq.mp h0).symm
    obtain ⟨s', hs', hcd', hpc', hx6', hI', hP', hC'⟩ :=
      hStepSd s idx .x0 0#64 0 hcd hpc hInv.ram_eq rfl hx6 rfl hw0 (by simpa using (hcat.at 0 (by simp)).1) hInv (by exact (CostVec.add_zero s.cost).symm)
    exact ⟨s', hs', hcd', hpc', hx6', hI', hP', hC'⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcat ⊢
    by_cases h12 : w == BitVec.signExtend 64 lo12
    · simp only [h12, ↓reduceIte] at hcat ⊢
      have hw12 : BitVec.signExtend 64 lo12 = w := (beq_iff_eq.mp h12).symm
      have hs1 := step_encoded (s := s) (i := .ADDI .x5 .x0 lo12) (by rw [hpc, hcd]; simpa using (hcat.at 0 (by simp)).1) trivial rfl
      let s1 := ((s.setReg .x5 (BitVec.signExtend 64 lo12)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
      have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
      obtain ⟨s', hs', hcd', hpc', hx6', hI', hP', hC'⟩ :=
        hStepSd s1 (idx + 1) .x5 (BitVec.signExtend 64 lo12) 1 (by simp [s1, hcd]) rfl (by simp [s1, hInv.ram_eq]) rfl
          (by simp [s1, hx6]) (by simp [s1]) hw12 (by simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1)
          (hInvReg s .x5 _ _ (Or.inl rfl) hInv) rfl
      exact ⟨s', stepN_add_comp hs1' hs', hcd', by simpa [Nat.add_assoc] using hpc', hx6', hI', hP', hC'⟩
    · simp only [h12, Bool.false_eq_true, ↓reduceIte] at hcat ⊢
      by_cases h32 : immU64 mid20 + BitVec.signExtend 64 lo12 == w
      · simp only [h32, ↓reduceIte] at hcat ⊢
        have hw32 : immU64 mid20 + BitVec.signExtend 64 lo12 = w := beq_iff_eq.mp h32
        have hs1 := step_encoded (s := s) (i := .LUI .x5 mid20) (by rw [hpc, hcd]; simpa using (hcat.at 0 (by simp)).1) trivial rfl
        let s1 := ((s.setReg .x5 (immU64 mid20)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
        have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
        have hs2 := step_encoded (s := s1) (i := .ADDI .x5 .x5 lo12) (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) trivial rfl
        let s2 := ((s1.setReg .x5 (immU64 mid20 + BitVec.signExtend 64 lo12)).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
        have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; simpa [execInstr, s1, codeAddr_succ, instrCost, Nat.add_assoc] using hs2
        obtain ⟨s', hs', hcd', hpc', hx6', hI', hP', hC'⟩ :=
          hStepSd s2 (idx + 2) .x5 (immU64 mid20 + BitVec.signExtend 64 lo12) 2 (by simp [s2, s1, hcd]) rfl
            (by simp [s2, s1, hInv.ram_eq]) rfl (by simp [s2, s1, hx6]) (by simp [s2]) hw32
            (by simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1)
            (hInvReg s1 .x5 _ _ (Or.inl rfl) (hInvReg s .x5 _ _ (Or.inl rfl) hInv))
            (by simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]; repeat rw [CostVec.add_assoc]; rfl)
        exact ⟨s', stepN_add_comp (stepN_add_comp hs1' hs2') hs', hcd', by simpa [Nat.add_assoc] using hpc', hx6', hI', hP', hC'⟩
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hcat ⊢
        have hw64 : ((immU64 top20 + BitVec.signExtend 64 hi12) <<< 32) + immU64 mid20 + BitVec.signExtend 64 lo12 = w := by
          have := wordFastParts_reconstruct w; rw [show wordFastParts w = (top20, hi12, mid20, lo12) from hparts] at this; exact this
        let v1 : Word := immU64 top20
        let v2 : Word := v1 + BitVec.signExtend 64 hi12
        let v3 : Word := v2 <<< 32
        let v4 : Word := immU64 mid20
        let v5 : Word := v3 + v4
        let v6 : Word := v5 + BitVec.signExtend 64 lo12
        have hstep1 : ∀ (sA : MachineState) (i : Instr) (sB : MachineState) (j : Nat),
            sA.code = code → sA.pc = codeAddr (idx + j) →
            (hcode : code (codeAddr (idx + j)) = some (encode i)) → i.validEncoding →
            execInstr sA i = some sB →
            stepN 1 sA = some (sB.addCost (instrCost i)) := by
          intro sA i sB j hcdA hpcA hcodeA hvA hexA
          rw [stepN_one]; exact step_encoded (by rw [hpcA, hcdA]; exact hcodeA) hvA hexA
        let s1 := ((s.setReg .x5 v1).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
        have hs1' : stepN 1 s = some s1 :=
          hstep1 s (.LUI .x5 top20) _ 0 hcd (by simpa using hpc) (by simpa using (hcat.at 0 (by simp)).1) trivial
            (by unfold execInstr; simp [hpc, codeAddr_succ, v1])
        let s2 := ((s1.setReg .x5 v2).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
        have hs2' : stepN 1 s1 = some s2 :=
          hstep1 s1 (.ADDI .x5 .x5 hi12) _ 1 (by simp only [s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]) rfl
            (by simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) trivial
            (by unfold execInstr; dsimp only
                have hpc1 : s1.pc = codeAddr (idx + 1) := rfl
                have hx5 : s1.getReg .x5 = v1 := by simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_same _ .x5 v1 (by decide)
                rw [hpc1, hx5, codeAddr_succ])
        let s3 := ((s2.setReg .x5 v3).setPC (codeAddr (idx + 3))).addCost { alu := 1 }
        have hs3' : stepN 1 s2 = some s3 :=
          hstep1 s2 (.SLLI .x5 .x5 32#6) _ 2 (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]) rfl
            (by simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1) trivial
            (by unfold execInstr; dsimp only
                have hpc2 : s2.pc = codeAddr (idx + 2) := rfl
                have hx5 : s2.getReg .x5 = v2 := by simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_same _ .x5 v2 (by decide)
                rw [hpc2, hx5, codeAddr_succ]; rfl)
        let s4 := ((s3.setReg .x7 v4).setPC (codeAddr (idx + 4))).addCost { alu := 1 }
        have hs4' : stepN 1 s3 = some s4 :=
          hstep1 s3 (.LUI .x7 mid20) _ 3 (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]) rfl
            (by simpa [Nat.add_assoc] using (hcat.at 3 (by simp)).1) trivial
            (by unfold execInstr; dsimp only
                have hpc3 : s3.pc = codeAddr (idx + 3) := rfl
                rw [hpc3, codeAddr_succ])
        let s5 := ((s4.setReg .x5 v5).setPC (codeAddr (idx + 5))).addCost { alu := 1 }
        have hs5' : stepN 1 s4 = some s5 :=
          hstep1 s4 (.ADD .x5 .x5 .x7) _ 4 (by simp only [s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]) rfl
            (by simpa [Nat.add_assoc] using (hcat.at 4 (by simp)).1) trivial
            (by unfold execInstr; dsimp only
                have hpc4 : s4.pc = codeAddr (idx + 4) := rfl
                have hx5 : s4.getReg .x5 = v3 := by
                  simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
                  rw [MachineState.getReg_setReg_ne _ .x7 .x5 v4 (by decide)]
                  simp only [s3, MachineState.getReg_addCost, MachineState.getReg_setPC]
                  exact MachineState.getReg_setReg_same _ .x5 v3 (by decide)
                have hx7 : s4.getReg .x7 = v4 := by
                  simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
                  exact MachineState.getReg_setReg_same _ .x7 v4 (by decide)
                rw [hpc4, hx5, hx7, codeAddr_succ])
        let s6 := ((s5.setReg .x5 v6).setPC (codeAddr (idx + 6))).addCost { alu := 1 }
        have hs6' : stepN 1 s5 = some s6 :=
          hstep1 s5 (.ADDI .x5 .x5 lo12) _ 5 (by simp only [s5, s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]) rfl
            (by simpa [Nat.add_assoc] using (hcat.at 5 (by simp)).1) trivial
            (by unfold execInstr; dsimp only
                have hpc5 : s5.pc = codeAddr (idx + 5) := rfl
                have hx5 : s5.getReg .x5 = v5 := by
                  simp only [s5, MachineState.getReg_addCost, MachineState.getReg_setPC]
                  exact MachineState.getReg_setReg_same _ .x5 v5 (by decide)
                rw [hpc5, hx5, codeAddr_succ])
        have hI6 : Inv fns starts rs m fuel depth s6 :=
          hInvReg s5 .x5 _ _ (Or.inl rfl) (hInvReg s4 .x5 _ _ (Or.inl rfl) (hInvReg s3 .x7 _ _ (Or.inr rfl)
            (hInvReg s2 .x5 _ _ (Or.inl rfl) (hInvReg s1 .x5 _ _ (Or.inl rfl) (hInvReg s .x5 _ _ (Or.inl rfl) hInv)))))
        have hcd6 : s6.code = code := by
          simp only [s6, s5, s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]
        have hrm6 : s6.ramEnd = RT_RAM_END := by
          simp only [s6, s5, s4, s3, s2, s1, MachineState.ramEnd_addCost, MachineState.ramEnd_setPC, MachineState.ramEnd_setReg, hInv.ram_eq]
        have hx6_6 : s6.getReg .x6 = RAM_BASE + BitVec.ofNat 64 (8 * baseIdx) := by
          simp only [s6, MachineState.getReg_addCost, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x5 .x6 _ (by decide)]
          simp only [s5, MachineState.getReg_addCost, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x5 .x6 _ (by decide)]
          simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x7 .x6 _ (by decide)]
          simp only [s3, MachineState.getReg_addCost, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x5 .x6 _ (by decide)]
          simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x5 .x6 _ (by decide)]
          simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x5 .x6 _ (by decide)]
          exact hx6
        have hx5_6 : s6.getReg .x5 = v6 := by
          simp only [s6, MachineState.getReg_addCost, MachineState.getReg_setPC]
          exact MachineState.getReg_setReg_same _ .x5 v6 (by decide)
        obtain ⟨s', hs', hcd', hpc', hx6', hI', hP', hC'⟩ :=
          hStepSd s6 (idx + 6) .x5 v6 6
            hcd6 rfl hrm6 rfl hx6_6 hx5_6 hw64
            (by simpa [Nat.add_assoc] using (hcat.at 6 (by simp)).1) hI6
            (by simp only [s6, s5, s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]; repeat rw [CostVec.add_assoc]; rfl)
        exact ⟨s', stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1' hs2') hs3') hs4') hs5') hs6') hs',
          hcd', by simpa [Nat.add_assoc] using hpc', hx6', hI', hP', hC'⟩

private theorem step_initWordsGo {fns starts code rs fuel depth}
    (ws : List Word) (baseIdx k idx : Nat) (m : MemTree) (s : MachineState)
    (hk : k ≤ 255) (hbd : baseIdx + k + ws.length ≤ RT_DATA_WORDS)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hx6 : s.getReg .x6 = RAM_BASE + BitVec.ofNat 64 (8 * baseIdx))
    (hcat : CodeAt code idx (compileInitWordsGo k ws))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ s',
      stepN (initWordsGoLen k ws) s = some s' ∧
      s'.code = code ∧
      s'.pc = codeAddr (idx + initWordsGoLen k ws) ∧
      Inv fns starts rs (evalInitWords m (baseIdx + k) ws) fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + initWordsGoCost k ws) := by
  induction ws generalizing baseIdx k idx m s with
  | nil =>
    exact ⟨s, rfl, hcd, by simpa [initWordsGoLen] using hpc, hInv, fun _ _ => rfl, by simp [initWordsGoCost]; exact CostVec.le_refl _⟩
  | cons w tl ih =>
    simp only [compileInitWordsGo, initWordsGoLen, initWordsGoCost, evalInitWords, List.length_cons] at hbd hcat ⊢
    by_cases hlt : k < 255
    · simp only [hlt, ↓reduceIte] at hcat ⊢
      have hc1 := hcat.append_left
      have hc2 := hcat.append_right; rw [emitStoreWordFast_length] at hc2
      obtain ⟨s1, hs1, hcd1, hpc1, hx6_1, hI1, hP1, hC1⟩ :=
        step_storeWordFast baseIdx k w idx s hlt (by omega) hcd hpc hx6 hc1 hInv
      obtain ⟨s2, hs2, hcd2, hpc2, hI2, hP2, hC2⟩ :=
        ih baseIdx (k + 1) (idx + (storeWordFastAlu w + 1)) (m.setAt 13 (baseIdx + k) w) s1
          (by omega) (by omega) hcd1 hpc1 hx6_1 hc2 hI1
      refine ⟨s2, stepN_add_comp hs1 hs2, hcd2, by simpa [Nat.add_assoc] using hpc2,
        by simpa [Nat.add_assoc] using hI2, fun a ha => (hP2 a ha).trans (hP1 a ha), ?_⟩
      exact CostVec.le_trans hC2 (by rw [← CostVec.add_assoc]; exact CostVec.add_le_add hC1 (CostVec.le_refl _))
    · simp only [hlt, ↓reduceIte] at hcat ⊢
      have hk255 : k = 255 := by omega
      subst hk255
      have h2040 : BitVec.signExtend 64 2040#12 = BitVec.ofNat 64 2040 :=
        signExtend_ofNat12_lt 2040 (by omega)
      have hBump : RAM_BASE + BitVec.ofNat 64 (8 * baseIdx) + BitVec.signExtend 64 2040#12 =
          RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + 255)) := by
        apply BitVec.eq_of_toNat_eq
        rw [h2040]; simp only [RAM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold RT_DATA_WORDS at hbd; omega
      have hAddiAt : code (codeAddr idx) = some (encode (.ADDI .x6 .x6 2040#12)) :=
        hcat.head
      let s0 := ((s.setReg .x6 (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + 255)))).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
      have hAddiEx : execInstr s (.ADDI .x6 .x6 2040#12) =
          some ((s.setReg .x6 (RAM_BASE + BitVec.ofNat 64 (8 * (baseIdx + 255)))).setPC (codeAddr (idx + 1))) := by
        unfold execInstr; dsimp only; rw [hpc, hx6, hBump, codeAddr_succ]
      have hs0 : stepN 1 s = some s0 := by
        rw [stepN_one]
        exact step_encoded (s := s) (i := .ADDI .x6 .x6 2040#12) (by rw [hpc, hcd]; exact hAddiAt) trivial hAddiEx
      have hI0 : Inv fns starts rs m fuel depth s0 :=
        { ram_eq := by simp [s0, hInv.ram_eq], regs_eq := fun r => by simp [s0, regToRv_ne_x6 r, hInv.regs_eq r],
          rbase_eq := by simp [s0, hInv.rbase_eq], bmask_eq := by simp [s0, hInv.bmask_eq],
          dmask_eq := by simp [s0, hInv.dmask_eq], fuel_eq := by simp [s0, hInv.fuel_eq],
          fuel_lt := hInv.fuel_lt, depth_eq := by simp [s0, hInv.depth_eq],
          depth_le := hInv.depth_le, sp_eq := by simp [s0, hInv.sp_eq], mem_rel := hInv.mem_rel }
      have hcatRest : CodeAt code (idx + 1) (emitStoreWordFast 0#12 w ++ compileInitWordsGo 1 tl) :=
        hcat.tail
      have hc1 : CodeAt code (idx + 1) (emitStoreWordFast (BitVec.ofNat 12 (8 * 0)) w) :=
        hcatRest.append_left
      have hc2 := hcatRest.append_right; rw [emitStoreWordFast_length] at hc2
      obtain ⟨s1, hs1, hcd1, hpc1, hx6_1, hI1, hP1, hC1⟩ :=
        step_storeWordFast (baseIdx + 255) 0 w (idx + 1) s0 (by decide) (by omega)
          (by simp [s0, hcd]) rfl (by simp [s0]) hc1 hI0
      obtain ⟨s2, hs2, hcd2, hpc2, hI2, hP2, hC2⟩ :=
        ih (baseIdx + 255) 1 (idx + 1 + (storeWordFastAlu w + 1)) (m.setAt 13 (baseIdx + 255 + 0) w) s1
          (by decide) (by omega) hcd1 hpc1 hx6_1 hc2 hI1
      refine ⟨s2, ?_, hcd2, ?_, ?_, fun a ha => (hP2 a ha).trans (hP1 a ha), ?_⟩
      · exact stepN_add_comp (stepN_add_comp hs0 hs1) hs2
      · rw [show idx + 1 + (storeWordFastAlu w + 1) + initWordsGoLen 1 tl =
            idx + (1 + (storeWordFastAlu w + 1) + initWordsGoLen 1 tl) by omega] at hpc2
        exact hpc2
      · rw [Nat.add_zero] at hI2
        rw [show baseIdx + 255 + 1 = baseIdx + 255 + 1 from rfl] at hI2
        exact hI2
      have hC1' : s1.cost.le (s.cost + { alu := storeWordFastAlu w + 1, mem := 1 }) := by
        have := hC1; simp only [s0, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg] at this
        exact CostVec.le_trans this ⟨by simp [CostVec.add_alu]; omega, by simp [CostVec.add_mem], by simp [CostVec.add_branch], by simp [CostVec.add_mulDiv]⟩
      exact CostVec.le_trans hC2 (by rw [← CostVec.add_assoc]; exact CostVec.add_le_add hC1' (CostVec.le_refl _))

private theorem step_initWords {fns starts code rs m fuel depth}
    (baseWord : Nat) (ws : List Word) (idx : Nat) (s : MachineState)
    (hbd : baseWord + ws.length ≤ RT_DATA_WORDS)
    (hcd : s.code = code) (hpc : s.pc = codeAddr idx)
    (hcat : CodeAt code idx (compileStmt starts idx (.initWords baseWord ws)))
    (hInv : Inv fns starts rs m fuel depth s) :
    ∃ steps s',
      stepN steps s = some s' ∧ s'.code = code ∧ s'.pc = codeAddr (idx + stmtCodeLen (.initWords baseWord ws)) ∧
      Inv fns starts rs (evalInitWords m baseWord ws) fuel depth s' ∧
      (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
      s'.cost.le (s.cost + flatCost (.initWords baseWord ws)) := by
  cases ws with
  | nil =>
    exact ⟨0, s, rfl, hcd, by simpa [stmtCodeLen, initWordsCodeLen] using hpc, hInv, fun _ _ => rfl,
      by simp [flatCost, initWordsCost]; exact CostVec.le_refl _⟩
  | cons w tl =>
    simp only [compileStmt, compileInitWords, stmtCodeLen, initWordsCodeLen, flatCost, initWordsCost, List.length_cons] at hbd hcat ⊢
    let addr : Word := RAM_BASE + BitVec.ofNat 64 (8 * baseWord)
    generalize hp : wordFastParts addr = parts at hcat
    rcases parts with ⟨top20, hi12, mid20, lo12⟩
    dsimp only at hcat
    have hRec : immU64 mid20 + BitVec.signExtend 64 lo12 = addr := by
      have := dataBase_lui_addi baseWord (by omega); dsimp only at this
      rw [show RAM_BASE + BitVec.ofNat 64 (8 * baseWord) = addr from rfl, hp] at this; exact this
    have hcatPre := hcat.append_left
    have hcatBody := hcat.append_right; simp only [List.length_cons, List.length_nil] at hcatBody
    have hs1 := step_encoded (s := s) (i := .LUI .x6 mid20) (by rw [hpc, hcd]; simpa using (hcatPre.at 0 (by simp)).1) trivial rfl
    let s1 := ((s.setReg .x6 (immU64 mid20)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
    have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost] using hs1
    have hs2 := step_encoded (s := s1) (i := .ADDI .x6 .x6 lo12) (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcatPre.at 1 (by simp)).1) trivial rfl
    let s2 := ((s1.setReg .x6 addr).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
    have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; simpa [execInstr, s1, hRec, codeAddr_succ, instrCost, Nat.add_assoc] using hs2
    have hI2 : Inv fns starts rs m fuel depth s2 :=
      { ram_eq := by simp [s2, s1, hInv.ram_eq], regs_eq := fun r => by simp [s2, s1, regToRv_ne_x6 r, hInv.regs_eq r],
        rbase_eq := by simp [s2, s1, hInv.rbase_eq], bmask_eq := by simp [s2, s1, hInv.bmask_eq],
        dmask_eq := by simp [s2, s1, hInv.dmask_eq], fuel_eq := by simp [s2, s1, hInv.fuel_eq],
        fuel_lt := hInv.fuel_lt, depth_eq := by simp [s2, s1, hInv.depth_eq],
        depth_le := hInv.depth_le, sp_eq := by simp [s2, s1, hInv.sp_eq], mem_rel := hInv.mem_rel }
    obtain ⟨s3, hs3, hcd3, hpc3, hI3, hP3, hC3⟩ :=
      step_initWordsGo (w :: tl) baseWord 0 (idx + 2) m s2 (by decide) (by omega)
        (by simp [s2, s1, hcd]) rfl (by simp [s2, addr]) hcatBody hI2
    refine ⟨1 + 1 + initWordsGoLen 0 (w :: tl), s3, stepN_add_comp (stepN_add_comp hs1' hs2') hs3,
      hcd3, by simpa [Nat.add_assoc] using hpc3, by simpa using hI3, hP3, ?_⟩
    have hCo2 : s2.cost = s.cost + { alu := 2 } := by
      simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]; repeat rw [CostVec.add_assoc]; rfl
    rw [hCo2, CostVec.add_assoc] at hC3; exact hC3

private theorem step_branch8 (s : MachineState) (op : CmpOp) (ra rb : Reg) (idx : Nat)
    (hpc : s.pc = codeAddr idx)
    (hf : s.code (codeAddr idx) = some (encode (compileBranch op ra rb 8#13))) :
    let cond := evalCmpOp op (s.getReg ra) (s.getReg rb)
    let tgt := if cond then codeAddr (idx + 2) else codeAddr (idx + 1)
    ∃ s',
      stepN 1 s = some s' ∧
      s'.pc = tgt ∧ s'.cost = s.cost + { branch := 1 } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧ s'.regs = s.regs := by
  have hv : (compileBranch op ra rb 8#13).validEncoding := by cases op <;> simp [compileBranch, Instr.validEncoding]
  have hc : instrCost (compileBranch op ra rb 8#13) = { branch := 1 } := by cases op <;> rfl
  let tgt := if evalCmpOp op (s.getReg ra) (s.getReg rb) then codeAddr (idx + 2) else codeAddr (idx + 1)
  let s' := (s.setPC tgt).addCost { branch := 1 }
  have hs1 := step_encoded (s := s) (i := compileBranch op ra rb 8#13) (by rw [hpc]; exact hf) hv (execBranch8_eq s op ra rb idx hpc)
  rw [hc] at hs1
  exact ⟨s', by rw [stepN_one]; exact hs1, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_jal_x0 (s : MachineState) (cur tgt : Nat)
    (hc : cur ≤ RT_MAX_CODE) (ht : tgt ≤ RT_MAX_CODE)
    (hpc : s.pc = codeAddr cur)
    (hf : s.code (codeAddr cur) = some (encode (.JAL .x0 (jalImm ((tgt : Int) - (cur : Int)))))) :
    ∃ s',
      stepN 1 s = some s' ∧
      s'.pc = codeAddr tgt ∧ s'.cost = s.cost + { branch := 1 } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧ s'.regs = s.regs := by
  have hex : execInstr s (.JAL .x0 (jalImm ((tgt : Int) - (cur : Int)))) = some (s.setPC (codeAddr tgt)) := by
    unfold execInstr; dsimp only
    rw [hpc, codeAddr_add_jalImm cur tgt hc ht, isAlignedPC_codeAddr]
    simp
  let s' := (s.setPC (codeAddr tgt)).addCost { branch := 1 }
  have hs1 := step_encoded (s := s) (i := .JAL .x0 (jalImm ((tgt : Int) - (cur : Int))))
    (by rw [hpc]; exact hf) (jalImm_valid _) hex
  exact ⟨s', by rw [stepN_one]; exact hs1, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalZero_fuel (st : Stmt) (rs : MRegs) (m : MemTree) :
    (evalZero st rs m).2.2 = 0 := by
  induction st generalizing rs m with
  | seq s1 s2 _ ih2 => simp [evalZero, ih2]
  | ite _ _ _ sT sE ihT ihE => simp only [evalZero]; split <;> first | exact ihT rs m | exact ihE rs m
  | _ => rfl

private theorem bitvec_sub_one_nat (x : Nat) :
    BitVec.ofNat 64 (x + 1) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = 0#64 by decide,
      BitVec.add_zero]

private theorem cost_le_add_zero (a b : CostVec) (h : a.le b) : a.le (b + CostVec.zero) := by
  rw [CostVec.add_zero]; exact h

private theorem compileStmt_sound_aux
    (fns : List Stmt) (starts : List Nat) (code : Word → Option InstWord)
    (hFns : FnsLoaded fns starts code)
    (hCallsFns : ∀ b ∈ fns, stmtCallsOk fns.length b = true)
    (cap : Nat) :
    ∀ (st : Stmt) (idx : Nat) (rs : MRegs) (m : MemTree) (fuel depth : Nat) (s : MachineState),
      s.code = code →
      s.pc = codeAddr idx →
      idx + stmtCodeLen st ≤ RT_MAX_CODE →
      CodeAt code idx (compileStmt starts idx st) →
      stmtCallsOk fns.length st = true →
      (maxWhileBodyCost st).le (progUnitCost fns) →
      fuel ≤ cap →
      Inv fns starts rs m fuel depth s →
      let res := evalBody fns cap st rs m fuel depth
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.code = code ∧
        s'.pc = codeAddr (idx + stmtCodeLen st) ∧
        res.2.2 ≤ fuel ∧
        Inv fns starts res.1 res.2.1 res.2.2 depth s' ∧
        (∀ addr : Word, (spForDepth depth).toNat ≤ addr.toNat → s'.mem addr = s.mem addr) ∧
        s'.cost.le (s.cost + flatCost st + costScale (fuel - res.2.2) (progUnitCost fns)) := by
  induction cap with
  | zero =>
    intro st idx rs m fuel depth s hcd hpc hbd hcat hsc hunit hfle hInv
    have hf0 : fuel = 0 := by omega
    subst hf0
    induction st generalizing idx rs m s with
    | skip =>
      refine ⟨0, s, rfl, hcd, by simpa [stmtCodeLen] using hpc, Nat.le_refl 0, hInv, fun _ _ => rfl, ?_⟩
      simp [flatCost, costScale_zero]; exact CostVec.le_refl _
    | movImm d v =>
      obtain ⟨s', hs', hpc', hco', hcd', hm', hrm', hdv, hoth⟩ :=
        stepN_emitImm64 s idx d v hpc (hcd ▸ hcat)
      refine ⟨immCodeLen v, s', hs', hcd'.trans hcd, hpc', Nat.le_refl 0,
        inv_setReg hInv d v s' hrm' hm' hdv (fun r hr _ => hoth r hr), fun a _ => by rw [hm'], ?_⟩
      simp [flatCost, costScale_zero, hco']; exact CostVec.le_refl _
    | mov d src =>
      simp only [compileStmt] at hcat
      let s' := ((s.setReg (regToRv d) (rs.get src)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
      have hex : execInstr s (.ADDI (regToRv d) (regToRv src) 0#12) = some ((s.setReg (regToRv d) (rs.get src)).setPC (codeAddr (idx + 1))) := by
        unfold execInstr; simp [hpc, codeAddr_succ, hInv.regs_eq src, show BitVec.signExtend 64 0#12 = 0#64 from rfl]
      have hs1 := step_encoded (s := s) (i := .ADDI (regToRv d) (regToRv src) 0#12)
        (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial hex
      refine ⟨1, s', by rw [stepN_one]; exact hs1, by simp [s', hcd], rfl, Nat.le_refl 0,
        inv_setReg hInv d (rs.get src) s' (by simp [s']) (by simp [s']) (by simp [s', regToRv_ne_x0]) (by intro r hr _; simp [s', hr]),
        fun _ _ => by simp [s'], by simp [s', flatCost, costScale_zero]; exact CostVec.le_refl _⟩
    | binop op d a b =>
      simp only [compileStmt] at hcat
      let s' := ((s.setReg (regToRv d) (evalBinOp op (s.getReg (regToRv a)) (s.getReg (regToRv b)))).setPC (codeAddr (idx + 1))).addCost (instrCost (compileBinOp op (regToRv d) (regToRv a) (regToRv b)))
      have hs1 := step_encoded (s := s) (i := compileBinOp op (regToRv d) (regToRv a) (regToRv b))
        (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) (by cases op <;> exact trivial)
        (evalBinOp_exec s op (regToRv d) (regToRv a) (regToRv b) idx hpc)
      refine ⟨1, s', by rw [stepN_one]; exact hs1, by simp [s', hcd], rfl, Nat.le_refl 0,
        inv_setReg hInv d (evalBinOp op (rs.get a) (rs.get b)) s' (by simp [s']) (by simp [s'])
          (by simp [s', regToRv_ne_x0, hInv.regs_eq a, hInv.regs_eq b]) (by intro r hr _; simp [s', hr]),
        fun _ _ => by simp [s'], by simp [s', binOp_cost_eq, costScale_zero]; exact CostVec.le_refl _⟩
    | addImm d src imm =>
      simp only [compileStmt] at hcat
      let s' := ((s.setReg (regToRv d) (rs.get src + BitVec.signExtend 64 imm)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
      have hex : execInstr s (.ADDI (regToRv d) (regToRv src) imm) = some ((s.setReg (regToRv d) (rs.get src + BitVec.signExtend 64 imm)).setPC (codeAddr (idx + 1))) := by
        unfold execInstr; simp [hpc, codeAddr_succ, hInv.regs_eq src]
      have hs1 := step_encoded (s := s) (i := .ADDI (regToRv d) (regToRv src) imm)
        (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial hex
      refine ⟨1, s', by rw [stepN_one]; exact hs1, by simp [s', hcd], rfl, Nat.le_refl 0,
        inv_setReg hInv d (rs.get src + BitVec.signExtend 64 imm) s' (by simp [s']) (by simp [s']) (by simp [s', regToRv_ne_x0]) (by intro r hr _; simp [s', hr]),
        fun _ _ => by simp [s'], by simp [s', flatCost, costScale_zero]; exact CostVec.le_refl _⟩
    | load8 d a =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_load8 d a idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl 0, hInv', hpr', by simpa [evalBody, evalZero, costScale_zero, CostVec.add_zero] using hco'⟩
    | store8 a v =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_store8 a v idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl 0, hInv', hpr', by simpa [evalBody, evalZero, costScale_zero, CostVec.add_zero] using hco'⟩
    | load64 d a =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_load64 d a idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl 0, hInv', hpr', by simpa [evalBody, evalZero, costScale_zero, CostVec.add_zero] using hco'⟩
    | store64 a v =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_store64 a v idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl 0, hInv', hpr', by simpa [evalBody, evalZero, costScale_zero, CostVec.add_zero] using hco'⟩
    | initWords base ws =>
      simp only [stmtCallsOk, decide_eq_true_eq] at hsc
      obtain ⟨st, s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_initWords base ws idx s hsc hcd hpc hcat hInv
      exact ⟨st, s', hs', hcd', hpc', Nat.le_refl 0, hInv', hpr', by simpa [evalBody, evalZero, costScale_zero, CostVec.add_zero] using hco'⟩
    | seq s1 s2 ih1 ih2 =>
      simp only [compileStmt, stmtCodeLen, stmtCallsOk, Bool.and_eq_true, maxWhileBodyCost] at hbd hcat hsc hunit ⊢
      have hc1 := hcat.append_left
      have hc2 := hcat.append_right; rw [stmtCodeLen_compileStmt] at hc2
      obtain ⟨st1, m1, hst1, hcd1, hpc1, _, hInv1, hpr1, hco1⟩ :=
        ih1 idx rs m s hcd hpc (by omega) hc1 hsc.1 (CostVec.le_trans (costMax_le_left _ _) hunit) hInv
      have hzf1 : (evalZero s1 rs m).2.2 = 0 := evalZero_fuel s1 rs m
      simp only [evalBody, evalZero] at hInv1 hco1
      rw [hzf1] at hInv1 hco1
      obtain ⟨st2, m2, hst2, hcd2, hpc2, _, hInv2, hpr2, hco2⟩ :=
        ih2 (idx + stmtCodeLen s1) (evalZero s1 rs m).1 (evalZero s1 rs m).2.1 m1 hcd1 hpc1 (by omega) hc2 hsc.2
          (CostVec.le_trans (costMax_le_right _ _) hunit) hInv1
      have hzf2 : (evalZero s2 (evalZero s1 rs m).1 (evalZero s1 rs m).2.1).2.2 = 0 := evalZero_fuel s2 _ _
      simp only [evalBody, evalZero] at hInv2 ⊢
      refine ⟨st1 + st2, m2, stepN_add_comp hst1 hst2, hcd2, by simpa [Nat.add_assoc] using hpc2,
        by rw [hzf2]; exact Nat.le_refl 0, hInv2, fun a ha => (hpr2 a ha).trans (hpr1 a ha), ?_⟩
      simp only [evalBody, evalZero, hzf2, Nat.sub_self, costScale_zero, CostVec.add_zero, flatCost] at hco1 hco2 ⊢
      exact CostVec.le_trans hco2 (by rw [← CostVec.add_assoc]; exact CostVec.add_le_add hco1 (CostVec.le_refl _))
    | ite op a b sT sE ihT ihE =>
      simp only [compileStmt, stmtCodeLen, stmtCallsOk, Bool.and_eq_true, maxWhileBodyCost, List.append_assoc, List.cons_append, List.nil_append] at hbd hcat hsc hunit ⊢
      have hBrAt : code (codeAddr idx) = some (encode (compileBranch op (regToRv a) (regToRv b) 8#13)) := by
        simpa using (hcat.at 0 (by simp)).1
      have hJal1At : code (codeAddr (idx + 1)) = some (encode (.JAL .x0 (jalImm ((stmtCodeLen sT + 2 : Nat) : Int)))) := by
        simpa using (hcat.at 1 (by simp)).1
      have hBodyT : CodeAt code (idx + 2) (compileStmt starts (idx + 2) sT) := by
        simpa [Nat.add_assoc] using hcat.tail.tail.append_left
      have hAfterT : CodeAt code (idx + 2 + stmtCodeLen sT) (.JAL .x0 (jalImm ((stmtCodeLen sE + 1 : Nat) : Int)) :: compileStmt starts (idx + 3 + stmtCodeLen sT) sE) := by
        simpa [stmtCodeLen_compileStmt, Nat.add_assoc] using hcat.tail.tail.append_right
      have hJal2At : code (codeAddr (idx + 2 + stmtCodeLen sT)) =
          some (encode (.JAL .x0 (jalImm ((stmtCodeLen sE + 1 : Nat) : Int)))) := by
        simpa using (hAfterT.at 0 (by simp)).1
      have hBodyE : CodeAt code (idx + 3 + stmtCodeLen sT) (compileStmt starts (idx + 3 + stmtCodeLen sT) sE) := by
        simpa [show idx + 2 + stmtCodeLen sT + 1 = idx + 3 + stmtCodeLen sT by omega] using hAfterT.tail
      obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hrm1, hrg1⟩ := step_branch8 s op (regToRv a) (regToRv b) idx hpc (hcd ▸ hBrAt)
      have hInv1 : Inv fns starts rs m 0 depth s1 :=
        { ram_eq := hrm1.trans hInv.ram_eq
          regs_eq := fun r => by unfold MachineState.getReg; rw [hrg1]; exact hInv.regs_eq r
          rbase_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.rbase_eq
          bmask_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.bmask_eq
          dmask_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.dmask_eq
          fuel_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.fuel_eq
          fuel_lt := hInv.fuel_lt
          depth_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.depth_eq
          depth_le := hInv.depth_le
          sp_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.sp_eq
          mem_rel := hm1 ▸ hInv.mem_rel }
      have hCondEq : evalCmpOp op (s.getReg (regToRv a)) (s.getReg (regToRv b)) = evalCmpOp op (rs.get a) (rs.get b) := by
        rw [hInv.regs_eq a, hInv.regs_eq b]
      rw [hCondEq] at hpc1
      cases hC : evalCmpOp op (rs.get a) (rs.get b) with
      | true =>
        simp only [hC, ↓reduceIte] at hpc1 ⊢
        obtain ⟨stT, sT', hsT', hcdT, hpcT, _, hInvT, hprT, hcoT⟩ :=
          ihT (idx + 2) rs m s1 (hcd1.trans hcd) hpc1 (by omega) hBodyT hsc.1 (CostVec.le_trans (costMax_le_left _ _) hunit) hInv1
        have hJal2At' : sT'.code (codeAddr (idx + 2 + stmtCodeLen sT)) =
            some (encode (.JAL .x0 (jalImm (((idx + 3 + stmtCodeLen sT + stmtCodeLen sE : Nat) : Int) - ((idx + 2 + stmtCodeLen sT : Nat) : Int))))) := by
          rw [hcdT, show ((idx + 3 + stmtCodeLen sT + stmtCodeLen sE : Nat) : Int) - ((idx + 2 + stmtCodeLen sT : Nat) : Int) = ((stmtCodeLen sE + 1 : Nat) : Int) by omega]
          exact hJal2At
        obtain ⟨sF, hsF, hpcF, hcoF, hcdF, hmF, hrmF, hrgF⟩ :=
          step_jal_x0 sT' (idx + 2 + stmtCodeLen sT) (idx + 3 + stmtCodeLen sT + stmtCodeLen sE) (by omega) (by omega) hpcT hJal2At'
        have hzfT : (evalZero sT rs m).2.2 = 0 := evalZero_fuel sT rs m
        simp only [evalBody, evalZero, hC, ↓reduceIte] at hInvT ⊢
        refine ⟨1 + stT + 1, sF, stepN_add_comp (stepN_add_comp hs1 hsT') hsF, hcdF.trans hcdT,
          by simpa [show idx + 3 + stmtCodeLen sT + stmtCodeLen sE = idx + (3 + stmtCodeLen sT + stmtCodeLen sE) by omega] using hpcF,
          by rw [hzfT]; exact Nat.le_refl 0,
          { ram_eq := hrmF.trans hInvT.ram_eq
            regs_eq := fun r => by unfold MachineState.getReg; rw [hrgF]; exact hInvT.regs_eq r
            rbase_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.rbase_eq
            bmask_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.bmask_eq
            dmask_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.dmask_eq
            fuel_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.fuel_eq
            fuel_lt := hInvT.fuel_lt
            depth_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.depth_eq
            depth_le := hInvT.depth_le
            sp_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.sp_eq
            mem_rel := hmF ▸ hInvT.mem_rel },
          fun a ha => by rw [hmF, hprT a ha, hm1], ?_⟩
        simp only [evalBody, evalZero, hC, ↓reduceIte, hzfT, costScale_zero, CostVec.add_zero, flatCost] at hcoT ⊢
        rw [hcoF]; rw [hco1] at hcoT
        have hM := costMax_le_left (flatCost sT) (flatCost sE)
        have h1a := hcoT.1; have h1m := hcoT.2.1; have h1b := hcoT.2.2.1; have h1d := hcoT.2.2.2
        have hMa := hM.1; have hMm := hM.2.1; have hMb := hM.2.2.1; have hMd := hM.2.2.2
        exact ⟨by simp only [CostVec.add_alu] at h1a ⊢; omega,
               by simp only [CostVec.add_mem] at h1m ⊢; omega,
               by simp only [CostVec.add_branch] at h1b ⊢; omega,
               by simp only [CostVec.add_mulDiv] at h1d ⊢; omega⟩
      | false =>
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
        have hJal1At' : s1.code (codeAddr (idx + 1)) =
            some (encode (.JAL .x0 (jalImm (((idx + 3 + stmtCodeLen sT : Nat) : Int) - ((idx + 1 : Nat) : Int))))) := by
          rw [hcd1, hcd, show ((idx + 3 + stmtCodeLen sT : Nat) : Int) - ((idx + 1 : Nat) : Int) = ((stmtCodeLen sT + 2 : Nat) : Int) by omega]
          exact hJal1At
        obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hrm2, hrg2⟩ :=
          step_jal_x0 s1 (idx + 1) (idx + 3 + stmtCodeLen sT) (by omega) (by omega) hpc1 hJal1At'
        have hInv2 : Inv fns starts rs m 0 depth s2 :=
          { ram_eq := hrm2.trans hInv1.ram_eq
            regs_eq := fun r => by unfold MachineState.getReg; rw [hrg2]; exact hInv1.regs_eq r
            rbase_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.rbase_eq
            bmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.bmask_eq
            dmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.dmask_eq
            fuel_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.fuel_eq
            fuel_lt := hInv1.fuel_lt
            depth_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.depth_eq
            depth_le := hInv1.depth_le
            sp_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.sp_eq
            mem_rel := hm2 ▸ hInv1.mem_rel }
        obtain ⟨stE, sE', hsE', hcdE, hpcE, _, hInvE, hprE, hcoE⟩ :=
          ihE (idx + 3 + stmtCodeLen sT) rs m s2 (hcd2.trans (hcd1.trans hcd)) hpc2 (by omega) hBodyE hsc.2
            (CostVec.le_trans (costMax_le_right _ _) hunit) hInv2
        have hzfE : (evalZero sE rs m).2.2 = 0 := evalZero_fuel sE rs m
        simp only [evalBody, evalZero, hC, Bool.false_eq_true, ↓reduceIte] at hInvE ⊢
        refine ⟨1 + 1 + stE, sE', stepN_add_comp (stepN_add_comp hs1 hs2) hsE', hcdE,
          by simpa [show idx + 3 + stmtCodeLen sT + stmtCodeLen sE = idx + (3 + stmtCodeLen sT + stmtCodeLen sE) by omega] using hpcE,
          by rw [hzfE]; exact Nat.le_refl 0, hInvE, fun a ha => by rw [hprE a ha, hm2, hm1], ?_⟩
        simp only [evalBody, evalZero, hC, Bool.false_eq_true, ↓reduceIte, hzfE, costScale_zero, CostVec.add_zero, flatCost] at hcoE ⊢
        rw [hco2, hco1] at hcoE
        have hM := costMax_le_right (flatCost sT) (flatCost sE)
        have h1a := hcoE.1; have h1m := hcoE.2.1; have h1b := hcoE.2.2.1; have h1d := hcoE.2.2.2
        have hMa := hM.1; have hMm := hM.2.1; have hMb := hM.2.2.1; have hMd := hM.2.2.2
        exact ⟨by simp only [CostVec.add_alu] at h1a ⊢; omega,
               by simp only [CostVec.add_mem] at h1m ⊢; omega,
               by simp only [CostVec.add_branch] at h1b ⊢; omega,
               by simp only [CostVec.add_mulDiv] at h1d ⊢; omega⟩
    | while_ op a b body _ =>
      simp only [compileStmt, stmtCodeLen, List.append_assoc, List.cons_append, List.nil_append] at hbd hcat ⊢
      have hBneAt : code (codeAddr idx) = some (encode (.BNE .x30 .x0 8#13)) := by simpa using (hcat.at 0 (by simp)).1
      have hJalAt : code (codeAddr (idx + 1)) = some (encode (.JAL .x0 (jalImm ((stmtCodeLen body + 5 : Nat) : Int)))) := by simpa using (hcat.at 1 (by simp)).1
      obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hrm1, hrg1⟩ := step_branch8 s .ne .x30 .x0 idx hpc (hcd ▸ hBneAt)
      have hZero : evalCmpOp .ne (s.getReg .x30) (s.getReg .x0) = false := by simp [evalCmpOp, hInv.fuel_eq]
      rw [hZero] at hpc1; simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
      have hJalAt' : s1.code (codeAddr (idx + 1)) =
          some (encode (.JAL .x0 (jalImm (((idx + 6 + stmtCodeLen body : Nat) : Int) - ((idx + 1 : Nat) : Int))))) := by
        rw [hcd1, hcd, show ((idx + 6 + stmtCodeLen body : Nat) : Int) - ((idx + 1 : Nat) : Int) = ((stmtCodeLen body + 5 : Nat) : Int) by omega]
        exact hJalAt
      obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hrm2, hrg2⟩ :=
        step_jal_x0 s1 (idx + 1) (idx + 6 + stmtCodeLen body) (by omega) (by omega) hpc1 hJalAt'
      refine ⟨2, s2, stepN_add_comp hs1 hs2, hcd2.trans (hcd1.trans hcd),
        by simpa [show idx + 6 + stmtCodeLen body = idx + (6 + stmtCodeLen body) by omega] using hpc2,
        Nat.le_refl 0,
        { ram_eq := hrm2.trans (hrm1.trans hInv.ram_eq)
          regs_eq := fun r => by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.regs_eq r
          rbase_eq := by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.rbase_eq
          bmask_eq := by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.bmask_eq
          dmask_eq := by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.dmask_eq
          fuel_eq := by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.fuel_eq
          fuel_lt := hInv.fuel_lt
          depth_eq := by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.depth_eq
          depth_le := hInv.depth_le
          sp_eq := by unfold MachineState.getReg; rw [hrg2, hrg1]; exact hInv.sp_eq
          mem_rel := (hm2.trans hm1) ▸ hInv.mem_rel },
        fun _ _ => by rw [hm2, hm1], ?_⟩
      simp only [evalBody, evalZero, costScale_zero, CostVec.add_zero, flatCost, hco2, hco1]
      exact ⟨by simp, by simp, by simp; omega, by simp⟩
    | call fnIdx =>
      simp only [compileStmt, stmtCodeLen] at hbd hcat ⊢
      have hex1 : execInstr s (.BEQ .x30 .x0 28#13) = some (s.setPC (codeAddr (idx + 7))) := by
        unfold execInstr; simp [hInv.fuel_eq, hpc, codeAddr_add_28, isAlignedPC_codeAddr]
      have hs1 := step_encoded (s := s) (i := .BEQ .x30 .x0 28#13) (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) (by simp [Instr.validEncoding]) hex1
      let s1 := (s.setPC (codeAddr (idx + 7))).addCost { branch := 1 }
      have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; exact hs1
      have hs2 := step_encoded (s := s1) (i := .ADDI .x10 .x0 0#12)
        (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 7 (by simp)).1) trivial rfl
      refine ⟨2, _, stepN_add_comp hs1' (by rw [stepN_one]; exact hs2), by simp [s1, hcd],
        by simp [execInstr, s1, codeAddr_succ, Nat.add_assoc], Nat.le_refl 0,
        inv_setReg hInv .r0 0#64 _ (by simp [execInstr, s1]) (by simp [execInstr, s1])
          (by simp [execInstr, regToRv]) (by intro r hr _; simp [execInstr, s1, regToRv] at hr ⊢; simp [hr]),
        fun _ _ => by simp [execInstr, s1],
        by simp only [evalBody, evalZero, execInstr, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg,
                      instrCost, flatCost, costScale_zero, CostVec.add_zero]
           exact ⟨by simp [CostVec.add_alu], by simp [CostVec.add_mem], by simp [CostVec.add_branch]; omega, by simp [CostVec.add_mulDiv]⟩⟩
  | succ cap ihCap =>
    intro st idx rs m fuel depth s hcd hpc hbd hcat hsc hunit hfle hInv
    induction st generalizing idx rs m fuel s with
    | skip =>
      refine ⟨0, s, rfl, hcd, by simpa [stmtCodeLen] using hpc, Nat.le_refl fuel, hInv, fun _ _ => rfl, ?_⟩
      simp [evalBody, evalStep, flatCost, costScale_zero]; exact CostVec.le_refl _
    | movImm d v =>
      obtain ⟨s', hs', hpc', hco', hcd', hm', hrm', hdv, hoth⟩ :=
        stepN_emitImm64 s idx d v hpc (hcd ▸ hcat)
      refine ⟨immCodeLen v, s', hs', hcd'.trans hcd, hpc', Nat.le_refl fuel,
        inv_setReg hInv d v s' hrm' hm' hdv (fun r hr _ => hoth r hr), fun a _ => by rw [hm'], ?_⟩
      simp [evalBody, evalStep, flatCost, costScale_zero, hco']; exact CostVec.le_refl _
    | mov d src =>
      simp only [compileStmt] at hcat
      let s' := ((s.setReg (regToRv d) (rs.get src)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
      have hex : execInstr s (.ADDI (regToRv d) (regToRv src) 0#12) = some ((s.setReg (regToRv d) (rs.get src)).setPC (codeAddr (idx + 1))) := by
        unfold execInstr; simp [hpc, codeAddr_succ, hInv.regs_eq src, show BitVec.signExtend 64 0#12 = 0#64 from rfl]
      have hs1 := step_encoded (s := s) (i := .ADDI (regToRv d) (regToRv src) 0#12)
        (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial hex
      refine ⟨1, s', by rw [stepN_one]; exact hs1, by simp [s', hcd], rfl, Nat.le_refl fuel,
        inv_setReg hInv d (rs.get src) s' (by simp [s']) (by simp [s']) (by simp [s', regToRv_ne_x0]) (by intro r hr _; simp [s', hr]),
        fun _ _ => by simp [s'], by simp [s', evalBody, evalStep, flatCost, costScale_zero]; exact CostVec.le_refl _⟩
    | binop op d a b =>
      simp only [compileStmt] at hcat
      let s' := ((s.setReg (regToRv d) (evalBinOp op (s.getReg (regToRv a)) (s.getReg (regToRv b)))).setPC (codeAddr (idx + 1))).addCost (instrCost (compileBinOp op (regToRv d) (regToRv a) (regToRv b)))
      have hs1 := step_encoded (s := s) (i := compileBinOp op (regToRv d) (regToRv a) (regToRv b))
        (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) (by cases op <;> exact trivial)
        (evalBinOp_exec s op (regToRv d) (regToRv a) (regToRv b) idx hpc)
      refine ⟨1, s', by rw [stepN_one]; exact hs1, by simp [s', hcd], rfl, Nat.le_refl fuel,
        inv_setReg hInv d (evalBinOp op (rs.get a) (rs.get b)) s' (by simp [s']) (by simp [s'])
          (by simp [s', regToRv_ne_x0, hInv.regs_eq a, hInv.regs_eq b]) (by intro r hr _; simp [s', hr]),
        fun _ _ => by simp [s'], by simp [s', evalBody, evalStep, binOp_cost_eq, costScale_zero]; exact CostVec.le_refl _⟩
    | addImm d src imm =>
      simp only [compileStmt] at hcat
      let s' := ((s.setReg (regToRv d) (rs.get src + BitVec.signExtend 64 imm)).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
      have hex : execInstr s (.ADDI (regToRv d) (regToRv src) imm) = some ((s.setReg (regToRv d) (rs.get src + BitVec.signExtend 64 imm)).setPC (codeAddr (idx + 1))) := by
        unfold execInstr; simp [hpc, codeAddr_succ, hInv.regs_eq src]
      have hs1 := step_encoded (s := s) (i := .ADDI (regToRv d) (regToRv src) imm)
        (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) trivial hex
      refine ⟨1, s', by rw [stepN_one]; exact hs1, by simp [s', hcd], rfl, Nat.le_refl fuel,
        inv_setReg hInv d (rs.get src + BitVec.signExtend 64 imm) s' (by simp [s']) (by simp [s']) (by simp [s', regToRv_ne_x0]) (by intro r hr _; simp [s', hr]),
        fun _ _ => by simp [s'], by simp [s', evalBody, evalStep, flatCost, costScale_zero]; exact CostVec.le_refl _⟩
    | load8 d a =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_load8 d a idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl fuel, hInv', hpr', by simpa [evalBody, evalStep, Nat.sub_self, costScale_zero, CostVec.add_zero] using hco'⟩
    | store8 a v =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_store8 a v idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl fuel, hInv', hpr', by simpa [evalBody, evalStep, Nat.sub_self, costScale_zero, CostVec.add_zero] using hco'⟩
    | load64 d a =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_load64 d a idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl fuel, hInv', hpr', by simpa [evalBody, evalStep, Nat.sub_self, costScale_zero, CostVec.add_zero] using hco'⟩
    | store64 a v =>
      obtain ⟨s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_store64 a v idx s hcd hpc hcat hInv
      exact ⟨3, s', hs', hcd', hpc', Nat.le_refl fuel, hInv', hpr', by simpa [evalBody, evalStep, Nat.sub_self, costScale_zero, CostVec.add_zero] using hco'⟩
    | initWords base ws =>
      simp only [stmtCallsOk, decide_eq_true_eq] at hsc
      obtain ⟨st, s', hs', hcd', hpc', hInv', hpr', hco'⟩ := step_initWords base ws idx s hsc hcd hpc hcat hInv
      exact ⟨st, s', hs', hcd', hpc', Nat.le_refl fuel, hInv', hpr', by simpa [evalBody, evalStep, Nat.sub_self, costScale_zero, CostVec.add_zero] using hco'⟩
    | seq s1 s2 ih1 ih2 =>
      simp only [compileStmt, stmtCodeLen, stmtCallsOk, Bool.and_eq_true, maxWhileBodyCost] at hbd hcat hsc hunit ⊢
      have hc1 := hcat.append_left
      have hc2 := hcat.append_right; rw [stmtCodeLen_compileStmt] at hc2
      obtain ⟨st1, m1, hst1, hcd1, hpc1, hf1, hInv1, hpr1, hco1⟩ :=
        ih1 idx rs m fuel s hcd hpc (by omega) hc1 hsc.1 (CostVec.le_trans (costMax_le_left _ _) hunit) hfle hInv
      let r1 := evalBody fns (cap + 1) s1 rs m fuel depth
      obtain ⟨st2, m2, hst2, hcd2, hpc2, hf2, hInv2, hpr2, hco2⟩ :=
        ih2 (idx + stmtCodeLen s1) r1.1 r1.2.1 r1.2.2 m1 hcd1 hpc1 (by omega) hc2 hsc.2
          (CostVec.le_trans (costMax_le_right _ _) hunit) (Nat.le_trans hf1 hfle) hInv1
      refine ⟨st1 + st2, m2, stepN_add_comp hst1 hst2, hcd2, by simpa [Nat.add_assoc] using hpc2,
        Nat.le_trans hf2 hf1, hInv2, fun a ha => (hpr2 a ha).trans (hpr1 a ha), ?_⟩
      simp only [r1, evalBody, evalStep, flatCost] at hco1 hco2 ⊢
      have hsum : fuel - (evalStep (evalBody fns cap) fns s2 (evalStep (evalBody fns cap) fns s1 rs m fuel depth).1 (evalStep (evalBody fns cap) fns s1 rs m fuel depth).2.1 (evalStep (evalBody fns cap) fns s1 rs m fuel depth).2.2 depth).2.2 =
          (fuel - (evalStep (evalBody fns cap) fns s1 rs m fuel depth).2.2) +
          ((evalStep (evalBody fns cap) fns s1 rs m fuel depth).2.2 - (evalStep (evalBody fns cap) fns s2 (evalStep (evalBody fns cap) fns s1 rs m fuel depth).1 (evalStep (evalBody fns cap) fns s1 rs m fuel depth).2.1 (evalStep (evalBody fns cap) fns s1 rs m fuel depth).2.2 depth).2.2) := by
        simp only [r1, evalBody] at hf1 hf2 ⊢; omega
      rw [hsum, costScale_add]
      have h1a := hco1.1; have h1m := hco1.2.1; have h1b := hco1.2.2.1; have h1d := hco1.2.2.2
      have h2a := hco2.1; have h2m := hco2.2.1; have h2b := hco2.2.2.1; have h2d := hco2.2.2.2
      exact ⟨by simp only [CostVec.add_alu] at h1a h2a ⊢; omega,
             by simp only [CostVec.add_mem] at h1m h2m ⊢; omega,
             by simp only [CostVec.add_branch] at h1b h2b ⊢; omega,
             by simp only [CostVec.add_mulDiv] at h1d h2d ⊢; omega⟩
    | ite op a b sT sE ihT ihE =>
      simp only [compileStmt, stmtCodeLen, stmtCallsOk, Bool.and_eq_true, maxWhileBodyCost, List.append_assoc, List.cons_append, List.nil_append] at hbd hcat hsc hunit ⊢
      have hBrAt : code (codeAddr idx) = some (encode (compileBranch op (regToRv a) (regToRv b) 8#13)) := by
        simpa using (hcat.at 0 (by simp)).1
      have hJal1At : code (codeAddr (idx + 1)) = some (encode (.JAL .x0 (jalImm ((stmtCodeLen sT + 2 : Nat) : Int)))) := by
        simpa using (hcat.at 1 (by simp)).1
      have hBodyT : CodeAt code (idx + 2) (compileStmt starts (idx + 2) sT) := by
        simpa [Nat.add_assoc] using hcat.tail.tail.append_left
      have hAfterT : CodeAt code (idx + 2 + stmtCodeLen sT) (.JAL .x0 (jalImm ((stmtCodeLen sE + 1 : Nat) : Int)) :: compileStmt starts (idx + 3 + stmtCodeLen sT) sE) := by
        simpa [stmtCodeLen_compileStmt, Nat.add_assoc] using hcat.tail.tail.append_right
      have hJal2At : code (codeAddr (idx + 2 + stmtCodeLen sT)) =
          some (encode (.JAL .x0 (jalImm ((stmtCodeLen sE + 1 : Nat) : Int)))) := by
        simpa using (hAfterT.at 0 (by simp)).1
      have hBodyE : CodeAt code (idx + 3 + stmtCodeLen sT) (compileStmt starts (idx + 3 + stmtCodeLen sT) sE) := by
        simpa [show idx + 2 + stmtCodeLen sT + 1 = idx + 3 + stmtCodeLen sT by omega] using hAfterT.tail
      obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hrm1, hrg1⟩ := step_branch8 s op (regToRv a) (regToRv b) idx hpc (hcd ▸ hBrAt)
      have hInv1 : Inv fns starts rs m fuel depth s1 :=
        { ram_eq := hrm1.trans hInv.ram_eq
          regs_eq := fun r => by unfold MachineState.getReg; rw [hrg1]; exact hInv.regs_eq r
          rbase_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.rbase_eq
          bmask_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.bmask_eq
          dmask_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.dmask_eq
          fuel_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.fuel_eq
          fuel_lt := hInv.fuel_lt
          depth_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.depth_eq
          depth_le := hInv.depth_le
          sp_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.sp_eq
          mem_rel := hm1 ▸ hInv.mem_rel }
      rw [hInv.regs_eq a, hInv.regs_eq b] at hpc1
      cases hC : evalCmpOp op (rs.get a) (rs.get b) with
      | true =>
        simp only [hC, ↓reduceIte] at hpc1 ⊢
        obtain ⟨stT, sT', hsT', hcdT, hpcT, hfT, hInvT, hprT, hcoT⟩ :=
          ihT (idx + 2) rs m fuel s1 (hcd1.trans hcd) hpc1 (by omega) hBodyT hsc.1 (CostVec.le_trans (costMax_le_left _ _) hunit) hfle hInv1
        have hJal2At' : sT'.code (codeAddr (idx + 2 + stmtCodeLen sT)) =
            some (encode (.JAL .x0 (jalImm (((idx + 3 + stmtCodeLen sT + stmtCodeLen sE : Nat) : Int) - ((idx + 2 + stmtCodeLen sT : Nat) : Int))))) := by
          rw [hcdT, show ((idx + 3 + stmtCodeLen sT + stmtCodeLen sE : Nat) : Int) - ((idx + 2 + stmtCodeLen sT : Nat) : Int) = ((stmtCodeLen sE + 1 : Nat) : Int) by omega]
          exact hJal2At
        obtain ⟨sF, hsF, hpcF, hcoF, hcdF, hmF, hrmF, hrgF⟩ :=
          step_jal_x0 sT' (idx + 2 + stmtCodeLen sT) (idx + 3 + stmtCodeLen sT + stmtCodeLen sE) (by omega) (by omega) hpcT hJal2At'
        simp only [evalBody, evalStep, hC, ↓reduceIte] at hfT hInvT ⊢
        refine ⟨1 + stT + 1, sF, stepN_add_comp (stepN_add_comp hs1 hsT') hsF, hcdF.trans hcdT,
          by simpa [show idx + 3 + stmtCodeLen sT + stmtCodeLen sE = idx + (3 + stmtCodeLen sT + stmtCodeLen sE) by omega] using hpcF,
          hfT,
          { ram_eq := hrmF.trans hInvT.ram_eq
            regs_eq := fun r => by unfold MachineState.getReg; rw [hrgF]; exact hInvT.regs_eq r
            rbase_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.rbase_eq
            bmask_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.bmask_eq
            dmask_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.dmask_eq
            fuel_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.fuel_eq
            fuel_lt := hInvT.fuel_lt
            depth_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.depth_eq
            depth_le := hInvT.depth_le
            sp_eq := by unfold MachineState.getReg; rw [hrgF]; exact hInvT.sp_eq
            mem_rel := hmF ▸ hInvT.mem_rel },
          fun a ha => by rw [hmF, hprT a ha, hm1], ?_⟩
        simp only [evalBody, evalStep, hC, ↓reduceIte, flatCost] at hcoT ⊢
        rw [hcoF]; rw [hco1] at hcoT
        have hM := costMax_le_left (flatCost sT) (flatCost sE)
        have h1a := hcoT.1; have h1m := hcoT.2.1; have h1b := hcoT.2.2.1; have h1d := hcoT.2.2.2
        have hMa := hM.1; have hMm := hM.2.1; have hMb := hM.2.2.1; have hMd := hM.2.2.2
        exact ⟨by simp only [CostVec.add_alu] at h1a ⊢; omega,
               by simp only [CostVec.add_mem] at h1m ⊢; omega,
               by simp only [CostVec.add_branch] at h1b ⊢; omega,
               by simp only [CostVec.add_mulDiv] at h1d ⊢; omega⟩
      | false =>
        simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
        have hJal1At' : s1.code (codeAddr (idx + 1)) =
            some (encode (.JAL .x0 (jalImm (((idx + 3 + stmtCodeLen sT : Nat) : Int) - ((idx + 1 : Nat) : Int))))) := by
          rw [hcd1, hcd, show ((idx + 3 + stmtCodeLen sT : Nat) : Int) - ((idx + 1 : Nat) : Int) = ((stmtCodeLen sT + 2 : Nat) : Int) by omega]
          exact hJal1At
        obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hrm2, hrg2⟩ :=
          step_jal_x0 s1 (idx + 1) (idx + 3 + stmtCodeLen sT) (by omega) (by omega) hpc1 hJal1At'
        have hInv2 : Inv fns starts rs m fuel depth s2 :=
          { ram_eq := hrm2.trans hInv1.ram_eq
            regs_eq := fun r => by unfold MachineState.getReg; rw [hrg2]; exact hInv1.regs_eq r
            rbase_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.rbase_eq
            bmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.bmask_eq
            dmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.dmask_eq
            fuel_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.fuel_eq
            fuel_lt := hInv1.fuel_lt
            depth_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.depth_eq
            depth_le := hInv1.depth_le
            sp_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.sp_eq
            mem_rel := hm2 ▸ hInv1.mem_rel }
        obtain ⟨stE, sE', hsE', hcdE, hpcE, hfE, hInvE, hprE, hcoE⟩ :=
          ihE (idx + 3 + stmtCodeLen sT) rs m fuel s2 (hcd2.trans (hcd1.trans hcd)) hpc2 (by omega) hBodyE hsc.2
            (CostVec.le_trans (costMax_le_right _ _) hunit) hfle hInv2
        simp only [evalBody, evalStep, hC, Bool.false_eq_true, ↓reduceIte] at hfE hInvE ⊢
        refine ⟨1 + 1 + stE, sE', stepN_add_comp (stepN_add_comp hs1 hs2) hsE', hcdE,
          by simpa [show idx + 3 + stmtCodeLen sT + stmtCodeLen sE = idx + (3 + stmtCodeLen sT + stmtCodeLen sE) by omega] using hpcE,
          hfE, hInvE, fun a ha => by rw [hprE a ha, hm2, hm1], ?_⟩
        simp only [evalBody, evalStep, hC, Bool.false_eq_true, ↓reduceIte, flatCost] at hcoE ⊢
        rw [hco2, hco1] at hcoE
        have hM := costMax_le_right (flatCost sT) (flatCost sE)
        have h1a := hcoE.1; have h1m := hcoE.2.1; have h1b := hcoE.2.2.1; have h1d := hcoE.2.2.2
        have hMa := hM.1; have hMm := hM.2.1; have hMb := hM.2.2.1; have hMd := hM.2.2.2
        exact ⟨by simp only [CostVec.add_alu] at h1a ⊢; omega,
               by simp only [CostVec.add_mem] at h1m ⊢; omega,
               by simp only [CostVec.add_branch] at h1b ⊢; omega,
               by simp only [CostVec.add_mulDiv] at h1d ⊢; omega⟩
    | while_ op a b body _ =>
      have hcatFull := hcat
      simp only [compileStmt, stmtCodeLen, stmtCallsOk, maxWhileBodyCost, List.append_assoc, List.cons_append, List.nil_append] at hbd hcat hsc hunit ⊢
      have hBneAt : code (codeAddr idx) = some (encode (.BNE .x30 .x0 8#13)) := by simpa using (hcat.at 0 (by simp)).1
      have hJal0At : code (codeAddr (idx + 1)) = some (encode (.JAL .x0 (jalImm ((stmtCodeLen body + 5 : Nat) : Int)))) := by simpa using (hcat.at 1 (by simp)).1
      have hBrAt : code (codeAddr (idx + 2)) = some (encode (compileBranch op (regToRv a) (regToRv b) 8#13)) := by simpa using (hcat.at 2 (by simp)).1
      have hJal1At : code (codeAddr (idx + 3)) = some (encode (.JAL .x0 (jalImm ((stmtCodeLen body + 3 : Nat) : Int)))) := by simpa using (hcat.at 3 (by simp)).1
      have hDecAt : code (codeAddr (idx + 4)) = some (encode (.ADDI .x30 .x30 (BitVec.ofInt 12 (-1)))) := by simpa using (hcat.at 4 (by simp)).1
      have hBodyAt : CodeAt code (idx + 5) (compileStmt starts (idx + 5) body) := by
        simpa [Nat.add_assoc] using hcat.tail.tail.tail.tail.tail.append_left
      have hBack : CodeAt code (idx + 5 + stmtCodeLen body) [.JAL .x0 (jalImm (-((stmtCodeLen body + 5 : Nat) : Int)))] := by
        simpa [stmtCodeLen_compileStmt, Nat.add_assoc] using hcat.tail.tail.tail.tail.tail.append_right
      have hBackAt : code (codeAddr (idx + 5 + stmtCodeLen body)) =
          some (encode (.JAL .x0 (jalImm (-((stmtCodeLen body + 5 : Nat) : Int))))) := by
        simpa using (hBack.at 0 (by simp)).1
      obtain ⟨s1, hs1, hpc1, hco1, hcd1, hm1, hrm1, hrg1⟩ := step_branch8 s .ne .x30 .x0 idx hpc (hcd ▸ hBneAt)
      have hInv1 : Inv fns starts rs m fuel depth s1 :=
        { ram_eq := hrm1.trans hInv.ram_eq
          regs_eq := fun r => by unfold MachineState.getReg; rw [hrg1]; exact hInv.regs_eq r
          rbase_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.rbase_eq
          bmask_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.bmask_eq
          dmask_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.dmask_eq
          fuel_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.fuel_eq
          fuel_lt := hInv.fuel_lt
          depth_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.depth_eq
          depth_le := hInv.depth_le
          sp_eq := by unfold MachineState.getReg; rw [hrg1]; exact hInv.sp_eq
          mem_rel := hm1 ▸ hInv.mem_rel }
      cases fuel with
      | zero =>
        have hZero : evalCmpOp .ne (s.getReg .x30) (s.getReg .x0) = false := by simp [evalCmpOp, hInv.fuel_eq]
        rw [hZero] at hpc1; simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
        have hJal0At' : s1.code (codeAddr (idx + 1)) =
            some (encode (.JAL .x0 (jalImm (((idx + 6 + stmtCodeLen body : Nat) : Int) - ((idx + 1 : Nat) : Int))))) := by
          rw [hcd1, hcd, show ((idx + 6 + stmtCodeLen body : Nat) : Int) - ((idx + 1 : Nat) : Int) = ((stmtCodeLen body + 5 : Nat) : Int) by omega]
          exact hJal0At
        obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hrm2, hrg2⟩ :=
          step_jal_x0 s1 (idx + 1) (idx + 6 + stmtCodeLen body) (by omega) (by omega) hpc1 hJal0At'
        refine ⟨2, s2, stepN_add_comp hs1 hs2, hcd2.trans (hcd1.trans hcd),
          by simpa [show idx + 6 + stmtCodeLen body = idx + (6 + stmtCodeLen body) by omega] using hpc2,
          Nat.le_refl 0,
          { ram_eq := hrm2.trans hInv1.ram_eq
            regs_eq := fun r => by unfold MachineState.getReg; rw [hrg2]; exact hInv1.regs_eq r
            rbase_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.rbase_eq
            bmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.bmask_eq
            dmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.dmask_eq
            fuel_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.fuel_eq
            fuel_lt := hInv1.fuel_lt
            depth_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.depth_eq
            depth_le := hInv1.depth_le
            sp_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.sp_eq
            mem_rel := hm2 ▸ hInv1.mem_rel },
          fun _ _ => by rw [hm2, hm1], ?_⟩
        simp only [evalBody, evalStep, beq_self_eq_true, ↓reduceIte, flatCost, costScale_zero, CostVec.add_zero, hco2, hco1]
        exact ⟨by simp, by simp, by simp; omega, by simp⟩
      | succ f =>
        have hNz : evalCmpOp .ne (s.getReg .x30) (s.getReg .x0) = true := by
          simp only [evalCmpOp, hInv.fuel_eq, MachineState.getReg_x0, bne_iff_ne]
          intro heq; have hnat := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at hnat; have := hInv.fuel_lt; omega
        rw [hNz] at hpc1; simp only [↓reduceIte] at hpc1
        obtain ⟨s2, hs2, hpc2, hco2, hcd2, hm2, hrm2, hrg2⟩ :=
          step_branch8 s1 op (regToRv a) (regToRv b) (idx + 2) hpc1 (by rw [hcd1, hcd]; exact hBrAt)
        have hInv2 : Inv fns starts rs m (f + 1) depth s2 :=
          { ram_eq := hrm2.trans hInv1.ram_eq
            regs_eq := fun r => by unfold MachineState.getReg; rw [hrg2]; exact hInv1.regs_eq r
            rbase_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.rbase_eq
            bmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.bmask_eq
            dmask_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.dmask_eq
            fuel_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.fuel_eq
            fuel_lt := hInv1.fuel_lt
            depth_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.depth_eq
            depth_le := hInv1.depth_le
            sp_eq := by unfold MachineState.getReg; rw [hrg2]; exact hInv1.sp_eq
            mem_rel := hm2 ▸ hInv1.mem_rel }
        rw [hInv1.regs_eq a, hInv1.regs_eq b] at hpc2
        cases hC : evalCmpOp op (rs.get a) (rs.get b) with
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hpc2 ⊢
          have hJal1At' : s2.code (codeAddr (idx + 3)) =
              some (encode (.JAL .x0 (jalImm (((idx + 6 + stmtCodeLen body : Nat) : Int) - ((idx + 3 : Nat) : Int))))) := by
            rw [hcd2, hcd1, hcd, show ((idx + 6 + stmtCodeLen body : Nat) : Int) - ((idx + 3 : Nat) : Int) = ((stmtCodeLen body + 3 : Nat) : Int) by omega]
            exact hJal1At
          obtain ⟨s3, hs3, hpc3, hco3, hcd3, hm3, hrm3, hrg3⟩ :=
            step_jal_x0 s2 (idx + 3) (idx + 6 + stmtCodeLen body) (by omega) (by omega)
              (by simpa [Nat.add_assoc] using hpc2) hJal1At'
          have hFne0 : ((f + 1 == 0) = false) := rfl
          simp only [evalBody, evalStep, hFne0, hC, Bool.false_eq_true, ↓reduceIte]
          refine ⟨3, s3, stepN_add_comp (stepN_add_comp hs1 hs2) hs3, hcd3.trans (hcd2.trans (hcd1.trans hcd)),
            by simpa [show idx + 6 + stmtCodeLen body = idx + (6 + stmtCodeLen body) by omega] using hpc3,
            Nat.le_refl _,
            { ram_eq := hrm3.trans hInv2.ram_eq
              regs_eq := fun r => by unfold MachineState.getReg; rw [hrg3]; exact hInv2.regs_eq r
              rbase_eq := by unfold MachineState.getReg; rw [hrg3]; exact hInv2.rbase_eq
              bmask_eq := by unfold MachineState.getReg; rw [hrg3]; exact hInv2.bmask_eq
              dmask_eq := by unfold MachineState.getReg; rw [hrg3]; exact hInv2.dmask_eq
              fuel_eq := by unfold MachineState.getReg; rw [hrg3]; exact hInv2.fuel_eq
              fuel_lt := hInv2.fuel_lt
              depth_eq := by unfold MachineState.getReg; rw [hrg3]; exact hInv2.depth_eq
              depth_le := hInv2.depth_le
              sp_eq := by unfold MachineState.getReg; rw [hrg3]; exact hInv2.sp_eq
              mem_rel := hm3 ▸ hInv2.mem_rel },
            fun _ _ => by rw [hm3, hm2, hm1], ?_⟩
          simp only [evalBody, evalStep, show ((f + 1 == 0) = false) by rfl, hC, Bool.false_eq_true, ↓reduceIte,
            Nat.sub_self, costScale_zero, CostVec.add_zero, flatCost, hco3, hco2, hco1]
          exact ⟨by simp, by simp, by simp, by simp⟩
        | true =>
          simp only [hC, ↓reduceIte] at hpc2 ⊢
          have hDecVal : s2.getReg .x30 + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 f := by
            rw [hInv2.fuel_eq]; exact bitvec_sub_one_nat f
          have hDecExec : execInstr s2 (.ADDI .x30 .x30 (BitVec.ofInt 12 (-1))) =
              some ((s2.setReg .x30 (BitVec.ofNat 64 f)).setPC (codeAddr (idx + 5))) := by
            unfold execInstr; dsimp only; rw [hpc2, hDecVal, codeAddr_succ]
          have hs3 := step_encoded (s := s2) (i := .ADDI .x30 .x30 (BitVec.ofInt 12 (-1)))
            (by rw [hpc2, hcd2, hcd1, hcd]; simpa [Nat.add_assoc] using hDecAt) trivial hDecExec
          let s3 := ((s2.setReg .x30 (BitVec.ofNat 64 f)).setPC (codeAddr (idx + 5))).addCost { alu := 1 }
          have hs3' : stepN 1 s2 = some s3 := by rw [stepN_one]; exact hs3
          have hInv3 : Inv fns starts rs m f depth s3 :=
            { ram_eq := by simp [s3, hInv2.ram_eq]
              regs_eq := fun r => by simp [s3, regToRv_ne_x30 r, hInv2.regs_eq r]
              rbase_eq := by simp [s3, hInv2.rbase_eq]
              bmask_eq := by simp [s3, hInv2.bmask_eq]
              dmask_eq := by simp [s3, hInv2.dmask_eq]
              fuel_eq := by simp [s3]
              fuel_lt := by have := hInv.fuel_lt; omega
              depth_eq := by simp [s3, hInv2.depth_eq]
              depth_le := hInv2.depth_le
              sp_eq := by simp [s3, hInv2.sp_eq]
              mem_rel := by simp [s3]; exact hInv2.mem_rel }
          obtain ⟨stB, sB, hsB, hcdB, hpcB, hfB, hInvB, hprB, hcoB⟩ :=
            ihCap body (idx + 5) rs m f depth s3 (by simp [s3, hcd2, hcd1, hcd]) rfl (by omega) hBodyAt hsc
              (CostVec.le_trans (costMax_le_right _ _) hunit) (by omega) hInv3
          let rB := evalBody fns cap body rs m f depth
          have hBackAt' : sB.code (codeAddr (idx + 5 + stmtCodeLen body)) =
              some (encode (.JAL .x0 (jalImm ((idx : Int) - ((idx + 5 + stmtCodeLen body : Nat) : Int))))) := by
            rw [hcdB, show (idx : Int) - ((idx + 5 + stmtCodeLen body : Nat) : Int) = -((stmtCodeLen body + 5 : Nat) : Int) by omega]
            exact hBackAt
          obtain ⟨sLoop, hsLoop, hpcLoop, hcoLoop, hcdLoop, hmLoop, hrmLoop, hrgLoop⟩ :=
            step_jal_x0 sB (idx + 5 + stmtCodeLen body) idx (by omega) (by omega) hpcB hBackAt'
          have hInvLoop : Inv fns starts rB.1 rB.2.1 rB.2.2 depth sLoop :=
            { ram_eq := hrmLoop.trans hInvB.ram_eq
              regs_eq := fun r => by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.regs_eq r
              rbase_eq := by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.rbase_eq
              bmask_eq := by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.bmask_eq
              dmask_eq := by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.dmask_eq
              fuel_eq := by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.fuel_eq
              fuel_lt := hInvB.fuel_lt
              depth_eq := by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.depth_eq
              depth_le := hInvB.depth_le
              sp_eq := by unfold MachineState.getReg; rw [hrgLoop]; exact hInvB.sp_eq
              mem_rel := hmLoop ▸ hInvB.mem_rel }
          obtain ⟨stR, sR, hsR, hcdR, hpcR, hfR, hInvR, hprR, hcoR⟩ :=
            ihCap (.while_ op a b body) idx rB.1 rB.2.1 rB.2.2 depth sLoop (hcdLoop.trans hcdB) hpcLoop
              (by simp [stmtCodeLen]; omega) hcatFull (by simp [stmtCallsOk]; exact hsc)
              (by simp [maxWhileBodyCost]; exact hunit) (Nat.le_trans hfB (by omega)) hInvLoop
          have hFne0 : ((f + 1 == 0) = false) := rfl
          simp only [rB, evalBody, evalStep, hFne0, Bool.false_eq_true, ↓reduceIte, hC, Nat.add_sub_cancel] at hfB hfR hInvR ⊢

          refine ⟨1 + 1 + 1 + stB + 1 + stR, sR,
            stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1 hs2) hs3') hsB) hsLoop) hsR,
            hcdR, hpcR, Nat.le.step (Nat.le_trans hfR hfB), hInvR,
            fun a ha => by rw [hprR a ha, hmLoop, hprB a ha]; simp [s3, hm2, hm1], ?_⟩
          have hK := CostVec.le_trans (costMax_le_left _ _) hunit
          simp only [rB, evalBody, evalStep, hFne0, Bool.false_eq_true, hC, ↓reduceIte, Nat.add_sub_cancel, flatCost] at hcoB hcoR ⊢

          rw [hcoLoop] at hcoR; simp only [s3, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, hco2, hco1] at hcoB
          have hDF : f + 1 - (evalBody fns cap (.while_ op a b body) (evalBody fns cap body rs m f depth).1 (evalBody fns cap body rs m f depth).2.1 (evalBody fns cap body rs m f depth).2.2 depth).2.2 =
              1 + (f - (evalBody fns cap body rs m f depth).2.2) +
              ((evalBody fns cap body rs m f depth).2.2 - (evalBody fns cap (.while_ op a b body) (evalBody fns cap body rs m f depth).1 (evalBody fns cap body rs m f depth).2.1 (evalBody fns cap body rs m f depth).2.2 depth).2.2) := by
            omega
          rw [hDF, costScale_add, costScale_add, costScale_one]
          have hBa := hcoB.1; have hBm := hcoB.2.1; have hBb := hcoB.2.2.1; have hBd := hcoB.2.2.2
          have hRa := hcoR.1; have hRm := hcoR.2.1; have hRb := hcoR.2.2.1; have hRd := hcoR.2.2.2
          have hKa := hK.1; have hKm := hK.2.1; have hKb := hK.2.2.1; have hKd := hK.2.2.2
          exact ⟨by simp only [CostVec.add_alu] at hBa hRa hKa ⊢; omega,
                 by simp only [CostVec.add_mem] at hBm hRm hKm ⊢; omega,
                 by simp only [CostVec.add_branch] at hBb hRb hKb ⊢; omega,
                 by simp only [CostVec.add_mulDiv] at hBd hRd hKd ⊢; omega⟩
    | call fnIdx =>
      simp only [compileStmt, stmtCodeLen, stmtCallsOk, decide_eq_true_eq] at hbd hcat hsc ⊢
      cases fuel with
      | zero =>
        have hex1 : execInstr s (.BEQ .x30 .x0 28#13) = some (s.setPC (codeAddr (idx + 7))) := by
          unfold execInstr; simp [hInv.fuel_eq, hpc, codeAddr_add_28, isAlignedPC_codeAddr]
        have hs1 := step_encoded (s := s) (i := .BEQ .x30 .x0 28#13) (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) (by simp [Instr.validEncoding]) hex1
        let s1 := (s.setPC (codeAddr (idx + 7))).addCost { branch := 1 }
        have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; exact hs1
        let s2 := ((s1.setReg .x10 0#64).setPC (codeAddr (idx + 8))).addCost { alu := 1 }
        have hex2 : execInstr s1 (.ADDI .x10 .x0 0#12) = some ((s1.setReg .x10 0#64).setPC (codeAddr (idx + 8))) := by
          unfold execInstr; simp [s1, codeAddr_succ, show idx + 7 + 1 = idx + 8 by omega, show BitVec.signExtend 64 0#12 = 0#64 from rfl]
        have hs2 := step_encoded (s := s1) (i := .ADDI .x10 .x0 0#12)
          (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 7 (by simp)).1) trivial hex2
        refine ⟨2, s2, stepN_add_comp hs1' (by rw [stepN_one]; exact hs2), by simp [s2, s1, hcd],
          rfl, Nat.le_refl 0,
          inv_setReg hInv .r0 0#64 s2 (by simp [s2, s1]) (by simp [s2, s1])
            (by simp [s2, regToRv]) (by intro r hr _; simp only [regToRv] at hr; simp [s2, s1, hr]),
          fun _ _ => by simp [s2, s1],
          by simp only [evalBody, evalStep, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg,
                        flatCost, costScale_zero, CostVec.add_zero]
             exact ⟨by simp [CostVec.add_alu], by simp [CostVec.add_mem], by simp [CostVec.add_branch]; omega, by simp [CostVec.add_mulDiv]⟩⟩
      | succ f =>
        have hFne : (s.getReg .x30 == s.getReg .x0) = false := by
          simp only [hInv.fuel_eq, MachineState.getReg_x0, beq_eq_false_iff_ne]
          intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat; have := hInv.fuel_lt; omega
        have hex1 : execInstr s (.BEQ .x30 .x0 28#13) = some (s.setPC (codeAddr (idx + 1))) := by
          unfold execInstr; simp only [hFne, Bool.false_eq_true, ↓reduceIte, hpc, codeAddr_succ]
        have hs1 := step_encoded (s := s) (i := .BEQ .x30 .x0 28#13) (by rw [hpc, hcd]; simpa [Nat.add_assoc] using (hcat.at 0 (by simp)).1) (by simp [Instr.validEncoding]) hex1
        let s1 := (s.setPC (codeAddr (idx + 1))).addCost { branch := 1 }
        have hs1' : stepN 1 s = some s1 := by rw [stepN_one]; exact hs1
        cases depth with
        | zero =>
          have hex2 : execInstr s1 (.BEQ .x27 .x0 24#13) = some (s1.setPC (codeAddr (idx + 7))) := by
            unfold execInstr; simp [s1, hInv.depth_eq, codeAddr_add_24, isAlignedPC_codeAddr, Nat.add_assoc]
          have hs2 := step_encoded (s := s1) (i := .BEQ .x27 .x0 24#13) (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) (by simp [Instr.validEncoding]) hex2
          let s2 := (s1.setPC (codeAddr (idx + 7))).addCost { branch := 1 }
          have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; exact hs2
          let s3 := ((s2.setReg .x10 0#64).setPC (codeAddr (idx + 8))).addCost { alu := 1 }
          have hex3 : execInstr s2 (.ADDI .x10 .x0 0#12) = some ((s2.setReg .x10 0#64).setPC (codeAddr (idx + 8))) := by
            unfold execInstr; simp [s2, codeAddr_succ, show idx + 7 + 1 = idx + 8 by omega, show BitVec.signExtend 64 0#12 = 0#64 from rfl]
          have hs3 := step_encoded (s := s2) (i := .ADDI .x10 .x0 0#12) (by simp [s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 7 (by simp)).1) trivial hex3
          refine ⟨3, s3, stepN_add_comp (stepN_add_comp hs1' hs2') (by rw [stepN_one]; exact hs3),
            by simp [s3, s2, s1, hcd], rfl, Nat.le_refl _,
            inv_setReg hInv .r0 0#64 s3 (by simp [s3, s2, s1]) (by simp [s3, s2, s1])
              (by simp [s3, regToRv]) (by intro r hr _; simp only [regToRv] at hr; simp [s3, s2, s1, hr]),
            fun _ _ => by simp [s3, s2, s1],
            by simp only [evalBody, evalStep, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg,
                          flatCost, Nat.sub_self, costScale_zero, CostVec.add_zero]
               exact ⟨by simp [CostVec.add_alu], by simp [CostVec.add_mem], by simp [CostVec.add_branch]; omega, by simp [CostVec.add_mulDiv]⟩⟩
        | succ d =>
          have hDne : (s1.getReg .x27 == s1.getReg .x0) = false := by
            simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC, hInv.depth_eq, MachineState.getReg_x0, beq_eq_false_iff_ne]
            intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat
            have := hInv.depth_le; unfold RT_MAX_DEPTH at this; omega
          have hex2 : execInstr s1 (.BEQ .x27 .x0 24#13) = some (s1.setPC (codeAddr (idx + 2))) := by
            unfold execInstr; simp only [hDne, Bool.false_eq_true, ↓reduceIte]; simp [s1, codeAddr_succ, Nat.add_assoc]
          have hs2 := step_encoded (s := s1) (i := .BEQ .x27 .x0 24#13) (by simp [s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 1 (by simp)).1) (by simp [Instr.validEncoding]) hex2
          let s2 := (s1.setPC (codeAddr (idx + 2))).addCost { branch := 1 }
          have hs2' : stepN 1 s1 = some s2 := by rw [stepN_one]; exact hs2
          have hDecF : s2.getReg .x30 + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 f := by
            simp only [s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC, hInv.fuel_eq]
            exact bitvec_sub_one_nat f
          have hDecFExec : execInstr s2 (.ADDI .x30 .x30 (BitVec.ofInt 12 (-1))) =
              some ((s2.setReg .x30 (BitVec.ofNat 64 f)).setPC (codeAddr (idx + 3))) := by
            unfold execInstr; dsimp only; rw [show s2.pc = codeAddr (idx + 2) from rfl, hDecF, codeAddr_succ]
          have hs3 := step_encoded (s := s2) (i := .ADDI .x30 .x30 (BitVec.ofInt 12 (-1))) (by simp [s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 2 (by simp)).1) trivial hDecFExec
          let s3 := ((s2.setReg .x30 (BitVec.ofNat 64 f)).setPC (codeAddr (idx + 3))).addCost { alu := 1 }
          have hs3' : stepN 1 s2 = some s3 := by rw [stepN_one]; exact hs3
          have hDecD : s3.getReg .x27 + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 d := by
            simp only [s3, MachineState.getReg_addCost, MachineState.getReg_setPC]
            rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp only [s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC, hInv.depth_eq]
            exact bitvec_sub_one_nat d
          have hDecDExec : execInstr s3 (.ADDI .x27 .x27 (BitVec.ofInt 12 (-1))) =
              some ((s3.setReg .x27 (BitVec.ofNat 64 d)).setPC (codeAddr (idx + 4))) := by
            unfold execInstr; dsimp only; rw [show s3.pc = codeAddr (idx + 3) from rfl, hDecD, codeAddr_succ]
          have hs4 := step_encoded (s := s3) (i := .ADDI .x27 .x27 (BitVec.ofInt 12 (-1))) (by simp [s3, s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 3 (by simp)).1) trivial hDecDExec
          let s4 := ((s3.setReg .x27 (BitVec.ofNat 64 d)).setPC (codeAddr (idx + 4))).addCost { alu := 1 }
          have hs4' : stepN 1 s3 = some s4 := by rw [stepN_one]; exact hs4
          have hFn := hFns.2 fnIdx hsc
          have hTgtEq : starts.getD fnIdx 0 = starts[fnIdx]! := by
            have hlt : fnIdx < starts.length := hFns.1 ▸ hsc
            simp [List.getD, hlt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]
          have hJalEx : execInstr s4 (.JAL .x1 (jalImm (((starts.getD fnIdx 0 : Nat) : Int) - ((idx + 4 : Nat) : Int)))) =
              some ((s4.setReg .x1 (codeAddr (idx + 5))).setPC (codeAddr starts[fnIdx]!)) := by
            unfold execInstr; dsimp only
            rw [hTgtEq]
            simp only [s4, MachineState.pc_addCost, MachineState.pc_setPC,
                       codeAddr_add_jalImm (idx + 4) starts[fnIdx]! (by omega) (by omega),
                       isAlignedPC_codeAddr, codeAddr_succ, Nat.add_assoc, ↓reduceIte]
          have hs5 := step_encoded (s := s4) (i := .JAL .x1 (jalImm (((starts.getD fnIdx 0 : Nat) : Int) - ((idx + 4 : Nat) : Int))))
            (by simp [s4, s3, s2, s1, hcd]; simpa [Nat.add_assoc] using (hcat.at 4 (by simp)).1) (jalImm_valid _) hJalEx
          let s5 := ((s4.setReg .x1 (codeAddr (idx + 5))).setPC (codeAddr starts[fnIdx]!)).addCost { branch := 1 }
          have hs5' : stepN 1 s4 = some s5 := by rw [stepN_one]; exact hs5
          have hFnCode := hFn.2
          have hProAt : CodeAt s5.code starts[fnIdx]! fnPrologue := by
            simp only [s5, s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, hcd]
            exact hFnCode.append_left.append_left
          have hBodyAt : CodeAt code (starts[fnIdx]! + 10) (compileStmt starts (starts[fnIdx]! + 10) fns[fnIdx]) := by
            simpa [fnPrologue] using hFnCode.append_left.append_right
          have hEpiAt : CodeAt code (starts[fnIdx]! + 10 + stmtCodeLen fns[fnIdx]) fnEpilogue := by
            have h' := hFnCode.append_right
            have hlen : (fnPrologue ++ compileStmt starts (starts[fnIdx]! + 10) fns[fnIdx]).length = 10 + stmtCodeLen fns[fnIdx] := by
              simp [fnPrologue, stmtCodeLen_compileStmt]; omega
            rw [hlen, ← Nat.add_assoc] at h'; exact h'
          obtain ⟨s6, hs6, hpc6, hco6, hcd6, hrm6, hsp6, hoth6, hmr6, hpr6,
                  hSv1, hSv18, hSv19, hSv20, hSv21, hSv22, hSv23, hSv24, hSv25⟩ :=
            stepN_fnPrologue s5 starts[fnIdx]! (d + 1) (Nat.zero_lt_succ d) (Nat.le_trans hInv.depth_le (Nat.le_succ _))
              (by simp [s5, s4, s3, s2, s1, hInv.ram_eq]) (by simp [s5, s4, s3, s2, s1, hInv.sp_eq]) rfl hProAt
          have hInv6 : Inv fns starts rs m f d s6 :=
            { ram_eq := by rw [hrm6]; simp [s5, s4, s3, s2, s1, hInv.ram_eq]
              regs_eq := fun r => by rw [hoth6 (regToRv r) (regToRv_ne_x2 r)]; simp [s5, s4, s3, s2, s1, regToRv_ne_x1 r, regToRv_ne_x27 r, regToRv_ne_x30 r, hInv.regs_eq r]
              rbase_eq := by rw [hoth6 .x3 (by decide)]; simp [s5, s4, s3, s2, s1, hInv.rbase_eq]
              bmask_eq := by rw [hoth6 .x4 (by decide)]; simp [s5, s4, s3, s2, s1, hInv.bmask_eq]
              dmask_eq := by rw [hoth6 .x26 (by decide)]; simp [s5, s4, s3, s2, s1, hInv.dmask_eq]
              fuel_eq := by rw [hoth6 .x30 (by decide)]; simp [s5, s4, s3]
              fuel_lt := by have := hInv.fuel_lt; omega
              depth_eq := by rw [hoth6 .x27 (by decide)]; simp [s5, s4]
              depth_le := by have := hInv.depth_le; omega
              sp_eq := by simpa using hsp6
              mem_rel := hmr6 m (by simp [s5, s4, s3, s2, s1]; exact hInv.mem_rel) }
          have hFnIn : fns[fnIdx] ∈ fns := List.getElem_mem hsc
          have hFnUnit : (fnBodyMaxCost fns[fnIdx]).le (progUnitCost fns) := fnBodyMaxCost_le_progUnitCost fns _ hFnIn
          obtain ⟨stB, s7, hs7, hcd7, hpc7, hf7, hInv7, hpr7, hco7⟩ :=
            ihCap fns[fnIdx] (starts[fnIdx]! + 10) rs m f d s6
              (by rw [hcd6]; simp [s5, s4, s3, s2, s1, hcd]) hpc6 (by omega) hBodyAt
              (hCallsFns _ hFnIn) (CostVec.le_trans (costMax_le_right _ _) hFnUnit) (by omega) hInv6
          let rC := evalBody fns cap fns[fnIdx] rs m f d
          have hSlotPres : ∀ k : Nat, k < 9 →
              readDword s7.mem (spForDepth d + BitVec.ofNat 64 (8 * k)) =
              readDword s6.mem (spForDepth d + BitVec.ofNat 64 (8 * k)) := by
            intro k hk
            have hb : ∀ o : Nat, o < 8 →
                s7.mem (spForDepth d + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 o) =
                s6.mem (spForDepth d + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 o) := by
              intro o ho; apply hpr7
              have hv := stackSlot_valid d k (by have := hInv.depth_le; omega) hk
              rw [signExtend_ofNat12_lt (8 * k) (by omega)] at hv
              rw [BitVec.toNat_add, hv.2.1]; simp only [BitVec.toNat_ofNat]; omega
            have hb0 : s7.mem (spForDepth d + BitVec.ofNat 64 (8 * k)) = s6.mem (spForDepth d + BitVec.ofNat 64 (8 * k)) := by
              simpa using hb 0 (by omega)
            unfold readDword
            rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
                hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
          have hSv1' : readDword s7.mem (spForDepth d + 0#64) = codeAddr (idx + 5) := by
            simp only [Nat.add_sub_cancel] at hSv1
            rw [show (0#64 : Word) = BitVec.ofNat 64 (8 * 0) from rfl, hSlotPres 0 (by omega)]
            rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, hSv1]; simp [s5]
          obtain ⟨s8, hs8, hpc8, hco8, hcd8, hm8, hrm8, hsp8,
                  hR18, hR19, hR20, hR21, hR22, hR23, hR24, hR25, hoth8⟩ :=
            stepN_fnEpilogue s7 (starts[fnIdx]! + 10 + stmtCodeLen fns[fnIdx]) (d + 1) (codeAddr (idx + 5))
              (Nat.zero_lt_succ d) (Nat.le_trans hInv.depth_le (Nat.le_succ _)) (isAlignedPC_codeAddr _) hInv7.ram_eq (by simpa using hInv7.sp_eq)
              hpc7 (by rw [hcd7]; exact hEpiAt) (by simpa using hSv1')
          have hIncD : s8.getReg .x27 + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (d + 1) := by
            rw [hoth8 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hInv7.depth_eq, show BitVec.signExtend 64 1#12 = 1#64 from rfl]
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            have := hInv.depth_le; unfold RT_MAX_DEPTH at this; omega
          have hIncDExec : execInstr s8 (.ADDI .x27 .x27 1#12) =
              some ((s8.setReg .x27 (BitVec.ofNat 64 (d + 1))).setPC (codeAddr (idx + 6))) := by
            unfold execInstr; dsimp only; rw [hpc8, hIncD, codeAddr_succ]
          have hs9 := step_encoded (s := s8) (i := .ADDI .x27 .x27 1#12)
            (by rw [hpc8, hcd8, hcd7]; simpa [Nat.add_assoc] using (hcat.at 5 (by simp)).1) trivial hIncDExec
          let s9 := ((s8.setReg .x27 (BitVec.ofNat 64 (d + 1))).setPC (codeAddr (idx + 6))).addCost { alu := 1 }
          have hs9' : stepN 1 s8 = some s9 := by rw [stepN_one]; exact hs9
          have hJalSkipEx : execInstr s9 (.JAL .x0 8#21) = some (s9.setPC (codeAddr (idx + 8))) := by
            unfold execInstr; simp only [s9, MachineState.pc_addCost, MachineState.pc_setPC, codeAddr_add_jal8, isAlignedPC_codeAddr, ↓reduceIte, MachineState.setReg_x0, Nat.add_assoc]
          have hs10 := step_encoded (s := s9) (i := .JAL .x0 8#21)
            (by simp [s9, hcd8, hcd7]; simpa [Nat.add_assoc] using (hcat.at 6 (by simp)).1) (by simp [Instr.validEncoding]) hJalSkipEx
          let s10 := (s9.setPC (codeAddr (idx + 8))).addCost { branch := 1 }
          have hs10' : stepN 1 s9 = some s10 := by rw [stepN_one]; exact hs10
          have hCalleeR : ∀ r : MReg, s10.getReg (regToRv r) = (rs.restoreCallee rC.1).get r := by
            intro r
            have hLow : ∀ (rr : Reg), rr ≠ .x1 → rr ≠ .x2 → rr ≠ .x18 → rr ≠ .x19 → rr ≠ .x20 → rr ≠ .x21 →
                rr ≠ .x22 → rr ≠ .x23 → rr ≠ .x24 → rr ≠ .x25 → rr ≠ .x27 →
                s10.getReg rr = s7.getReg rr := fun rr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
              simp only [s10, s9, MachineState.getReg_addCost, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ a11]
              exact hoth8 rr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
            have hHigh : ∀ (k : Nat) (hk : k < 9) (rr : Reg),
                s8.getReg rr = readDword s7.mem (spForDepth d + BitVec.ofNat 64 (8 * k)) →
                readDword s6.mem (spForDepth d + BitVec.ofNat 64 (8 * k)) = s5.getReg rr →
                rr ≠ .x27 → rr ≠ .x1 → rr ≠ .x30 → s10.getReg rr = s.getReg rr := by
              intro k hk rr hr8 hsv h27 h1 h30
              simp only [s10, s9, MachineState.getReg_addCost, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h27]
              rw [hr8, hSlotPres k hk, hsv]; simp [s5, s4, s3, s2, s1, h1, h27, h30]
            cases r with
            | r0 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r0
            | r1 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r1
            | r2 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r2
            | r3 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r3
            | r4 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r4
            | r5 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r5
            | r6 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r6
            | r7 => dsimp only [regToRv, MRegs.restoreCallee, MRegs.get]; rw [hLow .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.regs_eq .r7
            | r8  => exact (hHigh 1 (by omega) .x18 (by simpa using hR18) (by simpa using hSv18) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r8)
            | r9  => exact (hHigh 2 (by omega) .x19 (by simpa using hR19) (by simpa using hSv19) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r9)
            | r10 => exact (hHigh 3 (by omega) .x20 (by simpa using hR20) (by simpa using hSv20) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r10)
            | r11 => exact (hHigh 4 (by omega) .x21 (by simpa using hR21) (by simpa using hSv21) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r11)
            | r12 => exact (hHigh 5 (by omega) .x22 (by simpa using hR22) (by simpa using hSv22) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r12)
            | r13 => exact (hHigh 6 (by omega) .x23 (by simpa using hR23) (by simpa using hSv23) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r13)
            | r14 => exact (hHigh 7 (by omega) .x24 (by simpa using hR24) (by simpa using hSv24) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r14)
            | r15 => exact (hHigh 8 (by omega) .x25 (by simpa using hR25) (by simpa using hSv25) (by decide) (by decide) (by decide)).trans (hInv.regs_eq .r15)
          have hGetEq : fns[fnIdx]? = some fns[fnIdx] := List.getElem?_eq_getElem hsc
          have hFDne0 : ((f + 1 == 0 || d + 1 == 0) = false) := rfl
          have hFcall : (evalBody fns cap fns[fnIdx] rs m f d).2.2 ≤ f := hf7
          refine ⟨1 + 1 + 1 + 1 + 1 + 10 + stB + 11 + 1 + 1, s10,
            stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp
              (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1' hs2') hs3') hs4') hs5') hs6) hs7) hs8) hs9') hs10',
            by simp [s10, s9, hcd8, hcd7], rfl,
            by simp only [evalBody, evalStep, hFDne0, Bool.false_eq_true, ↓reduceIte, hGetEq, Nat.add_sub_cancel]; exact Nat.le.step hFcall,
            by simp only [evalBody, evalStep, hFDne0, Bool.false_eq_true, ↓reduceIte, hGetEq, Nat.add_sub_cancel]
               exact {
                 ram_eq := by simp [s10, s9, hrm8, hInv7.ram_eq]
                 regs_eq := hCalleeR
                 rbase_eq := by simp only [s10, s9, MachineState.getReg_addCost, MachineState.getReg_setPC]
                                rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hoth8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.rbase_eq
                 bmask_eq := by simp only [s10, s9, MachineState.getReg_addCost, MachineState.getReg_setPC]
                                rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hoth8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.bmask_eq
                 dmask_eq := by simp only [s10, s9, MachineState.getReg_addCost, MachineState.getReg_setPC]
                                rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hoth8 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.dmask_eq
                 fuel_eq := by simp only [s10, s9, MachineState.getReg_addCost, MachineState.getReg_setPC]
                               rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hoth8 .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hInv7.fuel_eq
                 fuel_lt := hInv7.fuel_lt
                 depth_eq := by simp [s10, s9]
                 depth_le := hInv.depth_le
                 sp_eq := by simp [s10, s9, hsp8]
                 mem_rel := by simp [s10, s9, hm8]; exact hInv7.mem_rel },
            fun addr haddr => by
              simp only [s10, s9, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setReg, hm8]
              have hleD : (spForDepth d).toNat ≤ addr.toNat := by
                have h1 := spForDepth_toNat d (by have := hInv.depth_le; omega)
                have h2 := spForDepth_toNat (d + 1) (Nat.le_trans hInv.depth_le (Nat.le_succ _))
                have hdep : d + 1 ≤ 128 := hInv.depth_le; omega
              rw [hpr7 addr hleD, hpr6 addr haddr]; simp [s5, s4, s3, s2, s1], ?_⟩
          simp only [evalBody, evalStep, hFDne0, Bool.false_eq_true, ↓reduceIte, hGetEq, Nat.add_sub_cancel, flatCost]
          have hK := CostVec.le_trans (costMax_le_left _ _) hFnUnit
          have hDF : f + 1 - (evalBody fns cap fns[fnIdx] rs m f d).2.2 = 1 + (f - (evalBody fns cap fns[fnIdx] rs m f d).2.2) := by omega
          rw [hDF, costScale_add, costScale_one]
          simp only [s10, s9, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, hco8]
          rw [hco6] at hco7; simp only [s5, s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg] at hco7
          have h7a := hco7.1; have h7m := hco7.2.1; have h7b := hco7.2.2.1; have h7d := hco7.2.2.2
          have hKa := hK.1; have hKm := hK.2.1; have hKb := hK.2.2.1; have hKd := hK.2.2.2
          exact ⟨by simp only [CostVec.add_alu] at h7a hKa ⊢; omega,
                 by simp only [CostVec.add_mem] at h7m hKm ⊢; omega,
                 by simp only [CostVec.add_branch] at h7b hKb ⊢; omega,
                 by simp only [CostVec.add_mulDiv] at h7d hKd ⊢; omega⟩

/-! ## Top-Level Verified Compiler Soundness (`compileProg_sound`) -/

def initRoundtripRegs (n : Nat) : Reg → Word
  | .x1  => HALT_ADDR
  | .x2  => RT_INIT_SP
  | .x10 => IN_BASE
  | .x11 => BitVec.ofNat 64 n
  | _    => 0#64

def initRoundtripState (words : List InstWord) (wire : List UInt8)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) : MachineState :=
  { regs         := initRoundtripRegs wire.length
    mem          := initMemBytes IN_BASE wire
    code         := loadWords RT_CODE_BASE words
    pc           := RT_CODE_BASE
    cost         := {}
    ramEnd       := RT_RAM_END
    entropyTape  := entropyTape
    seedOpstTape := seedOpstTape }

def RoundtripBinarySoundFor (fns : List Stmt) (mainIdx : Nat)
    (words : List InstWord) (bound : CostBound) : Prop :=
  words.length ≤ RT_MAX_CODE ∧
  bound.valid ∧
  ∀ (wire : List UInt8), wire.length ≤ RT_IN_CAP →
    ∀ (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst),
      ∃ (steps : Nat) (s' : MachineState),
        stepN steps (initRoundtripState words wire entropyTape seedOpstTape) = some s' ∧
        s'.pc = HALT_ADDR ∧
        steps ≤ bound.totalSteps wire.length ∧
        s'.cost.le (bound.eval wire.length) ∧
        s'.getReg .x10 = (if evalProgBool fns mainIdx wire then 1#64 else 0#64)

private theorem emitImm64_valid (dst : Reg) (v : Word) :
    ∀ i ∈ emitImm64 dst v, i.validEncoding := by
  unfold emitImm64
  split
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; exact trivial
  · split
    · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> exact trivial
    · split
      · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact trivial
      · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial

private theorem emitStoreWordFast_valid (off : BitVec 12) (w : Word) :
    ∀ i ∈ emitStoreWordFast off w, i.validEncoding := by
  unfold emitStoreWordFast; dsimp only
  split
  · intro i h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact trivial
  · split
    · intro i h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact trivial
    · split
      · intro i h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> exact trivial
      · intro i h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial

private theorem compileInitWordsGo_valid (k : Nat) (ws : List Word) :
    ∀ i ∈ compileInitWordsGo k ws, i.validEncoding := by
  induction ws generalizing k with
  | nil => intro i h; cases h
  | cons w tl ih =>
    unfold compileInitWordsGo; split
    · intro i h; simp only [List.mem_append] at h
      rcases h with h | h; exact emitStoreWordFast_valid _ w i h; exact ih (k + 1) i h
    · intro i h; simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact trivial
      · simp only [List.mem_append] at h
        rcases h with h | h
        · exact emitStoreWordFast_valid _ w i h
        · exact ih 1 i h

private theorem compileInitWords_valid (base : Nat) (ws : List Word) :
    ∀ i ∈ compileInitWords base ws, i.validEncoding := by
  cases ws with
  | nil => intro i h; cases h
  | cons w tl =>
    intro i h; simp only [compileInitWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | h
    · exact trivial
    · exact trivial
    · exact compileInitWordsGo_valid 0 (w :: tl) i h

private theorem compileStmt_valid (starts : List Nat) (idx : Nat) (st : Stmt) :
    ∀ i ∈ compileStmt starts idx st, i.validEncoding := by
  induction st generalizing idx with
  | skip => intro i h; cases h
  | movImm d v => exact emitImm64_valid (regToRv d) v
  | mov d s => intro i h; simp only [compileStmt, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact trivial
  | binop op d a b => intro i h; simp only [compileStmt, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; cases op <;> exact trivial
  | addImm d s imm => intro i h; simp only [compileStmt, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact trivial
  | load8 d a | store8 d a | load64 d a | store64 d a =>
    intro i h; simp only [compileStmt, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact trivial
  | initWords base ws => exact compileInitWords_valid base ws
  | seq s1 s2 ih1 ih2 =>
    intro i h; simp only [compileStmt, List.mem_append] at h
    rcases h with h | h; exact ih1 idx i h; exact ih2 (idx + stmtCodeLen s1) i h
  | ite op a b sT sE ihT ihE =>
    intro i h; simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((rfl | rfl) | hT) | rfl) | hE
    · cases op <;> simp [compileBranch, Instr.validEncoding]
    · exact jalImm_valid _
    · exact ihT (idx + 2) i hT
    · exact jalImm_valid _
    · exact ihE (idx + 3 + stmtCodeLen sT) i hE
  | while_ op a b body ihB =>
    intro i h; simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl | rfl | rfl | rfl) | hB) | rfl
    · simp [Instr.validEncoding]
    · exact jalImm_valid _
    · cases op <;> simp [compileBranch, Instr.validEncoding]
    · exact jalImm_valid _
    · exact trivial
    · exact ihB (idx + 5) i hB
    · exact jalImm_valid _
  | call fnIdx =>
    intro i h; simp only [compileStmt, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Instr.validEncoding]
    · simp [Instr.validEncoding]
    · exact trivial
    · exact trivial
    · exact jalImm_valid _
    · exact trivial
    · simp [Instr.validEncoding]
    · exact trivial

private theorem fnPrologue_valid : ∀ i ∈ fnPrologue, i.validEncoding := by
  intro i h; simp only [fnPrologue, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial

private theorem fnEpilogue_valid : ∀ i ∈ fnEpilogue, i.validEncoding := by
  intro i h; simp only [fnEpilogue, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial

private theorem compilePrologue_valid (m : Nat) : ∀ i ∈ compilePrologue m, i.validEncoding := by
  intro i h; simp only [compilePrologue, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact jalImm_valid _

private theorem compileFnsGo_valid (starts : List Nat) (fns : List Stmt) (cur : Nat) :
    ∀ i ∈ compileFnsGo starts fns cur, i.validEncoding := by
  induction fns generalizing cur with
  | nil => intro i h; cases h
  | cons b tl ih =>
    intro i h; simp only [compileFnsGo, List.mem_append] at h
    rcases h with ((h1 | h2) | h3) | h4
    · exact fnPrologue_valid i h1
    · exact compileStmt_valid starts (cur + 10) b i h2
    · exact fnEpilogue_valid i h3
    · exact ih (cur + 21 + stmtCodeLen b) i h4

private theorem compileProg_valid (fns : List Stmt) (mainIdx : Nat) :
    ∀ i ∈ compileProg fns mainIdx, i.validEncoding := by
  intro i h; simp only [compileProg, List.mem_append] at h
  rcases h with h1 | h2
  · exact compilePrologue_valid _ i h1
  · exact compileFnsGo_valid _ _ _ i h2

private theorem codeAt_loadWords_map_encode (prog : List Instr)
    (hlen : prog.length ≤ RT_MAX_CODE) (hval : ∀ i ∈ prog, i.validEncoding) :
    CodeAt (loadWords RT_CODE_BASE (prog.map encode)) 0 prog := by
  intro j hj
  simp only [Nat.zero_add, codeAddr]
  refine ⟨loadWords_map_encode RT_CODE_BASE prog j hj (by unfold RT_MAX_CODE at hlen; omega),
          hval prog[j] (List.getElem_mem hj)⟩

private theorem computeFnStartsGo_length (fns : List Stmt) (cur : Nat) :
    (computeFnStartsGo fns cur).length = fns.length := by
  induction fns generalizing cur with
  | nil => rfl
  | cons b tl ih => simp [computeFnStartsGo, ih]

private theorem compileFnsGo_length (starts : List Nat) (fns : List Stmt) (cur : Nat) :
    (compileFnsGo starts fns cur).length =
    fns.foldl (fun acc b => acc + (21 + stmtCodeLen b)) 0 := by
  have hfold : ∀ (xs : List Stmt) (a : Nat),
      xs.foldl (fun acc b => acc + (21 + stmtCodeLen b)) a =
      a + xs.foldl (fun acc b => acc + (21 + stmtCodeLen b)) 0 := by
    intro xs; induction xs with
    | nil => intro a; simp
    | cons x tl ih => intro a; simp only [List.foldl_cons]; rw [ih, ih (0 + _)]; omega
  induction fns generalizing cur with
  | nil => rfl
  | cons b tl ih =>
    simp only [compileFnsGo, List.length_append, fnPrologue, fnEpilogue, List.length_cons, List.length_nil,
               stmtCodeLen_compileStmt, List.foldl_cons, ih]
    rw [hfold tl (0 + (21 + stmtCodeLen b))]; omega

private theorem compileFnsGo_loaded (starts : List Nat) (code : Word → Option InstWord)
    (fns : List Stmt) (cur : Nat)
    (hcat : CodeAt code cur (compileFnsGo starts fns cur))
    (hbd : cur + (compileFnsGo starts fns cur).length ≤ RT_MAX_CODE) :
    ∀ k (hk : k < fns.length),
      (computeFnStartsGo fns cur)[k]! + 21 + stmtCodeLen fns[k] ≤ RT_MAX_CODE ∧
      CodeAt code (computeFnStartsGo fns cur)[k]!
        (fnPrologue ++ compileStmt starts ((computeFnStartsGo fns cur)[k]! + 10) fns[k] ++ fnEpilogue) := by
  induction fns generalizing cur with
  | nil => intro k hk; simp at hk
  | cons b tl ih =>
    intro k hk
    have hbd' : cur + (21 + stmtCodeLen b + (compileFnsGo starts tl (cur + 21 + stmtCodeLen b)).length) ≤ RT_MAX_CODE := by
      simp only [compileFnsGo, List.length_append, fnPrologue, fnEpilogue, List.length_cons, List.length_nil, stmtCodeLen_compileStmt] at hbd
      omega
    cases k with
    | zero =>
      simp only [computeFnStartsGo, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
      have h1 : CodeAt code cur (fnPrologue ++ (compileStmt starts (cur + 10) b ++ fnEpilogue)) := by
        have hc0 : CodeAt code cur ((fnPrologue ++ (compileStmt starts (cur + 10) b ++ fnEpilogue)) ++
            compileFnsGo starts tl (cur + 21 + stmtCodeLen b)) := by
          simpa [compileFnsGo, List.append_assoc] using hcat
        exact hc0.append_left
      refine ⟨by omega, by simpa [List.append_assoc] using h1⟩
    | succ k' =>
      have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
      have htail : CodeAt code (cur + 21 + stmtCodeLen b) (compileFnsGo starts tl (cur + 21 + stmtCodeLen b)) := by
        have hc0 : CodeAt code cur ((fnPrologue ++ (compileStmt starts (cur + 10) b ++ fnEpilogue)) ++
            compileFnsGo starts tl (cur + 21 + stmtCodeLen b)) := by
          simpa [compileFnsGo, List.append_assoc] using hcat
        have hr := hc0.append_right
        have hlen1 : (fnPrologue ++ (compileStmt starts (cur + 10) b ++ fnEpilogue)).length = 21 + stmtCodeLen b := by
          simp [fnPrologue, fnEpilogue, stmtCodeLen_compileStmt]; omega
        rw [hlen1, show cur + (21 + stmtCodeLen b) = cur + 21 + stmtCodeLen b by omega] at hr
        exact hr
      have hstep := ih (cur + 21 + stmtCodeLen b) htail (by omega) k' hk'
      have hget : (computeFnStartsGo (b :: tl) cur)[k' + 1]! = (computeFnStartsGo tl (cur + 21 + stmtCodeLen b))[k']! := by
        simp [computeFnStartsGo, List.getElem!_eq_getElem?_getD]
      rw [hget]
      exact hstep

private theorem fnsLoaded_compileProg (fns : List Stmt) (mainIdx : Nat)
    (hlen : (compileProg fns mainIdx).length ≤ RT_MAX_CODE) :
    let code := loadWords RT_CODE_BASE ((compileProg fns mainIdx).map encode)
    CodeAt code 0 (compilePrologue ((computeFnStarts fns).getD mainIdx PROLOGUE_LEN)) ∧
    FnsLoaded fns (computeFnStarts fns) code := by
  have hall := codeAt_loadWords_map_encode (compileProg fns mainIdx) hlen (compileProg_valid fns mainIdx)
  have hproLen : (compilePrologue ((computeFnStarts fns).getD mainIdx PROLOGUE_LEN)).length = PROLOGUE_LEN := rfl
  have hpro := hall.append_left
  have hfnsAt := hall.append_right
  rw [Nat.zero_add, hproLen] at hfnsAt
  have hfnsLen : PROLOGUE_LEN + (compileFnsGo (computeFnStarts fns) fns PROLOGUE_LEN).length ≤ RT_MAX_CODE := by
    simp only [compileProg, List.length_append, hproLen] at hlen; exact hlen
  exact ⟨hpro, computeFnStartsGo_length fns PROLOGUE_LEN,
         compileFnsGo_loaded (computeFnStarts fns) _ fns PROLOGUE_LEN hfnsAt hfnsLen⟩

private theorem step2_slli29_addi (s : MachineState) (idx : Nat) (rd : Reg) (hrd : rd ≠ .x0)
    (imm : BitVec 12) (res : Word)
    (hres : (0x20000000#64 : Word) + BitVec.signExtend 64 imm = res)
    (hpc : s.pc = codeAddr idx)
    (hcur : s.getReg rd = 1#64)
    (h0 : s.code (codeAddr idx) = some (encode (.SLLI rd rd 29#6)))
    (h1 : s.code (codeAddr (idx + 1)) = some (encode (.ADDI rd rd imm))) :
    ∃ s',
      stepN 2 s = some s' ∧
      s'.pc = codeAddr (idx + 2) ∧
      s'.cost = s.cost + { alu := 2 } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.getReg rd = res ∧
      ∀ r, r ≠ rd → s'.getReg r = s.getReg r := by
  have hs1 : step s = some (((s.setReg rd 0x20000000#64).setPC (codeAddr (idx + 1))).addCost { alu := 1 }) := by
    simpa [execInstr, hpc, hcur, codeAddr_succ, instrCost,
      show (1#64 : Word) <<< 29 = 0x20000000#64 from rfl] using
      step_encoded (s := s) (i := .SLLI rd rd 29#6) (by rw [hpc]; exact h0) trivial rfl
  let s1 := ((s.setReg rd 0x20000000#64).setPC (codeAddr (idx + 1))).addCost { alu := 1 }
  have hs2 : step s1 = some (((s1.setReg rd res).setPC (codeAddr (idx + 2))).addCost { alu := 1 }) := by
    have he := step_encoded (s := s1) (i := .ADDI rd rd imm) (by simp [s1, h1]) trivial rfl
    simpa [execInstr, s1, hrd, hres, codeAddr_succ, instrCost, Nat.add_assoc] using he
  let s2 := ((s1.setReg rd res).setPC (codeAddr (idx + 2))).addCost { alu := 1 }
  refine ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_one, hs2], by simp [s2], ?_, by simp [s2, s1], by simp [s2, s1], by simp [s2, s1], by simp [s2, hrd], fun r hr => by simp [s2, s1, hr]⟩
  simp only [s2, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, s1, CostVec.add_assoc]; rfl

private theorem step6_initFuel (s : MachineState) (n : Nat) (hn : n ≤ RT_IN_CAP)
    (hpc : s.pc = codeAddr 7) (hx11 : s.getReg .x11 = BitVec.ofNat 64 n)
    (h7c  : s.code (codeAddr 7)  = some (encode (.SLLI .x30 .x11 12#6)))
    (h8c  : s.code (codeAddr 8)  = some (encode (.MUL .x5 .x11 .x11)))
    (h9c  : s.code (codeAddr 9)  = some (encode (.SLLI .x5 .x5 6#6)))
    (h10c : s.code (codeAddr 10) = some (encode (.ADD .x30 .x30 .x5)))
    (h11c : s.code (codeAddr 11) = some (encode (.LUI .x5 2048#20)))
    (h12c : s.code (codeAddr 12) = some (encode (.ADD .x30 .x30 .x5))) :
    ∃ s',
      stepN 6 s = some s' ∧
      s'.pc = codeAddr 13 ∧
      s'.cost = s.cost + { alu := 5, mulDiv := 1 } ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧ s'.ramEnd = s.ramEnd ∧
      s'.getReg .x30 = BitVec.ofNat 64 (rtInitFuel n) ∧
      ∀ r, r ≠ .x30 → r ≠ .x5 → s'.getReg r = s.getReg r := by
  have hsh : BitVec.ofNat 64 n <<< 12 = BitVec.ofNat 64 (4096 * n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 12 = 4096 from rfl, Nat.mod_mul_mod, Nat.mul_comm n 4096]
  have hmul : BitVec.ofNat 64 n * BitVec.ofNat 64 n = BitVec.ofNat 64 (n * n) := by rw [BitVec.ofNat_mul]
  have hsh2 : BitVec.ofNat 64 (n * n) <<< 6 = BitVec.ofNat 64 (64 * n * n) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mul_assoc 64 n n, show (2 : Nat) ^ 6 = 64 from rfl, Nat.mod_mul_mod, Nat.mul_comm (n * n) 64]
  have hadd1 : BitVec.ofNat 64 (4096 * n) + BitVec.ofNat 64 (64 * n * n) = BitVec.ofNat 64 (4096 * n + 64 * n * n) := by
    rw [BitVec.ofNat_add]
  have hLui : immU64 2048#20 = BitVec.ofNat 64 8388608 := rfl
  have hadd2 : BitVec.ofNat 64 (4096 * n + 64 * n * n) + BitVec.ofNat 64 8388608 = BitVec.ofNat 64 (rtInitFuel n) := by
    have hNat : 4096 * n + 64 * n * n + 8388608 = rtInitFuel n := by
      unfold rtInitFuel; rw [Nat.add_comm _ 8388608, ← Nat.add_assoc]
    rw [← BitVec.ofNat_add, hNat]
  let s1 := ((s.setReg .x30 (BitVec.ofNat 64 (4096 * n))).setPC (codeAddr 8)).addCost { alu := 1 }
  have hs1 : stepN 1 s = some s1 := by
    rw [stepN_one]
    exact step_encoded (s := s) (i := .SLLI .x30 .x11 12#6) (by rw [hpc]; exact h7c) trivial
      (by unfold execInstr; dsimp only; rw [hpc, hx11, show (12#6).toNat = 12 from rfl, hsh, codeAddr_succ])
  let s2 := ((s1.setReg .x5 (BitVec.ofNat 64 (n * n))).setPC (codeAddr 9)).addCost { mulDiv := 1 }
  have hs2 : stepN 1 s1 = some s2 := by
    rw [stepN_one]
    have hx11_1 : s1.getReg .x11 = BitVec.ofNat 64 n := by
      simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ .x30 .x11 _ (by decide)]; exact hx11
    exact step_encoded (s := s1) (i := .MUL .x5 .x11 .x11) (by simp only [s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, MachineState.pc_addCost, MachineState.pc_setPC]; exact h8c) trivial
      (by unfold execInstr; dsimp only; rw [show s1.pc = codeAddr 8 from rfl, hx11_1, hmul, codeAddr_succ])
  let s3 := ((s2.setReg .x5 (BitVec.ofNat 64 (64 * n * n))).setPC (codeAddr 10)).addCost { alu := 1 }
  have hs3 : stepN 1 s2 = some s3 := by
    rw [stepN_one]
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 (n * n) := by
      simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_same _ .x5 _ (by decide)
    exact step_encoded (s := s2) (i := .SLLI .x5 .x5 6#6) (by simp only [s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, MachineState.pc_addCost, MachineState.pc_setPC]; exact h9c) trivial
      (by unfold execInstr; dsimp only; rw [show s2.pc = codeAddr 9 from rfl, hx5_2, show (6#6).toNat = 6 from rfl, hsh2, codeAddr_succ])
  let s4 := ((s3.setReg .x30 (BitVec.ofNat 64 (4096 * n + 64 * n * n))).setPC (codeAddr 11)).addCost { alu := 1 }
  have hs4 : stepN 1 s3 = some s4 := by
    rw [stepN_one]
    have hx30_3 : s3.getReg .x30 = BitVec.ofNat 64 (4096 * n) := by
      simp only [s3, MachineState.getReg_addCost, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ .x5 .x30 _ (by decide)]
      simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ .x5 .x30 _ (by decide)]
      simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_same _ .x30 _ (by decide)
    have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 (64 * n * n) := by
      simp only [s3, MachineState.getReg_addCost, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_same _ .x5 _ (by decide)
    exact step_encoded (s := s3) (i := .ADD .x30 .x30 .x5) (by simp only [s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, MachineState.pc_addCost, MachineState.pc_setPC]; exact h10c) trivial
      (by unfold execInstr; dsimp only; rw [show s3.pc = codeAddr 10 from rfl, hx30_3, hx5_3, hadd1, codeAddr_succ])
  let s5 := ((s4.setReg .x5 (BitVec.ofNat 64 8388608)).setPC (codeAddr 12)).addCost { alu := 1 }
  have hs5 : stepN 1 s4 = some s5 := by
    rw [stepN_one]
    exact step_encoded (s := s4) (i := .LUI .x5 2048#20) (by simp only [s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, MachineState.pc_addCost, MachineState.pc_setPC]; exact h11c) trivial
      (by unfold execInstr; dsimp only; rw [show s4.pc = codeAddr 11 from rfl, hLui, codeAddr_succ])
  let s6 := ((s5.setReg .x30 (BitVec.ofNat 64 (rtInitFuel n))).setPC (codeAddr 13)).addCost { alu := 1 }
  have hs6 : stepN 1 s5 = some s6 := by
    rw [stepN_one]
    have hx30_5 : s5.getReg .x30 = BitVec.ofNat 64 (4096 * n + 64 * n * n) := by
      simp only [s5, MachineState.getReg_addCost, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ .x5 .x30 _ (by decide)]
      simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_same _ .x30 _ (by decide)
    have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 8388608 := by
      simp only [s5, MachineState.getReg_addCost, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_same _ .x5 _ (by decide)
    exact step_encoded (s := s5) (i := .ADD .x30 .x30 .x5) (by simp only [s5, s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg, MachineState.pc_addCost, MachineState.pc_setPC]; exact h12c) trivial
      (by unfold execInstr; dsimp only; rw [show s5.pc = codeAddr 12 from rfl, hx30_5, hx5_5, hadd2, codeAddr_succ])
  refine ⟨s6, stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1 hs2) hs3) hs4) hs5) hs6,
    rfl,
    by simp only [s6, s5, s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]; repeat rw [CostVec.add_assoc]; rfl,
    by simp only [s6, s5, s4, s3, s2, s1, MachineState.code_addCost, MachineState.code_setPC, MachineState.code_setReg],
    by simp only [s6, s5, s4, s3, s2, s1, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setReg],
    by simp only [s6, s5, s4, s3, s2, s1, MachineState.ramEnd_addCost, MachineState.ramEnd_setPC, MachineState.ramEnd_setReg],
    by simp only [s6, MachineState.getReg_addCost, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_same _ .x30 _ (by decide),
    fun r h30 h5 => by
      simp only [s6, s5, s4, s3, s2, s1, MachineState.getReg_addCost, MachineState.getReg_setPC,
                 MachineState.getReg_setReg_ne _ .x30 r _ h30,
                 MachineState.getReg_setReg_ne _ .x5 r _ h5]⟩

set_option maxRecDepth 16384 in
private theorem stepN_compilePrologue_entry
    (s : MachineState) (n mainStart : Nat)
    (hn : n ≤ RT_IN_CAP) (hms : mainStart ≤ RT_MAX_CODE)
    (hpc : s.pc = codeAddr 0)
    (hram : s.ramEnd = RT_RAM_END)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx2 : s.getReg .x2 = RT_INIT_SP)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 n)
    (hoth : ∀ r : MReg, r ≠ .r0 → r ≠ .r1 → s.getReg (regToRv r) = 0#64)
    (hcode : CodeAt s.code 0 (compilePrologue mainStart)) :
    ∃ s',
      stepN 18 s = some s' ∧
      s'.pc = codeAddr mainStart ∧
      s'.cost = s.cost + { alu := 15, mem := 1, branch := 1, mulDiv := 1 } ∧
      s'.code = s.code ∧ s'.ramEnd = RT_RAM_END ∧
      s'.getReg .x1 = codeAddr 18 ∧
      s'.getReg .x2 = spForDepth (RT_MAX_DEPTH + 1) ∧
      s'.getReg .x3 = RAM_BASE ∧
      s'.getReg .x4 = 0x1fffffff#64 ∧
      s'.getReg .x26 = 0x1ffffff8#64 ∧
      s'.getReg .x27 = BitVec.ofNat 64 RT_MAX_DEPTH ∧
      s'.getReg .x30 = BitVec.ofNat 64 (rtInitFuel n) ∧
      (∀ r : MReg, s'.getReg (regToRv r) = ({ r1 := BitVec.ofNat 64 n } : MRegs).get r) ∧
      (∀ m, MemRel m s.mem → MemRel m s'.mem) ∧
      readDword s'.mem (spForDepth (RT_MAX_DEPTH + 1)) = HALT_ADDR := by
  -- 0: LUI x3, 0x40000
  have hLui3 : immU64 0x40000#20 = RAM_BASE := rfl
  have h0 := step_encoded (s := s) (i := .LUI .x3 0x40000#20) (by rw [hpc]; simpa [compilePrologue] using (hcode.at 0 (by simp [compilePrologue])).1) trivial rfl
  let s1 := ((s.setReg .x3 RAM_BASE).setPC (codeAddr 1)).addCost { alu := 1 }
  have hs1 : stepN 1 s = some s1 := by
    rw [stepN_one]; simpa [execInstr, hpc, codeAddr_succ, instrCost, hLui3] using h0
  -- 1..3: x4 := 0x1fffffff (1 <<< 29 + (-1))
  have h1 := step_encoded (s := s1) (i := .ADDI .x4 .x0 1#12) (by simp [s1]; simpa [compilePrologue] using (hcode.at 1 (by simp [compilePrologue])).1) trivial rfl
  let s2 := ((s1.setReg .x4 1#64).setPC (codeAddr 2)).addCost { alu := 1 }
  have hs2 : stepN 1 s1 = some s2 := by
    rw [stepN_one]; simpa [execInstr, s1, codeAddr_succ, instrCost,
      show BitVec.signExtend 64 1#12 = 1#64 from rfl] using h1
  obtain ⟨s3, hs3, hpc3, hco3, hcd3, hm3, hrm3, hx4_3, ho3⟩ :=
    step2_slli29_addi s2 2 .x4 (by decide) (BitVec.ofInt 12 (-1)) 0x1fffffff#64 rfl
      (by simp [s2]) (by simp [s2])
      (by simp [s2, s1]; simpa [compilePrologue] using (hcode.at 2 (by simp [compilePrologue])).1)
      (by simp [s2, s1]; simpa [compilePrologue] using (hcode.at 3 (by simp [compilePrologue])).1)
  -- 4..6: x26 := 0x1ffffff8 (1 <<< 29 + (-8))
  have h4 := step_encoded (s := s3) (i := .ADDI .x26 .x0 1#12) (by rw [hpc3, hcd3]; simp [s2, s1]; simpa [compilePrologue] using (hcode.at 4 (by simp [compilePrologue])).1) trivial rfl
  let s4 := ((s3.setReg .x26 1#64).setPC (codeAddr 5)).addCost { alu := 1 }
  have hs4 : stepN 1 s3 = some s4 := by
    rw [stepN_one]; simpa [execInstr, hpc3, codeAddr_succ, instrCost,
      show BitVec.signExtend 64 1#12 = 1#64 from rfl] using h4
  obtain ⟨s5, hs5, hpc5, hco5, hcd5, hm5, hrm5, hx26_5, ho5⟩ :=
    step2_slli29_addi s4 5 .x26 (by decide) (BitVec.ofInt 12 (-8)) 0x1ffffff8#64 rfl
      (by simp [s4]) (by simp [s4])
      (by simp [s4, hcd3, s2, s1]; simpa [compilePrologue] using (hcode.at 5 (by simp [compilePrologue])).1)
      (by simp [s4, hcd3, s2, s1]; simpa [compilePrologue] using (hcode.at 6 (by simp [compilePrologue])).1)
  -- 7..12: x30 := rtInitFuel n = 4096*n + 64*n*n + 8388608
  have hx11_5 : s5.getReg .x11 = BitVec.ofNat 64 n := by
    rw [ho5 .x11 (by decide)]; simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho3 .x11 (by decide)]; simp [s2, s1, hx11]
  have hcd5_eq : s5.code = s.code := by rw [hcd5]; simp [s4, hcd3, s2, s1]
  obtain ⟨s11, hs6to11, hpc11, hco11, hcd11, hm11, hrm11, hx30_11, ho11⟩ :=
    step6_initFuel s5 n hn hpc5 hx11_5
      (by rw [hcd5_eq]; simpa [compilePrologue] using (hcode.at 7 (by simp [compilePrologue])).1)
      (by rw [hcd5_eq]; simpa [compilePrologue] using (hcode.at 8 (by simp [compilePrologue])).1)
      (by rw [hcd5_eq]; simpa [compilePrologue] using (hcode.at 9 (by simp [compilePrologue])).1)
      (by rw [hcd5_eq]; simpa [compilePrologue] using (hcode.at 10 (by simp [compilePrologue])).1)
      (by rw [hcd5_eq]; simpa [compilePrologue] using (hcode.at 11 (by simp [compilePrologue])).1)
      (by rw [hcd5_eq]; simpa [compilePrologue] using (hcode.at 12 (by simp [compilePrologue])).1)
  -- 13: x27 := 128; 14: x10 := 0; 15: x2 := RT_INIT_SP - 8 = spForDepth 129
  have h13 := step_encoded (s := s11) (i := .ADDI .x27 .x0 128#12) (by rw [hpc11, hcd11, hcd5_eq]; simpa [compilePrologue] using (hcode.at 13 (by simp [compilePrologue])).1) trivial rfl
  let s12 := ((s11.setReg .x27 (BitVec.ofNat 64 RT_MAX_DEPTH)).setPC (codeAddr 14)).addCost { alu := 1 }
  have hs12 : stepN 1 s11 = some s12 := by
    rw [stepN_one]; simpa [execInstr, hpc11, codeAddr_succ, instrCost,
      show BitVec.signExtend 64 128#12 = BitVec.ofNat 64 RT_MAX_DEPTH from rfl] using h13
  have h14 := step_encoded (s := s12) (i := .ADDI .x10 .x0 0#12) (by simp [s12, hcd11, hcd5_eq]; simpa [compilePrologue] using (hcode.at 14 (by simp [compilePrologue])).1) trivial rfl
  let s13 := ((s12.setReg .x10 0#64).setPC (codeAddr 15)).addCost { alu := 1 }
  have hs13 : stepN 1 s12 = some s13 := by
    rw [stepN_one]; simpa [execInstr, s12, codeAddr_succ, instrCost,
      show BitVec.signExtend 64 0#12 = 0#64 from rfl] using h14
  have hx2_13 : s13.getReg .x2 = RT_INIT_SP := by
    simp only [s13, s12, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_ne _ .x10 .x2 _ (by decide),
               MachineState.getReg_setReg_ne _ .x27 .x2 _ (by decide)]
    rw [ho11 .x2 (by decide) (by decide), ho5 .x2 (by decide)]
    simp [s4, ho3 .x2 (by decide), s2, s1, hx2]
  have hspEq : RT_INIT_SP + BitVec.signExtend 64 (BitVec.ofInt 12 (-8)) = spForDepth (RT_MAX_DEPTH + 1) := rfl
  have h15Ex : execInstr s13 (.ADDI .x2 .x2 (BitVec.ofInt 12 (-8))) =
      some ((s13.setReg .x2 (spForDepth (RT_MAX_DEPTH + 1))).setPC (codeAddr 16)) := by
    unfold execInstr; dsimp only; rw [show s13.pc = codeAddr 15 from rfl, hx2_13, hspEq, codeAddr_succ]
  have h15 := step_encoded (s := s13) (i := .ADDI .x2 .x2 (BitVec.ofInt 12 (-8))) (by simp [s13, s12, hcd11, hcd5_eq]; simpa [compilePrologue] using (hcode.at 15 (by simp [compilePrologue])).1) trivial h15Ex
  let s14 := ((s13.setReg .x2 (spForDepth (RT_MAX_DEPTH + 1))).setPC (codeAddr 16)).addCost { alu := 1 }
  have hs14 : stepN 1 s13 = some s14 := by rw [stepN_one]; exact h15
  -- 16: SD x2, x1, 0
  have hx1_14 : s14.getReg .x1 = HALT_ADDR := by
    simp only [s14, s13, s12, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_ne _ .x2 .x1 _ (by decide),
               MachineState.getReg_setReg_ne _ .x10 .x1 _ (by decide),
               MachineState.getReg_setReg_ne _ .x27 .x1 _ (by decide)]
    rw [ho11 .x1 (by decide) (by decide), ho5 .x1 (by decide)]
    simp [s4, ho3 .x1 (by decide), s2, s1, hx1]
  have hSlotTop : isValidAlignedAddrIn RT_RAM_END (spForDepth (RT_MAX_DEPTH + 1) + BitVec.signExtend 64 0#12) 8 = true := rfl
  have hram14 : s14.ramEnd = RT_RAM_END := by simp [s14, s13, s12, hrm11, hrm5, s4, hrm3, s2, s1, hram]
  have hmem14 : s14.mem = s.mem := by simp [s14, s13, s12, hm11, hm5, s4, hm3, s2, s1]
  have hSdTopEx : execInstr s14 (.SD .x2 .x1 0#12) =
      some ((s14.setMem (writeDword s.mem (spForDepth (RT_MAX_DEPTH + 1)) HALT_ADDR)).setPC (codeAddr 17)) := by
    unfold execInstr; dsimp only
    rw [show s14.getReg .x2 = spForDepth (RT_MAX_DEPTH + 1) by simp [s14], hx1_14, hram14, hmem14,
        show s14.pc = codeAddr 16 by simp [s14], hSlotTop, show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero, codeAddr_succ]
    simp
  have h16 := step_encoded (s := s14) (i := .SD .x2 .x1 0#12) (by simp [s14, s13, s12, hcd11, hcd5_eq]; simpa [compilePrologue] using (hcode.at 16 (by simp [compilePrologue])).1) trivial hSdTopEx
  let s15 := ((s14.setMem (writeDword s.mem (spForDepth (RT_MAX_DEPTH + 1)) HALT_ADDR)).setPC (codeAddr 17)).addCost { mem := 1 }
  have hs15 : stepN 1 s14 = some s15 := by rw [stepN_one]; exact h16
  -- 17: JAL x1, mainStart - 17
  have hJalMainEx : execInstr s15 (.JAL .x1 (jalImm ((mainStart : Int) - 17))) =
      some ((s15.setReg .x1 (codeAddr 18)).setPC (codeAddr mainStart)) := by
    unfold execInstr; dsimp only
    simp only [s15, MachineState.pc_addCost, MachineState.pc_setPC]
    have jump : codeAddr 17 + BitVec.signExtend 64 (jalImm ((mainStart : Int) - 17)) = codeAddr mainStart :=
      codeAddr_add_jalImm 17 mainStart (by decide) hms
    simp only [jump, isAlignedPC_codeAddr, codeAddr_succ, ↓reduceIte]
  have h17 := step_encoded (s := s15) (i := .JAL .x1 (jalImm ((mainStart : Int) - 17)))
    (by simp [s15, s14, s13, s12, hcd11, hcd5_eq]; simpa [compilePrologue] using (hcode.at 17 (by simp [compilePrologue])).1)
    (jalImm_valid _) hJalMainEx
  let s16 := ((s15.setReg .x1 (codeAddr 18)).setPC (codeAddr mainStart)).addCost { branch := 1 }
  have hs16 : stepN 1 s15 = some s16 := by rw [stepN_one]; exact h17
  have hall := stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp
    (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp
    hs1 hs2) hs3) hs4) hs5) hs6to11) hs12) hs13) hs14) hs15) hs16
  have hs16_reg : ∀ r : Reg, r ≠ .x1 → r ≠ .x2 → r ≠ .x5 → r ≠ .x10 → r ≠ .x27 → r ≠ .x30 →
      s16.getReg r = s5.getReg r := by
    intro r h1 h2 h5 h10 h27 h30
    simp only [s16, s15, MachineState.getReg_addCost, MachineState.getReg_setPC, MachineState.getReg_setMem,
               MachineState.getReg_setReg_ne _ _ _ _ h1]
    simp only [s14, s13, s12, MachineState.getReg_addCost, MachineState.getReg_setPC,
               MachineState.getReg_setReg_ne _ _ _ _ h2, MachineState.getReg_setReg_ne _ _ _ _ h10,
               MachineState.getReg_setReg_ne _ _ _ _ h27]
    exact ho11 r h30 h5
  refine ⟨s16, hall, rfl,
    by simp only [s16, s15, s14, s13, s12, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg, MachineState.cost_setMem]
       rw [hco11, hco5]; simp only [s4, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
       rw [hco3]; simp only [s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]
       repeat rw [CostVec.add_assoc]; rfl,
    by simp [s16, s15, s14, s13, s12, hcd11, hcd5_eq],
    by simp [s16, s15, hram14],
    by simp [s16],
    by simp [s16, s15, s14],
    by rw [hs16_reg .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho5 .x3 (by decide)]
       simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), ho3 .x3 (by decide)]; simp [s2, s1],
    by rw [hs16_reg .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ho5 .x4 (by decide)]
       simp only [s4, MachineState.getReg_addCost, MachineState.getReg_setPC]
       rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx4_3],
    by rw [hs16_reg .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx26_5],
    by simp [s16, s15, s14, s13, s12],
    by simp only [s16, s15, s14, s13, s12, MachineState.getReg_addCost, MachineState.getReg_setPC, MachineState.getReg_setMem,
                  MachineState.getReg_setReg_ne _ .x1 .x30 _ (by decide),
                  MachineState.getReg_setReg_ne _ .x2 .x30 _ (by decide),
                  MachineState.getReg_setReg_ne _ .x10 .x30 _ (by decide),
                  MachineState.getReg_setReg_ne _ .x27 .x30 _ (by decide), hx30_11],
    fun r => by
      by_cases hr0 : r = .r0
      · subst r; simp [s16, s15, s14, s13, regToRv, MRegs.get]
      by_cases hr1 : r = .r1
      · subst r; exact (hs16_reg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11_5
      have ne10 : regToRv r ≠ .x10 := fun h => hr0 (regToRv_inj (b := .r0) h)
      rw [hs16_reg _ (regToRv_ne_x1 r) (regToRv_ne_x2 r) (regToRv_ne_x5 r) ne10
        (regToRv_ne_x27 r) (regToRv_ne_x30 r), ho5 _ (regToRv_ne_x26 r)]
      have hz : ({r1 := BitVec.ofNat 64 n} : MRegs).get r = 0#64 := by
        cases r <;> first | exact absurd rfl hr1 | rfl
      simp [s4, ho3 _ (regToRv_ne_x4 r), s2, s1, regToRv_ne_x5 r, regToRv_ne_x3 r,
        regToRv_ne_x4 r, regToRv_ne_x26 r, hoth r hr0 hr1, hz],
    fun m hmr => by
      simp only [s16, s15, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setReg, MachineState.mem_setMem]
      exact memRel_writeDword_stack hmr (by unfold spForDepth RT_INIT_SP RT_MAX_DEPTH; simp) (by unfold spForDepth RT_INIT_SP RT_MAX_DEPTH; simp),
    by simp only [s16, s15, MachineState.mem_addCost, MachineState.mem_setPC, MachineState.mem_setReg, MachineState.mem_setMem]
       exact readDword_writeDword_same _ _ _⟩

private theorem stepN_compilePrologue_exit
    (s : MachineState) (mainStart : Nat) (retVal : Word)
    (hpc : s.pc = codeAddr 18)
    (hram : s.ramEnd = RT_RAM_END)
    (hx2 : s.getReg .x2 = spForDepth (RT_MAX_DEPTH + 1))
    (hx10 : s.getReg .x10 = retVal)
    (hra : readDword s.mem (spForDepth (RT_MAX_DEPTH + 1)) = HALT_ADDR)
    (hcode : CodeAt s.code 0 (compilePrologue mainStart)) :
    ∃ s',
      stepN 4 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + { alu := 2, mem := 1, branch := 1 } ∧
      s'.getReg .x10 = (if retVal != 0#64 then 1#64 else 0#64) := by
  have hSltu : (if BitVec.ult 0#64 retVal then 1#64 else 0#64) = (if retVal != 0#64 then 1#64 else 0#64) := by
    by_cases h0 : retVal = 0#64
    · subst h0; rfl
    · have hpos : 0 < retVal.toNat := by
        cases Nat.eq_zero_or_pos retVal.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h0
        | inr hp => exact hp
      have hult : BitVec.ult 0#64 retVal = true := by simp [BitVec.ult, hpos]
      have hne : (retVal != 0#64) = true := by simp [h0]
      rw [hult, hne]
  have h18Ex : execInstr s (.SLTU .x10 .x0 .x10) =
      some ((s.setReg .x10 (if retVal != 0#64 then 1#64 else 0#64)).setPC (codeAddr 19)) := by
    unfold execInstr; dsimp only; rw [hpc, hx10, MachineState.getReg_x0, hSltu, codeAddr_succ]
  have h18 := step_encoded (s := s) (i := .SLTU .x10 .x0 .x10) (by rw [hpc]; simpa [compilePrologue] using (hcode.at 18 (by simp [compilePrologue])).1) trivial h18Ex
  let s1 := ((s.setReg .x10 (if retVal != 0#64 then 1#64 else 0#64)).setPC (codeAddr 19)).addCost { alu := 1 }
  have hs1 : stepN 1 s = some s1 := by rw [stepN_one]; exact h18
  have hSlotTop : isValidAlignedAddrIn RT_RAM_END (spForDepth (RT_MAX_DEPTH + 1) + BitVec.signExtend 64 0#12) 8 = true := rfl
  have hx2_1 : s1.getReg .x2 = spForDepth (RT_MAX_DEPTH + 1) := by
    simp only [s1, MachineState.getReg_addCost, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx2]
  have hLdTopEx : execInstr s1 (.LD .x1 .x2 0#12) = some ((s1.setReg .x1 HALT_ADDR).setPC (codeAddr 20)) := by
    unfold execInstr; dsimp only
    rw [show s1.ramEnd = RT_RAM_END by simp [s1, hram], hx2_1, show s1.mem = s.mem from rfl,
        show s1.pc = codeAddr 19 from rfl, hSlotTop, show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero, hra, codeAddr_succ]
    simp
  have h19 := step_encoded (s := s1) (i := .LD .x1 .x2 0#12) (by simp [s1]; simpa [compilePrologue] using (hcode.at 19 (by simp [compilePrologue])).1) trivial hLdTopEx
  let s2 := ((s1.setReg .x1 HALT_ADDR).setPC (codeAddr 20)).addCost { mem := 1 }
  have hs2 : stepN 1 s1 = some s2 := by rw [stepN_one]; exact h19
  have hx2_2 : s2.getReg .x2 = spForDepth (RT_MAX_DEPTH + 1) := by
    simp only [s2, MachineState.getReg_addCost, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx2_1]
  have h20Ex : execInstr s2 (.ADDI .x2 .x2 8#12) =
      some ((s2.setReg .x2 (spForDepth (RT_MAX_DEPTH + 1) + BitVec.signExtend 64 8#12)).setPC (codeAddr 21)) := by
    unfold execInstr; dsimp only; rw [show s2.pc = codeAddr 20 from rfl, hx2_2, codeAddr_succ]
  have h20 := step_encoded (s := s2) (i := .ADDI .x2 .x2 8#12) (by simp [s2, s1]; simpa [compilePrologue] using (hcode.at 20 (by simp [compilePrologue])).1) trivial h20Ex
  let s3 := ((s2.setReg .x2 (spForDepth (RT_MAX_DEPTH + 1) + BitVec.signExtend 64 8#12)).setPC (codeAddr 21)).addCost { alu := 1 }
  have hs3 : stepN 1 s2 = some s3 := by rw [stepN_one]; exact h20
  have hJalrEx : execInstr s3 (.JALR .x0 .x1 0#12) = some (s3.setPC HALT_ADDR) := by
    unfold execInstr
    have hx1_3 : s3.getReg .x1 = HALT_ADDR := by simp [s3, s2]
    have hmask : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by
      rw [show BitVec.signExtend 64 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq; simp [HALT_ADDR]
    have hal : isAlignedPC HALT_ADDR = true := by unfold isAlignedPC HALT_ADDR; simp
    simp only [hx1_3, hmask, hal, ↓reduceIte, MachineState.setReg_x0]
  have h21 := step_encoded (s := s3) (i := .JALR .x0 .x1 0#12) (by simp [s3, s2, s1]; simpa [compilePrologue] using (hcode.at 21 (by simp [compilePrologue])).1) trivial hJalrEx
  let s4 := (s3.setPC HALT_ADDR).addCost { branch := 1 }
  have hs4 : stepN 1 s3 = some s4 := by rw [stepN_one]; exact h21
  refine ⟨s4, stepN_add_comp (stepN_add_comp (stepN_add_comp hs1 hs2) hs3) hs4, rfl,
    by simp only [s4, s3, s2, s1, MachineState.cost_addCost, MachineState.cost_setPC, MachineState.cost_setReg]; repeat rw [CostVec.add_assoc]; rfl,
    by simp [s4, s3, s2, s1]⟩

/-- Simulation of a well-formed program, including the compiler's fuel and
    call-depth semantics, for every wire and both entropy tapes. This does
    not assert that any particular source program implements the grammar. -/
theorem compileProg_sound (fns : List Stmt) (mainIdx : Nat)
    (hwf : progWf fns mainIdx = true) :
    RoundtripBinarySoundFor fns mainIdx ((compileProg fns mainIdx).map encode) (progCostBound fns mainIdx) := by
  simp only [progWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
  obtain ⟨⟨hMainLt, hCodeLen⟩, hCallsFns⟩ := hwf
  have hBoundValid : (progCostBound fns mainIdx).valid := ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1⟩
  refine ⟨by simpa using hCodeLen, hBoundValid, ?_⟩
  intro wire hwire entropyTape seedOpstTape
  let prog := compileProg fns mainIdx
  let code := loadWords RT_CODE_BASE (prog.map encode)
  let starts := computeFnStarts fns
  let mainStart := starts.getD mainIdx PROLOGUE_LEN
  have ⟨hProAt, hFns⟩ := fnsLoaded_compileProg fns mainIdx hCodeLen
  have hMainFn := hFns.2 mainIdx hMainLt
  have hMainStartEq : mainStart = starts[mainIdx]! := by
    have hlt : mainIdx < starts.length := hFns.1 ▸ hMainLt
    simp [mainStart, List.getD, hlt, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem]
  have hMainBound : starts[mainIdx]! + 21 + stmtCodeLen fns[mainIdx] ≤ RT_MAX_CODE := hMainFn.1
  let s0 := initRoundtripState (prog.map encode) wire entropyTape seedOpstTape
  have hInitOth : ∀ r : MReg, r ≠ .r0 → r ≠ .r1 → s0.getReg (regToRv r) = 0#64 := by
    intro r h0 h1; cases r <;> first | exact absurd rfl h0 | exact absurd rfl h1 | rfl
  obtain ⟨s1, hs1, hpc1, hco1, hcd1, hrm1, hx1_1, hx2_1, hx3_1, hx4_1, hx26_1, hx27_1, hx30_1, hregs1, hmr1, hra1⟩ :=
    stepN_compilePrologue_entry s0 wire.length mainStart hwire (by rw [hMainStartEq]; omega)
      (by simp [s0, initRoundtripState, codeAddr]) rfl rfl rfl rfl hInitOth hProAt
  -- Run main's fnPrologue (depth = RT_MAX_DEPTH + 1 -> RT_MAX_DEPTH)
  have hMainProAt : CodeAt s1.code mainStart fnPrologue := by
    rw [hcd1, hMainStartEq]; exact hMainFn.2.append_left.append_left
  have hMainBodyAt : CodeAt code (mainStart + 10) (compileStmt starts (mainStart + 10) fns[mainIdx]) := by
    rw [hMainStartEq]; simpa [fnPrologue] using hMainFn.2.append_left.append_right
  have hMainEpiAt : CodeAt code (mainStart + 10 + stmtCodeLen fns[mainIdx]) fnEpilogue := by
    rw [hMainStartEq]
    have h' := hMainFn.2.append_right
    have hlen : (fnPrologue ++ compileStmt starts (starts[mainIdx]! + 10) fns[mainIdx]).length = 10 + stmtCodeLen fns[mainIdx] := by
      simp [fnPrologue, stmtCodeLen_compileStmt]; omega
    rw [hlen, ← Nat.add_assoc] at h'; exact h'
  obtain ⟨s2, hs2, hpc2, hco2, hcd2, hrm2, hsp2, hoth2, hmr2, hpr2, hSv1, _, _, _, _, _, _, _, _⟩ :=
    stepN_fnPrologue s1 mainStart (RT_MAX_DEPTH + 1) (Nat.zero_lt_succ _) (Nat.le_refl _) hrm1 hx2_1 hpc1 hMainProAt
  have hFuelLt : rtInitFuel wire.length < 2 ^ 63 := by
    unfold rtInitFuel RT_IN_CAP at *
    have h1 : 4096 * wire.length ≤ 4096 * 262144 := Nat.mul_le_mul_left 4096 hwire
    have h2 : 64 * wire.length * wire.length ≤ 64 * 262144 * 262144 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 64 hwire) hwire
    have h3 : 8388608 + 4096 * 262144 + 64 * 262144 * 262144 < 2 ^ 63 := by omega
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left h1 8388608) h2) h3
  have hInv2 : Inv fns starts { r1 := BitVec.ofNat 64 wire.length } (initMemTree wire) (rtInitFuel wire.length) RT_MAX_DEPTH s2 :=
    { ram_eq   := hrm2.trans hrm1
      regs_eq  := fun r => (hoth2 (regToRv r) (regToRv_ne_x2 r)).trans (hregs1 r)
      rbase_eq := (hoth2 .x3 (by decide)).trans hx3_1
      bmask_eq := (hoth2 .x4 (by decide)).trans hx4_1
      dmask_eq := (hoth2 .x26 (by decide)).trans hx26_1
      fuel_eq  := (hoth2 .x30 (by decide)).trans hx30_1
      fuel_lt  := hFuelLt
      depth_eq := (hoth2 .x27 (by decide)).trans hx27_1
      depth_le := Nat.le_refl _
      sp_eq    := by simpa using hsp2
      mem_rel  := hmr2 _ (hmr1 _ (memRel_initMemTree wire hwire)) }
  have hMainIn : fns[mainIdx] ∈ fns := List.getElem_mem hMainLt
  have hMainUnit : (fnBodyMaxCost fns[mainIdx]).le (progUnitCost fns) := fnBodyMaxCost_le_progUnitCost fns _ hMainIn
  obtain ⟨stB, s3, hs3, hcd3, hpc3, hf3, hInv3, hpr3, hco3⟩ :=
    compileStmt_sound_aux fns starts code hFns hCallsFns (rtInitFuel wire.length)
      fns[mainIdx] (mainStart + 10) { r1 := BitVec.ofNat 64 wire.length } (initMemTree wire)
      (rtInitFuel wire.length) RT_MAX_DEPTH s2 (hcd2.trans hcd1) hpc2 (by rw [hMainStartEq]; omega) hMainBodyAt
      (hCallsFns _ hMainIn) (CostVec.le_trans (costMax_le_right _ _) hMainUnit) (Nat.le_refl _) hInv2
  let res := evalBody fns (rtInitFuel wire.length) fns[mainIdx] { r1 := BitVec.ofNat 64 wire.length } (initMemTree wire) (rtInitFuel wire.length) RT_MAX_DEPTH
  have hRaSlotPres : readDword s3.mem (spForDepth RT_MAX_DEPTH + 0#64) = codeAddr 18 := by
    have hb : ∀ o : Nat, o < 8 →
        s3.mem (spForDepth RT_MAX_DEPTH + BitVec.ofNat 64 o) =
        s2.mem (spForDepth RT_MAX_DEPTH + BitVec.ofNat 64 o) := by
      intro o ho; apply hpr3
      have hsp := spForDepth_toNat RT_MAX_DEPTH (Nat.le_succ _)
      rw [BitVec.toNat_add, hsp]; simp only [BitVec.toNat_ofNat]; unfold RT_MAX_DEPTH at *; omega
    have hb0 : s3.mem (spForDepth RT_MAX_DEPTH) = s2.mem (spForDepth RT_MAX_DEPTH) := by simpa using hb 0 (by omega)
    have hEq : readDword s3.mem (spForDepth RT_MAX_DEPTH + 0#64) = readDword s2.mem (spForDepth RT_MAX_DEPTH + 0#64) := by
      simp only [BitVec.add_zero, readDword]
      rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
          hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    simp only [Nat.add_sub_cancel] at hSv1
    rw [hEq, hSv1, hx1_1]
  obtain ⟨s4, hs4, hpc4, hco4, hcd4, hm4, hrm4, hsp4, _, _, _, _, _, _, _, _, hoth4⟩ :=
    stepN_fnEpilogue s3 (mainStart + 10 + stmtCodeLen fns[mainIdx]) (RT_MAX_DEPTH + 1) (codeAddr 18)
      (Nat.zero_lt_succ _) (Nat.le_refl _) (isAlignedPC_codeAddr _) hInv3.ram_eq (by simpa using hInv3.sp_eq)
      hpc3 (by rw [hcd3]; exact hMainEpiAt) hRaSlotPres
  have hTopRaPres : readDword s4.mem (spForDepth (RT_MAX_DEPTH + 1)) = HALT_ADDR := by
    rw [hm4]
    have hb : ∀ o : Nat, o < 8 →
        s3.mem (spForDepth (RT_MAX_DEPTH + 1) + BitVec.ofNat 64 o) =
        s1.mem (spForDepth (RT_MAX_DEPTH + 1) + BitVec.ofNat 64 o) := by
      intro o ho
      have h1 : (spForDepth RT_MAX_DEPTH).toNat ≤ (spForDepth (RT_MAX_DEPTH + 1) + BitVec.ofNat 64 o).toNat := by
        have ha := spForDepth_toNat RT_MAX_DEPTH (Nat.le_succ _)
        have hb' := spForDepth_toNat (RT_MAX_DEPTH + 1) (Nat.le_refl _)
        rw [BitVec.toNat_add, hb']; simp only [BitVec.toNat_ofNat]; unfold RT_MAX_DEPTH at *; omega
      have h2 : (spForDepth (RT_MAX_DEPTH + 1)).toNat ≤ (spForDepth (RT_MAX_DEPTH + 1) + BitVec.ofNat 64 o).toNat := by
        have hb' := spForDepth_toNat (RT_MAX_DEPTH + 1) (Nat.le_refl _)
        rw [BitVec.toNat_add, hb']; simp only [BitVec.toNat_ofNat]; unfold RT_MAX_DEPTH at *; omega
      rw [hpr3 _ h1, hpr2 _ h2]
    have hb0 : s3.mem (spForDepth (RT_MAX_DEPTH + 1)) = s1.mem (spForDepth (RT_MAX_DEPTH + 1)) := by simpa using hb 0 (by omega)
    unfold readDword
    rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
        hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    exact hra1
  have hx10_4 : s4.getReg .x10 = res.1.r0 := by
    rw [hoth4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hInv3.regs_eq .r0
  obtain ⟨s5, hs5, hpc5, hco5, hx10_5⟩ :=
    stepN_compilePrologue_exit s4 mainStart res.1.r0 hpc4 (hrm4.trans hInv3.ram_eq) hsp4 hx10_4 hTopRaPres
      (by rw [hcd4, hcd3]; exact hProAt)
  have hAllSteps := stepN_add_comp (stepN_add_comp (stepN_add_comp (stepN_add_comp hs1 hs2) hs3) hs4) hs5
  have hGetMain : fns[mainIdx]? = some fns[mainIdx] := List.getElem?_eq_getElem hMainLt
  have hCostLe : s5.cost.le ((progCostBound fns mainIdx).eval wire.length) := by
    have hCeil1 : ∀ x : Nat, WrelaCore.Semantics.ceilDiv x 1 = x := by
      intro x; simp [WrelaCore.Semantics.ceilDiv]
    have hAxis : ∀ (s5c baseC mainC fCost u : Nat),
        s5c ≤ baseC + mainC + rtInitFuel wire.length * u →
        baseC ≤ fCost →
        s5c ≤ 4096 * u * wire.length + 64 * u * wire.length * wire.length + (fCost + mainC + 8388608 * u) := by
      intro s5c baseC mainC fCost u hc hbase
      have hq : rtInitFuel wire.length * u =
          4096 * u * wire.length + 64 * u * wire.length * wire.length + 8388608 * u := by
        unfold rtInitFuel
        rw [Nat.add_mul, Nat.add_mul,
            Nat.mul_right_comm 4096 wire.length u,
            Nat.mul_assoc 64 wire.length wire.length,
            Nat.mul_right_comm 64 (wire.length * wire.length) u,
            ← Nat.mul_assoc (64 * u) wire.length wire.length,
            Nat.add_assoc, Nat.add_comm (8388608 * u)]
      rw [hq] at hc
      generalize 4096 * u * wire.length = A at hc ⊢
      generalize 64 * u * wire.length * wire.length = B at hc ⊢
      generalize 8388608 * u = C at hc ⊢
      omega
    have hF : rtInitFuel wire.length - res.2.2 ≤ rtInitFuel wire.length := Nat.sub_le _ _
    have hSc := costScale_mono hF (progUnitCost fns)
    rw [hco5, hco4]; rw [hco2, hco1] at hco3
    have hFinal := CostVec.le_trans hco3 (CostVec.add_le_add (CostVec.le_refl _) hSc)
    have hzero : s0.cost = {} := rfl
    rw [hzero] at hFinal
    simp only [progCostBound, hGetMain, CostBound.eval, AxisBound.eval, hCeil1,
      Nat.zero_mul, Nat.add_zero]
    have h1 := hFinal.1; have h2 := hFinal.2.1; have h3 := hFinal.2.2.1; have h4 := hFinal.2.2.2
    simp only [CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
      costScale, Nat.zero_add] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [CostVec.add_alu]
      exact hAxis (s3.cost.alu + 1 + 2) 19 (flatCost fns[mainIdx]).alu 20 (progUnitCost fns).alu
        (by generalize (flatCost fns[mainIdx]).alu = m at h1 ⊢; generalize rtInitFuel wire.length * (progUnitCost fns).alu = q at h1 ⊢; omega)
        (by decide)
    · simp only [CostVec.add_mem]
      exact hAxis (s3.cost.mem + 9 + 1) 20 (flatCost fns[mainIdx]).mem 20 (progUnitCost fns).mem
        (by generalize (flatCost fns[mainIdx]).mem = m at h2 ⊢; generalize rtInitFuel wire.length * (progUnitCost fns).mem = q at h2 ⊢; omega)
        (by decide)
    · simp only [CostVec.add_branch]
      exact hAxis (s3.cost.branch + 1 + 1) 3 (flatCost fns[mainIdx]).branch 5 (progUnitCost fns).branch
        (by generalize (flatCost fns[mainIdx]).branch = m at h3 ⊢; generalize rtInitFuel wire.length * (progUnitCost fns).branch = q at h3 ⊢; omega)
        (by decide)
    · simp only [CostVec.add_mulDiv]
      exact hAxis (s3.cost.mulDiv + 0 + 0) 1 (flatCost fns[mainIdx]).mulDiv 2 (progUnitCost fns).mulDiv
        (by generalize (flatCost fns[mainIdx]).mulDiv = m at h4 ⊢; generalize rtInitFuel wire.length * (progUnitCost fns).mulDiv = q at h4 ⊢; omega)
        (by decide)
  have hStepsLe : 18 + 10 + stB + 11 + 4 ≤ (progCostBound fns mainIdx).totalSteps wire.length := by
    have ht := stepN_cost_total hAllSteps
    have h0 : s0.cost.total = 0 := rfl
    rw [h0, Nat.zero_add] at ht
    unfold CostBound.totalSteps
    unfold CostVec.total at ht ⊢
    have h1 := hCostLe.1; have h2 := hCostLe.2.1; have h3 := hCostLe.2.2.1; have h4 := hCostLe.2.2.2
    omega
  refine ⟨18 + 10 + stB + 11 + 4, s5, hAllSteps, hpc5, hStepsLe, hCostLe, ?_⟩
  rw [hx10_5]; simp [evalProgBool, hGetMain, res]

/-- The source-level proof obligation left after verified compilation.
    This equality includes out-of-fuel and allocation failures; a checker
    must establish both acceptance and rejection on the entire input domain. -/
def ImplementsRoundtrip (fns : List Stmt) (mainIdx : Nat) : Prop :=
  ∀ inp : WrelaCore.Grammar.RoundtripInput, inp.valid →
    evalProgBool fns mainIdx (WrelaCore.Grammar.encodeRoundtripInput inp) =
      WrelaCore.Grammar.WrelaRoundtripBundle inp

/-- Discharge the RV64 part only. The statement fixes the actual compiled
    instruction words and bound; ABI drift breaks definitional equality here. -/
theorem compileRoundtrip_sound (fns : List Stmt) (mainIdx : Nat)
    (hwf : progWf fns mainIdx = true) (himpl : ImplementsRoundtrip fns mainIdx) :
    WrelaCore.Grammar.RoundtripBinarySound ((compileProg fns mainIdx).map encode)
      (progCostBound fns mainIdx) := by
  obtain ⟨hSize, hCost, hRun⟩ := compileProg_sound fns mainIdx hwf
  refine ⟨hCost, hSize, ?_⟩
  intro inp hInput entropy opst
  obtain ⟨steps, state, hSteps, hPc, _, hBound, hResult⟩ :=
    hRun (WrelaCore.Grammar.encodeRoundtripInput inp) hInput entropy opst
  rw [himpl inp hInput] at hResult
  exact ⟨steps, state, hSteps, hPc, hBound, hResult⟩

end MiniImpCompiler
