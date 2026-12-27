import MiniImpCompiler

/-!
# CoreFVM — Verified Two-Stack Functional Bytecode VM on `MiniImpCompiler`

This module defines:
1. A compact 16-bit fixed-width stack bytecode ISA (`VmInstr`, 22 opcodes) packed 4 ops per 64-bit word.
2. A single-loop, loop-free `MiniImpCompiler.Stmt` interpreter (`vmStep`) with disjoint RAM layout
   inside the 512 MiB data arena (`RT_DATA_BYTES = 0x20000000`):
   - `[0x00000000, 0x00040000)`: Input wire (`encodeRoundtripInput inp`, ≤ 256 KiB, read-only)
   - `[0x00040000, 0x00060000)`: Bytecode array (16,384 words = 65,536 16-bit ops)
   - `[0x00060000, 0x00062000)`: Function dispatch table (1,024 words: `(entryPc <<< 16) ||| arity`)
   - `[0x00062000, 0x00080000)`: 64-bit constant pool (15,360 words)
   - `[0x00080000, 0x00C80000)`: Operand & local stack (12 MiB = 1,572,864 words)
   - `[0x00C80000, 0x01080000)`: Call return stack (4 MiB = 262,144 `(savedPc, savedFp)` frames)
   - `[0x01080000, 0x20000000)`: Bump-arena heap (495.5 MiB = 64,946,176 words)
3. `CoreF`, a small functional IR with unboxed 64-bit scalars/nullary ctors, heap-allocated
   `1..11`-field constructors, first-order closures (`0..4` captures), `O(1)` tail calls,
   and `arenaWord` / `arenaDigest` arena reclamation.
4. End-to-end soundness `coreFVM_sound` discharging `WrelaCore.Grammar.RoundtripBinarySound`
   via `MiniImpCompiler.compileRoundtrip_sound` with zero `sorry` and zero custom axioms.
-/

-- Proof library only: do not emit native recursion or constructor-index helpers.
set_option genCtorIdx false
set_option backward.linearNoConfusionType false
noncomputable section

namespace CoreFVM

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Grammar
open MiniImpCompiler

/-! ## Section 1: Memory Layout & `MemTree` Region Lemmas -/

def BC_BASE        : Nat := 0x00040000
def BC_BASE_WORD   : Nat := 0x00008000  -- BC_BASE / 8
def BC_MAX_WORDS   : Nat := 16384       -- 128 KiB
def BC_MAX_OPS     : Nat := 65536       -- 4 halfwords per word

def FN_BASE        : Nat := 0x00060000
def FN_BASE_WORD   : Nat := 0x0000C000  -- FN_BASE / 8
def FN_MAX         : Nat := 1024        -- 8 KiB

def CONST_BASE     : Nat := 0x00062000
def CONST_BASE_WORD : Nat := 0x0000C400 -- CONST_BASE / 8
def CONST_MAX      : Nat := 15360       -- 120 KiB

def SP_BASE        : Nat := 0x00080000
def SP_BASE_WORD   : Nat := 0x00010000
def SP_MAX_WORDS   : Nat := 1572864     -- 12 MiB

def CSP_BASE       : Nat := 0x00C80000
def CSP_BASE_WORD  : Nat := 0x00190000
def CSP_MAX_FRAMES : Nat := 262144      -- 4 MiB (2 words/frame)

def HEAP_BASE      : Nat := 0x01080000
def HEAP_BASE_WORD : Nat := 0x00210000
def HEAP_MAX_WORDS : Nat := 64946176    -- 495.5 MiB (to 0x20000000)

def spAddr  (i : Nat) : Word := BitVec.ofNat 64 (SP_BASE + 8 * i)
def cspAddr (i : Nat) : Word := BitVec.ofNat 64 (CSP_BASE + 16 * i)
def hpAddr  (i : Nat) : Word := BitVec.ofNat 64 (HEAP_BASE + 8 * i)
def bcWordAddr (i : Nat) : Word := BitVec.ofNat 64 (BC_BASE + 8 * i)
def fnAddr (i : Nat) : Word := BitVec.ofNat 64 (FN_BASE + 8 * i)
def constAddr (i : Nat) : Word := BitVec.ofNat 64 (CONST_BASE + 8 * i)

theorem wordIdx_ofNat_8 (a : Nat) (ha : a < RT_DATA_WORDS) :
    wordIdx (BitVec.ofNat 64 (8 * a)) = a := by
  unfold wordIdx RT_DATA_BYTES RT_DATA_WORDS at *
  simp only [BitVec.toNat_ofNat]
  omega

theorem wordIdx_add_8 (base idx : Nat) (halign : base % 8 = 0)
    (hbound : base + 8 * idx < RT_DATA_BYTES) :
    wordIdx (BitVec.ofNat 64 (base + 8 * idx)) = base / 8 + idx := by
  unfold wordIdx RT_DATA_BYTES at *
  simp only [BitVec.toNat_ofNat]
  omega

theorem memRead64_memWrite64 (m : MemTree) (a b v : Word) :
    memRead64 (memWrite64 m a v) b =
      if wordIdx b = wordIdx a then v else memRead64 m b := by
  unfold memRead64 memWrite64
  have ha : wordIdx a < 4 ^ 13 := by unfold wordIdx RT_DATA_BYTES; omega
  have hb : wordIdx b < 4 ^ 13 := by unfold wordIdx RT_DATA_BYTES; omega
  exact MemTree.getAt_setAt 13 m (wordIdx a) (wordIdx b) v ha hb

theorem memRead64_setAt_eq (m : MemTree) (i : Nat) (v : Word) (hi : i < RT_DATA_WORDS) :
    (m.setAt 13 i v).getAt 13 i = v := by
  have hi' : i < 4 ^ 13 := by unfold RT_DATA_WORDS at hi; omega
  rw [MemTree.getAt_setAt 13 m i i v hi' hi']; simp

theorem memRead64_setAt_ne (m : MemTree) (i j : Nat) (v : Word)
    (hi : i < RT_DATA_WORDS) (hj : j < RT_DATA_WORDS) (hne : j ≠ i) :
    (m.setAt 13 i v).getAt 13 j = m.getAt 13 j := by
  have hi' : i < 4 ^ 13 := by unfold RT_DATA_WORDS at hi; omega
  have hj' : j < 4 ^ 13 := by unfold RT_DATA_WORDS at hj; omega
  rw [MemTree.getAt_setAt 13 m i j v hi' hj', if_neg hne]

theorem evalInitWords_append (m : MemTree) (base : Nat) (ws1 ws2 : List Word) :
    evalInitWords m base (ws1 ++ ws2) =
      evalInitWords (evalInitWords m base ws1) (base + ws1.length) ws2 := by
  induction ws1 generalizing m base with
  | nil => simp [evalInitWords]
  | cons w tl ih =>
    simp only [List.cons_append, evalInitWords, List.length_cons]
    rw [ih, Nat.add_assoc, Nat.add_comm 1 tl.length]

theorem evalInitWords_getAt (m : MemTree) (base : Nat) (ws : List Word)
    (hEnd : base + ws.length ≤ RT_DATA_WORDS) (j : Nat) (hj : j < RT_DATA_WORDS) :
    (evalInitWords m base ws).getAt 13 j =
      if h : base ≤ j ∧ j < base + ws.length then ws[j - base]'(by omega)
      else m.getAt 13 j := by
  induction ws generalizing m base with
  | nil =>
    simp only [evalInitWords, List.length_nil, Nat.add_zero]
    rw [dif_neg (by omega)]
  | cons w tl ih =>
    simp only [evalInitWords, List.length_cons] at hEnd ⊢
    rw [ih (m.setAt 13 base w) (base + 1) (by omega)]
    by_cases h1 : base + 1 ≤ j ∧ j < base + 1 + tl.length
    · rw [dif_pos h1, dif_pos (by omega)]
      have hidx : j - base = (j - (base + 1)) + 1 := by omega
      simp [hidx]
    · rw [dif_neg h1]
      by_cases h0 : j = base
      · subst h0
        rw [dif_pos (by omega)]
        simpa using memRead64_setAt_eq m j w (by omega)
      · rw [dif_neg (by omega)]
        exact memRead64_setAt_ne m base j w (by omega) hj h0

/-- Emit `ws` into `MemTree` via a balanced binary tree of `Stmt.seq` over `≤ 32`-word
    `Stmt.initWords` leaves, keeping `Challenge`/`Solution` word proofs balanced and fast. -/
noncomputable def initWordsTree (fuel base : Nat) (ws : List Word) : Stmt :=
  match fuel with
  | 0 => .initWords base ws
  | f + 1 =>
    if ws.length ≤ 32 then .initWords base ws
    else
      let mid := ws.length / 2
      .seq (initWordsTree f base (ws.take mid))
           (initWordsTree f (base + mid) (ws.drop mid))

def initWordsChunked (base : Nat) (ws : List Word) : Stmt :=
  initWordsTree 16 base ws

theorem evalZero_initWordsTree (fuel base : Nat) (ws : List Word) (rs : MRegs) (m : MemTree) :
    evalZero (initWordsTree fuel base ws) rs m = (rs, evalInitWords m base ws, 0) := by
  induction fuel generalizing base ws rs m with
  | zero => rfl
  | succ f ih =>
    unfold initWordsTree
    split
    · rfl
    · simp only [evalZero]
      rw [ih base (ws.take (ws.length / 2)) rs m]
      dsimp only
      rw [ih (base + ws.length / 2) (ws.drop (ws.length / 2)) rs]
      have hcat : ws.take (ws.length / 2) ++ ws.drop (ws.length / 2) = ws := List.take_append_drop _ _
      rw [show base + ws.length / 2 = base + (ws.take (ws.length / 2)).length by rw [List.length_take]; omega,
          ← evalInitWords_append, hcat]

theorem evalZero_initWordsChunked (base : Nat) (ws : List Word) (rs : MRegs) (m : MemTree) :
    evalZero (initWordsChunked base ws) rs m = (rs, evalInitWords m base ws, 0) :=
  evalZero_initWordsTree 16 base ws rs m

theorem stmtCallsOk_initWordsTree (numFns fuel base : Nat) (ws : List Word)
    (hEnd : base + ws.length ≤ RT_DATA_WORDS) :
    stmtCallsOk numFns (initWordsTree fuel base ws) = true := by
  induction fuel generalizing base ws with
  | zero =>
    unfold initWordsTree stmtCallsOk
    exact decide_eq_true hEnd
  | succ f ih =>
    unfold initWordsTree
    split
    · unfold stmtCallsOk; exact decide_eq_true hEnd
    · unfold stmtCallsOk
      have h1 : base + (ws.take (ws.length / 2)).length ≤ RT_DATA_WORDS := by
        rw [List.length_take]; omega
      have h2 : (base + ws.length / 2) + (ws.drop (ws.length / 2)).length ≤ RT_DATA_WORDS := by
        rw [List.length_drop]; omega
      rw [ih _ _ h1, ih _ _ h2]; rfl

/-! ## Section 2: 16-Bit Fixed-Width Bytecode ISA -/

inductive FUnop where
  | lnot       -- 0: (w == 0) ? 1 : 0
  | bnot       -- 1: ~~~w
  | bswap32    -- 2: byte-swap low 32 bits
  | wireByte   -- 3: idx < wireLen ? wire[idx] : 0
  | wireLen    -- 4: wireLen (ignores operand)
  | toU8       -- 5: w &&& 0xFF
  | toU32      -- 6: w &&& 0xFFFFFFFF
  | tag        -- 7: ctor tag (w < HEAP_BASE ? w : mem64[w])

-- Kernel-reducible discriminator used by no-confusion proofs.
def FUnop.ctorIdx : FUnop → Nat
  | .lnot => 0 | .bnot => 1 | .bswap32 => 2 | .wireByte => 3
  | .wireLen => 4 | .toU8 => 5 | .toU32 => 6 | .tag => 7

def FUnop.code : FUnop → Nat
  | .lnot => 0 | .bnot => 1 | .bswap32 => 2 | .wireByte => 3
  | .wireLen => 4 | .toU8 => 5 | .toU32 => 6 | .tag => 7

inductive FBinop where
  | add   | sub   | mul   | divu  | remu
  | and   | or    | xor   | sll   | srl
  | eq    | ne    | ltu   | leu   | gtu   | geu
  | add32 | rotr32 | srl32 | sll32
  | lt    | ge

-- Kernel-reducible discriminator used by no-confusion proofs.
def FBinop.ctorIdx : FBinop → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .divu => 3
  | .remu => 4 | .and => 5 | .or => 6 | .xor => 7
  | .sll => 8 | .srl => 9 | .eq => 10 | .ne => 11
  | .ltu => 12 | .leu => 13 | .gtu => 14 | .geu => 15
  | .add32 => 16 | .rotr32 => 17 | .srl32 => 18 | .sll32 => 19
  | .lt => 20 | .ge => 21

def FBinop.code : FBinop → Nat
  | .add => 0   | .sub => 1    | .mul => 2    | .divu => 3  | .remu => 4
  | .and => 5   | .or => 6     | .xor => 7    | .sll => 8   | .srl => 9
  | .eq => 10   | .ne => 11    | .ltu => 12   | .leu => 13  | .gtu => 14 | .geu => 15
  | .add32 => 16 | .rotr32 => 17 | .srl32 => 18 | .sll32 => 19
  | .lt => 20   | .ge => 21

/-- 16-bit bytecode instruction (`op = hw >>> 11`, `arg = hw &&& 0x7FF`). -/
inductive VmInstr where
  | halt
  | lit       (v : Nat)
  | const     (idx : Nat)
  | constExt
  | local_    (idx : Nat)
  | slide     (n : Nat)
  | pop       (n : Nat)
  | unop      (code : Nat)
  | binop     (code : Nat)
  | jmpFwd    (off : Nat)
  | jzFwd     (off : Nat)
  | jmpExt
  | jzExt
  | ctor      (tag arity : Nat)
  | field     (idx : Nat)
  | call      (fnIdx : Nat)
  | ret
  | tailCall  (fnIdx : Nat)
  | mkClo     (capCount : Nat)
  | apply     (argc : Nat)
  | markHp
  | restoreHp (kind : Nat)
  | raw       (hw : Nat)

-- Kernel-reducible discriminator used by no-confusion proofs.
def VmInstr.ctorIdx : VmInstr → Nat
  | .halt => 0 | .lit .. => 1 | .const .. => 2 | .constExt => 3
  | .local_ .. => 4 | .slide .. => 5 | .pop .. => 6 | .unop .. => 7
  | .binop .. => 8 | .jmpFwd .. => 9 | .jzFwd .. => 10 | .jmpExt => 11
  | .jzExt => 12 | .ctor .. => 13 | .field .. => 14 | .call .. => 15
  | .ret => 16 | .tailCall .. => 17 | .mkClo .. => 18 | .apply .. => 19
  | .markHp => 20 | .restoreHp .. => 21 | .raw .. => 22

def encodeHalfword (op arg : Nat) : Nat := op * 2048 + arg

def VmInstr.encode : VmInstr → Nat
  | .halt          => encodeHalfword 0 0
  | .lit v         => encodeHalfword 1 v
  | .const i       => encodeHalfword 2 i
  | .constExt      => encodeHalfword 3 0
  | .local_ i      => encodeHalfword 4 i
  | .slide n       => encodeHalfword 5 n
  | .pop n         => encodeHalfword 6 n
  | .unop c        => encodeHalfword 7 c
  | .binop c       => encodeHalfword 8 c
  | .jmpFwd o      => encodeHalfword 9 o
  | .jzFwd o       => encodeHalfword 10 o
  | .jmpExt        => encodeHalfword 11 0
  | .jzExt         => encodeHalfword 12 0
  | .ctor t k      => encodeHalfword 13 (t * 16 + k)
  | .field i       => encodeHalfword 14 i
  | .call f        => encodeHalfword 15 f
  | .ret           => encodeHalfword 16 0
  | .tailCall f    => encodeHalfword 17 f
  | .mkClo k       => encodeHalfword 18 k
  | .apply a       => encodeHalfword 19 a
  | .markHp        => encodeHalfword 20 0
  | .restoreHp k   => encodeHalfword 21 k
  | .raw hw        => hw % 65536

def VmInstr.wf : VmInstr → Bool
  | .halt | .constExt | .jmpExt | .jzExt | .ret | .markHp => true
  | .lit v | .const v | .local_ v | .slide v | .pop v | .jmpFwd v | .jzFwd v => v < 2048
  | .unop c => c < 8
  | .binop c => c < 22
  | .ctor t k => t < 128 && 1 ≤ k && k ≤ 11
  | .field i => i < 16
  | .call f | .tailCall f => f < 1024
  | .mkClo k => k ≤ 4
  | .apply a => 1 ≤ a && a ≤ 2
  | .restoreHp k => k ≤ 1
  | .raw hw => hw < 65536

theorem VmInstr.encode_lt (i : VmInstr) (hwf : i.wf = true) : i.encode < 65536 := by
  cases i <;> simp [VmInstr.wf, VmInstr.encode, encodeHalfword, FN_MAX, decide_eq_true_eq] at hwf ⊢ <;> omega

/-- Pack 4 16-bit halfwords into one 64-bit little-endian `Word`. -/
def pack4 (a b c d : Nat) : Word :=
  BitVec.ofNat 64 (a + b * 2 ^ 16 + c * 2 ^ 32 + d * 2 ^ 48)

/-- Pack 4 16-bit bytecode halfwords per 64-bit little-endian `Word`. -/
noncomputable def packInstrs : List VmInstr → List Word
  | [] => []
  | [a] => [pack4 a.encode 0 0 0]
  | [a, b] => [pack4 a.encode b.encode 0 0]
  | [a, b, c] => [pack4 a.encode b.encode c.encode 0]
  | a :: b :: c :: d :: tl =>
    pack4 a.encode b.encode c.encode d.encode :: packInstrs tl

theorem packInstrs_length (code : List VmInstr) :
    (packInstrs code).length = (code.length + 3) / 4 := by
  match code with
  | [] => simp [packInstrs]
  | [_] => simp [packInstrs]
  | [_, _] => simp [packInstrs]
  | [_, _, _] => simp [packInstrs]
  | _ :: _ :: _ :: _ :: tl =>
    simp only [packInstrs, List.length_cons, packInstrs_length tl]; omega

def readHalfwordFromWord (w : Word) (lane : Nat) : Nat :=
  ((w >>> (16 * lane)) &&& 0xFFFF#64).toNat

private theorem pack4_lanes (P a b c d : Nat) (hP : 0 < P)
    (ha : a < P) (hb : b < P) (hc : c < P) (hd : d < P) :
    let v := a + b * P + c * (P * P) + d * (P * P * P)
    v < P * P * P * P ∧
    v % P = a ∧
    (v / P) % P = b ∧
    (v / (P * P)) % P = c ∧
    (v / (P * P * P)) % P = d := by
  have hP2 : 0 < P * P := Nat.mul_pos hP hP
  have hP3 : 0 < P * P * P := Nat.mul_pos hP2 hP
  have hlt2 : a + b * P < P * P := by
    have h1 : b + 1 ≤ P := hb
    calc a + b * P < P + b * P := Nat.add_lt_add_right ha _
      _ = (b + 1) * P := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ P * P := Nat.mul_le_mul_right P h1
  have hlt3 : a + b * P + c * (P * P) < P * P * P := by
    have h1 : c + 1 ≤ P := hc
    calc a + b * P + c * (P * P) < P * P + c * (P * P) := Nat.add_lt_add_right hlt2 _
      _ = (c + 1) * (P * P) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ P * (P * P) := Nat.mul_le_mul_right (P * P) h1
      _ = P * P * P := (Nat.mul_assoc P P P).symm
  have hlt4 : a + b * P + c * (P * P) + d * (P * P * P) < P * P * P * P := by
    have h1 : d + 1 ≤ P := hd
    calc a + b * P + c * (P * P) + d * (P * P * P)
        < P * P * P + d * (P * P * P) := Nat.add_lt_add_right hlt3 _
      _ = (d + 1) * (P * P * P) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ P * (P * P * P) := Nat.mul_le_mul_right (P * P * P) h1
      _ = P * P * P * P := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hdiv : ∀ (x y q : Nat), 0 < q → x < q → (x + y * q) / q = y := fun x y q hq hx => by
    rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hfac1 : a + b * P + c * (P * P) + d * (P * P * P) = a + (b + c * P + d * (P * P)) * P := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc c P P, Nat.mul_assoc d (P * P) P,
        ← Nat.add_assoc, ← Nat.add_assoc]
  have hfac1b : b + c * P + d * (P * P) = b + (c + d * P) * P := by
    rw [Nat.add_mul, Nat.mul_assoc d P P, ← Nat.add_assoc]
  have hfac2 : a + b * P + c * (P * P) + d * (P * P * P) = (a + b * P) + (c + d * P) * (P * P) := by
    rw [Nat.add_mul, Nat.mul_assoc d P (P * P), ← Nat.mul_assoc P P P, Nat.add_assoc]
  refine ⟨hlt4, ?_, ?_, ?_, ?_⟩
  · rw [hfac1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · rw [hfac1, hdiv _ _ _ hP ha, hfac1b, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [hfac2, hdiv _ _ _ hP2 hlt2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · rw [hdiv _ _ _ hP3 hlt3, Nat.mod_eq_of_lt hd]

theorem readHalfwordFromWord_pack4 (a b c d : Nat)
    (ha : a < 65536) (hb : b < 65536) (hc : c < 65536) (hd : d < 65536) :
    readHalfwordFromWord (pack4 a b c d) 0 = a ∧
    readHalfwordFromWord (pack4 a b c d) 1 = b ∧
    readHalfwordFromWord (pack4 a b c d) 2 = c ∧
    readHalfwordFromWord (pack4 a b c d) 3 = d := by
  have hp1 : (2 : Nat) ^ 16 = 65536 := rfl
  have hp2 : (2 : Nat) ^ 32 = 65536 * 65536 := rfl
  have hp3 : (2 : Nat) ^ 48 = 65536 * 65536 * 65536 := rfl
  have hp4 : (2 : Nat) ^ 64 = 65536 * 65536 * 65536 * 65536 := rfl
  have hand : ∀ x : Nat, x &&& 65535 = x % 65536 := fun x => by
    rw [show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨hlt, h0, h1, h2, h3⟩ := pack4_lanes 65536 a b c d (by decide) ha hb hc hd
  rw [← hp4, ← hp3, ← hp2, ← hp1] at hlt
  rw [← hp3, ← hp2, ← hp1] at h0 h1 h2 h3
  have hMod : (a + b * 2 ^ 16 + c * 2 ^ 32 + d * 2 ^ 48) % 2 ^ 64 =
      a + b * 2 ^ 16 + c * 2 ^ 32 + d * 2 ^ 48 := Nat.mod_eq_of_lt hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold readHalfwordFromWord pack4
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, hMod, show (0xFFFF#64 : Word).toNat = 65535 from rfl, hand,
      show 16 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, ← hp1]
    exact h0
  · unfold readHalfwordFromWord pack4
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, hMod, show (0xFFFF#64 : Word).toNat = 65535 from rfl, hand,
      show 16 * 1 = 16 from rfl, ← hp1]
    exact h1
  · unfold readHalfwordFromWord pack4
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, hMod, show (0xFFFF#64 : Word).toNat = 65535 from rfl, hand,
      show 16 * 2 = 32 from rfl, ← hp1]
    exact h2
  · unfold readHalfwordFromWord pack4
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, hMod, show (0xFFFF#64 : Word).toNat = 65535 from rfl, hand,
      show 16 * 3 = 48 from rfl, ← hp1]
    exact h3

theorem packInstrs_getElem (code : List VmInstr) (hwf : code.all VmInstr.wf = true)
    (pc : Nat) (hpc : pc < code.length) :
    readHalfwordFromWord ((packInstrs code)[pc / 4]'(by rw [packInstrs_length]; omega)) (pc % 4) =
      code[pc].encode := by
  match code with
  | [] => simp at hpc
  | [a] =>
    have hp0 : pc = 0 := by simp at hpc; omega
    subst hp0
    have ha := a.encode_lt (by simpa using hwf)
    exact (readHalfwordFromWord_pack4 a.encode 0 0 0 ha (by decide) (by decide) (by decide)).1
  | [a, b] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwf
    have ha := a.encode_lt hwf.1
    have hb := b.encode_lt hwf.2
    have h := readHalfwordFromWord_pack4 a.encode b.encode 0 0 ha hb (by decide) (by decide)
    match pc with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | _ + 2 => simp at hpc; omega
  | [a, b, c] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwf
    have ha := a.encode_lt hwf.1
    have hb := b.encode_lt hwf.2.1
    have hc := c.encode_lt hwf.2.2
    have h := readHalfwordFromWord_pack4 a.encode b.encode c.encode 0 ha hb hc (by decide)
    match pc with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | 2 => exact h.2.2.1
    | _ + 3 => simp at hpc; omega
  | a :: b :: c :: d :: tl =>
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    have ha := a.encode_lt hwf.1
    have hb := b.encode_lt hwf.2.1
    have hc := c.encode_lt hwf.2.2.1
    have hd := d.encode_lt hwf.2.2.2.1
    have h := readHalfwordFromWord_pack4 a.encode b.encode c.encode d.encode ha hb hc hd
    match pc with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | 2 => exact h.2.2.1
    | 3 => exact h.2.2.2
    | k + 4 =>
      have hdiv : (k + 4) / 4 = k / 4 + 1 := by omega
      have hmod : (k + 4) % 4 = k % 4 := by omega
      simp only [packInstrs, hdiv, hmod, List.getElem_cons_succ]
      exact packInstrs_getElem tl hwf.2.2.2.2 k (by simp at hpc; omega)
termination_by code.length

/-! ## Section 3: Pure Spec Semantics of VM Instructions (`vmStepSpec`) -/

def evalUnopWord (wire : List UInt8) (m : MemTree) (code : Nat) (a : Word) : Word :=
  match code with
  | 0 => if a == 0#64 then 1#64 else 0#64
  | 1 => a ^^^ 0xffffffffffffffff#64
  | 2 =>
    let b0 := (a >>> 24) &&& 0xFF#64
    let b1 := ((a >>> 16) &&& 0xFF#64) <<< 8
    let b2 := ((a >>> 8)  &&& 0xFF#64) <<< 16
    let b3 := (a &&& 0xFF#64) <<< 24
    b0 ||| b1 ||| b2 ||| b3
  | 3 =>
    if a.toNat < wire.length then
      BitVec.ofNat 64 (wire[a.toNat]?.getD 0).toNat
    else 0#64
  | 4 => BitVec.ofNat 64 wire.length
  | 5 => a &&& 0xFF#64
  | 6 => a &&& 0xFFFFFFFF#64
  | _ => if a.toNat < HEAP_BASE then a else memRead64 m a

def evalBinopWord (code : Nat) (a b : Word) : Word :=
  match code with
  | 0  => a + b
  | 1  => a - b
  | 2  => a * b
  | 3  => rvDivu64 a b
  | 4  => rvRemu64 a b
  | 5  => a &&& b
  | 6  => a ||| b
  | 7  => a ^^^ b
  | 8  => a <<< (b.toNat % 64)
  | 9  => BitVec.ushiftRight a (b.toNat % 64)
  | 10 => if a == b then 1#64 else 0#64
  | 11 => if a != b then 1#64 else 0#64
  | 12 => if BitVec.ult a b then 1#64 else 0#64
  | 13 => if !BitVec.ult b a then 1#64 else 0#64
  | 14 => if BitVec.ult b a then 1#64 else 0#64
  | 15 => if !BitVec.ult a b then 1#64 else 0#64
  | 16 => (a + b) &&& 0xFFFFFFFF#64
  | 17 =>
    let a32 := a &&& 0xFFFFFFFF#64
    let n := b &&& 31#64
    if n == 0#64 then a32
    else ((BitVec.ushiftRight a32 (n.toNat % 64)) ||| (a32 <<< ((32#64 - n).toNat % 64))) &&& 0xFFFFFFFF#64
  | 18 =>
    let a32 := a &&& 0xFFFFFFFF#64
    if BitVec.ult b 32#64 then BitVec.ushiftRight a32 (b.toNat % 64) else 0#64
  | 19 =>
    if BitVec.ult b 32#64 then (a <<< (b.toNat % 64)) &&& 0xFFFFFFFF#64 else 0#64
  | 20 => if BitVec.slt a b then 1#64 else 0#64
  | _  => if !BitVec.slt a b then 1#64 else 0#64

/-- Copy `k` 64-bit words at byte addresses `src + 8*i` to `dst + 8*i` for `i = 0 .. k-1`. -/
noncomputable def copyWordsSpec (m : MemTree) (dst src k : Nat) : MemTree :=
  let rec go (i : Nat) (cur : MemTree) : MemTree :=
    match i with
    | 0 => cur
    | i' + 1 =>
      let prev := go i' cur
      memWrite64 prev (BitVec.ofNat 64 (dst + 8 * i')) (memRead64 prev (BitVec.ofNat 64 (src + 8 * i')))
  go k m

theorem copyWordsSpec_zero (m : MemTree) (dst src : Nat) :
    copyWordsSpec m dst src 0 = m := rfl

theorem copyWordsSpec_succ (m : MemTree) (dst src k : Nat) :
    copyWordsSpec m dst src (k + 1) =
      let m' := copyWordsSpec m dst src k
      memWrite64 m' (BitVec.ofNat 64 (dst + 8 * k)) (memRead64 m' (BitVec.ofNat 64 (src + 8 * k))) := rfl

/-- Abstract VM state with `Nat` word/frame indices (zero BitVec wraparound inside CoreF proofs). -/
structure VmState where
  pc      : Nat
  sp      : Nat       -- stack word count (0 .. SP_MAX_WORDS)
  fp      : Nat       -- frame base word index (0 .. SP_MAX_WORDS)
  csp     : Nat       -- call-stack frame count (0 .. CSP_MAX_FRAMES)
  hp      : Nat       -- heap word count (0 .. HEAP_MAX_WORDS)
  running : Bool
  retVal  : Word
  mem     : MemTree

def packFnEntry (entryPc arity : Nat) : Word :=
  BitVec.ofNat 64 (entryPc * 65536 + arity)

def fnEntryPc (w : Word) : Nat := (w.toNat / 65536) % 65536
def fnEntryArity (w : Word) : Nat := w.toNat % 65536

theorem fnEntry_pack (entryPc arity : Nat) (hp : entryPc < 65536) (ha : arity < 65536) :
    fnEntryPc (packFnEntry entryPc arity) = entryPc ∧
    fnEntryArity (packFnEntry entryPc arity) = arity := by
  unfold fnEntryPc fnEntryArity packFnEntry
  simp only [BitVec.toNat_ofNat]
  omega

/-- Pure single-step VM transition on `VmState`, reading bytecode from `code`,
    fn table from `fnTable`, constants from `consts`, and wire bytes from `wire`. -/
def vmStepSpec (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st : VmState) : VmState :=
  if !st.running then st
  else
    let hw := (code[st.pc]?.getD .halt).encode
    let op := hw / 2048
    let arg := hw % 2048
    match op with
    | 0 => -- HALT
      let v := memRead64 st.mem (spAddr (st.sp - 1))
      { st with sp := st.sp - 1, running := false, retVal := v }
    | 1 => -- LIT
      let m' := memWrite64 st.mem (spAddr st.sp) (BitVec.ofNat 64 arg)
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := m' }
    | 2 => -- CONST
      let v := consts[arg]?.getD 0#64
      let m' := memWrite64 st.mem (spAddr st.sp) v
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := m' }
    | 3 => -- CONST_EXT
      let idx := (code[st.pc + 1]?.getD (.raw 0)).encode
      let v := consts[idx]?.getD 0#64
      let m' := memWrite64 st.mem (spAddr st.sp) v
      { st with pc := st.pc + 2, sp := st.sp + 1, mem := m' }
    | 4 => -- LOCAL
      let v := memRead64 st.mem (spAddr (st.fp + arg))
      let m' := memWrite64 st.mem (spAddr st.sp) v
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := m' }
    | 5 => -- SLIDE n
      let v := memRead64 st.mem (spAddr (st.sp - 1))
      let nsp := st.sp - arg
      let m' := memWrite64 st.mem (spAddr (nsp - 1)) v
      { st with pc := st.pc + 1, sp := nsp, mem := m' }
    | 6 => -- POP n
      { st with pc := st.pc + 1, sp := st.sp - arg }
    | 7 => -- UNOP
      let a := memRead64 st.mem (spAddr (st.sp - 1))
      let res := evalUnopWord wire st.mem arg a
      let m' := memWrite64 st.mem (spAddr (st.sp - 1)) res
      { st with pc := st.pc + 1, mem := m' }
    | 8 => -- BINOP
      let b := memRead64 st.mem (spAddr (st.sp - 1))
      let a := memRead64 st.mem (spAddr (st.sp - 2))
      let res := evalBinopWord arg a b
      let m' := memWrite64 st.mem (spAddr (st.sp - 2)) res
      { st with pc := st.pc + 1, sp := st.sp - 1, mem := m' }
    | 9 => -- JMP_FWD
      { st with pc := st.pc + 1 + arg }
    | 10 => -- JZ_FWD
      let v := memRead64 st.mem (spAddr (st.sp - 1))
      let npc := if v == 0#64 then st.pc + 1 + arg else st.pc + 1
      { st with pc := npc, sp := st.sp - 1 }
    | 11 => -- JMP_EXT
      let target := (code[st.pc + 1]?.getD (.raw 0)).encode
      { st with pc := target }
    | 12 => -- JZ_EXT
      let v := memRead64 st.mem (spAddr (st.sp - 1))
      let target := (code[st.pc + 1]?.getD (.raw 0)).encode
      let npc := if v == 0#64 then target else st.pc + 2
      { st with pc := npc, sp := st.sp - 1 }
    | 13 => -- CTOR (tag = arg / 16, k = arg % 16)
      let tag := arg / 16
      let k := arg % 16
      let base := st.sp - k
      let m1 := memWrite64 st.mem (hpAddr st.hp) (BitVec.ofNat 64 tag)
      let m2 := copyWordsSpec m1 (HEAP_BASE + 8 * (st.hp + 1)) (SP_BASE + 8 * base) k
      let m3 := memWrite64 m2 (spAddr base) (hpAddr st.hp)
      { st with pc := st.pc + 1, sp := base + 1, hp := st.hp + k + 1, mem := m3 }
    | 14 => -- FIELD i
      let p := memRead64 st.mem (spAddr (st.sp - 1))
      let v := memRead64 st.mem (p + BitVec.ofNat 64 (8 * (arg + 1)))
      let m' := memWrite64 st.mem (spAddr (st.sp - 1)) v
      { st with pc := st.pc + 1, mem := m' }
    | 15 => -- CALL fnIdx
      let ent := fnTable[arg]?.getD 0#64
      let entryPc := fnEntryPc ent
      let arity := fnEntryArity ent
      let m1 := memWrite64 st.mem (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
      let m2 := memWrite64 m1 (cspAddr st.csp + 8#64) (spAddr st.fp)
      { st with pc := entryPc, fp := st.sp - arity, csp := st.csp + 1, mem := m2 }
    | 16 => -- RET
      let res := memRead64 st.mem (spAddr (st.sp - 1))
      let m1 := memWrite64 st.mem (spAddr st.fp) res
      let savedPc := (memRead64 m1 (cspAddr (st.csp - 1))).toNat
      let savedFpByte := (memRead64 m1 (cspAddr (st.csp - 1) + 8#64)).toNat
      { st with pc := savedPc, sp := st.fp + 1, fp := (savedFpByte - SP_BASE) / 8,
                csp := st.csp - 1, mem := m1 }
    | 17 => -- TAIL_CALL fnIdx
      let ent := fnTable[arg]?.getD 0#64
      let entryPc := fnEntryPc ent
      let arity := fnEntryArity ent
      let src := st.sp - arity
      let m1 := copyWordsSpec st.mem (SP_BASE + 8 * st.fp) (SP_BASE + 8 * src) arity
      { st with pc := entryPc, sp := st.fp + arity, mem := m1 }
    | 18 => -- MK_CLO capCount (stack: [..., fnIdx, cap_0..cap_{k-1}])
      let k := arg
      let base := st.sp - (k + 1)
      let fnIdxW := memRead64 st.mem (spAddr base)
      let m1 := memWrite64 st.mem (hpAddr st.hp) fnIdxW
      let m2 := memWrite64 m1 (hpAddr (st.hp + 1)) (BitVec.ofNat 64 k)
      let m3 := copyWordsSpec m2 (HEAP_BASE + 8 * (st.hp + 2)) (SP_BASE + 8 * (base + 1)) k
      let m4 := memWrite64 m3 (spAddr base) (hpAddr st.hp)
      { st with pc := st.pc + 1, sp := base + 1, hp := st.hp + k + 2, mem := m4 }
    | 19 => -- APPLY argc (1 or 2; stack: [..., clo, a_0 (, a_1)])
      let argc := arg
      let newFp := st.sp - (argc + 1)
      let clo := memRead64 st.mem (spAddr newFp)
      let a0 := memRead64 st.mem (spAddr (newFp + 1))
      let a1 := memRead64 st.mem (spAddr (newFp + 2))
      let fnIdx := (memRead64 st.mem clo).toNat
      let capCnt := (memRead64 st.mem (clo + 8#64)).toNat
      let ent := fnTable[fnIdx]?.getD 0#64
      let entryPc := fnEntryPc ent
      let m1 := memWrite64 st.mem (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
      let m2 := memWrite64 m1 (cspAddr st.csp + 8#64) (spAddr st.fp)
      let m3 := copyWordsSpec m2 (SP_BASE + 8 * newFp) (clo.toNat + 16) capCnt
      let m4 := memWrite64 m3 (spAddr (newFp + capCnt)) a0
      let m5 := if argc == 2 then memWrite64 m4 (spAddr (newFp + capCnt + 1)) a1 else m4
      { st with pc := entryPc, sp := newFp + capCnt + argc, fp := newFp,
                csp := st.csp + 1, mem := m5 }
    | 20 => -- MARK_HP
      let m' := memWrite64 st.mem (spAddr st.sp) (hpAddr st.hp)
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := m' }
    | _ => -- RESTORE_HP (arg = 0: word, arg = 1: digest)
      let val := memRead64 st.mem (spAddr (st.sp - 1))
      let savedHpByte := (memRead64 st.mem (spAddr (st.sp - 2))).toNat
      let savedHp := (savedHpByte - HEAP_BASE) / 8
      if arg == 0 then
        let m1 := memWrite64 st.mem (spAddr (st.sp - 2)) val
        { st with pc := st.pc + 1, sp := st.sp - 1, hp := savedHp, mem := m1 }
      else
        let w0 := memRead64 st.mem (val + 8#64)
        let p1 := memRead64 st.mem (val + 16#64)
        let w1 := memRead64 st.mem (p1 + 8#64)
        let p2 := memRead64 st.mem (p1 + 16#64)
        let w2 := memRead64 st.mem (p2 + 8#64)
        let w3 := memRead64 st.mem (p2 + 16#64)
        let m1 := memWrite64 st.mem (hpAddr savedHp) 0#64
        let m2 := memWrite64 m1 (hpAddr (savedHp + 1)) w2
        let m3 := memWrite64 m2 (hpAddr (savedHp + 2)) w3
        let m4 := memWrite64 m3 (hpAddr (savedHp + 3)) 0#64
        let m5 := memWrite64 m4 (hpAddr (savedHp + 4)) w1
        let m6 := memWrite64 m5 (hpAddr (savedHp + 5)) (hpAddr savedHp)
        let m7 := memWrite64 m6 (hpAddr (savedHp + 6)) 0#64
        let m8 := memWrite64 m7 (hpAddr (savedHp + 7)) w0
        let m9 := memWrite64 m8 (hpAddr (savedHp + 8)) (hpAddr (savedHp + 3))
        let m10 := memWrite64 m9 (spAddr (st.sp - 2)) (hpAddr (savedHp + 6))
        { st with pc := st.pc + 1, sp := st.sp - 1, hp := savedHp + 9, mem := m10 }

noncomputable def vmRun (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word) :
    Nat → VmState → VmState
  | 0, st => st
  | n + 1, st => vmRun wire code fnTable consts n (vmStepSpec wire code fnTable consts st)

theorem vmRun_add (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (a b : Nat) (st : VmState) :
    vmRun wire code fnTable consts (a + b) st =
      vmRun wire code fnTable consts b (vmRun wire code fnTable consts a st) := by
  induction a generalizing st with
  | zero => simp [vmRun]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [vmRun]; exact ih _

/-! ## Section 4: Loop-Free `MiniImp` Bytecode Interpreter (`vmStep`) & Refinement -/

/-- Helper to chain a list of statements sequentially. -/
noncomputable def seqL : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqL ss)

theorem evalZero_snd_snd (s : Stmt) (rs : MRegs) (m : MemTree) :
    (evalZero s rs m).2.2 = 0 := by
  induction s generalizing rs m with
  | seq s1 s2 ih1 ih2 => simp only [evalZero]; exact ih2 _ _
  | ite op a b sT sE ihT ihE =>
    simp only [evalZero]; split
    · exact ihT _ _
    · exact ihE _ _
  | _ => rfl

theorem evalZero_seqL_cons (s : Stmt) (ss : List Stmt) (rs : MRegs) (m : MemTree) :
    evalZero (seqL (s :: ss)) rs m =
      let (rs1, m1, _) := evalZero s rs m
      evalZero (seqL ss) rs1 m1 := by
  cases ss with
  | nil =>
    simp only [seqL, evalZero]
    have h0 := evalZero_snd_snd s rs m
    cases h : evalZero s rs m with
    | mk r1 p1 => cases p1 with | mk m1 n1 => simp [h] at h0; subst h0; rfl
  | cons s2 tl => rfl

/-- Balanced binary dispatch on `reg` in `[lo, lo + cases.length)` using `tmp` (`tmp ≠ reg`). -/
noncomputable def switchOp (reg tmp : MReg) (lo : Nat) (cases : List Stmt) : Stmt :=
  let rec go (fuel lo : Nat) (cs : List Stmt) : Stmt :=
    match fuel, cs with
    | _, [] => .skip
    | _, [c] => c
    | 0, c :: _ => c
    | f + 1, cs =>
      let mid := cs.length / 2
      .seq (.movImm tmp (BitVec.ofNat 64 (lo + mid)))
        (.ite .ltu reg tmp (go f lo (cs.take mid)) (go f (lo + mid) (cs.drop mid)))
  go 10 lo cases

theorem evalZero_switchOp_go (reg tmp : MReg) (hne : tmp ≠ reg) (fuel lo : Nat) (cs : List Stmt)
    (hfuel : cs.length ≤ 2 ^ fuel) (rs : MRegs) (m : MemTree) (k : Nat) (hk : k < cs.length)
    (hreg : rs.get reg = BitVec.ofNat 64 (lo + k)) (hbound : lo + cs.length < 2 ^ 64)
    (P : MRegs × MemTree × Nat → Prop)
    (hCase : ∀ rs', (∀ r, r ≠ tmp → rs'.get r = rs.get r) → P (evalZero cs[k] rs' m)) :
    P (evalZero (switchOp.go reg tmp fuel lo cs) rs m) := by
  induction fuel generalizing lo cs rs k with
  | zero =>
    cases cs with
    | nil => simp at hk
    | cons c tl =>
      simp only [List.length_cons, Nat.pow_zero] at hfuel hk
      have hk0 : k = 0 := by omega
      subst hk0
      cases tl with
      | nil => exact hCase rs (fun _ _ => rfl)
      | cons _ _ => simp at hfuel
  | succ f ih =>
    match cs with
    | [] => simp at hk
    | [c] =>
      simp only [List.length_cons, List.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst hk0; exact hCase rs (fun _ _ => rfl)
    | c1 :: c2 :: tl =>
      let cs' := c1 :: c2 :: tl
      have hcs' : (c1 :: c2 :: tl).length = cs'.length := rfl
      have hlen : cs'.length = tl.length + 2 := rfl
      have hmidPos : 0 < cs'.length / 2 := by omega
      have hmidLt : cs'.length / 2 < cs'.length := by omega
      have hTakeLen : (cs'.take (cs'.length / 2)).length = cs'.length / 2 := by
        rw [List.length_take]; omega
      have hDropLen : (cs'.drop (cs'.length / 2)).length = cs'.length - cs'.length / 2 := by
        rw [List.length_drop]
      have hPow : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by rw [Nat.pow_succ]; omega
      rw [hcs'] at hfuel hk hbound
      unfold switchOp.go
      simp only [evalZero, evalCmpOp, MRegs.get_set_same, MRegs.get_set_ne _ _ _ _ hne.symm, hreg]
      have hUlt : BitVec.ult (BitVec.ofNat 64 (lo + k)) (BitVec.ofNat 64 (lo + cs'.length / 2)) =
          decide (k < cs'.length / 2) := by
        unfold BitVec.ult
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        by_cases h : k < cs'.length / 2 <;> simp [h] <;> omega
      rw [hUlt]
      by_cases hlt : k < cs'.length / 2
      · rw [decide_eq_true hlt]; simp only [↓reduceIte]
        apply ih lo (cs'.take (cs'.length / 2)) (by rw [hTakeLen]; omega)
          (rs.set tmp (BitVec.ofNat 64 (lo + cs'.length / 2))) k (by rw [hTakeLen]; omega)
          (by rw [MRegs.get_set_ne _ _ _ _ hne.symm]; exact hreg) (by rw [hTakeLen]; omega)
        intro rs' hrs'
        have hget : (cs'.take (cs'.length / 2))[k]'(by rw [hTakeLen]; omega) = cs'[k] := List.getElem_take
        rw [hget]
        exact hCase rs' (fun r hr => (hrs' r hr).trans (MRegs.get_set_ne rs tmp r _ hr))
      · rw [decide_eq_false hlt]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih (lo + cs'.length / 2) (cs'.drop (cs'.length / 2)) (by rw [hDropLen]; omega)
          (rs.set tmp (BitVec.ofNat 64 (lo + cs'.length / 2))) (k - cs'.length / 2) (by rw [hDropLen]; omega)
          (by rw [MRegs.get_set_ne _ _ _ _ hne.symm, hreg]; congr 1; omega) (by rw [hDropLen]; omega)
        intro rs' hrs'
        have hget : (cs'.drop (cs'.length / 2))[k - cs'.length / 2]'(by rw [hDropLen]; omega) = cs'[k] := by
          rw [List.getElem_drop]; congr 1; omega
        rw [hget]
        exact hCase rs' (fun r hr => (hrs' r hr).trans (MRegs.get_set_ne rs tmp r _ hr))

theorem evalZero_switchOp (reg tmp : MReg) (hne : tmp ≠ reg) (lo : Nat) (cs : List Stmt)
    (hlen : cs.length ≤ 1024) (rs : MRegs) (m : MemTree) (k : Nat) (hk : k < cs.length)
    (hreg : rs.get reg = BitVec.ofNat 64 (lo + k)) (hbound : lo + cs.length < 2 ^ 64)
    (P : MRegs × MemTree × Nat → Prop)
    (hCase : ∀ rs', (∀ r, r ≠ tmp → rs'.get r = rs.get r) → P (evalZero cs[k] rs' m)) :
    P (evalZero (switchOp reg tmp lo cs) rs m) :=
  evalZero_switchOp_go reg tmp hne 10 lo cs (by omega) rs m k hk hreg hbound P hCase

/-- Unrolled loop-free copy of `cntReg ≤ maxK` 64-bit words from `srcReg` to `dstReg`. -/
noncomputable def copyWordsUnrolled (maxK : Nat) (dstReg srcReg cntReg tmpIdx tmpA tmpV : MReg) : Stmt :=
  match maxK with
  | 0 => .skip
  | i + 1 =>
    .seq (copyWordsUnrolled i dstReg srcReg cntReg tmpIdx tmpA tmpV)
      (.seq (.movImm tmpIdx (BitVec.ofNat 64 i))
        (.ite .ltu tmpIdx cntReg
          (.seq (.addImm tmpA srcReg (BitVec.ofNat 12 (8 * i)))
            (.seq (.load64 tmpV tmpA)
              (.seq (.addImm tmpA dstReg (BitVec.ofNat 12 (8 * i)))
                (.store64 tmpA tmpV))))
          .skip))

private theorem evalZero_copyWordsUnrolled_gen (k : Nat) (hk : k ≤ 16)
    (dstReg srcReg cntReg tmpIdx tmpA tmpV : MReg)
    (hd1 : dstReg ≠ tmpIdx) (hd2 : dstReg ≠ tmpA) (hd3 : dstReg ≠ tmpV)
    (hs1 : srcReg ≠ tmpIdx) (hs2 : srcReg ≠ tmpA) (hs3 : srcReg ≠ tmpV)
    (hc1 : cntReg ≠ tmpIdx) (hc2 : cntReg ≠ tmpA) (hc3 : cntReg ≠ tmpV)
    (hta : tmpA ≠ tmpV)
    (dstVal srcVal cnt : Nat)
    (hdstB : dstVal + 8 * k < 2 ^ 64) (hsrcB : srcVal + 8 * k < 2 ^ 64)
    (hcntB : cnt < 2 ^ 64)
    (rs : MRegs) (m : MemTree)
    (hdst : rs.get dstReg = BitVec.ofNat 64 dstVal)
    (hsrc : rs.get srcReg = BitVec.ofNat 64 srcVal)
    (hcntR : rs.get cntReg = BitVec.ofNat 64 cnt) :
    ∃ rs',
      evalZero (copyWordsUnrolled k dstReg srcReg cntReg tmpIdx tmpA tmpV) rs m =
        (rs', copyWordsSpec m dstVal srcVal (min k cnt), 0) ∧
      ∀ r, r ≠ tmpIdx → r ≠ tmpA → r ≠ tmpV → rs'.get r = rs.get r := by
  induction k with
  | zero =>
    exact ⟨rs, by simp [copyWordsUnrolled, evalZero, copyWordsSpec, copyWordsSpec.go], fun _ _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨rs1, hev1, hpres1⟩ := ih (by omega) (by omega) (by omega)
    have hse : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hmsb : (BitVec.ofNat 12 (8 * i)).msb = false := by
        rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_false (by omega)
      simp [hmsb, Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 12), Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 64)]
    have hUlt : BitVec.ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 cnt) = decide (i < cnt) := by
      unfold BitVec.ult; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcntB]
    by_cases hlt : i < cnt
    · have hmin1 : min i cnt = i := Nat.min_eq_left (by omega)
      have hmin2 : min (i + 1) cnt = i + 1 := Nat.min_eq_left (by omega)
      rw [hmin1] at hev1
      rw [hmin2, copyWordsSpec_succ]
      let m1 := copyWordsSpec m dstVal srcVal i
      let rs2 := rs1.set tmpIdx (BitVec.ofNat 64 i)
      let rs3 := rs2.set tmpA (BitVec.ofNat 64 (srcVal + 8 * i))
      let rs4 := rs3.set tmpV (memRead64 m1 (BitVec.ofNat 64 (srcVal + 8 * i)))
      let rs5 := rs4.set tmpA (BitVec.ofNat 64 (dstVal + 8 * i))
      refine ⟨rs5, ?_, fun r h1 h2 h3 => by
        simp only [rs5, rs4, rs3, rs2]
        rw [MRegs.get_set_ne _ _ _ _ h2, MRegs.get_set_ne _ _ _ _ h3,
            MRegs.get_set_ne _ _ _ _ h2, MRegs.get_set_ne _ _ _ _ h1]
        exact hpres1 r h1 h2 h3⟩
      have haddS : BitVec.ofNat 64 srcVal + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (srcVal + 8 * i) :=
        (BitVec.ofNat_add srcVal (8 * i)).symm
      have haddD : BitVec.ofNat 64 dstVal + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (dstVal + 8 * i) :=
        (BitVec.ofNat_add dstVal (8 * i)).symm
      unfold copyWordsUnrolled
      simp only [evalZero, hev1, evalCmpOp, MRegs.get_set_same,
        MRegs.get_set_ne _ _ _ _ hc1, hpres1 cntReg hc1 hc2 hc3, hcntR, hUlt, decide_eq_true hlt,
        ↓reduceIte, hse,
        MRegs.get_set_ne _ _ _ _ hs1, hpres1 srcReg hs1 hs2 hs3, hsrc, haddS,
        MRegs.get_set_ne _ _ _ _ hd3, MRegs.get_set_ne _ _ _ _ hd2,
        MRegs.get_set_ne _ _ _ _ hd1, hpres1 dstReg hd1 hd2 hd3, hdst, haddD,
        MRegs.get_set_ne _ _ _ _ hta.symm]
      rfl
    · have hmin1 : min i cnt = cnt := Nat.min_eq_right (by omega)
      have hmin2 : min (i + 1) cnt = cnt := Nat.min_eq_right (by omega)
      rw [hmin1] at hev1; rw [hmin2]
      refine ⟨rs1.set tmpIdx (BitVec.ofNat 64 i), ?_, fun r h1 h2 h3 => by
        rw [MRegs.get_set_ne _ _ _ _ h1]; exact hpres1 r h1 h2 h3⟩
      unfold copyWordsUnrolled
      simp only [evalZero, hev1, evalCmpOp, MRegs.get_set_same,
        MRegs.get_set_ne _ _ _ _ hc1, hpres1 cntReg hc1 hc2 hc3, hcntR, hUlt, decide_eq_false hlt,
        Bool.false_eq_true, ↓reduceIte]

theorem evalZero_copyWordsUnrolled (maxK : Nat) (hmax : maxK ≤ 16)
    (dstReg srcReg cntReg tmpIdx tmpA tmpV : MReg)
    (hd1 : dstReg ≠ tmpIdx) (hd2 : dstReg ≠ tmpA) (hd3 : dstReg ≠ tmpV)
    (hs1 : srcReg ≠ tmpIdx) (hs2 : srcReg ≠ tmpA) (hs3 : srcReg ≠ tmpV)
    (hc1 : cntReg ≠ tmpIdx) (hc2 : cntReg ≠ tmpA) (hc3 : cntReg ≠ tmpV)
    (hta : tmpA ≠ tmpV)
    (dstVal srcVal cnt : Nat) (hcnt : cnt ≤ maxK)
    (hdstB : dstVal + 8 * maxK < 2 ^ 64) (hsrcB : srcVal + 8 * maxK < 2 ^ 64)
    (rs : MRegs) (m : MemTree)
    (hdst : rs.get dstReg = BitVec.ofNat 64 dstVal)
    (hsrc : rs.get srcReg = BitVec.ofNat 64 srcVal)
    (hcntR : rs.get cntReg = BitVec.ofNat 64 cnt) :
    ∃ rs',
      evalZero (copyWordsUnrolled maxK dstReg srcReg cntReg tmpIdx tmpA tmpV) rs m =
        (rs', copyWordsSpec m dstVal srcVal cnt, 0) ∧
      ∀ r, r ≠ tmpIdx → r ≠ tmpA → r ≠ tmpV → rs'.get r = rs.get r := by
  have h := evalZero_copyWordsUnrolled_gen maxK hmax dstReg srcReg cntReg tmpIdx tmpA tmpV
    hd1 hd2 hd3 hs1 hs2 hs3 hc1 hc2 hc3 hta dstVal srcVal cnt hdstB hsrcB (by omega) rs m hdst hsrc hcntR
  rwa [Nat.min_eq_right hcnt] at h

/-- Fetch the 16-bit bytecode halfword at `pcReg` into `dstReg`, using `tmpA`, `tmpB`. -/
def readHalfwordStmt (pcReg dstReg tmpA tmpB : MReg) : Stmt :=
  seqL [
    .movImm tmpA 2#64,
    .binop .srl tmpB pcReg tmpA,
    .movImm tmpA 3#64,
    .binop .sll tmpB tmpB tmpA,
    .movImm tmpA (BitVec.ofNat 64 BC_BASE),
    .binop .add tmpA tmpA tmpB,
    .load64 dstReg tmpA,
    .movImm tmpA 3#64,
    .binop .and tmpB pcReg tmpA,
    .movImm tmpA 4#64,
    .binop .sll tmpB tmpB tmpA,
    .binop .srl dstReg dstReg tmpB,
    .movImm tmpA 0xFFFF#64,
    .binop .and dstReg dstReg tmpA
  ]

theorem evalZero_readHalfwordStmt (pcReg dstReg tmpA tmpB : MReg)
    (h1 : pcReg ≠ dstReg) (h2 : pcReg ≠ tmpA) (h3 : pcReg ≠ tmpB)
    (h4 : dstReg ≠ tmpA) (h5 : dstReg ≠ tmpB) (h6 : tmpA ≠ tmpB)
    (pc : Nat) (hpc : pc < BC_MAX_OPS) (rs : MRegs) (m : MemTree)
    (hpcr : rs.get pcReg = BitVec.ofNat 64 pc) :
    ∃ rs',
      evalZero (readHalfwordStmt pcReg dstReg tmpA tmpB) rs m = (rs', m, 0) ∧
      rs'.get dstReg = BitVec.ofNat 64 (readHalfwordFromWord (memRead64 m (bcWordAddr (pc / 4))) (pc % 4)) ∧
      ∀ r, r ≠ dstReg → r ≠ tmpA → r ≠ tmpB → rs'.get r = rs.get r := by
  have hdiv : BitVec.ushiftRight (BitVec.ofNat 64 pc) 2 = BitVec.ofNat 64 (pc / 4) := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 pc) >>> 2).toNat = (BitVec.ofNat 64 (pc / 4)).toNat
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    unfold BC_MAX_OPS at hpc; omega
  have hmul8 : BitVec.ofNat 64 (pc / 4) <<< 3 = BitVec.ofNat 64 (8 * (pc / 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    unfold BC_MAX_OPS at hpc; omega
  have hmod : BitVec.ofNat 64 pc &&& 3#64 = BitVec.ofNat 64 (pc % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (3 : Nat) % 2 ^ 64 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold BC_MAX_OPS at hpc; omega
  have hsh16 : BitVec.ofNat 64 (pc % 4) <<< 4 = BitVec.ofNat 64 (16 * (pc % 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hmod64 : (BitVec.ofNat 64 (16 * (pc % 4))).toNat % 64 = 16 * (pc % 4) := by
    simp only [BitVec.toNat_ofNat]; omega
  unfold readHalfwordStmt
  simp only [seqL, evalZero, evalBinOp, MRegs.get_set_same,
    MRegs.get_set_ne _ _ _ _ h1, MRegs.get_set_ne _ _ _ _ h2, MRegs.get_set_ne _ _ _ _ h3,
    MRegs.get_set_ne _ _ _ _ h4, MRegs.get_set_ne _ _ _ _ h5, MRegs.get_set_ne _ _ _ _ h6,
    MRegs.get_set_ne _ _ _ _ h1.symm, MRegs.get_set_ne _ _ _ _ h2.symm, MRegs.get_set_ne _ _ _ _ h3.symm,
    MRegs.get_set_ne _ _ _ _ h4.symm, MRegs.get_set_ne _ _ _ _ h5.symm, MRegs.get_set_ne _ _ _ _ h6.symm,
    hpcr, show (2#64 : Word).toNat % 64 = 2 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
    show (4#64 : Word).toNat % 64 = 4 from rfl, hdiv, hmul8, hmod, hsh16, hmod64,
    ← BitVec.ofNat_add]
  refine ⟨_, rfl, ?_, fun r hd ha hb => by
    simp only [MRegs.get_set_ne _ _ _ _ hd, MRegs.get_set_ne _ _ _ _ ha, MRegs.get_set_ne _ _ _ _ hb]⟩
  rw [MRegs.get_set_same]
  unfold readHalfwordFromWord bcWordAddr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

/-- 8 unary op cases: operand in `r9`, result in `r9`, scratch `r0, r1, r7, r10, r11, r13`. -/
def unopCases : List Stmt := [
  -- 0: lnot
  seqL [.movImm .r10 1#64, .binop .sltu .r9 .r9 .r10],
  -- 1: bnot
  seqL [.movImm .r10 0xffffffffffffffff#64, .binop .xor .r9 .r9 .r10],
  -- 2: bswap32
  seqL [
    .movImm .r10 0xFF#64,
    .movImm .r11 24#64, .binop .srl .r7 .r9 .r11, .binop .and .r7 .r7 .r10,
    .movImm .r11 16#64, .binop .srl .r13 .r9 .r11, .binop .and .r13 .r13 .r10,
    .movImm .r11 8#64,  .binop .sll .r13 .r13 .r11, .binop .or .r7 .r7 .r13,
    .binop .srl .r13 .r9 .r11, .binop .and .r13 .r13 .r10,
    .movImm .r11 16#64, .binop .sll .r13 .r13 .r11, .binop .or .r7 .r7 .r13,
    .binop .and .r13 .r9 .r10,
    .movImm .r11 24#64, .binop .sll .r13 .r13 .r11, .binop .or .r9 .r7 .r13
  ],
  -- 3: wireByte
  .ite .ltu .r9 .r12 (.load8 .r9 .r9) (.mov .r9 .r14),
  -- 4: wireLen
  .mov .r9 .r12,
  -- 5: toU8
  seqL [.movImm .r10 0xFF#64, .binop .and .r9 .r9 .r10],
  -- 6: toU32
  seqL [.movImm .r10 0xFFFFFFFF#64, .binop .and .r9 .r9 .r10],
  -- 7: tag
  seqL [.movImm .r10 (BitVec.ofNat 64 HEAP_BASE), .ite .ltu .r9 .r10 .skip (.load64 .r9 .r9)]
]

/-- 22 binary op cases: operands `a` in `r9`, `b` in `r10`, result in `r9`, scratch `r0, r1, r7, r11, r13`. -/
def binopCases : List Stmt := [
  .binop .add .r9 .r9 .r10,   -- 0
  .binop .sub .r9 .r9 .r10,   -- 1
  .binop .mul .r9 .r9 .r10,   -- 2
  .binop .divu .r9 .r9 .r10,  -- 3
  .binop .remu .r9 .r9 .r10,  -- 4
  .binop .and .r9 .r9 .r10,   -- 5
  .binop .or  .r9 .r9 .r10,   -- 6
  .binop .xor .r9 .r9 .r10,   -- 7
  .binop .sll .r9 .r9 .r10,   -- 8
  .binop .srl .r9 .r9 .r10,   -- 9
  seqL [.binop .xor .r9 .r9 .r10, .movImm .r11 1#64, .binop .sltu .r9 .r9 .r11],  -- 10: eq
  seqL [.binop .xor .r9 .r9 .r10, .binop .sltu .r9 .r14 .r9],                     -- 11: ne
  .binop .sltu .r9 .r9 .r10,                                                      -- 12: ltu
  seqL [.binop .sltu .r9 .r10 .r9, .movImm .r11 1#64, .binop .sub .r9 .r11 .r9],  -- 13: leu
  .binop .sltu .r9 .r10 .r9,                                                      -- 14: gtu
  seqL [.binop .sltu .r9 .r9 .r10, .movImm .r11 1#64, .binop .sub .r9 .r11 .r9],  -- 15: geu
  seqL [.binop .add .r9 .r9 .r10, .movImm .r11 0xFFFFFFFF#64, .binop .and .r9 .r9 .r11], -- 16: add32
  -- 17: rotr32
  seqL [
    .movImm .r11 0xFFFFFFFF#64, .binop .and .r9 .r9 .r11,
    .movImm .r7 31#64, .binop .and .r10 .r10 .r7,
    .ite .eq .r10 .r14 .skip
      (seqL [
        .movImm .r7 32#64, .binop .sub .r7 .r7 .r10,
        .binop .srl .r13 .r9 .r10,
        .binop .sll .r9 .r9 .r7,
        .binop .or .r9 .r13 .r9,
        .binop .and .r9 .r9 .r11
      ])
  ],
  -- 18: srl32
  seqL [
    .movImm .r11 0xFFFFFFFF#64, .binop .and .r9 .r9 .r11,
    .movImm .r7 32#64,
    .ite .ltu .r10 .r7 (.binop .srl .r9 .r9 .r10) (.mov .r9 .r14)
  ],
  -- 19: sll32
  seqL [
    .movImm .r7 32#64,
    .ite .ltu .r10 .r7
      (seqL [.binop .sll .r9 .r9 .r10, .movImm .r11 0xFFFFFFFF#64, .binop .and .r9 .r9 .r11])
      (.mov .r9 .r14)
  ],
  .binop .slt .r9 .r9 .r10,                                                       -- 20: lt
  seqL [.binop .slt .r9 .r9 .r10, .movImm .r11 1#64, .binop .sub .r9 .r11 .r9]    -- 21: ge
]

def dispatchUnop : Stmt := switchOp .r8 .r0 0 unopCases
def dispatchBinop : Stmt := switchOp .r8 .r0 0 binopCases

/-- 22 named VM opcode handlers. Expects `r2=pc, r3=sp, r4=fp, r5=csp, r6=hp, r8=arg, r12=wireLen, r14=0, r15=1`. -/
def opCaseHalt : Stmt :=
  seqL [.addImm .r3 .r3 (BitVec.ofInt 12 (-8)), .load64 .r0 .r3, .mov .r15 .r14]

def opCaseLit : Stmt :=
  seqL [.store64 .r3 .r8, .addImm .r3 .r3 8#12, .addImm .r2 .r2 1#12]

def opCaseConst : Stmt :=
  seqL [
    .movImm .r7 3#64, .binop .sll .r9 .r8 .r7,
    .movImm .r7 (BitVec.ofNat 64 CONST_BASE), .binop .add .r7 .r7 .r9,
    .load64 .r9 .r7, .store64 .r3 .r9,
    .addImm .r3 .r3 8#12, .addImm .r2 .r2 1#12
  ]

def opCaseConstExtPre : Stmt := .addImm .r1 .r2 1#12
def opCaseConstExtPost : Stmt :=
  seqL [
    .movImm .r7 3#64, .binop .sll .r9 .r9 .r7,
    .movImm .r7 (BitVec.ofNat 64 CONST_BASE), .binop .add .r7 .r7 .r9,
    .load64 .r9 .r7, .store64 .r3 .r9,
    .addImm .r3 .r3 8#12, .addImm .r2 .r2 2#12
  ]
def opCaseConstExt : Stmt :=
  .seq opCaseConstExtPre (.seq (readHalfwordStmt .r1 .r9 .r7 .r10) opCaseConstExtPost)

def opCaseLocal : Stmt :=
  seqL [
    .movImm .r7 3#64, .binop .sll .r9 .r8 .r7,
    .binop .add .r9 .r4 .r9, .load64 .r9 .r9,
    .store64 .r3 .r9, .addImm .r3 .r3 8#12, .addImm .r2 .r2 1#12
  ]

def opCaseSlide : Stmt :=
  seqL [
    .addImm .r9 .r3 (BitVec.ofInt 12 (-8)), .load64 .r10 .r9,
    .movImm .r7 3#64, .binop .sll .r9 .r8 .r7,
    .binop .sub .r3 .r3 .r9,
    .addImm .r9 .r3 (BitVec.ofInt 12 (-8)), .store64 .r9 .r10,
    .addImm .r2 .r2 1#12
  ]

def opCasePop : Stmt :=
  seqL [
    .movImm .r7 3#64, .binop .sll .r9 .r8 .r7,
    .binop .sub .r3 .r3 .r9, .addImm .r2 .r2 1#12
  ]

def opCaseUnopPre : Stmt :=
  seqL [.addImm .r1 .r3 (BitVec.ofInt 12 (-8)), .load64 .r9 .r1]
def opCaseUnopPost : Stmt :=
  seqL [.store64 .r1 .r9, .addImm .r2 .r2 1#12]
def opCaseUnop : Stmt :=
  .seq opCaseUnopPre (.seq dispatchUnop opCaseUnopPost)

def opCaseBinopPre : Stmt :=
  seqL [
    .addImm .r3 .r3 (BitVec.ofInt 12 (-8)), .load64 .r10 .r3,
    .addImm .r1 .r3 (BitVec.ofInt 12 (-8)), .load64 .r9 .r1
  ]
def opCaseBinopPost : Stmt :=
  seqL [.store64 .r1 .r9, .addImm .r2 .r2 1#12]
def opCaseBinop : Stmt :=
  .seq opCaseBinopPre (.seq dispatchBinop opCaseBinopPost)

def opCaseJmpFwd : Stmt :=
  seqL [.addImm .r2 .r2 1#12, .binop .add .r2 .r2 .r8]

def opCaseJzFwd : Stmt :=
  seqL [
    .addImm .r3 .r3 (BitVec.ofInt 12 (-8)), .load64 .r9 .r3,
    .addImm .r2 .r2 1#12,
    .ite .eq .r9 .r14 (.binop .add .r2 .r2 .r8) .skip
  ]

def opCaseJmpExt : Stmt :=
  seqL [.addImm .r1 .r2 1#12, readHalfwordStmt .r1 .r2 .r7 .r10]

def opCaseJzExt : Stmt :=
  seqL [
    .addImm .r3 .r3 (BitVec.ofInt 12 (-8)), .load64 .r9 .r3,
    .ite .eq .r9 .r14
      (seqL [.addImm .r1 .r2 1#12, readHalfwordStmt .r1 .r2 .r7 .r10])
      (.addImm .r2 .r2 2#12)
  ]

def opCaseCtorPre : Stmt :=
  seqL [
    .movImm .r7 4#64, .binop .srl .r9 .r8 .r7,
    .movImm .r7 15#64, .binop .and .r8 .r8 .r7,
    .store64 .r6 .r9,
    .movImm .r7 3#64, .binop .sll .r10 .r8 .r7,
    .binop .sub .r9 .r3 .r10,
    .addImm .r1 .r6 8#12
  ]
def opCaseCtorPost : Stmt :=
  seqL [
    .store64 .r9 .r6,
    .addImm .r3 .r9 8#12,
    .addImm .r6 .r6 8#12, .binop .add .r6 .r6 .r10,
    .addImm .r2 .r2 1#12
  ]
def opCaseCtor : Stmt :=
  .seq opCaseCtorPre (.seq (copyWordsUnrolled 11 .r1 .r9 .r8 .r7 .r0 .r11) opCaseCtorPost)

def opCaseField : Stmt :=
  seqL [
    .addImm .r1 .r3 (BitVec.ofInt 12 (-8)), .load64 .r9 .r1,
    .addImm .r8 .r8 1#12, .movImm .r7 3#64, .binop .sll .r8 .r8 .r7,
    .binop .add .r9 .r9 .r8, .load64 .r9 .r9,
    .store64 .r1 .r9, .addImm .r2 .r2 1#12
  ]

def opCaseCall : Stmt :=
  seqL [
    .movImm .r7 3#64, .binop .sll .r9 .r8 .r7,
    .movImm .r7 (BitVec.ofNat 64 FN_BASE), .binop .add .r7 .r7 .r9,
    .load64 .r9 .r7,
    .addImm .r0 .r2 1#12, .store64 .r5 .r0,
    .addImm .r0 .r5 8#12, .store64 .r0 .r4,
    .addImm .r5 .r5 16#12,
    .movImm .r7 0xFFFF#64, .binop .and .r10 .r9 .r7,
    .movImm .r7 3#64, .binop .sll .r10 .r10 .r7,
    .binop .sub .r4 .r3 .r10,
    .movImm .r7 16#64, .binop .srl .r2 .r9 .r7,
    .movImm .r7 0xFFFF#64, .binop .and .r2 .r2 .r7
  ]

def opCaseRet : Stmt :=
  seqL [
    .addImm .r9 .r3 (BitVec.ofInt 12 (-8)), .load64 .r10 .r9,
    .store64 .r4 .r10,
    .addImm .r3 .r4 8#12,
    .addImm .r5 .r5 (BitVec.ofInt 12 (-16)),
    .load64 .r2 .r5,
    .addImm .r0 .r5 8#12, .load64 .r4 .r0
  ]

def opCaseTailCallPre : Stmt :=
  seqL [
    .movImm .r7 3#64, .binop .sll .r9 .r8 .r7,
    .movImm .r7 (BitVec.ofNat 64 FN_BASE), .binop .add .r7 .r7 .r9,
    .load64 .r9 .r7,
    .movImm .r7 0xFFFF#64, .binop .and .r8 .r9 .r7,
    .movImm .r7 3#64, .binop .sll .r10 .r8 .r7,
    .binop .sub .r1 .r3 .r10
  ]
def opCaseTailCallPost : Stmt :=
  seqL [
    .binop .add .r3 .r4 .r10,
    .movImm .r7 16#64, .binop .srl .r2 .r9 .r7,
    .movImm .r7 0xFFFF#64, .binop .and .r2 .r2 .r7
  ]
def opCaseTailCall : Stmt :=
  .seq opCaseTailCallPre (.seq (copyWordsUnrolled 11 .r4 .r1 .r8 .r7 .r0 .r11) opCaseTailCallPost)

def opCaseMkCloPre : Stmt :=
  seqL [
    .addImm .r10 .r8 1#12, .movImm .r7 3#64, .binop .sll .r10 .r10 .r7,
    .binop .sub .r9 .r3 .r10,
    .load64 .r11 .r9,
    .store64 .r6 .r11,
    .addImm .r0 .r6 8#12, .store64 .r0 .r8,
    .addImm .r1 .r6 16#12,
    .addImm .r13 .r9 8#12
  ]
def opCaseMkCloPost : Stmt :=
  seqL [
    .store64 .r9 .r6,
    .addImm .r3 .r9 8#12,
    .addImm .r6 .r6 8#12, .binop .add .r6 .r6 .r10,
    .addImm .r2 .r2 1#12
  ]
def opCaseMkClo : Stmt :=
  .seq opCaseMkCloPre (.seq (copyWordsUnrolled 4 .r1 .r13 .r8 .r7 .r0 .r11) opCaseMkCloPost)

def opCaseApplyPre : Stmt :=
  seqL [
    .addImm .r7 .r8 1#12, .movImm .r0 3#64, .binop .sll .r7 .r7 .r0,
    .binop .sub .r9 .r3 .r7,
    .load64 .r1 .r9,
    .addImm .r0 .r9 8#12, .load64 .r10 .r0,
    .addImm .r0 .r9 16#12, .load64 .r11 .r0,
    .load64 .r7 .r1,
    .addImm .r0 .r1 8#12, .load64 .r13 .r0,
    .addImm .r0 .r2 1#12, .store64 .r5 .r0,
    .addImm .r0 .r5 8#12, .store64 .r0 .r4,
    .addImm .r5 .r5 16#12,
    .movImm .r0 3#64, .binop .sll .r7 .r7 .r0,
    .movImm .r0 (BitVec.ofNat 64 FN_BASE), .binop .add .r0 .r0 .r7,
    .load64 .r7 .r0,
    .movImm .r0 16#64, .binop .srl .r2 .r7 .r0,
    .movImm .r0 0xFFFF#64, .binop .and .r2 .r2 .r0,
    .addImm .r1 .r1 16#12
  ]
def opCaseApplyPost : Stmt :=
  seqL [
    .mov .r4 .r9,
    .movImm .r0 3#64, .binop .sll .r7 .r13 .r0,
    .binop .add .r0 .r9 .r7, .store64 .r0 .r10,
    .movImm .r7 2#64,
    .ite .eq .r8 .r7 (seqL [.addImm .r0 .r0 8#12, .store64 .r0 .r11]) .skip,
    .binop .add .r7 .r13 .r8, .movImm .r0 3#64, .binop .sll .r7 .r7 .r0,
    .binop .add .r3 .r9 .r7
  ]
def opCaseApply : Stmt :=
  .seq opCaseApplyPre (.seq (copyWordsUnrolled 4 .r9 .r1 .r13 .r7 .r0 .r3) opCaseApplyPost)

def opCaseMarkHp : Stmt :=
  seqL [.store64 .r3 .r6, .addImm .r3 .r3 8#12, .addImm .r2 .r2 1#12]

def opCaseRestoreHp : Stmt :=
  .ite .eq .r8 .r14
    (seqL [
      .addImm .r3 .r3 (BitVec.ofInt 12 (-8)), .load64 .r7 .r3,
      .addImm .r0 .r3 (BitVec.ofInt 12 (-8)), .load64 .r6 .r0,
      .store64 .r0 .r7, .addImm .r2 .r2 1#12
    ])
    (seqL [
      .addImm .r3 .r3 (BitVec.ofInt 12 (-8)), .load64 .r1 .r3,
      .addImm .r0 .r3 (BitVec.ofInt 12 (-8)), .load64 .r13 .r0,
      .addImm .r0 .r1 8#12,  .load64 .r7 .r0,
      .addImm .r0 .r1 16#12, .load64 .r1 .r0,
      .addImm .r0 .r1 8#12,  .load64 .r8 .r0,
      .addImm .r0 .r1 16#12, .load64 .r1 .r0,
      .addImm .r0 .r1 8#12,  .load64 .r9 .r0,
      .addImm .r0 .r1 16#12, .load64 .r10 .r0,
      .mov .r6 .r13,
      .store64 .r6 .r14,
      .addImm .r0 .r6 8#12,  .store64 .r0 .r9,
      .addImm .r0 .r6 16#12, .store64 .r0 .r10,
      .addImm .r0 .r6 24#12, .store64 .r0 .r14,
      .addImm .r0 .r6 32#12, .store64 .r0 .r8,
      .addImm .r0 .r6 40#12, .store64 .r0 .r6,
      .addImm .r1 .r6 24#12,
      .addImm .r0 .r6 48#12, .store64 .r0 .r14,
      .addImm .r0 .r6 56#12, .store64 .r0 .r7,
      .addImm .r0 .r6 64#12, .store64 .r0 .r1,
      .addImm .r1 .r6 48#12,
      .addImm .r6 .r6 72#12,
      .addImm .r0 .r3 (BitVec.ofInt 12 (-8)), .store64 .r0 .r1,
      .addImm .r2 .r2 1#12
    ])

def opCases : List Stmt := [
  opCaseHalt, opCaseLit, opCaseConst, opCaseConstExt, opCaseLocal, opCaseSlide,
  opCasePop, opCaseUnop, opCaseBinop, opCaseJmpFwd, opCaseJzFwd, opCaseJmpExt,
  opCaseJzExt, opCaseCtor, opCaseField, opCaseCall, opCaseRet, opCaseTailCall,
  opCaseMkClo, opCaseApply, opCaseMarkHp, opCaseRestoreHp
]

def dispatchOp : Stmt := switchOp .r7 .r0 0 opCases

/-- Single loop-free, call-free VM interpreter step (`MiniImpCompiler.Stmt`). -/
def vmStep : Stmt :=
  seqL [
    readHalfwordStmt .r2 .r7 .r0 .r1,
    .movImm .r0 0x7FF#64,
    .binop .and .r8 .r7 .r0,    -- arg
    .movImm .r0 11#64,
    .binop .srl .r7 .r7 .r0,    -- op
    dispatchOp
  ]

/-- Statement is loop-free and call-free, so `evalStep` reduces directly to `evalZero`. -/
noncomputable def isFlatStmt : Stmt → Bool
  | .while_ _ _ _ _ | .call _ => false
  | .seq s1 s2 => isFlatStmt s1 && isFlatStmt s2
  | .ite _ _ _ sT sE => isFlatStmt sT && isFlatStmt sE
  | _ => true

theorem evalStep_of_isFlat (stepSub : Stmt → MRegs → MemTree → Nat → Nat → (MRegs × MemTree × Nat))
    (fns : List Stmt) (s : Stmt) (hflat : isFlatStmt s = true)
    (rs : MRegs) (m : MemTree) (fuel depth : Nat) :
    evalStep stepSub fns s rs m fuel depth =
      let (rs', m', _) := evalZero s rs m
      (rs', m', fuel) := by
  induction s generalizing rs m fuel depth with
  | seq s1 s2 ih1 ih2 =>
    simp only [isFlatStmt, Bool.and_eq_true] at hflat
    simp only [evalStep, evalZero, ih1 hflat.1]
    exact ih2 hflat.2 _ _ _ _
  | ite op a b sT sE ihT ihE =>
    simp only [isFlatStmt, Bool.and_eq_true] at hflat
    simp only [evalStep, evalZero]
    split
    · exact ihT hflat.1 _ _ _ _
    · exact ihE hflat.2 _ _ _ _
  | while_ _ _ _ _ => simp [isFlatStmt] at hflat
  | call _ => simp [isFlatStmt] at hflat
  | _ => rfl

theorem evalBody_of_isFlat (fns : List Stmt) (cap : Nat) (hcap : 0 < cap)
    (s : Stmt) (hflat : isFlatStmt s = true)
    (rs : MRegs) (m : MemTree) (fuel depth : Nat) :
    evalBody fns cap s rs m fuel depth =
      let (rs', m', _) := evalZero s rs m
      (rs', m', fuel) := by
  cases cap with
  | zero => omega
  | succ c => exact evalStep_of_isFlat (evalBody fns c) fns s hflat rs m fuel depth

/-- Statement is loop-free, call-free, and initWords-free. -/
noncomputable def isFlatNoInit : Stmt → Bool
  | .while_ _ _ _ _ | .call _ | .initWords _ _ => false
  | .seq s1 s2 => isFlatNoInit s1 && isFlatNoInit s2
  | .ite _ _ _ sT sE => isFlatNoInit sT && isFlatNoInit sE
  | _ => true

theorem isFlatStmt_of_isFlatNoInit (s : Stmt) (h : isFlatNoInit s = true) : isFlatStmt s = true := by
  induction s with
  | seq s1 s2 ih1 ih2 => simp only [isFlatNoInit, isFlatStmt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ sT sE ihT ihE => simp only [isFlatNoInit, isFlatStmt, Bool.and_eq_true] at h ⊢; exact ⟨ihT h.1, ihE h.2⟩
  | while_ _ _ _ _ | call _ | initWords _ _ => simp [isFlatNoInit] at h
  | _ => rfl

theorem stmtCallsOk_of_isFlatNoInit (n : Nat) (s : Stmt) (h : isFlatNoInit s = true) :
    stmtCallsOk n s = true := by
  induction s with
  | seq s1 s2 ih1 ih2 => simp only [isFlatNoInit, stmtCallsOk, Bool.and_eq_true] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ sT sE ihT ihE => simp only [isFlatNoInit, stmtCallsOk, Bool.and_eq_true] at h ⊢; exact ⟨ihT h.1, ihE h.2⟩
  | while_ _ _ _ _ | call _ | initWords _ _ => simp [isFlatNoInit] at h
  | _ => rfl

theorem vmStep_isFlatNoInit : isFlatNoInit vmStep = true := rfl
theorem vmStep_isFlat : isFlatStmt vmStep = true := isFlatStmt_of_isFlatNoInit _ vmStep_isFlatNoInit
theorem vmStep_callsValid (numFns : Nat) : stmtCallsOk numFns vmStep = true :=
  stmtCallsOk_of_isFlatNoInit numFns _ vmStep_isFlatNoInit

/-! ## Section 5: `VmStep` Refinement Proof against `vmStepSpec` -/

/-- Read-only regions (`wire`, `code`, `fnTable`, `consts`) inside `[0, SP_BASE)`. -/
structure RoMem (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (m : MemTree) : Prop where
  wire_ok  : ∀ i (hi : i < wire.length),
    memRead8 m (BitVec.ofNat 64 i) = BitVec.ofNat 8 (wire[i]'hi).toNat
  code_ok  : ∀ j (hj : j < (packInstrs code).length),
    m.getAt 13 (BC_BASE_WORD + j) = (packInstrs code)[j]'hj
  fn_ok    : ∀ j (hj : j < fnTable.length),
    m.getAt 13 (FN_BASE_WORD + j) = fnTable[j]'hj
  const_ok : ∀ j (hj : j < consts.length),
    m.getAt 13 (CONST_BASE_WORD + j) = consts[j]'hj

theorem RoMem.write64_ge_sp {wire code fnTable consts m}
    (hro : RoMem wire code fnTable consts m)
    (hwire : wire.length ≤ RT_IN_CAP)
    (hcode : code.length ≤ BC_MAX_OPS)
    (hfn : fnTable.length ≤ FN_MAX)
    (hconst : consts.length ≤ CONST_MAX)
    (a v : Word) (haLo : SP_BASE ≤ a.toNat) (haHi : a.toNat < RT_DATA_BYTES) :
    RoMem wire code fnTable consts (memWrite64 m a v) := by
  have hwa : SP_BASE_WORD ≤ wordIdx a := by
    unfold wordIdx SP_BASE SP_BASE_WORD RT_DATA_BYTES at *; omega
  have hwaLt : wordIdx a < RT_DATA_WORDS := by
    unfold wordIdx RT_DATA_BYTES RT_DATA_WORDS at *; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold memRead8 memRead64 memWrite64
    have hiW : wordIdx (BitVec.ofNat 64 i) < SP_BASE_WORD := by
      unfold wordIdx SP_BASE_WORD RT_IN_CAP RT_DATA_BYTES at *
      simp only [BitVec.toNat_ofNat]; omega
    rw [memRead64_setAt_ne m (wordIdx a) (wordIdx (BitVec.ofNat 64 i)) v hwaLt (by unfold SP_BASE_WORD RT_DATA_WORDS at *; omega) (by omega)]
    exact hro.wire_ok i hi
  · intro j hj
    unfold memWrite64
    have hcl := packInstrs_length code
    have hjLt : BC_BASE_WORD + j < SP_BASE_WORD := by
      unfold BC_BASE_WORD SP_BASE_WORD BC_MAX_OPS at *; omega
    rw [memRead64_setAt_ne m (wordIdx a) (BC_BASE_WORD + j) v hwaLt (by unfold SP_BASE_WORD RT_DATA_WORDS at *; omega) (by omega)]
    exact hro.code_ok j hj
  · intro j hj
    unfold memWrite64
    have hjLt : FN_BASE_WORD + j < SP_BASE_WORD := by
      unfold FN_BASE_WORD SP_BASE_WORD FN_MAX at *; omega
    rw [memRead64_setAt_ne m (wordIdx a) (FN_BASE_WORD + j) v hwaLt (by unfold SP_BASE_WORD RT_DATA_WORDS at *; omega) (by omega)]
    exact hro.fn_ok j hj
  · intro j hj
    unfold memWrite64
    have hjLt : CONST_BASE_WORD + j < SP_BASE_WORD := by
      unfold CONST_BASE_WORD SP_BASE_WORD CONST_MAX at *; omega
    rw [memRead64_setAt_ne m (wordIdx a) (CONST_BASE_WORD + j) v hwaLt (by unfold SP_BASE_WORD RT_DATA_WORDS at *; omega) (by omega)]
    exact hro.const_ok j hj

theorem RoMem.copyWords_ge_sp {wire code fnTable consts m}
    (hro : RoMem wire code fnTable consts m)
    (hwire : wire.length ≤ RT_IN_CAP)
    (hcode : code.length ≤ BC_MAX_OPS)
    (hfn : fnTable.length ≤ FN_MAX)
    (hconst : consts.length ≤ CONST_MAX)
    (dst src k : Nat) (hdLo : SP_BASE ≤ dst) (hdHi : dst + 8 * k ≤ RT_DATA_BYTES) :
    RoMem wire code fnTable consts (copyWordsSpec m dst src k) := by
  induction k with
  | zero => exact hro
  | succ i ih =>
    rw [copyWordsSpec_succ]
    apply RoMem.write64_ge_sp (ih (by omega)) hwire hcode hfn hconst
    · simp only [BitVec.toNat_ofNat]; unfold RT_DATA_BYTES at *; omega
    · simp only [BitVec.toNat_ofNat]; unfold RT_DATA_BYTES at *; omega

theorem memRead64_bcWord {wire code fnTable consts m}
    (hro : RoMem wire code fnTable consts m)
    (hcode : code.length ≤ BC_MAX_OPS) (hwf : code.all VmInstr.wf = true)
    (pc : Nat) (hpc : pc < code.length) :
    readHalfwordFromWord (memRead64 m (bcWordAddr (pc / 4))) (pc % 4) = code[pc].encode := by
  have hcl := packInstrs_length code
  have hwi : wordIdx (bcWordAddr (pc / 4)) = BC_BASE_WORD + pc / 4 := by
    unfold bcWordAddr BC_BASE BC_BASE_WORD BC_MAX_OPS at *
    exact wordIdx_add_8 0x00040000 (pc / 4) rfl (by unfold RT_DATA_BYTES; omega)
  unfold memRead64; rw [hwi, hro.code_ok (pc / 4) (by omega)]
  exact packInstrs_getElem code hwf pc hpc

theorem memRead64_fnEntry {wire code fnTable consts m}
    (hro : RoMem wire code fnTable consts m)
    (hfn : fnTable.length ≤ FN_MAX) (f : Nat) (hf : f < fnTable.length) :
    memRead64 m (fnAddr f) = fnTable[f]'hf := by
  have hwi : wordIdx (fnAddr f) = FN_BASE_WORD + f := by
    unfold fnAddr FN_BASE FN_BASE_WORD FN_MAX at *
    exact wordIdx_add_8 0x00060000 f rfl (by unfold RT_DATA_BYTES; omega)
  unfold memRead64; rw [hwi]; exact hro.fn_ok f hf

theorem memRead64_constEntry {wire code fnTable consts m}
    (hro : RoMem wire code fnTable consts m)
    (hconst : consts.length ≤ CONST_MAX) (i : Nat) (hi : i < consts.length) :
    memRead64 m (constAddr i) = consts[i]'hi := by
  have hwi : wordIdx (constAddr i) = CONST_BASE_WORD + i := by
    unfold constAddr CONST_BASE CONST_BASE_WORD CONST_MAX at *
    exact wordIdx_add_8 0x00062000 i rfl (by unfold RT_DATA_BYTES; omega)
  unfold memRead64; rw [hwi]; exact hro.const_ok i hi

/-- Concrete `MiniImp` state (`rs, m`) refines abstract `VmState` (`st`). -/
structure VmRegRel (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st : VmState) (rs : MRegs) (m : MemTree) : Prop where
  mem_eq  : m = st.mem
  ro_ok   : RoMem wire code fnTable consts m
  pc_eq   : rs.r2 = BitVec.ofNat 64 st.pc
  sp_eq   : rs.r3 = spAddr st.sp
  fp_eq   : rs.r4 = spAddr st.fp
  csp_eq  : rs.r5 = cspAddr st.csp
  hp_eq   : rs.r6 = hpAddr st.hp
  wlen_eq : rs.r12 = BitVec.ofNat 64 wire.length
  zero_eq : rs.r14 = 0#64
  run_eq  : rs.r15 = if st.running then 1#64 else 0#64
  ret_eq  : st.running = false → rs.r0 = st.retVal

/-- Safety side conditions on `st` ensuring 1 VM step stays strictly in RAM bounds. -/
def VmStepSafe (code : List VmInstr) (fnTable consts : List Word) (st : VmState) : Prop :=
  st.running = true ∧
  st.pc < code.length ∧
  st.sp ≤ SP_MAX_WORDS ∧ st.fp ≤ SP_MAX_WORDS ∧ st.csp ≤ CSP_MAX_FRAMES ∧ st.hp ≤ HEAP_MAX_WORDS ∧
  match code[st.pc]?.getD .halt with
  | .halt => 1 ≤ st.sp
  | .lit _ => st.sp < SP_MAX_WORDS
  | .const i => i < consts.length ∧ st.sp < SP_MAX_WORDS
  | .constExt =>
    st.pc + 1 < code.length ∧
    (code[st.pc + 1]?.getD (.raw 0)).encode < consts.length ∧ st.sp < SP_MAX_WORDS
  | .local_ i => st.fp + i < SP_MAX_WORDS ∧ st.sp < SP_MAX_WORDS
  | .slide n => n < st.sp
  | .pop n => n ≤ st.sp
  | .unop _ => 1 ≤ st.sp
  | .binop _ => 2 ≤ st.sp
  | .jmpFwd _ => True
  | .jzFwd _ => 1 ≤ st.sp
  | .jmpExt => st.pc + 1 < code.length
  | .jzExt => st.pc + 1 < code.length ∧ 1 ≤ st.sp
  | .ctor _ k => k ≤ st.sp ∧ st.hp + k + 1 ≤ HEAP_MAX_WORDS ∧ 1 ≤ k ∧ k ≤ 11
  | .field _ => 1 ≤ st.sp
  | .call f =>
    ∃ hf : f < fnTable.length,
      fnEntryArity (fnTable[f]'hf) ≤ st.sp ∧ st.csp < CSP_MAX_FRAMES
  | .ret =>
    1 ≤ st.sp ∧ 1 ≤ st.csp ∧ st.fp < SP_MAX_WORDS ∧
    (∃ sfp, sfp ≤ SP_MAX_WORDS ∧ memRead64 st.mem (cspAddr (st.csp - 1) + 8#64) = spAddr sfp)
  | .tailCall f =>
    ∃ hf : f < fnTable.length,
      let ar := fnEntryArity (fnTable[f]'hf)
      ar ≤ st.sp ∧ ar ≤ 11 ∧ st.fp + ar ≤ SP_MAX_WORDS
  | .mkClo k => k + 1 ≤ st.sp ∧ st.hp + k + 2 ≤ HEAP_MAX_WORDS ∧ k ≤ 4
  | .apply argc =>
    argc + 1 ≤ st.sp ∧ 1 ≤ argc ∧ argc ≤ 2 ∧ st.csp < CSP_MAX_FRAMES ∧
    let newFp := st.sp - (argc + 1)
    let clo := memRead64 st.mem (spAddr newFp)
    let fnIdx := (memRead64 st.mem clo).toNat
    let capCnt := (memRead64 st.mem (clo + 8#64)).toNat
    fnIdx < fnTable.length ∧ capCnt ≤ 4 ∧ newFp + capCnt + argc ≤ SP_MAX_WORDS ∧
    HEAP_BASE ≤ clo.toNat ∧ clo.toNat + 16 + 8 * 4 < RT_DATA_BYTES
  | .markHp => st.sp < SP_MAX_WORDS
  | .restoreHp k =>
    2 ≤ st.sp ∧
    ∃ shp, shp ≤ HEAP_MAX_WORDS ∧ memRead64 st.mem (spAddr (st.sp - 2)) = hpAddr shp ∧
      (k ≠ 0 → shp + 9 ≤ HEAP_MAX_WORDS)
  | .raw _ => False

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem bv64_sub_ofNat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem spAddr_add_8 (i : Nat) : spAddr i + 8#64 = spAddr (i + 1) := by
  unfold spAddr; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]; congr 1

private theorem spAddr_sub_8 (i : Nat) (hi : 1 ≤ i) (hb : i ≤ SP_MAX_WORDS) :
    spAddr i + BitVec.signExtend 64 (BitVec.ofInt 12 (-8)) = spAddr (i - 1) := by
  have hse : BitVec.signExtend 64 (BitVec.ofInt 12 (-8)) = -(8#64 : Word) := rfl
  rw [hse, ← BitVec.sub_eq_add_neg]; unfold spAddr
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
      bv64_sub_ofNat _ _ (by unfold SP_BASE; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]
  congr 1; unfold SP_BASE; omega

private theorem cspAddr_sub_16 (i : Nat) (hi : 1 ≤ i) (hb : i ≤ CSP_MAX_FRAMES) :
    cspAddr i + BitVec.signExtend 64 (BitVec.ofInt 12 (-16)) = cspAddr (i - 1) := by
  have hse : BitVec.signExtend 64 (BitVec.ofInt 12 (-16)) = -(16#64 : Word) := rfl
  rw [hse, ← BitVec.sub_eq_add_neg]; unfold cspAddr
  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      bv64_sub_ofNat _ _ (by unfold CSP_BASE; omega) (by unfold CSP_BASE CSP_MAX_FRAMES at *; omega)]
  congr 1; unfold CSP_BASE; omega

private theorem cspAddr_add_16 (i : Nat) : cspAddr i + 16#64 = cspAddr (i + 1) := by
  unfold cspAddr; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]; congr 1

private theorem hpAddr_add_8k (h k : Nat) :
    hpAddr h + BitVec.ofNat 64 (8 * k) = hpAddr (h + k) := by
  unfold hpAddr; rw [bv64_add_ofNat]; congr 1; omega

private theorem spAddr_toNat (i : Nat) (hi : i ≤ SP_MAX_WORDS) :
    (spAddr i).toNat = SP_BASE + 8 * i := by
  unfold spAddr SP_BASE SP_MAX_WORDS at *; simp only [BitVec.toNat_ofNat]; omega

private theorem hpAddr_toNat (i : Nat) (hi : i ≤ HEAP_MAX_WORDS) :
    (hpAddr i).toNat = HEAP_BASE + 8 * i := by
  unfold hpAddr HEAP_BASE HEAP_MAX_WORDS at *; simp only [BitVec.toNat_ofNat]; omega

private theorem cspAddr_toNat (i : Nat) (hi : i ≤ CSP_MAX_FRAMES) :
    (cspAddr i).toNat = CSP_BASE + 16 * i := by
  unfold cspAddr CSP_BASE CSP_MAX_FRAMES at *; simp only [BitVec.toNat_ofNat]; omega

private theorem sltu_1_eq_zero (a : Word) :
    (if BitVec.ult a 1#64 then 1#64 else 0#64) = if a == 0#64 then 1#64 else 0#64 := by
  by_cases h : a = 0#64
  · subst h; rfl
  · have hpos : 0 < a.toNat := by
      cases Nat.eq_zero_or_pos a.toNat with
      | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) h
      | inr hp => exact hp
    have hu : BitVec.ult a 1#64 = false := by unfold BitVec.ult; simp [show (1#64 : Word).toNat = 1 from rfl]; omega
    have hb : (a == 0#64) = false := beq_false_of_ne h
    rw [hu, hb]

private theorem sltu_xor_eq (a b : Word) :
    (if BitVec.ult (a ^^^ b) 1#64 then 1#64 else 0#64) = if a == b then 1#64 else 0#64 := by
  rw [sltu_1_eq_zero]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a ^^^ b) ≠ 0#64 := by
      intro hz
      have : (a ^^^ b) ^^^ b = 0#64 ^^^ b := congrArg (· ^^^ b) hz
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
      exact h this
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem sltu_zero_xor_ne (a b : Word) :
    (if BitVec.ult 0#64 (a ^^^ b) then 1#64 else 0#64) = if a != b then 1#64 else 0#64 := by
  by_cases h : a = b
  · subst h; simp [BitVec.ult]
  · have hne : (a ^^^ b) ≠ 0#64 := by
      intro hz
      have : (a ^^^ b) ^^^ b = 0#64 ^^^ b := congrArg (· ^^^ b) hz
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
      exact h this
    have hpos : 0 < (a ^^^ b).toNat := by
      cases Nat.eq_zero_or_pos (a ^^^ b).toNat with
      | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
      | inr hp => exact hp
    have hu : BitVec.ult 0#64 (a ^^^ b) = true := by
      unfold BitVec.ult; rw [show (0#64 : Word).toNat = 0 from rfl]; exact decide_eq_true hpos
    have hbn : (a != b) = true := by simp [bne, h]
    rw [hu, hbn]

private theorem one_sub_bool (c : Bool) :
    1#64 - (if c then 1#64 else 0#64) = if !c then 1#64 else 0#64 := by
  cases c <;> rfl

attribute [simp] MRegs.get_set_same

@[simp] private theorem MRegs.get_set_eq_ite (rs : MRegs) (r1 r2 : MReg) (v : Word) :
    (rs.set r1 v).get r2 = if r1 = r2 then v else rs.get r2 := by
  cases r1 <;> cases r2 <;> rfl

private theorem mk_vmRegRel {wire code fnTable consts st rs m}
    (hmem : m = st.mem) (hro : RoMem wire code fnTable consts m)
    (hpc : rs.get .r2 = BitVec.ofNat 64 st.pc)
    (hsp : rs.get .r3 = spAddr st.sp)
    (hfp : rs.get .r4 = spAddr st.fp)
    (hcsp : rs.get .r5 = cspAddr st.csp)
    (hhp : rs.get .r6 = hpAddr st.hp)
    (hwl : rs.get .r12 = BitVec.ofNat 64 wire.length)
    (hz : rs.get .r14 = 0#64)
    (hrun : rs.get .r15 = if st.running then 1#64 else 0#64)
    (hret : st.running = false → rs.get .r0 = st.retVal) :
    VmRegRel wire code fnTable consts st rs m :=
  ⟨hmem, hro, hpc, hsp, hfp, hcsp, hhp, hwl, hz, hrun, hret⟩

/-- Refinement of all 8 unary ops in `unopCases`. -/
private theorem evalZero_unopCases (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (m : MemTree) (hro : RoMem wire code fnTable consts m) (hwire : wire.length ≤ RT_IN_CAP)
    (op : Nat) (hop : op < 8) (a : Word) (rs : MRegs)
    (hr8 : rs.get .r8 = BitVec.ofNat 64 op)
    (hr9 : rs.get .r9 = a)
    (hr12 : rs.get .r12 = BitVec.ofNat 64 wire.length)
    (hr14 : rs.get .r14 = 0#64) :
    ∃ rs',
      evalZero dispatchUnop rs m = (rs', m, 0) ∧
      rs'.get .r9 = evalUnopWord wire m op a ∧
      ∀ r, r = .r1 ∨ r = .r2 ∨ r = .r3 ∨ r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 →
        rs'.get r = rs.get r := by
  unfold dispatchUnop
  apply evalZero_switchOp .r8 .r0 (by decide) 0 unopCases (by decide) rs m op (by simpa [unopCases] using hop)
    (by simpa using hr8) (by decide)
    (fun res => ∃ rs', res = (rs', m, 0) ∧ rs'.get .r9 = evalUnopWord wire m op a ∧
      ∀ r, r = .r1 ∨ r = .r2 ∨ r = .r3 ∨ r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 →
        rs'.get r = rs.get r)
  intro rs' hrs'
  have ha' : rs'.get .r9 = a := (hrs' .r9 (by decide)).trans hr9
  have hw' : rs'.get .r12 = BitVec.ofNat 64 wire.length := (hrs' .r12 (by decide)).trans hr12
  have hz' : rs'.get .r14 = 0#64 := (hrs' .r14 (by decide)).trans hr14
  have hkeep : ∀ r : MReg, r = .r1 ∨ r = .r2 ∨ r = .r3 ∨ r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 →
      r ≠ .r0 ∧ r ≠ .r7 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r13 := by
    intro r h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  match op with
  | 0 =>
    simp only [unopCases, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha', evalUnopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same, sltu_1_eq_zero], fun r hr => by
      have hk := hkeep r hr
      rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.1]; exact hrs' r hk.1⟩
  | 1 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha', evalUnopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
      have hk := hkeep r hr
      rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.1]; exact hrs' r hk.1⟩
  | 2 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', evalUnopWord,
      show (24#64 : Word).toNat % 64 = 24 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (8#64 : Word).toNat % 64 = 8 from rfl]
    refine ⟨_, rfl, ?_, fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1,
        MRegs.get_set_ne _ _ _ _ hk.2.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1,
        MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.2]
      exact hrs' r hk.1⟩
    rw [MRegs.get_set_same]
    rfl
  | 3 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, evalZero, evalCmpOp, ha', hw', hz', evalUnopWord]
    have hUlt : BitVec.ult a (BitVec.ofNat 64 wire.length) = decide (a.toNat < wire.length) := by
      unfold BitVec.ult; simp only [BitVec.toNat_ofNat]
      unfold RT_IN_CAP at hwire
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hUlt]
    by_cases hlt : a.toNat < wire.length
    · rw [decide_eq_true hlt, if_pos hlt]; simp only [↓reduceIte, evalZero, ha']
      refine ⟨_, rfl, ?_, fun r hr => by
        have hk := hkeep r hr; rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1]; exact hrs' r hk.1⟩
      rw [MRegs.get_set_same]
      have haEq : a = BitVec.ofNat 64 a.toNat := by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt a.isLt]
      conv => lhs; rw [haEq]; rw [hro.wire_ok a.toNat hlt]
      simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hb := (wire[a.toNat]'hlt).toNat_lt
      omega
    · rw [decide_eq_false hlt, if_neg hlt]; simp only [Bool.false_eq_true, ↓reduceIte, evalZero, hz']
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr; rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1]; exact hrs' r hk.1⟩
  | 4 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, evalZero, hw', evalUnopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
      have hk := hkeep r hr; rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1]; exact hrs' r hk.1⟩
  | 5 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha', evalUnopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
      have hk := hkeep r hr
      rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.1]; exact hrs' r hk.1⟩
  | 6 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha', evalUnopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
      have hk := hkeep r hr
      rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.1]; exact hrs' r hk.1⟩
  | 7 =>
    simp only [unopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalCmpOp,
      MRegs.get_set_same, MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha', evalUnopWord]
    have hUlt : BitVec.ult a (BitVec.ofNat 64 HEAP_BASE) = decide (a.toNat < HEAP_BASE) := by
      unfold BitVec.ult; simp only [BitVec.toNat_ofNat, HEAP_BASE]
      rw [Nat.mod_eq_of_lt (by decide)]; rfl
    rw [hUlt]
    by_cases hlt : a.toNat < HEAP_BASE
    · rw [decide_eq_true hlt, if_pos hlt]; simp only [↓reduceIte, evalZero]
      refine ⟨_, rfl, by rw [MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha'], fun r hr => by
        have hk := hkeep r hr; rw [MRegs.get_set_ne _ _ _ _ hk.2.2.2.1]; exact hrs' r hk.1⟩
    · rw [decide_eq_false hlt, if_neg hlt]; simp only [Bool.false_eq_true, ↓reduceIte, evalZero,
        MRegs.get_set_ne _ .r10 .r9 _ (by decide), ha']
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.1]; exact hrs' r hk.1⟩
  | _ + 8 => omega

/-- Refinement of all 22 binary ops in `binopCases`. -/
private theorem evalZero_binopCases (m : MemTree) (op : Nat) (hop : op < 22) (a b : Word) (rs : MRegs)
    (hr8 : rs.get .r8 = BitVec.ofNat 64 op)
    (hr9 : rs.get .r9 = a)
    (hr10 : rs.get .r10 = b)
    (hr14 : rs.get .r14 = 0#64) :
    ∃ rs',
      evalZero dispatchBinop rs m = (rs', m, 0) ∧
      rs'.get .r9 = evalBinopWord op a b ∧
      ∀ r, r = .r1 ∨ r = .r2 ∨ r = .r3 ∨ r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 →
        rs'.get r = rs.get r := by
  unfold dispatchBinop
  apply evalZero_switchOp .r8 .r0 (by decide) 0 binopCases (by decide) rs m op (by simpa [binopCases] using hop)
    (by simpa using hr8) (by decide)
    (fun res => ∃ rs', res = (rs', m, 0) ∧ rs'.get .r9 = evalBinopWord op a b ∧
      ∀ r, r = .r1 ∨ r = .r2 ∨ r = .r3 ∨ r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 →
        rs'.get r = rs.get r)
  intro rs' hrs'
  have ha' : rs'.get .r9 = a := (hrs' .r9 (by decide)).trans hr9
  have hb' : rs'.get .r10 = b := (hrs' .r10 (by decide)).trans hr10
  have hz' : rs'.get .r14 = 0#64 := (hrs' .r14 (by decide)).trans hr14
  have hkeep : ∀ r : MReg, r = .r1 ∨ r = .r2 ∨ r = .r3 ∨ r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r12 ∨ r = .r14 ∨ r = .r15 →
      r ≠ .r0 ∧ r ≠ .r7 ∧ r ≠ .r9 ∧ r ≠ .r10 ∧ r ≠ .r11 ∧ r ≠ .r13 := by
    intro r h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 12 | 14 | 20 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, evalZero, evalBinOp,
      ha', hb', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
      have hk := hkeep r hr; rw [MRegs.get_set_ne _ _ _ _ hk.2.2.1]; exact hrs' r hk.1⟩
  | 10 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same, sltu_xor_eq], fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
      exact hrs' r hk.1⟩
  | 11 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', hz', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same, sltu_zero_xor_ne], fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.2.1]; exact hrs' r hk.1⟩
  | 13 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same, one_sub_bool], fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
      exact hrs' r hk.1⟩
  | 15 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same, one_sub_bool], fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
      exact hrs' r hk.1⟩
  | 16 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
      exact hrs' r hk.1⟩
  | 17 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      evalCmpOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', hz', evalBinopWord]
    by_cases h0 : (b &&& 31#64) = 0#64
    · rw [beq_iff_eq.mpr h0]; simp only [↓reduceIte, evalZero]
      refine ⟨_, rfl, by rw [MRegs.get_set_ne _ .r10 .r9 _ (by decide), MRegs.get_set_ne _ .r7 .r9 _ (by decide), MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1,
          MRegs.get_set_ne _ _ _ _ hk.2.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
        exact hrs' r hk.1⟩
    · rw [beq_false_of_ne h0]; simp only [Bool.false_eq_true, ↓reduceIte, seqL, evalZero, evalBinOp,
        MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1,
          MRegs.get_set_ne _ _ _ _ hk.2.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1,
          MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.2]
        exact hrs' r hk.1⟩
  | 18 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      evalCmpOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', hz', evalBinopWord]
    cases h : BitVec.ult b 32#64
    · simp only [Bool.false_eq_true, ↓reduceIte, evalZero, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hz']
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1,
          MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
        exact hrs' r hk.1⟩
    · simp only [↓reduceIte, evalZero, evalBinOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hb']
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1,
          MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
        exact hrs' r hk.1⟩
  | 19 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      evalCmpOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', hz', evalBinopWord]
    cases h : BitVec.ult b 32#64
    · simp only [Bool.false_eq_true, ↓reduceIte, evalZero, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hz']
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1]
        exact hrs' r hk.1⟩
    · simp only [↓reduceIte, seqL, evalZero, evalBinOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb']
      refine ⟨_, rfl, by rw [MRegs.get_set_same], fun r hr => by
        have hk := hkeep r hr
        simp only [MRegs.get_set_ne _ _ _ _ hk.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.1,
          MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
        exact hrs' r hk.1⟩
  | 21 =>
    simp only [binopCases, List.getElem_cons_succ, List.getElem_cons_zero, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, ha', hb', evalBinopWord]
    refine ⟨_, rfl, by rw [MRegs.get_set_same, one_sub_bool], fun r hr => by
      have hk := hkeep r hr
      simp only [MRegs.get_set_ne _ _ _ _ hk.2.2.1, MRegs.get_set_ne _ _ _ _ hk.2.2.2.2.1]
      exact hrs' r hk.1⟩
  | _ + 22 => omega

private theorem shl3_ofNat (x : Nat) (hx : 8 * x < 2 ^ 64) :
    BitVec.ofNat 64 x <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem shl3_word (w : Word) (hw : 8 * w.toNat < 2 ^ 64) :
    w <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem add_word_ofNat (w : Word) (n : Nat) (h : w.toNat + n < 2 ^ 64) :
    w + BitVec.ofNat 64 n = BitVec.ofNat 64 (w.toNat + n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem and_7ff_ofNat (x : Nat) (hx : x < 65536) :
    BitVec.ofNat 64 x &&& 0x7FF#64 = BitVec.ofNat 64 (x % 2048) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7FF#64 : Word).toNat = 2 ^ 11 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem srl11_ofNat (x : Nat) (hx : x < 65536) :
    BitVec.ushiftRight (BitVec.ofNat 64 x) ((11#64 : Word).toNat % 64) = BitVec.ofNat 64 (x / 2048) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 x) >>> 11).toNat = (BitVec.ofNat 64 (x / 2048)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem srl4_ofNat (x : Nat) (hx : x < 2048) :
    BitVec.ushiftRight (BitVec.ofNat 64 x) ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (x / 16) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 x) >>> 4).toNat = (BitVec.ofNat 64 (x / 16)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem and_15_ofNat (x : Nat) (hx : x < 2048) :
    BitVec.ofNat 64 x &&& 15#64 = BitVec.ofNat 64 (x % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem fnEntry_and_ffff (w : Word) :
    w &&& 0xFFFF#64 = BitVec.ofNat 64 (fnEntryArity w) := by
  apply BitVec.eq_of_toNat_eq
  unfold fnEntryArity
  rw [BitVec.toNat_and, show (0xFFFF#64 : Word).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 16 = 65536 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem fnEntry_srl16_and (w : Word) :
    BitVec.ushiftRight w ((16#64 : Word).toNat % 64) &&& 0xFFFF#64 = BitVec.ofNat 64 (fnEntryPc w) := by
  apply BitVec.eq_of_toNat_eq
  unfold fnEntryPc
  change ((w >>> 16) &&& 0xFFFF#64).toNat = (BitVec.ofNat 64 (w.toNat / 65536 % 65536)).toNat
  rw [BitVec.toNat_and, show (0xFFFF#64 : Word).toNat = 2 ^ 16 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 16 = 65536 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]

private theorem evalZero_seq (s1 s2 : Stmt) (rs : MRegs) (m : MemTree) :
    evalZero (.seq s1 s2) rs m = let r := evalZero s1 rs m; evalZero s2 r.1 r.2.1 := rfl

-- Keep intermediate states abstract during kernel conversion. Reducing a
-- projection through the unrolled copy would duplicate the whole computation.
private theorem evalZero_after {s rs m rs' m' n} (h : evalZero s rs m = (rs', m', n))
    (tail : Stmt) : evalZero (.seq s tail) rs m = evalZero tail rs' m' := by
  rw [evalZero_seq, h]
private theorem evalZero_addImm (d s : MReg) (imm : BitVec 12) (rs : MRegs) (m : MemTree) :
    evalZero (.addImm d s imm) rs m = (rs.set d (rs.get s + BitVec.signExtend 64 imm), m, 0) := rfl
private theorem evalZero_load64 (d a : MReg) (rs : MRegs) (m : MemTree) :
    evalZero (.load64 d a) rs m = (rs.set d (memRead64 m (rs.get a)), m, 0) := rfl
private theorem evalZero_ite (op : CmpOp) (a b : MReg) (sT sE : Stmt) (rs : MRegs) (m : MemTree) :
    evalZero (.ite op a b sT sE) rs m =
      if evalCmpOp op (rs.get a) (rs.get b) then evalZero sT rs m else evalZero sE rs m := rfl

private theorem se1  : BitVec.signExtend 64 1#12 = 1#64 := rfl
private theorem se2  : BitVec.signExtend 64 2#12 = 2#64 := rfl
private theorem se8  : BitVec.signExtend 64 8#12 = 8#64 := rfl
private theorem se16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
private theorem se24 : BitVec.signExtend 64 24#12 = 24#64 := rfl
private theorem se32 : BitVec.signExtend 64 32#12 = 32#64 := rfl
private theorem se40 : BitVec.signExtend 64 40#12 = 40#64 := rfl
private theorem se48 : BitVec.signExtend 64 48#12 = 48#64 := rfl
private theorem se56 : BitVec.signExtend 64 56#12 = 56#64 := rfl
private theorem se64 : BitVec.signExtend 64 64#12 = 64#64 := rfl
private theorem se72 : BitVec.signExtend 64 72#12 = 72#64 := rfl

private structure VmOpCtx (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (st : VmState) (arg : Nat) (rs0 : MRegs) (m : MemTree) : Prop where
  hwire     : wire.length ≤ RT_IN_CAP
  hcodeLen  : code.length ≤ BC_MAX_OPS
  hcodeWf   : code.all VmInstr.wf = true
  hfnLen    : fnTable.length ≤ FN_MAX
  hconstLen : consts.length ≤ CONST_MAX
  hmem      : st.mem = m
  hrun      : st.running = true
  hro       : RoMem wire code fnTable consts m
  hpcLt     : st.pc < code.length
  hspLe     : st.sp ≤ SP_MAX_WORDS
  hfpLe     : st.fp ≤ SP_MAX_WORDS
  hcspLe    : st.csp ≤ CSP_MAX_FRAMES
  hhpLe     : st.hp ≤ HEAP_MAX_WORDS
  hR2       : rs0.get .r2 = BitVec.ofNat 64 st.pc
  hR3       : rs0.get .r3 = spAddr st.sp
  hR4       : rs0.get .r4 = spAddr st.fp
  hR5       : rs0.get .r5 = cspAddr st.csp
  hR6       : rs0.get .r6 = hpAddr st.hp
  hR8       : rs0.get .r8 = BitVec.ofNat 64 arg
  hR12      : rs0.get .r12 = BitVec.ofNat 64 wire.length
  hR14      : rs0.get .r14 = 0#64
  hR15      : rs0.get .r15 = 1#64

private theorem evalZero_op_halt {wire code fnTable consts st rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st 0 rs0 m) (hOpSafe : 1 ≤ st.sp) :
    let r := evalZero opCaseHalt rs0 m
    VmRegRel wire code fnTable consts
      { st with sp := st.sp - 1, running := false, retVal := memRead64 m (spAddr (st.sp - 1)) } r.1 r.2.1 := by
  rcases ctx with ⟨_, _, _, _, _, hmem, _, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, _, hR12, hR14, _⟩
  simp only [opCaseHalt, seqL, evalZero, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hR3, hR14, spAddr_sub_8 st.sp hOpSafe hspLe]
  exact ⟨hmem.symm, hro, hR2, rfl, hR4, hR5, hR6, hR12, hR14, rfl, fun _ => rfl⟩

private theorem evalZero_op_lit {wire code fnTable consts st v rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st v rs0 m) (_hOpSafe : st.sp < SP_MAX_WORDS) :
    let r := evalZero opCaseLit rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 m (spAddr st.sp) (BitVec.ofNat 64 v) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  simp only [opCaseLit, seqL, evalZero, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hR2, hR3, hR8, se1, se8, spAddr_add_8, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine ⟨rfl, RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ hspLe]; omega) (by rw [spAddr_toNat _ hspLe]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega),
    rfl, rfl, hR4, hR5, hR6, hR12, hR14, by rw [hrun]; exact hR15, fun h => by rw [hrun] at h; exact Bool.noConfusion h⟩

private theorem evalZero_op_const {wire code fnTable consts st idx rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st idx rs0 m) (hidx : idx < 2048)
    (hOpSafe : idx < consts.length ∧ st.sp < SP_MAX_WORDS) :
    let r := evalZero opCaseConst rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 m (spAddr st.sp) (consts[idx]?.getD 0#64) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  simp only [opCaseConst, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR8, se1, se8,
    shl3_ofNat idx (by omega), bv64_add_ofNat, spAddr_add_8,
    show BitVec.ofNat 64 (CONST_BASE + 8 * idx) = constAddr idx from rfl,
    memRead64_constEntry hro hconstLen idx hOpSafe.1,
    List.getElem?_eq_getElem hOpSafe.1, Option.getD_some,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ hspLe]; omega) (by rw [spAddr_toNat _ hspLe]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_constExt {wire code fnTable consts st rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st 0 rs0 m)
    (hOpSafe : st.pc + 1 < code.length ∧ (code[st.pc + 1]?.getD (.raw 0)).encode < consts.length ∧ st.sp < SP_MAX_WORDS) :
    let r := evalZero opCaseConstExt rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 2, sp := st.sp + 1,
                mem := memWrite64 m (spAddr st.sp) (consts[(code[st.pc + 1]?.getD (.raw 0)).encode]?.getD 0#64) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, hcodeWf, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, _, hR12, hR14, hR15⟩
  let rs1 := rs0.set .r1 (BitVec.ofNat 64 (st.pc + 1))
  have hPre : evalZero opCaseConstExtPre rs0 m = (rs1, m, 0) := by
    simp only [opCaseConstExtPre, evalZero, hR2, se1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, rs1]
  obtain ⟨rs2, hEv2, hIdxR, hPres2⟩ :=
    evalZero_readHalfwordStmt .r1 .r9 .r7 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (st.pc + 1) (by omega) rs1 m (by simp [rs1])
  dsimp only
  rw [opCaseConstExt, evalZero_after hPre, evalZero_after hEv2]
  rw [memRead64_bcWord hro hcodeLen hcodeWf (st.pc + 1) hOpSafe.1] at hIdxR
  have hNextGet : code[st.pc + 1]?.getD (.raw 0) = code[st.pc + 1] := by
    simp [List.getElem?_eq_getElem hOpSafe.1]
  rw [hNextGet] at hOpSafe ⊢
  have hcWf : code[st.pc + 1].wf = true := (List.all_eq_true.mp hcodeWf) _ (List.getElem_mem hOpSafe.1)
  have hcLt : code[st.pc + 1].encode < 65536 := code[st.pc + 1].encode_lt hcWf
  have hR2_2 : rs2.get .r2 = BitVec.ofNat 64 st.pc := (hPres2 .r2 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR2])
  have hR3_2 : rs2.get .r3 = spAddr st.sp := (hPres2 .r3 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR3])
  have hR4_2 : rs2.get .r4 = spAddr st.fp := (hPres2 .r4 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR4])
  have hR5_2 : rs2.get .r5 = cspAddr st.csp := (hPres2 .r5 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR5])
  have hR6_2 : rs2.get .r6 = hpAddr st.hp := (hPres2 .r6 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR6])
  have hR12_2 : rs2.get .r12 = BitVec.ofNat 64 wire.length := (hPres2 .r12 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR12])
  have hR14_2 : rs2.get .r14 = 0#64 := (hPres2 .r14 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR14])
  have hR15_2 : rs2.get .r15 = 1#64 := (hPres2 .r15 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR15])
  simp only [opCaseConstExtPost, seqL, evalZero, evalBinOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hIdxR, hR2_2, hR3_2, se2, se8, shl3_ofNat code[st.pc + 1].encode (by omega), bv64_add_ofNat, spAddr_add_8,
    show BitVec.ofNat 64 (CONST_BASE + 8 * code[st.pc + 1].encode) = constAddr code[st.pc + 1].encode from rfl,
    memRead64_constEntry hro hconstLen code[st.pc + 1].encode hOpSafe.2.1,
    List.getElem?_eq_getElem hOpSafe.2.1, Option.getD_some,
    show (2#64 : Word) = BitVec.ofNat 64 2 from rfl]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ hspLe]; omega) (by rw [spAddr_toNat _ hspLe]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2_2, hR3_2, hR4_2, hR5_2, hR6_2, hR12_2, hR14_2, hR15_2, hrun]

private theorem evalZero_op_local {wire code fnTable consts st idx rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st idx rs0 m) (hidx : idx < 2048)
    (_hOpSafe : st.fp + idx < SP_MAX_WORDS ∧ st.sp < SP_MAX_WORDS) :
    let r := evalZero opCaseLocal rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp + 1,
                mem := memWrite64 m (spAddr st.sp) (memRead64 m (spAddr (st.fp + idx))) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  have hfpAdd : spAddr st.fp + BitVec.ofNat 64 (8 * idx) = spAddr (st.fp + idx) := by
    unfold spAddr; rw [bv64_add_ofNat]; congr 1; omega
  simp only [opCaseLocal, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR4, hR8, se1, se8,
    shl3_ofNat idx (by omega), hfpAdd, spAddr_add_8,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ hspLe]; omega) (by rw [spAddr_toNat _ hspLe]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_slide {wire code fnTable consts st n rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st n rs0 m) (hn : n < 2048) (hOpSafe : n < st.sp) :
    let r := evalZero opCaseSlide rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp - n,
                mem := memWrite64 m (spAddr (st.sp - n - 1)) (memRead64 m (spAddr (st.sp - 1))) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * n) = spAddr (st.sp - n) := by
    unfold spAddr; rw [bv64_sub_ofNat _ _ (by omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  simp only [opCaseSlide, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR8, se1,
    spAddr_sub_8 st.sp (by omega) hspLe, shl3_ofNat n (by omega), hspSub,
    spAddr_sub_8 (st.sp - n) (by omega) (by omega),
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ (by omega)]; omega)
    (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_pop {wire code fnTable consts st n rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st n rs0 m) (hn : n < 2048) (hOpSafe : n ≤ st.sp) :
    let r := evalZero opCasePop rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp - n } r.1 r.2.1 := by
  rcases ctx with ⟨_, _, _, _, _, hmem, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * n) = spAddr (st.sp - n) := by
    unfold spAddr; rw [bv64_sub_ofNat _ _ (by omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  simp only [opCasePop, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR8, se1,
    shl3_ofNat n (by omega), hspSub,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine mk_vmRegRel hmem.symm hro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_unop {wire code fnTable consts st c rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st c rs0 m) (hc : c < 8) (hOpSafe : 1 ≤ st.sp) :
    let r := evalZero opCaseUnop rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1,
                mem := memWrite64 m (spAddr (st.sp - 1)) (evalUnopWord wire m c (memRead64 m (spAddr (st.sp - 1)))) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  let rs1 := (rs0.set .r1 (spAddr (st.sp - 1))).set .r9 (memRead64 m (spAddr (st.sp - 1)))
  have hPre : evalZero opCaseUnopPre rs0 m = (rs1, m, 0) := by
    simp only [opCaseUnopPre, seqL, evalZero, hR3, spAddr_sub_8 st.sp hOpSafe hspLe, MRegs.get_set_same, rs1]
  obtain ⟨rs2, hEv2, hRes2, hPres2⟩ :=
    evalZero_unopCases wire code fnTable consts m hro hwire c hc
      (memRead64 m (spAddr (st.sp - 1))) rs1
      (by simp [rs1, hR8]) (by simp [rs1]) (by simp [rs1, hR12]) (by simp [rs1, hR14])
  dsimp only
  rw [opCaseUnop, evalZero_after hPre, evalZero_after hEv2]
  simp only [opCaseUnopPost, seqL, evalZero, hRes2, hPres2 .r1 (by simp), hPres2 .r2 (by simp), se1,
    show rs1.get .r1 = spAddr (st.sp - 1) by simp [rs1],
    show rs1.get .r2 = BitVec.ofNat 64 st.pc by simp [rs1, hR2],
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ (by omega)]; omega)
    (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hPres2 .r3 (by simp), hPres2 .r4 (by simp), hPres2 .r5 (by simp), hPres2 .r6 (by simp),
      hPres2 .r12 (by simp), hPres2 .r14 (by simp), hPres2 .r15 (by simp),
      rs1, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_binop {wire code fnTable consts st c rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st c rs0 m) (hc : c < 22) (hOpSafe : 2 ≤ st.sp) :
    let r := evalZero opCaseBinop rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp - 1,
                mem := memWrite64 m (spAddr (st.sp - 2)) (evalBinopWord c (memRead64 m (spAddr (st.sp - 2))) (memRead64 m (spAddr (st.sp - 1)))) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  have hsub2 : spAddr (st.sp - 1) + BitVec.signExtend 64 (BitVec.ofInt 12 (-8)) = spAddr (st.sp - 2) := by
    have := spAddr_sub_8 (st.sp - 1) (by omega) (by omega)
    simpa [Nat.sub_sub] using this
  let rs1 := (((rs0.set .r3 (spAddr (st.sp - 1))).set .r10 (memRead64 m (spAddr (st.sp - 1)))).set .r1
    (spAddr (st.sp - 2))).set .r9 (memRead64 m (spAddr (st.sp - 2)))
  have hPre : evalZero opCaseBinopPre rs0 m = (rs1, m, 0) := by
    simp only [opCaseBinopPre, seqL, evalZero,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR3,
      spAddr_sub_8 st.sp (by omega) hspLe, hsub2, rs1]
  obtain ⟨rs2, hEv2, hRes2, hPres2⟩ :=
    evalZero_binopCases m c hc
      (memRead64 m (spAddr (st.sp - 2))) (memRead64 m (spAddr (st.sp - 1))) rs1
      (by simp [rs1, hR8]) (by simp [rs1]) (by simp [rs1]) (by simp [rs1, hR14])
  dsimp only
  rw [opCaseBinop, evalZero_after hPre, evalZero_after hEv2]
  simp only [opCaseBinopPost, seqL, evalZero, hRes2, hPres2 .r1 (by simp), hPres2 .r2 (by simp), se1,
    show rs1.get .r1 = spAddr (st.sp - 2) by simp [rs1],
    show rs1.get .r2 = BitVec.ofNat 64 st.pc by simp [rs1, hR2],
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ (by omega)]; omega)
    (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hPres2 .r3 (by simp), hPres2 .r4 (by simp), hPres2 .r5 (by simp), hPres2 .r6 (by simp),
      hPres2 .r12 (by simp), hPres2 .r14 (by simp), hPres2 .r15 (by simp),
      rs1, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_jmpFwd {wire code fnTable consts st off rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st off rs0 m) :
    let r := evalZero opCaseJmpFwd rs0 m
    VmRegRel wire code fnTable consts { st with pc := st.pc + 1 + off } r.1 r.2.1 := by
  rcases ctx with ⟨_, _, _, _, _, hmem, hrun, hro, _, _, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  simp only [opCaseJmpFwd, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR8, se1,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  exact ⟨hmem.symm, hro, rfl, hR3, hR4, hR5, hR6, hR12, hR14, by rw [hrun]; exact hR15, fun h => by rw [hrun] at h; exact Bool.noConfusion h⟩

private theorem evalZero_op_jzFwd {wire code fnTable consts st off rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st off rs0 m) (hOpSafe : 1 ≤ st.sp) :
    let r := evalZero opCaseJzFwd rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := if memRead64 m (spAddr (st.sp - 1)) == 0#64 then st.pc + 1 + off else st.pc + 1,
                sp := st.sp - 1 } r.1 r.2.1 := by
  rcases ctx with ⟨_, _, _, _, _, hmem, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  simp only [opCaseJzFwd, seqL, evalZero, evalBinOp,
    evalCmpOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR8, hR14, se1,
    spAddr_sub_8 st.sp hOpSafe hspLe, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  split <;> exact ⟨hmem.symm, hro, rfl, rfl, hR4, hR5, hR6, hR12, hR14, by rw [hrun]; exact hR15, fun h => by rw [hrun] at h; exact Bool.noConfusion h⟩

private theorem evalZero_op_jmpExt {wire code fnTable consts st rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st 0 rs0 m) (hOpSafe : st.pc + 1 < code.length) :
    let r := evalZero opCaseJmpExt rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := (code[st.pc + 1]?.getD (.raw 0)).encode } r.1 r.2.1 := by
  rcases ctx with ⟨_, hcodeLen, hcodeWf, _, _, hmem, hrun, hro, _, _, _, _, _, hR2, hR3, hR4, hR5, hR6, _, hR12, hR14, hR15⟩
  simp only [opCaseJmpExt, seqL, evalZero, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, se1,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  let rs1 := rs0.set .r1 (BitVec.ofNat 64 (st.pc + 1))
  obtain ⟨rs2, hEv2, hTgtR, hPres2⟩ :=
    evalZero_readHalfwordStmt .r1 .r2 .r7 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (st.pc + 1) (by omega) rs1 m (by simp [rs1])
  rw [memRead64_bcWord hro hcodeLen hcodeWf (st.pc + 1) hOpSafe] at hTgtR
  have hNextGet : code[st.pc + 1]?.getD (.raw 0) = code[st.pc + 1] := by
    simp [List.getElem?_eq_getElem hOpSafe]
  rw [hNextGet, hEv2]
  exact ⟨hmem.symm, hro, hTgtR,
    (hPres2 .r3 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR3]),
    (hPres2 .r4 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR4]),
    (hPres2 .r5 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR5]),
    (hPres2 .r6 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR6]),
    (hPres2 .r12 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR12]),
    (hPres2 .r14 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR14]),
    by rw [hrun]; exact (hPres2 .r15 (by decide) (by decide) (by decide)).trans (by simp [rs1, hR15]),
    fun h => by rw [hrun] at h; exact Bool.noConfusion h⟩

private theorem evalZero_op_jzExt {wire code fnTable consts st rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st 0 rs0 m)
    (hOpSafe : st.pc + 1 < code.length ∧ 1 ≤ st.sp) :
    let r := evalZero opCaseJzExt rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := if memRead64 m (spAddr (st.sp - 1)) == 0#64 then (code[st.pc + 1]?.getD (.raw 0)).encode else st.pc + 2,
                sp := st.sp - 1 } r.1 r.2.1 := by
  rcases ctx with ⟨_, hcodeLen, hcodeWf, _, _, hmem, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, _, hR12, hR14, hR15⟩
  have hNextGet : code[st.pc + 1]?.getD (.raw 0) = code[st.pc + 1] := by
    simp [List.getElem?_eq_getElem hOpSafe.1]
  simp only [hNextGet]
  let rsA := (rs0.set .r3 (spAddr (st.sp - 1))).set .r9 (memRead64 m (spAddr (st.sp - 1)))
  have hStep1 :
      evalZero opCaseJzExt rs0 m =
      if (memRead64 m (spAddr (st.sp - 1)) == 0#64) = true then
        evalZero (readHalfwordStmt .r1 .r2 .r7 .r10) (rsA.set .r1 (BitVec.ofNat 64 (st.pc + 1))) m
      else
        (rsA.set .r2 (BitVec.ofNat 64 (st.pc + 2)), m, 0) := by
    change evalZero (.seq (.addImm .r3 .r3 (BitVec.ofInt 12 (-8))) (.seq (.load64 .r9 .r3)
      (.ite .eq .r9 .r14 (.seq (.addImm .r1 .r2 1#12) (readHalfwordStmt .r1 .r2 .r7 .r10)) (.addImm .r2 .r2 2#12)))) rs0 m = _
    rw [evalZero_seq, evalZero_addImm, hR3, spAddr_sub_8 st.sp hOpSafe.2 hspLe]
    dsimp only
    rw [evalZero_seq, evalZero_load64, MRegs.get_set_same]
    dsimp only
    rw [evalZero_ite]
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR14, evalCmpOp]
    by_cases hc : (memRead64 m (spAddr (st.sp - 1)) == 0#64) = true
    · simp only [hc, ↓reduceIte, evalZero_seq, evalZero_addImm,
          MRegs.get_set_ne _ .r9 .r2 _ (by decide), MRegs.get_set_ne _ .r3 .r2 _ (by decide),
          hR2, se1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]; rfl
    · simp only [hc, ↓reduceIte, evalZero_addImm,
          MRegs.get_set_ne _ .r9 .r2 _ (by decide), MRegs.get_set_ne _ .r3 .r2 _ (by decide),
          hR2, se2, show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat]; rfl
  rw [hStep1]
  cases hv : (memRead64 m (spAddr (st.sp - 1)) == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine mk_vmRegRel hmem.symm hro ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
      simp only [rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
        hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]
  · simp only [↓reduceIte]
    let rs1 := rsA.set .r1 (BitVec.ofNat 64 (st.pc + 1))
    obtain ⟨rs2, hEv2, hTgtR, hPres2⟩ :=
      evalZero_readHalfwordStmt .r1 .r2 .r7 .r10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (st.pc + 1) (Nat.lt_of_lt_of_le hOpSafe.1 hcodeLen) rs1 m (by simp only [rs1, MRegs.get_set_same])
    rw [memRead64_bcWord hro hcodeLen hcodeWf (st.pc + 1) hOpSafe.1] at hTgtR
    rw [hEv2]
    exact mk_vmRegRel hmem.symm hro hTgtR
      ((hPres2 .r3 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]))
      ((hPres2 .r4 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR4]))
      ((hPres2 .r5 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR5]))
      ((hPres2 .r6 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR6]))
      ((hPres2 .r12 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR12]))
      ((hPres2 .r14 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR14]))
      (by rw [hrun]; exact (hPres2 .r15 (by decide) (by decide) (by decide)).trans (by simp only [rs1, rsA, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR15]))
      (fun h => by rw [hrun] at h; exact Bool.noConfusion h)

private theorem evalZero_op_ctor {wire code fnTable consts st tag k rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st (tag * 16 + k) rs0 m)
    (htagLt : tag < 128) (hk1 : 1 ≤ k) (hk11 : k ≤ 11)
    (hOpSafe : k ≤ st.sp ∧ st.hp + k + 1 ≤ HEAP_MAX_WORDS ∧ 1 ≤ k ∧ k ≤ 11) :
    let r := evalZero opCaseCtor rs0 m
    let m1 := memWrite64 m (hpAddr st.hp) (BitVec.ofNat 64 tag)
    let m2 := copyWordsSpec m1 (HEAP_BASE + 8 * (st.hp + 1)) (SP_BASE + 8 * (st.sp - k)) k
    let m3 := memWrite64 m2 (spAddr (st.sp - k)) (hpAddr st.hp)
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp - k + 1, hp := st.hp + k + 1, mem := m3 } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, hhpLe, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  have hargLt : tag * 16 + k < 2048 := by omega
  have htag : (tag * 16 + k) / 16 = tag := by omega
  have hk : (tag * 16 + k) % 16 = k := by omega
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * k) = spAddr (st.sp - k) := by
    unfold spAddr; rw [bv64_sub_ofNat _ _ (by omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  have hhp1 : hpAddr st.hp + 8#64 = hpAddr (st.hp + 1) := by simpa using hpAddr_add_8k st.hp 1
  have hhpFin : hpAddr (st.hp + 1) + BitVec.ofNat 64 (8 * k) = hpAddr (st.hp + k + 1) := by
    unfold hpAddr; rw [bv64_add_ofNat]; congr 1; omega
  let m1 := memWrite64 m (hpAddr st.hp) (BitVec.ofNat 64 tag)
  let rs1 := (((((((rs0.set .r7 4#64).set .r9 (BitVec.ofNat 64 tag)).set .r7 15#64).set .r8 (BitVec.ofNat 64 k)).set .r7 3#64).set .r10
    (BitVec.ofNat 64 (8 * k))).set .r9 (spAddr (st.sp - k))).set .r1 (hpAddr (st.hp + 1))
  have hPre : evalZero opCaseCtorPre rs0 m = (rs1, m1, 0) := by
    simp only [opCaseCtorPre, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR3, hR6, hR8, se8,
      srl4_ofNat _ hargLt, and_15_ofNat _ hargLt, htag, hk, shl3_ofNat k (by omega), hspSub, hhp1, rs1, m1]
  obtain ⟨rs2, hEv2, hPres2⟩ :=
    evalZero_copyWordsUnrolled 11 (by decide) .r1 .r9 .r8 .r7 .r0 .r11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (HEAP_BASE + 8 * (st.hp + 1)) (SP_BASE + 8 * (st.sp - k)) k hOpSafe.2.2.2
      (by unfold HEAP_BASE HEAP_MAX_WORDS at *; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)
      rs1 m1 (by simp [rs1, hpAddr]) (by simp [rs1, spAddr]) (by simp [rs1])
  dsimp only
  rw [opCaseCtor, evalZero_after hPre, evalZero_after hEv2]
  simp only [opCaseCtorPost, seqL, evalZero, evalBinOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hPres2 .r2 (by decide) (by decide) (by decide),
    hPres2 .r6 (by decide) (by decide) (by decide),
    hPres2 .r9 (by decide) (by decide) (by decide),
    hPres2 .r10 (by decide) (by decide) (by decide),
    show rs1.get .r2 = BitVec.ofNat 64 st.pc by simp [rs1, hR2],
    show rs1.get .r6 = hpAddr st.hp by simp [rs1, hR6],
    show rs1.get .r9 = spAddr (st.sp - k) by simp [rs1],
    show rs1.get .r10 = BitVec.ofNat 64 (8 * k) by simp [rs1],
    se1, se8, spAddr_add_8, hhp1, hhpFin,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  have hro1 : RoMem wire code fnTable consts m1 :=
    RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen (hpAddr st.hp) (BitVec.ofNat 64 tag)
      (by rw [hpAddr_toNat _ hhpLe]; unfold SP_BASE HEAP_BASE; omega)
      (by rw [hpAddr_toNat _ hhpLe]; unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hro2 : RoMem wire code fnTable consts (copyWordsSpec m1 (HEAP_BASE + 8 * (st.hp + 1)) (SP_BASE + 8 * (st.sp - k)) k) :=
    RoMem.copyWords_ge_sp hro1 hwire hcodeLen hfnLen hconstLen _ _ _
      (by unfold SP_BASE HEAP_BASE; omega) (by unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hro3 :=
    RoMem.write64_ge_sp hro2 hwire hcodeLen hfnLen hconstLen (spAddr (st.sp - k)) (hpAddr st.hp)
      (by rw [spAddr_toNat _ (by omega)]; omega)
      (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
  refine mk_vmRegRel rfl hro3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hPres2 .r4 (by decide) (by decide) (by decide),
      hPres2 .r5 (by decide) (by decide) (by decide),
      hPres2 .r12 (by decide) (by decide) (by decide),
      hPres2 .r14 (by decide) (by decide) (by decide),
      hPres2 .r15 (by decide) (by decide) (by decide),
      rs1, hR4, hR5, hR12, hR14, hR15, hrun]

private theorem evalZero_op_field {wire code fnTable consts st idx rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st idx rs0 m) (hidx : idx < 16) (hOpSafe : 1 ≤ st.sp) :
    let r := evalZero opCaseField rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1,
                mem := memWrite64 m (spAddr (st.sp - 1)) (memRead64 m (memRead64 m (spAddr (st.sp - 1)) + BitVec.ofNat 64 (8 * (idx + 1)))) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  simp only [opCaseField, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR8, se1,
    spAddr_sub_8 st.sp hOpSafe hspLe, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
    bv64_add_ofNat, shl3_ofNat (idx + 1) (by omega)]
  refine mk_vmRegRel rfl (RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ (by omega)]; omega)
    (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_call {wire code fnTable consts st f rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st f rs0 m) (hf : f < 1024)
    (hOpSafe : ∃ hfLt : f < fnTable.length, fnEntryArity (fnTable[f]'hfLt) ≤ st.sp ∧ st.csp < CSP_MAX_FRAMES) :
    let r := evalZero opCaseCall rs0 m
    let ent := fnTable[f]?.getD 0#64
    let m1 := memWrite64 m (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
    let m2 := memWrite64 m1 (cspAddr st.csp + 8#64) (spAddr st.fp)
    VmRegRel wire code fnTable consts
      { st with pc := fnEntryPc ent, fp := st.sp - fnEntryArity ent, csp := st.csp + 1, mem := m2 } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, hcspLe, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  rcases hOpSafe with ⟨hfLt, hArLe, hCspLt⟩
  have harLt : fnEntryArity (fnTable[f]'hfLt) < 65536 := by unfold fnEntryArity; omega
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * fnEntryArity (fnTable[f]'hfLt)) = spAddr (st.sp - fnEntryArity (fnTable[f]'hfLt)) := by
    unfold spAddr; rw [bv64_sub_ofNat _ _ (by unfold SP_BASE; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  simp only [opCaseCall, seqL, evalZero, evalBinOp,
    MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR4, hR5, hR8, se1, se8, se16,
    shl3_ofNat f (by omega), bv64_add_ofNat,
    show BitVec.ofNat 64 (FN_BASE + 8 * f) = fnAddr f from rfl,
    memRead64_fnEntry hro hfnLen f hfLt,
    List.getElem?_eq_getElem hfLt, Option.getD_some,
    fnEntry_and_ffff (fnTable[f]'hfLt), shl3_ofNat (fnEntryArity (fnTable[f]'hfLt)) (by omega), hspSub,
    fnEntry_srl16_and (fnTable[f]'hfLt), cspAddr_add_16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl]
  have hro1 :=
    RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
      (by rw [cspAddr_toNat _ hcspLe]; unfold SP_BASE CSP_BASE; omega)
      (by rw [cspAddr_toNat _ hcspLe]; unfold CSP_BASE CSP_MAX_FRAMES RT_DATA_BYTES at *; omega)
  have hro2 :=
    RoMem.write64_ge_sp hro1 hwire hcodeLen hfnLen hconstLen (cspAddr st.csp + 8#64) (spAddr st.fp)
      (by rw [show cspAddr st.csp + 8#64 = BitVec.ofNat 64 (CSP_BASE + 16 * st.csp + 8) by unfold cspAddr; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat], BitVec.toNat_ofNat]; unfold SP_BASE CSP_BASE CSP_MAX_FRAMES at *; omega)
      (by rw [show cspAddr st.csp + 8#64 = BitVec.ofNat 64 (CSP_BASE + 16 * st.csp + 8) by unfold cspAddr; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat], BitVec.toNat_ofNat]; unfold CSP_BASE CSP_MAX_FRAMES RT_DATA_BYTES at *; omega)
  refine mk_vmRegRel rfl hro2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_ret {wire code fnTable consts st rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st 0 rs0 m)
    (hOpSafe : 1 ≤ st.sp ∧ 1 ≤ st.csp ∧ st.fp < SP_MAX_WORDS ∧
      ∃ sfp, sfp ≤ SP_MAX_WORDS ∧ memRead64 m (cspAddr (st.csp - 1) + 8#64) = spAddr sfp) :
    let r := evalZero opCaseRet rs0 m
    let m1 := memWrite64 m (spAddr st.fp) (memRead64 m (spAddr (st.sp - 1)))
    VmRegRel wire code fnTable consts
      { st with pc := (memRead64 m1 (cspAddr (st.csp - 1))).toNat, sp := st.fp + 1,
                fp := ((memRead64 m1 (cspAddr (st.csp - 1) + 8#64)).toNat - SP_BASE) / 8,
                csp := st.csp - 1, mem := m1 } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, hfpLe, hcspLe, _, _, hR3, hR4, hR5, hR6, _, hR12, hR14, hR15⟩
  rcases hOpSafe with ⟨hSp1, hCsp1, hFpLt, sfp, hSfpLe, hSfpEq⟩
  simp only [opCaseRet, seqL, evalZero, MRegs.get_set_same,
    MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR3, hR4, hR5, se8,
    spAddr_sub_8 st.sp hSp1 hspLe, spAddr_add_8, cspAddr_sub_16 st.csp hCsp1 hcspLe]
  let m1 := memWrite64 m (spAddr st.fp) (memRead64 m (spAddr (st.sp - 1)))
  have hCspNe : wordIdx (cspAddr (st.csp - 1) + 8#64) ≠ wordIdx (spAddr st.fp) := by
    have h1 : wordIdx (spAddr st.fp) < CSP_BASE_WORD := by
      unfold spAddr wordIdx SP_BASE SP_MAX_WORDS CSP_BASE_WORD RT_DATA_BYTES at *
      simp only [BitVec.toNat_ofNat]; omega
    have h2 : CSP_BASE_WORD ≤ wordIdx (cspAddr (st.csp - 1) + 8#64) := by
      rw [show cspAddr (st.csp - 1) + 8#64 = BitVec.ofNat 64 (CSP_BASE + 16 * (st.csp - 1) + 8) by
        unfold cspAddr; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]]
      unfold wordIdx CSP_BASE CSP_BASE_WORD CSP_MAX_FRAMES RT_DATA_BYTES at *
      simp only [BitVec.toNat_ofNat]; omega
    omega
  have hSfpM1 : memRead64 m1 (cspAddr (st.csp - 1) + 8#64) = spAddr sfp := by
    simp only [m1, memRead64_memWrite64, if_neg hCspNe]; exact hSfpEq
  have hPcEq : memRead64 m1 (cspAddr (st.csp - 1)) = BitVec.ofNat 64 (memRead64 m1 (cspAddr (st.csp - 1))).toNat := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hFpEq : spAddr sfp = spAddr (((memRead64 m1 (cspAddr (st.csp - 1) + 8#64)).toNat - SP_BASE) / 8) := by
    rw [hSfpM1, spAddr_toNat sfp hSfpLe]; congr 1; omega
  have hro1 : RoMem wire code fnTable consts m1 :=
    RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
      (by rw [spAddr_toNat _ hfpLe]; omega)
      (by rw [spAddr_toNat _ hfpLe]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
  refine mk_vmRegRel rfl hro1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h)
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]; exact hPcEq
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]; exact hSfpM1.trans hFpEq
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR6]
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR12]
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR14]
  · simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR15, hrun]

private theorem evalZero_op_tailCall {wire code fnTable consts st f rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st f rs0 m) (hf : f < 1024)
    (hOpSafe : ∃ hfLt : f < fnTable.length,
      let ar := fnEntryArity (fnTable[f]'hfLt)
      ar ≤ st.sp ∧ ar ≤ 11 ∧ st.fp + ar ≤ SP_MAX_WORDS) :
    let r := evalZero opCaseTailCall rs0 m
    let ent := fnTable[f]?.getD 0#64
    let ar := fnEntryArity ent
    VmRegRel wire code fnTable consts
      { st with pc := fnEntryPc ent, sp := st.fp + ar,
                mem := copyWordsSpec m (SP_BASE + 8 * st.fp) (SP_BASE + 8 * (st.sp - ar)) ar } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, _, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  rcases hOpSafe with ⟨hfLt, hArLe, hAr11, hFpAr⟩
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * fnEntryArity (fnTable[f]'hfLt)) = spAddr (st.sp - fnEntryArity (fnTable[f]'hfLt)) := by
    unfold spAddr; rw [bv64_sub_ofNat _ _ (by unfold SP_BASE; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  have hfpAdd : spAddr st.fp + BitVec.ofNat 64 (8 * fnEntryArity (fnTable[f]'hfLt)) = spAddr (st.fp + fnEntryArity (fnTable[f]'hfLt)) := by
    unfold spAddr; rw [bv64_add_ofNat]; congr 1; omega
  let rs1 := ((((((((rs0.set .r7 3#64).set .r9 (BitVec.ofNat 64 (8 * f))).set .r7 (BitVec.ofNat 64 FN_BASE)).set .r7 (fnAddr f)).set .r9 (fnTable[f]'hfLt)).set .r7 0xFFFF#64).set .r8
    (BitVec.ofNat 64 (fnEntryArity (fnTable[f]'hfLt)))).set .r7 3#64).set .r10 (BitVec.ofNat 64 (8 * fnEntryArity (fnTable[f]'hfLt))) |>.set .r1 (spAddr (st.sp - fnEntryArity (fnTable[f]'hfLt)))
  have hPre : evalZero opCaseTailCallPre rs0 m = (rs1, m, 0) := by
    simp only [opCaseTailCallPre, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR3, hR4, hR8,
      shl3_ofNat f (by omega), bv64_add_ofNat,
      show BitVec.ofNat 64 (FN_BASE + 8 * f) = fnAddr f from rfl,
      memRead64_fnEntry hro hfnLen f hfLt,
      fnEntry_and_ffff (fnTable[f]'hfLt), shl3_ofNat (fnEntryArity (fnTable[f]'hfLt)) (by omega), hspSub, rs1]
  obtain ⟨rs2, hEv2, hPres2⟩ :=
    evalZero_copyWordsUnrolled 11 (by decide) .r4 .r1 .r8 .r7 .r0 .r11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (SP_BASE + 8 * st.fp) (SP_BASE + 8 * (st.sp - fnEntryArity (fnTable[f]'hfLt))) (fnEntryArity (fnTable[f]'hfLt)) hAr11
      (by unfold SP_BASE SP_MAX_WORDS at *; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)
      rs1 m (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR4, spAddr])
      (by simp only [rs1, MRegs.get_set_same, spAddr])
      (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  dsimp only
  rw [List.getElem?_eq_getElem hfLt, Option.getD_some, opCaseTailCall, evalZero_after hPre, evalZero_after hEv2]
  simp only [opCaseTailCallPost, seqL, evalZero, evalBinOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hPres2 .r4 (by decide) (by decide) (by decide),
    hPres2 .r9 (by decide) (by decide) (by decide),
    hPres2 .r10 (by decide) (by decide) (by decide),
    show rs1.get .r4 = spAddr st.fp by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR4],
    show rs1.get .r9 = fnTable[f]'hfLt by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte],
    show rs1.get .r10 = BitVec.ofNat 64 (8 * fnEntryArity (fnTable[f]'hfLt)) by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte],
    hfpAdd, fnEntry_srl16_and (fnTable[f]'hfLt)]
  have hro1 := RoMem.copyWords_ge_sp hro hwire hcodeLen hfnLen hconstLen
    (SP_BASE + 8 * st.fp) (SP_BASE + 8 * (st.sp - fnEntryArity (fnTable[f]'hfLt))) (fnEntryArity (fnTable[f]'hfLt)) (by omega)
    (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
  refine mk_vmRegRel rfl hro1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hPres2 .r4 (by decide) (by decide) (by decide),
      hPres2 .r5 (by decide) (by decide) (by decide),
      hPres2 .r6 (by decide) (by decide) (by decide),
      hPres2 .r12 (by decide) (by decide) (by decide),
      hPres2 .r14 (by decide) (by decide) (by decide),
      hPres2 .r15 (by decide) (by decide) (by decide),
      rs1, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem evalZero_op_mkClo {wire code fnTable consts st k rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st k rs0 m)
    (hOpSafe : k + 1 ≤ st.sp ∧ st.hp + k + 2 ≤ HEAP_MAX_WORDS ∧ k ≤ 4) :
    let r := evalZero opCaseMkClo rs0 m
    let base := st.sp - (k + 1)
    let m1 := memWrite64 m (hpAddr st.hp) (memRead64 m (spAddr base))
    let m2 := memWrite64 m1 (hpAddr (st.hp + 1)) (BitVec.ofNat 64 k)
    let m3 := copyWordsSpec m2 (HEAP_BASE + 8 * (st.hp + 2)) (SP_BASE + 8 * (base + 1)) k
    let m4 := memWrite64 m3 (spAddr base) (hpAddr st.hp)
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := base + 1, hp := st.hp + k + 2, mem := m4 } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, hhpLe, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * (k + 1)) = spAddr (st.sp - (k + 1)) := by
    unfold spAddr; rw [bv64_sub_ofNat _ _ (by omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  have hhp1 : hpAddr st.hp + 8#64 = hpAddr (st.hp + 1) := by simpa using hpAddr_add_8k st.hp 1
  have hhp2 : hpAddr st.hp + 16#64 = hpAddr (st.hp + 2) := by simpa using hpAddr_add_8k st.hp 2
  have hhpFin : hpAddr (st.hp + 1) + BitVec.ofNat 64 (8 * (k + 1)) = hpAddr (st.hp + k + 2) := by
    unfold hpAddr; rw [bv64_add_ofNat]; congr 1; omega
  let m2 := memWrite64 (memWrite64 m (hpAddr st.hp) (memRead64 m (spAddr (st.sp - (k + 1)))))
    (hpAddr (st.hp + 1)) (BitVec.ofNat 64 k)
  let rs1 := ((((((((rs0.set .r10 (BitVec.ofNat 64 (k + 1))).set .r7 3#64).set .r10 (BitVec.ofNat 64 (8 * (k + 1)))).set .r9
    (spAddr (st.sp - (k + 1)))).set .r11 (memRead64 m (spAddr (st.sp - (k + 1))))).set .r0 (hpAddr (st.hp + 1))).set .r1
    (hpAddr (st.hp + 2))).set .r13 (spAddr (st.sp - (k + 1) + 1)))
  have hPre : evalZero opCaseMkCloPre rs0 m = (rs1, m2, 0) := by
    simp only [opCaseMkCloPre, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR3, hR6, hR8, se1, se8, se16,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat,
      shl3_ofNat (k + 1) (by omega), hspSub, hhp1, hhp2, spAddr_add_8, rs1, m2]
  obtain ⟨rs2, hEv2, hPres2⟩ :=
    evalZero_copyWordsUnrolled 4 (by decide) .r1 .r13 .r8 .r7 .r0 .r11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (HEAP_BASE + 8 * (st.hp + 2)) (SP_BASE + 8 * (st.sp - (k + 1) + 1)) k hOpSafe.2.2
      (by unfold HEAP_BASE HEAP_MAX_WORDS at *; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)
      rs1 m2 (by simp [rs1, hpAddr]) (by simp [rs1, spAddr]) (by simp [rs1, hR8])
  dsimp only
  rw [opCaseMkClo, evalZero_after hPre, evalZero_after hEv2]
  simp only [opCaseMkCloPost, seqL, evalZero, evalBinOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hPres2 .r2 (by decide) (by decide) (by decide),
    hPres2 .r6 (by decide) (by decide) (by decide),
    hPres2 .r9 (by decide) (by decide) (by decide),
    hPres2 .r10 (by decide) (by decide) (by decide),
    show rs1.get .r2 = BitVec.ofNat 64 st.pc by simp [rs1, hR2],
    show rs1.get .r6 = hpAddr st.hp by simp [rs1, hR6],
    show rs1.get .r9 = spAddr (st.sp - (k + 1)) by simp [rs1],
    show rs1.get .r10 = BitVec.ofNat 64 (8 * (k + 1)) by simp [rs1],
    se1, se8, spAddr_add_8, hhp1, hhpFin,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  have hro1 :=
    RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen (hpAddr st.hp) (memRead64 m (spAddr (st.sp - (k + 1))))
      (by rw [hpAddr_toNat _ hhpLe]; unfold SP_BASE HEAP_BASE; omega)
      (by rw [hpAddr_toNat _ hhpLe]; unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hro2 : RoMem wire code fnTable consts m2 :=
    RoMem.write64_ge_sp hro1 hwire hcodeLen hfnLen hconstLen (hpAddr (st.hp + 1)) (BitVec.ofNat 64 k)
      (by rw [hpAddr_toNat _ (by omega)]; unfold SP_BASE HEAP_BASE; omega)
      (by rw [hpAddr_toNat _ (by omega)]; unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hro3 := RoMem.copyWords_ge_sp hro2 hwire hcodeLen hfnLen hconstLen
    (HEAP_BASE + 8 * (st.hp + 2)) (SP_BASE + 8 * (st.sp - (k + 1) + 1)) k
    (by unfold SP_BASE HEAP_BASE; omega) (by unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hro4 := RoMem.write64_ge_sp hro3 hwire hcodeLen hfnLen hconstLen (spAddr (st.sp - (k + 1))) (hpAddr st.hp)
    (by rw [spAddr_toNat _ (by omega)]; omega)
    (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
  refine mk_vmRegRel rfl hro4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
    simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
      hPres2 .r4 (by decide) (by decide) (by decide),
      hPres2 .r5 (by decide) (by decide) (by decide),
      hPres2 .r12 (by decide) (by decide) (by decide),
      hPres2 .r14 (by decide) (by decide) (by decide),
      hPres2 .r15 (by decide) (by decide) (by decide),
      rs1, hR4, hR5, hR12, hR14, hR15, hrun]

private theorem evalZero_op_apply {wire code fnTable consts st argc rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st argc rs0 m)
    (hOpSafe :
      argc + 1 ≤ st.sp ∧ 1 ≤ argc ∧ argc ≤ 2 ∧ st.csp < CSP_MAX_FRAMES ∧
      let newFp := st.sp - (argc + 1)
      let clo := memRead64 m (spAddr newFp)
      let fnIdx := (memRead64 m clo).toNat
      let capCnt := (memRead64 m (clo + 8#64)).toNat
      fnIdx < fnTable.length ∧ capCnt ≤ 4 ∧ newFp + capCnt + argc ≤ SP_MAX_WORDS ∧
      HEAP_BASE ≤ clo.toNat ∧ clo.toNat + 16 + 8 * 4 < RT_DATA_BYTES) :
    let r := evalZero opCaseApply rs0 m
    let newFp := st.sp - (argc + 1)
    let clo := memRead64 m (spAddr newFp)
    let a0 := memRead64 m (spAddr (newFp + 1))
    let a1 := memRead64 m (spAddr (newFp + 2))
    let fnIdx := (memRead64 m clo).toNat
    let capCnt := (memRead64 m (clo + 8#64)).toNat
    let ent := fnTable[fnIdx]?.getD 0#64
    let m1 := memWrite64 m (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
    let m2 := memWrite64 m1 (cspAddr st.csp + 8#64) (spAddr st.fp)
    let m3 := copyWordsSpec m2 (SP_BASE + 8 * newFp) (clo.toNat + 16) capCnt
    let m4 := memWrite64 m3 (spAddr (newFp + capCnt)) a0
    let m5 := if argc == 2 then memWrite64 m4 (spAddr (newFp + capCnt + 1)) a1 else m4
    VmRegRel wire code fnTable consts
      { st with pc := fnEntryPc ent, sp := newFp + capCnt + argc, fp := newFp,
                csp := st.csp + 1, mem := m5 } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, hcspLe, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  rcases hOpSafe with ⟨hSpGe, hArgc1, hArgc2, hCspLt, hFnLt, hCap4, hNewSp, hCloLo, hCloHi⟩
  let newFp := st.sp - (argc + 1)
  let clo := memRead64 m (spAddr newFp)
  let a0 := memRead64 m (spAddr (newFp + 1))
  let a1 := memRead64 m (spAddr (newFp + 2))
  let fnIdxW := memRead64 m clo
  let fnIdx := fnIdxW.toNat
  let capCntW := memRead64 m (clo + 8#64)
  let capCnt := capCntW.toNat
  change fnIdx < fnTable.length at hFnLt
  change capCnt ≤ 4 at hCap4
  change newFp + capCnt + argc ≤ SP_MAX_WORDS at hNewSp
  change HEAP_BASE ≤ clo.toNat at hCloLo
  change clo.toNat + 16 + 8 * 4 < RT_DATA_BYTES at hCloHi
  let ent := fnTable[fnIdx]'hFnLt
  have hspSub : spAddr st.sp - BitVec.ofNat 64 (8 * (argc + 1)) = spAddr newFp := by
    unfold spAddr newFp; rw [bv64_sub_ofNat _ _ (by unfold SP_BASE; omega) (by unfold SP_BASE SP_MAX_WORDS at *; omega)]; congr 1; omega
  have hsp2 : spAddr newFp + 16#64 = spAddr (newFp + 2) := by
    unfold spAddr; rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]; congr 1
  have hCapCntEq : capCntW = BitVec.ofNat 64 capCnt := by
    apply BitVec.eq_of_toNat_eq; simp [capCnt, Nat.mod_eq_of_lt (BitVec.isLt _)]
  have hClo16 : clo + 16#64 = BitVec.ofNat 64 (clo.toNat + 16) := by
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl]
    exact add_word_ofNat clo 16 (by unfold RT_DATA_BYTES at hCloHi; omega)
  have hro1 :=
    RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))
      (by rw [cspAddr_toNat _ hcspLe]; unfold SP_BASE CSP_BASE; omega)
      (by rw [cspAddr_toNat _ hcspLe]; unfold CSP_BASE CSP_MAX_FRAMES RT_DATA_BYTES at *; omega)
  have hro2 :=
    RoMem.write64_ge_sp hro1 hwire hcodeLen hfnLen hconstLen (cspAddr st.csp + 8#64) (spAddr st.fp)
      (by rw [show cspAddr st.csp + 8#64 = BitVec.ofNat 64 (CSP_BASE + 16 * st.csp + 8) by unfold cspAddr; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat], BitVec.toNat_ofNat]; unfold SP_BASE CSP_BASE CSP_MAX_FRAMES at *; omega)
      (by rw [show cspAddr st.csp + 8#64 = BitVec.ofNat 64 (CSP_BASE + 16 * st.csp + 8) by unfold cspAddr; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat], BitVec.toNat_ofNat]; unfold CSP_BASE CSP_MAX_FRAMES RT_DATA_BYTES at *; omega)
  have hFnShl : fnIdxW <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * fnIdx) :=
    shl3_word fnIdxW (by unfold FN_MAX at hfnLen; omega)
  have hFnAddrEq : BitVec.ofNat 64 FN_BASE + BitVec.ofNat 64 (8 * fnIdx) = fnAddr fnIdx := by
    rw [bv64_add_ofNat]; rfl
  have hFnRead : memRead64 (memWrite64 (memWrite64 m (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))) (cspAddr st.csp + 8#64) (spAddr st.fp)) (fnAddr fnIdx) = ent :=
    memRead64_fnEntry hro2 hfnLen fnIdx hFnLt
  have hFnPcEq : BitVec.ushiftRight ent ((16#64 : Word).toNat % 64) &&& 0xFFFF#64 = BitVec.ofNat 64 (fnEntryPc ent) :=
    fnEntry_srl16_and ent
  have hCapShl : capCntW <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * capCnt) :=
    shl3_word capCntW (by omega)
  have hCapAddArgc : capCntW + BitVec.ofNat 64 argc = BitVec.ofNat 64 (capCnt + argc) :=
    add_word_ofNat capCntW argc (by omega)
  have hFnGet : fnTable[fnIdx]?.getD 0#64 = ent := by simp [List.getElem?_eq_getElem hFnLt, ent]
  dsimp only [newFp, clo, fnIdxW, fnIdx, capCntW, capCnt, ent] at hspSub hsp2 hClo16 hFnShl hFnAddrEq hFnRead hFnPcEq hCapShl hCapAddArgc hFnGet
  let m2 := memWrite64 (memWrite64 m (cspAddr st.csp) (BitVec.ofNat 64 (st.pc + 1))) (cspAddr st.csp + 8#64) (spAddr st.fp)
  let rs1 := ((((((((((((((((((((rs0.set .r7 (BitVec.ofNat 64 (argc + 1))).set .r0 3#64).set .r7 (BitVec.ofNat 64 (8 * (argc + 1)))).set .r9
    (spAddr newFp)).set .r1 clo).set .r0 (spAddr (newFp + 1))).set .r10 a0).set .r0 (spAddr (newFp + 2))).set .r11 a1).set .r7
    fnIdxW).set .r0 (clo + 8#64)).set .r13 capCntW).set .r0 (BitVec.ofNat 64 (st.pc + 1))).set .r0
    (cspAddr st.csp + 8#64)).set .r5 (cspAddr (st.csp + 1))).set .r0 3#64).set .r7 (BitVec.ofNat 64 (8 * fnIdx))).set .r0
    (BitVec.ofNat 64 FN_BASE)).set .r0 (fnAddr fnIdx)).set .r7 ent).set .r0 16#64
    |>.set .r2 (BitVec.ushiftRight ent ((16#64 : Word).toNat % 64)) |>.set .r0 0xFFFF#64
    |>.set .r2 (BitVec.ofNat 64 (fnEntryPc ent)) |>.set .r1 (BitVec.ofNat 64 (clo.toNat + 16))
  have hPre : evalZero opCaseApplyPre rs0 m = (rs1, m2, 0) := by
    simp only [opCaseApplyPre, seqL, evalZero, evalBinOp,
      MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR4, hR5, hR8,
      se1, se8, se16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat,
      shl3_ofNat (argc + 1) (by omega), hspSub, spAddr_add_8, hsp2, cspAddr_add_16,
      hFnShl, hFnAddrEq, hFnRead, hFnPcEq, hClo16, rs1, m2, newFp, clo, a0, a1, fnIdxW, fnIdx, capCntW, capCnt, ent]
  obtain ⟨rs2, hEv2, hPres2⟩ :=
    evalZero_copyWordsUnrolled 4 (by decide) .r9 .r1 .r13 .r7 .r0 .r3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (SP_BASE + 8 * newFp) (clo.toNat + 16) capCnt hCap4
      (by unfold SP_BASE SP_MAX_WORDS at *; omega) (by unfold RT_DATA_BYTES at hCloHi; omega)
      rs1 m2
      (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, spAddr])
      (by simp only [rs1, MRegs.get_set_same])
      (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte]; exact hCapCntEq)
  have hspCap : spAddr newFp + BitVec.ofNat 64 (8 * capCnt) = spAddr (newFp + capCnt) := by
    unfold spAddr; rw [bv64_add_ofNat]; congr 1; omega
  have hspEnd : spAddr newFp + BitVec.ofNat 64 (8 * (capCnt + argc)) = spAddr (newFp + capCnt + argc) := by
    unfold spAddr; rw [bv64_add_ofNat]; congr 1; omega
  have hShlEnd : BitVec.ofNat 64 (capCnt + argc) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (capCnt + argc)) :=
    shl3_ofNat (capCnt + argc) (by omega)
  dsimp only [newFp, capCntW, capCnt, clo] at hspCap hspEnd hShlEnd
  have hro3 := RoMem.copyWords_ge_sp hro2 hwire hcodeLen hfnLen hconstLen
    (SP_BASE + 8 * newFp) (clo.toNat + 16) capCnt (by omega)
    (by unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hro4 := RoMem.write64_ge_sp hro3 hwire hcodeLen hfnLen hconstLen
    (spAddr (newFp + capCnt)) a0
    (by rw [spAddr_toNat _ (by omega)]; omega)
    (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
  have hRs2_r2 : rs2.get .r2 = BitVec.ofNat 64 (fnEntryPc ent) :=
    (hPres2 .r2 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  have hRs2_r5 : rs2.get .r5 = cspAddr (st.csp + 1) :=
    (hPres2 .r5 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  have hRs2_r6 : rs2.get .r6 = hpAddr st.hp :=
    (hPres2 .r6 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR6])
  have hRs2_r8 : rs2.get .r8 = BitVec.ofNat 64 argc :=
    (hPres2 .r8 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR8])
  have hRs2_r9 : rs2.get .r9 = spAddr newFp :=
    (hPres2 .r9 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  have hRs2_r10 : rs2.get .r10 = a0 :=
    (hPres2 .r10 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  have hRs2_r11 : rs2.get .r11 = a1 :=
    (hPres2 .r11 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  have hRs2_r12 : rs2.get .r12 = BitVec.ofNat 64 wire.length :=
    (hPres2 .r12 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR12])
  have hRs2_r13 : rs2.get .r13 = capCntW :=
    (hPres2 .r13 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte])
  have hRs2_r14 : rs2.get .r14 = 0#64 :=
    (hPres2 .r14 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR14])
  have hRs2_r15 : rs2.get .r15 = 1#64 :=
    (hPres2 .r15 (by decide) (by decide) (by decide)).trans (by simp only [rs1, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR15])
  dsimp only [newFp, clo, a0, a1, fnIdxW, fnIdx, capCntW, capCnt, ent] at hRs2_r2 hRs2_r5 hRs2_r6 hRs2_r8 hRs2_r9 hRs2_r10 hRs2_r11 hRs2_r12 hRs2_r13 hRs2_r14 hRs2_r15
  dsimp only
  rw [hFnGet, opCaseApply, evalZero_after hPre, evalZero_after hEv2]
  simp only [opCaseApplyPost, seqL, evalZero, evalBinOp, evalCmpOp, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hRs2_r8, hRs2_r9, hRs2_r10, hRs2_r11, hRs2_r13, hCapShl, hspCap]
  have hEq2 : (BitVec.ofNat 64 argc == 2#64) = (argc == 2) := by
    have : argc = 1 ∨ argc = 2 := by omega
    rcases this with rfl | rfl <;> rfl
  rw [hEq2]
  cases ha2 : (argc == 2)
  · simp only [Bool.false_eq_true, ↓reduceIte, evalZero, evalBinOp, MRegs.get_set_same,
      MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hRs2_r8, hRs2_r9, hRs2_r13,
      hCapAddArgc, hShlEnd, hspEnd]
    refine mk_vmRegRel rfl hro4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
      simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
        hRs2_r2, hRs2_r5, hRs2_r6, hRs2_r12, hRs2_r14, hRs2_r15, hrun]
  · simp only [↓reduceIte, seqL, evalZero, evalBinOp, MRegs.get_set_same,
      MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hRs2_r8, hRs2_r9, hRs2_r11, hRs2_r13,
      se8, spAddr_add_8, hCapAddArgc, hShlEnd, hspEnd]
    have hro5 := RoMem.write64_ge_sp hro4 hwire hcodeLen hfnLen hconstLen
      (spAddr (newFp + capCnt + 1)) a1
      (by rw [spAddr_toNat _ (by have : argc = 2 := eq_of_beq ha2; omega)]; omega)
      (by rw [spAddr_toNat _ (by have : argc = 2 := eq_of_beq ha2; omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
    refine mk_vmRegRel rfl hro5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
      simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
        hRs2_r2, hRs2_r5, hRs2_r6, hRs2_r12, hRs2_r14, hRs2_r15, hrun]

private theorem evalZero_op_markHp {wire code fnTable consts st rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st 0 rs0 m) (_hOpSafe : st.sp < SP_MAX_WORDS) :
    let r := evalZero opCaseMarkHp rs0 m
    VmRegRel wire code fnTable consts
      { st with pc := st.pc + 1, sp := st.sp + 1, mem := memWrite64 m (spAddr st.sp) (hpAddr st.hp) } r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, _, hR12, hR14, hR15⟩
  simp only [opCaseMarkHp, seqL, evalZero, MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
    hR2, hR3, hR6, se1, se8, spAddr_add_8,
    show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
  refine ⟨rfl, RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen _ _
    (by rw [spAddr_toNat _ hspLe]; omega)
    (by rw [spAddr_toNat _ hspLe]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega),
    rfl, rfl, hR4, hR5, hR6, hR12, hR14, by rw [hrun]; exact hR15, fun h => by rw [hrun] at h; exact Bool.noConfusion h⟩

private theorem evalZero_op_restoreHp {wire code fnTable consts st k rs0 m}
    (ctx : VmOpCtx wire code fnTable consts st k rs0 m) (hk : k ≤ 1)
    (hOpSafe : 2 ≤ st.sp ∧
      ∃ shp, shp ≤ HEAP_MAX_WORDS ∧ memRead64 m (spAddr (st.sp - 2)) = hpAddr shp ∧
        (k ≠ 0 → shp + 9 ≤ HEAP_MAX_WORDS)) :
    let r := evalZero opCaseRestoreHp rs0 m
    let val := memRead64 m (spAddr (st.sp - 1))
    let savedHp := ((memRead64 m (spAddr (st.sp - 2))).toNat - HEAP_BASE) / 8
    let st' :=
      if k == 0 then
        { st with pc := st.pc + 1, sp := st.sp - 1, hp := savedHp, mem := memWrite64 m (spAddr (st.sp - 2)) val }
      else
        let w0 := memRead64 m (val + 8#64)
        let p1 := memRead64 m (val + 16#64)
        let w1 := memRead64 m (p1 + 8#64)
        let p2 := memRead64 m (p1 + 16#64)
        let w2 := memRead64 m (p2 + 8#64)
        let w3 := memRead64 m (p2 + 16#64)
        let m1 := memWrite64 m (hpAddr savedHp) 0#64
        let m2 := memWrite64 m1 (hpAddr (savedHp + 1)) w2
        let m3 := memWrite64 m2 (hpAddr (savedHp + 2)) w3
        let m4 := memWrite64 m3 (hpAddr (savedHp + 3)) 0#64
        let m5 := memWrite64 m4 (hpAddr (savedHp + 4)) w1
        let m6 := memWrite64 m5 (hpAddr (savedHp + 5)) (hpAddr savedHp)
        let m7 := memWrite64 m6 (hpAddr (savedHp + 6)) 0#64
        let m8 := memWrite64 m7 (hpAddr (savedHp + 7)) w0
        let m9 := memWrite64 m8 (hpAddr (savedHp + 8)) (hpAddr (savedHp + 3))
        let m10 := memWrite64 m9 (spAddr (st.sp - 2)) (hpAddr (savedHp + 6))
        { st with pc := st.pc + 1, sp := st.sp - 1, hp := savedHp + 9, mem := m10 }
    VmRegRel wire code fnTable consts st' r.1 r.2.1 := by
  rcases ctx with ⟨hwire, hcodeLen, _, hfnLen, hconstLen, _, hrun, hro, _, hspLe, _, _, _, hR2, hR3, hR4, hR5, hR6, hR8, hR12, hR14, hR15⟩
  rcases hOpSafe with ⟨hSp2, shp, hShpLe, hShpEq, hShp9⟩
  have hsub2 : spAddr (st.sp - 1) + BitVec.signExtend 64 (BitVec.ofInt 12 (-8)) = spAddr (st.sp - 2) := by
    have := spAddr_sub_8 (st.sp - 1) (by omega) (by omega); simpa [Nat.sub_sub] using this
  have hShpRec : ((memRead64 m (spAddr (st.sp - 2))).toNat - HEAP_BASE) / 8 = shp := by
    rw [hShpEq, hpAddr_toNat shp hShpLe]; omega
  have hK0 : (BitVec.ofNat 64 k == 0#64) = (k == 0) := by
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  simp only [opCaseRestoreHp, evalZero, evalCmpOp, hR8, hR14, hK0, hShpRec]
  cases hk0 : (k == 0)
  · have hkNe : k ≠ 0 := by intro h; subst h; simp at hk0
    have hShp9' := hShp9 hkNe
    have hHpAdd : ∀ j : Nat, hpAddr shp + BitVec.ofNat 64 (8 * j) = hpAddr (shp + j) := fun j => hpAddr_add_8k shp j
    simp only [Bool.false_eq_true, ↓reduceIte, seqL, evalZero, MRegs.get_set_same,
      MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, hR14,
      spAddr_sub_8 st.sp (by omega) hspLe, hsub2, hShpEq,
      se1, se8, se16, se24, se32, se40, se48, se56, se64, se72,
      show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl,
      show (16#64 : Word) = BitVec.ofNat 64 (8 * 2) from rfl,
      show (24#64 : Word) = BitVec.ofNat 64 (8 * 3) from rfl,
      show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl,
      show (40#64 : Word) = BitVec.ofNat 64 (8 * 5) from rfl,
      show (48#64 : Word) = BitVec.ofNat 64 (8 * 6) from rfl,
      show (56#64 : Word) = BitVec.ofNat 64 (8 * 7) from rfl,
      show (64#64 : Word) = BitVec.ofNat 64 (8 * 8) from rfl,
      show (72#64 : Word) = BitVec.ofNat 64 (8 * 9) from rfl,
      hHpAdd, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
    have hW : ∀ m0 j (_hj : j ≤ 8) v,
        RoMem wire code fnTable consts m0 →
        RoMem wire code fnTable consts (memWrite64 m0 (hpAddr (shp + j)) v) := fun m0 j hj v h0 =>
      RoMem.write64_ge_sp h0 hwire hcodeLen hfnLen hconstLen _ _
        (by rw [hpAddr_toNat _ (by omega)]; unfold SP_BASE HEAP_BASE; omega)
        (by rw [hpAddr_toNat _ (by omega)]; unfold HEAP_BASE HEAP_MAX_WORDS RT_DATA_BYTES at *; omega)
    refine mk_vmRegRel rfl (RoMem.write64_ge_sp
      (hW _ 8 (by omega) _ (hW _ 7 (by omega) _ (hW _ 6 (by omega) _ (hW _ 5 (by omega) _
        (hW _ 4 (by omega) _ (hW _ 3 (by omega) _ (hW _ 2 (by omega) _ (hW _ 1 (by omega) _
          (by simpa using hW m 0 (by omega) 0#64 hro)))))))))
      hwire hcodeLen hfnLen hconstLen _ _
      (by rw [spAddr_toNat _ (by omega)]; omega)
      (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
      simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
        hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]
  · simp only [↓reduceIte, seqL, evalZero, MRegs.get_set_same,
      MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte, hR2, hR3, spAddr_sub_8 st.sp (by omega) hspLe,
      hsub2, hShpEq, se1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
    have hro1 := RoMem.write64_ge_sp hro hwire hcodeLen hfnLen hconstLen
      (spAddr (st.sp - 2)) (memRead64 m (spAddr (st.sp - 1)))
      (by rw [spAddr_toNat _ (by omega)]; omega)
      (by rw [spAddr_toNat _ (by omega)]; unfold SP_BASE SP_MAX_WORDS RT_DATA_BYTES at *; omega)
    refine mk_vmRegRel rfl hro1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => by rw [hrun] at h; exact Bool.noConfusion h) <;>
      simp only [MRegs.get_set_same, MRegs.get_set_eq_ite, reduceCtorEq, ↓reduceIte,
        hR2, hR3, hR4, hR5, hR6, hR12, hR14, hR15, hrun]

private theorem enc_div (op arg : Nat) (ha : arg < 2048) : encodeHalfword op arg / 2048 = op := by
  unfold encodeHalfword; omega

private theorem enc_mod (op arg : Nat) (ha : arg < 2048) : encodeHalfword op arg % 2048 = arg := by
  unfold encodeHalfword; omega

/-- Main 1-step interpreter refinement: `evalZero vmStep` refines `vmStepSpec`. -/
theorem evalZero_vmStep_refines (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (hwire : wire.length ≤ RT_IN_CAP)
    (hcodeLen : code.length ≤ BC_MAX_OPS)
    (hcodeWf : code.all VmInstr.wf = true)
    (hfnLen : fnTable.length ≤ FN_MAX)
    (hconstLen : consts.length ≤ CONST_MAX)
    (st : VmState) (rs : MRegs) (m : MemTree)
    (hrel : VmRegRel wire code fnTable consts st rs m)
    (hsafe : VmStepSafe code fnTable consts st) :
    let (rs', m', _) := evalZero vmStep rs m
    VmRegRel wire code fnTable consts (vmStepSpec wire code fnTable consts st) rs' m' := by
  rcases hsafe with ⟨hrun, hpcLt, hspLe, hfpLe, hcspLe, hhpLe, hOpSafe⟩
  have hmemEq : m = st.mem := hrel.mem_eq
  subst hmemEq
  have hInstGet : code[st.pc]?.getD .halt = code[st.pc] := by
    simp [List.getElem?_eq_getElem hpcLt]
  have hInstWf : code[st.pc].wf = true := (List.all_eq_true.mp hcodeWf) _ (List.getElem_mem hpcLt)
  have hHwLt : code[st.pc].encode < 65536 := code[st.pc].encode_lt hInstWf
  obtain ⟨rsF, hEvF, hHwR, hPresF⟩ :=
    evalZero_readHalfwordStmt .r2 .r7 .r0 .r1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st.pc (by omega) rs st.mem hrel.pc_eq
  rw [memRead64_bcWord hrel.ro_ok hcodeLen hcodeWf st.pc hpcLt] at hHwR
  let rsD := ((((rsF.set .r0 0x7FF#64).set .r8 (BitVec.ofNat 64 (code[st.pc].encode % 2048))).set .r0 11#64).set .r7
    (BitVec.ofNat 64 (code[st.pc].encode / 2048)))
  have hVmStepEq : evalZero vmStep rs st.mem = evalZero dispatchOp rsD st.mem := by
    unfold vmStep
    simp only [seqL, evalZero, hEvF, evalBinOp, MRegs.get_set_same,
      MRegs.get_set_ne _ .r0 .r7 _ (by decide), MRegs.get_set_ne _ .r8 .r7 _ (by decide),
      hHwR, and_7ff_ofNat _ hHwLt, srl11_ofNat _ hHwLt]
    rfl
  rw [hVmStepEq]
  unfold dispatchOp
  rw [hInstGet] at hOpSafe
  have hOpLt : code[st.pc].encode / 2048 < opCases.length := by
    change code[st.pc].encode / 2048 < 22
    cases h : code[st.pc] <;> simp [h, VmInstr.encode, encodeHalfword, VmInstr.wf, decide_eq_true_eq] at hOpSafe hInstWf ⊢ <;> omega
  have hOpGet : rsD.get .r7 = BitVec.ofNat 64 (0 + code[st.pc].encode / 2048) := by
    simp only [rsD, MRegs.get_set_same, Nat.zero_add]
  apply evalZero_switchOp .r7 .r0 (by decide) 0 opCases (by decide) rsD st.mem (code[st.pc].encode / 2048)
    hOpLt hOpGet (by decide)
    (fun res => VmRegRel wire code fnTable consts (vmStepSpec wire code fnTable consts st) res.1 res.2.1)
  intro rs0 hrs0
  have hctx : VmOpCtx wire code fnTable consts st (code[st.pc].encode % 2048) rs0 st.mem :=
    ⟨hwire, hcodeLen, hcodeWf, hfnLen, hconstLen, rfl, hrun, hrel.ro_ok, hpcLt, hspLe, hfpLe, hcspLe, hhpLe,
     (hrs0 .r2 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r2 (by decide) (by decide) (by decide)).trans hrel.pc_eq),
     (hrs0 .r3 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r3 (by decide) (by decide) (by decide)).trans hrel.sp_eq),
     (hrs0 .r4 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r4 (by decide) (by decide) (by decide)).trans hrel.fp_eq),
     (hrs0 .r5 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r5 (by decide) (by decide) (by decide)).trans hrel.csp_eq),
     (hrs0 .r6 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r6 (by decide) (by decide) (by decide)).trans hrel.hp_eq),
     (hrs0 .r8 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]),
     (hrs0 .r12 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r12 (by decide) (by decide) (by decide)).trans hrel.wlen_eq),
     (hrs0 .r14 (by decide)).trans (by simp only [rsD, MRegs.get, MRegs.set]; exact (hPresF .r14 (by decide) (by decide) (by decide)).trans hrel.zero_eq),
     (hrs0 .r15 (by decide)).trans (by
       simp only [rsD, MRegs.get, MRegs.set]
       refine (hPresF .r15 (by decide) (by decide) (by decide)).trans ?_
       change rs.r15 = 1#64; rw [hrel.run_eq, hrun]; rfl)⟩
  unfold vmStepSpec
  rw [if_neg (by rw [hrun]; decide), hInstGet]
  clear hHwLt hOpGet hVmStepEq hHwR hEvF hPresF hrs0 rsD rsF hrel
  revert hOpLt
  generalize hci : code[st.pc] = curInst at hInstWf hOpSafe hctx ⊢
  intro hOpLt
  cases curInst with
  | raw _ => exact False.elim hOpSafe
  | halt =>
    have hd : VmInstr.halt.encode / 2048 = 0 := rfl
    have hm : VmInstr.halt.encode % 2048 = 0 := rfl
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[0] = opCaseHalt from rfl]
    exact evalZero_op_halt hctx hOpSafe
  | lit v =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.lit v).encode / 2048 = 1 := enc_div 1 v hInstWf
    have hm : (VmInstr.lit v).encode % 2048 = v := enc_mod 1 v hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[1] = opCaseLit from rfl]
    exact evalZero_op_lit hctx hOpSafe
  | const idx =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.const idx).encode / 2048 = 2 := enc_div 2 idx hInstWf
    have hm : (VmInstr.const idx).encode % 2048 = idx := enc_mod 2 idx hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[2] = opCaseConst from rfl]
    exact evalZero_op_const hctx hInstWf hOpSafe
  | constExt =>
    have hd : VmInstr.constExt.encode / 2048 = 3 := rfl
    have hm : VmInstr.constExt.encode % 2048 = 0 := rfl
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[3] = opCaseConstExt from rfl]
    exact evalZero_op_constExt hctx hOpSafe
  | local_ idx =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.local_ idx).encode / 2048 = 4 := enc_div 4 idx hInstWf
    have hm : (VmInstr.local_ idx).encode % 2048 = idx := enc_mod 4 idx hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[4] = opCaseLocal from rfl]
    exact evalZero_op_local hctx hInstWf hOpSafe
  | slide n =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.slide n).encode / 2048 = 5 := enc_div 5 n hInstWf
    have hm : (VmInstr.slide n).encode % 2048 = n := enc_mod 5 n hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[5] = opCaseSlide from rfl]
    exact evalZero_op_slide hctx hInstWf hOpSafe
  | pop n =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.pop n).encode / 2048 = 6 := enc_div 6 n hInstWf
    have hm : (VmInstr.pop n).encode % 2048 = n := enc_mod 6 n hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[6] = opCasePop from rfl]
    exact evalZero_op_pop hctx hInstWf hOpSafe
  | unop c =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hcLt : c < 2048 := Nat.lt_trans hInstWf (by decide)
    have hd : (VmInstr.unop c).encode / 2048 = 7 := enc_div 7 c hcLt
    have hm : (VmInstr.unop c).encode % 2048 = c := enc_mod 7 c hcLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[7] = opCaseUnop from rfl]
    exact evalZero_op_unop hctx hInstWf hOpSafe
  | binop c =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hcLt : c < 2048 := Nat.lt_trans hInstWf (by decide)
    have hd : (VmInstr.binop c).encode / 2048 = 8 := enc_div 8 c hcLt
    have hm : (VmInstr.binop c).encode % 2048 = c := enc_mod 8 c hcLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[8] = opCaseBinop from rfl]
    exact evalZero_op_binop hctx hInstWf hOpSafe
  | jmpFwd off =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.jmpFwd off).encode / 2048 = 9 := enc_div 9 off hInstWf
    have hm : (VmInstr.jmpFwd off).encode % 2048 = off := enc_mod 9 off hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[9] = opCaseJmpFwd from rfl]
    exact evalZero_op_jmpFwd hctx
  | jzFwd off =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hd : (VmInstr.jzFwd off).encode / 2048 = 10 := enc_div 10 off hInstWf
    have hm : (VmInstr.jzFwd off).encode % 2048 = off := enc_mod 10 off hInstWf
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[10] = opCaseJzFwd from rfl]
    exact evalZero_op_jzFwd hctx hOpSafe
  | jmpExt =>
    have hd : VmInstr.jmpExt.encode / 2048 = 11 := rfl
    have hm : VmInstr.jmpExt.encode % 2048 = 0 := rfl
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[11] = opCaseJmpExt from rfl]
    exact evalZero_op_jmpExt hctx hOpSafe
  | jzExt =>
    have hd : VmInstr.jzExt.encode / 2048 = 12 := rfl
    have hm : VmInstr.jzExt.encode % 2048 = 0 := rfl
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[12] = opCaseJzExt from rfl]
    exact evalZero_op_jzExt hctx hOpSafe
  | ctor tag k =>
    simp only [VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq] at hInstWf
    have hargLt : tag * 16 + k < 2048 := by omega
    have hd : (VmInstr.ctor tag k).encode / 2048 = 13 := enc_div 13 (tag * 16 + k) hargLt
    have hm : (VmInstr.ctor tag k).encode % 2048 = tag * 16 + k := enc_mod 13 (tag * 16 + k) hargLt
    have htag : (tag * 16 + k) / 16 = tag := by omega
    have hk : (tag * 16 + k) % 16 = k := by omega
    simp only [hd, hm] at hctx ⊢
    simp only [htag, hk]
    rw [show opCases[13] = opCaseCtor from rfl]
    exact evalZero_op_ctor hctx hInstWf.1.1 hInstWf.1.2 hInstWf.2 hOpSafe
  | field idx =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hiLt : idx < 2048 := Nat.lt_trans hInstWf (by decide)
    have hd : (VmInstr.field idx).encode / 2048 = 14 := enc_div 14 idx hiLt
    have hm : (VmInstr.field idx).encode % 2048 = idx := enc_mod 14 idx hiLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[14] = opCaseField from rfl]
    exact evalZero_op_field hctx hInstWf hOpSafe
  | call f =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hfLt : f < 2048 := Nat.lt_trans hInstWf (by decide)
    have hd : (VmInstr.call f).encode / 2048 = 15 := enc_div 15 f hfLt
    have hm : (VmInstr.call f).encode % 2048 = f := enc_mod 15 f hfLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[15] = opCaseCall from rfl]
    exact evalZero_op_call hctx hInstWf hOpSafe
  | ret =>
    have hd : VmInstr.ret.encode / 2048 = 16 := rfl
    have hm : VmInstr.ret.encode % 2048 = 0 := rfl
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[16] = opCaseRet from rfl]
    exact evalZero_op_ret hctx hOpSafe
  | tailCall f =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hfLt : f < 2048 := Nat.lt_trans hInstWf (by decide)
    have hd : (VmInstr.tailCall f).encode / 2048 = 17 := enc_div 17 f hfLt
    have hm : (VmInstr.tailCall f).encode % 2048 = f := enc_mod 17 f hfLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[17] = opCaseTailCall from rfl]
    exact evalZero_op_tailCall hctx hInstWf hOpSafe
  | mkClo k =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hkLt : k < 2048 := Nat.lt_of_le_of_lt hInstWf (by decide)
    have hd : (VmInstr.mkClo k).encode / 2048 = 18 := enc_div 18 k hkLt
    have hm : (VmInstr.mkClo k).encode % 2048 = k := enc_mod 18 k hkLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[18] = opCaseMkClo from rfl]
    exact evalZero_op_mkClo hctx hOpSafe
  | apply argc =>
    simp only [VmInstr.wf, Bool.and_eq_true, decide_eq_true_eq] at hInstWf
    have haLt : argc < 2048 := Nat.lt_of_le_of_lt hInstWf.2 (by decide)
    have hd : (VmInstr.apply argc).encode / 2048 = 19 := enc_div 19 argc haLt
    have hm : (VmInstr.apply argc).encode % 2048 = argc := enc_mod 19 argc haLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[19] = opCaseApply from rfl]
    exact evalZero_op_apply hctx hOpSafe
  | markHp =>
    have hd : VmInstr.markHp.encode / 2048 = 20 := rfl
    have hm : VmInstr.markHp.encode % 2048 = 0 := rfl
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[20] = opCaseMarkHp from rfl]
    exact evalZero_op_markHp hctx hOpSafe
  | restoreHp k =>
    simp only [VmInstr.wf, decide_eq_true_eq] at hInstWf
    have hkLt : k < 2048 := Nat.lt_of_le_of_lt hInstWf (by decide)
    have hd : (VmInstr.restoreHp k).encode / 2048 = 21 := enc_div 21 k hkLt
    have hm : (VmInstr.restoreHp k).encode % 2048 = k := enc_mod 21 k hkLt
    simp only [hd, hm] at hctx ⊢
    rw [show opCases[21] = opCaseRestoreHp from rfl]
    exact evalZero_op_restoreHp hctx hInstWf hOpSafe

/-- Multi-step execution of the VM `while` loop matches `vmRun`. -/
theorem evalBody_vmLoop_refines (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (hwire : wire.length ≤ RT_IN_CAP)
    (hcodeLen : code.length ≤ BC_MAX_OPS)
    (hcodeWf : code.all VmInstr.wf = true)
    (hfnLen : fnTable.length ≤ FN_MAX)
    (hconstLen : consts.length ≤ CONST_MAX)
    (fns : List Stmt) (steps cap rem depth : Nat)
    (st : VmState) (rs : MRegs) (m : MemTree)
    (hrel : VmRegRel wire code fnTable consts st rs m)
    (hsafe : ∀ k < steps, VmStepSafe code fnTable consts (vmRun wire code fnTable consts k st))
    (hHalt : (vmRun wire code fnTable consts steps st).running = false)
    (hCap : steps < cap) (hRem : steps ≤ rem) :
    let res := evalBody fns cap (.while_ .ne .r15 .r14 vmStep) rs m rem depth
    res.1.r0 = (vmRun wire code fnTable consts steps st).retVal := by
  induction steps generalizing cap rem st rs m with
  | zero =>
    simp only [vmRun] at hHalt ⊢
    cases cap with
    | zero => omega
    | succ c =>
      simp only [evalBody, evalStep, evalCmpOp, hrel.run_eq, hrel.zero_eq, hHalt,
        Bool.false_eq_true, ↓reduceIte]
      cases rem with
      | zero => simp [hrel.ret_eq hHalt]
      | succ r' =>
        simp only [show (r' + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          MRegs.get, hrel.run_eq, hrel.zero_eq, hHalt,
          show (0#64 != 0#64) = false from rfl]
        exact hrel.ret_eq hHalt
  | succ s ih =>
    have hSafe0 : VmStepSafe code fnTable consts st := hsafe 0 (Nat.zero_lt_succ s)
    have hRun0 : st.running = true := hSafe0.1
    cases cap with
    | zero => omega
    | succ c =>
      cases rem with
      | zero => omega
      | succ r' =>
        have hcPos : 0 < c := by omega
        have hStepRef := evalZero_vmStep_refines wire code fnTable consts hwire hcodeLen hcodeWf
          hfnLen hconstLen st rs m hrel hSafe0
        simp only [evalBody, evalStep, evalCmpOp, show (r' + 1 == 0) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, MRegs.get, hrel.run_eq, hrel.zero_eq, hRun0,
          show (1#64 != 0#64) = true from rfl, Nat.add_sub_cancel,
          evalBody_of_isFlat fns c hcPos vmStep vmStep_isFlat]
        exact ih c r' (vmStepSpec wire code fnTable consts st)
          (evalZero vmStep rs m).1 (evalZero vmStep rs m).2.1 hStepRef
          (fun k hk => hsafe (k + 1) (Nat.succ_lt_succ hk))
          hHalt (by omega) (by omega)

/-- Complete VM `MiniImp` main statement: bulk-init bytecode, fnTable, consts, set VM regs, run loop. -/
def vmMainStmt (code : List VmInstr) (fnTable consts : List Word) : Stmt :=
  seqL [
    initWordsChunked BC_BASE_WORD (packInstrs code),
    initWordsChunked FN_BASE_WORD fnTable,
    initWordsChunked CONST_BASE_WORD consts,
    .mov .r12 .r1,
    .movImm .r2 0#64,
    .movImm .r3 (BitVec.ofNat 64 SP_BASE),
    .movImm .r4 (BitVec.ofNat 64 SP_BASE),
    .movImm .r5 (BitVec.ofNat 64 CSP_BASE),
    .movImm .r6 (BitVec.ofNat 64 HEAP_BASE),
    .movImm .r14 0#64,
    .movImm .r15 1#64,
    .while_ .ne .r15 .r14 vmStep
  ]

def initVmMem (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word) : MemTree :=
  evalInitWords (evalInitWords (evalInitWords (initMemTree wire) BC_BASE_WORD (packInstrs code))
    FN_BASE_WORD fnTable) CONST_BASE_WORD consts

def initVmState (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word) : VmState :=
  { pc := 0, sp := 0, fp := 0, csp := 0, hp := 0, running := true, retVal := 0#64,
    mem := initVmMem wire code fnTable consts }

private theorem memRead8_initMemTree (wire : List UInt8) (hwire : wire.length ≤ RT_IN_CAP)
    (i : Nat) (hi : i < wire.length) :
    memRead8 (initMemTree wire) (BitVec.ofNat 64 i) = BitVec.ofNat 8 (wire[i]'hi).toNat := by
  have hrel := memRel_initMemTree wire hwire
  have hwi : wordIdx (BitVec.ofNat 64 i) = i / 8 := by
    unfold wordIdx RT_DATA_BYTES RT_IN_CAP at *; simp only [BitVec.toNat_ofNat]; omega
  have hbl : byteLane (BitVec.ofNat 64 i) = i % 8 := by
    unfold byteLane RT_IN_CAP at *; simp only [BitVec.toNat_ofNat]; omega
  have hidxLt : i / 8 < RT_DATA_WORDS := by unfold RT_IN_CAP RT_DATA_WORDS at *; omega
  unfold memRead8 memRead64
  rw [hwi, hbl, ← hrel (i / 8) hidxLt, ← readByte_eq_extract_readDword _ _ (i % 8) (by omega)]
  unfold MiniImpCompiler.initMemBytes
  have hOff : ((RAM_BASE + BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8)) - IN_BASE).toNat = i := by
    have hEq : IN_BASE = RAM_BASE := rfl
    rw [hEq, BitVec.add_assoc, BitVec.add_comm RAM_BASE, BitVec.add_sub_cancel, bv64_add_ofNat]
    simp only [BitVec.toNat_ofNat]; unfold RT_IN_CAP at hwire; omega
  rw [hOff]; dsimp only; rw [List.getElem?_eq_getElem hi]

private theorem roMem_initVmMem (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (hwire : wire.length ≤ RT_IN_CAP)
    (hcodeLen : code.length ≤ BC_MAX_OPS)
    (hfnLen : fnTable.length ≤ FN_MAX)
    (hconstLen : consts.length ≤ CONST_MAX) :
    RoMem wire code fnTable consts (initVmMem wire code fnTable consts) := by
  have hcl := packInstrs_length code
  have hEndC : BC_BASE_WORD + (packInstrs code).length ≤ RT_DATA_WORDS := by
    unfold BC_BASE_WORD BC_MAX_OPS RT_DATA_WORDS at *; omega
  have hEndF : FN_BASE_WORD + fnTable.length ≤ RT_DATA_WORDS := by
    unfold FN_BASE_WORD FN_MAX RT_DATA_WORDS at *; omega
  have hEndK : CONST_BASE_WORD + consts.length ≤ RT_DATA_WORDS := by
    unfold CONST_BASE_WORD CONST_MAX RT_DATA_WORDS at *; omega
  unfold initVmMem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold memRead8 memRead64
    have hwi : wordIdx (BitVec.ofNat 64 i) < BC_BASE_WORD := by
      unfold wordIdx BC_BASE_WORD RT_IN_CAP RT_DATA_BYTES at *; simp only [BitVec.toNat_ofNat]; omega
    have hwiLt : wordIdx (BitVec.ofNat 64 i) < RT_DATA_WORDS := by
      unfold BC_BASE_WORD RT_DATA_WORDS at *; omega
    rw [evalInitWords_getAt _ _ _ hEndK _ hwiLt, dif_neg (by unfold BC_BASE_WORD CONST_BASE_WORD at *; omega),
        evalInitWords_getAt _ _ _ hEndF _ hwiLt, dif_neg (by unfold BC_BASE_WORD FN_BASE_WORD at *; omega),
        evalInitWords_getAt _ _ _ hEndC _ hwiLt, dif_neg (by omega)]
    exact memRead8_initMemTree wire hwire i hi
  · intro j hj
    have hjLt : BC_BASE_WORD + j < RT_DATA_WORDS := by unfold BC_BASE_WORD BC_MAX_OPS RT_DATA_WORDS at *; omega
    rw [evalInitWords_getAt _ _ _ hEndK _ hjLt, dif_neg (by unfold BC_BASE_WORD CONST_BASE_WORD BC_MAX_OPS at *; omega),
        evalInitWords_getAt _ _ _ hEndF _ hjLt, dif_neg (by unfold BC_BASE_WORD FN_BASE_WORD BC_MAX_OPS at *; omega),
        evalInitWords_getAt _ _ _ hEndC _ hjLt, dif_pos (by omega)]
    simp [Nat.add_sub_cancel_left]
  · intro j hj
    have hjLt : FN_BASE_WORD + j < RT_DATA_WORDS := by unfold FN_BASE_WORD FN_MAX RT_DATA_WORDS at *; omega
    rw [evalInitWords_getAt _ _ _ hEndK _ hjLt, dif_neg (by unfold FN_BASE_WORD CONST_BASE_WORD FN_MAX at *; omega),
        evalInitWords_getAt _ _ _ hEndF _ hjLt, dif_pos (by omega)]
    simp [Nat.add_sub_cancel_left]
  · intro j hj
    have hjLt : CONST_BASE_WORD + j < RT_DATA_WORDS := by unfold CONST_BASE_WORD CONST_MAX RT_DATA_WORDS at *; omega
    rw [evalInitWords_getAt _ _ _ hEndK _ hjLt, dif_pos (by omega)]
    simp [Nat.add_sub_cancel_left]

private theorem isFlatStmt_initWordsTree (fuel base : Nat) (ws : List Word) :
    isFlatStmt (initWordsTree fuel base ws) = true := by
  induction fuel generalizing base ws with
  | zero => rfl
  | succ f ih =>
    unfold initWordsTree; split
    · rfl
    · simp only [isFlatStmt, ih]; rfl

theorem evalProgBool_vmMainStmt (wire : List UInt8) (code : List VmInstr) (fnTable consts : List Word)
    (hwire : wire.length ≤ RT_IN_CAP)
    (hcodeLen : code.length ≤ BC_MAX_OPS)
    (hcodeWf : code.all VmInstr.wf = true)
    (hfnLen : fnTable.length ≤ FN_MAX)
    (hconstLen : consts.length ≤ CONST_MAX)
    (steps : Nat) (hSteps : steps < rtInitFuel wire.length)
    (hsafe : ∀ k < steps, VmStepSafe code fnTable consts (vmRun wire code fnTable consts k (initVmState wire code fnTable consts)))
    (hHalt : (vmRun wire code fnTable consts steps (initVmState wire code fnTable consts)).running = false) :
    evalProgBool [vmMainStmt code fnTable consts] 0 wire =
      ((vmRun wire code fnTable consts steps (initVmState wire code fnTable consts)).retVal != 0#64) := by
  have hFuelPos : 0 < rtInitFuel wire.length := by unfold rtInitFuel; omega
  let mInit := initVmMem wire code fnTable consts
  let rsInit : MRegs :=
    { r1 := BitVec.ofNat 64 wire.length, r2 := 0#64, r3 := spAddr 0, r4 := spAddr 0,
      r5 := cspAddr 0, r6 := hpAddr 0, r12 := BitVec.ofNat 64 wire.length,
      r14 := 0#64, r15 := 1#64 }
  have hRel0 : VmRegRel wire code fnTable consts (initVmState wire code fnTable consts) rsInit mInit :=
    ⟨rfl, roMem_initVmMem wire code fnTable consts hwire hcodeLen hfnLen hconstLen,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
  have hLoop := evalBody_vmLoop_refines wire code fnTable consts hwire hcodeLen hcodeWf hfnLen hconstLen
    [vmMainStmt code fnTable consts] steps (rtInitFuel wire.length) (rtInitFuel wire.length) RT_MAX_DEPTH
    (initVmState wire code fnTable consts) rsInit mInit hRel0 hsafe hHalt hSteps (by omega)
  unfold evalProgBool
  simp only [List.getElem?_cons_zero]
  cases hf : rtInitFuel wire.length with
  | zero => omega
  | succ f' =>
    rw [hf] at hLoop
    have hfPos : 0 < f' + 1 := Nat.zero_lt_succ f'
    have hFlat1 : isFlatStmt (initWordsChunked BC_BASE_WORD (packInstrs code)) = true := isFlatStmt_initWordsTree _ _ _
    have hFlat2 : isFlatStmt (initWordsChunked FN_BASE_WORD fnTable) = true := isFlatStmt_initWordsTree _ _ _
    have hFlat3 : isFlatStmt (initWordsChunked CONST_BASE_WORD consts) = true := isFlatStmt_initWordsTree _ _ _
    have hRunEq :
        evalBody [vmMainStmt code fnTable consts] (f' + 1) (vmMainStmt code fnTable consts)
          { r1 := BitVec.ofNat 64 wire.length } (initMemTree wire) (f' + 1) RT_MAX_DEPTH =
        evalBody [vmMainStmt code fnTable consts] (f' + 1) (.while_ .ne .r15 .r14 vmStep)
          rsInit mInit (f' + 1) RT_MAX_DEPTH := by
      unfold vmMainStmt
      simp only [seqL, evalBody, evalStep,
        evalStep_of_isFlat _ _ _ hFlat1, evalStep_of_isFlat _ _ _ hFlat2, evalStep_of_isFlat _ _ _ hFlat3,
        evalZero_initWordsChunked]
      rfl
    rw [hRunEq, hLoop]

theorem stmtCallsOk_vmMainStmt (code : List VmInstr) (fnTable consts : List Word)
    (hcodeLen : code.length ≤ BC_MAX_OPS)
    (hfnLen : fnTable.length ≤ FN_MAX)
    (hconstLen : consts.length ≤ CONST_MAX) :
    stmtCallsOk 1 (vmMainStmt code fnTable consts) = true := by
  have hcl := packInstrs_length code
  simp only [vmMainStmt, seqL, stmtCallsOk, initWordsChunked, Bool.and_true, Bool.true_and]
  rw [stmtCallsOk_initWordsTree 1 16 BC_BASE_WORD (packInstrs code) (by unfold BC_BASE_WORD BC_MAX_OPS RT_DATA_WORDS at *; omega),
      stmtCallsOk_initWordsTree 1 16 FN_BASE_WORD fnTable (by unfold FN_BASE_WORD FN_MAX RT_DATA_WORDS at *; omega),
      stmtCallsOk_initWordsTree 1 16 CONST_BASE_WORD consts (by unfold CONST_BASE_WORD CONST_MAX RT_DATA_WORDS at *; omega),
      vmStep_callsValid 1]
  rfl

end CoreFVM
